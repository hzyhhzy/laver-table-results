import Q5Bounds.Q5.Lower.Request
import Two.Theory

/-!
# Literal pure membership syntax

The signature below has one sort, no functions or constants, and just
the binary membership relation. Equality is built into first-order logic.
The inclusion into the larger working signature never uses its unary symbol.
-/
set_option autoImplicit false
namespace Q5Bounds.Membership
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open LaverWA0 WholenessProof Q5.Lower

abbrev memSig : Signature where
  SortSymbol := Unit
  FuncSymbol := Empty
  RelSymbol := Unit
  funcDomain f := nomatch f
  funcCodomain f := nomatch f
  relDomain _ := [(),()]

abbrev Ctx := SortContext memSig

variable {B F C G : SortContext memSig} {S : List memSig.SortSymbol} {s : memSig.SortSymbol}

def tm : {s : memSig.SortSymbol} → Term memSig B F s → Term lang B F s
  | _, .bvar v => .bvar v
  | _, .fvar v => .fvar v
  | _, .app f _ => nomatch f

def args : {S : Ctx} → Arguments memSig B F S → Arguments lang B F S
  | _, .nil => .nil
  | _, .cons t a => .cons (tm t) (args a)

def lift : {B F : Ctx} → Formula memSig B F → Formula lang B F
  | _, _, .truth => .truth
  | _, _, .falsum => .falsum
  | _, _, .rel r a => .rel r (args a)
  | _, _, .equal t u => .equal (tm t) (tm u)
  | _, _, .neg p => .neg (lift p)
  | _, _, .conj p q => .conj (lift p) (lift q)
  | _, _, .disj p q => .disj (lift p) (lift q)
  | _, _, .imp p q => .imp (lift p) (lift q)
  | _, _, .iff p q => .iff (lift p) (lift q)
  | _, _, .forallE t p => .forallE t (lift p)
  | _, _, .existsE t p => .existsE t (lift p)

theorem tm_rename (b : VariableRenaming B C) (f : VariableRenaming F G)
    (t : Term memSig B F s) : tm (t.renameMapped b f) = Term.renameMapped (σ:=lang) b f (tm t) := by
  match t with
  | .bvar _ => rfl
  | .fvar _ => rfl
  | .app u _ => nomatch u

private theorem args_rename (b : VariableRenaming B C) (f : VariableRenaming F G)
    (a : Arguments memSig B F S) :
    args (a.renameMapped b f) = Arguments.renameMapped (σ:=lang) b f (args a) := by
  induction S with
  | nil => cases a; rfl
  | cons _ _ ih => cases a; simp only [Arguments.renameMapped, args, tm_rename, ih]

theorem rename (b : VariableRenaming B C) (f : VariableRenaming F G)
    (p : Formula memSig B F) : lift (p.renameMapped b f) = Formula.renameMapped (σ:=lang) b f (lift p) := by
  induction p generalizing C G <;>
    simp only [Formula.renameMapped,lift,args_rename,tm_rename, *]

theorem wk (p : Formula memSig B F) (u : Unit) :
    lift (p.weakenFree u) = (lift p).weakenFree u :=
  rename VariableRenaming.id (VariableRenaming.weaken u) p

theorem closed (p : Sentence memSig) :
    lift (Formula.fromSentence (free:=F) p) = Formula.fromSentence (lift p) := by
  cases F with
  | nil => rfl
  | cons _ _ => exact rename VariableRenaming.id VariableRenaming.empty p

theorem tm_wk (t : Term memSig B F s) (u : Unit) :
    tm (t.weakenBound u) = (tm t).weakenBound u :=
  tm_rename (VariableRenaming.weaken u) VariableRenaming.id t

def subst (σ : VariableSubstitution memSig B C G) : VariableSubstitution lang B C G :=
  fun v => tm (σ v)

private theorem subst_lift (b : VariableSubstitution memSig B C G) (u : Unit) :
    @subst (u::B) (u::C) G (@VariableSubstitution.liftBound memSig B C G u b) =
      @VariableSubstitution.liftBound lang B C G u (subst b) := by
  funext t v
  cases v with
  | here => rfl
  | there w => exact tm_wk (b w) u

private theorem subst_weaken (b : VariableSubstitution memSig B C G) (u : Unit) :
    @subst B (u::C) G (@VariableSubstitution.weakenBound memSig B C G u b) =
      @VariableSubstitution.weakenBound lang B C G u (subst b) := by
  funext t v
  exact tm_wk (b v) u

theorem tm_sub (b : VariableSubstitution memSig B C G) (f : VariableSubstitution memSig F C G)
    (t : Term memSig B F s) :
    tm (t.substituteMapped b f) = (tm t).substituteMapped (subst b) (subst f) := by
  match t with
  | .bvar _ => rfl
  | .fvar _ => rfl
  | .app u _ => nomatch u

private theorem args_sub (b : VariableSubstitution memSig B C G) (f : VariableSubstitution memSig F C G)
    (a : Arguments memSig B F S) :
    args (a.substituteMapped b f) = (args a).substituteMapped (subst b) (subst f) := by
  induction S with
  | nil => cases a; rfl
  | cons _ _ ih => cases a; simp only [Arguments.substituteMapped,args,tm_sub,ih]

theorem substitute (b : VariableSubstitution memSig B C G) (f : VariableSubstitution memSig F C G)
    (p : Formula memSig B F) :
    lift (p.substituteMapped b f) = (lift p).substituteMapped (subst b) (subst f) := by
  induction p generalizing C G <;>
    simp only [Formula.substituteMapped,lift,args_sub,tm_sub, *,subst_lift,subst_weaken]

theorem free_sub (f : VariableSubstitution memSig F B G) (p : Formula memSig B F) :
    lift (p.substituteFree f) = (lift p).substituteFree (subst f) :=
  substitute (@VariableSubstitution.boundId memSig B G) f p

theorem top (t : Term memSig B F s) (p : Formula memSig (s::B) F) :
    lift (p.instantiateTop t) = (lift p).instantiateTop (tm t) := by
  have e : @subst (s::B) B F (VariableSubstitution.instantiateTop t) =
      @VariableSubstitution.instantiateTop lang B F s (tm t) := by
    funext _ v
    cases v <;> rfl
  have a := substitute (VariableSubstitution.instantiateTop t) (@VariableSubstitution.freeId memSig B F) p
  rw [e] at a
  exact a

theorem abs_free (p : Formula memSig B (s::F)) :
    lift p.abstractFreeTop = (lift p).abstractFreeTop := by
  have e : @subst (s::F) (s::B) F (@VariableSubstitution.abstractFreeTop memSig B F s) =
      @VariableSubstitution.abstractFreeTop lang B F s := by
    funext _ v
    cases v <;> rfl
  have a := substitute (@VariableSubstitution.abstractBound memSig B F s) (@VariableSubstitution.abstractFreeTop memSig B F s) p
  rw [e] at a
  exact a

theorem all_top (p : Formula memSig B (s::F)) :
    lift (p.forallFreeTop s) = Formula.forallFreeTop (σ:=lang) s (lift p) := by
  simp only [Formula.forallFreeTop,lift,abs_free]

theorem ex_top (p : Formula memSig B (s::F)) :
    lift (p.existsFreeTop s) = Formula.existsFreeTop (σ:=lang) s (lift p) := by
  simp only [Formula.existsFreeTop,lift,abs_free]

end Q5Bounds.Membership
