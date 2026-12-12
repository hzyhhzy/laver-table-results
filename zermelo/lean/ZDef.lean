import ZStandard
/-! A small calculus for definability in the label language. Variables
    are projections or parameters. All definitions use finite formulas. -/
set_option autoImplicit false
namespace Zerm

namespace Deck
abbrev D (A : Deck) := A.B.D
abbrev P (A : Deck) := A.B.edge
abbrev low (A : Deck) := A.B.rel .earlier
abbrev atLine (A : Deck) := A.B.rel .line
abbrev isN (A : Deck) (x : A.D) := A.B.rel .base x x
abbrev lessN (A : Deck) := A.B.rel .ltN
def o (A : Deck) : A.D := A.nu A.M.zero

structure Ctx (A : Deck) where
  U : Type
  tm : (U → A.D) → Prop
  con : ∀ d, tm (fun _ => d)
namespace Ctx
variable {A : Deck} (Γ : Ctx A)
def ext : Ctx A where
  U := Γ.U × A.D
  tm f := f = Prod.snd ∨ ∃ x, Γ.tm x ∧ f = fun t => x t.1
  con d := .inr ⟨_,Γ.con d,rfl⟩

theorem last : Γ.ext.tm (fun t => t.2) := .inl rfl
theorem old {x} (u : Γ.tm x) : Γ.ext.tm (fun t => x t.1) := .inr ⟨_,u,rfl⟩

def df (P : Γ.U → Prop) : Prop :=
  ∃ a : Syn, ∃ v : Nat → Γ.U → A.D, (∀ i, Γ.tm (v i)) ∧
    ∀ t, P t ↔ A.B.holds a (fun i => v i t)

variable {Γ} {P Q : Γ.U → Prop}

theorem df.equiv (p : Γ.df P) (e : ∀ t, P t ↔ Q t) : Γ.df Q := by
  have f : P = Q := funext fun t => propext (e t)
  rw [←f];exact p
theorem df.neg (p : Γ.df P) : Γ.df (fun t => ¬P t) := by
  obtain ⟨a,v,l,h⟩ := p
  exact ⟨a.flip,v,l,fun t => not_congr (h t)⟩

theorem df.and (p : Γ.df P) (q : Γ.df Q) : Γ.df (fun t => P t ∧ Q t) := by
  obtain ⟨a,v,l,h⟩ := p
  obtain ⟨b,w,k,u⟩ := q
  let z := fun i : Nat => if i%2=0 then v (i/2) else w (i/2)
  let even := fun i : Nat => 2*i
  let odd := fun i : Nat => 2*i+1
  have e (i : Nat) : z (even i) = v i := by
    unfold z even
    rw [if_pos (by omega),show 2*i/2 = i by omega]
  have f (i : Nat) : z (odd i) = w i := by
    unfold z odd
    rw [if_neg (by omega),show (2*i+1)/2 = i by omega]
  refine ⟨(a.rename even).both (b.rename odd),z,?_,?_⟩
  · intro i;unfold z;split;exact l _;exact k _
  intro t
  exact and_congr ((h t).trans (A.B.ren a _ _ even (fun i => congrFun (e i) t)).symm)
    ((u t).trans (A.B.ren b _ _ odd (fun i => congrFun (f i) t)).symm)

theorem df.imp (p : Γ.df P) (q : Γ.df Q) : Γ.df (fun t => P t → Q t) :=
  (p.and q.neg).neg.equiv fun _ => ⟨fun f a => Classical.byContradiction fun b => f ⟨a,b⟩,
    fun e h => h.2 (e h.1)⟩
theorem df.or (p : Γ.df P) (q : Γ.df Q) : Γ.df (fun t => P t ∨ Q t) :=
  (p.neg.imp q).equiv fun _ => ⟨fun f => Classical.or_iff_not_imp_left.mpr f,
    fun d h => Or.resolve_left d h⟩
theorem df.iff (p : Γ.df P) (q : Γ.df Q) : Γ.df (fun t => P t ↔ Q t) :=
  ((p.imp q).and (q.imp p)).equiv fun _ => ⟨fun f => ⟨f.1,f.2⟩,fun f => ⟨f.mp,f.mpr⟩⟩

theorem liftEnv (v : Nat → Γ.ext.U → A.D) (l : ∀ i, Γ.ext.tm (v i)) :
    ∃ (w : Nat → Γ.U → A.D) (ρ : Nat → Nat), (∀ i, Γ.tm (w i)) ∧
      ∀ t y i, push y (fun k => w k t) (ρ i) = v i (t,y) := by
  classical
  have f (i) : ∃ x, Γ.tm x ∧ (v i = Prod.snd ∨ v i = fun t => x t.1) := by
    rcases l i with e|⟨x,h,e⟩
    · exact ⟨_,Γ.con A.o,.inl e⟩
    · exact ⟨_,h,.inr e⟩
  let w := fun i => Classical.choose (f i)
  refine ⟨w,(fun i => if v i = Prod.snd then 0 else i+1),
    fun i => (Classical.choose_spec (f i)).1,?_⟩
  intro t y i
  dsimp only
  split
  · next h => rw [h];rfl
  · next h => rw [((Classical.choose_spec (f i)).2.resolve_left h)];rfl

theorem df.ex {R : Γ.U → A.D → Prop} (p : Γ.ext.df (fun t => R t.1 t.2)) :
    Γ.df (fun t => ∃ y, R t y) := by
  obtain ⟨a,v,l,h⟩ := p
  obtain ⟨w,ρ,ok,r⟩ := liftEnv v l
  refine ⟨(a.rename ρ).some,w,ok,?_⟩
  intro t
  rw [Board.holds]
  exact exists_congr fun y => (h (t,y)).trans (A.B.ren a _ _ ρ (r t y)).symm

theorem df.all {R : Γ.U → A.D → Prop} (p : Γ.ext.df (fun t => R t.1 t.2)) :
    Γ.df (fun t => ∀ y, R t y) :=
  (df.ex (R:=fun t y => ¬R t y) p.neg).neg.equiv fun _ =>
    ⟨fun f y => Classical.byContradiction fun h => f ⟨y,h⟩,fun g ⟨y,h⟩ => h (g y)⟩

theorem arg {x y} (u : Γ.tm x) (v : Γ.tm y) : ∀ i, Γ.tm (push x (fun _ => y) i)
  | 0 => u
  | _+1 => v

theorem df.rel (r : Rel) {x y} (u : Γ.tm x) (v : Γ.tm y) :
    Γ.df (fun t => A.B.rel r (x t) (y t)) :=
  ⟨.rel r 0 1,_,arg u v,fun _ => Iff.rfl⟩
theorem df.edge {x y} (u : Γ.tm x) (v : Γ.tm y) :
    Γ.df (fun t => A.P (x t) (y t)) :=
  ⟨.edge 0 1,_,arg u v,fun _ => Iff.rfl⟩
theorem df.eq {x y} (u : Γ.tm x) (v : Γ.tm y) : Γ.df (fun t => x t = y t) := by
  have p : Γ.df fun t => A.B.same (x t) (y t) := by
    refine (df.rel .line u v).and ((df.rel .eqN u v).and ?_)
    apply df.all
    exact ((df.edge Γ.last (Γ.old u)).iff (df.edge Γ.last (Γ.old v))).and
      ((df.edge (Γ.old u) Γ.last).iff (df.edge (Γ.old v) Γ.last))
  exact p.equiv fun _ => A.same _ _

theorem df.triv (Γ : Ctx A) : Γ.df (fun _ => True) :=
  (df.eq (Γ.con A.o) (Γ.con A.o)).equiv fun _ => ⟨fun _ => trivial,fun _ => rfl⟩
theorem df.bot (Γ : Ctx A) : Γ.df (fun _ => False) :=
  (df.triv Γ).neg.equiv fun _ => ⟨fun h => h trivial,False.elim⟩

def unit (A : Deck) : Ctx A := ⟨Unit,fun _ => True,fun _ => trivial⟩
end Ctx
end Deck
end Zerm
