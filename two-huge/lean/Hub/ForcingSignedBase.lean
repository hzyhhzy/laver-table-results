import Hub.CodeInitialExclusionTablesScope
import Hub.CodeNumericCheck
import Hub.CodeRowTheory

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedBase
section



/-! Results of linked set constructions are read uniformly at every point of the two boxes. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc

open Q5Bounds.Frontend.SetProof.Order (added extra)

variable {φ ψ σ τ : Fin r → Fin n} {a b : HF.Formula r}
    {t : HF.Formula (r+1)} {χ : Fin (r+1) → Fin n}

theorem relMap (p : HF.Formula r) (U : Fin n) (ρ : Fin r → Fin n) (g : Fin n → Fin m) :
    rename g (rel p U ρ) = rel p (g U) (g ∘ ρ) := by
  induction p generalizing m n with
  | bot | eq | mem => rfl
  | imp p q ih jh => rw [rel,rename,ih,jh,rel]
  | all p ih =>
    rw [rel,rename,rename,rename,ih,rel]
    refine congrArg HF.Formula.all (congrArg (HF.Formula.imp _) (congrArg (rel p (g U).succ) ?_))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

def Truth (Γ : List (HF.Formula n)) (U : Fin n) (φ : Fin r → Fin n)
    (a : HF.Formula r) (R : Fin n) : Prop :=
  ∀ {m k} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    Absolute.Box Δ (f U) k → Order.pairLaw m ∈ Δ → ∀ x (σ : Fin r → Fin m),
    Pf Δ (.mem x (f U)) k → (∀ j, Pf Δ (.mem (σ j) (f U)) k) →
    (∀ j, Reads Δ (f (φ j)) x (σ j) k) →
    Reading Δ (rel a (f U) σ) (.mem x (f R)) (128+2*depth a) (k+2^18*(depth a+1))

theorem Truth.map (h : Truth Γ U φ a R) (j : Force.extend f Γ Δ) :
    Truth Δ (f U) (f ∘ φ) a (f R) :=
  fun i => h (Force.comp j i)

def Build : Prop :=
  ∀ {n m d h} {Γ : List (HF.Formula n)} {e H U V},
    Scope Γ e H U V h → ∀ (a : HF.Formula m) {φ ψ : Fin m → Fin n},
    depth a ≤ 1024 → m+depth a ≤ 2048 →
    (∀ j, Pf Γ (entry e (φ j) (ψ j)) h) →
    (∀ {r} {Δ : List (HF.Formula r)} {f : Fin n → Fin r}, Force.extend f Γ Δ →
      ∀ R R', Pf Δ (entry (f e) R R') h →
      Truth Δ (f U) (f ∘ φ) a R → Truth Δ (f V) (f ∘ ψ) a R' →
      Pf Δ .bot d) →
    Pf Γ .bot (max h d + mass a * 2^34)

end Calc
end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedTruth
section


/-! The equality and membership operations read the values of the assignment graphs. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc
open Q5Bounds.Frontend.SetProof.Order (added extra)

private theorem depEntry (g x y : Fin n) : depth (entry g x y) = 24 := rfl

private theorem sameEntry (E : Order.EqEnv Γ) (h : Pf Γ (entry A x y) k)
    (e : Pf Γ (.eq y z) 0) : Pf Γ (entry A x z) (k+360) := by
  let P : HF.Formula 3 := entry 0 1 2
  have sm : depth P = 24 := rfl
  have changeVal : Pf Γ ((entry A x y).imp (entry A x z)) (2+69+12*depth P) := by
    apply E.substitute P (sm.le.trans (by decide)) (three A x y) (three A x z)
    exact Fin.cases (E.refl A) (Fin.cases (E.refl x)
      (Fin.cases (Force.pad e (by decide)) (fun i => i.elim0)))
  exact Force.pad (Force.ap changeVal h) (by rw [sm]; omega)

theorem eqValue (a : Absolute.Box Γ U k) (law : Pf Γ (output .eq U A B R) 0)
    (lo : Pf Γ (.mem x U) k) (r : Reads Γ A x y k) (s : Reads Γ B x z k) :
    Reading Γ (.eq y z) (.mem x R) 128 (k+2^16) := by
  let P := andF (entry A.succ x.succ 0) (entry B.succ x.succ 0)
  have sm : depth P ≤ 64 := by simp only [P,depth_and,depEntry]; decide
  have read : Reading Γ (.eq y z) (ex P) 128 (k+512) := by
    refine ⟨Nat.zero_le _,by rw [depth_ex]; omega,?_,?_⟩
    · let q := HF.Formula.eq y z
      have t := sameEntry (z:=z) (a.eqs.push q) (extra q r.hit) (get List.mem_cons_self)
      have w := (done t).leftRight (done (extra q s.hit))
      have b := Goal.witness (P:=P) z w
      exact Force.pad (b.imp (by simp only [q,depth,depth_ex]; omega)) (by omega)
    · let Θ := ex P :: Γ
      let Δ := P :: Θ.map (rename Fin.succ)
      have j := Force.comp (Force.addContext Γ (ex P)) (added P Θ)
      have h : Hit Δ P 0 := ⟨get List.mem_cons_self,sm.trans (by decide)⟩
      have l := r.unique j 0 (Force.pad h.left.pf (by decide))
      have u := s.unique j 0 (Force.pad h.right.pf (by decide))
      have E := a.eqs.map j
      have t := E.trans (E.symm l) u
      have v : Hit Θ (ex P) 0 := ⟨get List.mem_cons_self,by rw [depth_ex]; omega⟩
      exact Force.pad ((v.elim (p:=.eq y z) (done t)).imp
        (by simp only [depth,depth_ex]; omega)) (by omega)
  exact (chain read (atValue law lo) (by decide) (by decide)).grow (by decide) (by omega)

theorem memValue (a : Absolute.Box Γ U k) (law : Pf Γ (output .mem U A B R) 0)
    (lo : Pf Γ (.mem x U) k) (r : Reads Γ A x y k) (s : Reads Γ B x z k) :
    Reading Γ (.mem y z) (.mem x R) 128 (k+2^16) := by
  let P := andF (entry A.succ.succ x.succ.succ 1)
    (andF (entry B.succ.succ x.succ.succ 0) (.mem 1 0))
  have sm : depth P ≤ 64 := by simp only [P,depth_and,depEntry,depth]; decide
  have read : Reading Γ (.mem y z) (ex (ex P)) 128 (k+512) := by
    refine ⟨Nat.zero_le _,by rw [depth_ex,depth_ex]; omega,?_,?_⟩
    · let q := HF.Formula.mem y z
      have m : Pf (q :: Γ) q 0 := get List.mem_cons_self
      have t := (done (extra q s.hit)).leftRight (done m)
      have w := (done (extra q r.hit)).leftRight t
      let Q := andF (entry A.succ x.succ y.succ)
        (andF (entry B.succ x.succ 0) (.mem y.succ 0))
      have b := Goal.witness (P:=Q) z w
      have c := Goal.witness (P:=ex P) y b
      exact Force.pad (c.imp (by simp only [q,depth,depth_ex]; omega)) (by omega)
    · let Θ := ex (ex P) :: Γ
      let Ξ := ex P :: Θ.map (rename Fin.succ)
      let Δ := P :: Ξ.map (rename Fin.succ)
      have j := Force.comp (Force.addContext Γ (ex (ex P)))
        (Force.comp (added (ex P) Θ) (added P Ξ))
      have h : Hit Δ P 0 := ⟨get List.mem_cons_self,sm.trans (by decide)⟩
      have l := r.unique j 1 (Force.pad h.left.pf (by decide))
      have u := s.unique j 0 (Force.pad h.right.left.pf (by decide))
      have t := Force.ap ((a.eqs.map j).mem l u) h.right.right.pf
      have v : Hit Ξ (ex P) 0 := ⟨get List.mem_cons_self,by rw [depth_ex]; omega⟩
      have w : Hit Θ (ex (ex P)) 0 := ⟨get List.mem_cons_self,by rw [depth_ex,depth_ex]; omega⟩
      have b := v.elim (p:=.mem y.succ z.succ) (done t)
      exact Force.pad ((w.elim (p:=.mem y z) b).imp (by simp only [depth,depth_ex]; omega)) (by omega)
  exact (chain read (atValue law lo) (by decide) (by decide)).grow (by decide) (by omega)

end Calc

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedTruth

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedEntry
section



/-! A graph entry is an ordered pair in one of the computed sets. Its two components retain their current names. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Decide.Graph (orderedEq changePair)
variable {w v t p a b : Fin n}

/-- Two pair decompositions at the same point recover the same fields. -/
theorem pieces (E : EqEnv Γ) (a : Pf Γ (ordered x y w) d) (b : Pf Γ (ordered A B w) h) :
    Pf Γ (.eq x A) (d+(h+496)) ∧ Pf Γ (.eq y B) (d+(h+496)) := by
  let P := ordered x y w
  let Q := ordered A B w
  have u := ((E.push P).push Q).injective (x:=x) (y:=y) (u:=A) (v:=B) (w:=w)
    (.tail _ List.mem_cons_self) List.mem_cons_self
  exact ⟨(u.1.inlineProof (extra _ b)).inlineProof a,
    (u.2.inlineProof (extra _ b)).inlineProof a⟩

theorem nested (E : EqEnv Γ) (a : Pf Γ (ordered x y p) 24)
    (b : Pf Γ (ordered A B t) 24)
    (c : Pf Γ (ordered p z w) 24) (l : Pf Γ (ordered t v w) 48) :
    Pf Γ (.eq A x) 1800 ∧ Pf Γ (.eq B y) 1800 ∧ Pf Γ (.eq z v) 1800 := by
  have h := pieces E l c
  let P := HF.Formula.eq t p
  have b' := (changePair (x:=A) (y:=B) (p:=p) (t:=t) (E.push P)
    (extra P b) (get List.mem_cons_self)).inlineProof h.1
  have u := pieces E b' a
  exact ⟨Force.pad u.1 (by decide),Force.pad u.2 (by decide),Force.pad (E.symm h.2) (by decide)⟩

theorem writeEntry (a : Absolute.Box Γ U k) (pair : Order.pairLaw n ∈ Γ)
    (law : Pf Γ (output i U A B R) 0) (low : Pf Γ (.mem x U) k)
    (ly : Pf Γ (.mem y U) k)
    (give : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ w, Pf Δ (ordered (f x) (f y) w) 0 →
        Pf Δ (payload (formula i) w (f U) (f A) (f B)) (k+1024)) :
    Pf Γ (entry R x y) (k+2048) := by
  let P := ordered x.succ y.succ 0
  have j := added P Γ
  have o : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have inside := (a.map j).pair (x:=x.succ) (y:=y.succ) (z:=0)
    (carry j low) (carry j ly) (Force.pad o (by decide))
  have law' := carry j law
  rw [outputMap] at law'
  have out := Force.ap (atValue law' inside).read (give j 0 o)
  have z : Goal (P :: Γ.map (rename Fin.succ)) (entry R.succ x.succ y.succ)
      (max 0 (max (k+33+120) (k+1024)+1)+24+12) :=
    Goal.witness 0 ((done o).leftRight (done out))
  exact Force.pad ((Order.makePairs pair x y).exE (q:=entry R x y)
    (z (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

theorem readEntry (law : Pf Γ (output i U A B R) 0) (j : Pf Γ (entry R x z) 144)
    (take : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ w, Pf Δ (ordered (f x) (f z) w) 24 →
        Hit Δ (payload (formula i) w (f U) (f A) (f B)) 144 →
        Pf Δ (.eq (f z) (f y)) d) :
    Pf Γ (.eq z y) (d+256) := by
  let P := andF (ordered x.succ z.succ 0) (.mem 0 R.succ)
  let g := added P Γ
  have l := carry g law
  rw [outputMap] at l
  have h := (Hit.mk j (of_decide_eq_true rfl)).opened
  have r := ((outputAt l 0).left.ap h.right.pf).right
  exact Force.pad (j.exE (q:=.eq z y) (take g 0 h.left.pf (r.pad (by decide)))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

theorem constReads (a : Absolute.Box Γ U k) (pair : Order.pairLaw n ∈ Γ)
    (law : Pf Γ (output .const U y B R) 0) (low : Pf Γ (.mem x U) k)
    (ly : Pf Γ (.mem y U) k) : Reads Γ R x y (k+2^16) := by
  constructor
  · refine Force.pad (writeEntry a pair law low ly ?_) (by omega)
    intro m Δ g j w o
    have z : Goal Δ (ex (ordered 0 (g y).succ w.succ)) 12 := Goal.witness (g x) (done o)
    exact Force.pad (z (of_decide_eq_true rfl)) (by omega)
  · intro m Δ g j t h
    have l := carry j law
    rw [outputMap] at l
    refine Force.pad (readEntry (d:=900) (y:=g y) l h ?_) (by omega)
    intro k Θ f e w o b
    change Hit Θ (ex (ordered 0 (f (g y)).succ w.succ)) 144 at b
    let u := added (ordered 0 (f (g y)).succ w.succ) Θ
    have p := pieces (a.eqs.map (Force.comp j (Force.comp e u)))
      (x:=(f (g x)).succ) (y:=(f t).succ) (w:=w.succ) (A:=0) (B:=(f (g y)).succ)
      (carry u o) b.opened.pf
    exact Force.pad (b.elim (p:=.eq (f t) (f (g y))) (done p.2) (of_decide_eq_true rfl)) (by decide)

end Calc
end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedEntry

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedPut
section



/-! Insert a first-projection row and lift an assignment graph over a new variable. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Prepared (shiftSlots telescope openBlock)
variable {p v t w : Fin n}
local notation "ord" => VonNeumannArithmetic.ordered

theorem putFirst (a : Pf Γ (ord y x p) 24) (b : Pf Γ (ord p y w) 0) :
    Pf Γ (payload (formula .first) w U A B) 84 := by
  let L := andF (ord (2:Fin (n+3)) 1 0) (ord 0 2 w.succ.succ.succ)
  have g : Goal Γ (ex (ex (ex L))) (max 24 0+24+12+12+12) := by
    refine Goal.witness y ?_
    simp only [L, Line.rename_ex, Line.rename_and, Order.renameOrdered]
    refine Goal.witness x ?_
    simp only [Line.rename_ex, Line.rename_and, Order.renameOrdered]
    refine Goal.witness p ?_
    simp only [Line.rename_and, Order.renameOrdered]
    exact (done a).leftRight (done b)
  have t : payload (formula .first) w U A B = ex (ex (ex L)) := by
    simp only [payload, formula, Line.rename_ex, Line.rename_and, Order.renameOrdered]
    rfl
  rw [t]
  exact g (of_decide_eq_true rfl)

theorem putLift (a : Pf Γ (ord y x p) 24) (b : Pf Γ (ord p z w) 0)
    (r : Pf Γ (entry A x z) k) :
    Pf Γ (payload (formula .lift) w U A B) (k+1024) := by
  let L := andF (ord (3:Fin (n+4)) 2 1)
    (andF (ord 1 0 w.succ.succ.succ.succ) (entry A.succ.succ.succ.succ 2 0))
  have g : Goal Γ (ex (ex (ex (ex L)))) (max 24 (max 0 k+24)+24+12+12+12+12) := by
    refine Goal.witness y ?_
    simp only [L, Line.rename_ex, Line.rename_and, Order.renameOrdered, Order.renameEntry]
    refine Goal.witness x ?_
    simp only [Line.rename_ex, Line.rename_and, Order.renameOrdered, Order.renameEntry]
    refine Goal.witness p ?_
    simp only [Line.rename_ex, Line.rename_and, Order.renameOrdered, Order.renameEntry]
    refine Goal.witness z ?_
    simp only [Line.rename_and, Order.renameOrdered, Order.renameEntry]
    exact (done a).leftRight ((done b).leftRight (done r))
  have t : payload (formula .lift) w U A B = ex (ex (ex (ex L))) := by
    simp only [payload, formula, Line.rename_ex, Line.rename_and, Order.renameOrdered, Order.renameEntry]
    rfl
  rw [t]
  exact Force.pad (g (of_decide_eq_true rfl)) (by omega)

end Calc
end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedPut

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedLift
section


/-! Insert a first-projection row and lift an assignment graph over a new variable. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Prepared (shiftSlots telescope openBlock)
variable {p v t w : Fin n}
local notation "ord" => VonNeumannArithmetic.ordered

private theorem getFirst (E : EqEnv Γ) (a : Pf Γ (ord y x p) 24)
    (b : Pf Γ (ord p t w) 24) (c : Hit Γ (payload (formula .first) w U A B) 144) :
    Pf Γ (.eq t y) 2500 := by
  let f := shiftSlots n 3
  let L := andF (ord (2:Fin (n+3)) 1 0) (ord 0 2 (f w))
  have j : Force.extend f Γ (L :: Γ.map (rename f)) := fun _ h =>
    .tail _ (List.mem_map_of_mem h)
  have j' : Hit (L :: Γ.map (rename f)) L 0 :=
    ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  have q : payload (formula .first) w U A B = telescope n 3 L := by
    simp only [payload, formula, Line.rename_ex, Line.rename_and, Order.renameOrdered, telescope]
    rfl
  rw [q] at c
  obtain ⟨eq,_,eq'⟩ := nested (E.map j) (x:=f y) (y:=f x) (p:=f p) (t:=0) (z:=f t)
    (A:=2) (B:=1) (v:=2) (w:=f w) (carry j a) j'.left.pf (carry j b)
    (Force.pad j'.right.pf (by decide))
  exact Force.pad (openBlock (m:=3) (n:=n) (v:=.eq t y) (u:=L) c.pf ((E.map j).trans eq' eq)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

private theorem atOld (E : EqEnv Γ) (r : Reads Γ A x z k)
    (eq : Pf Γ (.eq y x) 1800) (v : Pf Γ (.eq t w) 1800)
    (read : Pf Γ (entry A y w) 48) :
    Pf Γ (.eq t z) (k+4096) := by
  have k' : ∀ j, Pf Γ (.eq (three A y w j) (three A x t j)) 1805 :=
    Fin.cases (Force.pad (E.refl _) (by decide)) (Fin.cases (Force.pad eq (by decide))
      (Fin.cases (E.symm v) fun j => j.elim0))
  have swap := E.substitute (entry (0 : Fin 3) 1 2) (of_decide_eq_true rfl)
    (three A y w) (three A x t) k'
  have sm : depth (entry (0 : Fin 3) 1 2) = 24 := rfl
  rw [sm, Order.renameEntry, Order.renameEntry] at swap
  have result : Pf Γ (entry A x t) 2300 := Force.pad (Force.ap swap read) (by decide)
  let P := entry A x t
  have h := r.unique (Force.addContext Γ P) t (get List.mem_cons_self)
  exact Force.pad (h.inlineProof result) (by omega)

private theorem getLift (E : EqEnv Γ) (r : Reads Γ A x z k)
    (a : Pf Γ (ord y x p) 24) (b : Pf Γ (ord p t w) 24)
    (c : Hit Γ (payload (formula .lift) w U A B) 144) :
    Pf Γ (.eq t z) (k+4600) := by
  let f := shiftSlots n 4
  let L := andF (ord (3:Fin (n+4)) 2 1) (andF (ord 1 0 (f w)) (entry (f A) 2 0))
  have j : Force.extend f Γ (L :: Γ.map (rename f)) := fun _ h =>
    .tail _ (List.mem_map_of_mem h)
  have j' : Hit (L :: Γ.map (rename f)) L 0 :=
    ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  have q : payload (formula .lift) w U A B = telescope n 4 L := by
    simp only [payload, formula, Line.rename_ex, Line.rename_and, Order.renameOrdered, Order.renameEntry, telescope]
    rfl
  rw [q] at c
  obtain ⟨_,eq,eq'⟩ := nested (E.map j) (x:=f y) (y:=f x) (p:=f p) (t:=1) (z:=f t)
    (A:=3) (B:=2) (v:=0) (w:=f w) (carry j a) j'.left.pf (carry j b) j'.right.left.pf
  have out := atOld (E.map j) (r.map j) eq eq' j'.right.right.pf
  exact Force.pad (openBlock (m:=4) (n:=n) (v:=.eq t z) (u:=L) c.pf out
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

theorem firstReads (a : Absolute.Box Γ U k) (pair : Order.pairLaw n ∈ Γ)
    (law : Pf Γ (output .first U A B R) 0) (low : Pf Γ (.mem x U) k)
    (ly : Pf Γ (.mem y U) k) (o : Pf Γ (ord y x p) 24) :
    Reads Γ R p y (k+2^16) := by
  constructor
  · have d := a.pair ly low o
    refine Force.pad (writeEntry (a.grow (by omega : k ≤ k+33)) pair law d (Force.pad ly (by omega)) ?_) (by omega)
    intro m Δ f i w b
    exact Force.pad (putFirst (y:=f y) (x:=f x) (p:=f p) (w:=w) (carry i o) b) (by omega)
  · intro m Δ f j t hit
    have c := carry j law
    rw [outputMap] at c
    refine Force.pad (readEntry (d:=2500) (y:=f y) c hit ?_) (by omega)
    intro l Ξ g u w b v
    have jk := Force.comp j u
    exact getFirst (a.eqs.map jk) (p:=g (f p)) (x:=g (f x)) (y:=g (f y))
      (t:=g t) (w:=w) (carry jk o) b v

theorem liftReads (a : Absolute.Box Γ U k) (pair : Order.pairLaw n ∈ Γ)
    (law : Pf Γ (output .lift U A B R) 0) (low : Pf Γ (.mem x U) k)
    (ly : Pf Γ (.mem y U) k) (o : Pf Γ (ord y x p) 24)
    (lz : Pf Γ (.mem z U) k) (r : Reads Γ A x z k) :
    Reads Γ R p z (k+2^16) := by
  constructor
  · have d := a.pair ly low o
    refine Force.pad (writeEntry (a.grow (by omega : k ≤ k+33)) pair law d (Force.pad lz (by omega)) ?_) (by omega)
    intro m Δ f i w b
    exact Force.pad (putLift (y:=f y) (x:=f x) (p:=f p) (w:=w) (z:=f z)
      (carry i o) b (carry i r.hit)) (by omega)
  · intro m Δ f j t hit
    have c := carry j law
    rw [outputMap] at c
    refine Force.pad (readEntry (d:=k+4600) (y:=f z) c hit ?_) (by omega)
    intro l Ξ g u w b v
    have jk := Force.comp j u
    exact getLift (a.eqs.map jk) (r.map jk) (p:=g (f p)) (x:=g (f x)) (y:=g (f y))
      (t:=g t) (w:=w) (carry jk o) b v

end Calc
end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedLift

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedBinder
section


/-! A universally quantified truth test is read at every ordered pair of a fresh variable and the previous point. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc
variable {σ τ φ ψ : Fin r → Fin n}

def Rows (Γ : List (HF.Formula n)) (i : Basic) (U : Fin n) (σ φ : Fin r → Fin n) :=
  ∀ j, Pf Γ (output i U (σ j) (σ j) (φ j)) 0

theorem Rows.map (t : Rows Γ i U σ φ) (a : Force.extend f Γ Δ) :
    Rows Δ i (f U) (f ∘ σ) (f ∘ φ) := by
  intro j
  have u := carry a (t j)
  rw [outputMap] at u
  exact u

theorem vector (a : Scope Γ e H U V h) (i : Basic)
    (links : ∀ j, Pf Γ (entry e (σ j) (τ j)) h)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ φ ψ : Fin r → Fin m, (∀ j, Pf Δ (entry (f e) (φ j) (ψ j)) h) →
        Rows Δ i (f U) (f ∘ σ) φ → Rows Δ i (f V) (f ∘ τ) ψ →
        Pf Δ .bot d) :
    Pf Γ .bot (max h d + r*2^20) := by
  induction r generalizing n with
  | zero =>
    have keep : Force.extend id Γ Γ := Atoms.EqLogic.keep fun _ a => a
    exact Force.pad (body keep Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0)) (by omega)
  | succ r ih =>
    refine Force.pad (withSet (d:=max h d+r*2^20) a i (links 0) (links 0) ?_) (by omega)
    intro m Δ f j R R' edge l t
    refine ih (σ:=f ∘ σ ∘ Fin.succ) (τ:=f ∘ τ ∘ Fin.succ) (a.map j)
      (fun y => carry j (links y.succ)) ?_
    intro o Ξ g v X Y k l' t'
    have u := carry v l
    have w := carry v t
    rw [outputMap] at u w
    exact body (Force.comp j v) (Fin.cases (g R) X) (Fin.cases (g R') Y)
      (Fin.cases (carry v edge) k) (Fin.cases u l') (Fin.cases w t')

private theorem sameDirection {M P Q : HF.Formula (n+1)}
    (a : Pf (M :: Γ.map (rename Fin.succ)) (P.imp Q) h)
    (guard : depth M = 0) (l : depth P ≤ k) (r : depth Q ≤ k) (sm : k ≤ 2^240) :
    Pf Γ ((HF.Formula.all (M.imp P)).imp (.all (M.imp Q))) (h+16) := by
  let H := HF.Formula.all (M.imp P)
  let Ξ := M :: (H :: Γ).map (rename Fin.succ)
  have j : ∀ u ∈ M :: Γ.map (rename Fin.succ), u ∈ Ξ := by
    intro u i
    rcases List.mem_cons.mp i with rfl|i
    · exact List.mem_cons_self
    exact .tail _ (.tail _ i)
  have t : Pf (H :: Γ) H 0 := get List.mem_cons_self
  have b : Pf Ξ (M.imp P) 2 := by
    apply (t.fresh.weaken (Θ:=Ξ) (fun _ l => .tail _ l)).enlarge _ le_rfl
    simp only [price,K,depth,guard]; omega
  have act := Force.ap (a.weaken j) (Force.ap b (get (d:=0) List.mem_cons_self))
  apply act.impI.allI.impI.enlarge
  · simp only [price,K,depth,H,guard]; omega
  · omega

theorem sameGuard {M P Q : HF.Formula (n+1)}
    (a : Reading (M :: Γ.map (rename Fin.succ)) P Q k h)
    (guard : depth M = 0) (sm : k ≤ 2^240) :
    Reading Γ (.all (M.imp P)) (.all (M.imp Q)) (k+2) (h+16) := by
  have l := a.left
  have r := a.right
  exact ⟨by simp only [depth,guard]; omega,by simp only [depth,guard]; omega,
    sameDirection a.read guard l r sm, sameDirection a.write guard r l sm⟩

def point (x y A : Fin n) := ex (andF (ordered y.succ x.succ 0) (.mem 0 A.succ))

theorem throughPair (pair : Order.pairLaw n ∈ Γ)
    (sm : depth P ≤ k) (lo : 128 ≤ k) (hi : k ≤ 2^240)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ p, Pf Δ (ordered (f y) (f x) p) 24 →
        Reading Δ (rename f P) (.mem p (f A)) k h) :
    Reading Γ P (point x y A) k (h+512) := by
  let M := ordered y.succ x.succ 0
  let W := andF M (.mem 0 A.succ)
  have b : depth (point x y A) ≤ 128 := of_decide_eq_true rfl
  refine ⟨sm,b.trans lo,?_,?_⟩
  · let j := Force.comp (Force.addContext Γ P) (Order.added M (P :: Γ))
    have t := body j 0 (get List.mem_cons_self)
    have a := Force.ap t.read (carry (Order.added M (P :: Γ))
      (get (u:=P) (d:=0) List.mem_cons_self))
    have row : Goal (M :: (P :: Γ).map (rename Fin.succ))
        (entry A.succ y.succ x.succ) (max 0 (max h 0+1)+24+12) :=
      Goal.witness 0 ((done (get (d:=0) List.mem_cons_self)).leftRight (done a))
    have p := (Order.makePairs (List.mem_cons_of_mem P pair) y x).exE (q:=point x y A)
      (row (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    apply p.impI.enlarge _ (by omega)
    simp only [price,K,depth]; omega
  · let j := Force.comp (Force.addContext Γ (point x y A))
      (Order.added W (point x y A :: Γ))
    have u : Hit (W :: (point x y A :: Γ).map (rename Fin.succ)) W 0 :=
      ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
    have t := body j 0 u.left.pf
    have orig : Pf (point x y A :: Γ) (ex W) 0 := get List.mem_cons_self
    have p := orig.exE (q:=P) (Force.ap t.write u.right.pf)
      (of_decide_eq_true rfl) (by simp only [price,K]; omega)
    apply p.impI.enlarge _ (by omega)
    simp only [price,K,depth]; omega

end Calc
end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedBinder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedEvaluate
section





/-! Pointwise evaluation of all constructors, including an arbitrary binder over either box. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc

open Q5Bounds.Frontend.SetProof.Order (added extra)

variable {φ ψ σ τ : Fin r → Fin n} {a b : HF.Formula r}
    {t : HF.Formula (r+1)} {χ : Fin (r+1) → Fin n}

theorem Truth.bot (law : Pf Γ (output .bot U A B R) 0) :
    Truth Γ U φ .bot R := by
  intro m k Δ f j box pair x σ low inside rd
  have c := carry j law
  rw [outputMap] at c
  exact (atValue c low).grow (by rw [depth]) (by rw [depth]; omega)

theorem Truth.eq {u v : Fin r} (law : Pf Γ (output .eq U (φ u) (φ v) R) 0) :
    Truth Γ U φ (.eq u v) R := by
  intro m k Δ f j box pair x σ low inside rd
  have c := carry j law
  rw [outputMap] at c
  exact (eqValue box c low (rd u) (rd v)).grow (by rw [depth]) (by rw [depth]; omega)

theorem Truth.mem {u v : Fin r} (law : Pf Γ (output .mem U (φ u) (φ v) R) 0) :
    Truth Γ U φ (.mem u v) R := by
  intro m k Δ f j box pair x σ low inside rd
  have c := carry j law
  rw [outputMap] at c
  exact (memValue box c low (rd u) (rd v)).grow (by rw [depth]) (by rw [depth]; omega)

theorem Truth.imp (l : Truth Γ U φ a A) (r : Truth Γ U φ b B)
    (sm : depth (a.imp b) ≤ 1024) (law : Pf Γ (output .imp U A B R) 0) :
    Truth Γ U φ (a.imp b) R := by
  intro m k Δ f j box pair x σ low inside rd
  rw [depth] at sm
  let s := max (depth a) (depth b)
  have p := (l j box pair x σ low inside rd).grow (b:=128+2*s) (d:=k+2^18*(s+1))
    (by unfold s; omega) (by unfold s; omega)
  have q := (r j box pair x σ low inside rd).grow (b:=128+2*s) (d:=k+2^18*(s+1))
    (by unfold s; omega) (by unfold s; omega)
  have c := carry j law
  rw [outputMap] at c
  have t := chain (p.imp q (by unfold s; omega)) (atValue c low)
    (by unfold s; omega) (by decide)
  rw [rel,depth]
  exact t.grow (by unfold s; omega) (by unfold s; omega)

private theorem under {y : Fin n} (child : Truth Γ U χ t A) (sm : depth t ≤ 1024)
    (fst : Pf Γ (output .first U U U (χ 0)) 0)
    (ext : Rows Γ .lift U φ (χ ∘ Fin.succ)) (box : Absolute.Box Γ U k)
    (pair : Order.pairLaw n ∈ Γ) (low : Pf Γ (.mem x U) k)
    (inside : ∀ j, Pf Γ (.mem (σ j) U) k) (rd : ∀ j, Reads Γ (φ j) x (σ j) k)
    (ly : Pf Γ (.mem y U) k) :
    Reading Γ (rel t U (Fin.cases y σ)) (point x y A) (128+2*depth t)
      ((k+2^16)+2^18*(depth t+1)+512) := by
  refine throughPair pair ((Measure.relDepth ..).trans (by omega)) (by omega) (by omega) ?_
  intro m Δ f j p o
  rw [relMap]
  have atPair := (box.map j).pair (x:=f y) (y:=f x) (z:=p) (carry j ly) (carry j low) o
  refine child (k:=k+2^16) j ((box.map j).grow (by omega)) (j _ pair)
    p (f ∘ Fin.cases y σ) (Force.pad atPair (by omega)) ?_ ?_
  · intro i
    refine Fin.cases ?_ (fun v => ?_) i
    · exact Force.pad (carry j ly) (by omega)
    · exact Force.pad (carry j (inside v)) (by omega)
  · intro i
    refine Fin.cases ?_ (fun v => ?_) i
    · have u := carry j fst
      rw [outputMap] at u
      exact firstReads (box.map j) (j _ pair) u (carry j low) (carry j ly) o
    · exact liftReads (box.map j) (j _ pair) ((ext.map j) v) (carry j low)
        (carry j ly) o (carry j (inside v)) ((rd v).map j)

theorem Truth.all (child : Truth Γ U χ t A) (sm : depth t ≤ 1024)
    (fst : Pf Γ (output .first U U U (χ 0)) 0)
    (ext : Rows Γ .lift U φ (χ ∘ Fin.succ)) (law : Pf Γ (output .all U A A R) 0) :
    Truth Γ U φ (.all t) R := by
  intro m k Δ f j box pair x σ low inside rd
  let M := HF.Formula.mem 0 (f U).succ
  let v := added M Δ
  let g := Force.comp j v
  have l := carry j law
  rw [outputMap] at l
  have b := carry g fst
  rw [outputMap] at b
  have next := under (φ:=(Fin.succ ∘ f) ∘ φ) (σ:=Fin.succ ∘ σ)
    (x:=x.succ) (y:=0) (child.map g) sm b (ext.map g)
    (box.map v) (v _ pair) (carry v low) (fun z => carry v (inside z))
    (fun z => (rd z).map v) (get List.mem_cons_self)
  have w := sameGuard next rfl (by omega)
  have tr := chain w (atValue l low) (by omega) (by decide)
  rw [depth]
  exact tr.grow (by omega) (by omega)

private theorem buildFor (a : HF.Formula r) :
    ∀ {n d h} {Γ : List (HF.Formula n)} {e H U V},
      Scope Γ e H U V h → ∀ {φ ψ : Fin r → Fin n},
      depth a ≤ 1024 → r + depth a ≤ 2048 →
      (∀ j, Pf Γ (entry e (φ j) (ψ j)) h) →
      (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
        ∀ R R', Pf Δ (entry (f e) R R') h →
          Truth Δ (f U) (f ∘ φ) a R → Truth Δ (f V) (f ∘ ψ) a R' →
          Pf Δ .bot d) →
      Pf Γ .bot (max h d + mass a * 2^34) := by
  induction a with
  | bot =>
    intro n d h Γ e H U V a φ ψ _ _ _ body
    refine Force.pad (withSet (d:=d) a .bot a.linked a.linked ?_) (by rw [mass]; omega)
    intro m Δ f j R R' l p q
    exact body j R R' l (Truth.bot p) (Truth.bot q)
  | eq u v =>
    intro n d h Γ e H U V a φ ψ _ _ links body
    refine Force.pad (withSet (d:=d) a .eq (links u) (links v) ?_) (by rw [mass]; omega)
    intro m Δ f j R R' l p q
    exact body j R R' l (Truth.eq (φ:=f ∘ φ) (u:=u) (v:=v) p)
      (Truth.eq (φ:=f ∘ ψ) (u:=u) (v:=v) q)
  | mem u v =>
    intro n d h Γ e H U V a φ ψ _ _ links body
    refine Force.pad (withSet (d:=d) a .mem (links u) (links v) ?_) (by rw [mass]; omega)
    intro m Δ f j R R' l p q
    exact body j R R' l (Truth.mem (φ:=f ∘ φ) (u:=u) (v:=v) p)
      (Truth.mem (φ:=f ∘ ψ) (u:=u) (v:=v) q)
  | imp l r ih jh =>
    intro n d h Γ e H U V a φ ψ sm bound links body
    have small := sm
    rw [depth] at sm bound
    refine Force.pad (ih (d:=max h d + 2^20 + mass r * 2^34) a
      (by omega) (by omega) links ?_) (by rw [mass]; omega)
    intro m Δ f j X X' left s t
    refine Force.pad (jh (d:=max h d + 2^20) (a.map j) (φ:=f ∘ φ) (ψ:=f ∘ ψ)
      (by omega) (by omega) (fun z => carry j (links z)) ?_) (by omega)
    intro m' Ξ g u Y Y' right w z
    refine withSet (a.map (Force.comp j u)) .imp (carry u left) right ?_
    intro m'' Λ k v R R' link p q
    exact body (Force.comp j (Force.comp u v)) R R' link
      (Truth.imp (s.map (Force.comp u v)) (w.map v) small p)
      (Truth.imp (t.map (Force.comp u v)) (z.map v) small q)
  | @all r l ih =>
    intro n d h Γ e H U V a φ ψ sm bound links body
    rw [depth] at sm bound
    refine Force.pad (withSet (d:=max h d + 2^20 + mass l * 2^34 + r*2^20)
      a .first a.linked a.linked ?_) (by rw [mass]; omega)
    intro m Δ f j X X' first s s'
    refine Force.pad (vector (d:=max h d + 2^20 + mass l * 2^34) (a.map j) .lift
      (σ:=f ∘ φ) (τ:=f ∘ ψ) (fun z => carry j (links z)) ?_) (by omega)
    intro m' Ξ g u Y Y' lift t t'
    refine Force.pad (ih (d:=max h d + 2^20) (a.map (Force.comp j u))
      (φ:=Fin.cases (g X) Y) (ψ:=Fin.cases (g X') Y')
      (by omega) (by omega) (Fin.cases (carry u first) lift) ?_) (by omega)
    intro m'' Λ k v L L' edge child child'
    refine withSet (a.map (Force.comp j (Force.comp u v))) .all edge edge ?_
    intro m₃ Θ k' w R R' link p q
    have o := Force.comp v w
    have i := Force.comp u o
    have b := carry i s
    have b' := carry i s'
    rw [outputMap] at b b'
    exact body (Force.comp j i) R R' link
      (Truth.all (child.map w) (by omega) b (t.map o) p)
      (Truth.all (child'.map w) (by omega) b' (t'.map o) q)

theorem build : Build := by
  intro n m d h Γ e H U V a t
  exact buildFor (d:=d) t a

end Calc
end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedEvaluate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedApply
section




/-! Apply the two truth sets to the linked assignment of constant graphs. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc

private theorem readConstants {φ σ : Fin r → Fin n} {a : HF.Formula r}
    (b : Absolute.Box Γ U h) (pair : Order.pairLaw n ∈ Γ)
    (l : ∀ j, Pf Γ (.mem (σ j) U) (h+74))
    (rows : Rows Γ .const U σ φ) (t : Truth Γ U φ a R)
    (pt : Fin r) (small : depth a ≤ 1024) :
    Reading Γ (rel a U σ) (.mem (σ pt) R) 2200 (h+2^80) := by
  have c := b.grow (d:=h+74) (by omega)
  have rd (j) := constReads c pair (rows j) (l pt) (l j)
  have u := t (k:=h+74+2^16) (Force.sameContext Γ) (c.grow (by omega)) pair (σ pt) σ
    (Force.pad (l pt) (by omega)) (fun j => Force.pad (l j) (by omega)) rd
  exact u.grow (by omega) (by omega)

theorem runFrom (b : Build) : PointTransfer := by
  intro n r d h Γ e H U V a A pt small rr size σ τ lo links body
  have pay : 560 ≤ h := le_trans (by decide) a.tags.paid
  have live (j) : Pf Γ (.mem (τ j) V) (h+74) :=
    Force.pad (a.tags.graph.member (links j) a.linked (lo j)) (by omega)
  refine Force.pad (vector (d:=max h d + mass A * 2^34) a .const links ?_) (by omega)
  intro m Δ f j φ ψ link l v
  refine b (d:=d) (φ:=φ) (ψ:=ψ) (a.map j) A small (by omega) link ?_
  intro k Ξ g i R R' t x y
  have ji := Force.comp j i
  have scope := a.map ji
  refine body ji R R' t ?_ ?_
  · rw [relMap]
    exact readConstants scope.left scope.tags.pair (fun u => Force.pad (carry ji (lo u)) (by omega))
      (l.map i) x pt small
  · rw [relMap]
    exact readConstants scope.right scope.tags.pair (fun u => carry ji (live u))
      (v.map i) y pt small

end Calc
end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedApply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedTransfer
section



/-! A realizer for the paired truth-set construction on arbitrary linked boxes. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

theorem Calc.run : Calc.PointTransfer := Calc.runFrom Calc.build
end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedTransfer
