import YarnI3.Theory
import F1PA.InternalOmega

/-! Agreement of the compiled primitive recursive formulas with their Lean
values on standard inputs, even in a nonstandard model of set theory. -/
namespace YarnI3
open F1PA.Sets
noncomputable section
set_option maxHeartbeats 2000000
variable {X : Type} (A : World X)

def numeral (n : Nat) := (A.numeral n).val

theorem numeral_zero : F1PA.Sets.Empty A.rel (numeral A 0) := A.zero_ok
theorem numeral_succ (n) : Succ A.rel (numeral A n) (numeral A (n+1)) :=
  A.next_ok _
theorem numeral_nat (n) : NatSet A.rel (numeral A n) := A.nat _
theorem numeral_mem {m n} (h : m < n) : A.rel (numeral A m) (numeral A n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|l
    · exact (numeral_succ A _).self
    exact (numeral_succ A _).sub _ (ih l)

theorem numeral_inj {m n} (e : numeral A m = numeral A n) : m = n := by
  rcases Nat.lt_trichotomy m n with l|l|l
  · have k := numeral_mem A l
    rw [e] at k
    exact (no_self A.U _ k).elim
  · exact l
  have k := numeral_mem A l
  rw [e] at k
  exact (no_self A.U _ k).elim

theorem num_empty {n} : F1PA.Sets.Empty A.rel (numeral A n) ↔ n = 0 :=
  ⟨fun h => numeral_inj A (h.unique A.U (numeral_zero A)),fun e => e.symm ▸ numeral_zero A⟩

theorem iterate_standard {B : X → Prop} {F : X → X → X → Prop} (u : Nat → Nat)
    (h0 : ∀ z, B z ↔ z = numeral A (u 0))
    (hs : ∀ i z, F (numeral A i) (numeral A (u i)) z ↔ z = numeral A (u (i+1))) (n) (a : X) :
    Iterate A.rel B F (numeral A n) a ↔ a = numeral A (u n) := by
  constructor
  · rintro ⟨d,f,o,_,fn,empty,⟨z,b,at0⟩,endAt,run⟩
    have e := empty.unique A.U (numeral_zero A)
    have g := (h0 z).mp b
    rw [e,g] at at0
    have all (i : Nat) (l : i ≤ n) : At A.rel f (numeral A i) (numeral A (u i)) := by
      induction i with
      | zero => exact at0
      | succ i ih =>
        obtain ⟨j,x,y,p,q,r,k⟩ := run _ (numeral_mem A l)
        have eq := fn.unique q (ih (by omega))
        rw [eq] at k
        rwa [p.unique A.U (numeral_succ A i),(hs i _).mp k] at r
    exact fn.unique endAt (all _ (Nat.le_refl _))
  rintro rfl
  induction n with
  | zero =>
    obtain ⟨f,hf,t⟩ := singleton_map A.U (numeral_zero A) (numeral_succ A 0) (numeral A (u 0))
    exact ⟨_,_,_,numeral_succ A 0,hf,numeral_zero A,⟨_,(h0 _).mpr rfl,t⟩,
      t,fun _ k => (numeral_zero A _ k).elim⟩
  | succ n ih =>
    obtain ⟨d,f,o,p,q,empty,⟨z,b,fz⟩,fa,run⟩ := ih
    have e := p.unique A.U (numeral_succ A n)
    subst d
    obtain ⟨g,hg,gb,keep⟩ := q.extend A.U (numeral_succ A (n+1)) (numeral A (u (n+1)))
    refine ⟨_,_,_,numeral_succ A _,hg,empty,⟨_,b,keep _ _ fz⟩,gb,?_⟩
    intro i l
    rcases (numeral_succ A n i).mp l with l|rfl
    · obtain ⟨j,x,y,m,k,t,h⟩ := run _ l
      exact ⟨_,_,_,m,keep _ _ k,keep _ _ t,h⟩
    exact ⟨_,_,_,numeral_succ A n,keep _ _ fa,gb,(hs n _).mpr rfl⟩

theorem numeral_cons {n} (x : Fin n → Nat) (a : Nat) :
    (fun j => numeral A (cons a x j)) = cons (numeral A a) (fun j => numeral A (x j)) := by
  funext j
  cases j using Fin.cases <;> rfl

theorem graph_standard {n : Nat} (p : PR n) (x : Fin n → Nat) (a : X) :
    p.Graph A.rel (fun j => numeral A (x j)) a ↔ a = numeral A (p.eval x) := by
  induction p generalizing a with
  | zero =>
    exact ⟨fun h => F1PA.Sets.Empty.unique A.U h (numeral_zero A),
      fun e => e.symm ▸ (show F1PA.Sets.Empty A.rel (numeral A (PR.zero.eval x)) from numeral_zero A)⟩
  | arg => exact eq_comm
  | succ p ih =>
    rw [PR.Graph,PR.eval]
    constructor
    · rintro ⟨y,h,k⟩
      rw [(ih _ _).mp h] at k
      exact k.unique A.U (numeral_succ A _)
    rintro rfl
    exact ⟨_,(ih _ _).mpr rfl,numeral_succ A _⟩
  | loop p z f hp hz hf =>
    rw [PR.Graph,PR.eval]
    let u := Nat.rec (motive := fun _ => Nat) (z.eval x)
      (fun j y => f.eval (cons j (cons y x)))
    have st (j : Nat) (y : X) : f.Graph A.rel
        (cons (numeral A j) (cons (numeral A (u j)) (fun k => numeral A (x k)))) y ↔
        y = numeral A (u (j+1)) := by
      have e := hf (cons j (cons (u j) x)) y
      rw [numeral_cons,numeral_cons] at e
      exact e
    simp only [hp,exists_eq_left]
    exact iterate_standard A u (hz x) st (p.eval x) a

theorem accept_standard {n : Nat} (p : PR n) (x : Fin n → Nat) :
    p.Accepts A.rel (fun j => numeral A (x j)) ↔ p.eval x = 0 := by
  unfold PR.Accepts
  simp only [graph_standard,exists_eq_right,num_empty]

namespace Presentation
variable (D : YarnI3.Presentation)
theorem dom_standard (x : Nat) : D.Dom A.rel (numeral A x) ↔ D.member x := by
  have h := accept_standard A D.domain (cons x Fin.elim0)
  rw [numeral_cons, show (fun j : Fin 0 => numeral A (Fin.elim0 j)) = Fin.elim0 from
    funext fun i => Fin.elim0 i] at h
  exact ⟨fun p => h.mp p.2,fun p => ⟨numeral_nat A _,h.mpr p⟩⟩

theorem less_standard (x y : Nat) :
    D.Less A.rel (numeral A x) (numeral A y) ↔ D.before x y := by
  have h := accept_standard A D.compare (cons x (cons y Fin.elim0))
  rw [numeral_cons,numeral_cons,show (fun j : Fin 0 => numeral A (Fin.elim0 j)) = Fin.elim0 from
    funext fun i => Fin.elim0 i] at h
  exact h

theorem linear_standard (h : D.LinearIn A.rel) : Linear D.lt := by
  have mem (x : D.Elem) := (dom_standard A D _).mpr x.property
  constructor
  · exact fun x l => h.1 _ (mem x) ((less_standard A D _ _).mpr l)
  · intro x y z p q
    exact (less_standard A D _ _).mp (h.2.2 _ _ _ (mem x) (mem y) (mem z)
      ((less_standard A D _ _).mpr p) ((less_standard A D _ _).mpr q))
  intro x y
  exact (h.2.1 _ _ (mem x) (mem y)).imp (less_standard A D _ _).mp
    (Or.imp (fun e => Subtype.ext (numeral_inj A e)) (less_standard A D _ _).mp)

end Presentation

/-- For each external real a witness model can be chosen separately.
The set f must code all of the real and w must have no extra elements. -/
structure RealModel (g : Nat → Nat) where
  X : Type
  world : World X
  zf : LTF.B.Satisfies world.rel .zf
  choice : ChoiceIn world.rel
  large : I3 world.rel
  standard : ∀ x, world.rel x world.w → ∃ i, x = numeral world i
  f : X
  maps : Maps world.rel f world.w world.w
  read : ∀ i, At world.rel f (numeral world i) (numeral world (g i))

def RealModels : Prop := ∀ g, Nonempty (RealModel g)

theorem real_sound (models : RealModels) (D : YarnI3.Presentation) {d} (p : D.Proves d) :
    D.sound := by
  obtain ⟨M⟩ := models (fun _ => 0)
  refine ⟨Presentation.linear_standard M.world D
    (D.proof_sound p M.zf M.choice M.large).1,wf_by_chains ?_⟩
  intro f l
  obtain ⟨N⟩ := models (fun i => (f i).val)
  have k := D.proof_sound p N.zf N.choice N.large
  apply k.2
  refine ⟨_,_,N.world.W,N.maps,?_⟩
  intro j hj
  obtain ⟨i,rfl⟩ := N.standard j hj
  exact ⟨_,_,_,numeral_succ N.world i,N.read i,N.read (i+1),
    (Presentation.dom_standard N.world D _).mpr (f i).property,
    (Presentation.dom_standard N.world D _).mpr (f (i+1)).property,
    (Presentation.less_standard N.world D _ _).mpr (l i)⟩

end
end YarnI3
