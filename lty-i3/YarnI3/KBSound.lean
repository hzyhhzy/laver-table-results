import YarnI3.KBExternal

/-! The two restricted families of well-order assertions are necessary and sufficient for existence of the first yarn as an ordinal. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Bounded.KB
open YarnI3.Dyadic
open LTF.A.Model (pair num lt)
open scoped LTF.HUGE.Finite
variable {m i b e j c d u v w : Nat} {H : Periods}

open F1PA.Machine (first_iff_valuation)

theorem stop_external (well : WellFounded (yarn H).lt)
    {P : Nat → Nat → Nat → Prop} (h : Upper.Continuing P m) : False := by
  obtain ⟨⟨b,e,_,s⟩,step⟩ := h
  let L := fun x d => ∃ i b, P i b d ∧ (yarn H).pt i b = x
  obtain ⟨x,hx,low⟩ := least well (fun x => ∃ d, L x d) ⟨_,e,0,b,s,rfl⟩
  obtain ⟨f,⟨i,c,t,rfl⟩,min⟩ := least Nat.lt_wfRel.wf (L x) hx
  obtain ⟨a,d,u,g,hit,r⟩ := step i c f t
  have q : row H i c = g := row_unique H (first_iff_valuation.mp hit)
  have w : (yarn H).pt i c = (yarn H).pt (i+1) g :=
    ((yarn H).step_eq i c).trans (congrArg ((yarn H).pt (i+1)) q)
  rcases r with r|⟨rfl,k⟩
  · apply low _ _ ⟨d,i+1,a,u,rfl⟩
    rw [w,(yarn H).at_lt]
    exact r
  exact min d k ⟨i+1,a,u,w.symm⟩

theorem linear_external (p : Node m u) (q : Node m v) :
    Less u v ∨ u = v ∨ Less v u := by
  by_cases e : Same u v
  · rcases Nat.lt_trichotomy u v with l|g|l
    · exact .inl (.inr ⟨e.prefix _,l⟩)
    · exact .inr (.inl g)
    exact .inr (.inr (.inr ⟨(e.prefix _).symm,l⟩))
  have h := Classical.not_forall.mp e
  obtain ⟨j,a,b⟩ := least Nat.lt_wfRel.wf (fun i => ¬ Equal u v i) h
  exact compare_of_prefix p q (fun _ k => Classical.byContradiction (b _ k)) a

theorem words_external (well : WellFounded (yarn H).lt) (m : Nat) : (wordOrder m).sound := by
  have node (x : (wordOrder m).Elem) := word_domain.mp x.property
  constructor
  · refine ⟨fun x h => Less.irrefl (word_less.mp h),?_,?_⟩
    · exact fun {x y z} a b => word_less.mpr
        (Less.trans (node x) (node y) (node z) (word_less.mp a) (word_less.mp b))
    exact fun x y => (linear_external (node x) (node y)).imp word_less.mpr
      (Or.imp Subtype.ext word_less.mpr)
  apply wf_by_chains
  intro f a
  let D := fun x => ∃ i, (f i).val = x
  have sub : ∀ x, D x → Node m x := fun _ ⟨i,h⟩ => h ▸ node (f i)
  have bad : External.Bad D (f 0).val 0 := by
    refine ⟨⟨0,rfl⟩,?_⟩
    rintro x ⟨⟨i,rfl⟩,_⟩
    exact ⟨_,⟨⟨i+1,rfl⟩,fun j l => (Nat.not_lt_zero j l).elim⟩,word_less.mp (a i)⟩
  exact stop_external well (External.continuing sub bad)

theorem search_external (H : Periods) (b : Nat) : (searchOrder b).sound := by
  obtain ⟨z,h⟩ := reverse_bounded (first_hit H 0 b)
  have bound (x : (searchOrder b).Elem) : x.val < z :=
    h x.val ((ok_search b _).mp ((member ..).mp x.property))
  have edge (x y : (searchOrder b).Elem) :
      (searchOrder b).lt x y ↔ y.val < x.val := before ..
  constructor
  · exact ⟨fun x p => Nat.lt_irrefl _ ((edge ..).mp p),
      fun p q => (edge ..).mpr (Nat.lt_trans ((edge ..).mp q) ((edge ..).mp p)),
      fun x y => (Nat.lt_trichotomy y.val x.val).imp (edge ..).mpr
        (Or.imp (fun e => Subtype.ext e.symm) (edge ..).mpr)⟩
  apply wf_pull Nat.lt_wfRel.wf (fun x => z - x.val)
  intro x y e
  have p := (edge ..).mp e
  have a := bound x
  change z - x.val < z - y.val
  omega

theorem tests_iff : Traces.Tests ↔ ∃ H : Periods, WellFounded (yarn H).lt := by
  refine ⟨Traces.Tests.existence,?_⟩
  rintro ⟨H,h⟩
  exact ⟨search_external H,fun _ => words_external h _⟩

end Bounded.KB

end
end YarnI3
