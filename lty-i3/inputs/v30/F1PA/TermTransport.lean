import F1PA.LocalArithmetic
/-! The two temporary addresses of a binary operation lie strictly
above the result, which is outside the input prefix. -/
namespace F1PA.Reading.Transport
open LTF.A.Model F1PA.Reading.Matrix
open LTF.A.Model.Sequence (Prov tag)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e f g h i j k l m n p q r s t u v w x y z : M}
variable {D : Diagram M} {A : Agenda M} {T : Trials M} {H : A.Feasible T}

namespace Chart
variable {C : Chart D} (R : C.Arithmetic H)


def assign₂ (a i x y : M) := Store.write (Store.write a i x) (S i) y
theorem apart (e : lt i j) : i ≠ j := by
  rintro rfl
  exact lt_irrefl _ e

@[simp] theorem first (a i x y : M) : Store.read (assign₂ a i x y) i = x := by
  rw [assign₂,Store.keep _ _ _ _ (apart (lt_succ_self _)),Store.top]

@[simp] theorem second (a i x y : M) : Store.read (assign₂ a i x y) (S i) = y := by
  rw [assign₂,Store.top]

theorem before (a z x y : M) : Store.read (assign₂ a (S z) x y) z = Store.read a z := by
  rw [assign₂,Store.keep _ _ _ _ (apart (lt_trans (lt_succ_self _) (lt_succ_self _))),
    Store.keep _ _ _ _ (apart (lt_succ_self _))]

theorem init₂ (e : Initial h a b) (k : le h i) (x y : M) : Initial h a (assign₂ b i x y) :=
  (e.set i x k).set (S i) y (.inl (lt_of_le_of_lt k (lt_succ_self _)))

theorem variable_out (r : S (add i j) = h) :
    C.Out h (node 0 i (num 0)) z (ZCode.eq z j) H := by
  have ij : h = add i (S j) := by rw [add_succ,r]
  have ji : h = add j (S i) := by rw [add_succ,add_comm,r]
  have k : lt j h := lt_iff_add.mpr ⟨i,ji⟩
  constructor
  · intro s v
    obtain ⟨x,t⟩ := v i (lt_iff_add.mpr ⟨j,ij⟩)
    exact ⟨_,Term.var t⟩
  intro a g
  refine ⟨_,g j k,?_,Persists.pure ?_⟩
  · intro b v
    rw [C.eqn,v _ k]
  intro w s u
  obtain ⟨x,l,q⟩ := u.2 j i ji
  unfold assignments at l
  rw [l]
  exact Term.var q

include R in
theorem zero_out : C.Out h Internal.z z (ZCode.empty z) H := by
  obtain ⟨v,u,j,k⟩ := R.zero
  refine ⟨fun s _ => ⟨_,Term.zero s⟩,fun a _ => ⟨_,u,fun b _ => k b z,j.map ?_⟩⟩
  intro w l s _
  rw [l]
  exact Term.zero s

include R in
theorem succ_out (k : le h z) (o : C.Out h t (S z) f H) :
    C.Out h (Internal.suc t) z (ZCode.ex (S z) (ZCode.conj f (ZCode.succ z))) H := by
  constructor
  · intro s g
    obtain ⟨_,u⟩ := o.1 s g
    exact ⟨_,u.succ⟩
  intro a g
  obtain ⟨x,nx,e,v⟩ := o.2 a g
  obtain ⟨y,ny,r,p⟩ := R.step x nx
  refine ⟨y,ny,?_,(v.both r).map ?_⟩
  · intro b u
    rw [C.ex]
    have j := fun t => e _ (u.set (S z) t (.inl (lt_of_le_of_lt k (lt_succ_self _))))
    constructor
    · rintro ⟨t,l⟩
      obtain ⟨m,w⟩ := (conj ..).mp l
      have q := (p _ z ((j t).mp m)).mp w
      rwa [Store.keep _ _ _ _ (apart (lt_succ_self _))] at q
    intro w
    have r : D.same.r (Store.read (Store.write b (S z) x) (S z)) x := by
      rw [Store.top]; exact D.same.refl _
    refine ⟨x,(conj ..).mpr ⟨(j _).mpr r,(p _ _ r).mpr ?_⟩⟩
    rwa [Store.keep _ _ _ _ (apart (lt_succ_self _))]
  rintro w ⟨l,d⟩ s u
  rw [d]
  exact (l _ u).succ

end Chart

end
end F1PA.Reading.Transport

