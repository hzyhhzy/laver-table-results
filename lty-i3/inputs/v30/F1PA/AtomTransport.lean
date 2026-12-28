import F1PA.BinaryTransport
/-! Equality and order are read on a common trial. Simultaneously
establish that the bounded evaluators give definite answers on every
stack with enough slots. -/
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


include C in
theorem atom_test {P : M → M → Prop} (x y : M)
    (l : ∀ b, Initial h a b → (D.test f b ↔ D.same.r (Store.read b h) x))
    (r : ∀ b, Initial h a b → (D.test g b ↔ D.same.r (Store.read b (S h)) y))
    (test : ∀ b, D.test p b ↔ P (Store.read b h) (Store.read b (S h)))
    (con : ∀ i j, D.same.r i x → D.same.r j y → (P i j ↔ P x y)) :
    D.test (Tr.atom h f g p) a ↔ P x y := by
  have e := init₂ (Initial.refl h a) (le_refl h)
  rw [Tr.atom,C.ex]
  constructor
  · rintro ⟨X,u⟩
    obtain ⟨Y,m⟩ := (C.ex ..).mp u
    obtain ⟨s,k⟩ := (conj ..).mp m
    obtain ⟨t,v⟩ := (conj ..).mp k
    exact (con _ _ ((l _ (e X Y)).mp s) ((r _ (e X Y)).mp t)).mp ((test _).mp v)
  intro m
  refine ⟨x,(C.ex ..).mpr ⟨y,(conj ..).mpr ⟨(l _ (e x y)).mpr ?_,
    (conj ..).mpr ⟨(r _ (e x y)).mpr ?_,(test (assign₂ a h x y)).mpr ?_⟩⟩⟩⟩
  · rw [first]; exact D.same.refl _
  · rw [second]; exact D.same.refl _
  rwa [first,second]

include R in
theorem comparison (l : C.Out h u h f H) (r : C.Out h v (S h) g H)
    (form : (p = node 6 u v ∧ q = Tr.atom h f g (ZCode.eq h (S h))) ∨
      (p = node 7 u v ∧ q = Tr.atom h f g (ZCode.mem h (S h)))) :
    C.Correct h p q H := by
  constructor
  · intro s b
    obtain ⟨_,d⟩ := l.1 s b
    obtain ⟨_,e⟩ := r.1 s b
    rcases form with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact verdict_self (Verdict.eq d e)
    exact verdict_self (Verdict.less d e)
  intro a n
  obtain ⟨x,nx,ex,vx⟩ := l.2 a n
  obtain ⟨y,ny,ey,vy⟩ := r.2 a n
  rcases form with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have d := C.atom_test (P:=D.same.r) x y ex ey (fun b => C.eqn b h (S h)) (by
      intro i j p q
      exact ⟨fun z => D.same.trans (D.same.symm p) (D.same.trans z q),
        fun z => D.same.trans p (D.same.trans z (D.same.symm q))⟩)
    apply ((vx.both vy).both (R.same _ _ nx ny)).map
    rintro w ⟨⟨s,t⟩,u⟩ b a
    exact (Verdict.eq (s _ a) (t _ a)).exact.trans (u.trans d.symm)
  have d := C.atom_test (P:=D.edge) x y ex ey (fun b => C.mem b h (S h))
    (fun _ _ i j => D.congr i j)
  apply ((vx.both vy).both (R.less _ _ nx ny)).map
  rintro w ⟨⟨s,t⟩,u⟩ b a
  exact (Verdict.less (s _ a) (t _ a)).exact.trans (u.trans d.symm)

theorem falsity :
    C.Correct h (node 10 (num 0) (num 0)) (ZCode.neg (ZCode.all h (ZCode.eq h h))) H := by
  refine ⟨fun _ _ => verdict_self (Verdict.bottom _),fun a _ => Persists.pure ?_⟩
  intro w s _
  rw [(Verdict.bottom s).exact,not_,C.all]
  exact ⟨False.elim,fun k => k fun x => (C.eqn ..).mpr (D.same.refl _)⟩

theorem bool (l : C.Correct h u f H) (r : C.Correct h v g H)
    (form : (p = node 8 u v ∧ q = ZCode.imp f g) ∨
      (p = node 9 u v ∧ q = ZCode.conj f g)) :
    C.Correct h p q H := by
  constructor
  · intro s e
    rcases form with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact verdict_self ((l.1 _ e).impl (r.1 _ e))
    exact verdict_self ((l.1 _ e).conj (r.1 _ e))
  intro a n
  apply ((l.2 _ n).both (r.2 _ n)).map
  rintro w ⟨x,y⟩ s k
  have L := (l.1 _ k.1).change (x _ k)
  have U := (r.1 _ k.1).change (y _ k)
  rcases form with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (L.impl U).exact.trans (imp ..).symm
  exact (L.conj U).exact.trans (conj ..).symm

end Chart

end
end F1PA.Reading.Transport

