import YarnI3.OrdinaryPairs

/-! Connecting ordinary representatives with the classes they denote. Quantifiers over good representatives range over the entire quotient. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

open F1PA.Labels
namespace Pilot
variable {V : Ambient u} (K : Pilot V)

def Denotes (x : Obj u) (a : K.N n) :=
  ∃ z : K.L n, z.val = x ∧ (K.Bn n).W z ∧ (K.row n).val z = a

theorem name_for (a : K.N n) : ∃ x, K.Denotes x a := by
  obtain ⟨z,h,rfl⟩ := (K.row n).represent a
  exact ⟨_,z,rfl,h,rfl⟩

theorem name_iff (x : Obj u) : V.Good (K.step n) x ↔ ∃ a : K.N n, K.Denotes x a := by
  constructor
  · intro h
    let z : K.L n := ⟨x,h.1⟩
    exact ⟨_,z,rfl,(V.safe_iff z).mp h.2,rfl⟩
  rintro ⟨a,z,rfl,w,rfl⟩
  exact ⟨z.property,(V.safe_iff z).mpr w⟩

variable {K} {x y z : Obj u} {a b d : K.N n}

namespace Denotes

theorem good (t : K.Denotes x a) : V.Good (K.step n) x :=
  (K.name_iff _).mpr ⟨a,t⟩

theorem lower (t : K.Denotes x a) : x.Lower (K.step n) := t.good.1

theorem same (t : K.Denotes x a) (s : K.Denotes y b) :
    V.Like (K.step n) x y ↔ a = b := by
  obtain ⟨v,rfl,g,rfl⟩ := t
  obtain ⟨w,rfl,h,rfl⟩ := s
  exact (V.like_iff v w).trans ((K.row n).same g h).symm

theorem functional (t : K.Denotes x a) (s : K.Denotes x b) : a = b :=
  (t.same s).mp ((t.same t).mpr rfl)

theorem belongs (t : K.Denotes x a) (s : K.Denotes y b) :
    V.Under (K.step n) x y ↔ K.rel n a b := by
  obtain ⟨v,rfl,g,rfl⟩ := t
  obtain ⟨w,rfl,h,rfl⟩ := s
  exact (V.under_iff v w).trans ((K.row n).in_set g h).symm

theorem raise (t : K.Denotes x a) : K.Denotes x (K.up n a) := by
  obtain ⟨v,rfl,g,rfl⟩ := t
  exact ⟨K.incl n v,rfl,((K.step_inc n).elem.well _).mp g,(K.up_at g).symm⟩

end Denotes

variable (K)

theorem ex_good {p : Obj u → Prop} {q : K.N n → Prop}
    (e : ∀ {x a}, K.Denotes x a → (p x ↔ q a)) :
    (∃ x, V.Good (K.step n) x ∧ p x) ↔ ∃ a, q a := by
  constructor
  · rintro ⟨x,g,h⟩
    obtain ⟨a,v⟩ := (K.name_iff x).mp g
    exact ⟨a,(e v).mp h⟩
  rintro ⟨a,h⟩
  obtain ⟨x,v⟩ := K.name_for a
  exact ⟨x,v.good,(e v).mpr h⟩

theorem all_good {p : Obj u → Prop} {q : K.N n → Prop}
    (e : ∀ {x a}, K.Denotes x a → (p x ↔ q a)) :
    (∀ x, V.Good (K.step n) x → p x) ↔ ∀ a, q a := by
  constructor
  · intro h a
    obtain ⟨x,v⟩ := K.name_for a
    exact (e v).mp (h x v.good)
  intro h x g
  obtain ⟨a,v⟩ := (K.name_iff x).mp g
  exact (e v).mpr (h a)

end Pilot

end SortOf

end
end YarnI3
