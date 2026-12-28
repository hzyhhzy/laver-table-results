import YarnI3.Slice

/-! The canonical cut set is the exact range of an inclusion at the adjacent step. Earlier cut sets agree across higher levels. -/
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

theorem room (n : Nat) : K.Room (n+1) (K.step n) := ⟨K.above_zero _,K.grow _⟩

theorem up_at {a : K.L n} (p : (K.Bn n).W a) :
    K.up n ((K.row n).val a) = (K.row (n+1)).val (K.incl n a) :=
  (K.row n).sent (K.step_inc n).elem _ p

theorem exact_range (n : Nat) (x : K.N (n+1)) :
    K.rel (n+1) x (K.slice (K.room n)) ↔ ∃ y, K.up n y = x := by
  rw [K.sliced]
  constructor
  · rintro ⟨a,p,k,rfl⟩
    let b : K.L n := ⟨a.val,k⟩
    have w := ((K.step_inc n).elem.well b).mpr p
    exact ⟨(K.row n).val b,K.up_at w⟩
  rintro ⟨b,rfl⟩
  obtain ⟨a,p,rfl⟩ := (K.row n).represent b
  exact ⟨K.incl n a,((K.step_inc n).elem.well _).mp p,a.property,(K.up_at p).symm⟩

theorem whole_eq (n : Nat) : K.slice (K.room n) = K.whole n :=
  (K.row (n+1)).collapse.ext (K.full _) _ _ fun x =>
    (K.exact_range n x).trans (K.image n x).symm

variable {d : Obj u}
theorem higher (p : K.Room n d) : K.Room (n+1) d := ⟨p.pos,Obj.lower_trans p.lt (K.grow _)⟩

theorem agrees (p : K.Room n d) (x : K.N (n+1)) :
    K.rel (n+1) x (K.slice (K.higher p)) ↔ ∃ y, K.rel n y (K.slice p) ∧ K.up n y = x := by
  rw [K.sliced]
  constructor
  · rintro ⟨a,g,l,rfl⟩
    let b : K.L n := ⟨a.val,Obj.lower_trans l p.lt⟩
    have w := ((K.step_inc n).elem.well b).mpr g
    exact ⟨(K.row n).val b,(K.sliced p _).mpr ⟨b,w,l,rfl⟩,K.up_at w⟩
  rintro ⟨y,g,rfl⟩
  obtain ⟨a,w,l,rfl⟩ := (K.sliced p _).mp g
  exact ⟨K.incl n a,((K.step_inc n).elem.well _).mp w,l,(K.up_at w).symm⟩

theorem up_slice (p : K.Room n d) : K.up n (K.slice p) = K.slice (K.higher p) := by
  apply (K.row (n+1)).collapse.ext (K.full _)
  intro v
  apply Iff.trans _ (K.agrees p v).symm
  refine ⟨(K.row n).old_elements _ (K.step_inc n),?_⟩
  rintro ⟨x,t,rfl⟩
  exact ((K.row n).sends_mem (K.step_inc n).elem _ x _).mp t

end Pilot

end SortOf

end
end YarnI3
