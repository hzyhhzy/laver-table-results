import YarnI3.UpSlice

/-! Uniform collection from auxiliary parameters. The result is a single set of exactly the selected old classes, with no coding or enumeration of labels in arithmetic. -/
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

variable {d : Obj u} {p : Obj u → Prop}

theorem collect (e : K.Room n d) (q : Ambient.Testable p)
    (g : ∀ a : K.L n, a.val.Lower d → p a.val → (K.Bn n).W a) :
    ∃ t, ∀ y, K.rel n y t ↔ ∃ a : K.L n, a.val.Lower d ∧ p a.val ∧ (K.row n).val a = y := by
  obtain ⟨z,r,h⟩ := V.record q e.pos
  let s : K.L n := ⟨z,(Obj.same_lower r (Obj.same_rfl _)).mpr e.lt⟩
  have w : (K.Bn n).W s := by
    apply Board.good
    intro a m
    exact g a ((h a.val).mp m).1 ((h a.val).mp m).2
  refine ⟨(K.row n).val s,fun y => ?_⟩
  obtain ⟨b,v,rfl⟩ := (K.row n).represent y
  apply ((K.row n).in_set v w).trans
  constructor
  · rintro ⟨a,l,j⟩
    obtain ⟨t,u⟩ := (h a.val).mp l
    exact ⟨a,t,u,(((K.row n).same v (g a t u)).mpr j).symm⟩
  rintro ⟨a,t,u,j⟩
  exact ⟨a,(h a.val).mpr ⟨t,u⟩,((K.row n).same v (g a t u)).mp j.symm⟩

theorem collect_old (n : Nat) (q : Ambient.Testable p)
    (g : ∀ a : K.L n, p a.val → (K.Bn n).W a) :
    ∃ t, ∀ y, K.rel (n+1) y t ↔ ∃ a : K.L n, p a.val ∧ K.up n ((K.row n).val a) = y := by
  have r (a : K.L (n+1)) (l : a.val.Lower (K.step n)) (k : p a.val) : (K.Bn (n+1)).W a :=
    ((K.step_inc n).elem.well ⟨a.val,l⟩).mp (g _ k)
  obtain ⟨t,w⟩ := K.collect (K.room n) q r
  refine ⟨t,fun y => (w y).trans ?_⟩
  constructor
  · rintro ⟨a,l,k,rfl⟩
    let b : K.L n := ⟨a.val,l⟩
    exact ⟨b,k,K.up_at (g b k)⟩
  rintro ⟨a,k,rfl⟩
  exact ⟨K.incl _ a,a.property,k,(K.up_at (g _ k)).symm⟩

end Pilot

end SortOf

end
end YarnI3
