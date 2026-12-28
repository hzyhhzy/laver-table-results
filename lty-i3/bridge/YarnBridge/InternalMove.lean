import YarnBridge.OldTable

/-! Pass from the external preservation of standard formulas in the forcing universes to v30's internal elementary-embedding predicate on a rank. No externally standard length assumption. -/
namespace YarnBridge
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
open LTF.CHOICE
open YarnI3 YarnI3.FiniteLift
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

open Collapse
variable {u : X → Y} {V n a b d p l : X} {g : Y}
namespace Preserved
variable (P : Preserved r s u V)

include P

variable (M : SemanticMap r s) {B W : X} (F : Frame r B)
  (fixed : ∀ ⦃x⦄, r x B → M.fn x = u x)
include F fixed

theorem sendLanguage (h : NatSet r n) (k : Lang r n l) : M.fn l = u l := by
  have m := (M.lang ..).mp k
  rw [fixed (F.nat_mem h)] at m
  have c := P.codes h k
  exact F1PA.Sets.ext P.high.zf (fun x => ⟨m.2 _ c.1 x,c.2 _ m.1 x⟩)

theorem transport {g : Y} (hit : ∀ x, r x V → At s g (u x) (M.fn x))
    (h : NatSet r n) (m : Maps r a n V) :
    Maps s (M.fn a) (u n) (M.fn V) ∧ Transport s g (u n) (u a) (M.fn a) := by
  constructor
  · rw [← fixed (F.nat_mem h)]
    exact (M.maps ..).mp m
  intro j k
  obtain ⟨j,t,rfl⟩ := (initialTrace P.old _ _).mp k
  obtain ⟨x,q⟩ := m.1.get t
  have w := (M.atPair ..).mp q
  rw [fixed (F.trans _ (F.nat_mem h) _ t)] at w
  exact ⟨_,_,(P.read ..).mp q,w,hit x (m.2 _ _ q)⟩

theorem elementary (R : Frame r W) (low : r V W)
    (m : Maps s g (u V) (M.fn V)) (hit : ∀ x, r x V → At s g (u x) (M.fn x)) :
    Elem s g (u V) (M.fn V) := by
  refine ⟨m,?_⟩
  intro y z
  obtain ⟨i,h,rfl⟩ := P.naturals z
  obtain ⟨l,k⟩ := F.available i h
  obtain ⟨d,v⟩ := R.satisfaction low h k
  have w := (M.table ..).mp v
  rw [fixed (F.nat_mem h),P.sendLanguage M F fixed h k] at w
  refine ⟨u l,u d,M.fn d,P.codes h k,P.table h k v,w,?_⟩
  intro a e
  obtain ⟨b,t,rfl⟩ := P.assignment h e
  obtain ⟨q,r'⟩ := P.transport M F fixed hit h t
  refine ⟨_,q,r',?_⟩
  intro p mp
  obtain ⟨c,mc,rfl⟩ := (initialTrace P.old _ _).mp mp
  have g := (M.atPair d c b)
  rw [fixed (k.2 _ (F.closed_self (F.trans _ (F.nat_mem h))) _ mc)] at g
  exact (P.read ..).symm.trans g

end Preserved

end
end YarnBridge
