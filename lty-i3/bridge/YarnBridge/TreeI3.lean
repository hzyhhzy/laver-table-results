import YarnBridge.UnionElementary

/-! A serial family in a rank gives I3 in any larger rank satisfying choice. The branch, its union, and the internal elementarity witnesses are all interpreted in the same membership structure. -/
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

namespace Tree
variable {x y z a b c f g p q v w A B D W H : X}
open Collapse
variable {δ i j h : X} {B₀ : Collapse.Sets r}

open LTF.A.Model (Ops IsPA num S le lt lt_succ_self le_refl)
variable {M : Type} [Ops M] {P : F1PA.Sets.Presentation r w M}
  {u l : X} {n m : M}

theorem Branch.i3 [IsPA M] (L : Branch P A h) (B : Base r)
    (o : Limit r δ) (k : Level r δ A) (F : Frame r W) (m : r A W) :
    I3 (Rel r W) := by
  have low : Frame r A := ⟨P.U,δ,o,k⟩
  obtain ⟨l,v,d,wl,sub,t,C,lev⟩ := L.chain B o k
  have mv := F.sub m t
  have md := F.sub m (k.contains P.U o.1.1)
  have ml := F.sub md sub
  have mw := F.trans _ ml _ wl
  obtain ⟨g,u⟩ := L.union B low.trans
  have e := u.elem lev B low.trans ⟨_,F,mv⟩
  have mg := F.maps_mem mv mv e.1
  obtain ⟨x,b,no⟩ := u.moves lev B low.trans
  refine ⟨⟨w,mw⟩,⟨l,ml⟩,⟨v,mv⟩,⟨g,mg⟩,Numeric.lower_omega F P.omega mw,
    (F.lim _).mpr C.lim,wl,(F.level ..).mpr C.rank,
    (F.elem m low F.available ..).mpr e,⟨x,F.trans _ ml _ b⟩,b,?_⟩
  exact fun q => no ((F.graph ..).mp q)

theorem serial_i3 [IsPA M] (B : Base r) (P : F1PA.Sets.Presentation r w M)
    (o : Limit r δ) (k : Level r δ A) (F : Frame r W) (m : r A W)
    (ac : ChoiceIn (Rel r W)) (s : SerialSet r w A v) : I3 (Rel r W) := by
  obtain ⟨_,u⟩ := choose_on B.toSets F ac (F.sub m s.1)
  obtain ⟨_,b⟩ := branch B.toSets P s u
  exact b.i3 B o k F m

end Tree

end
end YarnBridge
