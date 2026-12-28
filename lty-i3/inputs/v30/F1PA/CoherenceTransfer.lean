import F1PA.ChainEmbedding
/-! Transfer the statement of agreement itself. Its quantifiers
range over internal satisfaction tables, assignments and codes. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.A.Model (Ops IsPA num S add le lt lt_succ_self lt_succ le_of_lt le_trans le_refl
  le_of_not_lt lt_of_lt_of_le lt_of_le_of_lt zero_le add_zero zero_add add_succ succ_add
  add_comm lt_trans add_le_add_left le_add_left le_add_right lt_irrefl not_lt_of_le
  zero_or_succ succ_inj)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : Scope I X} [Ops M] {A : Presentation r w M}
variable {i n t m o d : M}

variable {D E Y Z B U V W F H J L N P Q T : X}

open LTF.HUGE.Standard.Template (View Slot)
open LaverReflection (joinZ impS iffS allZ maps onSet atZ satisfaction)
local infixr:30 " →ₛ " => joinZ impS


def agreeZ (n l d e : LaverReflection.T) : LaverReflection.Z :=
  allZ fun a => maps a n d →ₛ allZ fun b => allZ fun c =>
    satisfaction n d l b →ₛ satisfaction n e l c →ₛ
    onSet l fun p => joinZ iffS (atZ b p a) (atZ c p a)

theorem view_coherent {tn tl td te i : LaverReflection.T} {s : Nat → X}
    (n : Slot i s tn N) (l : Slot i s tl L) (d : Slot i s td D) (e : Slot i s te E) :
    View r i s (agreeZ tn tl td te) (Coherent r N L D E) := by
  apply View.all
  intro a
  apply View.imp (view_Maps Slot.top n.wk d.wk)
  apply View.all
  intro b
  apply View.all
  intro c
  apply View.imp (view_Table n.wk.wk.wk d.wk.wk.wk l.wk.wk.wk Slot.top.wk)
  apply View.imp (view_Table n.wk.wk.wk e.wk.wk.wk l.wk.wk.wk Slot.top)
  apply View.all
  intro p
  apply View.imp (View.mem Slot.top l.wk.wk.wk.wk)
  exact (view_At Slot.top.wk.wk Slot.top Slot.top.wk.wk.wk).iff
    (view_At Slot.top.wk Slot.top Slot.top.wk.wk.wk)

theorem Frame.coherent (s : Frame r V) (n l d e : InSet r V) :
    Coherent (Rel r V) n l d e ↔ Coherent r n.val l.val d.val e.val := by
  constructor
  · intro h a m b c t u p y
    let A : InSet r V := ⟨a,s.maps_mem n.property d.property m⟩
    let B : InSet r V := ⟨b,s.table_mem l.property n.property d.property t⟩
    let C : InSet r V := ⟨c,s.table_mem l.property n.property e.property u⟩
    let P : InSet r V := ⟨p,s.trans _ l.property _ y⟩
    have v := h A ((s.maps ..).mpr m) B C ((s.table ..).mpr t) ((s.table ..).mpr u) P y
    exact (s.graph B P A).symm.trans (v.trans (s.graph C P A))
  intro h a m b c t u p y
  have v := h _ ((s.maps ..).mp m) _ _ ((s.table ..).mp t) ((s.table ..).mp u) _ y
  exact (s.graph b p a).trans (v.trans (s.graph c p a).symm)

theorem RankMap.coherent [IsPA M] (R : RankMap r F U V) (A : Presentation r w M)
    {n' l' d' e' : X} (hn : At r F N n') (hl : At r F L l') (hd : At r F D d') (he : At r F E e') :
    Coherent r N L D E ↔ Coherent r n' l' d' e' := by
  let s : Nat → InSet r U := sixVars ⟨_,R.elem.1.1.dom hn⟩ ⟨_,R.elem.1.1.dom hl⟩
    ⟨_,R.elem.1.1.dom hd⟩ ⟨_,R.elem.1.1.dom he⟩ ⟨_,R.elem.1.1.dom he⟩ ⟨_,R.elem.1.1.dom he⟩
  let t : Nat → InSet r V := sixVars ⟨_,R.elem.1.2 _ _ hn⟩ ⟨_,R.elem.1.2 _ _ hl⟩
    ⟨_,R.elem.1.2 _ _ hd⟩ ⟨_,R.elem.1.2 _ _ he⟩ ⟨_,R.elem.1.2 _ _ he⟩ ⟨_,R.elem.1.2 _ _ he⟩
  have q : ∀ i, At r F (s i).val (t i).val := by
    intro i
    match i with
    | 0 => exact hn
    | 1 => exact hl
    | 2 => exact hd
    | 3 => exact he
    | 4 => exact he
    | _+5 => exact he
  have e := A.carry_view R.elem q
    (view_coherent (r:=Rel r U) (i:=LaverReflection.N 4) (s:=s)
      (tn:=LaverReflection.N 0) (tl:=LaverReflection.N 1) (td:=LaverReflection.N 2) (te:=LaverReflection.N 3)
      (N:=s 0) (L:=s 1) (D:=s 2) (E:=s 3)
      ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩)
    (view_coherent (r:=Rel r V) (N:=t 0) (L:=t 1) (D:=t 2) (E:=t 3)
      ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩)
  exact (R.src.coherent (s 0) (s 1) (s 2) (s 3)).symm.trans
    (e.trans (R.dst.coherent (t 0) (t 1) (t 2) (t 3)))


end
end F1PA.Sets

