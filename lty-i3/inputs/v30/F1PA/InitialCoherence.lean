import F1PA.CoherenceTransfer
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


theorem RankMap.fixed_coherent [IsPA M] (R : RankMap r F U V) (A : Presentation r w M)
    (h : Frame r D) (g : Frame r E) (d : At r F D E)
    (fix : ∀ x, r x D → At r F x x) (hn : NatSet r N) (lang : Lang r N L) :
    Coherent r N L D E := by
  obtain ⟨e,rst⟩ := R.elem.1.1.truncate A.U (b:=D)
    (fun x hx => R.src.trans _ (R.elem.1.1.dom d) _ hx)
  obtain ⟨L',B',C',p,q,s,a⟩ := (R.restrict_elem A h g d rst).2 _ hn
  have eq := p.unique A.U lang
  subst L'
  intro u m B C b c y hy
  obtain ⟨v,k,t,l⟩ := a u m
  have same : ∀ i, r i N → ∃ x, At r u i x ∧ At r v i x := by
    intro i hi
    obtain ⟨x,y,ux,vy,xy⟩ := t i hi
    have z := R.elem.1.1.unique (rst.2 _ _ xy) (fix _ (m.2 _ _ ux))
    subst y
    exact ⟨_,ux,vy⟩
  have eq : u = v := by
    apply ext A.U
    intro j
    constructor
    · intro a
      obtain ⟨i,w,x,o⟩ := m.1.1 j a
      obtain ⟨y,z,b⟩ := same i w
      have e := m.1.unique ((o.entry A.U _).mp a) z
      subst y
      exact (o.entry A.U _).mpr b
    intro a
    obtain ⟨i,w,x,o⟩ := k.1.1 j a
    obtain ⟨y,z,b⟩ := same i w
    have e := k.1.unique ((o.entry A.U _).mp a) b
    subst y
    exact (o.entry A.U _).mpr z
  subst v
  exact (Table.same A.U lang b q _ hy u m).trans
    ((l _ hy).trans (Table.same A.U lang s c _ hy u k))


end
end F1PA.Sets

