import YarnI3.TraceStop

/-! From Vθ ≺ Vη to a common algebra on the allowed member traces. Its target-lowering law is obtained at every generator, not just at a preselected one. -/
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

namespace Traces
open LTF.A.Model (Ops IsPA num S lt le pow mul add le_refl lt_succ_self zero_le
  zero_lt_succ lt_trans lt_of_lt_of_le lt_of_le_of_lt le_trans le_of_lt lt_irrefl
  le_of_not_lt not_lt_of_le succ_le_of_lt pow_le_pow_two pow_lt_pow_two two_pow_pos
  lt_succ lt_trichotomy num_lt add_succ add_zero zero_add succ_add)
open F1PA.Machine (size Valid Look Power Multiple First Query Valuation)
open F1PA.Machine.Ray (K height act vk vpow)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
variable {M I : Type} [Ops M] [IsPA M] {Γ : Scope I X} {θ η V W w g f x y z h : X}
  {A : F1PA.Sets.Presentation r w M} {i j a b c d n m l : M}

def Ranks (r : X → X → Prop) (θ V η W : X) :=
  Limit r θ ∧ Level r θ V ∧ Limit r η ∧ Level r η W ∧ r θ η ∧
  (∀ a, r a θ → ∃ d, r a d ∧ r d θ ∧ Limit r d) ∧
  ∃ F, Elem r F V W ∧ ∀ x, r x V → At r F x x

variable (A : F1PA.Sets.Presentation r w M)
include A

theorem adjacent (h : Ranks r θ V η W) : Adjacent r θ V η W := by
  obtain ⟨l,L,u,H,q,co,F,e,k⟩ := h
  refine ⟨co,?_⟩
  intro d D s dt ld B sv
  have sub := H.below A.U u.1 q L
  let a : InSet r V := ⟨d,L.contains A.U l.1.1 _ dt⟩
  let b : InSet r V := ⟨D,L.member A.U l.1 dt B⟩
  let c : InSet r V := ⟨s,sv⟩
  let inc : InSet r V → InSet r W := fun x => ⟨x.val,sub _ x.property⟩
  let low : Frame r D := ⟨A.U,_,ld,B⟩
  have t := L.small_iff A.U l e.available a b c low
  have t' := H.small_iff A.U u e.available (inc a) (inc b) (inc c) low
  have m := A.carry_view e (s:=F1PA.Sets.Presentation.three a b c)
    (t:=F1PA.Sets.Presentation.three (inc a) (inc b) (inc c)) (by
      intro i
      match i with
      | 0 => exact k _ a.property
      | 1 => exact k _ b.property
      | _+2 => exact k _ c.property)
    (small_ex_view (r:=Rel r V) a b c) (small_ex_view (r:=Rel r W) (inc a) (inc b) (inc c))
  exact fun z => t.mp (m.mpr (t'.mpr z))

theorem surface (h : Ranks r θ V η W) :
    ∃ G : Surface r θ V, ∀ x, r x G.D.carrier ↔ ∃ b, TargetAt r θ V η x b := by
  have ref := adjacent (A:=A) h
  obtain ⟨lim,L,hi,H,q,_,F,e,_⟩ := h
  obtain ⟨S,T,t,p,s,u⟩ := domain_sets A.U hi.1 θ V
  obtain ⟨o,id',m⟩ := identity_target A.U lim L (hi.1.1 _ q) e
  have mem := (s _).mpr ⟨_,m⟩
  let Ω : Interpolants r θ V o := by
    refine ⟨lim,L,S,o,mem,mem,id',t,T,?_,?_⟩
    · intro R hR
      obtain ⟨b,r⟩ := (s _).mp hR
      exact ⟨b,r.bounded A.U hi.1 p,(u ..).mpr r⟩
    intro R _ n b _ w
    obtain ⟨f,B,z⟩ := (u ..).mp w
    refine ⟨f,B,z.trans,z.inc A.U lim.1 L,z.2.2.2.2.1,z.2.2.2.2.2.1,?_⟩
    intro P ps a ha
    obtain ⟨c,k⟩ := (s _).mp ps
    obtain ⟨Y,x,v,l,b',d⟩ := Admissible.lower_target A (restriction_law A.U) (raise_law A.U)
      lim L hi H q ref z id' n k ha
    exact ⟨Y,x,(s _).mpr ⟨x,v⟩,l,v.bounded A.U hi.1 p,(u ..).mpr v,b',d⟩
  obtain ⟨D,space,one,law⟩ := Ω.into_algebra A
  have descent (x) (hx : r x D.carrier) : D.Descent x := by
    let Ω' : Interpolants r θ V x := { Ω with base := (space ▸ hx : r x Ω.space) }
    exact Ω'.descent A.U space one law
  refine ⟨⟨D,Ω.geometry A space one law,descent⟩,fun x => ?_⟩
  change r x D.carrier ↔ _
  rw [space]
  exact s x

end Traces

end
end YarnI3
