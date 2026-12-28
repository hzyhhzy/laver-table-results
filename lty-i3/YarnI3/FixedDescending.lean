import YarnI3.FixedBatch
import YarnI3.Obstruction

/-! Internally represented descending sequences in all the interpreted ranks. -/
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

namespace Fixed
open LTF.A.Model (Ops IsPA num S le lt add pair bit mark sat val val_lift sat_ex sat_and)
open Laver.Arith (Term Form)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
variable {M : Type} [Ops M] {n k : Nat}

local infixr:42 " ⋏ " => Form.and
local infixr:37 " ⟹ " => Form.imp
local infix:50 " ≐ " => Form.eq
local infix:50 " ≺ₙ " => Form.lt
local postfix:max " ↑ₜ" => Term.lift

open YarnI3.Dyadic
variable {H : Periods} {D : YarnI3.Presentation}

variable {h s b i j k w v : Nat} {B : Universal.Batch H h s b}

theorem correct_source (t : usingOrder D B) (l : i < B.A.L) (g : B.G i j w) : Packet.Match D w := by
  obtain ⟨a,rfl⟩ := t
  exact match_nat (a.correct l g)

theorem linked_source (t : usingOrder D B) (g : B.G i j w) (q : B.G k (j+1) v) :
    Packet.Link w v := by
  obtain ⟨a,rfl⟩ := t
  exact link_nat (a.linked g q)

theorem fixed_good {P : Domain H} (A : Arithmetic P) (ok : A.u.yes (fun r => usingOrder D r.W.sys)) :
    Packet.Good D A.stream where
  total := by
    intro i
    obtain ⟨w,h⟩ := A.D.certificates A.u (A.rep i)
    exact ⟨A.point w,(A.point_real w).along h⟩
  single := fun _ _ _ h k => Arithmetic.Real.unique h k
  ok := by
    intro i w h
    exact (passed A _).mpr (A.u.mono (A.u.and ok ((A.stream_iff _ _).mp h)) fun a t =>
      correct_source t.1 a.i.isLt t.2)
  link := by
    intro i w v h k
    have nx : A.Real (S i) (fun a => A.atN i a + 1) := (A.refl i).add (A.numeral 1)
    apply (linked_at A _ _).mpr
    apply A.u.mono (A.u.and ok (A.u.and ((A.stream_iff _ _).mp h)
      (A.u.and ((A.stream_iff _ _).mp k) nx)))
    rintro a ⟨t,g,q,e⟩
    rw [e] at q
    exact linked_source t g q

open ArrayRows
def Reads (J : Model H) (D : YarnI3.Presentation) := J.u.yes (fun r => usingOrder D r.W.sys)

theorem reads_many (wf : WellFounded (yarn H).lt) (h : Many H D)
    (m : Nat) : ∃ J : Model H, J.extra = m ∧ Reads J D := by
  obtain ⟨u,p,q⟩ := Plot.select (equalityAt H m) wf h
  exact ⟨⟨m,u,p⟩,rfl,q⟩

theorem descending {J : Model H} (h : Reads J D) (n : Nat) : ¬ D.WellOrderedIn (J.R n) := by
  intro b
  obtain ⟨f,t⟩ := Inner.descent (J.world n) (J.records n) (good_image (J.iso n) (fixed_good J.arith h))
  exact b.2 ⟨_,_,(J.world n).W,t⟩

end Fixed

end
end YarnI3
