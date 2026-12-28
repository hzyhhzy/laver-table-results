import YarnI3.FixedSentence
import YarnI3.FixedSound

/-! The closed elementary rank reads the nonstandard proof tape. Its extra sentence is obtained by ordinary elementarity from the rank where the finite configurations realize it. -/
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

open LTF.HUGE.Rows (TheoremAt plain)
open LTF.A.Model (S)
open YarnI3.Universal YarnI3.Dyadic
open scoped LTF.HUGE.Finite F1PA.Sets.World
attribute [local instance] World.pa
namespace Sentence
open ArrayRows Numeric
variable (P : Sentence) {H : Periods}

theorem down (J : Model H) (n : Nat) (h : P.test (J.world n)) :
    P.test (J.world 0) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih ((P.transfer _ _ (J.includeOne n)).mpr h)

theorem no_stream (J : Model H) (h : P.test (J.world 0))
    (g : J.arith.u.yes (fun a => a.W.sys.For P.header)) : False := by
  obtain ⟨q,f,d,e,t⟩ := (J.arith.stream_checks g).extract
  obtain ⟨F,maps,hit⟩ := (J.copy 0).function (J.records 0) e
  let i := (LTF.A.Model.num 0 : J.arith.X)
  let A := J.numbers 0
  let D := J.belowSet 0 i
  let E := J.low_frame 0 i
  have hw := J.bottom_omega i
  have val : P.test (J.bottom i) :=
    (P.transfer (J.bottom i) (J.world 0) (J.bottomInclusion i)).mpr h
  obtain ⟨a,b,C⟩ := solution A D
  let n := fun j => E.trans _ hw _ (A.mem j)
  have m := E.maps_mem hw hw maps
  refine Challenge.unreadable q f d t (C.model n) (C.data n E hw (J.bottom_closed i))
    (C.induction n) (C.start n) ?_ (lower_omega E A.omega hw)
    ((E.maps ⟨F,m⟩ _ _).mpr maps) ?_ ?_
  · intro s w f
    exact (P.read (J.bottom i) s).mpr ⟨val,w,f⟩
  · intro y l
    obtain ⟨k,r⟩ := A.full y.val l
    exact ⟨k,Subtype.ext r⟩
  exact fun k => (E.graph ..).mpr (hit k)

def Within (H : Periods) :=
  ∃ m, ∀ J : Model H, J.extra = m → ∃ n, P.test (J.world n)

theorem no_abundance (wf : WellFounded (yarn H).lt) (h : P.Within H) :
    ¬ Abundant (H:=H) (fun U => U.For P.header) := by
  intro bad
  obtain ⟨m,p⟩ := h
  obtain ⟨u,l,q⟩ := Plot.select (equalityAt H m) wf bad
  let J : Model H := ⟨m,u,l⟩
  obtain ⟨n,e⟩ := p J rfl
  exact P.no_stream J (P.down J n e) q

end Sentence

end
end YarnI3
