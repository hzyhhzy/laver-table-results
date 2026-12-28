import YarnI3.Oracle

/-! Relate the two ZF presentations used upstream. The theorem prover
checker's fixed axioms use a different assignment convention from PureZF. -/
namespace YarnI3
open LTF.B LTF.B.Fm LTF.B.ZFHelpers
open LTF.HUGE.Standard (PureZF TrueIn)
open F1PA.Sets
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
variable {X : Type} {r : X → X → Prop}

theorem closure_true {p : Fm} (u : TrueIn r p) (n : Nat) :
    TrueIn r (bindBelow p n) := by
  induction n with
  | zero => exact u
  | succ n ih =>
    rw [bindBelow]
    split
    · exact fun _ _ => ih _
    exact ih

theorem satisfies_of_pure (U : PureZF r) : Satisfies r .zf := by
  refine ⟨fun z s => ?_,fun _ h => nomatch h⟩
  cases z with
  | sep p => exact closure_true (U.separationFor p) _ s
  | repl p => exact closure_true (U.replacementFor p) _ s
  | ext =>
    simp [ZAx.form,Holds,holds_iffF,setAt]
    exact fun _ _ h => F1PA.Sets.ext U h
  | empty =>
    simp [ZAx.form,holds_exF,holds_emptyAt,setAt]
    exact F1PA.Sets.empty U (s 0)
  | pair =>
    simp [ZAx.form,Holds,holds_exF,holds_iffF,holds_orF,setAt]
    exact F1PA.Sets.pair U
  | union =>
    simp [ZAx.form,Holds,holds_exF,holds_iffF,holds_andF,setAt]
    exact F1PA.Sets.union U
  | power =>
    simp [ZAx.form,Holds,holds_exF,holds_iffF,setAt]
    exact power_set U
  | infinity =>
    simp [ZAx.form,Holds,holds_exF,holds_andF,holds_emptyAt,holds_succAt,setAt]
    obtain ⟨w,hw⟩ := omega_exists U (s 0)
    obtain ⟨o,e⟩ := F1PA.Sets.empty U (s 0)
    refine ⟨w,⟨o,e,hw.zero U e⟩,?_⟩
    intro x h
    obtain ⟨y,q⟩ := F1PA.Sets.succ U x
    exact ⟨y,q,hw.next U h q⟩
  | foundation =>
    simp [ZAx.form,Holds,holds_exF,holds_andF,holds_emptyAt,setAt]
    intro a b h
    exact foundation U h

theorem world_zf (A : World X) : Satisfies A.rel .zf := satisfies_of_pure A.U

theorem check_in_pure {D : Presentation} {d} (p : D.Proves d) (U : PureZF r)
    (ac : ChoiceIn r) (i3 : I3 r) : D.WellOrderedIn r :=
  D.proof_sound p (satisfies_of_pure U) ac i3

end
end YarnI3
