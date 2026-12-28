import YarnChoice.Lifts
import LTF.CHOICE.CollapseTrimEval

/-! A rank-independent naturality statement for names. Cleaning a name
at a given carrier deletes all entries based on foreign conditions.
Elementarity transports the whole graph of this operation. -/
namespace YarnChoice
open LTF.G LTF.CHOICE LTF.CHOICE.Collapse
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

variable {X Y Γ Δ : Type} [Scope Y Δ] {r : X → X → Prop} {s : Y → Y → Prop}
  {j : X → Y} {m : Γ → Δ} {a b : Γ → X} {u v : Δ → Y}

theorem good_map (e : TVMap r s j) (h : Term j m a u) (g : Term j m b v) :
    Aligned s j m (fun z => Trim.Good r (a z) (b z)) (fun z => Trim.Good s (u z) (v z)) := by
  unfold Trim.Good
  apply e.all
  apply e.all
  apply Aligned.imp (e.reads (.wk (.wk g)) (.wk .top) .top)
  apply Aligned.both
  · apply e.all
    apply e.all
    apply Aligned.imp (e.reads (.wk (.wk (.wk .top))) (.wk .top) .top)
    apply Aligned.imp (e.mem .top (.wk (.wk (.wk (.wk h)))))
    apply e.ex
    exact .both (e.reads (.wk (.wk (.wk (.wk (.wk g))))) (.wk (.wk .top)) .top)
      (e.reads (.wk (.wk (.wk .top))) .top (.wk .top))
  apply e.all
  apply Aligned.imp (e.mem .top (.wk .top))
  apply e.ex
  apply e.ex
  apply e.ex
  exact .both (e.reads (.wk (.wk (.wk (.wk (.wk .top))))) (.wk (.wk .top)) (.wk .top))
    (.both (e.mem (.wk .top) (.wk (.wk (.wk (.wk (.wk (.wk h)))))))
      (.both (e.reads (.wk (.wk (.wk (.wk (.wk (.wk g)))))) (.wk (.wk .top)) .top)
        (e.op .top (.wk .top) (.wk (.wk (.wk .top))))))

theorem clean_map (e : TVMap r s j) (B : Base r) (D : Base s) (A x : X) :
    j (Trim.clean B A x) = Trim.clean D (j A) (j x) := by
  obtain ⟨f,h,t⟩ := Trim.spec B A x
  have g := (good_map (m := j) e (.param A) (.param f)).agree x (validImage j x)
  have k : Trim.Result s (j A) (j x) (j (Trim.clean B A x)) :=
    ⟨j f,g.mp h,(e.readsAt _ _ _).mp t⟩
  exact k.unique D (Trim.spec D _ _)

end
end YarnChoice
