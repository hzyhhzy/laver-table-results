import Almost.Align
import Almost.Small

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Tower
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Seed Seed.Obj Tree
variable {V : Seed O} (T : Tower V)

/-- Stop is imposed outside the domain rather than coding the entire
ordinal action. This is essential for the small-family hypothesis. -/
theorem encode_face {q : Face V.Ord} (h : width q.d < width V.s)
    (off : ∀ i, q.d ≤ i → q.f i = ⊤) :
    ∃ p : V.Obj (Face O), profile p = q := by
  obtain ⟨u,hu⟩ := V.code_small (D:=Iio q.d) h q.f
  let F := fun (x : Set O) =>
    (⟨q.d.atx x,q.c.atx x,fun i => if i < q.d.atx x then u.atx x i else ⊤⟩ : Face O)
  have b : Based V.s F :=
    (q.d.based.combine q.c.based Prod.mk).combine u.based
      (fun z f => (⟨z.1,z.2,fun i => if i < z.1 then f i else ⊤⟩ : Face O))
  let p := V.roll F b
  have e : Val p F := V.mk_spec F b
  refine ⟨p,face_ext ((e.dom.eq (Val.var q.d)).read (V.U.pure fun _ => rfl))
    ((e.crit.eq (Val.var q.c)).read (V.U.pure fun _ => rfl)) ?_⟩
  intro i
  rcases lt_or_ge i q.d with l|l
  · rw [← hu i l]
    refine ((e.act (Val.var i)).eq ((Val.var u).app (Val.var i))).read ?_
    exact V.U.mono (lt_iff.mp l) fun _ hi => if_pos hi
  · rw [off _ l]
    refine ((e.act (Val.var i)).eq (Val.top V)).read ?_
    exact V.U.mono (le_iff.mp l) fun _ hi => if_neg hi.not_gt

def liftFace (p : Face O) : Face V.Ord :=
  ⟨T.bar p.d,T.bar p.c,fun i =>
    if i < T.bar p.d then T.bar (p.f (T.unbar i)) else ⊤⟩

theorem lift_sync {p : Face O} {t : O} (h : p.Fits t) :
    T.Sync p (T.liftFace p) := by
  refine ⟨rfl,rfl,?_⟩
  intro i
  change T.bar (p.f i) = if _ then _ else _
  rcases lt_or_ge i p.d with e|e
  · rw [if_pos (T.mono e),T.back]
  · rw [if_neg (T.mono.monotone e).not_gt,h.stop _ e,T.bar_top]

theorem lift_fit {p : Face O} {t : O} (h : p.Fits t) :
    (T.liftFace p).Fits (T.stage t) :=
  (T.lift_sync h).up h fun _ l => if_neg l.not_gt

theorem internal_face {p : Face O} {t : O} (h : p.Fits t) (e : t ≤ V.s) :
    ∃ q : V.Obj (Face O), profile q = T.liftFace p :=
  encode_face (q:=T.liftFace p) (T.small_below (h.dt.trans_le e)) (T.lift_fit h).stop

end ThreeHuge.Almost.Tower
