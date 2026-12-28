import YarnI3.Arrows

/-! Transport of columns and of shorter chains along sparse arrows.
The saturation case is needed to express equalities of entire maps. -/
namespace YarnI3.Dyadic
open F1PA F1PA.Machine F1PA.Machine.Ray LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

variable {H : Periods} {a b d : Stage} {h n x y z q : Nat}
  {U V : Nat → Nat}

theorem sink_above (v : Valid (size z) q) (l : z ≤ x) : act z q x = z := by
  rcases Nat.eq_or_lt_of_le l with rfl|p
  · exact act_sat v
  exact act_above v p

theorem cut_action (v : Valid (size y) q) (z x : Nat) :
    min (act z (recode z v) x) (min y z) = min (act y q x) (min y z) := by
  have r := recode_spec z v
  have aux {a b u w : Nat} (p : u ≤ w) (k : Valid (size w) a)
      (l : Valid (size u) b) (e : Residue (size u) a b) :
      min (act w a x) u = min (act u b x) u := by
    rcases Nat.lt_or_ge u x with g|g
    · have sa := pa_le.mp (full_mono k (pa_le.mpr (Nat.le_of_lt g)))
      have h := pa_le.mp (expansive k (pa_le.mpr p))
      rw [act_above l g,Nat.min_eq_right (Nat.le_trans h sa),Nat.min_self]
    have rr := res_act (pa_le.mpr p) k e (pa_le.mpr g)
    rcases Nat.lt_or_ge (act u b x) u with h|h
    · have eq : act w a x = act u b x := res_height_eq rr h
      rw [eq]
    have ha : u ≤ act w a x :=
      pa_le.mp ((res_height rr (pa_le.mpr (Nat.le_refl u))).mpr (pa_le.mpr h))
    rw [Nat.min_eq_right h,Nat.min_eq_right ha]
  rcases Nat.le_total y z with l|l
  · rw [Nat.min_eq_left l,r.unique (Residue.start (Dir.lift_valid v l))]
    exact aux l (Dir.lift_valid v l) v (Residue.start v)
  rw [Nat.min_eq_right l]
  exact (aux l v r.1 r).symm

namespace Dir
variable (D : Dir H a b) (E : Dir H b d)

theorem go_cap (u : Total) : D.go a.cap = b.cap := by
  rw [go_eq _ u]
  exact sink_above D.valid D.absorbs

theorem absorb (u : Total) {x : Nat} (h : a.cap ≤ x) : D.go x = b.cap :=
  Nat.le_antisymm (D.go_limit x) ((D.go_cap u) ▸ D.go_mono h)

theorem forget (u : Total) (v : Valid (size a.cap) q) (x : Nat) :
    act b.cap D.raw.total (act b.cap (recode b.cap v) x) = D.go (act a.cap q x) := by
  have co (y : Nat) :
      act b.cap D.raw.total (min y (min a.cap b.cap)) = D.go y := by
    rcases Nat.le_total y (min a.cap b.cap) with l|l
    · rw [Nat.min_eq_left l]; rfl
    rw [Nat.min_eq_right l]
    rcases Nat.le_total a.cap b.cap with p|p
    · rw [Nat.min_eq_left p] at l ⊢
      exact (D.go_cap u).trans (D.absorb u l).symm
    rw [Nat.min_eq_right p] at l ⊢
    exact (act_sat D.raw.vt).trans (sink_above D.raw.vt l).symm
  change D.go _ = D.go _
  rw [← co,cut_action,co]

theorem apply_all (u : Total) (v : Valid (size a.cap) q) (x : Nat) :
    act b.cap (D.applyRow q v) (D.go x) = D.go (act a.cap q x) := by
  change act b.cap (star (size b.cap) D.raw.total (recode b.cap v)) (act b.cap D.raw.total x) = _
  rw [full_transport D.raw.vt (recode_spec b.cap v).1]
  exact D.forget u v x

theorem go_composite (u : Total) (x : Nat) :
    (D.thenDir E).go x = E.go (D.go x) := by
  let y := (yarn H).push a.t b.t x
  have eq : act d.cap E.raw.path y = act d.cap (Trail d.cap a d) x := by
    have e : act d.cap E.raw.path y = min d.cap ((yarn H).push b.t d.t y) :=
      block_clipped H u E.later d.cap y
    rw [e,Trail,block_clipped H u (Nat.le_trans D.later E.later)]
    rw [← (yarn H).push_comp D.later E.later]
  rw [go_factor,← eq,D.go_eq u]
  change act d.cap (E.raw.alpha (recode d.cap D.valid)) (act d.cap E.raw.path y) =
    E.go (act b.cap D.row y)
  rw [← full_comp (E.raw.va (recode_spec d.cap D.valid).1) E.raw.vp,
     E.raw.factor (recode_spec d.cap D.valid).1,full_comp E.raw.vt (recode_spec d.cap D.valid).1]
  exact E.forget u D.valid y

theorem carry (u : Total) (edge : Ray.Edge a.cap h U V) (l : D.go (V h) < b.cap) :
    Ray.Edge b.cap h (D.go ∘ U) (D.go ∘ V) := by
  have p := D.go_low u l
  have v : V h < b.cap := Nat.lt_of_le_of_lt ((yarn H).push_ge _ _ _) p
  exact (edge.reheight v).carry D.raw.vt (fun _ _ => rfl) (fun _ _ => rfl) l

theorem pure_carry (u : Total) (r : Reach H a b) (g : h < a.t)
    (edge : Ray.Edge a.cap h (c H) U) (cut : c H a.t ≤ U 0)
    (l : (pure r).go (U h) < b.cap) :
    Ray.Edge b.cap h (c H) ((pure r).go ∘ U) ∧ c H b.t ≤ (pure r).go (U 0) := by
  have p := (pure r).go_low u l
  have top : U h < b.cap := Nat.lt_of_le_of_lt ((yarn H).push_ge _ _ _) p
  have e := edge.reheight top
  have fix (i : Nat) (v : LTF.A.Model.le i h) : (pure r).go (c H i) = c H i := by
    have l := c_strict H (Nat.lt_of_le_of_lt (pa_le.mp v) g)
    have w : c H i < b.cap := e.left.inRange v
    rw [go_pure u r,push_fixed H l,Nat.min_eq_right (Nat.le_of_lt w)]
  refine ⟨e.carry (pure r).raw.vt fix (fun _ _ => rfl) l,?_⟩
  have m : (pure r).go (U 0) < b.cap :=
    Nat.lt_of_le_of_lt ((pure r).go_mono
      (pa_le.mp (edge.right.high (pa_le.mpr (Nat.zero_le _))))) l
  rw [go_pure u r, Nat.min_eq_right (Nat.le_of_lt ((pure r).go_low u m))]
  have eq : (yarn H).push a.t b.t (c H a.t) = c H b.t := push_c H r.later 0
  rw [← eq]
  exact Tower.push_mono _ _ _ cut

theorem usable (u : Total) (g : h < a.t) (base : Usable H h a.t a.cap U)
    (l : D.go (U h) < b.cap) : Usable H h b.t b.cap (D.go ∘ U) := by
  induction base with
  | @root V e cut =>
    have eq : ∀ x, D.go x = act b.cap D.row ((pure D.toReach).go x) := by
      intro x
      rw [D.go_factor,go_pure u,Trail,block_clipped H u D.later]
    rw [eq] at l
    obtain ⟨edge,large⟩ := pure_carry u D.toReach g e cut (below_of_act D.valid l)
    have s := (Usable.root edge large).image D.valid l
    rw [show D.go ∘ V = fun i => act b.cap D.row ((pure D.toReach).go (V i)) from
      funext fun i => eq (V i)]
    exact s
  | @image V q _ v _ ih =>
    rw [← D.apply_all u v] at l
    have t := ih (below_of_act (D.applied_valid v) l)
    have s := t.image (D.applied_valid v) l
    change Usable H h b.t b.cap (fun i => D.go (act a.cap q (V i)))
    simp only [← D.apply_all u v]
    exact s

end Dir
end
end YarnI3.Dyadic
