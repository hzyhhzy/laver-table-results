import Almost.LocalMap
import Almost.Fixed
import Almost.Jump

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Tower
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Tree Seed Seed.Obj
variable {V : Seed O} (T : Tower V) {t : O}

def image (a : V.Raw) := V.j (T.decode a)

theorem image_unit : T.image V.base = V.base :=
  congrArg (fun a : Tree O => V.j a) T.decode_unit

theorem image_mem {a : V.Raw} (h : a ∈ T.slice.V t) :
    T.image a ∈ low (V.j t) := (low_lit V).mpr (T.decode_mem h)

theorem image_op {a b : V.Raw} (h : a ∈ T.slice.V t) (k : b ∈ T.slice.V t) :
    T.image (mul a b) = mul (T.image a) (T.image b) :=
  (congrArg (fun a : Tree O => V.j a) (T.decode_op h k)).trans (mul_lit V _ _).symm

theorem image_cut {a : V.Raw} (h : a ∈ T.slice.V t) (i : O) :
    clipAt (V.j i) (T.image a) = T.image (clipAt (T.bar i) a) :=
  (clip_lit V i _).trans (congrArg (fun a : Tree O => V.j a) (T.decode_cut h i).symm)

theorem on_small {i : O} (h : i < t ∨ i = ⊤) :
    (T.J t).f (T.bar i) = V.j i := by
  rcases h with e|rfl
  · exact T.ju e
  · exact T.joff (T.mono.monotone le_top)

theorem image_crit {a : V.Raw} (h : a ∈ T.slice.V t) :
    (label (T.image a)).c = (T.J t).f (label a).c := by
  rw [← (T.decode_face h).crit]
  refine (jcrit V _).trans (T.on_small ?_).symm
  have e := T.decode_mem h
  by_cases ne : T.decode a = E
  · exact .inr (by rw [ne]; rfl)
  · exact .inl ((e.2.crit_lt ne).trans_le e.1)

theorem image_act {a : V.Raw} (h : a ∈ T.slice.V t) (ts : t < V.s)
    (i : V.Ord) (hi : i < T.bar t) :
    (label (T.image a)).f ((T.J t).f i) = (T.J t).f ((label a).f i) := by
  obtain ⟨z,hz,rfl⟩ := T.before ts hi
  rw [T.ju hz,← (T.decode_face h).act]
  have e := T.decode_mem h
  exact (jact V (T.decode a) z).trans (T.on_small (e.2.maps e.1 hz)).symm

theorem image_proj {a : V.Raw} (h : a ∈ T.slice.V t) (ts : t < V.s)
    (i : V.Ord) (hi : i ≤ T.bar t) :
    clipAt ((T.J t).f i) (T.image a) = T.image (clipAt i a) := by
  rcases hi.eq_or_lt with e|e
  · subst i
    rw [T.joff le_rfl]
    have mb := good_low (low_good (T.image_mem h))
    have k : clipAt (T.bar t) a = a := T.wideOk.res_eq ((T.slice_at (ts.trans T.endpt.lt)).mp h)
    rw [k]
    exact T.wideOk.res_eq mb
  · obtain ⟨j,hj,rfl⟩ := T.before ts e
    rw [T.ju hj]
    exact T.image_cut h j

theorem has_jump (ht : T.n ≤ t) (ts : t < V.s) :
    ∃ p : V.Obj (Face O), ∃ g : V.Obj (Tree O → Tree O), profile p = T.J t ∧
      (∀ b ∈ low (T.bar t), g.app b = T.image b) ∧
      V.many (fun x => Tree.Lift (p.atx x) (g.atx x)) := by
  obtain ⟨p,q⟩ := T.inside ht ts
  obtain ⟨g,h⟩ := V.code_small (T.small_low ts) T.image
  refine ⟨p,g,q,h,(jump_sat p g).use ?_⟩
  rw [q]
  have lt := ts.trans T.endpt.lt
  have k : ∀ b ∈ low (T.J t).d, b ∈ T.slice.V t := fun _ hb => (T.slice_at lt).mpr hb
  have v := T.wideOk
  have kt := (T.kl.trans T.lm).trans (T.mn.trans_le ht)
  refine ⟨T.fit_j ht ts,?_,?_,?_,?_,?_,?_,?_⟩
  · intro b hb
    rw [h _ hb]
    exact low_good (T.image_mem (k b hb))
  · exact (h _ (v.mem _)).trans T.image_unit
  · intro b hb c hc
    rw [h (mul b c) (v.op (t:=T.bar t) hb hc),h b hb,h c hc]
    exact T.image_op (k _ hb) (k _ hc)
  · intro b hb
    rw [h b hb]; exact T.image_crit (k _ hb)
  · intro b hb
    rw [h b hb]; exact T.image_act (k _ hb) ts
  · intro b hb i hi
    have e := v.up (v.proj (v.up_top (t:=T.bar t) hb) i) hi
    rw [h b hb,h (clipAt i b) e]
    exact T.image_proj (k _ hb) ts _ hi
  · intro b hb
    have l := v.up (y:=T.bar T.k) hb (T.mono kt).le
    rw [h b l]
    exact T.fixed_obj ((T.slice_at T.kt).mpr hb)

end ThreeHuge.Almost.Tower
