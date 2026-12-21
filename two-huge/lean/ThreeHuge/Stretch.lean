import ThreeHuge.Huge

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Set
variable {k l m s r : O} {D : Set O}

/-- A subset of the ordinal line is completed by the last two positions. -/
def marked (s : O) (D : Set O) : Set O := insert ⊤ (insert s D)

theorem marked_full {ι : Type u} {U : Ultra ι} {d : ι → Set O} (ls : Tree.Last s)
    (v : Normal U (Iio s) d) : Normal U Set.univ (fun x => marked s (d x)) := by
  refine ⟨fun _ => subset_univ _,?_,?_⟩
  · intro i _
    rcases lt_or_ge i s with hi|hi
    · exact U.mono (v.fine _ hi) (fun _ hx => Or.inr (Or.inr hx))
    rcases lt_or_ge i ⊤ with e|e
    · exact U.pure (fun _ => Or.inr (Or.inl (le_antisymm (ls.max _ e) hi)))
    exact U.pure (fun _ => Or.inl (top_unique e))
  · intro P hp
    apply U.mono₃ (hp ⊤ trivial) (hp s trivial) (v.diag P (fun a _ => hp a trivial))
    intro x h1 h2 h3 a ha
    rcases (show a = ⊤ ∨ a = s ∨ a ∈ d x from ha) with e|e|e
    · rwa [e]
    · rwa [e]
    exact h3 a e

theorem mapped_value (q : Iio m ≃o D) {k i : O} (hi : i < m) (hk : k ∈ D)
    (ht : HasType (D ∩ Iio k) i) : (q ⟨i,hi⟩).val = k := by
  have e : q.symm ⟨k,hk⟩ = ⟨i,hi⟩ := Subtype.ext (order_value q ⟨k,hk⟩ ht)
  rw [← e,q.apply_symm_apply]

theorem mapped_fixed (q : Iio m ≃o D) (rm : r < m)
    (he : D ∩ Iio k = Iio r) (i : Iio r) : (q ⟨i.val,(show i.val < r from i.property).trans rm⟩).val = i.val := by
  have incl : ∀ i : Iio r, i.val ∈ D :=
    fun j => ((Set.ext_iff.mp he j.val).mpr j.property).1
  let b := q.symm ⟨i.val,incl i⟩
  have le : i.val ≤ b.val :=
    segment_le (fun j : Iio r => (q.symm ⟨j.val,incl j⟩).val)
      (fun _ _ e => q.symm.strictMono e) i
  have ge : b.val ≤ i.val := by
    have e := segment_le (fun j => (q j).val) (fun _ _ l => q.strictMono l) b
    simpa [b] using e
  have e : (⟨i.val,(show i.val < r from i.property).trans rm⟩ : Iio m) = b := Subtype.ext (le_antisymm le ge)
  rw [e]
  exact congrArg Subtype.val (q.apply_symm_apply ⟨i.val,incl i⟩)

theorem stretch (ls : Last s) (sub : D ⊆ Iio s) (shape : Shape D k l m)
    (kl : k < l) (lm : l < m) (ms : m < s)
    (hk : k ∈ D) (hl : l ∈ D) (hm : m ∈ D)
    (hr : r < k) (he : D ∩ Iio k = Iio r) :
    ∃ p : Face O, p.Fits ⊤ ∧ range p.f = marked s D ∧
        p.f (p.f (p.f (p.f p.c))) = s := by
  obtain ⟨q⟩ := shape.third
  let A := {z | m < z}
  have hA : A.Nonempty := ⟨s,ms⟩
  let d := wellFounded_lt.min A hA
  have md : m < d := wellFounded_lt.min_mem A hA
  have ds : d ≤ s := WellFounded.min_le wellFounded_lt (show s ∈ A from ms)
  have lo : ∀ i : O, i < d → i ≤ m := fun i hi =>
    le_of_not_gt (fun e => hi.not_ge (WellFounded.min_le wellFounded_lt (show i ∈ A from e)))
  let f : O → O := fun i => if e : i < m then (q ⟨i,e⟩).val else if i = m then s else ⊤
  have low (i : O) (hi : i < m) : f i = (q ⟨i,hi⟩).val := dif_pos hi
  have at_m : f m = s := by simp [f]
  have at_l : f l = m := (low l lm).trans (mapped_value q lm hm shape.second)
  have at_k : f k = l := (low k (kl.trans lm)).trans (mapped_value q (kl.trans lm) hl shape.first)
  have rm := hr.trans (kl.trans lm)
  have at_r : f r = k := (low r rm).trans (mapped_value q rm hk (by
    rw [he]; exact ⟨OrderIso.refl _⟩))
  have last (i : O) (e : m < i) : f i = ⊤ := by simp [f,not_lt.mpr e.le,e.ne']
  have small (i : O) (hi : i < m) : f i < s :=
    (low i hi).trans_lt (show (q ⟨i,hi⟩).val < s from sub (q ⟨i,hi⟩).property)
  refine ⟨⟨d,r,f⟩,⟨(rm.trans md).le,ds.trans_lt ls.lt,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i hi
    rcases (lo i hi).eq_or_lt with e|e
    · exact (congrArg f e).trans_lt (at_m.trans_lt ls.lt)
    exact (small i e).trans ls.lt
  · exact fun i hi => last i (md.trans_le hi)
  · intro i hi
    exact (low i (hi.trans rm)).trans (mapped_fixed q rm he ⟨i,hi⟩)
  · intro i j hij hj
    have im := hij.trans_le (lo j hj)
    change f i < f j
    rw [low i im]
    rcases (lo j hj).eq_or_lt with e|e
    · rw [e,at_m]; exact sub (q ⟨i,im⟩).property
    · rw [low j e]; exact q.strictMono (show (⟨i,im⟩ : Iio m) < ⟨j,e⟩ from hij)
  · intro z hz hd
    rcases le_or_gt z k with e|e
    · exact ⟨r,hz,e.trans_eq at_r.symm⟩
    rcases le_or_gt z l with u|u
    · exact ⟨k,e,u.trans_eq at_k.symm⟩
    rcases le_or_gt z m with v|v
    · exact ⟨l,u,v.trans_eq at_l.symm⟩
    exact ⟨m,v,(hd.trans ds).trans_eq at_m.symm⟩
  · change range f = _
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      rcases lt_trichotomy i m with e|e|e
      · exact Or.inr (Or.inr (by rw [low i e]; exact (q ⟨i,e⟩).property))
      · exact Or.inr (Or.inl ((congrArg f e).trans at_m))
      · exact Or.inl (last i e)
    · intro hy
      rcases (show y = ⊤ ∨ y = s ∨ y ∈ D from hy) with e|e|e
      · exact ⟨d,(last _ md).trans e.symm⟩
      · exact ⟨m,at_m.trans e.symm⟩
      · let i := q.symm ⟨y,e⟩
        exact ⟨i.val,(low i.val i.property).trans (congrArg Subtype.val (q.apply_symm_apply ⟨y,e⟩))⟩
  · change f (f (f (f r))) = s
    rw [at_r,at_k,at_l,at_m]

theorem stretches {ι : Type u} {U : Ultra ι} {d : ι → Set O} (v : Huge U d k l m s) :
    U.many fun x => ∃ p : Face O, p.Fits ⊤ ∧ range p.f = marked s (d x) ∧
        p.f (p.f (p.f (p.f p.c))) < ⊤ := by
  have f := U.both (v.normal.fine _ (v.kl.trans (v.lm.trans v.ms)))
    (U.both (v.normal.fine _ (v.lm.trans v.ms)) (v.normal.fine _ v.ms))
  apply U.mono₃ v.shape f v.gaps
  rintro x h ⟨hk,hl,hm⟩ ⟨r,hr,he⟩
  obtain ⟨p,hp,ef,ev⟩ := stretch v.endpt (v.normal.sub x) h v.kl v.lm v.ms hk hl hm hr he
  exact ⟨p,hp,ef,ev.trans_lt v.endpt.lt⟩

end ThreeHuge.Tree
