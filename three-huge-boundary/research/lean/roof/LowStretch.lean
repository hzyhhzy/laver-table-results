import LowRanks

noncomputable section
open Cardinal Set
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]
variable {a b : Tree O} {x z t : O}

variable {k l w m s r : O} {D : Set O}


open Slice

structure PartialShape (D : Set O) (k l w m t : O) : Prop where
  first : HasType (D ∩ Iio l) k
  second : HasType (D ∩ Iio w) l
  third : HasType (D ∩ Iio m) w
  fourth : HasType D t
  lt : w < t
  le : t ≤ m

theorem partialStretch (ls : Last s) (sub : D ⊆ Iio s) (shape : PartialShape D k l w m t)
    (kl : k < l) (lw : l < w) (ms : m < s)
    (hk : k ∈ D) (hl : l ∈ D) (hw : w ∈ D) (hm : m ∈ D)
    (hr : r < k) (he : D ∩ Iio k = Iio r) :
    ∃ p : Face O, p.Fits ⊤ ∧ range p.f = marked s D ∧
        p.f p.c = k ∧ p.f k = l ∧ p.f l = w ∧ p.f w = m ∧ p.f t = s ∧
        ∀ i v, AtRank D i v → p.f i = v := by
  have wt := shape.lt
  have ts := shape.le.trans_lt ms
  have lm := lw.trans wt
  obtain ⟨q⟩ := shape.fourth
  let A := {z | t < z}
  have hA : A.Nonempty := ⟨s,ts⟩
  let d := wellFounded_lt.min A hA
  have md : t < d := wellFounded_lt.min_mem A hA
  have ds : d ≤ s := WellFounded.min_le wellFounded_lt (show s ∈ A from ts)
  have lo : ∀ i : O, i < d → i ≤ t := fun i hi =>
    le_of_not_gt (fun e => hi.not_ge (WellFounded.min_le wellFounded_lt (show i ∈ A from e)))
  let f : O → O := fun i => if e : i < t then (q ⟨i,e⟩).val else if i = t then s else ⊤
  have low (i : O) (hi : i < t) : f i = (q ⟨i,hi⟩).val := dif_pos hi
  have at_m : f t = s := by simp [f]
  have at_w : f w = m := (low w wt).trans (mapped_value q wt hm shape.third)
  have at_l : f l = w := (low l lm).trans (mapped_value q lm hw shape.second)
  have at_k : f k = l := (low k (kl.trans lm)).trans (mapped_value q (kl.trans lm) hl shape.first)
  have rm := hr.trans (kl.trans lm)
  have at_r : f r = k := (low r rm).trans (mapped_value q rm hk (by
    rw [he]; exact ⟨OrderIso.refl _⟩))
  have last (i : O) (e : t < i) : f i = ⊤ := by simp [f,not_lt.mpr e.le,e.ne']
  have small (i : O) (hi : i < t) : f i < s :=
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
    · rw [low j e]; exact q.strictMono (show (⟨i,im⟩ : Iio t) < ⟨j,e⟩ from hij)
  · intro z hz hd
    rcases le_or_gt z k with e|e
    · exact ⟨r,hz,e.trans_eq at_r.symm⟩
    rcases le_or_gt z l with u|u
    · exact ⟨k,e,u.trans_eq at_k.symm⟩
    rcases le_or_gt z w with h|h
    · exact ⟨l,u,h.trans_eq at_l.symm⟩
    rcases le_or_gt z m with v|v
    · exact ⟨w,h,v.trans_eq at_w.symm⟩
    exact ⟨t,shape.le.trans_lt v,(hd.trans ds).trans_eq at_m.symm⟩
  · change range f = _
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      rcases lt_trichotomy i t with e|e|e
      · exact Or.inr (Or.inr (by rw [low i e]; exact (q ⟨i,e⟩).property))
      · exact Or.inr (Or.inl ((congrArg f e).trans at_m))
      · exact Or.inl (last i e)
    · intro hy
      rcases (show y = ⊤ ∨ y = s ∨ y ∈ D from hy) with e|e|e
      · exact ⟨d,(last _ md).trans e.symm⟩
      · exact ⟨t,at_m.trans e.symm⟩
      · let i := q.symm ⟨y,e⟩
        exact ⟨i.val,(low i.val i.property).trans (congrArg Subtype.val (q.apply_symm_apply ⟨y,e⟩))⟩
  · refine ⟨at_r,at_k,at_l,at_w,at_m,?_⟩
    intro i y h
    have it := (order_value q ⟨y,h.1⟩ h.2).symm.trans_lt (q.symm ⟨y,h.1⟩).property
    exact (low _ it).trans (mapped_value q it h.1 h.2)

end ThreeHuge.Tree
