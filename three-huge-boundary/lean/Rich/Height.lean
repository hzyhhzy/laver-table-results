import Rich.Generator
import Rich.Shape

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


theorem stretch4 (ls : Last s) (sub : D ⊆ Iio s) (shape : Shape4 D k l w m)
    (kl : k < l) (lw : l < w) (wm : w < m) (ms : m < s)
    (hk : k ∈ D) (hl : l ∈ D) (hw : w ∈ D) (hm : m ∈ D)
    (hr : r < k) (he : D ∩ Iio k = Iio r) :
    ∃ p : Face O, p.Fits ⊤ ∧ range p.f = marked s D ∧
        p.f (p.f (p.f (p.f (p.f p.c)))) = s := by
  have lm := lw.trans wm
  obtain ⟨q⟩ := shape.fourth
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
  have at_w : f w = m := (low w wm).trans (mapped_value q wm hm shape.third)
  have at_l : f l = w := (low l lm).trans (mapped_value q lm hw shape.second)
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
    rcases le_or_gt z w with h|h
    · exact ⟨l,u,h.trans_eq at_l.symm⟩
    rcases le_or_gt z m with v|v
    · exact ⟨w,h,v.trans_eq at_w.symm⟩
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
  · change f (f (f (f (f r)))) = s
    rw [at_r,at_k,at_l,at_w,at_m]

theorem stretches4 {ι : Type u} {U : Ultra ι} {d : ι → Set O} (v : Huge4 U d k l w m s) :
    U.many fun x => ∃ p : Face O, p.Fits ⊤ ∧ range p.f = marked s (d x) ∧
        p.f (p.f (p.f (p.f (p.f p.c)))) < ⊤ := by
  have ws := v.wm.trans v.ms
  have f := U.both (v.normal.fine _ (v.kl.trans (v.lw.trans ws)))
    (U.both (v.normal.fine _ (v.lw.trans ws)) (U.both (v.normal.fine _ ws) (v.normal.fine _ v.ms)))
  apply U.mono₃ v.shape f v.gaps
  rintro x h ⟨hk,hl,hw,hm⟩ ⟨r,hr,he⟩
  obtain ⟨p,hp,ef,ev⟩ := stretch4 v.endpt (v.normal.sub x) h v.kl v.lw v.wm v.ms hk hl hw hm hr he
  exact ⟨p,hp,ef,ev.trans_lt v.endpt.lt⟩

/-- The only strength used subsequently is that a generator with the five
displayed movements and with hereditary supremum transfer exists. -/
structure Room (a : Tree O) : Prop where
  valid : Good a
  laws : Rich a
  live : a.act (a.act (a.act (a.act (a.act a.crit)))) < ⊤

theorem generator4 {ι : Type u} {U : Ultra ι} {d : ι → Set O} (v : Huge4 U d k l w m s) :
    ∃ a : Tree O, Room a := by
  have big := v.large
  have small := size_all big v.endpt
  obtain ⟨B,hB⟩ := tree_selection big v.endpt v.normal
  have sp : Sampling U (fun x => marked s (d x)) B :=
    ⟨marked_full v.endpt v.normal,hB⟩
  obtain ⟨x,⟨p,hp,eq,surv⟩,⟨sel,full⟩,sup,tests⟩ := U.together (stretches4 v)
    (U.both (U.both sp.selected (sp.filled small)) (U.both sp.correct sp.sufficient))
  rw [← eq] at sel full sup tests
  obtain ⟨a,ha,face,rich⟩ := (Conversion.jump hp sel full).rich_generator small sup tests
  refine ⟨a,ha,rich,?_⟩
  rw [← face] at surv
  exact surv

end ThreeHuge.Tree
