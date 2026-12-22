import ThreeHuge.Bound

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Set

/-- Finite paths through a non-rigid branch suffice to distinguish trees.
A completely rigid node is a leaf in this description even though its
lookup table may have a large domain. -/
inductive Covered (s : Set O) (D : Set (Tree O)) : Tree O → Prop where
  | nil : Covered s D E
  | rigid (a : Tree O) (hd : a.dom ∈ s) (hc : a.crit = a.dom) : Covered s D a
  | split (a : Tree O) (hd : a.dom ∈ s) (hc : a.crit ∈ s)
      (hf : ∀ i, i < a.dom → i ∈ s ∧ a.act i ∈ s) (keys : X a.dom ⊆ D)
      (children : ∀ b ∈ X a.dom, Covered s D (a.tab b)) : Covered s D a

variable {s s' : Set O} {D D' : Set (Tree O)} {a b : Tree O}

theorem Covered.mono (v : Covered s D a) (hs : s ⊆ s') (hD : D ⊆ D') : Covered s' D' a := by
  induction v with
  | nil => exact .nil
  | rigid a hd hc => exact .rigid _ (hs hd) hc
  | split a hd hc hf h _ ih =>
    exact .split _ (hs hd) (hs hc) (fun i e => ⟨hs (hf i e).1,hs (hf i e).2⟩) (h.trans hD) ih

theorem Covered.head (v : Covered s D a) (ha : a ≠ E) : a.crit ∈ s ∧ a.dom ∈ s := by
  cases v with
  | nil => contradiction
  | rigid a hd hc => exact ⟨hc ▸ hd,hd⟩
  | split _ hd hc => exact ⟨hc,hd⟩

theorem Covered.data (v : Covered s D a) (ha : a.crit ≠ a.dom) :
    (∀ i, i < a.dom → i ∈ s ∧ a.act i ∈ s) ∧ X a.dom ⊆ D ∧
      ∀ b ∈ X a.dom, Covered s D (a.tab b) := by
  cases v with
  | nil => exact (ha rfl).elim
  | rigid _ _ h => contradiction
  | split _ _ _ hf h k => exact ⟨hf,h,k⟩

def atPath (a : Tree O) : List D → Tree O
  | [] => a
  | b :: bs => atPath (a.tab b.val) bs

def diagKey (s : Set O) (a : Tree O) (i j : s) : Prop :=
  a ≠ E ∧ a.crit = i.val ∧ a.dom = j.val

def matrix (s : Set O) (D : Set (Tree O)) (a : Tree O) :
    Set (List D × s × s) × Set (List D × s × s) :=
  ( {p | diagKey s (atPath a p.1) p.2.1 p.2.2},
    {p | (atPath a p.1).act p.2.1.val = p.2.2.val} )

theorem matrix_child (h : matrix s D a = matrix s D b) {k : Tree O} (hk : k ∈ D) :
    matrix s D (a.tab k) = matrix s D (b.tab k) := by
  apply Prod.ext
  · ext p
    exact Set.ext_iff.mp (congrArg Prod.fst h) (⟨k,hk⟩::p.1,p.2)
  · ext p
    exact Set.ext_iff.mp (congrArg Prod.snd h) (⟨k,hk⟩::p.1,p.2)

theorem matrix_head (v : Covered s D a) (hn : a ≠ E) (h : matrix s D a = matrix s D b) :
    b ≠ E ∧ b.crit = a.crit ∧ b.dom = a.dom := by
  obtain ⟨hc,hd⟩ := v.head hn
  exact (Set.ext_iff.mp (congrArg Prod.fst h) ([],⟨_,hc⟩,⟨_,hd⟩)).mp ⟨hn,rfl,rfl⟩


theorem matrix_inj (ha : Good a) (hb : Good b) (v : Covered s D a) (w : Covered s D b)
    (h : matrix s D a = matrix s D b) : a = b := by
  induction a using (child_wf (O:=O)).induction generalizing b with
  | h a ih =>
    by_cases hn : a = E
    · by_cases he : b = E
      · exact hn.trans he.symm
      · exact ((matrix_head w he h.symm).1 hn).elim
    obtain ⟨hn',hc,hd⟩ := matrix_head v hn h
    have hf : a.face = b.face := by
      refine face_ext hd.symm hc.symm (act_eq ha hb hd.symm ?_)
      intro i hi
      by_cases hrig : a.crit = a.dom
      · have hrig' : b.crit = b.dom := hc.trans (hrig.trans hd.symm)
        exact ((ha.check hn).fits.fixed i (hi.trans_eq hrig.symm)).trans
          ((hb.check hn').fits.fixed i (hi.trans_eq (hrig.symm.trans hc.symm))).symm
      obtain ⟨si,sf⟩ := (v.data hrig).1 i hi
      exact ((Set.ext_iff.mp (congrArg Prod.snd h) ([],⟨i,si⟩,⟨a.act i,sf⟩)).mp rfl).symm
    refine ha.ext hb hn hn' hf ?_
    intro k hk
    have hk' : k ∈ X b.dom := hd.symm ▸ hk
    by_cases hrig : a.crit = a.dom
    · have hrig' : b.crit = b.dom := hc.trans (hrig.trans hd.symm)
      exact ((ha.check hn).rules.rigid hrig k hk).trans
        ((hb.check hn').rules.rigid hrig' k hk').symm
    have hrig' : b.crit ≠ b.dom := fun e => hrig (hc.symm.trans (e.trans hd))
    apply ih _ ⟨hn,k,rfl⟩ (ha.tab_mem hn hk).2 (hb.tab_mem hn' hk').2
      ((v.data hrig).2.2 k hk) ((w.data hrig').2.2 k hk')
    exact matrix_child h ((v.data hrig).2.1 hk)

theorem covered_small {u : O} (hs : Large u) (hw : #s < width u) (hd : #D < width u)
    {B : Set (Tree O)} (hb : ∀ a ∈ B, Good a ∧ Covered s D a) :
    #B < width u := by
  let f := fun a : B => matrix s D a.val
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (matrix_inj (hb x x.property).1 (hb y y.property).1
      (hb x x.property).2 (hb y y.property).2 h)
  have hx : #(List D × s × s) < width u := by
    simp only [mk_prod, lift_id]
    exact mul_lt_of_lt hs.unct.le ((mk_list_le_max _).trans_lt (max_lt hs.unct hd))
      (mul_lt_of_lt hs.unct.le hw hw)
  refine (mk_le_of_injective inj).trans_lt ?_
  rw [mk_prod, lift_id]
  exact mul_lt_of_lt hs.unct.le (hs.pow hx) (hs.pow hx)

def prior (t : O) : Set (Tree O) := ⋃ d : Iio t, X d.val

theorem mem_prior {d t : O} (h : d < t) : X d ⊆ prior t :=
  subset_iUnion (fun i : Iio t => X i.val) ⟨d,h⟩

theorem ordinary_covered {t : O} (ha : a ∈ X t) : Covered (Iio t) (prior t) a := by
  induction a using (child_wf (O:=O)).induction with
  | h a ih =>
    by_cases hn : a = E
    · subst a; exact .nil
    have hg := Good.check ha.2 hn
    have hd : a.dom < t := hg.fits.dt.trans_le ha.1
    refine .split a hd (hg.fits.cd.trans_lt hd) (fun i h =>
      ⟨h.trans hd,(hg.fits.into i h).trans_le ha.1⟩) (mem_prior hd) ?_
    exact fun b hb => ih (a.tab b) ⟨hn,b,rfl⟩ (mem_mono (hg.child b hb) ha.1)

theorem ordinary_small {u t : O} (h : Large u) (ht : t < u) : #(X t) < width u := by
  induction t using (show WellFounded ((· < ·) : O → O → Prop) from wellFounded_lt).induction with
  | h t ih =>
    have hp : #(prior t) < width u :=
      h.union (h.init t ht) (fun i : Iio t => ih _ i.property (i.property.trans ht))
    exact covered_small h (h.init t ht) hp (fun _ ha => ⟨ha.2,ordinary_covered ha⟩)

theorem prior_small {u t : O} (h : Large u) (ht : t < u) : #(prior t) < width u :=
  h.union (h.init t ht) fun i : Iio t => ordinary_small h (i.property.trans ht)

end ThreeHuge.Tree
