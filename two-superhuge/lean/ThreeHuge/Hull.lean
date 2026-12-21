import ThreeHuge.Subset

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Set

variable {ι : Type u} {U : Ultra ι} {I : ι → Set O} {P : ι → Set (Tree O)} {s : O}

/-- Use only as many addresses as there are positions below s. -/
theorem tree_selection (v : Large s) (ls : Last s) {D : ι → Set O}
    (n : Normal U (Iio s) D) :
    ∃ B : ι → Set (Tree O), Normal U (X ⊤) B := by
  obtain ⟨code⟩ := size_top v ls
  let sel := fun x => {a : Tree O | ∃ h : a ∈ X ⊤, (code ⟨a,h⟩).val ∈ D x}
  refine ⟨sel,fun _ _ h => h.choose,?_,?_⟩
  · intro a ha
    exact U.mono (n.fine _ (code ⟨a,ha⟩).property) (fun _ hx => ⟨ha,hx⟩)
  · intro F hf
    have e : U.many fun x => ∀ i ∈ D x, ∀ a : X (⊤ : O), (code a).val = i → F x a.val := by
      apply n.diag
      intro i hi
      by_cases h : ∃ a, (code a).val = i
      · obtain ⟨a,ea⟩ := h
        apply U.mono (hf a a.property)
        intro x hx b eb
        rw [code.injective (Subtype.ext (eb.trans ea.symm))]
        exact hx
      exact U.pure fun _ a e => (h ⟨a,e⟩).elim
    apply U.mono e
    rintro x hx a ⟨ha,he⟩
    exact hx _ he ⟨a,ha⟩ rfl

structure Sampling (U : Ultra ι) (I : ι → Set O) (P : ι → Set (Tree O)) : Prop where
  line : Normal U Set.univ I
  trees : Normal U (X ⊤) P

namespace Sampling
variable (u : Sampling U I P)
include u

theorem coord (i : O) : U.many (fun x => i ∈ I x) := u.line.fine i trivial

theorem actor (a : Tree O) (ha : Good a) : U.many (fun x => a ∈ P x) :=
  u.trees.fine a ⟨le_top,ha⟩

theorem domain (a : Tree O) {t : O} (ha : a ∈ X t) :
    U.many (fun x => a ∈ pieces (P x) t) :=
  U.mono (u.actor a ha.2) (fun _ h => ⟨h,ha⟩)

theorem crosses : U.many fun x =>
    ∀ a ∈ P x, ∀ z ∈ I x, a.crit < z → z ≤ a.dom → ∃ i ∈ I x, i < z ∧ z ≤ a.act i := by
  apply u.trees.diag₂ u.line
  intro a ha z _
  by_cases hl : a.crit < z
  · by_cases hz : z ≤ a.dom
    · have hn : a ≠ E := fun eq => not_top_lt (a:=z) (by rw [eq,unit_crit] at hl; exact hl)
      obtain ⟨i,hi,he⟩ := (Good.check ha.2 hn).fits.crosses z hl hz
      exact U.mono (u.coord i) (fun _ h _ _ => ⟨i,h,hi,he⟩)
    exact U.pure fun _ _ h => (hz h).elim
  exact U.pure fun _ h => (hl h).elim

theorem separate : U.many fun x =>
    ∀ a ∈ P x, ∀ b ∈ P x, a ≠ E → b ≠ E → a.dom = b.dom → a.crit = b.crit →
    (∀ i ∈ I x, a.act i = b.act i) → (∀ y ∈ pieces (P x) a.dom, a.op y = b.op y) → a = b := by
  apply u.trees.diag₂ u.trees
  intro a ha b hb
  apply U.by_contra
  intro hc
  obtain ⟨_,he⟩ := U.exists_mem hc
  simp only [Classical.not_imp] at he
  obtain ⟨na,nb,hd,hcrit,_,_,hne⟩ := he
  have hf : ∀ i, a.act i = b.act i := by
    intro i
    obtain ⟨_,e,hi⟩ := U.together hc (u.coord i)
    simp only [Classical.not_imp] at e
    obtain ⟨_,_,_,_,hh,_⟩ := e
    exact hh i hi
  apply hne
  refine Good.ext ha.2 hb.2 na nb (face_ext hd hcrit hf) ?_
  intro y hy
  obtain ⟨_,e,hx⟩ := U.together hc (u.domain _ hy)
  simp only [Classical.not_imp] at e
  obtain ⟨_,_,_,_,_,hh,_⟩ := e
  exact (op_small hy.1).symm.trans ((hh y hx).trans (op_small (hy.1.trans_eq hd)))


theorem selected : U.many fun x => Selected (I x) (P x) := by
  have hd : U.many fun x => ∀ a ∈ P x, a.dom ∈ I x :=
    u.trees.diag _ fun _ _ => u.coord _
  have hc : U.many fun x => ∀ a ∈ P x, a.crit ∈ I x :=
    u.trees.diag _ fun _ _ => u.coord _
  have hf : U.many fun x => ∀ a ∈ P x, ∀ i ∈ I x, a.act i ∈ I x :=
    u.trees.diag₂ u.line fun _ _ _ _ => u.coord _
  have ho : U.many fun x => ∀ a ∈ P x, ∀ b ∈ P x, a.op b ∈ P x :=
    u.trees.diag₂ u.trees fun _ ha _ hb => u.actor _ (Good.prod ha.2 hb.2)
  have hr : U.many fun x => ∀ a ∈ P x, ∀ z ∈ I x, cut z a ∈ P x :=
    u.trees.diag₂ u.line fun _ ha _ _ => u.actor _ (Good.trunc ha.2 _)
  apply U.mono₃ (U.both (u.actor E unit_good) (u.coord ⊤))
    (U.both (U.both hd hc) hf) (U.both (U.both ho hr) (U.both u.crosses u.separate))
  rintro x ⟨e,t⟩ ⟨⟨d,c⟩,f⟩ ⟨⟨o,r⟩,l,s⟩
  exact ⟨fun _ h => (u.trees.sub x h).2,e,t,d,c,f,o,r,l,s⟩

end Sampling
end ThreeHuge.Tree
