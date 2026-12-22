import Rich.Link

noncomputable section
open Cardinal Set
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]
variable {a b : Tree O} {x z t : O}

open System
namespace Jump
variable {p : Face O} {T : System O} (j : Jump p T)
  (small : ∀ z : O, #(X z) ≤ #O)
include j small in
theorem lifted : ∃ g, Lift p g ∧ ∀ a ∈ X p.d, Link (plain O) T p.d a (g a) := by
  have v := plain_full small p.d
  have w := j.full
  have ex : ∀ a, ∃ b, a ∈ X p.d → Link (plain O) T p.d a b := by
    intro a
    by_cases h : a ∈ X p.d
    · obtain ⟨b,_,e⟩ := total v w le_rfl a (plain_mem.mpr h)
      exact ⟨b,fun _ => e⟩
    exact ⟨E,fun e => (h e).elim⟩
  choose g hg using ex
  refine ⟨g,⟨j.fits,fun _ h => (hg _ h).step.right.2.2,
    (hg E (unit_mem _)).step.unit.mp rfl,?_,fun b hb => j.link_crit (hg b hb),
    fun b hb => j.link_act (hg b hb),?_,fun _ h => j.fixed small (hg _ (mem_mono h j.fits.cd)) h⟩,hg⟩
  · intro b hb c hc
    exact Link.unique v w (hg _ (Good.op_mem hb hc)) (Link.product v w (hg b hb) (hg c hc))
  · intro b hb i hi
    have q := (hg b hb).step.cut _ hi
    unfold res at q
    rw [j.index] at q
    exact Link.unique v w q (hg _ (mem_mono (Good.cut_mem hb.2 i) hi))
include j small in
theorem rich_generator (s : CorrectSup (range p.f) T.keep)
    (e : Enough (range p.f) T.keep) : ∃ a, Good a ∧ a.face = p ∧ Rich a := by
  obtain ⟨g,u,hg⟩ := j.lifted small
  obtain ⟨a,v⟩ := u.root small ⊤
  have h := u.ok.cd.trans_lt u.ok.dt
  have eq := (v.face h).trans u.ok.trim_top
  refine ⟨a,v.mem.2,eq,(rich_iff _).mpr ?_⟩
  intro _ _ b hb
  have dom : a.dom = p.d := congrArg Face.d eq
  have act (i : O) : a.act i = p.f i := congrArg (fun k : Face O => k.f i) eq
  rw [dom] at hb
  have row : a.op b = g b := by
    have d := v.row b hb
    rw [cut_of_le le_top,cut_of_le le_top] at d
    exact d
  rw [row]
  refine ⟨?_,(j.rich_link s e small (hg b hb)).mp⟩
  intro i hi y hy w
  rw [dom] at hi hy
  rw [row,act,act]
  exact (j.sup_link s (hg b hb) hi hy).mp w

end Jump

end ThreeHuge.Tree
