import ThreeHuge.Root
import ThreeHuge.Total

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open ThreeHuge.Tree.System

/-- The extra identities reflect the coordinates suppressed by reindexing. -/
structure Jump (p : Face O) (T : System O) : Prop where
  fits : p.Fits ⊤
  index : T.index = p.f
  full : T.Full p.d
  crit : ∀ a ∈ T.V p.d, a.crit = p.f (T.read a).c
  act : ∀ a ∈ T.V p.d, ∀ i, i < p.d → a.act (p.f i) = p.f ((T.read a).f i)

namespace Jump

variable {p : Face O} {T : System O} {a b : Tree O} (j : Jump p T)
  (small : ∀ z : O, #(X z) ≤ #O)

include j in
theorem link_crit (r : Link (plain O) T p.d a b) : b.crit = p.f a.crit := by
  rw [j.crit b r.step.right,← r.step.face]
  rfl

include j in
theorem link_act (r : Link (plain O) T p.d a b) (i : O) (hi : i < p.d) :
    b.act (p.f i) = p.f (a.act i) := by
  rw [j.act b r.step.right i hi,← r.step.face]
  rfl

include j in
theorem link_dom (r : Link (plain O) T p.d a b) (hn : a ≠ E) : p.f a.dom = b.dom := by
  have e := j.full.dom b r.step.right (mt r.step.unit.mpr hn)
  rw [j.index,← r.step.face] at e
  exact e

include j small in
theorem fixed (r : Link (plain O) T p.d a b) (ha : a ∈ X p.c) : b = a := by
  induction a using (pred_wf (O:=O)).induction generalizing b with
  | h a ih =>
    by_cases hn : a = E
    · exact (r.step.unit.mp hn).trans hn.symm
    have nb := mt r.step.unit.mpr hn
    have h' := r.step.right.2.2
    have ha' : Good a := ha.2
    have hg := (ha'.check hn).fits
    have hd : a.dom < p.c := hg.dt.trans_le ha.1
    have eq : a.dom = b.dom := (j.fits.fixed _ hd).symm.trans (j.link_dom r hn)
    have hc : a.crit = b.crit :=
      (j.fits.fixed _ (hg.cd.trans_lt hd)).symm.trans (j.link_crit r).symm
    have hf : a.face = b.face := by
      refine face_ext eq hc (act_eq ha' h' eq ?_)
      intro i hi
      have e := j.link_act r i ((hi.trans hd).trans_le j.fits.cd)
      rw [j.fits.fixed _ (hi.trans hd),j.fits.fixed _ ((hg.into i hi).trans_le ha.1)] at e
      exact e.symm
    symm
    refine Good.ext ha' h' hn nb hf ?_
    intro x hx
    have v := plain_full small p.d
    have hx' : x ∈ (plain O).V ((plain O).read a).d := plain_mem.mpr hx
    obtain ⟨y,_,f,q⟩ := r.step.forth hn x hx'
    have ey : y = x := ih _ (v.lower_key r.step.left hn hx') f (mem_mono hx hd.le)
    subst y
    have ax := Good.op_mem ha (mem_mono hx hd.le)
    have e := ih _ (v.lower_app r.step.left hn hx') q ax
    rw [op_small hx.1,op_small (hx.1.trans_eq eq)] at e
    exact e.symm

include j small in
theorem lift : ∃ g, Lift p g := by
  have v := plain_full small p.d
  have w := j.full
  have ex : ∀ a, ∃ b, a ∈ X p.d → Link (plain O) T p.d a b := by
    intro a
    by_cases h : a ∈ X p.d
    · obtain ⟨b,_,e⟩ := total v w le_rfl a (plain_mem.mpr h)
      exact ⟨b,fun _ => e⟩
    exact ⟨E,fun e => (h e).elim⟩
  choose g hg using ex
  refine ⟨g,j.fits,fun _ h => (hg _ h).step.right.2.2,
    (hg E (unit_mem _)).step.unit.mp rfl,?_,fun b hb => j.link_crit (hg b hb),
    fun b hb => j.link_act (hg b hb),?_,fun _ h => j.fixed small (hg _ (mem_mono h j.fits.cd)) h⟩
  · intro b hb c hc
    exact Link.unique v w (hg _ (Good.op_mem hb hc)) (Link.product v w (hg b hb) (hg c hc))
  · intro b hb i hi
    have q := (hg b hb).step.cut _ hi
    unfold res at q
    rw [j.index] at q
    exact Link.unique v w q (hg _ (mem_mono (Good.cut_mem hb.2 i) hi))

include j small in
/-- Four successive untruncated movements force the period to reach 32. -/
theorem gives32 (survive : p.f (p.f (p.f (p.f p.c))) < ⊤) :
    ∃ s, (tables s).FirstZero 1 32 := by
  obtain ⟨g,u⟩ := j.lift small
  obtain ⟨a,ha,n,e⟩ := u.generator small
  let A : {b : Tree O // Good b} := ⟨a,ha⟩
  let W := (algebra O).word A
  have base : (W 0).val.crit = p.c := congrArg Face.c e
  have step (k : ℕ) : (W (k+1)).val.crit = p.f (W k).val.crit := by
    change (a.op (W k).val).crit = _
    rw [Good.op_crit ha (W k).property]
    exact congrArg (fun v : Face O => v.f (W k).val.crit) e
  apply (algebra O).period32 A (fun eq => n (congrArg Subtype.val eq))
  intro eq
  have q : (W 4).val.crit = ⊤ := congrArg (fun u => u.val.crit) eq
  rw [step 3,step 2,step 1,step 0,base] at q
  exact survive.ne q

end Jump
end ThreeHuge.Tree
