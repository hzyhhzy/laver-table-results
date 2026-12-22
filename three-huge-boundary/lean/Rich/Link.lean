import Rich.Sample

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
    (s : CorrectSup (range p.f) T.keep) (e : Enough (range p.f) T.keep)
    (sm : ∀ z : O, #(X z) ≤ #O)

include j s in
theorem sup_link (r : Link (plain O) T p.d a b)
    (hx : x < p.d) (hz : z < p.d) :
    SupAt a x z ↔ SupAt b (p.f x) (p.f z) := by
  rw [← s b r.step.right.1 _ (mem_range_self x) _ (mem_range_self z)]
  constructor
  · intro v
    constructor
    · intro i hi l
      obtain ⟨k,hk,rfl⟩ := j.fits.pre hx.le hi l
      rw [j.link_act r _ (hk.trans hx)]
      exact j.fits.incl (v.bound _ hk)
    · intro w hw l
      obtain ⟨k,hk,rfl⟩ := j.fits.pre hz.le hw l
      obtain ⟨i,hi,li⟩ := v.cofinal _ hk
      refine ⟨p.f i,mem_range_self i,j.fits.mono _ _ hi hx,?_⟩
      rw [j.link_act r _ (hi.trans hx)]
      exact j.fits.mono _ _ li ((v.bound i hi).trans_lt hz)
  · intro v
    constructor
    · intro i hi
      have g := v.bound _ (mem_range_self i) (j.fits.mono _ _ hi hx)
      rw [j.link_act r _ (hi.trans hx)] at g
      have ge : a.act i < p.d := lt_of_not_ge fun h => by
        rw [j.fits.stop _ h] at g
        exact (j.fits.into z hz).not_ge g
      exact (j.fits.le_iff ge.le).mp g
    · intro w hw
      obtain ⟨i,hi,l,li⟩ := v.cofinal _ (mem_range_self w) (j.fits.mono _ _ hw hz)
      obtain ⟨k,hk,rfl⟩ := j.fits.pre hx.le hi l
      rw [j.link_act r _ (hk.trans hx)] at li
      exact ⟨k,hk,lt_of_not_ge fun h => li.not_ge (j.fits.incl h)⟩

include j s e sm in
/-- All levels of heredity are reflected at once. -/
theorem rich_link (r : Link (plain O) T p.d a b) : Rich a ↔ Rich b := by
  induction a using (pred_wf (O:=O)).induction generalizing b with
  | h a ih =>
    by_cases na : a = E
    · rw [r.step.unit.mp na,na]
    have nb := mt r.step.unit.mpr na
    have v := plain_full sm p.d
    have ha : a ∈ X p.d := plain_mem.mp r.step.left
    have hb : Good b := r.step.right.2.2
    have lt := (ha.2.scope na).trans_le ha.1
    have de := j.link_dom r na
    constructor
    · intro ra
      apply e b r.step.right.1
      intro y hy yb
      have yr : y ∈ T.V (T.read b).d := by
        refine ⟨hy,?_⟩
        rw [j.full.dom _ r.step.right nb]
        exact yb
      obtain ⟨x,hx,f,g⟩ := r.step.back nb y yr
      have c := (rich_iff a).mp ra ha.2 na x (plain_mem.mp hx)
      refine ⟨?_,fun h => (ih _ (v.lower_app r.step.left na hx) g).mp
        (c.2 ((ih _ (v.lower_key r.step.left na hx) f).mpr h))⟩
      intro i hi il z hz zl w
      rw [← de] at il zl
      obtain ⟨i,ti,rfl⟩ := j.fits.pre lt.le hi il
      obtain ⟨z,tz,rfl⟩ := j.fits.pre lt.le hz zl
      rw [j.link_act r i (ti.trans lt),j.link_act r z (tz.trans lt)]
      have k := c.1 i ti z tz ((j.sup_link s f (ti.trans lt) (tz.trans lt)).mpr w)
      exact (j.sup_link s g ((ha.2.into na ti).trans_le ha.1)
        ((ha.2.into na tz).trans_le ha.1)).mp k
    · intro rb
      apply (rich_iff _).mpr
      intro _ _ x hx
      have xr : x ∈ (plain O).V ((plain O).read a).d := plain_mem.mpr hx
      obtain ⟨y,hy,f,g⟩ := r.step.forth na x xr
      have c := (rich_iff b).mp rb hb nb y (j.full.key r.step.right nb hy)
      refine ⟨?_,fun h => (ih _ (v.lower_app r.step.left na xr) g).mpr
        (c.2 ((ih _ (v.lower_key r.step.left na xr) f).mp h))⟩
      intro i ti z tz w
      have k := c.1 (p.f i) ((j.fits.mono _ _ ti lt).trans_eq de)
        (p.f z) ((j.fits.mono _ _ tz lt).trans_eq de)
        ((j.sup_link s f (ti.trans lt) (tz.trans lt)).mp w)
      rw [j.link_act r i (ti.trans lt),j.link_act r z (tz.trans lt)] at k
      exact (j.sup_link s g ((ha.2.into na ti).trans_le ha.1)
        ((ha.2.into na tz).trans_le ha.1)).mpr k

end Jump

end ThreeHuge.Tree
