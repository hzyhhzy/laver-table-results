import Almost.Match

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Frame
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

variable {S T : Frame O} {a : S.A} {b : T.A} {t : O} (v : S.Sound) (w : T.Sound)

def Total (S T : Frame O) (t : O) : Prop :=
  ∀ a ∈ S.V t, ∃ b ∈ T.V t, Link S T a b

include v w

/-- Transport one candidate root across an existing lower-level correspondence. -/
theorem transport {g : T.A → T.A} {r : O → T.A} 
    (ha : a ∈ S.V t) (na : a ≠ S.e)
    (back : Total T S (S.read a).d)
    (apps : ∀ x ∈ S.V (S.read a).d, ∀ y, Link S T x y → Link S T (S.op a x) (g y))
    (cuts : ∀ z, z < t → Link S T (S.res z a) (r z)) :
    T.Sheet t (S.read a) g r := by
  have va := v.sound _ a ha na
  have ah := v.up_top ha
  refine ⟨va.fits,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,e⟩ := back y hy
    exact (Link.mem v w (apps x hx y e.symm) t).mp (va.child x hx)
  · intro z hz
    exact (Link.mem v w (cuts z hz) z).mp (v.proj ah z)
  · intro eq y hy
    obtain ⟨x,hx,e⟩ := back y hy
    have r := apps x hx y e.symm
    rw [va.rigid eq x hx] at r
    exact Link.unique v w r e.symm
  · have q := apps S.e (v.mem _) T.e (Link.unit v w)
    exact q.step.unit.mp va.unit
  · intro y hy y' hy'
    obtain ⟨x,hx,e⟩ := back y hy
    obtain ⟨x',hx',e'⟩ := back y' hy'
    have f := apps (S.op x x') (v.op hx hx') _ (Link.product v w e.symm e'.symm)
    rw [va.hom x hx x' hx'] at f
    exact Link.unique v w f (Link.product v w (apps x hx _ e.symm) (apps x' hx' _ e'.symm))
  · intro y hy
    obtain ⟨x,hx,e⟩ := back y hy
    rw [← (apps x hx y e.symm).step.face,e.step.face]
    exact va.crit x hx
  · intro y hy i hi
    obtain ⟨x,hx,e⟩ := back y hy
    rw [← (apps x hx y e.symm).step.face,e.step.face]
    exact va.action x hx i hi
  · intro z hz
    have f := (cuts z hz).step
    have e := va.view z hz
    rw [← f.face]
    exact ⟨fun l => f.unit.mp (e.off l), fun l => mt f.unit.mpr (e.on l),e.crit,e.dom,e.act⟩
  · intro z hz y hy
    have f := (cuts z hz).step.cut y
    rw [va.coh z hz y hy] at f
    exact Link.unique v w f (cuts y (hy.trans hz))
  · intro z hz y hy
    obtain ⟨x,hx,e⟩ := back y hy
    have f := (apps x hx y e.symm).step.cut z
    rw [va.proj z hz x hx] at f
    exact Link.unique v w f (Link.product v w (cuts z hz) (e.symm.step.cut z))


theorem extend_link {g : T.A → T.A} {r : O → T.A}
     (ha : a ∈ S.V t) (na : a ≠ S.e)
    (forth : Total S T (S.read a).d) (back : Total T S (S.read a).d)
    (apps : ∀ x ∈ S.V (S.read a).d, ∀ y, Link S T x y → Link S T (S.op a x) (g y))
    (cuts : ∀ z, z < t → Link S T (S.res z a) (r z))
    (disp : Displays T t (S.read a) g r b) : Link S T a b := by
  let R : S.A → T.A → Prop := fun x y => Link S T x y ∨ x = a ∧ y = b
  refine ⟨R,?_,.inr ⟨rfl,rfl⟩⟩
  rintro x y (old|⟨rfl,rfl⟩)
  · exact old.step.mono (fun _ _ e => Or.inl e)
  · refine ⟨v.up_top ha,w.up_top disp.mem,iff_of_false na disp.ne,disp.face.symm,?_,?_,?_⟩
    · intro z
      rcases lt_or_ge z t with hz|hz
      · exact .inl (by rw [disp.proj z hz]; exact cuts z hz)
      · exact .inr ⟨v.res_eq (v.up ha hz),w.res_eq (w.up disp.mem hz)⟩
    · intro _ k hk
      obtain ⟨j,hj,e⟩ := forth k hk
      refine ⟨j,by rw [disp.face]; exact hj,.inl e,.inl ?_⟩
      rw [disp.app j hj]
      exact apps k hk j e
    · intro _ j hj
      rw [disp.face] at hj
      obtain ⟨k,hk,e⟩ := back j hj
      refine ⟨k,hk,.inl e.symm,.inl ?_⟩
      rw [disp.app j hj]
      exact apps k hk j e.symm

theorem total_step (ht : T.Realize t)
    (lower : ∀ z, z < t → Total S T z) (rev : ∀ z, z < t → Total T S z) :
    Total S T t := by
  intro a
  induction a using v.wf.induction with
  | h a ih =>
    intro ha
    by_cases ne : a = S.e
    · subst a; exact ⟨T.e,w.mem _,Link.unit v w⟩
    have u := v.sound _ _ ha ne
    have fd := lower _ u.fits.dt
    have bd := rev _ u.fits.dt
    have ah := v.up_top ha
    have goods : ∀ y, ∃ z, ∀ x ∈ S.V (S.read a).d, Link S T x y → Link S T (S.op a x) z := by
      intro y
      by_cases hy : y ∈ T.V (S.read a).d
      · obtain ⟨x,hx,q⟩ := bd y hy
        obtain ⟨z,_,e⟩ := ih _ (v.lower_app ah ne hx) (u.child x hx)
        refine ⟨z,?_⟩
        intro x' _ q'
        rw [Link.unique w v q'.symm q]
        exact e
      · exact ⟨T.e,fun x hx q => (hy ((Link.mem v w q (S.read a).d).mp hx)).elim⟩
    choose g hg using goods
    have views : ∀ z, ∃ b, z < t → Link S T (S.res z a) b := by
      intro z
      by_cases hz : z < t
      · obtain ⟨b,_,e⟩ := lower z hz _ (u.cuts z hz)
        exact ⟨b,fun _ => e⟩
      · exact ⟨T.e,fun e => (hz e).elim⟩
    choose r hr using views
    have apps : ∀ x ∈ S.V (S.read a).d, ∀ y, Link S T x y → Link S T (S.op a x) (g y) :=
      fun x hx y => hg y x hx
    obtain ⟨b,hb⟩ := ht _ _ _ (transport v w ha ne bd apps hr)
    exact ⟨b,hb.mem,extend_link v w ha ne fd bd apps hr hb⟩

/-- Only the lower levels require realization in both directions. -/
theorem total_both {s : O} (p : ∀ z, z < s → S.Realize z)
    (q : ∀ z, z < s → T.Realize z) (ht : t < s) :
    Total S T t ∧ Total T S t := by
  induction t using (show WellFounded ((· < ·) : O → O → Prop) from wellFounded_lt).induction with
  | h t ih =>
    have l := fun z (hz : z < t) => (ih z hz (hz.trans ht)).1
    have r := fun z (hz : z < t) => (ih z hz (hz.trans ht)).2
    exact ⟨total_step v w (q _ ht) l r,total_step w v (p _ ht) r l⟩

end ThreeHuge.Almost.Frame
