import ThreeHuge.Match

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]


namespace System
variable {S T : System O} {a b : Tree O} {h t : O} (v : S.Full h) (w : T.Full h)

def Total (S T : System O) (h t : O) : Prop :=
  ∀ a ∈ S.V t, ∃ b ∈ T.V t, Link S T h a b

include v w

/-- Transport one candidate root across an existing lower-level correspondence. -/
theorem transport {g : Tree O → Tree O} {r : O → Tree O} (ht : t ≤ h)
    (ha : a ∈ S.V t) (na : a ≠ E)
    (back : Total T S h (S.read a).d)
    (apps : ∀ x ∈ S.V (S.read a).d, ∀ y, Link S T h x y → Link S T h (a.op x) (g y))
    (cuts : ∀ z, z < t → Link S T h (S.res z a) (r z)) :
    T.Sheet t (S.read a) g r := by
  have va := v.sound _ ht a ha na
  have ah := v.up_top ha ht
  have hd := va.fits.dt.le.trans ht
  refine ⟨va.fits,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,e⟩ := back y hy
    exact (Link.mem v w (apps x hx y e.symm) ht).mp (va.child x hx)
  · intro z hz
    exact (Link.mem v w (cuts z hz) (hz.le.trans ht)).mp (v.proj ah (hz.le.trans ht))
  · intro eq y hy
    obtain ⟨x,hx,e⟩ := back y hy
    have r := apps x hx y e.symm
    rw [va.rigid eq x hx] at r
    exact Link.unique v w r e.symm
  · have q := apps E (v.mem _) E (Link.unit v w)
    exact q.step.unit.mp va.unit
  · intro y hy y' hy'
    obtain ⟨x,hx,e⟩ := back y hy
    obtain ⟨x',hx',e'⟩ := back y' hy'
    have f := apps (x.op x') (v.op hx hx' hd) _ (Link.product v w e.symm e'.symm)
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
    have f := (cuts z hz).step.cut y (hy.le.trans (hz.le.trans ht))
    rw [va.coh z hz y hy] at f
    exact Link.unique v w f (cuts y (hy.trans hz))
  · intro z hz y hy
    obtain ⟨x,hx,e⟩ := back y hy
    have f := (apps x hx y e.symm).step.cut z (hz.le.trans ht)
    rw [va.proj z hz x hx] at f
    exact Link.unique v w f (Link.product v w (cuts z hz) (e.symm.step.cut z (hz.le.trans ht)))


theorem extend_link {g : Tree O → Tree O} {r : O → Tree O}
    (ht : t ≤ h) (ha : a ∈ S.V t) (na : a ≠ E)
    (forth : Total S T h (S.read a).d) (back : Total T S h (S.read a).d)
    (apps : ∀ x ∈ S.V (S.read a).d, ∀ y, Link S T h x y → Link S T h (a.op x) (g y))
    (cuts : ∀ z, z < t → Link S T h (S.res z a) (r z))
    (disp : Displays T t (S.read a) g r b) : Link S T h a b := by
  let R : Rel O := fun x y => Link S T h x y ∨ x = a ∧ y = b
  refine ⟨R,?_,.inr ⟨rfl,rfl⟩⟩
  rintro x y (old|⟨rfl,rfl⟩)
  · exact old.step.mono (fun _ _ e => Or.inl e)
  · refine ⟨v.up_top ha ht,w.up_top disp.mem ht,iff_of_false na disp.ne,disp.face.symm,?_,?_,?_⟩
    · intro z hzh
      rcases lt_or_ge z t with hz|hz
      · exact .inl (by rw [disp.proj z hz]; exact cuts z hz)
      · exact .inr ⟨res_eq (v.up ha hz hzh),res_eq (w.up disp.mem hz hzh)⟩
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

theorem total_step (ht : t ≤ h)
    (lower : ∀ z, z < t → Total S T h z) (rev : ∀ z, z < t → Total T S h z) :
    Total S T h t := by
  intro a
  induction a using (pred_wf (O:=O)).induction with
  | h a ih =>
    intro ha
    by_cases ne : a = E
    · subst a; exact ⟨E,w.mem _,Link.unit v w⟩
    have u := v.sound _ ht _ ha ne
    have fd := lower _ u.fits.dt
    have bd := rev _ u.fits.dt
    have ah := v.up_top ha ht
    have goods : ∀ y, ∃ z, ∀ x ∈ S.V (S.read a).d, Link S T h x y → Link S T h (a.op x) z := by
      intro y
      by_cases hy : y ∈ T.V (S.read a).d
      · obtain ⟨x,hx,q⟩ := bd y hy
        obtain ⟨z,_,e⟩ := ih _ (v.lower_app ah ne hx) (u.child x hx)
        refine ⟨z,?_⟩
        intro x' _ q'
        rw [Link.unique w v q'.symm q]
        exact e
      · exact ⟨E,fun x hx q => (hy ((Link.mem v w q (u.fits.dt.le.trans ht)).mp hx)).elim⟩
    choose g hg using goods
    have views : ∀ z, ∃ b, z < t → Link S T h (S.res z a) b := by
      intro z
      by_cases hz : z < t
      · obtain ⟨b,_,e⟩ := lower z hz _ (u.cuts z hz)
        exact ⟨b,fun _ => e⟩
      · exact ⟨E,fun e => (hz e).elim⟩
    choose r hr using views
    have apps : ∀ x ∈ S.V (S.read a).d, ∀ y, Link S T h x y → Link S T h (a.op x) (g y) :=
      fun x hx y => hg y x hx
    obtain ⟨b,hb⟩ := w.realize t ht _ _ _ (transport v w ht ha ne bd apps hr)
    exact ⟨b,hb.mem,extend_link v w ht ha ne fd bd apps hr hb⟩

theorem total_both (ht : t ≤ h) : Total S T h t ∧ Total T S h t := by
  induction t using (show WellFounded ((· < ·) : O → O → Prop) from wellFounded_lt).induction with
  | h t ih =>
    have l := fun z (hz : z < t) => (ih z hz (hz.le.trans ht)).1
    have r := fun z (hz : z < t) => (ih z hz (hz.le.trans ht)).2
    exact ⟨total_step v w ht l r,total_step w v ht r l⟩

theorem total (ht : t ≤ h) : Total S T h t := (total_both v w ht).1

end System
end ThreeHuge.Tree
