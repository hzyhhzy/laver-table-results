import ThreeHuge.System

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

/-!
A bisimulation compares arbitrary numberings of the same local algebra.
Using both directions on the keys is essential for function extensionality.
-/
namespace System
variable {S T : System O} {a b c d : Tree O} {h z : O}

abbrev Rel (O : Type u) := Tree O → Tree O → Prop

structure Step (S T : System O) (h : O) (R : Rel O) (a b : Tree O) : Prop where
  left : a ∈ S.V h
  right : b ∈ T.V h
  unit : a = E ↔ b = E
  face : S.read a = T.read b
  cut : ∀ z, z ≤ h → R (S.res z a) (T.res z b)
  forth : a ≠ E → ∀ x ∈ S.V (S.read a).d, ∃ y ∈ T.V (T.read b).d,
    R x y ∧ R (a.op x) (b.op y)
  back : b ≠ E → ∀ y ∈ T.V (T.read b).d, ∃ x ∈ S.V (S.read a).d,
    R x y ∧ R (a.op x) (b.op y)

def Link (S T : System O) (h : O) (a b : Tree O) : Prop :=
  ∃ R : Rel O, (∀ x y, R x y → Step S T h R x y) ∧ R a b

theorem Step.mono {R R' : Rel O} (v : Step S T h R a b) (q : ∀ x y, R x y → R' x y) :
    Step S T h R' a b := by
  refine ⟨v.left,v.right,v.unit,v.face,fun z hz => q _ _ (v.cut z hz),?_,?_⟩
  · intro n x hx
    obtain ⟨y,hy,w,o⟩ := v.forth n x hx
    exact ⟨y,hy,q _ _ w,q _ _ o⟩
  · intro n y hy
    obtain ⟨x,hx,w,o⟩ := v.back n y hy
    exact ⟨x,hx,q _ _ w,q _ _ o⟩

theorem Link.step (e : Link S T h a b) : Step S T h (Link S T h) a b := by
  obtain ⟨R,f,r⟩ := e
  exact (f a b r).mono (fun x y q => ⟨R,f,q⟩)

theorem Link.symm (e : Link S T h a b) : Link T S h b a := by
  refine ⟨fun b a => Link S T h a b,?_,e⟩
  intro y x q
  have w := Link.step q
  exact ⟨w.right,w.left,w.unit.symm,w.face.symm,w.cut,w.back,w.forth⟩

variable (v : Full S h) (w : Full T h)

theorem Link.unit (v : Full S h) (w : Full T h) : Link S T h E E := by
  refine ⟨fun a b => a = E ∧ b = E,?_,rfl,rfl⟩
  rintro a b ⟨rfl,rfl⟩
  exact ⟨v.mem _,w.mem _,Iff.rfl,v.unit.trans w.unit.symm,fun _ _ => ⟨rfl,rfl⟩,
    fun h => (h rfl).elim,fun h => (h rfl).elim⟩

include v w

theorem Link.unique (r : Link S T h a b) (s : Link S T h a c) : b = c := by
  induction a using (pred_wf (O:=O)).induction generalizing b c with
  | h a ih =>
    have p := r.step
    have q := s.step
    by_cases ne : a = E
    · exact (p.unit.mp ne).trans (q.unit.mp ne).symm
    have nb : b ≠ E := mt p.unit.mpr ne
    have nc : c ≠ E := mt q.unit.mpr ne
    have e := p.face.symm.trans q.face
    refine w.ext b p.right c q.right nb nc e ?_
    intro y hy
    obtain ⟨x,hx,r1,r2⟩ := p.back nb y hy
    obtain ⟨z,hz,s1,s2⟩ := q.forth ne x hx
    have he : y = z := ih x (v.lower_key p.left ne hx) r1 s1
    subst z
    exact ih _ (v.lower_app p.left ne hx) r2 s2

theorem Link.mem (r : Link S T h a b) (hz : z ≤ h) : a ∈ S.V z ↔ b ∈ T.V z := by
  have e := r.step.cut z hz
  constructor
  · intro ha
    rw [res_eq ha] at e
    exact w.from_res r.step.right hz (Link.unique v w e r)
  · intro hb
    rw [res_eq hb] at e
    exact v.from_res r.step.left hz (Link.unique w v e.symm r.symm)

theorem Link.product (r : Link S T h a b) (s : Link S T h c d) :
    Link S T h (a.op c) (b.op d) := by
  have p := r.step
  by_cases ne : a = E
  · rw [p.unit.mp ne,ne,op_unit_left,op_unit_left]; exact s
  have nb : b ≠ E := mt p.unit.mpr ne
  have hd := (v.dt p.left le_rfl ne).le
  obtain ⟨y,_,f,g⟩ := p.forth ne _ (v.proj s.step.left hd)
  have ey := Link.unique v w f (s.step.cut _ hd)
  rw [ey,v.reduce p.left ne s.step.left,p.face, w.reduce p.right nb s.step.right] at g
  exact g

end System
end ThreeHuge.Tree
