import Almost.Frame

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Frame
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

variable {S T : Frame O} {a c : S.A} {b d : T.A} {z : O}

structure Step (S T : Frame O) (R : S.A → T.A → Prop) (a : S.A) (b : T.A) : Prop where
  left : a ∈ S.V ⊤
  right : b ∈ T.V ⊤
  unit : a = S.e ↔ b = T.e
  face : S.read a = T.read b
  cut : ∀ z, R (S.res z a) (T.res z b)
  forth : a ≠ S.e → ∀ x ∈ S.V (S.read a).d, ∃ y ∈ T.V (T.read b).d,
    R x y ∧ R (S.op a x) (T.op b y)
  back : b ≠ T.e → ∀ y ∈ T.V (T.read b).d, ∃ x ∈ S.V (S.read a).d,
    R x y ∧ R (S.op a x) (T.op b y)

def Link (S T : Frame O) (a : S.A) (b : T.A) : Prop :=
  ∃ R : S.A → T.A → Prop, (∀ x y, R x y → Step S T R x y) ∧ R a b

theorem Step.mono {R R' : S.A → T.A → Prop} (v : Step S T R a b) (q : ∀ x y, R x y → R' x y) :
    Step S T R' a b := by
  refine ⟨v.left,v.right,v.unit,v.face,fun z => q _ _ (v.cut z),?_,?_⟩
  · intro n x hx
    obtain ⟨y,hy,w,o⟩ := v.forth n x hx
    exact ⟨y,hy,q _ _ w,q _ _ o⟩
  · intro n y hy
    obtain ⟨x,hx,w,o⟩ := v.back n y hy
    exact ⟨x,hx,q _ _ w,q _ _ o⟩

theorem Link.step (e : Link S T a b) : Step S T (Link S T) a b := by
  obtain ⟨R,f,r⟩ := e
  exact (f a b r).mono (fun x y q => ⟨R,f,q⟩)

theorem Link.symm (e : Link S T a b) : Link T S b a := by
  refine ⟨fun b a => Link S T a b,?_,e⟩
  intro y x q
  have w := Link.step q
  exact ⟨w.right,w.left,w.unit.symm,w.face.symm,w.cut,w.back,w.forth⟩

variable (v : Sound S) (w : Sound T)

theorem Link.unit (v : Sound S) (w : Sound T) : Link S T S.e T.e := by
  refine ⟨fun a b => a = S.e ∧ b = T.e,?_,rfl,rfl⟩
  rintro a b ⟨rfl,rfl⟩
  exact ⟨v.mem _,w.mem _,iff_of_true rfl rfl,v.unit.trans w.unit.symm,fun z => ⟨v.clear z,w.clear z⟩,
    fun h => (h rfl).elim,fun h => (h rfl).elim⟩

include v w

theorem Link.unique (r : Link S T a b) (s : Link S T a d) : b = d := by
  induction a using v.wf.induction generalizing b d with
  | h a ih =>
    have p := r.step
    have q := s.step
    by_cases ne : a = S.e
    · exact (p.unit.mp ne).trans (q.unit.mp ne).symm
    have nb : b ≠ T.e := mt p.unit.mpr ne
    have nc : d ≠ T.e := mt q.unit.mpr ne
    have e := p.face.symm.trans q.face
    refine w.ext b p.right d q.right nb nc e ?_
    intro y hy
    obtain ⟨x,hx,r1,r2⟩ := p.back nb y hy
    obtain ⟨z,hz,s1,s2⟩ := q.forth ne x hx
    have he : y = z := ih x (v.lower_key p.left ne hx) r1 s1
    subst z
    exact ih _ (v.lower_app p.left ne hx) r2 s2

theorem Link.mem (r : Link S T a b) (z : O) : a ∈ S.V z ↔ b ∈ T.V z := by
  have e := r.step.cut z
  constructor
  · intro ha
    rw [v.res_eq ha] at e
    exact w.from_res r.step.right (Link.unique v w e r)
  · intro hb
    rw [w.res_eq hb] at e
    exact v.from_res r.step.left (Link.unique w v e.symm r.symm)

theorem Link.product (r : Link S T a b) (s : Link S T c d) :
    Link S T (S.op a c) (T.op b d) := by
  have p := r.step
  by_cases ne : a = S.e
  · rw [p.unit.mp ne,ne,v.left,w.left]; exact s
  have nb : b ≠ T.e := mt p.unit.mpr ne
  obtain ⟨y,_,f,g⟩ := p.forth ne _ (v.proj s.step.left (S.read a).d)
  have ey := Link.unique v w f (s.step.cut _)
  rw [ey,v.reduce p.left ne s.step.left,p.face, w.reduce p.right nb s.step.right] at g
  exact g

end ThreeHuge.Almost.Frame
