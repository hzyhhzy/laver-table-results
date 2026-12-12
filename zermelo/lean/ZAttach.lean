import ZBis
/-! Add a small new layer to a well-founded graph. -/
set_option autoImplicit false
namespace Zerm.Deck
open Ctx
variable {A : Deck}

theorem fresh {r z : A.D} (h : A.low r z) {x : A.D} (l : A.atLine x z) : ¬A.low x r :=
  fun q => asymm h ((A.move l _).1.mp q)

theorem graph {P : A.D → A.D → Prop} (p : A.Two P) {U V : A.D → Prop}
    (u : A.Small U) (v : A.Small V) (b : ∀ x y, P x y → U x ∧ V y)
    (wf : ∀ F : A.D → Prop, A.One F → A.Small F → (∃ x, F x) →
      ∃ x, F x ∧ ∀ y, F y → ¬P y x) :
    ∃ H : A.Graph, ∀ x y, A.E H.r x y ↔ P x y := by
  obtain ⟨r,e⟩ := encode p u v b
  have w : A.Well r := by
    intro z h
    obtain ⟨x,l,t⟩ := wf _ (oneP z) (smallP z) h
    exact ⟨x,l,fun y a c => t _ a ((e ..).mp c)⟩
  exact ⟨⟨r,w⟩,e⟩

theorem attach (G : A.Graph) {D : A.D → Prop} (d : A.One D) (s : A.Small D)
    (away : ∀ x, D x → ¬A.low x G.r)
    {R : A.D → A.D → Prop} (f : A.Two R)
    {L : A.D → Prop} (l : A.Small L) (u : ∀ x y, R x y → L x ∧ ¬D x ∧ D y) :
    ∃ H : A.Graph, (∀ x y, A.E H.r x y ↔ A.E G.r x y ∨ R x y) ∧
      ∀ x, ¬D x → make H x = make G x := by
  let T := fun x y => A.E G.r x y ∨ R x y
  have g : A.Two T := fun {_ _ _} a b => (twoE G.r a b).or (f a b)
  have wf : ∀ F, A.One F → A.Small F → (∃ x, F x) → ∃ x, F x ∧ ∀ y, F y → ¬T y x := by
    intro F p t h
    by_cases q : ∃ x, F x ∧ ¬D x
    · obtain ⟨x,e,m⟩ := G.wf.min (p.and d.neg) (t.sub fun _ b => b.1) q
      refine ⟨x,e.1,?_⟩
      rintro y k (a|a)
      · exact m y ⟨k,fun c => away y c a.low.1⟩ a
      · exact e.2 (u y x a).2.2
    obtain ⟨x,e⟩ := h
    refine ⟨x,e,?_⟩
    rintro y k (a|a)
    · exact q ⟨x,e,fun c => away x c a.low.2⟩
    · exact q ⟨y,k,(u y x a).2.1⟩
  obtain ⟨H,h⟩ := graph g ((smallLow G.r).or l) ((smallLow G.r).or s) (by
    rintro x y (e|e)
    · exact ⟨.inl e.low.1,.inl e.low.2⟩
    exact ⟨.inr (u _ _ e).1,.inr (u _ _ e).2.2⟩) wf
  refine ⟨H,h,?_⟩
  intro x k
  have b : A.Two (fun y z => y = z ∧ ¬D y) :=
    fun {_ _ _} a v => (df.eq a v).and (d a).neg
  apply (eq_iff ..).mpr
  refine coind b ?_ ⟨rfl,k⟩
  rintro y _ ⟨rfl,a⟩
  constructor
  · intro z e
    have v := ((h _ _).mp e).resolve_right (fun c => a (u _ _ c).2.2)
    exact ⟨z,v,rfl,fun c => away _ c v.low.1⟩
  exact fun z e => ⟨z,(h _ _).mpr (.inl e),rfl,fun c => away _ c e.low.1⟩

/-- Take a set of the values at all selected vertices. -/
theorem gather (G : A.Graph) {P : A.D → Prop} (p : A.One P) (l : A.Small P) :
    ∃ Z : A.Set, ∀ X, mem X Z ↔ ∃ x, P x ∧ X = make G x := by
  obtain ⟨d,t⟩ := l
  obtain ⟨a,h,k⟩ := A.up G.r d
  have f : A.Two (fun x y => P x ∧ y=a) :=
    fun {_ _ _} u v => (p u).and (oneEq a v)
  have e (x) (b : P x) : x ≠ a := by
    rintro rfl;exact asymm k (t _ b)
  obtain ⟨H,u,v⟩ := attach G (oneEq a) (smallEq a) (by rintro _ rfl; exact asymm h) f
    ⟨d,t⟩ (fun _ _ q => ⟨q.1,e _ q.1,q.2⟩)
  refine ⟨make H a,?_⟩
  intro X
  rw [element]
  constructor
  · rintro ⟨x,b,rfl⟩
    have c := ((u _ _).mp b).resolve_left (fun g => asymm h g.low.2)
    exact ⟨x,c.1,v x (e _ c.1)⟩
  rintro ⟨x,b,rfl⟩
  exact ⟨x,(u ..).mpr (.inr ⟨b,rfl⟩),(v x (e _ b)).symm⟩

theorem separate (G : A.Graph) (a : A.D) (F : A.Set → Prop)
    (p : A.One (fun x => F (make G x))) :
    ∃ Z, ∀ X, mem X Z ↔ mem X (make G a) ∧ F X := by
  have d : A.One (fun x => A.E G.r x a) :=
    fun {Γ _} u => twoE G.r u (Γ.con a)
  obtain ⟨Z,t⟩ := gather G (d.and p) ((smallLow G.r).sub fun _ h => h.1.low.1)
  refine ⟨Z,fun X => ?_⟩
  rw [t,element]
  constructor
  · rintro ⟨x,⟨h,l⟩,rfl⟩
    exact ⟨⟨x,h,rfl⟩,l⟩
  rintro ⟨⟨x,h,rfl⟩,l⟩
  exact ⟨x,⟨h,l⟩,rfl⟩
end Zerm.Deck
