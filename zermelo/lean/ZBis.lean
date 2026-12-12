import ZGraph
/-! Bisimilarity is the greatest definable bisimulation. -/
set_option autoImplicit false
namespace Zerm.Deck
open Ctx
variable {A : Deck} {r s t x y z : A.D}

theorem Bis.links (h : A.Bis r s x y) : A.Links r s (A.Bis r s) x y := by
  obtain ⟨p,a,d⟩ := h
  obtain ⟨f,g⟩ := d x y a
  constructor
  · intro z e
    obtain ⟨w,u,v⟩ := f z e
    exact ⟨w,u,p,v,d⟩
  intro w e
  obtain ⟨z,u,v⟩ := g w e
  exact ⟨z,u,p,v,d⟩

theorem Bis.ofLinks (h : A.Links r s (A.Bis r s) x y) : A.Bis r s x y := by
  let R := fun a b => A.Bis r s a b ∨ a = x ∧ b = y
  have d : A.Two R := fun {Γ _ _} u v =>
    (twoBis r s u v).or ((df.eq u (Γ.con x)).and (df.eq v (Γ.con y)))
  refine coind d (r:=r) (s:=s) ?_ (.inr ⟨rfl,rfl⟩)
  intro a b k
  have g : A.Links r s (A.Bis r s) a b := by
    rcases k with k|⟨rfl,rfl⟩
    · exact k.links
    · exact h
  constructor
  · intro z e
    obtain ⟨w,v,c⟩ := g.1 z e
    exact ⟨w,v,.inl c⟩
  intro w e
  obtain ⟨z,v,c⟩ := g.2 w e
  exact ⟨z,v,.inl c⟩

theorem Bis.refl (r x : A.D) : A.Bis r r x x := by
  have d : A.Two Eq := fun {_ _ _} a b => df.eq a b
  refine coind d ?_ rfl
  rintro a _ rfl
  exact ⟨fun z e => ⟨z,e,rfl⟩,fun z e => ⟨z,e,rfl⟩⟩

theorem Bis.symm (h : A.Bis r s x y) : A.Bis s r y x := by
  have d : A.Two (fun v u => A.Bis r s u v) := fun {_ _ _} a b => twoBis r s b a
  exact coind d (fun _ _ g => ⟨g.links.2,g.links.1⟩) h

theorem Bis.trans (h : A.Bis r s x y) (k : A.Bis s t y z) : A.Bis r t x z := by
  have d : A.Two fun a c => ∃ b, A.Bis r s a b ∧ A.Bis s t b c := by
    intro Γ a c u v
    apply df.ex
    exact (twoBis r s (Γ.old u) Γ.last).and (twoBis s t Γ.last (Γ.old v))
  refine coind d ?_ ⟨y,h,k⟩
  rintro a c ⟨b,g,l⟩
  constructor
  · intro a' e
    obtain ⟨b',u,f⟩ := g.links.1 a' e
    obtain ⟨c',v,p⟩ := l.links.1 b' u
    exact ⟨c',v,b',f,p⟩
  intro c' e
  obtain ⟨b',u,f⟩ := l.links.2 c' e
  obtain ⟨a',v,p⟩ := g.links.2 b' u
  exact ⟨a',v,b',p,f⟩

theorem In.move {r' s' x' y' : A.D} (d : A.In r s x y)
    (p : A.Bis r r' x x') (q : A.Bis s s' y y') : A.In r' s' x' y' := by
  obtain ⟨z,u,v⟩ := d
  obtain ⟨a,e,f⟩ := q.links.1 _ u
  exact ⟨a,e,(p.symm.trans v).trans f⟩
theorem In.iff {r' s' x' y' : A.D} (p : A.Bis r r' x x') (q : A.Bis s s' y y') :
    A.In r s x y ↔ A.In r' s' x' y' :=
  ⟨fun h => h.move p q,fun h => h.move p.symm q.symm⟩

def related (a b : A.Node) := A.Bis a.graph.r b.graph.r a.v b.v
theorem relatedEquiv (A : Deck) : Equivalence (related (A:=A)) where
  refl _ := Bis.refl _ _
  symm p := Bis.symm p
  trans p q := Bis.trans p q

abbrev Set (A : Deck) := Cls (related (A:=A))
def make (G : A.Graph) (x : A.D) : A.Set := Cls.put _ ⟨G,x⟩
theorem express (X : A.Set) : ∃ (G : A.Graph) (x : A.D), make G x = X :=
  ⟨X.get.graph,X.get.v,X.back⟩
theorem eq_iff (G H : A.Graph) (x y : A.D) :
    make G x = make H y ↔ A.Bis G.r H.r x y :=
  Cls.eq (relatedEquiv A) _ _

noncomputable def mem (X Y : A.Set) := A.In X.get.graph.r Y.get.graph.r X.get.v Y.get.v
theorem mem_iff (G H : A.Graph) (x y : A.D) :
    mem (make G x) (make H y) ↔ A.In G.r H.r x y :=
  In.iff ((Cls.eq (relatedEquiv A) _ ⟨G,x⟩).mp (Cls.back (make G x)))
    ((Cls.eq (relatedEquiv A) _ ⟨H,y⟩).mp (Cls.back (make H y)))

theorem element (X : A.Set) (G : A.Graph) (x : A.D) :
    mem X (make G x) ↔ ∃ y, A.E G.r y x ∧ X = make G y := by
  obtain ⟨H,z,rfl⟩ := express X
  rw [mem_iff,In]
  exact exists_congr fun y => and_congr Iff.rfl (eq_iff ..).symm
theorem child {G : A.Graph} {x y : A.D} (e : A.E G.r y x) : mem (make G y) (make G x) :=
  (element _ _ _).mpr ⟨y,e,rfl⟩

theorem ext (X Y : A.Set) (h : ∀ Z, mem Z X ↔ mem Z Y) : X = Y := by
  obtain ⟨G,x,rfl⟩ := express X
  obtain ⟨H,y,rfl⟩ := express Y
  apply (eq_iff ..).mpr
  apply Bis.ofLinks
  constructor
  · intro z e
    exact (mem_iff ..).mp ((h _).mp (child e))
  intro w e
  obtain ⟨z,q,i⟩ := (mem_iff ..).mp ((h _).mpr (child e))
  exact ⟨z,q,i.symm⟩
end Zerm.Deck
