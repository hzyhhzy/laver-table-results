import LTF.CHOICE.LiftProjection

/-! The outer forcing of Appendix B.1, over an arbitrary directed
index set. No countability of the internal natural numbers is used.
A node records only its last condition. The good predicate stores the
finite family of alignment requirements at its initial segments. -/
namespace YarnChoice
open LTF.CHOICE.Lift

structure Levels (I : Type) where
  before : I → I → Prop
  reflexive : ∀ i, before i i
  compose : ∀ {i j k}, before i j → before j k → before i k
  upper : ∀ i j, ∃ k, before i k ∧ before j k
  C : I → Type
  Q : ∀ i, Order (C i)
  cut : ∀ {i j}, before i j → Projection (Q i) (Q j)
  same : ∀ {i} (p : C i), (cut (reflexive i)).down p = p
  cascade : ∀ {i j k} (a : before i j) (b : before j k) (p : C k),
    (cut a).down ((cut b).down p) = (cut (compose a b)).down p

namespace Levels
variable {I : Type} (L : Levels I)

structure Admissible where
  good : ∀ i, L.C i → Prop
  closed : ∀ {i p q}, (L.Q i).le q p → good i p → good i q
  raise : ∀ {i j} (a : L.before i j) {p}, good i p →
    ∃ q, (L.cut a).down q = p ∧ good j q

variable {L}

namespace Admissible
variable (A : L.Admissible)

structure Node where
  level : I
  last : L.C level
  valid : A.good level last

variable {A}

def Node.stronger (t u : A.Node) :=
  ∃ l : L.before u.level t.level, (L.Q u.level).le ((L.cut l).down t.last) u.last

def forcing (A : L.Admissible) : Order A.Node where
  le := Node.stronger
  refl t := ⟨L.reflexive _,by rw [L.same]; exact (L.Q _).refl _⟩
  trans := by
    rintro p q r ⟨a,h⟩ ⟨b,k⟩
    exact ⟨L.compose b a,by rw [← L.cascade b a]; exact (L.Q _).trans ((L.cut b).mono h) k⟩

variable {i j k : I} {t u : A.Node}

def Reaches (i : I) (t : A.Node) := L.before i t.level

theorem later (h : A.forcing.le t u) (l : Reaches i u) :
    ∃ a : Reaches i t, (L.Q i).le ((L.cut a).down t.last) ((L.cut l).down u.last) := by
  obtain ⟨b,e⟩ := h
  exact ⟨L.compose l b,by rw [← L.cascade l b]; exact (L.cut l).mono e⟩

theorem extend (t : A.Node) (a : L.before t.level j) :
    ∃ u : A.Node, u.level = j ∧ A.forcing.le u t := by
  obtain ⟨p,e,g⟩ := A.raise a t.valid
  exact ⟨⟨j,p,g⟩,rfl,a,show (L.Q t.level).le ((L.cut a).down p) t.last by
    rw [e]; exact (L.Q _).refl _⟩

/-- Any previously fixed level can be reached below any old node. -/
theorem level_dense (i : I) (t : A.Node) : A.forcing.DenseBelow t (Reaches i) := by
  intro u _
  obtain ⟨j,a,b⟩ := L.upper u.level i
  obtain ⟨v,eq,h⟩ := extend u a
  exact ⟨v,h,show L.before i v.level by rwa [eq]⟩

def Pull (A : L.Admissible) (i : I) (D : L.C i → Prop) (t : A.Node) :=
  ∃ l : Reaches i t, D ((L.cut l).down t.last)

/-- All admissibility requirements survive prefix replacement, since
the spliced condition is stronger in the original order. -/
theorem splice (a : Reaches i t) {p : L.C i}
    (h : (L.Q i).le p ((L.cut a).down t.last)) :
    ∃ u : A.Node, A.forcing.le u t ∧ ∃ b : Reaches i u, (L.cut b).down u.last = p := by
  have s := (L.cut a).strengthen h
  let u : A.Node := ⟨t.level,(L.cut a).splice t.last p,A.closed s t.valid⟩
  refine ⟨u,⟨L.reflexive _,?_⟩,a,(L.cut a).cut h⟩
  change (L.Q _).le ((L.cut (L.reflexive _)).down ((L.cut a).splice t.last p)) _
  rw [L.same]
  exact s

theorem pull_dense (a : Reaches i t) {D : L.C i → Prop}
    (d : (L.Q i).DenseBelow ((L.cut a).down t.last) D) :
    A.forcing.DenseBelow t (A.Pull i D) := by
  intro u h
  obtain ⟨b,e⟩ := later h a
  obtain ⟨p,l,k⟩ := d _ e
  obtain ⟨v,f,c,w⟩ := splice b l
  exact ⟨v,f,c,w.symm ▸ k⟩

theorem pull_global (t : A.Node) {D : L.C i → Prop}
    (d : ∀ p, ∃ q, (L.Q i).le q p ∧ D q) :
    A.forcing.DenseBelow t (A.Pull i D) := by
  intro u h
  obtain ⟨v,l,m⟩ := level_dense i _ u h
  obtain ⟨w,e,p⟩ := pull_dense (D := D) m (fun q _ => d q) v (A.forcing.refl _)
  exact ⟨w,A.forcing.trans e l,p⟩

end Admissible
end Levels
end YarnChoice
