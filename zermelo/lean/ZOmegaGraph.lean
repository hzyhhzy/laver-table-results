import ZCopy
/-! Internal natural numbers as the values of the initial segments of
    the order on bottom labels. -/
set_option autoImplicit false
namespace Zerm.Deck
open Ctx
variable (A : Deck)

def NatEdge (x y : A.D) := A.isN x ∧ A.isN y ∧ A.lessN x y

theorem numGraph :
    ∃ G : A.Graph, ∀ x y, A.E G.r x y ↔ A.NatEdge x y := by
  have f : A.Two A.NatEdge := fun {_ _ _} x y => (A.oneN x).and
    ((A.oneN y).and (df.rel .ltN x y))
  apply graph f A.smallN A.smallN (fun _ _ h => ⟨h.1,h.2.1⟩)
  intro F p _ h
  by_cases u : ∃ n, F (A.nu n)
  · obtain ⟨n,t,l⟩ := minNum p u
    refine ⟨A.nu n,t,?_⟩
    rintro y e ⟨a,_,b⟩
    obtain ⟨m,rfl⟩ := A.allBase _ a
    exact l m ((A.lt _ _).mp b) e
  obtain ⟨x,s⟩ := h
  refine ⟨x,s,?_⟩
  rintro y _ ⟨_,a,_⟩
  obtain ⟨n,rfl⟩ := A.allBase _ a
  exact u ⟨n,s⟩

noncomputable section
def ng := Classical.choose A.numGraph
theorem ng_iff (x y : A.D) : A.E A.ng.r x y ↔ A.NatEdge x y :=
  Classical.choose_spec A.numGraph x y

def nat (n : A.M.Num) : A.Set := make A.ng (A.nu n)

theorem natEl (T : A.Set) (n : A.M.Num) :
    mem T (A.nat n) ↔ ∃ m, A.M.lt m n ∧ T = A.nat m := by
  unfold nat
  rw [element]
  constructor
  · rintro ⟨y,h,e⟩
    obtain ⟨a,_,b⟩ := (A.ng_iff _ _).mp h
    obtain ⟨m,rfl⟩ := A.allBase _ a
    exact ⟨m,(A.lt ..).mp b,e⟩
  rintro ⟨m,l,e⟩
  exact ⟨_,(A.ng_iff ..).mpr ⟨A.base m,A.base n,(A.lt ..).mpr l⟩,e⟩

theorem natLt {m n : A.M.Num} (h : A.M.lt m n) : mem (A.nat m) (A.nat n) :=
  (A.natEl ..).mpr ⟨m,h,rfl⟩
theorem natInj {m n : A.M.Num} (h : A.nat m = A.nat n) : m = n := by
  rcases NumLaw.casesLt A.pi m n with l|l|l
  · have k := A.natLt l
    rw [h] at k; exact (memIrrefl _ k).elim
  · exact l
  · have k := A.natLt l
    rw [h] at k; exact (memIrrefl _ k).elim
theorem natLtIff (m n : A.M.Num) : mem (A.nat m) (A.nat n) ↔ A.M.lt m n := by
  refine ⟨?_,A.natLt⟩
  intro h
  obtain ⟨k,t,e⟩ := (A.natEl ..).mp h
  exact (A.natInj e).symm ▸ t

def Empty (X : A.Set) := ∀ T, ¬mem T X
def Succ (X Y : A.Set) := ∀ T, mem T Y ↔ mem T X ∨ T = X

theorem natZero : Empty A (A.nat A.M.zero) := by
  intro T h
  obtain ⟨m,k,_⟩ := (A.natEl ..).mp h
  exact NumLaw.notZero A.pi m k

theorem natSuc (n) : Succ A (A.nat n) (A.nat (A.M.suc n)) := by
  intro T
  rw [A.natEl,A.natEl]
  constructor
  · rintro ⟨m,t,h⟩
    rcases (NumLaw.split A.pi m n).mp t with l|l
    · exact .inl ⟨m,l,h⟩
    · subst m;exact .inr h
  rintro (⟨m,t,e⟩|h)
  · exact ⟨m,(NumLaw.split A.pi m n).mpr (.inl t),e⟩
  exact ⟨n,(NumLaw.split A.pi n n).mpr (.inr rfl),h⟩

theorem rangeNat : ∃ w, ∀ X, mem X w ↔ ∃ n, X = A.nat n := by
  obtain ⟨w,t⟩ := gather A.ng A.oneN A.smallN
  refine ⟨w,fun X => (t X).trans ?_⟩
  constructor
  · rintro ⟨x,m,e⟩
    obtain ⟨n,rfl⟩ := A.allBase _ m
    exact ⟨n,e⟩
  rintro ⟨n,e⟩
  exact ⟨_,A.base n,e⟩

def omegaSet := Classical.choose A.rangeNat
theorem omega_iff (X) : mem X A.omegaSet ↔ ∃ n, X = A.nat n :=
  Classical.choose_spec A.rangeNat X

def InductiveSet (X : A.Set) :=
  (∃ Y, A.Empty Y ∧ mem Y X) ∧ ∀ Y, mem Y X → ∃ Z, A.Succ Y Z ∧ mem Z X

theorem omegaInd : A.InductiveSet A.omegaSet := by
  refine ⟨⟨_,A.natZero,(A.omega_iff ..).mpr ⟨_,rfl⟩⟩,?_⟩
  intro Y h
  obtain ⟨n,rfl⟩ := (A.omega_iff ..).mp h
  exact ⟨_,A.natSuc n,(A.omega_iff ..).mpr ⟨_,rfl⟩⟩

theorem omegaLeast (X : A.Set) (h : A.InductiveSet X) : Subset A.omegaSet X := by
  intro T t
  obtain ⟨n,rfl⟩ := (A.omega_iff ..).mp t
  apply inductionN (isMember A.ng X) _ _ n
  · obtain ⟨Y,e,u⟩ := h.1
    have eq : Y = A.nat A.M.zero :=
      ext _ _ fun Z => ⟨fun v => (e Z v).elim,fun v => (A.natZero Z v).elim⟩
    rw [eq] at u; exact u
  intro i v
  obtain ⟨Y,p,t⟩ := h.2 (A.nat i) v
  have eq : Y = A.nat (A.M.suc i) :=
    ext _ _ fun Z => (p Z).trans (A.natSuc i Z).symm
  rw [eq] at t; exact t
end
end Zerm.Deck
