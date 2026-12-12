import ZPair
/-! A graph uses a single binary relation label. Every label is allowed
    as a vertex. All vertices outside its small support are isolated. -/
set_option autoImplicit false
namespace Zerm.Deck
open Ctx
variable (A : Deck)

def Minimal (r : A.D) (P : A.D → Prop) :=
  ∃ x, P x ∧ ∀ y, P y → ¬A.E r y x
def Well (r : A.D) :=
  ∀ a, (∃ x, A.P a x) → A.Minimal r (A.P a)

structure Graph where
  r : A.D
  wf : A.Well r

structure Node where
  graph : Graph A
  v : A.D

def Links (r s : A.D) (R : A.D → A.D → Prop) (x y : A.D) :=
  (∀ z, A.E r z x → ∃ w, A.E s w y ∧ R z w) ∧
  (∀ w, A.E s w y → ∃ z, A.E r z x ∧ R z w)
def Sim (r s : A.D) (R : A.D → A.D → Prop) :=
  ∀ x y, R x y → A.Links r s R x y

def Bis (r s x y : A.D) := ∃ t, A.E t x y ∧ A.Sim r s (A.E t)
def In (r s x y : A.D) := ∃ z, A.E s z y ∧ A.Bis r s x z

variable {A}
namespace Ctx.df
variable {Γ : Ctx A} {r s u x y : Γ.U → A.D}

theorem well (a : Γ.tm r) : Γ.df fun t => A.Well (r t) := by
  unfold Well Minimal
  apply df.all
  apply df.imp
  · apply df.ex
    exact df.edge (Γ.ext.old Γ.last) Γ.ext.last
  apply df.ex
  refine (df.edge (Γ.ext.old Γ.last) Γ.ext.last).and ?_
  apply df.all
  let Δ := Γ.ext.ext
  exact (df.edge (Δ.old (Γ.ext.old Γ.last)) Δ.last).imp
    (df.e (Δ.old (Γ.ext.old (Γ.old a))) Δ.last (Δ.old Γ.ext.last)).neg

theorem links (a : Γ.tm r) (b : Γ.tm s) (c : Γ.tm u) (d : Γ.tm x) (f : Γ.tm y) :
    Γ.df fun t => A.Links (r t) (s t) (A.E (u t)) (x t) (y t) := by
  unfold Links
  apply df.and
  · apply df.all
    refine (df.e (Γ.old a) Γ.last (Γ.old d)).imp ?_
    apply df.ex
    exact (df.e (Γ.ext.old (Γ.old b)) Γ.ext.last (Γ.ext.old (Γ.old f))).and
      (df.e (Γ.ext.old (Γ.old c)) (Γ.ext.old Γ.last) Γ.ext.last)
  · apply df.all
    refine (df.e (Γ.old b) Γ.last (Γ.old f)).imp ?_
    apply df.ex
    exact (df.e (Γ.ext.old (Γ.old a)) Γ.ext.last (Γ.ext.old (Γ.old d))).and
      (df.e (Γ.ext.old (Γ.old c)) Γ.ext.last (Γ.ext.old Γ.last))

theorem sim (a : Γ.tm r) (b : Γ.tm s) (c : Γ.tm u) :
    Γ.df fun t => A.Sim (r t) (s t) (A.E (u t)) := by
  unfold Sim
  apply df.all
  apply df.all
  exact (df.e (Γ.ext.old (Γ.old c)) (Γ.ext.old Γ.last) Γ.ext.last).imp
    (df.links (Γ.ext.old (Γ.old a)) (Γ.ext.old (Γ.old b)) (Γ.ext.old (Γ.old c))
      (Γ.ext.old Γ.last) Γ.ext.last)

theorem bis (a : Γ.tm r) (b : Γ.tm s) (d : Γ.tm x) (f : Γ.tm y) :
    Γ.df fun t => A.Bis (r t) (s t) (x t) (y t) := by
  unfold Bis
  apply df.ex
  exact (df.e Γ.last (Γ.old d) (Γ.old f)).and (df.sim (Γ.old a) (Γ.old b) Γ.last)

theorem inside (a : Γ.tm r) (b : Γ.tm s) (d : Γ.tm x) (f : Γ.tm y) :
    Γ.df fun t => A.In (r t) (s t) (x t) (y t) := by
  unfold In
  apply df.ex
  exact (df.e (Γ.old b) Γ.last (Γ.old f)).and
    (df.bis (Γ.old a) (Γ.old b) (Γ.old d) Γ.last)
end Ctx.df

theorem oneLow (d : A.D) : A.One (fun z => A.low z d) :=
  fun {Γ _} h => df.rel .earlier h (Γ.con d)
theorem smallLow (d : A.D) : A.Small (fun z => A.low z d) := ⟨d,fun _ h => h⟩
theorem smallEq (d : A.D) : A.Small (fun z => z = d) := by
  obtain ⟨z,l,_⟩ := A.up d d
  exact ⟨z,by rintro _ rfl;exact l⟩

theorem twoBis (r s : A.D) : A.Two (A.Bis r s) :=
  fun {Γ _ _} x y => df.bis (Γ.con r) (Γ.con s) x y
theorem twoIn (r s : A.D) : A.Two (A.In r s) :=
  fun {Γ _ _} x y => df.inside (Γ.con r) (Γ.con s) x y

theorem Well.min {r : A.D} (w : A.Well r) {P : A.D → Prop} (p : A.One P)
    (s : A.Small P) (h : ∃ x, P x) : A.Minimal r P := by
  obtain ⟨b,k⟩ := row p s
  obtain ⟨x,u⟩ := h
  obtain ⟨i,t,v⟩ := w b ⟨x,(k x).mpr u⟩
  exact ⟨i,(k i).mp t,fun a l => v a ((k a).mpr l)⟩

theorem coind {r s x y : A.D} {R : A.D → A.D → Prop} (d : A.Two R) (p : A.Sim r s R)
    (h : R x y) : A.Bis r s x y := by
  let L := fun a => A.low a r ∨ a = x
  let U := fun b => A.low b s ∨ b = y
  let W := fun a b => (L a ∧ U b) ∧ R a b
  have l : A.One L := (oneLow r).or (oneEq x)
  have u : A.One U := (oneLow s).or (oneEq y)
  have k : A.Two W := fun {_ _ _} e f => ((l e).and (u f)).and (d e f)
  obtain ⟨t,m⟩ := encode k ((smallLow r).or (smallEq x)) ((smallLow s).or (smallEq y))
    (fun _ _ g => g.1)
  refine ⟨t,(m _ _).mpr ⟨⟨.inr rfl,.inr rfl⟩,h⟩,?_⟩
  intro a b g
  obtain ⟨f,q⟩ := p a b ((m _ _).mp g).2
  constructor
  · intro z e
    obtain ⟨w,v,i⟩ := f z e
    exact ⟨w,v,(m _ _).mpr ⟨⟨.inl e.low.1,.inl v.low.1⟩,i⟩⟩
  intro w e
  obtain ⟨z,v,i⟩ := q w e
  exact ⟨z,v,(m _ _).mpr ⟨⟨.inl v.low.1,.inl e.low.1⟩,i⟩⟩
end Zerm.Deck
