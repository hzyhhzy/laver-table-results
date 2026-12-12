import ZDef
/-! Predicates of one or two free arguments and the small-domain principle. -/
set_option autoImplicit false
namespace Zerm.Deck
variable (A : Deck)
open Ctx

def One (P : A.D → Prop) : Prop :=
  ∀ ⦃Γ : Ctx A⦄ ⦃x⦄, Γ.tm x → Γ.df (fun t => P (x t))
def Two (P : A.D → A.D → Prop) : Prop :=
  ∀ ⦃Γ : Ctx A⦄ ⦃x y⦄, Γ.tm x → Γ.tm y → Γ.df (fun t => P (x t) (y t))
def Small (P : A.D → Prop) := ∃ z, ∀ x, P x → A.low x z

variable {A} {P Q : A.D → Prop}
theorem One.ofDF (p : A.One P) :
    ∃ a v, ∀ x, P x ↔ A.B.holds a (push x v) := by
  let Γ := Ctx.unit A
  obtain ⟨a,u,l,h⟩ := p Γ.last
  obtain ⟨w,ρ,_,v⟩ := liftEnv u l
  exact ⟨a.rename ρ,(fun i => w i ()),fun x => (h ((),x)).trans (A.B.ren _ _ _ _ (v () x)).symm⟩

theorem One.and (p : A.One P) (q : A.One Q) : A.One (fun x => P x ∧ Q x) :=
  fun {_ _} h => (p h).and (q h)
theorem One.or (p : A.One P) (q : A.One Q) : A.One (fun x => P x ∨ Q x) :=
  fun {_ _} h => (p h).or (q h)
theorem One.neg (p : A.One P) : A.One (fun x => ¬P x) := fun {_ _} h => (p h).neg
theorem One.equiv (p : A.One P) (e : ∀ x, P x ↔ Q x) : A.One Q :=
  fun {_ _} h => (p h).equiv fun _ => e _
theorem Small.sub (p : A.Small P) (h : ∀ x, Q x → P x) : A.Small Q := by
  obtain ⟨z,k⟩ := p
  exact ⟨z,fun x q => k _ (h x q)⟩
theorem Small.or (p : A.Small P) (q : A.Small Q) : A.Small (fun x => P x ∨ Q x) := by
  obtain ⟨a,u⟩ := p
  obtain ⟨b,v⟩ := q
  obtain ⟨z,i,j⟩ := A.up a b
  exact ⟨z,fun x e => e.elim (fun t => A.trans (u x t) i) (fun t => A.trans (v x t) j)⟩
theorem Small.withBound (p : A.Small P) : ∃ z, ¬A.isN z ∧ ∀ x, P x → A.low x z := by
  obtain ⟨a,h⟩ := p
  obtain ⟨b,k,_⟩ := A.up a a
  exact ⟨b,A.notBase k,fun x e => A.trans (h x e) k⟩

theorem fillAt (p : A.One P) {z : A.D} (nz : ¬A.isN z) :
    ∃ b, A.atLine b z ∧ ∀ x, (A.P b x ↔ A.low x z ∧ P x) := by
  obtain ⟨a,v,f⟩ := p.ofDF
  obtain ⟨b,e,h⟩ := A.fill z nz a v
  refine ⟨b,e,fun x => ?_⟩
  have q := (A.move e x).2
  exact ⟨fun g => ⟨q.mp (A.lower g),(f x).mpr ((h x (A.lower g)).mp g)⟩,
    fun g => (h x (q.mpr g.1)).mpr ((f x).mp g.2)⟩

theorem rowAt (p : A.One P) {z : A.D} (nz : ¬A.isN z) (l : ∀ x, P x → A.low x z) :
    ∃ b, A.atLine b z ∧ ∀ x, (A.P b x ↔ P x) := by
  obtain ⟨b,e,h⟩ := fillAt p nz
  exact ⟨b,e,fun x => (h x).trans ⟨And.right,fun t => ⟨l x t,t⟩⟩⟩

theorem row (p : A.One P) (s : A.Small P) : ∃ b, ∀ x, A.P b x ↔ P x := by
  obtain ⟨_,h,l⟩ := s.withBound
  obtain ⟨b,_,u⟩ := rowAt p h l
  exact ⟨b,u⟩

theorem inductionN (p : A.One P) (z : P (A.nu A.M.zero))
    (step : ∀ x, P (A.nu x) → P (A.nu (A.M.suc x))) (n) : P (A.nu n) := by
  obtain ⟨b,k,_⟩ := A.up A.o A.o
  obtain ⟨a,_,e⟩ := fillAt p (A.notBase k)
  have f (x) : A.P a (A.nu x) ↔ P (A.nu x) :=
    (e _).trans ⟨And.right,fun h => ⟨A.first (A.base x) (A.notBase k),h⟩⟩
  exact (f n).mp (A.rowInd a ((f _).mpr z) (fun i h => (f _).mpr (step i ((f _).mp h))) n)

theorem minNum (p : A.One P) (h : ∃ x, P (A.nu x)) :
    ∃ x, P (A.nu x) ∧ ∀ y, A.M.lt y x → ¬P (A.nu y) := by
  let Q := fun b => ∀ y, A.isN y → A.lessN y b → ¬P y
  have q : A.One Q := by
    intro Γ x a
    unfold Q
    apply df.all
    exact (df.rel .base Γ.last Γ.last).imp
      ((df.rel .ltN Γ.last (Γ.old a)).imp (p Γ.last).neg)
  have s (x) : Q (A.nu x) ↔ ∀ y, A.M.lt y x → ¬P (A.nu y) := by
    constructor
    · exact fun f y u => f _ (A.base y) ((A.lt ..).mpr u)
    intro f y hy
    obtain ⟨i,rfl⟩ := A.allBase _ hy
    exact fun v => f _ ((A.lt ..).mp v)
  apply Classical.byContradiction
  intro no
  have a : Q (A.nu A.M.zero) := (s _).mpr fun y f => (NumLaw.notZero A.pi y f).elim
  have b : ∀ x, Q (A.nu x) → Q (A.nu (A.M.suc x)) := by
    intro x e
    apply (s _).mpr
    intro y f r
    rcases (NumLaw.split A.pi y x).mp f with t|t
    · exact (s _).mp e y t r
    · subst y; exact no ⟨x,r,(s _).mp e⟩
  obtain ⟨x,d⟩ := h
  exact (s _).mp (inductionN q a b (A.M.suc x)) x ((NumLaw.split A.pi x x).mpr (.inr rfl)) d

theorem oneP (z : A.D) : A.One (A.P z) :=
  fun {Γ} {_} h => df.edge (Γ.con z) h
theorem smallP (z : A.D) : A.Small (A.P z) := ⟨z,fun _ h => A.lower h⟩
theorem oneEq (z : A.D) : A.One (fun x => x = z) := fun {Γ} {_} h => df.eq h (Γ.con z)
theorem oneLine (z : A.D) : A.One (fun x => A.atLine x z) :=
  fun {Γ} {_} h => df.rel .line h (Γ.con z)
theorem smallLine (z : A.D) : A.Small (fun x => A.atLine x z) := by
  obtain ⟨y,v,_⟩ := A.up z z
  exact ⟨y,fun _ e => ((A.move e _).1).mpr v⟩
theorem oneN (A : Deck) : A.One A.isN := fun {_ _} h => df.rel .base h h
theorem smallN (A : Deck) : A.Small A.isN := by
  obtain ⟨y,v,_⟩ := A.up A.o A.o
  exact ⟨y,fun _ h => A.first h (A.notBase v)⟩
end Zerm.Deck
