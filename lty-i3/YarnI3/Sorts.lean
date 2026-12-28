import YarnI3.WitnessLogic

/-! Auxiliary sorts with a comparison and an admissibility test. A term has to preserve both, a formula has to give monotone complementary readings. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

structure SortOf (H : Periods) where
  dom : Domain H
  cmp : Comparison dom
  guard : Request dom

namespace SortOf

def prod (A B : SortOf H) : SortOf H where
  dom := A.dom.prod B.dom
  cmp := A.cmp.prod B.cmp
  guard := (A.guard.pull (A.dom.first B.dom)).both (B.guard.pull (A.dom.second B.dom))

def obj (H : Periods) : SortOf H := ⟨space H,order H,admissibleRequest H⟩
def one (H : Periods) : SortOf H := ⟨Domain.nil H,.eq _,.truth _⟩
def cell (H : Periods) : SortOf H := ⟨Cell.space H,.eq _,Cell.admissibleRequest H⟩
def number (H : Periods) : SortOf H := ⟨Domain.number H,.eq _,.truth _⟩
def table (H : Periods) : SortOf H := ⟨Table.space H,.eq _,Table.admissibleRequest H⟩
abbrev pair (H : Periods) := (obj H).prod (obj H)
abbrev three (H : Periods) := (obj H).prod (pair H)

structure Term (A B : SortOf H) where
  act : Domain.Map A.dom B.dom
  mono : A.cmp.respects B.cmp act
  good : ∀ p : Profile A.dom, p.sees A.guard → (p.project act).sees B.guard

structure Formula (A : SortOf H) where
  data : Signs A.dom
  mono : A.cmp.increasing data
  good : data.Complement A.guard

variable {A B C : SortOf H}

namespace Term

def self (A : SortOf H) : Term A A :=
  ⟨.identity _,fun _ _ l => l,fun _ h => h⟩
def fst (A B : SortOf H) : Term (A.prod B) A :=
  ⟨A.dom.first B.dom,fun _ _ l => l.1,fun p h => (p.iff_and.mp h).1⟩
def snd (A B : SortOf H) : Term (A.prod B) B :=
  ⟨A.dom.second B.dom,fun _ _ l => l.2,fun p h => (p.iff_and.mp h).2⟩

def comp (f : Term B C) (g : Term A B) : Term A C where
  act := .comp f.act g.act
  mono := fun a b l => f.mono ((g.act _).valid a) ((g.act _).valid b) (g.mono a b l)
  good := fun p h => f.good _ (g.good p h)

def pair (f : Term A B) (g : Term A C) : Term A (B.prod C) where
  act := .pair f.act g.act
  mono := fun a b l => ⟨f.mono a b l,g.mono a b l⟩
  good := fun p h => p.and (f.good p h) (g.good p h)

def prev (f : Term A B) (C : SortOf H) := f.comp (fst A C)
def cellAt (H : Periods) : Term (obj H) (cell H) :=
  ⟨locate H,fun _ _ h => h.same,fun p h => p.mono h (fun _ g => g.2)⟩

def entry (H : Periods) : Term ((table H).prod (number H)) (obj H) where
  act := Table.evaluate H
  mono := by
    intro W i u x y g h l
    have e : x = y := Prod.ext l.1 l.2
    subst y
    exact Pre.refl _
  good := by
    intro p h
    apply p.mono (p.and (p.high 6) h)
    rintro a ⟨l,k,_⟩
    exact Table.current a.o.ok.1 (lower (a.o.block.1 0 (Nat.zero_le _)).column l) k a.o.ok.2

end Term
end SortOf

end
end YarnI3
