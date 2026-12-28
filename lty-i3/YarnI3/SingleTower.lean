import YarnI3.Rising
import YarnI3.RowZF

/-! The ordinary universe and the arithmetic sort use the same coordinated family. A putative failure of the uniform bound now gives a genuine model of pure ZF. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace Concrete

def data (H : Periods) := (Domain.number H).prod (Cell.space H)
def objects (H : Periods) := (Label.space H).prod (Table.space H)
def names (H : Periods) := (data H).prod (objects H)

def digits (H : Periods) : Digits (names H) where
  get := .comp ((Domain.number H).first (Cell.space H)) ((data H).first (objects H))
  onto := by
    intro W i z y l p
    obtain ⟨x,g,_,_⟩ := inhabited_at l
    obtain ⟨b,h⟩ := Table.populated H W i z l
    exact ⟨((y,Cell.bottom),(x,b)),⟨⟨p,trivial⟩,g,h⟩,rfl⟩

theorem populated (H : Periods) : (names H).Populated := by
  intro W i z l
  obtain ⟨x,g,_⟩ := (digits H).onto W i z 0 l (Nat.zero_le _)
  exact ⟨x,g⟩

def position (H : Periods) : Domain.Map (names H) (Cell.space H) :=
  .comp ((Domain.number H).second (Cell.space H)) ((data H).first (objects H))

theorem covers_cell (H : Periods) : Domain.Map.Onto (position H) := by
  intro W i z l c p
  obtain ⟨x,g,_,_⟩ := inhabited_at l
  obtain ⟨b,h⟩ := Table.populated H W i z l
  exact ⟨(((0 : Nat),c),(x,b)),⟨⟨Nat.zero_le _,p⟩,g,h⟩,rfl⟩

theorem covers_object (H : Periods) : SortOf.Covered (names H) (SortOf.obj H) := by
  refine ⟨.comp ((Label.space H).first (Table.space H)) ((data H).second (objects H)),?_⟩
  intro W i z l x p
  obtain ⟨b,h⟩ := Table.populated H W i z l
  exact ⟨(((0 : Nat),Cell.bottom),(x,b)),⟨⟨Nat.zero_le _,trivial⟩,p,h⟩,rfl⟩

theorem covers_table (H : Periods) : ∃ f : Domain.Map (names H) (Table.space H), Domain.Map.Onto f := by
  refine ⟨.comp ((Label.space H).second (Table.space H)) ((data H).second (objects H)),?_⟩
  intro W i z l b p
  obtain ⟨x,g,_,_⟩ := inhabited_at l
  exact ⟨(((0 : Nat),Cell.bottom),(x,b)),⟨⟨Nat.zero_le _,trivial⟩,g,p⟩,rfl⟩

open SortOf

def ambient (u : Coordinated (names H)) : Ambient u :=
  .create (covers_object H) (rowZero (names H))

theorem tower (wf : WellFounded (yarn H).lt) (s : Universal.Rich H) :
    ∃ u : Coordinated (names H), Nonempty (Pilot (ambient u)) := by
  obtain ⟨u,k⟩ := Coordinated.create (populated H) (Cell.opened (covers_cell H) wf s)
  let d : PosArg (names H) := (Argument.single (Name.initial 0)).via (position H)
  exact ⟨u,(ambient u).from_cell d (u.mono k fun _ t => t.2.1) (u.mono k fun _ t => t.2.2)⟩

open LTF.HUGE.Standard

theorem pure_model (wf : WellFounded (yarn H).lt) (s : Universal.Rich H) :
    ∃ (X : Type) (r : X → X → Prop), Nonempty X ∧ PureZF r := by
  obtain ⟨u,⟨K⟩⟩ := tower wf s
  have I := K.inclusion (i := 0) (b := 2) (by decide)
  let M := RowModel.fromLabel I.small ⟨(ambient u).zero,K.positive⟩
  exact ⟨M.Set,M.mem,⟨M.val M.o⟩,M.zf I⟩

end Concrete

end
end YarnI3
