import F1PA.NumeralLabels
/-! A diagram of all arithmetic names. Codes outside W name the empty
set. This totalization neither adds elements nor identifies any two
inequivalent well-founded labels. -/
namespace F1PA.Labels
open F1PA.Reading
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {X Y M : Type} {x y z a b c d u v s t p q w : X}
open LTF.A.Model
open Board
variable [Ops M] {B : Board X}

namespace Digits
variable {E : Enum B M} (D : Digits E) (H : B.Rich) [IsPA M]

def names : Names M where
  same := ⟨fun a b => B.Sim (D.decode a) (D.decode b),
    fun _ => H.refl _,fun s => H.symm s,fun u v => H.trans u v⟩
  edge := fun a b => B.Member (D.decode a) (D.decode b)
  respects := fun e f => H.respects e f
  numeral := D.index
  zero := by
    intro i
    rw [D.digit H]
    exact fun ⟨u,k,_⟩ => D.zero _ k
  succ := by
    intro i x
    change _ ↔ B.Member (D.decode x) (D.decode (D.index i)) ∨ B.Sim (D.decode x) (D.decode (D.index i))
    rw [D.digit H,D.digit H]
    constructor
    · rintro ⟨v,g,r⟩
      rcases (D.step i v).mp g with e|rfl
      · exact .inl ⟨v,e,r⟩
      exact .inr r
    rintro (⟨v,g,r⟩|r)
    · exact ⟨_,(D.step i v).mpr (.inl g),r⟩
    exact ⟨_,(D.step i _).mpr (.inr rfl),r⟩
  arith := D.same_def
  names := D.name_def

open Classical in
def code (x : X) := if h : B.W x then Classical.choose (D.onto h) else D.index (num 0)

omit [IsPA M] in
theorem recover {x : X} (p : B.W x) : D.decode (D.code x) = x := by
  rw [code,dite_eq_left p]
  exact Classical.choose_spec (D.onto p)

variable {A : Agenda M} {T : Trials M} {F : A.Feasible T} {G : Agenda.Signs F}
variable {D H} (Z : G.Atoms (D.names H))

def collapse (Z : G.Atoms (D.names H)) : Collapse B Z.diagram.interpretation.mem where
  toSet := fun x => Z.diagram.rep (D.code x)
  onto := by
    intro a
    obtain ⟨b,rfl⟩ := Z.diagram.project a
    refine ⟨D.decode b,D.good_code b,(Z.diagram.rep_eq _ _).mpr ?_⟩
    change B.Sim (D.decode (D.code (D.decode b))) (D.decode b)
    rw [D.recover (D.good_code b)]
    exact H.refl _
  eq := by
    intro x y u v
    rw [Z.diagram.rep_eq]
    change B.Sim (D.decode (D.code x)) (D.decode (D.code y)) ↔ _
    rw [D.recover u,D.recover v]
  mem := by
    intro x y u v
    change B.Member (D.decode (D.code x)) (D.decode (D.code y)) ↔ _
    rw [D.recover u,D.recover v]

theorem rep (a : M) : (collapse Z).toSet (D.decode a) = Z.diagram.rep a := by
  apply (Z.diagram.rep_eq _ _).mpr
  change B.Sim (D.decode (D.code (D.decode a))) (D.decode a)
  rw [D.recover (D.good_code a)]
  exact H.refl _

end Digits

end
end F1PA.Labels

