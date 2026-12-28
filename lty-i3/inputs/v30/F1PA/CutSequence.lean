import F1PA.CutWindow
/-! The four shifts and collection segment are interpreted by the
same equivalence relation that is used to read the proof code. -/
namespace F1PA.Labels
open F1PA.Sets F1PA.Reading Board LTF.A.Model
noncomputable section
set_option maxHeartbeats 3700000
set_option maxRecDepth 6400
variable {X Z M : Type} [Ops M] [IsPA M]
namespace Cut
open Arena
variable {j : M}

def Space.arena (A : Space X) : Arena X := ⟨⟨A.child,A.read⟩,A.below⟩

namespace Source
variable (B : Source M .seg)
abbrev D := B.atoms.diagram
def interpretation : Arena.Interpretation B.A.arena B.D.mem :=
  ambient (H:=B.A.arena) (c:=B.K.y B.i) (Digits.collapse B.atoms) (B.D.rep (num 0))

abbrev Place (j : M) := B.interpretation.Full (B.K.y j)
def Prior (j : M) := B.Place j ∧ ∃ U, B.interpretation.Valid (B.K.y j) U

theorem last : B.Place B.i :=
  Arena.Interpretation.full_root (H:=B.A.arena) (c:=B.K.y B.i) (Digits.collapse B.atoms) _

theorem neighbor (t : lt (S j) B.K.last) :
    Arena.Interpretation.Neighbor B.A.arena (B.K.y j) (B.K.y (S j)) := by
  have a := lt_trans (lt_succ_self _) t
  exact ⟨B.K.grow _ a,(B.shift.bare B.record).inclusion a t⟩

theorem previous (t : lt (S j) B.K.last) (p : B.Place (S j)) : B.Prior j := by
  have e := B.neighbor t
  obtain ⟨U,z,_⟩ := p.toCoherent.earlier e
  exact ⟨p.prev e,_,z⟩

abbrev strip (j : M) := B.interpretation.Window (B.K.y j) (B.K.y (S j))
  (B.K.y (S (S j))) (B.K.y (S (S (S j)))) (B.K.y (S (S (S (S j)))))

theorem band (p : lt (S (S (S (S j)))) B.K.last) (u : B.Prior (S (S (S (S j)))))
    (v : Nonempty (Seg B.A (B.K.y j))) : Nonempty (B.strip j) := by
  have p₁ := lt_trans (lt_succ_self _) p
  have p₂ := lt_trans (lt_succ_self _) p₁
  have p₃ := lt_trans (lt_succ_self _) p₂
  exact Arena.Interpretation.Band.build ⟨u.2,u.1,B.neighbor p₃,B.neighbor p₂,B.neighbor p₁,
    B.neighbor p,v⟩ B.localBase.pure

end Source
end Cut
end
end F1PA.Labels
