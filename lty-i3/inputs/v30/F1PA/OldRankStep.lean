import F1PA.OldRankGraph
/-! Assemble one additional stage. For each earlier entry,
agreement of independently obtained levels follows from uniqueness. -/
namespace F1PA.Sets.OldRank
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B (Fm holds_iffF holds_exF holds_andF)
open LTF.B.Fm (Holds setAt)
open LaverReflection (T Z N)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
variable {X : Type} {r : X → X → Prop} {x y z a b c d e f g h k i j l m n o p s t u v w Y V : X}


theorem members (U : PureZF r) (O : Ordinal r l) (L : Level r l v) (x : X) :
    r x v ↔ ∃ i, r i l ∧ ∃ b, Level r i b ∧ Sub r x b := by
  obtain ⟨f,F⟩ := L.ladder
  constructor
  · intro p
    obtain ⟨i,h,b,t,s⟩ := (F.levels _ _ F.root _).mp p
    exact ⟨_,h,_,F.lower U O h t,s⟩
  rintro ⟨i,h,b,t,s⟩
  exact L.lift U O h t s

theorem prior_level (U : PureZF r) (O : Ordinal r l) (B : Prior r Y l) :
    ∃ v, Level r l v := by
  obtain ⟨f,F,a⟩ := graph U O B
  obtain ⟨v,D⟩ := top U O B
  obtain ⟨e,d⟩ := succ U l
  obtain ⟨g,G,p,k⟩ := F.extend U d v
  have entry : ∀ i, r i l → ∀ b, At r g i b ↔ Level r i b := by
    intro i h b
    constructor
    · intro w
      obtain ⟨c,t⟩ := F.get h
      exact G.unique (k i c t) w ▸ ((a _ _).mp t).2
    exact fun w => k _ _ ((a _ _).mpr ⟨h,w⟩)
  refine ⟨v,e,g,d,G,p,?_⟩
  intro j u h x
  have val : r x u ↔ ∃ i, r i j ∧ ∃ b, Level r i b ∧ Sub r x b := by
    rcases (d j).mp (G.dom h) with t | rfl
    · exact members U (O.lower t) ((entry j t _).mp h) x
    rw [G.unique h p]
    exact D x
  rw [val]
  apply exists_congr
  intro i
  apply and_congr_right
  intro t
  have m : r i l := by
    rcases (d j).mp (G.dom h) with q|rfl
    · exact O.1 j q i t
    exact t
  exact exists_congr fun b => and_congr (entry i m b).symm Iff.rfl

end
end F1PA.Sets.OldRank
