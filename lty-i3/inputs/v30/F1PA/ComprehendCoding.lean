import F1PA.ComprehendRows
namespace F1PA.Labels
open F1PA.Reading
open LTF.A.Model
open Board
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X Y Z M I J : Type} {n : Nat}
namespace Cut

variable {A : Space X} {E : Block A Z} {Γ : Slots I X} {u v x y z a b c d : X}
variable [Ops M] {K : Chain A M}

variable [IsPA M] {i : M}

def unitVec (x : X) : Vars X 1 := bind Fin.elim0 x
def pairVec (x y : X) : Vars X 2 := bind (unitVec y) x

theorem index_one {x : I → X} (a : Γ x) : Index Γ (fun j => unitVec (x j)) := by
  intro k
  exact Fin.cases a (fun i => i.elim0) k
theorem index_two {x y : I → X} (a : Γ x) (b : Γ y) :
    Index Γ (fun j => pairVec (x j) (y j)) := by
  intro k
  exact Fin.cases a (index_one b) k

theorem Laws.subrow (L : Laws K E) (hi : lt i K.last) {P : Formula Y X Z 1}
    (g : Test E P) (s : Seg A (K.y i)) (d : X) (r : Y → X) (p : Z) :
    ∃ t : Seg A (K.y i), ∀ x : Seg A (K.y i),
      A.child x.val t.val ↔ A.child x.val s.val ∧ P r (unitVec x.val) d p := by
  obtain ⟨l,a⟩ := g.slots
  let Q := fun c s d r p => ∃ t, A.below t c ∧
    ∀ x, A.child x t ↔ A.child x s ∧ P r (unitVec x) d p
  have h : ∀ {I : Type} {Γ : Slots I X} (c s t : I → X) (r : I → Y → X),
      Γ c → Γ s → Γ t → Uses l Γ r → Local E Γ (fun j => Q (c j) (s j) (t j) (r j)) := by
    intro I Γ c s t r u v w m
    unfold Q
    apply Local.ex
    apply Local.both (.low Up.here (Up.prev u))
    apply Local.all
    apply Local.iff (.mem Up.here (Up.prev Up.here))
    apply Local.both (.mem Up.here (Up.prev (Up.prev v)))
    exact a (fun j => r j.1.1) _ _ (fun y hy => Up.prev (Up.prev (m y hy)))
      (index_one Up.here) (Up.prev (Up.prev w))
  have step : ∀ s, A.below s (K.y (num 0)) → ∀ t r p, Q (K.y (S (num 0))) s t r p := by
    intro s hs t r p
    have v := a (fun _ => r) _ _ (fun y _ => One.lit _) (index_one One.self) (One.lit t)
    obtain ⟨u,b,e⟩ := L.unary ((Local.mem One.self (One.lit s)).both v) p
    refine ⟨u,b,fun x => (e x).trans ⟨fun k => k.2,fun k => ⟨A.closed s x _ k.1 hs,k⟩⟩⟩
  obtain ⟨t,b,e⟩ := L.rows (P:=Q) hi h step _ s.property d r p
  exact ⟨⟨t,b⟩,fun x => e x.val⟩

theorem Laws.table (L : Laws K E) (hi : lt i K.last) {P : Formula Y X Z 2}
    (g : Test E P) (d : X) (r : Y → X) (p : Z) :
    (A.board (K.y i)).Square (fun x y => P r (pairVec x.val y.val) d p) := by
  intro s
  obtain ⟨l,a⟩ := g.slots
  let Q := fun c s d r p => ∃ t, A.below t c ∧
    ∀ x y, A.child x s → A.child y s → (A.read t x y ↔ P r (pairVec x y) d p)
  have h : ∀ {I : Type} {Γ : Slots I X} (c s t : I → X) (r : I → Y → X),
      Γ c → Γ s → Γ t → Uses l Γ r → Local E Γ (fun j => Q (c j) (s j) (t j) (r j)) := by
    intro I Γ c s t r u v w m
    unfold Q
    apply Local.ex
    apply Local.both (.low Up.here (Up.prev u))
    apply Local.all
    apply Local.all
    apply Local.arr (.mem (Up.prev Up.here) (Up.prev (Up.prev (Up.prev v))))
    apply Local.arr (.mem Up.here (Up.prev (Up.prev (Up.prev v))))
    apply Local.iff (.tri (Up.prev (Up.prev Up.here)) (Up.prev Up.here) Up.here)
    exact a (fun j => r j.1.1.1) _ _ (fun y hy => Up.prev (Up.prev (Up.prev (m y hy))))
      (index_two (Up.prev Up.here) Up.here) (Up.prev (Up.prev (Up.prev w)))
  have step : ∀ s, A.below s (K.y (num 0)) → ∀ t r p, Q (K.y (S (num 0))) s t r p := by
    intro s hs t r p
    have v := a (fun _ => r) _ _ (fun y _ => Pair.lit _) (index_two Pair.fst Pair.snd) (Pair.lit t)
    exact L.binary v p s hs
  obtain ⟨t,b,e⟩ := L.rows (P:=Q) hi h step _ s.property d r p
  exact ⟨⟨t,b⟩,fun x y => e x.val y.val⟩
end Cut
end
end F1PA.Labels
