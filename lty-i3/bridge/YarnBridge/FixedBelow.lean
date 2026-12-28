import YarnBridge.MoveGraph

/-! Internal minimal-rank argument. Neither the ordinal of the critical point nor the extension membership relation needs to be externally well-founded. -/
namespace YarnBridge
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
open LTF.CHOICE
open YarnI3 YarnI3.FiniteLift
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

open Collapse
variable {x y : X} {u : X → Y} {M : SemanticMap r s}

theorem moves_stage (A : Base r) (B : Base s) (z : PureZF s)
    (M : SemanticMap r s) (o : LTF.G.Ordinal r x) :
    M.fn (A.stage x) = B.stage (M.fn x) := by
  have l := (M.level _ _).mp (stage.mpr (A.stageAt o))
  have q := (M.ordinal x).mp (ordinal.mpr o)
  exact l.unique z q.1 (stage.mpr (B.stageAt (ordinal.mp q)))

theorem moves_members (A : Base r) (B : Base s) (z : PureZF s)
    (M : SemanticMap r s) (x : X) :
    Sub s (M.fn x) (B.stage (M.fn (A.rank x))) := by
  rw [← moves_stage A B z M (A.rankOrd _)]
  exact (M.sub _ _).mp (fun y m => (A.memStage (A.rankOrd _) _).mpr (A.rankMem m))

theorem fixed_below (A : Base r) (B : Base s) (z : PureZF s)
    (e : LTF.G.Initial r s u) (M : SemanticMap r s) {a : X} (o : LTF.G.Ordinal r a)
    (same : u (A.stage a) = B.stage (u a)) (fixed : ∀ b, r b a → M.fn b = u b)
    {g : Y} (m : Maps s g (u (A.stage a)) (M.fn (A.stage a)))
    (t : ∀ x, r x (A.stage a) → At s g (u x) (M.fn x))
    (v : r x (A.stage a)) : M.fn x = u x := by
  let P := fun b => ∃ y w, B.rank y = b ∧ LTF.G.Reads s g y w ∧ w ≠ y
  have pureP : TypedPure s id P := by
    unfold P
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (B.rankDef (.wk .top) (.wk (.wk .root)))
      (.both (TypedPure.reads (.param g) (.wk .top) .top) (.neg (.eq .top (.wk .top))))
  apply Classical.byContradiction
  intro no
  have given : ∃ b, s b (u a) ∧ P b := by
    refine ⟨B.rank (u x),?_,u x,M.fn x,rfl,t x v,no⟩
    rw [← rankUp e A B]
    exact (e.edge _ _).mp ((A.memStage o _).mp v)
  have oa := initialOrdinal e a o
  obtain ⟨b,h,⟨y,w,rfl,p,n⟩,least⟩ := B.toSets.least pureP oa.1 given
  have d := m.1.dom p
  obtain ⟨j,rfl⟩ := e.down _ _ d
  have mj := (e.edge _ _).mpr d
  have eq := single (maps.mp m) p (t j mj)
  subst w
  have fj := fixed (A.rank j) ((A.memStage o _).mp mj)
  have old (y) (l : s (B.rank y) (B.rank (u j))) :
      ∃ k, u k = y ∧ M.fn k = u k := by
    have ha := (B.memStage oa _).mpr (oa.1 _ h _ l)
    rw [← same] at ha
    obtain ⟨k,rfl⟩ := e.down _ _ ha
    refine ⟨k,rfl,Classical.byContradiction fun q => ?_⟩
    exact least _ l ⟨u k,M.fn k,rfl,t _ ((e.edge _ _).mpr ha),q⟩
  apply n
  apply B.ext
  intro y
  constructor
  · intro my
    have l := moves_members A B z M j _ my
    rw [fj,rankUp e A B] at l
    obtain ⟨k,rfl,bk⟩ := old _ ((B.memStage (B.rankOrd _) _).mp l)
    rw [← bk] at my
    exact (e.edge _ _).mp ((M.mem _ _).mpr my)
  intro my
  obtain ⟨k,rfl,bk⟩ := old _ (B.rankMem my)
  rw [← bk]
  exact (M.mem _ _).mp ((e.edge _ _).mpr my)

end
end YarnBridge
