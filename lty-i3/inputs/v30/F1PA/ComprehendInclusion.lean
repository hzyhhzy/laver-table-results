import F1PA.ComprehendElementary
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

theorem bothArgs {a : Vars Y n → Y} (g : Arg a) : Parallel id a a := by
  cases g with
  | pos i => exact .pos i
  | lit x => exact .lit x

theorem bothExpr {B : Board Y} {P : Vars Y n → Prop} (g : B.Expr P) :
    B.Mirror B id B.child B.child P P := by
  induction g with
  | id a b => exact .id (bothArgs a) (bothArgs b)
  | mem a b => exact .mem (bothArgs a) (bothArgs b)
  | tri a b d => exact .tri (bothArgs a) (bothArgs b) (bothArgs d)
  | neg _ a => exact .neg a
  | both _ _ a b => exact .both a b
  | either _ _ a b => exact .either a b
  | iff _ _ a b => exact .iff a b
  | arr _ _ a b => exact .arr a b
  | ex _ a => exact .ex a
  | all _ a => exact .all a

theorem toTest {P : Vars (Seg A c) n → Prop} (g : (A.board c).Expr P) :
    ∃ T : Formula (Seg A c) X Unit n, Test A.bare T ∧
      (∀ s, P s ↔ T Subtype.val (unbox s) c ()) := by
  obtain ⟨T,t,e,_⟩ := relativize (A:=A) (E:=A.bare) (c:=c) (d:=c) (p:=()) (f:=id)
    (fun _ => rfl) (bothExpr g)
  exact ⟨T,t,e⟩

theorem Laws.restrict (L : Laws K A.bare) (hi : lt i K.last)
    {f : Seg A (K.y i) → Seg A d} (hf : ∀ x, (f x).val = x.val)
    (s : Seg A (K.y i)) (P : Seg A d → Prop) (g : (A.board d).unary P) :
    ∃ t, (A.board (K.y i)).Exact t (fun x => (A.board (K.y i)).child x s ∧ P (f x)) := by
  obtain ⟨T,a,e⟩ := toTest g
  obtain ⟨t,b⟩ := L.subrow hi a s d Subtype.val ()
  refine ⟨t,fun x => (b x).trans (and_congr Iff.rfl ?_)⟩
  have h : unbox (unitVec (f x)) = unitVec x.val := by
    funext j
    exact Fin.cases (hf x) (fun u => u.elim0) j
  rw [← h]
  exact (e (unitVec (f x))).symm

theorem Laws.rich (L : Laws K A.bare) (hi : lt i K.last) :
    (A.board (K.y i)).Rich := by
  refine ⟨L.cover hi,L.restrict (f:=id) hi (fun _ => rfl),?_⟩
  intro s P g
  obtain ⟨T,a,e⟩ := toTest g
  obtain ⟨t,b⟩ := L.table hi a (K.y i) Subtype.val () s
  refine ⟨t,fun x y u v => (b x y u v).trans ?_⟩
  have h : unbox (pairVec x y) = pairVec x.val y.val := by
    funext j
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun u => u.elim0) k) j
  dsimp only
  rw [← h]
  exact (e (pairVec x y)).symm

theorem Laws.inclusion (L : Laws K A.bare) (hi : lt i K.last) (hj : lt (S i) K.last) :
    (A.board (K.y i)).Inclusion (A.board (K.y (S i))) (Chain.inc hi) := by
  refine ⟨L.rich hi,L.rich hj,L.elem hi () trivial,?_,?_,?_⟩
  · intro x y h
    exact ⟨⟨y.val,A.closed x.val y.val _ h x.property⟩,Subtype.ext rfl⟩
  · obtain ⟨t,e⟩ := L.whole hi
    refine ⟨t,fun x => (e x).trans ⟨fun b => ⟨⟨x.val,b⟩,Subtype.ext rfl⟩,?_⟩⟩
    rintro ⟨z,rfl⟩
    exact z.property
  intro s y
  apply L.restrict hi (f:=Chain.inc hi) (fun _ => rfl) s
    (fun x => (A.board (K.y (S i))).Member x y)
  unfold Board.unary Board.Member Board.Sim Board.Bisim Board.Matches Board.rel
  row_formula
end Cut
end
end F1PA.Labels
