import YarnI3.UnaryTests

/-! A standard set predicate with two distinguished arguments becomes a uniform auxiliary formula on their representatives. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace ArrayRows
variable {G : Matrix H} {b : Bool} {U V : Col}

open Concrete SortOf
variable {u : Coordinated (names H)}

namespace Model
variable (M : Model H)

open LTF.A.Model (S le lt pair mul)

open F1PA.Sets
open F1PA.Labels F1PA.Labels.Board LTF.B LTF.B.Fm

def Binary {u : Coordinated (names H)} (p : Obj u → Obj u → Prop) :=
  ∃ (A : SortOf H) (v : Env u A) (f : Formula (A.prod (SortOf.pair H))),
    ∀ y z : Raw u, (v.pair (y.pair z)).holds f ↔ p y.point z.point

theorem binary_test (n : Nat) (p : M.Ln n → M.Ln n → Prop)
    (k : Rows.Same (M.Bn n) (M.Bn n) id (n := 2)
      (fun e => p (e 0) (e 1)) (fun e => p (e 0) (e 1))) :
    ∃ q : Obj M.u → Obj M.u → Prop, Binary q ∧ ∀ x y, p x y ↔ q x.val y.val := by
  obtain ⟨T,h,e,_⟩ := RelativeMap.relativize (A := M.base.space)
    (E := M.base.space.bare) (c := M.pilot.step n) (d := M.pilot.step n) (p := ()) (f := id) k
  obtain ⟨_,a⟩ := h.slots
  let q (x y : Obj M.u) := T Subtype.val (Cut.pairVec x y) (M.pilot.step n) ()
  have l : Cut.Local M.base.space.bare Cut.Pair (fun k _ => q k.1 k.2) :=
    a (I := Obj M.u × Obj M.u) (Γ := Cut.Pair) (fun _ => Subtype.val) (fun k => Cut.pairVec k.1 k.2) (fun _ => M.pilot.step n)
      (fun _ _ => Cut.Pair.lit _) (Cut.index_two (x := Prod.fst) (y := Prod.snd) Cut.Pair.fst Cut.Pair.snd) (.lit _)
  refine ⟨q,M.base.two_params l,fun x y => ?_⟩
  apply (e (Cut.pairVec x y)).trans
  have s : Cut.unbox (A := M.base.space) (c := M.pilot.step n)
      (Cut.pairVec x y) = Cut.pairVec x.val y.val := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
  rw [s]

def Expressed {X : Type} (r : X → X → Prop) (P : X → X → Prop) :=
  ∃ (p : Fm) (s : Nat → X),
    ∀ x y, Holds r (setAt (setAt s 0 x) 1 y) p ↔ P x y

theorem set_binary (n : Nat) {p : M.N n → M.N n → Prop} (h : Expressed (M.R n) p) :
    ∃ q : Obj M.u → Obj M.u → Prop, Binary q ∧ ∀ a b : M.Ln n,
      p ((M.pilot.row n).val a) ((M.pilot.row n).val b) ↔ q a.val b.val := by
  obtain ⟨f,s,t⟩ := h
  let R := M.pilot.row n
  let r (e : Vars (M.Ln n) 2) := setAt (setAt s 0 (R.val (e 0))) 1 (R.val (e 1))
  have k : Rows.Same (M.Bn n) (M.Bn n) id (fun e => Holds R.mem (r e) f)
      (fun e => Holds R.mem (r e) f) := by
    apply RowModel.formula (M := R) (N := R) rfl f r r
    intro i
    by_cases a : i = 1
    · simp only [r,setAt,a,↓reduceIte]
      exact RowModel.Match.by_label (.pos 1)
    by_cases b : i = 0
    · simp only [r,setAt,b,Nat.zero_ne_one,↓reduceIte]
      exact RowModel.Match.by_label (.pos 0)
    obtain ⟨z,_,e⟩ := R.represent (s i)
    simp only [r,setAt,a,b,↓reduceIte]
    exact ⟨_,_,.lit z,fun _ => e.symm,fun _ => e.symm⟩
  obtain ⟨q,d,v⟩ := M.binary_test n (fun a b =>
    Holds R.mem (setAt (setAt s 0 (R.val a)) 1 (R.val b)) f) k
  exact ⟨q,d,fun a b => (t _ _).symm.trans (v a b)⟩

end Model

end ArrayRows

end
end YarnI3
