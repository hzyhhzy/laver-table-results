import YarnI3.RowAtoms

/-! Parallel set-theoretic satisfaction for standard formulas with parameters. The two boards may have different sorts. -/
namespace YarnI3
open F1PA.Labels F1PA.Labels.Board
open LTF.B LTF.B.Fm
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
variable {X Y Z : Type} {B : Board X} {C : Board Y} {f : X → Y} {n : Nat}


namespace RowModel
open Rows
variable {M : RowModel B} {N : RowModel C}

def Match (M : RowModel B) (N : RowModel C) (f : X → Y)
    (s : Vars X n → M.Set) (t : Vars Y n → N.Set) :=
  ∃ a b, Parallel f a b ∧ (∀ e, s e = M.val (a e)) ∧ (∀ e, t e = N.val (b e))

theorem Match.descend {s : Vars X n → M.Set} {t : Vars Y n → N.Set} (h : Match M N f s t) :
    Match (n := n+1) M N f (fun e => s (base e)) (fun e => t (base e)) := by
  obtain ⟨a,b,m,u,v⟩ := h
  exact ⟨_,_,down m,fun _ => u _,fun _ => v _⟩

theorem Match.by_label {a : Vars X n → X} {b : Vars Y n → Y} (m : Parallel f a b) :
    Match M N f (fun e => M.val (a e)) (fun e => N.val (b e)) :=
  ⟨_,_,m,fun _ => rfl,fun _ => rfl⟩

theorem all_values (M : RowModel B) (s : Vars X n → Nat → M.Set) (i : Nat) (p : Fm) :
    (fun e => Holds M.mem (s e) (.all i p)) =
      fun e => ∀ x, Holds M.mem (setAt (s e) i (M.val x)) p := by
  funext e
  apply propext
  refine ⟨fun h x => h _,fun h d => ?_⟩
  obtain ⟨x,_,rfl⟩ := M.collapse.onto d
  exact h x

theorem formula (t : N.o = f M.o) (p : Fm)
    (s : Vars X n → Nat → M.Set) (r : Vars Y n → Nat → N.Set)
    (h : ∀ i, Match M N f (fun e => s e i) (fun e => r e i)) :
    Same B C f (fun e => Holds M.mem (s e) p) (fun e => Holds N.mem (r e) p) := by
  induction p generalizing n with
  | eq i j | mem i j =>
    obtain ⟨a,b,u,g,k⟩ := h i
    obtain ⟨a',b',v,g',k'⟩ := h j
    simp only [Holds]
    have aa : ∀ e, s e i = M.val (a e) := g
    have bb : ∀ e, r e i = N.val (b e) := k
    have cc : ∀ e, s e j = M.val (a' e) := g'
    have dd : ∀ e, r e j = N.val (b' e) := k'
    by_cases e : i = j
    · subst j
      first | simpa only [aa,bb] using eq_match t u u | simpa only [aa,bb] using mem_match t u u
    simp only [aa,bb,cc,dd]
    first | exact eq_match t u v | exact mem_match t u v
  | neg p ih => exact .neg (ih s r h)
  | imp p q ih jh => exact .arr (ih s r h) (jh s r h)
  | all i p ih =>
    rw [all_values M,all_values N]
    apply Mirror.all
    apply ih
    intro j
    by_cases e : j = i
    · simp only [setAt,e,↓reduceIte]
      exact Match.by_label (.pos 0)
    simp only [setAt,e,↓reduceIte]
    exact (h j).descend

end RowModel

end
end YarnI3
