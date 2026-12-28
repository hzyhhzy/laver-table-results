import F1PA.ComprehendRelativize

/-! Extension of v30 ComprehendRelativize to arbitrary maps between cuts.
The second interpretation transports every literal along the given map. -/
namespace YarnI3.RelativeMap
open F1PA.Labels F1PA.Labels.Cut F1PA.Labels.Board
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X Z : Type} {n : Nat} {A : Space X} {E : Block A Z} {c d : X}
variable {f : Seg A c → Seg A d}

theorem terms
    {a : Vars (Seg A c) n → Seg A c} {b : Vars (Seg A d) n → Seg A d} (h : Parallel f a b) :
    ∃ T : Term (Seg A c) X n, At T ∧
      (∀ s, T Subtype.val (unbox s) = (a s).val) ∧
      (∀ s, T (fun z => (f z).val) (unbox s) = (b s).val) := by
  cases h with
  | pos i => exact ⟨_,.var i,fun _ => rfl,fun _ => rfl⟩
  | lit x => exact ⟨_,.lit x,fun _ => rfl,fun _ => rfl⟩

theorem relativize
    {P : Vars (Seg A c) n → Prop} {Q : Vars (Seg A d) n → Prop} {p : Z}
    (h : (A.board c).Mirror (A.board d) f (E.rel c p) (E.rel d p) P Q) :
    ∃ T : Formula (Seg A c) X Z n, Test E T ∧
      (∀ s, P s ↔ T Subtype.val (unbox s) c p) ∧
      (∀ s, Q s ↔ T (fun z => (f z).val) (unbox s) d p) := by
  induction h with
  | id a b =>
    obtain ⟨_,a,a₁,a₂⟩ := terms a
    obtain ⟨_,b,b₁,b₂⟩ := terms b
    refine ⟨_,.eq a b,?_,?_⟩
    · intro s
      rw [a₁,b₁]
      exact Subtype.ext_iff
    · intro s
      rw [a₂,b₂]
      exact Subtype.ext_iff
  | mem a b =>
    obtain ⟨_,a,a₁,a₂⟩ := terms a
    obtain ⟨_,b,b₁,b₂⟩ := terms b
    refine ⟨_,.mem a b,?_,?_⟩
    · intro s
      rw [a₁,b₁]
      rfl
    · intro s
      rw [a₂,b₂]
      rfl
  | tri a b r =>
    obtain ⟨_,a,a₁,a₂⟩ := terms a
    obtain ⟨_,b,b₁,b₂⟩ := terms b
    obtain ⟨_,r,r₁,r₂⟩ := terms r
    refine ⟨_,.tri a b r,?_,?_⟩
    · intro s
      rw [a₁,b₁,r₁]
      rfl
    · intro s
      rw [a₂,b₂,r₂]
      rfl
  | extra a b =>
    obtain ⟨_,a,a₁,a₂⟩ := terms a
    obtain ⟨_,b,b₁,b₂⟩ := terms b
    refine ⟨_,.atom a b,?_,?_⟩
    · intro s
      rw [a₁,b₁]
      rfl
    · intro s
      rw [a₂,b₂]
      rfl
  | neg _ u =>
    obtain ⟨_,a,r,s⟩ := u
    exact ⟨_,.neg a,fun i => not_congr (r i),fun i => not_congr (s i)⟩
  | both _ _ u v =>
    obtain ⟨_,a,r,s⟩ := u
    obtain ⟨_,b,t,w⟩ := v
    exact ⟨_,.both a b,fun i => and_congr (r i) (t i),fun i => and_congr (s i) (w i)⟩
  | either _ _ u v =>
    obtain ⟨_,a,r,s⟩ := u
    obtain ⟨_,b,t,w⟩ := v
    exact ⟨_,.either a b,fun i => or_congr (r i) (t i),fun i => or_congr (s i) (w i)⟩
  | iff _ _ u v =>
    obtain ⟨_,a,r,s⟩ := u
    obtain ⟨_,b,t,w⟩ := v
    exact ⟨_,.iff a b,fun i => iff_congr (r i) (t i),fun i => iff_congr (s i) (w i)⟩
  | arr _ _ u v =>
    obtain ⟨_,a,r,s⟩ := u
    obtain ⟨_,b,t,w⟩ := v
    exact ⟨_,.arr a b,fun i => imp_congr (r i) (t i),fun i => imp_congr (s i) (w i)⟩
  | @ex n a b _ u =>
    obtain ⟨T,k,r,s⟩ := u
    exact ⟨_,.ex k,somevar (F:=a) (G:=fun i => T Subtype.val i _ _) r,
      somevar (F:=b) (G:=fun i => T (fun z => (f z).val) i _ _) s⟩
  | @all n a b _ u =>
    obtain ⟨T,k,r,s⟩ := u
    exact ⟨_,.all k,universal (F:=a) (G:=fun i => T Subtype.val i _ _) r,
      universal (F:=b) (G:=fun i => T (fun z => (f z).val) i _ _) s⟩

end
end YarnI3.RelativeMap
