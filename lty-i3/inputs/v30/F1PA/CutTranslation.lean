import F1PA.CutLanguage
namespace F1PA.Labels
open F1PA.Sets Board
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 6200
variable {X Z M : Type} {x y z a b c d e u v p q t j : X}
variable {r : Z → Z → Prop} {D E U V F Y W : Z}

namespace Arena
variable {H : Arena X} {f : X → X}


variable {n : Nat} {s : H.Shift f} {a' : f c = d} {P Q : X → X → Prop}

theorem cons_extend (x : H.Cut c) (e : Vars (H.Cut c) n) :
    extend (Fin.cases x e) = Fin.cases x.val (extend e) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem translate (h : H.Compatible f P Q)
    {A : Vars (H.Cut c) n → Prop} {B : Vars (H.Cut d) n → Prop}
    (m : (H.part c).Mirror (H.part d) (push s a')
      (fun x y => P x.val y.val) (fun x y => Q x.val y.val) A B) :
    ∃ K L, H.Link f K L ∧ (∀ u, K (extend u) ↔ A u) ∧ (∀ u, L (extend u) ↔ B u) := by
  induction m with
  | id i j =>
    obtain ⟨_,_,p,a,b⟩ := parallel i
    obtain ⟨_,_,q,g,w⟩ := parallel j
    refine ⟨_,_,Mirror.id p q,?_,?_⟩
    · intro e; rw [a,g]; exact ⟨Subtype.ext,congrArg Subtype.val⟩
    intro e; rw [b,w]; exact ⟨Subtype.ext,congrArg Subtype.val⟩
  | mem i j =>
    obtain ⟨_,_,p,a,b⟩ := parallel i
    obtain ⟨_,_,q,g,w⟩ := parallel j
    refine ⟨_,_,Mirror.mem p q,?_,?_⟩
    · intro e; rw [a,g]; rfl
    intro e; rw [b,w]; rfl
  | tri i j k =>
    obtain ⟨_,_,p,a,b⟩ := parallel i
    obtain ⟨_,_,q,g,w⟩ := parallel j
    obtain ⟨_,_,t,u,v⟩ := parallel k
    refine ⟨_,_,Mirror.tri p q t,?_,?_⟩
    · intro e; rw [a,g,u]; rfl
    intro e; rw [b,w,v]; rfl
  | extra i j =>
    obtain ⟨_,_,p,a,b⟩ := parallel i
    obtain ⟨_,_,q,g,w⟩ := parallel j
    refine ⟨_,_,h p q,?_,?_⟩
    · intro e; rw [a,g]
    intro e; rw [b,w]
  | neg _ ih =>
    obtain ⟨_,_,k,a,b⟩ := ih
    exact ⟨_,_,.neg k,fun x => not_congr (a x),fun y => not_congr (b y)⟩
  | both _ _ ih ik =>
    obtain ⟨_,_,m,h₁,h₂⟩ := ih
    obtain ⟨_,_,n,g₁,g₂⟩ := ik
    exact ⟨_,_,Mirror.both m n,fun u => and_congr (h₁ u) (g₁ u),
      fun u => and_congr (h₂ u) (g₂ u)⟩
  | either _ _ ih ik =>
    obtain ⟨_,_,m,h₁,h₂⟩ := ih
    obtain ⟨_,_,n,g₁,g₂⟩ := ik
    exact ⟨_,_,Mirror.either m n,fun u => or_congr (h₁ u) (g₁ u),
      fun u => or_congr (h₂ u) (g₂ u)⟩
  | arr _ _ ih ik =>
    obtain ⟨_,_,m,h₁,h₂⟩ := ih
    obtain ⟨_,_,n,g₁,g₂⟩ := ik
    exact ⟨_,_,Mirror.arr m n,fun u => imp_congr (h₁ u) (g₁ u),
      fun u => imp_congr (h₂ u) (g₂ u)⟩
  | iff _ _ ih ik =>
    obtain ⟨_,_,m,h₁,h₂⟩ := ih
    obtain ⟨_,_,n,g₁,g₂⟩ := ik
    exact ⟨_,_,Mirror.iff m n,fun u => iff_congr (h₁ u) (g₁ u),
      fun u => iff_congr (h₂ u) (g₂ u)⟩
  | @ex n R T _ ih =>
    obtain ⟨M,N,k,h₁,h₂⟩ := ih
    subst d
    refine ⟨fun e => ∃ x, H.below x c ∧ M (Fin.cases x e),
      fun e => ∃ x, H.below x (f c) ∧ N (Fin.cases x e),?_,?_,?_⟩
    · apply Mirror.ex
      apply Mirror.both (Mirror.extra (.pos 0) (.lit c))
      have eta : ∀ e : Vars X (n+1), (Fin.cases (e 0) (base e) : Vars X (n+1)) = e := by
        intro e; funext j; cases j using Fin.cases <;> rfl
      simp only [eta]
      exact k
    · intro e
      have z (x : H.Cut c) := h₁ (Fin.cases x e)
      simp only [cons_extend] at z
      constructor
      · rintro ⟨x,t,u⟩
        exact ⟨⟨x,t⟩,(z ⟨x,t⟩).mp u⟩
      rintro ⟨x,g⟩
      exact ⟨_,x.property,(z x).mpr g⟩
    · intro e
      have z (x : H.Cut (f c)) := h₂ (Fin.cases x e)
      simp only [cons_extend] at z
      constructor
      · rintro ⟨x,t,u⟩
        exact ⟨⟨x,t⟩,(z ⟨x,t⟩).mp u⟩
      rintro ⟨x,g⟩
      exact ⟨_,x.property,(z x).mpr g⟩
  | @all n R T _ ih =>
    obtain ⟨M,N,k,h₁,h₂⟩ := ih
    subst d
    refine ⟨fun e => ∀ x, H.below x c → M (Fin.cases x e),
      fun e => ∀ x, H.below x (f c) → N (Fin.cases x e),?_,?_,?_⟩
    · apply Mirror.all
      apply Mirror.arr (Mirror.extra (.pos 0) (.lit c))
      have eta : ∀ e : Vars X (n+1), (Fin.cases (e 0) (base e) : Vars X (n+1)) = e := by
        intro e; funext j; cases j using Fin.cases <;> rfl
      simp only [eta]
      exact k
    · intro e
      have z (x : H.Cut c) := h₁ (Fin.cases x e)
      simp only [cons_extend] at z
      constructor
      · intro g x
        exact (z x).mp (g _ x.property)
      intro g x t
      exact (z ⟨_,t⟩).mpr (g _)
    · intro e
      have z (x : H.Cut (f c)) := h₂ (Fin.cases x e)
      simp only [cons_extend] at z
      constructor
      · intro g x
        exact (z x).mp (g _ x.property)
      intro g x t
      exact (z ⟨_,t⟩).mpr (g _)

theorem restrict (s : H.Shift f) (a : f c = d) (h : H.Compatible f P Q) :
    (H.part c).Elementary (H.part d) (push s a)
      (fun x y => P x.val y.val) (fun x y => Q x.val y.val) := by
  intro A B m
  obtain ⟨M,N,k,p,q⟩ := translate h m
  have u : ∀ e : Vars X 0, M e ↔ A := by
    intro e
    rw [show e = extend (H:=H) (c:=c) Fin.elim0 from funext fun i => i.elim0]
    exact p _
  have v : ∀ e : Vars X 0, N e ↔ B := by
    intro e
    rw [show e = extend (H:=H) (c:=d) Fin.elim0 from funext fun i => i.elim0]
    exact q _
  rw [show M = fun _ => A from funext fun e => propext (u e),
      show N = fun _ => B from funext fun e => propext (v e)] at k
  exact s A B k

theorem restriction (s : H.Shift f) (a : f c = d) :
    (H.part c).Elementary (H.part d) (push s a) (H.part c).child (H.part d).child :=
  restrict (P:=H.child) (Q:=H.child) s a (fun p q => .mem p q)

end Arena
end
end F1PA.Labels
