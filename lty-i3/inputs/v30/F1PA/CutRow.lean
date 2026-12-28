import F1PA.CutImages
/-! A child row built strictly below the next marker names the desired
set. Only closure for the particular row is used. -/
namespace F1PA.Labels
open F1PA.Sets Board
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 6200
variable {X Z M : Type} {x y z a b c d e u v p q t j : X}
variable {r : Z → Z → Prop} {D E U V F Y W : Z}

namespace Arena
variable {H : Arena X} {f : X → X}

variable {K : Interpretation H r}
open LTF.A.Model (Ops IsPA le lt add S num le_add_left le_add_right le_trans
  le_refl lt_succ_self le_of_lt succ_add add_succ zero_add add_zero)
variable {N : Type} [Ops N] {i n m t₀ o : N}

variable {w k θ : Z} {A : Presentation r w N}


def Within (H : Arena X) (a b : X) := ∀ x, H.below x a → H.below x b
theorem Within.trans (p : H.Within a b) (q : H.Within b c) : H.Within a c :=
  fun x t => q x (p x t)

namespace Interpretation
variable {P : Z → Prop}
def Row (K : Interpretation H r) (a b c : X) (P : Z → Prop) :=
  ∃ y, H.below y b ∧ ∀ x, H.below x c →
    (H.child x y ↔ H.below x a ∧ K.good x ∧ P (K.val x))

theorem Valid.collect (L : K.Valid c U) (i : H.Within a c) (j : H.Within b c)
    (u : K.Row a b c P) :
    ∃ y, H.below y b ∧ K.good y ∧
      ∀ v, r v (K.val y) ↔ ∃ x, K.names a x v ∧ P (K.val x) := by
  obtain ⟨y,m,e⟩ := u
  let v : H.Cut c := ⟨y,j _ m⟩
  have w : K.good y := (L.well v).mp (Board.good fun z h => (L.well z).mpr ((e _ z.property).mp h).2.1)
  refine ⟨y,m,w,fun z => ?_⟩
  constructor
  · intro h
    obtain ⟨x,p,g,rfl⟩ := L.onto (L.trans _ (L.image v.property w) _ h)
    let l : H.Cut c := ⟨x,p⟩
    obtain ⟨s,f,u⟩ := (L.mem l v g w).mp h
    obtain ⟨k,t,z⟩ := (e s.val s.property).mp f
    exact ⟨s.val,⟨k,t,((L.eq l s g t).mpr u).symm⟩,z⟩
  rintro ⟨x,⟨p,g,rfl⟩,t⟩
  let l : H.Cut c := ⟨x,i _ p⟩
  exact (L.mem l v g w).mpr ⟨l,(e x l.property).mpr ⟨p,g,t⟩,(L.eq l l g g).mp rfl⟩

theorem Valid.set (L : K.Valid c U) (i : H.Within a c)
    (J : K.represents a V) (u : K.Row a c c P) (v : ∀ x, P x → r x V) :
    ∃ D, ∀ z, r z D ↔ P z := by
  obtain ⟨y,_,_,q⟩ := L.collect i (fun _ z => z) u
  refine ⟨K.val y,fun z => (q z).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,⟨_,_,rfl⟩,p⟩
    exact p
  intro p
  obtain ⟨x,b,_⟩ := (J _).mp (v _ p)
  exact ⟨_,b,b.2.2.symm ▸ p⟩
end Interpretation
end Arena
end
end F1PA.Labels
