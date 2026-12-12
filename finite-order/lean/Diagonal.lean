import Refutation
import Standard
set_option autoImplicit false
namespace LaverCPS
open FiniteTypes
variable {P : Dom} {G : Ty P} {f : Nat → Nat}

/-- One application of the putative theorem, with a numerical input already
    available. No bound on the size of its witness is assumed. -/
theorem fromProof {R : Nat → Nat → Prop} (d : Proves (bound R))
    (le : ∀ x y, R x y → f x ≤ y) : Grow f := by
  intro P G s x
  have h := force d s
  let L := (read (Form.ar (g:=[.n,.n]) fun v => R (v (.s .z)) (v .z))).a
  let B := (guardT .n).sub (snd (One ⋄ N) N) ⊓ₜ L
  let m := (unitMap P).pair x
  have v : Sat (G ⊓ₜ (¬ₜ B.bind).sub m) := by
    rcases h.branch ((¬ₜ B.bind).sub m) with k|k
    · exact k.mp fun _ _ _ a => ⟨a.1.1,a.2⟩
    exfalso
    apply k.clash (((guardT .n).sub (snd One N) ⊓ₜ ¬ₜ ¬ₜ B.bind).r+2)
    intro w hw p t _ hp a
    exact ⟨_,hw,Ty.call (E:=(guardT .n).sub (snd One N) ⊓ₜ ¬ₜ ¬ₜ B.bind) (p:=())
      (x:=x.f w p) a.1.2 (Nat.lt_of_le_of_lt (x.bound ..) hp) ⟨trivial,unSubK _ m a.2⟩⟩
  rw [Ty.sub_neg,Ty.sub_bind] at v
  exact (v.takeB (E:=B.sub (m.lift N)) fun _ _ _ a => a.2).mp fun _ _ _ a =>
    ⟨a.1.1,le _ _ a.2.2⟩

def diag (f : Nat → Nat) : Ty N :=
  pureT (fun w x => ∀ z, f x < z → w.C z) (fun _ _ _ => .rfl)

theorem Grow.contra (h : Grow f) (s : Sat (diag f)) : False := by
  apply (h s (ident N)).clash 0
  intro w _ p t _ hp a
  have lt : w.e p.2 < t 0 := (avPair.mp hp).2
  exact ⟨0,Nat.zero_le _,a.1 _ (Nat.lt_of_le_of_lt (Nat.le_trans a.2 (w.low p.2)) lt)⟩

end LaverCPS
