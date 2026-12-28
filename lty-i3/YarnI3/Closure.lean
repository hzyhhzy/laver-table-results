import YarnI3.Digits

/-! Witnesses for all standard functions and for the certificate stream,
using only the two protected entries of the current column. -/
namespace YarnI3
open YarnI3.Dyadic
noncomputable section
set_option maxHeartbeats 1800000
variable {H : Periods} {P : Domain H} {n : Nat}

theorem cube_bound (d : Nat) (f : (Fin n → Nat) → Nat) :
    ∃ m, ∀ x, (∀ i, x i ≤ d) → f x ≤ m := by
  induction n with
  | zero =>
    refine ⟨f Fin.elim0,fun x _ => Nat.le_of_eq (congrArg f (funext fun i => i.elim0))⟩
  | succ n ih =>
    let g := fun (i : Fin (d+1)) (v : Fin n → Nat) => f (fun j => Fin.cases i.val v j)
    let h := fun i => Classical.choose (ih (g i))
    refine ⟨heightBound h,?_⟩
    intro x t
    let b : Fin (d+1) := ⟨x 0,Nat.lt_succ_of_le (t 0)⟩
    let v := fun j : Fin n => x j.succ
    have e : x = (fun j => Fin.cases b.val v j) := by
      funext j
      cases j using Fin.cases <;> rfl
    apply Nat.le_trans _ (height_le h b)
    rw [e]
    exact Classical.choose_spec (ih (g b)) v (fun j => t j.succ)

namespace Digits
variable (D : Digits P) (u : Rapid P)

theorem standard_closed (f : (Fin n → Nat) → Nat) (v : Fin n → Name P) :
    ∃ y, u.yes (fun a => D.read a y = f (D.tuple a v)) := by
  let m := fun d => Classical.choose (cube_bound d f)
  apply D.total u.toSelection (fun _ => f) v
  apply u.mono (u.fast m)
  intro a h
  have b := Classical.choose_spec (cube_bound (a.W.d a.i) f) (D.tuple a v)
    (fun z => D.limit a (v z))
  exact Nat.le_trans b (h _ a.i.isLt _ (Nat.le_refl _))

theorem unary (f : Nat → Nat) (x : Name P) :
    ∃ y, u.yes (fun a => D.read a y = f (D.read a x)) :=
  D.standard_closed u (n := 1) (fun v => f (v 0)) (fun _ => x)

theorem binary (f : Nat → Nat → Nat) (x y : Name P) :
    ∃ z, u.yes (fun a => D.read a z = f (D.read a x) (D.read a y)) :=
  D.standard_closed u (n := 2) (fun v => f (v 0) (v 1))
    (fun i => if i.val = 0 then x else y)

theorem constant (k : Nat) : ∃ x, u.yes (fun a => D.read a x = k) :=
  D.unary u (fun _ => k) (.initial 0)

theorem certificates (x : Name P) :
    ∃ y, u.yes (fun a => D.read a y = a.W.sys.cert (D.read a x)) := by
  apply D.total u.toSelection (n := 1) (fun W v => W.sys.cert (v 0)) (fun _ => x)
  exact u.always fun a => a.W.sys.ready _ a.i.isLt _ (D.limit a x)

end Digits
end
end YarnI3
