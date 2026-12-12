import Elementary
set_option autoImplicit false
namespace FiniteTypes
open Lev LaverCPS
variable {g : Ctx} {P : Dom} {G : Ty P}
theorem e_mono (w : Frame) {i j} (h : i ≤ j) : w.e i ≤ w.e j := by
  induction j with
  | zero => rw [show i=0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · subst i;exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (w.inc _)
def below (b : Cap g) (ρ : Map P (E g)) : Ty (P ⋄ N) :=
  pureT (fun w p => b.val (nums w (ρ.f w p.1)) ≤ (show Nat from p.2)) (by
    intro w j p
    change (b.val (nums w (ρ.f w ((P w).go j p.1))) ≤ _) ↔ _
    rw [Map.act,num_act];rfl)
theorem cap (b : Cap g) (ρ : Map P (E g)) (s : Sat G) :
    Sat (G.wk N ⊓ₜ below b ρ) := by
  induction b generalizing P with
  | zero => exact s.addZero fun _ _ _ v => ⟨v,Nat.le_refl _⟩
  | var i =>
    exact s.forget fun w p _ hp v =>
      ⟨(p,((get i).comp ρ).f w p),avPair.mpr ⟨hp,Nat.lt_of_le_of_lt
        (((get i).comp ρ).bound ..) hp⟩,v,Nat.le_refl _⟩
  | more a ih =>
    apply ((ih ρ s).addOne (H:=(G.wk N ⊓ₜ below a ρ).wk N ⊓ₜ reach (snd P N) Nat.succ)
      (snd P N) (fun _ _ _ v => ⟨v,Nat.le_refl _⟩)).forget
    exact fun _ p _ hp v => ⟨(p.1.1,p.2),avPair.mpr
      ⟨(avPair.mp (avPair.mp hp).1).1,(avPair.mp hp).2⟩,v.1.1,Nat.le_trans
        (Nat.succ_le_succ v.1.2) v.2⟩
  | exp a ih =>
    apply (growPow (ih ρ s) (snd P N)).forget
    exact fun _ p _ hp v => ⟨(p.1.1,p.2),avPair.mpr
      ⟨(avPair.mp (avPair.mp hp).1).1,(avPair.mp hp).2⟩,v.1.1,Nat.le_trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) v.1.2) v.2⟩
  | join a b ia ib =>
    apply (ib (ρ.comp (fst P N)) (ia ρ s)).forget
    intro w p t hp v
    refine ⟨(p.1.1,Nat.max p.1.2 p.2),avPair.mpr ⟨(avPair.mp (avPair.mp hp).1).1,?_⟩,
      v.1.1,Nat.max_le.mpr ⟨Nat.le_trans v.1.2 (Nat.le_max_left ..),Nat.le_trans v.2 (Nat.le_max_right ..)⟩⟩
    change w.e (max (show Nat from p.1.2) (show Nat from p.2)) < _
    rcases Nat.le_total (show Nat from p.1.2) (show Nat from p.2) with h|h
    · rw [Nat.max_eq_right h];exact (avPair.mp hp).2
    · rw [Nat.max_eq_left h];exact (avPair.mp (avPair.mp hp).1).2

theorem witness {G : Ty (E g)} (s : Sat G) (b : Cap g) (a : Numeric (n::g))
    (h : Total b a) : Sat (G.wk N ⊓ₜ (read (Form.ar a)).a) := by
  apply (cap b (ident (E g)) s).forget
  intro w p t hp v
  obtain ⟨x,hx,l⟩ := h (nums (g:=g) w p.1)
  have eq : nums (g:=n::g) w (p.1,x) = assign (nums (g:=g) w p.1) x := by
    funext i;cases i <;> rfl
  rw [←eq] at l
  exact ⟨(p.1,x),avPair.mpr ⟨(avPair.mp hp).1, Nat.lt_of_le_of_lt
    (e_mono w (Nat.le_trans hx v.2)) (avPair.mp hp).2⟩,v.1,l⟩
end FiniteTypes
