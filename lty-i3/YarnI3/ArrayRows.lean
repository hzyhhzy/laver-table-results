import YarnI3.WindowAction

/-! A triangular array of synchronizers. Its boundary and its interior give two different application identities. These are equalities of rows, including all entries outside the current column. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

open Scene.Route
namespace ArrayRows

def step (h : Nat) := stride h + stride h
def index (h a : Nat) := time h (2*a)
def tag (a b : Nat) := 2 * LTF.A.Model.pair a b

theorem next (h a : Nat) : index h (a+1) = index h a + step h := by
  unfold index time step
  rw [show 2*(a+1)+1 = 2*a+1+2 by omega,Nat.add_mul,Nat.two_mul (stride h)]
  omega

theorem mono {a b} (h : Nat) (p : a ≤ b) : index h a ≤ index h b :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : 2*a+1 ≤ 2*b+1)) _

theorem strict {a b} (h : Nat) (p : a < b) : index h a < index h b := by
  have g := mono h p
  have z := stride_pos h
  rw [next] at g
  unfold step at g
  omega

theorem tag_big (a b : Nat) : 2*b < tag a b := by
  have l : b < LTF.A.Model.pair a b := LTF.A.Model.snd_lt_pair a b
  unfold tag
  omega

theorem tag_inj {a b r t : Nat} (e : tag a b = tag r t) : a = r ∧ b = t := by
  unfold tag at e
  exact LTF.A.Model.pair_inj (by omega)

theorem fits {b : Nat} (l : tag a b ≤ W.d i) : index W.h b ≤ (W.stage i).t := by
  obtain ⟨r,_,e⟩ := digit_ready (W.starts i)
  have t : (W.stage i).t = time W.h (W.d i) + r := e
  have g := tag_big a b
  exact Nat.le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right (stride W.h) (by omega : 2*b+1 ≤ W.d i+1)) _)
    (t.symm ▸ Nat.le_add_right (time W.h (W.d i)) r)

def top (i : W.Ix) : W.Local i := window i (W.stage i).t (step W.h)

def part (i : W.Ix) (a b : Nat) : W.Local i :=
  past i (index W.h b) (index W.h a) (step W.h)

theorem part_flow (D : W.Route i j) {b : Nat} (h : index W.h b ≤ (W.stage i).t) :
    D.raise (part i a b) = D.factor.raise (part j a b) :=
  D.past_flow h _ _

theorem interior (i : W.Ix) {a b : Nat} (p : a ≤ b) (r : Nat) :
    (part i a r).raise (part i b r) = part i (b+1) r := by
  unfold part past
  rw [← distribute,window_app i (mono W.h p),next]

theorem boundary (i : W.Ix) {b : Nat} (p : index W.h (b+1) ≤ (W.stage i).t) (a : Nat) :
    (part i b (b+1)).raise (part i a (b+1)) = part i a b := by
  unfold part past
  rw [← distribute,← raise_chain _ (window i (index W.h (b+1)) _)]
  rw [next] at p ⊢
  rw [window_comp,show step W.h + ((W.stage i).t-(index W.h b+step W.h)) =
      (W.stage i).t-index W.h b by omega]

theorem edge_top (i : W.Ix) {a b : Nat} (l : a ≤ b)
    (p : index W.h (b+1) ≤ (W.stage i).t) :
    (part i a (b+1)).raise (part i b (b+1)) = top i := by
  rw [interior i l]
  unfold part past top
  rw [window_app i (Nat.le_refl _),Nat.add_sub_of_le p]

end ArrayRows

end
end YarnI3
