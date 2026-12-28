import Std

/-! §§4–7. Formal arrows keep both factors. These algebraic calculations
use equalities of rows, never extensional equality of their point actions. -/
namespace F1
universe u v

class Rows (R : Type u) extends Mul R, OfNat R 1 where
  app : R → R → R
  assoc : ∀ a b c : R, a*b*c = a*(b*c)
  unitL : ∀ a : R, 1*a = a
  unitR : ∀ a : R, a*1 = a
  idApp : ∀ a : R, app 1 a = a
  appId : ∀ a : R, app a 1 = 1
  comp : ∀ a b c : R, app (a*b) c = app a (app b c)
  map : ∀ a b c : R, app a (b*c) = app a b * app a c
  ld : ∀ a b c : R, app a (app b c) = app (app a b) (app a c)
  swap : ∀ a b : R, app a b * a = a*b

infixr:73 " ⊳ " => Rows.app

structure Arrow (R : Type u) where
  localRow : R
  path : R

variable {R : Type u} [Rows R]
open Rows
namespace Arrow
def total (D : Arrow R) := D.localRow * D.path
def update (D : Arrow R) (a : R) := D.localRow * (D.path ⊳ a)
def join (E D : Arrow R) := Arrow.mk (E.update D.localRow) (E.path * D.path)
def localOnly (w : R) := Arrow.mk w 1

theorem factor (D : Arrow R) (a : R) : D.update a * D.path = D.total * a := by
  unfold update total; rw [assoc,swap,assoc]

theorem total_join (E D : Arrow R) : (join E D).total = E.total * D.total := by
  unfold join total; dsimp only; rw [← assoc, factor,assoc]; rfl

theorem update_join (E D : Arrow R) (a : R) :
    (join E D).update a = E.update (D.update a) := by
  simp only [join,update,assoc,comp,map]

theorem join_assoc (E D C : Arrow R) : join (join E D) C = join E (join D C) := by
  change Arrow.mk ((join E D).update C.localRow) ((E.path*D.path)*C.path) = _
  rw [update_join,assoc]; rfl

theorem update_local (D : Arrow R) (w a : R) :
    D.update (w*a) = (D.total ⊳ w) * D.update a := by
  unfold update total
  rw [comp,← assoc,swap,assoc,map]

theorem same_pair (D : Arrow R) (w : R) :
    D.join (localOnly w) = (localOnly (D.total ⊳ w)).join D := by
  simp only [join,localOnly,update,total,unitL,unitR,idApp,comp,swap]

theorem recompute (D : Arrow R) (w a : R) :
    (D.join (localOnly w)).update a = (D.total ⊳ w) * D.update a := by
  rw [update_join]; simp only [update,localOnly,idApp]
  exact update_local D w a

/-- This quantifies over target indices; no assumption that j existed at the source. -/
theorem future_slot {I : Type v} {V : Type v} (D : Arrow R) (w a : R)
    (read : R → I → Nat → V) (valid : I → Prop) (j : I) (hj : valid j)
    (fixed : R → Nat → Prop) (act : R → Nat → Nat) (u du t : Nat)
    (fixW : fixed w u) (atD : act D.total u = du)
    (lift : ∀ r, fixed r u → fixed (D.total ⊳ r) (act D.total u))
    (transport : ∀ r, act (D.total ⊳ r) (act D.total u) = act D.total (act r u))
    (room : act D.total (act w u) ≤ t)
    (law : ∀ r, fixed r du → act r du ≤ t → ∀ i, valid i →
      read (r * D.update a) i t = read (D.update a) i t) :
    read ((D.join (localOnly w)).update a) j t = read (D.update a) j t := by
  rw [recompute]; apply law _ _ _ _ hj
  · rw [← atD]; exact lift _ fixW
  · rw [← atD,transport]; exact room
end Arrow

namespace Rows
def K (J : R) : Nat → R
  | 0 => J
  | n+1 => J ⊳ K J n

def block (J : R) (a : Nat) : Nat → R
  | 0 => 1
  | n+1 => K J (a+n) * block J a n

def start (H d i : Nat) := H+1+i*d
def G (J : R) (H d i : Nat) := block J (start H d i) d

theorem shift_K (J : R) {v u : Nat} (h : v ≤ u) : K J v ⊳ K J u = K J (u+1) := by
  induction v generalizing u with
  | zero => rfl
  | succ v ih =>
    cases u with
    | zero => omega
    | succ u => rw [K,K,← ld,ih (by omega)]; rfl

theorem shift_block (J : R) {v u : Nat} (h : v ≤ u) (t : Nat) :
    K J v ⊳ block J u t = block J (u+1) t := by
  induction t with
  | zero => simp only [block,appId]
  | succ t ih =>
    rw [block,map,shift_K J (by omega),ih,block,show u+1+t = u+t+1 by omega]

theorem block_shift (J : R) {v u : Nat} (h : v ≤ u) (d t : Nat) :
    block J v d ⊳ block J u t = block J (u+d) t := by
  induction d with
  | zero => rw [block,idApp,Nat.add_zero]
  | succ d ih => rw [block,comp,ih,shift_block J (by omega),Nat.add_assoc]

theorem start_next (H d i : Nat) : start H d (i+1) = start H d i + d := by
  unfold start; rw [Nat.succ_mul]; omega

theorem shift_G (J : R) (H d : Nat) {i j : Nat} (h : i ≤ j) :
    G J H d i ⊳ G J H d j = G J H d (j+1) := by
  unfold G; rw [start_next]
  exact block_shift _ (Nat.add_le_add_left (Nat.mul_le_mul_right d h) _) _ _

theorem split_block (J : R) (a r t : Nat) :
    block J a (r+t) = block J (a+r) t * block J a r := by
  induction t with
  | zero => rw [block.eq_1,unitL,Nat.add_zero]
  | succ t ih =>
    rw [← Nat.add_assoc,block,ih,block.eq_2 J (a+r) t,assoc,Nat.add_assoc]

def S (J : R) (H d t k : Nat) := block J (start H d k) (t-start H d k)
theorem split_S (J : R) {H d t k : Nat} (h : start H d (k+1) ≤ t) :
    S J H d t k = S J H d t (k+1) * G J H d k := by
  rw [start_next] at h
  unfold S G
  rw [start_next,show t - start H d k = d + (t - (start H d k+d)) by omega,split_block]

def Q (A : R) (g s : Nat → R) (i k : Nat) := A ⊳ (s k ⊳ g i)
theorem Q_shift (A J : R) (H d : Nat) (s : Nat → R) (i k : Nat) :
    Q A (G J H d) s 0 k ⊳ Q A (G J H d) s i k = Q A (G J H d) s (i+1) k := by
  unfold Q; rw [← ld,← ld,shift_G _ _ _ (Nat.zero_le _)]

theorem Q_pull (A : R) (g s : Nat → R) (i k : Nat) (h : s k = s (k+1) * g k) :
    Q A g s i k = Q A g s k (k+1) ⊳ Q A g s i (k+1) := by
  unfold Q; rw [h,comp,← ld,← ld]

theorem Q_square (A : R) (g s : Nat → R) (i k : Nat) (h : s k = s (k+1) * g k) :
    Q A g s i k * Q A g s k (k+1) = Q A g s k (k+1) * Q A g s i (k+1) := by
  rw [Q_pull A g s i k h,swap]

theorem Q_update (D : Arrow R) (A : R) (g s s' : Nat → R) (i k : Nat)
    (h : s' k = D.path * s k) :
    Q (D.update A) g s' i k = D.total ⊳ Q A g s i k := by
  unfold Q Arrow.update Arrow.total; rw [h,comp,comp,comp,ld D.path A]

end Rows
end F1
