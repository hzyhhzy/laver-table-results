import CoreNames

/- A finite prefix of any argument in the proof can be tested in frames
   of arbitrarily large height on paths of arbitrarily large length. -/
set_option autoImplicit false
namespace LaverCPS
open InnerInduction

structure Frame where
  s : System
  h : Nat
  e : Nat → Nat
  inc : ∀ n, e n ≤ e (n+1)
  low : ∀ n, n ≤ e n
  C : Nat → Prop
  up : AnswerUp C
  useCol : SeqN → Prop
  asc : ∀ t, useCol t → ∀ i j, i < j → j ≤ h → t i < t j
  edge : SeqN → SeqN → Prop
  hop : ∀ t u, edge t u → Hop s h t u
  colMap : ∀ j t, useCol t → useCol (onSeq (s := s) j t)
  edgeMap : ∀ j t u, edge t u → edge (onSeq (s := s) j t) (onSeq j u)
  zero : ∀ t, useCol t → e 0 < t 0
  succ : ∀ n t, useCol t → e n < t 0 → e (n+1) ≤ t h
  small : ∀ t, useCol t → ∀ n, e n < t 0 → ∀ r, r+4 < h →
    ∃ Y : Nat → SeqN, Y 0 = t ∧ (∀ i, i < n → Hop s (r+4) (Y i) (Y (i+1))) ∧
      Y n (r+2) ≤ t h

structure Path (w : Frame) (n : Nat) where
  y : Nat → SeqN
  good : ∀ i, i ≤ n → w.useCol (y i)
  step : ∀ i j, i < j → j ≤ n → w.edge (y i) (y j)

namespace Path
variable {w : Frame} {n : Nat} (Y : Path w n)
def part (i k : Nat) (h : i+k ≤ n) : Path w k where
  y j := Y.y (i+j)
  good j hj := Y.good _ (by omega)
  step _ _ ha hb := Y.step _ _ (by omega) (by omega)
def lift (j : w.s.M) : Path w n where
  y i := onSeq j (Y.y i)
  good i hi := w.colMap j _ (Y.good i hi)
  step _ _ ha hb := w.edgeMap j _ _ (Y.step _ _ ha hb)
theorem gap {i j r} (hi : i < j) (hj : j ≤ n) (hr : r ≤ w.h) :
    Y.y i r < Y.y j 0 := (w.hop _ _ (Y.step _ _ hi hj)).1 _ hr
theorem first {i} (hi : i ≤ n) : Y.y i 0 ≤ Y.y i w.h := by
  by_cases h : 0 < w.h
  · exact Nat.le_of_lt (w.asc _ (Y.good _ hi) _ _ h (Nat.le_refl _))
  · rw [show w.h = 0 by omega]; exact Nat.le_refl _
end Path

abbrev Dom := (w : Frame) → Space w.s
abbrev El (P : Dom) (w : Frame) := (P w).Obj
def N : Dom := fun w => {
  Obj := Nat, supp := w.e, go := fun _ i => i
  unit := fun _ => rfl, comp := fun _ _ _ => rfl
  bound := fun j i => ptInfl j (w.e i)
  fix := fun _ _ _ _ _ => rfl }
def S : Dom := fun w => sets w.s
def F : Dom := fun w => families w.s
def One : Dom := fun _ => {
  Obj := Unit, supp := fun _ => 0, go := fun _ i => i
  unit := fun _ => rfl, comp := fun _ _ _ => rfl
  bound := fun _ _ => Nat.zero_le _
  fix := fun _ _ _ _ _ => rfl }
def ext (P X : Dom) : Dom := fun w => {
  Obj := El P w × El X w
  supp := fun p => max ((P w).supp p.1) ((X w).supp p.2)
  go := fun j p => ((P w).go j p.1, (X w).go j p.2)
  unit := by intro p; simp only [Space.unit]
  comp := by intro _ _ _; simp only [Space.comp]
  bound := by
    intro j p
    exact Nat.max_le.mpr ⟨Nat.le_trans ((P w).bound ..) (ptMono j (Nat.le_max_left ..)),
      Nat.le_trans ((X w).bound ..) (ptMono j (Nat.le_max_right ..))⟩
  fix := by
    intro j c p h hp
    rw [Space.fix _ _ _ _ h (Nat.lt_of_le_of_lt (Nat.le_max_left ..) hp),
      Space.fix _ _ _ _ h (Nat.lt_of_le_of_lt (Nat.le_max_right ..) hp)] }
infixl:68 " ⋄ " => ext

variable {P X Y : Dom}
def Av (P : Dom) (w : Frame) (p : El P w) (t : SeqN) := (P w).supp p < t 0

theorem avPair {w : Frame} {p : El P w} {x : El X w} {t : SeqN} :
    Av (P ⋄ X) w (p,x) t ↔ Av P w p t ∧ Av X w x t :=
  Nat.max_lt

structure Map (P X : Dom) where
  f : ∀ w, El P w → El X w
  act : ∀ w j p, f w ((P w).go j p) = (X w).go j (f w p)
  bound : ∀ w p, (X w).supp (f w p) ≤ (P w).supp p

def fst (P X : Dom) : Map (P ⋄ X) P :=
  ⟨fun _ p => p.1, fun _ _ _ => rfl, fun _ _ => Nat.le_max_left ..⟩
def snd (P X : Dom) : Map (P ⋄ X) X :=
  ⟨fun _ p => p.2, fun _ _ _ => rfl, fun _ _ => Nat.le_max_right ..⟩
def ident (P : Dom) : Map P P :=
  ⟨fun _ p => p, fun _ _ _ => rfl, fun _ _ => Nat.le_refl _⟩
def Map.comp (f : Map X Y) (g : Map P X) : Map P Y :=
  ⟨fun w p => f.f w (g.f w p), by intros; rw [g.act,f.act],
    fun w p => Nat.le_trans (f.bound ..) (g.bound w p)⟩
def Map.pair (f : Map P X) (g : Map P Y) : Map P (X ⋄ Y) :=
  ⟨fun w p => (f.f w p, g.f w p), by intros; rw [f.act,g.act]; rfl,
    fun w p => Nat.max_le.mpr ⟨f.bound w p, g.bound w p⟩⟩

structure Ty (P : Dom) where
  r : Nat
  ok : r = 0 ∨ 2 ≤ r
  holds : ∀ w, El P w → SeqN → Prop
  reg : ∀ w, Regular (P w) r (holds w)

namespace Ty
def sub (A : Ty X) (f : Map P X) : Ty P where
  r := A.r
  ok := A.ok
  holds w p := A.holds w (f.f w p)
  reg w := by
    constructor
    · intro p t j h; rw [f.act]; exact (A.reg w).cov _ _ j h
    · exact fun p => (A.reg w).more (f.f w p)

def wk (A : Ty P) (X : Dom) := A.sub (fst P X)

def top (P : Dom) : Ty P :=
  ⟨0, .inl rfl, fun _ _ _ => True, fun _ => ⟨by simp, by simp⟩⟩

theorem same (A : Ty P) {w : Frame} {p : El P w} {t u : SeqN}
    (he : ∀ i, i ≤ A.r → t i = u i) : A.holds w p t → A.holds w p u :=
  (A.reg w).more _ _ _ (fun i hi => he i (Nat.le_of_lt hi)) (Nat.le_of_eq (he _ (Nat.le_refl _)))

theorem higher {w : Frame} {A : Ty P} {k : Nat} (h : A.r ≤ k) :
    Regular (P w) k (A.holds w) := by
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · exact A.reg w
  · exact ⟨(A.reg w).cov, fun _ _ _ he _ => A.same fun i hi => he i (Nat.lt_of_le_of_lt hi lt)⟩

def both (A B : Ty P) : Ty P where
  r := max A.r B.r
  ok := by have := A.ok; have := B.ok; omega
  holds w p t := A.holds w p t ∧ B.holds w p t
  reg w := by
    have ha := higher (w := w) (A := A) (Nat.le_max_left A.r B.r)
    have hb := higher (w := w) (A := B) (Nat.le_max_right A.r B.r)
    exact ⟨fun p t j h => ⟨ha.cov p t j h.1,hb.cov p t j h.2⟩,
           fun p t u he hl h => ⟨ha.more p t u he hl h.1,hb.more p t u he hl h.2⟩⟩

def neg (A : Ty P) : Ty P :=
  ⟨A.r+2, .inr (by omega), fun w => RejectAt (P w) w.C (A.r+2) (A.holds w),
   fun w => reject_regular w.up (A.reg w) (by omega)⟩

def bind (A : Ty (P ⋄ X)) : Ty P where
  r := A.r+2
  ok := .inr (by omega)
  holds w p t := ∀ j x, (X w).supp x < w.s.pt j (t 0) →
    A.holds w ((P w).go j p,x) (onSeq j t) → w.C (w.s.pt j (t (A.r+2)))
  reg w := by
    constructor
    · intro p t h hp j x hx ha
      have hh := hp (w.s.mul j h) x
      have eqt : onSeq (w.s.mul j h) t = onSeq j (onSeq h t) := funext fun i => w.s.pt_mul _ _ _
      simp only [Space.comp, eqt, System.pt_mul] at hh
      exact hh hx ha
    · intro p t u he le hp j x hx ha
      rw [← he 0 (by omega)] at hx
      apply w.up _ _ (ptMono j le) (hp j x hx ?_)
      exact earlier (A.reg w) _ (prefix_eq he (Nat.le_refl _)) (by omega) ha
end Ty
infixl:55 " ⊓ₜ " => Ty.both
prefix:80 "¬ₜ" => Ty.neg
end LaverCPS

namespace LaverCPS
open InnerInduction
variable {P X : Dom} {A B D G : Ty P}

theorem eqOn {s : System} (t : SeqN) : onSeq s.e t = t :=
  funext fun _ => s.pt_e _

theorem Ty.close {w : Frame} {p : El P w} {t : SeqN}
    (k : (¬ₜ A).holds w p t) (h : A.holds w p t) : w.C (t (A.r+2)) := by
  have hk := k w.s.e
  rw [Space.unit,eqOn,System.pt_e] at hk
  exact hk h

theorem Ty.call {E : Ty (P ⋄ X)} {w : Frame} {p : El P w} {x : El X w} {t : SeqN}
    (k : E.bind.holds w p t) (hx : Av X w x t) (h : E.holds w (p,x) t) :
    w.C (t (E.r+2)) := by
  have hk := k w.s.e x
  rw [Space.unit,eqOn,System.pt_e,System.pt_e] at hk
  exact hk hx h

theorem Ty.pass {w : Frame} {p : El P w} {t u : SeqN}
    (le : A.r ≤ w.h) (e : w.edge t u) (hp : Av P w p t) (a : A.holds w p t) :
    A.holds w p u := carry (A.reg w) A.ok le p hp (w.hop _ _ e) a

theorem Av.pass {w : Frame} {p : El P w} {t u : SeqN} (hp : Av P w p t)
    (e : w.edge t u) : Av P w p u :=
  Nat.lt_trans hp ((w.hop _ _ e).1 _ (Nat.zero_le _))

/-- Arbitrarily tall, arbitrarily long counterexamples. Using an exact length
    makes the contrapositive of the definition a uniform finite bound. -/
def Sat (G : Ty P) : Prop :=
  ∀ n : Nat, ∃ (w : Frame) (_ : n ≤ w.h) (Y : Path w n) (p : El P w),
    Av P w p (Y.y 0) ∧ G.holds w p (Y.y 0) ∧ ¬ w.C (Y.y n w.h)

namespace Sat
theorem imp (h : Sat A)
    (f : ∀ w p t, Av P w p t → A.holds w p t → B.holds w p t) : Sat B := by
  intro n
  obtain ⟨w,hw,Y,p,hp,a,hn⟩ := h n
  exact ⟨w,hw,Y,p,hp,f _ _ _ hp a,hn⟩

theorem mp (h : Sat A) (f : ∀ w p t, A.holds w p t → B.holds w p t) : Sat B :=
  h.imp fun w p t _ => f w p t

theorem left (h : Sat (A ⊓ₜ B)) : Sat A := h.mp fun _ _ _ v => v.1
theorem right (h : Sat (A ⊓ₜ B)) : Sat B := h.mp fun _ _ _ v => v.2

theorem forget {E : Ty X} (h : Sat A)
    (f : ∀ w p t, Av P w p t → A.holds w p t → ∃ x, Av X w x t ∧ E.holds w x t) :
    Sat E := by
  intro n
  obtain ⟨w,hw,Y,p,hp,a,hn⟩ := h n
  obtain ⟨x,hx,b⟩ := f _ _ _ hp a
  exact ⟨w,hw,Y,x,hx,b,hn⟩

theorem moveOn {E : Ty X} (h : Sat A) (d k : Nat)
    (f : ∀ (w : Frame), k ≤ w.h → ∀ (Y : Path w d) (p : El P w),
      Av P w p (Y.y 0) → A.holds w p (Y.y 0) →
      ∃ x, Av X w x (Y.y d) ∧ E.holds w x (Y.y d)) : Sat E := by
  intro n
  obtain ⟨w,hw,Y,p,hp,a,hn⟩ := h (d+n+k+1)
  obtain ⟨x,hx,b⟩ := f w (by omega) (Y.part 0 d (by omega)) p
    (by simpa only [Path.part, Nat.zero_add] using hp)
    (by simpa only [Path.part, Nat.zero_add] using a)
  refine ⟨w,by omega,Y.part d n (by omega),x,?_,?_,?_⟩
  · simpa only [Path.part,Nat.zero_add,Nat.add_zero] using hx
  · simpa only [Path.part,Nat.zero_add,Nat.add_zero] using b
  · exact fun hh => hn (w.up _ _ (Nat.le_trans
      (Nat.le_of_lt (Y.gap (i := d+n) (j := d+n+k+1) (by omega) (by omega) (Nat.le_refl _)))
      (Y.first (Nat.le_refl _))) hh)

theorem clash (h : Sat A) (k : Nat)
    (f : ∀ w, k ≤ w.h → ∀ p t, w.useCol t → Av P w p t → A.holds w p t →
      ∃ i, i ≤ w.h ∧ w.C (t i)) : False := by
  obtain ⟨w,hw,Y,p,hp,a,hn⟩ := h (k+1)
  obtain ⟨i,hi,c⟩ := f w (by omega) p _ (Y.good _ (Nat.zero_le _)) hp a
  exact hn (w.up _ _ (Nat.le_trans (Nat.le_of_lt
    (Y.gap (i := 0) (j := k+1) (by omega) (Nat.le_refl _) hi)) (Y.first (Nat.le_refl _))) c)

theorem conflict (h : Sat (A ⊓ₜ ¬ₜ A)) : False :=
  h.clash (A.r+2) fun _ he _ _ _ _ v => ⟨_,he,Ty.close v.2 v.1⟩

theorem collision (h : Sat A)
    (f : ∀ w p t, A.holds w p t → B.holds w p t ∧ (¬ₜ B).holds w p t) : False :=
  (h.mp (B := B ⊓ₜ ¬ₜ B) f).conflict

theorem branch (h : Sat G) (A : Ty P) : Sat (G ⊓ₜ A) ∨ Sat (G ⊓ₜ ¬ₜ A) := by
  by_cases hh : Sat (G ⊓ₜ A)
  · exact .inl hh
  right
  unfold Sat at hh
  obtain ⟨n,hn⟩ := Classical.not_forall.mp hh
  apply h.moveOn (n+1) (n+G.r+A.r+2)
  intro w hw Y p hp g
  have e := Y.step 0 (n+1) (by omega) (Nat.le_refl _)
  refine ⟨p,hp.pass e,Ty.pass (by omega) e hp g,?_⟩
  intro j ha
  obtain ⟨q,hq,he,hu⟩ := (w.hop _ _ e).2 (A.r+2) (by omega) (by omega)
  let m := w.s.mul j q
  have ee : Before (onSeq m (Y.y 0)) (onSeq j (Y.y (n+1))) (A.r+2) :=
    fun i hi => (w.s.pt_mul _ _ _).trans (congrArg (w.s.pt j) (he i hi))
  have hpm : (P w).go m p = (P w).go j p := by
    rw [show m = w.s.mul j q from rfl, Space.comp, Space.fix _ _ _ p hq hp]
  have ha' := earlier (A.reg w) _ ee (by omega) ha
  rw [← hpm] at ha'
  have hc : w.C (w.s.pt m (Y.y n w.h)) := by
    apply Classical.byContradiction
    intro nc
    apply hn
    refine ⟨w, by omega, (Y.lift m).part 0 n (by omega), (P w).go m p, ?_,
      ⟨(G.reg w).cov _ _ m g, ha'⟩, ?_⟩
    · exact Nat.lt_of_le_of_lt ((P w).bound ..) (w.s.strict m hp)
    · simpa only [Path.part,Path.lift,Nat.zero_add,onSeq] using nc
  rw [show m = w.s.mul j q from rfl, w.s.pt_mul] at hc
  exact w.up _ _ (ptMono j (Nat.le_trans (Nat.le_of_lt (w.s.strict q
    (Y.gap (i := n) (j := n+1) (by omega) (by omega) (Nat.le_refl _)))) hu)) hc

theorem fresh (h : Sat G) (A : Ty (P ⋄ X)) :
    Sat (G.wk X ⊓ₜ A) ∨ Sat (G ⊓ₜ A.bind) := by
  by_cases hh : Sat (G.wk X ⊓ₜ A)
  · exact .inl hh
  right
  unfold Sat at hh
  obtain ⟨n,hn⟩ := Classical.not_forall.mp hh
  apply h.moveOn (n+1) (n+G.r+A.r+2)
  intro w hw Y p hp g
  have e := Y.step 0 (n+1) (by omega) (Nat.le_refl _)
  refine ⟨p,hp.pass e,Ty.pass (by omega) e hp g,?_⟩
  intro j x hx ha
  obtain ⟨q,hq,he,hu⟩ := (w.hop _ _ e).2 (A.r+2) (by omega) (by omega)
  let m := w.s.mul j q
  have ee : Before (onSeq m (Y.y 0)) (onSeq j (Y.y (n+1))) (A.r+2) :=
    fun i hi => (w.s.pt_mul _ _ _).trans (congrArg (w.s.pt j) (he i hi))
  have hpm : (P w).go m p = (P w).go j p := by
    rw [show m = w.s.mul j q from rfl, Space.comp, Space.fix _ _ _ p hq hp]
  have ha' := earlier (A.reg w) _ ee (by omega) ha
  rw [← hpm] at ha'
  have hc : w.C (w.s.pt m (Y.y n w.h)) := by
    apply Classical.byContradiction
    intro nc
    apply hn
    refine ⟨w, by omega, (Y.lift m).part 0 n (by omega), ((P w).go m p, x),
      avPair.mpr ⟨Nat.lt_of_le_of_lt ((P w).bound ..) (w.s.strict m hp),?_⟩,
      ⟨(G.reg w).cov _ _ m g, ha'⟩, ?_⟩
    · change (X w).supp x < onSeq m (Y.y 0) 0
      rw [ee _ (by omega : 0 < A.r+2)]
      exact hx
    · simpa only [Path.part,Path.lift,Nat.zero_add,onSeq] using nc
  rw [show m = w.s.mul j q from rfl, w.s.pt_mul] at hc
  exact w.up _ _ (ptMono j (Nat.le_trans (Nat.le_of_lt (w.s.strict q
    (Y.gap (i := n) (j := n+1) (by omega) (by omega) (Nat.le_refl _)))) hu)) hc
end Sat
end LaverCPS
