import Induct
set_option autoImplicit false
namespace LaverCPS
open FiniteTypes
variable {P : Dom} {G : Ty P} {f : Nat → Nat}

abbrev valN (x : Map P N) (w : Frame) (p : El P w) : Nat := x.f w p
theorem valN_act (x : Map P N) (w : Frame) (j) (p) :
    valN x w ((P w).go j p) = valN x w p := x.act ..

def reach (x : Map P N) (f : Nat → Nat) : Ty (P ⋄ N) :=
  pureT (fun w p => f (valN x w p.1) ≤ (show Nat from p.2))
    (fun w j p => by change (f (valN x w ((P w).go j p.1)) ≤ _) ↔ _; rw [valN_act];rfl)

def Grow (f : Nat → Nat) : Prop :=
  ∀ {P : Dom} {G : Ty P}, Sat G → ∀ x : Map P N, Sat (G.wk N ⊓ₜ reach x f)

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => f (iter f n x)

def many (f : Nat → Nat) (n : Nat) := iter f n n
def reached (x : Map P N) (f : Nat → Nat) : Ty (P ⋄ N ⋄ N) :=
  pureT (fun w p => iter f p.1.2 (valN x w p.1.1) ≤ (show Nat from p.2))
    (fun w j p => by
      change (iter f p.1.2 (valN x w ((P w).go j p.1.1)) ≤ _) ↔ _; rw [valN_act];rfl)

theorem iterMono (m : ∀ a b, a ≤ b → f a ≤ f b) (i : Nat) {a b} (h : a ≤ b) :
    iter f i a ≤ iter f i b := by
  induction i with
  | zero => exact h
  | succ i ih => exact m _ _ ih

theorem Grow.many (h : Grow f) (m : ∀ a b, a ≤ b → f a ≤ f b) : Grow (LaverCPS.many f) := by
  intro P G s x
  let B := reached x f
  let A := ¬ₜ B.bind
  let e := (ident P).pair x
  rcases s.branch (A.sub e) with u|u
  · unfold A at u
    rw [Ty.sub_neg,Ty.sub_bind] at u
    exact (u.takeB (E:=B.sub (e.lift N)) fun _ _ _ v => v.2).mp fun _ _ _ v =>
      ⟨v.1.1,v.2⟩
  exfalso
  rcases u.shortInd A x (fun _ _ _ v => unSubK _ e v.2) with l|l
  · have b := l.takeK (A:=B.bind.atZero) fun _ _ _ v => v.2
    apply b.clash (B.r+2)
    intro w hw p t _ hp a
    exact ⟨_,hw,Ty.call (E:=B) (p:=(p,(0:Nat))) (x:=x.f w p) a.2
      (Nat.lt_of_le_of_lt (x.bound ..) hp) (Nat.le_refl _)⟩
  have b := l.takeK (A:=B.bind.next) fun _ _ _ v => v.2.2
  have c := b.takeB (E:=B) fun _ _ _ v => v.1.2.1
  have v := h c (snd (P ⋄ N) N)
  apply v.clash (B.r+2)
  intro w hw p t _ hp a
  refine ⟨_,hw,Ty.call (E:=B) (p:=(p.1.1.1, Nat.succ p.1.1.2)) (x:=p.2)
    a.1.1.2 (avPair.mp hp).2 ?_⟩
  exact Nat.le_trans (m _ _ a.1.2) a.2

theorem growSucc : Grow Nat.succ :=
  fun s x => s.addOne x (fun _ _ _ v => ⟨v,Nat.le_refl _⟩)

theorem growPow : Grow (fun x => 2^x) := by
  have twice : many Nat.succ = fun x => x*2 := by
    have i (x n) : iter Nat.succ n x = x+n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iter,ih];rfl
    exact funext fun x => (i x x).trans (Nat.mul_two x).symm
  have g : Grow (many Nat.succ) := growSucc.many (by intros;omega)
  rw [twice] at g
  have h : Grow (many (fun x => x*2)) := g.many (fun _ _ h => Nat.mul_le_mul_right 2 h)
  intro P G s x
  have u := h (growSucc s x) (snd P N)
  have a (y i : Nat) (l : 1 ≤ y) : 2^i ≤ iter (fun v => v*2) i y := by
    induction i with
    | zero => exact l
    | succ i ih => rw [Nat.pow_succ];exact Nat.mul_le_mul_right 2 ih
  apply u.forget
  intro w p t hp v
  have lo : Nat.succ (valN x w p.1.1) ≤ p.1.2 := v.1.2
  refine ⟨(p.1.1,p.2),avPair.mpr ⟨(avPair.mp (avPair.mp hp).1).1,(avPair.mp hp).2⟩,v.1.1,?_⟩
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_succ_le lo))
    (Nat.le_trans (a p.1.2 p.1.2 (Nat.le_trans (Nat.succ_pos _) lo)) v.2)

end LaverCPS
