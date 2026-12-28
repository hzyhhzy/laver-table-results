import YarnI3.Decisions

/-! Finite conjunctions of side conditions, plus an explicit supply of
initial realizations from the ordinal argument. -/
namespace YarnI3
open YarnI3.Dyadic Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 1700000
variable {H : Periods} {W : Scene H} {P Q R : Domain H}

namespace Domain
abbrev Vec (P : Domain H) (n : Nat) := P.family (Fin n)
def Populated (P : Domain H) := ∀ (W : Scene H) (i : W.Ix) u, u < W.cap i → ∃ x, (P W).ok i u x

theorem numbers (H : Periods) : (number H).Populated :=
  fun _ _ _ _ => ⟨(0 : Nat),Nat.zero_le _⟩

theorem Populated.family {I : Type} (h : P.Populated) : (P.family I).Populated := by
  intro W i u l
  obtain ⟨x,g⟩ := h W i u l
  exact ⟨fun _ => x,fun _ => g⟩

def sideBy (f : Domain.Map R P) (Q : Domain H) : Domain.Map (R.prod Q) (P.prod Q) :=
  fun W => ⟨fun x => ((f W).fn x.1,x.2),fun g => ⟨(f W).valid g.1,g.2⟩,fun g s =>
    Prod.ext ((f W).commute g.1 s) rfl⟩
def reindex (P : Domain H) {I J : Type} (u : I → J) :
    Domain.Map (P.family J) (P.family I) := fun W => (P W).reindex u

end Domain

/-- A common setting for checking finitely many requirements. -/
structure Instance (P : Domain H) (n : Nat) where
  W : Scene H
  i : W.Ix
  C : Nat → Nat → Nat
  x : (P W).α
  high : n ≤ W.h
  wide : n ≤ W.d i
  block : Block W i n C
  ok : (P W).ok i (C 0 0) x

namespace Instance
variable {n : Nat} (o : Instance P n)
def Has (A : Constraint P) := A.rank ≤ o.W.h ∧ (A.side o.W).holds o.i n o.C o.x
def Sees (T : Request P) := o.Has T.side

theorem observed (t : Request P) (h : o.Sees t) :
    t.rank ≤ o.W.h ∧ (t.test o.W).holds o.i (o.C 0) o.x := h

theorem conflict (t : Request P) (h : o.Sees t) (g : o.Sees t.reject) : False :=
  (t.test o.W).conflict (lower (o.block.1 0 (Nat.zero_le _)).column g.1) o.ok h.2 g.2

def project (f : Domain.Map P Q) : Instance Q n :=
  ⟨o.W,o.i,o.C,(f o.W).fn o.x,o.high,o.wide,o.block,(f o.W).valid o.ok⟩

theorem both (A B : Constraint P) : o.Has (A.both B) ↔ o.Has A ∧ o.Has B := by
  change max A.rank B.rank ≤ o.W.h ∧ (_ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
  exact ⟨fun ⟨l,h,k⟩ => ⟨⟨by omega,h⟩,by omega,k⟩,
    fun ⟨⟨l,h⟩,m,k⟩ => ⟨by omega,h,k⟩⟩

end Instance

namespace Constraint
variable (A : Constraint P) {n : Nat}

theorem at_iff : A.At n ↔ ∃ o : Instance P n, o.Has A := by
  constructor
  · rintro ⟨W,i,C,x,l,r,u,b,g,t⟩
    exact ⟨⟨W,i,C,x,l,u,b,g⟩,r,t⟩
  rintro ⟨o,r,t⟩
  exact ⟨o.W,o.i,o.C,o.x,o.high,r,o.wide,o.block,o.ok,t⟩

def truth (P : Domain H) := (Request.truth P).side

def all : List (Constraint P) → Constraint P
  | [] => truth P
  | a::l => a.both (all l)

theorem all_spec (o : Instance P n) (L : List (Constraint P)) :
    o.Has (all L) ↔ ∀ a ∈ L, o.Has a := by
  induction L with
  | nil => exact ⟨fun _ a h => (List.not_mem_nil h).elim,fun _ => ⟨Nat.zero_le _,trivial⟩⟩
  | cons a l ih =>
    rw [all,o.both,ih]
    simp only [List.mem_cons,forall_eq_or_imp]

theorem at_all {L : List (Constraint P)} :
    (all L).At n ↔ ∃ o : Instance P n, ∀ a ∈ L, o.Has a := by
  rw [at_iff]
  exact exists_congr fun o => all_spec o L

theorem large_truth (p : P.Populated) (wf : WellFounded (yarn H).lt)
    (s : Universal.Supply H) : (truth P).Large := by
  intro n
  let h := n+2
  have high : 2 ≤ h := by unfold h; omega
  have clock : time h 0 ≤ time h n := by
    rw [time,time]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))) _
  obtain ⟨U⟩ := s h n n high
  have a := total_of_wf H wf
  let W : Scene H := ⟨h,time h n,_,U.batch,a,high,clock⟩
  have l := U.A.long a high rfl (Nat.le_refl _)
  let i : W.Ix := ⟨0,Nat.lt_trans (Nat.zero_lt_succ _) l⟩
  let C := powerColumn H h n
  have b : Block W i n C := by
    apply powers a U.A.run.first
    change c H (U.A.u.stage 0 + width h n) ≤ U.A.u.cap 0
    rw [U.A.run.init,U.A.run.first]
    exact Nat.le_refl _
  obtain ⟨x,g⟩ := p W i (C 0 0) (inside (b.1 0 (Nat.zero_le _)).column (Nat.zero_le _))
  have e : W.d i = n := by
    change digit h (U.A.u.stage 0) = n
    rw [U.A.run.first,digit_at]
  exact ⟨W,i,C,x,Nat.le_add_right n 2,Nat.zero_le _,Nat.le_of_eq e.symm,b,g,trivial⟩

end Constraint
end
end YarnI3
