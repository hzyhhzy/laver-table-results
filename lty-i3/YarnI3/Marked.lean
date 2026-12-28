import YarnI3.Rosters

/-! Side conditions with one common family of synchronizers. Forgetting that family is existential and must take place after conjunction. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

structure Marked (P : Domain H) where
  holds : ∀ (W : Scene H) (i : W.Ix), Nat → (Nat → Nat → Nat) → Roster i → (P W).α → Prop
  tail : ∀ {W i n C R x a m}, Block W i n C → (P W).ok i (C 0 0) x → Roster.Ready R n C →
    holds W i n C R x → a+m ≤ n →
      holds W i m (fun k => C (a+k)) R ((P W).stretch i (C 0 0) (C a 0) x)
  image : ∀ {W i j n C R x} (D : W.Route i j), Block W i n C → (P W).ok i (C 0 0) x →
    Roster.Ready R n C → holds W i n C R x → D.go (C n W.h) < W.cap j →
      holds W j n (fun k => D.go ∘ C k) (R.push D)
        ((P W).move D (C 0 0) (D.go (C 0 0)) x)

namespace Marked
variable (A : Marked P)

def plain (B : Constraint P) : Marked P where
  holds := fun W i n C _ x => B.rank ≤ W.h ∧ (B.side W).holds i n C x
  tail := fun b g _ t l => ⟨t.1,(B.side _).tail t.1 b g t.2 l⟩
  image := fun D b g _ t l => ⟨t.1,(B.side _).image D t.1 b g t.2 l⟩

def both (B : Marked P) : Marked P where
  holds := fun W i n C R x => A.holds W i n C R x ∧ B.holds W i n C R x
  tail := fun b g r t l => ⟨A.tail b g r t.1 l,B.tail b g r t.2 l⟩
  image := fun D b g r t l => ⟨A.image D b g r t.1 l,B.image D b g r t.2 l⟩

def pull (f : Domain.Map Q P) : Marked Q where
  holds := fun W i n C R x => A.holds W i n C R ((f W).fn x)
  tail := by
    intro W i n C R x a m b g r t l
    unfold Params.stretch
    rw [(f W).commute g (Block.slot b (show a ≤ n by omega))]
    exact A.tail b ((f W).valid g) r t l
  image := by
    intro W i j n C R x D b g r t l
    rw [(f W).commute g (Block.entry b l)]
    exact A.image D b ((f W).valid g) r t l

def erase : Constraint P := ⟨0,fun W => {
  holds := fun i n C x => ∃ R : Roster i, R.Ready n C ∧ A.holds W i n C R x
  tail := by
    rintro i n C x a m _ b g ⟨R,r,h⟩ l
    exact ⟨R,r.tail b l,A.tail b g r h l⟩
  image := by
    rintro i j n C x D _ b g ⟨R,r,h⟩ l
    exact ⟨R.push D,r.image D,A.image D b g r h l⟩ }⟩

def atBlock (n : Nat) := ∃ (o : Instance P n) (R : Roster o.i), R.Ready n o.C ∧
  A.holds o.W o.i n o.C R o.x

def Large := ∀ n, A.atBlock n

theorem large_iff : A.Large ↔ A.erase.Large := by
  constructor
  · intro h n
    obtain ⟨o,R,r,t⟩ := h n
    exact (Constraint.at_iff _).mpr ⟨o,Nat.zero_le _,R,r,t⟩
  intro h n
  obtain ⟨o,_,R,r,t⟩ := (Constraint.at_iff _).mp (h n)
  exact ⟨o,R,r,t⟩

def Dense (B : Marked (P.prod Q)) :=
  ∀ {S : Domain H} (f : Domain.Map S P) (A : Marked S), A.Large →
    ((A.pull (S.first Q)).both (B.pull (Domain.sideBy f Q))).Large

end Marked

end
end YarnI3
