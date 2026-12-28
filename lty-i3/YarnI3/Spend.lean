import YarnI3.Coordinated

/-! A sufficient density criterion. The output is produced after deleting a fixed number of initial edges. All earlier marked requirements pass to the remaining interval. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace Marked
variable (B : Marked (P.prod Q))

def Spend (c : Nat) (t : Request P) := ∀ {W : Scene H} {i : W.Ix} {n C x R},
  Block W i (c+n) C → (P W).ok i (C 0 0) x → Roster.Ready R (c+n) C →
  c ≤ W.h → c ≤ W.d i → (t.test W).holds i (C 0) x →
    ∃ y, (Q W).ok i (C c 0) y ∧ B.holds W i n (fun k => C (c+k)) R
      ((P W).stretch i (C 0 0) (C c 0) x,y)

def either (A B : Marked P) : Marked P where
  holds := fun W i n C R x => A.holds W i n C R x ∨ B.holds W i n C R x
  tail := fun b g r h l => h.imp (fun t => A.tail b g r t l) (fun t => B.tail b g r t l)
  image := fun D b g r h l =>
    h.imp (fun t => A.image D b g r t l) (fun t => B.image D b g r t l)

def under (t : Request P) := B.either ((plain t.reject.side).pull (P.first Q))

variable {B} {t : Request P} {c : Nat}

theorem Spend.run (h : B.Spend c t) (f : Domain.Map S P) (A : Marked S)
    (a : (A.erase.add (t.pull f)).Large) :
    ((A.pull (S.first Q)).both (B.pull (Domain.sideBy f Q))).Large := by
  intro n
  obtain ⟨W,i,C,x,l,_,d,b,g,⟨R,r,m⟩,v⟩ := a (c+n)
  have s := Block.slot b (show c ≤ c+n by omega)
  obtain ⟨y,k,j⟩ := h b ((f W).valid g) r (by omega) (by omega) v
  let z := (S W).stretch i (C 0 0) (C c 0) x
  refine ⟨⟨W,i,fun k => C (c+k),(z,y),by omega,by omega,
    Block.interval b (Nat.le_refl _),⟨(S W).valid g s,k⟩⟩,
    R,r.tail b (Nat.le_refl _),A.tail b g r m (Nat.le_refl _),?_⟩
  change B.holds W i n _ R ((f W).fn z,y)
  unfold z Params.stretch
  rw [(f W).commute g s]
  exact j

theorem Spend.dense (h : B.Spend c (Request.truth P)) : Dense B := by
  intro S f A a
  apply h.run f A
  intro n
  obtain ⟨o,R,r,m⟩ := a n
  exact ⟨o.W,o.i,o.C,o.x,o.high,Nat.zero_le _,o.wide,o.block,o.ok,⟨R,r,m⟩,trivial⟩

theorem Spend.conditional (h : B.Spend c t) (p : Q.Populated) : Dense (B.under t) := by
  intro S f A a
  rcases A.erase.select (t.pull f) (A.large_iff.mp a) with yes|no
  · intro n
    obtain ⟨o,R,r,m,k⟩ := h.run f A yes n
    exact ⟨o,R,r,m,.inl k⟩
  intro n
  obtain ⟨W,i,C,x,l,q,d,b,g,⟨R,r,m⟩,v⟩ := no n
  obtain ⟨y,k⟩ := p W i (C 0 0) (inside (b.1 _ (Nat.zero_le _)).column (Nat.zero_le _))
  change max 0 (t.rank+1) ≤ W.h at q
  refine ⟨⟨W,i,C,(x,y),l,d,b,⟨g,k⟩⟩,R,r,m,.inr ⟨show t.rank+1 ≤ W.h by omega,?_⟩⟩
  intro j D V s z
  apply v D V s
  change (t.test W).holds j V ((f W).fn ((S W).move D (C 0 0) (V 0) x))
  rwa [(f W).commute g s.slot]

end Marked

end
end YarnI3
