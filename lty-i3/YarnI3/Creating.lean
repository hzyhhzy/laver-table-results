import YarnI3.Witnesses

/-! The record task consumes a uniform number of edges. A missed comparison can be retained exactly while the synchronization is transported. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

namespace Clause

def permitted (L : W.Local i) (d c : Cell) := d.below c ∧ (d.map L).below c

theorem permitted_image {d c : Cell} {R : Roster i} {n q : Nat} {C : Nat → Col}
    (g : Cell.ok W (C 0 0) d) (k : Cell.ok W (C 0 0) c)
    (b : Block W i n C) (r : R.Ready n C) (e : D.go (C n W.h) < W.cap j)
    (p : q ≤ W.d i) (h : 0 < n)
    (t : permitted ((R.push D).now q) (d.map D) (c.map D)) : permitted (R.now q) d c := by
  have s := r.at_slot b p h
  have f := Block.entry b e
  refine ⟨(Cell.below_iff g k f).mp t.1,?_⟩
  have m := Cell.valid k (Slot.extend s.inc s.room)
  rw [Cell.stay k s.source] at m
  have z := Slot.arrive (D.take e (Nat.le_trans (Scene.below (b.1 1 h).column (Nat.zero_le _))
    (b.below h (Nat.le_refl _))))
  apply (Cell.below_iff (Cell.valid g s) m z).mp
  rw [Cell.compose,D.exchange,← Cell.compose,r.shift f.low p]
  exact t.2

def missed (P : Domain H) : Marked (DataZ P) where
  holds := fun _ _ n _ R x => 0 < n → ¬ permitted (R.now x.1.1) x.1.2.2.1 x.1.2.2.2
  tail := by
    rintro W i n C R ⟨⟨q,p,d,c⟩,z⟩ a m b ⟨⟨l,g,g₁,g₂⟩,k⟩ r t h v
    have s := (Block.slot b (Nat.zero_le _)).source
    change ¬ permitted (R.now q) (Cell.map (Route.refl i) d) (Cell.map (Route.refl i) c)
    rw [Cell.stay g₁ s,Cell.stay g₂ s]
    exact t (by omega)
  image := by
    rintro W i j n C R x D b g r t e v k
    exact t v (permitted_image g.1.2.2.1 g.1.2.2.2 b r e g.1.1 v k)

def produce (F : Clause P) := F.good.either (missed P)

theorem spend (F : Clause P) : F.produce.Spend (F.length+5) F.trigger := by
  rintro W i n C ⟨q,p,d,c⟩ R b ⟨l,g,g₁,g₂⟩ r high wide ⟨t,f⟩
  let s := F.length+5
  have t₀ := Block.slot b (Nat.le_add_right s n)
  by_cases a : permitted (R.now q) d c
  · have z : 0 < s+n := by unfold s; omega
    let e := b.2 0 1 (by decide) z
    let A : Source F i (C 0) (C 1) :=
      ⟨Nat.lt_of_lt_of_le F.tall (by omega),e,R.now q,r.sync b l z,p,g,d,c,g₁,g₂,a.1,a.2⟩
    have align : Aligned A.R s C := fun k h => r.sync b l (by omega)
    have h := A.store (b.truncate (Nat.le_add_right s n)) align (Nat.le_refl _)
      (by omega) (by omega) t f
    refine ⟨_,A.seed.record_ok h.prior.fits,.inl ⟨A.seed,h,rfl,rfl,?_,?_,rfl⟩⟩
    · exact (Cell.stay g₁ t₀.source).symm
    exact (Cell.stay g₂ t₀.source).symm
  obtain ⟨y,u,_⟩ := inhabited_at t₀.room
  refine ⟨y,u,.inr ?_⟩
  intro _
  change ¬ permitted (R.now q) (Cell.map (Route.refl i) d) (Cell.map (Route.refl i) c)
  rw [Cell.stay g₁ t₀.source,Cell.stay g₂ t₀.source]
  exact a

end Clause

end
end YarnI3.Label
