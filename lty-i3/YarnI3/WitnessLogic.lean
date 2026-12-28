import YarnI3.Comprehension

/-! Quantification over an arbitrary projected sort. The binding ranges over all named arguments, even if they were produced after the test itself. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace Coordinated
variable (u : Coordinated P) (v : Argument P Q) (t : Request (Q.prod S))

theorem witness_from {g : Domain.Map P S} (onto : Domain.Map.Onto g)
    (h : ¬ u.test v (Request.forbid t)) :
    ∃ y : Argument P S, u.test (v.pair y) t := by
  let f := Domain.Map.comp g (Domain.Map.component (n := 1) P 0)
  have full := (Domain.Map.onto_one P).trans onto
  let L := t.pull (Domain.Map.along f Q)
  have no : ¬ u.rapid.check v (Request.forbid L) := by
    intro e
    apply h
    have e' : u.test v (Request.forbid L) := e
    apply u.mono e'
    intro a p j D V s z b k
    obtain ⟨w,c,q⟩ := full a.W j (V 0) s.slot.room z b
    apply p D V s w c
    change (t.test a.W).holds j V (_, (f a.W).fn w)
    rw [show (f a.W).fn w = z from q]
    exact k
  have p := Classical.byContradiction (fun e => no ((u.rapid.check_forbid v L).mpr e))
  obtain ⟨y,k⟩ := p
  let z := (Argument.tuple y).via f
  refine ⟨z,?_⟩
  have k' : u.yes (fun a => (L.test a.W).holds a.i a.U
      (v.atRun a,a.values y)) := k
  apply u.mono k'
  intro a e
  rw [Argument.pair_at]
  exact e

theorem forbid {g : Domain.Map P S} (onto : Domain.Map.Onto g) :
    u.test v (Request.forbid t) ↔ ¬ ∃ y : Argument P S, u.test (v.pair y) t := by
  constructor
  · rintro h ⟨y,w⟩
    obtain ⟨r,l,q,k⟩ := u.get (u.and (u.high (t.rank+1)) (u.and h w))
    rw [Argument.pair_at] at k
    exact Test.clash (t.test r.W) (lower (r.o.block.1 0 (Nat.zero_le _)).column l)
      (v.valid r) q (y.valid r) k
  exact fun a => Classical.byContradiction fun b => a (u.witness_from v t onto b)

theorem bind {g : Domain.Map P S} (onto : Domain.Map.Onto g)
    (G : Request S) (B : Signs (Q.prod S)) :
    u.test v (Signs.bind G B).pos ↔
      ∃ y : Argument P S, u.test y G ∧ u.test (v.pair y) B.pos := by
  change u.test v (Request.forbid ((G.pull (Q.second S)).both B.pos)).reject ↔ _
  rw [u.deny,u.forbid _ _ onto,Classical.not_not]
  apply exists_congr
  intro y
  rw [u.both]
  apply and_congr_left
  intro _
  apply u.congr
  intro r
  rw [Argument.pair_at]
  exact Iff.rfl

end Coordinated

end
end YarnI3
