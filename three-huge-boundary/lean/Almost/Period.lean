import Almost.Last
import Almost.Stop
import ThreeHuge.Conclusion

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Tower
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Tree Seed Seed.Obj
variable {V : Seed O} (T : Tower V)

open Point

def algebra : Falling (Point V) :=
  ⟨zero V,T.star,T.zero_star,T.star_zero,T.star_ld,T.falling⟩

/-- Observe the generator through the shortest full window. -/
def seen (a : Point V) := (label (T.highPart a)).c

theorem seen_gen : T.seen .gen = T.bar T.k := (T.actor_ok T.start).crit

theorem seen_image (a : Point V) {i : O} (e : T.seen a = T.bar i) :
    (label (T.image (T.highPart a))).c = V.j i := by
  have h := (T.decode_face (T.high_mem a)).crit
  have l : (T.decode (T.highPart a)).crit = i := T.mono.injective (h.trans e)
  exact (jcrit V _).trans (congrArg (fun i : O => V.j i) l)

theorem seen_next (a : Point V) {i : O} (e : T.seen a = T.bar i)
    (u : i < T.n) : T.seen (T.star .gen a) = V.j i := by
  have hi := T.seen_image a e
  have m := T.image_mem (T.high_mem a)
  exact (clip_act m (hi.trans_lt (j_mono V u))).trans hi

theorem finish (a : Point V) (e : T.seen a = T.bar V.s) :
    T.star .gen a ≠ zero V := by
  intro q
  have eq : T.image (T.highPart a) = V.base := Point.old.inj q
  have f := T.seen_image a e
  rw [eq,before_base] at f
  exact (show V.j V.s < (⊤ : V.Ord) from j_mono V T.endpt.lt).ne f.symm

theorem word : T.algebra.word .gen 4 ≠ zero V := by
  let u := T.algebra.word .gen
  have a : T.seen (u 0) = T.bar T.k := T.seen_gen
  have b : T.seen (u 1) = T.bar T.l :=
    (T.seen_next (u 0) a ((T.kl.trans T.lm).trans T.mn)).trans T.bar_l.symm
  have c : T.seen (u 2) = T.bar T.m :=
    (T.seen_next (u 1) b (T.lm.trans T.mn)).trans T.bar_m.symm
  have d : T.seen (u 3) = T.bar V.s :=
    (T.seen_next (u 2) c T.mn).trans T.bar_s.symm
  exact T.finish (u 3) d

include T in
theorem period32 : ∃ n, (tables n).FirstZero 1 32 :=
  T.algebra.period32 .gen (by intro h; cases h) T.word

include T in
theorem q5 : ∃ n, ThreeHuge.Q5 n := least32 T.period32

#print axioms q5

end ThreeHuge.Almost.Tower
