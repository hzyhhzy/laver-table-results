import YarnI3.Arguments

/-! Predicates on the selected arithmetic given by a test together
with finitely many parameters, possibly of nonnumerical sorts. -/
namespace YarnI3.Arithmetic
open YarnI3.Dyadic Scene
open LTF.A.Model (num S lt)
noncomputable section
set_option maxHeartbeats 2400000
variable {H : Periods} {P Q R : Domain H} (A : Arithmetic P)

abbrev N (H : Periods) := Domain.number H

def digit (i : A.X) : Argument P (N H) :=
  (Argument.single (A.rep i)).via A.D.get

def holds (v : Argument P Q) (T : Request (Q.prod (N H))) (i : A.X) :=
  A.u.yes fun a => (T.test a.W).holds a.i a.U (v.value a,A.atN i a)

theorem holds_iff (v : Argument P Q) (T : Request (Q.prod (N H))) (i : A.X) :
    A.holds v T i ↔ A.u.check (v.pair (A.digit i)) T := by
  apply A.u.congr
  intro a
  rw [Argument.pair_value]
  exact Iff.rfl

theorem holds_neg (v : Argument P Q) (T : Request (Q.prod (N H))) (i : A.X) :
    A.holds v T.reject i ↔ ¬ A.holds v T i := by
  rw [A.holds_iff,A.holds_iff,A.u.check_reject]

theorem holds_at (v : Argument P Q) (T : Request (Q.prod (N H))) {i : A.X} {f}
    (h : A.Real i f) :
    A.holds v T i ↔ A.u.yes (fun a => (T.test a.W).holds a.i a.U (v.value a,f a)) :=
  A.u.local_congr (A.u.mono h fun a g => by rw [g])

def Observed (p : A.X → Prop) :=
  ∃ (Q : Domain H) (v : Argument P Q) (T : Request (Q.prod (N H))),
    ∀ i, p i ↔ A.holds v T i

variable {A} {p q : A.X → Prop}

namespace Observed

theorem congr (d : A.Observed p) (e : ∀ i, p i ↔ q i) : A.Observed q := by
  obtain ⟨Q,v,T,h⟩ := d
  exact ⟨Q,v,T,fun i => (e i).symm.trans (h i)⟩

theorem neg (d : A.Observed p) : A.Observed fun i => ¬ p i := by
  obtain ⟨Q,v,T,h⟩ := d
  exact ⟨Q,v,T.reject,fun i => (not_congr (h i)).trans (A.holds_neg v T i).symm⟩

theorem both (d : A.Observed p) (e : A.Observed q) : A.Observed fun i => p i ∧ q i := by
  obtain ⟨Q,v,T,h⟩ := d
  obtain ⟨R,w,B,g⟩ := e
  let f := Domain.sideBy (Q.first R) (N H)
  let k := Domain.sideBy (Q.second R) (N H)
  refine ⟨_,v.pair w,(T.pull f).both (B.pull k),fun i => ?_⟩
  dsimp only
  rw [h,g]
  apply Iff.trans A.u.iff_and.symm
  apply A.u.congr
  intro a
  rw [Argument.pair_value]
  exact Iff.rfl

theorem induction (d : A.Observed p) (base : p (num 0)) (step : ∀ i, p i → p (S i))
    (z : A.X) : p z := by
  obtain ⟨_,v,T,h⟩ := d
  let R := T.pull (Domain.sideBy v.run (N H))
  exact (h z).mpr (A.induction R v.names ((h _).mp base) (fun i a =>
    (h _).mp (step i ((h _).mpr a))) z)

end Observed

/- Prefix universal quantification, needed to strengthen induction. -/
namespace Prefix
variable (T : Request (Q.prod (N H))) (D : Digits P)

def failure : Request ((Q.prod (N H)).prod (P.Vec 1)) :=
  let B : Request ((Q.prod (N H)).prod (P.Vec 1)) := ⟨0,fun W => {
    holds := fun _ _ x => Nat.lt ((D.get W).fn (x.2 0)) x.1.2
    transfer := by
      intro i j E U V x g s h
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq (D.stable (g.2 0) s.slot)) h }⟩
  let f : Domain.Map ((Q.prod (N H)).prod (P.Vec 1)) (Q.prod (N H)) :=
    fun W => ⟨fun x => (x.1.1,(D.get W).fn (x.2 0)),
      fun h => ⟨h.1.1,(D.get W).valid (h.2 0)⟩,
      fun h s => Prod.ext rfl (D.stable (h.2 0) s)⟩
  B.both (T.reject.pull f)

end Prefix

theorem Observed.prefix (d : A.Observed p) :
    A.Observed fun j => ∀ i, lt i j → p i := by
  obtain ⟨Q,v,T,h⟩ := d
  let B := Prefix.failure T A.D
  refine ⟨Q,v,Request.forbid B,fun j => ?_⟩
  rw [A.holds_iff,A.u.check_forbid]
  have event (w : Fin 1 → Name P) :
      A.u.yes (fun a => (B.test a.W).holds a.i a.U
        ((v.pair (A.digit j)).value a,a.values w)) ↔
        lt (A.point (w 0)) j ∧ ¬ p (A.point (w 0)) := by
    rw [h,← A.holds_neg,(A.holds_at v T.reject (A.point_real (w 0))),
      (A.point_real _).lt (A.refl j),← A.u.iff_and]
    apply A.u.congr
    intro a
    rw [Argument.pair_value]
    exact Iff.rfl
  constructor
  · rintro g ⟨w,k⟩
    have b := (event w).mp k
    exact b.2 (g _ b.1)
  intro g i b
  obtain ⟨x,rfl⟩ := A.onto i
  exact Classical.byContradiction fun no => g ⟨fun _ => x,(event _).mpr ⟨b,no⟩⟩

end
end YarnI3.Arithmetic
