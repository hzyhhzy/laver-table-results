import YarnI3.PlainSound

/-! The fixed wrapper is standard syntax. The embedded order code can
be nonstandard and is never decoded as a Lean formula. -/
namespace YarnI3.Universal
open F1PA.Reading
open LTF.A.Model
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
open LTF.B.FromTape.Source (equal member impS negS allS)
open LTF.HUGE.Rows (plain TheoremAt)
noncomputable section
variable {M X : Type} [Ops M] [IsPA M]

def restrict (s : M → X) (i : Nat) := s (num i)

theorem restrict_put (s : M → X) (i : Nat) (x : X) :
    restrict (put s (num i) x) = setAt (restrict s) i x := by
  funext j
  simp [restrict,put,setAt,num_inj,eq_comm]

theorem two (i x y : Nat) :
    (num (LTF.B.node i [x,y]) : M) = LTF.H.pack i [num x,num y] := by
  change num (LTF.A.Code.cons i (LTF.A.Code.cons x (LTF.A.Code.cons y 0))) = _
  rw [num_pair,num_pair,num_pair]
  rfl

theorem one (i x : Nat) :
    (num (LTF.B.node i [x]) : M) = LTF.H.pack i [num x] := by
  change num (LTF.A.Code.cons i (LTF.A.Code.cons x 0)) = _
  rw [num_pair,num_pair]
  rfl

variable (V : Interpretation M X)

theorem standard (p : Fm) {s : M → X} (g : V.good s) :
    V.holds (num p.code) s ↔ Holds V.mem (restrict s) p := by
  induction p generalizing s with
  | eq i j =>
    rw [Fm.code,two]
    exact V.eqn g _ _
  | mem i j =>
    rw [Fm.code,two]
    exact V.elt g _ _
  | neg p ih =>
    rw [Fm.code,one]
    exact (V.neg g _).trans (not_congr (ih g))
  | imp p q l r =>
    rw [Fm.code,two]
    exact (V.imp g _ _).trans (imp_congr (l g) (r g))
  | all i p ih =>
    rw [Fm.code,two]
    apply (V.all g _ _).trans
    apply forall_congr'
    intro x
    rw [ih (V.update g _ _),restrict_put]

/-- Test all four bound variables against exactly the assignment on
which the edge certificates will be interpreted. -/
theorem denialFrom {P : Fm} {q : M} {s : M → X} (g : V.good s) (p : V.TrueAtAll (denyFrom P q))
    (h : Holds V.mem (restrict s) P)
    (step : ∀ i j x y, let t := put (put (put (put s (num 4) i)
      (num 5) j) (num 0) x) (num 1) y
      Guard V.mem (restrict t) → V.holds q t) : False := by
  have d := p _ g
  rw [denyFrom,V.imp g,V.neg g,V.all g] at d
  apply d ((standard V P g).mpr h)
  intro i
  have gi := V.update g (num 4) i
  rw [V.all gi]
  intro j
  have gj := V.update gi (num 5) j
  rw [V.all gj]
  intro x
  have gx := V.update gj (num 0) x
  rw [V.all gx]
  intro y
  have gy := V.update gx (num 1) y
  rw [V.imp gy,standard V guard gy]
  exact fun a => step i j x y (guard_true.mp a)

theorem denial {q : M} {s : M → X} (g : V.good s) (p : V.TrueAtAll (denyCode q))
    (h : Head V.mem (restrict s))
    (step : ∀ i j x y, let t := put (put (put (put s (num 4) i)
      (num 5) j) (num 0) x) (num 1) y
      Guard V.mem (restrict t) → V.holds q t) : False :=
  denialFrom V g p (head_true.mpr h) step

end
end YarnI3.Universal
