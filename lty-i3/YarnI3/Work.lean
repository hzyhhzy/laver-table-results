import YarnI3.RowInduction
import YarnI3.ProofBlocks

/-! Exact remaining model construction. Proof induction is derived
from one auxiliary test for CheckRow. Collection is needed only for the
certificate graph itself, before extracting the descending function. -/
namespace YarnI3.Arithmetic
open YarnI3.Dyadic Universal
open F1PA.Sets
open scoped F1PA.Sets.World
open F1PA.Reading (Interpretation put away here)
open LTF.A.Model (IsPA num S pair num_inj)
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 13000
variable {H : Periods} {P : Domain H} (A : Arithmetic P) {Y : Type}

structure Copy (W : World Y) where
  bar : A.X → W.NatIn
  back : W.NatIn → A.X
  left : ∀ i, back (bar i) = i
  right : ∀ i, bar (back i) = i
  pairwise : ∀ i j, bar (pair i j) = pair (bar i) (bar j)

namespace Copy
variable {A} {W : World Y} (C : A.Copy W)

def records (i w : W.NatIn) := A.stream (C.back i) (C.back w)

theorem first {w x : A.X} (h : Packet.Head w x) : Packet.Head (C.bar w) (C.bar x) := by
  obtain ⟨u,v,rfl⟩ := h
  exact ⟨C.bar u,C.bar v,by rw [Packet.Pack,C.pairwise,C.pairwise]; rfl⟩

theorem function (record : Inner.Represented W C.records) {f : A.X → A.X}
    (e : ∀ i x, (∃ w, A.stream i w ∧ Packet.Head w x) ↔ x = f i) :
    ∃ F, Maps W.rel F W.w W.w ∧ ∀ i, At W.rel F (C.bar i).val (C.bar (f i)).val := by
  letI : IsPA W.NatIn := W.pa
  have witness (i : W.NatIn) :
      ∃ w, C.records i w ∧ Packet.Head w (C.bar (f (C.back i))) := by
    obtain ⟨z,p,k⟩ := (e (C.back i) _).mpr rfl
    exact ⟨C.bar z,by unfold records; rwa [C.left],C.first k⟩
  have proj (i x : W.NatIn) : (∃ w, C.records i w ∧ Packet.Head w x) ↔
      x = C.bar (f (C.back i)) := by
    constructor
    · rintro ⟨w,h,u,t⟩
      obtain ⟨v,k,a,b⟩ := witness i
      have q := Real.unique h k
      have eq : w = v := (C.right w).symm.trans ((congrArg C.bar q).trans (C.right v))
      rw [eq] at t
      exact (Packet.b_unique t b).1
    rintro rfl
    exact witness i
  obtain ⟨F,m,g⟩ := Inner.project W record Packet.head_def (fun i => C.bar (f (C.back i))) proj
  exact ⟨F,m,fun i => by have h := g (C.bar i); rwa [C.left] at h⟩

end Copy

structure Work where
  Y : Type
  W : World Y
  V : Interpretation A.X Y
  C : A.Copy W
  mem : V.mem = W.rel
  name : ∀ i, V.name i = (C.bar i).val
  start : ∃ s, V.good s
  zf : V.ZFData .seg
  rows : A.Observed (V.CheckRow .seg)
  record : Inner.Represented W C.records
  ac : ChoiceIn W.rel
  large : I3 W.rel

theorem Work.impossible {A : Arithmetic P} (M : A.Work) (ok : A.u.Verified) : False := by
  obtain ⟨q,f,h,e,t⟩ := A.stream_read ok
  obtain ⟨F,m,g⟩ := M.C.function M.record e
  obtain ⟨s,gs⟩ := M.start
  have ind := tape M.V M.rows
  let a := put (put s (num 2) M.W.w) (num 3) F
  have ga : M.V.good a := M.V.update (M.V.update gs _ _) _ _
  have head : Head M.V.mem (restrict a) := by
    rw [M.mem]
    simp only [a,restrict_put]
    exact ⟨M.ac,M.large,M.W.W,m⟩
  apply denial M.V ga (theorem_sound M.V M.zf ind h) head
  intro i j x y u guardH
  have gi := M.V.update ga (num 4) i
  have gj := M.V.update gi (num 5) j
  have gx := M.V.update gj (num 0) x
  have gy := M.V.update gx (num 1) y
  rw [M.mem] at guardH
  simp only [u,a,restrict_put] at guardH
  have hg : M.W.rel i M.W.w ∧ Succ M.W.rel i j ∧
      At M.W.rel F i x ∧ At M.W.rel F j y := guardH
  let k := M.C.back ⟨i,hg.1⟩
  have ei : (M.C.bar k).val = i := congrArg Subtype.val (M.C.right ⟨i,hg.1⟩)
  have ns : Succ M.W.rel i (M.C.bar (S k)).val := by
    rw [← ei,← M.name,← M.name,← M.mem]
    exact M.V.succ k
  have ej := hg.2.1.unique M.W.U ns
  have ex := m.1.unique hg.2.2.1 (ei ▸ g k)
  have ey := m.1.unique hg.2.2.2 (ej.symm ▸ g (S k))
  apply confirm_sound M.V M.zf ind (t k) gy
  · rw [away _ _ (show (num 0 : A.X) ≠ num 1 by simp [num_inj]),here]
    exact ex.trans (M.name _).symm
  rw [here]
  exact ey.trans (M.name _).symm

/-- If strictness fails, the arithmetic part can be constructed for
any chosen parameter domain with a numerical projection. -/
theorem counter (D : Digits P) (p : P.Populated)
    (wf : WellFounded (yarn H).lt) (S : Sound) (bad : ¬ PTO S < LTY H wf) :
    ∃ A : Arithmetic P, A.D = D ∧ Good A.stream ∧ ¬ Nonempty A.Work := by
  obtain ⟨u,ok⟩ := Rapid.obtain p wf (rich_of_not_lt wf S bad)
  let A : Arithmetic P := ⟨D,u⟩
  exact ⟨A,rfl,A.stream_good ok,fun ⟨M⟩ => M.impossible ok⟩

theorem target (D : Digits P) (p : P.Populated)
    (wf : WellFounded (yarn H).lt)
    (build : ∀ u : Rapid P, Nonempty (Arithmetic.Work ⟨D,u⟩)) : Target := by
  apply target_of_not_rich wf
  intro s
  obtain ⟨u,ok⟩ := Rapid.obtain p wf s
  obtain ⟨M⟩ := build u
  exact M.impossible ok

end
end YarnI3.Arithmetic
