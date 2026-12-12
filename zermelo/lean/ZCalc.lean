import ZFill
import ZSeed
import PiOne
/-! Numerals, arithmetic operations, and bounded selection. A calculation
    is an external test of one standard valuation, retained at all later
    stages. There is no full-transfer oracle for unbounded quantifiers. -/
set_option autoImplicit false
namespace Zerm
open LaverCPS
open FiniteTypes (Ctx VN V)

abbrev Val := Nat → Nat
def useAt {g : Ctx} (ρ : VN g → Nat) (v : Val) : ZOmega.standardModel.Env g :=
  FiniteTypes.realize (fun x => v (ρ x))

def condition {g : Ctx} (a : ZOmega.Form (.n::g)) (ρ : VN g → Nat)
    (v : Val) (k : Nat) : Prop :=
  ZOmega.standardModel.sat a (ZOmega.standardModel.push (k:=.n) (useAt ρ v) k)

def CorrectChoice {g : Ctx} (a : ZOmega.Form (.n::g)) (ρ : VN g → Nat)
    (v : Val) (i k : Nat) : Prop :=
  k ≤ v i ∧ ((∃ j, j < v i ∧ condition a ρ v j) → k < v i ∧ condition a ρ v k)

theorem choice_exists {g : Ctx} (a : ZOmega.Form (.n::g)) (ρ : VN g → Nat)
    (v : Val) (i : Nat) : ∃ k, CorrectChoice a ρ v i k := by
  by_cases h : ∃ j, j < v i ∧ condition a ρ v j
  · obtain ⟨k,e⟩ := h; exact ⟨k,Nat.le_of_lt e.1,fun _ => e⟩
  exact ⟨0,Nat.zero_le _,fun k => (h k).elim⟩

inductive Calc where
  | zero
  | num (i : Nat)
  | succ (i : Nat)
  | bin (op : ZOmega.Op) (i j : Nat)
  | find {g : Ctx} (a : ZOmega.Form (.n::g)) (ρ : VN g → Nat) (i : Nat)

namespace Calc
noncomputable def run (v : Val) : Calc → Nat
  | .zero => 0
  | .num i => v i
  | .succ i => v i+1
  | .bin op i j => op.run (v i) (v j)
  | .find a ρ i => Classical.choose (choice_exists a ρ v i)

def front : Calc → Nat
  | .zero => 0
  | .num i | .succ i | .bin _ i _ | .find _ _ i => i
def back : Calc → Nat
  | .bin _ _ j => j
  | _ => 0
def width : Calc → Nat
  | .find (g:=g) _ ρ i =>
    max (i+1) (((ZOmega.Enum.vars g .n).map ρ).foldr max 0+1)
  | c => max c.front c.back+1

theorem small {α : Type} {i : α} {l : List α} (f : α → Nat) (h : i ∈ l) :
    f i ≤ (l.map f).foldr max 0 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

theorem choice_eq {p q : Nat → Prop} (e : p = q) {a : ∃ i,p i} {b : ∃ i, q i} :
    Classical.choose a = Classical.choose b := by cases e;rfl

theorem runEq (c : Calc) {v u : Val} (e : ∀ i, i < c.width → v i = u i) :
    run v c = run u c := by
  cases c with
  | zero => rfl
  | num i | succ i => simp only [run, e i (by simp [width,front,back])]
  | bin o i j =>
    simp only [width,front,back] at e
    rw [run,run,e i (by omega),e j (by omega)]
  | @find g a ρ i =>
    have ev : @useAt g ρ v = @useAt g ρ u := by
      have hx : (fun x => v (ρ x)) = (fun x => u (ρ x)) := by
        funext x
        exact e _ (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (small ρ (ZOmega.Enum.occurs x)))
          (Nat.le_max_right ..))
      unfold useAt;rw [hx]
    have f : CorrectChoice a ρ v i = CorrectChoice a ρ u i := by
      unfold CorrectChoice condition
      rw [ev,e i (Nat.le_max_left ..)]
    exact choice_eq f

theorem bound (c : Calc) (v : Val) :
    run v c ≤ 2^(2^(2^(max (v c.front) (v c.back)+1+1))) := by
  let n := max (v c.front) (v c.back)
  have f : v c.front+1 ≤ 2^(2^(2^(n+1+1))) := by
    have u := Nat.lt_two_pow_self (n:=n+1+1)
    have k := Nat.lt_two_pow_self (n:=2^(n+1+1))
    have m := Nat.lt_two_pow_self (n:=2^(2^(n+1+1)))
    have l : v c.front ≤ n := Nat.le_max_left ..
    omega
  cases c with
  | zero => exact Nat.zero_le _
  | num i => exact Nat.le_trans (Nat.le_succ _) f
  | succ i => exact f
  | bin o i j => exact ZOmega.lim_op o (Nat.le_max_left ..) (Nat.le_max_right ..)
  | find a ρ i =>
    exact Nat.le_trans (Classical.choose_spec (choice_exists a ρ v i)).1
      (Nat.le_trans (Nat.le_succ _) f)
end Calc

namespace Room
def sample (S : Room) (w : Frame) (p : El S.P w) : Val :=
  fun i => coord ((S.v i).f w p)
theorem sample_go (S : Room) (w : Frame) (p : El S.P w) (j : w.s.M) :
    S.sample w ((S.P w).go j p) = S.sample w p := by
  funext i
  unfold sample
  rw [Map.act];rfl

noncomputable def results (S : Room) (c : Calc) : Ty (S.P ⋄ N) :=
  pureT (fun w p => (show Nat from p.2) = c.run (S.sample w p.1)) (by
    intro w j p
    change (_ = Calc.run (S.sample w ((S.P w).go j p.1)) c) ↔ _
    rw [sample_go];rfl)

theorem compute (S : Room) (c : Calc) : Sat (S.G.wk N ⊓ₜ S.results c) := by
  let f := numerical (S.v c.front)
  let g := numerical (S.v c.back)
  let k := ((unitMap S.P).pair f).pair g
  let b : FiniteTypes.Cap [.n,.n] := ZOmega.boost (.join (.var (.s .z)) (.var .z))
  have u := FiniteTypes.cap b k S.sat
  apply u.forget
  intro w p t hp v
  let z := c.run (S.sample w p.1)
  have l : z ≤ p.2 := Nat.le_trans (c.bound _) v.2
  exact ⟨(p.1,z),avPair.mpr ⟨(avPair.mp hp).1,
    Nat.lt_of_le_of_lt (FiniteTypes.e_mono w l) (avPair.mp hp).2⟩,v.1,rfl⟩

def Computed (c : Calc) (S : Room) :=
  ∃ k, S.Says (.rel .base k k) ∧ ∀ T, S ≼ᵣ T → T.digit k = c.run T.digit

theorem computeDense (c : Calc) : Dense (Computed c) := by
  intro S
  obtain ⟨R,h,l⟩ := widen S c.width
  let D : Extra R := ⟨_,_,R.compute c,fst R.P N,fun _ _ _ d => d.1,
    liftN (snd R.P N),fun _ _ _ _ => guardPt _ _ _⟩
  refine ⟨D.room,h.trans D.extendsR,R.n,
    ⟨widthPair (Nat.lt_succ_self _) (Nat.lt_succ_self _) _,?_⟩,?_⟩
  · intro w p t v
    change cell ((D.room.v R.n).f w p) = []
    rw [D.new];rfl
  intro T e
  obtain ⟨_,f,hf,m⟩ := e
  let p := f.f T.fr T.value
  have g : R.G.holds T.fr p.1 T.now ∧ (show Nat from p.2) = c.run (R.sample T.fr p.1) :=
    hf _ _ _ T.recorded.1
  have k : T.digit R.n = (show Nat from p.2) := by
    unfold digit label
    rw [m R.n (Nat.lt_succ_self _),D.new];rfl
  rw [k,g.2]
  apply c.runEq
  intro i hi
  have b : i < R.n := Nat.lt_of_lt_of_le hi l
  unfold sample digit label
  rw [m i (Nat.lt_succ_of_lt b),D.old i b];rfl
end Room
end Zerm
