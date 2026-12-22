import Hub.CodeComposeCut

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLogicRowEquality
section


/-! # Substitutivity and reflexive equality at term-table entries -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Quantified
open Children (D cap answer lift)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)

def term (s : Fin 6 → Fin n) (σ x v : Fin n) := tripleF (s 4) x σ v

theorem termDepth (s : Fin 6 → Fin n) (σ x v : Fin n) :
    depth (term s σ x v) ≤ 850 := of_decide_eq_true rfl

def substTest (a l r b c P Q e : HF.Formula n) :=
  double a l r b c P Q (P.imp (Q.imp (l.imp e))) (e.imp (b.imp c))

/-- 25. The two term rows allow the equality decoder to identify
their values. The transfer law only needs equality of those values. -/
theorem substitute {a l b c P Q e : HF.Formula n}
    (ha : depth a ≤ 800) (hl : depth l ≤ 800) (hr : depth r ≤ 800)
    (hb : depth b ≤ 800) (hc : depth c ≤ 800) (hP : depth P ≤ 850)
    (hQ : depth Q ≤ 850) (he : depth e ≤ 800) :
    Closes a (substTest a l r b c P Q e) := by
  unfold substTest
  refine closeDouble ha hl hr hb hc (hP.trans (by decide)) (hQ.trans (by decide))
    (by simp only [depth]; omega) (by simp only [depth]; omega) ?_
  intro Γ u v f t x y
  have eq := ap (ap (ap f u) v) x
  exact (ap (ap t eq) y).enlarge le_rfl (by decide)

def reflexive (n : Nat) : HF.Formula n := .all (.eq 0 0)

def reflTest (s : Fin 6 → Fin n) (a σ x v : Fin n) :=
  andF (.mem σ (s 2)) (andF (VonNeumannArithmetic.number a)
    (andF (VonNeumannArithmetic.number x) (andF (term s σ x v)
      (andF (eqTest s a σ x v) (andF (reflexive n)
        ((entry (s 3) a σ).imp (answer s a σ)))))))

private theorem matrixDepth {i j k l u v f a : HF.Formula n}
    (hi : depth i ≤ 850) (hj : depth j ≤ 850) (hk : depth k ≤ 850)
    (hl : depth l ≤ 850) (hu : depth u ≤ 850) (hv : depth v ≤ 850)
    (hf : depth f ≤ 850) (ha : depth a ≤ 800) :
    depth (andF i (andF j (andF k (andF l (andF u (andF v (f.imp a))))))) ≤ 950 := by
  simp only [depth_and,depth]
  omega

theorem reflDepth (s : Fin 6 → Fin n) (a σ x v : Fin n) :
    depth (reflTest s a σ x v) ≤ 950 :=
  matrixDepth (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (termDepth s σ x v) (eqTestDepth s a σ x v) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (Children.answerDepth s a σ)

/-- 26. Read the fifth book field, using the same term row twice. -/
theorem reflexivity (s : Fin 6 → Fin n) (a σ x v : Fin n) :
    Children.Solves s a σ (reflTest s a σ x v) 950 600 := by
  have dep := reflDepth s a σ x v
  refine ⟨dep,?_⟩
  intro Γ frame i
  obtain ⟨live,h₁,b₁⟩ := separate (ax i) dep
  obtain ⟨na,h₂,b₂⟩ := separate h₁ b₁
  obtain ⟨nx,h₃,b₃⟩ := separate h₂ b₂
  obtain ⟨tr,h₄,b₄⟩ := separate h₃ b₃
  obtain ⟨shape,h₅,b₅⟩ := separate h₄ b₄
  obtain ⟨refl,decode,_⟩ := separate h₅ b₅
  have eq : D Γ (.eq v v) 146 :=
    (refl.allE v).enlarge (of_decide_eq_true rfl) le_rfl
  have input := selfAtom (a:=a) (σ:=σ) (x:=x) (v:=v) (s:=s) (d:=146)
    (nx.enlarge le_rfl (by decide)) (tr.enlarge le_rfl (by decide))
    (shape.enlarge le_rfl (by decide)) eq
  have diag := readDiagram frame (d:=48) (live.enlarge le_rfl (by decide)) na
  exact (ap decode (ap diag input)).enlarge le_rfl (by decide)

end Row.Quantified
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLogicRowEquality

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLogicRowTests
section


/-! # The seven tagged matrices as a single ordinary verifier test

The eight free witnesses precede the previous ten slots. Slots 0 and 1
are X and Y, and slot 2 is the implication body in tags 21 and 24.
The original formula and assignment remain in slots 11 and 10.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
open private renameId from Hub.CodeSetBlock

namespace Row
open Children (D cap answer lift up bindSlots Solves)
namespace Quantified

def ambient : Fin 6 → Fin 18 := up 8 ∘ placement

def atLine (i : Fin 18) := answer ambient i 10

def atExtension (i : Fin 18) := answer (lift ∘ ambient) (lift i) 0

def allBelow := @allE 18 ambient 10

def someBelow := @someE 18 ambient 10

/-- Indices 0 through 6 stand for the verifier tags 20 through 26. -/
def matrix : Nat → HF.Formula 18
  | 0 => single (atLine 11) (atLine 3) (atLine 1)
    ((atLine 3).imp (allBelow (atExtension 0)))
    (someBelow ((atExtension 0).imp (old (atLine 1))))
  | 1 => double (atLine 11) (atLine 3) (atLine 4) (atLine 5) (atLine 6)
    ((atLine 3).imp (allBelow (atExtension 2)))
    ((atLine 5).imp (allBelow (atExtension 0)))
    ((allBelow (atExtension 1)).imp (atLine 6))
    (allBelow ((atExtension 2).imp ((atExtension 0).imp (atExtension 1))))
  | 2 => single (atLine 11) (atLine 0) (atLine 3)
    ((allBelow (atExtension 1)).imp (atLine 3))
    (allBelow ((old (atLine 0)).imp (atExtension 1)))
  | 3 => single (atLine 11) (atLine 0) (atLine 3)
    ((someBelow (atExtension 1)).imp (atLine 3))
    (someBelow ((old (atLine 0)).imp (atExtension 1)))
  | 4 => double (atLine 11) (atLine 3) (atLine 4) (atLine 5) (atLine 6)
    ((atLine 3).imp (allBelow (atExtension 2)))
    ((atLine 5).imp (someBelow (atExtension 0)))
    (allBelow ((atExtension 2).imp ((atExtension 0).imp (atExtension 1))))
    (allBelow ((atExtension 1).imp (old (atLine 6))))
  | 5 => substTest (atLine 11) (atLine 4) (atLine 5) (atLine 2) (atLine 3)
    (term ambient 10 0 6) (term ambient 10 1 7) (.eq 6 7)
  | 6 => reflTest ambient 11 10 0 6
  | _ => .bot

private theorem atSize (i : Fin 18) : depth (atLine i) ≤ 800 :=
  Children.answerDepth ambient i 10

private theorem bodySize (i : Fin 18) : depth (atExtension i) ≤ 800 :=
  Children.answerDepth (lift ∘ ambient) (lift i) 0

theorem checkedMatrix (k : Nat) (hk : k < 7) :
    Solves ambient 11 10 (matrix k) 950 600 := by
  have indices : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases indices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (specialize ambient 10 (atSize 11) (atSize 3) (atSize 1) (bodySize 0)).atRow
  · exact (distribute ambient 10 (atSize 11) (atSize 3) (atSize 4) (atSize 5) (atSize 6)
      (bodySize 2) (bodySize 0) (bodySize 1)).atRow
  · exact (vacuous ambient 10 (atSize 11) (atSize 0) (atSize 3) (bodySize 1)).atRow
  · exact (introduce ambient 10 (atSize 11) (atSize 0) (atSize 3) (bodySize 1)).atRow
  · exact (eliminate ambient 10 (atSize 11) (atSize 3) (atSize 4) (atSize 5) (atSize 6)
      (bodySize 2) (bodySize 0) (bodySize 1)).atRow
  · exact (substitute (atSize 11) (atSize 4) (atSize 5) (atSize 2) (atSize 3)
      (termDepth ambient 10 0 6) (termDepth ambient 10 1 7)
      (e:=HF.Formula.eq 6 7) (by decide)).atRow
  · exact reflexivity ambient 11 10 0 6

end Quantified

end Row
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLogicRowTests

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRecognizeSplit
section


/-! # The upper four cases of the arithmetic rule tag

Use numerical trichotomy only once. Below the upper endpoint, each
successor law splits membership into membership and equality.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

def compareAt (k u : Fin n) := orF (.mem k u) (orF (.eq k u) (.mem u k))

def comparison (n : Nat) : HF.Formula n :=
  .all ((VonNeumannArithmetic.number 0).imp
    (.all ((VonNeumannArithmetic.number 0).imp (compareAt 1 0))))

theorem compareNumbers {k u : Fin n} (cmp : D Γ (comparison n) d)
    (nk : D Γ (VonNeumannArithmetic.number k) d) (nu : D Γ (VonNeumannArithmetic.number u) d) :
    D Γ (compareAt k u) (d+6) := by
  have a : D Γ ((VonNeumannArithmetic.number k).imp
      (.all ((VonNeumannArithmetic.number 0).imp (compareAt k.succ 0)))) (d+2) :=
    (cmp.allE k).enlarge (of_decide_eq_true rfl) le_rfl
  have b : D Γ ((VonNeumannArithmetic.number u).imp (compareAt k u)) (d+5) :=
    ((ap a nk).allE u).enlarge (of_decide_eq_true rfl) (by omega)
  exact (ap b nu).enlarge le_rfl (by omega)

theorem close (hp : depth p ≤ 2000) (hr : depth r ≤ 2000) (f : D (p :: Γ) r d) :
    D Γ (p.imp r) (d+2) := by
  refine f.impI.enlarge ?_ le_rfl
  simp only [price,depth,cap]
  omega

theorem either (hp : depth p ≤ 32) (hq : depth q ≤ 32) (hr : depth r ≤ 2000)
    (l : D Γ (p.imp r) d) (t : D Γ (q.imp r) e) :
    D Γ ((orF p q).imp r) (max d e+20) := by
  let Δ := r.imp .bot :: orF p q :: Γ
  have f : D (p :: Δ) (p.imp r) d :=
    l.weaken fun _ h => .tail _ (.tail _ (.tail _ h))
  have g : D Δ (q.imp r) e := t.weaken fun _ h => .tail _ (.tail _ h)
  have deny : D Δ (r.imp .bot) 0 := ax List.mem_cons_self
  have pick : D Δ ((p.imp .bot).imp q) 0 := ax (.tail _ List.mem_cons_self)
  have np := (ap (Quantified.push p deny) (ap f (ax List.mem_cons_self))).impI
  have z := g.mp (pick.mp np)
  have orSize : depth (orF p q) ≤ 34 := by
    change depth ((p.imp .bot).imp q) ≤ 34
    simp only [depth]
    omega
  apply (deny.mp z).impI.classical.impI.enlarge
  · simp only [price,depth,cap]
    omega
  · omega

private theorem predecessor {x y : Fin n} (k : Fin n) (suc : D Γ (successor x y) d)
    (hr : depth r ≤ 2000)
    (left : D Γ ((HF.Formula.mem k x).imp r) e) (right : D Γ ((HF.Formula.eq k x).imp r) h) :
    D Γ ((HF.Formula.mem k y).imp r) (max d (max e h)+32) := by
  let P := HF.Formula.mem k y
  let Q := orF (.mem k x) (.eq k x)
  have z : D Γ (andF (P.imp Q) (Q.imp P)) (d+2) :=
    (suc.allE k).enlarge (of_decide_eq_true rfl) le_rfl
  have cut := z.left (of_decide_eq_true rfl)
  have next := either (of_decide_eq_true rfl) (of_decide_eq_true rfl) hr left right
  have b := ap (Quantified.push P cut) (ax List.mem_cons_self)
  exact (close (of_decide_eq_true rfl) hr (ap (Quantified.push P next) b)).enlarge le_rfl (by omega)

/-- Given the four possible equality branches, the initial branch,
and a contradiction above the upper endpoint, derive the conclusion
at the original tag. -/
theorem finiteTag {k a b c u : Fin n} (hr : depth r ≤ 2000)
    (cmp : D Γ (comparison n) d) (nk : D Γ (VonNeumannArithmetic.number k) d)
    (nu : D Γ (VonNeumannArithmetic.number u) d)
    (ab : D Γ (successor a b) d) (bc : D Γ (successor b c) d) (cu : D Γ (successor c u) d)
    (bad : D (.mem u k :: Γ) .bot d)
    (initial : D (.mem k a :: Γ) r d)
    (mp : D (.eq k a :: Γ) r d)
    (gen : D (.eq k b :: Γ) r d)
    (weak : D (.eq k c :: Γ) r d)
    (subst : D (.eq k u :: Γ) r d) : D Γ r (d+168) := by
  have excluded : D (.mem u k :: Γ) r (d+10) := by
    apply (Quantified.push (r.imp .bot) bad).impI.classical.enlarge
    · simp only [price,depth,cap]; omega
    · omega
  have e₁ := predecessor k ab hr (close (of_decide_eq_true rfl) hr initial)
    (close (of_decide_eq_true rfl) hr mp)
  have e₂ := predecessor k bc hr e₁ (close (of_decide_eq_true rfl) hr gen)
  have e₃ := predecessor k cu hr e₂ (close (of_decide_eq_true rfl) hr weak)
  have e₄ := either (of_decide_eq_true rfl) (of_decide_eq_true rfl) hr
    (close (of_decide_eq_true rfl) hr subst) (close (of_decide_eq_true rfl) hr excluded)
  have g := either (of_decide_eq_true rfl) (of_decide_eq_true rfl) hr e₃ e₄
  exact (ap g (compareNumbers cmp nk nu)).enlarge le_rfl (by omega)

end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRecognizeSplit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRecognizeBlock
section


/-! # Opening a block of fields and mapping a block of child witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open private renameId from Hub.CodeSetBlock

def inside (Γ : List (HF.Formula n)) :
    (k : Nat) → HF.Formula (n+k) → List (HF.Formula (n+k))
  | 0, p => p :: Γ
  | k+1, p => p :: (inside Γ k (ex p)).map (rename Fin.succ)

theorem topField (Γ : List (HF.Formula n)) (k : Nat) (p : HF.Formula (n+k)) :
    D (inside Γ k p) p 0 := by
  cases k <;> rw [inside] <;> exact ax List.mem_cons_self

theorem into (Γ : List (HF.Formula n)) (k : Nat) (p : HF.Formula (n+k)) :
    Force.extend (up k) Γ (inside Γ k p) := by
  induction k with
  | zero =>
    intro x i
    change rename id x ∈ (p :: Γ)
    rw [renameId]
    exact .tail _ i
  | succ k ih =>
    intro x i
    have j := ih (ex p) x i
    rw [inside,show rename (up (k+1)) x = rename Fin.succ (rename (up k) x)
      from (Line.rename_comp ..).symm]
    exact .tail _ (List.mem_map_of_mem j)

theorem carry {f : Fin n → Fin m} {Δ : List (HF.Formula m)}
    (ι : Force.extend f Γ Δ) (a : D Γ p d) : D Δ (rename f p) d := by
  apply (a.subst f).weaken
  intro u i
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp i
  exact ι v hv

theorem safe (b : depth p ≤ 2000) : price p + 64 ≤ cap := by
  unfold price cap
  omega

theorem openFields (k : Nat) {t : HF.Formula (n+k)}
    (f : D Γ (bindSlots k t) d) (low : depth t + 3*k ≤ 2000)
    (hq : depth q ≤ 2000)
    (b : D (inside Γ k t) (rename (up k) q) e) :
    D Γ q (max d e+48*k+3) := by
  induction k generalizing e with
  | zero =>
    change D (t :: Γ) (rename id q) e at b
    rw [renameId] at b
    exact (ap (close (by omega) hq b) f).enlarge le_rfl (by omega)
  | succ k ih =>
    have hq' : depth (rename (up k) q) ≤ 2000 := (depth_rename ..).le.trans hq
    have h : depth (ex t) + 3*k ≤ 2000 := by rw [depth_ex]; omega
    rw [inside,show rename (up (k+1)) q = rename Fin.succ (rename (up k) q)
      from (Line.rename_comp ..).symm] at b
    have z := (topField Γ k (ex t)).exE (q:=rename (up k) q) b
      (safe (by omega)) (safe hq')
    exact (ih f h z).enlarge le_rfl (by omega)

structure Anchor (Γ : List (HF.Formula n)) (s : Fin 6 → Fin n)
    (σ u v : Fin n) (d : Nat) : Prop where
  table : D Γ (entry (s 3) u v) d
  key : D Γ ((VonNeumannArithmetic.number u).imp .bot) d
  assigned : D Γ (.mem σ u) d

variable {σ u v : Fin n}

theorem Anchor.map {f : Fin n → Fin m} {Δ : List (HF.Formula m)}
    (a : Anchor Γ s σ u v d) (ι : Force.extend f Γ Δ) :
    Anchor Δ (f ∘ s) (f σ) (f u) (f v) d :=
  ⟨carry ι a.table,carry ι a.key,carry ι a.assigned⟩

theorem Anchor.grow (a : Anchor Γ s σ u v d) (z : d ≤ e) :
    Anchor Γ s σ u v e :=
  ⟨a.table.enlarge le_rfl z,a.key.enlarge le_rfl z,a.assigned.enlarge le_rfl z⟩

structure Converts (s : Fin 6 → Fin n) (σ u v : Fin n)
    (p q : HF.Formula n) (b d : Nat) : Prop where
  input : depth p ≤ b
  output : depth q ≤ b
  run {Γ : List (HF.Formula n)} {e : Nat} :
    Anchor Γ s σ u v e → D Γ p e → D Γ q (e+d)

theorem Converts.bind {p q : HF.Formula (n+1)} {b : Nat}
    (a : Converts (Fin.succ ∘ s) σ.succ u.succ v.succ p q b d) (small : b ≤ 1900) :
    Converts s σ u v (ex p) (ex q) (b+3) (d+60) := by
  have x := a.input
  have y := a.output
  refine ⟨by rw [depth_ex]; omega,by rw [depth_ex]; omega,?_⟩
  intro Γ e parent h
  have inc : Force.extend Fin.succ Γ (p :: Γ.map (rename Fin.succ)) :=
    fun _ i => .tail _ (List.mem_map_of_mem i)
  have body := a.run (parent.map inc) ((ax List.mem_cons_self).enlarge le_rfl (Nat.zero_le _))
  have c : depth (ex q) ≤ 2000 := by rw [depth_ex]; omega
  exact (h.exE (q:=ex q) (body.exFresh (room c)) (safe (by rw [depth_ex]; omega))
    (safe c)).enlarge le_rfl (by omega)

end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRecognizeBlock

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRecognizeChild
section


/-! # Activating one or two children with the parent's decoder entry -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open Definable (pairAt reach head)
open Quantified (separate)
variable {σ u v i b a : Fin n}

def child (s : Fin 6 → Fin n) (v i b : Fin n) :=
  andF (.mem i (s 0)) (andF (VonNeumannArithmetic.number i)
    (andF (VonNeumannArithmetic.number b) (andF (pairAt reach v i) (pairAt head i b))))

private theorem edgeDepth (t : Definable.Formula 2) (x y : Fin n)
    (h : depth (pairAt t 0 1 : HF.Formula 2) ≤ 800) :
    depth (pairAt t x y) ≤ 800 := by
  have eq := depth_rename (two x y) (pairAt t 0 1)
  rw [Children.renamePairAt] at eq
  exact eq.le.trans h

theorem childDepth (s : Fin 6 → Fin n) (v i b : Fin n) : depth (child s v i b) ≤ 900 := by
  have x := edgeDepth reach v i (by decide +kernel)
  have y := edgeDepth head i b (by decide +kernel)
  have ni : depth (VonNeumannArithmetic.number i) ≤ 800 := of_decide_eq_true rfl
  have nb : depth (VonNeumannArithmetic.number b) ≤ 800 := of_decide_eq_true rfl
  simp only [child,depth_and,depth]
  omega

theorem Anchor.activate (f : Anchor Γ s σ u v d) {τ : Fin n}
    (live : D Γ (.mem τ u) d) (c : D Γ (child s v i b) d) :
    D Γ (.mem i (s 0)) (d+264) ∧ D Γ (Children.active s i b τ) (d+264) := by
  have z := (childDepth s v i b).trans (by decide : 900 ≤ 950)
  obtain ⟨link,h₁,z₁⟩ := separate c z
  obtain ⟨ni,h₂,z₂⟩ := separate h₁ z₁
  obtain ⟨nb,h₃,z₃⟩ := separate h₂ z₂
  obtain ⟨path,hdr,_⟩ := separate h₃ z₃
  have details : Children.Details Γ s i b τ u v (d+96) :=
    ⟨f.table.enlarge le_rfl (by omega),f.key.enlarge le_rfl (by omega),
      live.enlarge le_rfl (by omega),path,hdr⟩
  exact ⟨link.enlarge le_rfl (by omega),details.activate (ni.enlarge le_rfl (by omega))
    (nb.enlarge le_rfl (by omega))⟩

def mpFacts (s : Fin 6 → Fin n) (a σ v l r b f : Fin n) :=
  andF (child s v l b) (andF (child s v r f)
    ((answer s f σ).imp ((answer s b σ).imp (answer s a σ))))

def shiftFacts (s : Fin 6 → Fin n) (a σ u v l b τ : Fin n) :=
  andF (child s v l b) (andF (.mem τ u) ((answer s b τ).imp (answer s a σ)))

private theorem threeDepth {x y z : HF.Formula n}
    (a : depth x ≤ 900) (b : depth y ≤ 900) (c : depth z ≤ 900) :
    depth (andF x (andF y z)) ≤ 950 := by
  simp only [depth_and]
  omega

private theorem project {x y z : HF.Formula n}
    (t : D Γ (andF x (andF y z)) d) (b : depth (andF x (andF y z)) ≤ 950) :
    D Γ x (d+48) ∧ D Γ y (d+48) ∧ D Γ z (d+48) := by
  obtain ⟨l,u,v⟩ := separate t b
  obtain ⟨m,r,_⟩ := separate u v
  exact ⟨l.enlarge le_rfl (by omega),m,r⟩

private theorem join {x y z : HF.Formula n}
    (t : D Γ x d) (u : D Γ y d) (v : D Γ z d) (b : depth (andF x (andF y z)) ≤ 950) :
    D Γ (andF x (andF y z)) (d+48) := by
  have w := u.andI v (room (by rw [depth_and] at b; omega))
  exact (t.andI w (room (b.trans (by decide)))).enlarge le_rfl (by omega)

private theorem putFive {x y z p q : HF.Formula n} (t : D Γ x d) (u : D Γ y d)
    (v : D Γ z d) (w : D Γ p d) (k : D Γ q d)
    (b : depth (andF x (andF y (andF z (andF p q)))) ≤ 950) :
    D Γ (andF x (andF y (andF z (andF p q)))) (d+96) := by
  have z₁ : depth (andF z (andF p q)) ≤ 950 := by
    rw [depth_and,depth_and] at b
    omega
  exact join (t.enlarge le_rfl (Nat.le_add_right _ 48)) (u.enlarge le_rfl (Nat.le_add_right _ 48))
    (join v w k z₁) b

private theorem composeDepth {a b c : HF.Formula n}
    (x : depth a ≤ 800) (y : depth b ≤ 800) (z : depth c ≤ 800) :
    depth (a.imp (b.imp c)) ≤ 900 := by
  simp only [depth]
  omega

private theorem fiveDepth {x y z p q : HF.Formula n} (a : depth x ≤ 800) (b : depth y ≤ 800)
    (c : depth z ≤ 800) (d : depth p ≤ 800) (e : depth q ≤ 900) :
    depth (andF x (andF y (andF z (andF p q)))) ≤ 950 := by
  simp only [depth_and]
  omega

theorem mpAt (s : Fin 6 → Fin n) (a σ u v l r b f : Fin n) :
    Converts s σ u v (mpFacts s a σ v l r b f) (Children.appBody s a σ l r b f) 950 408 := by
  have c := composeDepth (Children.answerDepth s f σ) (Children.answerDepth s b σ)
    (Children.answerDepth s a σ)
  have dep : depth (mpFacts s a σ v l r b f) ≤ 950 :=
    threeDepth (childDepth s v l b) (childDepth s v r f) c
  have out : depth (Children.appBody s a σ l r b f) ≤ 950 :=
    fiveDepth (of_decide_eq_true rfl) (of_decide_eq_true rfl) (Children.activeDepth s l b σ)
      (Children.activeDepth s r f σ) c
  refine ⟨dep,out,?_⟩
  intro Γ h k t
  obtain ⟨left,right,law⟩ := project t dep
  have z := k.grow (Nat.le_add_right h 48)
  obtain ⟨hl,v₁⟩ := z.activate z.assigned left
  obtain ⟨hr,v₂⟩ := z.activate z.assigned right
  exact putFive hl hr v₁ v₂ (law.enlarge le_rfl (by omega)) out

theorem shiftAt (s : Fin 6 → Fin n) (a σ u v i b τ : Fin n) :
    Converts s σ u v (shiftFacts s a σ u v i b τ) (Children.shiftBody s a σ i b τ) 950 360 := by
  have c : depth ((answer s b τ).imp (answer s a σ)) ≤ 900 := by
    have x := Children.answerDepth s b τ
    have y := Children.answerDepth s a σ
    rw [depth]
    omega
  have dep : depth (shiftFacts s a σ u v i b τ) ≤ 950 :=
    threeDepth (childDepth s v i b) (of_decide_eq_true rfl) c
  have out : depth (Children.shiftBody s a σ i b τ) ≤ 950 :=
    threeDepth (of_decide_eq_true rfl) ((Children.activeDepth s i b τ).trans (by decide)) c
  refine ⟨dep,out,?_⟩
  intro Γ h k t
  obtain ⟨line,live,law⟩ := project t dep
  obtain ⟨link,valid⟩ := (k.grow (Nat.le_add_right h 48)).activate live line
  exact join link valid (law.enlarge le_rfl (by omega)) out

end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRecognizeChild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRecognizeMap
section


/-! # Rebuilding the two inference alternatives using the same witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open Children (appCase shiftCase active)

def twoChildren (s : Fin 6 → Fin n) (a σ v : Fin n) :=
  bindSlots 4 (mpFacts (up 4 ∘ s) (up 4 a) (up 4 σ) (up 4 v) 3 2 1 0)

def oneChild (s : Fin 6 → Fin n) (a σ u v : Fin n) :=
  bindSlots 3 (shiftFacts (up 3 ∘ s) (up 3 a) (up 3 σ) (up 3 u) (up 3 v) 2 1 0)

theorem appMap (s : Fin 6 → Fin n) (a σ u v : Fin n) :
    Converts s σ u v (twoChildren s a σ v) (appCase s a σ) 962 648 := by
  unfold twoChildren appCase
  simp only [bindSlots]
  refine Converts.bind (b:=959) (d:=588) ?_ (by decide)
  refine Converts.bind (b:=956) (d:=528) ?_ (by decide)
  refine Converts.bind (b:=953) (d:=468) ?_ (by decide)
  refine Converts.bind (b:=950) (d:=408) ?_ (by decide)
  exact mpAt _ _ _ _ _ 3 2 1 0

theorem shiftMap (s : Fin 6 → Fin n) (a σ u v : Fin n) :
    Converts s σ u v (oneChild s a σ u v) (shiftCase s a σ) 959 540 := by
  unfold oneChild shiftCase
  simp only [bindSlots]
  refine Converts.bind (b:=956) (d:=480) ?_ (by decide)
  refine Converts.bind (b:=953) (d:=420) ?_ (by decide)
  refine Converts.bind (b:=950) (d:=360) ?_ (by decide)
  exact shiftAt _ _ _ _ _ 2 1 0

open private Line.rename_ex from Hub.ClassCost

theorem moveApp (ρ : Fin n → Fin m) (s : Fin 6 → Fin n) (a σ : Fin n) :
    rename ρ (appCase s a σ) = appCase (ρ ∘ s) (ρ a) (ρ σ) := by
  simp only [appCase,Line.rename_ex,Children.appBody,Line.rename_and,rename,
    Children.active,Children.answer,Line.rename_comp,Decoder.four_map]
  rfl

theorem moveShift (ρ : Fin n → Fin m) (s : Fin 6 → Fin n) (a σ : Fin n) :
    rename ρ (shiftCase s a σ) = shiftCase (ρ ∘ s) (ρ a) (ρ σ) := by
  simp only [shiftCase,Line.rename_ex,Children.shiftBody,Line.rename_and,rename,
    Children.active,Children.answer,Line.rename_comp,Decoder.four_map]
  rfl

end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRecognizeMap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRecognizeInitial
section


/-! # Building the literal initial-line test below tag 28 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open private Line.rename_number Line.rename_num Line.rename_ex
  from Hub.ClassCost
open private Children.enterTwo from Hub.CodePreparedDeny

def layout (i h k v : Fin n) : Fin 4 → Fin n :=
  Fin.cases v (Fin.cases k (Fin.cases h (fun _ => i)))

def parts : Definable.Formula 4 :=
  .eq (.var 3) (.pair (.var 2) (.pair (.var 1) (.var 0)))

def lowTag : Definable.Formula 4 := .lt (.var 1) (.lit 28)

def shape (i h k v : Fin n) := parts.compile (layout i h k v)

theorem shapeDepth (i h k v : Fin n) : depth (shape i h k v) ≤ 800 := by
  have eq := depth_rename (layout i h k v) (parts.compile id)
  rw [Children.renameFormula] at eq
  exact eq.le.trans (by decide +kernel)

private theorem tagDepth (ρ : Fin 4 → Fin n) : depth (lowTag.compile ρ) ≤ 800 := by
  have eq := depth_rename ρ (lowTag.compile id)
  rw [Children.renameFormula] at eq
  exact eq.le.trans (by decide +kernel)

theorem nextNumeral {a b : Fin n} {k : Nat} (small : k ≤ 30)
    (ha : D Γ (numeralF a k) d) (ab : D Γ (successor a b) d) :
    D Γ (numeralF b (k+1)) (d+36) := by
  have nums : ∀ k : Fin 32, depth (numeralF (0 : Fin 1) k) ≤ 800 := by decide +kernel
  have eq := depth_rename (fun _ : Fin 1 => b) (numeralF 0 (k+1))
  rw [Line.rename_num] at eq
  have hd : depth (numeralF b (k+1)) ≤ 800 := eq.le.trans (nums ⟨k+1,by omega⟩)
  rw [numeralF] at hd ⊢
  refine Deriv.exI a ?_ (room (hd.trans (by decide)))
  rw [Line.rename_and,Line.rename_num]
  have r : depth (numeralF a k) ≤ 800 := by
    rw [depth_ex,depth_and] at hd
    have t := depth_rename (atSlot a) (numeralF 0 k)
    rw [Line.rename_num] at t
    change depth (numeralF a k) = _ at t
    omega
  have h : depth (successor a b) ≤ 800 := of_decide_eq_true rfl
  exact (ha.andI ab (room (by rw [depth_and]; omega))).enlarge le_rfl (by omega)

private theorem below {a : Fin n} (ρ : Fin 4 → Fin n)
    (self : D Γ (.eq (ρ 1) (ρ 1)) d)
    (num : D Γ (numeralF a 28) d) (mem : D Γ (.mem (ρ 1) a) d) :
    D Γ (lowTag.compile ρ) (d+72) := by
  have sz : depth (numeralF a 28) ≤ 800 := by
    have t := depth_rename (fun _ : Fin 1 => a) (numeralF 0 28)
    rw [Line.rename_num] at t
    exact t.le.trans (by decide +kernel)
  have t := tagDepth ρ
  unfold lowTag at t ⊢
  rw [Definable.Formula.compile] at t ⊢
  refine Children.enterTwo (d:=d+48) (ρ 1) a ?_ t
  simp only [Line.rename_and,Definable.Term.compile,Line.rename_num,rename]
  have y := num.andI mem (room (by rw [depth_and,depth]; omega))
  exact (self.andI y (room (by simp only [depth_and,depth]; omega))).enlarge le_rfl (by omega)

private theorem someAt {f : Definable.Formula (m+1)} {x : Fin n}
    (ρ : Fin m → Fin n) (num : D Γ (VonNeumannArithmetic.number x) d)
    (h : D Γ (f.compile (Fin.cases x ρ)) d)
    (b : depth (f.compile (Fin.cases x ρ)) ≤ j) (low : 800 ≤ j) (high : j ≤ 900) :
    D Γ ((Definable.Formula.some f).compile ρ) (d+36) ∧
    depth ((Definable.Formula.some f).compile ρ) ≤ j+6 := by
  have eq : atSlot x ∘ Definable.lift ρ = Fin.cases x ρ :=
    funext (Fin.cases rfl fun _ => rfl)
  have sz := depth_rename (atSlot x) (f.compile (Definable.lift ρ))
  rw [Children.renameFormula,eq] at sz
  have o : depth (VonNeumannArithmetic.number (0 : Fin (n+1))) ≤ 800 := of_decide_eq_true rfl
  have u : depth (VonNeumannArithmetic.number x) ≤ 800 := of_decide_eq_true rfl
  rw [Definable.Formula.compile]
  have bound : depth (ex (andF (VonNeumannArithmetic.number 0) (f.compile (Definable.lift ρ)))) ≤ j+6 := by
    rw [depth_ex,depth_and]
    omega
  refine ⟨Deriv.exI x ?_ (room (bound.trans (by omega))),bound⟩
  rw [Line.rename_and,Line.rename_number,Children.renameFormula,eq]
  exact (num.andI h (room (by rw [depth_and]; omega))).enlarge le_rfl (by omega)

theorem initialAt {i t k v a : Fin n} (header : D Γ (VonNeumannArithmetic.number t) d)
    (tag : D Γ (VonNeumannArithmetic.number k) d) (payload : D Γ (VonNeumannArithmetic.number v) d)
    (fields : D Γ (shape i t k v) d) (self : D Γ (.eq k k) d)
    (num : D Γ (numeralF a 28) d) (mem : D Γ (.mem k a) d) :
    D Γ (Definable.leaf.compile (fun _ => i)) (d+204) := by
  let ρ : Fin 4 → Fin n := layout i t k v
  let f : Definable.Formula 4 := .and parts lowTag
  have b : depth (f.compile ρ) ≤ 810 := by
    have x : depth (parts.compile ρ) ≤ 800 := shapeDepth i t k v
    have y := tagDepth ρ
    rw [show f = .and parts lowTag from rfl,Definable.Formula.compile,depth_and]
    omega
  have x := below ρ self num mem
  have start : D Γ (f.compile ρ) (d+96) := by
    have small := room (b.trans (by decide))
    exact (fields.andI x small).enlarge le_rfl (by omega)
  have add {w : Fin n} (u : D Γ (VonNeumannArithmetic.number w) d)
      (r : Nat) : D Γ (VonNeumannArithmetic.number w) (d+r) := u.enlarge le_rfl (Nat.le_add_right ..)
  let η : Fin 1 → Fin n := fun _ => i
  let θ : Fin 2 → Fin n := Fin.cases t η
  let ζ : Fin 3 → Fin n := Fin.cases k θ
  obtain ⟨h₁,b₁⟩ := someAt (f:=f) (j:=810) (x:=v) ζ (add payload 96) start b
    (by decide) (by decide)
  obtain ⟨h₂,b₂⟩ := someAt (f:=.some f) (j:=816) (x:=k) θ (add tag 132) h₁ b₁ (by decide) (by decide)
  exact (someAt (f:=.some (.some f)) (j:=822) (x:=t) η (add header 168) h₂ b₂ (by decide) (by decide)).1

end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRecognizeInitial
