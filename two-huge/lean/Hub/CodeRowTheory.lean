import Hub.CodeSetChild
import Hub.CodeOwnerNames
import Hub.CodeSetBlock
import Hub.CodeSetNumeral

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTheory
section


/-! # Reading the ordinary theory leaf from a decoder book

The book is projected in the original five slots. Only the final
two-slot field needs to be specialized, at the three row parameters.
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
open private Line.encoded from Hub.ClassCost
open private Line.book_depth Line.theory_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth

namespace Children

def theoryTag (i : Fin n) : HF.Formula n :=
  rename (fun _ => i) (Line.theoryNode.compile (fun _ => (0 : Fin 1)))

private structure Part (Γ : List (HF.Formula n)) (ρ : Fin m → Fin n)
    (p : HF.Formula m) (d : Nat) : Prop where
  proof : D Γ (rename ρ p) d
  small : depth p ≤ 950

private theorem Part.tail {ρ : Fin m → Fin n} {p q : HF.Formula m}
    (h : Part Γ ρ (andF p q) d) : Part Γ ρ q (d+24) := by
  obtain ⟨a,b⟩ := h
  rw [Line.rename_and] at a
  rw [depth_and] at b
  refine ⟨a.right ?_,by omega⟩
  simp only [price,depth_and,depth_rename,cap]
  omega

private theorem Part.atSlot {ρ : Fin m → Fin n} {p : HF.Formula (m+1)}
    (h : Part Γ ρ (.all p) d) (i : Fin n) :
    Part Γ (Fin.cases i ρ) p (d+2) := by
  obtain ⟨a,b⟩ := h
  refine ⟨a.specialise i ?_,?_⟩
  · unfold price cap
    omega
  · rw [depth] at b
    omega

theorem Frame.theoryField (f : Frame Γ s) :
    D Γ (rename (two (s 2) (s 3)) Line.theoryF) 144 := by
  have t : Part Γ (Atomic.five (s 1) (s 2) (s 3) (s 4) (s 5)) Line.bookF 0 :=
    ⟨f.valid,Line.book_depth⟩
  unfold Line.bookF at t
  have last := t.tail.tail.tail.tail.tail.tail.proof
  rw [Line.rename_comp,SetArithmetic.two_map] at last
  exact last

theorem Frame.theoryAt (f : Frame Γ s) (i a σ : Fin n) :
    D Γ ((active s i a σ).imp ((theoryTag i).imp (answer s a σ))) 150 := by
  have h : Part Γ (two (s 2) (s 3)) Line.theoryF 144 :=
    ⟨f.theoryField,Line.theory_depth.trans (by decide)⟩
  unfold Line.theoryF at h
  have t := (((h.atSlot i).atSlot a).atSlot σ).proof
  rw [rename,rename,Line.encoded,Line.rename_comp,Line.rename_comp,Line.rename_comp,
    Decoder.four_map,Decoder.four_map] at t
  exact t

end Children

namespace Row
open Children (D slots)

def tag : HF.Formula 8 := Children.theoryTag 2

def other (Ξ : List (HF.Formula 5)) : List (HF.Formula 8) :=
  tag.imp .bot :: context Ξ

theorem activeEq : active = Children.active slots 2 1 0 := by
  rw [active,Line.rename_comp,Decoder.four_map]
  rfl

theorem responseEq : response = Children.answer slots 1 0 := by
  rw [response,Line.Ground.response,Line.rename_comp,Decoder.four_map]
  rfl

/-- The active-line hypothesis discharges the first premise of the
specialized law. The remaining antecedent is exactly the tag test. -/
theorem theory (Ξ : List (HF.Formula 5)) :
    Deriv (context Ξ) (tag.imp response) K 151 := by
  have h : D (context Ξ) active 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  rw [activeEq] at h
  rw [responseEq]
  exact (((Children.rowFrame Ξ).theoryAt 2 1 0).mp h).enlarge (max_le le_rfl le_rfl) (by decide)

theorem tagDepth : depth tag ≤ 800 := by
  rw [tag,Children.theoryTag,depth_rename]
  decide +kernel

theorem responseDepth : depth response ≤ 800 := by
  rw [responseEq,Children.answer,depth_rename]
  exact Line.satDepth

private theorem casesAt {p q : HF.Formula n}
    (hp : depth p ≤ 800) (hq : depth q ≤ 800)
    (yes : Deriv Γ (p.imp q) K 151)
    (no : Deriv (p.imp .bot :: Γ) q K d) :
    Deriv Γ q K (max 151 d + 16) := by
  let Δ := q.imp .bot :: Γ
  have f : Deriv (p :: Δ) (p.imp q) K 151 :=
    yes.weaken fun _ h => .tail _ (.tail _ h)
  have g : Deriv (p :: Δ) (q.imp .bot) 0 0 := .hyp (.tail _ List.mem_cons_self)
  have np := (g.mp (f.mp (.hyp List.mem_cons_self))).impI
  have t := (no.impI.weaken (Θ:=Δ) (fun _ h => .tail _ h)).mp np
  have r : Deriv Δ (q.imp .bot) 0 0 := .hyp List.mem_cons_self
  apply (r.mp t).impI.classical.enlarge
  · simp only [price,depth,K]
    omega
  · omega

theorem withoutTheory {Ξ : List (HF.Formula 5)} (h : Deriv (other Ξ) response K d) :
    Deriv (context Ξ) response K (max 151 d + 16) :=
  casesAt tagDepth responseDepth (theory Ξ) h

theorem ofOther {Ξ : List (HF.Formula 5)} (h : Deriv (other Ξ) response K (H-16)) :
    Deriv (context Ξ) response K H :=
  (withoutTheory h).enlarge le_rfl (by decide)

end Row
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTheory

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowSyntax
section


/-! # Renaming the numerical tests of an active verifier line -/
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
open private Line.rename_ex Line.rename_eq Line.rename_number Line.rename_num Line.rename_pair
  Line.rename_or Line.rename_prod from Hub.ClassCost

namespace Children
open Definable (pairAt reach head)

private theorem mapSucc (f : Fin n → Fin m) (x y : Fin n) :
    rename f (VonNeumannArithmetic.successor x y) =
      VonNeumannArithmetic.successor (f x) (f y) := rfl

variable {l : Nat}

theorem renameTerm (f : Fin n → Fin m) (t : Definable.Term l) (ρ : Fin l → Fin n)
    (z : Fin n) : rename f (t.compile ρ z) = t.compile (f ∘ ρ) (f z) := by
  induction t generalizing n m with
  | var i => rfl
  | lit k => exact Line.rename_num f z k
  | succ t ih =>
    rw [Definable.Term.compile,Line.rename_ex,Line.rename_and,ih,mapSucc]
    rfl
  | mul a b ih jh =>
    rw [Definable.Term.compile,Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_and,
      ih,jh,Line.rename_prod]
    rfl
  | pair a b ih jh =>
    rw [Definable.Term.compile,Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_and,
      ih,jh,Line.rename_pair]
    rfl

private theorem liftMap (f : Fin n → Fin m) (ρ : Fin l → Fin n) :
    Fin.cases 0 (Fin.succ ∘ f) ∘ Definable.lift ρ = Definable.lift (f ∘ ρ) :=
  funext (Fin.cases rfl fun _ => rfl)

theorem renameFormula (f : Fin n → Fin m) (p : Definable.Formula l) (ρ : Fin l → Fin n) :
    rename f (p.compile ρ) = p.compile (f ∘ ρ) := by
  induction p generalizing n m with
  | eq a b =>
    rw [Definable.Formula.compile,Line.rename_ex,Line.rename_and,renameTerm,renameTerm]
    rfl
  | lt a b =>
    rw [Definable.Formula.compile,Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_and,
      renameTerm,renameTerm]
    rfl
  | and a b ih jh =>
    rw [Definable.Formula.compile,Line.rename_and,ih,jh]
    rfl
  | or a b ih jh =>
    rw [Definable.Formula.compile,Line.rename_or,ih,jh]
    rfl
  | imp a b ih jh =>
    rw [Definable.Formula.compile,rename,ih,jh]
    rfl
  | some p ih =>
    rw [Definable.Formula.compile,Line.rename_ex,Line.rename_and,Line.rename_number,ih,liftMap]
    rfl
  | all p ih =>
    rw [Definable.Formula.compile,rename,rename,Line.rename_number,ih,liftMap]
    rfl

theorem renamePairAt (f : Fin n → Fin m) (p : Definable.Formula 2) (x y : Fin n) :
    rename f (pairAt p x y) = pairAt p (f x) (f y) := by
  rw [pairAt,renameFormula,SetArithmetic.two_map]
  rfl

def witness (D u v i a σ : Fin n) : HF.Formula n :=
  andF (entry D u v) (andF (.imp (VonNeumannArithmetic.number u) .bot)
    (andF (.mem σ u) (andF (pairAt reach v i) (pairAt head i a))))

private theorem renameEntry (f : Fin n → Fin m) (r u v : Fin n) :
    rename f (entry r u v) = entry (f r) (f u) (f v) := rfl

theorem renameWitness (f : Fin n → Fin m) (r u v i a σ : Fin n) :
    rename f (witness r u v i a σ) = witness (f r) (f u) (f v) (f i) (f a) (f σ) := by
  simp only [witness,Line.rename_and,renameEntry,renamePairAt,rename,Line.rename_number]

def body (s : Fin 6 → Fin n) (i a σ : Fin n) :=
  witness (lift (s 3)) 1 0 (lift i) (lift a) (lift σ)

theorem openActive (s : Fin 6 → Fin n) (i a σ : Fin n) :
    active s i a σ = andF (VonNeumannArithmetic.number i)
      (andF (VonNeumannArithmetic.number a) (ex (ex (body s i a σ)))) := by
  change rename (Decoder.four (s 3) i a σ) (andF (VonNeumannArithmetic.number 1)
    (andF (VonNeumannArithmetic.number 2) (ex (ex (witness 2 1 0 3 4 5))))) = _
  rw [Line.rename_and,Line.rename_number,Line.rename_and,Line.rename_number,Line.rename_ex,
    Line.rename_ex,renameWitness]
  rfl

theorem activeDepth (s : Fin 6 → Fin n) (i a σ : Fin n) :
    depth (active s i a σ) ≤ 800 := by
  rw [active,depth_rename]
  exact Line.replayDepth

end Children
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowSyntax

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmetic
section


/-! # Compiling evaluations to ordinary decoder deductions

The inputs are deductions of the primitive graph rows in a common
scope. Name the output of every subexpression in that scope. Variables
need a literal equality and constants need the numeral predicate.
For a binary operation introduce its two input variables using their
names. Both child derivations are reusable without shifting their
heights, because instantiating the two compiled binders restores the
original slot map. This costs two conjunctions and two existential
introductions above the larger height. A successor uses one of each.
A comparison either uses one common output or two outputs with a
membership fact. A numerical existential requires a number guard.

Propagate the rank bound down from the final compiled formula. This
works for an arbitrary budget and does not assume any set axioms.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Source.Forcing.Arithmetic.Test.Definable (Term Formula lift up)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_pair Line.rename_comp
  Line.rename_number from Hub.ClassCost

variable {n m k d e : Nat} {Γ : List (HF.Formula n)}
    {ρ : Fin m → Fin n} {x y z : Fin n} {s t : Term m}
    {p q : HF.Formula n}

/-- A single price check at the outside pays for every introduction. -/
def Build (Γ : List (HF.Formula n)) (p : HF.Formula n) (k d : Nat) : Prop :=
  price p ≤ k → Deriv Γ p k d

theorem done (h : Deriv Γ p k d) : Build Γ p k d := fun _ => h

theorem Build.and (a : Build Γ p k d) (b : Build Γ q k e) :
    Build Γ (andF p q) k (max d e+24) := by
  intro h
  have u := h
  rw [price,depth_and] at u
  exact (a (by unfold price; omega)).andI (b (by unfold price; omega)) h

theorem Build.one {P : HF.Formula (n+1)} (x : Fin n)
    (a : Build Γ (rename (atSlot x) P) k d) : Build Γ (ex P) k (d+12) := by
  intro h
  apply Deriv.exI x _ h
  apply a
  rw [price,depth_rename]
  rw [price,depth_ex] at h
  omega

theorem Build.two {P : HF.Formula (n+2)} (x y : Fin n)
    (a : Build Γ (rename (Fin.cases y (Fin.cases x id)) P) k d) :
    Build Γ (ex (ex P)) k (d+24) := by
  apply Build.one x
  rw [Line.rename_ex]
  apply Build.one y
  rw [Line.rename_comp]
  have eq : atSlot y ∘ Fin.cases 0 (Fin.succ ∘ atSlot x) =
      Fin.cases y (Fin.cases x id) := funext (Fin.cases rfl fun _ => rfl)
  rw [eq]
  exact a

def cost : Term m → Nat
  | .var _ | .lit _ => 0
  | .succ x => cost x + 36
  | .mul x y | .pair x y => max (cost x) (cost y) + 72

/-- An evaluation with all its intermediate values named in the current scope. -/
inductive Trace (Γ : List (HF.Formula n)) (ρ : Fin m → Fin n) (k d : Nat) :
    Term m → Fin n → Prop where
  | var {z : Fin n} (i : Fin m) (h : Deriv Γ (.eq z (ρ i)) k d) : Trace Γ ρ k d (.var i) z
  | lit {z : Fin n} (j : Nat) (h : Deriv Γ (numeralF z j) k d) : Trace Γ ρ k d (.lit j) z
  | succ {x : Fin n} {s : Term m} {z : Fin n} (a : Trace Γ ρ k d s x) (h : Deriv Γ (successor x z) k d) :
      Trace Γ ρ k d (.succ s) z
  | mul {x : Fin n} {s : Term m} {y : Fin n} {t : Term m} {z : Fin n}
      (a : Trace Γ ρ k d s x) (b : Trace Γ ρ k d t y) (h : Deriv Γ (prodF x y z) k d) :
      Trace Γ ρ k d (.mul s t) z
  | pair {x : Fin n} {s : Term m} {y : Fin n} {t : Term m} {z : Fin n}
      (a : Trace Γ ρ k d s x) (b : Trace Γ ρ k d t y) (h : Deriv Γ (pairF x y z) k d) :
      Trace Γ ρ k d (.pair s t) z

private theorem rows (a : Build Γ p k (d+e)) {r : HF.Formula n} {j : Nat}
    (b : Build Γ q k (d+j)) (c : Deriv Γ r k d) :
    Build Γ (andF p (andF q r)) k (d+max e j+48) :=
  fun sm => (a.and (b.and (done c)) sm).enlarge le_rfl (by omega)

theorem Trace.graph (a : Trace Γ ρ k d t z) :
    Build Γ (t.compile ρ z) k (d+cost t) := by
  induction a with
  | var i a => exact done a
  | lit i a => exact done a
  | @succ x s z _ h ih =>
    rw [Term.compile,cost,← Nat.add_assoc]
    apply Build.one (P:=_) x
    rw [Line.rename_and,Children.renameTerm]
    exact fun sm => (ih.and (done h) sm).enlarge le_rfl (by omega)
  | @mul x s y t z _ _ h ih jh =>
    rw [Term.compile,cost,← Nat.add_assoc]
    apply Build.two x y
    rw [Line.rename_and,Line.rename_and,Children.renameTerm,Children.renameTerm,Line.rename_prod]
    exact rows ih jh h
  | @pair x s y t z _ _ h ih jh =>
    rw [Term.compile,cost,← Nat.add_assoc]
    apply Build.two x y
    rw [Line.rename_and,Line.rename_and,Children.renameTerm,Children.renameTerm,Line.rename_pair]
    exact rows ih jh h

theorem Trace.equal (a : Trace Γ ρ k d s z) (b : Trace Γ ρ k d t z) :
    Build Γ ((Formula.eq s t).compile ρ) k (d+max (cost s) (cost t)+36) := by
  rw [Formula.compile]
  apply Build.one z
  rw [Line.rename_and,Children.renameTerm,Children.renameTerm]
  exact fun sm => (a.graph.and b.graph sm).enlarge le_rfl (by omega)

theorem Trace.less (a : Trace Γ ρ k d s x) (b : Trace Γ ρ k d t y)
    (h : Deriv Γ (.mem x y) k d) :
    Build Γ ((Formula.lt s t).compile ρ) k (d+max (cost s) (cost t)+72) := by
  rw [Formula.compile]
  apply Build.two x y
  rw [Line.rename_and,Line.rename_and,Children.renameTerm,Children.renameTerm]
  exact rows a.graph b.graph h

theorem choose {f : Formula (m+1)} (ρ : Fin m → Fin n) (h : Deriv Γ (number x) k d)
    (a : Build Γ (f.compile (Fin.cases x ρ)) k e) :
    Build Γ ((Formula.some f).compile ρ) k (max d e+36) := by
  rw [Formula.compile]
  apply Build.one x
  have eq : atSlot x ∘ lift ρ = Fin.cases x ρ := funext (Fin.cases rfl fun _ => rfl)
  rw [Line.rename_and,Line.rename_number,Children.renameFormula,eq]
  exact (done h).and a

end Q5Bounds.Frontend.SetProof.DecoderArithmetic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmetic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetForceDown
section


/-! # Persistence of forced formulas under a stronger condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)

variable {n m r s d e k : Nat} {Γ : List (HF.Formula n)}
    {Δ : List (HF.Formula m)} {a b : HF.Formula r}
    {p q : Fin n} {σ : Fin r → Fin n}
variable {w : Site n}

theorem join {u : Fin n} (laws : Laws Γ w)
    (hp : Pf Γ (valid w p) T) (hq : Pf Γ (valid w q) T) (hu : Pf Γ (valid w u) T)
    (uq : Pf Γ (edge w u q) T) (qp : Pf Γ (edge w q p) T) :
    Pf Γ (edge w u p) (T+5) :=
  pad (ap (ap (ap (ap (ap (laws.here.trans p q u) hp) hq) hu) uq) qp) (by omega)

/-- A universal adds a binder to the descent proof. An implication
needs only transitivity of the order, even if its arguments are deep. -/
theorem down (laws : Laws Γ w) (bound : depth a ≤ B + 3)
    (hp : Pf Γ (valid w p) T) (hq : Pf Γ (valid w q) T)
    (qp : Pf Γ (edge w q p) (T+5)) (h : Pf Γ (tr w p σ a) d) :
    Pf Γ (tr w q σ a) (max d T + 9 * depth a + 20) := by
  induction a generalizing n d with
  | bot => exact pad h (by omega)
  | eq i j =>
    have l := laws.here.down (.eq i j) p q σ
    exact pad (ap (ap (ap (ap l hp) hq) qp) h) (by omega)
  | mem i j =>
    have l := laws.here.down (.mem i j) p q σ
    exact pad (ap (ap (ap (ap l hp) hq) qp) h) (by omega)
  | imp a b _ _ =>
    have ι := intoBelow Γ w q σ a
    have v := topValid Γ w q σ a
    have l := ap (ap (ap (ap (ap ((Laws.here (laws.map ι)).trans p.succ q.succ 0)
      (carryValid ι hp)) (carryValid ι hq)) v) (topEdge Γ w q σ a)) (carryEdge ι qp)
    have room : depth (.imp a b) ≤ B+4 := by omega
    have step := mp room (carryTr ι h) (pad v (Nat.le_add_right T 6)) (pad l (by omega))
      (pad (topForced Γ w q σ a) (by omega))
    exact pad (impI room step) (by rw [depth]; omega)
  | all u ih =>
    have ι := intoBinder Γ w
    have room : depth (.all u) ≤ B+4 := by omega
    have child := allE room (carryTr ι h) (topName Γ w)
    have sm : depth u ≤ B+3 := by rw [depth] at bound; omega
    have step := ih (laws.map ι) sm (carryValid ι hp) (carryValid ι hq) (carryEdge ι qp) child
    exact pad (allI room step) (by rw [depth]; omega)

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetForceDown

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePreparedBlock
section


/-! # Removing an existential block over an arbitrary list of parameters -/
namespace Q5Bounds.Frontend.SetProof.Prepared
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_ex)
open private CodeInduction.Line.rename_comp from Hub.ClassCost
open private renameId from Hub.CodeSetBlock

def telescope (n : Nat) : (m : Nat) → HF.Formula (n+m) → HF.Formula n
  | 0, u => u
  | m+1, u => telescope n m (ex u)

def shiftSlots (n m : Nat) (i : Fin n) : Fin (n+m) :=
  ⟨i.val + m, Nat.add_lt_add_right i.isLt m⟩

variable {n m k d e : Nat} {Γ : List (HF.Formula n)}
    {u : HF.Formula (n+m)} {v : HF.Formula n}

theorem telescopeDepth (n m : Nat) (u : HF.Formula (n+m)) :
    depth (telescope n m u) = depth u + m*3 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [telescope,ih,depth_ex]; omega

private theorem nextLift (m : Nat) (v : HF.Formula n) :
    rename Fin.succ (rename (shiftSlots n m) v) = rename (shiftSlots n (m+1)) v :=
  CodeInduction.Line.rename_comp _ _ _

private theorem liftZero : rename (shiftSlots n 0) = id := by
  funext v
  exact renameId v

private theorem step {p : HF.Formula (n+(m+1))}
    (body : Deriv (p :: Γ.map (rename (shiftSlots n (m+1))))
      (rename (shiftSlots n (m+1)) v) k e)
    (hp : price (ex p)+64 ≤ k) (hv : price v+64 ≤ k) :
    Deriv (ex p :: Γ.map (rename (shiftSlots n m)))
      (rename (shiftSlots n m) v) k (e+48) := by
  have a : Deriv (ex p :: Γ.map (rename (shiftSlots n m))) (ex p) k 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have b : Deriv (p :: (ex p :: Γ.map (rename (shiftSlots n m))).map (rename Fin.succ))
      (rename Fin.succ (rename (shiftSlots n m) v)) k e := by
    rw [nextLift,List.map_cons,List.map_map,
      show rename Fin.succ ∘ rename (shiftSlots n m) = rename (shiftSlots n (m+1))
        from funext (nextLift m)]
    apply body.weaken
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ ht)
  exact (a.exE b hp (by rwa [price,depth_rename])).enlarge le_rfl (by omega)

/-- Open all m witnesses once, shifting the n original parameters by m.
The price of the enclosing block covers every elimination. -/
theorem openBlock (h : Deriv Γ (telescope n m u) k d)
    (body : Deriv (u :: Γ.map (rename (shiftSlots n m))) (rename (shiftSlots n m) v) k e)
    (hp : price (telescope n m u)+64 ≤ k) (hv : price v+64 ≤ k) :
    Deriv Γ v k (max d (e+m*48)+3) := by
  induction m generalizing e with
  | zero =>
    rw [liftZero,List.map_id,id_eq] at body
    rw [telescope] at hp h
    apply (h.cut body).enlarge
    · simp only [price,depth] at hp hv ⊢
      omega
    · omega
  | succ m ih =>
    rw [telescope] at hp h
    have sm : price (ex u)+64 ≤ k := by
      rw [price,telescopeDepth] at hp
      unfold price
      omega
    exact (ih h (step body sm hv) hp).enlarge le_rfl (by omega)

end Q5Bounds.Frontend.SetProof.Prepared
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePreparedBlock

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
section




/-! # Closing the eleven ground witnesses at a common condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Line.Ground (premise readout)
open Force
open private Line.rename_comp from Hub.ClassCost

open private Line.rename_ex Line.rename_and from Hub.ClassCost

variable {n m a b d : Nat} {Γ : List (HF.Formula n)}
    {w : Site n} {p z : Fin n} {σ : Fin 7 → Fin n}

/-- The six fresh names are followed by the checked input.
The root index occupies both positions in the verifier test. -/
def row : Fin 8 → Fin 7 := Fin.cases 3 (Fin.cases 6 Fin.castSucc)

def siteAt (w : Site n) := rename (three w.carrier w.order w.names) Link.orderF
def inputAt (x z : Fin n) := rename (three x z z) GraphKit.Checks.formula
def goal (z : Fin n) := rename (fun _ => z) (Prepare.eleven Prepare.prepared)

private def fields (w : Site n) (p z : Fin n) (σ : Fin 7 → Fin n) : Fin 12 → Fin n :=
  Fin.cases p (Fin.cases w.carrier (Fin.cases w.order (Fin.cases w.names
    (Fin.cases (σ 6) (Fin.snoc (σ ∘ Fin.castSucc) z)))))

private theorem test (w : Site n) (p z : Fin n) (σ : Fin 7 → Fin n) (u : HF.Formula 8) :
    rename (fields w p z σ) (Prepare.forced u) = tr w p (σ ∘ row) u := by
  rw [Prepare.forced,Line.rename_comp,Restricted.test,Line.Ground.renameTranslate]
  have e : fields w p z σ ∘ Link.rowFields Fin.castSucc ∘ Restricted.slots =
      σ ∘ row := by
    funext i
    repeat' first | rfl | exact Fin.elim0 i |
      refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i
  rw [Function.comp_assoc,e]
  rfl

private def Part (Γ : List (HF.Formula n)) (u : HF.Formula n) (d a : Nat) :=
  price u ≤ K → Pf Γ u (d+a)

private theorem one {u : HF.Formula n} (h : Pf Γ u d) : Part Γ u d 0 :=
  fun _ => h

private theorem both {u v : HF.Formula n} (h : Part Γ u d a) (g : Part Γ v d b) :
    Part Γ (andF u v) d (max a b+24) := by
  intro room
  have sm : price u ≤ K ∧ price v ≤ K := by
    simp only [price,depth_and] at room ⊢
    omega
  exact pad ((h sm.1).andI (g sm.2) room) (by omega)

private def Closing (Γ : List (HF.Formula n)) (f : Fin m → Fin n)
    (u : HF.Formula m) (k d : Nat) := price u ≤ k → Deriv Γ (rename f u) k d

variable {k : Nat}

private theorem wrap {u : HF.Formula (m+1)} {f : Fin (m+1) → Fin n}
    (h : Closing Γ f u k d) : Closing Γ (f ∘ Fin.succ) (ex u) k (d+12) := by
  intro room
  have sub : price u ≤ k := by
    rw [price,depth_ex] at room
    unfold price
    omega
  have cap : price (rename (f ∘ Fin.succ) (ex u)) ≤ k := by
    rwa [price,depth_rename]
  rw [Line.rename_ex] at cap ⊢
  apply Deriv.exI (f 0) _ cap
  rw [Line.rename_comp,show atSlot (f 0) ∘ Fin.cases 0 (Fin.succ ∘ f ∘ Fin.succ) = f
    from funext (Fin.cases rfl fun _ => rfl)]
  exact h sub

private theorem closeWitness {r : Nat} {u : HF.Formula (r+m)} {f : Fin (r+m) → Fin n}
    (h : Closing Γ f u k d) :
    Closing Γ (f ∘ shiftSlots r m) (telescope r m u) k (d+m*12) := by
  induction m generalizing d with
  | zero => exact h
  | succ m ih =>
    rw [telescope,show d+(m+1)*12 = d+12+m*12 by omega]
    exact ih (wrap h)

/-- Introduce all witnesses from one assignment of their fresh slots. -/
theorem closeBlock {r : Nat} {u : HF.Formula (r+m)} {f : Fin (r+m) → Fin n}
    (h : Deriv Γ (rename f u) k d) (hp : price (telescope r m u) ≤ k) :
    Deriv Γ (rename (f ∘ shiftSlots r m) (telescope r m u)) k (d+m*12) :=
  closeWitness (r:=r) (m:=m) (f:=f) (u:=u) (Γ:=Γ) (d:=d) (k:=k) (fun _ => h) hp

private theorem blockEleven (u : HF.Formula 12) :
    telescope 1 11 u = Prepare.eleven u := rfl

private theorem finish {f : Fin 12 → Fin n} {u : HF.Formula 12}
    (a : Part Γ (rename f u) d 168) (h : price (Prepare.eleven u)+128 ≤ K) :
    Pf Γ (rename (fun _ => f 11) (Prepare.eleven u)) (d+300) := by
  have b : Closing Γ f u K (d+168) := by
    intro room
    exact a (by rwa [price,depth_rename])
  have c := closeWitness (r:=1) (m:=11) b
  have e : f ∘ shiftSlots 1 11 = (fun _ => f 11) :=
    funext (Fin.cases rfl fun i => i.elim0)
  rw [blockEleven,e] at c
  exact pad (c ((Nat.le_add_right _ 128).trans h)) (by omega)

theorem pack (site : Pf Γ (siteAt w) d) (input : Pf Γ (inputAt (σ 6) z) d)
    (ok : Pf Γ (valid w p) d) (live : ∀ i, Pf Γ (named w (σ i)) d)
    (check : Pf Γ (tr w p (σ ∘ row) (premise Line.acceptable)) d)
    (out : Pf Γ (tr w p (σ ∘ row) readout) d) :
    Pf Γ (goal z) (d+300) := by
  refine finish (f:=fields w p z σ) (u:=Prepare.prepared) ?_ Prepare.blockPrice
  simp only [Prepare.prepared,Prepare.fixedNames,Prepare.rowNames,Line.rename_and,test]
  rw [Prepare.site,Prepare.checked,Line.rename_comp,Line.rename_comp,SetArithmetic.three_map,
    SetArithmetic.three_map]
  have fixed := both (one (live 6)) (both (one (live 0)) (both (one (live 1)) (one (live 2))))
  have extra := both (one (live 3)) (both (one (live 4)) (one (live 5)))
  exact both (one site) (both (one input) (both (one ok)
    (both fixed (both extra (both (one check) (one out))))))

end Q5Bounds.Frontend.SetProof.Prepared
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePreparedPack

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetSearch
section


/-! # Witnesses and absoluteness for a forced numerical search

The witness principle accepts an arbitrary set formula with three
slots. Only the second principle requires a numerical matrix. Neither
principle mentions the verifier book, a proof code or the root answer.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open CodeInduction.ForcedFinish
open Source.Forcing (Decoder)
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename three)
open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic

variable {n : Nat}

def matrix (P : MatrixEval.P) : HF.Formula 3 :=
  SetArithmetic.formula ArithmeticPath.canonical
    LaverWA0.SetArithmetic.noSlots.bind.bind.bind
    (MatrixEval.Limited.compile MatrixEval.Limited.top MatrixEval.registers P)

def someNat (p : HF.Formula (n+1)) : HF.Formula n := ex (andF (number 0) p)

def bothNat (p : HF.Formula (n+2)) : HF.Formula n := someNat (someNat p)

def pointwise (p q : HF.Formula (n+2)) : HF.Formula n :=
  .all (.imp (number 0) (.all (.imp (number 0) (.imp p q))))

/-- Slots m,n,C,R,N,z. There is a valid condition forcing u on the
check names of the three ground values m,n,z. The four new slots are
the condition followed by the names in matrix order. -/
def checked (u : HF.Formula 3) : HF.Formula 6 :=
  ex (ex (ex (ex (andF (.mem 0 6) <|
    andF (rename (three 1 4 4) GraphKit.Checks.formula) <|
    andF (rename (three 2 5 5) GraphKit.Checks.formula) <|
    andF (rename (three 3 9 9) GraphKit.Checks.formula) <|
    andF (.mem 1 8) <| andF (.mem 2 8) <| andF (.mem 3 8)
      (rename (Fin.cases 0 (Fin.cases 6 (Fin.cases 7 (Fin.cases 8 (three 1 2 3)))))
        (Restricted.test atomic u))))))

/-- Slots p,C,R,N,y,z. The check-name test pins y to the input z. -/
def extractBody (u : HF.Formula 3) : HF.Formula 6 :=
  .imp (rename (three 1 2 3) Link.orderF) <|
  .imp (.mem 0 1) <| .imp (.mem 4 3) <|
  .imp (rename (three 4 5 5) GraphKit.Checks.formula) <|
  .imp (number 5) <|
  .imp (rename (Atomic.five 0 1 2 3 4) (Restricted.test atomic (bothNat u)))
    (rename (Decoder.four 1 2 3 5) (bothNat (checked u)))

def extractF (u : HF.Formula 3) : HF.Formula 1 :=
  .all (.all (.all (.all (.all (extractBody u)))))

/-- Slots C,R,N,z. The matrix implication is used at two arbitrary
ground numbers, with no existential assertion in its conclusion. -/
def reflectBody (u : HF.Formula 3) : HF.Formula 4 :=
  .imp (rename (three 0 1 2) Link.orderF) <| .imp (number 3) <|
    pointwise (checked u) (rename (three 0 1 5) u)

def reflectF (P : MatrixEval.P) : HF.Formula 1 :=
  .all (.all (.all (reflectBody (matrix P))))

end Q5Bounds.Frontend.SetProof.Search
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetSearch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetSearchDepth
section


/-! # The ranks of the forcing and numerical witness principles -/
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open private CodeInduction.Line.rename_number from Hub.ClassCost
open private CodeInduction.Line.Ground.depth_bound
  from Hub.ClassCost

variable {n : Nat} {u : HF.Formula 3}

private theorem numDepth (i : Fin n) : depth (number i) ≤ 1000 := by
  have a : depth (number (0 : Fin 1)) ≤ 1000 := by decide +kernel
  have h := depth_rename (fun _ : Fin 1 => i) (number 0)
  rw [CodeInduction.Line.rename_number] at h
  exact h.le.trans a

private theorem part (p : HF.Formula 3) (σ : Fin 3 → Fin 12) {q : HF.Formula 12}
    (h : depth (andF (rename σ p) q) ≤ 760) : depth p ≤ 760 := by
  rw [depth_and,depth_rename] at h
  omega

private theorem orderDepth : depth Link.orderF ≤ 760 :=
  part Link.orderF (SetArithmetic.three 1 2 3) Link.data_depth

private theorem numBound (p : HF.Formula (n+2)) :
    depth p ≤ depth (bothNat p) ∧ depth (bothNat p) ≤ depth p + 1024 := by
  have a := numDepth (0 : Fin (n+1))
  have b := numDepth (0 : Fin (n+2))
  simp only [bothNat,someNat,depth_ex,depth_and]
  omega

open private CodeInduction.Line.ScreenDepth.cost_eq from Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth

/-- Only the positive test occurs in the output sequent. Its size
can be bounded independently of the rejection test's theory codes. -/
theorem positiveCost : CodeInduction.Line.ScreenDepth.cost MatrixEval.check ≤ 2^32 := by
  rw [CodeInduction.Line.ScreenDepth.cost_eq]
  decide +kernel

theorem matrixDepth : depth (matrix MatrixEval.check) ≤ 2^41 := by
  apply (numBound (matrix MatrixEval.check)).1.trans
  have h := positiveCost
  have a := CodeInduction.Line.ScreenDepth.search_depth MatrixEval.check
  exact a.trans (by omega)

theorem matrixBound : depth (matrix MatrixEval.check) ≤ 2^250 :=
  matrixDepth.trans (by decide)

private theorem forceDepth (p : HF.Formula n) :
    depth (Restricted.test atomic p) ≤ 86 + 4 * depth p :=
  CodeInduction.Line.Ground.depth_bound _ _ _ _ _ _

private theorem checkedBound (h : depth u ≤ 2^250) : depth (checked u) ≤ 2^252 + 200 := by
  have a := forceDepth u
  have b := GraphKit.Checks.small
  simp only [checked,depth_ex,depth_and,depth_rename,depth]
  omega

theorem extractDepth (h : depth u ≤ 2^250) : depth (extractBody u) ≤ 2^253 := by
  have a := orderDepth
  have b := GraphKit.Checks.small
  have c := numDepth (5 : Fin 6)
  have d := forceDepth (bothNat u)
  have e := (numBound u).2
  have g := (numBound (checked u)).2
  have j := checkedBound h
  simp only [extractBody,depth,depth_rename]
  generalize depth Link.orderF = q at a ⊢
  generalize depth GraphKit.Checks.formula = r at b ⊢
  generalize depth (number (5 : Fin 6)) = s at c ⊢
  generalize depth (Restricted.test atomic (bothNat u)) = t at d ⊢
  generalize depth (bothNat (checked u)) = p at g ⊢
  generalize depth (checked u) = o at g j
  generalize depth (bothNat u) = l at d e
  generalize depth u = k at h e
  omega

theorem reflectDepth (h : depth u ≤ 2^250) : depth (reflectBody u) ≤ 2^253 := by
  have a := orderDepth
  have b := numDepth (3 : Fin 4)
  have c := numDepth (0 : Fin 5)
  have d := numDepth (0 : Fin 6)
  have e := checkedBound h
  simp only [reflectBody,pointwise,depth,depth_rename]
  omega

theorem checkedPrice (h : depth u ≤ 2^250) :
    price (bothNat (checked u)) + 128 ≤ 2^256 := by
  have a := checkedBound h
  have b := (numBound (checked u)).2
  rw [price]
  omega

theorem matrixPrice (h : depth u ≤ 2^250) :
    price (bothNat u) + 128 ≤ 2^256 := by
  have a := (numBound u).2
  rw [price]
  omega

end Q5Bounds.Frontend.SetProof.Search
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetSearchDepth
