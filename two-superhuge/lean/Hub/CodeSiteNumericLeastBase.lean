import Hub.CodeRowFlagLow
import Hub.CodeRowShiftValue
import Hub.ForcingCrossStep
import Hub.CodeSitePositiveWitness
import Hub.CodeRowTrailEnter
import Hub.CodeRowMPReachSyntax
import Hub.CodeHistoryAgreementPaid
import Hub.CodeRowBinderAlignVariables
import Hub.RootLink
import Hub.CodeRowLogicSpecialKind
import Hub.CodeJointLocalRow
import Hub.CodeRowLogicSpecialDiv

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastBase
section



/-! # Intersection of the live sets closed under the emission rules

The numerical domain N and the larger universe U are different
quantifier bounds. The operator has slots i, Y, U, a, b. Its
intersection filter instead takes i, N, U, a, b.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra test part law row)
open Source.Forcing.Decoder (four four_map)
open Superhuge (subset)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U N H X Y i a b : Fin n} {O : HF.Formula 5}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {σ : Fin 4 → Fin n} {Q : HF.Formula n}

def closedAt (O : HF.Formula 5) (N U a b Y : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 N.succ)
    (.imp (Strong.test O (four Y.succ U.succ a.succ b.succ) 0) (.mem 0 Y.succ)))

def belongs (O : HF.Formula 5) (N U a b i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ)
    (.imp (closedAt O N.succ U.succ a.succ b.succ 0) (.mem i.succ 0)))

def family (O : HF.Formula 5) : HF.Formula 5 := belongs O 1 2 3 4 0

theorem closedMap (f : Fin n → Fin m) (O : HF.Formula 5) (N U a b Y : Fin n) :
    rename f (closedAt O N U a b Y) = closedAt O (f N) (f U) (f a) (f b) (f Y) := by
  simp only [closedAt,rename,Strong.renameTest,four_map]
  rfl

theorem belongsMap (f : Fin n → Fin m) (O : HF.Formula 5) (N U a b i : Fin n) :
    rename f (belongs O N U a b i) = belongs O (f N) (f U) (f a) (f b) (f i) := by
  simp only [belongs,rename,closedMap]
  rfl

theorem familyAt (O : HF.Formula 5) (N U a b i : Fin n) :
    Strong.test (family O) (four N U a b) i = belongs O N U a b i := by
  rw [Strong.test,family,belongsMap]
  rfl

theorem closedDepth (O : HF.Formula 5) (N U a b Y : Fin n) :
    depth (closedAt O N U a b Y) = depth O + 3 := by
  simp only [closedAt,depth,Strong.test,depth_rename]
  omega

theorem belongsDepth (O : HF.Formula 5) (N U a b i : Fin n) :
    depth (belongs O N U a b i) = depth O + 6 := by
  simp only [belongs,depth,closedDepth]
  omega

theorem familyDepth (O : HF.Formula 5) : depth (family O) = depth O + 6 :=
  belongsDepth .. 

def Monotone (Γ : List (HF.Formula n)) (O : HF.Formula 5) (U a b : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ X Y i, Pf Δ (subset X Y) 0 → Pf Δ (Strong.test O (four X (f U) (f a) (f b)) i) 0 →
      Pf Δ (Strong.test O (four Y (f U) (f a) (f b)) i) (2^235)

theorem Monotone.map (mono : Monotone Γ O U a b) (k : Force.extend f Γ Δ) :
    Monotone Δ O (f U) (f a) (f b) := fun g => mono (Force.comp k g)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastRules
section


/-! # Reading an intersection and specializing closedness at a number -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra test part law row)
open Source.Forcing.Decoder (four four_map)
open Superhuge (subset)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U N H X Y i a b : Fin n} {O : HF.Formula 5}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {σ : Fin 4 → Fin n} {Q : HF.Formula n}

theorem partDepth (O : HF.Formula 5) (N : Fin n) (σ : Fin 4 → Fin n) (i : Fin n) :
    depth (Strong.part O N σ i) = depth O + 3 := by
  simp only [Strong.part,depth_and,depth,Strong.test,depth_rename]
  omega

theorem rowDepth (O : HF.Formula 5) (N H : Fin n) (σ : Fin 4 → Fin n) (i : Fin n) :
    depth (Strong.row O N H σ i) = depth O + 7 := by
  simp only [Strong.row,depth_and,depth,partDepth]
  omega

theorem lawDepth (O : HF.Formula 5) (N H : Fin n) (σ : Fin 4 → Fin n) :
    depth (law O N H σ) = depth O + 8 := by
  rw [law,depth,rowDepth]

theorem setDepth (O : HF.Formula 5) (N : Fin n) (σ : Fin 4 → Fin n) :
    depth (Strong.subset O N σ) = depth O + 11 := by
  rw [Strong.subset,depth_ex,lawDepth]

theorem rowAt (sz : depth O ≤ 2^244) (t : Pf Γ (law O N H σ) 0) (i : Fin n) :
    Pf Γ ((HF.Formula.mem i H).imp (Strong.part O N σ i)) 26 ∧
    Pf Γ ((Strong.part O N σ i).imp (.mem i H)) 26 := by
  have h := (t.allE i).enlarge (max_le le_rfl (show price (law O N H σ) ≤ K by
    rw [price,lawDepth]; unfold K; omega)) le_rfl
  rw [Strong.renameRow] at h
  have q : price (Strong.row O N H σ i) ≤ K := by rw [price,rowDepth]; unfold K; omega
  exact ⟨h.left q, h.right q⟩

theorem readAt (sz : depth O ≤ 2^244) (t : Pf Γ (law O N H σ) 0)
    (mem : Pf Γ (.mem i H) 0) :
    Pf Γ (.mem i N) 51 ∧ Pf Γ (Strong.test O σ i) 51 := by
  have p := ap (rowAt sz t i).1 mem
  have q : price (Strong.part O N σ i) ≤ K := by rw [price,partDepth]; unfold K; omega
  exact ⟨p.left q,p.right q⟩

theorem writeAt (sz : depth O ≤ 2^244) (t : Pf Γ (law O N H σ) 0)
    (num : Pf Γ (.mem i N) d) (ok : Pf Γ (Strong.test O σ i) e) :
    Pf Γ (.mem i H) (max d e+64) := by
  have q : price (Strong.part O N σ i) ≤ K := by rw [price,partDepth]; unfold K; omega
  exact pad (ap (rowAt sz t i).2 (num.andI ok q)) (by omega)

theorem smaller (sz : depth O ≤ 2^244) (t : Pf Γ (law O N H σ) 0) :
    Pf Γ (subset H N) 2048 := by
  let p := HF.Formula.mem 0 H.succ
  have h := carry (Strong.bind Γ p) t
  rw [Strong.renameLaw] at h
  have v := (readAt (i:=0) sz h (get List.mem_cons_self)).1
  exact v.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem applyClosed (sz : depth O ≤ 2^243)
    (cl : Pf Γ (closedAt O N U a b Y) 0)
    (num : Pf Γ (.mem i N) d)
    (v : Pf Γ (Strong.test O (four Y U a b) i) e) : Pf Γ (.mem i Y) (max d e+10) := by
  have k : price (closedAt O N U a b Y) ≤ K := by
    rw [price,closedDepth]; unfold K; omega
  have h := (cl.allE i).enlarge (max_le le_rfl k) le_rfl
  rw [rename,rename,rename,Strong.renameTest,four_map] at h
  exact pad (ap (ap h num) v) (by omega)

/-- The intersection is contained in every live closed set. The ambient
numbers alone bound the argument to the operator, never the set Y. -/
theorem least (sz : depth O ≤ 2^243)
    (t : Pf Γ (law (family O) N H (four N U a b)) 0) (ly : Pf Γ (.mem Y U) 0)
    (cl : Pf Γ (closedAt O N U a b Y) 0) : Pf Γ (subset H Y) 200 := by
  let p := HF.Formula.mem 0 H.succ
  have e := Strong.bind Γ p
  have h := carry e t
  rw [Strong.renameLaw,four_map] at h
  have v := (readAt (i:=0) (by rw [familyDepth]; omega) h (get List.mem_cons_self)).2
  rw [familyAt] at v
  have k : price (belongs O N.succ U.succ a.succ b.succ 0) ≤ K := by
    rw [price,belongsDepth]; unfold K; omega
  have j := (v.allE Y.succ).enlarge (max_le le_rfl k) le_rfl
  rw [rename,rename,rename,closedMap] at j
  have tc := carry e cl
  rw [closedMap] at tc
  have u := ap (ap j (carry e ly)) tc
  exact u.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastClose
section


/-! # Why the intersection of live closed sets is itself closed

Every instance of the operator that is supplied to monotonicity is
available as an actual hypothesis. In particular, deriving a subset
first and cutting it in does not specialize the operator to a fixed
input row. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra test part law row)
open Source.Forcing.Decoder (four four_map)
open Superhuge (subset)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U N H X Y i a b : Fin n} {O : HF.Formula 5}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {σ : Fin 4 → Fin n} {Q : HF.Formula n}

theorem closeBy (sz : depth O ≤ 2^243)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i, Pf Δ (.mem i (f N)) 0 → Pf Δ (Strong.test O (four (f H) (f U) (f a) (f b)) i) 0 →
        Pf Δ (.mem i (f H)) d) : Pf Γ (closedAt O N U a b H) (d+8) := by
  let num := HF.Formula.mem 0 N.succ
  let t := Strong.test O (four H.succ U.succ a.succ b.succ) 0
  have e := Force.comp (Strong.bind Γ num) (Force.addContext _ t)
  have h := body e 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have out : Pf (t::num::Γ.map (rename Fin.succ)) (.mem 0 H.succ) d := h
  apply out.impI.impI.allI.enlarge _ le_rfl
  simp only [price,K,t,Strong.test,depth,depth_rename,num]
  omega

theorem closed (sz : depth O ≤ 2^243) (mono : Monotone Γ O U a b)
    (t : Pf Γ (law (family O) N H (four N U a b)) 0) :
    Pf Γ (closedAt O N U a b H) (2^235+508) := by
  apply closeBy (d:=2^235+500) sz
  intro m Δ f e i ni op
  have h := carry e t
  rw [Strong.renameLaw,four_map] at h
  let live := HF.Formula.mem 0 (f U).succ
  let ok := closedAt O (f N).succ (f U).succ (f a).succ (f b).succ 0
  let Θ := ok :: live :: Δ.map (rename Fin.succ)
  have j := Force.comp (Strong.bind Δ live) (Force.addContext _ ok)
  have jh := carry j h
  rw [Strong.renameLaw,four_map] at jh

  have hcl : Pf Θ ok 0 := get List.mem_cons_self
  have l : Pf Θ live 0 := get (.tail _ List.mem_cons_self)
  have sub := least sz jh l hcl
  let S := subset (f H).succ 0
  have op₁ := carry j op
  rw [Strong.renameTest,four_map] at op₁
  have op₂ := mono (Force.comp (Force.comp e j) (Force.addContext Θ S))
    (f H).succ 0 i.succ (get List.mem_cons_self) (extra S op₁)
  have v : Pf Θ (.mem i.succ 0) (2^235+210) :=
    applyClosed sz hcl (carry j ni) (op₂.inlineProof sub)
  have w : Pf Δ (belongs O (f N) (f U) (f a) (f b) i) (2^235+218) := by
    apply v.impI.impI.allI.enlarge _ le_rfl
    simp only [price,K,depth,ok,closedDepth,live]
    omega
  rw [← familyAt] at w
  exact pad (writeAt (by rw [familyDepth]; omega) h ni w) (by decide)

theorem imageBelow (sz : depth O ≤ 2^243)
    (cl : Pf Γ (closedAt O N U a b H) 0)
    (t : Pf Γ (law O N X (four H U a b)) 0) : Pf Γ (subset X H) 128 := by
  let p := HF.Formula.mem 0 X.succ
  have e := Strong.bind Γ p
  have h := carry e t
  have r := carry e cl
  rw [Strong.renameLaw,four_map] at h
  rw [closedMap] at r
  obtain ⟨u,v⟩ := readAt (i:=0) (sz.trans (by decide)) h (get List.mem_cons_self)
  have m := applyClosed sz r u v
  exact m.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem imageClosed (sz : depth O ≤ 2^243) (mono : Monotone Γ O U a b)
    (cl : Pf Γ (closedAt O N U a b H) 0)
    (t : Pf Γ (law O N X (four H U a b)) 0) :
    Pf Γ (closedAt O N U a b X) (2^235+508) := by
  apply closeBy (d:=2^235+500) sz
  intro m Δ f e i ni op
  have h := carry e t
  rw [Strong.renameLaw,four_map] at h
  have sub := imageBelow sz cl t
  let S := subset (f X) (f H)
  have v := mono (Force.comp e (Force.addContext Δ S)) (f X) (f H) i
    (get List.mem_cons_self) (extra S op)
  exact pad (writeAt (sz.trans (by decide)) h ni (v.inlineProof (carry e sub))) (by decide)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastClose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastFixed
section


/-! # The two inclusions identify the actual separated operator image

Closedness implies O(H) ⊆ H. Monotonicity therefore makes O(H) closed,
so minimality applied to this same live image gives H ⊆ O(H).
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra test part law row)
open Source.Forcing.Decoder (four four_map)
open Superhuge (subset)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U N H X Y i a b : Fin n} {O : HF.Formula 5}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {σ : Fin 4 → Fin n} {Q : HF.Formula n}

private theorem replaceOutput (sz : depth O ≤ 2^243) (t : Pf Γ (law O N X σ) 0)
    (left : Pf Γ (subset H X) 200) (right : Pf Γ (subset X H) 128) :
    Pf Γ (law O N H σ) 1000 := by
  let A := HF.Formula.mem 0 H.succ
  let B := Strong.part O N.succ (Fin.succ ∘ σ) 0
  have h := t.subst Fin.succ
  rw [Strong.renameLaw] at h
  have dirs := rowAt (sz.trans (by decide)) h 0
  have xs := ((left.subst Fin.succ).allE 0).enlarge
    (max_le le_rfl (show price (rename Fin.succ (subset H X)) ≤ K from of_decide_eq_true rfl)) le_rfl
  have ys := ((right.subst Fin.succ).allE 0).enlarge
    (max_le le_rfl (show price (rename Fin.succ (subset X H)) ≤ K from of_decide_eq_true rfl)) le_rfl
  have ix : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
  have jx : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have f : Pf (Γ.map (rename Fin.succ)) (A.imp B) 300 := by
    apply (ap (extra A dirs.1) (ap (extra A xs) ix)).impI.enlarge _ (by decide)
    simp only [price,K,A,depth,partDepth]; omega
  have b : Pf (Γ.map (rename Fin.succ)) (B.imp A) 300 := by
    apply (ap (extra B ys) (ap (extra B dirs.2) jx)).impI.enlarge _ (by decide)
    simp only [price,K,B,depth,partDepth,depth_rename]; omega
  have z := f.andI b (by simp only [price,K,A,B,depth_and,depth,partDepth]; omega)
  apply z.allI.enlarge _ (by decide)
  simp only [price,K,A,B,depth_and,depth,partDepth]; omega

theorem coincide (sz : depth O ≤ 2^243) (mono : Monotone Γ O U a b)
    (t : Pf Γ (law (family O) N H (four N U a b)) 0)
    (lx : Pf Γ (.mem X U) 0) (u : Pf Γ (law O N X (four H U a b)) 0) :
    Pf Γ (law O N H (four H U a b)) (2^236+3000) := by
  let C := closedAt O N U a b H
  let D := closedAt O N U a b X
  have c : Pf (C::Γ) C 0 := get List.mem_cons_self
  have d : Pf (D::C::Γ) D 0 := get List.mem_cons_self
  have sub := imageBelow sz c (extra C u)
  have low := least sz (extra D (extra C t)) (extra D (extra C lx)) d
  have x := replaceOutput sz (extra D (extra C u)) low (extra D sub)
  have im := imageClosed sz (mono.map (Force.addContext _ C)) c (extra C u)
  exact pad ((x.inlineProof im).inlineProof (closed sz mono t)) (by decide)

structure Fixed (Γ : List (HF.Formula n)) (O : HF.Formula 5) (N U a b H : Fin n) : Prop where
  small : depth O ≤ 2^243
  live : Pf Γ (.mem H U) 0
  intersection : Pf Γ (law (family O) N H (four N U a b)) 0
  equation : Pf Γ (law O N H (four H U a b)) 0

theorem Fixed.map (t : Fixed Γ O N U a b H) (k : Force.extend f Γ Δ) :
    Fixed Δ O (f N) (f U) (f a) (f b) (f H) := by
  have r := carry k t.intersection
  have s := carry k t.equation
  rw [Strong.renameLaw,four_map] at r s
  exact ⟨t.small, carry k t.live, r, s⟩

theorem Fixed.into (t : Fixed Γ O N U a b H) (ni : Pf Γ (.mem i N) d)
    (h : Pf Γ (Strong.test O (four H U a b) i) e) : Pf Γ (.mem i H) (max d e+64) :=
  writeAt (t.small.trans (by decide)) t.equation ni h

theorem Fixed.out (t : Fixed Γ O N U a b H) (h : Pf Γ (.mem i H) 0) :
    Pf Γ (.mem i N) 51 ∧ Pf Γ (Strong.test O (four H U a b) i) 51 :=
  readAt (t.small.trans (by decide)) t.equation h

theorem Fixed.below (t : Fixed Γ O N U a b H) (ly : Pf Γ (.mem Y U) 0)
    (cl : Pf Γ (closedAt O N U a b Y) 0) : Pf Γ (subset H Y) 200 :=
  least t.small t.intersection ly cl
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastFixed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastPositive
section



/-! # The positivity check in the numerical decoder's proof budget

This is the proof of Greatest.transfer instantiated at Strong.K.
The larger formula bound permits the full expression graph of the
emission operator. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra test part law row)
open Source.Forcing.Decoder (four four_map)
open Superhuge (subset)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U N H X Y i a b : Fin n} {O : HF.Formula 5}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {σ : Fin 4 → Fin n} {Q : HF.Formula n}

open Greatest (check toward lift renSub)

private theorem unchanged (p : HF.Formula n) (u : depth p = 0) :
    Pf Γ (p.imp p) 8 := by
  have h : Pf (p :: Γ) p 0 := get List.mem_cons_self
  apply h.impI.enlarge _ (by decide)
  simp only [price,K,depth,u]; omega

private theorem transfer {r : Nat} {p : HF.Formula r} {i : Fin r} {b : Bool}
    (s : depth p ≤ 2^230) (h : Greatest.check b i p = true) (f g : Fin r → Fin n)
    (same : ∀ j, j ≠ i → f j = g j)
    (inc : Pf Γ (toward b (f i) (g i)) 0) :
    Pf Γ ((rename f p).imp (rename g p)) (8 * depth p + 8) := by
  induction p generalizing n b with
  | bot => exact unchanged .bot rfl
  | eq x y =>
    simp only [Greatest.check,Bool.and_eq_true,bne_iff_ne] at h
    rw [rename,rename,same x h.1,same y h.2]
    exact unchanged _ rfl
  | mem x y =>
    simp only [Greatest.check,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at h
    rw [rename,rename,same x h.1]
    by_cases e : y = i
    · subst y
      have hb := h.2.resolve_left (by simp)
      subst b
      exact (inc.allE (g x)).enlarge (of_decide_eq_true rfl) (by rw [depth]; decide)
    · rw [same y e]
      exact unchanged _ rfl
  | imp p q hp hq =>
    rw [depth] at s ⊢
    rw [Greatest.check,Bool.and_eq_true] at h
    have a := hp (by omega) h.1 g f (fun j e => (same j e).symm)
      (by cases b <;> exact inc)
    have z := hq (by omega) h.2 f g same inc
    let A := (rename f p).imp (rename f q)
    let B := rename g p
    let Δ := B :: A :: Γ
    have x : Pf Δ A 0 := get (.tail _ List.mem_cons_self)
    have y : Pf Δ B 0 := get List.mem_cons_self
    have inc' : ∀ u ∈ Γ, u ∈ Δ := fun _ hu => .tail _ (.tail _ hu)
    have v := ap (z.weaken inc') (ap x (ap (a.weaken inc') y))
    unfold Δ B A at v
    apply v.impI.impI.enlarge _ (by omega)
    simp only [price,K,depth,depth_rename]; omega
  | @all r p ih =>
    rw [depth] at s ⊢
    rw [Greatest.check] at h
    let f' : Fin (r+1) → Fin (n+1) := Fin.cases 0 (lift f)
    let g' : Fin (r+1) → Fin (n+1) := Fin.cases 0 (lift g)
    have e : ∀ j, j ≠ i.succ → f' j = g' j := by
      refine Fin.cases (fun _ => rfl) ?_
      intro j a
      exact congrArg Fin.succ (same j (fun k => a (congrArg Fin.succ k)))
    let A := (rename f p.all)
    have u : Pf (A :: Γ) A 0 := get List.mem_cons_self
    have cap : price A ≤ K := by unfold A; rw [price,depth_rename,depth]; unfold K; omega
    have w := (inc.weaken (Θ:=A :: Γ) (fun _ hu => .tail _ hu)).subst Fin.succ
    have v := ih (by omega) h f' g' e (Γ:=(A :: Γ).map (rename Fin.succ))
      (by cases b <;> simp only [toward,↓reduceIte,Bool.false_eq_true,renSub] at w ⊢ <;> exact w)
    have t := ap v (u.fresh.enlarge (max_le le_rfl cap) le_rfl)
    apply t.allI.impI.enlarge _ (by omega)
    simp only [A,price,K,depth,depth_rename]; omega

theorem ofPositive (sz : depth O ≤ 2^230) (h : Greatest.check true 1 O = true) :
    Monotone Γ O U a b := by
  intro m Δ f j X Y i sub old
  let l : Fin 5 → Fin m := Fin.cases i (four X (f U) (f a) (f b))
  let r : Fin 5 → Fin m := Fin.cases i (four Y (f U) (f a) (f b))
  have same : ∀ k, k ≠ 1 → l k = r k := by
    refine Fin.cases (fun _ => rfl) (Fin.cases ?_ (fun _ _ => rfl))
    exact fun a => False.elim (a rfl)
  have t := transfer sz h l r same sub
  exact pad (ap t old) (by omega)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastPositive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeast
section



/-! # Constructing the emission set at a supplied decoder site

The operator and the intersection can be separated by different
registered tests. No hypothesis about a pre-existing closed set is
needed. Both sets chosen in the construction are live in the actual
universe of the site.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra test part law row)
open Source.Forcing.Decoder (four four_map)
open Superhuge (subset)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U N H X Y i a b : Fin n} {O : HF.Formula 5}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {σ : Fin 4 → Fin n} {Q : HF.Formula n}

open private Line.rename_comp from Hub.ClassCost

theorem openSet (h : Tag.Supplied Γ G s Λ) (sz : depth O ≤ 2^244)
    (ln : Pf Γ (.mem N (s 2)) 0) (w : Pf Γ (Strong.subset O N σ) e)
    (sm : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ X, Pf Δ (.mem X (f (s 2))) 0 → Pf Δ (law O (f N) X (f ∘ σ)) 0 →
        Pf Δ (rename f Q) d) : Pf Γ Q (max (max d e) 9000+100) := by
  let t := law O N.succ 0 (Fin.succ ∘ σ)
  let p := HF.Formula.mem 0 (s 2).succ
  have j := Strong.bind Γ t
  have r : Pf (t :: Γ.map (rename Fin.succ)) t 0 := get List.mem_cons_self
  have l := Row.Unary.Lookup.subsetLive (h.ground.map j)
    (pad (carry j ln) (by decide)) (smaller sz r)
  have k : Force.extend Fin.succ Γ (p::t::Γ.map (rename Fin.succ)) :=
    fun _ i => .tail _ (j _ i)
  have z := go k 0 (get List.mem_cons_self) (extra p r)
  have v : Pf (t :: Γ.map (rename Fin.succ)) (rename Fin.succ Q) (max (d+2) 9000+1) := by
    apply (l.cut z).enlarge _ le_rfl
    simp only [price,K,depth,depth_rename]
    omega
  apply (w.exE (p:=t) (q:=Q) v ?_ ?_).enlarge le_rfl (by omega)
  · change price (Strong.subset O N σ) + 64 ≤ K
    rw [price,setDepth]
    unfold K; omega
  · unfold price K; omega

theorem withLeast (h : Tag.Supplied Γ G s Λ) (sz : depth O ≤ 2^243)
    (mono : Monotone Γ O (s 2) a b) (ln : Pf Γ (.mem N (s 2)) 0)
    (meet : Pf Γ (Strong.subset (family O) N (four N (s 2) a b)) e)
    (image : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H, Pf Δ (.mem H (f (s 2))) 0 →
        Pf Δ (Strong.subset O (f N) (four H (f (s 2)) (f a) (f b))) e)
    (sm : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H, Fixed Δ O (f N) (f (s 2)) (f a) (f b) H → Pf Δ (rename f Q) d) :
    Pf Γ Q (max (max d e) (2^236)+4000) := by
  refine pad (openSet (d:=max (max d e) (2^236)+3300) h
    (by rw [familyDepth]; omega) ln meet sm ?_) (by omega)
  intro m Δ f jf H lh t
  rw [four_map] at t
  refine pad (openSet (d:=max d (2^236)+3100) (h.map jf) (sz.trans (by decide))
    (carry jf ln) (image jf H lh) (by rw [depth_rename]; exact sm) ?_) (by omega)
  intro m' Θ g jg X lx u
  rw [four_map] at u
  rw [Line.rename_comp]
  have first := carry jg t
  rw [Strong.renameLaw,four_map] at first
  have k := Force.comp jf jg
  let A := law O (g (f N)) (g H) (four (g H) (g (f (s 2))) (g (f a)) (g (f b)))
  have v : Pf Θ A (2^236+3000) := coincide sz (mono.map k) first lx u
  have z := go (Force.comp k (Force.addContext Θ A)) (g H)
    ⟨sz, extra A (carry jg lh), extra A first, get List.mem_cons_self⟩
  apply (v.cut z).enlarge _ (by omega)
  simp only [price,K,A,depth,lawDepth,depth_rename]
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeast

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastScan
section



/-! # Choosing the actual numerical domain for the emission scan

The omega witness supplied by the site remains live while the scanner
chooses its table. A hit in the chosen set can subsequently be opened
at the very address read by the scanner.
-/
set_option pp.maxSteps 600
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra test part law row)
open Source.Forcing.Decoder (four four_map)
open Superhuge (subset)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U N H X Y i a b : Fin n} {O : HF.Formula 5}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {σ : Fin 4 → Fin n} {Q : HF.Formula n}

open private Line.omegaF from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
open private Strong.omegaPart from Hub.CodeJointLocalRow
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open Row.Rejection.Probe.Logic.Special.Alignment (Address)

structure Domain (Γ : List (HF.Formula n)) (U N : Fin n) : Prop extends Strong.Domain Γ N where
  live : Pf Γ (.mem N U) 0

theorem Domain.map (t : Domain Γ U N) (k : Force.extend f Γ Δ) :
    Domain Δ (f U) (f N) :=
  ⟨⟨carry k t.domain, carry k t.guards⟩, carry k t.live⟩

theorem Domain.mem (t : Domain Γ U N) (h : Pf Γ (number i) d) :
    Pf Γ (.mem i N) (max 26 d+1) := by
  have v : Pf Γ (Superhuge.both (.mem i N) (number i)) 2 :=
    (t.guards.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap (v.right (of_decide_eq_true rfl)) h

private theorem pieces {A B C : HF.Formula n} (sm : depth (andF A (andF B C)) ≤ 120)
    (r : Pf Γ (andF A (andF B C)) 0) (t : Pf (C::B::A::Γ) Q d) :
    Pf Γ Q (d+120) := by
  have ka := Strong.fit (sm.trans (by decide))
  have kb : price (andF B C) ≤ K := Strong.fit (by rw [depth_and] at sm; omega)
  have b := (r.right ka).left kb
  have c := (r.right ka).right kb
  have u := ((t.inlineProof (extra B (extra A c))).inlineProof (extra A b)).inlineProof (r.left ka)
  exact pad u (by omega)

private theorem domainAt (h : Tag.Supplied Γ G s Λ) :
    Pf Γ (ex (Strong.omegaBody 0 (s 2).succ)) 192 := by
  have v := Strong.omegaPart h.ground.site.region
  rw [Line.omegaF,Line.rename_ex,Line.rename_and,Line.rename_and] at v
  exact v

theorem withDomain (h : Tag.Supplied Γ G s Λ) (sm : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ N, Domain Δ (f (s 2)) N → Pf Δ (rename f Q) d) : Pf Γ Q (d+500) := by
  let L := HF.Formula.mem 0 (s 2).succ
  let I := AddAdvance.induct (0 : Fin (n+1))
  let R := Strong.numbers (0 : Fin (n+1))
  let B := andF L (andF I R)
  let Θ := B :: Γ.map (rename Fin.succ)
  have sb : depth B ≤ 120 := of_decide_eq_true rfl
  have e := Force.comp (Strong.bind Γ B) (Force.comp (Force.addContext Θ L)
    (Force.comp (Force.addContext _ I) (Force.addContext _ R)))
  have t := go e 0 ⟨⟨get (.tail _ List.mem_cons_self), get List.mem_cons_self⟩,
    get (.tail _ (.tail _ List.mem_cons_self))⟩
  have u := pieces sb (get List.mem_cons_self) t
  exact pad ((domainAt h).exE (p:=B) (q:=Q) u (Strong.room (by rw [depth_ex];omega))
    (by unfold K price; omega)) (by omega)

theorem Fixed.hit {x y z : Fin n} (t : Fixed Γ O N U a b H) (w : Hit Γ H x y z)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i c r v, Address Δ 1 i (f x) (f y) (f z) c r v → Pf Δ (.mem i (f N)) 0 →
      Pf Δ (Strong.test O (four (f H) (f U) (f a) (f b)) i) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+102) := by
  obtain ⟨i,c,r,v,addr,mem⟩ := w
  let L := HF.Formula.mem i N
  let T := Strong.test O (four H U a b) i
  have e := Force.comp (Force.addContext Γ L) (Force.addContext _ T)
  have z := go e i c r v (addr.map e) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have k := t.out mem
  have u := (z.inlineProof (extra L k.2)).inlineProof k.1
  change Pf Γ (rename id Q) _ at u
  rw [renameId] at u
  exact pad u (by omega)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastScan

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanFinite
section




/-! # One internal numerical bound for a union of two tables

Use numerical trichotomy on the two witnesses of finiteness to choose a
common bound. Only then introduce an arbitrary address of the union.
Whichever table supplied the address, its old strict bound composes
with that table's weak comparison to the chosen maximum. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_ex depth_and)
open Strong (Pf K pad carry ap get extra fit)
open Row.Rejection.Trail (Fits done maximum)
open Row.MP.Witness.Reach (Base)
open DecoderArithmetic.Unpair (before)
open DecoderArithmetic.Values (num)
open private Row.Rejection.Trail.casesOr
  from Hub.CodeRowTrailEnter
open private Line.rename_ex Line.rename_number Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W A B l r i z : Fin n} {Q : HF.Formula n}

theorem renameFinite (f : Fin n → Fin m) (W : Fin n) :
    rename f (finite W) = finite (f W) := by
  rw [finite,Line.rename_ex,Line.rename_and,Line.rename_number,renameContains]
  rfl

theorem finiteIntro (nl : AddSeed.Pf Γ (number l) 0)
    (a : Pf Γ (contains W l) d) : Pf Γ (finite W) (d+36) := by
  have p : Fits Γ (finite W) (d+36) := by
    unfold finite
    refine Fits.some (d:=d+24) l ?_
    rw [Line.rename_and,Line.rename_number,renameContains]
    exact ((done (nl.enlarge (show AddSeed.K ≤ K by decide) le_rfl)).and (done a)).pad
      (by omega)
  exact p (of_decide_eq_true rfl)

theorem withBound (a : Pf Γ (finite W) e) (s : depth Q ≤ 2^245)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ l, AddSeed.Pf Δ (number l) 0 → Pf Δ (contains (f W) l) 0 →
        Pf Δ (rename f Q) d) :
    Pf Γ Q (max d e + 100) := by
  let N := number (0 : Fin (n+1))
  let H := contains W.succ 0
  let P := andF N H
  let Θ := P :: Γ.map (rename Fin.succ)
  have j := Force.comp (Strong.bind Γ P) (Force.comp (Force.addContext Θ N)
    (Force.addContext (N::Θ) H))
  have h : Pf Θ P 0 := get List.mem_cons_self
  have x := use j 0 (AddSeed.get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have c := fit (p:=P) (of_decide_eq_true rfl)
  have t := (x.inlineProof (extra N (h.right c))).inlineProof (h.left c)
  exact pad (a.exE (q:=Q) (p:=P) t (of_decide_eq_true rfl)
    (by unfold price Strong.K; omega)) (by omega)

private theorem weakenBound (E : Base Γ) (a : Pf Γ (contains A l) 0)
    (nl : AddSeed.Pf Γ (number l) 0) (nz : AddSeed.Pf Γ (number z) 0)
    (ni : AddSeed.Pf Γ (number i) 0)
    (le : AddSeed.Pf Γ (before l z) (2^224+4)) :
    Pf (.mem i A :: Γ) (.mem i z) (2^224+70000) := by
  let P := HF.Formula.mem i A
  let R := HF.Formula.mem i l
  have p := (a.allE i).enlarge (max_le le_rfl (fit (of_decide_eq_true rfl))) le_rfl
  rw [rename,Line.rename_number] at p
  have mid : Pf (P::Γ) R 4 :=
    ap (extra P (ap p (ni.enlarge (by decide) le_rfl))) (get (d:=0) List.mem_cons_self)
  have j := Force.comp (Force.addContext Γ P) (Force.addContext _ R)
  have t := Row.MP.Strict.strictWeak (x:=i) (E.facts.map j)
    (num j (AddSeed.pad nl (by decide))) (num j (AddSeed.pad nz (by decide)))
    (AddSeed.get (d:=0) List.mem_cons_self) (AddSeed.extra R (AddSeed.extra P le))
  exact pad ((t.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof mid) (by decide)

abbrev Split (Γ : List (HF.Formula n)) (A B W : Fin n) (d : Nat) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ i, AddSeed.Pf Δ (number i) 0 → Pf Δ (.mem i (f W)) 0 →
      Pf Δ (orF (.mem i (f A)) (.mem i (f B))) d

private theorem atMaximum (E : Base Γ) (split : Split Γ A B W d)
    (nl : AddSeed.Pf Γ (number l) 0) (nr : AddSeed.Pf Γ (number r) 0)
    (a : Pf Γ (contains A l) 0) (b : Pf Γ (contains B r) 0)
    (nz : AddSeed.Pf Γ (number z) 0)
    (left : AddSeed.Pf Γ (before l z) (2^224+4))
    (right : AddSeed.Pf Γ (before r z) (2^224+4)) :
    Pf Γ (contains W z) (d+2^224+71000) := by
  let N := number (0 : Fin (n+1))
  let H := HF.Formula.mem 0 W.succ
  have j := Force.comp (Strong.bind Γ N) (Force.addContext _ H)
  have ni : AddSeed.Pf (H::N::Γ.map (rename Fin.succ)) (number 0) 0 :=
    AddSeed.get (.tail _ List.mem_cons_self)
  have t := split j 0 ni (get List.mem_cons_self)
  have aa := carry j a
  have bb := carry j b
  rw [renameContains] at aa bb
  have ac := weakenBound (E.map j) aa (num j nl) (num j nz) ni
    (DecoderArithmetic.Values.carry j left)
  have bc := weakenBound (E.map j) bb (num j nr) (num j nz) ni
    (DecoderArithmetic.Values.carry j right)
  have h := Row.Rejection.Trail.casesOr t ac bc
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad ((done h).imp.imp.all (of_decide_eq_true rfl)) (by omega)

theorem finiteOfBounds (E : Base Γ) (split : Split Γ A B W d)
    (nl : AddSeed.Pf Γ (number l) 0) (nr : AddSeed.Pf Γ (number r) 0)
    (a : Pf Γ (contains A l) 0) (b : Pf Γ (contains B r) 0) :
    Pf Γ (finite W) (d+2^224+85000) := by
  refine pad (maximum (Q:=finite W) (d:=d+2^224+72000) E [l,r] nl ?_
    (of_decide_eq_true rfl) ?_) (by simp only [List.length_cons,List.length_nil]; omega)
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact nl
    · exact nr
  intro Θ j z nz cmp
  have c : Split Θ A B W d := fun k => split (Force.comp j k)
  have aa := carry j a
  have bb := carry j b
  rw [renameContains] at aa bb
  have width : 2^223 * [l,r].length + 4 ≤ 2^224 + 4 := by simp only [List.length_cons,List.length_nil]; decide
  have h := atMaximum (E.map j) c (num j nl) (num j nr) aa bb nz
    (AddSeed.pad (cmp l List.mem_cons_self) width)
    (AddSeed.pad (cmp r (.tail _ List.mem_cons_self)) width)
  exact pad (finiteIntro nz h) (by omega)

theorem finiteOfSplit (E : Base Γ) (split : Split Γ A B W d)
    (a : Pf Γ (finite A) e) (b : Pf Γ (finite B) k) :
    Pf Γ (finite W) (max d (max e k) + 2^225) := by
  refine pad (withBound (Q:=finite W) (d:=max d k+2^224+86000) a
    (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f j l nl t
  rw [renameFinite]
  have u := carry j b
  rw [renameFinite] at u
  refine pad (withBound (Q:=finite (f W)) (d:=d+2^224+85000) u
    (of_decide_eq_true rfl) ?_) (by omega)
  intro r Ξ g h z nz v
  rw [renameFinite]
  have aa := carry h t
  rw [renameContains] at aa
  exact finiteOfBounds ((E.map j).map h) (d:=d)
    (fun y => split (Force.comp (Force.comp j h) y)) (num h nl) nz aa v

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanFinite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPairGraph
section


/-! # Numerical witnesses belong to the emission region -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open HistoryAgreement.Graph (Ground)
open Strong (Pf pad fit ap)
open private Line.rename_and from Hub.ClassCost
variable {n : Nat} {Γ : List (HF.Formula n)} {U x : Fin n}

private theorem live (h : Ground Γ U) (a : AddSeed.Pf Γ (number x) 2048) :
    Pf Γ (.mem x U) 2050 := by
  have size : depth (rename (fun _ => U) Line.closedF) ≤ 950 := by
    rw [depth_rename]; decide +kernel
  have y := h.closed
  rw [Line.closedF,Line.rename_and,Line.rename_and] at y size
  have t := y.right (fit (by omega))
  rw [depth_and] at size
  have l : Pf Γ (.all (.imp (number 0) (.mem 0 U.succ))) 144 := t.left (fit (by omega))
  have v : Pf Γ ((number x).imp (.mem x U)) 146 :=
    (l.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap v (a.enlarge (by decide) le_rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPairGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanSize
section



/-! # Arithmetic expression sizes in the two positive scans

A register and a literal have height zero, as in Calc.Tree. Count every
binary operation in the bounded comparison, including the operations
inside the address and the test of the selected residue.
-/
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.ScanSize
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit (depth)
open MatrixEval (E P bvar op)
open MatrixEval.Coding (pair)
open MatrixEval.RejectRoot.Numeric (rules missing mismatch)
open private MatrixEval.RejectRoot.Numeric.Emit.pure MatrixEval.RejectRoot.Numeric.Emit.shift
  MatrixEval.RejectRoot.Numeric.Emit.low MatrixEval.RejectRoot.Numeric.Emit.arr
  MatrixEval.RejectRoot.Numeric.Emit.eq MatrixEval.RejectRoot.Numeric.Emit.mem
  MatrixEval.RejectRoot.Numeric.Emit.all
  from Hub.RootLink

def height : E → Nat
  | .var _ | .lit _ => 0
  | .bin _ a b => max (height a) (height b) + 1

def literal : E → Nat
  | .var _ => 0
  | .lit j => j
  | .bin _ a b => max (literal a) (literal b)

/-- The maximum of a cost over all arithmetic operands in p. -/
def largest (cost : E → Nat) : P → Nat
  | .eq x y | .lt x y => max (cost x) (cost y)
  | .imp a b | .both a b | .either a b | .iff a b => max (largest cost a) (largest cost b)
  | .all _ a | .ex _ a | .neg a => largest cost a

private theorem node (x y : E) : height (pair x y) = max (height x) (height y)+1 := rfl

theorem pureBound {n a} (p : HF.Formula n) (σ : Fin n → E) (h : ∀ i, height (σ i) ≤ a) :
    height (MatrixEval.RejectRoot.Numeric.Emit.pure σ p) ≤ a + 2 * depth p + 4 := by
  induction p generalizing a with
  | bot =>
    change 1 ≤ a+2*0+4
    omega
  | eq i j =>
    have l := h i
    have r := h j
    simp only [MatrixEval.RejectRoot.Numeric.Emit.pure, MatrixEval.RejectRoot.Numeric.Emit.eq, op, bvar, node, depth]
    change max 0 (max (max 0 (height (σ i))+1) (max 0 (height (σ j))+1)+1)+1 ≤ _
    omega
  | mem i j =>
    have l := h i
    have r := h j
    simp only [MatrixEval.RejectRoot.Numeric.Emit.pure, MatrixEval.RejectRoot.Numeric.Emit.mem, bvar, node, depth]
    change max 0 (max (max 0 (height (σ i))+1) (max (max 0 (height (σ j))+1) 0+1)+1)+1 ≤ _
    omega
  | imp p q ih jh =>
    have l := ih σ h
    have r := jh σ h
    rw [MatrixEval.RejectRoot.Numeric.Emit.pure,MatrixEval.RejectRoot.Numeric.Emit.arr,op,node,node,depth]
    change max 0 (max (height (MatrixEval.RejectRoot.Numeric.Emit.pure σ p)) (height (MatrixEval.RejectRoot.Numeric.Emit.pure σ q))+1)+1 ≤ _
    omega
  | @all k p ih =>
    have shifted : ∀ i : Fin (k+1), height (MatrixEval.RejectRoot.Numeric.Emit.shift σ i) ≤ a+1 := by
      refine Fin.cases (Nat.zero_le _) ?_
      intro i
      change max (height (σ i)) 0 + 1 ≤ _
      have := h i
      omega
    have b := ih (MatrixEval.RejectRoot.Numeric.Emit.shift σ) shifted
    rw [MatrixEval.RejectRoot.Numeric.Emit.pure,MatrixEval.RejectRoot.Numeric.Emit.all,node,depth]
    change max 0 (height (MatrixEval.RejectRoot.Numeric.Emit.pure (MatrixEval.RejectRoot.Numeric.Emit.shift σ) p))+1 ≤ _
    omega

local notation "S" => ArithmeticPath.canonical

/-- Exact maxima in the actual bounded scans, with the quotient
multiplication, successor and address operations included. -/
theorem grammar :
    largest height rules = 25 ∧ largest height missing = 25 ∧
    largest literal missing = 10 ∧ largest weight missing = 1056 := by decide +kernel

theorem emission :
    largest height (MatrixEval.RejectRoot.Numeric.Emit.check S) = 276 ∧
    largest height (mismatch S) = 276 ∧ largest literal (mismatch S) = 10 ∧
    largest weight (mismatch S) = 10315 := by decide +kernel

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open MatrixEval.Limited (bound)
open SetArithmetic (Slots)
open Row.Rejection.Probe
open Calc (Tree)

variable {B : SortContext sig} {n m j k : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x : Fin n} {a : E}

/-- A certificate at a larger height can always be used at the computed
height of its syntax tree, or at any intermediate height. -/
theorem resize (g : Tree Γ s f ρ a x k) (h : height a ≤ j) : Tree Γ s f ρ a x j := by
  induction g generalizing j with
  | reg r num => exact .reg r num
  | lit num small eq => exact .lit num small eq
  | binary num eq _ _ l r =>
    rw [height] at h
    cases j with
    | zero => omega
    | succ j => exact .binary num eq (l (by omega)) (r (by omega))

theorem treeWeight (g : Tree Γ s f ρ a x k) : weight a ≤ 168+38*k := by
  induction g with
  | reg => rw [weight]; omega
  | lit _ h _ => rw [weight]; omega
  | binary _ _ _ _ l r => rw [weight]; omega

/-- Even the full 320-level allowance fits a 16384-level ceiling.
The same estimate applies under each operand binder. -/
theorem ceiling (g : Tree Γ s f ρ a x k) (hk : k ≤ 320) :
    depth (Calc.ceiling s f (bound ρ a)) ≤ 12328 :=
  (ceilingBound g).trans ((treeWeight g).trans (by omega))

theorem readBudget {k : Nat} (h : k ≤ 320) :
    2^226 + (2^228+48)*k < 2^237 := by omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.ScanSize
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanSize

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericWideValue
section



/-! # Positive comparisons at the numerical scanner's full height

The ceiling certificate travels with each operand. Only the graph of
the polynomial guard grows with the expression. The proof height is
the larger of the two child heights plus a constant at every node.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (Arg E shift Op)
open MatrixEval.Limited (bound wks top prev graph exLt cap)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Search.Reflection (valueAt)
open MP.Witness.Reach (Base)
open Trail (Fits)
open private Search.Reflection.reindex from Hub.CodeCheckSuccessor
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_comp
  from Hub.ClassCost
local notation "S" => ArithmeticPath.canonical
variable {B : SortContext sig} {n m d e : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E}

open MatrixEval.Limited (operation)

open private sameRead testBvar
  from Hub.CodeRowTrailEnter
variable {j k : Nat}

theorem Tree.value320 (A : Base Γ) (h : Tree Γ s f ρ a x k) (hk : k ≤ 320) :
    ScanValue Γ s f ρ a x (cost k) := by
  induction k generalizing B m x a with
  | zero => exact ScanValue.small (h.value A (by decide)) le_rfl
  | succ k ih =>
    cases h with
    | lit nx hj v => exact ScanValue.small (Value.literal A hj nx v) (by unfold cost;omega)
    | reg h nx =>
      obtain ⟨i,e,g⟩ := h
      exact ScanValue.small (Value.register A _ i e g nx) (by unfold cost;omega)
    | @binary y z _ u v _ o nx eq l r =>
      have small := Prepared.Comparison.Root.ScanSize.ceiling (Tree.binary nx eq l r) hk
      have left := ih (l.push x) (by omega)
      have right := ih ((r.push x).push y) (by omega)
      have v := ScanValue.fromRow o A nx eq left right small
      exact ⟨nx,v.size,pad v.guard (by unfold cost;omega),v.body.pad (by unfold cost;omega)⟩

theorem ScanValue.equal (l : ScanValue Γ s f ρ a x d)
    (r : ScanValue Γ s.bind (Fin.cases x f) (wks ρ) b y e)
    (E : AddSeed.Env Γ) (eq : Pf Γ (.eq x y) 48) :
    Fits Γ (test s f (MatrixEval.Limited.compareAt ρ a b false))
      (max 512 (max d e)+168) := by
  have t : Fits Γ (test s.bind.bind (Fin.cases y (Fin.cases x f))
      (.equal prev top)) 84 := by
    rw [MatrixEval.Limited.prev,MatrixEval.Limited.top,testBvar]
    exact sameRead E eq
  exact (l.into (r.into t)).pad (by omega)

theorem ScanValue.less (l : ScanValue Γ s f ρ a x d)
    (r : ScanValue Γ s.bind (Fin.cases x f) (wks ρ) b y e)
    (A : Base Γ) (lt : Pf Γ (.mem x y) 48) :
    Fits Γ (test s f (MatrixEval.Limited.compareAt ρ a b true))
      (max (2^220) (max d e)+168) := by
  have t : Fits Γ (test s.bind.bind (Fin.cases y (Fin.cases x f))
      (RawEndpoint.lt prev top)) (2^220) := by
    rw [test,MatrixEval.Limited.prev,MatrixEval.Limited.top,Probe.less,ltAtMap]
    exact Trail.done ((ltFrom A.facts l.num r.num lt).enlarge (by decide) le_rfl)
  exact (l.into (r.into t)).pad (by omega)

variable {t : Trail.Stage B m}

theorem Tree.checkEq320 (A : Base Γ) (l : Tree Γ t.slots f t.reg a x j)
    (r : Tree Γ t.slots f t.reg b y k) (u : Pf Γ (.eq x y) 48)
    (hj : j ≤ 320) (hk : k ≤ 320) :
    Fits Γ (t.view f (.eq a b)) (2^230) := by
  have c := (l.value320 A hj).equal ((r.push x).value320 A hk) A.facts.data.basis.env u
  change Fits Γ (test t.slots f (MatrixEval.Limited.compareAt t.reg a b false)) _
  exact c.pad (by unfold cost;omega)

theorem Tree.checkLt320 (A : Base Γ) (l : Tree Γ t.slots f t.reg a x j)
    (r : Tree Γ t.slots f t.reg b y k) (u : Pf Γ (.mem x y) 48)
    (hj : j ≤ 320) (hk : k ≤ 320) :
    Fits Γ (t.view f (.lt a b)) (2^230) := by
  have c := (l.value320 A hj).less ((r.push x).value320 A hk) A u
  change Fits Γ (test t.slots f (MatrixEval.Limited.compareAt t.reg a b true)) _
  exact c.pad (by unfold cost;omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericWideValue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericWideRow
section




/-! # Writing an arithmetic table row for the numerical scanner

The three pairings forming the address cost three levels. The modulus,
quotient product and final successor use another five. Thus a height-320
certificate accepts inputs of height 312 even under the new register.
The common unit, quotient witness and table length checks are reused.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open AddSeed (Pf pad get extra)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (E P)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Alignment (Address)
open private Line.rename_num Line.rename_comp
  from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {C : SortContext sig} {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage C m} {f : Fin m → Fin n}
  {x y z a r i h w v M q l L c b u s B o : Fin n} {Q : HF.Formula n}
  {α β γ : E}

open MatrixEval.Table (one times)
open Row.Rejection.Flag (outputGuard rightGuard)
open private append from Hub.CodeRowLogicSpecialKind
open private smallQuotient from Hub.CodeRowLogicSpecialKind

private theorem wideAtProduct (A : Base Γ)
    (rc : Register t f 3 c) (rm : Register t f 4 M) (rq : Register t f 11 q)
    (nc : Pf Γ (number c) 512) (nM : Pf Γ (number M) 512) (nq : Pf Γ (number q) 0)
    (ix : Tree Γ t.slots f t.reg α i 315) (m : Mod Γ M i s u B)
    (prod : Pf Γ (prodF q B v) 0) (steps : Steps Γ o i s u B v c) :
    Fits Γ (t.view f (productTest α)) (2^230+512) := by
  let X := [number s,number u,number B,number v]
  let Δ := X ++ Γ
  have e : Force.extend id Γ Δ :=
    fun p h => List.mem_append_right _ (Force.sameContext Γ p h)
  have num (k : Fin 4) : Pf Δ (X.get k) 512 :=
    get (List.mem_append_left _ (List.get_mem X k))
  have unit {j : Nat} : Tree Δ t.slots f t.reg one o j :=
    .lit (append e steps.num) (by decide) (append e steps.one)
  have z : Tree Δ t.slots f t.reg
      (MatrixEval.Table.plus (times (.var 11) (MatrixEval.Table.plus
        (times (.var 4) (MatrixEval.Table.plus α one)) one)) one) c 320 := by
    exact Tree.add (x:=v) (y:=o) (append e nc) (append e steps.last)
      (Tree.mul (x:=q) (y:=B) (num 3) (pad (append e prod) (by decide))
        (.reg rq (pad (append e nq) (by decide)))
        (Tree.add (x:=u) (y:=o) (num 2) (append e steps.next)
          (Tree.mul (x:=M) (y:=s) (num 1) (pad (append e m.product) (by decide))
            (.reg rm (append e nM))
            (Tree.add (x:=i) (y:=o) (num 0) (append e steps.first) (ix.map e) unit)) unit)) unit
  intro size
  have out := Tree.checkEq320 (t:=t) (j:=0) (A.map e) (.reg rc (append e nc)) z
    (pad ((A.map e).facts.data.basis.env.refl c) (by decide)) (by decide) (by decide) size
  have p := m.product.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have r := prod.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  refine Strong.pad (out.supplyAll (e:=512) le_rfl ?_) (by decide)
  simp only [Δ,X,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨rightGuard p,outputGuard p,rightGuard r,outputGuard r,fun _ h => Strong.get h⟩

private theorem wideProduct (A : Base Γ)
    (rc : Register t f 3 c) (rm : Register t f 4 M) (rq : Register t f 11 q)
    (nc : Pf Γ (number c) 512) (nM : Pf Γ (number M) 512) (nq : Pf Γ (number q) 0)
    (ix : Tree Γ t.slots f t.reg α i 315) (m : Mod Γ M i s u B)
    (sc : Pf Γ (successor v c) 0) (prod : Pf Γ (prodF q B v) 0) :
    Fits Γ (t.view f (productTest α)) (2^230+10512) := by
  intro sz
  refine withSteps (d:=2^230+512) A m sc prod sz ?_
  intro r Δ g e o steps
  have p := wideAtProduct (A.map e) (rc.map g) (rm.map g) (rq.map g)
    (Values.num e nc) (Values.num e nM) (Values.num e nq)
    (ix.map e) (m.map e) (Unpair.prodMap e prod) steps
  rw [Stage.view,Line.rename_comp]
  exact p (by rw [Stage.view,depth_rename] at sz ⊢; exact sz)

private theorem wideActual (A : Base Γ) (lim : t.Limit f L)
    (rl : Register t f 2 l) (rc : Register t f 3 c) (rm : Register t f 4 M)
    (nl : Pf Γ (number l) 512) (nM : Pf Γ (number M) 512)
    (nc : Pf Γ (number c) 512) (nL : Pf Γ (number L) 512)
    (cl : Pf Γ (.mem c L) 0) (sc : Pf Γ (successor v c) 0)
    (ix : Tree Γ t.slots f t.reg (addressExpr j α β γ) i 315)
    (fresh : avoids 11 (addressExpr j α β γ))
    (m : Mod Γ M i s u B) (il : Pf Γ (.mem i l) 0)
    (nq : Pf Γ (number q) 0) (qc : Pf Γ (.mem q c) 0) (prod : Pf Γ (prodF q B v) 0) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ)) (2^230+11000) := by
  have l := Tree.checkLt320 (t:=t) (k:=0) A ix (.reg rl nl) (pad il (by decide))
    (by decide) (by decide)
  have rq : Register (t.push 11) (Fin.cases q f) 11 q := ⟨.here,rfl,rfl⟩
  have p := wideProduct A (rc.push q (by decide)) (rm.push q (by decide)) rq nc nM nq
    (ix.install q fresh) m sc prod
  have h := Stage.pick (j:=11) (p:=productTest (addressExpr j α β γ)) lim
    (smallQuotient A nq nc nL qc cl) p
  exact (Stage.both l h).pad (by decide)

theorem write320 (A : Base Γ) (lim : t.Limit f L)
    (rl : Register t f 2 l) (rc : Register t f 3 c) (rm : Register t f 4 M)
    (nl : Pf Γ (number l) 512) (nM : Pf Γ (number M) 512)
    (nc : Pf Γ (number c) 512) (nL : Pf Γ (number L) 512)
    (cl : Pf Γ (.mem c L) 0) (sc : Pf Γ (successor v c) 0) (tag : j ≤ 31)
    (az : Tree Γ t.slots f t.reg α z 312) (aa : Tree Γ t.slots f t.reg β a 312)
    (ab : Tree Γ t.slots f t.reg γ b 312)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (addr : Address Γ j i z a b h r w)
    (m : Mod Γ M i s u B) (il : Pf Γ (.mem i l) 0) (div : Strong.Pf Γ (Div B v) d) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ)) (max d (2^230 + 2^226) + 2^224) := by
  intro sz
  refine Strong.pad (Alignment.withQuotient (d:=2^230+41000) A m sc div sz ?_) (by omega)
  intro r Δ g ext q nq qc prod
  rw [Stage.view,Line.rename_comp]
  have small : depth (t.view (g ∘ f) (MatrixEval.Table.row j α β γ)) ≤ 2^245 := by
    rw [Stage.view,depth_rename] at sz ⊢
    exact sz
  have h := A.map ext
  refine withAddress (t:=t) (d:=2^230+11000) h tag
    (az.map ext) (aa.map ext) (ab.map ext) (addr.map ext) ?_
  intro Θ e ix
  have a := Force.comp ext e
  have fresh : avoids 11 (addressExpr j α β γ) := ⟨trivial,fz,fa,fb⟩
  exact wideActual (A.map a) (lim.map g) (rl.map g) (rc.map g) (rm.map g)
    (Values.num a nl) (Values.num a nM) (Values.num a nc) (Values.num a nL)
    (Values.carry a cl) (Values.succMap a sc) ix fresh (m.map a) (Values.carry a il)
    (Values.num e nq) (Values.carry e qc) (Unpair.prodMap e prod) small

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter

namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Item1SchemaChallenge (sig)
open Row.Rejection.Probe
open Row.Rejection.Probe.Logic.Special
open Row.Rejection.Flag (Register)
open Row.Rejection.Trail (Fits Stage)
open Row.MP.Witness.Reach (Base)
open Row.MP.Witness.Reach.Pure (Mod)
open Calc (Tree avoids)
open Alignment (Address)
open MatrixEval (E)
variable {C : SortContext sig} {n m j d : Nat} {Γ : List (HF.Formula n)}
  {t : Stage C m} {f : Fin m → Fin n} {P : HF.Formula 5} {σ : Fin 4 → Fin n}
  {z a r i h w v M l L c b u s B R : Fin n} {α β γ : E}

theorem Sheet.writeRow320 (sheet : Sheet Γ P σ R l M c v) (A : Base Γ) (lim : t.Limit f L)
    (rl : Register t f 2 l) (rc : Register t f 3 c) (rm : Register t f 4 M)
    (nL : AddSeed.Pf Γ (number L) 512) (cl : AddSeed.Pf Γ (.mem c L) 0)
    (az : Tree Γ t.slots f t.reg α z 312)
    (aa : Tree Γ t.slots f t.reg β a 312) (ab : Tree Γ t.slots f t.reg γ b 312)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ) (tag : j ≤ 31)
    (addr : Address Γ j i z a b h r w) (md : Mod Γ M i s u B)
    (il : AddSeed.Pf Γ (.mem i l) 0) (src : Strong.Pf Γ (Strong.test P σ i) d) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ)) (max d (2^230 + 2^226) + 2^224 + 100) :=
  (Counter.write320 A lim rl rc rm (AddSeed.pad sheet.nl (by decide))
    (AddSeed.pad sheet.nm (by decide)) (AddSeed.pad sheet.nc (by decide)) nL cl sheet.step
    tag az aa ab fz fa fb addr md il (sheet.packed.write md il src)).pad (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericWideRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastLogic
section



/-! # Bounded predicates used by the scan tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open GuardRewrite (neg)
variable {n : Nat}

def someIn (x : Fin n) (p : HF.Formula (n+1)) :=
  ex (andF (.mem 0 x.succ) p)

def refuteAll (x : Fin n) (p : HF.Formula (n+1)) :=
  neg (.all (.imp (.mem 0 x.succ) (neg p)))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least

namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 CodeInduction
open GraphKit (depth)
open Strong (K get)
open GuardRewrite (Bi)
variable {n d e : Nat} {Γ : List (HF.Formula n)}

/-- Composition of membership tests within the chosen proof rank. -/
theorem chain {A B C : HF.Formula n} (sa : depth A ≤ 2^245) (sb : depth B ≤ 2^245)
    (sc : depth C ≤ 2^245) (a : Bi Γ A B K d) (b : Bi Γ B C K e) :
    Bi Γ A C K (max d e+4) := by
  have ab : price (A.imp B) ≤ K := by rw [price,depth]; unfold K; omega
  have ba : price (B.imp A) ≤ K := by rw [price,depth]; unfold K; omega
  have bc : price (B.imp C) ≤ K := by rw [price,depth]; unfold K; omega
  have cb : price (C.imp B) ≤ K := by rw [price,depth]; unfold K; omega
  apply Bi.ofProofs
  · have p := (a.push A).use (get (d:=0) List.mem_cons_self) ab
    have q := (b.push A).use p bc
    exact q.impI.enlarge (max_le le_rfl (by rw [price,depth]; unfold K; omega)) (by omega)
  · have p := (b.symm.push C).use (get (d:=0) List.mem_cons_self) cb
    have q := (a.symm.push C).use p ba
    exact q.impI.enlarge (max_le le_rfl (by rw [price,depth]; unfold K; omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Gate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastLogic
