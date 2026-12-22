import Hub.CodeJointGraphCheck
import Hub.CodePermutationIndex
import Hub.CodeJointReverseRows
import Hub.CodePermutationStep
import Hub.CodeJointSymmetryLiftGraph
import Hub.ForcingJointLift
import Hub.CodeJointLowCut
import Hub.CodeRowTheory
import Hub.CodeJointProjectedRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierRow
section



/-! # Reading a prescribed row through a condition permutation

Open the forward half of the graph's covering law. A source row rules out
the non-row disjunct. Comparing two decompositions of that row identifies
all four input fields, so the surviving witness gives the image row, the
index swap, and the recursive graph edge on the original antecedent.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in relationF dep_relation stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done raw renRaw depthRaw)
open Q5Bounds.Choice.SetForcing.Term (consistentF rowF)
open Decide
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b C D F G M S g x x' y y' : Fin n}

open private matchesRow matchesDepth from Hub.CodePermutationIndex
variable {p q w v a i τ j z t l r u : Fin n} {Q P : HF.Formula n}

private def rest (F S v τ i y a j z : Fin n) :=
  andF (rowF v τ j y z) (andF (swap S τ i j) (entry F a z))

private theorem restDepth (F S v τ i y a j z : Fin n) :
    depth (rest F S v τ i y a j z) ≤ 90 := by
  simp only [rest,depth_and,rowDepth,Switch.swapDepth,entryDepth]; decide

private theorem reindex (E : EqEnv Γ)
    (tt : Pf Γ (.eq t τ) 2048) (ii : Pf Γ (.eq l i) 2048)
    (yy : Pf Γ (.eq r y) 2048) (aa : Pf Γ (.eq u a) 2048)
    (h : Pf Γ (rowMatch F S w v t l r u j z) 0) :
    Pf Γ (rest F S v τ i y a j z) 16000 := by
  have a0 := Hit.mk h ((rowMatchDepth ..).le.trans (by decide))
  have a1 : Pf Γ (rowF v τ j y z) (max 2048 48 + 12200) :=
    changeTwo E (rowF (2 : Fin 5) 0 3 1 4) (by rw [rowDepth]; decide)
      (three v j z) tt yy a0.right.left.pf
  have a2 : Pf Γ (swap S τ i j) (max 2048 72 + 12200) :=
    changeTwo E (swap (2 : Fin 4) 0 1 3) (by rw [Switch.swapDepth]; decide)
      (two S j) tt ii a0.right.right.left.pf
  have a3 : Pf Γ (entry F a z) (max 2048 72 + 12200) :=
    changeFirst E (entry (1 : Fin 3) 0 2) (by rw [entryDepth]; decide)
      (two F z) aa a0.right.right.right.pf
  exact pad (a1.andI (a2.andI a3 (by
    simp only [price,depth_and,Switch.swapDepth,entryDepth]; decide))
    (by simp only [price,depth_and,rowDepth,Switch.swapDepth,entryDepth]; decide)) (by decide)

private theorem align (E : EqEnv Γ) (row : Pf Γ (rowF w τ i y a) 24)
    (h : Pf Γ (rowMatch F S w v t l r u j z) 0) :
    Pf Γ (rest F S v τ i y a j z) 17000 := by
  have a0 := Hit.mk h ((rowMatchDepth ..).le.trans (by decide))
  refine pad (openRow (Q:=rest F S v τ i y a j z) a0.left.pf
    ((restDepth ..).trans (by decide)) (e:=16500) ?_) (by decide)
  intro m Δ f c p q old
  have row' : Pf Δ (rowF (f w) (f τ) (f i) (f y) (f a)) 24 := carry c row
  refine pad (openRow (Q:=rest (f F) (f S) (f v) (f τ) (f i) (f y) (f a) (f j) (f z))
    row' ((restDepth ..).trans (by decide)) (e:=16000) ?_) (by decide)
  intro k Ξ g c' p' q' src
  have ext := comp c c'
  have E' := E.map ext
  obtain ⟨tt,ii,yy,aa⟩ := (old.map c').compare src E'
  exact reindex (F:=g (f F)) (S:=g (f S)) (v:=g (f v)) (w:=g (f w))
    (j:=g (f j)) (z:=g (f z)) E' tt ii yy aa (carry ext h)

private theorem matched (r : Pf Γ (member .condition F S w v) 24)
    (row : Pf Γ (rowF w τ i y a) 24) : Pf Γ (matchesRow F S w v) 256 := by
  let N := (matchesRow F S w v).imp .bot
  have t : Pf Γ (orF (matchesRow F S w v) (andF (.eq w v) ((isRow w).imp .bot))) 24 := r
  have k := ap (extra N t) (get (d:=0) List.mem_cons_self)
  have a0 := k.right (by simp only [price,depth_and,depth,isRowDepth]; decide)
  have bad := ap a0 (extra N (rowImpl row))
  apply bad.impI.classical.enlarge
  · simp only [N,price,depth,matchesDepth]; decide
  · decide

private theorem openRows {A : HF.Formula (n+6)} (h : Pf Γ (ex (ex (ex (ex (ex (ex A)))))) d)
    (ha : depth A ≤ 1000) (hq : depth Q ≤ 4000)
    (body : ∀ {Δ : List (HF.Formula (n+6))}, Force.extend up6 Γ Δ →
      Pf Δ A 0 → Pf Δ (rename up6 Q) e) :
    Pf Γ Q (max d e+288) := by
  refine pad (openPair (Q:=Q) h (by simp only [depth_ex]; omega) hq (e:=e+192) ?_) (by omega)
  intro Θ i p
  refine pad (openPair (Q:=rename (Fin.succ ∘ Fin.succ) Q) p
    (by simp only [depth_ex]; omega) (by rw [depth_rename]; omega) (e:=e+96) ?_) (by omega)
  intro Ξ k b
  rw [Line.rename_comp]
  refine pad (openPair (Q:=rename up4 Q) b (ha.trans (by decide))
    (by rw [depth_rename]; omega) (e:=e) ?_) (by omega)
  intro Λ l u
  rw [Line.rename_comp]
  exact body (comp i (comp k l)) u

private theorem put (h : Pf Γ P d) (s : depth P ≤ 430) (q : depth Q ≤ 4000)
    (body : Pf (P :: Γ) Q e) : Pf Γ Q (max d e+3) := by
  apply (h.cut body).enlarge _ (by omega)
  simp only [price,depth,K]; omega

private theorem release (mem : Pf Γ (.mem v p) 24)
    (h : Pf Γ (rest F S v τ i y a j z) 17000) (s : depth Q ≤ 4000)
    (body : ∀ {Δ}, Force.extend id Γ Δ → Pf Δ (.mem v p) 0 →
      Pf Δ (rowF v τ j y z) 0 → Pf Δ (swap S τ i j) 0 → Pf Δ (entry F a z) 0 → Pf Δ Q d) :
    Pf Γ Q (max d 20000+20) := by
  have t := Hit.mk h ((restDepth ..).trans (by decide))
  let A := HF.Formula.mem v p
  let B := rowF v τ j y z
  let C := swap S τ i j
  let D := entry F a z
  have ext := comp (plusHyp Γ A) (comp (plusHyp (A::Γ) B)
    (comp (plusHyp (B::A::Γ) C) (plusHyp (C::B::A::Γ) D)))
  have b := body ext (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have c := put (extra C (extra B (extra A t.right.right.pf)))
    (by rw [entryDepth]; decide) s b
  have e := put (extra B (extra A t.right.left.pf)) (by rw [Switch.swapDepth]; decide) s c
  have g := put (extra A t.left.pf) (by rw [rowDepth]; decide) s e
  exact pad (put mem (of_decide_eq_true rfl) s g) (by omega)

theorem byRow (E : EqEnv Γ) (h : Pf Γ (graph .condition F M S) 0)
    (u : Pf Γ (entry F q p) 512) (mem : Pf Γ (.mem w q) 24)
    (row : Pf Γ (rowF w τ i y a) 24) (s : depth Q ≤ 4000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v j a', Pf Δ (.mem v (f p)) 0 → Pf Δ (rowF v (f τ) j (f y) a') 0 →
        Pf Δ (swap (f S) (f τ) (f i) j) 0 → Pf Δ (entry (f F) (f a) a') 0 →
        Pf Δ (rename f Q) d) : Pf Γ Q (max d (2^150)+1000) := by
  have k := forward (readCovers E h u) (pad mem (by decide))
  have small : depth (andF (HF.Formula.mem 0 p.succ)
      (member .condition F.succ S.succ w.succ 0)) ≤ 430 := by
    have t := depMember .condition F.succ S.succ w.succ 0
    simp only [depth_and,depth]; omega
  refine pad (openAt k (small.trans (by decide)) (s.trans (by decide))
    (e:=max d 20000+400) ?_) (by omega)
  intro Δ l obj
  have v := Hit.mk obj small
  have row' : Pf Δ (rowF w.succ τ.succ i.succ y.succ a.succ) 24 := carry l row
  have t := matched v.right.pf row'
  refine pad (openRows (Q:=rename Fin.succ Q) t (by rw [rowMatchDepth]; decide)
    (by rw [depth_rename]; exact s) (e:=max d 20000+20) ?_) (by omega)
  intro Θ c m
  have r := comp l c
  have a0 := align (w:=up6 w.succ) (τ:=up6 τ.succ) (i:=up6 i.succ) (y:=up6 y.succ) (a:=up6 a.succ)
    (E.map r) (carry r row) m
  rw [Line.rename_comp]
  refine release (p:=up6 p.succ) (carry c v.left.pf) a0 (by rw [depth_rename]; exact s) ?_
  intro Ξ k mem' row'' swap' edge
  have l' := comp r k
  exact body (f:=id ∘ (up6 ∘ Fin.succ)) (Δ:=Ξ) l' (up6 0) 1 0 mem' row'' swap' edge

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationDiagonal
section



/-! # The low diagonal is a simultaneous coinduction witness for both graphs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Diagonal
open Order.Compose (Hit Goal done)
open Decide
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (fixes)

variable {L D : Fin n}

/-- Separate the diagonal from M. The only parameter is the low level L. -/
def predicate : HF.Formula 2 := ex (andF (.mem 0 2) (ordered 0 0 1))

theorem size : depth predicate ≤ 25 := by decide

def law (D M L : Fin n) := defines predicate (Fin.elim0 : Fin 0 → Fin n) M L D

theorem mapLaw (i : Force.extend f Γ Δ) (h : Pf Γ (law D M L) 0) :
    Pf Δ (law (f D) (f M) (f L)) 0 := by
  have a := carry i h
  rw [law,renDefines] at a
  have eq : f ∘ (Fin.elim0 : Fin 0 → Fin n) = (Fin.elim0 : Fin 0 → Fin m) :=
    funext fun t => Fin.elim0 t
  rw [eq] at a
  exact a

def SelfMatch (Γ : List (HF.Formula n)) (t : Target) (D T L : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x v, Pf Δ (.mem x (f L)) 24 → Pf Δ (.mem v x) 0 →
      Pf Δ (member t (f D) (f T) v v) (2^223)

theorem SelfMatch.map (s : SelfMatch Γ t D T L) (i : Force.extend f Γ Δ) :
    SelfMatch Δ t (f D) (f T) (f L) := fun j => s (comp i j)

theorem both (s : SelfMatch Γ t D T L) (l : Pf Γ (.mem x L) 24) :
    Pf Γ (covers t D T x x) (2^223+108) := by
  have i := Order.added (.mem 0 x.succ) Γ
  have h := s i x.succ 0 (carry i l) (get List.mem_cons_self)
  have a : Goal Γ (covers t D T x x) (2^223+108) := by
    unfold covers
    refine Goal.leftRight (d:=2^223+84) (e:=2^223+84) ?_ ?_
    all_goals
      apply Goal.all
      apply Goal.imp
      apply Goal.witness 0
      simp only [Line.rename_and,rename,renMember]
      have a : Pf (.mem 0 x.succ :: Γ.map (rename Fin.succ)) (.mem 0 x.succ) 0 :=
        get List.mem_cons_self
      exact ((done a).leftRight (done h)).raise (by decide)
  exact a ((depCovers ..).trans (by decide))

theorem atCodeOf (h : Pf Γ (law D M L) 0) (z : Fin n) :
    Hit Γ (iffF (.mem z D) (andF (.mem z M)
      (ex (andF (.mem 0 L.succ) (ordered 0 0 z.succ))))) 2 :=
  ⟨atPoint (size.trans (by decide)) h z,of_decide_eq_true rfl⟩

private theorem endPoint (s : SelfMatch Γ t D T L) (low : Pf Γ (sub L M) 0)
    (l : Pf Γ (.mem x L) 24) (o : Pf Γ (ordered x x z) 24) :
    Goal Γ (admits t D M T z) (2^223+240) := by
  have m := ap (subAt low x) l
  unfold admits
  apply Goal.witness x
  rw [Line.rename_ex]
  apply Goal.witness x
  rw [renEnds,renEnds]
  exact ((done o).leftRight ((done m).leftRight ((done m).leftRight (done (both s l))))).raise
    (by decide)

theorem shiftAdmits (f : Fin n → Fin m) :
    rename f (admits t D M T z) = admits t (f D) (f M) (f T) (f z) := by
  unfold admits
  rw [Line.rename_ex,Line.rename_ex,renEnds]
  rfl

theorem admitsDiag (s : SelfMatch Γ t D T L) (low : Pf Γ (sub L M) 0)
    (h : Pf Γ (law D M L) 0) (j : Pf Γ (.mem z D) 0) :
    Goal Γ (andF (.mem z M) (admits t D M T z)) (2^223+312) := by
  have a := (atCodeOf h z).left.ap j
  have v : Goal Γ (admits t D M T z) (2^223+288) := by
    refine (a.right.elim (p:=admits t D M T z) (e:=2^223+240) ?_).raise (by decide)
    have i := Order.added (andF (.mem 0 L.succ) (ordered 0 0 z.succ)) Γ
    rw [shiftAdmits]
    have k := carry i low
    rw [renSub] at k
    exact endPoint (x:=0) (z:=z.succ) (s.map i) k a.right.opened.left.pf a.right.opened.right.pf
  exact ((done a.left.pf).leftRight v).raise (by decide)

theorem contained (s : SelfMatch Γ t D T L) (low : Pf Γ (sub L M) 0)
    (h : Pf Γ (law D M L) 0) (g : Pf Γ (graph t G M T) 0) :
    Pf Γ (sub D G) (2^223+319) := by
  refine pad (coinduct (P:=operator t) (σ:=two M T) (M:=M) (G:=D) (J:=G)
    (d:=0) (e:=2^223+318) (small t) g ?_) (by decide)
  have r : depth (post (operator t) (two M T) M D) ≤ 430 := by
    have l : depth (operator t) + 5 ≤ 430 := by
      have v := depEnds t (3 : Fin 6) 4 5 2 1 0
      unfold operator admits
      rw [depth_ex,depth_ex]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right v _) _) _) (by decide)
    rw [depPost]; exact l
  suffices a : Goal Γ (post (operator t) (two M T) M D) (2^223+318) from a r
  unfold post
  apply Goal.all
  apply Goal.imp
  have i := Order.added (.mem 0 D.succ) Γ
  have k := carry i low
  rw [renSub] at k
  have w : lift (two M T) = two M.succ T.succ := SetArithmetic.two_map Fin.succ M T
  rw [w]
  rw [atSlots]
  exact admitsDiag (s.map i) (L:=L.succ) k (mapLaw i h) (get List.mem_cons_self)

/-- Every code of a low diagonal pair belongs to the separated set D,
provided ordered pairs are closed in the high level. -/
theorem codeMem (h : Pf Γ (law D M L) 0) (low : Pf Γ (sub L M) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0)
    (l : Pf Γ (.mem x L) 0) (o : Pf Γ (ordered x x z) 0) :
    Pf Γ (.mem z D) 13275 := by
  have m := pad (ap (subAt low x) l) (show _ ≤ 13248 by decide)
  have p := Reverse.pairClosureAt pair o m m
  have q : Goal Γ (ex (andF (.mem 0 L.succ) (ordered 0 0 z.succ))) 36 := by
    apply Goal.witness x
    rw [Line.rename_and,Graph.orderedEq]
    exact (done l).leftRight (done o)
  exact ((atCodeOf h z).right.ap ((done p).leftRight q (of_decide_eq_true rfl))).pf

theorem fixedEntry (h : Pf Γ (law D M L) 0) (low : Pf Γ (sub L M) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (subgraph : Pf Γ (sub D G) (2^223+319)) (l : Pf Γ (.mem x L) 0) :
    Pf Γ (entry G x x) (2^223+406) := by
  refine openAt (Q:=entry G x x) (e:=2^223+358) (Order.makePairs pairs x x)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ i o
  have lo := carry i low
  have su := carry i subgraph
  rw [renSub] at lo su
  have k := codeMem (x:=x.succ) (z:=0) (mapLaw i h) lo (carry i pair) (carry i l) o
  rw [Graph.entryEq]
  exact Graph.entryIntro o (ap (subAt su 0) k)

/-- The same local check implies the literal fixedness sentence for
either action, including raw sets which fail the row or pair test. -/
theorem fixed (s : SelfMatch Γ t D T L) (low : Pf Γ (sub L M) 0)
    (h : Pf Γ (law D M L) 0) (g : Pf Γ (graph t G M T) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ) :
    Pf Γ (fixes G L) (2^223+412) := by
  have i := Order.added (.mem 0 L.succ) Γ
  have lo := carry i low
  have su := carry i (contained s low h g)
  rw [renSub] at lo su
  have q := fixedEntry (x:=0) (mapLaw i h) lo (carry i pair) (Graph.carryPair i pairs) su
    (get List.mem_cons_self)
  exact (done q).imp.all (of_decide_eq_true rfl)

theorem fixedSize (F H L : Fin n) : depth (andF (fixes F L) (fixes H L)) ≤ 100 := by
  simp only [depth_and,fixes,depth,entryDepth]; decide

/-- A single Separation suffices for the two actions. The name check
may use the resulting fixedness of the condition graph at height zero. -/
theorem joint {F H S : Fin n}
    (sep : Order.closed n (PathSeparate.sepF predicate) ∈ Γ)
    (low : Pf Γ (sub L M) 0) (pair : Pf Γ (Reverse.pairClosure M) 0)
    (pairs : Order.pairLaw n ∈ Γ)
    (c : Pf Γ (graph .condition F M S) 0) (h : Pf Γ (graph .name H M F) 0)
    (rows : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ D, Pf Δ (law D (f M) (f L)) 0 →
      SelfMatch Δ .condition D (f S) (f L))
    (tags : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ D, Pf Δ (law D (f M) (f L)) 0 →
      Pf Δ (fixes (f F) (f L)) 0 → SelfMatch Δ .name D (f F) (f L)) :
    Pf Γ (andF (fixes F L) (fixes H L)) (2^223+487) := by
  have a := separate (k:=0) (P:=predicate) (by decide)
    (size.trans (by decide)) sep Fin.elim0 M L
  refine openAt (Q:=andF (fixes F L) (fixes H L)) (e:=2^223+439) a ?_ ((fixedSize ..).trans (by decide)) ?_
  · rw [depDefines]
    have := size
    omega
  intro Θ i o
  have eq : lift (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 := funext fun j => Fin.elim0 j
  rw [eq] at o
  have k := carry i low
  rw [renSub] at k
  have j := Force.addContext Θ (fixes F.succ L.succ)
  have r := fixed (rows i 0 o) k o (carryGraph i c) (carry i pair) (Graph.carryPair i pairs)
  have v := comp i j
  have l := carry v low
  rw [renSub] at l
  have g := mapLaw j o
  have u := fixed (tags v 0 g (get List.mem_cons_self)) l g
    (carryGraph v h) (carry v pair) (Graph.carryPair v pairs)
  rw [Line.rename_and]
  change Pf Θ (andF (fixes F.succ L.succ) (fixes H.succ L.succ)) _
  have vh := cite (Q:=fixes H.succ L.succ) r (of_decide_eq_true rfl) (of_decide_eq_true rfl) u
  exact (done r).leftRight (done vh) ((fixedSize ..).trans (by decide))

end Diagonal
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationDiagonal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDiagonalEntry
section


/-! # Entry of a low diagonal pair at the chosen code -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Diagonal
open Decide

variable {L D : Fin n}

theorem selfEntry (h : Pf Γ (law D M L) 0) (low : Pf Γ (sub L M) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (l : Pf Γ (.mem x L) 0) : Pf Γ (entry D x x) 13400 := by
  refine pad (openAt (Q:=entry D x x) (e:=13311) (Order.makePairs pairs x x)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ i o
  have lo := carry i low
  rw [renSub] at lo
  have k := codeMem (x:=x.succ) (z:=0) (mapLaw i h) lo (carry i pair) (carry i l) o
  rw [Graph.entryEq]
  exact Graph.entryIntro o k

end Diagonal
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDiagonalEntry

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDiagonalRowIntro
section



/-! # Matching a condition row on the low diagonal

For a member v of x ∈ L, descend one edge to v ∈ L. If v is the
row ((τ,i),(y,a)), descend twice through ordered pairs. This puts
τ and a in L independently of the types of the four components.
The coordinate now has a level witness, so the exclusion of low
incidents supplies the self-swap of i. At the recursive argument
use the diagonal entry D(a,a).

The two rows in the positive match are the very same row. Introduce
the six witnesses τ,i,y,a,i,a using the established row ordering.
The four source witnesses can then be discharged. In the other
branch use reflexivity with the failed row test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf get ap pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open Q5Bounds.Choice.SetForcing.Term (rowF)
open Decide

namespace Diagonal
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {M L c S D x v τ i y a : Fin n}

open private Reverse.repack from Hub.CodeJointReverseRows

def rowImage (D S v : Fin n) :=
  ex (ex (ex (ex (ex (ex (rowMatch (up6 D) (up6 S) (up6 v) (up6 v) 5 4 3 2 1 0))))))

theorem rowImageDepth (D S v : Fin n) : depth (rowImage D S v) = 66 := by
  simp only [rowImage,depth_ex,rowMatchDepth]

theorem renRowImage (f : Fin n → Fin m) :
    rename f (rowImage D S v) = rowImage (f D) (f S) (f v) := rfl

theorem rowImageIntro (h : Pf Γ (law D M L) 0) (low : Pf Γ (sub L M) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (r : Pf Γ (rowF v τ i y a) 0) (recArg : Pf Γ (.mem a L) (2^145))
    (index : Pf Γ (swap S τ i i) (2^200)) :
    Pf Γ (rowImage D S v) (2^200+144) := by
  let P := HF.Formula.mem a L
  have e : Pf Γ (entry D a a) (2^145+3) :=
    cite recArg (of_decide_eq_true rfl) (by rw [entryDepth]; decide)
      (selfEntry (Order.extra P h) (Order.extra P low) (Order.extra P pair)
        (.tail _ pairs) (get List.mem_cons_self))
  have z : Goal Γ (rowMatch D S v v τ i y a i a) (2^200+72) :=
    (done r).leftRight ((done r).leftRight ((done index).leftRight (done e)))
  exact Reverse.repack (z ((rowMatchDepth ..).le.trans (by decide)))

end Diagonal

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDiagonalRowIntro

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDiagonalNameLevel
section



/-! # Components at the low level and the fixed alternative -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Diagonal
open Order.Compose (Hit Goal done)
open Decide
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (fixes)
variable {c L D F : Fin n}

/-- Literal transitivity for the chosen L. Convert to the level formula,
descend one member, then return to this same witness of the level. -/
theorem down (a : CheckRank.Frame Γ c L) (i : Pf Γ (.mem x L) d)
    (j : Pf Γ (.mem y x) e) : Pf Γ (.mem y L) (max (max d e) (2^100)+1600) := by
  have o := Order.Compose.ordOfReg a.reg
  have h := NameChild.down a.ground o (Order.Compose.inOfMem a.lev i) j
  exact pad (Order.Compose.memOfIn (a.ground.uniformAt o) a.lev h) (by omega)

/-- In a Kuratowski pair, both components lie in its doubleton member.
Opening that member and descending twice works at every low level. -/
theorem components (a : CheckRank.Frame Γ c L) (i : Pf Γ (.mem v L) d)
    (o : Pf Γ (ordered u p v) e) :
    Pf Γ (.mem u L) (max (max d e) (2^100)+3400) ∧
    Pf Γ (.mem p L) (max (max d e) (2^100)+3400) := by
  constructor
  · refine pad (byParts (Q:=.mem u L) (e:=max d (2^100)+3200) o
      (of_decide_eq_true rfl) ?_) (by omega)
    intro m Δ f j r s h
    have k := a.map j
    have E := k.ground.equality
    have b := down k (carry j i) (E.rightMem h.outer)
    exact pad (down k b (E.leftMem h.both)) (by omega)
  · refine pad (byParts (Q:=.mem p L) (e:=max d (2^100)+3200) o
      (of_decide_eq_true rfl) ?_) (by omega)
    intro m Δ f j r s h
    have k := a.map j
    have E := k.ground.equality
    have b := down k (carry j i) (E.rightMem h.outer)
    exact pad (down k b (E.rightMem h.both)) (by omega)

/-- For a self-match, the negative shape test gives the fallback
alternative by reflexivity. The caller provides only the positive case. -/
theorem shapeCases {A : HF.Formula n} (E : EqEnv Γ)
    (s : depth A ≤ 200) (r : depth (orF P (unchanged A x x)) ≤ 430)
    (a : Pf (A :: Γ) P d) : Pf Γ (orF P (unchanged A x x)) (d+100) := by
  have w : depth (orF A (Force.N A)) ≤ 430 := by
    simp only [Switch.orDepth,depth]; omega
  have h : Pf Γ (orF A (Force.N A)) 2 :=
    (get (d:=0) (Γ:=Force.N A :: Γ) List.mem_cons_self).impI.enlarge
      (max_le le_rfl (Order.fits w)) le_rfl
  have k : depth (unchanged A x x) ≤ 430 := by rw [Switch.orDepth] at r; omega
  have l : Pf (Force.N A :: Γ) (unchanged A x x) 26 :=
    ((E.push (Force.N A)).refl x).andI (get (d:=0) List.mem_cons_self) (Order.fits k)
  exact pad (Graph.casesOr (A:=A) (B:=Force.N A) (Hit.mk h w) r
    (Switch.left a r) (Switch.right l r)) (by omega)

end Diagonal
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDiagonalNameLevel

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDiagonalRows
section



/-! # Self-matches of members in the condition operator

The low index assumption applies to any syntactic row whose first
component is in the low level. In particular the component need not
already be known to be an ordinal.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf get ap pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open Q5Bounds.Choice.SetForcing.Term (rowF)
open Decide

namespace Diagonal
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {M L c S D x v τ i y a : Fin n}

open GraphKit.Orders (inLevelF)
open Order.Compose (inOfMem)

def LowIndex (Γ : List (HF.Formula n)) (c S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ τ i, Pf Δ (inLevelF τ (f c)) (2^145) → Pf Δ (swap (f S) τ i i) (2^200)

theorem LowIndex.map (s : LowIndex Γ c S) (i : Force.extend f Γ Δ) :
    LowIndex Δ (f c) (f S) := by
  intro r Θ g j τ i₀ h
  exact s (comp i j) τ i₀ h

theorem lowRowParts (A : CheckRank.Frame Γ c L)
    (mem : Pf Γ (.mem v L) (2^100+1600)) (r : Pf Γ (rowF v τ i y a) 0) :
    Pf Γ (andF (.mem τ L) (.mem a L)) (2^100+8520) := by
  refine openRow (Q:=andF (.mem τ L) (.mem a L)) (e:=2^100+8424)
    r (of_decide_eq_true rfl) ?_
  intro m Δ f z p q row
  have B := A.map z
  have t := components B (v:=f v) (carry z mem) row.root
  have u := components B t.1 row.left
  have w := components B t.2 row.right
  exact u.1.andI w.2 (of_decide_eq_true rfl)

theorem matchLowRow (A : CheckRank.Frame Γ c L)
    (low : Pf Γ (sub L M) 0) (pair : Pf Γ (Reverse.pairClosure M) 0)
    (pairs : Order.pairLaw n ∈ Γ) (fixed : LowIndex Γ c S)
    (h : Pf Γ (law D M L) 0) (mem : Pf Γ (.mem v L) (2^100+1600))
    (r : Pf Γ (rowF v τ i y a) 0) : Pf Γ (rowImage D S v) (2^200+144) := by
  have o := Hit.mk (lowRowParts A mem r) (of_decide_eq_true rfl)
  have grade := inOfMem A.lev o.left.pf
  have u := fixed (selfExtension Γ) τ i (pad grade (by decide))
  exact rowImageIntro h low pair pairs r (pad o.right.pf (by decide)) u

private theorem matchLowMember (A : CheckRank.Frame Γ c L)
    (low : Pf Γ (sub L M) 0) (pair : Pf Γ (Reverse.pairClosure M) 0)
    (pairs : Order.pairLaw n ∈ Γ) (fixed : LowIndex Γ c S) (h : Pf Γ (law D M L) 0)
    (l : Pf Γ (.mem x L) 24) (w : Pf Γ (.mem v x) 0) :
    Pf Γ (member .condition D S v v) (2^200+436) := by
  have d : Pf (isRow v :: Γ) (rowImage D S v) (2^200+336) := by
    have r : Pf (isRow v :: Γ) (isRow v) 0 := get List.mem_cons_self
    refine openFour (Q:=rowImage D S v) (e:=2^200+144)
      r (by rw [rowDepth]; decide) (by rw [rowImageDepth]; decide) ?_
    intro Δ j row
    have z := comp (plusHyp Γ (isRow v)) j
    have k := carry z low
    rw [renSub] at k
    rw [renRowImage]
    exact matchLowRow (A.map z) k (carry z pair) (Graph.carryPair z pairs)
      (LowIndex.map fixed z) (mapLaw z h) (v:=up4 v) (τ:=3) (i:=2) (y:=1) (a:=0)
      (carry z (down A l w)) row
  exact shapeCases (A:=isRow v) (P:=rowImage D S v) (x:=v) A.ground.equality
    (by rw [isRowDepth]; decide) ((depMember .condition D S v v).trans (by decide)) d

/-- The condition premise of `Diagonal.joint`, with the same level,
table and diagonal in all subsequent contexts. -/
theorem rows (A : CheckRank.Frame Γ c L) (low : Pf Γ (sub L M) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (fixed : LowIndex Γ c S) :
    ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ D, Pf Δ (law D (f M) (f L)) 0 → SelfMatch Δ .condition D (f S) (f L) := by
  intro m Δ f i D h r Θ g j x v l w
  have z := comp i j
  have k := carry z low
  rw [renSub] at k
  exact pad (matchLowMember (A.map z) k (carry z pair) (Graph.carryPair z pairs)
    (LowIndex.map fixed z) (mapLaw j h) l w) (by decide)

end Diagonal

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDiagonalRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDiagonalNameLabel
section


/-! # The condition action fixes every low label -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Diagonal
open Order.Compose (Hit Goal done)
open Decide
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (fixes)
variable {c L D F : Fin n}

private theorem pairOfTags (o : Pf Γ (doubleton u u p) 0)
    (k : Pf Γ (entry F u u) d) : Pf Γ (taggedAt F p p) (d+72) := by
  have g : Goal Γ (taggedAt F p p) (d+72) := by
    unfold taggedAt
    apply Goal.witness u (d:=d+60)
    rw [Line.rename_ex]
    apply Goal.witness u (d:=d+48)
    exact ((done o).leftRight ((done o).leftRight (done k))).raise (by omega)
  exact g ((tagAtDepth ..).le.trans (by decide))

private theorem atElement (a : CheckRank.Frame Γ c L) (m : Pf Γ (.mem p L) d)
    (f : Pf Γ (fixes F L) 0) (o : Pf Γ (doubleton u u p) 0) :
    Pf Γ (taggedAt F p p) (max d (2^100)+1800) := by
  have b := down a m (a.ground.equality.leftMem (pad o (by decide)))
  have t : Pf Γ ((HF.Formula.mem u L).imp (entry F u u)) 2 :=
    (f.allE u).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (pairOfTags o (ap t b)) (by omega)

/-- A singleton label {u} in L is preserved because u is in L and the
condition graph fixes u. All other labels take the unchanged branch. -/
theorem selfLabel (a : CheckRank.Frame Γ c L) (m : Pf Γ (.mem p L) d)
    (f : Pf Γ (fixes F L) 0) : Pf Γ (label F p p) (max d (2^100)+2000) := by
  let A := ex (doubleton 0 0 p.succ)
  refine shapeCases (A:=A) (x:=p) (P:=taggedAt F p p) (d:=max d (2^100)+1900)
    a.ground.equality (of_decide_eq_true rfl) ((labelDepth F p p).le.trans (by decide)) ?_
  have z : Pf (A :: Γ) A 0 := get List.mem_cons_self
  refine pad (openAt (Q:=taggedAt F p p) (e:=max d (2^100)+1800) z
    (of_decide_eq_true rfl) ((tagAtDepth ..).le.trans (by decide)) ?_) (by omega)
  intro Θ i o
  have j := comp (plusHyp Γ A) i
  exact atElement (u:=0) (F:=F.succ) (a.map j) (carry j m) (carry j f) o

end Diagonal
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDiagonalNameLabel

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDiagonalName
section




/-! # The low diagonal as a witness for the name operator -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Diagonal
open Order.Compose (Hit Goal done)
open Decide
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (fixes)
variable {c L D F : Fin n}

open private success depSuccess isPair from Hub.CodePermutationStep

private theorem selfOfLow (h : Pf Γ (law D M L) 0) (low : Pf Γ (sub L M) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (l : Pf Γ (.mem x L) d) : Pf Γ (entry D x x) (max d 13400+3) :=
  cite l (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (selfEntry (extra _ h) (extra _ low) (extra _ pair) (.tail _ pairs)
      (get List.mem_cons_self))

/-- The four witnesses are u,p,u,p. The recursive entry lies in D
and the singleton branch of the label test uses the condition graph F. -/
private theorem matchPair (o : Pf Γ (ordered u p v) 0) (g : Pf Γ (entry D u u) d)
    (t : Pf Γ (label F p p) e) : Pf Γ (success D F v v) (max d e+120) := by
  have z : Goal Γ (success D F v v) (max d e+120) := by
    unfold success
    apply Goal.witness u (d:=max d e+108)
    rw [Line.rename_ex]
    apply Goal.witness p (d:=max d e+96)
    rw [Line.rename_ex,Line.rename_ex]
    apply Goal.witness u (d:=max d e+84)
    rw [Line.rename_ex,Line.rename_ex,Line.rename_ex]
    apply Goal.witness p (d:=max d e+72)
    exact ((done o).leftRight ((done o).leftRight ((done g).leftRight (done t)))).raise
      (by omega)
  exact z ((depSuccess ..).le.trans (by decide))

private theorem matchOfPair (a : CheckRank.Frame Γ c L) (low : Pf Γ (sub L M) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (h : Pf Γ (law D M L) 0) (k : Pf Γ (fixes F L) 0)
    (l : Pf Γ (.mem v L) (2^100+1600)) (o : Pf Γ (ordered u p v) 0) :
    Pf Γ (success D F v v) (2^100+7200) := by
  obtain ⟨lu,lp⟩ := components a l o
  exact pad (matchPair o (selfOfLow h low pair pairs lu) (selfLabel a lp k)) (by decide)

/-- Every member of an arbitrary set in L is its own name match.
The nonpair and nonsingleton cases require no cleanliness hypothesis. -/
theorem nameSelf (a : CheckRank.Frame Γ c L) (low : Pf Γ (sub L M) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (h : Pf Γ (law D M L) 0) (k : Pf Γ (fixes F L) 0)
    (l : Pf Γ (.mem x L) 24) (m : Pf Γ (.mem v x) 0) :
    Pf Γ (member .name D F v v) (2^100+7400) := by
  have z := down a l m
  refine shapeCases (x:=v) (A:=isPair v) (P:=success D F v v) (d:=2^100+7300)
    a.ground.equality (of_decide_eq_true rfl) ((depMember .name ..).trans (by decide)) ?_
  have r : Pf (isPair v :: Γ) (isPair v) 0 := get List.mem_cons_self
  refine pad (openPair (Q:=success D F v v) (e:=2^100+7200) r
    (of_decide_eq_true rfl) ((depSuccess ..).le.trans (by decide)) ?_) (by decide)
  intro Θ j o
  have i := comp (plusHyp Γ (isPair v)) j
  have lo := carry i low
  rw [renSub] at lo
  exact matchOfPair (F:=F.succ.succ) (u:=1) (p:=0) (v:=v.succ.succ) (a.map i)
    lo (carry i pair) (Graph.carryPair i pairs) (mapLaw i h) (carry i k) (carry i z) o

/-- The tag premise of `Diagonal.joint`, under arbitrary extensions
both before and after the defining law and fixedness are introduced. -/
theorem tags (F : Fin n) (a : CheckRank.Frame Γ c L) (low : Pf Γ (sub L M) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ) :
    ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ D, Pf Δ (law D (f M) (f L)) 0 →
      Pf Δ (fixes (f F) (f L)) 0 → SelfMatch Δ .name D (f F) (f L) := by
  intro m Δ f i D h k t Θ g j x v l b
  have w := comp i j
  have lo := carry w low
  rw [renSub] at lo
  exact pad (nameSelf (F:=g (f F)) (a.map w) lo (carry w pair) (Graph.carryPair w pairs)
    (mapLaw j h) (carry j k) l b) (by decide)

end Diagonal
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDiagonalName

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeStrict
section


/-! # Equal output forbids membership between the two input keys -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K N get ap pad carry comp)
open SetArithmetic (rename two three)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit iffF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

namespace Table
variable {G H β γ q t u v l : Fin n}

open Order.Compose (Goal done)
variable {z : Fin n}

private theorem earlierDepth (G i x : Fin n) : depth (earlier G i x) ≤ 430 := by
  simp only [earlier,depth_ex,depth_and,Switch.orDepth,depth,depEntry]
  decide

private theorem earlierIntro (l : Pf Γ (.mem j k) 0) (r : Pf Γ (entry H j z) 0)
    (e : Pf Γ (.eq i z) 13527) : Pf Γ (earlier H k i) 13601 := by
  have s := Switch.right (A:=.mem i z) e (of_decide_eq_true rfl)
  have p := (done l).leftRight ((done r).leftRight (done s))
  have y : Goal Γ (ex (andF (.mem j.succ k.succ)
      (andF (entry H.succ j.succ 0) (orF (.mem i.succ 0) (.eq i.succ 0))))) 13589 :=
    Goal.witness z p
  have w : Goal Γ (earlier H k i) 13601 := Goal.witness j y
  exact w (earlierDepth ..)

theorem activeRow (p : Hit Γ (data q t τ j i β G) 0) :
    Hit Γ (andF (.mem j τ) (andF (.mem i τ)
      (andF (initial G j) (value G β j i)))) 77 := by
  have g := p.right.right.left
  have e := p.right.right.right
  exact ((g.atSlot j).atSlot i).ap e.pf

private theorem earlierFrom (E : Order.EqEnv Γ) (ext : Ext Γ)
    (law : Order.closed n equalAx ∈ Γ)
    (a : Hit Γ (data q t τ j i β G) 0) (b : Hit Γ (data q t τ k i γ H) 0)
    (l : Pf Γ (.mem j k) 0) : Pf Γ (earlier H k i) 13649 := by
  have init := (activeRow b).right.right.left
  have x : Hit Γ (ex (entry H.succ j.succ 0)) 152 := (init.atSlot j).ap l
  refine openAt (Q:=earlier H k i) (e:=13601) x.pf
    ((depEntry ..).le.trans (by decide)) ((earlierDepth ..).trans (by decide)) ?_
  intro Δ f r
  have p := a.map f
  have s := b.map f
  rw [renData] at p s
  have e := compareEntries (E.map f) (ext.map f) (f _ law)
    p.left s.left p.right.right.left.pf s.right.right.left.pf p.right.right.right.pf
    (k:=0) (pad r (by decide))
  exact earlierIntro (k:=k.succ) (carry f l) r e

theorem notEarlierKey (E : Order.EqEnv Γ) (ext : Ext Γ)
    (irr : Order.closed n noSelf ∈ Γ) (law : Order.closed n equalAx ∈ Γ)
    (a : Hit Γ (data q t τ j i β G) 0) (b : Hit Γ (data q t τ k i γ H) 0) :
    Pf Γ (N (.mem j k)) 13655 := by
  let X := HF.Formula.mem j k
  have y := earlierFrom (E.push X) (show Ext (X :: Γ) from .tail _ ext)
    (.tail _ law) (a.under X) (b.under X) (get List.mem_cons_self)
  have w := (activeRow b).right.right.right
  have e : Hit Γ (iffF (.mem i i) (orF (.mem i γ) (earlier H k i))) 151 := w.atSlot i
  have v := Switch.right (A:=.mem i γ) y e.right.assume.size
  have m := (e.right.under X).ap v
  have n : Hit Γ (.all (N (.mem 0 0))) 0 := ⟨get irr,of_decide_eq_true rfl⟩
  exact (ap (extra X (n.atSlot i).pf) m.pf).impI.enlarge (of_decide_eq_true rfl) le_rfl

end Table

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeStrict

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeAgreement
section



/-! # Agreement of all offsets using the registered ordinal comparisons -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K N get ap pad carry comp)
open SetArithmetic (rename two three)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit iffF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

namespace Table
variable {G H β γ q t u v l : Fin n}

open Order.Compose (regularAt ordOfReg ordinalDown renCoord)
open GraphKit.Orders (coordinateF)
open Order.Compose.Joint.Ordinals (Inputs)

theorem sameInput (I : Inputs Γ) (irr : Order.closed n noSelf ∈ Γ)
    (law : Order.closed n equalAx ∈ Γ) (c : Pf Γ (coordinateF τ) 0)
    (a : Hit Γ (data q t τ j i β G) 0) (b : Hit Γ (data q t τ k i γ H) 0) :
    Pf Γ (.eq j k) (2^110+56) := by
  have o := ordOfReg (regularAt c)
  have h := I.compare (pad (ordinalDown o (activeRow a).left.pf) (by decide))
    (pad (ordinalDown o (activeRow b).left.pf) (by decide))
  have x := notEarlierKey I.ground.equality I.ext irr law a b
  have y := notEarlierKey I.ground.equality I.ext irr law b a
  exact ap (ap h x) y

theorem injectiveSmall (I : Inputs Γ) (irr : Order.closed n noSelf ∈ Γ)
    (law : Order.closed n equalAx ∈ Γ) (c : Pf Γ (coordinateF τ) 9200)
    (a : Pf Γ (offset q t τ j i) 9200) (b : Pf Γ (offset q t τ k i) 9200) :
    Pf Γ (.eq j k) (2^110+9448) := by
  refine openOffsets (d:=9200+(2^110+56)) a b ?_
  intro m Δ f x β G γ H p r
  have h := carry x c
  rw [renCoord] at h
  let C := coordinateF (f τ)
  have z := I.map (comp x (Force.addContext Δ C))
  have t := sameInput z (.tail _ (x _ irr)) (.tail _ (x _ law))
    (get List.mem_cons_self) (p.under C) (r.under C)
  exact t.inlineProof h

theorem injective (I : Inputs Γ) (irr : Order.closed n noSelf ∈ Γ)
    (law : Order.closed n equalAx ∈ Γ) (c : Pf Γ (coordinateF τ) 9200)
    (a : Pf Γ (offset q t τ j i) 9200) (b : Pf Γ (offset q t τ k i) 9200) :
    Pf Γ (.eq j k) (2^198) :=
  pad (injectiveSmall I irr law c a b) (by decide)

theorem agreement (I : Inputs Γ) (irr : Order.closed n noSelf ∈ Γ)
    (law : Order.closed n equalAx ∈ Γ) (q t : Fin n) : Agreement Γ q t := by
  intro m Δ f x
  have J := I.map x
  refine ⟨?_, ?_⟩
  · intro τ i j k c a b
    exact single J.ground.equality J.ext (x _ law) c a b
  · intro τ i j k c a b
    exact injective J (x _ irr) (x _ law) c a b

end Table

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeAgreement

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDiagonalSwap
section



/-! # A low first coordinate excludes both orientations of a transposition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K N get ap pad carry comp)
open SetArithmetic (rename two three)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit iffF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

namespace Table
open Order.Compose (regularAt ordOfReg renOrd)
open GraphKit.Orders (coordinateF inLevelF)
open Order.Compose.Joint.Ordinals (Inputs)
open Q5Bounds.Theory (ordinalFormula)
variable {M b c q t : Fin n}

/-- A triple at this address would prove both that its coordinate is an
ordinal outside c and that it lies in c. No regularity of an arbitrary
low object is presumed. The triple itself supplies the coordinate law. -/
private theorem noLowTriple (I : Inputs Γ) (o : Pf Γ (ordinalFormula c) 512)
    (h : Pf Γ (defines S M b c q t) 0) (l : Pf Γ (inLevelF τ c) (2^145))
    (a : Pf Γ (tripleF S τ i j) 0) : Pf Γ .bot (2^156) := by
  have u := projections I.ground.equality h a
  have f := Force.addContext Γ (coordinateF τ)
  have mem := I.reverse o f τ (ordOfReg (regularAt (get List.mem_cons_self))) (Order.Compose.Rank.carryIn f l)
  exact pad (ap u.2.1 (mem.inlineProof u.2.2.1)) (by decide)

private theorem noLowEdge (I : Inputs Γ) (o : Pf Γ (ordinalFormula c) 512)
    (h : Pf Γ (defines S M b c q t) 0) (l : Pf Γ (inLevelF τ c) (2^145))
    (a : Pf Γ (incident S τ i j) 0) : Pf Γ .bot (2^156+20) := by
  refine Switch.casesIncident (X:=.bot) a (of_decide_eq_true rfl) (e:=2^156) (r:=2^156) ?_ ?_
  · exact noLowTriple (I.map (Force.addContext _ _)) (extra _ o) (extra _ h)
      (extra _ l) (get (u:=tripleF S τ i j) List.mem_cons_self)
  · exact noLowTriple (I.map (Force.addContext _ _)) (extra _ o) (extra _ h)
      (extra _ l) (get (u:=tripleF S τ j i) List.mem_cons_self)

private theorem noMove (I : Inputs Γ) (o : Pf Γ (ordinalFormula c) 512)
    (h : Pf Γ (defines S M b c q t) 0) (l : Pf Γ (inLevelF τ c) (2^145))
    (i : Fin n) (a : Pf Γ (Switch.moved S τ i) 0) :
    Pf Γ .bot (2^156+68) := by
  refine pad (openAt (A:=incident S.succ τ.succ i.succ 0) (Q:=.bot) (e:=2^156+20)
    a ((Switch.incSmall ..).trans (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ k e
  have g := carry k h
  have r := carry k o
  rw [renDefines] at g
  rw [renOrd] at r
  exact noLowEdge (i:=i.succ) (j:=0) (I.map k) r g (Order.Compose.Rank.carryIn k l) e

theorem lowSwap (I : Inputs Γ) (o : Pf Γ (ordinalFormula c) 512)
    (h : Pf Γ (defines S M b c q t) 0) (l : Pf Γ (inLevelF τ c) (2^145))
    (i : Fin n) : Pf Γ (swap S τ i i) (2^200) := by
  let A := Switch.moved S τ i
  have a := noMove (I.map (Force.addContext Γ A)) (extra A o) (extra A h)
    (extra A l) i (get List.mem_cons_self)
  have u : Pf Γ (N (Switch.moved S τ i)) (2^156+70) :=
    (Order.Compose.done a).imp (by simp only [A,depth,Switch.movedDepth]; decide)
  exact pad (Switch.identity (τ:=τ) (i:=i) I.ground.equality u) (by decide)

theorem fixesLow (I : Inputs Γ) (o : Pf Γ (ordinalFormula c) 512)
    (h : Pf Γ (defines S M b c q t) 0) :
    ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ τ i, Pf Δ (inLevelF τ (f c)) (2^145) →
        Pf Δ (swap (f S) τ i i) (2^200) := by
  intro m Δ f k τ i l
  have g := carry k h
  have r := carry k o
  rw [renDefines] at g
  rw [renOrd] at r
  exact lowSwap (I.map k) r g l i

end Table
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDiagonalSwap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDiagonalFixed
section





/-! # Fixing every raw set in the lower level at the chosen refinement -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Diagonal
open Decide
open Search.Reflection.Operation.Forward.Joint.Head (Level)
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (fixes)
open Order.Compose.Joint.Ordinals (Inputs)
variable {c b L F H S r : Fin n}

theorem subset (high : CheckRank.Frame Γ b M) (level : Level Γ b M c L) :
    Pf Γ (sub L M) (2^120+1606) := by
  have i := Order.added (.mem 0 L.succ) Γ
  have u := down (y:=0) (high.map i) (carry i level.inside)
    (get (d:=0) List.mem_cons_self)
  exact (Order.Compose.done u).imp.all (of_decide_eq_true rfl)

/-- The active refinement and the table occur together before the two
graph checks. Use this exact table to control all low rows. -/
theorem fromTables (high : CheckRank.Frame Γ b M) (level : Level Γ b M c L)
    (I : Inputs Γ) (pairs : Order.pairLaw n ∈ Γ) (e : Pf Γ (ex (empty 0)) 512)
    (sep : Order.closed n (PathSeparate.sepF predicate) ∈ Γ)
    (table : Pf Γ (Table.defines S M b c p r) 0)
    (first : Pf Γ (graph .condition F M S) 0) (second : Pf Γ (graph .name H M F) 0) :
    Pf Γ (andF (fixes F L) (fixes H L)) (2^223+493) := by
  have o := pad (Order.Compose.ordOfReg level.frame.reg) (show 48 ≤ 512 by decide)
  let P := Reverse.pairClosure M
  let Q := sub L M
  have j := comp (Force.addContext Γ P) (Force.addContext _ Q)
  have k : Pf (Q :: P :: Γ) Q 0 := get List.mem_cons_self
  have u : Pf (Q :: P :: Γ) P 0 := get (.tail _ List.mem_cons_self)
  have a := level.frame.map j
  have w : Order.pairLaw n ∈ Q :: P :: Γ := .tail _ (.tail _ pairs)
  have l : LowIndex (Q :: P :: Γ) c S := by
    intro m Δ f i
    exact Table.fixesLow (I.map j) (extra Q (extra P o)) (extra Q (extra P table)) i
  have check := joint (.tail _ (.tail _ sep)) k u w
    (extra Q (extra P first)) (extra Q (extra P second)) (rows (S:=S) a k u w l) (tags F a k u w)
  have z := cite (extra P (subset high level)) (of_decide_eq_true rfl) (of_decide_eq_true rfl) check
  exact cite (Reverse.pairClosureOf high pairs e) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) z

end Diagonal
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDiagonalFixed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeApply
section



/-! # Writing a concrete arrow and excluding changes below the smaller level -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K N get ap pad carry comp)
open SetArithmetic (rename two three)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit iffF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide.Graph (casesOr)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

open Order.Compose (Goal done)
open Prepared (closeBlock shiftSlots)
open private renameId from Hub.CodeSetBlock
namespace Table
variable {M b c q t z v : Fin n}

theorem write (h : Pf Γ (defines S M b c q t) 0)
    (a : Pf Γ (arrow b c q t τ i j) (2^198))
    (p : Pf Γ (VonNeumannArithmetic.ordered i j v) 48)
    (r : Pf Γ (VonNeumannArithmetic.ordered τ v z) 48)
    (l : Pf Γ (.mem z M) (2^198)) :
    Pf Γ (tripleF S τ i j) (2^199) := by
  let σ : Fin (n+4) → Fin n := Fin.cases v (Fin.cases j (Fin.cases i (Fin.cases τ id)))
  let R := row (up4 z) (up4 b) (up4 c) (up4 q) (up4 t) 3 2 1 0
  have u : Goal Γ (row z b c q t τ i j v) (2^198+48) :=
    (done p).leftRight ((done r).leftRight (done a))
  have k : Pf Γ (rename σ R) (2^198+48) := by
    unfold R
    rw [renRow]
    exact u ((depRow z b c q t τ i j v).trans (by decide))
  have sm := Order.fits ((depTest z b c q t).trans (by decide))
  have code := closeBlock (r:=n) (m:=4) (f:=σ) (u:=R) k sm
  rw [show σ ∘ shiftSlots n 4 = id from rfl,renameId] at code
  have ready : Pf Γ (test z b c q t) (2^198+96) := code
  have spec := (Hit.mk (atCode h z) (by
    have size := depTest z b c q t
    simp only [iffF,depth_and,depth]
    omega)).right
  have m := (spec.ap (((done l).leftRight (done ready)) spec.assume.size)).pf
  let A := HF.Formula.mem z S
  have u := Atoms.Equation.put (extra A p) (extra A r) (get (u:=A) List.mem_cons_self)
  have sz := Switch.tripleDepth S τ i j
  apply (m.cut u).enlarge _ (by decide)
  simp only [price,depth,K]
  omega

theorem writeSwap (h : Pf Γ (defines S M b c q t) 0)
    (a : Pf Γ (arrow b c q t τ i j) (2^198))
    (p : Pf Γ (VonNeumannArithmetic.ordered i j v) 48)
    (r : Pf Γ (VonNeumannArithmetic.ordered τ v z) 48)
    (l : Pf Γ (.mem z M) (2^198)) :
    Pf Γ (swap S τ i j) (2^200) := by
  have x := Switch.left (B:=tripleF S τ j i) (write h a p r l) (Switch.incSmall S τ i j)
  exact pad (Switch.left (B:=Switch.fixed S τ i j) x (Switch.swapSmall S τ i j)) (by decide)

private theorem excludes (E : Order.EqEnv Γ) (h : Pf Γ (defines S M b c q t) 0)
    (u : Pf Γ (.mem τ c) 512) (a : Pf Γ (tripleF S τ i j) 0) : Pf Γ .bot 9201 :=
  ap (projections E h a).2.1 u

theorem low (E : Order.EqEnv Γ) (h : Pf Γ (defines S M b c q t) 0)
    (u : Pf Γ (.mem τ c) 512) (a : Pf Γ (swap S τ i j) 512) :
    Pf Γ (.eq i j) 9300 := by
  have p : Pf (incident S τ i j :: Γ) .bot 9221 := by
    let R := incident S τ i j
    let A := tripleF S τ i j
    let B := tripleF S τ j i
    have e := E.push R
    exact Switch.casesIncident (get (d:=0) (u:=R) List.mem_cons_self) (of_decide_eq_true rfl)
      (excludes (e.push A) (extra A (extra R h)) (extra A (extra R u)) (get List.mem_cons_self))
      (excludes (e.push B) (extra B (extra R h)) (extra B (extra R u)) (get List.mem_cons_self))
  have l : Pf (Switch.fixed S τ i j :: Γ) (Switch.fixed S τ i j) 0 := get List.mem_cons_self
  exact pad (Switch.split a (of_decide_eq_true rfl) (Switch.fromFalse p (of_decide_eq_true rfl))
    (l.left (Order.fits (Switch.fixSmall S τ i j)))) (by decide)

end Table

theorem Swaps.index (s : Swaps Γ S) (a : Pf Γ (swap S τ i j) 512)
    (b : Pf Γ (.mem i τ) 512) : Pf Γ (.mem j τ) (2^200) := by
  have h : Pf (incident S τ i j :: Γ) (.mem j τ) (2^199) :=
    s.below (Force.addContext Γ (incident S τ i j)) (i:=i) (get List.mem_cons_self)
  let P := Switch.fixed S τ i j
  have l : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have r := l.left (Order.fits (Switch.fixSmall S τ i j))
  have z := ap ((s.eq.push P).mem r ((s.eq.push P).refl τ)) (extra P b)
  exact pad (Switch.split a (of_decide_eq_true rfl) h z) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeApply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMixedLow
section





/-! # A matched row of the image lies in the original cut at a low coordinate -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF inLevelF regularF stepF dep_in dep_fire dep_con dep_step)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Ground Goal done small renCoord renCons renRow renHas)
open Q5Bounds.Choice.SetForcing.Term (rowF hasF consistentF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S L M τ i j g x y z v w u a b p q c r t s : Fin n}
    {P Q R : HF.Formula n}
open Order.Compose.Joint (cover makeFire retain)
open Order.Compose.Joint.Ordinals (coverAt)
open Table (used renUsed)

open Search.Reflection.Operation.Forward.Joint.LowTag (Cut)
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (fixes)
open Order.Compose (raw memOfIn ordOfReg)

private theorem fixedArgument (k : Cut Γ p c L r) (fix : Pf Γ (fixes F L) (2^224))
    (fn : Pf Γ (functional F) 0) (old : Pf Γ (.mem w L) 0)
    (row : Pf Γ (rowF w τ i y a) 0) (pair : Pf Γ (entry F a u) 0) :
    Pf Γ (.eq a u) (2^224+9) := by
  have m := (Diagonal.lowRowParts k.low (pad old (by decide)) row).right (of_decide_eq_true rfl)
  have z : Pf Γ ((HF.Formula.mem a L).imp (entry F a a)) (2^224+2) :=
    (fix.allE a).enlarge (of_decide_eq_true rfl) le_rfl
  have uni : Pf Γ (uniqueAt F a) 2 := (fn.allE a).enlarge (of_decide_eq_true rfl) le_rfl
  exact uniqueUse uni (ap z m) (pad pair (by decide))

theorem low (k : Cut Γ p c L r) (ext : Ext Γ) (fix : Pf Γ (fixes F L) (2^224))
    (fn : Pf Γ (functional F) 0) (table : Pf Γ (Table.defines S M b c p t) 0)
    (rq : Hit Γ (raw q) 72) (lt : Pf Γ (.mem τ c) 0)
    (wm : Pf Γ (.mem w q) 24) (row : Pf Γ (rowF w τ i y a) 24)
    (vm : Pf Γ (.mem v p) 0) (src : Pf Γ (rowF v τ j y u) 0)
    (sw : Pf Γ (swap S τ i j) 0) (pair : Pf Γ (entry F a u) 0) :
    Pf Γ (.mem w r) (2^225) := by
  have e := k.low.ground.equality
  have ins := Order.Compose.Joint.earlyRow k.low rq lt ⟨row,of_decide_eq_true rfl⟩ wm
  have old := memOfIn k.low.layer.unif k.low.lev ins
  let A := HF.Formula.mem w L
  let B := rowF w τ i y a
  have h := comp (plusHyp Γ A) (plusHyp (A :: Γ) B)
  have eqA := fixedArgument (a:=a) (u:=u) (w:=w) (τ:=τ) (i:=i) (y:=y) (F:=F) (k.map h)
    (extra B (extra A fix)) (extra B (extra A fn)) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (extra B (extra A pair))
  have aa := cite (Q:=.eq a u) old (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (cite (Q:=.eq a u) (extra A row) (of_decide_eq_true rfl) (of_decide_eq_true rfl) eqA)
  have ij := Table.low (τ:=τ) (i:=i) (j:=j) e table (pad lt (by decide)) (pad sw (by decide))
  have eq := rowsEq (d:=2^224+20) e ext (pad row (by decide)) (pad src (by decide))
    (pad (e.refl τ) (by decide)) (pad ij (by decide)) (pad (e.refl y) (by decide)) (pad aa (by decide))
  have wp := ap (e.mem (e.symm eq) (e.refl p)) vm
  exact pad (k.desc.put wp (pad ins (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMixedLow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMixedMoves
section


/-! # Which indices the swap table must displace. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF inLevelF regularF stepF dep_in dep_fire dep_con dep_step)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Ground Goal done small renCoord renCons renRow renHas)
open Q5Bounds.Choice.SetForcing.Term (rowF hasF consistentF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S L M τ i j g x y z v w u a b p q c r t s : Fin n}
    {P Q R : HF.Formula n}
open Order.Compose.Joint (cover makeFire retain)
open Order.Compose.Joint.Ordinals (coverAt)
open Table (used renUsed)

open Order.Compose (raw idx indices regularAt renIdx)
open Search.Reflection.Operation.Forward.Joint.LowTag (Cut)
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (fixes)

def Moves (Γ : List (HF.Formula n)) (S b c p t : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ τ i, Pf Δ (.mem τ (f b)) 0 → Pf Δ (Force.N (.mem τ (f c))) 0 →
      Pf Δ (coordinateF τ) 0 → Pf Δ (.mem i τ) 512 → Pf Δ (used (f p) (f t) τ i) 0 →
      Pf Δ (Switch.moved (f S) τ i) (2^228)

theorem Moves.map (a : Moves Γ S b c p t) (i : Force.extend f Γ Δ) :
    Moves Δ (f S) (f b) (f c) (f p) (f t) := fun k => a (comp i k)

theorem atIndex (h : Hit Γ (raw q) 72) (co : Pf Γ (coordinateF τ) 0)
    (a : Pf Γ (hasF q τ i y u) 60) : Pf Γ (.mem i τ) 512 := by
  have k := h.fields.right.right.atSlot τ
  simp only [rename,renCoord,indices,Line.rename_ex,Line.rename_and,renIdx] at k
  have b : Hit Γ (indices q τ) 123 := k.ap co
  let P := andF (.mem 0 τ.succ) (idx q.succ τ.succ 0)
  have j := added P Γ
  have c := carry j co
  rw [renCoord] at c
  have o := Order.Compose.ordOfReg (regularAt c)
  have x := ((b.opened.right.atSlot i.succ).atSlot y.succ).atSlot u.succ
  have v := Order.Compose.trans o b.opened.left.pf (x.ap (carry j a)).pf
  refine pad (b.elim (p:=.mem i τ) (e:=200) ?_ (of_decide_eq_true rfl)) (by decide)
  exact done (pad v (by decide))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMixedMoves

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMixedHigh
section



/-! # A displaced index cannot be used at both ends of a swap. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF inLevelF regularF stepF dep_in dep_fire dep_con dep_step)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Ground Goal done small renCoord renCons renRow renHas)
open Q5Bounds.Choice.SetForcing.Term (rowF hasF consistentF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S L M τ i j g x y z v w u a b p q c r t s : Fin n}
    {P Q R : HF.Formula n}
open Order.Compose.Joint (cover makeFire retain)
open Order.Compose.Joint.Ordinals (coverAt)
open Table (used renUsed)

open Table (noSelf)

/-- Every used element of τ belongs to the left segment, with itself as witness. -/
theorem sideOfUsed (E : EqEnv Γ) (ui : Pf Γ (used p t τ i) 0) (h : Pf Γ (.mem i τ) 9500) :
    Pf Γ (Table.side p t τ i) 9560 := by
  have q := Switch.right (A:=HF.Formula.mem i i) (E.refl i) (of_decide_eq_true rfl)
  have w := (done h).leftRight ((done ui).leftRight (done q))
  have x : Goal Γ (Table.under p t τ i) 9536 := by
    refine Goal.witness i ?_
    rw [Line.rename_and,Line.rename_and,renUsed]
    exact w
  exact (done h).leftRight x ((Table.depSide ..).le.trans (by decide))

private theorem excludes (E : EqEnv Γ) (irr : Order.closed n noSelf ∈ Γ)
    (h : Pf Γ (Table.defines S M b c p t) 0) (j' : Pf Γ (used p t τ j) 0)
    (a : Pf Γ (tripleF S τ i j) 0) : Pf Γ .bot 9600 := by
  have l := Hit.mk (Table.sides (Table.projections E h a).2.2.2)
    ((Table.depFacts p t τ i j).trans (by decide))
  have u := sideOfUsed E j' (pad l.right.left.pf (by decide))
  have z : Hit Γ (.all (Force.N (.mem 0 0))) 0 := ⟨get irr,of_decide_eq_true rfl⟩
  exact pad (ap (z.atSlot j).pf (ap l.right.right.right.pf u)) (by decide)

theorem displaced (E : EqEnv Γ) (irr : Order.closed n noSelf ∈ Γ)
    (h : Pf Γ (Table.defines S M b c p t) 0)
    (l : Pf Γ (used p t τ i) 0) (r : Pf Γ (used p t τ j) 128)
    (move : Pf Γ (Switch.moved S τ i) (2^228)) (a : Pf Γ (swap S τ i j) 0) :
    Pf Γ .bot (2^228+21) := by
  have u : Pf (incident S τ i j :: Γ) .bot 9630 := by
    let R := incident S τ i j
    let A := tripleF S τ i j
    let B := tripleF S τ j i
    let C := used p t τ j
    have e := E.push R
    have x := excludes ((e.push A).push C) (.tail _ (.tail _ (.tail _ irr)))
      (extra C (extra A (extra R h))) (j:=j) (i:=i) (τ:=τ)
      (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    have y := excludes (e.push B) (.tail _ (.tail _ irr))
      (extra B (extra R h)) (extra B (extra R l)) (i:=j) (get List.mem_cons_self)
    have k := cite (Q:=.bot) (extra A (extra R r)) ((usedDepth ..).le.trans (by decide))
      (of_decide_eq_true rfl) x
    exact pad (Switch.casesIncident (X:=.bot) (get (d:=0) (u:=R) List.mem_cons_self)
      (of_decide_eq_true rfl) k y) (by decide)
  let B := Switch.fixed S τ i j
  have v : Pf (B :: Γ) (Switch.fixed S τ i j) 0 := get List.mem_cons_self
  have k := ap (v.right (Order.fits (Switch.fixSmall S τ i j))) (extra B move)
  exact Switch.split a (of_decide_eq_true rfl) u k

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMixedHigh

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMixedRows
section







/-! # The common-index lemma at a matched pair of rows. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF inLevelF regularF stepF dep_in dep_fire dep_con dep_step)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Ground Goal done small renCoord renCons renRow renHas)
open Q5Bounds.Choice.SetForcing.Term (rowF hasF consistentF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S L M τ i j g x y z v w u a b p q c r t s : Fin n}
    {P Q R : HF.Formula n}
open Order.Compose.Joint (cover makeFire retain)
open Order.Compose.Joint.Ordinals (coverAt)
open Table (used renUsed)

open Order.Compose (raw depthRaw)
open Search.Reflection.Operation.Forward.Joint.LowTag (Cut)
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (fixes)

theorem crossed (k : Cut Γ p c L r) (ext : Ext Γ) (fix : Pf Γ (fixes F L) (2^224))
    (fn : Pf Γ (functional F) 0) (table : Pf Γ (Table.defines S M b c p t) 0)
    (irr : Order.closed n Table.noSelf ∈ Γ) (move : Moves Γ S b c p t)
    (rq : Hit Γ (raw q) 72) (lt : Pf Γ (.mem τ b) 0)
    (co : Pf Γ (coordinateF τ) 0) (act : Pf Γ (used p t τ i) 0)
    (wm : Pf Γ (.mem w q) 24) (row : Pf Γ (rowF w τ i y a) 24)
    (vm : Pf Γ (.mem v p) 0) (src : Pf Γ (rowF v τ j y u) 0)
    (sw : Pf Γ (swap S τ i j) 0) (pair : Pf Γ (entry F a u) 0) :
    Pf Γ (.mem w r) (2^229) := by
  let A := HF.Formula.mem τ c
  let B := Force.N A
  have l := plusHyp Γ A
  have lo := low (k.map l) (ext.map l) (extra A fix) (extra A fn) (extra A table) (rq.shiftRaw l)
    (get (u:=A) List.mem_cons_self) (extra A wm) (extra A row) (extra A vm)
    (extra A src) (extra A sw) (extra A pair)
  have vi := atIndex rq co (has wm row)
  have u' := has (pad vm (by decide)) (pad src (by decide))
  have j' := seen (p:=p) (t:=t) (τ:=τ) (i:=j) (y:=y) (x:=u)
    (Switch.left u' (by simp only [Switch.orDepth,Table.depHas]; decide))
  have m := move (plusHyp Γ B) τ i (extra B lt) (get (u:=B) List.mem_cons_self)
    (extra B co) (extra B vi) (extra B act)
  have bad := displaced (k.low.ground.equality.push B) (.tail _ irr) (extra B table)
    (extra B act) (pad (extra B j') (by decide)) m (extra B sw)
  have hi := Switch.fromFalse (A:=HF.Formula.mem w r) bad (of_decide_eq_true rfl)
  exact pad (Order.Compose.Joint.byStage (t:=τ) (a:=c) (P:=.mem w r)
    (of_decide_eq_true rfl) lo hi) (by decide)

private theorem matching (k : Cut Γ p c L r) (ext : Ext Γ)
    (fix : Pf Γ (fixes F L) (2^224)) (fn : Pf Γ (functional F) 0)
    (table : Pf Γ (Table.defines S M b c p t) 0)
    (irr : Order.closed n Table.noSelf ∈ Γ) (move : Moves Γ S b c p t)
    (h : Pf Γ (graph .condition F M S) 0) (back : Pf Γ (entry F q p) 512)
    (rq : Hit Γ (raw q) 72) (lt : Pf Γ (.mem τ b) 0)
    (co : Pf Γ (coordinateF τ) 0) (act : Pf Γ (used p t τ i) 0)
    (wm : Pf Γ (.mem w q) 24) (row : Pf Γ (rowF w τ i y a) 24) :
    Pf Γ (.mem w r) (2^229+1000) := by
  refine Carrier.byRow (Q:=.mem w r) (d:=2^229) k.low.ground.equality h back wm row
    (of_decide_eq_true rfl) ?_
  intro m Δ f j v i' a' vm src sw pair
  have u := carry j act
  have c' := carry j co
  have t' := carry j table
  rw [renUsed] at u
  rw [renCoord] at c'
  rw [Table.renDefines] at t'
  exact crossed (F:=f F) (a:=f a) (w:=f w) (k.map j) (ext.map j)
    (carry j fix) (carry j fn) t' (j _ irr) (move.map j)
    (rq.shiftRaw j) (carry j lt) c' u (carry j wm) (carry j row)
    vm src sw pair

theorem stays (k : Cut Γ p c L r) (ext : Ext Γ)
    (fix : Pf Γ (fixes F L) (2^224)) (fn : Pf Γ (functional F) 0)
    (table : Pf Γ (Table.defines S M b c p t) 0)
    (irr : Order.closed n Table.noSelf ∈ Γ) (move : Moves Γ S b c p t)
    (h : Pf Γ (graph .condition F M S) 0) (rev : Pf Γ (Reverse.symmetric F) 0)
    (fromP : Pf Γ (entry F p q) 0) (rq : Pf Γ (raw q) 256) :
    Stays Γ b p t q r := by
  have u : Pf Γ (Reverse.reverseAt F p) 2 :=
    (rev.allE p).enlarge (of_decide_eq_true rfl) le_rfl
  have back : Pf Γ (entry F q p) 512 := pad (Reverse.reverseUse u fromP) (by decide)
  intro m Δ f j τ i w y a lt co act wm row
  let A := raw (f q)
  have t := plusHyp Δ A
  have l := comp j t
  have r0 := (Hit.mk rq ((depthRaw q).trans (by decide))).shiftRaw j
  have t' := carry l table
  rw [Table.renDefines] at t'
  have raw' : Hit (A :: Δ) (raw (f q)) 72 :=
    ⟨get List.mem_cons_self, (depthRaw ..).trans (by decide)⟩
  have m := matching (F:=f F) (k.map l) (ext.map l) (carry l fix) (carry l fn)
    t' (l _ irr) (move.map l) (carryGraph l h) (carry l back) raw'
    (extra A lt) (extra A co) (extra A act) (extra A wm) (extra A row)
  exact pad (cite (Q:=.mem w (f r)) r0.pf (r0.size.trans (by decide)) (of_decide_eq_true rfl) m)
    (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMixedRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMixedMeet
section


/-! # The full compatibility requirement from displacement of used indices. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf carry)
open GraphKit.Orders (regularF)
variable {n : Nat} {Γ : List (HF.Formula n)}
    {F S L M b p c r t : Fin n}

open Atoms.Equation (Unions)
open Search.Reflection.Operation.Forward.Joint.LowTag (Cut)
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (MeetImage fixes)
variable {W : Force.Site n}

theorem meetOfMoves (law : Order.closed n Order.Change.law ∈ Γ) (reg : Pf Γ (regularF b) 24)
    (data : Order.Compose.Joint.Ordinals.Inputs Γ) (o : Order.Frame Γ b W.carrier W.order)
    (pairs : Order.pairLaw n ∈ Γ) (un : Unions Γ)
    (tr : Pf Γ (Force.edge W t r) 512)
    (k : Cut Γ p c L r) (ext : Ext Γ)
    (fix : Pf Γ (fixes F L) (2^224)) (fn : Pf Γ (functional F) 0)
    (table : Pf Γ (Table.defines S M b c p t) 0)
    (irr : Order.closed n Table.noSelf ∈ Γ) (move : Moves Γ S b c p t)
    (h : Pf Γ (graph .condition F M S) 0) (rev : Pf Γ (Reverse.symmetric F) 0) :
    MeetImage Γ W F p t := by
  refine meet (W:=W) (F:=F) (p:=p) law reg data o pairs un tr ?_
  intro m Δ f j q pq v
  have z := carry j table
  rw [Table.renDefines] at z
  intro u Ξ g i
  exact stays (F:=f F) (k.map j) (ext.map j) (carry j fix) (carry j fn)
    z (j _ irr) (move.map j) (carryGraph j h) (carry j rev) pq
    (Carrier.rawOfValid (o.map j) v) i

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMixedMeet

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveBase
section



/-! # Displacement from one bounded copy of a coordinate

The segment and the offset graph are local witnesses at τ. Totality
at τ includes an output at the segment bound itself. For movement,
only the output at the given used index is needed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K N get ap pad carry comp)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF dep_coord)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (extra EqEnv)
open Order.Compose (Hit Goal done iffF renCoord)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
open private Line.rename_and Line.rename_ex from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {M S b c p t τ β G i j : Fin n}

def copy (p t τ β G : Fin n) :=
  andF (Table.segment p t τ β) (andF (.mem β τ)
    (andF (Table.admissible G τ β) (Table.initial G τ)))

def copied (p t τ : Fin n) :=
  ex (ex (copy p.succ.succ t.succ.succ τ.succ.succ 1 0))

theorem copyDepth (p t τ β G : Fin n) : depth (copy p t τ β G) ≤ 100 := by
  simp only [copy,depth_and,Table.depSegment,Table.depGraph,Table.initial,depth_ex,
    Table.depEntry,depth]
  decide

theorem copiedDepth (p t τ : Fin n) : depth (copied p t τ) ≤ 106 := by
  rw [copied,depth_ex,depth_ex]
  have := copyDepth p.succ.succ t.succ.succ τ.succ.succ 1 0
  omega

theorem renCopy (f : Fin n → Fin m) :
    rename f (copy p t τ β G) = copy (f p) (f t) (f τ) (f β) (f G) := by
  simp only [copy,Line.rename_and,Table.renSeg,Table.renAdm]
  rfl

theorem renCopied (f : Fin n → Fin m) :
    rename f (copied p t τ) = copied (f p) (f t) (f τ) := by
  simp only [copied,Line.rename_ex,renCopy]
  rfl

/-- Access to one local copy under any extension of the ambient deductions. -/
def Copies (Γ : List (HF.Formula n)) (b c p t : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ τ, Pf Δ (.mem τ (f b)) 0 → Pf Δ (N (.mem τ (f c))) 0 →
      Pf Δ (coordinateF τ) 0 → Pf Δ (copied (f p) (f t) τ) (2^220)

theorem Copies.map (a : Copies Γ b c p t) (i : Force.extend f Γ Δ) :
    Copies Δ (f b) (f c) (f p) (f t) := fun j => a (comp i j)

theorem offsetOfData (seg : Pf Γ (Table.segment p t τ β) 24)
    (lo : Pf Γ (.mem i β) 9600) (adm : Pf Γ (Table.admissible G τ β) 72)
    (e : Pf Γ (entry G i j) 0) : Pf Γ (Table.offset p t τ i j) 9700 := by
  have a : Goal Γ (Table.data p t τ i j β G) 9648 :=
    (done seg).leftRight ((done lo).leftRight ((done adm).leftRight (done e)))
  have sm := Table.depOffset p t τ i j
  unfold Table.offset at sm ⊢
  rw [depth_ex] at sm
  refine pad (Deriv.exI β (d:=9660) ?_ (by rw [price,depth_ex]; unfold K; omega)) (by decide)
  rw [Line.rename_ex]
  apply Deriv.exI G (d:=9648)
  · simp only [Line.rename_and,Table.renSeg,Table.renAdm]
    exact a ((Table.depData ..).trans (by decide))
  · rw [price,← Line.rename_ex,depth_rename]
    unfold K; omega

/-- No new input is needed for the three level bounds on a triple code. -/
private theorem atLevel (a : CheckRank.Frame Γ b M) (l : Pf Γ (.mem i b) 10000) :
    Pf Γ (.mem i M) (2^120) :=
  pad (Order.Compose.memOfIn a.layer.unif a.lev (a.layer.contains l)) (by decide)

open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (codes)

theorem moveOfOffset (a : CheckRank.Frame Γ b M) (pair : Order.pairLaw n ∈ Γ)
    (emptyAt : Pf Γ (ex (empty 0)) 512) (table : Pf Γ (Table.defines S M b c p t) 0)
    (hi : Pf Γ (.mem τ b) 0) (out : Pf Γ (N (.mem τ c)) 0)
    (co : Pf Γ (coordinateF τ) 0) (o : Pf Γ (Table.offset p t τ i j) 9700) :
    Pf Γ (Switch.moved S τ i) (2^227) := by
  have facts := Hit.mk (Table.sides o) ((Table.depFacts ..).trans (by decide))
  have l := Order.Compose.trans a.layer.ordinal hi facts.left.pf
  have r := Order.Compose.trans a.layer.ordinal hi facts.right.left.pf
  have arrow : Pf Γ (Table.arrow b c p t τ i j) (2^198) := by
    have u := (done hi).leftRight ((done out).leftRight ((done co).leftRight (done o)))
    exact pad (u ((Table.depArrow ..).trans (by decide))) (by decide)
  refine codes a pair emptyAt (atLevel a (pad hi (by decide)))
    (atLevel a (pad l (by decide))) (atLevel a (pad r (by decide)))
    ((Switch.movedDepth ..).le.trans (by decide)) ?_
  intro m Δ f h v z x y code
  have d := carry h table
  have w := carry h arrow
  rw [Table.renDefines] at d
  rw [Table.renArrow] at w
  let P := HF.Formula.mem z (f M)
  have k := Table.write (extra P d) (extra P w) (extra P x) (extra P y)
    (get List.mem_cons_self)
  have q := Switch.some (Switch.left (B:=tripleF (f S) (f τ) (f j) (f i))
    k (Switch.incSmall ..))
  exact pad (cite code (of_decide_eq_true rfl) ((Switch.movedDepth ..).le.trans (by decide)) q)
    (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMove
section



/-! # A used index in a high coordinate has an incident arrow

Use the index itself in the segment predicate. At its value in the
admissible graph, the segment and entry witness the offset. The triple
code belongs to the upper level and is therefore in the oriented table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K N get ap pad carry comp)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF dep_coord)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (extra EqEnv)
open Order.Compose (Hit Goal done iffF renCoord)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
open private Line.rename_and Line.rename_ex from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {M S b c p t τ β G i j : Fin n}

theorem moveAtCopy (a : CheckRank.Frame Γ b M) (pair : Order.pairLaw n ∈ Γ)
    (emptyAt : Pf Γ (ex (empty 0)) 512) (table : Pf Γ (Table.defines S M b c p t) 0)
    (hi : Pf Γ (.mem τ b) 0) (out : Pf Γ (N (.mem τ c)) 0)
    (co : Pf Γ (coordinateF τ) 0) (it : Pf Γ (.mem i τ) 512)
    (used : Pf Γ (Table.used p t τ i) 0) (aCopy : Pf Γ (copy p t τ β G) 0) :
    Pf Γ (Switch.moved S τ i) (2^227+48) := by
  have q := Hit.mk aCopy ((copyDepth ..).trans (by decide))
  have seg : Hit Γ (iffF (.mem i β) (Table.side p t τ i)) 26 := q.left.atSlot i
  have side := sideOfUsed a.ground.equality used (pad it (by decide))
  have lo := seg.right.ap side
  have old := q.right.right
  have v : Hit Γ (ex (entry G.succ i.succ 0)) 513 := (old.right.atSlot i).ap it
  refine openAt v.pf (e:=2^227) (by rw [Table.depEntry]; decide)
    ((Switch.movedDepth ..).le.trans (by decide)) ?_
  intro Δ h r
  have u := carry h q.left.pf
  have w := carry h old.left.pf
  rw [Table.renSeg] at u
  rw [Table.renAdm] at w
  have off := offsetOfData (i:=i.succ) (j:=0) u (pad (carry h lo.pf) (by decide)) w r
  have d := carry h table
  have c' := carry h co
  rw [Table.renDefines] at d
  rw [renCoord] at c'
  exact moveOfOffset (a.map h) (Graph.carryPair h pair) (carry h emptyAt) d
    (carry h hi) (carry h out) c' off

theorem moves (a : CheckRank.Frame Γ b M) (pair : Order.pairLaw n ∈ Γ)
    (emptyAt : Pf Γ (ex (empty 0)) 512) (table : Pf Γ (Table.defines S M b c p t) 0)
    (copies : Copies Γ b c p t) : Moves Γ S b c p t := by
  intro m Δ f h τ i hi out co it used
  have w := copies h τ hi out co
  refine pad (openPair (Q:=Switch.moved (f S) τ i) w (e:=2^227+48)
    ((copyDepth ..).trans (by decide)) ((Switch.movedDepth ..).le.trans (by decide)) ?_)
    (by decide)
  intro Θ u aCopy
  have v := comp h u
  have d := carry v table
  have c' := carry u co
  have used' := carry u used
  rw [Table.renDefines] at d
  rw [renCoord] at c'
  rw [Table.renUsed] at used'
  exact moveAtCopy (β:=1) (G:=0) (a.map v) (Graph.carryPair v pair) (carry v emptyAt) d
    (carry u hi) (carry u out) c' (carry u it) used' aCopy

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMove
