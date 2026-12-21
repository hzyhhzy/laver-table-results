import Hub.CodeSetNumeral
import Hub.CodeSetBlock
import Hub.CodeOwnerNames

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagRank
section


/-! # Finite requirements on the decoder's rank

Closed axioms are interpreted on the rank itself. For the two schemas
only the underlying relations are coded sets. The code of a relation may
be external to the rank. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.Relativize (rel)
open GraphKit (depth depth_and)

def closedAt (p : HF.Formula 0) : HF.Formula 1 := rel p 0 Fin.succ

def core : List PureZFCore.Axiom :=
  [.extensionality,.pairing,.union,.powerSet,.infinity,.foundation]

def fixedLaws : List (HF.Formula 1) :=
  Measure.inRank :: closedAt WholenessProof.choiceFormula ::
    core.map (fun a => closedAt (PureZFCore.sentence a))

def collectOn {n : Nat} (R x b : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 x.succ) (ex (andF (.mem 0 b.succ.succ) (entry R.succ.succ 1 0))))

/-- Collection for relations on the rank. -/
def collectionF : HF.Formula 1 :=
  .all (.imp (Superhuge.subset 0 1)
    (.all (.imp (.mem 0 2) (.imp (collectOn 1 0 2)
      (ex (andF (.mem 0 3) (collectOn 2 1 0)))))))

def rankF : HF.Formula 1 := fixedLaws.foldr andF collectionF

theorem rankDepth : depth rankF ≤ 1024 := by
  have a : ∀ p ∈ fixedLaws, depth p ≤ 530 := by
    intro p h
    rcases List.mem_cons.mp h with rfl|h
    · exact Measure.rankDepth
    rcases List.mem_cons.mp h with rfl|h
    · decide +kernel
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    cases x <;> decide +kernel
  have b : depth collectionF ≤ 530 := by decide +kernel
  have c : ∀ s : List (HF.Formula 1), (∀ p ∈ s, depth p ≤ 530) →
      depth (s.foldr andF collectionF) ≤ 530 + 8*s.length := by
    intro s
    induction s with
    | nil => exact fun _ => b
    | cons u us ih =>
      intro h
      have e := h u List.mem_cons_self
      have f := ih (fun p i => h p (.tail _ i))
      rw [List.foldr_cons,List.length_cons,depth_and]
      omega
  exact (c _ a).trans (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetPrice
section


/-! # Depth bounds for lifting the set-theoretic progress proof -/
namespace Q5Bounds.Frontend
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)

namespace SetProof
variable {n d r B : Nat}

/-- Each charged conclusion pays at least four times its depth.
Uncharged steps preserve depth or select a subformula. -/
theorem Deriv.depth_rank {Δ : List (HF.Formula n)} {p : HF.Formula n}
    (a : Deriv Δ p r d) (hyps : ∀ u ∈ Δ, depth u ≤ B) (room : r ≤ 4*B) : depth p ≤ B := by
  induction a with
  | hyp i => exact hyps _ i
  | impI _ _ | classical _ _ | allI _ _ =>
    unfold price at room
    omega
  | mp _ _ ih _ =>
    have h := ih hyps (le_trans (le_max_left ..) room)
    rw [depth] at h
    omega
  | allE _ _ _ =>
    rw [depth_rename]
    rw [price,depth] at room
    omega
  | subst _ σ ih =>
    rw [depth_rename]
    apply ih _ room
    intro u hu
    have h := hyps _ (List.mem_map_of_mem (f := rename σ) hu)
    rw [depth_rename] at h
    exact h
  | weaken _ incl ih => exact ih (fun u hu => hyps u (incl u hu)) room
  | enlarge _ rank _ ih => exact ih hyps (rank.trans room)

end SetProof

namespace CodeInduction.Line
namespace ScreenDepth
open MatrixEval RejectPath
open private plainCost instCost unaryCost numCost coreCost matchCost
  from Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth

/-- Keep just one extra bit above the largest component of the rejection test. -/
private theorem total236 : cost MatrixEval.reject ≤ 2^236 := by
  rw [MatrixEval.reject, cost, MatrixEval.RejectRoot.Numeric.combined, cost, Unary.full, cost,
    Unary.combined, cost, Inst.combined, cost]
  have a := plainCost
  have b := instCost
  have c := unaryCost
  have d := numCost
  have e := coreCost
  have f := matchCost
  omega

end ScreenDepth

private theorem acceptableCore245 (p : MatrixEval.P)
    (a : depth (searchF p) ≤ 1020 + 400 * 2^236) :
    depth (VonNeumannArithmetic.andF (VonNeumannArithmetic.number 0) (.imp (searchF p) .bot)) ≤ 2^245 := by
  have b : depth (VonNeumannArithmetic.number (0 : Fin 1)) ≤ 1000 := by decide +kernel
  rw [depth_and, depth, depth]
  omega

theorem acceptable_depth245 : depth acceptable ≤ 2^245 :=
  acceptableCore245 _ ((ScreenDepth.search_depth _).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 400 ScreenDepth.total236) 1020))

theorem acceptable_depth248 : depth acceptable ≤ 2^248 :=
  acceptable_depth245.trans (by decide)

namespace Ground

theorem depth_progress {B : HF.Formula 1} {b : Nat} (h : depth B ≤ b) :
    depth (progressiveF (invariantF B)) ≤ b + 976 := by
  have hl := depth_line h
  simp only [progressiveF,beforeF,invariantF,depth,depth_rename]
  omega

theorem progressive_depth246 : depth (progressiveF (invariantF acceptable)) ≤ 2^246 :=
  (depth_progress acceptable_depth245).trans (by decide)

theorem progressive_depth249 : depth (progressiveF (invariantF acceptable)) ≤ 2^249 :=
  progressive_depth246.trans (by decide)

end Ground
end CodeInduction.Line
end Q5Bounds.Frontend
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetPrice

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetLine
section


/-! # Closing a local verifier row in pure set deduction

The eight slots are assignment, formula, current line, input, universe,
decoder, term table and root. The last five are the free parameters of
the progress formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Line.Ground (rotate premise lineF invariantF beforeF progressiveF)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

abbrev K := 4*2^246
abbrev H := 2^246

def active : HF.Formula 8 := rename rotate (rename (Decoder.four 3 0 6 7) replay.line)
def book : HF.Formula 8 := rename rotate (rename (Atomic.five 1 2 3 4 5) Line.bookF)
def acceptable : HF.Formula 8 := rename rotate (rename (fun _ => 1) Line.acceptable)
def earlier : HF.Formula 8 :=
  rename (Fin.succ ∘ Fin.succ) (beforeF (invariantF Line.acceptable))
def response : HF.Formula 8 := rename rotate Line.Ground.response

def lifted (Ξ : List (HF.Formula 5)) : List (HF.Formula 8) :=
  Ξ.map (rename (Fin.succ ∘ Fin.succ ∘ Fin.succ))

def context (Ξ : List (HF.Formula 5)) : List (HF.Formula 8) :=
  [active, book, acceptable, earlier] ++ lifted Ξ

theorem lineEq :
    lineF Line.acceptable = .imp (andF acceptable (andF book active)) response := by
  rw [lineF,rename,premise,Line.rename_and,Line.rename_and]
  rfl

private theorem costs {u : HF.Formula 8} (h : depth u ≤ 2^245+970) :
    price u + 8 ≤ K ∧
    price (rename (Fin.succ ∘ Fin.succ) (beforeF (.all (.all u)))) ≤ K ∧
    price (progressiveF (.all (.all u))) ≤ K := by
  simp only [K,price,progressiveF,beforeF,depth,depth_rename]
  omega

theorem lineDepth : depth (lineF Line.acceptable) ≤ 2^245+970 :=
  Line.Ground.depth_line Line.acceptable_depth245

theorem lineRoom : price (lineF Line.acceptable) + 8 ≤ K :=
  (costs lineDepth).1

theorem priceLine : price (lineF Line.acceptable) ≤ K :=
  (Nat.le_add_right _ _).trans lineRoom

theorem priceEarlier : price earlier ≤ K :=
  (costs lineDepth).2.1

theorem priceProgress : price (progressiveF (invariantF Line.acceptable)) ≤ K :=
  (costs lineDepth).2.2

variable {Ξ : List (HF.Formula 5)} {k d : Nat}

/-- Recombine the three hypotheses inside the implication. Its
temporary curried form needs at most two extra levels of depth. -/
private theorem pack {Γ : List (HF.Formula 8)} {x y z r : HF.Formula 8}
    (a : Deriv (z :: y :: x :: Γ) r k d) (rank : k ≤ K)
    (room : price (.imp (andF x (andF y z)) r) + 8 ≤ K) :
    Deriv Γ (.imp (andF x (andF y z)) r) K (d+64) := by
  have bounds : price (andF x (andF y z)) ≤ K ∧ price (andF y z) ≤ K := by
    simp only [price,depth,depth_and] at room ⊢
    omega
  have hyp : Deriv (andF x (andF y z) :: Γ) (andF x (andF y z)) K 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have pair := hyp.right bounds.1
  have fn := a.impI.impI.impI.weaken (Θ := andF x (andF y z) :: Γ) (fun _ i => .tail _ i)
  have t := ((fn.mp (hyp.left bounds.1)).mp (pair.left bounds.2)).mp (pair.right bounds.2)
  apply t.impI.enlarge
  · simp only [price,depth,depth_and] at room ⊢
    omega
  · omega

theorem line (a : Deriv (context Ξ) response k d) (rank : k ≤ K) :
    Deriv (earlier :: lifted Ξ) (lineF Line.acceptable) K (d+64) := by
  have room := lineRoom
  rw [lineEq] at room ⊢
  exact pack a rank room

private theorem binders (u : HF.Formula 6) (Ξ : List (HF.Formula 5)) :
    ((u :: Ξ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ) =
      rename (Fin.succ ∘ Fin.succ) u :: lifted Ξ := by
  simp only [List.map_cons,List.map_map,Function.comp_def,Line.rename_comp,lifted]

private theorem finish {u : HF.Formula 8}
    (a : Deriv (rename (Fin.succ ∘ Fin.succ) (beforeF (.all (.all u))) :: lifted Ξ) u K d)
    (room : price (progressiveF (.all (.all u))) ≤ K) :
    Deriv Ξ (progressiveF (.all (.all u))) K (d+14) := by
  rw [← binders] at a
  apply a.allI.allI.impI.allI.enlarge _ le_rfl
  simp only [progressiveF,price,depth] at room ⊢
  omega

theorem close (a : Deriv (context Ξ) response k d) (rank : k ≤ K) (height : d+128 ≤ 2^247) :
    Deriv Ξ (progressiveF (invariantF Line.acceptable)) K (2^247) :=
  (finish (line a rank) priceProgress).enlarge le_rfl (by omega)

theorem progress (a : Deriv (context Ξ) response K H) :
    Deriv Ξ (progressiveF (invariantF Line.acceptable)) (4*2^246) (2^247) :=
  close a le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.Row
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetLine

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
section



/-! # Syntactic forcing of an open set deduction

The height available for already forced assumptions may grow when a
condition is strengthened. It stays independent of the source proof
height throughout the induction.
-/
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename)
open GraphKit (depth depth_rename)

/-- The price of cutting in a forced premise at depth ≤ 2^246 fits below
this height, including when double negation is eliminated. -/
abbrev floorHeight : Nat := 6*2^250

/-- At depth at most 2^246 this covers T + 80 * depth + 80, leaving
room for a decoder deduction inside the original fact budget. -/
abbrev logicMin : Nat := 81*2^246

abbrev PersistAt (base : Nat) (cap : Nat := 2^246) : Prop :=
  ∀ {r n : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {p q : Fin n} {σ : Fin r → Fin n} {a : HF.Formula r} {h : Nat},
    Laws Γ w → depth a ≤ cap → Pf Γ (valid w p) T → Pf Γ (valid w q) T →
    Pf Γ (edge w q p) T → base ≤ h →
    Pf Γ (tr w p σ a) h → Pf Γ (tr w q σ a) (h+4)

abbrev DNEAt (base : Nat) (cap : Nat := 2^246) : Prop :=
  ∀ {r n : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {p : Fin n} {σ : Fin r → Fin n} {a : HF.Formula r} {h : Nat},
    Laws Γ w → depth a ≤ cap → Pf Γ (valid w p) T → base ≤ h →
    Pf Γ (tr w p σ (N (N a))) h → Pf Γ (tr w p σ a) (h+4)

structure Logic : Prop where
  persist : PersistAt floorHeight
  dne : DNEAt floorHeight

variable {m n r d h : Nat} {Δ : List (HF.Formula m)} {φ : HF.Formula m}
    {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n} {σ : Fin m → Fin n}

private theorem trRename {j : Nat} (f : Fin j → Fin m) (u : HF.Formula j) :
    tr w p σ (rename f u) = tr w p (σ ∘ f) u :=
  CodeInduction.Line.Ground.translateRename ..

private theorem small {cap : Nat} (bound : price φ ≤ 4*cap) : depth φ ≤ cap := by
  unfold price at bound
  omega

private theorem fits {cap : Nat} (size : cap ≤ B) (bound : depth φ ≤ cap) : depth φ ≤ B+4 :=
  bound.trans (size.trans (Nat.le_add_right B 4))

/-- A smaller depth bound allows both logical rules to start at a lower height. -/
theorem forceFromBound {base cap : Nat} (size : cap ≤ B) (enough : T+1 ≤ base)
    (persist : PersistAt base cap) (dne : DNEAt base cap)
    (a : Deriv Δ φ r d) (room : r ≤ 4*cap)
    (hyps : ∀ u ∈ Δ, depth u ≤ cap) (laws : Laws Γ w)
    (validity : Pf Γ (valid w p) T) (names : ∀ i, Pf Γ (named w (σ i)) T)
    (facts : ∀ u ∈ Δ, Pf Γ (tr w p σ u) h) (large : base ≤ h) :
    Pf Γ (tr w p σ φ) (h+20*d) := by
  induction a generalizing n h with
  | hyp i => exact facts _ i
  | @impI m Δ u v k e a ih =>
    have bound := small (max_le_iff.mp room).2
    have uDepth : depth u ≤ cap := by rw [depth] at bound; omega
    have ι := intoBelow Γ w p σ u
    have val := topValid Γ w p σ u
    have link := topEdge Γ w p σ u
    have newHyps : ∀ z ∈ u :: Δ, depth z ≤ cap := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact uDepth
      · exact hyps _ hz
    have body : ∀ z ∈ u :: Δ, Pf (below Γ w p σ u)
        (tr (w.map Fin.succ) 0 (Fin.succ ∘ σ) z) (h+4) := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact get List.mem_cons_self
      · exact persist (laws.map ι) (hyps _ hz) (carryValid ι validity)
          val link large (carryTr ι (facts _ hz))
    have inner := ih (max_le_iff.mp room).1 newHyps (laws.map ι) val
      (fun i => carry ι (names i)) body (by omega)
    exact pad (impI (fits size bound) inner) (by omega)
  | mp f x ih jh =>
    have ht : T+1 ≤ h := enough.trans large
    have bound := f.depth_rank hyps (max_le_iff.mp room).1
    have fn := ih (max_le_iff.mp room).1 hyps laws validity names facts large
    have arg := jh (max_le_iff.mp room).2 hyps laws validity names facts large
    exact pad (mp (fits size bound) fn (pad validity (by omega))
      (pad (self laws validity) (by omega)) arg) (by omega)
  | classical a ih =>
    have nn := ih (max_le_iff.mp room).1 hyps laws validity names facts large
    exact pad (dne laws (small (max_le_iff.mp room).2) validity
      (by omega) nn) (by omega)
  | @allI m Δ u k e a ih =>
    have ι := intoBinder Γ w
    let τ : Fin (m+1) → Fin (n+1) := Fin.cases 0 (Fin.succ ∘ σ)
    have live : ∀ i, Pf (binder Γ w) (named (w.map Fin.succ) (τ i)) T := by
      intro i
      refine Fin.cases (topName Γ w) ?_ i
      intro j
      exact carry ι (names j)
    have newHyps : ∀ z ∈ Δ.map (rename Fin.succ), depth z ≤ cap := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      rw [depth_rename]
      exact hyps _ hv
    have body : ∀ z ∈ Δ.map (rename Fin.succ), Pf (binder Γ w)
        (tr (w.map Fin.succ) p.succ τ z) h := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      rw [trRename]
      exact carryTr ι (facts _ hv)
    have inner := ih (max_le_iff.mp room).1 newHyps (laws.map ι)
      (carryValid ι validity) live body large
    exact pad (allI (fits size (small (max_le_iff.mp room).2)) inner) (by omega)
  | allE a i ih =>
    have ht : T ≤ h := (Nat.le_succ T).trans (enough.trans large)
    have fn := ih (max_le_iff.mp room).1 hyps laws validity names facts large
    rw [trRename,show σ ∘ atSlot i = Fin.cases (σ i) σ from
      funext (Fin.cases rfl fun _ => rfl)]
    exact pad (allE (fits size (small (max_le_iff.mp room).2)) fn (names i)) (by omega)
  | subst a f ih =>
    rw [trRename]
    refine ih room ?_ laws validity (fun i => names (f i)) ?_ large
    · intro z hz
      have t := hyps _ (List.mem_map_of_mem (f := rename f) hz)
      rwa [depth_rename] at t
    · intro z hz
      have t := facts _ (List.mem_map_of_mem (f := rename f) hz)
      rwa [trRename] at t
  | weaken a incl ih =>
    exact ih room (fun z hz => hyps _ (incl z hz)) laws validity names
      (fun z hz => facts _ (incl z hz)) large
  | enlarge a rk ht ih =>
    exact pad (ih (rk.trans room) hyps laws validity names facts large) (by omega)

/-- The original depth bound for the decoder and the progressive row. -/
theorem forceFromAt {base : Nat} (enough : T+1 ≤ base)
    (persist : PersistAt base) (dne : DNEAt base)
    (a : Deriv Δ φ r d) (room : r ≤ 4*2^246)
    (hyps : ∀ u ∈ Δ, depth u ≤ 2^246) (laws : Laws Γ w)
    (validity : Pf Γ (valid w p) T) (names : ∀ i, Pf Γ (named w (σ i)) T)
    (facts : ∀ u ∈ Δ, Pf Γ (tr w p σ u) h) (large : base ≤ h) :
    Pf Γ (tr w p σ φ) (h+20*d) :=
  forceFromBound (cap:=2^246) (by decide) enough persist dne
    a room hyps laws validity names facts large

theorem forceFrom (logic : Logic) (a : Deriv Δ φ r d) (room : r ≤ 4*2^246)
    (hyps : ∀ u ∈ Δ, depth u ≤ 2^246) (laws : Laws Γ w)
    (validity : Pf Γ (valid w p) T) (names : ∀ i, Pf Γ (named w (σ i)) T)
    (facts : ∀ u ∈ Δ, Pf Γ (tr w p σ u) h) (large : floorHeight ≤ h) :
    Pf Γ (tr w p σ φ) (h+20*d) :=
  forceFromAt (base:=floorHeight) (by decide) logic.persist logic.dne
    a room hyps laws validity names facts large

/-- At the original height, the progressive-row derivation is unchanged. -/
theorem force (logic : Logic) (a : Deriv Δ φ r d) (room : r ≤ 4*2^246)
    (hyps : ∀ u ∈ Δ, depth u ≤ 2^246) (laws : Laws Γ w)
    (validity : Pf Γ (valid w p) T) (names : ∀ i, Pf Γ (named w (σ i)) T)
    (facts : ∀ u ∈ Δ, Pf Γ (tr w p σ u) h) (large : 2^253 ≤ h) :
    Pf Γ (tr w p σ φ) (h+20*d) :=
  forceFrom logic a room hyps laws validity names facts (le_trans (by decide) large)

end Q5Bounds.Frontend.SetProof.Force
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
