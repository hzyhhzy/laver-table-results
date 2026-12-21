import Hub.CodeForceCongruence
import Hub.CodeRowTheory
import Hub.CodeSetBlock
import Hub.CodeEquationForward

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePreparedScreen
section


/-! # Screening the checked input by reflecting any forced rejection -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Line.Ground (premise readout)
open Force
open private Line.rename_comp from Hub.ClassCost

open private Line.rename_and from Hub.ClassCost
open Search (matrix someNat)

namespace RejectSize
open MatrixEval RejectPath
open Line.ScreenDepth
open private Line.ScreenDepth.plainCost Line.ScreenDepth.instCost Line.ScreenDepth.unaryCost
  Line.ScreenDepth.numCost Line.ScreenDepth.coreCost Line.ScreenDepth.matchCost
  from Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth

theorem total : cost MatrixEval.reject ≤ 2^235 + 1000000000 := by
  rw [MatrixEval.reject, cost, RejectRoot.Numeric.combined, cost, Unary.full, cost,
    Unary.combined, cost, Inst.combined, cost]
  have a := Line.ScreenDepth.plainCost
  have b := Line.ScreenDepth.instCost
  have c := Line.ScreenDepth.unaryCost
  have d := Line.ScreenDepth.numCost
  have e := Line.ScreenDepth.coreCost
  have f := Line.ScreenDepth.matchCost
  omega

private theorem arithmetic {a b : Nat} (h : a ≤ 1020+400*b)
    (g : b ≤ 2^235+1000000000) : a+2048 ≤ 2^244 := by omega

theorem search : depth (Line.searchF MatrixEval.reject)+2048 ≤ 2^244 :=
  arithmetic (search_depth _) total

private theorem inner {r : Nat} (u : HF.Formula (r+1)) : depth u ≤ depth (someNat u) := by
  rw [someNat,depth_ex,depth_and]
  omega

private theorem two {u : HF.Formula 3} (h : depth (Search.bothNat u)+2048 ≤ 2^244) :
    depth (someNat u)+2048 ≤ 2^244 :=
  (Nat.add_le_add_right (inner (someNat u)) 2048).trans h

theorem searchEq (P : MatrixEval.P) : Line.searchF P = Search.bothNat (matrix P) := rfl

theorem first : depth (someNat (matrix MatrixEval.reject))+2048 ≤ 2^244 :=
  two (u:=matrix MatrixEval.reject)
    (Eq.mp (congrArg (fun x => depth x+2048 ≤ 2^244) (searchEq _)) search)

private theorem unSomeDepth (u : HF.Formula 3)
    (h : depth (someNat u)+2048 ≤ 2^244) : depth u+2048 ≤ 2^244 :=
  (Nat.add_le_add_right (inner u) 2048).trans h

theorem last : depth (matrix MatrixEval.reject)+2048 ≤ 2^244 :=
  unSomeDepth (matrix MatrixEval.reject) first

end RejectSize

variable {n r : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}
    {σ : Fin r → Fin n}

/-- The two descents share the same stronger condition, so the height
charges only the larger of their two branches. -/
theorem bothForced {a b : HF.Formula r} (L : Laws Γ w)
    (v : Pf Γ (valid w p) T) (sa : depth a ≤ T) (sb : depth b ≤ T)
    (h : Pf Γ (tr w p σ a) (2^252+4096)) (g : Pf Γ (tr w p σ b) (2^252+4096)) :
    Pf Γ (tr w p σ (andF a b)) floorHeight := by
  have da : depth (a.imp (N b)) ≤ B+3 := by simp only [depth]; unfold B; unfold T at *; omega
  have db : depth (N b) ≤ B+3 := by simp only [depth]; unfold B; unfold T at *; omega
  have ι := intoBelow Γ w p σ (a.imp (N b))
  have laws : Laws (below Γ w p σ (a.imp (N b))) (w.map Fin.succ) := Force.Laws.map L ι
  have u := topValid Γ w p σ (a.imp (N b))
  have old := carryValid ι v
  have link := pad (topEdge Γ w p σ (a.imp (N b))) (Nat.le_add_right _ 5)
  have move {c : HF.Formula r} (sc : depth c ≤ T) (f : Pf Γ (tr w p σ c) (2^252+4096)) :
      Pf (below Γ w p σ (a.imp (N b))) (tr (w.map Fin.succ) 0 (Fin.succ ∘ σ) c)
        (2^252+4096+9*T+20) := by
    have t := down laws (sc.trans (by decide)) old u link (carryTr ι f)
    exact pad t (by unfold T at *; omega)
  have refl := Force.self laws u
  have neg := Force.mp (a:=a) (b:=N b) (da.trans (by omega))
    (topForced Γ w p σ (a.imp (N b))) (pad u (by decide : T ≤ 2^252+4096+9*T+20))
    (pad refl (by decide)) (move sa h)
  have bad := Force.mp (a:=b) (b:=.bot) (db.trans (by omega)) neg
    (pad u (by decide : T ≤ 2^252+4096+9*T+20)) (pad refl (by decide)) (move sb g)
  exact pad (impI (a:=a.imp (N b)) (b:=.bot) (Γ:=Γ) (p:=p) (σ:=σ) (w:=w)
    (by rw [depth,depth]; omega) bad) (by decide)

def denialScope (Γ : List (HF.Formula n)) (w : Site n) (p x : Fin n) :=
  below Γ w p (fun _ => x) (Line.searchF MatrixEval.reject)

private theorem negative {x z : Fin n} {u : HF.Formula 1} (L : Laws Γ w)
    (v : Pf Γ (valid w p) T) (sm : depth u+2048 ≤ T)
    (live : Pf Γ (tr w p (fun _ => x) (VonNeumannArithmetic.number (0 : Fin 1))) (2^252))
    (a : Pf Γ (rename (fun _ => z) (andF (VonNeumannArithmetic.number 0) (N u))) T)
    (back : Pf (below Γ w p (fun _ => x) u) (rename (fun _ => z.succ) u) (2^252+4000)) :
    Pf Γ (tr w p (fun _ => x) (andF (VonNeumannArithmetic.number 0) (N u))) floorHeight := by
  have na : depth (VonNeumannArithmetic.number (0 : Fin 1)) ≤ T := by decide +kernel
  have nb : depth (N u) ≤ T := by rw [N,depth,depth]; omega
  have room : price (rename (fun _ => z) (andF (VonNeumannArithmetic.number 0) (N u))) ≤ K := by
    rw [price,depth_rename,depth_and]
    unfold K
    unfold T at na nb
    omega
  rw [Line.rename_and] at a room
  have i := intoBelow Γ w p (fun _ => x) u
  have no := carry i (a.right room)
  rw [Line.rename_comp,N,rename] at no
  have bad := ap no back
  have neg := impI (a:=u) (b:=.bot) (Γ:=Γ)
    (p:=p) (σ:=fun _ => x) (w:=w) (nb.trans (by decide)) bad
  exact bothForced L v na nb (pad live (by decide)) (pad neg (by decide))

/-- The only matrix obligation is a return deduction for rejection on a
fresh stronger condition. The original input stays in the old slot. -/
theorem screened {x z : Fin n} (L : Laws Γ w) (v : Pf Γ (valid w p) T)
    (live : Pf Γ (tr w p (fun _ => x) (VonNeumannArithmetic.number (0 : Fin 1))) (2^252))
    (a : Pf Γ (rename (fun _ => z) Line.acceptable) T)
    (back : Pf (denialScope Γ w p x) (rename (fun _ => z.succ)
      (Line.searchF MatrixEval.reject)) (2^252+4000)) :
    Pf Γ (tr w p (fun _ => x) Line.acceptable) floorHeight :=
  negative (x:=x) (z:=z) L v RejectSize.search live a back

end Q5Bounds.Frontend.SetProof.Prepared
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePreparedScreen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetSearchData
section



/-! # The order and check name in the return hypotheses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename three)
open GraphKit (depth depth_and)
open private CodeInduction.Line.rename_comp from Hub.ClassCost

private theorem parts {p q t s : HF.Formula 12} {Δ : List (HF.Formula 12)}
    (h : Deriv Δ (andF p (andF q (andF t s))) 0 0)
    (small : depth (andF p (andF q (andF t s))) ≤ 760) :
    Deriv Δ p (2^256) 24 ∧ Deriv Δ q (2^256) 48 ∧ Deriv Δ t (2^256) 72 := by
  have a := h.enlarge (Nat.zero_le (2^256)) le_rfl
  have cap : price (andF p (andF q (andF t s))) ≤ 2^256 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 small) 24).trans (by decide)
  have b := a.right cap
  have lower : price (andF q (andF t s)) ≤ 2^256 := by
    rw [price,depth_and] at cap
    rw [price]
    omega
  have c := b.right lower
  exact ⟨a.left cap,b.left lower,c.left (by rw [price,depth_and] at lower; rw [price]; omega)⟩

def ordered : HF.Formula 12 := rename (three 1 2 3) Link.orderF
def input : HF.Formula 12 := rename (three 4 11 11) GraphKit.Checks.formula
def forced (u : HF.Formula 3) : HF.Formula 12 :=
  rename (Atomic.five 0 1 2 3 4) (Restricted.test atomic (bothNat u))

private theorem forced_eq : forcedF = forced (matrix MatrixEval.check) := by
  rw [forcedF,CodeInduction.Line.Ground.positive,CodeInduction.Line.Ground.renamedTest,
    CodeInduction.Line.rename_comp]
  unfold forced
  apply congrArg (fun σ => rename σ (Restricted.test atomic (bothNat (matrix MatrixEval.check))))
  funext j
  repeat' first | rfl | exact Fin.elim0 j | refine Fin.cases ?_ ?_ j <;> clear j <;> try intro j

variable (Ω : List (HF.Formula 1))

abbrev context := returning ++ raised Ω

theorem data : Deriv (context Ω) ordered (2^256) 24 ∧
    Deriv (context Ω) input (2^256) 48 ∧ Deriv (context Ω) (.mem 4 3) (2^256) 72 := by
  have h : Deriv (context Ω) Link.dataF 0 0 :=
    .hyp (List.mem_append.mpr (.inl (.tail _ (.tail _ List.mem_cons_self))))
  exact parts h Link.data_depth

theorem valid : Deriv (context Ω) (.mem 0 1) 0 0 :=
  .hyp (List.mem_append.mpr (.inl (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem numeric : Deriv (context Ω) (number 11) 0 0 :=
  .hyp (List.mem_append.mpr (.inl (.tail _ List.mem_cons_self)))

theorem positive : Deriv (context Ω) (forced (matrix MatrixEval.check)) 0 0 := by
  rw [← forced_eq]
  exact .hyp (List.mem_append.mpr (.inl List.mem_cons_self))

end Q5Bounds.Frontend.SetProof.Search
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetSearchData

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetSearchSlots
section



/-! # Specialising unary background principles to physical verifier slots -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing (Decoder)
open GraphKit (depth depth_rename)
open SetArithmetic (rename three)

variable {n r k d : Nat} {Δ : List (HF.Formula r)}

private theorem bindAt {σ : Fin n → Fin r} {p : HF.Formula (n+1)}
    (a : Deriv Δ (rename σ (.all p)) k d) (i : Fin r) :
    Deriv Δ (rename (Fin.cases i σ) p) (max k (price (.all p))) (d+2) :=
  (a.enlarge (le_max_left ..) le_rfl).specialise i (le_max_right ..)

def fiveSlots : Fin 6 → Fin 12 :=
  Fin.cases 0 (Fin.cases 1 (Fin.cases 2 (Fin.cases 3 (Fin.cases 4 (fun _ => Fin.last 11)))))

def orderSlots : Fin 4 → Fin 12 :=
  Fin.cases 1 (Fin.cases 2 (Fin.cases 3 (fun _ => Fin.last 11)))

variable {Ω : List (HF.Formula 1)}

private theorem fromRaised {p : HF.Formula 1} (h : p ∈ Ω) :
    Deriv (returning ++ raised Ω) (last p) 0 0 :=
  .hyp (List.mem_append.mpr (.inr (List.mem_map_of_mem h)))

theorem fiveAt {p : HF.Formula 6} (h : HF.Formula.all (.all (.all (.all (.all p)))) ∈ Ω)
    (small : depth p ≤ 2^253) :
    Deriv (returning ++ raised Ω) (rename fiveSlots p) (2^256) 10 := by
  have a := fromRaised h
  unfold last at a
  apply (bindAt (bindAt (bindAt (bindAt (bindAt a 4) 3) 2) 1) 0).enlarge
  · simp only [price,depth]
    omega
  · exact le_rfl

theorem threeAt {p : HF.Formula 4} (h : HF.Formula.all (.all (.all p)) ∈ Ω)
    (small : depth p ≤ 2^253) :
    Deriv (returning ++ raised Ω) (rename orderSlots p) (2^256) 6 := by
  have a := fromRaised h
  unfold last at a
  apply (bindAt (bindAt (bindAt a 3) 2) 1).enlarge
  · simp only [price,depth]
    omega
  · exact le_rfl

end Q5Bounds.Frontend.SetProof.Search
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetSearchSlots

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetSearchMap
section



/-! # Mapping a two-witness numerical search through a pointwise law -/
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)

variable {n k d : Nat} {Δ : List (HF.Formula n)}

private theorem push {p : HF.Formula n} (a : Deriv Δ p k d) (q : HF.Formula n) :
    Deriv (q :: Δ) p k d :=
  a.weaken fun _ h => List.mem_cons_of_mem _ h

private theorem useHead (p : HF.Formula n) (Δ : List (HF.Formula n)) (k d : Nat) :
    Deriv (p :: Δ) p k d :=
  (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) (Nat.zero_le _)

private theorem mapSome {p q : HF.Formula (n+1)}
    (rule : Deriv Δ (.all (.imp (number 0) (.imp p q))) k d)
    (src : Deriv Δ (someNat p) k d)
    (a : price (someNat p) + 64 ≤ k) (b : price (someNat q) + 64 ≤ k) :
    Deriv Δ (someNat q) k (d+128) := by
  let t := andF (number 0) p
  let Θ := Δ.map (rename Fin.succ)
  have h := useHead t Θ k 0
  have num := h.left (by simp only [price,someNat,depth_ex] at a ⊢; omega)
  have val := h.right (by simp only [price,someNat,depth_ex] at a ⊢; omega)
  have law := push rule.fresh t
  have out : Deriv (t :: Θ) q k (d+28) := by
    apply ((law.mp num).mp val).enlarge
    · simp only [price,someNat,depth_ex,depth_and,depth] at a b ⊢
      omega
    · omega
  have body := num.andI out (by simp only [price,someNat,depth_ex] at b ⊢; omega)
  have go := body.exFresh (by exact le_trans (Nat.le_add_right _ 64) b)
  exact (src.exE (q := someNat q) go a b).enlarge le_rfl (by omega)

/-- Open both numerical witnesses, apply the matrix implication to the
fresh values, and introduce the same values in the resulting search. -/
theorem mapBoth {p q : HF.Formula (n+2)}
    (rule : Deriv Δ (pointwise p q) k d) (src : Deriv Δ (bothNat p) k d)
    (a : price (bothNat p) + 128 ≤ k) (b : price (bothNat q) + 128 ≤ k) :
    Deriv Δ (bothNat q) k (d+267) := by
  let t := number (0 : Fin (n+1))
  let Θ := Δ.map (rename Fin.succ)
  have law : Deriv (t :: Θ) (.all (.imp (number 0) (.imp p q))) k (d+3) := by
    unfold pointwise at rule
    apply ((push rule.fresh t).mp (useHead t Θ k 0)).enlarge
    · simp only [price,bothNat,someNat,depth_ex,depth_and,depth] at a b ⊢
      omega
    · omega
  have x : price (someNat p) + 64 ≤ k := by
    simp only [price,bothNat,someNat,depth_ex,depth_and] at a ⊢
    omega
  have y : price (someNat q) + 64 ≤ k := by
    simp only [price,bothNat,someNat,depth_ex,depth_and] at b ⊢
    omega
  have inner := mapSome (push law (someNat p)) (useHead _ _ k (d+3)) x y
  have outer : Deriv Δ (.all (.imp t (.imp (someNat p) (someNat q)))) k (d+139) := by
    apply (inner.impI.impI.allI (Δ := Δ)).enlarge
    · simp only [price,bothNat,someNat,depth_ex,depth_and,depth,t] at a b ⊢
      omega
    · omega
  exact mapSome outer (src.enlarge le_rfl (by omega)) (by unfold bothNat at a; omega)
    (by unfold bothNat at b; omega)

end Q5Bounds.Frontend.SetProof.Search
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetSearchMap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetSearchRename
section



/-! # The two fresh numbers and the original input slot -/
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit (depth_rename)
open SetArithmetic (rename three)
open private CodeInduction.Line.rename_comp from Hub.ClassCost

variable {n r k d : Nat} {Δ : List (HF.Formula 12)}

private def underTwo (σ : Fin n → Fin r) : Fin (n+2) → Fin (r+2) :=
  Fin.cases 0 (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ σ))

private theorem moveBoth (σ : Fin n → Fin r) (p : HF.Formula (n+2)) :
    rename σ (bothNat p) = bothNat (rename (underTwo σ) p) := rfl

private theorem movePoint (σ : Fin n → Fin r) (p q : HF.Formula (n+2)) :
    rename σ (pointwise p q) =
      pointwise (rename (underTwo σ) p) (rename (underTwo σ) q) := rfl

private theorem rightEq (u : HF.Formula 3) :
    rename orderSlots (bothNat (rename (three 0 1 5) u)) = last (bothNat u) := by
  rw [moveBoth,CodeInduction.Line.rename_comp,last,moveBoth]
  apply congrArg bothNat
  apply congrArg (fun σ => rename σ u)
  funext i
  repeat' first | rfl | exact Fin.elim0 i | refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i

theorem atInput {u : HF.Formula 3}
    (law : Deriv Δ (rename orderSlots
      (pointwise (checked u) (rename (three 0 1 5) u))) k d)
    (src : Deriv Δ (rename orderSlots (bothNat (checked u))) k d)
    (a : price (bothNat (checked u)) + 128 ≤ k) (b : price (bothNat u) + 128 ≤ k) :
    Deriv Δ (last (bothNat u)) k (d+267) := by
  rw [← rightEq]
  rw [moveBoth] at src ⊢
  rw [movePoint] at law
  apply mapBoth law src
  · rw [← moveBoth,price,depth_rename]
    exact a
  · rw [← moveBoth,rightEq,last,price,depth_rename]
    exact b

end Q5Bounds.Frontend.SetProof.Search
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetSearchRename

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetSearchOutput
section




/-! # A priced derivation of the numerical readout from two uniform principles -/
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower
open LaverWA0
open VonNeumannArithmetic (number)
open SetArithmetic (rename three three_map)
open Source.Forcing (Decoder)
open Q5Bounds.Choice.SetForcing
open private CodeInduction.Line.rename_comp CodeInduction.Line.rename_number
  from Hub.ClassCost

variable {n r : Nat} {Δ : List (HF.Formula 12)} {Ω : List (HF.Formula 1)}
  {u : HF.Formula 3}

private theorem mapImp (σ : Fin n → Fin r) (p q : HF.Formula n) :
    rename σ (.imp p q) = .imp (rename σ p) (rename σ q) := rfl

private theorem mapMem (σ : Fin n → Fin r) (i j : Fin n) :
    rename σ (.mem i j) = .mem (σ i) (σ j) := rfl

private theorem obtainNumbers
    (h : Deriv Δ (rename fiveSlots (extractBody u)) (2^256) 10)
    (o : Deriv Δ ordered (2^256) 24)
    (v : Deriv Δ (.mem 0 1) 0 0) (live : Deriv Δ (.mem 4 3) (2^256) 72)
    (c : Deriv Δ input (2^256) 48)
    (z : Deriv Δ (number 11) 0 0) (p : Deriv Δ (forced u) 0 0) :
    Deriv Δ (rename orderSlots (bothNat (checked u))) (2^256) 76 := by
  simp only [extractBody,mapImp,mapMem,CodeInduction.Line.rename_comp,
    CodeInduction.Line.rename_number,three_map,Atomic.mapFive,Decoder.four_map] at h
  exact ((((((h.mp o).mp v).mp live).mp c).mp z).mp p).enlarge (by decide) (by decide)

private theorem reflectNumbers
    (h : Deriv Δ (rename orderSlots (reflectBody u)) (2^256) 6)
    (o : Deriv Δ ordered (2^256) 24)
    (z : Deriv Δ (number 11) 0 0) :
    Deriv Δ (rename orderSlots
      (pointwise (checked u) (rename (three 0 1 5) u))) (2^256) 76 := by
  simp only [reflectBody,mapImp,CodeInduction.Line.rename_comp,
    CodeInduction.Line.rename_number,three_map] at h
  exact ((h.mp o).mp z).enlarge (by decide) (by decide)

/-- The first principle provides ground witnesses but leaves the matrix
under forcing. The second is used on those same witnesses. -/
theorem outputAt (extract : extractF (matrix MatrixEval.check) ∈ Ω)
    (reflect : reflectF MatrixEval.check ∈ Ω) :
    Deriv (returning ++ raised Ω) outputF (2^256) 343 := by
  obtain ⟨o,c,live⟩ := data Ω
  have a := fiveAt (p := extractBody (matrix MatrixEval.check)) extract
    (extractDepth matrixBound)
  have b := threeAt (p := reflectBody (matrix MatrixEval.check)) reflect
    (reflectDepth matrixBound)
  have src := obtainNumbers a o (valid Ω) live c (numeric Ω) (positive Ω)
  have law := reflectNumbers b o (numeric Ω)
  exact atInput law src (checkedPrice matrixBound) (matrixPrice matrixBound)

theorem output (extract : extractF (matrix MatrixEval.check) ∈ Ω)
    (reflect : reflectF MatrixEval.check ∈ Ω) :
    Deriv (returning ++ raised Ω) outputF (2^256) (2^254) :=
  (outputAt extract reflect).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.Search
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetSearchOutput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeExtractNumeral
section




/-! # Moving a forced existential to a checked ground number

The input tuple of names stays fixed through both refinements. Only the
new name needs to be replaced by the check of a ground number.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and depth_ex)
open private Line.rename_comp from Hub.ClassCost
open private Search.numDepth from Hub.CodeRowTheory

variable {n r d e : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p x y : Fin n}
    {σ : Fin r → Fin n} {u : HF.Formula (r+1)} {goal : HF.Formula n}

private theorem useCheck (laws : Laws Γ w) (eqs : Congruence Γ w)
    (small : depth u ≤ 2^244) (v : Pf Γ (valid w p) T)
    (names : ∀ i, Pf Γ (named w (σ i)) (T+64)) (live : Pf Γ (named w x) (T+64))
    (checked : Pf Γ (named w y) T) (equal : Pf Γ (tr w p (two x y) (.eq 0 1)) T)
    (h : Pf Γ (tr w p (Fin.cases x σ) u) (2^248)) :
    Pf Γ (tr w p (Fin.cases y σ) u) (2^252) := by
  have valid' := pad v (Nat.le_add_right T 64)
  refine substitute laws eqs (small.trans (by decide)) valid' ?_ ?_ ?_ h
  · intro i
    exact Fin.cases live names i
  · intro i
    exact Fin.cases (pad checked (by omega)) names i
  · intro i
    exact Fin.cases (pad equal (by decide)) (fun j => Congruence.refl eqs valid' (names j)) i

/-- One ground number and its live check name suffice to continue.
All previously given arguments retain their original names. -/
theorem decideSomeNat (o : Preorder Γ w) (laws : Laws Γ w) (eqs : Congruence Γ w)
    (dec : Decisions Γ w) (v : Pf Γ (valid w p) T)
    (names : ∀ i, Pf Γ (named w (σ i)) (T+64))
    (small : depth u ≤ 2^244) (room : price goal + 64 ≤ K)
    (h : Pf Γ (tr w p σ (Search.someNat u)) e)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      extend f Γ Δ → ∀ a y t, Pf Δ (number a) T → Pf Δ (checkAt y a) T →
      Pf Δ (named (w.map f) y) T → Pf Δ (valid (w.map f) t) T →
      Pf Δ (tr (w.map f) t (Fin.cases y (f ∘ σ)) u) (2^252) →
      Pf Δ (rename f goal) d) :
    Pf Γ goal (max (max e d) (2^248) + 256) := by
  have bound : depth (Search.someNat u) ≤ B+4 := by
    have l := Search.numDepth (0 : Fin (r+1))
    rw [Search.someNat,depth_ex,depth_and]
    unfold B
    omega
  apply pad (d:=max (max e (max d (2^248+3)+144)) T + 96) _ (by unfold T; omega)
  apply openSomeNat (d:=max d (2^248+3)+144) o v bound (by omega) h
  intro m Δ f i x q live hq _ num hit
  have pick := Decisions.apply (dec.map i) hq live num
  have cheap : price (rename f goal) + 64 ≤ K := by
    simpa only [price,depth_rename] using room
  apply openDecision (d:=d) cheap pick
  intro l Λ g j a y t ht link ground check namedY equal
  have k := comp i j
  have localLaws : Laws Λ (w.map (g ∘ f)) := laws.map k
  have localEqs : Congruence Λ (w.map (g ∘ f)) := eqs.map k
  have previous := carryValid j hq
  have now := carryTr j hit
  have forced := decisionDown (Laws.map (laws.map i) j) small previous ht link now
  have shift : g ∘ Fin.cases x (f ∘ σ) =
      Fin.cases (g x) ((g ∘ f) ∘ σ) := funext (Fin.cases rfl (fun _ => rfl))
  rw [shift] at forced
  have old : ∀ b, Pf Λ (named (w.map (g ∘ f)) ((g ∘ f) (σ b))) (T+64) :=
    fun b => carry k (names b)
  have live' := carry j live
  have out := useCheck (σ:=(g ∘ f) ∘ σ) localLaws localEqs small ht old live' namedY equal forced
  rw [Line.rename_comp]
  exact body k a y t ground check namedY ht out

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeExtractNumeral

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetExtractDepth
section


/-! # Rank cost of a single numerical witness with one or two parameters -/
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_ex depth_and depth_rename)
open private numBound forceDepth checkedBound numDepth orderDepth
  from Hub.CodeRowTheory

variable {n : Nat} {u : HF.Formula 3}

theorem stepDepth (p : HF.Formula (n+1)) : depth (someNat p) ≤ depth p + 1010 := by
  have := numDepth (0 : Fin (n+1))
  rw [someNat,depth_ex,depth_and]
  omega

end Q5Bounds.Frontend.SetProof.Search
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetExtractDepth
