import Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyDC
import Hub.CodeGroundUniversal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyDCWitness
section



/-! # Collecting the two names in a witness to the unrestricted DC failure -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Line.Ground (beforeF inductionF progressiveF)
open Force (K Pf get pad ap)
open Q5Bounds.Frontend.SetProof.Order (extra)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open private Critical.allOrder Critical.sets Critical.lim
  from Q5Bounds.Q5.Lower.Frontend.GenericZFDCDepth

variable {n d e : Nat} {Γ : List (HF.Formula n)}

open Prepared (telescope shiftSlots closeBlock telescopeDepth)
open private Prepared.Part Prepared.both Prepared.one
  from Hub.CodeRowTheory
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP
open private Order.make from Hub.CodeSetOrderPairs

variable {m r : Nat}
theorem renameAtomic (φ : HF.Formula r) (p c t : Fin n) (σ : Fin r → Fin n)
    (f : Fin n → Fin m) :
    rename f (atomic.translate φ p c t σ) =
      atomic.translate φ (f p) (f c) (f t) (f ∘ σ) := by
  induction φ generalizing n m with
  | bot => rfl
  | eq | mem =>
    rw [Atomic.translate,Atomic.translate,Line.rename_comp,Atomic.mapFive]
    rfl
  | imp φ ψ ih jh =>
    rw [Atomic.translate,Atomic.translate,rename,rename,rename,rename,
      Line.Ground.renameEntry,rename,ih,jh]
    rfl
  | all φ ih =>
    rw [Atomic.translate,Atomic.translate,rename,ih]
    have z : (Fin.cases 0 (Fin.succ ∘ f) : Fin (n+1) → Fin (m+1)) ∘
        Fin.cases 0 (Fin.succ ∘ σ) = Fin.cases 0 (Fin.succ ∘ (f ∘ σ)) :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [z]
    rfl

def forced (s C D R x t : Fin n) :=
  atomic.translate Critical.failure s C D (three R x t)

theorem renameForced (f : Fin n → Fin m) (s C D R x t : Fin n) :
    rename f (forced s C D R x t) = forced (f s) (f C) (f D) (f R) (f x) (f t) := by
  rw [forced,renameAtomic,SetArithmetic.three_map]
  rfl

def matrix : HF.Formula 9 :=
  andF (.mem 3 7) <| andF (.mem 4 7) <| andF (.mem 2 8) <| andF (.mem 0 5) <|
    andF (rename (three 1 2 2) Checks.formula) (forced 0 5 6 3 4 1)

def witness : HF.Formula 4 :=
  andF (rename (two 0 3) (Orders.setF Orders.carrierF)) <|
    andF (rename (two 1 3) (Orders.setF Orders.edgeF)) (telescope 4 5 matrix)

theorem witnessDepth : depth witness ≤ 614 := by
  have h := Critical.containerDepth
  change depth (telescope 2 2 witness) ≤ 620 at h
  rw [telescopeDepth] at h
  omega

theorem matrixDepth : depth (telescope 4 5 matrix) ≤ 614 := by
  have h := witnessDepth
  rw [witness,depth_and,depth_and] at h
  omega

theorem introduce (f : Fin 9 → Fin n)
    (hc : Pf Γ (rename (two (f 5) (f 8)) (Orders.setF Orders.carrierF)) d)
    (hd : Pf Γ (rename (two (f 6) (f 8)) (Orders.setF Orders.edgeF)) d)
    (hr : Pf Γ (.mem (f 3) (f 7)) d) (hx : Pf Γ (.mem (f 4) (f 7)) d)
    (hi : Pf Γ (.mem (f 2) (f 8)) d) (hs : Pf Γ (.mem (f 0) (f 5)) d)
    (ck : Pf Γ (rename (three (f 1) (f 2) (f 2)) Checks.formula) d)
    (z : Pf Γ (forced (f 0) (f 5) (f 6) (f 3) (f 4) (f 1)) d) :
    Pf Γ (bad (f 8)) (d+264) := by
  have k : Prepared.Part Γ (rename f matrix) d 120 := by
    simp only [matrix,Line.rename_and,Line.rename_comp,SetArithmetic.three_map,renameForced]
    exact Prepared.both (Prepared.one hr) <| Prepared.both (Prepared.one hx) <|
      Prepared.both (Prepared.one hi) <| Prepared.both (Prepared.one hs) <|
      Prepared.both (Prepared.one ck) (Prepared.one z)
  have h := matrixDepth
  have m := fits (h.trans (by decide))
  rw [telescopeDepth] at h
  have b := k (fits (by rw [depth_rename]; omega))
  have u := closeBlock (r:=4) (m:=5) (u:=matrix) (f:=f) b m
  let g := f ∘ shiftSlots 4 5
  have a : Prepared.Part Γ (rename g witness) (d+180) 48 := by
    rw [witness,Line.rename_and,Line.rename_and,Line.rename_comp,Line.rename_comp,
      SetArithmetic.two_map,SetArithmetic.two_map]
    exact Prepared.both (Prepared.one (pad hc (by omega)))
      (Prepared.both (Prepared.one (pad hd (by omega))) (Prepared.one u))
  have p := witnessDepth
  have e := a (fits (by rw [depth_rename]; omega))
  have v := closeBlock (r:=1) (m:=3) (u:=witness) (f:=g) e
    (fits (by rw [telescopeDepth]; omega))
  have j : g ∘ shiftSlots 1 3 = fun _ => f 8 :=
    funext (Fin.cases rfl fun i => i.elim0)
  rw [j] at v
  exact v

variable {s C D R x t i κ : Fin n}

def names (s t i R x C D T κ : Fin n) : Fin 9 → Fin n :=
  Fin.cases s (Fin.cases t (Fin.cases i (Fin.cases R (Fin.cases x
    (Fin.cases C (Fin.cases D (Fin.cases T (fun _ => κ))))))))

theorem byPair (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (hc : Pf Γ (rename (two C κ) (Orders.setF Orders.carrierF)) d)
    (hd : Pf Γ (rename (two D κ) (Orders.setF Orders.edgeF)) d)
    (hi : Pf Γ (.mem i κ) d) (hs : Pf Γ (.mem s C) d)
    (ck : Pf Γ (rename (three t i i) Checks.formula) d)
    (z : Pf Γ (forced s C D R x t) d) :
    Pf Γ (bad κ) (max 80 d + 312) := by
  let p := doubleton R.succ x.succ 0
  let Δ := p :: Γ.map (rename Fin.succ)
  have h : Pf Δ p 48 := get List.mem_cons_self
  have a := hc.subst Fin.succ
  have b := hd.subst Fin.succ
  have u := ck.subst Fin.succ
  have v := z.subst Fin.succ
  rw [Line.rename_comp,SetArithmetic.two_map] at a b
  rw [Line.rename_comp,SetArithmetic.three_map] at u
  rw [renameForced] at v
  have left := (E.next p).leftMem h
  have right := (E.next p).rightMem h
  have w := introduce (d:=max 80 d)
    (names s.succ t.succ i.succ R.succ x.succ C.succ D.succ 0 κ.succ)
    (pad (extra p a) (le_max_right ..)) (pad (extra p b) (le_max_right ..))
    (pad left (le_max_left ..)) (pad right (le_max_left ..))
    (pad (extra p (hi.subst Fin.succ)) (le_max_right ..))
    (pad (extra p (hs.subst Fin.succ)) (le_max_right ..))
    (pad (extra p u) (le_max_right ..)) (pad (extra p v) (le_max_right ..))
  have m : Pf Δ (rename Fin.succ (bad κ)) (max 80 d + 264) := by
    rw [bad,Line.rename_comp]
    exact w
  exact pad ((Order.make pair R x).exE m (of_decide_eq_true rfl)
    (room ((badDepth κ).trans (by decide)))) (by omega)

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyDCWitness

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyDCLocate
section


/-! # Reducing the localization premise to one instance of forced failure -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Line.Ground (beforeF inductionF progressiveF)
open Force (K Pf get pad ap)
open Q5Bounds.Frontend.SetProof.Order (extra)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open private Critical.allOrder Critical.sets Critical.lim
  from Q5Bounds.Q5.Lower.Frontend.GenericZFDCDepth

variable {n d e : Nat} {Γ : List (HF.Formula n)}

open Prepared (telescope shiftSlots openBlock telescopeDepth)

/-- In slots s, R, x, t, i, C, D, κ the condition s is valid and
    forces the full failure, including DC below t. -/
def recordF : HF.Formula 8 :=
  andF (.mem 0 5) (forced 0 5 6 1 2 3)

def failureF := telescope 5 3 recordF

private theorem failSmall : depth Critical.failure ≤ 120 := by
  simp only [Critical.failure,depth,depth_and,depth_ex,depth_rename]
  decide +kernel

private theorem smallRecord {u : HF.Formula 8} {y : Nat}
    (a : depth u ≤ 86 + 4 * y) (b : y ≤ 120) :
    depth (andF (.mem 0 5) u) ≤ 574 := by
  rw [depth_and,depth]
  omega

private theorem recordDepth : depth recordF ≤ 574 :=
  smallRecord (Critical.forceDepth Critical.failure (0 : Fin 8) 5 6 (three 1 2 3)) failSmall

private theorem smallScope {u : HF.Formula 8} (sm : depth u ≤ 574) :
    depth (telescope 5 3 u) ≤ 583 := by
  rw [telescopeDepth]
  exact Nat.add_le_add_right sm _

theorem failureDepth : depth failureF ≤ 583 := smallScope recordDepth

theorem fromFailure {Δ : List (HF.Formula 5)} (eql : Order.EqEnv Δ)
    (pair : Order.pairLaw 5 ∈ Δ)
    (c : Pf Δ (rename (two 2 4) (Orders.setF Orders.carrierF)) d)
    (r : Pf Δ (rename (two 3 4) (Orders.setF Orders.edgeF)) d)
    (hi : Pf Δ (.mem 1 4) d) (t : Pf Δ test d) (h : Pf Δ failureF d) :
    Pf Δ (bad 4) (max 80 d + 459) := by
  let f := shiftSlots 5 3
  let Θ := recordF :: Δ.map (rename f)
  have j : Force.extend f Δ Θ := fun _ ha => .tail _ (List.mem_map_of_mem ha)
  have a := Force.carry j c
  have b := Force.carry j r
  have u := Force.carry j t
  rw [Line.rename_comp,SetArithmetic.two_map] at a b
  rw [test,Line.rename_comp,SetArithmetic.three_map] at u
  have p : Pf Θ recordF 0 := get List.mem_cons_self
  have fit := fits (recordDepth.trans (by decide))
  have s : Pf Θ (.mem 0 5) 24 := p.left fit
  have v : Pf Θ (forced 0 5 6 1 2 3) 24 := p.right fit
  have y := byPair (s:=0) (C:=5) (D:=6) (R:=1) (x:=2) (t:=3) (i:=4) (κ:=7)
    (eql.map j) (j _ pair) (pad a (le_max_right 80 d))
    (pad b (le_max_right 80 d)) (pad (Force.carry j hi) (le_max_right 80 d))
    (pad s (by omega)) (pad u (le_max_right 80 d)) (pad v (by omega))
  have w : Pf Θ (rename f (bad 4)) (max 80 d + 312) := by
    rw [bad,Line.rename_comp]
    exact pad y (by omega)
  exact pad (openBlock (n:=5) (m:=3) (u:=recordF) (v:=bad 4) h w
    (room (failureDepth.trans (by decide))) (room ((badDepth 4).trans (by decide)))) (by omega)

def withLength (Δ : List (HF.Formula 3)) : List (HF.Formula 4) :=
  .mem 0 3 :: beforeF predicate :: Δ.map (rename Fin.succ)

def withCheck (Δ : List (HF.Formula 3)) : List (HF.Formula 5) :=
  success.imp .bot :: test :: (withLength Δ).map (rename Fin.succ)

private theorem abstractFailure {Δ : List (HF.Formula 3)}
    {H : HF.Formula 4} {P Q B : HF.Formula 5}
    (sm : depth (.all (.imp H (.imp (.mem 0 3)
      (.all (P.imp ((Q.imp .bot).imp B)))))) ≤ 632)
    (h : Pf (Q.imp .bot :: P ::
       (HF.Formula.mem 0 (3 : Fin 4) :: H :: Δ.map (rename Fin.succ)).map (rename Fin.succ)) B d) :
    Pf Δ (.all (.imp H (.imp (.mem 0 3)
      (.all (P.imp ((Q.imp .bot).imp B)))))) (d+16) := by
  apply h.impI.impI.allI.impI.impI.allI.enlarge _ le_rfl
  simp only [price,K,depth] at sm ⊢
  omega

/-- Only the assertion on the three witnesses remains in the open scope.
    Their container is supplied by the original Pairing and equality laws. -/
theorem locateOfFailure {Δ : List (HF.Formula 3)} (eql : Order.EqEnv Δ)
    (pair : Order.pairLaw 3 ∈ Δ) (c : Pf Δ carrier d) (r : Pf Δ relation d)
    (h : Pf (withCheck Δ) failureF d) :
    Pf Δ locate (max 80 d + 475) := by
  have j : Force.extend Fin.succ Δ (withLength Δ) :=
    fun _ i => .tail _ (.tail _ (List.mem_map_of_mem i))
  have k : Force.extend Fin.succ (withLength Δ) (withCheck Δ) :=
    fun _ i => .tail _ (.tail _ (List.mem_map_of_mem i))
  have a := Force.carry k (Force.carry j c)
  have b := Force.carry k (Force.carry j r)
  rw [carrier,Line.rename_comp,Line.rename_comp,SetArithmetic.two_map] at a
  rw [relation,Line.rename_comp,Line.rename_comp,SetArithmetic.two_map] at b
  have t : Pf (withCheck Δ) test d := get (.tail _ List.mem_cons_self)
  have u : Pf (withCheck Δ) (.mem 1 4) d :=
    get (k (.mem 0 3) List.mem_cons_self)
  have v := fromFailure ((eql.map j).map k) (k _ (j _ pair)) a b u t h
  exact abstractFailure (H:=beforeF predicate) (P:=test) (Q:=success) (B:=bad 4) locateDepth v

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyDCLocate
