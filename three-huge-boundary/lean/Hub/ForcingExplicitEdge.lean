import Hub.ForcingGraphEarlyMove

/- Transfer along a specified pair of section names when an exact edge is available. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

open Stored
open private Stored.getEdge from Hub.ForcingGraphDownBase
open private Stored.grow from Hub.ForcingGraphEntrySet
open GraphSetup (names)

private theorem record {g : C F} {x z b y : Idx F}
    (h : Lowering Γ g z b d) (hd : d ≤ 12) (hx : H Γ x 500) (hz : H Γ y 500)
    (lt : D Γ (lit x z) 500) (row : Deduction Γ (liveEdge g x t) 0 0)
    (eq : Deduction Γ (ep y t) 16000 14012) :
    D Γ (J b x y) 50110 := by
  have ex := Stored.reflexive h.m.l (d:=30000) (by omega) (Stored.grow hx)
  have recd : D Γ (Stored.raw g z x y x t) 30200 := by
    apply (lt.andI (row.left.andI (row.right.andI (ex.andI eq)))).enlarge _ (by decide)
    have i := epRank x x
    have j := epRank y t
    have f : formulaRank (ScopeCalculus.edge (.fvar g) (nm x) (nm t)) = 0 := rfl
    simp only [formulaRank,Graph.litRank,guardRank,f,K]; omega
  have read := Stored.specialise (d:=50100) (Stored.grow h.lawProof (by omega)) (Stored.grow hx) (Stored.grow hz)
  apply (read.backward.mp (Stored.pack recd)).enlarge _ (by decide)
  have i := rankJ b x y
  have j := rankStored g z x y
  simp only [formulaRank,K]; omega

private theorem link {ρ : VariableRenaming names F} {x y z b u v : Idx F}
    (h : Lowering Γ (ρ .here) z b (4+d)) (hd : d ≤ 6)
    (tests : TestScope Γ ρ (116+d)) (pairs : Merge.pairs Γ 135)
    (len : F.length ≤ 90) (short : Γ.length ≤ 90)
    (source : Deduction Γ (sectionAt x u) 16000 100)
    (target : Deduction Γ (sectionAt y v) 16000 200)
    (edgeAt : Deduction Γ (edge (.fvar (ρ .here)) (nm u) (nm v)) 5961 180)
    (hx : H Γ x 250) (hy : H Γ y 200) (row : D Γ (lit x z) 350) :
    D Γ (J b x y) 51000 := by
  let Q := liveEdge (up (ρ .here)) (up x) .here
  let Δ := Q :: liftHyps .raw Γ
  have s : Deduction Δ Q 0 0 := .hyp .here
  have eq : Deduction Δ (ep (up y) .here) 16000 14012 := by
    have test := (tests.lift .raw).weaken Q
    have src := (source.lift .raw).weaken Q
    have dst := (target.lift .raw).weaken Q
    rw [Compose.weaken,rSection] at src dst
    have k := carrySection (ι:=fun i => .there (ρ i)) (x:=up x) (y:=.here) (s:=up u) (t:=up v) (d:=d)
      (by rw [show 118 + d = 116 + d + 1 + 1 by omega]; exact test) hd
      (s.left.enlarge (of_decide_eq_true rfl) (by decide))
      (((edgeAt.lift .raw).weaken Q).enlarge le_rfl (by decide)) (src.enlarge le_rfl (by decide))
    have i := (Merge.liftPairs .raw pairs).weaken Q
    exact agree (up y) .here (up v) (i.enlarge le_rfl (by decide))
      (by simp only [List.length_cons]; omega)
      (by simp only [Δ,liftHyps,List.length_map,List.length_cons]; omega)
      (dst.enlarge le_rfl (by decide)) k
  have body : D Δ ((J b x y).weakenFree Kind.raw) 50110 := by
    rw [Compose.weaken,rJ]
    exact record (t:=.here) (x:=up x) (y:=up y) (h.lift.weaken Q) (by omega)
      (Stored.grow ((hx.lift .raw).weaken _)) (Stored.grow ((hy.lift .raw).weaken _))
      (Stored.grow ((row.lift .raw).weaken _)) s eq
  have e := Stored.getEdge h (t:=x) (by omega) (Stored.grow row)
  apply (e.exE (b:=Q) (q:=J b x y) body).enlarge _ (by decide)
  have r := rankJ b x y
  have k : formulaRank Q = 11 := rfl
  unfold K; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
