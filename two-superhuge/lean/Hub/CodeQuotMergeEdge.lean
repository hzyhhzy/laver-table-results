import Hub.CodeQuotDiagPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeEdge
section


/-! # Installing each permitted edge in the class

Uniqueness of the two coordinates makes a single reading sufficient
to certify every reading of the same code. -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open Graph
namespace Merge
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
variable {c l : C F} {x y u v a b z : R F}

open Compose (atRaw rCoord rEdge)

theorem subst {p : Form (.raw :: F)} (e : Deduction Γ (Diagonal.same a b) 1100 1040)
    (h : Deduction Γ (p.instantiateFreeTop (nm a)) 1100 d) (r : formulaRank p ≤ 100) :
    Deduction Γ (p.instantiateFreeTop (nm b)) 1100 (max d 1041 + 1) := by
  obtain ⟨u,ur,uh⟩ := e
  obtain ⟨w,wr,wh⟩ := h
  refine ⟨u.eqSubst p w,?_,?_⟩
  · rw [rank_eqSubst]; omega
  · rw [height_eqSubst]; omega

private theorem transport (h : Deduction Γ (link x y a b) 128 8)
    (ha : Deduction Γ (Diagonal.same a u) 1100 1040)
    (hb : Deduction Γ (Diagonal.same b v) 1100 1040) :
    Deduction Γ (link x y u v) 1100 1050 := by
  let p := link (up x) (up y) .here (up b)
  have g : Deduction Γ (p.instantiateFreeTop (nm a)) 1100 8 := by
    rw [atRaw,rLink]; exact h.enlarge (by decide) le_rfl
  have t := subst (p:=p) ha g ((linkRank ..).le.trans (by decide))
  rw [atRaw,rLink] at t
  let q := link (up x) (up y) (up u) .here
  have s : Deduction Γ (q.instantiateFreeTop (nm b)) 1100 1042 := by
    rw [atRaw,rLink]; exact t
  have k := subst (p:=q) hb s ((linkRank ..).le.trans (by decide))
  rw [atRaw,rLink] at k
  exact k.enlarge le_rfl (by decide)

private theorem unique (u v : R F) (w : Deduction Γ (coord (nm a) (nm b) (nm z)) 16 6)
    (h : Deduction Γ (link x y a b) 128 7) :
    Deduction Γ (readCode x y z u v) 1100 1051 := by
  let q := coord (nm u) (nm v) (nm z)
  let Δ := q :: Γ
  have i : Deduction Δ q 0 0 := .hyp .here
  have d := (uniqueAt (Γ:=Δ) a b u v z |>.mp (w.weaken _)).mp i
  have l : Deduction Δ (Diagonal.same a u) 1100 1040 := by
    apply d.left.enlarge <;> exact of_decide_eq_true rfl
  have r : Deduction Δ (Diagonal.same b v) 1100 1040 := by
    apply d.right.enlarge <;> exact of_decide_eq_true rfl
  apply (transport (h.weaken _) l r).intro.enlarge _ le_rfl
  simp only [q,formulaRank,rank_coord,linkRank]; decide

private theorem build (w : Deduction Γ (coord (nm a) (nm b) (nm z)) 0 0)
    (h : Deduction Γ (link x y a b) 64 4) :
    Deduction Γ (block x y z) 1100 1053 := by
  let Δ := liftHyps .raw (liftHyps .raw Γ)
  have t : Deduction Δ (coord (nm (up (up a))) (nm (up (up b))) (nm (up (up z)))) 0 2 :=
    (w.lift .raw).lift .raw
  have l : Deduction Δ (link (up (up x)) (up (up y)) (up (up a)) (up (up b))) 64 6 := by
    have w := (h.lift .raw).lift .raw
    simp only [Compose.weaken,rLink] at w
    exact w
  have r := unique (up .here) .here (t.enlarge (by decide) (by decide))
    (l.enlarge (by decide) (by decide))
  apply r.allI.allI.enlarge _ le_rfl
  simp only [formulaRank_all,readRank]; decide

private theorem onCode (h : Ref Γ (law c x y)) (r : Ref Γ (link x y a b)) :
    Deduction (coord (nm (up a)) (nm (up b)) top :: liftHyps .raw Γ)
      ((edge c a b).weakenFree Kind.raw) 1200 1064 := by
  let q := coord (nm (up a)) (nm (up b)) top
  let Δ := q :: liftHyps .raw Γ
  have w : Deduction Δ q 0 0 := .hyp .here
  have l : Deduction Δ (link (up x) (up y) (up a) (up b)) 64 4 := by
    have t := (Deduction.hyp r).lift .raw
    rw [Compose.weaken,rLink] at t
    exact (t.weaken q).enlarge (by decide) (by decide)
  have e := build w l
  have t : Deduction Δ (coded c a b) 1200 1060 := by
    apply (w.andI ((readLaw h q).backward.mp e)).enlarge
    · simp only [q,formulaRank,rank_belongs,predicate,blockRank,rank_coord]; decide
    · decide
  obtain ⟨p,pr,ph⟩ := t
  refine ⟨p.exIHere,?_,?_⟩
  · erw [rank_exIHere,codedRank]; exact max_le pr (by decide)
  · erw [height_exIHere]; omega

abbrev pairs (Γ : Assumptions F) (d : Nat) :=
  Deduction Γ (.fromSentence RawRelationCodes.unorderedPairs) 5961 d

theorem liftPairs (s : Kind) (p : pairs Γ d) : pairs (liftHyps s Γ) (d+1) := by
  cases F <;> exact p.lift s

theorem install (h : Ref Γ (law c x y)) (p : pairs Γ 155)
    (r : Deduction Γ (link x y a b) 128 128) :
    Deduction Γ (edge c a b) 6000 1600 := by
  have q := codeAt a b (pairAll_cost (p.weaken (link x y a b)))
  unfold codeFor at q
  have t := onCode (a:=a) (b:=b) (.there (q:=link x y a b) h) .here
  apply (r.cut (q.exE (q:=edge c a b) t)).enlarge
  · simp only [formulaRank,linkRank,edgeRank,rank_coord]; decide
  · decide

end Merge
end Q5Bounds.Frontend.CodeInduction.Quot
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeEdge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeRoot
section



/-! # Matching at the additional pair and at all old edges -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open Graph
namespace Merge
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
variable {c l : C F} {x y u v a b z : R F}

open Compose (atRaw)
open private raiseRef from Hub.CodeCoordBase

theorem splitChoice {p q r : Form F} (h : Ref Γ (p.disj q))
    (l : Deduction (p :: Γ) r 1100 d) (t : Deduction (q :: Γ) r 1100 d)
    (hp : formulaRank p ≤ 100) (hq : formulaRank q ≤ 100) (hr : formulaRank r ≤ 100) :
    Deduction Γ r 1100 (d+4) := by
  obtain ⟨a,ar,ah⟩ := l
  obtain ⟨b,br,bh⟩ := t
  refine ⟨(Proof.hyp h).orE a b,?_,?_⟩
  · simp only [orE,Proof.rank,formulaRank]; omega
  · simp only [orE,height]; omega

theorem fromEither (h : Ref Γ (either a b)) : Deduction Γ (matchBoth a b) 1100 48 := by
  apply splitChoice (p:=ready a b) (q:=ready b a) h
  · exact (fromReady .here).enlarge (by decide) (by decide)
  · have t := fromReady (Γ:=ready b a :: Γ) (x:=b) (y:=a) .here
    apply (t.right.andI t.left).enlarge
    · simp only [formulaRank,flowRank]; decide
    · decide
  · rw [readyRank]; decide
  · rw [readyRank]; decide
  · rw [bothRank]; decide

private theorem fromRoot (m : Ref Γ (matchBoth x y)) (i : Ref Γ (root x y a b)) :
    Deduction Γ (matchBoth a b) 1100 1050 := by
  have l : Deduction Γ (Diagonal.same x a) 1100 1040 := by
    apply (Deduction.hyp i).left.enlarge <;> exact of_decide_eq_true rfl
  have r : Deduction Γ (Diagonal.same y b) 1100 1040 := by
    apply (Deduction.hyp i).right.enlarge <;> exact of_decide_eq_true rfl
  let p := matchBoth .here (up y)
  have u : Deduction Γ (p.instantiateFreeTop (nm x)) 1100 0 := by
    rw [atRaw,rBoth]; exact (Deduction.hyp m).enlarge (by decide) le_rfl
  have v := subst (p:=p) l u ((bothRank ..).le.trans (by decide))
  rw [atRaw,rBoth] at v
  let q := matchBoth (up a) .here
  have t : Deduction Γ (q.instantiateFreeTop (nm y)) 1100 1042 := by
    rw [atRaw,rBoth]; exact v
  have w := subst (p:=q) r t ((bothRank ..).le.trans (by decide))
  rw [atRaw,rBoth] at w
  exact w.enlarge le_rfl (by decide)

theorem fromLink (m : Ref Γ (matchBoth x y)) (i : Ref Γ (link x y a b)) :
    Deduction Γ (matchBoth a b) 1100 1054 := by
  apply splitChoice (p:=either a b) (q:=root x y a b) i
  · exact (fromEither .here).enlarge le_rfl (by decide)
  · exact fromRoot (.there m) .here
  · rw [eitherRank]; decide
  · rw [rootRank]; decide
  · rw [bothRank]; decide

def raiseMatch (i : Ref Γ (matchBoth x y)) :
    Ref (liftHyps .raw Γ) (matchBoth (up x) (up y)) := by
  have j := raiseRef i
  rw [Compose.weaken,rBoth] at j
  exact j

theorem rootEdge (h : Ref Γ (law c x y)) (p : pairs Γ 155) :
    Deduction Γ (edge c x y) 6000 1600 := by
  have a : Deduction Γ (Diagonal.same x x) 0 0 := ⟨Proof.eqRefl _,le_rfl,le_rfl⟩
  have b : Deduction Γ (Diagonal.same y y) 0 0 := ⟨Proof.eqRefl _,le_rfl,le_rfl⟩
  have r : Deduction Γ (root x y x y) 16 2 := (a.andI b).enlarge (of_decide_eq_true rfl) le_rfl
  apply install h p
  apply (orR r).enlarge
  · simp only [formulaRank,rootRank,eitherRank]; decide
  · decide

end Merge
end Q5Bounds.Frontend.CodeInduction.Quot
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeRoot

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeInstall
section


/-! # From matches of members to edges in the new class -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open Graph
namespace Merge
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
variable {c l : C F} {x y u v a b z : R F}

open Source.Forcing.Realize.Critical.Local.Owner (opened)
open Compose (rightRank leftRank)

private theorem flip (h : Deduction Γ (either a b) 64 1) :
    Deduction Γ (either b a) 64 8 := by
  unfold either at h ⊢
  obtain ⟨p,r,t⟩ := h
  refine ⟨p.orE (Proof.orR (.hyp .here)) (Proof.orL (.hyp .here)),?_,?_⟩
  · simp only [orE,Proof.orR,Proof.orL,Proof.rank,formulaRank,readyRank]; omega
  · simp only [orE,Proof.orR,Proof.orL,height]; omega

private theorem insert (h : Ref Γ (law c x y)) (p : pairs Γ 155)
    (e : Deduction Γ (either a b) 64 8) : Deduction Γ (edge c a b) 6000 1600 := by
  apply install h p
  apply (orL e).enlarge
  · simp only [formulaRank,rootRank,eitherRank]; decide
  · decide

private theorem toRight (h : Ref Γ (law c x y)) (p : pairs Γ 153)
    (a : Deduction Γ (track u v) 64 8) :
    Deduction Γ (rightMatch c u v) 6000 1620 := by
  let q := witness (up u) (up v) .here
  let Δ := q :: liftHyps .raw Γ
  have w : Deduction Δ q 0 0 := .hyp .here
  unfold q witness at w
  have e : Deduction Δ (either (up u) .here) 64 1 := by
    apply w.right.enlarge _ le_rfl
    simp only [formulaRank,eitherRank,litRank]; decide
  have t := insert (.there (raise h)) ((liftPairs .raw p).weaken q)
    (e.enlarge le_rfl (by decide))
  have d : Deduction Δ ((rightMatch c u v).weakenFree Kind.raw) 6000 1610 := by
    obtain ⟨r,rk,rh⟩ := w.left.andI t
    refine ⟨r.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      simp only [formulaRank,litRank,edgeRank,eitherRank,sortRank] at rk ⊢
      omega
    · erw [height_exIHere]; omega
  apply (a.exE (q:=rightMatch c u v) (b:=q) d).enlarge
  · simp only [q,witRank,rightRank]; decide
  · decide

private theorem toLeft (h : Ref Γ (law c x y)) (p : pairs Γ 153)
    (a : Deduction Γ (track u v) 64 8) :
    Deduction Γ (leftMatch c v u) 6000 1620 := by
  let q := witness (up u) (up v) .here
  let Δ := q :: liftHyps .raw Γ
  have w : Deduction Δ q 0 0 := .hyp .here
  unfold q witness at w
  have e : Deduction Δ (either (up u) .here) 64 1 := by
    apply w.right.enlarge _ le_rfl
    simp only [formulaRank,eitherRank,litRank]; decide
  have t := insert (.there (raise h)) ((liftPairs .raw p).weaken q)
    (flip e)
  have d : Deduction Δ ((leftMatch c v u).weakenFree Kind.raw) 6000 1610 := by
    obtain ⟨r,rk,rh⟩ := w.left.andI t
    refine ⟨r.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      simp only [formulaRank,litRank,edgeRank,eitherRank,sortRank] at rk ⊢
      omega
    · erw [height_exIHere]; omega
  apply (a.exE (q:=leftMatch c v u) (b:=q) d).enlarge
  · simp only [q,witRank,leftRank]; decide
  · decide

private theorem child (a : Deduction Γ (flow u v) 64 1) :
    Deduction (lit .here (up u) :: liftHyps .raw Γ) (track .here (up v)) 64 8 := by
  unfold flow at a
  have r := opened a
  apply ((r.weaken (lit .here (up u))).mp (.hyp .here)).enlarge
  · simp only [formulaRank,litRank,trackRank]; decide
  · decide

theorem directions (h : Ref Γ (law c x y)) (p : pairs Γ 151) (i : Ref Γ (matchBoth a b)) :
    Deduction Γ ((forth c a b).conj (back c a b)) 6000 1630 := by
  have e : Deduction Γ (matchBoth a b) 0 0 := .hyp i
  have l : Deduction Γ (flow a b) 64 1 := by
    apply e.left.enlarge _ le_rfl
    simp only [formulaRank,flowRank]; decide
  have r : Deduction Γ (flow b a) 64 1 := by
    apply e.right.enlarge _ le_rfl
    simp only [formulaRank,flowRank]; decide
  have f := toRight (.there (raise h)) ((liftPairs .raw p).weaken _) (child l)
  have g := toLeft (.there (raise h)) ((liftPairs .raw p).weaken _) (child r)
  apply (f.intro.allI.andI g.intro.allI).enlarge
  · simp only [formulaRank,formulaRank_all,litRank,rightRank,leftRank]; decide
  · decide

end Merge
end Q5Bounds.Frontend.CodeInduction.Quot
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeInstall

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeQuotMerge
section



/-! # Extensionality from two columns of matching witnesses

Extend the union of bisimulations and their converses by the pair of
parents. The two columns guarantee the matching property at this
additional pair. Every other edge carries its own certificate. -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open Graph
namespace Merge
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
variable {c l : C F} {x y u v a b z : R F}

private theorem stepProof (a b : R F) (h : Ref Γ (law c x y))
    (p : pairs Γ 148) (m : Ref Γ (matchBoth x y)) :
    Deduction Γ (Graph.step c a b) 6000 1650 := by
  let q := edge c a b
  let r := link x y a b
  let w := matchBoth a b
  have i : Deduction (q :: Γ) q 0 0 := .hyp .here
  have l := (collapse (.there (q:=q) h) a b).mp i
  have k : Deduction (r :: q :: Γ) w 1100 1054 := fromLink (.there (.there m)) .here
  have d := directions (a:=a) (b:=b) (.there (.there (.there h)))
    (((p.weaken q).weaken r).weaken w) .here
  apply (l.cut (k.cut d)).intro.enlarge
  · simp only [q,w,formulaRank,bothRank,linkRank,forthRank,backRank,edgeRank]; decide
  · decide

private theorem certificate (h : Ref Γ (law c x y)) (p : pairs Γ 146)
    (m : Ref Γ (matchBoth x y)) :
    Deduction Γ (packet c x y) 16000 1700 := by
  have a : Deduction Γ (sound c) 6000 1660 := by
    have t := stepProof (up .here) .here (raise (raise h))
      (liftPairs .raw (liftPairs .raw p)) (raiseMatch (raiseMatch m))
    apply t.allI.allI.enlarge
    · simp only [formulaRank_all,stepRank]; decide
    · decide
  apply (a.andI (rootEdge h (p.enlarge le_rfl (by decide)))).enlarge
  · simp only [formulaRank,soundRank,edgeRank]; decide
  · decide

private theorem extendPair (p : pairs Γ 143) (m : Deduction Γ (matchBoth x y) 64 32)
    (small : F.length ≤ 100) (short : Γ.length ≤ 100) :
    Deduction Γ (ep x y) 16000 1720 := by
  let Δ := classLaw (predicate x y) :: liftHyps .cls Γ
  have i : Ref Δ (law .here (liftC x) (liftC y)) := by
    rw [← lawAtClass]; exact .here
  have t : Deduction Δ (matchBoth (liftC x) (liftC y)) 64 34 := by
    have w := m.lift .cls
    rw [Compose.weaken,rBoth] at w
    exact w.weaken _
  have r := certificate (.there i) (((liftPairs .cls p).weaken _).weaken
    (matchBoth (liftC x) (liftC y))) .here
  have k : Deduction Δ (packet .here (liftC x) (liftC y)) 16000 1704 := by
    apply (t.cut r).enlarge
    · simp only [formulaRank,bothRank,packetRank]; decide
    · decide
  have cheap : formulaRank (predicate x y) ≤ 1000 := (blockRank ..).le.trans (by decide)
  exact (byClass (x:=x) (y:=y) (predicate x y) small short cheap k).enlarge le_rfl (by decide)

private theorem columnRank (x y : R F) : formulaRank (col x y) ≤ 22 := by
  have := memRank .here (up y)
  simp only [col,formulaRank_all,formulaRank,litRank,up] at *
  omega

theorem byColumns (x y : R F) (p : pairs Γ 141)
    (small : F.length ≤ 100) (short : Γ.length ≤ 98) :
    Deduction Γ (merge x y) 16000 14000 := by
  let Δ := col y x :: col x y :: Γ
  have a : Deduction Δ (flow x y) 64 24 := fromColumn (.there .here)
  have b : Deduction Δ (flow y x) 64 24 := fromColumn .here
  have m : Deduction Δ (matchBoth x y) 64 32 := by
    apply (a.andI b).enlarge
    · simp only [formulaRank,flowRank]; decide
    · decide
  have k : Δ.length ≤ 100 := by simp only [Δ,List.length_cons]; omega
  have d := extendPair ((p.weaken _).weaken _) m small k
  apply d.intro.intro.enlarge
  · have u := columnRank x y
    have v := columnRank y x
    have e := epRank x y
    simp only [formulaRank]; omega
  · decide

end Merge

namespace Input
open Source.Forcing.Realize.Critical

theorem extension : Deduction (inside context) (merge Y X) 16000 14000 :=
  Merge.byColumns Y X (pairsInside.enlarge le_rfl (by decide)) (by decide) (by decide)

/-- All three class constructions take place in the original graph context. -/
theorem transferAtSetup :
    Deduction ForcedFinish.start (Line.read ForcedFinish.Link.Accept.transferF Fin.elim0)
      16384 16384 :=
  atSetup diagonal extension comp

end Input
end Q5Bounds.Frontend.CodeInduction.Quot
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeQuotMerge
