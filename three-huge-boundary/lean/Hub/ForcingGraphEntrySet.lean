import Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectOpen
import Hub.CodeGroundUniversal
import Hub.CodeNumeralMoveQuot

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphEntrySet
section



/-! # Reading ordered pair proofs in the hereditary quotient -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

abbrev D (Γ : Assumptions F) (p : Form F) (d : Nat) := Deduction Γ p K d
abbrev H (Γ : Assumptions F) (x : Idx F) (d : Nat) := D Γ (guard (nm x)) d

theorem readEq (σ : Fin n → Idx F) (i j : Fin n) :
    Line.read (.eq i j) (nm ∘ σ) = ep (σ i) (σ j) := by
  rw [Line.read_ambient]
  exact Quot.Move.eqAt _ _

theorem readOrd (σ : Fin n → Idx F) (i j k : Fin n) :
    Line.read (ordered i j k) (nm ∘ σ) = orderedAt (σ i) (σ j) (σ k) := by
  have q : ordered i j k = SetArithmetic.rename (three i j k) (ordered 0 1 2) :=
    (Order.renameOrdered (three i j k) 0 1 2).symm
  rw [q,Line.read_rename,Line.read_ambient]
  exact congrArg (ambient (ordered 0 1 2)) (funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun l => l.elim0))))

def theory (n : Nat) := RawSeparate.laws.map (Order.closed n)

theorem env (n : Nat) : Order.EqEnv (theory n) :=
  ⟨.head _,.tail _ (.head _),.tail _ (.tail _ (.head _)),
    .tail _ (.tail _ (.tail _ (.head _)))⟩

abbrev S (Γ : Assumptions F) (σ : Fin n → Idx F) (Δ : List (HF.Formula n)) (d : Nat) :=
  Supply Γ (nm ∘ σ) Δ K d

theorem init (l : RawSeparate.Laws Γ e) (ed : e ≤ d) (σ : Fin n → Idx F)
    (h : ∀ i, H Γ (σ i) d) : S Γ σ (theory n) d := by
  refine ⟨h,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  rw [Order.closed,Line.read_rename,Line.read_ambient,
    show (nm ∘ σ) ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from
      funext fun i => i.elim0]
  exact (l _ hq).enlarge (by decide) ed

variable {σ : Fin n → Idx F} {Δ : List (HF.Formula n)}

theorem giveEq (s : S Γ σ Δ d) (i j : Fin n) (h : D Γ (ep (σ i) (σ j)) d) :
    S Γ σ (.eq i j :: Δ) d := by
  refine ⟨s.live, fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl|hp
  · rw [readEq]; exact h
  · exact s.facts _ hp

theorem giveOrd (s : S Γ σ Δ d) (i j k : Fin n)
    (h : D Γ (orderedAt (σ i) (σ j) (σ k)) d) : S Γ σ (ordered i j k :: Δ) d := by
  refine ⟨s.live, fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl|hp
  · rw [readOrd]; exact h
  · exact s.facts _ hp

def six (x y z u v w : Idx F) : Fin 6 → Idx F :=
  Fin.cases x (Fin.cases y (Fin.cases z (three u v w)))

theorem sixSupply (l : RawSeparate.Laws Γ e) (ed : e ≤ d)
    (hx : H Γ x d) (hy : H Γ y d) (hz : H Γ z d)
    (hu : H Γ u d) (hv : H Γ v d) (hw : H Γ w d) :
    S Γ (six x y z u v w) (theory 6) d :=
  init l ed _ (Fin.cases hx (Fin.cases hy (Fin.cases hz
    (Fin.cases hu (Fin.cases hv (Fin.cases hw fun j => j.elim0))))))

theorem reflexive (l : RawSeparate.Laws Γ e) (ed : e ≤ d) (hx : H Γ x d) :
    D Γ (ep x x) (d+2) := by
  have s := init l ed (fun _ : Fin 1 => x) (fun _ => hx)
  have q := ((env 1).refl 0).transport le_rfl s
  rw [readEq] at q
  exact q

theorem replaceOrd (l : RawSeparate.Laws Γ e) (ed : e ≤ d)
    (hx : H Γ x d) (hy : H Γ y d) (hz : H Γ z d)
    (hu : H Γ u d) (hv : H Γ v d) (hw : H Γ w d)
    (xx : D Γ (ep x u) d) (yy : D Γ (ep y v) d) (zz : D Γ (ep z w) d)
    (ord : D Γ (orderedAt x y z) d) : D Γ (orderedAt u v w) (d+512) := by
  have s := giveEq (giveEq (giveEq (sixSupply l ed hx hy hz hu hv hw)
    0 3 xx) 1 4 yy) 2 5 zz
  let Δ := HF.Formula.eq 2 5 :: .eq 1 4 :: .eq 0 3 :: theory 6
  have a : Order.EqEnv Δ := (((env 6).push _).push _).push _
  have m : ∀ i, Pf Δ (.eq (three 0 1 2 i) (three 3 4 5 i)) 0 :=
    Fin.cases (Force.get (.tail _ (.tail _ (.head _))))
      (Fin.cases (Force.get (.tail _ (.head _)))
        (Fin.cases (Force.get (.head _)) fun j => j.elim0))
  have f := a.substitute (ordered 0 1 2) (by decide) (three 0 1 2) (three 3 4 5) m
  rw [Order.renameOrdered,Order.renameOrdered] at f
  have q := (Force.pad f (show _ ≤ 510 by decide)).transport le_rfl s
  have r : D Γ ((orderedAt x y z).imp (orderedAt u v w)) (d+510) := by
    change D Γ ((Line.read (ordered 0 1 2) (nm ∘ six x y z u v w)).imp
      (Line.read (ordered 3 4 5) (nm ∘ six x y z u v w))) _ at q
    rw [readOrd,readOrd] at q
    exact q
  exact (r.mp ord).enlarge (by simp) (by omega)

theorem decode (l : RawSeparate.Laws Γ e) (ed : e ≤ d)
    (hx : H Γ x d) (hy : H Γ y d) (hu : H Γ u d) (hv : H Γ v d) (hp : H Γ p d)
    (i : D Γ (orderedAt x y p) d) (j : D Γ (orderedAt u v p) d) :
    D Γ (ep x u) (d+496) ∧ D Γ (ep y v) (d+496) := by
  have s := giveOrd (giveOrd (sixSupply l ed hx hy hp hu hv hp) 0 1 2 i) 3 4 2 j
  have h := ((env 6).push (ordered 0 1 2)).push (ordered 3 4 2)
  obtain ⟨f,g⟩ := h.injective (.tail _ (.head _)) (.head _)
  have a := f.transport le_rfl s
  have b := g.transport le_rfl s
  rw [readEq] at a b
  exact ⟨a,b⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphEntrySet

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphEntryBase
section


/-! # Entry and its two raw representatives -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open RawCollect (guardRank)
open private ForcedFinish.Link.Convert.get from Hub.CodeRootPairOrder

def J (b x y : Idx F) : Form F := ambient (entry 0 1 2) (three (nm b) (nm x) (nm y))
def cell (b x y p : Idx F) : Form F := both (orderedAt x y p) (mem p b)
def raw (g : C F) (a x y u v : Idx F) : Form F :=
  (lit u a).conj ((ScopeCalculus.edge (.fvar g) (nm u) (nm v)).conj
    ((guard (nm v)).conj ((ep x u).conj (ep y v))))
def target (g : C F) (a x y u : Idx F) : Form F :=
  (raw (up g) (up a) (up x) (up y) (up u) .here).existsFreeTop Kind.raw
def stored (g : C F) (a x y : Idx F) : Form F :=
  (target (up g) (up a) (up x) (up y) .here).existsFreeTop Kind.raw

theorem readJ (b x y : Idx F) :
    J b x y = quantified (cell (up b) (up x) (up y) .here) := by
  let ρ := three (nm b) (nm x) (nm y)
  let τ : Fin 4 → Raw (.raw :: F) := Fin.cases top (fun i => (ρ i).weakenFree Kind.raw)
  have e : ordered (2 : Fin 4) 3 0 = SetArithmetic.rename (three 2 3 0) (ordered 0 1 2) :=
    (Order.renameOrdered (three (2 : Fin 4) 3 0) 0 1 2).symm
  change quantified (both (ambient (ordered 2 3 0) τ) (mem .here (up b))) = _
  rw [e,Local.ambientRename]
  apply congrArg quantified
  refine congrArg₂ both ?_ rfl
  exact congrArg (ambient (ordered 0 1 2)) (funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))

theorem rJ (ρ : VariableRenaming F G) (b x y : Idx F) :
    (J b x y).renameFree ρ = J (ρ b) (ρ x) (ρ y) := by
  refine Eq.trans (Formula.substituteMapped_of_renaming ρ (J b x y)).symm ?_
  change inst (ambient (entry 0 1 2) (three (nm b) (nm x) (nm y)))
    (VariableSubstitution.of_renaming ρ) = _
  rw [Local.substAmbient]
  exact congrArg (ambient (entry 0 1 2)) (funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))

theorem rRaw (ρ : VariableRenaming F G) (g : C F) (a x y u v : Idx F) :
    (raw g a x y u v).renameFree ρ = raw (ρ g) (ρ a) (ρ x) (ρ y) (ρ u) (ρ v) :=
  congrArg₂ Formula.conj rfl (congrArg₂ Formula.conj rfl (congrArg₂ Formula.conj rfl
    (congrArg₂ Formula.conj (rEp ρ x u) (rEp ρ y v))))

theorem rTarget (ρ : VariableRenaming F G) (g : C F) (a x y u : Idx F) :
    (target g a x y u).renameFree ρ = target (ρ g) (ρ a) (ρ x) (ρ y) (ρ u) := by
  rw [target,Q5Bounds.Frontend.Sets.rename_exists,rRaw]; rfl

theorem rStored (ρ : VariableRenaming F G) (g : C F) (a x y : Idx F) :
    (stored g a x y).renameFree ρ = stored (ρ g) (ρ a) (ρ x) (ρ y) := by
  rw [stored,Q5Bounds.Frontend.Sets.rename_exists,rTarget]; rfl

theorem rankJ (b x y : Idx F) : formulaRank (J b x y) ≤ 150 :=
  (ambientCost _ _).trans (by decide)
theorem rankCell (b x y p : Idx F) : formulaRank (cell b x y p) ≤ 160 := by
  have i := orderedRank x y p
  have j := memRank p b
  simp only [cell,both,formulaRank]; omega

theorem rankRaw (g : C F) (a x y u v : Idx F) : formulaRank (raw g a x y u v) ≤ 18 := by
  have i := epRank x u
  have j := epRank y v
  have h : formulaRank (ScopeCalculus.edge (.fvar g) (nm u) (nm v)) = 0 := rfl
  simp only [raw,formulaRank,h,litRank,guardRank]; omega
theorem rankTarget (g : C F) (a x y u : Idx F) : formulaRank (target g a x y u) ≤ 18 := by
  rw [target,formulaRank_ex]; exact max_le (by decide) (rankRaw ..)
theorem rankStored (g : C F) (a x y : Idx F) : formulaRank (stored g a x y) ≤ 18 := by
  rw [stored,formulaRank_ex]; exact max_le (by decide) (rankTarget ..)

theorem choose (P : Form (.raw :: F)) (t : Idx F) (rp : formulaRank P ≤ 256)
    (m : D Γ (P.instantiateFreeTop (nm t)) d) : D Γ (P.existsFreeTop Kind.raw) (d+1) := by
  obtain ⟨z,zr,zh⟩ := m
  refine ⟨.exI P (nm t) z,?_,?_⟩
  · erw [rank_exI]
    exact max_le zr ((Nat.add_le_add_right (max_le (by decide) rp) 2).trans (by decide))
  · erw [height_exI]; omega

theorem pack (h : D Γ (raw g a x y u v) d) : D Γ (stored g a x y) (d+2) := by
  refine choose (target (up g) (up a) (up x) (up y) .here) u ((rankTarget ..).trans (by decide)) ?_
  rw [atRaw,rTarget]
  change D Γ (target g a x y u) (d+1)
  refine choose (raw (up g) (up a) (up x) (up y) (up u) .here) v ((rankRaw ..).trans (by decide)) ?_
  rw [atRaw,rRaw]
  exact h

theorem extract (h : D Γ (cell b x y p) d) :
    D Γ (orderedAt x y p) (d+8) ∧ D Γ (mem p b) (d+8) :=
  ForcedFinish.Link.Convert.get ((Nat.add_le_add_right (rankCell b x y p) _).trans (by decide)) h

theorem reverseEq (l : RawSeparate.Laws Γ e) (ed : e ≤ d)
    (hx : H Γ x d) (hy : H Γ y d) (h : D Γ (ep x y) d) : D Γ (ep y x) (d+5) := by
  have i := giveEq (sixSupply l ed hx hy hx hx hx hx) 0 1 h
  have s := (((env 6).push (.eq 0 1)).symm (Force.get (d:=0) (.head _))).transport le_rfl i
  rw [readEq] at s
  exact s

theorem chainEq (l : RawSeparate.Laws Γ e) (ed : e ≤ d)
    (hx : H Γ x d) (hy : H Γ y d) (hz : H Γ z d)
    (h : D Γ (ep x y) d) (i : D Γ (ep y z) d) : D Γ (ep x z) (d+8) := by
  have j := giveEq (giveEq (sixSupply l ed hx hy hz hx hx hx) 0 1 h) 1 2 i
  have a := ((env 6).push (.eq 0 1)).push (.eq 1 2)
  have s := (a.trans (Force.get (d:=0) (.tail _ (.head _))) (Force.get (d:=0) (.head _))).transport le_rfl j
  rw [readEq] at s
  exact s

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphEntryBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphEntryFront
section


/-! # Decoding a stored quotient entry using literal safety -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open RawCollect (guardRank)

structure Point (Γ : Assumptions F) (x y t p : Idx F) (d : Nat) : Prop where
  l : RawSeparate.Laws Γ d
  hx : H Γ x d
  hy : H Γ y d
  ht : H Γ t d
  ord : D Γ (orderedAt x y t) d
  eq : D Γ (ep t p) d

theorem Point.push (h : Point Γ x y t p d) (q : Form (.raw :: F)) :
    Point (q :: liftHyps .raw Γ) (up x) (up y) (up t) (up p) (d+2) := by
  refine ⟨(h.l.lift .raw).weaken q, (h.hx.lift .raw).weaken q,
    (h.hy.lift .raw).weaken q,(h.ht.lift .raw).weaken q,?_,?_⟩
  · have w := (h.ord.lift .raw).weaken q
    rw [Compose.weaken,rOrderedAt] at w
    exact w
  · have w := (h.eq.lift .raw).weaken q
    rw [Compose.weaken,rEp] at w
    exact w

private theorem pad {P : Form F} (h : D Γ P d) (j : d ≤ e) : D Γ P e :=
  h.enlarge le_rfl j

theorem Point.atLiteral (h : Point Γ x y t p d) (hp : H Γ p d) :
    D Γ (orderedAt x y p) (d+514) := by
  have i := reflexive h.l le_rfl h.hx
  have j := reflexive h.l le_rfl h.hy
  exact replaceOrd (d:=d+2) h.l (by omega) (pad h.hx (by omega)) (pad h.hy (by omega))
    (pad h.ht (by omega)) (pad h.hx (by omega)) (pad h.hy (by omega))
    (pad hp (by omega)) i j (pad h.eq (by omega)) (pad h.ord (by omega))

private theorem rawAt (h : Point Γ x y t p d) (hd : 10 ≤ d)
    (m : D Γ (lit u a) d) (hu : H Γ u d) (r : Ref Γ (rowAt g u v p)) :
    D Γ (stored g a x y) (d+1024) := by
  have z : Deduction Γ (rowAt g u v p) 0 0 := .hyp r
  unfold rowAt at z
  have R := orderedRank u v p
  have f : formulaRank (ScopeCalculus.edge (.fvar g) (nm u) (nm v)) = 0 := rfl
  have hv : H Γ v d := z.right.left.enlarge (by
    simp only [formulaRank,f,guardRank,K]; omega) (by omega)
  have hp : H Γ p d := z.right.right.left.enlarge (by
    simp only [formulaRank,f,guardRank,K]; omega) (by omega)
  have o : D Γ (orderedAt u v p) d := z.right.right.right.enlarge (by
    simp only [formulaRank,f,guardRank,K]; omega) (by omega)
  obtain ⟨i,j⟩ := decode (d:=d+514) h.l (by omega) (pad h.hx (by omega))
    (pad h.hy (by omega)) (pad hu (by omega)) (pad hv (by omega))
    (pad hp (by omega)) (h.atLiteral hp) (pad o (by omega))
  have w : D Γ (raw g a x y u v) (d+1022) := by
    apply (m.andI (z.left.andI (hv.andI (i.andI j)))).enlarge _ (by omega)
    have s := epRank x u
    have b := epRank y v
    simp only [formulaRank,f,guardRank,litRank,K]
    omega
  exact pack w

theorem selectAt (h : Point Γ x y t p d) (hd : 1000 ≤ d)
    (small : F.length ≤ 19) (short : Γ.length ≤ 19)
    (ga : H Γ a d) (s : D Γ (selectPair g a p) d) :
    D Γ (stored g a x y) (d+1040) := by
  let q := (lit .here (up a)).conj (candidate (up g) .here (up p))
  let Δ := q :: liftHyps .raw Γ
  have w : Deduction Δ ((lit .here (up a)).conj (candidate (up g) .here (up p))) 0 0 :=
    .hyp .here
  have r := candidateRank (up g) .here (up p)
  have m : D Δ (lit .here (up a)) (d+2) := w.left.enlarge (by
    simp only [formulaRank,litRank,K]; omega) (by omega)
  have j := Local.RankStep.hereditaryChildren (Γ:=Δ)
    (by simp; omega) (by simp only [Δ,List.length_cons,liftHyps,List.length_map]; omega)
  unfold hereditary at j
  have hh : D Δ (((lit .here (up (up a))).imp (guard top)).forallFreeTop Kind.raw) (d+3) := by
    apply ((j.allE (nm (up a))).mp ((ga.lift .raw).weaken q)).enlarge (of_decide_eq_true rfl)
    omega
  have hu : H Δ .here (d+5) := by
    apply ((hh.allE top).mp m).enlarge (of_decide_eq_true rfl)
    omega
  let z := rowAt (up (up g)) (up (.here : Idx (.raw :: F))) .here (up (up p))
  have u : Point Δ (up x) (up y) (up t) (up p) (d+5) := by
    have v := h.push q
    exact ⟨fun p hp => (v.l p hp).enlarge le_rfl (by omega),
      pad v.hx (by omega),pad v.hy (by omega),pad v.ht (by omega),
      pad v.ord (by omega),pad v.eq (by omega)⟩

  have m1 : D Δ (lit .here (up a)) (d+5) := pad m (by omega)
  have o : D (z :: liftHyps .raw Δ)
      ((stored (up g) (up a) (up x) (up y)).weakenFree Kind.raw) (d+7+1024) := by
    rw [Compose.weaken,rStored]
    exact rawAt (u.push z) (by omega) ((m1.lift .raw).weaken z)
      ((hu.lift .raw).weaken z) (v:=.here) .here
  have c : D Δ (candidate (up g) .here (up p)) (d+2) := w.right.enlarge (by
    simp only [formulaRank,litRank,K]; omega) (by omega)
  have i : D Δ ((stored g a x y).weakenFree Kind.raw) (d+1036) := by
    rw [Compose.weaken,rStored]
    apply (c.exE (b:=z) (q:=stored (up g) (up a) (up x) (up y)) o).enlarge _ (by omega)
    have b : formulaRank z ≤ 150 := rowRank ..
    have e := rankStored (up g) (up a) (up x) (up y)
    unfold K; omega
  apply (s.exE (b:=q) (q:=stored g a x y) i).enlarge _ (by omega)
  have e := rankStored g a x y
  simp only [q,formulaRank,litRank,K]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphEntryFront

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBase
section



/-! # Specializing equality on actual graph edges

The fifth essential test has four interleaved raw arguments.
The class parameter remains the original key through every scope change. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open Proof
open RawUnion (Idx)
open Graph (C up)
open Compose (atRaw rEp rIff rImp)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open GraphKit (Two standard moves)
open Uniform (inputScope)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d : Nat}
  {x y u v : Idx F} {g : C F}

namespace Edge
def row (g : C F) (x u y v : Idx F) : Form F :=
  (ScopeCalculus.edge (.fvar g) (nm x) (nm u)).imp
    ((ScopeCalculus.edge (.fvar g) (nm y) (nm v)).imp
      ((ep x y).iff (ep u v)))

def one (g : C F) (u y v : Idx F) : Form F :=
  (row (up g) .here (up u) (up y) (up v)).forallFreeTop Kind.raw

def two (g : C F) (y v : Idx F) : Form F :=
  (one (up g) .here (up y) (up v)).forallFreeTop Kind.raw

def three (g : C F) (v : Idx F) : Form F :=
  (two (up g) .here (up v)).forallFreeTop Kind.raw

def scheme (g : C F) : Form F :=
  (three (up g) .here).forallFreeTop Kind.raw

theorem rRow (ρ : VariableRenaming F G) (g : C F) (x u y v : Idx F) :
    (row g x u y v).renameFree ρ = row (ρ g) (ρ x) (ρ u) (ρ y) (ρ v) :=
  congrArg₂ Formula.imp rfl (congrArg₂ Formula.imp rfl
    (congrArg₂ Formula.iff (rEp ρ x y) (rEp ρ u v)))

theorem rOne (ρ : VariableRenaming F G) (g : C F) (u y v : Idx F) :
    (one g u y v).renameFree ρ = one (ρ g) (ρ u) (ρ y) (ρ v) := by
  rw [one,rename_forall,rRow]; rfl

theorem rTwo (ρ : VariableRenaming F G) (g : C F) (y v : Idx F) :
    (two g y v).renameFree ρ = two (ρ g) (ρ y) (ρ v) := by
  rw [two,rename_forall,rOne]; rfl

theorem rThree (ρ : VariableRenaming F G) (g : C F) (v : Idx F) :
    (three g v).renameFree ρ = three (ρ g) (ρ v) := by
  rw [three,rename_forall,rTwo]; rfl

theorem rScheme (ρ : VariableRenaming F G) (g : C F) :
    (scheme g).renameFree ρ = scheme (ρ g) := by
  rw [scheme,rename_forall,rThree]; rfl

theorem rowRank (g : C F) (x u y v : Idx F) :
    formulaRank (row g x u y v) ≤ 24 := by
  have a := epRank x y
  have b := epRank u v
  have e (x y : Idx F) : formulaRank (ScopeCalculus.edge (.fvar g) (nm x) (nm y)) = 0 := rfl
  simp only [row,formulaRank,e]
  omega

open GraphSetup (names)
private abbrev eqPattern : Form Two := nameEquality (.fvar .here) (.fvar (.there .here))
private abbrev g₀ : C names := .here
abbrev original : C inputScope := .there .here

private theorem sourceEq :
    inst eqPattern (GraphKit.source Two) =
      ep (F:=.raw :: .raw :: .raw :: .raw :: names) .here (.there (.there .here)) := by
  rw [eqPattern,subst_nameEquality]
  exact Move.eqAt ..

private theorem targetEq :
    inst eqPattern (GraphKit.target Two) =
      ep (F:=.raw :: .raw :: .raw :: .raw :: names) (.there .here)
        (.there (.there (.there .here))) := by
  rw [eqPattern,subst_nameEquality]
  exact Move.eqAt ..

private theorem shape : (moves eqPattern).statement = scheme g₀ := by
  unfold scheme three two one row
  rw [← sourceEq,← targetEq]
  rfl

theorem start : Deduction context (scheme original) 5961 108 := by
  have t : moves eqPattern ∈ standard requests :=
    List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have h := Source.Forcing.Realize.Critical.test t
  rw [shape,Compose.weaken,rScheme] at h
  exact h

theorem lift (h : Deduction Γ (scheme g) 5961 d) (s : Kind) :
    Deduction (liftHyps s Γ) (scheme (.there g)) 5961 (d+1) := by
  have j := h.lift s
  rw [Compose.weaken,rScheme] at j
  exact j

theorem atEdges (h : Deduction Γ (scheme g) 5961 d) (x u y v : Idx F) :
    Deduction Γ (row g x u y v) 5961 (d+4) := by
  have a : Deduction Γ (three g v) 5961 (d+1) := by
    unfold scheme at h
    have i := h.allE (nm v)
    rw [atRaw,rThree] at i
    apply i.enlarge _ le_rfl
    simp only [three,two,one,formulaRank_all]
    exact max_le le_rfl ((Nat.add_le_add_right (rowRank ..) 9).trans (by decide))
  have b : Deduction Γ (two g y v) 5961 (d+2) := by
    unfold three at a
    have i := a.allE (nm y)
    rw [atRaw,rTwo] at i
    apply i.enlarge _ le_rfl
    simp only [two,one,formulaRank_all]
    exact max_le le_rfl ((Nat.add_le_add_right (rowRank ..) 7).trans (by decide))
  have c : Deduction Γ (one g u y v) 5961 (d+3) := by
    unfold two at b
    have i := b.allE (nm u)
    rw [atRaw,rOne] at i
    apply i.enlarge _ le_rfl
    simp only [one,formulaRank_all]
    exact max_le le_rfl ((Nat.add_le_add_right (rowRank ..) 5).trans (by decide))
  unfold one at c
  have i := c.allE (nm x)
  rw [atRaw,rRow] at i
  apply i.enlarge _ le_rfl
  exact max_le le_rfl ((Nat.add_le_add_right (rowRank ..) 3).trans (by decide))

end Edge
end Q5Bounds.Frontend.SetProof.GraphCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdge
section


/-! # Actual outgoing edges agree in the hereditary quotient -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open Proof
open RawUnion (Idx)
open Graph (C up)
open Compose (atRaw rEp rIff rImp)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open GraphKit (Two standard moves)
open Uniform (inputScope)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d : Nat}
  {x y u v : Idx F} {g : C F}

open Force (K)
open private fwd from Hub.CodeCoordBase

def fork (g : C F) (x y z : Idx F) : Form F :=
  (ScopeCalculus.edge (.fvar g) (nm x) (nm y)).imp
    ((ScopeCalculus.edge (.fvar g) (nm x) (nm z)).imp (ep y z))

def tailAt (g : C F) (x y : Idx F) : Form F :=
  (fork (up g) (up x) (up y) .here).forallFreeTop Kind.raw

def lineAt (g : C F) (x : Idx F) : Form F :=
  (tailAt (up g) (up x) .here).forallFreeTop Kind.raw

def functionalAt (g : C F) : Form F :=
  (lineAt (up g) .here).forallFreeTop Kind.raw

theorem rFork (ρ : VariableRenaming F G) (g : C F) (x y z : Idx F) :
    (fork g x y z).renameFree ρ = fork (ρ g) (ρ x) (ρ y) (ρ z) :=
  congrArg₂ Formula.imp rfl (congrArg₂ Formula.imp rfl (rEp ρ y z))

theorem rTailAt (ρ : VariableRenaming F G) (g : C F) (x y : Idx F) :
    (tailAt g x y).renameFree ρ = tailAt (ρ g) (ρ x) (ρ y) := by
  rw [tailAt,rename_forall,rFork]; rfl

theorem rLineAt (ρ : VariableRenaming F G) (g : C F) (x : Idx F) :
    (lineAt g x).renameFree ρ = lineAt (ρ g) (ρ x) := by
  rw [lineAt,rename_forall,rTailAt]; rfl

theorem rFunctional (ρ : VariableRenaming F G) (g : C F) :
    (functionalAt g).renameFree ρ = functionalAt (ρ g) := by
  rw [functionalAt,rename_forall,rLineAt]; rfl

theorem forkRank (g : C F) (x y z : Idx F) : formulaRank (fork g x y z) ≤ 24 := by
  have a := epRank y z
  have e (u : Idx F) : formulaRank (ScopeCalculus.edge (.fvar g) (nm x) (nm u)) = 0 := rfl
  simp only [fork,formulaRank,e]
  omega

theorem functionalRank (g : C F) : formulaRank (functionalAt g) ≤ 30 := by
  simp only [functionalAt,lineAt,tailAt,formulaRank_all]
  exact Nat.add_le_add_right (forkRank ..) 6

theorem atSource (h : Deduction Γ (functionalAt g) K d) (x y z : Idx F) :
    Deduction Γ ((ScopeCalculus.edge (.fvar g) (nm x) (nm y)).imp
      ((ScopeCalculus.edge (.fvar g) (nm x) (nm z)).imp (ep y z))) K (d+10) := by
  have a : Deduction Γ (lineAt g x) K (d+1) := by
    unfold functionalAt at h
    have i := h.allE (nm x)
    rw [atRaw,rLineAt] at i
    apply i.enlarge _ le_rfl
    simp only [lineAt,tailAt,formulaRank_all]
    exact max_le le_rfl ((Nat.add_le_add_right (forkRank ..) 7).trans (by decide))
  have b : Deduction Γ (tailAt g x y) K (d+2) := by
    unfold lineAt at a
    have i := a.allE (nm y)
    rw [atRaw,rTailAt] at i
    apply i.enlarge _ le_rfl
    simp only [tailAt,formulaRank_all]
    exact max_le le_rfl ((Nat.add_le_add_right (forkRank ..) 5).trans (by decide))
  unfold tailAt at b
  have i := b.allE (nm z)
  rw [atRaw,rFork] at i
  apply i.enlarge _ (by omega)
  exact max_le le_rfl ((Nat.add_le_add_right (forkRank ..) 3).trans (by decide))

private theorem forkAt (h : Deduction Γ (Edge.scheme g) 5961 115)
    (f : F.length ≤ 100) (s : Γ.length ≤ 100) (p : Merge.pairs Γ 149)
    (x y z : Idx F) : Deduction Γ (fork g x y z) 16000 14010 := by
  let a := ScopeCalculus.edge (.fvar g) (nm x) (nm y)
  let b := ScopeCalculus.edge (.fvar g) (nm x) (nm z)
  let Δ := b :: a :: Γ
  have m : Deduction Δ a 0 0 := .hyp (.there .here)
  have n : Deduction Δ b 0 0 := .hyp .here
  have e := ((((Edge.atEdges h x y x z).weaken a).weaken b).mp m).mp n
  have r := ((Diagonal.reflexive x f s p).weaken a).weaken b
  have t := (fwd e).mp r
  apply t.intro.intro.enlarge _ (by decide)
  have u := epRank x x
  have v := epRank y z
  have l : formulaRank a = 0 := rfl
  have q : formulaRank b = 0 := rfl
  simp only [formulaRank,l,q,max_le_iff]
  repeat' apply And.intro
  all_goals omega

theorem edgeOpened : Deduction opened (Edge.scheme (up classKey)) 5961 112 :=
  (Edge.lift ((Edge.lift Edge.start .raw).weaken Local.GraphDomain.packet) .raw).weaken _

private theorem universal (h : Deduction Γ (Edge.scheme g) 5961 112)
    (f : F.length ≤ 97) (s : Γ.length ≤ 100) (p : Merge.pairs Γ 146) :
    Deduction Γ (functionalAt g) K 20000 := by
  have v := Edge.lift (Edge.lift (Edge.lift h .raw) .raw) .raw
  have w := Merge.liftPairs .raw (Merge.liftPairs .raw (Merge.liftPairs .raw p))
  have t := forkAt v (by simp only [List.length_cons]; omega)
    (by simp only [liftHyps,List.length_map]; exact s) w (up (up .here)) (up .here) .here
  apply t.allI.allI.allI.enlarge _ (by decide)
  simp only [formulaRank_all]
  refine max_le (max_le (max_le (by decide) ?_) ?_) ?_
  · exact (Nat.add_le_add_right (forkRank ..) 2).trans (by decide)
  · exact (Nat.add_le_add_right (forkRank ..) 4).trans (by decide)
  · exact (Nat.add_le_add_right (forkRank ..) 6).trans (by decide)

theorem functionalOpened : Deduction opened (functionalAt (up classKey)) K 20000 :=
  universal edgeOpened (by decide +kernel) (by decide +kernel)
    ((setupInputs.push .raw (roster classKey .here)).pairs.enlarge le_rfl (by decide))

end Q5Bounds.Frontend.SetProof.GraphCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphEntryOpen
section



/-! # Opening quotient membership before reading the graph key -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

theorem picked (l : RawSeparate.Laws Γ e) (ed : e ≤ 26000)
    (small : F.length ≤ 18) (short : Γ.length ≤ 18)
    (ga : H Γ a 26000) (s : D Γ (safe g a b) 26000)
    (hx : H Γ x 26000) (hy : H Γ y 26000) (ht : H Γ t 26000)
    (o : D Γ (orderedAt x y t) 26000) (m : D Γ (mem t b) 26000) :
    D Γ (stored g a x y) 30000 := by
  let q := Quot.pick t b
  let Δ := q :: liftHyps .raw Γ
  have a1 : Deduction Δ ((lit .here (up b)).conj (ep (up t) .here)) 0 0 := .hyp .here
  have i := epRank (up t) .here
  have w : Point Δ (up x) (up y) (up t) .here 26100 := by
    refine ⟨fun P hP => (((l.lift .raw).weaken q) P hP).enlarge le_rfl (by omega),
      ((hx.lift .raw).weaken q).enlarge le_rfl (by decide),
      ((hy.lift .raw).weaken q).enlarge le_rfl (by decide),
      ((ht.lift .raw).weaken q).enlarge le_rfl (by decide),?_,?_⟩
    · have z := (o.lift .raw).weaken q
      rw [Compose.weaken,rOrderedAt] at z
      exact z.enlarge le_rfl (by decide)
    · apply a1.right.enlarge _ (by decide)
      simp only [formulaRank,litRank,K]; omega

  have t1 : D Δ (selectPair (up g) (up a) .here) 26100 := by
    apply (((Local.Owner.opened s).weaken q).mp a1.left).enlarge _ (by decide)
    have p := selectRank (up g) (up a) .here
    simp only [formulaRank,litRank,K]; omega
  have out : D Δ ((stored g a x y).weakenFree Kind.raw) 27140 := by
    rw [Compose.weaken,rStored]
    exact selectAt w (by decide) (by simp; omega)
      (by simp only [Δ,List.length_cons,liftHyps,List.length_map]; omega)
      (((ga.lift .raw).weaken q).enlarge le_rfl (by decide)) t1
  rw [memOpen] at m
  apply (m.exE (b:=q) (q:=stored g a x y) out).enlarge _ (by decide)
  have r : formulaRank q ≤ 18 := pickRank ..
  have f := rankStored g a x y
  unfold K; omega

theorem front (l : RawSeparate.Laws Γ e) (ed : e ≤ 25000)
    (small : F.length ≤ 16) (short : Γ.length ≤ 16)
    (ga : H Γ a 25000) (s : D Γ (safe g a b) 25000)
    (hx : H Γ x 25000) (hy : H Γ y 25000) (h : D Γ (J b x y) 25000) :
    D Γ (stored g a x y) 50000 := by
  rw [readJ] at h
  let P := cell (up b) (up x) (up y) .here
  let Δ := P :: guard top :: liftHyps .raw Γ
  have z : D Δ P 0 := (Deduction.hyp .here).enlarge (Nat.zero_le _) le_rfl
  obtain ⟨o,m⟩ := extract z

  have c := ((s.lift .raw).weaken (guard top)).weaken P
  rw [Compose.weaken,rSafe] at c
  have t : D Δ ((stored g a x y).weakenFree Kind.raw) 30000 := by
    rw [Compose.weaken,rStored]
    refine picked (((l.lift .raw).weaken (guard top)).weaken P) (by omega)
      (by simp; omega) (by simp only [Δ,List.length_cons,liftHyps,List.length_map]; omega)
      ?_ (c.enlarge le_rfl (by decide)) ?_ ?_ (t:=.here) ?_
      (o.enlarge le_rfl (by decide)) (m.enlarge le_rfl (by decide))
    · exact ((((ga.lift .raw).weaken (guard top)).weaken P)).enlarge le_rfl (by decide)
    · exact ((((hx.lift .raw).weaken (guard top)).weaken P)).enlarge le_rfl (by decide)
    · exact ((((hy.lift .raw).weaken (guard top)).weaken P)).enlarge le_rfl (by decide)
    · exact (Deduction.hyp (.there .here)).enlarge (by decide) (by decide)
  have r : formulaRank P ≤ 160 := rankCell ..
  have k := rankStored g a x y
  apply (ForcedFinish.Link.useBlock 1 P (stored g a x y) (Γ:=Γ) (k:=K)
    (by decide) ((Nat.add_le_add_right (Nat.add_le_add_right r 20) 8).trans (by decide))
    ((Nat.add_le_add_right k 20).trans (by decide)) h t).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphEntryOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
section



/-! # Inserting a collected ordered pair into the ambient graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open Proof
open RawUnion (Idx)
open Graph (C up)
open Compose (atRaw rEp rIff rImp)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open RawAccessibleNames (guard)
open Force (K)
open ForcedFinish.Link (quantified both)
open Graph (litRank)
open RawCollect (guardRank)
open GraphKit (Two standard moves)
open Uniform (inputScope)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d : Nat}
  {e : Nat} {x y z t a b u v w p : Idx F} {g : C F}

private theorem literalSelf (m : D Γ (lit p b) d) (r : D Γ (ep p p) d) :
    D Γ (mem p b) (d+3) := by
  rw [memOpen]
  refine choose _ p ((pickRank ..).trans (by decide)) ?_
  rw [atRaw,Compose.rConj,rEp]
  apply (m.andI r).enlarge _ (by omega)
  have a := epRank p p
  simp only [formulaRank,litRank,K]
  omega

private theorem mapCell (ρ : VariableRenaming F G) (b x y p : Idx F) :
    (cell b x y p).renameFree ρ = cell (ρ b) (ρ x) (ρ y) (ρ p) := by
  have h : (mem p b).renameFree ρ = mem (ρ p) (ρ b) := by
    refine Eq.trans (Formula.substituteMapped_of_renaming ρ (mem p b)).symm ?_
    exact subst_quotientMember (nm p) (nm b) (VariableSubstitution.of_renaming ρ)
  exact congrArg₂ both (rOrderedAt ρ x y p) h

theorem insertCell (hp : H Γ p d) (m : D Γ (cell b x y p) d) :
    D Γ (J b x y) (d+6) := by
  rw [readJ]
  let body := cell (up b) (up x) (up y) .here
  let no : Form F := ((guard top).imp (body.imp .falsum)).forallFreeTop Kind.raw
  have u : D (no :: Γ) no 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have v : D (no :: Γ) ((guard (nm p)).imp ((cell b x y p).imp .falsum)) 1 := by
    unfold no at u
    have h := u.allE (nm p)
    rw [atRaw,rImp,rImp,mapCell] at h
    apply h.enlarge _ le_rfl
    have i := rankCell (up b) (up x) (up y) .here
    simp only [body,formulaRank,guardRank,K]
    omega
  apply ((v.mp (hp.weaken no)).mp (m.weaken no)).intro.enlarge _ (by omega)
  have h := rankCell (up b) (up x) (up y) .here
  simp only [no,body,formulaRank_all,formulaRank,guardRank,K]
  omega

theorem fromLiteral (l : RawSeparate.Laws Γ e) (ed : e ≤ d)
    (hp : H Γ p d) (m : D Γ (lit p b) d) (o : D Γ (orderedAt x y p) d) :
    D Γ (J b x y) (d+16) := by
  have i := literalSelf (m.enlarge le_rfl (show d ≤ d+2 by omega)) (reflexive l ed hp)
  have j := RawSeparate.bothI ((orderedRank ..).trans (by decide))
    ((memRank ..).trans (by decide)) (o.enlarge le_rfl (show d ≤ d+2+3 by omega)) i
  exact (insertCell (hp.enlarge le_rfl (by omega)) j).enlarge le_rfl (by omega)

theorem splitBoth {P Q : Form F} (h : D Γ (P.conj Q) d)
    (r : formulaRank (P.conj Q) ≤ 256) :
    D Γ P (d+1) ∧ D Γ Q (d+1) := by
  rw [formulaRank] at r
  constructor
  · apply h.left.enlarge _ le_rfl
    simp only [formulaRank,K]; omega
  · apply h.right.enlarge _ le_rfl
    simp only [formulaRank,K]; omega

private theorem rowParts (h : D Γ (rowAt g u w p) 30000) :
    D Γ (ScopeCalculus.edge (.fvar g) (nm u) (nm w)) 30100 ∧ H Γ w 30100 ∧
    H Γ p 30100 ∧ D Γ (orderedAt u w p) 30100 := by
  have i := orderedRank u w p
  obtain ⟨r,t⟩ := splitBoth h ((rowRank ..).trans (by decide))
  obtain ⟨s,v⟩ := splitBoth t (by simp only [formulaRank,guardRank]; omega)
  obtain ⟨a,b⟩ := splitBoth v (by simp only [formulaRank,guardRank]; omega)
  exact ⟨r.enlarge le_rfl (by decide),s.enlarge le_rfl (by decide),
    a.enlarge le_rfl (by decide),b.enlarge le_rfl (by decide)⟩

private theorem rawParts (h : D Γ (raw g a x y u v) 30000) :
    D Γ (ScopeCalculus.edge (.fvar g) (nm u) (nm v)) 30100 ∧ H Γ v 30100 ∧
    D Γ (ep x u) 30100 ∧ D Γ (ep y v) 30100 := by
  have i := epRank x u
  have j := epRank y v
  have k : formulaRank (ScopeCalculus.edge (.fvar g) (nm u) (nm v)) = 0 := rfl
  have t := (splitBoth h ((rankRaw ..).trans (by decide))).2
  obtain ⟨r,s⟩ := splitBoth t (by simp only [formulaRank,k,guardRank]; omega)
  obtain ⟨d,z⟩ := splitBoth s (by simp only [formulaRank,guardRank]; omega)
  obtain ⟨e,f⟩ := splitBoth z (by simp only [formulaRank]; omega)
  exact ⟨r.enlarge le_rfl (by decide),d.enlarge le_rfl (by decide),
    e.enlarge le_rfl (by decide),f.enlarge le_rfl (by decide)⟩

private theorem grow {P : Form F} (i : D Γ P d) (h : d ≤ k := by decide) :
    D Γ P k := i.enlarge le_rfl h

theorem backRow (l : RawSeparate.Laws Γ e) (ed : e ≤ 30000)
    (f : D Γ (functionalAt g) 30000)
    (hx : H Γ x 30000) (hy : H Γ y 30000) (hu : H Γ u 30000)
    (h : D Γ (raw g a x y u v) 30000) (m : D Γ (lit p b) 30000)
    (r : D Γ (rowAt g u w p) 30000) : D Γ (J b x y) 32000 := by
  obtain ⟨j,hv,exu,eyv⟩ := rawParts h
  obtain ⟨i,hw,hp,o⟩ := rowParts r
  have evw := ((atSource f u v w).mp j).mp i
  have eyw := chainEq (d:=30200) l (by omega) (grow hy) (grow hv) (grow hw)
    (grow eyv) (grow evw)
  have eux := reverseEq (d:=30300) l (by omega) (grow hx) (grow hu) (grow exu)
  have ewy := reverseEq (d:=30300) l (by omega) (grow hy) (grow hw) (grow eyw)
  have epp := reflexive (d:=30300) l (by omega) (grow hp)
  have ord := replaceOrd (d:=30400) l (by omega) (grow hu) (grow hw) (grow hp)
    (grow hx) (grow hy) (grow hp) (grow eux) (grow ewy) (grow epp) (grow o)
  exact grow (fromLiteral (d:=31000) l (by omega) (grow hp) (grow m) (grow ord))

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBack
section


/-! # A represented actual edge gives an entry of the collected graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open Proof
open RawUnion (Idx)
open Graph (C up)
open Compose (atRaw rEp rIff rImp)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open RawAccessibleNames (guard)
open Force (K)
open ForcedFinish.Link (quantified both)
open Graph (litRank)
open RawCollect (guardRank)
open GraphKit (Two standard moves)
open Uniform (inputScope)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d : Nat}
  {e : Nat} {x y z t a b u v w p : Idx F} {g : C F}



private theorem forget {P : Form (.raw :: F)}
    (r : formulaRank P ≤ 256)
    (h : D Γ (P.existsFreeTop Kind.raw) d)
    (m : D (P :: liftHyps .raw Γ) (J (up b) (up x) (up y)) k) :
    D Γ (J b x y) (max d (k+3)+1) := by
  have s : D (P :: liftHyps .raw Γ) ((J b x y).weakenFree Kind.raw) k := by
    rw [Compose.weaken,rJ]; exact m
  apply (h.exE (q:=J b x y) s).enlarge _ le_rfl
  have t := rankJ b x y
  simp only [K]
  omega

private theorem raiseRaw (h : D Γ (raw g a x y u v) d) (q : Form (.raw :: F)) :
    D (q :: liftHyps .raw Γ) (raw (up g) (up a) (up x) (up y) (up u) (up v)) (d+2) := by
  have i := (h.lift .raw).weaken q
  rw [Compose.weaken,rRaw] at i
  exact i

private theorem raiseFunc (h : D Γ (functionalAt g) d) (q : Form (.raw :: F)) :
    D (q :: liftHyps .raw Γ) (functionalAt (up g)) (d+2) := by
  have i := (h.lift .raw).weaken q
  rw [Compose.weaken,rFunctional] at i
  exact i

private theorem raiseGuard (h : H Γ x d) (q : Form (.raw :: F)) :
    H (q :: liftHyps .raw Γ) (up x) (d+2) :=
  (h.lift .raw).weaken q

private theorem raiseCover (h : D Γ (coverage g a b) d) (q : Form (.raw :: F)) :
    D (q :: liftHyps .raw Γ) (coverage (up g) (up a) (up b)) (d+2) := by
  have i := (h.lift .raw).weaken q
  simp only [Compose.weaken,coverage,rename_forall,rImp,rInside] at i
  exact i

private theorem backCandidate (l : RawSeparate.Laws Γ e) (ed : e ≤ 29000)
    (f : D Γ (functionalAt g) 29000)
    (hx : H Γ x 29000) (hy : H Γ y 29000) (hu : H Γ u 29000)
    (h : D Γ (raw g a x y u v) 29000) (m : D Γ (lit p b) 29000)
    (r : D Γ (candidate g u p) 29000) : D Γ (J b x y) 33000 := by
  let q := rowAt (up g) (up u) .here (up p)
  have j : D (q :: liftHyps .raw Γ) q 0 := (Deduction.hyp .here).enlarge (Nat.zero_le K) le_rfl
  have t := backRow (b:=up b) (w:=.here) ((l.lift .raw).weaken q) (by omega)
    (grow (raiseFunc f q)) (grow (raiseGuard hx q)) (grow (raiseGuard hy q))
    (grow (raiseGuard hu q)) (grow (raiseRaw h q)) (grow ((m.lift .raw).weaken q)) (grow j)
  unfold candidate at r
  exact grow (forget ((rowRank ..).trans (by decide)) r t)

private theorem backInside (l : RawSeparate.Laws Γ e) (ed : e ≤ 28000)
    (f : D Γ (functionalAt g) 28000)
    (hx : H Γ x 28000) (hy : H Γ y 28000) (hu : H Γ u 28000)
    (h : D Γ (raw g a x y u v) 28000) (r : D Γ (inside g u b) 28000) :
    D Γ (J b x y) 34000 := by
  let q := (lit .here (up b)).conj (candidate (up g) (up u) .here)
  have j : D (q :: liftHyps .raw Γ) q 0 := (Deduction.hyp .here).enlarge (Nat.zero_le K) le_rfl
  have k : formulaRank q ≤ 256 := by
    unfold q
    rw [formulaRank,litRank]
    exact max_le (by decide) ((candidateRank ..).trans (by decide))
  obtain ⟨m,i⟩ := splitBoth j k
  have t := backCandidate ((l.lift .raw).weaken q) (by omega)
    (grow (raiseFunc f q)) (grow (raiseGuard hx q)) (grow (raiseGuard hy q))
    (grow (raiseGuard hu q)) (grow (raiseRaw h q)) (grow m) (grow i)
  unfold inside at r
  exact grow (forget k r t)

theorem coverAt (c : D Γ (coverage g a b) d) (u : Idx F) :
    D Γ ((lit u a).imp (inside g u b)) (d+1) := by
  unfold coverage at c
  have t := c.allE (nm u)
  rw [atRaw,rImp,rInside] at t
  apply t.enlarge _ le_rfl
  have r := insideRank (up g) .here (up b)
  simp only [formulaRank,litRank,K]; omega

private theorem backRaw (l : RawSeparate.Laws Γ e) (ed : e ≤ 27000)
    (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (ga : Deduction Γ (guard (nm a)) 100 84)
    (c : D Γ (coverage g a b) 27000) (f : D Γ (functionalAt g) 27000)
    (hx : H Γ x 27000) (hy : H Γ y 27000) (r : Ref Γ (raw g a x y u v)) :
    D Γ (J b x y) 35000 := by
  have h := Deduction.hyp r
  have m : Deduction Γ (lit u a) 100 1 := by
    apply h.left.enlarge _ le_rfl
    have k := rankRaw g a x y u v
    unfold raw at k
    rw [formulaRank,litRank]; omega
  have hu := RawUnion.childGuard small short ga m
  have p := (coverAt c u).mp m
  have t := backInside l (by omega) (grow f) (grow hx) (grow hy)
    (hu.enlarge (by decide) (by decide)) (h.enlarge (by decide) (by decide))
    (p.enlarge (by decide) (by decide))
  exact grow t

private theorem backTarget (l : RawSeparate.Laws Γ e) (ed : e ≤ 26000)
    (small : F.length ≤ 17) (short : Γ.length ≤ 17)
    (ga : Deduction Γ (guard (nm a)) 100 82)
    (c : D Γ (coverage g a b) 26000) (f : D Γ (functionalAt g) 26000)
    (hx : H Γ x 26000) (hy : H Γ y 26000) (h : D Γ (target g a x y u) 26000) :
    D Γ (J b x y) 40000 := by
  let q := raw (up g) (up a) (up x) (up y) (up u) .here
  have m : Ref (q :: liftHyps .raw Γ) q := .here
  have t := backRaw (g:=up g) (a:=up a) (b:=up b) (x:=up x) (y:=up y)
    (u:=up u) (v:=.here) ((l.lift .raw).weaken q) (by omega)
    (by simp only [List.length_cons]; omega)
    (by simp only [liftHyps,List.length_map,List.length_cons]; omega)
    ((ga.lift .raw).weaken q) (grow (raiseCover c q)) (grow (raiseFunc f q))
    (grow (raiseGuard hx q)) (grow (raiseGuard hy q)) m
  unfold target at h
  exact grow (forget ((rankRaw ..).trans (by decide)) h t)

theorem back (l : RawSeparate.Laws Γ e) (ed : e ≤ 25000)
    (small : F.length ≤ 16) (short : Γ.length ≤ 16)
    (ga : Deduction Γ (guard (nm a)) 100 80)
    (c : D Γ (coverage g a b) 25000) (f : D Γ (functionalAt g) 25000)
    (hx : H Γ x 25000) (hy : H Γ y 25000) (h : D Γ (stored g a x y) 25000) :
    D Γ (J b x y) 50000 := by
  let q := target (up g) (up a) (up x) (up y) .here
  have m : D (q :: liftHyps .raw Γ) q 26000 :=
    (Deduction.hyp .here).enlarge (by decide) (by decide)
  have t := backTarget (g:=up g) (a:=up a) (b:=up b) (x:=up x) (y:=up y)
    (u:=.here) ((l.lift .raw).weaken q) (by omega)
    (by simp only [List.length_cons]; omega)
    (by simp only [liftHyps,List.length_map,List.length_cons]; omega)
    ((ga.lift .raw).weaken q) (grow (raiseCover c q)) (grow (raiseFunc f q))
    (grow (raiseGuard hx q)) (grow (raiseGuard hy q)) m
  unfold stored at h
  exact grow (forget ((rankTarget ..).trans (by decide)) h t)

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBack

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphEntry
section



/-! # The exact entry equivalence for the collected graph

A guarded pair is an entry precisely when its coordinates are equivalent
to those of an actual edge out of a literal member of the domain. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open private iffIntro from Hub.CodeCoordBase
open RawCollect (guardRank)

structure Available (Γ : Assumptions F) (g : C F) (a b : Idx F) (d : Nat) : Prop where
  l : RawSeparate.Laws Γ (20000+d)
  ga : Deduction Γ (guard (nm a)) 100 (10+d)
  s : D Γ (safe g a b) (20000+d)
  c : D Γ (coverage g a b) (20000+d)
  f : D Γ (functionalAt g) (20000+d)

theorem rCov (ρ : VariableRenaming F G) (g : C F) (a b : Idx F) :
    (coverage g a b).renameFree ρ = coverage (ρ g) (ρ a) (ρ b) := by
  rw [coverage,rename_forall,rImp,rInside]; rfl

theorem Available.weaken (h : Available Γ g a b d) (q : Form F) :
    Available (q :: Γ) g a b (d+1) :=
  ⟨h.l.weaken q,h.ga.weaken q,h.s.weaken q,h.c.weaken q,h.f.weaken q⟩

theorem Available.lift (h : Available Γ g a b d) :
    Available (liftHyps .raw Γ) (up g) (up a) (up b) (d+1) := by
  refine ⟨h.l.lift .raw,h.ga.lift .raw,?_,?_,?_⟩
  · have i := h.s.lift .raw
    rw [Compose.weaken,rSafe] at i
    exact i
  · have i := h.c.lift .raw
    rw [Compose.weaken,rCov] at i
    exact i
  · have i := h.f.lift .raw
    rw [Compose.weaken,rFunctional] at i
    exact i

private theorem fromRoster {R S T : Form F} (p : Deduction Γ (R.conj (S.conj T)) 0 0)
    (r : formulaRank (R.conj (S.conj T)) ≤ 160) : D Γ S 20000 ∧ D Γ T 20000 := by
  have hS := p.right.left
  have hT := p.right.right
  simp only [formulaRank] at r
  exact ⟨hS.enlarge (by simp only [formulaRank,K]; omega) (by decide),
    hT.enlarge (by simp only [formulaRank,K]; omega) (by decide)⟩

theorem available : Available opened (up classKey) (up .here) .here 0 := by
  have q : Deduction opened (roster classKey .here) 0 0 := .hyp .here
  have w : Deduction Local.GraphDomain.scope Local.GraphDomain.packet 0 0 := .hyp .here
  have m : Deduction Local.GraphDomain.scope Local.eligible 100 2 :=
    w.right.left.enlarge (by decide +kernel) le_rfl
  obtain ⟨h,i⟩ := fromRoster q (rosterRank classKey .here)
  exact ⟨fun p hp => ((setupInputs.push .raw (roster classKey .here)).laws p hp).enlarge
    le_rfl (by decide), ((m.lift .raw).weaken _).enlarge le_rfl (by decide),h,i,functionalOpened⟩

def law (g : C F) (a b : Idx F) : Form F :=
  let x : Idx (.raw :: F) := .here
  let val := (J (up (up b)) (up x) .here).iff (stored (up (up g)) (up (up a)) (up x) .here)
  ((guard top).imp (((guard top).imp val).forallFreeTop Kind.raw)).forallFreeTop Kind.raw

theorem atNames (r : Available Γ g a b d) (rd : d ≤ 64)
    (small : F.length ≤ 16) (short : Γ.length ≤ 15)
    (hx : H Γ x 100) (hy : H Γ y 100) :
    D Γ ((J b x y).iff (stored g a x y)) 50004 := by
  have q := r.weaken (J b x y)
  have t := front (g:=g) (a:=a) (b:=b) (x:=x) (y:=y) q.l (by omega) small (by simp only [List.length_cons]; omega)
    (q.ga.enlarge (by decide) (by omega)) (q.s.enlarge le_rfl (by omega))
    ((hx.weaken _).enlarge le_rfl (by decide))
    ((hy.weaken _).enlarge le_rfl (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  have w := r.weaken (stored g a x y)
  have m := back (g:=g) (a:=a) (b:=b) (x:=x) (y:=y) w.l (by omega) small (by simp only [List.length_cons]; omega)
    (w.ga.enlarge le_rfl (by omega)) (w.c.enlarge le_rfl (by omega))
    (w.f.enlarge le_rfl (by omega)) ((hx.weaken _).enlarge le_rfl (by decide))
    ((hy.weaken _).enlarge le_rfl (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply (iffIntro t.intro m.intro).enlarge _ (by decide)
  have i := rankJ b x y
  have j := rankStored g a x y
  simp only [formulaRank,K]; omega

theorem universal (r : Available Γ g a b 0)
    (small : F.length ≤ 14) (short : Γ.length ≤ 13) : D Γ (law g a b) 50010 := by
  let x : Idx (.raw :: F) := .here
  have v := (r.lift.weaken (guard top)).lift.weaken (guard top)
  have p := atNames (x:=up x) (y:=.here) v (by decide)
    (by simp only [List.length_cons]; omega)
    (by simp only [List.length_cons,liftHyps,List.length_map]; omega)
    ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply p.intro.allI.intro.allI.enlarge _ (by decide)
  have i := rankJ (up (up b)) (up x) .here
  have j := rankStored (up (up g)) (up (up a)) (up x) .here
  simp only [formulaRank,formulaRank_all,guardRank,K]; omega

theorem entryLaw : D opened (law (up classKey) (up .here) .here) 50010 :=
  universal available (by decide +kernel) (by decide +kernel)

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphEntry

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunctionBase
section


/-! # Opening actual representatives of the collected graph

Open both raw witnesses with all hypotheses in scope. Keep the
universal law for children of A available before the extra binders.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open RawCollect (guardRank)
open private fwd from Hub.CodeCoordBase

def children (a : Idx F) : Form F :=
  ((lit .here (up a)).imp (guard top)).forallFreeTop Kind.raw

theorem childrenOf (ga : Deduction Γ (guard (nm a)) 100 10)
    (small : F.length ≤ 20) (short : Γ.length ≤ 20) :
    Deduction Γ (children a) 100 100 := by
  have ind := Local.RankStep.hereditaryChildren (F:=F) (Γ:=Γ) small short
  unfold hereditary at ind
  apply ((ind.allE (nm a)).mp ga).enlarge (of_decide_eq_true rfl) (by decide)

theorem rChildren (ρ : VariableRenaming F G) (a : Idx F) :
    (children a).renameFree ρ = children (ρ a) := by
  rw [children,rename_forall]; rfl

structure Moves (Γ : Assumptions F) (g : C F) (a : Idx F) (d : Nat) : Prop where
  l : RawSeparate.Laws Γ (20000+d)
  s : Deduction Γ (Edge.scheme g) 5961 (112+d)
  c : Deduction Γ (children a) 100 (100+d)

theorem movesOpened : Moves opened (up classKey) (up .here) 0 :=
  ⟨available.l,edgeOpened,childrenOf available.ga (by decide +kernel) (by decide +kernel)⟩

theorem Moves.weaken (h : Moves Γ g a d) (q : Form F) : Moves (q :: Γ) g a (d+1) :=
  ⟨h.l.weaken q,h.s.weaken q,h.c.weaken q⟩

theorem Moves.lift (h : Moves Γ g a d) : Moves (liftHyps .raw Γ) (up g) (up a) (d+1) := by
  refine ⟨h.l.lift .raw,Edge.lift h.s .raw,?_⟩
  have j := h.c.lift .raw
  rw [Compose.weaken,rChildren] at j
  exact j

abbrev twice {s : Kind} (i : Variable F s) := up (up i)
abbrev xSlot (F : Ctx) : Idx (.raw :: .raw :: F) := up .here
abbrev sourceBody (g : C F) (a x y : Idx F) :=
  target (up g) (up a) (up x) (up y) .here
abbrev rowBody (g : C F) (a x y : Idx F) :=
  raw (twice g) (twice a) (twice x) (twice y) (xSlot F) .here
abbrev rowScope (Γ : Assumptions F) (g : C F) (a x y : Idx F) :=
  rowBody g a x y :: liftHyps .raw (sourceBody g a x y :: liftHyps .raw Γ)

theorem inRow {P : Form F} (h : Deduction Γ P k d) (g : C F) (a x y : Idx F) :
    Deduction (rowScope Γ g a x y) ((P.weakenFree Kind.raw).weakenFree Kind.raw) k (d+4) :=
  (((h.lift .raw).weaken _).lift .raw).weaken _

theorem Moves.inRow (h : Moves Γ g a d) (x y : Idx F) :
    Moves (rowScope Γ g a x y) (twice g) (twice a) (d+4) :=
  (h.lift.weaken _).lift.weaken _

theorem useRow {P : Form F} (h : D Γ (stored g a x y) d)
    (rp : formulaRank P ≤ 256)
    (body : D (rowScope Γ g a x y) ((P.weakenFree Kind.raw).weakenFree Kind.raw) e) :
    D Γ P (max d e + 8) := by
  let Δ := sourceBody g a x y :: liftHyps .raw Γ
  have m : Deduction Δ (sourceBody g a x y) 0 0 := .hyp .here
  have inner : D Δ (P.weakenFree Kind.raw) (e+4) := by
    apply (m.exE (b:=rowBody g a x y) (q:=P.weakenFree Kind.raw) body).enlarge _ (by omega)
    have r : formulaRank (rowBody g a x y) ≤ 18 := rankRaw ..
    rw [formulaRank_weaken]; unfold K; omega
  apply (h.exE (b:=sourceBody g a x y) (q:=P) inner).enlarge _ (by omega)
  have r : formulaRank (sourceBody g a x y) ≤ 18 := rankTarget ..
  unfold K; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunctionBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunctionCompare
section


/-! # Comparing two stored entries at the same source

The two literal sources may differ. First identify them using the
common guarded source, then apply the equality test on actual edges.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open RawCollect (guardRank)
open private fwd from Hub.CodeCoordBase



private theorem sourceLive (h : Moves Γ g a d) (hd : d ≤ 100)
    (r : D Γ (raw g a x y u v) 30000) : H Γ u 30100 := by
  have m : D Γ (lit u a) 30001 := by
    apply r.left.enlarge _ le_rfl
    have k := rankRaw g a x y u v
    unfold raw at k
    rw [formulaRank,litRank]; unfold K; omega
  have c := h.c
  unfold children at c
  apply ((c.allE (nm u)).mp m).enlarge (of_decide_eq_true rfl)
  omega

theorem sameSource (h : Moves Γ g a d) (hd : d ≤ 100)
    (hx : H Γ x 30000) (hy : H Γ y 30000) (hz : H Γ z 30000)
    (r : D Γ (raw g a x y u v) 30000) (s : D Γ (raw g a x z w t) 30000) :
    D Γ (ep y z) 31000 := by
  obtain ⟨i,hv,exu,eyv⟩ := rawParts r
  obtain ⟨j,ht,exw,ezt⟩ := rawParts s
  have hu := sourceLive h hd r
  have hw := sourceLive h hd s
  have eux := reverseEq (d:=30100) h.l (by omega) (grow hx) hu exu
  have euw := chainEq (d:=30200) h.l (by omega) (grow hu) (grow hx) (grow hw)
    (grow eux) (grow exw)

  have m := (((Edge.atEdges h.s u v w t).mp i).mp j)
  have evt : D Γ (ep v t) 30300 := by
    apply ((fwd m).mp euw).enlarge _ (by omega)
    have p := epRank u w
    have q := epRank v t
    simp only [formulaRank,K]; omega
  have eyt := chainEq (d:=30300) h.l (by omega) (grow hy) (grow hv)
    (grow ht) (grow eyv) evt
  have etz := reverseEq (d:=30100) h.l (by omega) (grow hz) ht ezt
  exact grow (chainEq (d:=30400) h.l (by omega) (grow hy) (grow ht) (grow hz)
    (grow eyt) (grow etz))

theorem againstRow (h : Moves Γ g a d) (hd : d ≤ 96)
    (hx : H Γ x 29000) (hy : H Γ y 29000) (hz : H Γ z 29000)
    (r : D Γ (raw g a x y u v) 29000) (s : D Γ (stored g a x z) 50100) :
    D Γ (ep y z) 50108 := by
  refine useRow (P:=ep y z) (e:=31000) s ((epRank ..).trans (by decide)) ?_
  have j := inRow r g a x z
  simp only [Compose.weaken,rRaw] at j
  simp only [Compose.weaken,rEp]
  exact sameSource (x:=twice x) (y:=twice y) (z:=twice z) (u:=twice u) (v:=twice v) (w:=xSlot F) (t:=.here)
    (h.inRow x z) (by omega) (grow (inRow hx g a x z)) (grow (inRow hy g a x z))
    (grow (inRow hz g a x z)) (grow j) ((Deduction.hyp .here).enlarge (by decide) (by decide))

theorem storedFunctional (h : Moves Γ g a d) (hd : d ≤ 92)
    (hx : H Γ x 28000) (hy : H Γ y 28000) (hz : H Γ z 28000)
    (r : D Γ (stored g a x y) 50050) (s : D Γ (stored g a x z) 50050) :
    D Γ (ep y z) 50116 := by
  refine useRow (P:=ep y z) (e:=50108) r ((epRank ..).trans (by decide)) ?_
  have j := inRow s g a x y
  simp only [Compose.weaken,rStored] at j
  simp only [Compose.weaken,rEp]
  exact againstRow (x:=twice x) (y:=twice y) (z:=twice z) (u:=xSlot F) (v:=.here)
    (h.inRow x y) (by omega) (grow (inRow hx g a x y)) (grow (inRow hy g a x y))
    (grow (inRow hz g a x y)) ((Deduction.hyp .here).enlarge (by decide) (by decide)) (grow j)

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunctionCompare
