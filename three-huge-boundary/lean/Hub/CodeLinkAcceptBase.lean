import Q5Bounds.Q5.Lower.Frontend.CodeLinkAccept
import Hub.CodeRootPairOrder
import Hub.CodeSearchSite
import Hub.CodeForcedFinish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkAcceptBase
section


/-! # Membership of the input in an arbitrary inductive set

Use guarded induction with the inductive set as a fixed raw parameter.
The step receives every smaller numeral's membership in this same set. -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open RawEventualStage (numeralLaw)
open Source.Forcing.Realize.Critical.CodeChecks (opened)
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open private Numeric.shift from Hub.CodeChild
open private Line.Gen.close from Hub.CodeForcedFinish
open private Line.Ground.readAll from Hub.CodeForcedFinish

def classScope := bind start (Line.read (LaverWA0.VonNeumannArithmetic.inductiveSet 0) (push v))

def belongs : Numeric.Pred (.raw :: base) :=
  Line.read (.mem 0 1) (SetArithmetic.two (name .here) (.fvar (.there .here)))

def inductionScope := Numeric.hypotheses classScope belongs

def law : Ref start (numeralLaw base) := by
  let f : Ref opened (numeralLaw _) :=
    .there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))
  exact .there (Numeric.shift .num (Numeric.shift .num f))

def valid : Ref start (guard (name input)) := by
  let g : Ref opened (guard (name .here)) :=
    .there (.there (.there (.there (.there (.there (.there (.there .here)))))))
  exact .there (Numeric.shift .num (Numeric.shift .num g))

private theorem memberRank : formulaRank belongs ≤ 64 :=
  (Line.read_rank _ _).trans (by decide)

private theorem atInput (step : Deduction inductionScope belongs 65536 65536) :
    Deduction classScope
      (Line.read (.mem 1 0) (push v)) 67000 67000 := by
  have N : Ref classScope (numeralLaw _) := .there (.there (Numeric.shift .raw law))
  have G : Ref classScope (guard (name (.there input))) :=
    .there (.there (Numeric.shift .raw valid))
  have h := Numeric.allIndices (P:=belongs) (memberRank.trans (by decide)) N step
  have u := Deduction.allE (b:=(guard (name .here)).imp belongs) h (number (.there input))
  have hit := Deduction.mp (p:=guard (name (.there input)))
    (q:=Line.read (.mem 1 0) (push v)) u (Deduction.hyp G)
  apply hit.enlarge
  · have r := memberRank
    simp only [formulaRank,rank_guard,List.length_cons]
    have l : base.length ≤ 100 := by decide
    omega
  · have e : classScope.length ≤ 100 := of_decide_eq_true rfl
    have l : (Kind.raw :: base).length ≤ 100 := by decide
    omega

theorem numberAtInput (step : Deduction inductionScope belongs 65536 65536) :
    Deduction start natural (2^254) (2^254) := by
  have r : formulaRank natural ≤ 67000 := (Line.read_rank _ _).trans (by decide +kernel)
  have e : natural = Line.Gen.every (Line.read (LaverWA0.VonNeumannArithmetic.inductiveSet 0) (push v))
      (Line.read (.mem 1 0) (push v)) := by
    rw [natural,VonNeumannArithmetic.number,Line.Ground.readAll]
    rfl
  rw [e] at r ⊢
  exact (Line.Gen.close r (atInput step)).enlarge (by decide) (by decide)

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkAcceptBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkLanguage
section



/-! # A one-input ground formula for the eleven verifier fields -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (Holds rename holds_rename two three)
open Line.Ground (inductionF invariantF readout premise)

def combine {α : Type} (pair : α → α → α)
    (a b i j s ind out refl trans data check : α) : α :=
  pair a (pair b (pair i (pair j (pair s (pair
    (pair ind (pair out (pair refl (pair trans data)))) check)))))

/-- The original number occupies slot 11. The other slots are the
eleven fields, with the root repeated in the current-line position. -/
def testsF : HF.Formula 12 :=
  combine andF
    (rename (two 0 1) (.mem 0 1))
    (rename (three 2 0 0) (entry 0 1 2))
    (rename (two 8 3) (.mem 0 1))
    (rename (two 9 3) (.mem 0 1))
    (rename (two 10 3) (.mem 0 1))
    (rename (fixedFields Fin.castSucc) (Restricted.test atomic (inductionF (invariantF Line.acceptable))))
    (rename (rowFields Fin.castSucc) (Restricted.test atomic readout))
    (rename (two 1 2) Line.Ground.reflF)
    (rename (two 1 2) Leaf.transF)
    dataF
    (rename (rowFields Fin.castSucc) (Restricted.test atomic (premise Line.acceptable)))

def requestF : HF.Formula 1 :=
  ex (ex (ex (ex (ex (ex (ex (ex (ex (ex (ex testsF))))))))))

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkLanguage

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkPack
section


/-! # Packaging the guards contributed by the set quantifiers -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
variable {F : Ctx} {Γ : Assumptions F} {d e k : Nat} {p q : Form F}

private structure Paid (Γ : Assumptions F) (p : Form F) (k d : Nat) : Prop where
  proof : Deduction Γ p k d
  cap : formulaRank p + 4 ≤ k

private theorem Paid.proj (h : Paid Γ (p.conj q) k d) :
    Paid Γ p k (d+1) ∧ Paid Γ q k (d+1) := by
  have w := h.cap
  rw [formulaRank] at w
  exact ⟨⟨h.proof.left.enlarge (by simp only [formulaRank]; omega) le_rfl,by omega⟩,
    ⟨h.proof.right.enlarge (by simp only [formulaRank]; omega) le_rfl,by omega⟩⟩

private theorem Paid.pair (a : Paid Γ p k d) (b : Paid Γ q k e) :
    Paid Γ (p.conj q) k (max e (d+1) + 1) := by
  have u := a.cap
  have v := b.cap
  exact ⟨(a.proof.andI b.proof).enlarge (by simp only [formulaRank]; omega) le_rfl,
    by rw [formulaRank]; omega⟩

private theorem Paid.first (h : Ref Γ p) (cap : formulaRank p + 4 ≤ k) : Paid Γ p k 0 :=
  ⟨(Deduction.hyp h).enlarge (Nat.zero_le _) le_rfl,cap⟩

def bare (a b i j s t c : Form F) :=
  a.conj (b.conj (i.conj (j.conj (s.conj (t.conj c)))))

def full (a b i j s t c u v w y : Form F) :=
  (u.conj (a.conj b)).conj (((v.conj i).conj ((w.conj j).conj
    ((y.conj s).conj t))).conj c)

variable {a b i j s t c u v w y : Form F}

theorem bareRank (h : formulaRank (full a b i j s t c u v w y) ≤ k) :
    formulaRank (bare a b i j s t c) ≤ k := by
  simp only [bare,full,formulaRank,max_le_iff] at *
  exact ⟨h.1.2.1,h.1.2.2,h.2.1.1.2,h.2.1.2.1.2,h.2.1.2.2.1.2,h.2.1.2.2.2,h.2.2⟩

theorem addGuards (U : Ref Γ u) (V : Ref Γ v) (W : Ref Γ w) (Y : Ref Γ y)
    (h : formulaRank (full a b i j s t c u v w y) ≤ k) :
    Deduction (bare a b i j s t c :: Γ) (full a b i j s t c u v w y) (k+4) 24 := by
  have P : Paid (bare a b i j s t c :: Γ) (bare a b i j s t c) (k+4) 0 :=
    Paid.first .here (Nat.add_le_add_right (bareRank h) _)
  simp only [full,formulaRank,max_le_iff] at h
  have A := Paid.first (Ref.there (q:=bare a b i j s t c) U) (Nat.add_le_add_right h.1.1 4)
  have B := Paid.first (Ref.there (q:=bare a b i j s t c) V) (Nat.add_le_add_right h.2.1.1.1 4)
  have C := Paid.first (Ref.there (q:=bare a b i j s t c) W) (Nat.add_le_add_right h.2.1.2.1.1 4)
  have D := Paid.first (Ref.there (q:=bare a b i j s t c) Y) (Nat.add_le_add_right h.2.1.2.2.1.1 4)
  obtain ⟨a',p₂⟩ := P.proj
  obtain ⟨b',p₃⟩ := p₂.proj
  obtain ⟨i',p₄⟩ := p₃.proj
  obtain ⟨j',p₅⟩ := p₄.proj
  obtain ⟨s',p₆⟩ := p₅.proj
  obtain ⟨t',c'⟩ := p₆.proj
  have law := (B.pair i').pair ((C.pair j').pair ((D.pair s').pair t'))
  exact ((A.pair (a'.pair b')).pair (law.pair c')).proof.enlarge le_rfl (by decide)

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkPack

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkCost
section



/-! # Rank allowance for the linked forcing packet

The three fixed tests share the depth estimates for the numerical
search and the simultaneous line implication. The varying links enter
the packet only through conjunction.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open GraphKit (depth depth_rename)
open Line.Ground (atNames readout lineF inductionF invariantF allCost)
open private condRank from Hub.CodeForcedFinish
open private pairCap from Hub.CodeRootPairOrder

theorem checkRank255 : formulaRank (check Line.acceptable) ≤ 2^255 :=
  (Line.Ground.ranks8 Line.acceptable_depth η).1.trans
    (by decide : Line.Ground.rowCost (2^250) ≤ 2^255)

private theorem priceAt {φ : HF.Formula 8} (h : depth φ ≤ 2^250+1) :
    formulaRank (atNames φ η) + 2 ≤ 2^255 := by
  apply le_trans (Nat.add_le_add_right (Line.Ground.forceRank φ η) 2)
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 16 h) _) _)
  decide

private theorem readoutBound : formulaRank (atNames readout η) + 2 ≤ 2^255 := by
  apply priceAt
  have a : depth Line.satF ≤ 800 := Line.satDepth
  rw [readout,depth,Line.Ground.response,Line.Ground.positive,depth_rename,depth_rename]
  have cap (x y : Nat) (h : x ≤ 800) (l : y ≤ 2^250) : max x y + 1 ≤ 2^250+1 :=
    Nat.add_le_add_right (max_le (h.trans (by decide)) l) 1
  exact cap _ _ a Line.check_depth

theorem readoutRank255 : formulaRank (atNames readout η) ≤ 2^255 :=
  (Nat.le_add_right _ 2).trans readoutBound

private theorem inductionBound {B : HF.Formula 1} (h : depth B ≤ 2^250) :
    allCost B + 1 ≤ 2^255 :=
  (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 16
    (Nat.add_le_add_right (Line.Ground.depth_line h) 7)) 363) 1).trans
    (by decide : 363 + 16 * (2^250 + 970 + 7) + 1 ≤ 2^255)

private theorem inductionPrice (B : HF.Formula 1) :
    formulaRank (atNames (inductionF (invariantF B)) fixed) ≤ allCost B + 1 := by
  have h := Line.Ground.forceRank (inductionF (invariantF B)) fixed
  rw [Line.Ground.depth_induction,invariantF,depth,depth] at h
  apply h.trans
  unfold allCost
  omega

theorem inductionRank255 :
    formulaRank (atNames (inductionF (invariantF Line.acceptable)) fixed) ≤ 2^255 :=
  (inductionPrice _).trans (inductionBound Line.acceptable_depth)

theorem lawsRank255 {links : Form Env} (rank : formulaRank links + 2 ≤ 2^255) :
    formulaRank (laws (attached links)) + 2 ≤ 2^255 :=
  certificate_rank (by decide) (inductionBound Line.acceptable_depth) (pairCap readoutBound rank)

private theorem combinePacket {B : HF.Formula 1} {p : Form Env}
    (hc : formulaRank (check B) ≤ 2^255) (hp : formulaRank p + 2 ≤ 2^255) :
    formulaRank (packet B p) ≤ 2^255 := by
  have hl : formulaRank p ≤ 2^255 := (Nat.le_add_right _ 2).trans hp
  have small : formulaRank condition ≤ 2^255 := condRank.trans (by decide)
  exact max_le small (max_le hl hc)

theorem packetRank255 {links : Form Env} (rank : formulaRank links + 2 ≤ 2^255) :
    formulaRank (packet Line.acceptable (laws (attached links))) ≤ 2^255 :=
  combinePacket checkRank255 (lawsRank255 rank)

private theorem reserve {n : Nat} (h : n ≤ 2^255) : n + 20 ≤ 2^256 :=
  (Nat.add_le_add_right h 20).trans (by decide)

theorem checkRoom : formulaRank (check Line.acceptable) + 20 ≤ 2^256 :=
  reserve checkRank255

theorem readoutRoom : formulaRank (atNames readout η) + 20 ≤ 2^256 :=
  reserve readoutRank255

theorem inductionRoom :
    formulaRank (atNames (inductionF (invariantF Line.acceptable)) fixed) + 20 ≤ 2^256 :=
  reserve inductionRank255

theorem packetRoom {links : Form Env} (rank : formulaRank links + 2 ≤ 2^255) :
    formulaRank (packet Line.acceptable (laws (attached links))) + 20 ≤ 2^256 :=
  reserve (packetRank255 rank)

end Q5Bounds.Frontend.CodeInduction.ForcedFinish
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkCost

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkSupply
section




/-! # Converting a set-theoretic witness block to the forcing packet -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open RawAccessibleNames (guard)
open Source (Deduction)
open Line (read)
open SetArithmetic (two)
open private transDepth from Hub.CodeSearchSite
open private Line.Gen.wkGuard from Hub.CodeForcedFinish

private theorem slim {p q r l : Form Env} (s : l = p.conj (q.conj r))
    (a : formulaRank p ≤ 4096) (b : formulaRank q ≤ 4096) (c : formulaRank r ≤ 3058) :
    formulaRank l + 2 ≤ 2^255 := by
  subst l
  simp only [formulaRank]
  omega

theorem cap255 : formulaRank links + 2 ≤ 2^255 := by
  have a : formulaRank (read Line.Ground.reflF (two (η 1) (η 2))) ≤ 4096 :=
    (Line.read_rank _ _).trans (by decide +kernel)
  have b : formulaRank (read Leaf.transF (two (η 1) (η 2))) ≤ 4096 :=
    (Line.read_rank _ _).trans ((Nat.add_le_add_left
      (Nat.mul_le_mul_left 4 transDepth) 18).trans (by decide))
  exact slim rfl a b data_rank

private def liftRef {F : Ctx} {Γ : Assumptions F} {p : Form F} (h : Ref Γ p) :
    Ref (liftHyps .raw Γ) (p.weakenFree Kind.raw) := by
  induction h with
  | here => exact .here
  | there _ ih => exact .there ih

private def guarded {F : Ctx} (Γ : Assumptions F) :
    (n : Nat) → (i : Fin n) → Ref (guardedScope Γ n)
      (guard (.fvar (GraphKit.before F (ScopeTransfer.slot n i))))
  | 0, i => Fin.elim0 i
  | n+1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact .here
    · have h := liftRef (guarded Γ n j)
      rw [Line.Gen.wkGuard] at h
      exact .there h

/-- There is no free guard premise on the four field references. -/
theorem install (a b i j s t c q : Form Env)
    (shape : q = full a b i j s t c (guard (field 0)) (guard (field 8))
      (guard (field 9)) (guard (field 10))) (cap : formulaRank q ≤ 2^255) :
    Deduction (guardedEx base 11 (bare a b i j s t c) :: start)
      (Telescope.witnesses base fields q) (2^256) 288 := by
  subst q
  have useFields := addGuards (guarded start 11 0) (guarded start 11 8)
    (guarded start 11 9) (guarded start 11 10) cap
  have bound {m : Nat} (h : m ≤ 2^255) : m + 20 + 8*11 ≤ 2^256 := by omega
  exact moveBlock 11 _ _ (by decide) (bound (bareRank cap)) (bound cap)
    (useFields.enlarge (by decide) le_rfl)

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkSupply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkRequest
section


/-! # The eleven guarded names needed from the graph -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open RawAccessibleNames (guard)
open Source (Deduction)
open Line (read)
open Line.Ground (atNames inductionF invariantF)
open SetArithmetic (two three)
open VonNeumannArithmetic (entry)

private theorem applyBlock {p q : Form Env} (hp : formulaRank p ≤ 2^255)
    (hq : formulaRank q ≤ 2^255)
    (produce : Deduction start (guardedEx base 11 p) (2^256) (2^256-1))
    (useBlock : Deduction (guardedEx base 11 p :: start)
      (Telescope.witnesses base fields q) (2^256) 288) :
    Deduction start (Telescope.witnesses base fields q) (2^256) (2^256) := by
  have l := (ranks (F:=base) 11 p).1
  have r : formulaRank (Telescope.witnesses base fields q) ≤ 2^255 :=
    (ranks (F:=base) 11 q).2.le.trans hq
  have w : formulaRank (guardedEx base 11 p) ≤ 2^255 + 88 :=
    l.trans (Nat.add_le_add_right (max_le (by decide) hp) _)
  apply (produce.cut useBlock).enlarge
  · rw [formulaRank]
    omega
  · decide

private theorem unpack (a b i j s t c p q : Form Env)
    (hp : p = bare a b i j s t c)
    (hq : q = full a b i j s t c (guard (field 0)) (guard (field 8))
      (guard (field 9)) (guard (field 10))) (bound : formulaRank q ≤ 2^255)
    (produce : Deduction start (guardedEx base 11 p) (2^256) (2^256-1)) :
    Deduction start (Telescope.witnesses base fields q) (2^256) (2^256) := by
  subst p q
  exact applyBlock (bareRank bound) bound produce (install a b i j s t c _ rfl bound)

private def memAt (a b : Raw Env) := read (.mem 0 1) (two a b)
private def edgeAt := read (entry 0 1 2) (three (η 2) (η 0) (η 0))
private def inside (x : Fin 11) := memAt (field x) (field 3)
private def lawAt := (atNames (inductionF (invariantF Line.acceptable)) fixed).conj
  (attached links)

/-- The guards come from the set quantifiers themselves. The assertion
under the binders uses only the eleven tests of `Ready`, with their order
and the input name fixed by the same tuple of witnesses. -/
def testsAt := bare (memAt (η 0) (η 1)) edgeAt (inside 8) (inside 9) (inside 10)
  lawAt (check Line.acceptable)

def witnesses := guardedEx base 11 testsAt

theorem toRequest (produce : Deduction start witnesses (2^256) (2^256-1)) :
    Deduction start (request Line.acceptable (laws (attached links))) (2^256) (2^256) :=
  unpack (memAt (η 0) (η 1)) edgeAt (inside 8) (inside 9) (inside 10)
    lawAt (check Line.acceptable) testsAt (packet Line.acceptable (laws (attached links)))
    rfl rfl (packetRank255 cap255) produce

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkRequest

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkDecode
section





noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Line (read read_rename)
open SetArithmetic (two three two_map three_map)
open VonNeumannArithmetic (andF ex)

private theorem combineRead {F : Ctx} {r : Nat} (v : Fin r → Raw F)
    (a b i j s ind out refl trans data last : HF.Formula r) :
    Convert (read (combine andF a b i j s ind out refl trans data last) v)
      (combine Formula.conj (read a v) (read b v) (read i v) (read j v)
        (read s v) (read ind v) (read out v) (read refl v) (read trans v)
        (read data v) (read last v)) 10 := by
  have join {m n : Nat} {A B : HF.Formula r} {P Q : Form F}
      (h : Convert (read A v) P m) (g : Convert (read B v) Q n) :
      Convert (read (andF A B) v) (P.conj Q) (m+n+1) := h.join g
  have laws := join (Convert.same (read ind v)) (join (Convert.same (read out v))
    (join (Convert.same (read refl v)) (join (Convert.same (read trans v))
      (Convert.same (read data v)))))
  exact join (Convert.same (read a v)) (join (Convert.same (read b v))
    (join (Convert.same (read i v)) (join (Convert.same (read j v))
      (join (Convert.same (read s v)) (join laws (Convert.same (read last v)))))))

private def actual := args field (name z)

theorem fieldsAgree : Convert (read testsF actual) testsAt 10 := by
  have base : actual ∘ fixedFields Fin.castSucc = fixed :=
    funext fun j => Fin.snoc_castSucc (α := fun _ => Raw Env) (name z) field ⟨j.val,by omega⟩
  have row : actual ∘ rowFields Fin.castSucc = η := by
    funext j
    repeat' first | rfl | exact Fin.elim0 j |
      refine Fin.cases ?_ ?_ j <;> clear j <;> try intro j
  unfold testsF
  apply (fun {p q : Form Env} (h : Convert p q 10) (eq : q = testsAt) =>
    show Convert p testsAt 10 from eq ▸ h) (combineRead actual _ _ _ _ _ _ _ _ _ _ _)
  simp only [read_rename,base,row,two_map,three_map]
  rfl

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkDecode
