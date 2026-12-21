import Hub.CodeSiteTagSchemeRules
import Hub.CodeRowGateRejectKey
import Hub.CodeRowUnaryLookupBase
import Hub.CodeRowUnaryLookupTag
import Hub.CodeRowLogicReflCode
import Hub.CodeRowTrailEnter
import Hub.CodeRowFlagLow
import Hub.CodeRowFlagCompare

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumeric
section



/-! # Relating live assignments to numerical answer addresses

Each in-scope variable has one common value for its term-table lookup
and its row in some bounded answer. The indices in the latter include
the extra dummy binders used in the numerical comparison.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

def CanHit (good : HF.Formula 1) (k : Nat) (p a b : Fin n) :=
  ex (andF (can good 0) (index k 0 p.succ a.succ b.succ))

theorem canHitMap (g : Fin n → Fin m) :
    rename g (CanHit good k p a b) = CanHit good k (g p) (g a) (g b) := by
  rw [CanHit,Line.rename_ex,Line.rename_and,renameCan,indexMap]
  rfl

theorem canHitSize (sg : depth good ≤ 1000) (hk : k ≤ 1) (p a b : Fin n) :
    depth (CanHit good k p a b) ≤ 1110 := by
  have s := canSize sg (0 : Fin (n+1))
  rw [CanHit,depth_ex,depth_and]
  have q := indexSize hk 0 p.succ a.succ b.succ
  omega

theorem hitAtAddress (sg : depth good ≤ 1000) (hk : k ≤ 1)
    (atRow : Address Γ k i p a b h r w) (ok : Pf Γ (can good i) d) :
    Pf Γ (CanHit good k p a b) (max d 132+36) := by
  have z : Fits Γ (CanHit good k p a b) (max d 132+36) := by
    unfold CanHit
    apply Fits.some i
    rw [Line.rename_and,renameCan,indexMap]
    exact (done ok).and (done (atRow.read hk))
  exact z ((canHitSize sg hk ..).trans (by decide))

def assignRow (good : HF.Formula 1) (T σ r a i u x y j : Fin n) :=
  andF (number u) <| andF (number j) <| andF (plus i r j) <| andF (tagged 0 x i) <|
    andF (tripleF T x σ u) <| andF (tagged 0 y j) (CanHit good 0 y a u)

def assignedAt (good : HF.Formula 1) (T σ r a i : Fin n) :=
  ex (ex (ex (ex (assignRow good T.succ.succ.succ.succ σ.succ.succ.succ.succ
    r.succ.succ.succ.succ a.succ.succ.succ.succ i.succ.succ.succ.succ 3 2 1 0))))

def Assigned (good : HF.Formula 1) (T σ N r a : Fin n) :=
  HF.Formula.all ((HF.Formula.mem 0 N.succ).imp
    (assignedAt good T.succ σ.succ r.succ a.succ 0))

theorem assignRowMap (g : Fin n → Fin m) :
    rename g (assignRow good T σ r a i u x y j) =
      assignRow good (g T) (g σ) (g r) (g a) (g i) (g u) (g x) (g y) (g j) := by
  simp only [assignRow,Line.rename_and,Line.rename_number,Line.rename_plus,tagged,
    Line.rename_ex,Line.rename_num,Line.rename_pair,tripleMap,canHitMap]
  rfl

theorem assignedAtMap (g : Fin n → Fin m) :
    rename g (assignedAt good T σ r a i) = assignedAt good (g T) (g σ) (g r) (g a) (g i) := by
  simp only [assignedAt,Line.rename_ex,assignRowMap]
  rfl

theorem assignedMap (g : Fin n → Fin m) :
    rename g (Assigned good T σ N r a) = Assigned good (g T) (g σ) (g N) (g r) (g a) := by
  rw [Assigned,rename,rename,rename,assignedAtMap]
  rfl

theorem assignRowSize (sg : depth good ≤ 1000) (T σ r a i u x y j : Fin n) :
    depth (assignRow good T σ r a i u x y j) ≤ 1150 := by
  have s := canHitSize sg (k:=0) (by decide) y a u
  have p := Row.MP.Tag.tagSize (k:=0) (by decide) x i
  have q := Row.MP.Tag.tagSize (k:=0) (by decide) y j
  have h : depth (plus i r j) = 77 := AddAdvance.graphDepth i r j
  simp only [assignRow,depth_and,AddAdvance.numDepth,h,GuardRewrite.Lookup.tripleDepth]
  omega

theorem assignedAtSize (sg : depth good ≤ 1000) (T σ r a i : Fin n) :
    depth (assignedAt good T σ r a i) ≤ 1170 := by
  have h := assignRowSize sg T.succ.succ.succ.succ σ.succ.succ.succ.succ
    r.succ.succ.succ.succ a.succ.succ.succ.succ i.succ.succ.succ.succ 3 2 1 0
  simp only [assignedAt,depth_ex]
  omega

theorem assignedSize (sg : depth good ≤ 1000) (T σ N r a : Fin n) :
    depth (Assigned good T σ N r a) ≤ 1180 := by
  have h := assignedAtSize sg T.succ σ.succ r.succ a.succ 0
  simp only [Assigned,depth]
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumeric

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericRead
section



/-! # A singleton numerical environment

An internal index below one is equal to zero. The equality transports
the entire package, including its witnesses and numerical address.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Row.Unary.Alignment (takeBoth)

theorem assignedAtIntro (sg : depth good ≤ 1000)
    (nu : Pf Γ (number u) d) (nj : Pf Γ (number j) d) (add : Pf Γ (plus i r j) d)
    (tx : Pf Γ (tagged 0 x i) d) (val : Pf Γ (tripleF T x σ u) d)
    (ty : Pf Γ (tagged 0 y j) d) (ok : Pf Γ (CanHit good 0 y a u) d) :
    Pf Γ (assignedAt good T σ r a i) (d+220) := by
  have row : Fits Γ (assignRow good T σ r a i u x y j) (d+160) := by
    exact ((done nu).and ((done nj).and ((done add).and ((done tx).and
      ((done val).and ((done ty).and (done ok))))))).pad (by omega)
  have proof : Fits Γ (assignedAt good T σ r a i) (d+208) := by
    unfold assignedAt
    apply Fits.some u
    simp only [Line.rename_ex,assignRowMap]
    apply Fits.some x
    simp only [Line.rename_ex,assignRowMap]
    apply Fits.some y
    simp only [Line.rename_ex,assignRowMap]
    apply Fits.some j
    rw [assignRowMap]
    exact row
  exact pad (proof ((assignedAtSize sg ..).trans (by decide))) (by omega)

theorem belowOne (A : Base Γ) (zero : Pf Γ (empty z) 0)
    (one : Pf Γ (numeralF o 1) 0) (lt : Pf Γ (.mem i o) 0) :
    Pf Γ (.eq i z) 1024 := by
  rw [numeralF,numeralF] at one
  refine pad (takeBoth (d:=800) one (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_)
    (by decide)
  intro Θ ext e s
  have r := (AddAdvance.successorTest (a:=0) (b:=o.succ) s.arithmetic i.succ).1
  have j : AddSeed.Pf Θ (orF (.mem i.succ 0) (.eq i.succ 0)) 283 :=
    AddSeed.ap r (Deriv.arithmetic (e:=0) (carry ext lt))
  have no : Pf Θ ((HF.Formula.mem i.succ 0).imp .bot) 2 :=
    (e.allE i.succ).enlarge (of_decide_eq_true rfl) le_rfl
  have g := A.map ext
  have q := g.facts.data.basis.env.emptyEq (x:=0) (y:=z.succ)
    e.arithmetic (carry ext zero).arithmetic
  have h : Pf Θ (.eq i.succ 0) 284 :=
    ap (j.enlarge (show AddSeed.K ≤ K by decide) le_rfl) no
  exact pad (Order.AtRank.trans (by decide) g.eq h (q.enlarge (by decide) le_rfl)) (by decide)

theorem assignedAtChange (sg : depth good ≤ 1000) (A : Base Γ)
    (fz : Pf Γ (.eq i z) 1024) (atZ : Pf Γ (assignedAt good T σ r a z) d) :
    Pf Γ (assignedAt good T σ r a i) (max d 16000+1) := by
  have agreement : Order.AtRank.Agree K Γ (atSlot z) (atSlot i) 1029 := by
    refine Fin.cases ?_ ?_
    · exact ⟨Order.AtRank.symm (by decide) A.eq fz,pad fz (by decide)⟩
    intro j
    have v := Order.AtRank.refl (k:=K) (by decide) A.eq j
    exact ⟨pad v (by decide),pad v (by decide)⟩
  have sm := assignedAtSize sg T.succ σ.succ r.succ a.succ 0
  have flow := Order.AtRank.congr A.eq (assignedAt good T.succ σ.succ r.succ a.succ 0)
    (by unfold K; omega) _ _ agreement (by decide)
  rw [assignedAtMap,assignedAtMap] at flow
  exact pad (ap flow atZ) (by omega)

theorem assignedOne (sg : depth good ≤ 1000) (A : Base Γ)
    (zero : Pf Γ (empty z) 0) (one : Pf Γ (numeralF o 1) 0)
    (atZ : Pf Γ (assignedAt good T σ r a z) d) :
    Pf Γ (Assigned good T σ o r a) (max d 16000+7) := by
  let P := HF.Formula.mem 0 o.succ
  have l := Strong.bind Γ P
  have e := belowOne (i:=0) (z:=z.succ) (A.map l) (carry l zero)
    (Row.MP.Tag.mapLit l one) (get List.mem_cons_self)
  have u := carry l atZ
  rw [assignedAtMap] at u
  have value := assignedAtChange sg (A.map l) e u
  have proof : Fits Γ (Assigned good T σ o r a) (max d 16000+7) :=
    (done value).imp.all
  exact proof ((assignedSize sg ..).trans (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericHead
section




/-! # Starting the interpretation on the actual numerical witness

The numeral zero is also the code of variable zero, since J(0,0)=0.
The operational head equation and the numerical answer row therefore
supply the two sides of the assignment at the same code.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {G : HF.Formula 1} {S : Fin 6 → Fin n} {ν : Fin n}

theorem zeroTagged (A : Base Γ) (nz : Pf Γ (number z) 0)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0) :
    Pf Γ (tagged 0 z z) 6036 := by
  have p := Tag.Scheme.zeroPair A nz.arithmetic zero
  let P := pairF z z z
  have h := Row.Rejection.Gate.taggedAt (Γ:=P::Γ) (t:=z) (x:=z) (a:=z) (k:=0)
    (by decide) (extra P (zero.enlarge (by decide) le_rfl)) (get List.mem_cons_self)
  exact h.inlineProof p

theorem headValue (B : Tag.Book Γ G S) (paid : Order.closed n adjoinF ∈ Γ)
    (nz : Pf Γ (number z) 0) (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (head : Pf Γ (.mem w (S 2)) 0) (stack : Pf Γ (ordered w ν σ) 0)
    (live : Pf Γ (.mem σ (S 2)) 0) :
    Pf Γ (tripleF (S 4) z σ w) (2^232) := by
  have ez : Pf Γ (empty z) 0 := by
    rw [numeralF] at zero
    exact zero.enlarge (by decide) le_rfl
  let P := tagged 0 z z
  have e := Force.addContext Γ P
  have q := Row.Unary.Lookup.top (i:=z) (a:=z) (B.basis.map e) (B.ground.map e)
    (.tail _ paid) (extra P (pad B.terms (by decide))) (extra P (pad live (by decide)))
    (extra P head) (extra P stack) (extra P (pad nz (by decide)))
    (get List.mem_cons_self) (extra P ez)
  exact pad (q.inlineProof (zeroTagged B.basis nz zero)) (by decide)

theorem assignedHead (sg : depth good ≤ 1000) (B : Tag.Book Γ G S)
    (paid : Order.closed n adjoinF ∈ Γ)
    (nz : Pf Γ (number z) 0) (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (one : AddSeed.Pf Γ (numeralF o 1) 0) (nw : Pf Γ (number w) 0)
    (head : Pf Γ (.mem w (S 2)) 0) (stack : Pf Γ (ordered w ν σ) 0)
    (live : Pf Γ (.mem σ (S 2)) 0) (hit : Pf Γ (CanHit good 0 z a w) d) :
    Pf Γ (Assigned good (S 4) σ o z a) (max d (2^232)+256) := by
  have value := headValue B paid nz zero head stack live
  have tag := zeroTagged B.basis nz zero
  rw [numeralF] at zero
  have add := DecoderArithmetic.Unpair.sumZero B.basis.facts.data.basis.env
    nz.arithmetic (AddSeed.pad zero (by decide))
  have r := assignedAtIntro (d:=max d (2^232)) sg
    (pad nw (by omega)) (pad nz (by omega)) (add.enlarge (by decide) (by omega))
    (pad tag (by omega)) (pad value (by omega)) (pad tag (by omega)) (pad hit (by omega))
  exact pad (assignedOne sg B.basis (zero.enlarge (by decide) le_rfl)
    (one.enlarge (by decide) le_rfl) r) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericHead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericResult
section




/-! # Exporting internal answer evidence to a prescribed address

The assignment proof chooses its own output code. Uniqueness of the
three numerical pair operations lets the caller read that result at a
separately computed address, without fixing the chosen answer table.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Row.Unary.Alignment (takeBoth)
open Row.Rejection.Probe.Logic.Special.Alignment (withAddress)
open Row.MP.Witness.Reach.Pure (zeroUnique pairFunctional)
open private Row.Unary.Alignment.oneSame
  from Hub.CodeRowLogicReflCode
variable {h' r' w' : Fin n}

private theorem addressPair (A : Base Γ) (v : Pf Γ (.eq x i) d) (u : Pf Γ (.eq y j) e)
    (p : Pf Γ (pairF x y z) 24) (q : Pf Γ (pairF i j w) 24) :
    Pf Γ (.eq z w) (d+e+410000) := by
  let P := pairF x y z
  let Q := pairF i j w
  let R := HF.Formula.eq x i
  let S := HF.Formula.eq y j
  have B := A.map (Force.comp (Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q))
    (Force.comp (Force.addContext (Q::P::Γ) R) (Force.addContext (R::Q::P::Γ) S)))
  have t := pairFunctional (x:=x) (i:=i) (y:=y) (j:=j) (z:=z) (w:=w) (d:=0) B
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
  have k := (t.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof
    (extra R (extra Q (extra P u)))
  exact pad (((k.inlineProof (extra Q (extra P v))).inlineProof (extra P q)).inlineProof p)
    (by omega)

private theorem addressLabel (A : Base Γ) (hk : k ≤ 1)
    (p : Pf Γ (numeralF h k) 24) (q : Pf Γ (numeralF h' k) 24) :
    Pf Γ (.eq h h') 2000 := by
  let P := numeralF h k
  let Q := numeralF h' k
  have B := A.map (Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q))
  have t : AddSeed.Pf (Q::P::Γ) (.eq h h') 1800 := by
    rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
    · exact AddSeed.pad (zeroUnique (x:=h) (y:=h') B
        (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)) (by decide)
    exact Row.Unary.Alignment.oneSame (x:=h) (y:=h') B.facts.data.basis.env
      (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  exact pad (((t.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof
    (extra P q)).inlineProof p) (by decide)

theorem addressSame (A : Base Γ) (hk : k ≤ 1)
    (left : Address Γ k i p a b h r w) (right : Address Γ k j p a b h' r' w') :
    Pf Γ (.eq i j) 1500000 := by
  have rfl' := Order.AtRank.refl (k:=K) (by decide) A.eq
  have e₁ := addressPair A (rfl' a) (rfl' b) left.inner right.inner
  have e₂ := addressPair A (rfl' p) e₁ left.middle right.middle
  have e₃ := addressLabel A hk left.label right.label
  exact pad (addressPair A e₃ e₂ left.outer right.outer) (by decide)

private theorem moveCan (A : Base Γ) (sg : depth good ≤ 1000)
    (eq : Pf Γ (.eq i j) 1500000) (ok : Pf Γ (can good i) 0) :
    Pf Γ (can good j) 2000000 := by
  have h : Order.AtRank.Agree K Γ (atSlot i) (atSlot j) 1500005 := by
    refine Fin.cases ?_ ?_
    · exact ⟨pad eq (by decide),Order.AtRank.symm (by decide) A.eq eq⟩
    intro u
    have v := Order.AtRank.refl (k:=K) (by decide) A.eq u
    exact ⟨pad v (by decide),pad v (by decide)⟩
  have sm := canSize sg (0 : Fin (n+1))
  have t := Order.AtRank.congr A.eq (can good (0 : Fin (n+1))) (by unfold K; omega)
    _ _ h (by decide)
  rw [renameCan,renameCan] at t
  exact pad (ap t ok) (by omega)

theorem canAtAddress (A : Base Γ) (sg : depth good ≤ 1000) (hk : k ≤ 1)
    (target : Address Γ k i p a b h r w) (ok : Pf Γ (CanHit good k p a b) d) :
    Pf Γ (can good i) (d+3000000) := by
  have sm := canSize sg i
  refine pad (takeBoth (d:=2000200) ok ((canHitSize sg hk ..).trans (by decide))
    (sm.trans (by decide)) ?_) (by omega)
  intro Θ e val idx
  rw [renameCan]
  refine withAddress idx hk ((canSize sg ..).trans (by decide)) ?_
  intro m Δ f u h' r' w' raw
  have z := Force.comp e u
  have v := carry u val
  rw [renameCan] at v ⊢
  exact moveCan (A.map z) sg (addressSame (A.map z) hk raw (target.map z)) v

theorem canAtIndex (A : Base Γ) (sg : depth good ≤ 1000) (hk : k ≤ 1)
    (target : Pf Γ (index k i p a b) 0) (ok : Pf Γ (CanHit good k p a b) d) :
    Pf Γ (can good i) (d+3000200) := by
  refine withAddress (d:=d+3000000) target hk ((canSize sg i).trans (by decide)) ?_
  intro m Δ f u h' r' w' raw
  have v := carry u ok
  rw [canHitMap] at v
  rw [renameCan]
  exact canAtAddress (A.map u) sg hk raw v

theorem Point.can (A : Base Γ) (sg : depth good ≤ 1000) (pt : Point Γ x z o w y i)
    (ok : Pf Γ (CanHit good 1 x y o) d) :
    Pf Γ (can good i) (d+3000000) := by
  obtain ⟨_,_,target⟩ := pt.entry
  exact canAtAddress A sg (by decide) target ok

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericResult

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericDecode
section



/-! # Using the formula induction at the final numerical stack

The syntax scan and the result need not use the same representative
of one. The former determines the assignment length and the latter
determines the required truth bit.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Row.MP (sat satMap)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {G : HF.Formula 1} {π : Fin 6 → Fin n} {ν H S : Fin n}

/-- The one-row answer for a bound variable at the head of the stack. -/
def HeadAnswer (Γ : List (HF.Formula n)) (good : HF.Formula 1) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ z w y,
      AddSeed.Pf Δ (number z) 0 → AddSeed.Pf Δ (numeralF z 0) 0 →
      AddSeed.Pf Δ (number w) 0 → AddSeed.Pf Δ (number y) 0 →
      AddSeed.Pf Δ (pairF w z y) 0 → Pf Δ (CanHit good 0 z y w) (2^241)

/-- The positive direction of the formula clause for an arbitrary
assignment. Its premises use the same two sets as the scans. -/
def FormulaAnswer (Γ : List (HF.Formula n)) (good : HF.Formula 1) (H S U T D : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ N z x b σ y o,
      AddSeed.Pf Δ (number N) 0 → AddSeed.Pf Δ (number z) 0 →
      AddSeed.Pf Δ (numeralF z 0) 0 → AddSeed.Pf Δ (number x) 0 →
      AddSeed.Pf Δ (number b) 0 → AddSeed.Pf Δ (number y) 0 →
      AddSeed.Pf Δ (number o) 0 → AddSeed.Pf Δ (numeralF o 1) 0 →
      Hit Δ (g S) N z x → Hit Δ (g H) z x b →
      Pf Δ (.mem σ (g U)) 0 → Pf Δ (Assigned good (g T) σ N z y) 0 →
      Pf Δ (sat (g U) (g D) b σ) 0 → Pf Δ (CanHit good 1 x y o) (2^243)

theorem decodeOfFormula (sg : depth good ≤ 1000) (B : Tag.Book Γ G π)
    (paid : Order.closed n adjoinF ∈ Γ)
    (nz : Pf Γ (number z) 0) (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (nx : Pf Γ (number x) 0) (nb : Pf Γ (number b) 0) (nw : Pf Γ (number w) 0)
    (head : Pf Γ (.mem w (π 2)) 0) (stack : Pf Γ (ordered w ν σ) 0)
    (live : Pf Γ (.mem σ (π 2)) 0) (pos : Pf Γ (sat (π 2) (π 3) b σ) 0)
    (start : HeadAnswer Γ good) (step : FormulaAnswer Γ good H S (π 2) (π 4) (π 3)) :
    Decode Γ good H S x z b w := by
  intro m Δ g e seen o y i no one pt
  obtain ⟨N,nN,N1,gram⟩ := seen.grammar
  have Z := Index.liftNum e zero
  have nZ := Row.MP.numMap e nz
  have nW := Row.MP.numMap e nw
  have beginRow := start e (g z) (g w) y nZ.arithmetic Z nW.arithmetic pt.ny pt.stack
  have st := carry e stack
  rw [Order.renameOrdered] at st
  have assignment := assignedHead sg (B.map e) (DecoderArithmetic.Values.closedMap e paid)
    nZ Z N1 nW (carry e head) st (carry e live) beginRow
  let P := Assigned good (g (π 4)) (g σ) N (g z) y
  have h := Force.addContext Δ P
  have q := Force.comp e h
  have t := carry q pos
  rw [satMap] at t
  have finalRow := step q N (g z) (g x) (g b) (g σ) y o
    (AddSeed.extra P nN) (extra P nZ).arithmetic (AddSeed.extra P Z)
    (Row.MP.numMap q nx).arithmetic (Row.MP.numMap q nb).arithmetic (AddSeed.extra P pt.ny)
    (AddSeed.extra P no) (AddSeed.extra P one) (gram.map h) (seen.emitted.map h)
    (carry q live) (get List.mem_cons_self) t
  exact pad (pt.can (B.basis.map e) sg (finalRow.inlineProof assignment)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericDecode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericSingleton
section





/-! # A one-row internal answer is bounded

Adjunction to the empty set gives a singleton. Every member is equal to
the given address, so the successor of that address bounds the entire set.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
open Row.Unary.Lookup (insertMap)
open Row.Rejection.Trail (nextNumber)
variable {W l : Fin n}

/-- A singleton with its actual empty-set witness. -/
def SingleRow (Γ : List (HF.Formula n)) (W i : Fin n) : Prop :=
  ∃ z, Pf Γ (empty z) 0 ∧ Pf Γ (insertAt z i W) 0

theorem SingleRow.map (h : SingleRow Γ W i) (e : Force.extend g Γ Δ) :
    SingleRow Δ (g W) (g i) := by
  obtain ⟨z,zero,ins⟩ := h
  have s := carry e ins
  rw [insertMap] at s
  exact ⟨g z,carry e zero,s⟩

theorem SingleRow.only (h : SingleRow Γ W i) (x : Pf Γ (.mem j W) d) :
    Pf Γ (.eq j i) (d+36) := by
  obtain ⟨z,zero,ins⟩ := h
  have v := ap ((Row.Unary.Lookup.member ins j).left (of_decide_eq_true rfl)) x
  have denied : Pf Γ ((HF.Formula.mem j z).imp .bot) 2 :=
    (zero.allE j).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap v denied) (by omega)

theorem SingleRow.enter (h : SingleRow Γ W i) (A : Base Γ) :
    Pf Γ (.mem i W) 27 := by
  obtain ⟨z,_,ins⟩ := h
  have r : Pf Γ (orF (.mem i z) (.eq i i)) 4 :=
    Fits.right _ (done (Order.AtRank.refl (by decide) A.eq i)) (of_decide_eq_true rfl)
  exact ap ((Row.Unary.Lookup.member ins i).right (of_decide_eq_true rfl)) r

theorem SingleRow.bound (h : SingleRow Γ W i) (s : AddSeed.Pf Γ (successor i l) 0) :
    Pf Γ (contains W l) 291 := by
  let e := Force.comp (Strong.bind Γ (number 0))
    (Force.addContext _ (HF.Formula.mem 0 W.succ))
  have v := (h.map e).only (j:=0) (d:=0) (get List.mem_cons_self)
  have edge : Pf _ (orF (.mem 0 i.succ) (.eq 0 i.succ)) 38 :=
    Fits.right _ (done v) (of_decide_eq_true rfl)
  have lt := (AddAdvance.successorTest
    (AddSeed.pad (DecoderArithmetic.Values.succMap e s) (by decide)) 0).2
  exact (done (ap (lt.enlarge (show AddSeed.K ≤ K by decide) le_rfl) edge)).imp.imp.all
    (of_decide_eq_true rfl)

theorem SingleRow.bounded (h : SingleRow Γ W i) (A : Base Γ)
    (ni : AddSeed.Pf Γ (number i) 0) : Pf Γ (finite W) 1327 := by
  refine nextNumber (d:=327) A ni (of_decide_eq_true rfl) ?_
  intro m Δ f e j nj step
  have z : Fits Δ (finite (f W)) 327 := by
    apply Fits.some j
    rw [Line.rename_and,Line.rename_number,renameContains]
    exact (done (nj.enlarge (show AddSeed.K ≤ K by decide) le_rfl)).and (done ((h.map e).bound step))
  exact z (of_decide_eq_true rfl)

theorem SingleRow.answer (h : SingleRow Γ W i) (A : Base Γ)
    (sg : depth good ≤ 1000) (ni : AddSeed.Pf Γ (number i) 0)
    (ok : Pf Γ (accepts good W) d) :
    Pf Γ (can good i) (max 1327 d+60) := by
  refine Fits.some (d:=max 1327 d+48) W ?_ ((canSize sg i).trans (by decide))
  rw [Line.rename_and,rename,Line.rename_and,renameAccepts]
  refine Fits.pad ((done (h.enter A)).and ((done (h.bounded A ni)).and (done ok))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericSingleton

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericSingleHead
section


/-! # The head answer from its local one-row law

Three applications of the arithmetic pairing graph determine the address
of the term. Only the verification of the row implications depends on
the particular test defining a good table.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Probe.Logic.Special.Counter (join)
open DecoderArithmetic.Values (num closedMap)
variable {W : Fin n}

theorem withNumericAddress (A : Base Γ)
    (nh : AddSeed.Pf Γ (number h) 0) (label : AddSeed.Pf Γ (numeralF h k) 0)
    (np : AddSeed.Pf Γ (number p) 0) (na : AddSeed.Pf Γ (number a) 0)
    (nb : AddSeed.Pf Γ (number b) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ i r w, AddSeed.Pf Δ (number i) 0 →
        Address Δ k i (g p) (g a) (g b) (g h) r w → Pf Δ .bot d) :
    Pf Γ .bot (d+9900) := by
  refine join (d:=d+6600) A (AddSeed.pad na (by decide)) (AddSeed.pad nb (by decide)) ?_
  intro Δ e nw inner
  refine join (d:=d+3300) (A.map e) (AddSeed.pad (num e np) (by decide))
    (AddSeed.pad nw (by decide)) ?_
  intro Θ u nr middle
  have s := Force.comp e u
  refine join (d:=d) (A.map s) (AddSeed.pad (num s nh) (by decide))
    (AddSeed.pad nr (by decide)) ?_
  intro Ξ t ni outer
  have v := Force.comp s t
  have inside := DecoderArithmetic.Values.carry (Force.comp u t) inner
  have mid := DecoderArithmetic.Values.carry t middle
  rw [Line.rename_pair] at inside mid
  exact go v 0 1 2 ni ⟨(Index.liftNum v label).enlarge (by decide) (by decide),
    outer.enlarge (by decide) (by decide),mid.enlarge (by decide) (by decide),
    inside.enlarge (by decide) (by decide)⟩

def HeadLaw (Γ : List (HF.Formula n)) (good : HF.Formula 1) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ z w y i r t W,
      AddSeed.Pf Δ (number z) 0 → AddSeed.Pf Δ (numeralF z 0) 0 →
      AddSeed.Pf Δ (number w) 0 → AddSeed.Pf Δ (number y) 0 →
      AddSeed.Pf Δ (pairF w z y) 0 → AddSeed.Pf Δ (number i) 0 →
      Address Δ 0 i z y w z r t → SingleRow Δ W i → Pf Δ (accepts good W) (2^240)

theorem headAnswerOfSingle (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (sg : depth good ≤ 1000) (law : HeadLaw Γ good) :
    HeadAnswer Γ good := by
  intro m Δ g e z w y nz zero nw ny stack
  let N := (CanHit good 0 z y w).imp .bot
  let i := Force.addContext Δ N
  have stop : Pf (N::Δ) .bot (2^240+12000) := by
    have l := Force.comp e i
    refine pad (withNumericAddress (d:=2^240+1100) (A.map l) (num i nz) (Index.liftNum i zero)
      (num i nz) (num i ny) (num i nw) ?_) (by decide)
    intro k Θ f j idx r t ni addr
    have v := Force.comp l j
    refine pad (Row.Unary.Lookup.openAdjoin (P:=.bot) (d:=2^240+1000)
      (closedMap v paid) (f z) idx (of_decide_eq_true rfl) ?_) (by decide)
    intro k' Ξ q u W ins
    have post := Force.comp j u
    have full := Force.comp i post
    have all := Force.comp e full
    have zz := Index.liftNum full zero
    have ss := DecoderArithmetic.Values.carry full stack
    rw [Line.rename_pair] at ss
    have zero' := zz
    rw [numeralF] at zero'
    have row : SingleRow Ξ W (q idx) :=
      ⟨q (f z),zero'.enlarge (show AddSeed.K ≤ K by decide) le_rfl,ins⟩
    have ok := law all _ _ _ _ _ _ W (num full nz) zz (num full nw)
      (num full ny) ss (num u ni) (addr.map u) row
    have answer := row.answer (A.map all) sg (num u ni) ok
    have hit := hitAtAddress sg (by decide) (addr.map u) answer
    have deny := carry post (get (Γ:=N::Δ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N at deny
    rw [rename,canHitMap] at deny
    exact pad (ap deny hit) (by decide)
  have sm := canHitSize sg (k:=0) (by decide) z y w
  apply stop.impI.classical.enlarge _ (by decide)
  simp only [price,K,N,depth]
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericSingleHead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericFinish
section



/-! # Preparing the final comparison from two sets of row laws

The choice of the two sets needs only the supplied rank and the
numerical registers. The proof of the positive answer is applied to
the transported stack after both sets have been chosen.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open Strong (Pf carry)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open HistoryAgreement (background)
open Row.Rejection.Probe.Logic.Finite (multipleTest productTest)
open private HistoryAgreement.inputsToHistory
  from Hub.CodeRowLogicSpecialDiv
variable {Ω : List (HF.Formula 1)} {Λ : List (HF.Formula 0)} {G good : HF.Formula 1}

/-- Simultaneous existence of the emission and syntax sets. Neither
the initial assignment nor a proof of truth occurs in the premises. -/
def ScanTables (Λ : List (HF.Formula 0)) (G good : HF.Formula 1) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}, Tag.Supplied Γ G s Λ →
    ∀ x b u w, Pf Γ (number (s 1)) 0 → Pf Γ (number (s 5)) 0 →
      Pf Γ (number x) 0 → Pf Γ (number b) 0 → Pf Γ (number u) 0 → Pf Γ (number w) 0 →
    (∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ H S,
        Index.Emission Δ member (fun _ => H) (g (s 1)) (g x) (g b) (g u) (g w) →
        Index.Grammar Δ member (fun _ => S) (g (s 1)) (g x) (g (s 5)) (g w) →
        FormulaAnswer Δ good H S (g (s 2)) (g (s 4)) (g (s 3)) →
        Pf Δ .bot (2^244+2^238)) → Pf Γ .bot (2^244+2^239)

theorem prepareOfTables (sg : depth good ≤ 1000)
    (inc : ∀ p ∈ Λ, closedAtInput p ∈ Ω) (add : adjoinF ∈ Λ)
    (common : RawSeparate.sepF multipleTest ∈ Λ)
    (product : RawSeparate.sepF productTest ∈ Λ)
    (test : RawSeparate.sepF member ∈ Λ)
    (single : ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n},
      Tag.Supplied Γ G s Λ → HeadLaw Γ good)
    (tables : ScanTables Λ G good) : Prepare Ω G good := by
  intro n Γ ρ x z p u a ν i core nX nr b nb zero _ w τ head stack live nw pos use
  have frame : Tag.Supplied Γ G (ρ ∘ Prepared.slots) Λ := by
    refine ⟨core.book,?_⟩
    intro r hr
    apply DecoderArithmetic.Values.closedMap
      (Force.comp (HistoryAgreement.inputsToHistory (background Ω) G) i)
    exact List.mem_append_right _ (inc r hr)
  have paid : Registered Γ member :=
    ⟨frame.laws _ common,frame.laws _ product,frame.laws _ test,by decide⟩
  refine tables frame x b u w nX nr core.nx nb core.nu nw ?_
  intro m Δ g e H S emit grammar formula
  refine use e H S ⟨paid.map e,emit,grammar⟩ ?_
  have f := frame.map e
  have q := core.map e
  have st := carry e stack
  rw [Order.renameOrdered] at st
  have positive := carry e pos
  rw [Row.MP.satMap] at positive
  intro k Θ h child seen
  exact decodeOfFormula sg f.toBook (f.laws _ add) q.nz (Index.liftNum e zero)
    q.nx (Row.MP.numMap e nb) (Row.MP.numMap e nw) (carry e head) st (carry e live)
    positive (headAnswerOfSingle f.basis (f.laws _ add) sg (single f)) formula child seen

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericFinish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomLawSlot
section


/-! # The intervals used by the schema scanner's two atomic arguments -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open Strong (Pf carry)
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {r s t i j : Fin n} {k : Bool}

def Slot (Γ : List (HF.Formula n)) (k : Bool) (r s t i j : Fin n) : Prop :=
  (Pf Γ (.mem i (if k then s else r)) 0 ∧ Pf Γ (.eq j i) 0) ∨
  (Pf Γ ((HF.Formula.mem i t).imp .bot) 0 ∧ Pf Γ (shift k i j) 0)

theorem Slot.map (a : Slot Γ k r s t i j) (u : Force.extend f Γ Δ) :
    Slot Δ k (f r) (f s) (f t) (f i) (f j) := by
  rcases a with ⟨l,h⟩ | ⟨l,h⟩
  · refine Or.inl ⟨?_,carry u h⟩
    cases k <;> exact carry u l
  · have v := carry u h
    rw [shiftMap] at v
    exact Or.inr ⟨carry u l,v⟩

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomLawSlot

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSlotsCore
section





/-! # Reading the offsets in the variable test

A finite chain of successor equations for d supplies a graph for d+k
with the original endpoint. This applies to the small literal offsets
0, 1, and 3 irrespective of the value of d in the model.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Probe.Logic.Special.Counter (Input Output Issue)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n} {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {α β γ : E}

open Probe.Logic.Special.Counter (chooseLabel)
open MatrixEval (E)
open MatrixEval.Coding (pair)
variable {goal : MatrixEval.P} {j : Nat} {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}

open DecoderArithmetic.Values (num succMap)
open MatrixEval.RejectPath
variable {x₁ y₁ x₂ y₂ d₁ d₂ d₃ : Fin n}

namespace Offset
open private DecoderArithmetic.Unpair.plusDepth
  from Hub.CodeAddSeedMul
open private Line.rename_plus from Hub.ClassCost

inductive Steps (Γ : List (HF.Formula n)) (x : Fin n) : Fin n → Nat → Prop where
  | zero : AddSeed.Pf Γ (number x) 512 → Steps Γ x x 0
  | next {y z : Fin n} {j : Nat} : Steps Γ x y j → AddSeed.Pf Γ (successor y z) 0 → Steps Γ x z (j+1)

theorem Steps.map (a : Steps Γ x y j) (i : Force.extend g Γ Θ) :
    Steps Θ (g x) (g y) j := by
  induction a with
  | zero h => exact .zero (num i h)
  | next _ s ih => exact .next ih (succMap i s)

theorem Steps.sum (a : Steps Γ x y j) (A : Base Γ) (hj : j ≤ 3)
    (lab : AddSeed.Pf Γ (numeralF z j) 24) :
    AddSeed.Pf Γ (plus x z y) (2000*j+4098) := by
  induction j generalizing n with
  | zero => cases a with | zero nx => exact DecoderArithmetic.Unpair.sumZero A.facts.data.basis.env (AddSeed.pad nx (by decide)) (by rw [numeralF] at lab;exact lab)
  | succ j ih =>
    let w := y
    obtain ⟨yc,b,sw⟩ : ∃ yc, Steps Γ x yc j ∧ AddSeed.Pf Γ (successor yc y) 0 := by
      cases a with | next b s => exact ⟨_,b,s⟩
    let P := andF (numeralF 0 j) (successor 0 z.succ)
    let Δ := P :: Γ.map (rename Fin.succ)
    let e := DecoderArithmetic.Values.bind Γ P
    have a : AddSeed.Pf Δ P 0 := AddSeed.get List.mem_cons_self
    have c := Probe.literalSizeAll z (j+1)
    rw [numeralF,depth_ex] at c
    have small : price P ≤ AddSeed.K := DecoderArithmetic.Values.fit (by unfold P;omega)
    have prev := ih (b.map e) (A.map e) (by omega) (a.left small)
    let Q := plus x.succ 0 yc.succ
    let b' := Force.addContext Δ Q
    have nxt := DecoderArithmetic.Unpair.advanceSum (x:=x.succ) (i:=0) (z:=yc.succ) (j:=z.succ) (v:=w.succ)
      ((A.map e).map b').facts.data (AddSeed.get List.mem_cons_self)
      (AddSeed.extra _ (a.right small)) (AddSeed.pad (AddSeed.extra _ (succMap e sw)) (by decide))
    have u := nxt.inlineProof prev
    rw [numeralF] at lab
    have v := lab.exE (p:=P) (q:=plus x z w) (e:=2000*j+4098+1320) (by rw [Line.rename_plus]; exact u)
      (DecoderArithmetic.Values.room (by rw [depth_ex];unfold P;omega))
      (by rw [price,DecoderArithmetic.Unpair.plusDepth];decide)
    exact AddSeed.pad v (by omega)

theorem withTree {j a : Nat} (A : Base Γ) (h : Tree Γ st.slots ρ st.reg α x a)
    (e : Steps Γ x y j) (ny : AddSeed.Pf Γ (number y) 512) (hj : j ≤ 3)
    (sm : depth Q ≤ 2^245)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ →
      Tree Θ st.slots (g ∘ ρ) st.reg (MatrixEval.Table.plus α (.lit j)) (g y) (a+1) →
      Pf Θ (rename g Q) d) : Pf Γ Q (d+20000) := by
  refine pad (chooseLabel (d:=2000*j+4098+d) A (by omega : j ≤ 31) sm ?_) (by omega)
  intro o Θ g i z nz lab
  have r := (e.map i).sum (A.map i) hj (AddSeed.pad lab (by decide))
  let P := plus (g x) z (g y)
  let w := Force.addContext Θ P
  let t := Force.comp i w
  have l : Tree (P::Θ) st.slots (g ∘ ρ) st.reg (.lit j) z a :=
    .lit (AddSeed.pad (AddSeed.extra P nz) (by decide)) (by omega)
      (AddSeed.pad (AddSeed.extra P lab) (by decide))
  have v := go t (Tree.add (num t ny) (AddSeed.get List.mem_cons_self) (h.map t) l)
  exact v.inlineProof (r.enlarge (by decide) le_rfl)

end Offset
namespace Offset

open private Probe.Logic.Special.Counter.knownTree Probe.Logic.Special.Counter.amount
  from Hub.CodeRowLogicVacuous
open MatrixEval.Limited (wks)
open SetArithmetic (two)

theorem readEqual (A : Base Γ)
    (left : Tree Γ st.slots ρ st.reg (.var j) x 3)
    (right : Tree Γ st.slots ρ st.reg β y 4)
    (h : Pf Γ (st.view ρ (.eq (.var j) β)) 0)
    (s : depth (st.view ρ (.eq (.var j) β)) ≤ 2^245) :
    Pf Γ (.eq x y) (2^233) := by
  let N := (HF.Formula.eq x y).imp .bot
  let i := Force.addContext Γ N
  cases left with | reg reg _ =>
  obtain ⟨a,ra,xa⟩ := reg
  have bad : Pf (N::Γ) .bot (2^231+2^230) := by
    refine Probe.Calc.readTest (s:=st) (f:=ρ) (A.map i) j a ra xa (extra _ h) s le_rfl ?_
    intro m' Δ g e t z zu gr sz
    let u := Force.comp i e
    let F : Fin (m+1) → Fin m' := Fin.cases t (g ∘ ρ)
    have eq := Probe.Logic.Special.Counter.knownTree right u (A.map u)
      st.slots.bind F (wks st.reg) z
      (fun r => r.push g t) gr sz
    have E := (A.map u).eq
    have res := Order.AtRank.trans (by decide) E (Order.AtRank.symm (by decide) E zu) eq
    have no : Pf Δ ((HF.Formula.eq (g x) (g y)).imp .bot) 0 := carry e (get List.mem_cons_self)
    exact pad (ap no res) (by unfold Probe.Logic.Special.Counter.amount;decide)
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

theorem moveNext (A : Base Γ) (step : Pf Γ (successor x y) 0)
    (eq : Pf Γ (.eq z y) (2^233)) : Pf Γ (successor x z) (2^233+280) := by
  have a : Order.AtRank.Agree Strong.K Γ (two x y) (two x z) (2^233+10) := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · exact ⟨pad (Order.AtRank.refl (by decide) A.eq _) (by decide),pad
        (Order.AtRank.refl (by decide) A.eq _) (by decide)⟩
    exact ⟨pad (Order.AtRank.symm (by decide) A.eq eq) (by decide),pad eq (by decide)⟩
  have t := Order.AtRank.congr A.eq (successor 0 1)
    (of_decide_eq_true rfl) _ _ a (by decide)
  exact pad (ap t step) (by decide)

def near (k : Bool) : E := MatrixEval.Table.plus
  (MatrixEval.Table.plus (.var 16) (.lit (if k then 1 else 0))) (.lit 1)

def farEnd : E := MatrixEval.Table.plus (.var 16) (.lit 3)
end Offset

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSlotsCore

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofConstant
section



/-! # Reading both truth constants. Only bit 1 means true. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad fit carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Probe.Logic.Special.Alignment (Address index indexMap indexSize)
open Probe.Logic.Special
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits Small done)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open MatrixEval.Coding (pair)
open DecoderArithmetic.Values (num)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num Line.rename_pair
  Line.rename_comp from Hub.ClassCost
variable {n m o d e k j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula o)}
    {g : Fin n → Fin o} {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {good : HF.Formula 1} {W L l M v c a b x y z h r w i : Fin n}
    {α β γ : E} {p q : P}

open Prepared.Tag.Scheme (labelAt pairAt litTree)
open SetArithmetic (three)

def truthTag (value : Bool) : Nat := if value then 1 else 0

def sign (value : Bool) (b y : Fin n) : HF.Formula n :=
  if value then .eq b y else .imp (.eq b y) .bot

private def constBody (value : Bool) : HF.Formula 7 :=
  .imp (numeralF 5 0) (.imp (numeralF 4 1) (.imp (numeralF 3 (truthTag value))
    (.imp (pairF 3 5 2) (.imp (entryF 1 6 2 1 0) (sign value 0 4)))))

def constLaw (value : Bool) := universals 1 6 (constBody value)

theorem constSize (value : Bool) : depth (constLaw value) ≤ 205 := by
  have sm := entrySize (k:=1) (by decide) (6 : Fin 7) 2 1 0
  have e : depth (numeralF (5 : Fin 7) 0) ≤ 20 := by decide +kernel
  have h : depth (numeralF (4 : Fin 7) 1) ≤ 20 := by decide +kernel
  have a : depth (numeralF (3 : Fin 7) (truthTag value)) ≤ 20 := by cases value <;> decide +kernel
  have b : depth (sign value (0 : Fin 7) 4) ≤ 5 := by cases value <;> decide +kernel
  rw [constLaw,universalsDepth,constBody,depth,depth,depth,depth,depth,Row.MP.Tag.size]
  omega

theorem useConst {value : Bool} (h : Pf Γ (accepts (constLaw value) W) 2048)
    (zz : AddSeed.Pf Γ (numeralF z 0) 0)
    (one : AddSeed.Pf Γ (numeralF w 1) 0)
    (tag : AddSeed.Pf Γ (numeralF y (truthTag value)) 0)
    (pair : AddSeed.Pf Γ (pairF y z x) 0)
    (src : Pf Γ (entryF 1 W x a b) 0) :
    Pf Γ (sign value b w) 2065 := by
  let ρ : Fin 7 → Fin n := Fin.cases b (Fin.cases a (Fin.cases x (Fin.cases y (three w z W))))
  have t := Deriv.specialiseBlock (n:=1) (m:=6) (ρ:=fun _ => W) (p:=constBody value)
    h ρ (Fin.cases rfl fun i => i.elim0) (by
      have sm := constSize value
      rw [constLaw,universalsDepth] at sm
      unfold price K
      omega)
  simp only [constBody,rename,Line.rename_num,Line.rename_pair,entryMap] at t
  have u := ap (ap (ap (ap (ap t (zz.enlarge (by decide) le_rfl)) (one.enlarge (by decide) le_rfl))
    (tag.enlarge (by decide) le_rfl)) (pair.enlarge (by decide) le_rfl)) src
  cases value <;> exact u

def yesTest (value : Bool) : P :=
  if value then MatrixEval.Table.yes MatrixEval.Table.b else .neg (MatrixEval.Table.yes MatrixEval.Table.b)

def constTest (value : Bool) : P :=
  MatrixEval.Table.under (.imp (MatrixEval.Table.f (pair (.lit (truthTag value)) (.lit 0))
    MatrixEval.Table.a MatrixEval.Table.b) (yesTest value))

theorem signedTest {value : Bool} (A : Base Γ) (reg : Register t f 8 b)
    (nb : AddSeed.Pf Γ (number b) 512) (nw : AddSeed.Pf Γ (number w) 0)
    (one : AddSeed.Pf Γ (numeralF w 1) 0)
    (u : Pf Γ (sign value b w) d) : Fits Γ (t.view f (yesTest value)) (max d (2^233)+8) := by
  have l : Tree Γ t.slots f t.reg (.var 8) b 3 := .reg reg nb
  have r := litTree (st:=t) (ρ:=f) (d:=4) nw one (by decide)
  cases value with
  | true =>
    let E := HF.Formula.eq b w
    let k := Force.addContext Γ E
    have z := Tree.checkEq (t:=t) (A.map k) (l.map k) (r.map k) (AddSeed.get List.mem_cons_self)
      (by decide) (by decide)
    intro size
    change Pf Γ (t.view f (.eq (.var 8) (.lit 1))) _ 
    have h := z size
    refine (u.cut h).enlarge (max_le (max_le le_rfl ?_) le_rfl) (by omega)
    change depth (t.view f (.eq (.var 8) (.lit 1))) ≤ _ at size
    change price (E.imp (t.view f (.eq (.var 8) (.lit 1)))) ≤ _
    simp only [price,K,E,depth]
    omega
  | false =>
    let P := t.view f (.eq (.var 8) (.lit 1))
    change Fits Γ (P.imp .bot) _
    intro size
    have k := Force.addContext Γ P
    have h := Prepared.Tag.Scheme.Offset.readEqual (st:=t) (A.map k)
      (l.map k) (r.map k) (get List.mem_cons_self) (by rw [depth] at size;change depth P ≤ _;omega)
    have no : Pf Γ ((HF.Formula.eq b w).imp .bot) d := u
    exact (ap (extra P no) h).impI.enlarge
      (max_le le_rfl (by unfold price K;omega)) (by omega)

theorem checkConst (value : Bool) (cl : Clause good (constLaw value)) :
    Check good (constTest value) (2^237) := by
  refine Check.pad (under (d:=2^236+200000) ?_) (by decide)
  intro n m Γ C t f W L l M v c B _ _ a b _ _ ra rb _ _ sa sb
  refine Fits.pad (labelAt (j:=0) (d:=2^236+150000) B.base (by decide) ?_) le_rfl
  intro n₁ Δ g e z nz zero
  refine Fits.pad (labelAt (j:=1) (d:=2^236+100000) (B.base.map e) (by decide) ?_) le_rfl
  intro n₂ Θ h u w nw one
  have j := Force.comp e u
  have tagBound : truthTag value ≤ 31 := by cases value <;> decide
  refine Fits.pad (labelAt (j:=truthTag value) (d:=2^236+50000) (B.base.map j) tagBound ?_) le_rfl
  intro n₃ Ξ r o y ny tag
  have tr := Force.comp j o
  have vz := Force.comp u o
  refine Fits.pad (pairAt (d:=2^236+10000) (B.base.map tr)
    (AddSeed.pad ny (by decide)) (AddSeed.pad (num vz nz) (by decide)) ?_) (by decide)
  intro n₄ Ψ l' a' x nx eq
  have ext := Force.comp tr a'
  have z₀ := Force.comp vz a'
  have w₀ := Force.comp o a'
  let g' := l' ∘ r ∘ h ∘ g
  let f' := g' ∘ f
  have va : Tree Ψ t.slots f' t.reg (.var 7) (g' a) 17 :=
    .reg (ra.map g') (sa.map ext).num.arithmetic
  have vb : Tree Ψ t.slots f' t.reg (.var 8) (g' b) 17 :=
    .reg (rb.map g') (sb.map ext).num.arithmetic
  have tx := (litTree (st:=t) (ρ:=r ∘ h ∘ g ∘ f) (d:=16) ny tag tagBound).map a'
  have tz := (litTree (st:=t) (ρ:=g ∘ f) (d:=16) nz zero (by decide)).map z₀
  have code := Tree.node (AddSeed.pad nx (by decide)) (AddSeed.pad eq (by decide)) tx tz
  refine Fits.pad ((B.map ext).require (d:=2^234) (by decide : 1 ≤ 1)
    code va vb ⟨trivial,trivial⟩ (by decide : 7 ≠ 11) (by decide : 8 ≠ 11) ?_) (by decide)
  intro Ω i prem
  have h₀ := DecoderArithmetic.Values.carry (Force.comp z₀ i) zero
  have h₁ := DecoderArithmetic.Values.carry (Force.comp w₀ i) one
  have tag' := DecoderArithmetic.Values.carry (Force.comp a' i) tag
  rw [Line.rename_num] at h₀ h₁ tag'
  have ans := useConst (cl ((B.map ext).map i).ready.valid) h₀ h₁ tag' (show AddSeed.Pf Ω (pairF (l' y) (l' (r (h z))) x) 0 from by
    have u := DecoderArithmetic.Values.carry i eq
    rw [Line.rename_pair] at u
    exact u) prem
  exact (signedTest (t:=t) ((B.map ext).base.map i) (rb.map g')
    (sb.map (Force.comp ext i)).num.arithmetic (num (Force.comp w₀ i) nw) h₁ ans).pad (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofConstant

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofChecks
section



/-! # The obligations for the finite answer table

The single semantic law used for a row has one free variable W.
The arithmetic carrier, the length, and the registers are supplied
only when running the corresponding bounded test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0
open VonNeumannArithmetic (andF)
open GraphKit (depth depth_and)
open MatrixEval (E P bvar equal ltCode op exCode allCode)
open MatrixEval.Coding (pair)
open MatrixEval.Table (x y a b u v z t f one plus times out yes tm atom connective binder
  someChild allChildren testTerms testFormulas)
variable {good : HF.Formula 1} {G : HF.Formula 1} {Ω : List (HF.Formula 1)}

def tailTest : P :=
  MatrixEval.Table.two (.imp (t (bvar (plus x one)) (pair y a) b) (t (bvar x) a b))

def nextTest : P :=
  MatrixEval.Table.unary (.imp (t (MatrixEval.succ x) a b) (out (.both (t x a u) (.eq b (plus u one)))))

def notTest : P :=
  MatrixEval.Table.unary (.imp (f (pair (.lit 4) x) a b)
    (out (.both (f x a u) (.iff (yes b) (.neg (yes u))))))

structure TermChecks (good : HF.Formula 1) : Prop where
  tail : Check good tailTest (2^242)
  next : Check good nextTest (2^242)
  add : Check good (tm 2 (plus u v)) (2^242)
  mul : Check good (tm 3 (times u v)) (2^242)

def basic := andF (andF headLaw zeroLaw) (andF (constLaw true) (constLaw false))

def specification (rest : HF.Formula 1) := andF basic rest

theorem basicSize : depth basic ≤ 220 := by
  have s := headSize
  have t := zeroSize
  have p := constSize true
  have q := constSize false
  rw [basic,depth_and,depth_and,depth_and]
  omega

variable {rest : HF.Formula 1}

theorem specSize (small : depth rest ≤ 996) : depth (specification rest) ≤ 1000 := by
  have h := basicSize
  rw [specification,depth_and]
  omega

open Strong (Pf K pad fit)
open SetArithmetic (rename)
open GraphKit (depth_rename depth_and)
open CodeInduction
open private Line.rename_and from Hub.ClassCost

theorem basicRules (small : depth rest ≤ 996) :
    Clause (specification rest) headLaw ∧ Clause (specification rest) zeroLaw ∧
      ∀ value, Clause (specification rest) (constLaw value) := by
  have get {n} {Γ : List (HF.Formula n)} {W : Fin n}
      (u : Pf Γ (accepts (specification rest) W) 0) :
      Pf Γ (accepts headLaw W) 2048 ∧ Pf Γ (accepts zeroLaw W) 2048 ∧
      Pf Γ (accepts (constLaw true) W) 2048 ∧ Pf Γ (accepts (constLaw false) W) 2048 := by
    have h := specSize small
    have k := h
    rw [specification,depth_and,basic,depth_and,depth_and,depth_and] at k
    rw [accepts,specification,Line.rename_and] at u
    have a := u.left (fit (by rw [depth_and,depth_rename,depth_rename];rw [specification,depth_and] at h;omega))
    rw [basic,Line.rename_and] at a
    have cost : price (andF (accepts (andF headLaw zeroLaw) W)
        (accepts (andF (constLaw true) (constLaw false)) W)) ≤ K :=
      fit (by simp only [accepts,depth_and,depth_rename];omega)
    have l : Pf Γ (rename (fun _ => W) (andF headLaw zeroLaw)) 48 := a.left cost
    have r : Pf Γ (rename (fun _ => W) (andF (constLaw true) (constLaw false))) 48 := a.right cost
    rw [Line.rename_and] at l r
    exact ⟨pad (l.left (fit (by simp only [depth_and,depth_rename];omega))) (by decide),
      pad (l.right (fit (by simp only [depth_and,depth_rename];omega))) (by decide),
      pad (r.left (fit (by simp only [depth_and,depth_rename];omega))) (by decide),
      pad (r.right (fit (by simp only [depth_and,depth_rename];omega))) (by decide)⟩
  refine ⟨fun u => (get u).1,fun u => (get u).2.1,?_⟩
  intro value n Γ W u
  cases value
  · exact (get u).2.2.2
  · exact (get u).2.2.1

structure FormulaChecks (good : HF.Formula 1) : Prop where
  eq : Check good (atom (equal x y) a (.eq u v)) (2^242)
  lt : Check good (atom (ltCode x y) (pair z a) (.lt u v)) (2^242)
  neg : Check good notTest (2^242)
  conj : Check good (connective 5 (.both (yes u) (yes v))) (2^242)
  disj : Check good (connective 6 (.either (yes u) (yes v))) (2^242)
  imply : Check good (connective 7 (.imp (yes u) (yes v))) (2^242)
  iff : Check good (connective 8 (.iff (yes u) (yes v))) (2^242)
  some : Check good (binder (exCode x y) (someChild one) (allChildren z)) (2^242)
  all : Check good (binder (allCode x y) (allChildren one) (someChild z)) (2^242)

theorem TermChecks.checked (c : TermChecks (specification rest)) (small : depth rest ≤ 996) :
    Check (specification rest) testTerms (2^243) := by
  obtain ⟨head,zero,_⟩ := basicRules small
  exact Check.pad (Check.both (checkHead head) (Check.both c.tail (Check.both (checkZero zero)
    (Check.both c.next (Check.both c.add c.mul))))) (by decide)

theorem FormulaChecks.checked (c : FormulaChecks (specification rest)) (small : depth rest ≤ 996) :
    Check (specification rest) testFormulas (2^243) := by
  obtain ⟨_,_,constant⟩ := basicRules small
  exact Check.pad (Check.both (checkConst true (constant true))
    (Check.both (checkConst false (constant false))
    (Check.both c.eq (Check.both c.lt (Check.both c.neg
    (Check.both c.conj (Check.both c.disj (Check.both c.imply
    (Check.both c.iff (Check.both c.some c.all)))))))))) (by decide)

theorem verification (small : depth rest ≤ 996) (prepare : Prepare Ω G (specification rest))
    (terms : TermChecks (specification rest)) (formulas : FormulaChecks (specification rest)) :
    Verification Ω G :=
  ⟨specification rest,specSize small,prepare,tests (terms.checked small) (formulas.checked small)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofChecks

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofWrite
section


/-! # Writing a child of an evaluated expression -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad fit carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Probe.Logic.Special.Alignment (Address index indexMap indexSize)
open Probe.Logic.Special
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits Small done)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open MatrixEval.Coding (pair)
open DecoderArithmetic.Values (num)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num Line.rename_pair
  Line.rename_comp from Hub.ClassCost
variable {n m o d e k j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula o)}
    {g : Fin n → Fin o} {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {good : HF.Formula 1} {W L l M v c a b x y z h r w i : Fin n}
    {α β γ : E} {p q : P}

open Row.Unary.Alignment (takeBoth)
open Probe.Logic.Special.Alignment (withAddress)
open Row.MP.Witness.Reach.Grow (outputGuard)

theorem withEntry {Q : HF.Formula n} (hk : k ≤ 1) (p : Pf Γ (entryF k W x a b) e)
    (sz : depth Q ≤ 2000)
    (go : ∀ {o : Nat} {Δ : List (HF.Formula o)} {g : Fin n → Fin o},
      Force.extend g Γ Δ → ∀ i h r w,
      AddSeed.Pf Δ (number i) 0 → Pf Δ (.mem i (g W)) 0 →
      Address Δ k i (g x) (g a) (g b) h r w → Pf Δ (rename g Q) d) :
    Pf Γ Q (e+d+3000) := by
  refine pad (takeBoth (Q:=Q) (d:=24+(2048+d)+200) p ((entrySize hk ..).trans (by decide)) sz ?_)
    (by omega)
  intro Θ j hit ix
  refine withAddress (d:=24+(2048+d)) ix hk (by rw [depth_rename];exact sz) ?_
  intro m Δ g i h r w addr
  rw [Line.rename_comp]
  let H := number (g 0)
  let P := pairF h r (g 0)
  let u := Force.addContext Δ P
  let q := Force.addContext (P::Δ) H
  have n := outputGuard (x:=h) (y:=r) (z:=g 0) (Γ:=P::Δ) (AddSeed.get List.mem_cons_self)
  have a := go (Force.comp (Force.comp j i) (Force.comp u q))
    (g 0) h r w (AddSeed.get List.mem_cons_self)
    (extra H (extra P (carry i hit))) (addr.map (Force.comp u q))
  exact (a.inlineProof (n.enlarge (by decide) le_rfl)).inlineProof addr.outer

theorem Frame.write (B : Frame Γ good W L l M v c t f) (hk : k ≤ 1)
    (tx : Tree Γ t.slots f t.reg α x 16)
    (ta : Tree Γ t.slots f t.reg β a 16)
    (tb : Tree Γ t.slots f t.reg γ b 16)
    (fx : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (src : Pf Γ (entryF k W x a b) d) :
    Fits Γ (t.view f (MatrixEval.Table.row k α β γ)) (d+2^232) := by
  intro size
  let P := t.view f (MatrixEval.Table.row k α β γ)
  let N := P.imp .bot
  let e := Force.addContext Γ N
  have no : Pf (N::Γ) N 0 := get List.mem_cons_self
  have bad : Pf (N::Γ) .bot (d+2^231+9000) := by
    refine pad (withEntry (Q:=.bot) (d:=2^231+2+5300) hk
      (extra N src) (of_decide_eq_true rfl) ?_) (by omega)
    intro o Δ g j i h r w ni hit addr
    let i₀ := Force.comp e j
    refine Counter.factorAt (d:=2^231+2) (B.base.map i₀) (num i₀ (AddSeed.pad B.nm (by decide))) ni ?_
    intro u Θ g' j' s y z md
    let h' := Force.comp i₀ j'
    let H := B.map h'
    have q := H.ready.writeMember H.base H.lim H.laws H.rl H.rc H.rm H.nm H.nc H.nL H.lc H.step
      (tx.map h') (ta.map h') (tb.map h') fx fa fb (by omega : k ≤ 31)
      (addr.map j') md (carry j' hit)
    have r := carry (Force.comp j j') no
    unfold N P at r
    rw [rename,Stage.view,Line.rename_comp,rename] at r
    exact pad (ap r (q (by rw [Stage.view,depth_rename] at size ⊢;exact size))) (by omega)
  apply bad.impI.classical.enlarge _ (by omega)
  change depth P ≤ _ at size
  simp only [N,price,K,depth]
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofWrite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofWidth
section


/-! # Children of bounded answer tables fit the search window

The actual row address dominates the output, with three possibly
nonstrict projections. Hence a witness supplied by a child always fits
in a bounded existential, even when the row address is zero.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad fit carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Probe.Logic.Special.Alignment (Address index indexMap indexSize)
open Probe.Logic.Special
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits Small done)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open MatrixEval.Coding (pair)
open DecoderArithmetic.Values (num)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num Line.rename_pair
  Line.rename_comp from Hub.ClassCost
variable {n m o d e k j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula o)}
    {g : Fin n → Fin o} {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {good : HF.Formula 1} {W L l M v c a b x y z h r w i : Fin n}
    {α β γ : E} {p q : P}

open Probe (ltAt ltAtMap ltSize)

theorem smallRight (A : Base Γ) (nL : AddSeed.Pf Γ (number L) 0)
    (sz : Small Γ L z d) (nx : Pf Γ (number x) e) (p : Pf Γ (pairF x y z) 24) :
    Small Γ L y (e+(max d 24 + 2^225)) := by
  let N := number x
  let i := Force.addContext Γ N
  have v := Trail.pairSmall (x:=x) (y:=y) (z:=z) (A.map i) (AddSeed.extra N nL)
    (sz.map i) (get List.mem_cons_self) (extra N p)
  exact ⟨v.2.num.inlineProof nx,v.2.lt.inlineProof nx⟩

theorem Frame.smallIndex (B : Frame Γ good W L l M v c t f)
    (ni : AddSeed.Pf Γ (number i) 0) (hit : Pf Γ (.mem i W) 0) :
    Small Γ L i (2^221) := by
  let P := HF.Formula.mem i l
  let Q := HF.Formula.mem i L
  have f' := (B.base.map (Force.addContext Γ P)).facts
  have step := DecoderArithmetic.Difference.trans (x:=i) f'.data f'.difference
    (AddSeed.extra P (AddSeed.pad B.ready.nl (by decide))) (AddSeed.extra P (AddSeed.pad B.nL (by decide)))
    (AddSeed.get List.mem_cons_self) (AddSeed.pad (AddSeed.extra P B.ll) (by decide))
  have low := B.ready.low (AddSeed.pad ni (by decide)) hit
  have emit := Probe.ltFrom (B.base.facts.map (Force.addContext Γ Q))
    (AddSeed.pad (AddSeed.extra Q ni) (by decide)) (AddSeed.pad (AddSeed.extra Q B.nL) (by decide))
    (AddSeed.get List.mem_cons_self)
  have u := (step.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof low
  have t := (emit.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof u
  exact ⟨ni.enlarge (by decide) (by decide),pad t (by decide)⟩

private theorem smallLabel (A : Base Γ) (hk : k ≤ 1)
    (hh : Pf Γ (numeralF h k) 24) : Pf Γ (number h) 1000 := by
  let P := numeralF h k
  have i := Force.addContext Γ P
  have r := Probe.literalNumber (x:=h) (A.map i).facts (show k ≤ 31 by omega)
    (AddSeed.get List.mem_cons_self)
  exact pad ((r.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof hh) (by omega)

theorem Frame.smallOutput (B : Frame Γ good W L l M v c t f) (hk : k ≤ 1)
    (nx : Pf Γ (number x) 512) (na : Pf Γ (number a) 512)
    (src : Pf Γ (entryF k W x a b) d) :
    Small Γ L b (d+2^227) := by
  have s := ltSize b L
  have cost : depth (andF (number b) (ltAt b L)) ≤ 2000 := by
    rw [depth_and,AddAdvance.numDepth]
    omega
  have K' := fit (cost.trans (by decide))
  have r : Pf Γ (andF (number b) (ltAt b L)) (d+2^227-100) := by
    refine pad (withEntry (d:=2^227-10000) hk src cost ?_) (by omega)
    intro o Δ g e i h r w ni hit addr
    let B' := B.map e
    have si := B'.smallIndex ni hit
    have sr := smallRight B'.base B'.nL si (smallLabel B'.base hk addr.label) addr.outer
    have sw := smallRight B'.base B'.nL sr (Row.MP.numMap e nx) addr.middle
    have sb := smallRight B'.base B'.nL sw (Row.MP.numMap e na) addr.inner
    rw [Line.rename_and,Line.rename_number,ltAtMap]
    exact pad (sb.num.andI sb.lt (fit (by rw [depth_and,AddAdvance.numDepth];have t := ltSize (g b) (g L);omega))) (by decide)
  exact ⟨pad (r.left K') (by omega),pad (r.right K') (by omega)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofWidth
