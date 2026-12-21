import Q5Bounds.Q5.Lower.Frontend.CodeGroundBinders
import Hub.CodeSetOrderPairs
import Hub.CodeSetEqRegular
import Hub.CodeGroundReflection
import Hub.CodeNumeralMove
import Hub.CodeNumeralMoveQuot

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGroundUniversal
section


/-! # Conversion of a universal with a guarding antecedent -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Root (extendAt)
open MatrixEval (Arg)
open Link.Accept (push)
open SetArithmetic (Slots)
open Line (read)
open GraphKit (depth depth_ex depth_and)
open VonNeumannArithmetic (ex andF)
open private Positive.renameRep from Hub.CodePositive
open private Positive.tokenRank from Hub.CodePositiveNames
open private Line.Gen.wk from Hub.CodeForcedFinish
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private Line.CheckChild.consume from Hub.CodeCheckChild
open Proof
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {s : Slots B [] n} {w : Fin n → Raw F} {σ : Sub B F}
variable {p q : FormB (N::B)}

open private atFresh bodyRank newName domainAt from Q5Bounds.Q5.Lower.Frontend.CodeGroundBinders

private theorem allStep (s : Slots B [] n) (p q : FormB (N::B)) :
    size s.bind p + 3 ≤ size s (.forallE N (p.imp q)) ∧
    size s.bind q + 3 ≤ size s (.forallE N (p.imp q)) ∧
    cost p + 2 ≤ cost (.forallE N (p.imp q)) ∧ cost q + 2 ≤ cost (.forallE N (p.imp q)) := by
  unfold size cost
  simp only [SetArithmetic.formula,depth,NumericalEndpoint.translate,formulaRank]
  omega

private theorem allShape (σ : Sub B F) (p q : FormB (N::B)) :
    ((numeric (extended σ) p).imp (numeric (extended σ) q)).forallFreeTop (σ:=language) Kind.num =
      numeric σ (.forallE N (p.imp q)) := by
  change (numeric (extended σ) (p.imp q)).forallFreeTop (σ:=language) Kind.num = _
  rw [← atFresh,Formula.forallFreeTop_openBoundTop]
  rfl

private theorem readEvery (m : Match Γ s w σ d) (h : Small s (.forallE N (p.imp q)))
    (g : Protects p) (a : Agreement p) (b : Agreement q) :
    Deduction Γ ((raw s w (.forallE N (p.imp q))).imp (numeric σ (.forallE N (p.imp q))))
      budget (d + charge s (.forallE N (p.imp q))) := by
  let r := raw s w (.forallE N (p.imp q))
  let v := numeric (extended σ) p
  let z := numeric (extended σ) q
  have l : formulaRank r + 32 ≤ budget := h.left w
  obtain ⟨hs,ht,hc,hd⟩ := allStep s p q
  unfold Small at h
  have pr : formulaRank v = cost p := CodeReadout.rank_plug _ _
  have qr : formulaRank z = cost q := CodeReadout.rank_plug _ _
  have y := ((m.weaken r).lift .num).weaken v
  let U := guard (name (F:=.num :: F) .here)
  have yr : formulaRank U = 11 := rfl
  have ig := g y.guards s.bind (number .here)
    (by change formulaRank v + 16 ≤ budget; omega) (Line.CheckChild.assume .here)
  have u := y.weaken U
  have j := newName u .here (Line.CheckChild.assume .here)
  have dom := u.context.domain .here (Line.CheckChild.assume .here)
  have f := (a j (by unfold Small; omega)).write.mp (Line.CheckChild.assume (k:=budget)
    (d:=0) (.there .here))
  let w' := fun i => (w i).weakenFree Kind.num
  rw [← domainAt w' (name .here)] at dom
  let Δ := U :: v :: liftHyps .num (r :: Γ)
  have rr : Deduction Δ (r.weakenFree Kind.num) budget 0 :=
    Line.CheckChild.assume (.there (.there .here))
  unfold r raw at rr
  rw [Line.read_ambient,Link.Accept.Natural.shift,← Line.read_ambient,SetArithmetic.formula] at rr
  have all := Line.CheckChild.applyAll (x:=name .here)
    (by change 34 + 4 * size s (.forallE N (p.imp q)) ≤ budget; omega)
    rr (Line.CheckChild.assume (d:=0) .here)
  have step := (b j (by unfold Small; omega)).read.mp ((all.mp dom).mp f)
  change Deduction Δ z _ _ at step
  change Deduction _ U _ _ at ig
  rw [← allShape]
  change Deduction Γ (r.imp ((v.imp z).forallFreeTop Kind.num)) _ _
  apply (ig.cut step).intro.allI.intro.enlarge
  · simp only [formulaRank,formulaRank_all,← Nat.add_max_add_right,Nat.max_le]; omega
  · unfold charge; omega

private theorem writeEvery (m : Match Γ s w σ d) (h : Small s (.forallE N (p.imp q)))
    (a : Agreement p) (b : Agreement q) :
    Deduction Γ ((numeric σ (.forallE N (p.imp q))).imp (raw s w (.forallE N (p.imp q))))
      budget (d + charge s (.forallE N (p.imp q))) := by
  let t := numeric σ (.forallE N (p.imp q))
  have l : formulaRank t + 32 ≤ budget := h.right σ
  obtain ⟨hs,ht,hc,hd⟩ := allStep s p q
  unfold Small at h
  have first := m.weaken t
  have j := first.represented p
  have u := (a j (by unfold Small; omega)).read.mp (first.rawAt p)
  let Δ := inner (t::Γ) s w p
  let τ : Sub B (.num::.raw::F) := raised .num (raised .raw σ)
  have v : Deduction Δ ((t.weakenFree Kind.raw).weakenFree Kind.num) budget 0 :=
    Line.CheckChild.assume (.there (.there (.there (.there .here))))
  unfold t at v
  rw [numericLift,numericLift] at v
  change Deduction Δ (.forallE .num (body τ (p.imp q))) budget 0 at v
  have g := v.allEBound (number .here)
  rw [show (body τ (p.imp q)).instantiateTop (number .here) =
      numeric (extended (raised .raw σ)) (p.imp q) from Root.plug_open _ _ _] at g
  have step := (b j (by unfold Small; omega)).write.mp (g.mp u)
  let Q := raw s.bind (Link.Accept.push w) q
  have oq : formulaRank Q + 32 ≤ budget := Small.left (s:=s.bind) (p:=q)
    (by unfold Small; omega) _
  have super : formulaRank (body τ (p.imp q)) + 4 ≤ budget := by
    rw [bodyRank]
    simp only [cost,NumericalEndpoint.translate,formulaRank] at hc hd h ⊢
    omega
  have e := takeRepresentative first p (a:=Q) (by omega)
    (e:=d+max (charge s.bind p) (charge s.bind q)+16)
    (by
      unfold Q raw
      rw [Line.read_ambient,Link.Accept.Natural.shift,← Line.read_ambient]
      exact step.enlarge (by omega) (by omega))
  let P := raw s.bind (Link.Accept.push w) p
  let D := Line.read (VonNeumannArithmetic.number 0) (Link.Accept.push w)
  have rp : formulaRank P + 32 ≤ budget := Small.left (s:=s.bind) (p:=p)
    (by unfold Small; omega) _
  have rd : formulaRank D ≤ 16384 := by
    have eq : VonNeumannArithmetic.number (0 : Fin (n+1)) =
        SetArithmetic.rename (fun _ => 0) (VonNeumannArithmetic.number (0 : Fin 1)) := rfl
    unfold D
    rw [eq,Line.read_rename]
    exact (Line.read_rank _ _).trans (by decide +kernel)
  change Deduction (P :: D :: guard top :: liftHyps .raw (t::Γ)) Q _ _ at e
  rw [raw,SetArithmetic.formula,Line.Ground.readAll]
  change Deduction Γ (t.imp (((guard top).imp (D.imp (P.imp Q))).forallFreeTop Kind.raw)) _ _
  apply e.intro.intro.intro.allI.intro.enlarge
  · have k : 20000 ≤ budget := by decide
    simp only [formulaRank,formulaRank_all,rank_guard,← Nat.add_max_add_right,Nat.max_le]; omega
  · unfold charge; omega

theorem everyNumber (g : Protects p) (a : Agreement p) (b : Agreement q) :
    Agreement (.forallE N (p.imp q)) := by
  intro F Γ d n s w σ m h
  exact ⟨h.left w,h.right σ,readEvery m h g a b,writeEvery m h a b⟩

theorem ofTerms (t : ∀ {B : SortContext sig} (x : Arg B), TermAgreement x) : Core where
  equality x y := equality (t x) (t y)
  someNumber := someNumber
  everyNumber := everyNumber

end Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGroundUniversal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTermAtoms
section


/-! # Arithmetic term conversion at every output coordinate -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Root (Num zero succ plus times)
open MatrixEval (Arg)
open SetArithmetic (Slots two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open VonNeumannArithmetic (ex andF)
open Translation
open Line.Ground (old)
open Link.Accept.Rep (erank qrank)
open Q5Bounds.Frontend.Proof hiding budget
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Hub.CodeForcedFinish
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {s : Slots B [] n} {w : Fin n → Raw F} {σ : Sub B F}
variable {a b : Arg B} {x y u v : Raw F}

abbrev graphAt (s : Slots B [] n) (z : Fin n) (t : Arg B) := SetArithmetic.graph S s z t

def At (t : Arg B) : Prop :=
  ∀ {F : Ctx} {Γ : Assumptions F} {d n : Nat} {s : Slots B [] n}
    {w : Fin n → Raw F} {σ : Sub B F}, Match Γ s w σ d → ∀ z : Fin n,
    1024 + 4 * depth (graphAt s z t) ≤ budget →
    Deduction Γ (guard (w z)) budget d →
    Compare Γ (Line.read (graphAt s z t) w) (nameEquality (w z) (nu (value σ t)))
      budget (d + 16 * depth (graphAt s z t) + 8192)

theorem ignore (m : Match Γ s w σ d) (x : Raw F) :
    Match Γ s.up (Fin.cases x w) σ d :=
  ⟨m.context,m.hereditary,m.numerical,m.equal⟩

theorem At.term (t : At a) : TermAgreement a := by
  intro F Γ d n s w σ u m small g
  exact t (ignore m u) 0 small g

abbrev G (Γ : Assumptions F) (x : Raw F) (d : Nat) := Deduction Γ (guard x) budget d
abbrev E (Γ : Assumptions F) (x y : Raw F) (d : Nat) := Deduction Γ (nameEquality x y) budget d

theorem eqPrice (u v : Raw F) : formulaRank (nameEquality u v) + 32 ≤ budget :=
  (Nat.add_le_add_right (erank u v) _).trans (by decide)

theorem memPrice (u v : Raw F) : formulaRank (quotientMember u v) + 32 ≤ budget :=
  (Nat.add_le_add_right (qrank u v) _).trans (by decide)

theorem smallRead (φ : HF.Formula n) (w : Fin n → Raw F) (h : 1024 + 4 * depth φ ≤ budget) :
    formulaRank (Line.read φ w) + 32 ≤ budget := by
  have r := Line.read_rank φ w
  omega

theorem var (i : Variable B N) : At (.bvar i) := by
  intro F Γ d n s w σ m z _ g
  unfold graphAt
  rw [SetArithmetic.graph,Line.read_ambient,valueVar]
  change Compare Γ (nameEquality (w z) (w (s.bound i))) (nameEquality (w z) (nu (atVar σ i)))
    budget _
  have h := m.context.equality
  have e := m.equal i
  have l := h.chain g (m.hereditary i) (m.numerical i)
  have r := h.chain g (m.numerical i) (m.hereditary i)
  have q := (h.reverse (m.hereditary i) (m.numerical i)).mp e
  have flip {p q t : Form F} {h : Nat}
      (a : Deduction Γ (p.imp (q.imp t)) budget (d+6)) (b : Deduction Γ q budget h)
      (rp : formulaRank p + 32 ≤ budget) (rt : formulaRank t + 32 ≤ budget) (small : h ≤ d+5) :
      Deduction Γ (p.imp t) budget (d+10) := by
    apply (((a.weaken p).mp (.hyp .here)).mp (b.weaken p)).intro.enlarge
    · simp only [formulaRank]; omega
    · omega
  refine ⟨eqPrice _ _,eqPrice _ _,?_,?_⟩
  · exact (flip l e (eqPrice _ _) (eqPrice _ _) (by omega)).enlarge le_rfl (by omega)
  · exact (flip r (q.enlarge (max_le le_rfl le_rfl) le_rfl) (eqPrice _ _) (eqPrice _ _) (by omega)).enlarge
      le_rfl (by omega)

theorem shiftRead (k : Kind) (p : HF.Formula n) (w : Fin n → Raw F) :
    (Line.read p w).weakenFree k = Line.read p (fun i => (w i).weakenFree k) := by
  rw [Line.read_ambient,Link.Accept.Natural.shift,← Line.read_ambient]

theorem shiftEq (k : Kind) (u v : Raw F) :
    (nameEquality u v).weakenFree k = nameEquality (u.weakenFree k) (v.weakenFree k) := by
  rw [Line.Gen.wk,subst_nameEquality]
  exact congrArg₂ nameEquality (Line.Gen.wkTerm k u) (Line.Gen.wkTerm k v)

theorem shiftValue (k : Kind) (σ : Sub B F) (t : Arg B) :
    value (Translation.raised k σ) t = (value σ t).weakenFree k := by
  have h := numericLift k σ (.equal t t)
  change Formula.equal ((value σ t).weakenFree k) ((value σ t).weakenFree k) =
    Formula.equal (value (Translation.raised k σ) t) (value (Translation.raised k σ) t) at h
  have inj (x y : Num (k::F)) (e : Formula.equal x x = Formula.equal y y) : x = y := by
    cases e; rfl
  exact (inj _ _ h).symm

theorem guardedZero (h : Extension Γ d) : G Γ (nu zero) d := by
  obtain ⟨law⟩ := h.law
  have l := h.length
  exact (zeroGuard law).enlarge (by decide) (by omega)

abbrev empty (x : Raw F) := Line.read S.zero (fun _ => x)
abbrev successor (x y : Raw F) := Line.read S.succ (two x y)

theorem emptyZero (h : Extension Γ d) : Deduction Γ (empty (nu zero)) budget d := by
  induction h with
  | initial =>
    exact (Link.Accept.emptyNumeral Link.Accept.law (by decide +kernel)).enlarge (by decide) (by decide)
  | lift _ k ih =>
    have t := ih.lift k
    unfold empty at t
    rw [shiftRead] at t
    exact t
  | weaken _ p ih => exact ih.weaken p
  | raise _ u ih => exact ih.enlarge le_rfl u

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTermAtoms

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTermTransport
section


/-! # Slotwise transport for finite set formulas on hereditary names -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Root (Num zero succ plus times)
open MatrixEval (Arg)
open SetArithmetic (Slots two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open VonNeumannArithmetic (ex andF)
open Translation
open Line.Ground (old)
open Link.Accept.Rep (erank qrank)
open Q5Bounds.Frontend.Proof hiding budget
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Hub.CodeForcedFinish
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {s : Slots B [] n} {w : Fin n → Raw F} {σ : Sub B F}
variable {a b : Arg B} {x y u v : Raw F}

structure Move (Γ : Assumptions F) (u v : Raw F) (d : Nat) : Prop where
  left : G Γ u d
  right : G Γ v d
  eq : E Γ u v d

theorem same (h : Extension Γ d) (g : G Γ u d) : Move Γ u u (d+2) :=
  ⟨g.enlarge le_rfl (by omega),g.enlarge le_rfl (by omega),h.equality.identity g⟩

theorem Move.raise (a : Move Γ u v d) (r : d ≤ e) : Move Γ u v e :=
  ⟨a.left.enlarge le_rfl r,a.right.enlarge le_rfl r,a.eq.enlarge le_rfl r⟩

theorem Move.flip (a : Move Γ u v d) (h : Extension Γ d) : Move Γ v u (d+5) :=
  ⟨a.right.enlarge le_rfl (by omega),a.left.enlarge le_rfl (by omega),
    ((h.equality.reverse a.left a.right).mp a.eq).enlarge (max_le le_rfl le_rfl) (by omega)⟩

theorem Move.weaken (a : Move Γ u v d) (p : Form F) : Move (p::Γ) u v (d+1) :=
  ⟨a.left.weaken p,a.right.weaken p,a.eq.weaken p⟩

theorem Move.lift (a : Move Γ u v d) (k : Kind) :
    Move (liftHyps k Γ) (u.weakenFree k) (v.weakenFree k) (d+1) := by
  have l := a.left.lift k
  have r := a.right.lift k
  have e := a.eq.lift k
  rw [Line.Gen.wkGuard] at l r
  rw [shiftEq] at e
  exact ⟨l,r,e⟩

theorem equalMove (h : Extension Γ d) (a : Move Γ u v d) (b : Move Γ x y d) :
    Deduction Γ ((nameEquality u x).imp (nameEquality v y)) budget (d+16) := by
  have z := (a.flip h).eq
  have l := h.equality.chain a.right a.left b.left
  have r := h.equality.chain a.right b.left b.right
  have k := ((l.mp z).weaken (nameEquality u x)).mp (.hyp .here)
  apply (((r.weaken _).mp k).mp (b.eq.weaken _)).intro.enlarge
  · have p := eqPrice u x
    have q := eqPrice v y
    simp only [formulaRank]; omega
  · omega

theorem memberMove (h : Extension Γ d) (a : Move Γ u v d) (b : Move Γ x y d) :
    Deduction Γ ((quotientMember u x).imp (quotientMember v y)) budget (d+10) := by
  have t := h.equality.changeMember a.left a.right b.left b.right
  exact ((t.mp a.eq).mp b.eq).enlarge (by simp) (by omega)

def under (Γ : Assumptions F) := guard top :: liftHyps .raw Γ

theorem underExt (h : Extension Γ d) : Extension (under Γ) (d+2) :=
  (h.lift .raw).weaken _

private theorem below {a b : Form (.raw::F)}
    (ra : formulaRank a + 32 ≤ budget) (rb : formulaRank b + 32 ≤ budget)
    (t : Deduction (under Γ) (a.imp b) budget d) :
    Deduction Γ ((Link.Accept.Natural.every a).imp (Link.Accept.Natural.every b))
      budget (d+9) := by
  let p := Link.Accept.Natural.every a
  have src : Deduction (p::Γ) (((guard top).imp a).forallFreeTop Kind.raw) 0 0 := .hyp .here
  have g := ((Local.Owner.opened src).weaken (guard top)).mp (Deduction.hyp .here)
  unfold under at t
  have v := ((t.intro.weaken (p.weakenFree Kind.raw)).weaken (guard top)).mp (Deduction.hyp .here)
  apply ((v.mp g).intro.allI (Γ:=p::Γ) (s:=Kind.raw)).intro.enlarge
  · have lo : 64 ≤ budget := by decide
    simp only [p,Link.Accept.Natural.every,formulaRank,formulaRank_all,rank_guard,
      ← Nat.add_max_add_right,Nat.max_le]; omega
  · omega

theorem transport {r : Fin n → Raw F} (φ : HF.Formula n)
    (h : Extension Γ d) (m : ∀ i, Move Γ (w i) (r i) d)
    (small : 1024 + 4 * depth φ ≤ budget) :
    Compare Γ (Line.read φ w) (Line.read φ r) budget (d + 16*depth φ + 32) := by
  induction φ generalizing F d with
  | bot =>
    have t : Deduction Γ (.imp .falsum .falsum) budget (d+32) := by
      have y : Deduction (.falsum :: Γ) .falsum 0 0 := .hyp .here
      exact y.intro.enlarge (by simp only [formulaRank]; exact (by decide : max 0 (max 0 (0 + 1) + 1) ≤ budget)) (by omega)
    rw [depth]
    exact ⟨smallRead _ _ small,smallRead _ _ small,t,t⟩
  | eq i j =>
    rw [Line.read_ambient,Line.read_ambient]
    refine ⟨eqPrice _ _,eqPrice _ _,?_,?_⟩
    · exact (equalMove h (m i) (m j)).enlarge le_rfl (by omega)
    · exact (equalMove (h.raise (Nat.le_add_right _ 5)) ((m i).flip h) ((m j).flip h)).enlarge
        le_rfl (by omega)
  | mem i j =>
    rw [Line.read_ambient,Line.read_ambient]
    refine ⟨memPrice _ _,memPrice _ _,?_,?_⟩
    · exact (memberMove h (m i) (m j)).enlarge le_rfl (by omega)
    · exact (memberMove (h.raise (Nat.le_add_right _ 5)) ((m i).flip h) ((m j).flip h)).enlarge
        le_rfl (by omega)
  | imp p q ih jh =>
    have a := ih h m (by rw [depth] at small; omega)
    have b := jh h m (by rw [depth] at small; omega)
    let e := d+16*depth (p.imp q)+24
    have f := a.raise (show _ ≤ e by unfold e; rw [depth]; omega)
    have g := b.raise (show _ ≤ e by unfold e; rw [depth]; omega)
    exact (f.arrow g (smallRead _ w small) (smallRead _ r small)).raise (by unfold e; omega)
  | all p ih =>
    have z := (underExt h).raise (Nat.le_add_right _ 2)
    have topGuard : G (under Γ) top (d+2) := Line.CheckChild.assume .here
    have k : ∀ i, Move (under Γ) ((Link.Accept.push w) i) ((Link.Accept.push r) i) (d+4) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact same (underExt h) topGuard
      · exact ((((m j).lift .raw).weaken _).raise (by omega))
    have a := ih z k (by rw [depth] at small; omega)
    refine ⟨smallRead _ _ small,smallRead _ _ small,?_,?_⟩
    · rw [Line.Ground.readAll,Line.Ground.readAll]
      exact (below a.left a.right a.read).enlarge le_rfl (by rw [depth]; omega)
    · rw [Line.Ground.readAll,Line.Ground.readAll]
      exact (below a.right a.left a.write).enlarge le_rfl (by rw [depth]; omega)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTermTransport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTermInitial
section


/-! # Closed successor law and extensional uniqueness of the first two graphs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Root (Num zero succ plus times)
open MatrixEval (Arg)
open SetArithmetic (Slots two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open VonNeumannArithmetic (ex andF)
open Translation
open Line.Ground (old)
open Link.Accept.Rep (erank qrank)
open Q5Bounds.Frontend.Proof hiding budget
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Hub.CodeForcedFinish
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {s : Slots B [] n} {w : Fin n → Raw F} {σ : Sub B F}
variable {a b : Arg B} {x y u v : Raw F}

open private Numeric.shift from Hub.CodeChild
open Link (both)
open Link.Accept.Natural (every contains)

def stepLaw (F : Ctx) : Form F :=
  (successor (name (F:=.num::F) .here) (nu (succ (number .here)))).forallFreeTop Kind.num

private theorem mapStep {J : Ctx} (τ : Actual (.num::F) J) :
    inst (successor (name .here) (nu (succ (number .here)))) τ =
      successor (nu (τ .here)) (nu (succ (τ .here))) := by
  unfold successor
  rw [Line.read_ambient,Line.read_ambient,Local.substAmbient]
  apply congrArg (GraphKit.ambient _)
  exact SetArithmetic.two_map (fun x : Raw (.num :: F) =>
    x.substituteMapped VariableSubstitution.boundId τ) _ _

theorem step (h : Extension Γ d) : Deduction Γ (stepLaw F) budget d := by
  induction h with
  | initial =>
    have z := Link.Accept.successorNumeral .here (Numeric.shift .num Link.Accept.law) (by decide +kernel)
    apply z.allI.enlarge _ (by decide)
    have a := Line.read_rank S.succ (two (name (F:=.num::base) .here) (nu (succ (number .here))))
    have b : depth S.succ ≤ 64 := by decide +kernel
    have c : 8192 ≤ budget := by decide
    change max 8192 (formulaRank (Line.read S.succ (two (name (F:=.num::base) .here) (nu (succ (number .here)))))+2) ≤ budget
    omega
  | lift _ i ih =>
    have u := ih.lift i
    rw [Line.Gen.wk,stepLaw,Reflection.substAll,mapStep] at u
    exact u
  | weaken _ p ih => exact ih.weaken p
  | raise _ r ih => exact ih.enlarge le_rfl r

theorem succDepth : depth S.succ ≤ 64 := by decide +kernel
theorem emptyDepth : depth S.zero ≤ 64 := by decide +kernel

theorem stepAt (h : Extension Γ d) (r : Num F) :
    Deduction Γ (successor (nu r) (nu (succ r))) budget (d+1) := by
  have t := step h
  unfold stepLaw at t
  have q := t.allE r
  rw [← show inst (successor (name (F:=.num::F) .here) (nu (succ (number .here))))
      (VariableSubstitution.instantiateFreeTop r) = successor (nu r) (nu (succ r)) from
    mapStep (VariableSubstitution.instantiateFreeTop r)]
  apply q.enlarge _ le_rfl
  have a := Line.read_rank S.succ (two (name (F:=.num::F) .here) (nu (succ (number .here))))
  have b := succDepth
  have c : 1024 ≤ budget := by decide
  unfold successor
  omega

theorem guardedSucc (h : Extension Γ d) (r : Num F) (g : G Γ (nu r) d) :
    G Γ (nu (succ r)) (d+1) := by
  obtain ⟨law⟩ := h.law
  have l := h.length
  exact ((Guards.successor law r).mp g).enlarge (max_le le_rfl (by decide)) (by omega)

private theorem unique (h : Extension Γ d) (a : G Γ u d) (b : G Γ v d)
    (δ : Option (Form (.raw :: F)))
    (ru : formulaRank (Link.Accept.Natural.test δ (contains u)) ≤ 200)
    (rv : formulaRank (Link.Accept.Natural.test δ (contains v)) ≤ 200)
    (j : Deduction Γ (every (Link.Accept.Natural.test δ (contains v))) budget d) :
    Deduction Γ ((every (Link.Accept.Natural.test δ (contains u))).imp (nameEquality u v)) budget (d+30) := by
  let p := every (Link.Accept.Natural.test δ (contains u))
  let q := every (Link.Accept.Natural.test δ (contains v))
  have f : Deduction (p::q::Γ) p 32768 0 := Line.CheckChild.assume .here
  have g : Deduction (p::q::Γ) q 32768 0 := Line.CheckChild.assume (.there .here)
  have t := (Link.Accept.Natural.matching δ ru rv f g).intro.intro
  have k : Deduction Γ (q.imp (p.imp (Link.Accept.Natural.same u v))) budget 25 := by
    apply t.enlarge _ le_rfl
    have l : 32768 ≤ budget := by decide
    have m := qrank (top : Raw (.raw::F)) (old u)
    have n := qrank (top : Raw (.raw::F)) (old v)
    simp only [p,q,every,Link.Accept.Natural.same,Link.Accept.Natural.iffAt,contains,
      both,formulaRank,rank_guard,formulaRank_all] at *
    omega
  have l := h.length
  apply (((h.equality.extensional a b).weaken p).mp (((k.mp j).weaken p).mp (.hyp .here))).intro.enlarge
  · have m := eqPrice u v
    have lo : 1024 ≤ budget := by decide
    simp only [p,every,formulaRank,rank_guard,formulaRank_all]; omega
  · omega

theorem uniqueEmpty (h : Extension Γ d) (g : G Γ u d) :
    Deduction Γ ((empty u).imp (nameEquality u (nu zero))) budget (d+30) := by
  have z := emptyZero h
  unfold empty at z ⊢
  rw [Line.read_ambient] at z ⊢
  apply unique h g (guardedZero h) none _ _ z
  all_goals simp only [Link.Accept.Natural.test,formulaRank,contains]; have a := qrank (top : Raw (.raw::F)) (old u)
  all_goals have := qrank (top : Raw (.raw::F)) (old (nu zero)); omega

def choice (x : Raw F) : Form (.raw::F) :=
  ((contains x).imp .falsum).imp (nameEquality top (old x))

private theorem choicePrice (x y : Raw F) :
    formulaRank (Link.Accept.Natural.test (some (choice x)) (contains y)) ≤ 200 := by
  have a := erank (top : Raw (.raw::F)) (old x)
  have b := qrank (top : Raw (.raw::F)) (old x)
  have c := qrank (top : Raw (.raw::F)) (old y)
  simp only [Link.Accept.Natural.test,choice,contains,Link.Accept.Natural.iffAt,both,formulaRank]
  omega

theorem uniqueSucc (h : Extension Γ d) (g : G Γ u d) (r : Num F) (a : G Γ (nu r) d) :
    Deduction Γ ((successor (nu r) u).imp (nameEquality u (nu (succ r)))) budget (d+31) := by
  have z := stepAt h r
  unfold successor at z ⊢
  rw [Line.read_ambient] at z ⊢
  exact unique (h.raise (Nat.le_add_right _ 1)) (g.enlarge le_rfl (by omega)) (guardedSucc h r a)
    (some (choice (nu r))) (choicePrice _ _) (choicePrice _ _) z

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTermInitial

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTermRules
section


/-! # Guarded graph witnesses, zero and successor -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Root (Num zero succ plus times)
open MatrixEval (Arg)
open SetArithmetic (Slots two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open VonNeumannArithmetic (ex andF)
open Translation
open Line.Ground (old)
open Link.Accept.Rep (erank qrank)
open Q5Bounds.Frontend.Proof hiding budget
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Hub.CodeForcedFinish
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {s : Slots B [] n} {w : Fin n → Raw F} {σ : Sub B F}
variable {a b : Arg B} {x y u v : Raw F}

open private Link.oppose from Hub.CodeRootPairOrder
open private Line.CheckChild.byContra from Hub.CodeCheckChild
open Link (quantified)
open Link.Accept (push)

def branch (Γ : Assumptions F) (p : Form (.raw :: F)) := p :: under Γ

theorem inBranch (m : Match Γ s w σ d) (p : Form (.raw :: F)) :
    Match (branch Γ p) s.up (Link.Accept.push w) (Translation.raised .raw σ) (d+3) :=
  ignore (((m.lift .raw).weaken _).weaken _) top

theorem liftedGuard (g : G Γ x d) (p : Form (.raw :: F)) :
    G (branch Γ p) (old x) (d+3) := by
  rw [G,old,← Line.Gen.wkGuard]
  exact ((g.lift .raw).weaken _).weaken _

theorem upperGuard (p : Form (.raw :: F)) : G (branch Γ p) top d :=
  Line.CheckChild.assume (.there .here)

private theorem useWitness {a : Form (.raw :: F)} {q : Form F}
    (rp : formulaRank (quantified a) + 32 ≤ budget)
    (rq : formulaRank q + 32 ≤ budget)
    (h : Deduction Γ (quantified a) budget d)
    (body : Deduction (branch Γ a) (q.weakenFree Kind.raw) budget e) :
    Deduction Γ q budget (max d e + 24) := by
  let Δ := q.neg :: Γ
  let Θ := branch Δ a
  simp only [quantified,formulaRank_all,formulaRank] at rp
  have w : Deduction Θ (q.weakenFree Kind.raw) budget (e+7) := by
    have j := ((body.intro.intro.weaken (q.neg.weakenFree Kind.raw)).weaken (guard top)).weaken a
    apply ((j.mp (Deduction.hyp (.there .here))).mp (Deduction.hyp .here)).enlarge
    · simp only [formulaRank_weaken,formulaRank]; omega
    · omega
  have v : Deduction Θ .falsum budget (e+9) := by
    apply (Link.oppose w (.there (.there .here))).enlarge
    · rw [formulaRank_weaken]; omega
    · omega
  have all : Deduction Δ (((guard top).imp (a.imp .falsum)).forallFreeTop Kind.raw)
      budget (e+12) := by
    apply v.intro.intro.allI.enlarge _ le_rfl
    simp only [formulaRank]; omega
  apply (Line.CheckChild.byContra (d:=max d e + 21) (by omega) ?_).enlarge le_rfl le_rfl
  exact ((h.weaken _).mp all).enlarge (max_le le_rfl le_rfl) (by omega)

theorem useEx {p : HF.Formula (n+1)}
    (small : 1024 + 4*depth (ex p) ≤ budget)
    (h : Deduction Γ (Line.read (ex p) w) budget d)
    (body : E (branch Γ (Line.read p (Link.Accept.push w))) (old x) (old y) e) :
    E Γ x y (max d e + 24) := by
  have shape : Line.read (ex p) w = quantified (Line.read p (Link.Accept.push w)) := by
    change (Line.read (.all (.imp p .bot)) w).imp .falsum = _
    rw [Line.Ground.readAll]
    rfl
  have rp := smallRead _ w small
  rw [shape] at h rp
  exact useWitness rp (eqPrice _ _) h (by rw [shiftEq]; exact body)

theorem cut {p q : Form F} (r : formulaRank p + 32 ≤ budget) (t : formulaRank q + 32 ≤ budget)
    (a : Deduction Γ p budget d) (b : Deduction (p::Γ) q budget e) :
    Deduction Γ q budget (max d e + 2) := by
  apply (a.cut b).enlarge
  · simp only [formulaRank]; omega
  · omega

theorem guardPrice (u : Raw F) : formulaRank (guard u) + 32 ≤ budget := by
  rw [rank_guard]
  decide

theorem introAt {p q : Form F} (r : formulaRank p + 32 ≤ budget) (t : formulaRank q + 32 ≤ budget)
    (a : Deduction (p::Γ) q budget d) :
    Deduction Γ (p.imp q) budget (d+1) := by
  apply a.intro.enlarge _ le_rfl
  simp only [formulaRank]; omega

theorem applyImp {p q : Form F} (a : Deduction Γ (p.imp q) budget d)
    (b : Deduction Γ p budget e) :
    Deduction Γ q budget (max d e + 1) :=
  (a.mp b).enlarge (max_le le_rfl le_rfl) (by omega)

theorem atName (ok : At a) (m : Match Γ s w σ d) (z : Fin n)
    (room : 1024 + 4*depth (graphAt s z a) ≤ budget)
    (e : w z = nu (value σ a)) (g : G Γ (nu (value σ a)) d) :
    Deduction Γ (Line.read (graphAt s z a) w) budget (d + 16*depth (graphAt s z a)+8193) := by
  have t := (ok m z room (by rw [e]; exact g)).write
  have l := m.context.equality.identity g
  have q : E Γ (w z) (nu (value σ a)) (d+2) := by rw [e]; exact l
  exact (applyImp t q).enlarge le_rfl (by omega)
theorem twoMoves {r t : Raw F} (l : Move Γ x r d) (h : Move Γ y t d) :
    ∀ i, Move Γ (two x y i) (two r t i) d := by
  intro i
  exact Fin.cases l (fun _ => h) i

theorem threeMoves {r t a b : Raw F} (l : Move Γ x r d) (h : Move Γ y t d)
    (j : Move Γ a b d) :
    ∀ i, Move Γ (three x y a i) (three r t b i) d := by
  intro i
  exact Fin.cases l (twoMoves h j) i

theorem givenEquality (g : G Γ u d) (b : G Γ v d) :
    Move (nameEquality u v :: Γ) u v (d+1) :=
  ⟨g.weaken _,b.weaken _,Line.CheckChild.assume .here⟩

theorem zeroCompare (h : Extension Γ d) (g : G Γ u d) :
    Compare Γ (empty u) (nameEquality u (nu zero)) budget (d+2048) := by
  have a := emptyDepth
  have lo : 4096 ≤ budget := by decide
  have b : 1024 + 4 * depth S.zero ≤ budget := by omega
  have l := smallRead S.zero (fun _ => u) b
  have r := eqPrice u (nu zero)
  refine ⟨l,r,(uniqueEmpty h g).enlarge le_rfl (by omega),?_⟩
  have z := givenEquality g (guardedZero h)
  have t := transport (w:=fun _ => u) (r:=fun _ => nu zero)
    S.zero (h.weaken _) (fun _ => z) b
  apply (t.write.mp ((emptyZero h).weaken _)).intro.enlarge
  · simp only [formulaRank]; omega
  · omega

theorem atZero : At (B:=B) (MatrixEval.Limited.numeral 0) := by
  intro F Γ d n s w σ m z _ g
  rw [valueZero]
  unfold graphAt
  rw [MatrixEval.Limited.numeral,SetArithmetic.graph,Line.read_rename]
  exact (zeroCompare m.context g).raise (by omega)

theorem succCompare (h : Extension Γ d) (g : G Γ u d) (r : Num F) (a : G Γ (nu r) d) :
    Compare Γ (successor (nu r) u) (nameEquality u (nu (succ r))) budget (d+2048) := by
  have l := succDepth
  have lo : 4096 ≤ budget := by decide
  have b : 1024 + 4 * depth S.succ ≤ budget := by omega
  have ar := smallRead S.succ (two (nu r) u) b
  have br := eqPrice u (nu (succ r))
  refine ⟨ar,br,(uniqueSucc h g r a).enlarge le_rfl (by omega),?_⟩
  have z := givenEquality (g.enlarge le_rfl (Nat.le_add_right _ 1)) (guardedSucc h r a)
  have x := (same h a).weaken (nameEquality u (nu (succ r)))
  have t := transport S.succ ((h.weaken _).raise (Nat.le_add_right _ 2))
    (twoMoves x (z.raise (by omega))) b
  apply (t.write.mp ((stepAt h r).weaken _)).intro.enlarge
  · simp only [formulaRank]; omega
  · omega
open SetArithmetic (rename)
open Link.Accept (push)
open Line.CheckChild (project pairI exI assume)

def operands (Γ : Assumptions F) (u v : Raw F) := nameEquality u v :: guard v :: Γ

theorem withOperand {j : Nat} (ok : At a) (m : Match Γ s w σ d) (z : Fin n)
    (room : 1024 + 4*depth (graphAt s z a) ≤ budget) (g : G Γ (w z) d)
    (t : Deduction Γ (Line.read (graphAt s z a) w) budget j)
    (body : Move (operands Γ (w z) (nu (value σ a))) (w z) (nu (value σ a)) (d+2) →
      E (operands Γ (w z) (nu (value σ a))) x y e) :
    E Γ x y (max (max (d+16*depth (graphAt s z a)+8192) j) e + 7) := by
  have p := applyImp (ok m z room g).read t
  have q : G Γ (nu (value σ a)) (d+depth (graphAt s z a)) := m.guards.term s z a
  have l := body ⟨(g.weaken _).weaken _,assume (.there .here),assume .here⟩
  have r := cut (eqPrice _ _) (eqPrice _ _) (p.weaken _) l
  exact (cut (guardPrice _) (eqPrice _ _) q r).enlarge le_rfl (by omega)

theorem succOut {r : Num F} (h : Extension Γ d) (g : G Γ u d) (mv : Move Γ x (nu r) d)
    (t : Deduction Γ (successor x u) budget e) : E Γ u (nu (succ r)) (max d e + 2048) := by
  have l := succDepth
  have lo : 4096 ≤ budget := by decide
  have b : 1024 + 4 * depth S.succ ≤ budget := by omega
  have z := transport S.succ (h.raise (Nat.le_add_right _ 2))
    (twoMoves (mv.raise (by omega)) (same h g)) b
  exact (applyImp (uniqueSucc h g r mv.right) (applyImp z.read t)).enlarge le_rfl (by omega)

abbrev unary (s : Slots B [] n) (z : Fin n) (a : Arg B) :=
  ex (andF (graphAt s.up 0 a) (rename (two 0 z.succ) S.succ))

theorem unaryOut (ok : At a) (m : Match Γ s w σ d) (z : Fin n)
    (room : 1024 + 4*depth (unary s z a) ≤ budget) (g : G Γ (w z) d)
    (t : Deduction Γ (Line.read (unary s z a) w) budget 0) :
    E Γ (w z) (nu (succ (value σ a))) (d+16*depth (unary s z a)+8190) := by
  let p := andF (graphAt s.up 0 a) (rename (two 0 z.succ) S.succ)
  let P := Line.read p (Link.Accept.push w)
  have l : depth (unary s z a) = max (depth (graphAt s.up 0 a)) (depth S.succ + 1)+2+3 := by
    rw [unary,depth_ex,depth_and,depth_rename]
  have r : 34+4*depth p ≤ budget := by change 1024+4*depth (ex p) ≤ budget at room; rw [depth_ex] at room; omega
  obtain ⟨a₁,a₂⟩ := Line.CheckChild.project (p:=graphAt s.up 0 a) (q:=rename (two 0 z.succ) S.succ) (ρ:=Link.Accept.push w) r (show Deduction (branch Γ P) P budget 0 from assume .here)
  rw [Line.read_rename,SetArithmetic.two_map] at a₂
  have u := inBranch m P
  have v := liftedGuard g P
  let τ : Sub B (.raw::F) := Translation.raised Kind.raw σ
  have f : E (branch Γ P) (old (w z)) (nu (succ (value τ a)))
      (max (max (d+3+16*depth (graphAt s.up 0 a)+8192) (0+8)) (max (d+3+2) (0+8+2)+2048) + 7) := by
    apply withOperand ok u 0 (by omega) (upperGuard P) a₁
    intro mv
    exact succOut ((u.context.weaken _).weaken _) ((v.weaken _).weaken _) mv
      ((a₂.weaken _).weaken _)
  unfold τ at f
  rw [shiftValue] at f
  exact (useEx (x:=w z) (y:=nu (succ (value σ a))) room t f).enlarge le_rfl (by omega)

theorem unaryIn (ok : At a) (m : Match Γ s w σ d) (z : Fin n)
    (room : 1024 + 4*depth (unary s z a) ≤ budget) (g : G Γ (w z) d)
    (t : E Γ (w z) (nu (succ (value σ a))) 0) :
    Deduction Γ (Line.read (unary s z a) w) budget (d+16*depth (unary s z a)+8190) := by
  let r := nu (value σ a)
  have l : depth (unary s z a) = max (depth (graphAt s.up 0 a)) (depth S.succ + 1)+2+3 := by
    rw [unary,depth_ex,depth_and,depth_rename]
  have q : G Γ r (d+depth (graphAt s.up 0 a)) := m.guards.term s.up 0 a
  have v : G (guard r :: Γ) r (d+1) := assume .here
  have f := atName ok (ignore (m.weaken (guard r)) r) 0 (by omega) rfl v
  have k := applyImp (succCompare (m.context.weaken (guard r)) (g.weaken _) (value σ a) v).write (t.weaken _)
  have b : Deduction (guard r::Γ) (Line.read (rename (two 0 z.succ) S.succ) (Fin.cases r w))
      budget (max (d+1+2048) (0+1)+1) := by
    rw [Line.read_rename,SetArithmetic.two_map]
    exact k
  have y := pairI (by rw [depth_and,depth_rename]; omega) f b
  have p := exI (by change 34+4*depth (unary s z a) ≤ budget; omega) v y
  exact (cut (guardPrice _) (smallRead _ w room) q p).enlarge le_rfl (by omega)

theorem atSucc (ok : At a) : At (MatrixEval.Limited.succ a) := by
  intro F Γ d n s w σ m z room g
  rw [valueSucc]
  unfold graphAt at room ⊢
  rw [MatrixEval.Limited.succ,SetArithmetic.graph] at room ⊢
  change 1024+4*depth (unary s z a) ≤ budget at room
  have r := smallRead _ w room
  have t := eqPrice (w z) (nu (succ (value σ a)))
  change Compare _ _ _ _ (d+16*depth (unary s z a)+8192)
  refine ⟨r,t,?_,?_⟩
  · exact (introAt r t (unaryOut ok (m.weaken _) z room (g.weaken _) (assume .here))).enlarge le_rfl (by omega)
  · exact (introAt t r (unaryIn ok (m.weaken _) z room (g.weaken _) (assume .here))).enlarge le_rfl (by omega)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTermRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTermBinary
section


/-! # Conversion of two-witness graphs from their restrictions to numeral inputs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Root (Num zero succ plus times)
open MatrixEval (Arg)
open SetArithmetic (Slots two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open VonNeumannArithmetic (ex andF)
open Translation
open Line.Ground (old)
open Link.Accept.Rep (erank qrank)
open Q5Bounds.Frontend.Proof hiding budget
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Hub.CodeForcedFinish
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {s : Slots B [] n} {w : Fin n → Raw F} {σ : Sub B F}
variable {a b : Arg B} {x y u v : Raw F}

open SetArithmetic (rename)
open Line.CheckChild (project pairI exI assume)

def symbol : Guards.Op → HF.Formula 3
  | .add => S.add
  | .mul => S.mul

/-- The two local assumptions speak only about canonical input names.
The output may be any hereditary name in an extension of the input context. -/
def Binary (op : Guards.Op) : Prop :=
  ∀ {F : Ctx} {Γ : Assumptions F} {d : Nat} {u : Raw F} (r t : Num F), Extension Γ d →
    G Γ u d → G Γ (nu r) d → G Γ (nu t) d →
    Compare Γ (Line.read (symbol op) (three (nu r) (nu t) u))
      (nameEquality u (nu (op.eval r t))) budget (d+4096)

variable {op : Guards.Op}

theorem binaryOutAt {r t : Num F} (law : Binary op) (h : Extension Γ d) (g : G Γ u d)
    (mx : Move Γ x (nu r) d) (my : Move Γ y (nu t) d)
    (room : 1024 + 4*depth (symbol op) ≤ budget)
    (p : Deduction Γ (Line.read (symbol op) (three x y u)) budget e) :
    E Γ u (nu (op.eval r t)) (max (d+16*depth (symbol op)) e + 4099) := by
  have z := transport (symbol op) (h.raise (Nat.le_add_right _ 2))
    (threeMoves (mx.raise (by omega)) (my.raise (by omega)) (same h g)) room
  have f := (law r t h g mx.right my.right).read
  exact (applyImp f (applyImp z.read p)).enlarge le_rfl (by omega)

abbrev inner (op : Guards.Op) (s : Slots B [] n) (z : Fin n) (a b : Arg B) :=
  andF (graphAt s.up.up 1 a) (andF (graphAt s.up.up 0 b)
    (rename (three 1 0 z.succ.succ) (symbol op)))
abbrev binary (op : Guards.Op) (s : Slots B [] n) (z : Fin n) (a b : Arg B) :=
  ex (ex (inner op s z a b))

theorem binaryDepth (op : Guards.Op) (s : Slots B [] n) (z : Fin n) (a b : Arg B) :
    depth (binary op s z a b) =
      max (depth (graphAt s.up.up 1 a))
        (max (depth (graphAt s.up.up 0 b)) (depth (symbol op) + 1)+2+1)+2+3+3 := by
  rw [binary,depth_ex,depth_ex,inner,depth_and,depth_and,depth_rename]

theorem binaryBody {w₂ : Fin (n+2) → Raw F} (law : Binary op) (l : At a) (r : At b)
    (m : Match Γ s.up.up w₂ σ d) (z : Fin n)
    (room : 1024 + 4*depth (binary op s z a b) ≤ budget)
    (g : G Γ (w₂ z.succ.succ) d) (g₁ : G Γ (w₂ 1) d) (g₂ : G Γ (w₂ 0) d)
    (t : Deduction Γ (Line.read (inner op s z a b) w₂) budget 0) :
    E Γ (w₂ z.succ.succ) (nu (op.eval (value σ a) (value σ b)))
      (d+16*depth (binary op s z a b)+8112) := by
  have h := binaryDepth op s z a b
  obtain ⟨t₁,t₂⟩ := Line.CheckChild.project (p:=graphAt s.up.up 1 a) (q:=andF (graphAt s.up.up 0 b) (rename (three 1 0 z.succ.succ) (symbol op))) (by rw [depth_and,depth_and,depth_rename]; omega) t
  obtain ⟨t₃,t₄⟩ := Line.CheckChild.project (by rw [depth_and,depth_rename]; omega) t₂
  rw [Line.read_rename,SetArithmetic.three_map] at t₄
  let j := max (d+4+16*depth (symbol op)) (0+8+8+4)+4099
  let k := max (max (d+2+16*depth (graphAt s.up.up 0 b)+8192) (0+8+8+2)) j + 7
  refine (withOperand (e:=k) l m 1 (by omega) g₁ t₁ ?_).enlarge le_rfl (by unfold k j; omega)
  intro mx
  let x := w₂ 1
  let y := nu (value σ a)
  have q := (m.weaken (guard y)).weaken (nameEquality x y)
  apply withOperand (e:=j) r q 0 (by omega) ((g₂.weaken _).weaken _) ((t₃.weaken _).weaken _)
  intro my
  exact binaryOutAt law ((q.context.weaken _).weaken _)
    ((((g.weaken _).weaken _).weaken _).weaken _) ((mx.weaken _).weaken _) my
    (by omega) ((((t₄.weaken _).weaken _).weaken _).weaken _)

theorem shiftResult (op : Guards.Op) (σ : Sub B F) (a b : Arg B) :
    old (nu (op.eval (value σ a) (value σ b))) =
      nu (op.eval (value (Translation.raised .raw σ) a) (value (Translation.raised .raw σ) b)) := by
  rw [shiftValue,shiftValue]
  cases op <;> rfl

theorem binaryOut (law : Binary op) (l : At a) (r : At b)
    (m : Match Γ s w σ d) (z : Fin n)
    (room : 1024 + 4*depth (binary op s z a b) ≤ budget)
    (g : G Γ (w z) d) (t : Deduction Γ (Line.read (binary op s z a b) w) budget 0) :
    E Γ (w z) (nu (op.eval (value σ a) (value σ b)))
      (d+16*depth (binary op s z a b)+8190) := by
  let p := inner op s z a b
  let P := Line.read (ex p) (Link.Accept.push w)
  let Q := Line.read p (Link.Accept.push (Link.Accept.push w))
  let τ : Sub B (.raw::F) := Translation.raised .raw σ
  have m₁ := inBranch m P
  have m₂ := inBranch m₁ Q
  have f := binaryBody law l r m₂ z room (liftedGuard (liftedGuard g P) Q)
    (liftedGuard (upperGuard P) Q) (upperGuard Q) (assume .here)
  have hi : 1024+4*depth (ex p) ≤ budget := by
    change 1024+4*depth (ex (ex p)) ≤ budget at room
    rw [depth_ex] at room; omega
  have h : Deduction (branch Γ P) (Line.read (ex p) (Link.Accept.push w)) budget 0 := assume .here
  have j := useEx (x:=old (w z)) (y:=nu (op.eval (value τ a) (value τ b)))
    (e:=d+3+3+16*depth (binary op s z a b)+8112) hi h (by rw [shiftResult]; exact f)
  have q := useEx (x:=w z) (y:=nu (op.eval (value σ a) (value σ b)))
    (e:=max 0 (d+3+3+16*depth (binary op s z a b)+8112)+24) room t (by rw [shiftResult]; exact j)
  exact q.enlarge le_rfl (by omega)

theorem binaryIn (law : Binary op) (l : At a) (r : At b)
    (m : Match Γ s w σ d) (z : Fin n)
    (room : 1024 + 4*depth (binary op s z a b) ≤ budget)
    (g : G Γ (w z) d) (t : E Γ (w z) (nu (op.eval (value σ a) (value σ b))) 0) :
    Deduction Γ (Line.read (binary op s z a b) w) budget
      (d+16*depth (binary op s z a b)+8190) := by
  have h := binaryDepth op s z a b
  let x := nu (value σ a)
  let y := nu (value σ b)
  let Δ := guard y :: guard x :: Γ
  let w₂ : Fin (n+2) → Raw F := Fin.cases y (Fin.cases x w)
  have u : G Γ x (d+depth (graphAt s.up.up 1 a)) := m.guards.term s.up.up 1 a
  have v : G (guard x::Γ) y (d+depth (graphAt s.up.up 0 b)+1) :=
    (m.guards.term s.up.up 0 b).weaken _
  have gx : G Δ x (d+2) := assume (.there .here)
  have gy : G Δ y (d+2) := assume .here
  have m₂ := ignore (ignore ((m.weaken (guard x)).weaken (guard y)) x) y
  have ra := atName l m₂ 1 (by omega) rfl gx
  have rb := atName r m₂ 0 (by omega) rfl gy
  have f := (law (value σ a) (value σ b) m₂.context ((g.weaken _).weaken _) gx gy).write
  have k : Deduction Δ (Line.read (rename (three 1 0 z.succ.succ) (symbol op)) w₂) budget
      (max (d+2+4096) (0+2)+1) := by
    rw [Line.read_rename,SetArithmetic.three_map]
    exact applyImp f ((t.weaken _).weaken _)
  have p := pairI (by rw [depth_and,depth_rename]; omega) rb k
  have q := pairI (by rw [depth_and,depth_and,depth_rename]; omega) ra p
  have j := exI (by rw [depth_ex,depth_and,depth_and,depth_rename]; omega) gy q
  have i := exI (by change 34+4*depth (binary op s z a b) ≤ budget; omega) gx j
  have e := smallRead _ w room
  exact (cut (guardPrice _) e u (cut (guardPrice _) e v i)).enlarge le_rfl (by omega)

theorem binaryCompare (law : Binary op) (l : At a) (r : At b)
    (m : Match Γ s w σ d) (z : Fin n)
    (room : 1024 + 4*depth (binary op s z a b) ≤ budget)
    (g : G Γ (w z) d) :
    Compare Γ (Line.read (binary op s z a b) w) (nameEquality (w z)
      (nu (op.eval (value σ a) (value σ b)))) budget (d+16*depth (binary op s z a b)+8192) := by
  have p := smallRead _ w room
  have q := eqPrice (w z) (nu (op.eval (value σ a) (value σ b)))
  refine ⟨p,q,?_,?_⟩
  · exact (introAt p q (binaryOut law l r (m.weaken _) z room (g.weaken _) (assume .here))).enlarge
      le_rfl (by omega)
  · exact (introAt q p (binaryIn law l r (m.weaken _) z room (g.weaken _) (assume .here))).enlarge
      le_rfl (by omega)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTermBinary

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeOrderDoubleton
section


/-! # Membership and case analysis in the three doubletons of an ordered pair -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

variable {r : HF.Formula n} {f : Nat}

private theorem orLeft (t : Pf Γ p d) (hp : depth p ≤ 2) (hq : depth q ≤ 2) :
    Pf Γ (orF p q) (d+16) := by
  let neg := p.imp .bot
  have b : Pf (neg :: Γ) neg 0 := get List.mem_cons_self
  have c := extra (q.imp .bot) (ap b (extra neg t))
  apply c.impI.classical.impI.enlarge
  · simp only [price,neg,depth,K]
    omega
  · omega

private theorem orRight (t : Pf Γ q d) (hp : depth p ≤ 2) (hq : depth q ≤ 2) :
    Pf Γ (orF p q) (d+16) := by
  apply (extra (p.imp .bot) t).impI.enlarge
  · simp only [price,depth,K]
    omega
  · omega

theorem orCases (t : Pf Γ (orF p q) d)
    (a : Pf (p :: Γ) r e) (b : Pf (q :: Γ) r f)
    (hp : depth p ≤ 2) (hq : depth q ≤ 2) (hr : depth r ≤ 4) :
    Pf Γ r (max d (max e f)+24) := by
  let neg := r.imp .bot
  have h : Pf (neg :: Γ) neg 0 := get List.mem_cons_self
  have u : Pf (p :: neg :: Γ) r e := a.weaken (by
    intro v i
    rcases List.mem_cons.mp i with rfl | j
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ j))
  have nq := (ap (extra p h) u).impI
  have out := (extra neg t).mp nq
  have bad := h.mp ((b.impI.weaken (Θ:=neg :: Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · simp only [neg,price,depth,K]
    omega
  · omega

theorem EqEnv.leftMem (a : EqEnv Γ) (t : Pf Γ (doubleton x y z) 48) :
    Pf Γ (.mem x z) 80 := by
  have hit : Pf Γ (andF ((HF.Formula.mem x z).imp (orF (.eq x x) (.eq x y)))
      ((orF (.eq x x) (.eq x y)).imp (.mem x z))) 50 :=
    (t.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (hit.right (of_decide_eq_true rfl))
    (orLeft (a.refl x) (of_decide_eq_true rfl) (of_decide_eq_true rfl))) (by decide)

theorem EqEnv.rightMem (a : EqEnv Γ) (t : Pf Γ (doubleton x y z) 48) :
    Pf Γ (.mem y z) 80 := by
  have hit : Pf Γ (andF ((HF.Formula.mem y z).imp (orF (.eq y x) (.eq y y)))
      ((orF (.eq y x) (.eq y y)).imp (.mem y z))) 50 :=
    (t.allE y).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (hit.right (of_decide_eq_true rfl))
    (orRight (a.refl y) (of_decide_eq_true rfl) (of_decide_eq_true rfl))) (by decide)

theorem doubletonOut (t : Pf Γ (doubleton x y z) 48) (u : Pf Γ (.mem w z) d) :
    Pf Γ (orF (.eq w x) (.eq w y)) (max d 74+1) := by
  have hit : Pf Γ (andF ((HF.Formula.mem w z).imp (orF (.eq w x) (.eq w y)))
      ((orF (.eq w x) (.eq w y)).imp (.mem w z))) 50 :=
    (t.allE w).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (hit.left (of_decide_eq_true rfl)) u) (by omega)

theorem singletonOut (t : Pf Γ (doubleton x x z) 48) (u : Pf Γ (.mem w z) d) :
    Pf Γ (.eq w x) (max d 74+25) :=
  pad (orCases (doubletonOut t u) (get (d:=0) List.mem_cons_self)
    (get (d:=0) List.mem_cons_self) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

theorem EqEnv.move (a : EqEnv Γ) (b : Pf Γ (.eq x y) 0) (c : Pf Γ (.mem z x) 80) :
    Pf Γ (.mem z y) 81 := ap (a.mem (a.refl z) b) c

theorem EqEnv.back (a : EqEnv Γ) (b : Pf Γ (.eq x y) 0) (c : Pf Γ (.mem z y) 80) :
    Pf Γ (.mem z x) 81 := ap (a.mem (a.refl z) (a.symm b)) c

structure Parts (Γ : List (HF.Formula n)) (x y w s b : Fin n) : Prop where
  singleton : Pf Γ (doubleton x x s) 48
  both : Pf Γ (doubleton x y b) 48
  outer : Pf Γ (doubleton s b w) 48

variable {s b t c : Fin n}

theorem Parts.first (a : Parts Γ x y w s b) (j : Parts Γ u v w t c)
    (h : EqEnv Γ) : Pf Γ (.eq x u) 160 := by
  have tw := doubletonOut a.outer (h.leftMem j.outer)
  have xs := h.leftMem a.singleton
  have xb := h.leftMem a.both
  have x₁ : Pf (.eq t s :: Γ) (.mem x t) 81 :=
    (h.push _).back (get List.mem_cons_self) (extra _ xs)
  have x₂ : Pf (.eq t b :: Γ) (.mem x t) 81 :=
    (h.push _).back (get List.mem_cons_self) (extra _ xb)
  have xt := orCases tw x₁ x₂ (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (singletonOut j.singleton xt) (by decide)

theorem Parts.union (a : Parts Γ x y w s b) (j : Parts Γ u v w t c)
    (h : EqEnv Γ) : Pf Γ (orF (.eq y u) (.eq y v)) 160 := by
  have bw := doubletonOut j.outer (h.rightMem a.outer)
  have yb := h.rightMem a.both
  have y₁ : Pf (.eq b t :: Γ) (.mem y t) 81 :=
    (h.push _).move (get List.mem_cons_self) (extra _ yb)
  have y₂ : Pf (.eq b c :: Γ) (.mem y c) 81 :=
    (h.push _).move (get List.mem_cons_self) (extra _ yb)
  have r₁ := orLeft (q:=.eq y v) (singletonOut (extra _ j.singleton) y₁)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have r₂ := doubletonOut (extra _ j.both) y₂
  exact pad (orCases bw r₁ r₂ (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem Parts.second (a : Parts Γ x y w s b) (j : Parts Γ u v w t c)
    (h : EqEnv Γ) : Pf Γ (.eq y v) 256 := by
  have yu := a.union j h
  have vx := j.union a h
  let Δ := HF.Formula.eq y u :: Γ
  have yx := (h.push (.eq y u)).trans (get (d:=0) List.mem_cons_self)
    (extra _ (j.first a h))
  have x₁ : Pf (.eq v x :: Δ) (.eq y v) 176 :=
    (h.push _ |>.push _).trans (extra _ yx) ((h.push _ |>.push _).symm
      (get (d:=0) List.mem_cons_self))
  have x₂ : Pf (.eq v y :: Δ) (.eq y v) 5 :=
    (h.push _ |>.push _).symm (get (d:=0) List.mem_cons_self)
  have r := orCases (extra _ vx) x₁ x₂ (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (orCases yu r (get (d:=0) List.mem_cons_self)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Order
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeOrderDoubleton

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeOrderDecode
section


/-! # Decoding Kuratowski pairs in the set proof -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

private def support (x y w i j : Fin n) :=
  andF (doubleton x x i) (andF (doubleton x y j) (doubleton i j w))

private def witnesses (x y w : Fin n) : HF.Formula (n+2) :=
  support x.succ.succ y.succ.succ w.succ.succ 1 0

private def scope (Γ : List (HF.Formula n)) (x y w : Fin n) :=
  witnesses x y w :: (ex (witnesses x y w) :: Γ.map (rename Fin.succ)).map (rename Fin.succ)

private theorem scopeEnv (h : EqEnv Γ) (x y w : Fin n) : EqEnv (scope Γ x y w) :=
  (h.next (ex (witnesses x y w))).next (witnesses x y w)

private theorem scopeMem (a : p ∈ Γ) (x y w : Fin n) :
    rename Fin.succ (rename Fin.succ p) ∈ scope Γ x y w :=
  .tail _ (List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem a)))

private theorem openOrdered (a : ordered x y w ∈ Γ)
    (b : Pf (scope Γ x y w) (rename Fin.succ (rename Fin.succ p)) d)
    (r : price p + 64 ≤ K) : Pf Γ p (d+96) := by
  have t : Pf Γ (ex (ex (witnesses x y w))) 0 := get a
  have k : Pf (ex (witnesses x y w) :: Γ.map (rename Fin.succ))
      (ex (witnesses x y w)) 0 := get List.mem_cons_self
  have r' : price (rename Fin.succ p) + 64 ≤ K := by rw [price,depth_rename]; exact r
  exact pad (t.exE (q:=p) (k.exE (q:=rename Fin.succ p) b (of_decide_eq_true rfl) r')
    (of_decide_eq_true rfl) r) (by omega)

private theorem partsOf {i j : Fin n} (a : support x y w i j ∈ Γ) :
    Parts Γ x y w i j := by
  have t : Pf Γ (andF (doubleton x x i) (andF (doubleton x y j) (doubleton i j w))) 0 :=
    get a
  have b := t.right (of_decide_eq_true rfl)
  exact ⟨pad (t.left (of_decide_eq_true rfl)) (by decide),
    b.left (of_decide_eq_true rfl), b.right (of_decide_eq_true rfl)⟩

theorem EqEnv.components (h : EqEnv Γ) (a : ordered x y w ∈ Γ) (b : ordered u v w ∈ Γ) :
    Pf Γ (andF (.eq x u) (.eq y v)) 472 := by
  let Δ := scope Γ x y w
  let Θ := scope Δ u.succ.succ v.succ.succ w.succ.succ
  have k : EqEnv Θ := scopeEnv (scopeEnv h x y w) u.succ.succ v.succ.succ w.succ.succ
  have left : Parts Θ x.succ.succ.succ.succ y.succ.succ.succ.succ
      w.succ.succ.succ.succ 3 2 :=
    partsOf (scopeMem (Γ:=Δ) (p:=witnesses x y w) List.mem_cons_self
      u.succ.succ v.succ.succ w.succ.succ)
  have right : Parts Θ u.succ.succ.succ.succ v.succ.succ.succ.succ
      w.succ.succ.succ.succ 1 0 := partsOf List.mem_cons_self
  have out := (left.first right k).andI (left.second right k) (of_decide_eq_true rfl)
  have i : ordered u.succ.succ v.succ.succ w.succ.succ ∈ Δ := scopeMem b x y w
  refine openOrdered (d:=376) a ?_ (of_decide_eq_true rfl)
  exact openOrdered (d:=280) i out (of_decide_eq_true rfl)

theorem EqEnv.injective (h : EqEnv Γ) (a : ordered x y w ∈ Γ) (b : ordered u v w ∈ Γ) :
    Pf Γ (.eq x u) 496 ∧ Pf Γ (.eq y v) 496 :=
  ⟨(h.components a b).left (of_decide_eq_true rfl),
    (h.components a b).right (of_decide_eq_true rfl)⟩

private theorem compareAt (s x y : Fin n) :
    rename (three s x y) (relationF (0 : Fin 3) 1 2) = relationF s x y :=
  renameRelation _ _ _ _

theorem EqEnv.decode (h : EqEnv Γ) (s : Fin n)
    (a : ordered x y w ∈ Γ) (b : ordered u v w ∈ Γ) :
    Pf Γ ((relationF s u v).imp (relationF s x y)) 5125 := by
  obtain ⟨ux,vy⟩ := h.injective b a
  have k : ∀ i, Pf Γ (.eq (three s u v i) (three s x y i)) 496 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    · exact pad (h.refl s) (by decide)
    · exact ux
    · exact vy
  have t := dep_relation (0 : Fin 3) 1 2
  have c := h.substitute (relationF (0 : Fin 3) 1 2) (t.trans (by decide))
    (three s u v) (three s x y) k
  rw [compareAt,compareAt] at c
  exact pad c (Nat.add_le_add_left (Nat.mul_le_mul_left 12 t) (496+69))

theorem decodeBound (a : Equality Ω) :
    Pf (base 6 Ω) ((ordered 1 2 3).imp ((ordered 4 5 3).imp
      ((relationF 0 4 5).imp (relationF 0 1 2)))) 5129 := by
  have h := ((a.atBase 6).push (ordered 1 2 3)).push (ordered 4 5 3)
  have t := h.decode (w:=3) (x:=1) (y:=2) (u:=4) (v:=5) 0
    (.tail _ List.mem_cons_self) List.mem_cons_self
  apply t.impI.impI.enlarge _ le_rfl
  have p : depth (ordered (1 : Fin 7) 2 3) ≤ 60 := by decide
  have q : depth (ordered (4 : Fin 7) 5 3) ≤ 60 := by decide
  have r := dep_relation (0 : Fin 7) 4 5
  have s := dep_relation (0 : Fin 7) 1 2
  simp only [price,depth,K]
  omega

theorem decode (a : Equality Ω) :
    Pf (base 6 Ω) ((ordered 1 2 3).imp ((ordered 4 5 3).imp
      ((relationF 0 4 5).imp (relationF 0 1 2)))) (2^230) :=
  pad (decodeBound a) (by decide)

def Composition (Ω : List (HF.Formula 1)) :=
  Pf (base 4 Ω) ((atHeight 0).imp ((relationF 0 1 2).imp
    ((relationF 0 2 2).imp ((relationF 0 2 3).imp (relationF 0 1 3))))) (2^230)

theorem rules (a : Equality Ω) (c : Composition Ω) : Rules Ω := ⟨decode a,c⟩

end Q5Bounds.Frontend.SetProof.Order
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeOrderDecode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFoundationPredicate
section



/-! # The ground induction instance for a restricted forcing test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and)
open Force (Pf K T B Site valid named edge tr N Laws ap pad get carry carryTr carryValid carryEdge comp)
open Atoms.EqLogic (eqAt memAt renEq renMem carryEq carryActive Expansion)
open Line.Ground (beforeF progressiveF inductionF invariantF)
variable {r n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {σ : Fin r → Fin n} {φ : HF.Formula (r+1)}
  {x y p q z b s : Fin n}

open private Line.Ground.depth_bound from Hub.ClassCost

abbrev F := 2^245 + 972
abbrev D := 2^252

/-- The quantified name must be live, while the right side of forced
equality may be any ground set. -/
def compareAt (w : Site n) (x p y : Fin n) (σ : Fin r → Fin n) (φ : HF.Formula (r+1)) :=
  (named w y).imp ((eqAt w p y x).imp (tr w p (Fin.cases y σ) φ))

def atCondition (w : Site n) (q x p : Fin n) (σ : Fin r → Fin n) (φ : HF.Formula (r+1)) :=
  (valid w p).imp ((edge w p q).imp
    (.all (compareAt (w.map Fin.succ) x.succ p.succ 0 (Fin.succ ∘ σ) φ)))

def claim (w : Site n) (q x : Fin n) (σ : Fin r → Fin n) (φ : HF.Formula (r+1)) :=
  HF.Formula.all (atCondition (w.map Fin.succ) q.succ x.succ 0 (Fin.succ ∘ σ) φ)

def childClaims (w : Site n) (q x : Fin n) (σ : Fin r → Fin n) (φ : HF.Formula (r+1)) :=
  let w' := (w.map Fin.succ).map Fin.succ
  HF.Formula.all (.all ((Atoms.EqLogic.active w' 0 1 x.succ.succ).imp
    (claim w' q.succ.succ 1 (Fin.succ ∘ Fin.succ ∘ σ) φ)))

def stepFormula (w : Site n) (q : Fin n) (σ : Fin r → Fin n) (φ : HF.Formula (r+1)) :=
  HF.Formula.all ((childClaims (w.map Fin.succ) q.succ 0 (Fin.succ ∘ σ) φ).imp
    (claim (w.map Fin.succ) q.succ 0 (Fin.succ ∘ σ) φ))

def total (w : Site n) (q : Fin n) (σ : Fin r → Fin n) (φ : HF.Formula (r+1)) :=
  HF.Formula.all (claim (w.map Fin.succ) q.succ 0 (Fin.succ ∘ σ) φ)

def ruleAt (w : Site n) (q : Fin n) (σ : Fin r → Fin n) (φ : HF.Formula (r+1)) :=
  (stepFormula w q σ φ).imp (total w q σ φ)

/-- Universally close the base condition of the induction, leaving the
site and the parameters of the invariant in the original slots. -/
def rule (w : Site n) (σ : Fin r → Fin n) (φ : HF.Formula (r+1)) :=
  HF.Formula.all (ruleAt (w.map Fin.succ) 0 (Fin.succ ∘ σ) φ)

theorem mapCases (f : Fin n → Fin m) (y : Fin n) (σ : Fin r → Fin n) :
    f ∘ Fin.cases y σ = Fin.cases (f y) (f ∘ σ) :=
  funext (Fin.cases rfl fun _ => rfl)

theorem renCompare (f : Fin n → Fin m) :
    rename f (compareAt w x p y σ φ) =
      compareAt (w.map f) (f x) (f p) (f y) (f ∘ σ) φ := by
  rw [compareAt,rename,rename,renEq,tr,Line.Ground.renameTranslate,mapCases]
  rfl

theorem renAtCondition (f : Fin n → Fin m) :
    rename f (atCondition w q x p σ φ) =
      atCondition (w.map f) (f q) (f x) (f p) (f ∘ σ) φ := by
  rw [atCondition,rename,rename,rename,renCompare]
  rfl

theorem renClaim (f : Fin n → Fin m) :
    rename f (claim w q x σ φ) = claim (w.map f) (f q) (f x) (f ∘ σ) φ := by
  rw [claim,rename,renAtCondition]
  rfl

theorem renChildren (f : Fin n → Fin m) :
    rename f (childClaims w q x σ φ) = childClaims (w.map f) (f q) (f x) (f ∘ σ) φ := by
  rw [childClaims,rename,rename,rename,renClaim]
  rfl

theorem renStep (f : Fin n → Fin m) :
    rename f (stepFormula w q σ φ) = stepFormula (w.map f) (f q) (f ∘ σ) φ := by
  rw [stepFormula,rename,rename,renChildren,renClaim]
  rfl

theorem renTotal (f : Fin n → Fin m) :
    rename f (total w q σ φ) = total (w.map f) (f q) (f ∘ σ) φ := by
  rw [total,rename,renClaim]
  rfl

theorem renRuleAt (f : Fin n → Fin m) :
    rename f (ruleAt w q σ φ) = ruleAt (w.map f) (f q) (f ∘ σ) φ := by
  rw [ruleAt,rename,renStep,renTotal]
  rfl

theorem carryChildren (i : Force.extend f Γ Δ) (h : Pf Γ (childClaims w q x σ φ) d) :
    Pf Δ (childClaims (w.map f) (f q) (f x) (f ∘ σ) φ) d := by
  rw [← renChildren]
  exact carry i h

theorem carryName (i : Force.extend f Γ Δ) (h : Pf Γ (named w y) d) :
    Pf Δ (named (w.map f) (f y)) d := carry i h

theorem claimDepth (w : Site n) (q x : Fin n) (σ : Fin r → Fin n) (h : depth φ ≤ F) :
    depth (claim w q x σ φ) ≤ 2^249 := by
  let w' := (w.map Fin.succ).map Fin.succ
  have a : depth (tr w' (Fin.succ (0 : Fin (n+1))) (Fin.cases 0 (Fin.succ ∘ Fin.succ ∘ σ)) φ) ≤ 86+4*depth φ :=
    Line.Ground.depth_bound ..
  have b := Atoms.EqLogic.eqDepth w' (Fin.succ (0 : Fin (n+1))) 0 x.succ.succ
  simp only [claim,atCondition,compareAt,depth,valid,named,Atoms.EqLogic.edgeDepth]
  dsimp only [w'] at a b
  unfold F at h
  omega

theorem childrenDepth (w : Site n) (q x : Fin n) (σ : Fin r → Fin n) (h : depth φ ≤ F) :
    depth (childClaims w q x σ φ) ≤ 2^249+3 := by
  let w' := (w.map Fin.succ).map Fin.succ
  have a := claimDepth w' q.succ.succ 1 (Fin.succ ∘ Fin.succ ∘ σ) h
  have b := Atoms.EqLogic.activeDepth w' 0 1 x.succ.succ
  dsimp only [w'] at a b
  simp only [childClaims,depth]
  omega

theorem stepDepth (w : Site n) (q : Fin n) (σ : Fin r → Fin n) (h : depth φ ≤ F) :
    depth (stepFormula w q σ φ) ≤ 2^249+5 := by
  have a := claimDepth (w.map Fin.succ) q.succ 0 (Fin.succ ∘ σ) h
  have b := childrenDepth (w.map Fin.succ) q.succ 0 (Fin.succ ∘ σ) h
  simp only [stepFormula,depth]
  omega

theorem totalDepth (w : Site n) (q : Fin n) (σ : Fin r → Fin n) (h : depth φ ≤ F) :
    depth (total w q σ φ) ≤ 2^249+1 :=
  Nat.succ_le_succ (claimDepth (w.map Fin.succ) q.succ 0 (Fin.succ ∘ σ) h)

theorem ruleDepth (w : Site n) (σ : Fin r → Fin n) (h : depth φ ≤ F) :
    depth (rule w σ φ) ≤ 2^249+7 := by
  have a := stepDepth (w.map Fin.succ) 0 (Fin.succ ∘ σ) h
  have b := totalDepth (w.map Fin.succ) 0 (Fin.succ ∘ σ) h
  simp only [rule,ruleAt,depth]
  omega

theorem specializeClaim (h : depth φ ≤ F) (c : Pf Γ (claim w q x σ φ) d)
    (v : Pf Γ (valid w p) e) (l : Pf Γ (edge w p q) e)
    (u : Pf Γ (named w y) e) (t : Pf Γ (eqAt w p y x) e) :
    Pf Γ (tr w p (Fin.cases y σ) φ) (max d e+8) := by
  have a := claimDepth w q x σ h
  have one := (c.allE p).enlarge (max_le le_rfl
    (show price (claim w q x σ φ) ≤ K by unfold price K; omega)) le_rfl
  rw [renAtCondition] at one
  have f := ap (ap one v) l
  have cap : price (.all (compareAt (w.map Fin.succ) x.succ p.succ 0 (Fin.succ ∘ σ) φ)) ≤ K := by
    have g : depth (tr (w.map Fin.succ) p.succ (Fin.cases 0 (Fin.succ ∘ σ)) φ) ≤
      86+4*depth φ := Line.Ground.depth_bound ..
    have b := Atoms.EqLogic.eqDepth (w.map Fin.succ) p.succ 0 x.succ
    simp only [price,compareAt,depth,named,K]
    unfold F at h
    omega
  have two := (f.allE y).enlarge (max_le le_rfl cap) le_rfl
  rw [renCompare] at two
  exact pad (ap (ap two u) t) (by omega)

theorem specializeChild (h : depth φ ≤ F) (c : Pf Γ (childClaims w q x σ φ) d)
    (a : Pf Γ (Atoms.EqLogic.active w p z x) e) :
    Pf Γ (claim w q z σ φ) (max d e+5) := by
  have b := childrenDepth w q x σ h
  have one := (c.allE z).enlarge (max_le le_rfl
    (show price (childClaims w q x σ φ) ≤ K by unfold price K; omega)) le_rfl
  rw [rename,rename,renClaim] at one
  have cap : price (.all ((Atoms.EqLogic.active (w.map Fin.succ) 0 z.succ x.succ).imp
      (claim (w.map Fin.succ) q.succ z.succ (Fin.succ ∘ σ) φ))) ≤ K := by
    have g := claimDepth (w.map Fin.succ) q.succ z.succ (Fin.succ ∘ σ) h
    have r := Atoms.EqLogic.activeDepth (w.map Fin.succ) 0 z.succ x.succ
    simp only [price,depth,K]
    omega
  have two := (one.allE p).enlarge (max_le le_rfl cap) le_rfl
  rw [rename,renClaim] at two
  exact pad (ap two a) (by omega)

theorem specializeTotal (h : depth φ ≤ F) (c : Pf Γ (total w q σ φ) d) (x : Fin n) :
    Pf Γ (claim w q x σ φ) (d+2) := by
  have b := totalDepth w q σ h
  have one := (c.allE x).enlarge (max_le le_rfl
    (show price (total w q σ φ) ≤ K by unfold price K; omega)) le_rfl
  rw [renClaim] at one
  exact one

theorem specializeRule (h : depth φ ≤ F) (c : Pf Γ (rule w σ φ) d) (q : Fin n) :
    Pf Γ (ruleAt w q σ φ) (d+2) := by
  have b := ruleDepth w σ h
  have one := (c.allE q).enlarge (max_le le_rfl
    (show price (rule w σ φ) ≤ K by unfold price K; omega)) le_rfl
  rw [renRuleAt] at one
  exact one

theorem renRule (f : Fin n → Fin m) :
    rename f (rule w σ φ) = rule (w.map f) (f ∘ σ) φ := by
  rw [rule,rename,renRuleAt]
  rfl

end Q5Bounds.Frontend.SetProof.Foundation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFoundationPredicate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFoundationEquality
section


/-! # The uses of forced equality in the induction step -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and)
open Force (Pf K T B Site valid named edge tr N Laws ap pad get carry carryTr carryValid carryEdge comp)
open Atoms.EqLogic (eqAt memAt renEq renMem carryEq carryActive Expansion)
open Line.Ground (beforeF progressiveF inductionF invariantF)
variable {r n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {σ : Fin r → Fin n} {φ : HF.Formula (r+1)}
  {x y p q z b s : Fin n}

open private Atoms.extension from Hub.CodeOwnerNames
open Atoms.EqLogic (equation renEquation)

structure Equalities (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  refl (p x : Fin n) : Pf Γ ((valid w p).imp (eqAt w p x x)) T
  trans (p x y z : Fin n) : Pf Γ ((valid w p).imp ((eqAt w p x y).imp
    ((eqAt w p y z).imp (eqAt w p x z)))) T

structure Data (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  order : Laws Γ w
  expand : Expansion Γ w
  equal : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    Equalities Δ (w.map f)

theorem Data.map (a : Data Γ w) (i : Force.extend f Γ Δ) : Data Δ (w.map f) where
  order := Force.Laws.map a.order i
  expand := Expansion.map a.expand i
  equal j := a.equal (comp i j)

theorem Data.here (a : Data Γ w) : Equalities Γ w :=
  a.equal (Atoms.EqLogic.keep fun _ i => i)

theorem Data.ofFixed {Ω : List (HF.Formula 1)}
    (laws : Force.Laws (Prepare.site :: raised Ω) ⟨1,2,3⟩) (e : Atoms.EqLaw Ω)
    (h : Pf (Atoms.context Ω) ((valid Atoms.site 0).imp (eqAt Atoms.site 0 2 2)) T)
    (t : Pf (Atoms.context Ω) ((valid Atoms.site 0).imp ((eqAt Atoms.site 0 1 2).imp
      ((eqAt Atoms.site 0 2 3).imp (eqAt Atoms.site 0 1 3)))) T) :
    Data (Prepare.site :: raised Ω) ⟨1,2,3⟩ := by
  refine ⟨laws,?_,?_⟩
  · intro m Δ f i p x y
    have a := carry (Atoms.extension i p p x y) e
    rw [renEquation] at a
    exact a
  · intro m Δ f i
    constructor
    · intro p x
      have a := carry (Atoms.extension i p p x x) h
      rw [rename,renEq] at a
      exact a
    · intro p x y z
      have a := carry (Atoms.extension i p x y z) t
      simp only [rename,renEq] at a
      exact a

theorem chain (a : Data Γ w)
    (vp : Pf Γ (valid w p) T) (vq : Pf Γ (valid w q) T) (vs : Pf Γ (valid w s) T)
    (sq : Pf Γ (edge w s q) d) (qp : Pf Γ (edge w q p) e) :
    Pf Γ (edge w s p) (max T (max d e) + 5) :=
  pad (ap (ap (ap (ap (ap ((Force.Laws.here a.order).trans p q s) vp) vq) vs) sq) qp) (by omega)

theorem descendEq (a : Data Γ w)
    (vp : Pf Γ (valid w p) 512) (vq : Pf Γ (valid w q) 512)
    (qp : Pf Γ (edge w q p) 512) (h : Pf Γ (eqAt w p x y) 512) :
    Pf Γ (eqAt w q x y) (T+4) :=
  pad (ap (ap (ap (ap ((Force.Laws.here a.order).down (.eq 0 1) p q (two x y)) vp) vq) qp) h)
    (by decide)

theorem combineEq (a : Data Γ w) (vp : Pf Γ (valid w p) 512)
    (h : Pf Γ (eqAt w p x y) (T+4)) (t : Pf Γ (eqAt w p y z) 512) :
    Pf Γ (eqAt w p x z) (T+6) :=
  pad (ap (ap (ap (a.here.trans p x y z) vp) h) t) (by decide)

/-- Only the first inclusion is used, at a composed lower edge. -/
theorem includeChild (a : Data Γ w)
    (vp : Pf Γ (valid w p) 512) (vq : Pf Γ (valid w q) 512)
    (qp : Pf Γ (edge w q p) d) (h : Pf Γ (eqAt w p x y) 512)
    (c : Pf Γ (Atoms.EqLogic.active w q z x) 512) :
    Pf Γ (memAt w q z y) (max T d + 7) := by
  have g := (Atoms.EqLogic.split a.expand vp h).1
  have mb : price (Atoms.EqLogic.included w p x y) ≤ K :=
    Atoms.Mem.cap (Atoms.EqLogic.inclDepth _ _ _ _) (by decide)
  have one := (g.allE q).enlarge (max_le le_rfl mb) le_rfl
  rw [rename,rename,Atoms.EqLogic.renChildren] at one
  have j := ap (ap one vq) qp
  have sb : price (Atoms.EqLogic.children w q x y) ≤ K :=
    Atoms.Mem.cap (Atoms.EqLogic.childDepth _ _ _ _) (by decide)
  have two := (j.allE z).enlarge (max_le le_rfl sb) le_rfl
  rw [rename,renMem] at two
  exact pad (ap two c) (by unfold T Atoms.EqLogic.H; omega)

end Q5Bounds.Frontend.SetProof.Foundation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFoundationEquality

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeVerifierSite
section





/-! # Reusing one paid input and one forcing site in all three deductions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force (Pf T valid progressSite)
open Atoms.EqLogic (eqAt)
variable {Ω : List (HF.Formula 1)}

/-- Extend a list of priced deductions by the five laws with closed input proofs. -/
def inputTheory (Ω : List (HF.Formula 1)) : List (HF.Formula 1) :=
  withEquality (closedAtInput (PureZFCore.sentence .pairing) :: Ω)

theorem Background.input (h : Background Ω) : Background (inputTheory Ω) :=
  (h.consClosed pairingAtSetup (by decide) (by decide)).withEquality

theorem inputEquality (Ω : List (HF.Formula 1)) : Order.Equality (inputTheory Ω) :=
  equalityAtInput _

theorem inputPairing (Ω : List (HF.Formula 1)) :
    closedAtInput (PureZFCore.sentence .pairing) ∈ inputTheory Ω :=
  .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

theorem inputKept {u : HF.Formula 1} (h : u ∈ Ω) : u ∈ inputTheory Ω :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))

abbrev atSite (Ω : List (HF.Formula 1)) := Prepare.site :: raised Ω

open private Atoms.extension from Hub.CodeOwnerNames

/-- The four fresh slots can all be filled with the same term when
only the order site needs to survive. -/
theorem orderAtSite
    (r : Pf (Atoms.context Ω) Atoms.reflexivity (2^238))
    (t : Pf (Atoms.context Ω) Atoms.transitivity (2^238)) :
    Force.Preorder (atSite Ω) progressSite :=
  (Force.order r t).map (Atoms.extension (Ω:=Ω) (Δ:=atSite Ω) (Atoms.EqLogic.keep fun _ i => i) 0 0 0 0)

/-- The additional equality inputs refer to the four fresh slots at
which the existing atomic forcing laws are stated. -/
structure EquationInputs (Ω : List (HF.Formula 1)) : Prop where
  refl : Pf (Atoms.context Ω) ((valid Atoms.site 0).imp (eqAt Atoms.site 0 2 2)) T
  trans : Pf (Atoms.context Ω) ((valid Atoms.site 0).imp ((eqAt Atoms.site 0 1 2).imp
    ((eqAt Atoms.site 0 2 3).imp (eqAt Atoms.site 0 1 3)))) T

structure SiteInfo (Ω : List (HF.Formula 1)) : Prop where
  order : Force.Preorder (atSite Ω) progressSite
  data : Foundation.Data (atSite Ω) progressSite

theorem siteFromInputs (c : Order.Composition (inputTheory Ω))
    (e : Atoms.EqLaw (inputTheory Ω)) (u : EquationInputs (inputTheory Ω)) :
    SiteInfo (inputTheory Ω) := by
  have p := inputPairing Ω
  have r := Order.refl p
  have t := Order.trans p (Order.rules (inputEquality Ω) c)
  have a := Atoms.ofFixedEquation r t e
  exact ⟨orderAtSite r t, Foundation.Data.ofFixed a.laws e u.refl u.trans⟩

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeVerifierSite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForceAtoms
section


/-! # Atomic premises for simultaneous substitution under forcing

The site, live slots and condition may be renamed together. No law of
substitution for a quantified formula is assumed. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename two)
open GraphKit (depth)
open Atoms.EqLogic
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t : Fin n} {f : Fin n → Fin m}
    {σ τ : Fin r → Fin n} {u : HF.Formula r}

structure CongruenceAt (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  refl {p x : Fin n} : Pf Γ (valid w p) (T+64) → Pf Γ (named w x) (T+64) →
    Pf Γ (eqAt w p x x) (2^248)
  symm {p x y : Fin n} : Pf Γ (valid w p) (T+64) →
    Pf Γ (named w x) (T+64) → Pf Γ (named w y) (T+64) →
    Pf Γ ((eqAt w p x y).imp (eqAt w p y x)) (2^248)
  trans {p x y z : Fin n} : Pf Γ (valid w p) (T+64) →
    Pf Γ (named w x) (T+64) → Pf Γ (named w y) (T+64) → Pf Γ (named w z) (T+64) →
    Pf Γ ((eqAt w p x y).imp ((eqAt w p y z).imp (eqAt w p x z))) (2^248)
  mem {p x y z t : Fin n} : Pf Γ (valid w p) (T+64) →
    Pf Γ (named w x) (T+64) → Pf Γ (named w y) (T+64) →
    Pf Γ (named w z) (T+64) → Pf Γ (named w t) (T+64) →
    Pf Γ ((eqAt w p x y).imp ((eqAt w p z t).imp
      ((memAt w p x z).imp (memAt w p y t)))) (2^248)

def Congruence (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    extend f Γ Δ → CongruenceAt Δ (w.map f)

theorem Congruence.map (eqs : Congruence Γ w) (i : extend f Γ Δ) :
    Congruence Δ (w.map f) := fun j => eqs (comp i j)

open private renameId from Hub.CodeSetBlock

theorem sameContext (Γ : List (HF.Formula n)) : extend id Γ Γ := by
  intro a ha
  rwa [renameId]

theorem addContext (Γ : List (HF.Formula n)) (a : HF.Formula n) :
    extend id Γ (a :: Γ) :=
  fun b hb => .tail _ (sameContext Γ b hb)

theorem Congruence.here (eqs : Congruence Γ w) : CongruenceAt Γ w :=
  eqs (sameContext Γ)

theorem Congruence.refl (eqs : Congruence Γ w) (v : Pf Γ (valid w t) (T+64))
    (a : Pf Γ (named w x) (T+64)) : Pf Γ (eqAt w t x x) (2^248) :=
  eqs.here.refl v a

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForceAtoms

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeChainBefore
section



/-! # The two extra levels of membership in a name's child code -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation.Chain
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K T Site valid edge ap pad get carry carryValid carryEdge comp)
open Line.Ground (beforeF progressiveF inductionF)
open private Line.rename_and Line.rename_comp from Hub.ClassCost
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t : Fin n} {f : Fin n → Fin m}
    {σ : Fin r → Fin n} {u : HF.Formula (r+1)}

def box (u : HF.Formula (r+1)) := andF u (beforeF u)

def eval (u : HF.Formula (r+1)) (σ : Fin r → Fin n) (x : Fin n) :=
  rename (Fin.cases x σ) u

theorem mapEval (f : Fin n → Fin m) :
    rename f (eval u σ x) = eval u (f ∘ σ) (f x) := by
  rw [eval,eval,Line.rename_comp]
  congr 1
  exact funext (Fin.cases rfl fun _ => rfl)

theorem carryEval (i : Force.extend f Γ Δ) (a : Pf Γ (eval u σ x) d) :
    Pf Δ (eval u (f ∘ σ) (f x)) d := by
  rw [← mapEval]
  exact carry i a

theorem boxDepth (u : HF.Formula (r+1)) : depth (box u) ≤ depth u + 6 := by
  simp only [box,beforeF,depth_and,depth,depth_rename]
  omega

theorem evalDepth : depth (eval u σ x) = depth u := depth_rename _ _

theorem evalBefore (u : HF.Formula (r+1)) (σ : Fin r → Fin n) (x : Fin n) :
    eval (beforeF u) σ x = .all (.imp (.mem 0 x.succ) (eval u (Fin.succ ∘ σ) 0)) := by
  rw [eval,beforeF,rename,rename,rename,Line.rename_comp]
  exact congrArg (fun s => HF.Formula.all (.imp (.mem 0 x.succ) (rename s u)))
    (funext (Fin.cases rfl fun _ => rfl))

private theorem beforeRoom (a : depth u ≤ 2^251) (σ : Fin r → Fin n) (x : Fin n) :
    price (eval (beforeF u) σ x) ≤ K := by
  rw [price,evalDepth]
  simp only [beforeF,depth,depth_rename,K]
  omega

theorem atMember (a : depth u ≤ 2^251) (b : Pf Γ (eval (beforeF u) σ x) d)
    (m : Pf Γ (.mem y x) e) : Pf Γ (eval u σ y) (max d e+3) := by
  have k := beforeRoom a σ x
  rw [evalBefore] at b k
  have t := (b.allE y).enlarge (max_le le_rfl k) le_rfl
  rw [rename,mapEval,show atSlot y ∘ (Fin.succ ∘ σ) = σ from rfl] at t
  exact pad (ap t m) (by omega)

theorem allMembers (a : depth u ≤ 2^251)
    (b : Pf (.mem 0 x.succ :: Γ.map (rename Fin.succ)) (eval u (Fin.succ ∘ σ) 0) d) :
    Pf Γ (eval (beforeF u) σ x) (d+6) := by
  have k := beforeRoom a σ x
  rw [evalBefore] at k ⊢
  apply b.impI.allI.enlarge _ le_rfl
  simp only [price,depth] at k ⊢
  omega

theorem splitBox (a : depth u ≤ 2^251) (b : Pf Γ (eval (box u) σ x) d) :
    Pf Γ (eval u σ x) (d+24) ∧ Pf Γ (eval (beforeF u) σ x) (d+24) := by
  have k : price (eval (box u) σ x) ≤ K := by
    have j := boxDepth u
    rw [price,evalDepth]; unfold K; omega
  rw [eval,box,Line.rename_and] at b k
  exact ⟨b.left k, b.right k⟩

theorem joinBox (a : depth u ≤ 2^251) (b : Pf Γ (eval u σ x) d)
    (c : Pf Γ (eval (beforeF u) σ x) e) :
    Pf Γ (eval (box u) σ x) (max d e + 24) := by
  have k : price (eval (box u) σ x) ≤ K := by
    have j := boxDepth u
    rw [price,evalDepth]; unfold K; omega
  rw [eval,box,Line.rename_and] at k ⊢
  exact b.andI c k

theorem trim (a : depth u ≤ 2^251) (b : depth (box u) ≤ 2^251)
    (c : Pf Γ (eval (beforeF (box u)) σ x) d) : Pf Γ (eval (beforeF u) σ x) (d+33) := by
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=.mem 0 x.succ)
  exact allMembers a (pad (splitBox a (atMember b (carryEval i c)
    (get (d:=0) List.mem_cons_self))).1 (by omega))

theorem atThree (a : depth u ≤ 2^250)
    (c : Pf Γ (eval (beforeF (box (box u))) σ x) 0)
    (m : Pf Γ (.mem z y) 80) (l : Pf Γ (.mem y t) 80) (g : Pf Γ (.mem t x) 80) :
    Pf Γ (eval u σ z) 160 := by
  have u₁ := boxDepth u
  have u₂ := boxDepth (box u)
  have b := (splitBox (by omega) (atMember (by omega) c g)).2
  have v := (splitBox (by omega) (atMember (by omega) b l)).2
  exact pad (atMember (by omega) v m) (by decide)

end Q5Bounds.Frontend.SetProof.Foundation.Chain
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeChainBefore
