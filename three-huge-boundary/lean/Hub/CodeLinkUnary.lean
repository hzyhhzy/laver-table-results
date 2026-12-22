import Hub.CodeLinkAcceptBase
import Hub.CodeForcedFinish
import Hub.CodeRootPairOrder
import Hub.CodeSetBlock

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkUnary
section


/-! # One pure set-language setup sequent with the original input -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Line (read)
open Line.Ground (old)
open VonNeumannArithmetic (ex)
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private actual from Hub.CodeLinkAcceptBase

private theorem block {F : Ctx} (n : Nat) {a b : Form (ScopeTransfer.slots n ++ F)}
    {i : Nat} (c : Convert a b i) : Convert (guardedEx F n a) (guardedEx F n b) (i+n) := by
  induction n generalizing i with
  | zero => exact c
  | succ n ih =>
    have h := ih c.binder
    rw [show i+1+n = i+(n+1) by omega] at h
    exact h

private def extendFields {F : Ctx} {n : Nat} (v : Fin n → Raw F) : Fin (n+1) → Raw (.raw :: F) :=
  Fin.cases top (old ∘ v)

private theorem readEx {F : Ctx} {n : Nat} (p : HF.Formula (n+1)) (v : Fin n → Raw F) :
    read (ex p) v = quantified (read p (extendFields v)) :=
  congrArg (fun w : Form F => w.imp .falsum) (Line.Ground.readAll (.imp p .bot) v)

def input : Fin 1 → Raw base := fun _ => name (.there (.there .here))

private theorem actual_eq : extendFields (extendFields (extendFields (extendFields (extendFields (extendFields (extendFields (extendFields (extendFields (extendFields (extendFields (input))))))))))) = actual := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · unfold actual args
    rw [Fin.snoc_last]
    rfl
  · unfold actual args
    rw [Fin.snoc_castSucc]
    repeat' first | exact Fin.elim0 i | refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i
    all_goals rfl

private theorem shape (p : HF.Formula 12) :
    read (ex (ex (ex (ex (ex (ex (ex (ex (ex (ex (ex p))))))))))) input =
      guardedEx base 11 (read p actual) := by
  simp only [readEx,actual_eq]
  rfl

def goal := read requestF input

theorem decode : Convert goal witnesses 21 := by
  unfold goal requestF
  rw [shape]
  exact block (F:=base) 11 fieldsAgree

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkUnary

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkGoal
section


/-! # The price of the setup conversion for the shared decoder -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open RawAccessibleNames (guard)
open Source (Deduction)
open private memAt edgeAt inside lawAt from Hub.CodeLinkAcceptBase

private theorem thin {p q : Form Env} (a b i j s t c : Form Env)
    (hp : p = bare a b i j s t c)
    (hq : q = full a b i j s t c (guard (field 0)) (guard (field 8))
      (guard (field 9)) (guard (field 10))) (bound : formulaRank q ≤ 2^255) :
    formulaRank p ≤ 2^255 := by
  subst p q
  exact bareRank bound

theorem testsAt_rank : formulaRank testsAt ≤ 2^255 :=
  thin (memAt (η 0) (η 1)) edgeAt (inside 8) (inside 9) (inside 10)
    lawAt (check Line.acceptable) rfl rfl (packetRank255 cap255)

private theorem bound (a b : Form base) (u : Form Env)
    (e : b = guardedEx base 11 u) (c : Convert a b 21) (h : formulaRank u ≤ 2^255) :
    formulaRank a + 16 ≤ 2^256 := by
  have w : formulaRank b ≤ 2^255 + 88 := by
    rw [e]
    exact (ranks (F:=base) 11 u).1.trans (Nat.add_le_add_right (max_le (by decide) h) _)
  exact (Nat.add_le_add_right (c.upper.trans (Nat.add_le_add_right w _)) _).trans (by decide)

theorem goal_rank : formulaRank goal + 16 ≤ 2^256 :=
  bound goal witnesses testsAt rfl decode testsAt_rank

/-- The conversion from the pure formula uses 21 logical nodes, ten
conjunctions and eleven existential binders. The final cut costs one. -/
theorem fromGoal (producer : Deduction start goal (2^256) (2^256-253)) :
    Deduction start (request Line.acceptable (laws (attached links))) (2^256) (2^256) :=
  toRequest ((decode.run goal_rank producer).enlarge le_rfl (by decide))

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkGoal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeWitnessBlock
section


/-! # Using a block of guarded set witnesses

The first slot is the most recently opened name. Each slot has a
guard reference in the open context. A proof in that context may use
all the witnesses, provided the final conclusion belongs to the old
context. Closing each slot costs at most 24 levels of height.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open RawAccessibleNames (guard)
open Source (Deduction)
open ScopeTransfer (slots slot)
open Proof
open private guarded liftRef from Hub.CodeLinkAcceptBase
open private cap_guard oppose Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.finish from Hub.CodeRootPairOrder
open private one from Hub.CodeRootPairOrder

variable {F : Ctx} {Γ : Assumptions F} {k d e : Nat}

def witness (F : Ctx) (n : Nat) (i : Fin n) : Raw (slots n ++ F) :=
  .fvar (GraphKit.before F (slot n i))

def guardRef (Γ : Assumptions F) (n : Nat) (i : Fin n) :
    Ref (guardedScope Γ n) (guard (witness F n i)) :=
  guarded Γ n i

/-- The body of the existential is the newest assumption. The guards
of the individual witnesses remain available below it. -/
theorem guardAt (Γ : Assumptions F) (n : Nat) (p : Form (slots n ++ F)) (i : Fin n) :
    Deduction (p :: guardedScope Γ n) (guard (witness F n i)) 0 0 :=
  .hyp (.there (guardRef Γ n i))

def blockRef {q : Form F} (r : Ref Γ q) : (n : Nat) →
    Ref (guardedScope Γ n) (Telescope.lift q (slots n))
  | 0 => r
  | n+1 => .there (liftRef (blockRef r n))

/-- A previously derived fact can be lifted over all the fresh names
and guards without repeating its derivation. -/
theorem liftInto {q : Form F} (h : Deduction Γ q k d) (n : Nat) :
    Deduction (guardedScope Γ n) (Telescope.lift q (slots n)) k (d+2*n) := by
  induction n with
  | zero => exact h.enlarge le_rfl (by omega)
  | succ n ih =>
    exact ((ih.lift .raw).weaken (guard top)).enlarge le_rfl (by omega)

/-- Transform the open body using any of its guards, then bind the
result with ordinary raw existential quantifiers. -/
theorem moveGuarded (n : Nat) (p q : Form (slots n ++ F))
    (low : 64 + 8*n ≤ k) (hp : formulaRank p + 20 + 8*n ≤ k)
    (hq : formulaRank q + 20 + 8*n ≤ k)
    (body : (∀ i, Deduction (p :: guardedScope Γ n) (guard (witness F n i)) 0 0) →
      Deduction (p :: guardedScope Γ n) q k d) :
    Deduction (guardedEx F n p :: Γ) (Telescope.witnesses F (slots n) q) k (d+24*n) :=
  moveBlock n p q low hp hq (body (guardAt Γ n p))

private theorem discharge {p : Form (.raw :: F)} {q : Form F}
    (hp : formulaRank p + 20 ≤ k) (hq : formulaRank q + 20 ≤ k) (low : 50 ≤ k)
    (body : Deduction (p :: guard top :: liftHyps .raw Γ) (q.weakenFree Kind.raw) k d) :
    Deduction (quantified p :: Γ) q k (d+24) := by
  let no := (q.weakenFree Kind.raw).neg
  have y := (((body.intro.intro.weaken no).weaken (guard top)).weaken p).mp
      (Deduction.hyp (.there .here)) |>.mp (Deduction.hyp .here)
  have z := oppose y (.there (.there .here))
  have n := Deduction.allI (s := Kind.raw) (Γ := q.neg :: Γ) z.intro.intro
  apply (Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.finish n).enlarge
  · simp only [formulaRank_weaken,formulaRank_all,formulaRank,cap_guard]
    omega
  · simp only [Nat.zero_max]; omega

/-- Eliminate the guarded block directly. The conclusion is lifted only
inside the open body and never binds a witness. -/
theorem closeBlock (n : Nat) (p : Form (slots n ++ F)) (q : Form F)
    (low : 64 + 8*n ≤ k) (hp : formulaRank p + 20 + 8*n ≤ k)
    (hq : formulaRank q + 20 ≤ k)
    (body : Deduction (p :: guardedScope Γ n) (Telescope.lift q (slots n)) k d) :
    Deduction (guardedEx F n p :: Γ) q k (d+24*n) := by
  induction n generalizing d with
  | zero => exact body.enlarge le_rfl (by omega)
  | succ n ih =>
    change Form (.raw :: (slots n ++ F)) at p
    change formulaRank p + 20 + 8*(n+1) ≤ k at hp
    have small : formulaRank (Telescope.lift q (slots n)) + 20 ≤ k := by
      rw [Telescope.rank_lift]
      exact hq
    have inner := discharge (Γ := guardedScope Γ n) (p := p)
      (by omega) small (by omega) body
    have rank := one (p := p)
    exact (ih (quantified p) (by omega) (by omega) inner).enlarge le_rfl (by omega)

/-- Cut a proof of the guarded existential against its open body. -/
theorem useBlock (n : Nat) (p : Form (slots n ++ F)) (q : Form F)
    (low : 64 + 8*n ≤ k) (hp : formulaRank p + 20 + 8*n ≤ k)
    (hq : formulaRank q + 20 ≤ k)
    (producer : Deduction Γ (guardedEx F n p) k e)
    (body : Deduction (p :: guardedScope Γ n) (Telescope.lift q (slots n)) k d) :
    Deduction Γ q k (max e (d+24*n+1)+1) := by
  apply (producer.cut (closeBlock n p q low hp hq body)).enlarge _ le_rfl
  have bound := (ranks n p).1
  rw [formulaRank]
  omega

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeWitnessBlock

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkKeep
section


/-! # Keeping all eleven guards in the setup packet

The guarded existential block already supplies the order, name carrier,
and first four verifier names as hereditary objects. Keep their guards
next to the original links before closing the block.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open RawAccessibleNames (guard)
open Source (Deduction)
open Line.Ground (atNames inductionF invariantF readout)
open private Paid Paid.proj Paid.pair Paid.first Paid.proof
  from Hub.CodeLinkAcceptBase
open private memAt edgeAt inside applyBlock from Hub.CodeLinkAcceptBase
open private ForcedFinish.pairCap from Hub.CodeRootPairOrder

def fieldGuards : Form Env :=
  (guard (field 1)).conj <| (guard (field 2)).conj <| (guard (field 3)).conj <|
  (guard (field 4)).conj <| (guard (field 5)).conj <| (guard (field 6)).conj
    (guard (field 7))

def kept : Form Env := links.conj fieldGuards

private theorem guardsRank : formulaRank fieldGuards = 11 := rfl

private theorem joinRank (p q u : Form Env) (e : u = p.conj q)
    (h : formulaRank p + 2 ≤ 2^255) (hq : formulaRank q = 11) :
    formulaRank u + 2 ≤ 2^255 := by
  subst u
  exact ForcedFinish.pairCap h (by rw [hq]; decide)

private theorem kept255 : formulaRank kept + 2 ≤ 2^255 :=
  joinRank links fieldGuards kept rfl cap255 guardsRank

theorem keptRank : formulaRank kept + 2 ≤ 2^256 := kept255.trans (by decide)

private theorem keepFields (p : Form Env) :
    Paid (p :: guardedScope start 11) fieldGuards (2^255+4) 7 := by
  have one (i : Fin 11) : Paid (p :: guardedScope start 11) (guard (field i)) (2^255+4) 0 :=
    Paid.first (.there (guardRef start 11 i)) (by change 11 + 4 ≤ 2^255+4; decide)
  exact Paid.pair (one 1) (Paid.pair (one 2) (Paid.pair (one 3) (Paid.pair (one 4)
    (Paid.pair (one 5) (Paid.pair (one 6) (one 7))))))

/-- Assemble the new packet directly from the projections of the bare
tests. This leaves the eleven-binder elimination cost unchanged. -/
private theorem retain {F : Ctx} {Γ : Assumptions F}
    {a b i j s t o l c u v w y g : Form F} {k : Nat}
    (U : Ref Γ u) (V : Ref Γ v) (W : Ref Γ w) (Y : Ref Γ y)
    (h : formulaRank (full a b i j s (t.conj (o.conj l)) c u v w y) ≤ k)
    (extra : Paid (bare a b i j s (t.conj (o.conj l)) c :: Γ) g (k+4) 7) :
    Deduction (bare a b i j s (t.conj (o.conj l)) c :: Γ)
      (full a b i j s (t.conj (o.conj (l.conj g))) c u v w y) (k+4) 24 := by
  let p := bare a b i j s (t.conj (o.conj l)) c
  have P : Paid (p :: Γ) p (k+4) 0 :=
    Paid.first .here (Nat.add_le_add_right (bareRank h) _)
  simp only [full,formulaRank,max_le_iff] at h
  have A := Paid.first (Ref.there (q := p) U) (Nat.add_le_add_right h.1.1 4)
  have B := Paid.first (Ref.there (q := p) V) (Nat.add_le_add_right h.2.1.1.1 4)
  have C := Paid.first (Ref.there (q := p) W) (Nat.add_le_add_right h.2.1.2.1.1 4)
  have D := Paid.first (Ref.there (q := p) Y) (Nat.add_le_add_right h.2.1.2.2.1.1 4)
  obtain ⟨a',p₂⟩ := Paid.proj P
  obtain ⟨b',p₃⟩ := Paid.proj p₂
  obtain ⟨i',p₄⟩ := Paid.proj p₃
  obtain ⟨j',p₅⟩ := Paid.proj p₄
  obtain ⟨s',p₆⟩ := Paid.proj p₅
  obtain ⟨facts,c'⟩ := Paid.proj p₆
  obtain ⟨ind,rest⟩ := Paid.proj facts
  obtain ⟨out,link⟩ := Paid.proj rest
  have t' := Paid.pair ind (Paid.pair out (Paid.pair link extra))
  have law := Paid.pair (Paid.pair B i') (Paid.pair (Paid.pair C j') (Paid.pair (Paid.pair D s') t'))
  have h' := Paid.pair (Paid.pair A (Paid.pair a' b')) (Paid.pair law c')
  exact (Paid.proof h').enlarge le_rfl (by decide)

private theorem installKept (a b i j s t o l c p q r : Form Env)
    (hp : p = bare a b i j s (t.conj (o.conj l)) c)
    (hq : q = full a b i j s (t.conj (o.conj l)) c (guard (field 0))
      (guard (field 8)) (guard (field 9)) (guard (field 10)))
    (hr : r = full a b i j s (t.conj (o.conj (l.conj fieldGuards))) c (guard (field 0))
      (guard (field 8)) (guard (field 9)) (guard (field 10)))
    (old : formulaRank q ≤ 2^255) (cap : formulaRank r ≤ 2^255) :
    Deduction (guardedEx base 11 p :: start) (Telescope.witnesses base fields r) (2^256) 288 := by
  subst p q r
  have body := retain (guardRef start 11 0) (guardRef start 11 8)
    (guardRef start 11 9) (guardRef start 11 10) old (keepFields _)
  have room {n : Nat} (h : n ≤ 2^255) : n + 20 + 8*11 ≤ 2^256 := by omega
  exact moveBlock 11 _ _ (by decide) (room (bareRank old)) (room cap)
    (body.enlarge (by decide) le_rfl)

theorem keepGoal (producer : Deduction start goal (2^256) (2^256-253)) :
    Deduction start (request Line.acceptable (laws (attached kept))) (2^256) (2^256) :=
  applyBlock testsAt_rank (packetRank255 kept255)
    ((decode.run goal_rank producer).enlarge le_rfl (by decide))
    (installKept (memAt (η 0) (η 1)) edgeAt (inside 8) (inside 9) (inside 10)
      (atNames (inductionF (invariantF Line.acceptable)) fixed) (atNames readout η)
      links (check Line.acceptable) testsAt (packet Line.acceptable (laws (attached links)))
      (packet Line.acceptable (laws (attached kept))) rfl rfl rfl
      (packetRank255 cap255) (packetRank255 kept255))

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkKeep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetReplay
section


/-! # Interpreting a free proof context in the hereditary quotient -/
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open SetArithmetic (rename)
open GraphKit (depth)
open CodeInduction (top)
open CodeInduction.Line (read)
open CodeInduction.Line.Ground (old)
open Source (Deduction)
open RawAccessibleNames (guard)
variable {n m k d h : Nat} {F : Ctx} {Γ : Assumptions F}
  {Δ : List (HF.Formula n)} {p q : HF.Formula n}
open CodeInduction
open private Line.Ground.shiftRead from Hub.CodeForcedFinish
open private Line.Gen.wkGuard from Hub.CodeForcedFinish
open private Line.Ground.specialiseAt from Q5Bounds.Q5.Lower.Frontend.CodeForceMP
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private Line.read_imp from Hub.ClassCost

variable {ρ : Fin n → Raw F} {r e : Nat}

structure Supply (Γ : Assumptions F) (ρ : Fin n → Raw F)
    (Δ : List (HF.Formula n)) (k h : Nat) : Prop where
  live (i : Fin n) : Deduction Γ (guard (ρ i)) k h
  facts (u : HF.Formula n) : u ∈ Δ → Deduction Γ (read u ρ) k h

theorem Supply.assume (a : Supply Γ ρ Δ k h) (u : HF.Formula n) :
    Supply (read u ρ :: Γ) ρ (u :: Δ) k (h+1) := by
  refine ⟨fun i => (a.live i).weaken _,?_⟩
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact (Deduction.hyp .here).enlarge (Nat.zero_le _) (Nat.zero_le _)
  · exact (a.facts v hv).weaken _

theorem Supply.subst {Δ : List (HF.Formula m)} (σ : Fin m → Fin n)
    (a : Supply Γ ρ (Δ.map (rename σ)) k h) : Supply Γ (ρ ∘ σ) Δ k h := by
  refine ⟨fun i => a.live (σ i), fun u hu => ?_⟩
  rw [← Line.read_rename]
  exact a.facts _ (List.mem_map_of_mem hu)

theorem Supply.bind (a : Supply Γ ρ Δ k h) :
    Supply (guard top :: liftHyps .raw Γ) (Fin.cases top (old ∘ ρ))
      (Δ.map (rename Fin.succ)) k (h+2) := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (Deduction.hyp .here).enlarge (Nat.zero_le _) (Nat.zero_le _)
    · have t := (a.live j).lift Kind.raw
      rw [Line.Gen.wkGuard] at t
      exact t.weaken _
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    rw [Line.read_rename]
    have t := (a.facts v hv).lift Kind.raw
    rw [Line.Ground.shiftRead] at t
    exact t.weaken _

private theorem classicalStep {a : Form F}
    (room : formulaRank a + 6 ≤ k)
    (p : Deduction Γ ((a.imp .falsum).imp .falsum) k d) :
    Deduction Γ a k (d+8) := by
  obtain ⟨t,r,l⟩ := p
  let z : Proof (a.neg :: Γ) (a.imp .falsum) :=
    .intro (.contradiction (.hyp .here) (.hyp (.there .here)))
  refine ⟨.byContradiction ((t.weaken _).mp z),?_,?_⟩
  · simp only [z,Proof.byContradiction,Proof.falseE,Proof.rank,Proof.rank_contradiction,formulaRank]
    omega
  · simp only [z,Proof.byContradiction,Proof.falseE,Proof.height,Proof.height_contradiction]
    omega

theorem readPrice (p : HF.Formula n) (ρ : Fin n → Raw F) :
    formulaRank (read p ρ) + 6 ≤ price p :=
  (Nat.add_le_add_right (Line.read_rank p ρ) 6).trans (by unfold price; omega)

/-- Compile a checked set proof under *any* assignment of hereditary
representatives, paying for the supplied facts just once on a branch. -/
theorem Deriv.transport (a : Deriv Δ p r d) (room : r ≤ k)
    (s : Supply Γ ρ Δ k h) :
    Deduction Γ (read p ρ) k (h+d) := by
  induction a generalizing F Γ h with
  | hyp i => exact s.facts _ i
  | @impI n Δ u v r e a ih =>
    have b := (ih ((max_le_iff.mp room).1) (s.assume u)).intro
    have w := (readPrice (.imp u v) ρ).trans ((max_le_iff.mp room).2)
    rw [Line.read_imp] at w ⊢
    exact b.enlarge (by omega) (by omega)
  | mp f x ih jh =>
    have b := ih ((max_le_iff.mp room).1) s
    rw [Line.read_imp] at b
    exact (b.mp (jh ((max_le_iff.mp room).2) s)).enlarge (by omega) (by omega)
  | classical a ih =>
    have b := ih ((max_le_iff.mp room).1) s
    rw [Line.read_imp,Line.read_imp] at b
    exact (classicalStep ((readPrice _ ρ).trans ((max_le_iff.mp room).2)) b).enlarge
      le_rfl (by omega)
  | @allI n Δ p r e a ih =>
    have b := (ih ((max_le_iff.mp room).1) s.bind).intro.allI
    have w := (readPrice (.all p) ρ).trans ((max_le_iff.mp room).2)
    rw [Line.Ground.readAll] at w ⊢
    rw [Proof.formulaRank_all] at w
    exact b.enlarge (by omega) (by omega)
  | @allE n Δ p r e a i ih =>
    have w := (readPrice (.all p) ρ).trans ((max_le_iff.mp room).2)
    have l := (s.live i).enlarge le_rfl (Nat.le_add_right h e)
    have b := Line.Ground.specialiseAt p ρ (ρ i) (ih ((max_le_iff.mp room).1) s) l
    rw [Line.read_rename,show ρ ∘ atSlot i = Fin.cases (ρ i) ρ from
      funext (Fin.cases rfl fun _ => rfl)]
    exact b.enlarge (by omega) (by omega)
  | subst a σ ih =>
    rw [Line.read_rename]
    exact ih room (Supply.subst σ s)
  | weaken a incl ih =>
    exact ih room ⟨s.live, fun u hu => s.facts _ (incl _ hu)⟩
  | enlarge a rk ht ih =>
    exact (ih (rk.trans room) s).enlarge le_rfl (Nat.add_le_add_left ht h)

end Q5Bounds.Frontend.SetProof
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetReplay

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetFields
section





noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open CodeInduction CodeInduction.ForcedFinish
open CodeInduction.Line (read)
open SetArithmetic (rename two two_map)
open private ForcedFinish.Fact ForcedFinish.Fact.mk ForcedFinish.Fact.parts ForcedFinish.Fact.proof
  ForcedFinish.covers from Hub.CodeRootPairOrder
open private ForcedFinish.price_attached from Hub.CodeRootPairOrder
open private ForcedFinish.condRank from Hub.CodeForcedFinish
open private Calibrate.carryGuard from Hub.CodeRootPairOrder

abbrev atFields := Link.args field (name z)
abbrev afterSetup := localΓ Line.acceptable (laws (attached Link.kept))

/-- Data used by both the progress lemma and the readout lemma. -/
def common : List (HF.Formula 12) :=
  [Link.dataF, rename (two 0 1) (.mem 0 1), rename (two 8 3) (.mem 0 1),
    rename (two 9 3) (.mem 0 1), rename (two 10 3) (.mem 0 1)]

variable {Γ : Assumptions Env}

private theorem splitFact {p q : Form Env} {d : Nat}
    (h : ForcedFinish.Fact Γ (p.conj q) (2^256) d) :
    ForcedFinish.Fact Γ p (2^256) (d+1) ∧ ForcedFinish.Fact Γ q (2^256) (d+1) :=
  ForcedFinish.Fact.parts h

private theorem takeFact {p : Form Env} {d : Nat}
    (h : ForcedFinish.Fact Γ p (2^256) d) (inc : d ≤ 12) : Deduction Γ p (2^256) 12 :=
  (ForcedFinish.Fact.proof h).enlarge le_rfl inc

private theorem paidLaw {B : HF.Formula 1} {links : Form Env}
    (hl : Ref Γ (certificate B links)) (bound : Line.Ground.allCost B + 1 ≤ 2^256)
    (cap : formulaRank links + 2 ≤ 2^256) :
    ForcedFinish.Fact Γ (certificate B links) (2^256) 0 :=
  ForcedFinish.Fact.mk ((Deduction.hyp hl).enlarge (Nat.zero_le _) le_rfl)
    (certificate_rank (by decide) bound cap)

private theorem paidKept {links : Form Env} (hl : Ref Γ (laws (attached links)))
    (cap : formulaRank links + 2 ≤ 2^256) :
    ForcedFinish.Fact Γ (laws (attached links)) (2^256) 0 :=
  paidLaw (B := Line.acceptable) hl (ForcedFinish.covers Line.acceptable_depth)
    (ForcedFinish.price_attached cap)

private theorem paidCond (hc : Ref Γ condition) : ForcedFinish.Fact Γ condition (2^256) 0 :=
    ForcedFinish.Fact.mk ((Deduction.hyp hc).enlarge (Nat.zero_le _) le_rfl)
      ((Nat.add_le_add_right ForcedFinish.condRank 2).trans (by decide +kernel))

private theorem givenGuards (hc : Ref Γ condition) (hl : Ref Γ (laws (attached Link.kept))) :
    (∀ i, Deduction Γ (guard (field i)) (2^256) 12) := by
  have h := paidKept hl Link.keptRank
  have c := paidCond hc
  have g₀ := (splitFact c).1
  have i := (splitFact h).1
  have t := (splitFact h).2
  have a := (splitFact t).1
  have t := (splitFact t).2
  have s := (splitFact t).1
  have t := (splitFact t).2
  have gs := (splitFact (splitFact (splitFact t).2).2).2
  have g₁ := (splitFact gs).1
  have gs := (splitFact gs).2
  have g₂ := (splitFact gs).1
  have gs := (splitFact gs).2
  have g₃ := (splitFact gs).1
  have gs := (splitFact gs).2
  have g₄ := (splitFact gs).1
  have gs := (splitFact gs).2
  have g₅ := (splitFact gs).1
  have gs := (splitFact gs).2
  have g₆ := (splitFact gs).1
  have g₇ := (splitFact gs).2
  intro j
  repeat' first | exact Fin.elim0 j | refine Fin.cases ?_ ?_ j <;> clear j <;> try intro j
  · exact takeFact g₀ (by decide)
  · exact takeFact g₁ (by decide)
  · exact takeFact g₂ (by decide)
  · exact takeFact g₃ (by decide)
  · exact takeFact g₄ (by decide)
  · exact takeFact g₅ (by decide)
  · exact takeFact g₆ (by decide)
  · exact takeFact g₇ (by decide)
  · exact takeFact (splitFact i).1 (by decide)
  · exact takeFact (splitFact a).1 (by decide)
  · exact takeFact (splitFact s).1 (by decide)

private theorem givenFacts (hc : Ref Γ condition) (hl : Ref Γ (laws (attached Link.kept))) :
    (∀ u ∈ common, Deduction Γ (read u atFields) (2^256) 12) := by
  have h := paidKept hl Link.keptRank
  have c := paidCond hc
  have mem := (splitFact c).2
  have i := (splitFact h).1
  have t := (splitFact h).2
  have a := (splitFact t).1
  have t := (splitFact t).2
  have s := (splitFact t).1
  have t := (splitFact t).2
  have l := (splitFact (splitFact (splitFact t).2).2).1
  intro u hu
  simp only [common,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact takeFact (splitFact (splitFact l).2).2 (by decide)
  all_goals rw [Line.read_rename,two_map]
  · exact takeFact (splitFact mem).1 (by decide)
  · exact takeFact (splitFact i).2 (by decide)
  · exact takeFact (splitFact a).2 (by decide)
  · exact takeFact (splitFact s).2 (by decide)

private theorem givenFields (hc : Ref Γ condition) (hl : Ref Γ (laws (attached Link.kept))) :
    (∀ i, Deduction Γ (guard (field i)) (2^256) 12) ∧
    (∀ u ∈ common, Deduction Γ (read u atFields) (2^256) 12) := by
  exact ⟨givenGuards hc hl, givenFacts hc hl⟩

private theorem withInput (hc : Ref Γ condition) (hl : Ref Γ (laws (attached Link.kept)))
    (hz : Ref Γ (guard (name z))) : Supply Γ atFields common (2^256) 12 := by
  obtain ⟨gs,facts⟩ := givenFields hc hl
  refine ⟨fun j => ?_,facts⟩
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [atFields,Link.args,Fin.snoc_last]
    exact (Deduction.hyp hz).enlarge (Nat.zero_le _) (by decide)
  · rw [atFields,Link.args,Fin.snoc_castSucc]
    exact gs i

theorem atSetup : Supply afterSetup atFields common (2^256) 12 := by
  have g : Ref (Telescope.extend start fields) (guard (name z)) :=
    Calibrate.carryGuard fields _ Link.Accept.valid
  exact withInput (.there (.there .here)) (.there .here) (.there (.there (.there (.there g))))

theorem atReadout : Supply (returned Link.kept) atFields common (2^256) 12 :=
  withInput (.there (.there (.there (.there .here)))) (.there (.there (.there .here)))
    (Calibrate.inputGuard _)

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetFields

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkAcceptReject
section


/-! # Using a rejection certificate at the two fresh raw witnesses

The arithmetic interpretation must supply a numerical limit. Its other
two arguments are both the original input, as required by the exclusion
in the initial verifier context. -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open private Numeric.shift from Hub.CodeChild
open private CodeChecks.rank_absent CodeChecks.test from Q5Bounds.Q5.Lower.Frontend.CodeChecks

abbrev params : Ctx := [.raw,.raw,.num,.num]
abbrev scope := params ++ Uniform.inputScope
def σ : Actual Uniform.inputScope scope :=
  VariableSubstitution.of_renaming (GraphKit.after params)

def certificate : Form scope := .existsE .num (CodeChecks.searchIn MatrixEval.reject σ)

private theorem liftShape (p : MatrixEval.P) :
    Telescope.lift (CodeChecks.absent p) params =
    (Formula.existsE (σ:=language) Kind.num (CodeChecks.searchIn p σ)).neg := by
  rw [Answer.afterLift]
  change ((Formula.existsE (σ:=language) Kind.num (CodeChecks.test p)).neg.substituteFree σ) = _
  simp only [Formula.substituteFree,Substitution.free_map,Formula.substitute,
    Formula.substituteMapped,VariableSubstitution.liftBound_boundId,CodeChecks.searchIn]

theorem absent : Nonempty (Ref branch certificate.neg) := by
  let p := CodeChecks.absent MatrixEval.reject
  let ref : Ref CodeChecks.opened p :=
    .there (.there (.there (.there (.there (.there (.there .here))))))
  let q : Ref start (Telescope.lift p [.num,.num]) :=
    .there (Numeric.shift .num (Numeric.shift .num ref))
  have a : Ref (step start v) (Telescope.lift p [.raw,.num,.num]) :=
    .there (.there (Numeric.shift .raw q))
  have b : Ref branch (Telescope.lift p params) :=
    .there (.there (.there (Numeric.shift .raw a)))
  rw [show Telescope.lift p params = certificate.neg from liftShape _] at b
  exact ⟨b⟩

private theorem price : formulaRank certificate.neg ≤ 43 := by
  rw [← show Telescope.lift (CodeChecks.absent MatrixEval.reject) params = certificate.neg
    from liftShape _,Telescope.rank_lift]
  exact (CodeChecks.rank_absent _).trans (Nat.add_le_add_right MatrixEval.reject_depth.le 1)

private theorem oppose {F : Ctx} {Γ : Assumptions F} {p : Form F}
    (small : formulaRank p.neg ≤ 43) (h : Ref Γ p.neg)
    (u : Deduction Γ p (2^254) (2^254-4)) :
    Deduction Γ .falsum (2^254) (2^254) := by
  obtain ⟨t,r,d⟩ := u
  refine ⟨.contradiction t (.hyp h),?_,?_⟩
  · simp only [Proof.rank_contradiction,Proof.rank,formulaRank] at small ⊢
    omega
  · simp only [Proof.height_contradiction,Proof.height]
    omega

theorem viaCertificate
    (step : Deduction inductionScope belongs 65536 65536)
    (bad : Deduction branch certificate (2^254) (2^254-4)) :
    Deduction start (Line.read Line.acceptable v) (2^254) (2^254+30) :=
  absent.elim fun h => acceptable (numberAtInput step) (oppose price h bad)

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkAcceptReject

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkApply
section



/-! # Separating the forcing construction from the numerical input check -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize
open SetArithmetic (Holds)
open private Line.read_imp from Hub.ClassCost

/-- The input occurs once as a free variable in the sense of arity.
No occurrence is an external code numeral. -/
def construction : HF.Formula 1 := .imp Line.acceptable requestF

theorem applyConstruction
    (producer : Deduction start (Line.read construction input) (2^256) (2^256-254))
    (step : Deduction Accept.inductionScope Accept.belongs 65536 65536)
    (reject : Deduction Accept.branch Accept.certificate (2^254) (2^254-4)) :
    Deduction start goal (2^256) (2^256-253) := by
  rw [construction,Line.read_imp] at producer
  exact (producer.mp (Accept.viaCertificate step reject)).enlarge (by decide) (by decide)

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkApply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalTransfer
section


/-! # Applying extensionality to a member of the inductive set -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open Line (read read_rank read_ambient)
open Line.Ground (old)
open VonNeumannArithmetic (andF ex empty successor)
open GraphKit (ambient depth)
open RawMemberRepresentative (quotientMember)
open private Line.Ground.specialiseAt from Q5Bounds.Q5.Lower.Frontend.CodeForceMP
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Hub.CodeForcedFinish
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
variable {F : Ctx} {Γ : Assumptions F} {d k n : Nat}

def transferF : HF.Formula 0 :=
  .all (.all (.all (.imp (.mem 0 2) (.imp (.all (andF
    (.imp (.mem 0 1) (.mem 0 2)) (.imp (.mem 0 2) (.mem 0 1)))) (.mem 1 2)))))

def transfer (F : Ctx) : Form F := ambient transferF Fin.elim0

namespace Natural

def iffAt (p q : Form F) := both (p.imp q) (q.imp p)

def every (p : Form (.raw :: F)) : Form F := ((guard top).imp p).forallFreeTop Kind.raw

def contains (x : Raw F) := quotientMember top (old x)

def same (x y : Raw F) := every (iffAt (contains x) (contains y))

theorem ambientCost (a : HF.Formula n) (w : Fin n → Raw F) :
    formulaRank (ambient a w) ≤ 18 + 4*depth a := by
  rw [← read_ambient]
  exact read_rank _ _

theorem specialise (a : HF.Formula (n+1)) (w : Fin n → Raw F) (x : Raw F)
    (small : depth (.all a) ≤ 256)
    (u : Deduction Γ (ambient (.all a) w) 32768 d)
    (v : Deduction Γ (guard x) 32768 d) :
    Deduction Γ (ambient a (Fin.cases x w)) 32768 (d+2) := by
  rw [← read_ambient] at u ⊢
  apply (Line.Ground.specialiseAt a w x u v).enlarge _ le_rfl
  have r := read_rank (.all a) w
  omega

theorem shift (s : Kind) (a : HF.Formula n) (w : Fin n → Raw F) :
    (ambient a w).weakenFree s = ambient a (fun i => (w i).weakenFree s) := by
  rw [Line.Gen.wk,Source.Forcing.Realize.Critical.Local.substAmbient]
  exact congrArg (ambient a) (funext fun i => Line.Gen.wkTerm s (w i))

theorem shiftTransfer (s : Kind) : (transfer F).weakenFree s = transfer (s :: F) := by
  rw [transfer,shift]
  exact congrArg (ambient transferF) (funext fun i => i.elim0)

theorem move {a x y : Raw F}
    (u : Deduction Γ (transfer F) 32768 d)
    (ga : Deduction Γ (guard a) 32768 d)
    (gx : Deduction Γ (guard x) 32768 d)
    (gy : Deduction Γ (guard y) 32768 d)
    (mem : Deduction Γ (quotientMember x a) 32768 d)
    (eq : Deduction Γ (same x y) 32768 d) :
    Deduction Γ (quotientMember y a) 32768 (d+8) := by
  unfold transfer transferF at u
  have p := specialise _ _ a (by decide) u ga
  have q := specialise _ _ y (by decide) p (gy.enlarge le_rfl (by omega))
  have r := specialise _ _ x (by decide) q (gx.enlarge le_rfl (by omega))
  change Deduction Γ ((quotientMember x a).imp ((same x y).imp
    (quotientMember y a))) _ _ at r
  exact ((r.mp mem).mp eq).enlarge (by decide) (by omega)

theorem memPrice (x y : Raw F) : formulaRank (quotientMember x y) ≤ 18 :=
  ambientCost (n:=2) (.mem 0 1) (SetArithmetic.two x y)

end Natural

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalTransfer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalMatch
section


/-! # Empty sets and successors have uniquely determined members -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open Line (read read_rank read_ambient)
open Line.Ground (old)
open VonNeumannArithmetic (andF ex empty successor)
open GraphKit (ambient depth)
open RawMemberRepresentative (quotientMember)
open private Convert.get from Hub.CodeRootPairOrder
namespace Natural
variable {F : Ctx} {Γ : Assumptions F} {d k n : Nat}

variable {p q w : Form F}

private theorem join (hp : formulaRank p ≤ 200) (hq : formulaRank q ≤ 200)
    (u : Deduction Γ p 32768 d) (v : Deduction Γ q 32768 d) :
    Deduction Γ (both p q) 32768 (d+5) := by
  have h : Deduction (p.imp (q.imp .falsum) :: Γ) (p.imp (q.imp .falsum)) 0 0 := .hyp .here
  apply (((h.mp (u.weaken _)).mp (v.weaken _)).intro).enlarge
  · simp only [formulaRank]; omega
  · omega

private theorem chain (hp : formulaRank p ≤ 100) (hq : formulaRank q ≤ 100)
    (u : Deduction Γ (p.imp w) 32768 d) (v : Deduction Γ (w.imp q) 32768 d) :
    Deduction Γ (p.imp q) 32768 (d+4) := by
  apply ((v.weaken _ |>.mp ((u.weaken _).mp (.hyp .here))).intro).enlarge
  · simp only [formulaRank]; omega
  · omega

private theorem vacuous (hp : formulaRank p ≤ 100) (hq : formulaRank q ≤ 100)
    (u : Deduction Γ (p.imp .falsum) 32768 d) :
    Deduction Γ (p.imp q) 32768 (d+4) := by
  obtain ⟨x,r,h⟩ := u
  refine ⟨.intro (Proof.falseE ((x.weaken p).mp (.hyp .here))),?_,?_⟩
  · simp only [Proof.falseE,Proof.rank,formulaRank]; omega
  · simp only [Proof.falseE,Proof.height]; omega

def test : Option (Form F) → Form F → Form F
  | none, a => a.imp .falsum
  | some b, a => iffAt a b

private theorem sameTest {δ : Option (Form F)}
    (hp : formulaRank p ≤ 100) (hq : formulaRank q ≤ 100)
    (rp : formulaRank (test δ p) ≤ 200) (rq : formulaRank (test δ q) ≤ 200)
    (x : Deduction Γ (test δ p) 32768 d) (y : Deduction Γ (test δ q) 32768 d) :
    Deduction Γ (iffAt p q) 32768 (d+17) := by
  apply join (d:=d+12) (by rw [formulaRank]; omega) (by rw [formulaRank]; omega)
  · cases δ with
    | none => exact (vacuous hp hq x).enlarge le_rfl (by omega)
    | some b =>
      exact chain hp hq
        (Convert.get (p:=p.imp b) (q:=b.imp p) (by exact (Nat.add_le_add_right rp _).trans (by decide)) x).1
        (Convert.get (p:=q.imp b) (q:=b.imp q) (by exact (Nat.add_le_add_right rq _).trans (by decide)) y).2
  · cases δ with
    | none => exact (vacuous hq hp y).enlarge le_rfl (by omega)
    | some b =>
      exact chain hq hp
        (Convert.get (p:=q.imp b) (q:=b.imp q) (by exact (Nat.add_le_add_right rq _).trans (by decide)) y).1
        (Convert.get (p:=p.imp b) (q:=b.imp p) (by exact (Nat.add_le_add_right rp _).trans (by decide)) x).2

private theorem here {a : Form (.raw :: F)} (r : formulaRank a ≤ 200)
    (u : Deduction Γ (every a) 32768 d) :
    Deduction (guard top :: liftHyps .raw Γ) a 32768 (d+4) := by
  obtain ⟨x,h,s⟩ := u
  let b := (guard top).imp a
  have e : Deduction (liftHyps .raw Γ) b 32768 (d+2) := by
    refine ⟨Proof.allEHere (p:=b) (x.lift .raw),?_,?_⟩
    · erw [Proof.rank_allEHere,Proof.rank_lift]
      simp only [b,formulaRank,rank_guard]; omega
    · erw [Proof.height_allEHere,Proof.height_lift]; omega
  exact ((e.weaken _).mp (.hyp .here)).enlarge (by decide) (by omega)

theorem matching {x y : Raw F} (δ : Option (Form (.raw :: F)))
    (rx : formulaRank (test δ (contains x)) ≤ 200)
    (ry : formulaRank (test δ (contains y)) ≤ 200)
    (u : Deduction Γ (every (test δ (contains x))) 32768 d)
    (v : Deduction Γ (every (test δ (contains y))) 32768 d) :
    Deduction Γ (same x y) 32768 (d+23) := by
  have p : formulaRank (contains x) ≤ 100 := (memPrice ..).trans (by decide)
  have q : formulaRank (contains y) ≤ 100 := (memPrice ..).trans (by decide)
  have w := sameTest p q rx ry (here rx u) (here ry v)
  apply w.intro.allI.enlarge
  · simp only [formulaRank,rank_guard,iffAt,both]; omega
  · omega

end Natural

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalMatch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalWitness
section


/-! # Eliminating a guarded witness into a membership proof -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open Line (read read_rank read_ambient)
open Line.Ground (old)
open VonNeumannArithmetic (andF ex empty successor)
open GraphKit (ambient depth)
open RawMemberRepresentative (quotientMember)
open private Convert.get from Hub.CodeRootPairOrder
namespace Natural
variable {F : Ctx} {Γ : Assumptions F} {d k n : Nat}

open private Accept.openPair from Q5Bounds.Q5.Lower.Frontend.CodeLinkAccept

private theorem lifted {a b g : Form (.raw :: F)} {q : Form F}
    (ra : formulaRank a ≤ 512) (rb : formulaRank b ≤ 512)
    (rg : formulaRank g ≤ 512) (rq : formulaRank q ≤ 512)
    (h : Deduction (b :: a :: g :: liftHyps .raw Γ) (q.weakenFree Kind.raw) 32768 d) :
    Deduction (b :: a :: g :: liftHyps .raw (q.neg :: Γ)) .falsum 32768 (d+12) := by
  let Δ := b :: a :: g :: liftHyps .raw (q.neg :: Γ)
  have u : Deduction Δ (g.imp (a.imp (b.imp (q.weakenFree Kind.raw)))) _ _ :=
    ((((h.intro.intro.intro.weaken _).weaken g).weaken a).weaken b)
  have p := ((u.mp (.hyp (.there (.there .here)))).mp (.hyp (.there .here))).mp (.hyp .here)
  obtain ⟨t,tr,th⟩ := p
  refine ⟨.contradiction t (.hyp (.there (.there (.there .here)))),?_,?_⟩
  · simp only [Proof.rank_contradiction,Proof.rank,formulaRank,Proof.formulaRank_weaken] at tr ⊢
    omega
  · simp only [Proof.height_contradiction,Proof.height]; omega

theorem deliver {a b : Form (.raw :: F)} {q : Form F}
    (ra : formulaRank a ≤ 512) (rb : formulaRank b ≤ 512) (rq : formulaRank q ≤ 512)
    (p : Deduction Γ (pick a b) 32768 d)
    (h : Deduction (b :: bind Γ a) (q.weakenFree Kind.raw) 32768 d) :
    Deduction Γ q 32768 (d+32) := by
  have r : formulaRank (pick a b) ≤ 32760 := by
    simp only [pick,quantified,both,Proof.formulaRank_all,formulaRank,rank_guard]
    omega
  have no := lifted ra rb (show formulaRank (guard (F:=.raw :: F) top) ≤ 512 from by
    rw [rank_guard]; decide) rq h
  have e := (p.weaken q.neg).cut (Accept.openPair (r.trans (by decide)) no)
  obtain ⟨t,tr,th⟩ := e
  refine ⟨.byContradiction t,?_,?_⟩
  · simp only [Proof.byContradiction,Proof.falseE,Proof.rank,formulaRank] at tr ⊢
    omega
  · simp only [Proof.byContradiction,Proof.falseE,Proof.height]; omega

open private Line.Gen.wkGuard Line.Gen.wk Line.Gen.wkTerm from Hub.CodeForcedFinish

def criterion (δ : Option (Raw F)) : Option (Form (.raw :: F)) :=
  δ.map (fun x => ((contains x).imp .falsum).imp
    (RawEventualHeredity.nameEquality top (old x)))

def shape (δ : Option (Raw F)) (x : Raw F) :=
  every (test (criterion δ) (contains x))

theorem shapeCost (δ : Option (Raw F)) (x : Raw F) :
    formulaRank (test (criterion δ) (contains x)) ≤ 200 := by
  have m : formulaRank (contains x) ≤ 18 := memPrice ..
  cases δ with
  | none =>
    change formulaRank ((contains x).imp .falsum) ≤ 200
    rw [formulaRank,formulaRank]; omega
  | some z =>
    have l : formulaRank (contains z) ≤ 18 := memPrice ..
    have e : formulaRank (RawEventualHeredity.nameEquality top (old z)) ≤ 18 := by
      have u := ambientCost (.eq 0 1) (SetArithmetic.two top (old z))
      exact u
    simp only [criterion,Option.map,test,iffAt,both,formulaRank]
    omega

theorem shiftShape (δ : Option (Raw F)) (x : Raw F) :
    (shape δ x).weakenFree Kind.raw = shape (δ.map old) (old x) := by
  cases δ with
  | none => exact shift .raw (empty 0) (fun _ : Fin 1 => x)
  | some z => exact shift .raw (successor 0 1) (SetArithmetic.two z x)

private theorem shiftMem (x y : Raw F) :
    (quotientMember x y).weakenFree Kind.raw = quotientMember (old x) (old y) :=
  by
    rw [Line.Gen.wk,subst_quotientMember]
    exact congrArg₂ quotientMember (Line.Gen.wkTerm _ x) (Line.Gen.wkTerm _ y)

def provided (δ : Option (Raw F)) (a : Raw F) :=
  pick (shape (δ.map old) top) (contains a)

theorem useWitness {δ : Option (Raw F)} {a y : Raw F}
    (t : Deduction Γ (transfer F) 32768 d)
    (ga : Deduction Γ (guard a) 32768 d)
    (gy : Deduction Γ (guard y) 32768 d)
    (u : Deduction Γ (provided δ a) 32768 d)
    (v : Deduction Γ (shape δ y) 32768 d) :
    Deduction Γ (quotientMember y a) 32768 (d+72) := by
  let c := shape (δ.map old) top
  let Δ := contains a :: bind Γ c
  have lift {p : Form F} (h : Deduction Γ p 32768 d) :
      Deduction Δ (p.weakenFree Kind.raw) 32768 (d+4) :=
    (((h.lift .raw).weaken _).weaken _).weaken _
  have r : formulaRank c ≤ 512 := by
    have z := shapeCost (δ.map old) (top : Raw (.raw :: F))
    simp only [c,shape,every,Proof.formulaRank_all,formulaRank,rank_guard]; omega
  apply deliver (a:=c) (b:=contains a) (d:=d+40) r
    ((memPrice ..).trans (by decide)) ((memPrice ..).trans (by decide))
    (u.enlarge le_rfl (by omega))
  rw [shiftMem]
  have tv := lift t
  have av := lift ga
  have yv := lift gy
  have sv := lift v
  rw [shiftTransfer] at tv
  rw [Line.Gen.wkGuard] at av yv
  rw [shiftShape] at sv
  have eq := matching (Γ:=Δ) (criterion (δ.map old))
    (x:=top) (y:=old y) (shapeCost ..) (shapeCost ..)
    ((Deduction.hyp (.there .here)).enlarge (Nat.zero_le _) (Nat.zero_le _)) sv
  exact (move (a:=old a) (x:=top) (y:=old y)
    (tv.enlarge le_rfl (show d+4 ≤ d+27 by omega))
    (av.enlarge le_rfl (by omega))
    ((Deduction.hyp (.there (.there .here))).enlarge (Nat.zero_le _) (Nat.zero_le _))
    (yv.enlarge le_rfl (by omega))
    ((Deduction.hyp .here).enlarge (Nat.zero_le _) (Nat.zero_le _)) eq).enlarge le_rfl (by omega)

end Natural

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalWitness

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalCases
section




/-! # Separating zero from a genuine predecessor in the induction step -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open Line (read read_rank read_ambient)
open Line.Ground (old)
open VonNeumannArithmetic (andF ex empty successor)
open GraphKit (ambient depth)
open RawMemberRepresentative (quotientMember)
open private Line.Ground.specialiseAt from Q5Bounds.Q5.Lower.Frontend.CodeForceMP
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Hub.CodeForcedFinish
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
variable {F : Ctx} {Γ : Assumptions F} {d k n : Nat}

open private Root.hasPred Root.predecessor from Hub.CodeSetBlock
open private Root.sym Root.Eqn from Hub.CodeSetBlock
open private Numeric.shift from Hub.CodeChild
open Root (zero succ)
open RawEventualStage (numeralLaw)

open private Convert.get from Hub.CodeRootPairOrder
namespace Natural
abbrev I := Kind.num :: Kind.raw :: base
abbrev J := Kind.num :: I
abbrev A : Raw I := .fvar (.there .here)
abbrev B : Raw J := .fvar (.there (.there .here))
abbrev zeroCase := Formula.equal (number (F:=I) .here) zero :: inductionScope
abbrev current : Variable J Kind.num := .there .here
abbrev nextCase := Formula.equal (number current) (succ (number .here)) ::
    liftHyps .num (Root.hasPred .here :: inductionScope)

def inductionLaw : Ref inductionScope (numeralLaw _) :=
  .there (.there (Numeric.shift .num (.there (.there (Numeric.shift .raw law)))))

def previousLaw : Ref nextCase (numeralLaw _) :=
  .there (Numeric.shift .num (.there inductionLaw))

def previousGuard : Ref nextCase (guard (name current)) :=
  .there (Numeric.shift .num (.there (.there .here)))

private theorem prevEq :
    Root.Eqn nextCase (succ (number .here)) (number current) 2 :=
  Root.sym ((Deduction.hyp .here).enlarge (by decide) le_rfl : Root.Eqn nextCase (number current) (succ (number .here)) 0)

theorem smaller : Deduction nextCase (numLess (number .here) (number current)) 32 10 := by
  let p := (numLess (number (F:=Kind.num::J) (.there .here)) top).abstractFreeTop
  have m : Deduction nextCase (p.instantiateTop (succ (number .here))) 8 8 := Root.ltSucc (number (F:=J) .here)
  apply (prevEq.eqSubstBound p m).enlarge <;> decide +kernel

theorem smallGuard : Deduction nextCase (guard (name .here)) 512 512 := by
  apply (cutDown .here current previousLaw previousGuard smaller).enlarge <;> exact of_decide_eq_true rfl

private theorem belongsPrice : formulaRank belongs ≤ 64 :=
  (Line.read_rank _ _).trans (by decide)

private theorem ordinary : belongs = quotientMember (name .here) A := by
  rw [belongs,read_ambient]; rfl

theorem prior : Deduction nextCase (quotientMember (name .here) B) 512 512 := by
  let p : Form J := (numLess top (number current)).imp (Numeric.keep .num belongs)
  have t : Ref (Root.hasPred .here :: inductionScope) (p.forallFreeTop Kind.num) := .there .here
  let Δ := Root.hasPred .here :: inductionScope
  have use : Deduction (liftHyps .num Δ) p 512 2 := by
    let u : Proof Δ (p.forallFreeTop Kind.num) := .hyp t
    refine ⟨Proof.allEHere (p:=p) (u.lift .num),?_,?_⟩
    · rw [Proof.rank_allEHere,Proof.rank_lift]
      have ur : u.rank = 0 := rfl
      have r := belongsPrice
      rw [show formulaRank p = max 0 (formulaRank (Numeric.keep .num belongs) + 1) + 1 from rfl,
        Numeric.keep_rank]
      omega
    · rw [Proof.height_allEHere,Proof.height_lift]
      exact le_rfl
  have r : Numeric.keep .num belongs = quotientMember (name .here) B := by
    rw [ordinary,Numeric.keep]
    let ρ : VariableRenaming I J := VariableRenaming.lift (VariableRenaming.weaken Kind.num)
    let σ : Actual I J := fun i => .fvar (ρ i)
    have move : (quotientMember (name .here) A).renameFree ρ =
        inst (quotientMember (name .here) A) σ :=
      (@Formula.substituteMapped_of_renaming language [] I J (@ρ)
        (quotientMember (name (F:=I) .here) A)).symm
    rw [move,subst_quotientMember]
    rfl
  rw [← r]
  let c := Formula.equal (number current) (succ (number (F:=J) .here))
  have a : Deduction nextCase p 512 3 := use.weaken c
  apply (a.mp smaller).enlarge <;> decide

private theorem transport (a : Variable F Kind.raw) (x y : Root.Num F)
    (e : Root.Eqn Γ x y 2) (h : Deduction Γ (quotientMember (nu x) (.fvar a)) 32768 32768) :
    Deduction Γ (quotientMember (nu y) (.fvar a)) 32768 32770 := by
  let p := quotientMember (name (F:=Kind.num::F) .here) (.fvar (.there a))
  have eq (u : Root.Num F) : p.instantiateFreeTop u = quotientMember (nu u) (.fvar a) :=
    subst_quotientMember _ _ (VariableSubstitution.instantiateFreeTop u)
  rw [← eq y]
  rw [← eq x] at h
  obtain ⟨a',ar,ah⟩ := e
  obtain ⟨b,br,bh⟩ := h
  refine ⟨a'.eqSubst p b,?_,?_⟩
  · rw [Proof.rank_eqSubst]
    have z : formulaRank p ≤ 18 := memPrice _ _
    omega
  · rw [Proof.height_eqSubst]; omega

private theorem fromZero (h : Deduction zeroCase (quotientMember (nu zero) A) 32768 32768) :
    Deduction zeroCase belongs 32768 32770 := by
  have e : Root.Eqn zeroCase (number .here) zero 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  rw [ordinary]
  exact transport (.there .here) _ _ (Root.sym e) h

private theorem fromNext
    (h : Deduction nextCase (quotientMember (nu (succ (number .here))) B) 32768 32768) :
    Deduction nextCase (belongs.weakenFree Kind.num) 32768 32770 := by
  rw [belongs,read_ambient,Natural.shift]
  exact transport (.there (.there .here)) _ _ prevEq h

theorem split
    (u : Deduction zeroCase (quotientMember (nu zero) A) 32768 32768)
    (v : Deduction nextCase (quotientMember (nu (succ (number .here))) B) 32768 32768) :
    Deduction inductionScope belongs 65536 65536 := by
  let c := Formula.equal (number current) (succ (number (F:=J) .here))
  have s : Deduction (Root.hasPred .here :: inductionScope) belongs 32768 32774 := by
    apply (Deduction.exE (b:=c) (q:=belongs) (.hyp .here) (fromNext v)).enlarge
    · have r := belongsPrice
      have l : formulaRank c = 0 := rfl
      omega
    · decide
  obtain ⟨p,pr,ph⟩ := Root.predecessor (Γ:=inductionScope) .here
  obtain ⟨a,ar,ah⟩ := fromZero u
  obtain ⟨b,br,bh⟩ := s
  refine ⟨p.orE a b,?_,?_⟩
  · simp only [Proof.orE,Proof.rank]
    have r := belongsPrice
    have l : formulaRank (Root.hasPred (F:=I) .here) = 0 := rfl
    simp only [formulaRank,l]
    omega
  · simp only [Proof.orE,Proof.height]; omega

def closedF : HF.Formula 1 :=
  .all (.imp (.mem 0 1) (ex (andF (successor 1 0) (.mem 0 2))))

def closed (a : Raw F) := ambient closedF (fun _ => a)
def full (a : Raw F) := both (provided none a) (closed a)

private theorem facts : Deduction inductionScope (full A) 32768 8 := by
  have h : Deduction classScope (Line.read (LaverWA0.VonNeumannArithmetic.inductiveSet 0) (push v)) 0 0 :=
    .hyp .here
  rw [read_ambient] at h
  have p := h.lift .num
  rw [Natural.shift] at p
  exact ((p.weaken _).weaken _).enlarge (by decide) (by decide)

private theorem fullRank : formulaRank (full A) + 16 ≤ 32768 := by
  have e := ambientCost (LaverWA0.VonNeumannArithmetic.inductiveSet 0) (fun _ : Fin 1 => A)
  exact (Nat.add_le_add_right e 16).trans (by decide +kernel)

private theorem startZero : Deduction zeroCase (provided none A) 32768 20 := by
  have r := fullRank
  have u := (Convert.get (p:=provided none A) (q:=closed A) r facts).1
  exact (u.weaken _).enlarge le_rfl (by decide)

private theorem startNext : Deduction nextCase (provided (some (name .here)) B) 32768 600 := by
  have r := fullRank
  have u := (Convert.get (p:=provided none A) (q:=closed A) r facts).2
  have a := (u.weaken (Root.hasPred .here)).lift .num
  rw [closed,Natural.shift] at a
  have c : Deduction nextCase (closed B) 32768 512 :=
    (a.weaken _).enlarge le_rfl (by decide)
  unfold closed closedF at c
  have y := specialise _ _ (name .here) (by decide +kernel) c (smallGuard.enlarge (by decide) le_rfl)
  change Deduction nextCase ((quotientMember (name .here) B).imp
    (provided (some (name .here)) B)) _ _ at y
  exact (y.mp prior).enlarge (by decide) (by decide)

private theorem keepTransfer (t : Deduction start (transfer base) 16384 16384) :
    Deduction inductionScope (transfer I) 32768 16400 := by
  have u := t.lift .raw
  rw [shiftTransfer] at u
  have v : Deduction classScope (transfer _) 16384 16387 :=
    (u.weaken _).weaken _
  have w := v.lift .num
  rw [shiftTransfer] at w
  exact ((w.weaken _).weaken _).enlarge (by decide) (by decide)

def zeroProperty := Line.read (empty 0) (fun _ : Fin 1 => (nu zero : Raw I))
def successorProperty := Line.read (successor 0 1)
    (SetArithmetic.two (name (F:=J) .here) (nu (succ (number .here))))

private theorem zeroHit (e : Deduction zeroCase zeroProperty 8192 8192)
    (t : Deduction inductionScope (transfer I) 32768 16400) :
    Deduction zeroCase (quotientMember (nu zero) A) 32768 32768 := by
  have N : Ref zeroCase (numeralLaw _) := .there inductionLaw
  have g : Ref zeroCase (guard A) :=
    .there (.there (.there (Numeric.shift .num (.there .here))))
  rw [zeroProperty,read_ambient] at e
  apply (useWitness (δ:=none) (a:=A) (y:=nu zero)
    ((t.weaken _).enlarge le_rfl (show 16401 ≤ 18000 by decide))
    ((Deduction.hyp g).enlarge (by decide) (by decide))
    ((Calibrate.guard_zero N).enlarge (by decide) (by decide +kernel))
    (startZero.enlarge le_rfl (by decide))
    (e.enlarge (by decide) (by decide))).enlarge le_rfl (by decide)

private theorem nextHit (e : Deduction nextCase successorProperty 8192 8192)
    (t : Deduction inductionScope (transfer I) 32768 16400) :
    Deduction nextCase (quotientMember (nu (succ (number .here))) B) 32768 32768 := by
  have g : Ref inductionScope (guard A) :=
    .there (.there (Numeric.shift .num (.there .here)))
  have p₀ : Ref (Root.hasPred .here :: inductionScope) (guard A) := .there g
  have b : Ref nextCase (guard B) := .there (Numeric.shift .num p₀)
  rw [successorProperty,read_ambient] at e
  have a := (t.weaken (Root.hasPred .here)).lift .num
  rw [shiftTransfer] at a
  let p := (guard (name (F:=Kind.num::J) .here)).abstractFreeTop
  have y := (Deduction.hyp (Γ:=nextCase) (p:=Formula.equal (number current) (succ (number .here)))
    .here).eqSubstBound p (.hyp previousGuard)
  apply (useWitness (δ:=some (name .here)) (a:=B) (y:=nu (succ (number .here)))
    ((a.weaken _).enlarge le_rfl (show 16403 ≤ 18000 by decide))
    ((Deduction.hyp b).enlarge (by decide) (by decide))
    (y.enlarge (by decide +kernel) (by decide))
    (startNext.enlarge le_rfl (by decide))
    (e.enlarge (by decide) (by decide))).enlarge le_rfl (by decide)

theorem fromNumerals (z : Deduction zeroCase zeroProperty 8192 8192)
    (s : Deduction nextCase successorProperty 8192 8192)
    (t : Deduction start (Line.read transferF Fin.elim0) 16384 16384) :
    Deduction inductionScope belongs 65536 65536 := by
  rw [read_ambient] at t
  exact split (zeroHit z (keepTransfer t)) (nextHit s (keepTransfer t))

end Natural

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalCases

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalBridge
section


/-! # Opening the quotient membership witness

The equality test is handled as a single binary pattern when
changing the bound variable of the membership formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept.Rep
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawEventualStage (numeralLaw)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open RawAccessibleNames (guard)
open Proof

variable {F : Ctx} {Γ : Assumptions F}

private def representative (u : Variable F Kind.raw) (x : Raw F) : Form (.raw :: F) :=
  (member top (x.weakenFree Kind.raw)).conj (nameEquality (.fvar (.there u)) top)

open private Q5Bounds.Frontend.abstractTerm from Hub.Bundle
open private Line.drop from Hub.ClassCost
open RawBisimulation (Pattern binary equalityPattern)
open RawEventualHeredity (relation)
open private LaverWA0.RawEventualHeredity.eqOpen from Q5Bounds.Compiler.Terminal

private def test (u : Variable F Kind.raw) (x : Raw F) (E : Pattern) : Desc F :=
  (binary (B := [.raw,.raw,.raw]) E (.bvar (.there .here)) (.bvar .here)).substitute
    (.map (VariableSubstitution.liftBound Kind.raw
      (VariableSubstitution.cons (.fvar u) (VariableSubstitution.cons x VariableSubstitution.empty)))
      (VariableSubstitution.weakenBound (σ := language) Kind.raw VariableSubstitution.empty))

private def fill (E : Pattern) (x y : Raw F) :=
  E.substitute (.map (VariableSubstitution.cons x
    (VariableSubstitution.cons y VariableSubstitution.empty)) VariableSubstitution.empty)

private theorem fill_eq (x y : Raw F) :
    nameEquality x y = fill (equalityPattern relation) x y := by
  simp only [nameEquality,inst,LaverWA0.RawEventualHeredity.eqOpen,
    Formula.substituteFree,Substitution.free_map,fill,Formula.substitute,Formula.substituteMapped_comp]
  congr 1
  · funext s i
    cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k
  · funext s i
    cases i

private theorem closeTest (u : Variable F Kind.raw) (x : Raw F) (E : Pattern) :
    test u x E = (fill E (.fvar (.there u)) top).abstractFreeTop := by
  simp only [test,binary,fill,Formula.abstractFreeTop,Substitution.abstractFreeTop,
    Formula.substitute,Formula.substituteMapped_comp]
  congr 1
  · funext s i
    cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k
  · funext s i
    cases i

private def boundMember (x : Raw F) : Desc F :=
  .rel .member (.cons (.bvar .here) (.cons (x.weakenBound Kind.raw) .nil))

private def boundMemberAux (y : Raw (.raw :: F)) : Desc F :=
  .rel .member (.cons (.bvar .here) (.cons (y.substituteMapped
    (VariableSubstitution.abstractBound (σ := language) Kind.raw)
    VariableSubstitution.abstractFreeTop) .nil))

private theorem expose (u : Variable F Kind.raw) (x : Raw F) :
    quotientMember (.fvar u) x = (representative u x).existsFreeTop Kind.raw := by
  change Formula.existsE (σ:=language) Kind.raw ((boundMember x).conj (test u x (equalityPattern relation))) = _
  have m : boundMember x = (member top (x.weakenFree Kind.raw)).abstractFreeTop := by
    change boundMember x = boundMemberAux (x.weakenFree Kind.raw)
    simp only [boundMemberAux,boundMember,Q5Bounds.Frontend.abstractTerm]
  rw [representative,closeTest,← fill_eq,m]
  rfl

theorem qrank (x y : Raw F) : formulaRank (quotientMember x y) ≤ 18 := by
  have h := Line.read_rank (.mem 0 1) (SetArithmetic.two x y)
  rw [Line.read_ambient] at h
  exact h

theorem erank (x y : Raw F) : formulaRank (nameEquality x y) ≤ 18 := by
  have h := Line.read_rank (.eq 0 1) (SetArithmetic.two x y)
  rw [Line.read_ambient] at h
  exact h

private theorem repRank (u : Variable F Kind.raw) (x : Raw F) :
    formulaRank (representative u x) ≤ 18 := by
  have h := qrank (.fvar u) x
  rw [expose,formulaRank_ex] at h
  omega

theorem put (u : Variable F Kind.raw) (x z : Raw F)
    (h : Deduction Γ (member z x) 128 32)
    (a : Deduction Γ (nameEquality (.fvar u) z) 128 32) :
    Deduction Γ (quotientMember (.fvar u) x) 128 35 := by
  have hq : Deduction Γ ((member z x).conj (nameEquality (.fvar u) z)) 128 34 := by
    apply (h.andI a).enlarge _ le_rfl
    have m : formulaRank (member z x) = 0 := rfl
    have e := erank (.fvar u) z
    simp only [formulaRank,m]; omega
  have r : (representative u x).instantiateFreeTop z =
      (member z x).conj (nameEquality (.fvar u) z) := by
    change (member z ((x.weakenFree Kind.raw).substituteMapped VariableSubstitution.boundId
      (VariableSubstitution.instantiateFreeTop z))).conj _ = _
    rw [Line.drop]
    exact congrArg (Formula.conj (member z x)) (subst_nameEquality (.fvar (.there u)) top
      (VariableSubstitution.instantiateFreeTop z))
  rw [← r] at hq
  rw [expose]
  obtain ⟨t,tr,th⟩ := hq
  refine ⟨Proof.exI _ z t,?_,?_⟩
  · rw [rank_exI]
    have e := repRank u x
    simp only [sortRank]; omega
  · rw [height_exI]; omega

theorem transport (u z : Variable F Kind.raw) (i : Variable F Kind.num)
    (e : Ref Γ (.equal (.fvar z) (name i))) (h : Ref Γ (nameEquality (.fvar u) (.fvar z))) :
    Deduction Γ (nameEquality (.fvar u) (name i)) 128 35 := by
  let p : Form (.raw :: F) := nameEquality (.fvar (.there u)) top
  have atZ : p.instantiateFreeTop (.fvar z) = nameEquality (.fvar u) (.fvar z) :=
    subst_nameEquality (.fvar (.there u)) top (VariableSubstitution.instantiateFreeTop (.fvar z))
  have atI : p.instantiateFreeTop (name i) = nameEquality (.fvar u) (name i) :=
    subst_nameEquality (.fvar (.there u)) top (VariableSubstitution.instantiateFreeTop (name i))
  rw [← atI]
  have a : Deduction Γ (p.instantiateFreeTop (.fvar z)) 0 0 := by rw [atZ]; exact .hyp h
  obtain ⟨b,br,bh⟩ := a
  let eq : Proof Γ (.equal (.fvar z) (name i)) := .hyp e
  refine ⟨eq.eqSubst p b,?_,?_⟩
  · rw [rank_eqSubst]
    have r : formulaRank p ≤ 18 := erank _ _
    have q : eq.rank = 0 := rfl
    omega
  · rw [height_eqSubst]
    have q : eq.height = 0 := rfl
    omega

def inside (Γ : Assumptions F) (u : Variable F Kind.raw) (x : Raw F) :=
  member top (x.weakenFree Kind.raw) :: nameEquality (.fvar (.there u)) top ::
    representative u x :: liftHyps .raw Γ

theorem under (u : Variable F Kind.raw) (x : Raw F) {q : Form F}
    (h : Ref Γ (quotientMember (.fvar u) x)) (r : formulaRank q ≤ 64)
    (d : Deduction (inside Γ u x) (q.weakenFree Kind.raw) 256 512) :
    Deduction Γ q 256 528 := by
  let Δ := representative u x :: liftHyps .raw Γ
  have a : Deduction Δ (representative u x) 0 0 := .hyp .here
  have c := a.right.cut ((a.left.weaken _).cut d)
  have b : Deduction Δ (q.weakenFree Kind.raw) 256 520 := by
    apply c.enlarge
    · have e := erank (.fvar (.there u)) (top : Raw (.raw :: F))
      simp only [formulaRank,member,formulaRank_weaken]; omega
    · decide
  have v := Deduction.hyp h
  rw [expose] at v
  apply (Deduction.exE (b:=representative u x) (q:=q) v b).enlarge
  · have a := repRank u x; omega
  · decide

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept.Rep
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalBridge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalLiteral
section


/-! # Literal members of numerical names

The numeral axiom identifies every member with a smaller numeral.
Cancelling one successor separates the old members from the new one.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept.Literal
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawEventualStage (numeralLaw)
open Root (Num succ plus zero)
open Proof
open private Numeric.shift from Hub.CodeChild
open private Calibrate.upTo Calibrate.strip Calibrate.forward from Hub.CodeRootPairOrder
open private Q5Bounds.Frontend.CodeInduction.Root.lessOfAdd
  Q5Bounds.Frontend.CodeInduction.Root.sym from Hub.CodeSetBlock
open private Q5Bounds.Frontend.CodeInduction.Root.conflict
  Q5Bounds.Frontend.CodeInduction.Root.nonzero from Hub.CodeRootPairOrder
open Q5Bounds.Frontend.CodeInduction.Root (lessOfAdd sym conflict nonzero)

variable {F : Ctx} {Γ : Assumptions F}

abbrev nextName (i : Variable F Kind.num) := nu (succ (number i))

private def fiber (u : Variable F Kind.raw) (n : Num F) : Form (.num :: F) :=
  (Formula.equal (.fvar (.there u)) (name .here)).conj (numLess top (n.weakenFree Kind.num))

private theorem emptyOrder (i : Variable F Kind.num)
    (h : Deduction Γ (numLess (number i) zero) 4 1) :
    Deduction Γ .falsum 16 12 := by
  let p : Form (.num :: F) := .equal (plus (number (.there i)) (succ top)) zero
  let Δ := p :: liftHyps .num Γ
  have a := Calibrate.strip (Γ:=Δ) (.there i) top zero .here
  exact Deduction.exE (b:=p) (q:=.falsum) h (conflict rfl a (nonzero _))

theorem empty (u : Variable F Kind.raw) (N : Ref Γ (numeralLaw F))
    (e : Ref Γ (member (.fvar u) (nu zero))) : Deduction Γ .falsum 16 16 := by
  have law : Deduction Γ ((member (.fvar u) (nu zero)).iff (numeralMembers (.fvar u) zero)) 7 2 :=
    ((Deduction.hyp N).allEBound (.fvar u)).allEBound zero
  let b := fiber u zero
  have h : Deduction (b :: liftHyps .num Γ) b 0 0 := .hyp .here
  have lt : Deduction (b :: liftHyps .num Γ) (numLess (number .here) zero) 4 1 :=
    h.right.enlarge (by change 2 ≤ 4; decide) le_rfl
  exact Deduction.exE (b:=b) (q:=.falsum) (Calibrate.forward law e rfl rfl) (emptyOrder _ lt)

private theorem increase (i j : Variable F Kind.num)
    (h : Deduction Γ (numLess (number i) (number j)) 4 1) :
    Deduction Γ (numLess (number i) (succ (number j))) 16 10 := by
  let p : Form (.num :: F) := .equal (plus (number (.there i)) (succ top)) (number (.there j))
  let Δ := p :: liftHyps .num Γ
  have a : Deduction Δ p 16 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  exact Deduction.exE (b:=p) (q:=numLess (number i) (succ (number j))) h
    (lessOfAdd (succ top) a)

private theorem witness (u : Variable F Kind.raw) (m i : Variable F Kind.num)
    (N : Ref Γ (numeralLaw F)) (e : Deduction Γ (.equal (.fvar u) (name m)) 4 1)
    (lt : Deduction Γ (numLess (number m) (succ (number i))) 16 10) :
    Deduction Γ (member (.fvar u) (nextName i)) 16 13 := by
  have law : Deduction Γ ((member (.fvar u) (nextName i)).iff
      (numeralMembers (.fvar u) (succ (number i)))) 7 2 :=
    ((Deduction.hyp N).allEBound (.fvar u)).allEBound (succ (number i))
  have hit : Deduction Γ (numeralMembers (.fvar u) (succ (number i))) 16 12 :=
    Deduction.exIBound (k:=16) _ (number m) (e.andI lt)
  exact law.backward.mp hit

theorem last (i : Variable F Kind.num) (N : Ref Γ (numeralLaw F)) :
    Deduction Γ (member (name i) (nextName i)) 16 13 := by
  have law : Deduction Γ ((member (name i) (nextName i)).iff
      (numeralMembers (name i) (succ (number i)))) 7 2 :=
    ((Deduction.hyp N).allEBound (name i)).allEBound (succ (number i))
  have eq : Deduction Γ (.equal (name i) (name i)) 0 0 := ⟨.eqRefl _,le_rfl,le_rfl⟩
  have hit : Deduction Γ (numeralMembers (name i) (succ (number i))) 8 10 :=
    Deduction.exIBound (k:=8) _ (number i) (eq.andI (Root.ltSucc (number i)))
  exact (law.backward.mp hit).enlarge (by change 8 ≤ 16; decide) (by decide)

theorem includeOld (u : Variable F Kind.raw) (i : Variable F Kind.num)
    (N : Ref Γ (numeralLaw F)) (h : Ref Γ (member (.fvar u) (name i))) :
    Deduction Γ (member (.fvar u) (nextName i)) 16 17 := by
  have law : Deduction Γ ((member (.fvar u) (name i)).iff
      (numeralMembers (.fvar u) (number i))) 7 2 :=
    ((Deduction.hyp N).allEBound (.fvar u)).allEBound (number i)
  let b := fiber u (number i)
  let Δ := b :: liftHyps .num Γ
  have f : Deduction Δ b 0 0 := .hyp .here
  have n : Ref Δ (numeralLaw _) := .there (Numeric.shift .num N)
  have lo := increase (Γ:=Δ) .here (.there i) (f.right.enlarge (by change 2 ≤ 4; decide) le_rfl)
  have v := witness (.there u) .here (.there i) n (f.left.enlarge (by change 2 ≤ 4; decide) le_rfl) lo
  exact Deduction.exE (b:=b) (q:=member (.fvar u) (nextName i)) (Calibrate.forward law h rfl rfl) v

def alternatives (u : Variable F Kind.raw) (i : Variable F Kind.num) :=
  (member (.fvar u) (name i)).disj (.equal (.fvar u) (name i))

private theorem casesOf (u : Variable F Kind.raw) (m i : Variable F Kind.num)
    (N : Ref Γ (numeralLaw F)) (eq : Deduction Γ (.equal (.fvar u) (name m)) 4 1)
    (comp : Deduction Γ (Numeric.upTo m i) 16 (Γ.length+40)) :
    Deduction Γ (alternatives u i) 16 (Γ.length+50) := by
  let p := numLess (number m) (number i)
  let q := Formula.equal (number i) (number m)
  have law : Deduction Γ ((member (.fvar u) (name i)).iff
      (numeralMembers (.fvar u) (number i))) 7 2 :=
    ((Deduction.hyp N).allEBound (.fvar u)).allEBound (number i)
  have hit : Deduction (p :: Γ) (numeralMembers (.fvar u) (number i)) 4 5 :=
    Deduction.exIBound (k:=4) _ (number m) ((eq.weaken p).andI (.hyp .here))
  have edge := (law.backward.weaken p).mp hit
  have rev := sym (show Deduction (q :: Γ) q 16 0 from
    (Deduction.hyp .here).enlarge (by decide) le_rfl)
  have same : Deduction (q :: Γ) (.equal (.fvar u) (name i)) 16 4 :=
    rev.eqSubstBound (.equal (.fvar u) (nu (.bvar .here))) (eq.weaken q)
  obtain ⟨a,ar,ah⟩ := edge
  obtain ⟨b,br,bh⟩ := same
  obtain ⟨t,tr,th⟩ := comp
  refine ⟨t.orE a.orL b.orR,?_,?_⟩
  · simp only [orE,orL,orR,Proof.rank]
    change max t.rank (max (max (max b.rank 2) 2) (max (max (max a.rank 2) 2) 6)) ≤ 16
    change a.rank ≤ 7 at ar
    omega
  · change max t.height (max (max b.height 0 + 1 + 1) (max (max a.height 0 + 1 + 1) 0 + 1) + 1) + 1 ≤ _
    omega

theorem split (u : Variable F Kind.raw) (i : Variable F Kind.num)
    (N : Ref Γ (numeralLaw F)) (h : Ref Γ (member (.fvar u) (nextName i))) :
    Deduction Γ (alternatives u i) 16 (Γ.length+55) := by
  have law : Deduction Γ ((member (.fvar u) (nextName i)).iff
      (numeralMembers (.fvar u) (succ (number i)))) 7 2 :=
    ((Deduction.hyp N).allEBound (.fvar u)).allEBound (succ (number i))
  let b := fiber u (succ (number i))
  let Δ := b :: liftHyps .num Γ
  have f : Deduction Δ b 0 0 := .hyp .here
  have n : Ref Δ (numeralLaw _) := .there (Numeric.shift .num N)
  have lo := Calibrate.upTo (Γ:=Δ) .here (.there i)
    (f.right.enlarge (by change 2 ≤ 4; decide) le_rfl)
  have v := casesOf (.there u) .here (.there i) n (f.left.enlarge (by change 2 ≤ 4; decide) le_rfl) lo
  apply (Deduction.exE (b:=b) (q:=alternatives u i) (Calibrate.forward law h rfl rfl) v).enlarge
  · change 16 ≤ 16; decide
  · simp only [Δ,liftHyps,List.length_cons,List.length_map]; omega

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept.Literal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalLiteral

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalSucc
section



/-! # Successor and zero in the ambient set language

Keep the representative of a quotient member fixed while testing
the literal numeral law. In the new-member branch its literal equality
with the preceding numeral transports the existing bisimulation.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawEventualStage (numeralLaw)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open RawAccessibleNames (guard)
open Literal (nextName)
open Rep (qrank erank put transport inside under)
open Proof
open private Numeric.shift from Hub.CodeChild
open private Line.Gen.wk from Hub.CodeForcedFinish

variable {F : Ctx} {Γ : Assumptions F}

private def choice (u : Variable F Kind.raw) (i : Variable F Kind.num) : Form F :=
  ((quotientMember (.fvar u) (name i)).imp .falsum).imp (nameEquality (.fvar u) (name i))

private theorem shiftChoice (u : Variable F Kind.raw) (i : Variable F Kind.num) :
    (choice u i).weakenFree Kind.raw = choice (.there u) (.there i) := by
  change (((quotientMember (.fvar u) (name i)).weakenFree Kind.raw).imp .falsum).imp
    ((nameEquality (.fvar u) (name i)).weakenFree Kind.raw) = _
  rw [Line.Gen.wk,Line.Gen.wk,subst_quotientMember,subst_nameEquality]
  rfl

private theorem choiceRank (u : Variable F Kind.raw) (i : Variable F Kind.num) :
    formulaRank (choice u i) ≤ 64 := by
  have a := erank (.fvar u) (name i)
  have b := qrank (.fvar u) (name i)
  simp only [choice,formulaRank]; omega

private theorem alternative (u z : Variable F Kind.raw) (i : Variable F Kind.num)
    (N : Ref Γ (numeralLaw F)) (m : Ref Γ (member (.fvar z) (nextName i)))
    (eq : Ref Γ (nameEquality (.fvar u) (.fvar z))) (small : Γ.length ≤ 128) :
    Deduction Γ (choice u i) 256 512 := by
  let p := member (.fvar z) (name i)
  let q := Formula.equal (.fvar z) (name i)
  let a := quotientMember (.fvar u) (name i)
  let b := nameEquality (.fvar u) (name i)
  have ha : Deduction (p :: Γ) a 128 35 :=
    put u (name i) (.fvar z) ((Deduction.hyp .here).enlarge (by decide) (by decide))
      ((Deduction.hyp (.there eq)).enlarge (by decide) (by decide))
  have hb : Deduction (q :: Γ) b 128 35 := transport u z i .here (.there eq)
  have ar : formulaRank a ≤ 18 := qrank _ _
  have br : formulaRank b ≤ 18 := erank _ _
  have ra : formulaRank p = 0 := rfl
  have rb : formulaRank q = 0 := rfl
  obtain ⟨f,fr,fh⟩ := ha
  obtain ⟨g,gr,gh⟩ := hb
  have h : Deduction Γ (p.disj q) 16 (Γ.length+55) := Literal.split z i N m
  obtain ⟨t,tr,th⟩ := h
  change Deduction Γ ((a.imp .falsum).imp b) _ _
  refine ⟨t.orE (.intro (Proof.falseE ((Proof.hyp .here).mp (f.weaken _))))
    (.intro (g.weaken _)),?_,?_⟩
  · simp only [orE,Proof.falseE,Proof.rank,formulaRank,ra,rb]; omega
  · simp only [orE,Proof.falseE,height]; omega

private theorem outgoing (u : Variable F Kind.raw) (i : Variable F Kind.num)
    (N : Ref Γ (numeralLaw F)) (small : Γ.length ≤ 120) :
    Deduction Γ ((quotientMember (.fvar u) (nextName i)).imp (choice u i)) 256 529 := by
  let p := quotientMember (.fvar u) (nextName i)
  have h : Deduction (p :: Γ) (choice u i) 256 528 := by
    apply under u (nextName i) .here (choiceRank u i)
    let Δ := inside (p :: Γ) u (nextName i)
    have n : Ref Δ (numeralLaw _) :=
      .there (.there (.there (Numeric.shift .raw (.there N))))
    have len : Δ.length ≤ 128 := by
      simp only [Δ,inside,liftHyps,List.length_map,List.length_cons]; omega
    rw [shiftChoice]
    exact alternative (.there u) .here (.there i) n .here (.there .here) len
  apply h.intro.enlarge _ le_rfl
  have a : formulaRank p ≤ 18 := qrank _ _
  have b := choiceRank u i
  rw [formulaRank]; omega

private theorem monotone (u : Variable F Kind.raw) (i : Variable F Kind.num)
    (N : Ref Γ (numeralLaw F)) (m : Ref Γ (quotientMember (.fvar u) (name i))) :
    Deduction Γ (quotientMember (.fvar u) (nextName i)) 256 528 := by
  apply under u (name i) m ((qrank _ _).trans (by decide))
  let Δ := inside Γ u (name i)
  have n : Ref Δ (numeralLaw _) := .there (.there (.there (Numeric.shift .raw N)))
  have a := Literal.includeOld .here (.there i) n .here
  have b : Deduction Δ (nameEquality (.fvar (.there u)) top) 0 0 := .hyp (.there .here)
  rw [Line.Gen.wk,subst_quotientMember]
  exact (put (.there u) (nextName (.there i)) top (a.enlarge (by decide) (by decide))
    (b.enlarge (by decide) (by decide))).enlarge (by decide) (by decide)

private theorem combine {a b c : Form F} (ar : formulaRank a ≤ 18)
    (br : formulaRank b ≤ 18) (cr : formulaRank c ≤ 18)
    (l : Deduction (a :: Γ) c 256 528) (r : Deduction (b :: Γ) c 128 35) :
    Deduction Γ (((a.imp .falsum).imp b).imp c) 256 550 := by
  obtain ⟨f,fr,fh⟩ := l
  obtain ⟨g,gr,gh⟩ := r
  let p := (a.imp .falsum).imp b
  let x : Proof (a :: p :: Γ) c := ((f.intro.weaken p).weaken _).mp (.hyp .here)
  let y : Proof (a.neg :: p :: Γ) (a.imp .falsum) :=
    .intro (.contradiction (.hyp .here) (.hyp (.there .here)))
  let z : Proof (a.neg :: p :: Γ) c :=
    ((g.intro.weaken p).weaken _).mp ((Proof.hyp (.there .here)).mp y)
  refine ⟨.intro (Proof.byCases a x z),?_,?_⟩
  · have dist (i j k : Nat) : max i j + k = max (i+k) (j+k) := by omega
    simp only [x,y,z,p,Proof.byCases,Proof.rank,rank_contradiction,formulaRank,dist,max_le_iff]
    repeat' apply And.intro
    all_goals omega
  · simp only [x,y,z,Proof.byCases,height,height_contradiction]; omega

private theorem incoming (u : Variable F Kind.raw) (i : Variable F Kind.num)
    (N : Ref Γ (numeralLaw F)) :
    Deduction Γ ((choice u i).imp (quotientMember (.fvar u) (nextName i))) 256 550 := by
  have a := qrank (.fvar u) (name i)
  have b := erank (.fvar u) (name i)
  apply combine a b (qrank _ _)
  · exact monotone u i (.there N) .here
  · exact put u (nextName i) (name i) ((Literal.last i (.there N)).enlarge (by decide) (by decide))
      ((Deduction.hyp .here).enlarge (by decide) (by decide))

private theorem iffIntro {a b : Form F} (ar : formulaRank a ≤ 18) (br : formulaRank b ≤ 64)
    (l : Deduction Γ (a.imp b) 256 529) (r : Deduction Γ (b.imp a) 256 550) :
    Deduction Γ (both (a.imp b) (b.imp a)) 256 560 := by
  let p := (a.imp b).imp ((b.imp a).imp .falsum)
  have f : Deduction (p :: Γ) p 0 0 := .hyp .here
  apply ((f.mp (l.weaken _)).mp (r.weaken _)).intro.enlarge
  · simp only [p,formulaRank]; omega
  · decide

theorem successorNumeral (i : Variable F Kind.num) (N : Ref Γ (numeralLaw F))
    (small : Γ.length ≤ 100) :
    Deduction Γ (Line.read (VonNeumannArithmetic.successor 0 1)
      (SetArithmetic.two (name i) (nu (Root.succ (number i))))) 8192 8192 := by
  rw [Line.read_ambient]
  let Δ := guard top :: liftHyps .raw Γ
  let a := quotientMember top (nextName (F:=.raw::F) (.there i))
  let b := choice (F:=.raw::F) .here (.there i)
  have n : Ref Δ (numeralLaw _) := .there (Numeric.shift .raw N)
  have len : Δ.length ≤ 120 := by
    simp only [Δ,liftHyps,List.length_map,List.length_cons]; omega
  have ar : formulaRank a ≤ 18 := qrank _ _
  have br : formulaRank b ≤ 64 := choiceRank _ _
  have h := iffIntro ar br (outgoing .here (.there i) n len) (incoming .here (.there i) n)
  change Deduction Γ (((guard top).imp (both (a.imp b) (b.imp a))).forallFreeTop Kind.raw) _ _
  apply h.intro.allI.enlarge
  · have g : formulaRank (guard (F:=.raw::F) top) = 11 := rfl
    simp only [both,formulaRank,g]; omega
  · decide

theorem emptyNumeral (N : Ref Γ (numeralLaw F)) (_small : Γ.length ≤ 100) :
    Deduction Γ (Line.read (VonNeumannArithmetic.empty 0)
      (fun _ : Fin 1 => nu Root.zero)) 8192 8192 := by
  rw [Line.read_ambient]
  let p := quotientMember (top : Raw (.raw :: F)) (nu Root.zero)
  let Δ := p :: guard top :: liftHyps .raw Γ
  have n : Ref Δ (numeralLaw _) := .there (.there (Numeric.shift .raw N))
  have h : Deduction Δ .falsum 256 528 := by
    apply under .here (nu Root.zero) .here (by change 0 ≤ 64; decide)
    let Θ := inside Δ .here (nu Root.zero)
    have w : Ref Θ (numeralLaw _) := .there (.there (.there (Numeric.shift .raw n)))
    exact (Literal.empty .here w .here).enlarge (by decide) (by decide)
  change Deduction Γ (((guard top).imp (p.imp .falsum)).forallFreeTop Kind.raw) _ _
  apply h.intro.intro.allI.enlarge
  · have r : formulaRank p ≤ 18 := qrank _ _
    have g : formulaRank (guard (F:=.raw::F) top) = 11 := rfl
    simp only [formulaRank,g]; omega
  · decide

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalSucc

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkNatural
section



/-! # Applying the numeral law in the two arithmetic cases -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
open Source (Deduction)

namespace Natural

theorem membershipStep (t : Deduction start (Line.read transferF Fin.elim0) 16384 16384) :
    Deduction inductionScope belongs 65536 65536 :=
  fromNumerals (emptyNumeral (.there inductionLaw) (of_decide_eq_true rfl))
    (successorNumeral .here previousLaw (of_decide_eq_true rfl)) t

end Natural

theorem viaTransfer
    (t : Deduction start (Line.read transferF Fin.elim0) 16384 16384)
    (bad : Deduction branch certificate (2^254) (2^254-4)) :
    Deduction start (Line.read Line.acceptable v) (2^254) (2^254+30) :=
  viaCertificate (Natural.membershipStep t) bad

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkNatural

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetInput
section






/-! # Specialising a set-language deduction to the verifier input

The input guard is already held in the setup context. The list of facts
is precisely the list used by the set proof, interpreted at the input.
After the cut, the eleven guards are kept together with the packet.
-/
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open SetArithmetic (rename)
open GraphKit (depth)
open CodeInduction (top)
open CodeInduction.Line (read)
open CodeInduction.Line.Ground (old)
open Source (Deduction)
open RawAccessibleNames (guard)
variable {n m k d h : Nat} {F : Ctx} {Γ : Assumptions F}
  {Δ : List (HF.Formula n)} {p q : HF.Formula n}
open CodeInduction CodeInduction.ForcedFinish

/-- Transport the setup implication and discharge the arithmetic premise.
The forcing construction is a proof argument, never a semantic axiom. -/
theorem Deriv.atInput {Ω : List (HF.Formula 1)} {r : Nat}
    (a : Deriv Ω Link.construction r d)
    (room : r ≤ 2^256) (bound : h+d ≤ 2^256-254)
    (facts : ∀ u ∈ Ω, Deduction start (read u Link.input) (2^256) h)
    (transfer : Deduction start (read Link.Accept.transferF Fin.elim0) 16384 16384)
    (reject : Deduction Link.Accept.branch Link.Accept.certificate (2^254) (2^254-4)) :
    Deduction start (request Line.acceptable (laws (attached Link.kept))) (2^256) (2^256) := by
  have s : Supply start Link.input Ω (2^256) h :=
    ⟨fun _ => (Deduction.hyp Link.Accept.valid).enlarge (Nat.zero_le _) (Nat.zero_le _), facts⟩
  exact Link.keepGoal (Link.applyConstruction ((a.transport room s).enlarge le_rfl bound)
    (Link.Accept.Natural.membershipStep transfer) reject)

end Q5Bounds.Frontend.SetProof
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetInput
