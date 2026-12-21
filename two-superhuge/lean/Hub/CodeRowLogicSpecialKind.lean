import Hub.CodeRowLogicSpecialSlots
import Hub.CodeRowLogicMultipleConflict
import Hub.CodeRowReportAssemble
import Hub.CodeRowLogicReflCode
import Hub.TermVector
import Hub.CodeRowUnarySubstDecode
import Hub.CodeRowTrailEnter
import Hub.CodeRowReportRequest
import Hub.CodeRowTrailProof
import Hub.CodeRowMPTagInjective
import Hub.CodeDecoderMonotoneRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialKind
section


/-! # Choosing a bounded kind code by descending the actual tag -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra fit room carry)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic (Build done)
open Source.Forcing.Arithmetic.Test (numeralF)
open Children (up bindSlots)
open MP (sat satDepth satMap)
open Recognize (site)
open MatrixEval.RejectPath (Pattern)
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Hub.ClassCost
variable {n m d j : Nat} {Γ : List (HF.Formula n)}
  {U D T σ τ x y a l v : Fin n} {f : Fin 17 → Fin n}
open MatrixEval (P E)
open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open Calc (Tree)
variable {L Z l' M c t r u o : Fin n}
variable {b z w : Fin n}

open private renameId from Hub.CodeSetBlock
open DecoderArithmetic
variable {k : Nat} {q : HF.Formula n}

private theorem predecessor (A : Base Γ) (sj : j+1 ≤ 31)
    (nl : AddSeed.Pf Γ (number L) 0) (bound : AddSeed.Pf Γ (.mem t L) 0)
    (tag : Pf Γ (numeralF t (j+1)) 0) (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ o, AddSeed.Pf Δ (.mem o (g L)) 0 →
      Pf Δ (numeralF o j) 0 → Pf Δ (rename g q) d) :
    Pf Γ q (d + 100000) := by
  let P := andF (numeralF 0 j) (successor 0 t.succ)
  let Δ := P :: Γ.map (rename Fin.succ)
  have h : AddSeed.Pf Δ P 0 := AddSeed.get List.mem_cons_self
  have s := literalSizeAll t (j+1)
  rw [numeralF,depth_ex] at s
  have k : price P ≤ AddSeed.K := Values.fit (by unfold P; omega)
  have e := Values.bind Γ P
  have B := (A.map e).facts
  have p := AddAdvance.selfMember B.data.basis.env
    (AddSeed.pad (h.right k) (by decide))
  have num := literalNumber A.facts sj tag.arithmetic
  let J := HF.Formula.mem 0 t.succ
  let N := number t.succ
  let R := HF.Formula.mem 0 L.succ
  let u := Force.comp e (Force.comp (Force.addContext Δ J) (Force.addContext (J :: Δ) N))
  have F := (A.map u).facts
  have below : AddSeed.Pf (N :: J :: Δ) R 65536 :=
    Difference.trans (y:=t.succ) F.data F.difference (AddSeed.get List.mem_cons_self)
      (AddSeed.pad (Values.num u nl) (by decide)) (AddSeed.get (.tail _ List.mem_cons_self))
      (AddSeed.pad (Values.carry u bound) (by decide))
  have m := (below.inlineProof (AddSeed.extra J (Values.num e num))).inlineProof p
  let T := numeralF (0 : Fin (n+1)) j
  let a := Force.comp e (Force.comp (Force.addContext Δ R) (Force.addContext (R :: Δ) T))
  have step := body (g:=Fin.succ) a 0 (AddSeed.get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have k1 := step.inlineProof (extra R ((h.left k).enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl))
  have k2 := k1.inlineProof (m.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
  rw [numeralF] at tag
  exact pad (tag.exE (p:=P) (q:=q) k2 (room (by rw [depth_ex]; unfold P; omega))
    (by unfold price Strong.K; omega)) (by omega)

theorem atKind (A : Base Γ) (small : k ≤ j) (sj : j ≤ 31)
    (nl : AddSeed.Pf Γ (number L) 0) (bound : AddSeed.Pf Γ (.mem t L) 0)
    (tag : Pf Γ (numeralF t j) 0) (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ o, AddSeed.Pf Δ (number o) 0 →
      AddSeed.Pf Δ (numeralF o k) 0 → Small Δ (g L) o (2^230) → Pf Δ (rename g q) d) :
    Pf Γ q (d + 2^230) := by
  suffices Pf Γ q (d + 100000*(j+1)) by exact pad this (by omega)
  induction j generalizing n
  case succ j ih =>
    by_cases s : k = j+1
    · subst k
      let N := number t
      let u := Force.addContext Γ N
      have r := smallOf (A.map u) (AddSeed.extra N nl) (AddSeed.get List.mem_cons_self)
        (AddSeed.extra N bound) (by decide)
      have h := body (g:=id) u t (AddSeed.get List.mem_cons_self)
        (AddSeed.extra N tag.arithmetic) r
      rw [renameId] at h
      have a := literalNumber A.facts sj tag.arithmetic
      exact pad (h.inlineProof (a.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)) (by omega)
    refine pad (predecessor (d:=d+100000*(j+1)) A sj nl bound tag sq ?_) (by omega)
    intro m Δ g e z b a
    refine ih (A.map e) (by omega) (by omega) (Values.num e nl) b a (by rw [depth_rename]; exact sq) ?_
    intro m' Δ' g' e' w nw lit r
    rw [Line.rename_comp]
    exact body (Force.comp e e') w nw lit r
  case zero =>
    have s : k = 0 := by omega
    subst k
    let N := number t
    let u := Force.addContext Γ N
    have r := smallOf (A.map u) (AddSeed.extra N nl) (AddSeed.get List.mem_cons_self)
      (AddSeed.extra N bound) (by decide)
    have h := body (g:=id) u t (AddSeed.get List.mem_cons_self)
      (AddSeed.extra N tag.arithmetic) r
    rw [renameId] at h
    have a := literalNumber A.facts sj tag.arithmetic
    exact pad (h.inlineProof (a.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialKind

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialCounter
section




/-! # Testing a closed countertable against a requested row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra fit room carry)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic (Build done)
open Source.Forcing.Arithmetic.Test (numeralF)
open Children (up bindSlots)
open MP (sat satDepth satMap)
open Recognize (site)
open MatrixEval.RejectPath (Pattern)
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Hub.ClassCost
variable {n m d j : Nat} {Γ : List (HF.Formula n)}
  {U D T σ τ x y a l v : Fin n} {f : Fin 17 → Fin n}
open MatrixEval (P E)
open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open Calc (Tree)
variable {L Z l' M c t r u o : Fin n}
variable {b z w : Fin n}

open Source.Forcing.Arithmetic.Test (pairF)
open MP.Witness.Mismatch (indexMap short)
open private Probe.localInstance from Hub.CodeRowReportRequest
variable {k : Nat}

/-- The code s bounds the countertable. The search can pick a larger L
after all data for the proposed countertable have been constructed. -/
def Missing (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n)
    (k : Nat) (t x y s : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → Base Δ → ∀ L Z l D M c o a b z w,
    Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    Parts Δ c (g (f 10)) (g (f 6)) → AddSeed.Pf Δ (.mem (g s) L) 0 →
    AddSeed.Pf Δ (number o) 0 → AddSeed.Pf Δ (numeralF o k) 0 →
    Room Δ L (if k = 0 then o else g t) o (g x) (g y) a b z w →
    Fits Δ (queryStage.view (querySlots (g ∘ f) L Z l D M c
      (if k = 0 then o else g t) o (g x) (g y) a b z w) (Inst.missing k)) (2^232+2^226)

variable {s : Fin n}

private theorem queryDepth (L Z X l D M i h k v : Fin n) :
    depth (bad Inst.bad L Z X l D M i h k v) ≤ 2^245 := by
  have a := Trail.Prepared.start
  have b := (((((((a.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
  have h : depth (bad Inst.bad L Z X l D M i h k v) ≤
      1000 + 400 * Line.ScreenDepth.cost Inst.bad :=
    b.bound (pack v k h i M D l L Z X) Inst.bad
  have q := Probe.localInstance
  unfold Trail.Local at q
  omega

private theorem Query.atTag (q : Query Γ f k t x y) (e : Force.extend f seeded Γ)
    (miss : Missing Γ f k t x y s)
    (r : Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (line : LineData Γ (f 12) (f 16) (f 7) (f 11) (f 6) (f 5) (f 4))
    (head : Parts Γ c (f 10) (f 6)) (ss : AddSeed.Pf Γ (.mem s L) 0) :
    Pf Γ (bad Inst.bad L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)) (2^232+2^226+2048+2^230) := by
  obtain ⟨j,small,sj,tag⟩ := q.tag
  refine atKind (d:=2^232+2^226+2048) (lookupBase.map e) small sj r.nl r.label tag (queryDepth ..) ?_
  intro m Δ g i o no lit so
  have B := lookupBase.map (Force.comp e i)
  obtain ⟨a,b,z,w,room,ask⟩ := q.ask i B (g L) (g Z) (g l) (g D) (g M) (g c) o
    (r.map i) (line.map i) (head.map i) no lit so
  have deny := miss i B (g L) (g Z) (g l) (g D) (g M) (g c) o a b z w
    (r.map i) (head.map i) (DecoderArithmetic.Values.carry i ss) no lit room
  rw [badMap]
  exact report (f:=g ∘ f) (L:=g L) (Z:=g Z) (l:=g l) (D:=g D) (M:=g M) (k:=k) B (r.map i) (line.map i) (head.map i) room q.large
    no.arithmetic lit.arithmetic ask deny

theorem Query.reject (q : Query Γ f k t x y) (hf : Force.extend f seeded Γ)
    (test : Tester Inst.bad Γ f) (ns : AddSeed.Pf Γ (number s) 0)
    (miss : Missing Γ f k t x y s) : Pf Γ .bot (transferCost - 2^224) := by
  refine pad (test.refute (d:=2^232+2^226+2^230+2^229+10000) ns ?_) (by decide)
  intro m Δ g e L Z l D M b r sz
  let U := andF (number 0) (pairF 0 (g (f 10)).succ (g (f 6)).succ)
  let Θ := U :: Δ.map (rename Fin.succ)
  let N := number (g (f 10)).succ
  have bnd := Strong.bind Δ U
  have u := Force.comp bnd (Force.addContext Θ N)
  have w : AddSeed.Pf (N :: Θ) U 0 := AddSeed.get (.tail _ List.mem_cons_self)
  have sm : price U ≤ AddSeed.K := by
    simp only [U,price,depth_and,MP.Tag.size,DecoderLookup.numberDepth]
    decide
  have a : Parts (N :: Θ) 0 (g (f 10)).succ (g (f 6)).succ :=
    ⟨AddSeed.pad (w.left sm) (by decide),AddSeed.get List.mem_cons_self,
      AddSeed.pad (w.right sm) (by decide)⟩
  have v := Force.comp e u
  let Q := bad Inst.bad L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4))
  have denied : Pf (N :: Θ) (rename Fin.succ Q) (2^232+2^226+2048+2^230) := by
    unfold Q
    rw [badMap]
    have q' := q.map v
    have m' : Missing (N::Θ) ((Fin.succ ∘ g) ∘ f) k (g t).succ (g x).succ (g y).succ (g s).succ := by
      intro h Λ j i
      exact miss (Force.comp v i)
    have sz' := DecoderArithmetic.Values.carry u sz
    have out := Query.atTag (f:=((Fin.succ ∘ g) ∘ f)) (s:=(g s).succ)
      (L:=L.succ) (Z:=Z.succ) (l:=l.succ) (D:=D.succ) (M:=M.succ)
      q' (Force.comp hf v) m' (b.map u) (r.map u) a sz'
    exact out
  have hd := carry (Force.comp hf e) decoderHeader
  rw [indexMap] at hd
  have num : Pf Θ N 512 := MP.numMap (f:=Fin.succ ∘ g ∘ f) (a:=10) (Force.comp (Force.comp hf e) bnd) rootNum
  have h := denied.inlineProof num
  exact pad (hd.exE (p:=U) (q:=Q) h
    (Strong.room ((short ..).trans (by decide))) (localPrice Probe.localInstance ..)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialCounter

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissing
section


/-! # Sending a finite comparison table to the substitution scanner

Choose the four table parameters first. The scanner may subsequently
increase its search limit or assign its other registers. All four
parameters are bounded by one old number, independent of that choice.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P E)
open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open DecoderArithmetic.Unpair (before)
open AddSeed (Pf pad)
open SetArithmetic (rename)
open private Line.rename_or from Hub.ClassCost
variable {n m k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {s L u r l c b x y t : Fin n} {ρ : Fin 20 → Fin n}

def stage := (((queryStage.push 14).push 2).push 3).push 4

def slots (ρ : Fin 20 → Fin n) (r l c b : Fin n) : Fin 24 → Fin n :=
  Fin.cases b (Fin.cases c (Fin.cases l (Fin.cases r ρ)))

def covers := P.lt (MatrixEval.Table.plus (MatrixEval.Table.plus
  (.lit 0) (.var 13)) (.var 21)) (.var 14)

def absent (k : Nat) := P.neg (MatrixEval.Table.row k (.lit 0) (.var 13) (.var 21))

def priceLimit : Nat := 2^232 + 2^225

theorem send (lim : queryStage.Limit ρ L)
    (R : Small Γ L r (2^230)) (A : Small Γ L l (2^230))
    (C : Small Γ L c (2^230)) (B : Small Γ L b (2^230))
    (h : Fits Γ (stage.view (slots ρ r l c b) covers) priceLimit)
    (closed : Fits Γ (stage.view (slots ρ r l c b) Inst.closeCheck) priceLimit)
    (no : Fits Γ (stage.view (slots ρ r l c b) (absent k)) priceLimit) :
    Fits Γ (queryStage.view ρ (Inst.missing k)) (2^232+2^226) := by
  let p := P.both covers (.both Inst.closeCheck (absent k))
  have e := lim.push r 14
  have a := e.push l 2
  have w := Stage.pick (j:=4) (p:=p) (a.push c 3) B
    (Stage.both h (Stage.both closed no))
  have j := Stage.pick (j:=3) (p:=.ex 4 p) a C w
  have i := Stage.pick (j:=2) (p:=.ex 3 (.ex 4 p)) e A j
  exact (Stage.pick (j:=14) (p:=.ex 2 (.ex 3 (.ex 4 p))) lim R i).pad (by decide)

structure Entry (Γ : List (HF.Formula n)) (s u : Fin n) : Prop where
  numberAt : Pf Γ (number u) 48
  le : Pf Γ (before u s) (2^227)

theorem Entry.access {L : Fin m} (a : Entry Γ s u) (e : Force.extend g Γ Δ) (A : Base Δ)
    (ns : Pf Γ (number s) 0) (nl : Pf Δ (number L) 0) (h : Pf Δ (.mem (g s) L) 0) :
    Small Δ L (g u) (2^230) := by
  have b := DecoderArithmetic.Values.carry e a.le
  rw [before,Line.rename_or,rename,rename] at b
  have t := MP.Strict.weakStrict A.facts
    (pad (DecoderArithmetic.Values.num e ns) (by decide)) (pad nl (by decide)) b h
  exact smallOf A nl (DecoderArithmetic.Values.num e a.numberAt) t (by decide)

/-- The four witnesses are chosen in the original context. -/
structure Packet (Γ : List (HF.Formula n)) (s r l c b : Fin n) : Prop where
  index : Pf Γ (number s) 0
  radius : Entry Γ s r
  length : Entry Γ s l
  value : Entry Γ s c
  modulus : Entry Γ s b

def Valid (Γ : List (HF.Formula n)) (k : Nat) (ρ : Fin 20 → Fin n)
    (r l c b : Fin n) :=
  Fits Γ (stage.view (slots ρ r l c b) covers) priceLimit ∧
  Fits Γ (stage.view (slots ρ r l c b) Inst.closeCheck) priceLimit ∧
  Fits Γ (stage.view (slots ρ r l c b) (absent k)) priceLimit

theorem Packet.missing {f : Fin 17 → Fin n} (p : Packet Γ s r l c b)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → Base Δ → ∀ L Z l₀ D M h o a b₀ z w,
      Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
      Parts Δ h (g (f 10)) (g (f 6)) → Pf Δ (.mem (g s) L) 0 →
      Pf Δ (number o) 0 → Pf Δ (Source.Forcing.Arithmetic.Test.numeralF o k) 0 →
      Room Δ L (if k = 0 then o else g t) o (g x) (g y) a b₀ z w →
      Valid Δ k (querySlots (g ∘ f) L Z l₀ D M h (if k = 0 then o else g t)
        o (g x) (g y) a b₀ z w) (g r) (g l) (g c) (g b)) :
    Missing Γ f k t x y s := by
  intro m Δ g e A L Z l₀ D M h o a b₀ z w bounds head H no lit room
  let i := if k = 0 then o else g t
  have lim := Logic.limit (g ∘ f) L Z l₀ D M h
  have v := (((((((lim.push i 12).push o 22).push (g x) 13).push (g y) 21).push a 23).push b₀ 24).push z 25).push w 26
  obtain ⟨size,cls,miss⟩ := run e A L Z l₀ D M h o a b₀ z w bounds head H no lit room
  exact send v (p.radius.access e A p.index bounds.nl H)
    (p.length.access e A p.index bounds.nl H) (p.value.access e A p.index bounds.nl H)
    (p.modulus.access e A p.index bounds.nl H) size cls miss

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissing

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingGuard
section


/-! # The range guard at a requested substitution row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P E)
open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open DecoderArithmetic.Unpair (before)
open AddSeed (Pf pad)
open SetArithmetic (rename)
open private Line.rename_or from Hub.ClassCost
variable {n m k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {s L u r l c b x y t : Fin n} {ρ : Fin 20 → Fin n}

open Source.Forcing.Arithmetic.Test (numeralF)
open Calc (Tree)
open private Line.rename_num Line.rename_plus from Hub.ClassCost

variable {z i a : Fin n}

structure Span (Γ : List (HF.Formula n)) (r z i a x y : Fin n) : Prop where
  nr : Pf Γ (number r) 512
  nz : Pf Γ (number z) 512
  nx : Pf Γ (number x) 512
  ny : Pf Γ (number y) 512
  ni : Pf Γ (number i) 512
  na : Pf Γ (number a) 512
  zero : Pf Γ (numeralF z 0) 24
  first : Pf Γ (plus z x i) 48
  last : Pf Γ (plus i y a) 48
  hit : Pf Γ (.mem a r) 48

theorem Span.map (d : Span Γ r z i a x y) (h : Force.extend g Γ Δ) :
    Span Δ (g r) (g z) (g i) (g a) (g x) (g y) := by
  have zero := DecoderArithmetic.Values.carry h d.zero
  rw [Line.rename_num] at zero
  have first := DecoderArithmetic.Values.carry h d.first
  rw [Line.rename_plus] at first
  have last := DecoderArithmetic.Values.carry h d.last
  rw [Line.rename_plus] at last
  exact ⟨DecoderArithmetic.Values.num h d.nr,
    DecoderArithmetic.Values.num h d.nz,
    DecoderArithmetic.Values.num h d.nx,
    DecoderArithmetic.Values.num h d.ny,
    DecoderArithmetic.Values.num h d.ni,
    DecoderArithmetic.Values.num h d.na,
    zero,
    first,
    last,
    DecoderArithmetic.Values.carry h d.hit⟩

theorem Span.check (d : Span Γ r z i a x y) (A : Base Γ)
    {f : Fin 17 → Fin n} {Z D M h o p q v w j : Fin n} :
    Fits Γ (stage.view (slots (querySlots f L Z j D M h t o x y p q v w) r l c b)
      covers) priceLimit := by
  let σ := slots (querySlots f L Z j D M h t o x y p q v w) r l c b
  let T := Tree Γ stage.slots σ stage.reg
  have v₀ : T (.lit 0) z 0 := .lit d.nz (by decide) d.zero
  have vx : T (.var 13) x 0 := .reg ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))),rfl,rfl⟩ d.nx
  have vy : T (.var 21) y 1 := .reg ⟨.there (.there (.there (.there (.there (.there (.there (.there .here))))))),rfl,rfl⟩ d.ny
  have vr : T (.var 14) r 0 := .reg ⟨.there (.there (.there .here)),rfl,rfl⟩ d.nr
  have sum := Tree.add d.na d.last (Tree.add d.ni d.first v₀ vx) vy
  exact (Tree.checkLess (t:=stage) A sum vr d.hit (by decide) (by decide)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingGuard

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingValues
section




/-! # Choosing a radius large enough for both operands of a row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open SetArithmetic (rename)
open Strong (Pf pad)
open DecoderArithmetic.Values (num)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open GraphKit (depth_and depth_ex)
open Strong (get fit room extra)
open private Line.rename_pair Line.rename_plus Line.rename_num
  from Hub.ClassCost
open Alignment (Compressed code)
open private Line.rename_comp from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n d : Nat} {Γ : List (HF.Formula n)} {q : HF.Formula n}
  {U T D r l c b s : Fin n} {insert : Bool}

variable {x y z : Fin n}

private theorem binary {P : HF.Formula (n+1)}
    (a : AddSeed.Pf Γ (ex (andF (number 0) P)) 3000) (small : depth P ≤ 1000)
    (use : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      AddSeed.Pf Δ (number 0) 0 → AddSeed.Pf Δ P 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+3300) := by
  let N := number (0 : Fin (n+1))
  let R := andF N P
  let Θ := R :: Γ.map (rename Fin.succ)
  have j := Force.comp (Strong.bind Γ R) (Force.comp (Force.addContext Θ N)
    (Force.addContext (N :: Θ) P))
  have h : Pf Θ R 0 := get List.mem_cons_self
  have u := use j (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have s : depth R ≤ 2000 := by simp only [R,N,depth_and,AddAdvance.numDepth]; omega
  have c := fit (s.trans (show 2000 ≤ 4000 by decide))
  have g := (u.inlineProof (extra N (h.right c))).inlineProof (h.left c)
  have t := a.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad (t.exE (q:=.bot) (p:=R) g (room (by rw [depth_ex]; omega))
    (of_decide_eq_true rfl)) (by omega)

theorem join (A : Base Γ) (nx : AddSeed.Pf Γ (number x) 512)
    (ny : AddSeed.Pf Γ (number y) 512)
    (use : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      AddSeed.Pf Δ (number 0) 0 → AddSeed.Pf Δ (pairF x.succ y.succ 0) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+3300) := by
  have p := A.facts.data.pairAt nx ny
  rw [DecoderArithmetic.Values.value, DecoderArithmetic.Values.asPair] at p
  exact binary p (by rw [MP.Tag.size]; decide) use

open private DecoderArithmetic.Unpair.plusDepth from Hub.CodeAddSeedMul

theorem add (A : Base Γ) (nx : AddSeed.Pf Γ (number x) 512)
    (ny : AddSeed.Pf Γ (number y) 512)
    (use : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      AddSeed.Pf Δ (number 0) 0 → AddSeed.Pf Δ (plus x.succ y.succ 0) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+3300) := by
  have p : AddSeed.Pf Γ (ex (andF (number 0) (plus x.succ y.succ 0))) 3000 :=
    AddSeed.pad (A.facts.data.sum nx ny) (by decide)
  exact binary p (by rw [DecoderArithmetic.Unpair.plusDepth]; decide) use

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingValues

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableTreeEval
section




/-! # Constructing the scanner's arithmetic trees in a growing context

Choose a value for each binary node and expose its graph along with the
tree built from the transported children. Literals need no input slots.
Each step works for an arbitrary caller under the accumulated renaming.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open AddSeed (Pf pad get)
open SetArithmetic (rename Slots)
open GraphKit (depth)
open MatrixEval (E Arg)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open Trail (Fits Stage)
open private Line.rename_and Line.rename_num
  from Hub.ClassCost

variable {B : SortContext sig} {n m d i j : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E} {t : Stage B m}

theorem Tree.numeric (u : Tree Γ s f ρ a x i) : Pf Γ (number x) 512 := by
  cases u with
  | reg _ nx => exact nx
  | lit nx _ _ => exact nx
  | binary nx _ _ _ => exact nx

theorem Tree.withPair (A : Base Γ) (l : Tree Γ t.slots f t.reg a x i)
    (r : Tree Γ t.slots f t.reg b y i)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z, Tree Δ t.slots (g ∘ f) t.reg (MatrixEval.Coding.pair a b) z (i+1) →
      Pf Δ (pairF (g x) (g y) z) 48 → Strong.Pf Δ .bot d) :
    Strong.Pf Γ .bot (d+2^225) := by
  refine Strong.pad (Logic.Special.Counter.join (d:=d) A l.numeric r.numeric ?_) (by omega)
  intro Δ e nz h
  have p := pad h (show 0 ≤ 48 by decide)
  exact run e 0 (Tree.node (pad nz (by decide)) p (l.map e) (r.map e)) p

theorem Tree.withAdd (A : Base Γ) (l : Tree Γ t.slots f t.reg a x i)
    (r : Tree Γ t.slots f t.reg b y i)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z, Tree Δ t.slots (g ∘ f) t.reg (MatrixEval.Table.plus a b) z (i+1) →
      Pf Δ (plus (g x) (g y) z) 48 → Strong.Pf Δ .bot d) :
    Strong.Pf Γ .bot (d+2^225) := by
  refine Strong.pad (Logic.Special.Counter.add (d:=d) A l.numeric r.numeric ?_) (by omega)
  intro Δ e nz h
  have p := pad h (show 0 ≤ 48 by decide)
  exact run e 0 (Tree.add (pad nz (by decide)) p (l.map e) (r.map e)) p

private theorem literalChoice (A : Base Γ) (hj : j ≤ 31)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z, Pf Δ (number z) 0 → Pf Δ (numeralF z j) 0 →
      Strong.Pf Δ .bot d) :
    Strong.Pf Γ .bot (d+2000*j+3300) := by
  induction j generalizing n d with
  | zero =>
    refine Logic.Special.Counter.binary (P:=empty 0) (pad (Values.zero A.facts.data) (by decide))
      (of_decide_eq_true rfl) ?_
    intro Δ e nz ez
    exact run e 0 nz (by rw [numeralF]; exact ez)
  | succ j ih =>
    refine Strong.pad (ih (d:=d+1100) A (by omega) ?_) (by omega)
    intro m Δ g e x nx hx
    refine Strong.pad (Trail.nextNumber (Q:=.bot) (d:=d+100) (A.map e) nx (of_decide_eq_true rfl) ?_) (by omega)
    intro l Θ f u y ny h
    let P := numeralF y (j+1)
    have t := Values.carry u hx
    rw [Line.rename_num] at t
    have w : Fits Θ P 36 := by
      unfold P
      rw [numeralF]
      apply Fits.some (f x)
      rw [Line.rename_and,Line.rename_num]
      exact (Trail.done (t.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)).and
        (Trail.done (h.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl))
    have i := Force.addContext Θ P
    have a := run (Force.comp (Force.comp e u) i) y (AddSeed.extra P ny) (get List.mem_cons_self)
    exact Strong.pad (a.inlineProof (w ((literalSizeAll ..).trans (by omega)))) (by omega)

theorem Tree.withLiteral (A : Base Γ) (hj : j ≤ 31)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z, Tree Δ t.slots (g ∘ f) t.reg (.lit j) z 0 →
      Strong.Pf Δ .bot d) :
    Strong.Pf Γ .bot (d+2^225) := by
  refine Strong.pad (literalChoice (j:=j) (d:=d) A (by omega) ?_) (by omega)
  intro m Δ g e z nz h
  exact run e z (.lit (pad nz (by decide)) (by omega) (pad h (by decide)))

theorem Tree.withLit (A : Base Γ) (hj : j ≤ 4)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z, Tree Δ t.slots (g ∘ f) t.reg (.lit j) z 0 →
      Strong.Pf Δ .bot d) :
    Strong.Pf Γ .bot (d+2^225) :=
  Tree.withLiteral (t:=t) (f:=f) (j:=j) A (by omega) run

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableTreeEval

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCompute
section


/-! # Building the two pair expressions and the successor used by the unary scan -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}

/-- Numerical witnesses can be exposed under an arbitrary weakening,
before using the formula which limits them to the table radius. -/
def Compute (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n)
    (α : E) (k cost : Nat) : Prop :=
  ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u} {d : Nat},
    Force.extend g Γ Δ → Base Δ →
    (∀ {w : Nat} {Θ : List (HF.Formula w)} {h : Fin u → Fin w},
      Force.extend h Δ Θ → ∀ z, Tree Θ t.slots (h ∘ g ∘ f) t.reg α z k →
      Pf Θ .bot d) → Pf Δ .bot (d+cost)

theorem Compute.map (v : Compute Γ t f α k d) (j : Force.extend g Γ Δ) :
    Compute Δ t (g ∘ f) α k d :=
  fun i => v (Force.comp j i)

theorem Compute.reg (v : Tree Γ t.slots f t.reg (.var j) x 3) :
    Compute Γ t f (.var j) k 0 := by
  intro u Δ g d i _ body
  have h : Tree Γ t.slots f t.reg (.var j) x k := by
    cases v with | reg r n => exact .reg r n
  exact body (Force.sameContext Δ) (g x) (h.map i)

theorem Compute.lit (hj : j ≤ 4) : Compute Γ t f (.lit j) k (2^225) := by
  intro u Δ g d i A body
  refine Tree.withLit (t:=t) (f:=g ∘ f) A hj ?_
  intro w Θ h e z hz
  exact body e z (hz.raise (Nat.zero_le _))

theorem Compute.pairing (l : Compute Γ t f α k d) (r : Compute Γ t f β k e) :
    Compute Γ t f (pair α β) (k+1) (2^225+e+d) := by
  intro u Δ g s i A body
  rw [← Nat.add_assoc,← Nat.add_assoc]
  apply l i A
  intro w Θ h j x hx
  apply r (Force.comp i j) (A.map j)
  intro v Ξ b r' y hy
  refine Tree.withPair (t:=t) ((A.map j).map r') (hx.map r') hy ?_
  intro p Ω a w' z tree _
  exact body (Force.comp j (Force.comp r' w')) z tree

theorem Compute.adding (l : Compute Γ t f α k d) (r : Compute Γ t f β k e) :
    Compute Γ t f (plus α β) (k+1) (2^225+e+d) := by
  intro u Δ g s i A body
  rw [← Nat.add_assoc,← Nat.add_assoc]
  apply l i A
  intro w Θ h j x hx
  apply r (Force.comp i j) (A.map j)
  intro v Ξ b r' y hy
  refine Tree.withAdd (t:=t) ((A.map j).map r') (hx.map r') hy ?_
  intro p Ω a w' z tree _
  exact body (Force.comp j (Force.comp r' w')) z tree

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCompute

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableIndex
section




/-! # Turning a semantic table address into a compiled arithmetic expression -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open AddSeed (Pf pad get extra)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (E P)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Alignment (Address)
open private Line.rename_num Line.rename_comp
  from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {C : SortContext sig} {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage C m} {f : Fin m → Fin n}
  {x y z a r i h w v M q l L c b u s B o : Fin n} {Q : HF.Formula n}
  {α β γ : E}

open MatrixEval.Coding (pair)

def addressExpr (j : Nat) (α β γ : E) :=
  pair (.lit j) (pair α (pair β γ))

theorem withAddress {width : Nat} (A : Base Γ) (tag : j ≤ 31)
    (az : Tree Γ t.slots f t.reg α z width)
    (aa : Tree Γ t.slots f t.reg β a width)
    (ab : Tree Γ t.slots f t.reg γ b width)
    (addr : Address Γ j i z a b h r w)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Tree Δ t.slots f t.reg (addressExpr j α β γ) i (width+3) → Strong.Pf Δ Q d) :
    Strong.Pf Γ Q (d+30000) := by
  let X := [numeralF h j,pairF h r i,pairF z w r,pairF a b w]
  let Θ := X ++ Γ
  have e : Force.extend id Γ Θ :=
    fun p u => List.mem_append_right _ (Force.sameContext Γ p u)
  have row (k : Fin 4) {c : Nat} : Pf Θ (X.get k) c :=
    get (List.mem_append_left _ (List.get_mem X k))
  have nh := literalNumber (x:=h) (A.map e).facts tag (row 0)
  have nr := MP.Witness.Reach.Grow.outputGuard (x:=z) (y:=w) (z:=r) (row 2)
  have nw := MP.Witness.Reach.Grow.outputGuard (x:=a) (y:=b) (z:=w) (row 3)
  have ni := MP.Witness.Reach.Grow.outputGuard (x:=h) (y:=r) (z:=i) (row 1)
  let N := [number h,number r,number w,number i]
  have v : Force.extend id Θ (N++Θ) :=
    fun p u => List.mem_append_right _ (Force.sameContext Θ p u)
  have g : Force.extend id Γ (N++Θ) := Force.comp e v
  have num (k : Fin 4) : Pf (N++Θ) (N.get k) 512 :=
    get (List.mem_append_left _ (List.get_mem N k))
  have old (k : Fin 4) {c : Nat} : Pf (N++Θ) (X.get k) c := by
    have t := Values.carry v (row k (c:=c))
    rw [renameId] at t
    exact t
  have w₀ := Tree.node (x:=a) (y:=b) (z:=w) (num 2) (old 3)
    (aa.map g) (ab.map g)
  have r₀ := Tree.node (x:=z) (y:=w) (z:=r) (num 1) (old 2)
    ((az.map g).raise (Nat.le_succ width)) w₀
  have out := body g (.node (x:=h) (y:=r) (num 3) (old 1)
    (.lit (num 0) tag (old 0)) r₀)
  have h₀ : Strong.Pf Θ Q (25000+d) := by
    refine out.supplyAll le_rfl ?_
    simp only [N,List.cons_append,List.nil_append,List.forall_mem_cons]
    exact ⟨nh.enlarge (by decide) (by omega),nr.enlarge (by decide) (by decide),
      nw.enlarge (by decide) (by decide),ni.enlarge (by decide) (by decide),
      fun _ hx => Strong.get hx⟩
  refine Strong.pad (h₀.supplyAll (e:=24) le_rfl ?_) (by omega)
  simp only [Θ,X,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨addr.label,addr.outer,addr.middle,addr.inner,fun _ hx => Strong.get hx⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableIndex

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableUnit
section


/-! # A common unit for the three successor operations in a table entry -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open AddSeed (Pf pad get extra)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (E P)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Alignment (Address)
open private Line.rename_num Line.rename_comp
  from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {C : SortContext sig} {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage C m} {f : Fin m → Fin n}
  {x y z a r i h w v M q l L c b u s B o : Fin n} {Q : HF.Formula n}
  {α β γ : E}

open Row.Rejection.Flag (unitTest outputGuard rightGuard addAtOne)
open private Line.rename_prod from Hub.ClassCost

private theorem atZero (A : Base Γ) (size : depth Q ≤ 2^245)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (number 0) 0 → Pf Δ (empty 0) 0 →
      Strong.Pf Δ (rename Fin.succ Q) d) :
    Strong.Pf Γ Q (d+1000) := by
  let N := number (0 : Fin (n+1))
  let S := empty (0 : Fin (n+1))
  let R := andF N S
  let Θ := R :: Γ.map (rename Fin.succ)
  have j := Force.comp (Strong.bind Γ R) (Force.comp (Force.addContext Θ N)
    (Force.addContext (N :: Θ) S))
  have h : Strong.Pf Θ R 0 := Strong.get List.mem_cons_self
  have u := go j (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have c : price R ≤ Strong.K := of_decide_eq_true rfl
  have z := (u.inlineProof (Strong.extra N (h.right c))).inlineProof (h.left c)
  have t : Strong.Pf Γ (ex R) 376 := (Values.zero A.facts.data).enlarge (by decide) le_rfl
  have k : price Q + 64 ≤ Strong.K := by unfold price Strong.K; omega
  exact Strong.pad (t.exE (q:=Q) (p:=R) z (of_decide_eq_true rfl) k) (by omega)

structure Steps (Γ : List (HF.Formula n)) (o i s u B v c : Fin n) : Prop where
  one : Pf Γ (numeralF o 1) 24
  num : Pf Γ (number o) 512
  first : Pf Γ (plus i o s) 48
  next : Pf Γ (plus u o B) 48
  last : Pf Γ (plus v o c) 48

private theorem install (A : Base Γ) (m : Mod Γ M i s u B) (sc : Pf Γ (successor v c) 0)
    (nv : Strong.Pf Γ (number v) 512) (zero : Pf Γ (empty x) 0)
    (unit : Pf Γ (successor x o) 0) (no : Pf Γ (number o) 0)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Steps Δ o i s u B v c → Strong.Pf Δ Q d) : Strong.Pf Γ Q (d+8000) := by
  let X := [numeralF o 1,plus i o s,plus u o B,plus v o c]
  have e : Force.extend id Γ (X++Γ) :=
    fun p h => List.mem_append_right _ (Force.sameContext Γ p h)
  have row (k : Fin 4) {j : Nat} : Pf (X++Γ) (X.get k) j :=
    get (List.mem_append_left _ (List.get_mem X k))
  have out := go e ⟨row 0,pad (Values.num e no) (by decide),row 1,row 2,row 3⟩
  have z : Strong.Pf Γ (numeralF x 0) 0 := by rw [numeralF]; exact zero.enlarge (by decide) le_rfl
  have h : Strong.Pf Γ (successor x o) 24 := unit.enlarge (by decide) (by decide)
  have nu := outputGuard (m.product.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
  refine Strong.pad (out.supplyAll (e:=8000) le_rfl ?_) (by omega)
  simp only [X,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨Strong.pad (unitTest z h) (by decide),
    addAtOne A z h (m.ni.enlarge (by decide) le_rfl) (m.first.enlarge (by decide) le_rfl),
    addAtOne A z h nu (m.last.enlarge (by decide) le_rfl),
    addAtOne A z h nv (sc.enlarge (by decide) le_rfl),fun _ hx => Strong.get hx⟩

theorem withSteps (A : Base Γ) (m : Mod Γ M i s u B)
    (sc : Pf Γ (successor v c) 0) (prod : Pf Γ (prodF q B v) 0)
    (sq : depth Q ≤ 2^245)
    (body : ∀ {m' : Nat} {Δ : List (HF.Formula m')} {g : Fin n → Fin m'},
      Force.extend g Γ Δ → ∀ o, Steps Δ o (g i) (g s) (g u) (g B) (g v) (g c) →
      Strong.Pf Δ (rename g Q) d) : Strong.Pf Γ Q (d+10000) := by
  refine Strong.pad (atZero (d:=d+9000) A sq ?_) (by omega)
  intro Θ e nz zero
  refine Strong.pad (Trail.nextNumber (d:=d+8000) (A.map e) nz
    (by rw [depth_rename]; exact sq) ?_) (by omega)
  intro r Δ g w o no unit
  have ext := Force.comp e w
  have nv := outputGuard (prod.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
  rw [Line.rename_comp]
  refine install (d:=d) (A.map ext) (m.map ext) (Values.succMap ext sc)
    (MP.numMap ext nv) (Values.carry w zero) unit no ?_
  intro Ω j steps
  have final := Force.comp ext j
  exact body final o steps

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableUnit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableProduct
section


/-! # The exact multiplication test at the quotient chosen by division -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open AddSeed (Pf pad get extra)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (E P)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Alignment (Address)
open private Line.rename_num Line.rename_comp
  from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {C : SortContext sig} {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage C m} {f : Fin m → Fin n}
  {x y z a r i h w v M q l L c b u s B o : Fin n} {Q : HF.Formula n}
  {α β γ : E}

open MatrixEval.Table (one times)
open Row.Rejection.Flag (outputGuard rightGuard)
open private Line.rename_plus from Hub.ClassCost

def productTest (α : E) :=
  let modulus := MatrixEval.Table.plus (times (.var 4) (MatrixEval.Table.plus α one)) one
  P.eq (.var 3) (MatrixEval.Table.plus (times (.var 11) modulus) one)

private theorem append {X : HF.Formula n} {Δ : List (HF.Formula n)}
    (p : Force.extend id Γ Δ) (h : Pf Γ X d) : Pf Δ X d := by
  have v := Values.carry p h
  rw [renameId] at v
  exact v

private theorem atProduct (A : Base Γ)
    (rc : Register t f 3 c) (rm : Register t f 4 M) (rq : Register t f 11 q)
    (nc : Pf Γ (number c) 512) (nM : Pf Γ (number M) 512) (nq : Pf Γ (number q) 0)
    (ix : Tree Γ t.slots f t.reg α i 19) (m : Mod Γ M i s u B)
    (prod : Pf Γ (prodF q B v) 0) (steps : Steps Γ o i s u B v c) :
    Fits Γ (t.view f (productTest α)) (2^230+512) := by
  let X := [number s,number u,number B,number v]
  let Δ := X ++ Γ
  have e : Force.extend id Γ Δ :=
    fun p h => List.mem_append_right _ (Force.sameContext Γ p h)
  have num (k : Fin 4) : Pf Δ (X.get k) 512 :=
    get (List.mem_append_left _ (List.get_mem X k))
  have unit {j : Nat} : Tree Δ t.slots f t.reg one o j :=
    .lit (append e steps.num) (by decide) (append e steps.one)
  have z : Tree Δ t.slots f t.reg
      (MatrixEval.Table.plus (times (.var 11) (MatrixEval.Table.plus
        (times (.var 4) (MatrixEval.Table.plus α one)) one)) one) c 24 := by
    exact Tree.add (x:=v) (y:=o) (append e nc) (append e steps.last)
      (Tree.mul (x:=q) (y:=B) (num 3) (pad (append e prod) (by decide))
        (.reg rq (pad (append e nq) (by decide)))
        (Tree.add (x:=u) (y:=o) (num 2) (append e steps.next)
          (Tree.mul (x:=M) (y:=s) (num 1) (pad (append e m.product) (by decide))
            (.reg rm (append e nM))
            (Tree.add (x:=i) (y:=o) (num 0) (append e steps.first) (ix.map e) unit)) unit)) unit
  intro size
  have out := Tree.checkVarWide (t:=t) (A.map e) rc (append e nc) z (by decide) size
  have p := m.product.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have r := prod.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  refine Strong.pad (out.supplyAll (e:=512) le_rfl ?_) (by decide)
  simp only [Δ,X,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨rightGuard p,outputGuard p,rightGuard r,outputGuard r,fun _ h => Strong.get h⟩

theorem productWide (A : Base Γ)
    (rc : Register t f 3 c) (rm : Register t f 4 M) (rq : Register t f 11 q)
    (nc : Pf Γ (number c) 512) (nM : Pf Γ (number M) 512) (nq : Pf Γ (number q) 0)
    (ix : Tree Γ t.slots f t.reg α i 19) (m : Mod Γ M i s u B)
    (sc : Pf Γ (successor v c) 0) (prod : Pf Γ (prodF q B v) 0) :
    Fits Γ (t.view f (productTest α)) (2^230+10512) := by
  intro sz
  refine withSteps (d:=2^230+512) A m sc prod sz ?_
  intro r Δ g e o steps
  have p := atProduct (A.map e) (rc.map g) (rm.map g) (rq.map g)
    (Values.num e nc) (Values.num e nM) (Values.num e nq)
    (ix.map e) (m.map e) (Unpair.prodMap e prod) steps
  rw [Stage.view,Line.rename_comp]
  exact p (by rw [Stage.view,depth_rename] at sz ⊢; exact sz)

theorem product (A : Base Γ)
    (rc : Register t f 3 c) (rm : Register t f 4 M) (rq : Register t f 11 q)
    (nc : Pf Γ (number c) 512) (nM : Pf Γ (number M) 512) (nq : Pf Γ (number q) 0)
    (ix : Tree Γ t.slots f t.reg α i 6) (m : Mod Γ M i s u B)
    (sc : Pf Γ (successor v c) 0) (prod : Pf Γ (prodF q B v) 0) :
    Fits Γ (t.view f (productTest α)) (2^230+10512) :=
  productWide A rc rm rq nc nM nq (ix.raise (by decide)) m sc prod

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableProduct

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailCloseBind
section


/-! # Bounded universal checks in the two comparison scanners

Each group of variables is passed to a proof in the extended context.
The same expansion can then be used at different initial stages.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail.Stage
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P E)
open MatrixEval.RejectPath
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename)
open Strong (Pf K get pad)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {B : SortContext sig} {t : Stage B m} {f : Fin m → Fin n} {L : Fin n}
  {p q : P}

theorem Limit.map {r : Nat} (h : t.Limit f L) (g : Fin n → Fin r) :
    t.Limit (g ∘ f) (g L) := by
  obtain ⟨i,a,rfl⟩ := h
  exact ⟨i,a,rfl⟩

theorem bounded {j : Nat} (lim : t.Limit f L)
    (run : ∀ {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r},
      Force.extend g Γ Δ → ∀ x, Small Δ (g L) x 0 →
        Fits Δ ((t.push j).view (Fin.cases x (g ∘ f)) p) d) :
    Fits Γ (t.view f (.all j p)) (d+8) := by
  apply check lim
  have e := Force.comp (Strong.bind Γ (number 0)) (Force.addContext _ (Probe.ltAt 0 L.succ))
  exact run e 0 ⟨get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩

def two (t : Stage B m) (i j : Nat) := (t.push i).push j

def args2 (f : Fin m → Fin n) (x y : Fin n) : Fin (m+2) → Fin n :=
  Fin.cases y (Fin.cases x f)

private theorem onHead {r : Nat} (g : Fin n → Fin r) (x : Fin n) (f : Fin m → Fin n) :
    g ∘ Fin.cases x f = Fin.cases (g x) (g ∘ f) :=
  funext (Fin.cases rfl (fun _ => rfl))

theorem args2Map {r : Nat} (g : Fin n → Fin r) (x y : Fin n) (f : Fin m → Fin n) :
    g ∘ args2 f x y = args2 (g ∘ f) (g x) (g y) := by
  unfold args2
  rw [onHead,onHead]

theorem twice {i j : Nat} (lim : t.Limit f L)
    (run : ∀ {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r},
      Force.extend g Γ Δ → ∀ x y, Small Δ (g L) x 0 → Small Δ (g L) y 0 →
        Fits Δ ((t.two i j).view (args2 (g ∘ f) x y) p) d) :
    Fits Γ (t.view f (.all i (.all j p))) (d+16) := by
  refine bounded (d:=d+8) lim ?_
  intro r Δ g a x hx
  refine bounded (d:=d) ((lim.map g).push x i) ?_
  intro s Θ k b y hy
  rw [onHead]
  exact run (Force.comp a b) (k x) y (hx.map b) hy

def four (t : Stage B m) := (t.two 16 17).two 18 19
def args4 (f : Fin m → Fin n) (a b x y : Fin n) :=
  args2 (args2 f a b) x y

def loop4 (p : P) : P := .all 16 (.all 17 (.all 18 (.all 19 p)))

theorem fourChecks (lim : t.Limit f L)
    (run : ∀ {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r},
      Force.extend g Γ Δ → ∀ a b x y,
      Small Δ (g L) a 0 → Small Δ (g L) b 0 → Small Δ (g L) x 0 → Small Δ (g L) y 0 →
        Fits Δ (t.four.view (args4 (g ∘ f) a b x y) p) d) :
    Fits Γ (t.view f (loop4 p)) (d+32) := by
  refine twice (d:=d+16) lim ?_
  intro r Δ g u a b ha hb
  refine twice (d:=d) (t:=t.two 16 17) (f:=args2 (g ∘ f) a b)
    (((lim.map g).push a 16).push b 17) ?_
  intro s Θ k v x y hx hy
  rw [args2Map]
  exact run (Force.comp u v) (k a) (k b) x y (ha.map v) (hb.map v) hx hy

def six (t : Stage B m) := (t.push 15).four.push 20
def args6 (f : Fin m → Fin n) (h a b x y k : Fin n) : Fin (m+6) → Fin n :=
  Fin.cases k (args4 (Fin.cases h f) a b x y)
def loop6 (p : P) : P := .all 15 (loop4 (.all 20 p))

theorem sixChecks (lim : t.Limit f L)
    (run : ∀ {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r},
      Force.extend g Γ Δ → ∀ h a b x y k,
      Small Δ (g L) h 0 → Small Δ (g L) a 0 → Small Δ (g L) b 0 →
      Small Δ (g L) x 0 → Small Δ (g L) y 0 → Small Δ (g L) k 0 →
        Fits Δ (t.six.view (args6 (g ∘ f) h a b x y k) p) d) :
    Fits Γ (t.view f (loop6 p)) (d+48) := by
  refine bounded (d:=d+40) lim ?_
  intro r Δ g u h hh
  refine fourChecks (d:=d+8) ((lim.map g).push h 15) ?_
  intro s Θ l v a b x y ha hb hx hy
  rw [onHead]
  have hl := ((lim.map (l ∘ g)).push (l h) 15)
  refine bounded (d:=d) (t:=(t.push 15).four)
    (L:=l (g L)) (f:=args4 (Fin.cases (motive:=fun _ => Fin s) (l h) ((l ∘ g) ∘ f)) a b x y)
    ((((hl.push a 16).push b 17).push x 18).push y 19) ?_
  intro w Ξ j i k hk
  unfold args4
  rw [args2Map,args2Map,onHead]
  exact run (Force.comp (Force.comp u v) i) (j (l h)) (j a) (j b) (j x) (j y) k
    ((hh.map v).map i) (ha.map i) (hb.map i) (hx.map i) (hy.map i) hk

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail.Stage
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailCloseBind

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableWrite
section



/-! # Writing the row selected by a compressed comparison table

The quotient witness is obtained from divisibility. The depth and
the operands of the row may be arbitrary expressions in the scanner's
other registers. All three trees survive installation of register 11.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open AddSeed (Pf pad get extra)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (E P)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Alignment (Address)
open private Line.rename_num Line.rename_comp
  from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {C : SortContext sig} {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage C m} {f : Fin m → Fin n}
  {x y z a r i h w v M q l L c b u s B o : Fin n} {Q : HF.Formula n}
  {α β γ : E}

private theorem smallQuotient (A : Base Γ)
    (nq : Pf Γ (number q) 0) (nc : Pf Γ (number c) 512) (nL : Pf Γ (number L) 512)
    (qc : Pf Γ (.mem q c) 0) (cl : Pf Γ (.mem c L) 0) : Trail.Small Γ L q (2^230) := by
  have u := Difference.trans A.facts.data A.facts.difference nc nL
    (pad qc (by decide)) (pad cl (by decide))
  have k := Force.addContext Γ (HF.Formula.mem q L)
  have p := ltFrom (A.facts.map k) (pad (extra _ nq) (by decide)) (extra _ nL)
    (get List.mem_cons_self)
  exact ⟨nq.enlarge (by decide) (by decide), (p.inlineProof u).enlarge (by decide) (by decide)⟩

private theorem actual (A : Base Γ) (lim : t.Limit f L)
    (rl : Register t f 2 l) (rc : Register t f 3 c) (rm : Register t f 4 M)
    (nl : Pf Γ (number l) 512) (nM : Pf Γ (number M) 512)
    (nc : Pf Γ (number c) 512) (nL : Pf Γ (number L) 512)
    (cl : Pf Γ (.mem c L) 0) (sc : Pf Γ (successor v c) 0)
    (ix : Tree Γ t.slots f t.reg (addressExpr j α β γ) i 19)
    (fresh : avoids 11 (addressExpr j α β γ))
    (m : Mod Γ M i s u B) (il : Pf Γ (.mem i l) 0)
    (nq : Pf Γ (number q) 0) (qc : Pf Γ (.mem q c) 0) (prod : Pf Γ (prodF q B v) 0) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ)) (2^230+11000) := by
  have l := Tree.checkLessWide (t:=t) (k:=0) A ix (.reg rl nl) (pad il (by decide))
    (by decide) (by decide)
  have rq : Register (t.push 11) (Fin.cases q f) 11 q := ⟨.here,rfl,rfl⟩
  have p := productWide A (rc.push q (by decide)) (rm.push q (by decide)) rq nc nM nq
    (ix.install q fresh) m sc prod
  have h := Stage.pick (j:=11) (p:=productTest (addressExpr j α β γ)) lim
    (smallQuotient A nq nc nL qc cl) p
  exact (Stage.both l h).pad (by decide)

theorem writeWide (A : Base Γ) (lim : t.Limit f L)
    (rl : Register t f 2 l) (rc : Register t f 3 c) (rm : Register t f 4 M)
    (nl : Pf Γ (number l) 512) (nM : Pf Γ (number M) 512)
    (nc : Pf Γ (number c) 512) (nL : Pf Γ (number L) 512)
    (cl : Pf Γ (.mem c L) 0) (sc : Pf Γ (successor v c) 0) (tag : j ≤ 31)
    (az : Tree Γ t.slots f t.reg α z 16) (aa : Tree Γ t.slots f t.reg β a 16)
    (ab : Tree Γ t.slots f t.reg γ b 16)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (addr : Address Γ j i z a b h r w)
    (m : Mod Γ M i s u B) (il : Pf Γ (.mem i l) 0) (div : Strong.Pf Γ (Div B v) d) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ)) (max d (2^230 + 2^226) + 2^224) := by
  intro sz
  refine Strong.pad (Alignment.withQuotient (d:=2^230+41000) A m sc div sz ?_) (by omega)
  intro r Δ g ext q nq qc prod
  rw [Stage.view,Line.rename_comp]
  have small : depth (t.view (g ∘ f) (MatrixEval.Table.row j α β γ)) ≤ 2^245 := by
    rw [Stage.view,depth_rename] at sz ⊢
    exact sz
  have h := A.map ext
  refine withAddress (t:=t) (d:=2^230+11000) h tag
    (az.map ext) (aa.map ext) (ab.map ext) (addr.map ext) ?_
  intro Θ e ix
  have a := Force.comp ext e
  have fresh : avoids 11 (addressExpr j α β γ) := ⟨trivial,fz,fa,fb⟩
  exact actual (A.map a) (lim.map g) (rl.map g) (rc.map g) (rm.map g)
    (Values.num a nl) (Values.num a nM) (Values.num a nc) (Values.num a nL)
    (Values.carry a cl) (Values.succMap a sc) ix fresh (m.map a) (Values.carry a il)
    (Values.num e nq) (Values.carry e qc) (Unpair.prodMap e prod) small

theorem write (A : Base Γ) (lim : t.Limit f L)
    (rl : Register t f 2 l) (rc : Register t f 3 c) (rm : Register t f 4 M)
    (nl : Pf Γ (number l) 512) (nM : Pf Γ (number M) 512)
    (nc : Pf Γ (number c) 512) (nL : Pf Γ (number L) 512)
    (cl : Pf Γ (.mem c L) 0) (sc : Pf Γ (successor v c) 0) (tag : j ≤ 31)
    (az : Tree Γ t.slots f t.reg α z 3) (aa : Tree Γ t.slots f t.reg β a 3)
    (ab : Tree Γ t.slots f t.reg γ b 3)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (addr : Address Γ j i z a b h r w)
    (m : Mod Γ M i s u B) (il : Pf Γ (.mem i l) 0) (div : Strong.Pf Γ (Div B v) d) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ)) (max d (2^230 + 2^226) + 2^224) :=
  writeWide A lim rl rc rm nl nM nc nL cl sc tag
    (az.raise (by decide)) (aa.raise (by decide)) (ab.raise (by decide)) fz fa fb addr m il div

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableWrite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableStrict
section



/-! # Strict growth of comparison addresses

When both inputs increase strictly, the larger input also increases
strictly. The two resulting codes lie in disjoint successive square
intervals, even if the order of the inputs changes. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Tag.Shell
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open Unpair (plusMap prodMap before plusNumber splitAt)
open Values (num carry succMap)
open GraphKit (depth depth_and depth_ex)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s w : Fin n}

private theorem betweenNext (A : Numeric Γ) (L : RowAt Γ k p q z x y) (R : RowAt Γ l r s w i j)
    (lt : Pf Γ (.mem k l) 24) (su : Pf Γ (successor k a) 24) (na : Pf Γ (number a) 24)
    (t : Pf Γ (plus q a b) 48) (nb : Pf Γ (number b) 24) : Pf Γ (.mem z w) (2^223+2^219) := by
  have g := L.upper A su t
  have m := L.next A su t
  have le := Unpair.successorBelow A.facts.data (Sum.comparisons A) su R.index lt
  let P := prodF a a b
  let Q := before a l
  have B := A.map (Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q))
  have e := squares (a:=a) (b:=l) (p:=b) (q:=r) B (extra _ (extra _ (pad na (by decide))))
    (extra _ (extra _ R.index)) (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (extra _ (extra _ R.square))
  have w := (e.inlineProof (extra P le)).inlineProof m
  have v := Strict.strictWeak A.facts (pad nb (by decide)) (Commutative.mulNumber R.square) g w
  have u := Strict.strictWeak A.facts (Commutative.mulNumber R.square) R.value v (R.lower A)
  exact pad u (by decide)

theorem separated (A : Numeric Γ) (L : RowAt Γ k p q z x y) (R : RowAt Γ l r s w i j)
    (lt : Pf Γ (.mem k l) 24) : Pf Γ (.mem z w) (2^223+2^220) := by
  refine pad (Values.pickSucc (p:=.mem z w) (e:=2^223+2^219+100) A.facts.data L.index
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f h a na su
  have nq : Pf Γ (number q) 512 := pad (plusNumber L.middle) (by decide)
  refine pad (Values.pick (p:=.mem (f z) (f w)) (e:=2^223+2^219) Values.addSize
    ((A.facts.data.map h).sum (num h nq) (pad na (by decide))) (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Δ' g h' b nb t
  have J := Force.comp h h'
  have su' := succMap h' su
  have na' := num h' na
  have t' : Pf Δ' (plus (g (f q)) (g a) b) 48 := pad t (by decide)
  exact betweenNext (a:=g a) (b:=b) (A.map J) (L.map J) (R.map J) (carry J lt) su' na' t' nb

private theorem maxStrict (A : Numeric Γ) (L : RowAt Γ k p q z x y)
    (R : RowAt Γ l r s w i j) (a : Pf Γ (.mem x i) 0) (b : Pf Γ (.mem y j) 0) :
    Pf Γ (.mem k l) 66000 := by
  have c := R.index
  cases L.part with
  | low _ _ _ =>
    cases R.part with
    | low _ _ _ => exact pad b (by decide)
    | high _ h f => exact pad (Strict.strictWeak A.facts (Difference.guards f).2 c b h) (by decide)
  | high _ _ _ =>
    cases R.part with
    | low _ h f =>
      exact pad (Difference.trans A.facts.data A.facts.difference (Difference.guards f).2 c
        (pad a (by decide)) (pad h (by decide))) (by decide)
    | high _ _ _ => exact pad a (by decide)

theorem pairGrowth (A : Numeric Γ) (L : RowAt Γ k p q z x y)
    (R : RowAt Γ l r s w i j) (a : Pf Γ (.mem x i) 0) (b : Pf Γ (.mem y j) 0) :
    Pf Γ (.mem z w) (2^223+2^221) := by
  have e := Force.addContext Γ (.mem k l)
  have u := separated (A.map e) (L.map e) (R.map e) (get List.mem_cons_self)
  exact pad (u.inlineProof (maxStrict A L R a b)) (by decide)

open private Line.rename_pair from Hub.ClassCost

private theorem absurd (A : Numeric Γ) (a : Pf Γ (.mem x i) 0)
    (eq : Pf Γ (.eq x i) d) : Pf Γ .bot (d+64) := by
  have E := A.facts.data.basis.env
  have v := ap (E.mem eq (E.refl i)) a
  have no : Deriv Γ (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp A.facts.data.basis.reg
  exact ((((no.allE i).allE i).mp v).mp v).enlarge (of_decide_eq_true rfl) (by omega)

/-- Both projections strictly increasing suffice. Use the existing
equational case eliminator with the impossible equality x=i as target. -/
theorem pairStrict (A : Numeric Γ) (g : Pf Γ (pairF x y z) 0) (h : Pf Γ (pairF i j w) 0)
    (a : Pf Γ (.mem x i) 0) (b : Pf Γ (.mem y j) 0) : Pf Γ (.mem z w) (2^224) := by
  let P := (HF.Formula.mem z w).imp .bot
  have e := Force.addContext Γ P
  have B := A.map e
  have contra : Pf (P::Γ) (.eq x i) (2^223+2^222) := by
    refine pad (expose (d:=2^223+2^221+5300) B (extra P g) ?_) (by decide)
    intro m Δ f c k p q L
    have H := carry c (extra P h)
    rw [Line.rename_pair] at H
    refine expose (d:=2^223+2^221+200) (B.map c) H ?_
    intro m' Θ u d l r s R
    have t := Force.comp c d
    have lt := pairGrowth (B.map t) (L.map d) R (carry t (extra _ a)) (carry t (extra _ b))
    have no : Pf Θ ((HF.Formula.mem (u (f z)) (u (f w))).imp .bot) 0 :=
      get (t P List.mem_cons_self)
    exact (extra ((HF.Formula.eq (u (f x)) (u (f i))).imp .bot) (ap no lt)).impI.classical.enlarge
      (of_decide_eq_true rfl) (by decide)
  exact (absurd B (extra P a) contra).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Tag.Shell
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableStrict

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingSpan
section


/-! # Two sums and a successor put the requested index inside the table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open SetArithmetic (rename)
open Strong (Pf pad)
open DecoderArithmetic.Values (num)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open GraphKit (depth_and depth_ex)
open Strong (get fit room extra)
open private Line.rename_pair Line.rename_plus Line.rename_num
  from Hub.ClassCost
open Alignment (Compressed code)
open private Line.rename_comp from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n d : Nat} {Γ : List (HF.Formula n)} {q : HF.Formula n}
  {U T D r l c b s : Fin n} {insert : Bool}

variable {x y z : Fin n}

open DecoderArithmetic.Unpair (plusMap)

theorem withSpan (A : Base Γ)
    (nz : AddSeed.Pf Γ (number z) 512) (ez : AddSeed.Pf Γ (numeralF z 0) 24)
    (nx : AddSeed.Pf Γ (number x) 512) (ny : AddSeed.Pf Γ (number y) 512)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ r i a, AddSeed.Pf Δ (number r) 0 →
      Span Δ r (f z) i a (f x) (f y) → Pf Δ .bot d) :
    Pf Γ .bot (d+9000) := by
  refine pad (add (d:=d+4700) A nz nx ?_) (by omega)
  intro Δ e ni first
  refine pad (add (d:=d+1300) (A.map e) (AddSeed.pad ni (by decide)) (num e ny) ?_) (by omega)
  intro Θ j na last
  have t := Force.comp e j
  refine Trail.nextNumber (Q:=.bot) (d:=d+300) (A.map t) na (of_decide_eq_true rfl) ?_
  intro m Ξ g k r nr step
  let w := HF.Formula.mem (g 0) r
  have a := Force.addContext Ξ w
  have l := Force.comp k a
  have h := Force.comp t l
  have u := DecoderArithmetic.Values.carry h ez
  rw [Line.rename_num] at u
  have ii := Force.comp j l
  have m₂ := num ii ni
  have m₃ := plusMap ii first
  have out := use h r (g (Fin.succ 0)) (g 0) (num a nr)
    ⟨AddSeed.pad (num a nr) (by decide), num h nz,num h nx,num h ny,
      AddSeed.pad m₂ (by decide),
      AddSeed.pad (num l na) (by decide),u,
      AddSeed.pad m₃ (by decide),
      AddSeed.pad (plusMap l last) (by decide),AddSeed.get List.mem_cons_self⟩
  have eq := (A.map (Force.comp t k)).facts.data.basis.env.refl (g 0)
  have b := DecoderArithmetic.Unpair.right (p:=.mem (g 0) (g 0)) eq
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have m₁ := AddSeed.ap (AddAdvance.successorTest (AddSeed.pad step (by decide)) (g 0)).2 b
  exact pad (out.inlineProof (m₁.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingSpan

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingBuild
section




/-! # Constructing the four scanner witnesses before the search

The semantic comparison set is separated on l. Its arithmetic code uses
the product v, while the scanner wants c = v + 1. Taking the maximum of
r, l, c, M after this successor step protects all four slots through a
later invocation of the scanner.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open SetArithmetic (rename)
open Strong (Pf pad)
open DecoderArithmetic.Values (num)
open Alignment (Compressed code)
open private Line.rename_comp from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n d : Nat} {Γ : List (HF.Formula n)} {q : HF.Formula n}
  {U T D r l c b s : Fin n} {insert : Bool}

theorem withPacket (A : Base Γ) (nr : AddSeed.Pf Γ (number r) 0)
    (nl : AddSeed.Pf Γ (number l) 0) (nc : AddSeed.Pf Γ (number c) 0)
    (nb : AddSeed.Pf Γ (number b) 0) (sz : depth q ≤ 2^245)
    (use : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → ∀ s,
      Packet Δ s r l c b → Pf Δ q d) :
    Pf Γ q (d+24000) := by
  let xs := [r,l,c,b]
  have nums : ∀ x ∈ xs, AddSeed.Pf Γ (number x) 0 := by
    intro x h
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> assumption
  refine Trail.maximum A xs nr nums sz ?_
  intro Δ e s ns bound
  have make : ∀ x ∈ xs, Entry Δ s x := by
    intro x hx
    exact ⟨AddSeed.pad (num e (nums x hx)) (by decide),
      AddSeed.pad (bound x hx) (by change 2^223 * 4 + 4 ≤ 2^227; decide)⟩
  exact use e s ⟨ns,make _ (by simp [xs]), make _ (by simp [xs]),
    make _ (by simp [xs]),make _ (by simp [xs])⟩

theorem build (A : Base Γ) (G : Ground Γ U) (fees : Paid Γ additional)
    (nr : AddSeed.Pf Γ (number r) 0) (nl : AddSeed.Pf Γ (number l) 0)
    (T D x : Fin n) (sz : depth q ≤ 2^245)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s M v c, Packet Δ s (g r) (g l) c M →
      AddSeed.Pf Δ (number M) 0 → AddSeed.Pf Δ (number v) 0 →
      AddSeed.Pf Δ (number c) 0 → AddSeed.Pf Δ (successor v c) 0 →
      Compressed Δ insert (g U) (g T) (g D) (g x) (g l) M v → Pf Δ (rename g q) d) :
    Pf Γ q (max (d+25000) (2^232+2^230)+10100) := by
  have test : code insert ∈ additional := by cases insert <;> simp [additional]
  refine Alignment.withCompressed (d:=d+25000) A G
    (fees.tests _ (by simp [additional])) (fees.tests _ (by simp [additional]))
    (fees.tests _ test) (AddSeed.pad nl (by decide)) T D x sz ?_
  intro m Δ f e M v nM nv H
  have sz' : depth (rename f q) ≤ 2^245 := by rw [depth_rename]; exact sz
  refine Trail.nextNumber (d:=d+24000) (A.map e) nv sz' ?_
  intro k Θ g i c nc sc
  have j := Force.comp e i
  refine withPacket (A.map j) (num j nr) (num j nl) nc (num i nM)
    (by rw [depth_rename];exact sz') ?_
  intro Ξ h s packet
  have v' := Force.comp j h
  have sc' := DecoderArithmetic.Values.carry h sc
  rw [renameId] at sc'
  have nm := num h (num i nM)
  have nv' := num h (num i nv)
  have z := use v' s (g M) (g v) c packet nm nv'
    (num h nc) sc' ((H.map i).map h)
  rw [Line.rename_comp]
  exact z

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingBuild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingLength
section



/-! # A length for the comparison table

Use the numeral 31 already present at every decoder row. This covers both
kinds of instance addresses and all five kinds of unary addresses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open SetArithmetic (rename)
open Strong (Pf pad)
open DecoderArithmetic.Values (num)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open GraphKit (depth_and depth_ex)
open Strong (get fit room extra)
open private Line.rename_pair Line.rename_plus Line.rename_num
  from Hub.ClassCost
open Alignment (Compressed code)
open private Line.rename_comp from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n d : Nat} {Γ : List (HF.Formula n)} {q : HF.Formula n}
  {U T D r l c b s : Fin n} {insert : Bool}

variable {x y z : Fin n}

variable {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}

def Length (Γ : List (HF.Formula n)) (r l : Fin n) : Prop :=
  ∃ p v t, AddSeed.Pf Γ (number t) 0 ∧ AddSeed.Pf Γ (numeralF t 31) 0 ∧
    AddSeed.Pf Γ (number p) 0 ∧ AddSeed.Pf Γ (number v) 0 ∧
    AddSeed.Pf Γ (pairF r r p) 0 ∧ AddSeed.Pf Γ (pairF r p v) 0 ∧
    AddSeed.Pf Γ (pairF t v l) 0

theorem Length.map (a : Length Γ r l) (i : Force.extend g Γ Δ) :
    Length Δ (g r) (g l) := by
  obtain ⟨p,v,t,nt,lit,np,nv,e₁,e₂,e₃⟩ := a
  have h := DecoderArithmetic.Values.carry i lit
  have u := DecoderArithmetic.Values.carry i e₁
  have w := DecoderArithmetic.Values.carry i e₂
  have y := DecoderArithmetic.Values.carry i e₃
  rw [Line.rename_num] at h
  rw [Line.rename_pair] at u w y
  exact ⟨g p,g v,g t,num i nt,h,num i np,num i nv,u,w,y⟩

private theorem fromLiteral (A : Base Γ) (nr : AddSeed.Pf Γ (number r) 0)
    (nt : AddSeed.Pf Γ (number x) 0) (lit : AddSeed.Pf Γ (numeralF x 31) 0)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ l, AddSeed.Pf Δ (number l) 0 →
      Length Δ (g r) l → Pf Δ .bot d) :
    Pf Γ .bot (d+9900) := by
  refine join (d:=d+6600) A (AddSeed.pad nr (by decide)) (AddSeed.pad nr (by decide)) ?_
  intro Θ e np ep
  refine join (d:=d+3300) (A.map e) (AddSeed.pad (num e nr) (by decide))
    (AddSeed.pad np (by decide)) ?_
  intro Ξ j nv ev
  have a := Force.comp e j
  refine join (d:=d) (A.map a) (AddSeed.pad (num a nt) (by decide))
    (AddSeed.pad nv (by decide)) ?_
  intro Φ k nl el
  have b := Force.comp j k
  have c := Force.comp a k
  have p := DecoderArithmetic.Values.carry b ep
  have v := DecoderArithmetic.Values.carry k ev
  have t := DecoderArithmetic.Values.carry c lit
  rw [Line.rename_pair] at p v
  rw [Line.rename_num] at t
  have t' := num c nt
  have p' := num b np
  exact use c 0 nl ⟨2,1,x.succ.succ.succ,t',t,p',num k nv,p,v,el⟩

theorem withLength {f : Fin 17 → Fin n}
    (e : Force.extend f seeded Γ) (nr : AddSeed.Pf Γ (number r) 0)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ l, AddSeed.Pf Δ (number l) 0 →
      Length Δ (g r) l → Pf Δ .bot d) :
    Pf Γ .bot (d+11000) := by
  have a := Recognize.numbers (rowOf lookupLaws)
  have z : Pf seeded (number 0) 96 := extra _ a.last
  have t : Pf seeded (numeralF 0 31) 204 := extra _ a.bound
  have h := Strong.carry e z
  have g := Strong.carry e t
  rw [Line.rename_num] at g
  let P := number (f 0)
  let R := numeralF (f 0) 31
  have k := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) R)
  have p : AddSeed.Pf (R :: P :: Γ) P 0 := AddSeed.get (.tail _ List.mem_cons_self)
  have j : AddSeed.Pf (R :: P :: Γ) R 0 := AddSeed.get List.mem_cons_self
  have b : Pf (R :: P :: Γ) .bot (d+9900) := by
    refine fromLiteral (lookupBase.map (Force.comp e k)) (num k nr) p j ?_
    intro m Δ u i l nl len
    exact use (Force.comp k i) l nl len
  exact pad ((b.inlineProof (extra P g)).inlineProof h) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingLength

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableLength
section




/-! # Every requested address fits below the prechosen table length

The table length is J(31, J(R, J(R,R))). Three applications of strict
growth, starting at the innermost pair, place every comparison with
arguments below R and tag below 31 inside this one interval.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MP.Witness.Reach (Base)
open GraphKit (depth)
open Strong (Pf pad ap extra get)
open Alignment (Address)
variable {n d e j : Nat} {Γ : List (HF.Formula n)} {x y a b z w i l h r R : Fin n}

theorem insidePair (A : Base Γ) (p : Pf Γ (pairF x y z) 24)
    (q : AddSeed.Pf Γ (pairF a b w) 0)
    (l₁ : Pf Γ (.mem x a) d) (l₂ : Pf Γ (.mem y b) e) :
    Pf Γ (.mem z w) (max (max d e) (2^224)+40) := by
  let P := pairF x y z
  let S := HF.Formula.mem x a
  let T := HF.Formula.mem y b
  have B := A.map (Force.comp (Force.addContext Γ P)
    (Force.comp (Force.addContext (P::Γ) S) (Force.addContext (S::P::Γ) T)))
  have k := MP.Tag.Shell.pairStrict (x:=x) (y:=y) (z:=z)
    ⟨B.facts,MP.Witness.Reach.Grow.laws B⟩
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.extra T (AddSeed.extra S (AddSeed.extra P q)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have u := Recognize.close (p:=T) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (k.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
  have v := Recognize.close (p:=S) (of_decide_eq_true rfl) (of_decide_eq_true rfl) u
  exact pad (ap (ap (v.inlineProof p) l₁) l₂) (by omega)

theorem Length.bound (a₀ : Length Γ R l) (A : Base Γ)
    (q : Address Γ j i z a b h r w) (hj : j < 31)
    (lz : Pf Γ (.mem z R) d) (la : Pf Γ (.mem a R) d) (lb : Pf Γ (.mem b R) d) :
    Pf Γ (.mem i l) (max d (2^225)+500) := by
  obtain ⟨p,v,t,_,lit,_,_,e₁,e₂,e₃⟩ := a₀
  let P := numeralF h j
  have B := A.map (Force.addContext Γ P)
  have y := literalLess (x:=h) B hj (by decide)
    (AddSeed.get List.mem_cons_self) (AddSeed.extra P (AddSeed.pad lit (by decide)))
  have ht := (y.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof q.label
  have k := insidePair A q.inner e₁ la lb
  have u := insidePair A q.middle e₂ lz k
  exact pad (insidePair A q.outer e₃ ht u) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableLength

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableOutput
section




/-! # Common register and capacity assumptions for positive tests

A client proving a semantic rule sees the actual address and the
corresponding modulus, with the strict length bound as a premise.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open AddSeed (Pf pad get extra)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (E P)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Alignment (Address)
open private Line.rename_num Line.rename_comp
  from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {C : SortContext sig} {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage C m} {f : Fin m → Fin n}
  {x y z a r i h w v M q l L c b u s B o : Fin n} {Q : HF.Formula n}
  {α β γ : E}

variable {R : Fin n} {r' : Nat} {Δ : List (HF.Formula r')} {g : Fin n → Fin r'}

structure Output (Γ : List (HF.Formula n)) (t : Stage C m) (f : Fin m → Fin n)
    (L R l M c v : Fin n) : Prop where
  A : Base Γ
  lim : t.Limit f L
  len : Register t f 2 l
  val : Register t f 3 c
  factor : Register t f 4 M
  nlen : Pf Γ (number l) 512
  nfactor : Pf Γ (number M) 512
  nval : Pf Γ (number c) 512
  nlim : Pf Γ (number L) 512
  small : Trail.Small Γ L c (2^230)
  succ : Pf Γ (successor v c) 0
  capacity : Length Γ R l

theorem Output.map (a : Output Γ t f L R l M c v) (e : Force.extend g Γ Δ) :
    Output Δ t (g ∘ f) (g L) (g R) (g l) (g M) (g c) (g v) :=
  ⟨a.A.map e,a.lim.map g,a.len.map g,a.val.map g,a.factor.map g,Values.num e a.nlen,
    Values.num e a.nfactor,Values.num e a.nval,Values.num e a.nlim,a.small.map e,
    Values.succMap e a.succ,a.capacity.map e⟩

def Issue (Γ : List (HF.Formula n)) (j : Nat) (z a b h l M v : Fin n) (d : Nat) : Prop :=
  ∀ {m' : Nat} {Δ : List (HF.Formula m')} {g : Fin n → Fin m'},
    Force.extend g Γ Δ → ∀ i r w s u B, Address Δ j i (g z) (g a) (g b) (g h) r w →
    Mod Δ (g M) i s u B → Pf Δ (.mem i (g l)) 0 → Strong.Pf Δ (Div B (g v)) d

theorem Output.below (a : Output Γ t f L R l M c v) :
    Strong.Pf Γ (.mem c L) (2^230+2^220) := by
  have e := Force.addContext Γ (ltAt c L)
  have p := ltTo (x:=c) (y:=L) (a.A.map e).facts (get List.mem_cons_self)
  exact (p.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof a.small.lt

theorem Output.atIndexWide (a₀ : Output Γ t f L R l M c v) (hj : j < 31)
    (az : Tree Γ t.slots f t.reg α z 16) (aa : Tree Γ t.slots f t.reg β a 16)
    (ab : Tree Γ t.slots f t.reg γ b 16)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (lz : Strong.Pf Γ (.mem z R) d) (la : Strong.Pf Γ (.mem a R) d)
    (lb : Strong.Pf Γ (.mem b R) d)
    (addr : Address Γ j i z a b h r w) (md : Mod Γ M i s u B)
    (issue : Issue Γ j z a b h l M v e) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ))
      (max (max d e) (2^230+2^226) + 2^224 + 600) := by
  intro size
  let C₀ := HF.Formula.mem c L
  let I := HF.Formula.mem i l
  have cap := a₀.capacity.bound a₀.A addr hj lz la lb
  have g : Force.extend id Γ (I::C₀::Γ) :=
    Force.comp (Force.addContext Γ C₀) (Force.addContext (C₀::Γ) I)
  have proof : Pf (I::C₀::Γ) I 0 := get List.mem_cons_self
  have y := issue g i r w s u B (addr.map g) (md.map g) proof
  have p := a₀.map g
  have out := writeWide p.A p.lim p.len p.val p.factor p.nlen p.nfactor p.nval p.nlim
    (get (.tail _ List.mem_cons_self)) p.succ (Nat.le_of_lt hj)
    (az.map g) (aa.map g) (ab.map g) fz fa fb (addr.map g) (md.map g) proof y size
  have active : Strong.Pf (C₀::Γ) (t.view f (MatrixEval.Table.row j α β γ))
      (max (max d e) (2^230+2^226) + 2^224 + 550) := by
    refine ((Strong.extra C₀ cap).cut out).enlarge ?_ (by omega)
    have sz : depth ((HF.Formula.mem i l).imp (t.view f (MatrixEval.Table.row j α β γ))) ≤
        2^245 + 4 := by rw [depth,depth]; omega
    exact max_le (max_le le_rfl (by change price ((HF.Formula.mem i l).imp (t.view f (MatrixEval.Table.row j α β γ))) ≤ Strong.K; unfold price Strong.K; omega)) le_rfl
  refine (a₀.below.cut active).enlarge ?_ (by omega)
  exact max_le (max_le le_rfl (by unfold price Strong.K; rw [depth,depth]; omega)) le_rfl

theorem Output.atIndex (a₀ : Output Γ t f L R l M c v) (hj : j < 31)
    (az : Tree Γ t.slots f t.reg α z 3) (aa : Tree Γ t.slots f t.reg β a 3)
    (ab : Tree Γ t.slots f t.reg γ b 3)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (lz : Strong.Pf Γ (.mem z R) d) (la : Strong.Pf Γ (.mem a R) d)
    (lb : Strong.Pf Γ (.mem b R) d)
    (addr : Address Γ j i z a b h r w) (md : Mod Γ M i s u B)
    (issue : Issue Γ j z a b h l M v e) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ))
      (max (max d e) (2^230+2^226) + 2^224 + 600) :=
  a₀.atIndexWide hj (az.raise (by decide)) (aa.raise (by decide)) (ab.raise (by decide)) fz fa fb
    lz la lb addr md issue

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableOutput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableSum
section


/-! # Obtaining all three address guards from one sum comparison -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open AddSeed (Pf pad)
variable {n j : Nat} {Γ : List (HF.Formula n)} {z a p b h R l i r w t : Fin n}

theorem separateSum (A : Base Γ)
    (_nz : Pf Γ (number z) 512) (_na : Pf Γ (number a) 512)
    (np : Pf Γ (number p) 512) (_nb : Pf Γ (number b) 512)
    (nh : Pf Γ (number h) 512) (nR : Pf Γ (number R) 512)
    (first : Pf Γ (plus z a p) 48) (last : Pf Γ (plus p b h) 48)
    (lt : Pf Γ (.mem h R) 48) :
    Pf Γ (.mem z R) (2^225) ∧ Pf Γ (.mem a R) (2^225) ∧ Pf Γ (.mem b R) (2^225) := by
  have F := A.facts
  have lp := MP.Strict.weakStrict F nh nR (Commutative.firstSum F.data F.compare F.difference last) lt
  have lb := MP.Strict.weakStrict F nh nR
    (Commutative.secondSum F.data F.compare F.left F.addInd F.ind F.difference last) lt
  have lz := MP.Strict.weakStrict F np nR (Commutative.firstSum F.data F.compare F.difference first) lp
  have la := MP.Strict.weakStrict F np nR
    (Commutative.secondSum F.data F.compare F.left F.addInd F.ind F.difference first) lp
  exact ⟨pad lz (by decide),pad la (by decide),pad lb (by decide)⟩

theorem Span.contains (q : Span Γ R z p h a b) (A : Base Γ)
    (len : Length Γ R l) (addr : Alignment.Address Γ j i z a b t r w) (hj : j < 31) :
    Strong.Pf Γ (.mem i l) (2^225+500) := by
  obtain ⟨u,v,c⟩ := separateSum A q.nz q.nx q.ni q.ny q.na q.nr q.first q.last q.hit
  exact len.bound A addr hj (u.enlarge (by decide) le_rfl) (v.enlarge (by decide) le_rfl)
    (c.enlarge (by decide) le_rfl)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableSum
