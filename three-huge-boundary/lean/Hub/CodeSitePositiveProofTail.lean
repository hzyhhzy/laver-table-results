import Hub.CodeSitePositiveNumeric
import Hub.CodeRowLogicSpecialDiv
import Hub.CodeSiteTagSchemeRules
import Hub.CodeRowLogicOpen
import Hub.CodeSiteTagReport
import Hub.CodeRowLogicReflMatrix
import Hub.CodeSiteTagSchemeIntro
import Hub.CodeRowBinderAlignPush

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofTail
section



/-! # Lookup in the tail of a numeric assignment

The read and write use the same numeral witnesses. The checked test
therefore carries the body of the variable down one stack cell.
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

open Prepared.Tag.Scheme (labelAt pairAt litTree mapped)
open SetArithmetic (three)
open private Line.rename_plus from Hub.ClassCost
open private DecoderArithmetic.Unpair.plusDepth from Hub.CodeAddSeedMul
open private renameId from Hub.CodeSetBlock

private theorem sumAt (A : Base Γ)
    (nx : AddSeed.Pf Γ (number x) 512) (ny : AddSeed.Pf Γ (number y) 512)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ → ∀ z,
      AddSeed.Pf Θ (number z) 0 → AddSeed.Pf Θ (plus (g x) (g y) z) 0 →
      Fits Θ (t.view (g ∘ f) p) d) :
    Fits Γ (t.view f p) (d+3400) := by
  intro size
  let P := t.view f p
  let N := P.imp .bot
  let i := Force.addContext Γ N
  have no : Pf (N::Γ) .bot (d+1+3300) := by
    refine Probe.Logic.Special.Counter.add (d:=d+1) (A.map i)
      (DecoderArithmetic.Values.num i nx) (DecoderArithmetic.Values.num i ny) ?_
    intro Θ j nz sum
    let e := Force.comp i j
    have w := mapped (g:=Fin.succ) (ρ:=f) (go e 0 nz sum) size
    exact ap (carry j (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)) w
  apply no.impI.classical.enlarge _ (by omega)
  change depth P ≤ _ at size
  simp only [price,Strong.K,N,depth]
  omega

private def tailBody : HF.Formula 11 :=
  .imp (numeralF 9 0) (.imp (numeralF 8 1) (.imp (plus 7 8 6)
    (.imp (pairF 9 6 5) (.imp (pairF 9 7 4) (.imp (pairF 3 2 1)
    (.imp (entryF 0 10 5 1 0) (entryF 0 10 4 2 0)))))))

def tailLaw := universals 1 10 tailBody

theorem tailSize : depth tailLaw ≤ 220 := by
  have s := entrySize (k:=0) (by decide) (10 : Fin 11) 5 1 0
  have t := entrySize (k:=0) (by decide) (10 : Fin 11) 4 2 0
  have a : depth (numeralF (9 : Fin 11) 0) ≤ 12 := by decide +kernel
  have b : depth (numeralF (8 : Fin 11) 1) ≤ 24 := by decide +kernel
  rw [tailLaw,universalsDepth,tailBody,depth,depth,depth,depth,depth,depth,depth,
    Row.MP.Tag.size,Row.MP.Tag.size,Row.MP.Tag.size,DecoderArithmetic.Unpair.plusDepth]
  omega

theorem useTail {o s u v : Fin n} (h : Pf Γ (accepts tailLaw W) 2048)
    (zz : AddSeed.Pf Γ (numeralF z 0) 0)
    (oo : AddSeed.Pf Γ (numeralF o 1) 0)
    (ss : AddSeed.Pf Γ (plus x o s) 0)
    (first : AddSeed.Pf Γ (pairF z s u) 0)
    (second : AddSeed.Pf Γ (pairF z x v) 0)
    (stack : AddSeed.Pf Γ (pairF y a w) 0) :
    Pf Γ (.imp (entryF 0 W u w b) (entryF 0 W v a b)) 2080 := by
  let ρ : Fin 11 → Fin n := Fin.cases b (Fin.cases w (Fin.cases a (Fin.cases y
    (Fin.cases v (Fin.cases u (Fin.cases s (Fin.cases x (three o z W))))))))
  have t := Deriv.specialiseBlock (n:=1) (m:=10) (ρ:=fun _ => W) (p:=tailBody)
    h ρ (Fin.cases rfl fun i => i.elim0) (by
      have sm := tailSize
      rw [tailLaw,universalsDepth] at sm
      unfold price K
      omega)
  simp only [tailBody,rename,Line.rename_num,Line.rename_pair,Line.rename_plus,entryMap] at t
  exact pad (ap (ap (ap (ap (ap (ap t (zz.enlarge (by decide) le_rfl))
    (oo.enlarge (by decide) le_rfl)) (ss.enlarge (by decide) le_rfl))
    (first.enlarge (by decide) le_rfl)) (second.enlarge (by decide) le_rfl))
    (stack.enlarge (by decide) le_rfl)) (by decide)

theorem checkTail (cl : Clause good tailLaw) :
    Check good tailTest (2^242) := by
  refine Check.pad (binary (d:=2^238) ?_) (by decide)
  intro n m Γ C t f W L l M v c B x y a b rx ry ra rb sx sy sa sb
  refine Fits.pad (labelAt (j:=0) (d:=2^237+300000) B.base (by decide) ?_) (by decide)
  intro r1 Δ1 g1 e1 z nz zero
  have m1 := e1
  refine Fits.pad (labelAt (j:=1) (d:=2^237+250000) (B.base.map m1) (by decide) ?_) (by decide)
  intro r2 Δ2 g2 e2 o no one
  have m2 := Force.comp m1 e2
  refine Fits.pad (sumAt (d:=2^237+200000) (B.base.map m2)
    ((sx.map m2).num.arithmetic) (AddSeed.pad no (by decide)) ?_) (by decide)
  intro r3 Δ3 g3 e3 s ns sum
  have m3 := Force.comp m2 e3
  refine Fits.pad (pairAt (d:=2^237+150000) (B.base.map m3)
    (AddSeed.pad (num (Force.comp e2 e3) nz) (by decide)) (AddSeed.pad ns (by decide)) ?_) (by decide)
  intro r4 Δ4 g4 e4 h nh first
  have m4 := Force.comp m3 e4
  refine Fits.pad (pairAt (d:=2^237+100000) (B.base.map m4)
    (AddSeed.pad (num (Force.comp (Force.comp e2 e3) e4) nz) (by decide)) ((sx.map m4).num.arithmetic) ?_) (by decide)
  intro r5 Δ5 g5 e5 k nk second
  have m5 := Force.comp m4 e5
  refine Fits.pad (pairAt (d:=2^237+50000) (B.base.map m5)
    ((sy.map m5).num.arithmetic) ((sa.map m5).num.arithmetic) ?_) (by decide)
  intro r6 Δ6 g6 e6 w nw stack
  have m6 := Force.comp m5 e6
  let F := g6 ∘ g5 ∘ g4 ∘ g3 ∘ g2 ∘ g1
  let f' := F ∘ f
  have t1 := (Force.comp (Force.comp (Force.comp (Force.comp e2 e3) e4) e5) e6)
  have p1 := DecoderArithmetic.Values.carry t1 zero
  rw [Line.rename_num] at p1
  have t2 := (Force.comp (Force.comp (Force.comp e3 e4) e5) e6)
  have p2 := DecoderArithmetic.Values.carry t2 one
  rw [Line.rename_num] at p2
  have t3 := (Force.comp (Force.comp e4 e5) e6)
  have p3 := DecoderArithmetic.Values.carry t3 sum
  rw [Line.rename_plus] at p3
  have t4 := (Force.comp e5 e6)
  have p4 := DecoderArithmetic.Values.carry t4 first
  rw [Line.rename_pair] at p4
  have t5 := e6
  have p5 := DecoderArithmetic.Values.carry t5 second
  rw [Line.rename_pair] at p5
  have tx : Tree Δ6 t.slots f' t.reg (.var 5) (F x) 15 :=
    .reg ((rx (by decide)).map F) (sx.map m6).num.arithmetic
  have ty : Tree Δ6 t.slots f' t.reg (.var 6) (F y) 16 :=
    .reg ((ry (by decide)).map F) (sy.map m6).num.arithmetic
  have ta : Tree Δ6 t.slots f' t.reg (.var 7) (F a) 16 :=
    .reg (ra.map F) (sa.map m6).num.arithmetic
  have tb : Tree Δ6 t.slots f' t.reg (.var 8) (F b) 16 :=
    .reg (rb.map F) (sb.map m6).num.arithmetic
  have tz := litTree (st:=t) (ρ:=f') (d:=15) (num t1 nz) p1 (by decide)
  have to1 := litTree (st:=t) (ρ:=f') (d:=15) (num t2 no) p2 (by decide)

  have ts := Tree.add (AddSeed.pad (num t3 ns) (by decide)) (AddSeed.pad p3 (by decide)) tx to1
  have th := Tree.node (AddSeed.pad (num t4 nh) (by decide)) (AddSeed.pad p4 (by decide))
    (tz.raise (by decide : 15 ≤ 16)) ts
  have tk := Tree.node (AddSeed.pad (num t5 nk) (by decide)) (AddSeed.pad p5 (by decide)) tz tx
  have tw := Tree.node (AddSeed.pad nw (by decide)) (AddSeed.pad stack (by decide)) ty ta
  have rule := useTail (b:=F b) (cl (B.map m6).ready.valid) p1 p2 p3 p4 p5 stack
  refine Fits.pad ((B.map m6).require (d:=2^234) (by decide : 0 ≤ 1)
    th tw (tb.raise (by decide : 16 ≤ 17))
    ⟨trivial,(by decide : 5 ≠ 11),trivial⟩
    ⟨(by decide : 6 ≠ 11),(by decide : 7 ≠ 11)⟩ (by decide : 8 ≠ 11) ?_) (by decide)
  intro Ω i prem
  have use := carry i rule
  rw [renameId] at use
  exact Fits.pad (((B.map m6).map i).write (by decide : 0 ≤ 1)
    (tk.map i) (ta.map i) (tb.map i)
    ⟨trivial, (by decide : 5 ≠ 11)⟩ (by decide : 7 ≠ 11) (by decide : 8 ≠ 11)
    (ap use prem)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofTail

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofNext
section


/-! # Checking the successor row
A successor requires a row for its argument. The small-output lemma
locates the witness in the actual interval searched by the test.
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

open Prepared.Tag.Scheme (labelAt pairAt litTree mapped)
open SetArithmetic (three)
open private Line.rename_plus from Hub.ClassCost
open private DecoderArithmetic.Unpair.plusDepth from Hub.CodeAddSeedMul
open private renameId from Hub.CodeSetBlock

def nextResult (W x a b o : Fin n) :=
  ex (andF (entryF 0 W.succ x.succ a.succ 0) (plus 0 o.succ b.succ))

theorem nextResultSize (W x a b o : Fin n) :
    depth (nextResult W x a b o) ≤ 198 := by
  have s := entrySize (k:=0) (by decide) W.succ x.succ a.succ 0
  rw [nextResult,depth_ex,depth_and,DecoderArithmetic.Unpair.plusDepth]
  omega

theorem nextResultMap (g : Fin n → Fin m) (W x a b o : Fin n) :
    rename g (nextResult W x a b o) = nextResult (g W) (g x) (g a) (g b) (g o) := by
  rw [nextResult,Line.rename_ex,Line.rename_and,entryMap,Line.rename_plus]
  rfl

private def nextBody : HF.Formula 10 :=
  .imp (numeralF 8 0) (.imp (numeralF 7 1) (.imp (numeralF 6 2)
    (.imp (pairF 5 8 4) (.imp (pairF 7 4 3) (.imp (pairF 6 3 2)
    (.imp (entryF 0 9 2 1 0) (nextResult 9 5 1 0 7)))))))

def nextLaw := universals 1 9 nextBody

theorem nextSize : depth nextLaw ≤ 220 := by
  have s := entrySize (k:=0) (by decide) (9 : Fin 10) 2 1 0
  have t := nextResultSize (9 : Fin 10) 5 1 0 7
  have a : depth (numeralF (8 : Fin 10) 0) ≤ 12 := by decide +kernel
  have b : depth (numeralF (7 : Fin 10) 1) ≤ 24 := by decide +kernel
  have c : depth (numeralF (6 : Fin 10) 2) ≤ 36 := by decide +kernel
  rw [nextLaw,universalsDepth,nextBody,depth,depth,depth,depth,depth,depth,depth,
    Row.MP.Tag.size,Row.MP.Tag.size,Row.MP.Tag.size]
  omega

theorem useNext {o s u v : Fin n} (h : Pf Γ (accepts nextLaw W) 2048)
    (zz : AddSeed.Pf Γ (numeralF z 0) 0)
    (oo : AddSeed.Pf Γ (numeralF o 1) 0)
    (ss : AddSeed.Pf Γ (numeralF s 2) 0)
    (first : AddSeed.Pf Γ (pairF x z u) 0)
    (second : AddSeed.Pf Γ (pairF o u v) 0)
    (code : AddSeed.Pf Γ (pairF s v w) 0) :
    Pf Γ (.imp (entryF 0 W w a b) (nextResult W x a b o)) 2080 := by
  let ρ : Fin 10 → Fin n := Fin.cases b (Fin.cases a (Fin.cases w (Fin.cases v
    (Fin.cases u (Fin.cases x (Fin.cases s (three o z W)))))))
  have t := Deriv.specialiseBlock (n:=1) (m:=9) (ρ:=fun _ => W) (p:=nextBody)
    h ρ (Fin.cases rfl fun i => i.elim0) (by
      have sm := nextSize
      rw [nextLaw,universalsDepth] at sm
      unfold price K
      omega)
  simp only [nextBody,rename,Line.rename_num,Line.rename_pair,nextResultMap,entryMap] at t
  exact pad (ap (ap (ap (ap (ap (ap t (zz.enlarge (by decide) le_rfl))
    (oo.enlarge (by decide) le_rfl)) (ss.enlarge (by decide) le_rfl))
    (first.enlarge (by decide) le_rfl)) (second.enlarge (by decide) le_rfl))
    (code.enlarge (by decide) le_rfl)) (by decide)

private def nextOut :=
  MatrixEval.Table.out (.both (MatrixEval.Table.t (.var 5) (.var 7) (.var 9))
    (.eq (.var 8) (.bin .add (.var 9) (.lit 1))))

private theorem putNext {o u : Fin n}
    (B : Frame Γ good W L l M v c t f)
    (rx : Register t f 5 x) (ra : Register t f 7 a) (rb : Register t f 8 b)
    (nx : Pf Γ (number x) 0) (na : Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
    (no : AddSeed.Pf Γ (number o) 0) (one : AddSeed.Pf Γ (numeralF o 1) 0)
    (hit : Pf Γ (entryF 0 W x a u) 0) (sum : Pf Γ (plus u o b) 0) :
    Fits Γ (t.view f nextOut) (2^233) := by
  have su := B.smallOutput (by decide : 0 ≤ 1) (pad nx (by decide)) (pad na (by decide)) hit
  let i := Force.addContext Γ (number u)
  let t' := t.push 9
  let f' : Fin (m+1) → Fin n := Fin.cases u f
  let B' := B.push u (show 4 < 9 by decide)
  let Θ := number u :: Γ
  have tx : Tree Θ t'.slots f' t'.reg (.var 5) x 16 :=
    .reg (rx.push u (by decide : 5 ≠ 9)) (AddSeed.extra _ nx.arithmetic)
  have ta : Tree Θ t'.slots f' t'.reg (.var 7) a 16 :=
    .reg (ra.push u (by decide : 7 ≠ 9)) (AddSeed.extra _ na.arithmetic)
  have tu : Tree Θ t'.slots f' t'.reg (.var 9) u 0 :=
    .reg ⟨.here,rfl,rfl⟩ (AddSeed.get List.mem_cons_self)
  have to1 := litTree (st:=t') (ρ:=f') (d:=0) (AddSeed.extra (number u) no)
    (AddSeed.extra (number u) one) (by decide)
  have read := (B'.map i).write (by decide : 0 ≤ 1) tx ta (tu.raise (by decide : 0 ≤ 16))
    (by decide : 5 ≠ 11) (by decide : 7 ≠ 11) (by decide : 9 ≠ 11)
    (extra (number u) hit)
  have eq := Tree.checkVar (t:=t') (f:=f') (B'.base.map i)
    (rb.push u (by decide : 8 ≠ 9)) (AddSeed.extra _ nb.arithmetic)
    (Tree.add (AddSeed.extra _ nb.arithmetic) (AddSeed.extra _ sum.arithmetic) tu to1) (by decide)
  have out := Stage.pick (j:=9) B.lim (su.map i) (Stage.both read eq)
  exact fun s => pad ((out s).inlineProof su.num) (by decide)

private theorem emitNext {o : Fin n}
    (B : Frame Γ good W L l M v c t f)
    (rx : Register t f 5 x) (ra : Register t f 7 a) (rb : Register t f 8 b)
    (nx : Pf Γ (number x) 0) (na : Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
    (no : AddSeed.Pf Γ (number o) 0) (one : AddSeed.Pf Γ (numeralF o 1) 0)
    (ret : Pf Γ (nextResult W x a b o) 2081) :
    Fits Γ (t.view f nextOut) (2^234) := by
  intro size
  let P := t.view f nextOut
  let N := P.imp .bot
  let i := Force.addContext Γ N
  have no' : Pf (N::Γ) .bot (2081+(2^233+1)+100) := by
    refine Row.Unary.Alignment.takeBoth (d:=2^233+1) (extra N ret)
      ((nextResultSize ..).trans (by decide)) (by rw [depth];decide) ?_
    intro Δ j hit sum
    let ext := Force.comp i j
    have oo := DecoderArithmetic.Values.carry ext one
    rw [Line.rename_num] at oo
    have pay := putNext (B.map ext) (rx.map Fin.succ) (ra.map Fin.succ) (rb.map Fin.succ)
      (Row.MP.numMap ext nx) (Row.MP.numMap ext na) (Row.MP.numMap ext nb)
      (num ext no) oo hit sum
    exact ap (carry j (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self))
      (mapped (g:=Fin.succ) (ρ:=f) pay size)
  apply no'.impI.classical.enlarge _ (by decide)
  change depth P ≤ _ at size
  simp only [price,Strong.K,N,depth]
  omega

theorem checkNext (cl : Clause good nextLaw) :
    Check good nextTest (2^242) := by
  refine Check.pad (unary (d:=2^238) ?_) (by decide)
  intro n m Γ C t f W L l M v c B x _ a b rx _ ra rb sx _ sa sb
  refine Fits.pad (labelAt (j:=0) (d:=2^237+300000) B.base (by decide) ?_) (by decide)
  intro r1 Δ1 g1 e1 z nz zero
  have m1 := e1
  refine Fits.pad (labelAt (j:=1) (d:=2^237+250000) (B.base.map m1) (by decide) ?_) (by decide)
  intro r2 Δ2 g2 e2 o no one
  have m2 := Force.comp m1 e2
  refine Fits.pad (labelAt (j:=2) (d:=2^237+200000) (B.base.map m2) (by decide) ?_) (by decide)
  intro r3 Δ3 g3 e3 s ns two
  have m3 := Force.comp m2 e3
  refine Fits.pad (pairAt (d:=2^237+150000) (B.base.map m3)
    ((sx.map m3).num.arithmetic) (AddSeed.pad (num (Force.comp e2 e3) nz) (by decide)) ?_) (by decide)
  intro r4 Δ4 g4 e4 h nh first
  have m4 := Force.comp m3 e4
  refine Fits.pad (pairAt (d:=2^237+100000) (B.base.map m4)
    (AddSeed.pad (num (Force.comp e3 e4) no) (by decide)) (AddSeed.pad nh (by decide)) ?_) (by decide)
  intro r5 Δ5 g5 e5 k nk second
  have m5 := Force.comp m4 e5
  refine Fits.pad (pairAt (d:=2^237+50000) (B.base.map m5)
    (AddSeed.pad (num (Force.comp e4 e5) ns) (by decide)) (AddSeed.pad nk (by decide)) ?_) (by decide)
  intro r6 Δ6 g6 e6 w nw code
  have m6 := Force.comp m5 e6
  let F := g6 ∘ g5 ∘ g4 ∘ g3 ∘ g2 ∘ g1
  let f' := F ∘ f
  have t1 := (Force.comp (Force.comp (Force.comp (Force.comp e2 e3) e4) e5) e6)
  have p1 := DecoderArithmetic.Values.carry t1 zero
  rw [Line.rename_num] at p1
  have t2 := (Force.comp (Force.comp (Force.comp e3 e4) e5) e6)
  have p2 := DecoderArithmetic.Values.carry t2 one
  rw [Line.rename_num] at p2
  have t3 := (Force.comp (Force.comp e4 e5) e6)
  have p3 := DecoderArithmetic.Values.carry t3 two
  rw [Line.rename_num] at p3
  have t4 := (Force.comp e5 e6)
  have p4 := DecoderArithmetic.Values.carry t4 first
  rw [Line.rename_pair] at p4
  have t5 := e6
  have p5 := DecoderArithmetic.Values.carry t5 second
  rw [Line.rename_pair] at p5
  have tx : Tree Δ6 t.slots f' t.reg (.var 5) (F x) 14 :=
    .reg ((rx (by decide)).map F) (sx.map m6).num.arithmetic
  have ta : Tree Δ6 t.slots f' t.reg (.var 7) (F a) 16 :=
    .reg (ra.map F) (sa.map m6).num.arithmetic
  have tb : Tree Δ6 t.slots f' t.reg (.var 8) (F b) 16 :=
    .reg (rb.map F) (sb.map m6).num.arithmetic
  have tz := litTree (st:=t) (ρ:=f') (d:=14) (num t1 nz) p1 (by decide)
  have to1 := litTree (st:=t) (ρ:=f') (d:=15) (num t2 no) p2 (by decide)

  have ts := litTree (st:=t) (ρ:=f') (d:=16) (num t3 ns) p3 (by decide)
  have th := Tree.node (AddSeed.pad (num t4 nh) (by decide)) (AddSeed.pad p4 (by decide)) tx tz
  have tk := Tree.node (AddSeed.pad (num t5 nk) (by decide)) (AddSeed.pad p5 (by decide)) to1 th
  have tw := Tree.node (AddSeed.pad nw (by decide)) (AddSeed.pad code (by decide)) ts tk
  have rule := useNext (a:=F a) (b:=F b) (cl (B.map m6).ready.valid) p1 p2 p3 p4 p5 code
  refine Fits.pad ((B.map m6).require (d:=2^234) (by decide : 0 ≤ 1)
    tw (ta.raise (by decide : 16 ≤ 17)) (tb.raise (by decide : 16 ≤ 17))
    ⟨trivial,trivial,(by decide : 5 ≠ 11),trivial⟩
    (by decide : 7 ≠ 11) (by decide : 8 ≠ 11) ?_) (by decide)
  intro Ω i prem
  have use := carry i rule
  rw [renameId] at use
  have e := Force.comp m6 i
  exact emitNext ((B.map m6).map i) ((rx (by decide)).map F) (ra.map F) (rb.map F)
    (sx.map e).num (sa.map e).num (sb.map e).num (num i (num t2 no))
    (by have o := DecoderArithmetic.Values.carry i p2;rw [Line.rename_num] at o;exact o)
    (ap use prem)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofNext

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofBundle
section


/-! # Simultaneous row laws for a single witness set

Project the law for any tag from one acceptance proof. The lookup cost
depends on the number of tags, independently of the numerical input
and of the size of the set of occupied addresses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf fit pad)
open private Line.rename_and from Hub.ClassCost

variable {n d : Nat} {Γ : List (HF.Formula n)} {W : Fin n}
    {laws : List (HF.Formula 1)} {rest row : HF.Formula 1}

def bundle (laws : List (HF.Formula 1)) (rest : HF.Formula 1) :=
  laws.foldr andF rest

theorem bundleSize (each : ∀ p ∈ laws, depth p ≤ d) (last : depth rest ≤ d) :
    depth (bundle laws rest) ≤ d + 3 * laws.length := by
  induction laws with
  | nil => exact last
  | cons p ps ih =>
    have a := each p List.mem_cons_self
    have b := ih (fun q h => each q (.tail _ h))
    change depth (andF p (bundle ps rest)) ≤ _
    rw [depth_and,List.length_cons]
    omega

private theorem project (sm : depth (bundle laws rest) ≤ 1000)
    (has : row ∈ laws) (valid : Pf Γ (accepts (bundle laws rest) W) d) :
    Pf Γ (accepts row W) (d+24*laws.length) := by
  induction laws generalizing d with
  | nil => cases has
  | cons p ps ih =>
    change depth (andF p (bundle ps rest)) ≤ 1000 at sm
    change Pf Γ (rename (fun _ => W) (andF p (bundle ps rest))) d at valid
    have room := fit ((depth_rename (fun _ : Fin 1 => W) (andF p (bundle ps rest))).le.trans
      (sm.trans (by decide : 1000 ≤ 4000)))
    rw [Line.rename_and] at room valid
    rw [List.length_cons]
    rcases List.mem_cons.mp has with rfl|mem
    · exact pad (valid.left room) (by omega)
    · rw [depth_and] at sm
      exact pad (ih (by omega) mem (valid.right room)) (by omega)

theorem registered (sm : depth (bundle laws rest) ≤ 996) (count : laws.length ≤ 84)
    (has : row ∈ laws) : Clause (specification (bundle laws rest)) row := by
  intro n Γ W valid
  have s := specSize sm
  change depth (bundle (basic :: laws) rest) ≤ 1000 at s
  exact pad (project s (.tail _ has) valid) (by rw [List.length_cons];omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofBundle

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanRead
section



/-! # Compositional reading of truth bits in bounded tests -/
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

open GuardRewrite (Bi)
open Row.Propositional (law)
variable {U V : HF.Formula n} {u a' b' c' : Fin n}

variable {X Y : HF.Formula n}

/-- The small formula is equivalent to the corresponding compiled test.
The surrounding test supplies the size estimate. -/
def Reads (Γ : List (HF.Formula n)) (U X : HF.Formula n) (d : Nat) :=
  depth X ≤ 2^245 → Bi Γ U X K d

theorem Reads.apply (a : Reads Γ U X d) (src : Pf Γ U e) (s : depth U ≤ 128) :
    Fits Γ X (max d e+1) := by
  intro size
  exact (a size).use src (by simp only [price,depth,K];omega)

theorem Reads.neg (a : Reads Γ U X d) :
    Reads Γ (.imp U .bot) (.imp X .bot) (d+6) := by
  intro s
  exact (a (by rw [depth] at s;omega)).not

theorem Reads.both (a : Reads Γ U X d) (b : Reads Γ V Y e) :
    Reads Γ (andF U V) (andF X Y) (max d e+19) := by
  intro s
  rw [depth_and] at s
  exact (a (by omega)).and (b (by omega))

theorem Reads.either (a : Reads Γ U X d) (b : Reads Γ V Y e) :
    Reads Γ (orF U V) (orF X Y) (max d e+13) := by
  intro s
  change depth ((X.imp .bot).imp Y) ≤ _ at s
  simp only [depth] at s
  exact (a (by omega)).or (b (by omega))

theorem Reads.arrow (a : Reads Γ U X d) (b : Reads Γ V Y e) :
    Reads Γ (U.imp V) (X.imp Y) (max d e+7) := by
  intro s
  rw [depth] at s
  exact (a (by omega)).imp (b (by omega))

theorem Reads.iff (a : Reads Γ U X d) (b : Reads Γ V Y e) :
    Reads Γ (law U V) (law X Y) (max d e+26) := by
  intro s
  simp only [law,depth_and,depth] at s
  exact (a (by omega)).iff (b (by omega))

theorem Reads.pad (a : Reads Γ U X d) (h : d ≤ e) : Reads Γ U X e :=
  fun s => (a s).pad h

theorem readYes (A : Base Γ) (reg : Register t f j b)
    (nb : AddSeed.Pf Γ (number b) 512) (nw : AddSeed.Pf Γ (number w) 0)
    (one : AddSeed.Pf Γ (numeralF w 1) 0) :
    Reads Γ (.eq b w) (t.view f (MatrixEval.Table.yes (.var j))) (2^234) := by
  have l : Tree Γ t.slots f t.reg (.var j) b 3 := .reg reg nb
  have r := litTree (st:=t) (ρ:=f) (d:=4) nw one (by decide)
  let U := HF.Formula.eq b w
  let V := t.view f (P.eq (.var j) (.lit 1))
  intro size
  change depth V ≤ _ at size
  have hr : price (U.imp V) ≤ K := by simp only [price,K,depth,U];omega
  have hl : price (V.imp U) ≤ K := by simp only [price,K,depth,U];omega
  let left := Force.addContext Γ U
  let right := Force.addContext Γ V
  have u : Pf (U::Γ) V (2^230) := Tree.checkEq (t:=t) (A.map left)
    (l.map left) (r.map left) (AddSeed.get List.mem_cons_self) (by decide) (by decide) size
  have v := Prepared.Tag.Scheme.Offset.readEqual (st:=t) (A.map right)
    (l.map right) (r.map right) (get List.mem_cons_self) size
  exact Bi.ofProofs (u.impI.enlarge (max_le le_rfl hr) (by decide))
    (v.impI.enlarge (max_le le_rfl hl) (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanChild
section



/-! # Opening a child and deriving the child's numerical window -/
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

open Row.Propositional (law)
variable {U V : HF.Formula n} {u a' b' c' : Fin n}

open Prepared.Tag.Scheme (mapped)

theorem Frame.child (B : Frame Γ good W L l M v c t f) (hk : k ≤ 1)
    (nx : Pf Γ (number x) 512) (na : Pf Γ (number a) 512)
    {rest : HF.Formula (n+1)}
    (src : Pf Γ (ex (andF (entryF k W.succ x.succ a.succ 0) rest)) e)
    (small : depth rest ≤ 500)
    (body : ∀ {Θ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Θ →
      Pf Θ (entryF k W.succ x.succ a.succ 0) 0 → Pf Θ rest 0 →
      Small Θ L.succ 0 (2^227) → AddSeed.Pf Θ (number 0) 0 →
      Fits Θ (t.view (Fin.succ ∘ f) p) d) :
    Fits Γ (t.view f p) (e+d+2^228) := by
  intro size
  let R := entryF k W.succ x.succ a.succ 0
  let D := andF R rest
  let E := D :: Γ.map (rename Fin.succ)
  let Θ := rest :: R :: E
  let N := number (0 : Fin (n+1))
  have h : Pf E D 0 := get List.mem_cons_self
  have s : depth (ex D) ≤ 4000 := by
    have r := entrySize hk W.succ x.succ a.succ 0
    rw [depth_ex,show D = andF R rest from rfl,depth_and]
    unfold R
    omega
  have k' := fit (p:=D) (by rw [depth_ex] at s;omega)
  have u : Force.extend Fin.succ Γ Θ :=
    fun _ i => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem i)))
  have m := Force.addContext Θ N
  have bit := (B.map u).smallOutput (b:=0) hk (Row.MP.numMap u nx)
    (Row.MP.numMap u na) (get (d:=0) (.tail _ List.mem_cons_self))
  have ans := body (Force.comp u m) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (bit.map m) (AddSeed.get List.mem_cons_self)
  have out := (mapped (g:=Fin.succ) (ρ:=f) ans size).inlineProof bit.num
  have a := (out.inlineProof (extra R (h.right k'))).inlineProof (h.left k')
  exact pad (src.exE (q:=t.view f p) a (Strong.room s) (by unfold price Strong.K;omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanChild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanNeg
section



/-! # Reading the negation row through its unique child -/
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

open GuardRewrite (Bi)
open Row.Propositional (law)
variable {U V : HF.Formula n} {u a' b' c' : Fin n}

def negResult (W x a b w : Fin n) :=
  ex (andF (entryF 1 W.succ x.succ a.succ 0)
    (law (.eq b.succ w.succ) (.imp (.eq 0 w.succ) .bot)))

private def negBody : HF.Formula 7 :=
  .imp (numeralF 0 1) (.imp (numeralF 5 4) (.imp (pairF 5 4 3)
    (.imp (entryF 1 6 3 2 1) (negResult 6 4 2 1 0))))

def negLaw := universals 1 6 negBody

theorem negSize : depth negLaw ≤ 215 := by
  have s := entrySize (k:=1) (by decide) (6 : Fin 7) 3 2 1
  have r := entrySize (k:=1) (by decide) (6 : Fin 7).succ (4 : Fin 7).succ (2 : Fin 7).succ 0
  have n₁ : depth (numeralF (0 : Fin 7) 1) ≤ 20 := by decide +kernel
  have n₄ : depth (numeralF (5 : Fin 7) 4) ≤ 100 := by decide +kernel
  rw [negLaw,universalsDepth,negBody,depth,depth,depth,depth,Row.MP.Tag.size,
    negResult,depth_ex,depth_and]
  have sm : depth (law (HF.Formula.eq (1 : Fin 7).succ (0 : Fin 7).succ) (.imp (.eq 0 (0 : Fin 7).succ) .bot)) ≤ 30 :=
    of_decide_eq_true rfl
  change _ + 6 ≤ _
  omega

theorem useNeg (h : Pf Γ (accepts negLaw W) 2048)
    (one : AddSeed.Pf Γ (numeralF w 1) 0) (tag : AddSeed.Pf Γ (numeralF z 4) 0)
    (link : AddSeed.Pf Γ (pairF z x i) 0) (src : Pf Γ (entryF 1 W i a b) 0) :
    Pf Γ (negResult W x a b w) 2064 := by
  let ρ : Fin 7 → Fin n :=
    Fin.cases w (Fin.cases b (Fin.cases a (Fin.cases i (three x z W))))
  have t := Deriv.specialiseBlock (n:=1) (m:=6) (ρ:=fun _ => W) (p:=negBody)
    h ρ (Fin.cases rfl fun i => i.elim0) (by
      have sm := negSize
      rw [negLaw,universalsDepth] at sm
      unfold price K
      omega)
  simp only [negBody,rename,Line.rename_num,Line.rename_pair,entryMap,negResult,
    Line.rename_ex,Line.rename_and,law] at t
  exact ap (ap (ap (ap t (one.enlarge (by decide) le_rfl)) (tag.enlarge (by decide) le_rfl))
    (link.enlarge (by decide) le_rfl)) src

def negOut : P := MatrixEval.Table.out (.both
  (MatrixEval.Table.f (.var 5) (.var 7) (.var 9))
  (.iff (MatrixEval.Table.yes (.var 8)) (.neg (MatrixEval.Table.yes (.var 9)))))

theorem Frame.neg (B : Frame Γ good W L l M v c t f)
    (rx : Register t f 5 x) (ra : Register t f 7 a) (rb : Register t f 8 b)
    (nx : Pf Γ (number x) 0) (na : Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (one : AddSeed.Pf Γ (numeralF w 1) 0)
    (row : Pf Γ (negResult W x a b w) 2064) : Fits Γ (t.view f negOut) (2^236) := by
  refine Fits.pad (B.child (d:=2^235) (by decide : 1 ≤ 1) (pad nx (by decide))
    (pad na (by decide)) row (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ e entry truth su nu
  have B' := B.map e
  have C' := B'.push 0 (show 4 < 9 by decide)
  have vx := (rx.map Fin.succ).push (u:=9) 0 (by decide)
  have va := (ra.map Fin.succ).push (u:=9) 0 (by decide)
  have vb := (rb.map Fin.succ).push (u:=9) 0 (by decide)
  have vu : Register (t.push 9) (Fin.cases 0 (Fin.succ ∘ f)) 9 0 := ⟨.here,rfl,rfl⟩
  have write := C'.write (by decide : 1 ≤ 1)
    (.reg vx (Row.MP.numMap e nx).arithmetic) (.reg va (Row.MP.numMap e na).arithmetic)
    (.reg vu (AddSeed.pad nu (by decide))) (by decide : 5 ≠ 11) (by decide : 7 ≠ 11)
    (by decide : 9 ≠ 11) entry
  have label := Index.liftNum e one
  have lft := readYes B'.base vb (Row.MP.numMap e nb).arithmetic (num e nw) label
  have rgt := readYes B'.base vu (AddSeed.pad nu (by decide)) (num e nw) label
  have bit := (lft.iff rgt.neg).apply truth (of_decide_eq_true rfl)
  exact (Stage.pick (j:=9) B'.lim su (Stage.both (q:=.iff (MatrixEval.Table.yes (.var 8)) (.neg (MatrixEval.Table.yes (.var 9)))) write bit)).pad (by decide)

theorem checkNeg (cl : Clause good negLaw) : Check good notTest (2^242) := by
  refine Check.pad (unary (d:=2^237) ?_) (by decide)
  intro n m Γ C t f W L l M v c B x _ a b rx _ ra rb sx _ sa sb
  refine Fits.pad (labelAt (j:=1) (d:=2^236+150000) B.base (by decide) ?_) (by decide)
  intro n₁ Δ g e w nw one
  refine Fits.pad (labelAt (j:=4) (d:=2^236+50000) (B.base.map e) (by decide) ?_) (by decide)
  intro n₂ Θ h u z nz tag
  have j := Force.comp e u
  refine Fits.pad (pairAt (d:=2^236+30000) (B.base.map j)
    (AddSeed.pad nz (by decide)) (sx.map j).num.arithmetic ?_) (by decide)
  intro n₃ Ξ r o i ni link
  have ext := Force.comp j o
  let g' := r ∘ h ∘ g
  let f' := g' ∘ f
  have tx : Tree Ξ t.slots f' t.reg (.var 5) (g' x) 16 :=
    .reg ((rx (by decide)).map g') (sx.map ext).num.arithmetic
  have va : Tree Ξ t.slots f' t.reg (.var 7) (g' a) 17 :=
    .reg (ra.map g') (sa.map ext).num.arithmetic
  have vb : Tree Ξ t.slots f' t.reg (.var 8) (g' b) 17 :=
    .reg (rb.map g') (sb.map ext).num.arithmetic
  have tz := (litTree (st:=t) (ρ:=h ∘ g ∘ f) (d:=16) nz tag (by decide)).map o
  have code := Tree.node (AddSeed.pad ni (by decide)) (AddSeed.pad link (by decide)) tz tx
  refine Fits.pad ((B.map ext).require (d:=2^236) (by decide : 1 ≤ 1)
    code va vb ⟨trivial,(by decide : 5 ≠ 11)⟩ (by decide : 7 ≠ 11) (by decide : 8 ≠ 11) ?_) (by decide)
  intro Ω q prem
  have post := Force.comp o q
  have full := Force.comp u post
  have hp := DecoderArithmetic.Values.carry q link
  rw [Line.rename_pair] at hp
  have J := Force.comp ext q
  have ans := useNeg (cl (B.map J).ready.valid) (Index.liftNum full one)
    (Index.liftNum post tag) hp prem
  exact (B.map J).neg ((rx (by decide)).map g') (ra.map g') (rb.map g')
    (sx.map J).num (sa.map J).num (sb.map J).num (num full nw) (Index.liftNum full one) ans

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanNeg

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanBinary
section



/-! # One local row law for the four binary truth functions -/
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

open GuardRewrite (Bi)
open Row.Propositional (law)
variable {U V : HF.Formula n} {u a' b' c' : Fin n}

inductive GateKind where
  | both | either | arrow | iff

namespace GateKind

def tag : GateKind → Nat
  | .both => 5 | .either => 6 | .arrow => 7 | .iff => 8

theorem small (s : GateKind) : s.tag ≤ 31 := by cases s <;> decide

def expr (s : GateKind) (P Q : MatrixEval.P) : MatrixEval.P :=
  match s with
  | .both => .both P Q
  | .either => .either P Q
  | .arrow => .imp P Q
  | .iff => .iff P Q

def rel (s : GateKind) (P Q : HF.Formula n) : HF.Formula n :=
  match s with
  | .both => andF P Q
  | .either => orF P Q
  | .arrow => P.imp Q
  | .iff => law P Q

theorem relMap (s : GateKind) (g : Fin n → Fin o) :
    rename g (s.rel U V) = s.rel (rename g U) (rename g V) := by cases s <;> rfl

theorem read (s : GateKind) (l : Reads Γ U (t.view f p) d)
    (r : Reads Γ V (t.view f q) d) :
    Reads Γ (s.rel U V) (t.view f (s.expr p q)) (d+26) := by
  cases s with
  | both => exact (l.both r).pad (by omega)
  | either => exact (l.either r).pad (by omega)
  | arrow => exact (l.arrow r).pad (by omega)
  | iff => exact (l.iff r).pad (by omega)

def bit (s : GateKind) (b u v w : Fin n) :=
  law (.eq b w) (s.rel (.eq u w) (.eq v w))

theorem bitSmall (s : GateKind) (b u v w : Fin n) :
    depth (s.bit b u v w) ≤ 30 := by cases s <;> exact of_decide_eq_true rfl

def second (s : GateKind) (W y a b u w : Fin n) :=
  ex (andF (entryF 1 W.succ y.succ a.succ 0) (s.bit b.succ u.succ 0 w.succ))

def result (s : GateKind) (W x y a b w : Fin n) :=
  ex (andF (entryF 1 W.succ x.succ a.succ 0)
    (s.second W.succ y.succ a.succ b.succ 0 w.succ))

theorem secondSize (s : GateKind) (W y a b u w : Fin n) :
    depth (s.second W y a b u w) ≤ 200 := by
  rw [second,depth_ex,depth_and]
  have u := s.bitSmall b.succ u.succ 0 w.succ
  have v := entrySize (k:=1) (by decide) W.succ y.succ a.succ 0
  omega

theorem resultSize (s : GateKind) (W x y a b w : Fin n) :
    depth (s.result W x y a b w) ≤ 210 := by
  rw [result,depth_ex,depth_and]
  have u := s.secondSize W.succ y.succ a.succ b.succ 0 w.succ
  have v := entrySize (k:=1) (by decide) W.succ x.succ a.succ 0
  omega

private def rowBody (s : GateKind) : HF.Formula 9 :=
  .imp (numeralF 0 1) (.imp (numeralF 7 s.tag) (.imp (pairF 6 5 4)
    (.imp (pairF 7 4 3) (.imp (entryF 1 8 3 2 1) (s.result 8 6 5 2 1 0)))))

def rowLaw (s : GateKind) := universals 1 8 s.rowBody

theorem rowSize (s : GateKind) : depth s.rowLaw ≤ 230 := by
  have l := entrySize (k:=1) (by decide) (8 : Fin 9) 3 2 1
  have r := s.resultSize (8 : Fin 9) 6 5 2 1 0
  have n₁ : depth (numeralF (0 : Fin 9) 1) ≤ 20 := by decide +kernel
  have n₂ : depth (numeralF (7 : Fin 9) s.tag) ≤ 170 := by cases s <;> decide +kernel
  rw [rowLaw,universalsDepth,rowBody,depth,depth,depth,depth,depth,
    Row.MP.Tag.size,Row.MP.Tag.size]
  omega

theorem useRow (s : GateKind) (h : Pf Γ (accepts s.rowLaw W) 2048)
    (one : AddSeed.Pf Γ (numeralF w 1) 0) (tag : AddSeed.Pf Γ (numeralF z s.tag) 0)
    (link : AddSeed.Pf Γ (pairF x y r) 0) (code : AddSeed.Pf Γ (pairF z r i) 0)
    (src : Pf Γ (entryF 1 W i a b) 0) :
    Pf Γ (s.result W x y a b w) 2069 := by
  let ρ : Fin 9 → Fin n := Fin.cases w (Fin.cases b (Fin.cases a (Fin.cases i
    (Fin.cases r (Fin.cases y (three x z W))))))
  have t := Deriv.specialiseBlock (n:=1) (m:=8) (ρ:=fun _ => W) (p:=s.rowBody)
    h ρ (Fin.cases rfl fun i => i.elim0) (by
      have sm := s.rowSize
      rw [rowLaw,universalsDepth] at sm
      unfold price K
      omega)
  simp only [rowBody,rename,Line.rename_num,Line.rename_pair,entryMap,result,
    second,Line.rename_ex,Line.rename_and,bit,law,relMap] at t
  exact ap (ap (ap (ap (ap t (one.enlarge (by decide) le_rfl)) (tag.enlarge (by decide) le_rfl))
    (link.enlarge (by decide) le_rfl)) (code.enlarge (by decide) le_rfl)) src

end GateKind
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanBinary

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanGates
section


/-! # Writing both rows at the same pair of output registers -/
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

open GuardRewrite (Bi)
open Row.Propositional (law)
variable {U V : HF.Formula n} {u a' b' c' : Fin n}

namespace GateKind
def test (s : GateKind) : P :=
  s.expr (MatrixEval.Table.yes (.var 9)) (MatrixEval.Table.yes (.var 10))
def outcomes (s : GateKind) : P :=
  MatrixEval.Table.both (.both
    (MatrixEval.Table.f (.var 5) (.var 7) (.var 9))
    (.both (MatrixEval.Table.f (.var 6) (.var 7) (.var 10))
      (.iff (MatrixEval.Table.yes (.var 8)) s.test)))

theorem emit (s : GateKind) (B : Frame Γ good W L l M v c t f)
    (rx : Register t f 5 x) (ry : Register t f 6 y) (ra : Register t f 7 a)
    (rb : Register t f 8 b) (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (na : Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (one : AddSeed.Pf Γ (numeralF w 1) 0)
    (src : Pf Γ (s.result W x y a b w) 2069) : Fits Γ (t.view f s.outcomes) (2^237) := by
  refine Fits.pad (B.child (d:=2^236) (by decide : 1 ≤ 1) (pad nx (by decide))
    (pad na (by decide)) src ((s.secondSize ..).trans (by decide)) ?_) (by decide)
  intro Θ e left next su nu
  refine Fits.pad ((B.map e).child (d:=2^235) (by decide : 1 ≤ 1)
    (Row.MP.numMap e (pad ny (by decide))) (Row.MP.numMap e (pad na (by decide)))
    next ((s.bitSmall ..).trans (by decide)) ?_) (by decide)
  intro Ξ j right truth sv nv
  have g := Force.comp e j
  have B' := B.map g
  have U := B'.push 1 (show 4 < 9 by decide)
  have V := U.push 0 (show 4 < 10 by decide)
  let f' := Fin.succ ∘ (Fin.succ ∘ f)
  let f'' : Fin (m+2) → Fin (n+2) := fun i => Fin.cases 0 (fun j => Fin.cases 1 f' j) i
  let t' := (t.push 9).push 10
  have old {k} {i : Fin n} (r : Register t f k i) (a₁ : k ≠ 9) (a₂ : k ≠ 10) :
      Register t' f'' k i.succ.succ :=
    ((r.map (Fin.succ ∘ Fin.succ)).push 1 a₁).push 0 a₂
  have ru : Register t' f'' 9 1 := ⟨.there .here,rfl,rfl⟩
  have rv : Register t' f'' 10 0 := ⟨.here,rfl,rfl⟩
  have ta : Tree Ξ t'.slots f'' t'.reg (.var 7) a.succ.succ 16 :=
    .reg (old ra (by decide) (by decide)) (Row.MP.numMap g na).arithmetic
  have l := carry j left
  rw [entryMap] at l
  have wa := V.write (by decide : 1 ≤ 1)
    (.reg (old rx (by decide) (by decide)) (Row.MP.numMap g nx).arithmetic) ta
    (.reg ru (num j (AddSeed.pad nu (by decide)))) (by decide : 5 ≠ 11) (by decide : 7 ≠ 11)
    (by decide : 9 ≠ 11) l
  have wb := V.write (by decide : 1 ≤ 1)
    (.reg (old ry (by decide) (by decide)) (Row.MP.numMap g ny).arithmetic) ta
    (.reg rv (AddSeed.pad nv (by decide))) (by decide : 6 ≠ 11) (by decide : 7 ≠ 11)
    (by decide : 10 ≠ 11) right
  have label := Index.liftNum g one
  have rb' := readYes B'.base (old rb (by decide) (by decide)) (Row.MP.numMap g nb).arithmetic
    (num g nw) label
  have ru' := readYes B'.base ru (num j (AddSeed.pad nu (by decide))) (num g nw) label
  have rv' := readYes B'.base rv (AddSeed.pad nv (by decide)) (num g nw) label
  have eq := (rb'.iff (s.read ru' rv')).apply truth ((s.bitSmall ..).trans (by decide))
  have body := Stage.both wa (Stage.both (q:=.iff (MatrixEval.Table.yes (.var 8)) s.test) wb eq)
  exact (Stage.pick (j:=9) B'.lim (su.map j) (Stage.pick (j:=10) U.lim sv body)).pad
    (by decide)

theorem check (s : GateKind) (cl : Clause good s.rowLaw) :
    Check good (MatrixEval.Table.connective s.tag s.test) (2^242) := by
  refine Check.pad (binary (d:=2^238) ?_) (by decide)
  intro n m Γ C t f W L l M v c B x y a b rx ry ra rb sx sy sa sb
  refine Fits.pad (labelAt (j:=1) (d:=2^237+150000) B.base (by decide) ?_) (by decide)
  intro n₁ Δ g e w nw one
  refine Fits.pad (labelAt (d:=2^237+50000) (B.base.map e) s.small ?_) (by decide)
  intro n₂ Θ h u z nz tag
  have j := Force.comp e u
  refine Fits.pad (pairAt (d:=2^237+30000) (B.base.map j)
    (sx.map j).num.arithmetic (sy.map j).num.arithmetic ?_) (by decide)
  intro n₃ Ξ r o i ni link
  have k := Force.comp j o
  refine Fits.pad (pairAt (d:=2^237+10000) (B.base.map k)
    (AddSeed.pad (num o nz) (by decide)) (AddSeed.pad ni (by decide)) ?_) (by decide)
  intro n₄ Ψ l' a' out no code
  have ext := Force.comp k a'
  let g' := l' ∘ r ∘ h ∘ g
  let f' := g' ∘ f
  have tx : Tree Ψ t.slots f' t.reg (.var 5) (g' x) 15 :=
    .reg ((rx (by decide)).map g') (sx.map ext).num.arithmetic
  have ty : Tree Ψ t.slots f' t.reg (.var 6) (g' y) 15 :=
    .reg ((ry (by decide)).map g') (sy.map ext).num.arithmetic
  have va : Tree Ψ t.slots f' t.reg (.var 7) (g' a) 17 :=
    .reg (ra.map g') (sa.map ext).num.arithmetic
  have vb : Tree Ψ t.slots f' t.reg (.var 8) (g' b) 17 :=
    .reg (rb.map g') (sb.map ext).num.arithmetic
  have tz := (litTree (st:=t) (ρ:=h ∘ g ∘ f) (d:=16) nz tag s.small).map (Force.comp o a')
  have link' := DecoderArithmetic.Values.carry a' link
  rw [Line.rename_pair] at link'
  have sub := Tree.node (AddSeed.pad (num a' ni) (by decide)) (AddSeed.pad link' (by decide)) tx ty
  have whole := Tree.node (AddSeed.pad no (by decide)) (AddSeed.pad code (by decide)) tz sub
  refine Fits.pad ((B.map ext).require (d:=2^237) (by decide : 1 ≤ 1)
    whole va vb ⟨trivial,(by decide : 5 ≠ 11),(by decide : 6 ≠ 11)⟩
    (by decide : 7 ≠ 11) (by decide : 8 ≠ 11) ?_) (by decide)
  intro Ω q prem
  have post := Force.comp o (Force.comp a' q)
  have full := Force.comp u post
  have hp := DecoderArithmetic.Values.carry q link'
  have hc := DecoderArithmetic.Values.carry q code
  rw [Line.rename_pair] at hp hc
  have J := Force.comp ext q
  have ans := s.useRow (cl (B.map J).ready.valid) (Index.liftNum full one)
    (Index.liftNum post tag) hp hc prem
  exact s.emit (B.map J) ((rx (by decide)).map g') ((ry (by decide)).map g') (ra.map g')
    (rb.map g') (sx.map J).num (sy.map J).num (sa.map J).num (sb.map J).num
    (num full nw) (Index.liftNum full one) ans

end GateKind
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanGates

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofRows
section





/-! # Remaining tests for the positive arithmetic comparison

All the laws below must hold for the same finite set of occupied cells.
We include both variable rules, numerical zero, the two truth constants,
successor, and every truth function in the fixed part. The open part
covers binary arithmetic, comparisons and the bounded quantifiers.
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

def rows : List (HF.Formula 1) :=
  [tailLaw, nextLaw, negLaw, GateKind.both.rowLaw, GateKind.either.rowLaw,
    GateKind.arrow.rowLaw, GateKind.iff.rowLaw]

variable {rest : HF.Formula 1}

theorem rowsSize (small : depth rest ≤ 975) : depth (bundle rows rest) ≤ 996 := by
  have each : ∀ p ∈ rows, depth p ≤ 975 := by
    intro p hp
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact tailSize.trans (by decide)
    · exact nextSize.trans (by decide)
    · exact negSize.trans (by decide)
    all_goals exact (GateKind.rowSize _).trans (by decide)
  exact (bundleSize each small).trans (by decide)

def combined (rest : HF.Formula 1) := specification (bundle rows rest)

theorem combinedSize (small : depth rest ≤ 975) : depth (combined rest) ≤ 1000 :=
  specSize (rowsSize small)

structure CoreChecks (good : HF.Formula 1) : Prop where
  add : Check good (tm 2 (plus u v)) (2^242)
  mul : Check good (tm 3 (times u v)) (2^242)
  eq : Check good (atom (equal x y) a (.eq u v)) (2^242)
  lt : Check good (atom (ltCode x y) (pair z a) (.lt u v)) (2^242)
  some : Check good (binder (exCode x y) (someChild one) (allChildren z)) (2^242)
  all : Check good (binder (allCode x y) (allChildren one) (someChild z)) (2^242)

theorem completeRows (small : depth rest ≤ 975) (s : CoreChecks (combined rest)) :
    TermChecks (combined rest) ∧ FormulaChecks (combined rest) := by
  have atRow {p} (h : p ∈ rows) : Clause (combined rest) p :=
    registered (rowsSize small) (by decide) h
  have gate (k : GateKind) : Clause (combined rest) k.rowLaw := by
    apply atRow
    cases k
    · exact .tail _ (.tail _ (.tail _ List.mem_cons_self))
    · exact .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  exact ⟨⟨checkTail (atRow List.mem_cons_self),checkNext (atRow (.tail _ List.mem_cons_self)),
    s.add,s.mul⟩,⟨s.eq,s.lt,checkNeg (atRow (.tail _ (.tail _ List.mem_cons_self))),
      GateKind.check .both (gate .both),GateKind.check .either (gate .either),
      GateKind.check .arrow (gate .arrow),GateKind.check .iff (gate .iff),s.some,s.all⟩⟩

theorem verifiedRows (small : depth rest ≤ 975) (p : Prepare Ω G (combined rest))
    (s : CoreChecks (combined rest)) : Verification Ω G :=
  verification (rowsSize small) p (completeRows small s).1 (completeRows small s).2

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemePatternBase
section



/-! # Shared shapes for the Separation and Collection codes -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open MatrixEval (E Coding)
open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectPath.TheoryCode (sepAt collAt)
open Row.Rejection.Probe.Calc (avoids)

local instance : Coding Pattern := ⟨.lit, .node⟩

def wrapped (k : Bool) : Pattern := if k then collAt .x .y else sepAt .x

def outline (k : Bool) : E :=
  if k then collAt (.var 16) (.var 17) else sepAt (.var 16)

def atRegisters (p : Pattern) := p.read (.var 16 : E) (.var 17) (.var 16) (.var 17)

theorem wrapEq (k : Bool) : atRegisters (wrapped k) = outline k := by
  cases k <;> rfl

theorem avoidsOutline (k : Bool) : avoids 11 (outline k) := by
  rw [←wrapEq]
  generalize wrapped k = p
  induction p with
  | x | z => exact show (16 : Nat) ≠ 11 by decide
  | y | w => exact show (17 : Nat) ≠ 11 by decide
  | lit _ => exact trivial
  | node _ _ l r => exact ⟨l,r⟩

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemePatternBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeLiteral
section





/-! # Truth equations for the fixed parts of scheme instances

The registers may denote arbitrary internal formula codes. Only the
constructors of the surrounding pattern and its membership tests are read.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectPath.TheoryCode (memAt allAt someAt)
open Strong (Pf K pad)
open GuardRewrite (Bi)
open Row.Propositional (combine)
open Row.MP (sat satDepth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Probe.Logic (Read)
local instance : MatrixEval.Coding Pattern := ⟨.lit, .node⟩

variable {n k op : Nat} {Γ : List (HF.Formula n)}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {ρ : Fin k → Fin n}
  {a X Y Z W σ : Fin n} {Λ : List (HF.Formula 0)} {p q : Pattern}

theorem literalMember (B : Supplied Γ G s Λ) (paid : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (w : Stack Γ (s 2) σ ρ)
    (i j : Fin k) (na : Pf Γ (number a) 0)
    (read : Read Γ X Y Z W (memAt (.lit i.val) (.lit j.val)) a)
    (hi : i.val ≤ 31 := by decide) (hj : j.val ≤ 31 := by decide) :
    Bi Γ (sat (s 2) (s 3) a σ) (.mem (ρ i) (ρ j)) K (2^235+24) := by
  have atomic : AtomicStep := fun b l hk a x y u v => atom b l hk a x y u v
  exact atMember atomic B paid live w i j (by simp [Tag.code,Tag.literal,Tag.index,hi,hj]) na read

theorem literalAll (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (allAt p) a) :
    ∃ b, Pf Γ (number b) 0 ∧ Read Γ X Y Z W p b ∧
      Bi Γ (sat (s 2) (s 3) a σ) (onStacks (s 2) (s 3) b σ) K (2^233) := by
  change Read _ _ _ _ _ (.node (.lit 9) p) _ at read
  cases read with
  | @pair t b _ _ _ nt nb link first body =>
    cases first with
    | lit tag =>
      have h := Gate.universalShort (D:=s 3) B.basis B.ground (pad live (by decide))
        (pad na (by decide)) (pad nt (by decide)) (pad nb (by decide)) tag link
      exact ⟨b,nb,body,(toBi h (by rw [satDepth];decide)
        ((onStacksSize ..).trans (by decide))).pad (by decide)⟩

theorem literalSome (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (someAt p) a) :
    ∃ b, Pf Γ (number b) 0 ∧ Read Γ X Y Z W p b ∧
      Bi Γ (sat (s 2) (s 3) a σ) (Gate.atSomeStack (s 2) (s 3) b σ) K (2^233) := by
  change Read _ _ _ _ _ (.node (.lit 10) p) _ at read
  cases read with
  | @pair t b _ _ _ nt nb link first body =>
    cases first with
    | lit tag =>
      have h := Gate.existentialShort (D:=s 3) B.basis B.ground (pad live (by decide))
        (pad na (by decide)) (pad nt (by decide)) (pad nb (by decide)) tag link
      exact ⟨b,nb,body,(toBi h (by rw [satDepth];decide)
        ((Gate.atSomeStackSize ..).trans (by decide))).pad (by decide)⟩

theorem literalOp (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (MatrixEval.op op p q) a)
    (hop : op ∈ [5,6,7,8] := by decide) :
    ∃ b c, Pf Γ (number b) 0 ∧ Pf Γ (number c) 0 ∧
      Read Γ X Y Z W p b ∧ Read Γ X Y Z W q c ∧
      Bi Γ (sat (s 2) (s 3) a σ)
        (combine op (sat (s 2) (s 3) b σ) (sat (s 2) (s 3) c σ)) K (2^233) := by
  change Read _ _ _ _ _ (.node (.lit op) (.node p q)) _ at read
  cases read with
  | pair _ _ outer first rest =>
    cases first with
    | lit tag =>
      cases rest with
      | @pair b c _ _ _ nb nc inner left right =>
        have h := Gate.binaryShort (D:=s 3) op hop B.basis B.ground (pad live (by decide))
          (pad na (by decide)) (pad nb (by decide)) (pad nc (by decide)) tag outer inner
        exact ⟨b,c,nb,nc,left,right,(toBi h (by rw [satDepth];decide)
          ((Gate.satCombineSize ..).trans (by decide))).pad (by decide)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeLiteral

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeStamp
section





/-! # The paired key used for transfer rows -/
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

open DecoderArithmetic.Values (num)
open private Line.rename_plus from Hub.ClassCost

structure Stamp (Γ : List (HF.Formula n)) (k : Bool) (x y i h w t z : Fin n) : Prop where
  ni : AddSeed.Pf Γ (number i) 0
  empty : AddSeed.Pf Γ (numeralF i 0) 0
  nh : AddSeed.Pf Γ (number h) 0
  bit : AddSeed.Pf Γ (numeralF h (if k then 1 else 0)) 0
  nw : AddSeed.Pf Γ (number w) 0
  inner : AddSeed.Pf Γ (pairF x y w) 0
  nt : AddSeed.Pf Γ (number t) 0
  outer : AddSeed.Pf Γ (pairF h w t) 0
  nz : AddSeed.Pf Γ (number z) 0
  sum : AddSeed.Pf Γ (plus x y z) 0

private theorem mapLab (e : Force.extend g Γ Θ) (h : AddSeed.Pf Γ (numeralF x j) 0) :
    AddSeed.Pf Θ (numeralF (g x) j) 0 := by
  have b := DecoderArithmetic.Values.carry e h
  rw [Line.rename_num] at b
  exact b

private theorem mapPair (e : Force.extend g Γ Θ) (h : AddSeed.Pf Γ (pairF x y z) 0) :
    AddSeed.Pf Θ (pairF (g x) (g y) (g z)) 0 := by
  have b := DecoderArithmetic.Values.carry e h
  rw [Line.rename_pair] at b
  exact b

theorem Stamp.map (p : Stamp Γ k x y i h w t z) (e : Force.extend g Γ Θ) :
    Stamp Θ k (g x) (g y) (g i) (g h) (g w) (g t) (g z) :=
  ⟨num e p.ni,mapLab e p.empty,num e p.nh,mapLab e p.bit,
    num e p.nw,mapPair e p.inner,num e p.nt,mapPair e p.outer,num e p.nz,
    DecoderArithmetic.Unpair.plusMap e p.sum⟩

private theorem sumAt (A : Base Γ)
    (nx : AddSeed.Pf Γ (number x) 512) (ny : AddSeed.Pf Γ (number y) 512)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ → ∀ z,
      AddSeed.Pf Θ (number z) 0 → AddSeed.Pf Θ (plus (g x) (g y) z) 0 →
      Fits Θ (st.view (g ∘ ρ) goal) d) :
    Fits Γ (st.view ρ goal) (d+3400) := by
  intro size
  let P := st.view ρ goal
  let N := P.imp .bot
  let i := Force.addContext Γ N
  have no : Pf (N::Γ) .bot (d+1+3300) := by
    refine Probe.Logic.Special.Counter.add (d:=d+1) (A.map i)
      (num i nx) (num i ny) ?_
    intro Θ j nz pair
    let e := Force.comp i j
    have w := mapped (g:=Fin.succ) (ρ:=ρ) (go e 0 nz pair) size
    exact ap (carry j (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)) w
  apply no.impI.classical.enlarge _ (by omega)
  change depth P ≤ _ at size
  simp only [price,Strong.K,N,depth]
  omega

theorem withStamp (A : Base Γ) (k : Bool)
    (nx : AddSeed.Pf Γ (number x) 512) (ny : AddSeed.Pf Γ (number y) 512)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ → ∀ i h w t z,
      Stamp Θ k (g x) (g y) i h w t z → Fits Θ (st.view (g ∘ ρ) goal) d) :
    Fits Γ (st.view ρ goal) (d+3400+3400+3400+50000+50000) := by
  refine labelAt (st:=st) (ρ:=ρ) (goal:=goal) (d:=d+3400+3400+3400+50000) (j:=0) A (by decide) ?_
  intro o₁ Θ₁ g₁ e₁ i ni zero
  refine labelAt (st:=st) (ρ:=g₁ ∘ ρ) (goal:=goal) (d:=d+3400+3400+3400) (j:=if k then 1 else 0) (A.map e₁) (by split <;> decide) ?_
  intro o₂ Θ₂ g₂ e₂ h nh bit
  let j := Force.comp e₁ e₂
  refine pairAt (st:=st) (ρ:=g₂ ∘ g₁ ∘ ρ) (goal:=goal) (d:=d+3400+3400) (A.map j) (num j nx) (num j ny) ?_
  intro o₃ Θ₃ g₃ e₃ w nw inner
  let p := Force.comp j e₃
  refine pairAt (st:=st) (ρ:=g₃ ∘ g₂ ∘ g₁ ∘ ρ) (goal:=goal) (d:=d+3400) (A.map p) (AddSeed.pad (num e₃ nh) (by decide))
    (AddSeed.pad nw (by decide)) ?_
  intro o₄ Θ₄ g₄ e₄ t nt outer
  let q := Force.comp p e₄
  refine sumAt (st:=st) (ρ:=g₄ ∘ g₃ ∘ g₂ ∘ g₁ ∘ ρ) (goal:=goal) (d:=d) (A.map q) (num q nx) (num q ny) ?_
  intro o₅ Θ₅ g₅ e₅ z nz sum
  let u := Force.comp e₄ e₅
  let v := Force.comp e₃ u
  let b := Force.comp e₂ v
  have ni' := num b ni
  have zero' := mapLab b zero
  have nh' := num v nh
  have bit' := mapLab v bit
  have nw' := num u nw
  have inner' := mapPair u inner
  have nt' := num e₅ nt
  have outer' := mapPair e₅ outer
  have final := go (Force.comp q e₅) (g₅ (g₄ (g₃ (g₂ i)))) (g₅ (g₄ (g₃ h))) (g₅ (g₄ w)) (g₅ t) z
    ⟨ni',zero',nh',bit',nw',inner',nt',outer',nz,sum⟩
  exact final

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeStamp

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEmitBase
section



/-! # The semantic inputs to the two fixed axiom scans

The relation is certified at zero binder depth. Only the Collection
case reads the second occurrence from register 17.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open Strong (Pf)
open Source.Forcing.Arithmetic.Test (numeralF)

def Semantic (G : HF.Formula 1) (Λ : List (HF.Formula 0)) (k : Bool) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {S : Fin 6 → Fin n} {z p q x : Fin n},
    Supplied Γ G S Λ → Pf Γ (number z) 0 → Pf Γ (numeralF z 0) 0 →
    Pf Γ (number p) 0 → Pf Γ (number q) 0 → Pf Γ (number x) 0 →
    Probe.Logic.Read Γ p q p q (wrapped k) x →
    Pf Γ (body k (S 2) (S 4) (S 3) z p (if k then q else p)) 120 →
    Pf Γ (valid (S 2) (S 3) x) (2^239)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEmitBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeShell
section




/-! # The fixed membership tests in the two schema conclusions -/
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
variable {X R Y W Z σ : Fin n} {G : HF.Formula 1} {S : Fin 6 → Fin n}
  {Λ : List (HF.Formula 0)} {l : Nat} {ρ : Fin l → Fin n}
open GuardRewrite (Bi)
open Row.Propositional (law combine)
open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectPath.TheoryCode (memAt allAt someAt)
open MatrixEval (op)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Probe.Logic (Read)
attribute [local instance] instCodingPattern

def markedBody (k : Bool) : Pattern :=
  op 5 (memAt (.lit 0) (.lit 2)) (if k then .y else .x)

theorem bodyAnd (k : Bool) (B : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (S 2)) 0) {r : Fin 3 → Fin n} (w : Stack Γ (S 2) σ r)
    (na : Pf Γ (number a) 0) (read : Read Γ p q p q (markedBody k) a) :
    Bi Γ (sat (S 2) (S 3) a σ)
      (andF (.mem (r 0) (r 2)) (sat (S 2) (S 3) (if k then q else p) σ)) Strong.K (2^235+100) := by
  unfold markedBody at read
  obtain ⟨b,c,nb,_,rb,rc,h⟩ := literalOp B live na read
  have eq : c = if k then q else p := by
    cases k
    · exact Read.xEq rc
    · exact Read.yEq rc
  subst c
  have v := literalMember B paid live w 0 2 nb rb
  have u := v.and (Bi.refl (sat (S 2) (S 3) (if k then q else p) σ))
  exact (bridge h u (by rw [satDepth];decide)
    ((Gate.satCombineSize ..).trans (by decide)) (by rw [depth_and,depth,satDepth]; decide)).pad
    (by decide)

def sepLine : Pattern := op 8 (memAt (.lit 0) (.lit 1)) (markedBody false)

theorem atSepLine (B : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (S 2)) 0) {r : Fin 3 → Fin n} (w : Stack Γ (S 2) σ r)
    (na : Pf Γ (number a) 0) (read : Read Γ p q p q sepLine a)
    (step : Pf Γ (law (.mem (r 0) (r 1))
      (andF (.mem (r 0) (r 2)) (sat (S 2) (S 3) p σ))) d) :
    Pf Γ (sat (S 2) (S 3) a σ) (max d (2^235)+200) := by
  unfold sepLine at read
  obtain ⟨b,c,nb,nc,rb,rc,h⟩ := literalOp B live na read
  have v := literalMember B paid live w 0 1 nb rb
  have u := bodyAnd false B paid live w nc rc
  have y := (v.iff u).symm.use step (fit (by
    simp only [depth,depth_and,satDepth]
    decide))
  exact pad (h.symm.use y (fit (by
    have := Gate.satCombineSize 8 (S 2) (S 3) b c σ
    rw [depth,satDepth]; omega))) (by omega)

theorem atCollLine (B : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (S 2)) 0) {r : Fin 3 → Fin n} (w : Stack Γ (S 2) σ r)
    (na : Pf Γ (number a) 0) (read : Read Γ p q p q (markedBody true) a)
    (member : Pf Γ (.mem (r 0) (r 2)) 0)
    (step : Pf Γ (sat (S 2) (S 3) q σ) d) :
    Pf Γ (sat (S 2) (S 3) a σ) (max d (2^235)+200) := by
  have v := bodyAnd true B paid live w na read
  have t := member.andI step (fit (by rw [depth_and,depth,satDepth]; decide))
  exact pad (v.symm.use t (fit (by simp only [depth,depth_and,satDepth]; decide))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeShell

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWalk
section


/-! # Introducing and opening live assignment stacks

Universal introduction must accept the caller's actual stack. Its
membership in the universe follows from the ordered pair equation.
Existential elimination keeps the two supplied addresses together.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Walk
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad get carry extra)
open MP (sat satMap satDepth)
open HistoryAgreement.Graph (Ground)
open Gate (atSomeStack atSomeStackSize)
open DecoderLookup (orderedDepth)
open Row.Unary.Alignment (takeBoth)
open private Row.Rejection.chooseStack from Hub.CodeRowGateRejectKey
open private Line.rename_comp from Hub.ClassCost
variable {n d : Nat} {Γ : List (HF.Formula n)} {U D x t h : Fin n} {Q : HF.Formula n}

theorem allI (G : Ground Γ U) (live : Pf Γ (.mem t U) 0)
    (go : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ h v, Pf Δ (.mem h (f U)) 0 → Pf Δ (ordered h (f t) v) 0 →
      Pf Δ (.mem v (f U)) 0 → Pf Δ (sat (f U) (f D) (f x) v) d) :
    Pf Γ (onStacks U D x t) (d+20000) := by
  refine pad (vary (d:=8192+d) G (pad live (by decide)) ?_) (by omega)
  intro m Δ f j a v la order lv
  let P := HF.Formula.mem v (f U)
  have u := Force.comp j (Force.addContext Δ P)
  exact (go (f:=f) u a v (extra P la) (extra P order) (get List.mem_cons_self)).inlineProof lv

theorem withStack (G : Ground Γ U) (live : Pf Γ (.mem t U) 0)
    (lh : Pf Γ (.mem h U) 0) (sm : depth Q ≤ 500)
    (go : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ v, Pf Δ (ordered (f h) (f t) v) 0 →
      Pf Δ (.mem v (f U)) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+20000) := by
  have a := Row.Rejection.chooseStack G (pad live (by decide)) lh
  refine pad (takeBoth (d:=d) (Q:=Q) a (by
    simp only [depth_ex,depth_and,depth,orderedDepth]
    decide) (by omega) ?_) (by omega)
  intro Δ e l o
  exact go e 0 o l

theorem withSome (p : Pf Γ (atSomeStack U D x t) 0) (sm : depth Q ≤ 500)
    (go : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ h v, Pf Δ (.mem h (f U)) 0 → Pf Δ (ordered h (f t) v) 0 →
      Pf Δ (sat (f U) (f D) (f x) v) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+20000) := by
  refine pad (takeBoth (Q:=Q) (d:=0+d+100) p ((atSomeStackSize ..).trans (by decide))
    (by omega) ?_) (by omega)
  intro Δ j l o
  refine takeBoth (d:=d) (Q:=rename Fin.succ Q) o (by
    simp only [depth_ex,depth_and,orderedDepth,satDepth]
    decide) (by rw [depth_rename]; omega) ?_
  intro Θ e order w
  rw [Line.rename_comp]
  exact go (Force.comp j e) 1 0 (carry e l) order w

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Walk
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWalk

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeQuantified
section



/-! # Quantifiers in scheme patterns at live stacks

Each new stack is passed to the client with its ordered pair law and
liveness, along with the child code found by opening the quantifier.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectPath.TheoryCode (allAt someAt)
open Strong (Pf K pad extra carry get fit)
open Row.MP (sat satMap satDepth)
open Row.Unary.Alignment.Lift (allE someIntro)
open Gate (atSomeStack atSomeStackMap atSomeStackSize)
open SetArithmetic (rename)
open GraphKit (depth)
open Probe.Logic (Read)
local instance : MatrixEval.Coding Pattern := ⟨.lit, .node⟩

variable {n d e : Nat} {Γ : List (HF.Formula n)}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Q : HF.Formula n}
  {a X Y Z W σ h v : Fin n} {Λ : List (HF.Formula 0)} {p : Pattern}

theorem underAll (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (allAt p) a)
    (go : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ h v b,
      Pf Δ (.mem h (f (s 2))) 0 → Pf Δ (ordered h (f σ) v) 0 →
      Pf Δ (.mem v (f (s 2))) 0 → Pf Δ (number b) 0 →
      Read Δ (f X) (f Y) (f Z) (f W) p b → Pf Δ (sat (f (s 2)) (f (s 3)) b v) d) :
    Pf Γ (sat (s 2) (s 3) a σ) (max d (2^233)+40000) := by
  obtain ⟨b,nb,sub,eq⟩ := literalAll B live na read
  have z : Pf Γ (onStacks (s 2) (s 3) b σ) (d+20000) := by
    refine Walk.allI B.ground live ?_
    intro m Δ f ext h v lh pair lv
    exact go ext h v (f b) lh pair lv (Row.MP.numMap ext nb) (sub.map ext)
  have sm := onStacksSize (s 2) (s 3) b σ
  exact pad (eq.symm.use z (fit (by rw [depth,satDepth];omega))) (by omega)

theorem underSome (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (someAt p) a)
    (lh : Pf Γ (.mem h (s 2)) 0)
    (go : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ v b, Pf Δ (ordered (f h) (f σ) v) 0 →
      Pf Δ (.mem v (f (s 2))) 0 → Pf Δ (number b) 0 →
      Read Δ (f X) (f Y) (f Z) (f W) p b → Pf Δ (sat (f (s 2)) (f (s 3)) b v) d) :
    Pf Γ (sat (s 2) (s 3) a σ) (max d (2^233)+40000) := by
  obtain ⟨b,nb,sub,eq⟩ := literalSome B live na read
  have sm := atSomeStackSize (s 2) (s 3) b σ
  have z : Pf Γ (atSomeStack (s 2) (s 3) b σ) (d+72+20000) := by
    refine Walk.withStack B.ground live lh sm ?_
    intro m Δ f ext v pair lv
    rw [atSomeStackMap]
    exact someIntro (carry ext lh) pair
      (go ext v (f b) pair lv (Row.MP.numMap ext nb) (sub.map ext))
  exact pad (eq.symm.use z (fit (by rw [depth,satDepth];omega))) (by omega)

theorem readAllAt (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (allAt p) a)
    (hA : Pf Γ (sat (s 2) (s 3) a σ) e) (lh : Pf Γ (.mem h (s 2)) 0)
    (o : Pf Γ (ordered h σ v) 0) :
    ∃ b, Pf Γ (number b) 0 ∧ Read Γ X Y Z W p b ∧
      Pf Γ (sat (s 2) (s 3) b v) (max e (2^233)+40000) := by
  obtain ⟨b,nb,sub,eq⟩ := literalAll B live na read
  let S := onStacks (s 2) (s 3) b σ
  have sm := onStacksSize (s 2) (s 3) b σ
  have t := eq.use hA (fit (by rw [depth,satDepth];omega))
  have z := allE (get (p:=S) (Γ:=S :: Γ) List.mem_cons_self) (extra S lh) (extra S o)
  exact ⟨b,nb,sub,pad (z.inlineProof t) (by omega)⟩

theorem readSome (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (someAt p) a)
    (hA : Pf Γ (sat (s 2) (s 3) a σ) e) (sm : depth Q ≤ 500)
    (go : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ h v b,
      Pf Δ (.mem h (f (s 2))) 0 → Pf Δ (ordered h (f σ) v) 0 →
      Pf Δ (.mem v (f (s 2))) 0 → Pf Δ (number b) 0 →
      Read Δ (f X) (f Y) (f Z) (f W) p b → Pf Δ (sat (f (s 2)) (f (s 3)) b v) 0 →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (max e (2^233)+d+40000) := by
  obtain ⟨b,nb,sub,eq⟩ := literalSome B live na read
  let S := atSomeStack (s 2) (s 3) b σ
  have sb := atSomeStackSize (s 2) (s 3) b σ
  have t := eq.use hA (fit (by rw [depth,satDepth];omega))
  have z : Pf (S :: Γ) Q (8448+d+20000) := by
    refine Walk.withSome (x:=b) (U:=s 2) (D:=s 3) (t:=σ) (get List.mem_cons_self) sm ?_
    intro m Δ f e h v lh o hb
    have e₀ : Force.extend f Γ Δ := Force.comp (Force.addContext Γ S) e
    have lv := liveStack (B.ground.map e₀) (pad (carry e₀ live) (by decide)) lh o
    let P := HF.Formula.mem v (f (s 2))
    have ext := Force.comp e₀ (Force.addContext Δ P)
    exact (go ext h v (f b) (extra P lh) (extra P o) (get List.mem_cons_self)
      (Row.MP.numMap ext nb) (sub.map ext) (extra P hb)).inlineProof lv
  exact pad (z.inlineProof t) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeQuantified

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEmitKey
section


/-! # Reading the body row for an axiom at depth zero

The second component of the parameter pair is the literal zero.
Register 16 remains available for the body code throughout the read.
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
open Probe.Logic.Special.Counter (Known)

namespace Emit

def key (k : Bool) := pair (.lit (if k then 1 else 0)) (pair (.var 15) (.lit 0) : E)

theorem labelMap {o j} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}
    (e : Force.extend g Γ Θ) (a : AddSeed.Pf Γ (numeralF y j) 0) :
    AddSeed.Pf Θ (numeralF (g y) j) 0 := by
  have h := DecoderArithmetic.Values.carry e a
  rw [Line.rename_num] at h
  exact h

private theorem known (s : Stamp Γ k x y i h w t z)
    (zero : AddSeed.Pf Γ (numeralF y 0) 0) (pos : Register st ρ 15 x) :
    Known Γ st.slots ρ st.reg (key k) t (2^229) := by
  exact Known.pad (e:=2^229) (Known.pair (Known.lit
    (s.bit.enlarge (by decide) (by decide)) (by split <;> decide))
    (Known.pair (Known.reg pos) (Known.lit (zero.enlarge (by decide) (by decide)) (by decide))
      (s.inner.enlarge (by decide) (by decide)))
    (s.outer.enlarge (by decide) (by decide))) (by decide)

private theorem input (s : Stamp Γ k x y i h w t z)
    (zero : AddSeed.Pf Γ (numeralF y 0) 0) (pos : Register st ρ 15 x) :
    Input Γ st ρ (key k) t := by
  refine ⟨AddSeed.pad s.nt (by decide),?_⟩
  intro o Θ g e
  refine ⟨known (s.map e) (labelMap e zero) (pos.map g),?_⟩
  intro b Ξ f j a
  exact known ((s.map e).map j) (labelMap j (labelMap e zero))
    (((pos.map g).map f).push a (by decide))

def antecedent (k : Bool) : MatrixEval.P :=
  testBody (if k then 1 else 0) (.lit 0) (.var 16) (.var (if k then 17 else 16))

theorem read {goal : MatrixEval.P} (a : Placed Γ G Λ S st ρ L r R l M c v)
    (s : Stamp Γ k x y i h w t z) (zero : AddSeed.Pf Γ (numeralF y 0) 0)
    (pos : Register st ρ 15 x) (rx : Register st ρ 16 p) (ry : Register st ρ 17 q)
    (np : AddSeed.Pf Γ (number p) 0) (nq : AddSeed.Pf Γ (number q) 0)
    (go : ∀ {Θ : List (HF.Formula n)}, Force.extend id Γ Θ →
      Pf Θ (body k (S 2) (S 4) (S 3) y p (if k then q else p)) 120 →
      Fits Θ (st.view ρ goal) d) :
    Fits Γ (st.view ρ (.imp (antecedent k) goal)) (max d (2^232+25000)+6) := by
  have ax : Input Γ st ρ (.var 16) p :=
    Input.reg (.reg rx (AddSeed.pad np (by decide))) (by decide)
  have ay : Input Γ st ρ (.var (if k then 17 else 16)) (if k then q else p) := by
    cases k
    · exact ax
    · exact Input.reg (.reg ry (AddSeed.pad nq (by decide))) (by decide)
  refine a.premise false (input s zero pos) ax ay ?_
  intro Θ e child
  let u := s.map e
  exact go e (fromBodyRow (k:=k) (u.bit.enlarge (by decide) le_rfl)
    (u.outer.enlarge (by decide) le_rfl) (u.inner.enlarge (by decide) le_rfl) child)

end Emit
end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEmitKey
