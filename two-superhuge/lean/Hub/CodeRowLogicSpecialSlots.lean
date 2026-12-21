import Hub.CodeRowLogicReflMatrix
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialSlots
section



/-! # Registers for the finite substitution report

Slots 12, 22, 13 and 21 hold the term, kind and operand codes.
Slots 23 through 26 are needed by equality substitution.
-/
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

def queryStage := (((((((Logic.stage.push 12).push 22).push 13).push 21).push 23).push 24).push 25).push 26

def querySlots (f : Fin 17 → Fin n) (L Z l D M c t o x y a b z w : Fin n) : Fin 20 → Fin n :=
  Fin.cases w (Fin.cases z (Fin.cases b (Fin.cases a (Fin.cases y (Fin.cases x
    (Fin.cases o (Fin.cases t (Logic.slots f L Z l D M c))))))))

structure Room (Γ : List (HF.Formula n)) (L t o x y a b z w : Fin n) : Prop where
  term : Small Γ L t (2^230)
  kind : Small Γ L o (2^230)
  source : Small Γ L x (2^230)
  target : Small Γ L y (2^230)
  first : Small Γ L a (2^230)
  second : Small Γ L b (2^230)
  left : Small Γ L z (2^230)
  right : Small Γ L w (2^230)

def probes (p : P) := P.ex 12 (.ex 22 (.ex 13 (.ex 21 (.ex 23 (.ex 24 (.ex 25 (.ex 26 p)))))))

theorem roomAt {p : P} (lim : Logic.stage.Limit (Logic.slots f L Z l D M c) L)
    (r : Room Γ L t o x y a b z w)
    (h : Fits Γ (queryStage.view (querySlots f L Z l D M c t o x y a b z w) p) d) :
    Fits Γ (Logic.stage.view (Logic.slots f L Z l D M c) (probes p)) (max d (2^230)+480) := by
  have st := lim.push t 12
  have so := st.push o 22
  have sx := so.push x 13
  have sy := sx.push y 21
  have sa := sy.push a 23
  have sb := sa.push b 24
  have sz := sb.push z 25
  have p₈ := Stage.pick (j:=26) (p:=p) sz r.right h
  have p₇ := Stage.pick (j:=25) (p:=.ex 26 p) sb r.left p₈
  have p₆ := Stage.pick (j:=24) (p:=.ex 25 (.ex 26 p)) sa r.second p₇
  have p₅ := Stage.pick (j:=23) (p:=.ex 24 (.ex 25 (.ex 26 p))) sy r.first p₆
  have p₄ := Stage.pick (j:=21) (p:=.ex 23 (.ex 24 (.ex 25 (.ex 26 p)))) sx r.target p₅
  have p₃ := Stage.pick (j:=13) (p:=.ex 21 (.ex 23 (.ex 24 (.ex 25 (.ex 26 p))))) so r.source p₄
  have p₂ := Stage.pick (j:=22) (p:=.ex 13 (.ex 21 (.ex 23 (.ex 24 (.ex 25 (.ex 26 p)))))) st r.kind p₃
  have p₁ := Stage.pick (j:=12) (p:=.ex 22 (.ex 13 (.ex 21 (.ex 23 (.ex 24 (.ex 25 (.ex 26 p)))))))
    lim r.term p₂
  exact p₁.pad (by omega)

theorem kindAt {k : Nat} (A : Base Γ) (hk : k ≤ 1)
    (no : AddSeed.Pf Γ (number o) 512) (lit : AddSeed.Pf Γ (numeralF o k) 24) :
    Fits Γ (queryStage.view (querySlots f L Z l D M c t o x y a b z w)
      (.eq (.var 22) (.lit k))) (2^230) := by
  exact Tree.checkVar (t:=queryStage) (j:=22) (k:=0) A
    ⟨.there (.there (.there (.there (.there (.there .here))))),rfl,rfl⟩
    no (.lit no (by omega) lit) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialSlots

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflReplay
section



/-! # Replaying the equality axiom in the substitution test

Separate the graph of the parsed implication from the two requested
instances. One set of intermediate pair values then gives the same
arithmetic comparison and bounds for both queries.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open MatrixEval (E P)
open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open Calc (Tree)
open Special (querySlots queryStage Room)
variable {L O l M c o b w z : Fin n}

structure Replay (Γ : List (HF.Formula n)) (a X Y Z W t r i j u v k b : Fin n) : Prop where
  outer : Parts Γ t r a
  tag : AddSeed.Pf Γ (numeralF t 7) 24
  body : Parts Γ i j r
  left : Parts Γ u v i
  leftTag : AddSeed.Pf Γ (numeralF u 3) 24
  terms : Parts Γ X Y v
  right : Parts Γ k b j
  rightTag : AddSeed.Pf Γ (numeralF k 7) 24
  forms : Parts Γ Z W b

theorem replay (h : Read Γ X Y Z W (Pattern.logical 25) a) :
    ∃ t r i j u v k b, Replay Γ a X Y Z W t r i j u v k b := by
  change Read Γ X Y Z W (.node (.lit 7) (.node (.node (.lit 3) (.node .x .y))
    (.node (.lit 7) (.node .z .w)))) a at h
  cases h with
  | pair nt nr top hl hr =>
    cases hl with
    | lit tag =>
      cases hr with
      | pair ni nj mid h₁ h₂ =>
        cases h₁ with
        | pair nu nv lt h₃ h₄ =>
          cases h₃ with
          | lit ltag =>
            cases h₄ with
            | pair nx ny terms hx hy =>
              cases hx
              cases hy
              cases h₂ with
              | pair nk nb rt h₅ h₆ =>
                cases h₅ with
                | lit rtag =>
                  cases h₆ with
                  | pair nz nw forms hz hw =>
                    cases hz
                    cases hw
                    exact ⟨_,_,_,_,_,_,_,_,⟨nt.arithmetic,nr.arithmetic,top.arithmetic⟩,
                      tag.arithmetic,⟨ni.arithmetic,nj.arithmetic,mid.arithmetic⟩,
                      ⟨nu.arithmetic,nv.arithmetic,lt.arithmetic⟩,ltag.arithmetic,
                      ⟨nx.arithmetic,ny.arithmetic,terms.arithmetic⟩,
                      ⟨nk.arithmetic,nb.arithmetic,rt.arithmetic⟩,rtag.arithmetic,
                      ⟨nz.arithmetic,nw.arithmetic,forms.arithmetic⟩⟩

theorem Replay.bounds (h : Replay Γ a X Y Z W t r i j u v k b)
    (A : Base Γ) (nl : AddSeed.Pf Γ (number L) 0) (na : AddSeed.Pf Γ (number a) 48)
    (la : AddSeed.Pf Γ (.mem a L) (2^224)) :
    Small Γ L X (2^230) ∧ Small Γ L Y (2^230) ∧
    Small Γ L Z (2^230) ∧ Small Γ L W (2^230) := by
  have s := h.body.below A nl h.outer.right (h.outer.below A nl na la).2
  have p := h.terms.below A nl h.left.right (h.left.below A nl h.body.left s.1).2
  have q := h.forms.below A nl h.right.right (h.right.below A nl h.body.right s.2).2
  exact ⟨smallOf A nl h.terms.left p.1 (by decide),smallOf A nl h.terms.right p.2 (by decide),
    smallOf A nl h.forms.left q.1 (by decide),smallOf A nl h.forms.right q.2 (by decide)⟩

def pattern25 : E :=
  let J := fun u v => E.bin .pair u v
  J (.lit 7) (J (J (.lit 3) (J (.var 23) (.var 24)))
    (J (.lit 7) (J (.var 25) (.var 26))))

theorem Replay.check (h : Replay Γ (f 10) X Y Z W t r i j u v k b)
    (A : Base Γ) (na : AddSeed.Pf Γ (number (f 10)) 48) :
    Fits Γ (queryStage.view (querySlots f L O l D M c a o x y X Y Z W)
      (.eq (.var 10) pattern25)) (2^230) := by
  let σ := querySlots f L O l D M c a o x y X Y Z W
  have term : Tree Γ queryStage.slots σ queryStage.reg
      (.bin .pair (.var 23) (.var 24)) v 1 :=
    .node (AddSeed.pad h.left.right (by decide)) h.terms.eq
      (.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ (AddSeed.pad h.terms.left (by decide)))
      (.reg ⟨.there (.there .here),rfl,rfl⟩ (AddSeed.pad h.terms.right (by decide)))
  have form : Tree Γ queryStage.slots σ queryStage.reg
      (.bin .pair (.var 25) (.var 26)) b 1 :=
    .node (AddSeed.pad h.right.right (by decide)) h.forms.eq
      (.reg ⟨.there .here,rfl,rfl⟩ (AddSeed.pad h.forms.left (by decide)))
      (.reg ⟨.here,rfl,rfl⟩ (AddSeed.pad h.forms.right (by decide)))
  have tree : Tree Γ queryStage.slots σ queryStage.reg pattern25 (f 10) 4 :=
    .node (AddSeed.pad na (by decide)) h.outer.eq
      (.lit (AddSeed.pad h.outer.left (by decide)) (by decide) h.tag)
      (.node (AddSeed.pad h.outer.right (by decide)) h.body.eq
        (.node (AddSeed.pad h.body.left (by decide)) h.left.eq
          (.lit (AddSeed.pad h.left.left (by decide)) (by decide) h.leftTag) term)
        (.node (AddSeed.pad h.body.right (by decide)) h.right.eq
          (.lit (AddSeed.pad h.right.left (by decide)) (by decide) h.rightTag) form))
  exact Tree.checkVar (t:=queryStage) (j:=10) A
    ⟨.there (.there (.there (.there (.there (.there (.there (.there .here))))))),rfl,rfl⟩
    (AddSeed.pad na (by decide)) tree (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflReplay

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialReport
section


/-! # Reporting a requested row missing from a closed substitution table

The term and formula cases differ only at the final choice of column.
All witnesses live below the same limit supplied by the test.
-/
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
open private Probe.localInstance from Hub.CodeRowReportRequest
open private Logic.replayHeader from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReport
open Trail.Loaded (loaded)
variable {k : Nat}

private theorem testShape :
    Inst.bad = P.ex 9 (.ex 10 (.both Logic.header (probes Inst.probe))) := rfl

private theorem probe {ρ : Fin 20 → Fin n} (hk : k ≤ 1)
    (kind : Fits Γ (queryStage.view ρ (.eq (.var 22) (.lit k))) (2^230))
    (ask : Fits Γ (queryStage.view ρ Inst.ask) (2^231))
    (missing : Fits Γ (queryStage.view ρ (Inst.missing k)) (2^232+2^226)) :
    Fits Γ (queryStage.view ρ Inst.probe) (2^232+2^226+64) := by
  have z := Stage.both kind missing
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · exact (Stage.both ask (Stage.left
      (.both (.eq (.var 22) (.lit 1)) (Inst.missing 1)) z)).pad (by decide)
  · exact (Stage.both ask (Stage.right
      (.both (.eq (.var 22) (.lit 0)) (Inst.missing 0)) z)).pad (by decide)

theorem report (A : Base Γ)
    (r : Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (line : LineData Γ (f 12) (f 16) (f 7) (f 11) (f 6) (f 5) (f 4))
    (h : Parts Γ c (f 10) (f 6)) (room : Room Γ L t o x y a b z w)
    (hk : k ≤ 1) (no : AddSeed.Pf Γ (number o) 512) (lit : AddSeed.Pf Γ (numeralF o k) 24)
    (ask : Fits Γ (queryStage.view (querySlots f L Z l D M c t o x y a b z w) Inst.ask) (2^231))
    (missing : Fits Γ (queryStage.view
      (querySlots f L Z l D M c t o x y a b z w) (Inst.missing k)) (2^232+2^226)) :
    Pf Γ (bad Inst.bad L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)) (2^232+2^226+2048) := by
  let ρ := querySlots f L Z l D M c t o x y a b z w
  let σ := pack (f 4) (f 5) (f 6) (f 11) M D l L Z (f 12)
  have sy := h.below A r.nl (AddSeed.pad line.head (by decide)) r.head
  have left := smallOf A r.nl h.left sy.1 (by decide)
  have right := smallOf A r.nl h.right sy.2 (by decide)
  have lim : loaded.Limit σ L :=
    ((((Trail.onPath L Z (f 12) l D M).push (f 11) 5).push (f 6) 6).push (f 5) 7).push (f 4) 8
  have p := probe (ρ:=ρ) hk (kindAt A hk no lit) ask missing
  have q := roomAt (p:=Inst.probe) (Logic.limit f L Z l D M c) room p
  have header := Logic.replayHeader (Z:=Z) (l:=l) (L:=L) (D:=D) (M:=M) A line.head h
  have u := Stage.pick (j:=10) (p:=.both Logic.header (probes Inst.probe)) (lim.push c 9)
    right (Stage.both header q)
  have out := Stage.pick (j:=9) (p:=.ex 10 (.both Logic.header (probes Inst.probe))) lim left u
  have k : Fits Γ (bad Inst.bad L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)) (2^232+2^226+2048) := by
    rw [testShape]
    exact out.pad (by decide)
  apply k
  have ready : Trail.Prepared loaded :=
    (((((((Trail.Prepared.start.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
  have s := Probe.localInstance
  unfold Trail.Local at s
  exact (ready.bound σ Inst.bad).trans (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialReport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflAsk
section



/-! # The four query alternatives in equality substitution -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open MatrixEval (E P)
open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open Calc (Tree)
open Special (querySlots queryStage Room)
variable {L O l M c o b w z : Fin n}

def terms25 : P :=
  .both (.eq (.var 22) (.lit 0)) (.both (.eq (.var 12) (.lit 0))
    (.both (.eq (.var 13) (.var 21))
      (.either (.eq (.var 13) (.var 23)) (.eq (.var 13) (.var 24)))))

def forms25 : P :=
  .both (.eq (.var 22) (.lit 1)) (.both (.eq (.var 13) (.var 8))
    (.either (.both (.eq (.var 12) (.var 23)) (.eq (.var 21) (.var 25)))
      (.both (.eq (.var 12) (.var 24)) (.eq (.var 21) (.var 26)))))

private def front : P → P
  | .either p _ => p
  | p => p

private def tail : P → P
  | .either _ q => q
  | q => q

theorem request (A : Base Γ) (h : Read Γ X Y Z W (Pattern.logical 25) (f 10))
    (tag : Pf Γ (numeralF (f 5) 25) 0)
    (nt : AddSeed.Pf Γ (number (f 5)) 0) (np : AddSeed.Pf Γ (number (f 10)) 48)
    (choice : Fits Γ (queryStage.view (querySlots f L O l D M c a o x y X Y Z W)
      (.either terms25 forms25)) (2^230+256)) :
    Fits Γ (queryStage.view (querySlots f L O l D M c a o x y X Y Z W) Inst.ask) (2^231) := by
  let σ := querySlots f L O l D M c a o x y X Y Z W
  have first : Fits Γ (queryStage.view σ (.eq (.var 7) (.lit 25))) (2^230) :=
    Tree.checkVar (t:=queryStage) (j:=7) (k:=0) A
      ⟨.there (.there (.there (.there (.there (.there (.there (.there
        (.there (.there (.there .here)))))))))),rfl,rfl⟩ (AddSeed.pad nt (by decide))
      (.lit (AddSeed.pad nt (by decide)) (by decide) tag.arithmetic) (by decide)
  obtain ⟨_,_,_,_,_,_,_,_,data⟩ := replay h
  have test : Fits Γ (queryStage.view σ (.eq (.var 10) pattern25)) (2^230) :=
    data.check A np
  have ask := Stage.both first (Stage.both test choice)
  exact (Stage.right (front Inst.ask) (Stage.right (front (tail Inst.ask))
    (Stage.right (front (tail (tail Inst.ask))) ask))).pad (by decide)

private theorem same {σ : Fin 20 → Fin n} {j k : Nat} (A : Base Γ)
    (h : ∃ i, queryStage.reg j = .bvar i ∧ σ (queryStage.slots.bound i) = x)
    (e : ∃ i, queryStage.reg k = .bvar i ∧ σ (queryStage.slots.bound i) = x)
    (nx : AddSeed.Pf Γ (number x) 48) :
    Fits Γ (queryStage.view σ (.eq (.var j) (.var k))) (2^230) :=
  Tree.checkVar (t:=queryStage) (j:=j) (k:=0) A h
    (AddSeed.pad nx (by decide)) (.reg e (AddSeed.pad nx (by decide))) (by decide)

theorem askTerm (A : Base Γ) (h : Read Γ X Y Z W (Pattern.logical 25) (f 10))
    (tag : Pf Γ (numeralF (f 5) 25) 0)
    (nt : AddSeed.Pf Γ (number (f 5)) 0) (np : AddSeed.Pf Γ (number (f 10)) 48)
    (no : AddSeed.Pf Γ (number o) 512) (lit : AddSeed.Pf Γ (numeralF o 0) 24)
    (sel : x = X ∨ x = Y) :
    Fits Γ (queryStage.view (querySlots f L O l D M c o o x x X Y Z W) Inst.ask) (2^231) := by
  refine request A h tag nt np ?_
  let σ := querySlots f L O l D M c o o x x X Y Z W
  obtain ⟨_,_,_,_,_,_,_,_,data⟩ := replay h
  have nx : AddSeed.Pf Γ (number x) 48 := by
    rcases sel with rfl|rfl
    · exact data.terms.left
    · exact data.terms.right
  have kind : Fits Γ (queryStage.view σ (.eq (.var 22) (.lit 0))) (2^230) :=
    Special.kindAt A (by decide) no lit
  have zero : Fits Γ (queryStage.view σ (.eq (.var 12) (.lit 0))) (2^230) :=
    Tree.checkVar (t:=queryStage) (j:=12) (k:=0) A
      ⟨.there (.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩
      no (.lit no (by decide) lit) (by decide)
  have dx : ∃ i, queryStage.reg 13 = .bvar i ∧ σ (queryStage.slots.bound i) = x :=
    ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩
  have test := same (k:=21) A dx ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ nx
  have which : Fits Γ (queryStage.view σ
      (.either (.eq (.var 13) (.var 23)) (.eq (.var 13) (.var 24)))) (2^230+13) := by
    rcases sel with eq|eq
    · exact Stage.left _ (same (k:=23) A dx ⟨.there (.there (.there .here)),rfl,eq.symm⟩ nx)
    · exact (Stage.right _ (same (k:=24) A dx ⟨.there (.there .here),rfl,eq.symm⟩ nx)).pad (by decide)
  exact (Stage.left forms25 (Stage.both kind (Stage.both zero (Stage.both test which)))).pad (by decide)

theorem askForm (A : Base Γ) (h : Read Γ X Y Z W (Pattern.logical 25) (f 10))
    (tag : Pf Γ (numeralF (f 5) 25) 0)
    (nt : AddSeed.Pf Γ (number (f 5)) 0) (np : AddSeed.Pf Γ (number (f 10)) 48)
    (nu : AddSeed.Pf Γ (number (f 4)) 0)
    (no : AddSeed.Pf Γ (number o) 512) (lit : AddSeed.Pf Γ (numeralF o 1) 24)
    (sel : (x = X ∧ y = Z) ∨ (x = Y ∧ y = W)) :
    Fits Γ (queryStage.view (querySlots f L O l D M c x o (f 4) y X Y Z W) Inst.ask) (2^231) := by
  refine request A h tag nt np ?_
  let σ := querySlots f L O l D M c x o (f 4) y X Y Z W
  obtain ⟨_,_,_,_,_,_,_,_,data⟩ := replay h
  have kind : Fits Γ (queryStage.view σ (.eq (.var 22) (.lit 1))) (2^230) :=
    Special.kindAt A (by decide) no lit
  have dt : ∃ i, queryStage.reg 12 = .bvar i ∧ σ (queryStage.slots.bound i) = x :=
    ⟨.there (.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩
  have dy : ∃ i, queryStage.reg 21 = .bvar i ∧ σ (queryStage.slots.bound i) = y :=
    ⟨.there (.there (.there (.there .here))),rfl,rfl⟩
  have test : Fits Γ (queryStage.view σ (.eq (.var 13) (.var 8))) (2^230) :=
    same A ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩
      ⟨.there (.there (.there (.there (.there (.there (.there (.there
        (.there (.there .here))))))))),rfl,rfl⟩ (AddSeed.pad nu (by decide))
  have which : Fits Γ (queryStage.view σ
      (.either (.both (.eq (.var 12) (.var 23)) (.eq (.var 21) (.var 25)))
        (.both (.eq (.var 12) (.var 24)) (.eq (.var 21) (.var 26))))) (2^230+37) := by
    rcases sel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Stage.left _ (Stage.both
        (same (k:=23) A dt ⟨.there (.there (.there .here)),rfl,rfl⟩ data.terms.left)
        (same (k:=25) A dy ⟨.there .here,rfl,rfl⟩ data.forms.left))
    · exact (Stage.right _ (Stage.both
        (same (k:=24) A dt ⟨.there (.there .here),rfl,rfl⟩ data.terms.right)
        (same (k:=26) A dy ⟨.here,rfl,rfl⟩ data.forms.right))).pad (by decide)
  exact (Stage.right terms25 (Stage.both kind (Stage.both test which))).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflAsk

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialAsk
section


/-! # Both bounded requests for specialisation and existential introduction -/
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



private theorem label (A : Base Γ) (sj : j ≤ 31)
    (tag : Pf Γ (numeralF (f 5) j) 0) (nt : AddSeed.Pf Γ (number (f 5)) 0) :
    Fits Γ (queryStage.view (querySlots f L Z l D M c t o x y a b z w)
      (.eq (.var 7) (.lit j))) (2^230) :=
  Tree.checkVar (t:=queryStage) (j:=7) (k:=0) A ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.here))))))))))),rfl,rfl⟩
    (AddSeed.pad nt (by decide)) (.lit (AddSeed.pad nt (by decide)) sj tag.arithmetic) (by decide)

private def pat (j : Nat) : E :=
  let p : E → E → E := E.bin .pair
  p (.lit 7) (if j = 20 then p (p (.lit 9) (.var 13)) (.var 21)
    else p (.var 21) (p (.lit 10) (.var 13)))

theorem askTerm (A : Base Γ) (hj : j = 20 ∨ j = 23)
    (tag : Pf Γ (numeralF (f 5) j) 0) (nt : AddSeed.Pf Γ (number (f 5)) 0)
    (nv : AddSeed.Pf Γ (number (f 4)) 0)
    (no : AddSeed.Pf Γ (number o) 0) (lit : AddSeed.Pf Γ (numeralF o 0) 0) :
    Fits Γ (queryStage.view (querySlots f L Z l D M c o o (f 4) (f 4) o o o o)
      Inst.ask) (2^231) := by
  let σ := querySlots f L Z l D M c o o (f 4) (f 4) o o o o
  have tag' : Fits Γ (queryStage.view σ (.eq (.var 7) (.lit j))) (2^230) :=
    label A (by omega) tag nt
  have test : Fits Γ (queryStage.view σ
      (.either (.eq (.var 7) (.lit 20)) (.eq (.var 7) (.lit 23)))) (2^230+13) := by
    rcases hj with rfl|rfl
    · exact Stage.left _ tag'
    · exact (Stage.right _ tag').pad (by decide)
  have kind : Fits Γ (queryStage.view σ (.eq (.var 22) (.lit 0))) (2^230) :=
    kindAt A (by decide) no.arithmetic lit.arithmetic
  have zero : Fits Γ (queryStage.view σ (.eq (.var 12) (.lit 0))) (2^230) :=
    Tree.checkVar (t:=queryStage) (j:=12) (k:=0) A ⟨.there (.there (.there (.there (.there (.there (.there (.here))))))),rfl,rfl⟩
      (AddSeed.pad no (by decide)) (.lit (AddSeed.pad no (by decide)) (by decide) lit.arithmetic) (by decide)
  have u : ∃ i, queryStage.reg 8 = .bvar i ∧ σ (queryStage.slots.bound i) = f 4 := ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.here)))))))))),rfl,rfl⟩
  have inc := Stage.both (Equal.same (σ:=σ) (j:=13) (k:=8) A ⟨.there (.there (.there (.there (.there (.here))))),rfl,rfl⟩ u nv.arithmetic)
    (Equal.same (σ:=σ) (j:=21) (k:=8) A ⟨.there (.there (.there (.there (.here)))),rfl,rfl⟩ u nv.arithmetic)
  have body := Stage.both test (Stage.both kind (Stage.both zero inc))
  exact (Stage.right (Equal.front Inst.ask) (Stage.left (Equal.tail (Equal.tail Inst.ask)) body)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialAsk

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialForm
section


/-! # The formula query for both quantifier rules -/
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



theorem askForm (A : Base Γ) (hj : j = 20 ∨ j = 23)
    (tag : Pf Γ (numeralF (f 5) j) 0) (nt : AddSeed.Pf Γ (number (f 5)) 0)
    (nv : AddSeed.Pf Γ (number (f 4)) 0) (np : AddSeed.Pf Γ (number (f 10)) 48)
    (no : AddSeed.Pf Γ (number o) 0) (lit : AddSeed.Pf Γ (numeralF o 1) 0)
    (s : Spine Γ j (f 10) x y t r l' u) :
    Fits Γ (queryStage.view (querySlots f L Z l D M c (f 4) o x y o o o o)
      Inst.ask) (2^231) := by
  let σ := querySlots f L Z l D M c (f 4) o x y o o o o
  have kind : Fits Γ (queryStage.view σ (.eq (.var 22) (.lit 1))) (2^230) :=
    kindAt A (by decide) no.arithmetic lit.arithmetic
  have test : Fits Γ (queryStage.view σ (.eq (.var 7) (.lit j))) (2^230) :=
    label A (by omega) tag nt
  have copy : Fits Γ (queryStage.view σ (.eq (.var 12) (.var 8))) (2^230) :=
    Equal.same (σ:=σ) (j:=12) (k:=8) A ⟨.there (.there (.there (.there (.there (.there (.there (.here))))))),rfl,rfl⟩ ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.here)))))))))),rfl,rfl⟩ nv.arithmetic
  rcases hj with rfl|rfl
  · have root : Tree Γ queryStage.slots σ queryStage.reg (pat 20) (f 10) 3 :=
      .node (x:=t) (y:=r) (AddSeed.pad np (by decide)) s.outer.eq
        (.lit (AddSeed.pad s.outer.left (by decide)) (by decide) s.tag)
        (.node (x:=l') (y:=y) (AddSeed.pad s.outer.right (by decide)) s.mid.eq
          (.node (x:=u) (y:=x) (AddSeed.pad s.mid.left (by decide)) s.inner.eq
            (.lit (AddSeed.pad s.inner.left (by decide)) (by decide) s.binder)
            (.reg ⟨.there (.there (.there (.there (.there (.here))))),rfl,rfl⟩ (AddSeed.pad s.inner.right (by decide))))
          (.reg ⟨.there (.there (.there (.there (.here)))),rfl,rfl⟩ (AddSeed.pad s.mid.right (by decide))))
    have val := Tree.checkVar (x:=f 10) (f:=σ) (t:=queryStage) (j:=10) A ⟨.there (.there (.there (.there (.there (.there (.there (.there (.here)))))))),rfl,rfl⟩
      (AddSeed.pad np (by decide)) root (by decide)
    have choose := Stage.left (.both (.eq (.var 7) (.lit 23)) (.eq (.var 10) (pat 23))) (Stage.both test val)
    have body := Stage.both kind (Stage.both copy choose)
    exact (Stage.right (Equal.front Inst.ask) (Stage.right (Equal.front (Equal.tail Inst.ask))
      (Stage.left (Equal.tail (Equal.tail (Equal.tail Inst.ask))) body))).pad (by decide)
  · have root : Tree Γ queryStage.slots σ queryStage.reg (pat 23) (f 10) 3 :=
      .node (x:=t) (y:=r) (AddSeed.pad np (by decide)) s.outer.eq
        (.lit (AddSeed.pad s.outer.left (by decide)) (by decide) s.tag)
        (.node (x:=y) (y:=l') (AddSeed.pad s.outer.right (by decide)) s.mid.eq
          (.reg ⟨.there (.there (.there (.there (.here)))),rfl,rfl⟩ (AddSeed.pad s.mid.left (by decide)))
          (.node (x:=u) (y:=x) (AddSeed.pad s.mid.right (by decide)) s.inner.eq
            (.lit (AddSeed.pad s.inner.left (by decide)) (by decide) s.binder)
            (.reg ⟨.there (.there (.there (.there (.there (.here))))),rfl,rfl⟩ (AddSeed.pad s.inner.right (by decide)))))
    have val := Tree.checkVar (x:=f 10) (f:=σ) (t:=queryStage) (j:=10) A ⟨.there (.there (.there (.there (.there (.there (.there (.there (.here)))))))),rfl,rfl⟩
      (AddSeed.pad np (by decide)) root (by decide)
    have choose := Stage.right (.both (.eq (.var 7) (.lit 20)) (.eq (.var 10) (pat 20))) (Stage.both test val)
    have body := Stage.both kind (Stage.both copy choose)
    exact (Stage.right (Equal.front Inst.ask) (Stage.right (Equal.front (Equal.tail Inst.ask))
      (Stage.left (Equal.tail (Equal.tail (Equal.tail Inst.ask))) body))).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialForm
