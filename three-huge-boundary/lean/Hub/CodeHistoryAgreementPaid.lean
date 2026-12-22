import Hub.CodeRowLogicSpecialDiv
import Hub.CodeJointLocalRow
import Two.Accept
import Hub.CodeRowTrailProof
import Hub.CodeRowMPReachSyntax
import Hub.CodeDecoderMonotoneRows
import Hub.CodeRowMPReachModulusOpen
import Hub.CodeRowFlagCompare

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPaid
section


/-! # The actual term and formula graph tests and their output guards -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

open private Line.rename_ex from Hub.ClassCost
open DecoderLookup (orderedDepth numberDepth entryDepth)
open GraphKit (depth_ex)
variable {w : Fin n} {σ : Fin 4 → Fin n} {P : HF.Formula 6}

/-- The interleaved pair slot is skipped by both reading templates. -/
def termRead : HF.Formula 6 := DecoderLookup.readF 4 2 3 1 0

def formulaRead : HF.Formula 6 :=
  rename (Source.Forcing.Decoder.four 2 3 1 0) Line.satF

theorem paidTerm : select termRead ∈ DecoderLookup.tests := by
  have h : select termRead = DecoderLookup.termGraph := by
    simp only [select,result,termRead,DecoderLookup.termGraph,DecoderLookup.readF,
      DecoderLookup.histF,DecoderLookup.matchesF,DecoderLookup.iffF,
      Line.rename_ex,Line.rename_and,rename,Order.renameEntry,renameTerm]
    rfl
  rw [h]
  exact List.mem_append_right _ (.tail _ (.tail _ List.mem_cons_self))

theorem paidFormula : select formulaRead ∈ DecoderLookup.tests := by
  have h : select formulaRead = DecoderLookup.formulaGraph := by
    rw [select,result,formulaRead,Line.rename_comp,Source.Forcing.Decoder.four_map]
    rfl
  rw [h]
  exact List.mem_append_right _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem construct (s : Site Γ U) (k : select P ∈ DecoderLookup.tests) (σ : Fin 4 → Fin n) :
    Pf Γ (subset (select P) U σ) 10 := by
  obtain ⟨_,i⟩ := s.testInputs
  exact separate (paid i k) ((DecoderLookup.small k).trans (by decide)) U σ

theorem termAt (σ : Fin 4 → Fin n) (i x : Fin n) :
    result termRead σ i x = DecoderLookup.readF (σ 2) (σ 0) (σ 1) i x := by
  simp only [result,termRead,DecoderLookup.readF,DecoderLookup.histF,DecoderLookup.matchesF,
    DecoderLookup.iffF,Line.rename_ex,Line.rename_and,rename,Order.renameEntry,renameTerm]
  rfl

theorem formulaAt (σ : Fin 4 → Fin n) (i x : Fin n) :
    result formulaRead σ i x = rename (Source.Forcing.Decoder.four (σ 0) (σ 1) i x) Line.satF := by
  rw [result,formulaRead,Line.rename_comp,Source.Forcing.Decoder.four_map]
  rfl

theorem termSize : depth termRead ≤ 500 :=
  (DecoderLookup.readDepth ..).le.trans (by decide)

theorem formulaSize : depth formulaRead ≤ 500 := by
  rw [formulaRead,depth_rename]
  decide +kernel

def Guard (P : HF.Formula 6) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {σ : Fin 4 → Fin n} {i x : Fin n},
    Pf Γ (result P σ i x) 0 → Pf Γ (.mem x (σ 0)) 128

private theorem project {p q : HF.Formula (n+1)}
    (a : Pf Γ (ex (andF p (andF (.mem x.succ U.succ) q))) 0)
    (b : depth (ex (andF p (andF (.mem x.succ U.succ) q))) ≤ 500) :
    Pf Γ (.mem x U) 128 := by
  let A := andF p (andF (.mem x.succ U.succ) q)
  let Θ := A :: Γ.map (rename Fin.succ)
  have h : Pf Θ A 0 := get List.mem_cons_self
  have u := room (p:=ex A) (by unfold A; omega)
  rw [depth_ex] at b
  have v := h.right (fit (by omega))
  rw [depth_and] at b
  have w := v.left (fit (by omega))
  exact pad (a.exE (q:=.mem x U) w u (of_decide_eq_true rfl)) (by decide)

theorem termGuard : Guard termRead := by
  intro n Γ σ i x h
  rw [termAt] at h
  exact project h ((DecoderLookup.readDepth (σ 2) (σ 0) (σ 1) i x).le.trans (by decide))

open private Q5Bounds.Frontend.Source.Forcing.Decoder.test
  from Hub.ClassCost

theorem formulaGuard : Guard formulaRead := by
  intro n Γ σ i x h
  have b : depth (result formulaRead σ i x) ≤ 500 := by
    rw [result,depth_rename]
    exact formulaSize
  rw [formulaAt] at h b
  unfold Line.satF Source.Forcing.SyntaxStep.satF at h b
  rw [Line.rename_ex,Line.rename_and] at h b
  unfold Source.Forcing.Decoder.recursion at h b
  dsimp only at h b
  rw [renameFormula] at h b
  exact project h b

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPaid

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementGround
section


/-! # Instantiating graph formation at the prepared decoder site -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

open private Line.rename_ex from Hub.ClassCost
open DecoderLookup (orderedDepth numberDepth entryDepth)
open GraphKit (depth_ex)
variable {w : Fin n} {σ : Fin 4 → Fin n} {P : HF.Formula 6}

open private Prepared.recordsSize Prepared.tablesSize
  from Q5Bounds.Q5.Lower.Frontend.CodePreparedInside
open private HistoryAgreement.narrow HistoryAgreement.inputsToHistory
  from Hub.CodeRowLogicSpecialDiv

structure Ground (Γ : List (HF.Formula n)) (U : Fin n) : Prop where
  site : Site Γ U
  env : AddSeed.Env Γ
  closed : Pf Γ (rename (fun _ => U) Line.closedF) 96

theorem Ground.map (a : Ground Γ U) (k : Force.extend ρ Γ Δ) : Ground Δ (ρ U) := by
  have h := carry k a.closed
  rw [Line.rename_comp] at h
  have c : ∀ p : HF.Formula 0, Order.closed n p ∈ Γ → Order.closed m p ∈ Δ := by
    intro p hp
    have t := k _ hp
    rw [Order.closed,Line.rename_comp,show ρ ∘ Fin.elim0 = Fin.elim0 from
      funext fun j => j.elim0] at t
    exact t
  exact ⟨a.site.map k,⟨a.site.eq.map k,c _ a.env.ext,c _ a.env.pair⟩,h⟩

private theorem closedAt (Ω : List (HF.Formula 1)) {G : HF.Formula 1}
    (sm : depth G ≤ 2^245) :
    Pf (Prepared.history Ω G) (rename (fun _ => (0 : Fin 7)) Line.closedF) 96 := by
  have h : Pf (Prepared.history Ω G) (Prepared.tables G) 0 := get List.mem_cons_self
  have b : price (Prepared.tables G) ≤ K := by
    have x := Prepared.tablesSize sm
    unfold price K
    omega
  have w : Pf (Prepared.history Ω G) Prepared.records 24 := h.left b
  have k := Prepared.recordsSize
  unfold Prepared.records at w k
  obtain ⟨t,l⟩ := HistoryAgreement.narrow _ w k
  obtain ⟨u,m⟩ := HistoryAgreement.narrow _ t l
  exact (HistoryAgreement.narrow _ u m).1

theorem ground (Ω : List (HF.Formula 1)) {G : HF.Formula 1} (sm : depth G ≤ 2^245) :
    Ground (Prepared.history (background Ω) G) 0 := by
  let Γ := Prepared.history (background Ω) G
  have k : ∀ p ∈ Row.Input.sentences, Order.closed 7 p ∈ Γ := by
    intro p hp
    have l : p ∈ Search.Reflection.Operation.Forward.Joint.Mono.laws :=
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hp)))))))
    have v : closedAtInput p ∈ Search.Reflection.Operation.Forward.Joint.Mono.inputs :=
      List.mem_map_of_mem l
    have t := HistoryAgreement.inputsToHistory (background Ω) G (closedAtInput p)
      (List.mem_append_left _ (List.mem_append_right _ v))
    rw [closedAtInput,Line.rename_comp,show
      (Prepared.shiftSlots 4 3 ∘ Prepared.shiftSlots 1 3) ∘ Fin.elim0 = Fin.elim0 from
      funext fun j => j.elim0] at t
    exact t
  have s := prepared Ω sm
  refine ⟨s,⟨s.eq,?_,?_⟩,closedAt _ sm⟩
  · exact k _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  · exact k _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem Ground.entryIff (a : Ground Γ (σ 0)) (sm : depth P ≤ 500) (guard : Guard P)
    (lawful : Pf Γ (law (select P) (σ 0) g σ) 0) (ni : Pf Γ (number i) 512)
    (x : Fin n) : Pf Γ (DecoderLookup.iffF (entry g i x) (result P σ i x)) 8400 := by
  let t := entry g i x
  let r := result P σ i x
  have left : Pf (t :: Γ) r 8336 :=
    read (a.env.push t) sm (extra t lawful) (get List.mem_cons_self)
  have v : Pf (r :: Γ) r 0 := get List.mem_cons_self
  have u := close (extra r a.closed) (extra r ni) (guard v)
  have right : Pf (r :: Γ) t 848 := write sm (extra r lawful) v (extra r ni) u
  have sr : depth r ≤ 500 := by unfold r; rw [result,depth_rename]; exact sm
  have st : depth t = 24 := entryDepth ..
  have l : Pf Γ (.imp t r) 8338 :=
    left.impI.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  have k : Pf Γ (.imp r t) 850 :=
    right.impI.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  exact pad (l.andI k (fit (by simp only [t,r,depth_and,depth,entryDepth,result,depth_rename]; omega))) (by decide)

theorem Ground.termEntry (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select termRead) (σ 0) g σ) 0) (ni : Pf Γ (number i) 512)
    (x : Fin n) :
    Pf Γ (DecoderLookup.iffF (entry g i x) (DecoderLookup.readF (σ 2) (σ 0) (σ 1) i x)) 8400 := by
  rw [← termAt σ i x]
  exact a.entryIff termSize termGuard lawful ni x

theorem Ground.formulaEntry (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select formulaRead) (σ 0) g σ) 0) (ni : Pf Γ (number i) 512)
    (x : Fin n) :
    Pf Γ (DecoderLookup.iffF (entry g i x)
      (rename (Source.Forcing.Decoder.four (σ 0) (σ 1) i x) Line.satF)) 8400 := by
  rw [← formulaAt σ i x]
  exact a.entryIff formulaSize formulaGuard lawful ni x

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementGround

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementEnd
section


/-! # Obtaining uniform graph equations for the two internal readings -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

open DecoderLookup (numberDepth entryDepth)
open GraphKit (depth_ex)
variable {w : Fin n} {σ : Fin 4 → Fin n} {P : HF.Formula 6}

theorem Ground.withGraph (a : Ground Γ (σ 0)) (pay : select P ∈ DecoderLookup.tests)
    (sq : depth q ≤ 2000)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m},
      Force.extend ρ Γ Δ → Ground Δ (ρ (σ 0)) → ∀ g,
      Pf Δ (law (select P) (ρ (σ 0)) g (ρ ∘ σ)) 0 → Pf Δ (rename ρ q) d) :
    Pf Γ q (max 10 d + 48) := by
  let w := law (select P) (σ 0).succ 0 (Fin.succ ∘ σ)
  have e := Strong.bind Γ w
  have h := construct a.site pay σ
  exact Deriv.exE (p:=w) (q:=q) h (body e (a.map e) 0 (get List.mem_cons_self))
    (room ((subsetSize ((DecoderLookup.small pay).trans (by decide)) (σ 0) σ).trans (by decide)))
    (room (by omega))

/-- The whole law at one graph, for every internal number and arbitrary output. -/
def represents (P : HF.Formula 6) (σ : Fin 4 → Fin n) (g : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (.all (DecoderLookup.iffF (entry g.succ.succ 1 0)
    (result P (Fin.succ ∘ Fin.succ ∘ σ) 1 0))))

theorem eqSmall (sm : depth P ≤ 500) (g : Fin n) (σ : Fin 4 → Fin n) :
    depth (represents P σ g) ≤ 580 := by
  simp only [represents,DecoderLookup.iffF,depth,depth_and,entryDepth,numberDepth,result,
    depth_rename]
  omega

theorem Ground.equation (a : Ground Γ (σ 0)) (sm : depth P ≤ 500) (guard : Guard P)
    (lawful : Pf Γ (law (select P) (σ 0) g σ) 0) :
    Pf Γ (represents P σ g) 8410 := by
  let t := number (0 : Fin (n+1))
  let Θ := t :: Γ.map (rename Fin.succ)
  have k : Force.extend Fin.succ Θ (Θ.map (rename Fin.succ)) :=
    fun _ v => List.mem_map_of_mem v
  have e := Strong.bind Γ t
  have num : Pf Θ t 512 := get List.mem_cons_self
  have ni := carry k num
  unfold t at ni
  rw [Line.rename_number] at ni
  have h := carry k (carry e lawful)
  rw [renameLaw,renameLaw] at h
  have v := ((a.map e).map k).entryIff (σ:=Fin.succ ∘ Fin.succ ∘ σ) sm guard h ni 0
  apply v.allI.impI.allI.enlarge _ le_rfl
  simp only [t,price,depth,DecoderLookup.iffF,depth_and,entryDepth,numberDepth,result,depth_rename,K]
  omega

theorem Ground.existsEquation (a : Ground Γ (σ 0)) (pay : select P ∈ DecoderLookup.tests)
    (sm : depth P ≤ 500) (guard : Guard P) :
    Pf Γ (ex (represents P (Fin.succ ∘ σ) 0)) 8470 := by
  let w := law (select P) (σ 0).succ 0 (Fin.succ ∘ σ)
  have e := Strong.bind Γ w
  have h := construct a.site pay σ
  have v := (a.map e).equation (σ:=Fin.succ ∘ σ) (g:=0) sm guard (get List.mem_cons_self)
  have b : depth (ex (represents P (Fin.succ ∘ σ) 0)) ≤ 650 := by
    rw [depth_ex]
    have t := eqSmall sm 0 (Fin.succ ∘ σ)
    omega
  exact Deriv.exE (p:=w) (q:=ex (represents P (Fin.succ ∘ σ) 0)) h
    (v.exFresh (fit (by omega)))
    (room ((subsetSize (selectSize sm) (σ 0) σ).trans (by decide)))
    (room (by omega))

theorem Ground.termGraph (a : Ground Γ (σ 0)) :
    Pf Γ (ex (represents termRead (Fin.succ ∘ σ) 0)) 8470 :=
  a.existsEquation (σ:=σ) paidTerm termSize termGuard

theorem Ground.formulaGraph (a : Ground Γ (σ 0)) :
    Pf Γ (ex (represents formulaRead (Fin.succ ∘ σ) 0)) 8470 :=
  a.existsEquation (σ:=σ) paidFormula formulaSize formulaGuard

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementEnd

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementTemp
section


/-! # Calculating at a temporary graph by opening the history witness -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_and Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

open DecoderLookup (iffF iffDepth numberDepth entryDepth)
open GraphKit (depth_ex)
variable {w : Fin n} {σ : Fin 4 → Fin n} {P : HF.Formula 6}

variable {A B : HF.Formula (n+1)}

/-- The old graph is the witness for the reverse direction. Only the forward
direction opens the temporary history and compares the two steps. -/
theorem atHistory (g : Fin n) (h : Pf Γ (rename (atSlot g) A) 51)
    (step : rename (atSlot g) B = p)
    (rep : Pf Γ (iffF q (ex (andF A B))) 8400)
    (size : depth (ex (andF A B)) ≤ 500) (sq : depth q ≤ 500)
    (cmp : Pf (andF A B :: Γ.map (rename Fin.succ)) A 51 →
      Pf (andF A B :: Γ.map (rename Fin.succ)) (iffF B (rename Fin.succ p)) 131123) :
    Pf Γ (iffF q p) 132000 := by
  have sp : depth p = depth B := by rw [← step,depth_rename]
  have k : price (iffF q (ex (andF A B))) ≤ K := fit (by rw [iffDepth]; omega)
  have z := room (size.trans (by decide))
  rw [depth_ex,depth_and] at size
  let Δ := andF A B :: Γ.map (rename Fin.succ)
  have ab : Pf Δ (andF A B) 0 := get List.mem_cons_self
  have w := fit (p:=andF A B) (by rw [depth_and]; omega)
  have e := (cmp (pad (ab.left w) (by decide))).left
    (fit (p:=iffF B (rename Fin.succ p)) (by rw [iffDepth,depth_rename]; omega))
  have r := ap e (ab.right w)
  have l : Pf Γ (.imp q p) 131198 := by
    have read := ap (extra q (rep.left k)) (get (d:=0) List.mem_cons_self)
    have v : Pf (andF A B :: (q :: Γ).map (rename Fin.succ)) (rename Fin.succ p) 131148 := by
      apply r.weaken
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact List.mem_cons_self
      · exact .tail _ (.tail _ ha)
    exact (read.exE (q:=p) v z (room (by omega))).impI.enlarge
      (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  have b : Pf (p :: Γ) (ex (andF A B)) 87 := by
    apply Deriv.exI (p:=andF A B) g _ (fit (by rw [depth_ex,depth_and]; omega))
    rw [Line.rename_and,step]
    exact (extra p h).andI (get (d:=0) List.mem_cons_self)
      (fit (by rw [depth_and,depth_rename]; omega))
  have u : Pf Γ (.imp p q) 8427 :=
    (ap (extra p (rep.right k)) b).impI.enlarge
      (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  exact pad (l.andI u (fit (by simp only [depth_and,depth]; omega))) (by decide)

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementTemp

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPoint
section




/-! # Two concrete step equations in the temporary graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_and Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

open DecoderLookup (iffF iffDepth numberDepth entryDepth)
open GraphKit (depth_ex)
variable {w : Fin n} {σ : Fin 4 → Fin n} {P : HF.Formula 6}

open DecoderLookup (histF stepF matchesF)
variable {L s D : Fin n}

theorem termMatchesMap (ρ : Fin n → Fin m) (L U s g i : Fin n) :
    rename ρ (matchesF L U s g i) = matchesF (ρ L) (ρ U) (ρ s) (ρ g) (ρ i) := by
  simp only [matchesF,iffF,Line.rename_and,rename,Order.renameEntry,renameTerm]
  rfl

theorem termHistoryMap (ρ : Fin n → Fin m) (L U s g i : Fin n) :
    rename ρ (histF L U s g i) = histF (ρ L) (ρ U) (ρ s) (ρ g) (ρ i) := by
  rw [histF,rename,rename,rename,termMatchesMap]
  rfl

theorem termAtHistory (s0 : Site Γ U) (ni : Pf Γ (number i) 512)
    (h : Pf Γ (histF L U s g i) 51)
    (rep : Pf Γ (iffF (entry g i x) (DecoderLookup.readF L U s i x)) 8400) :
    Pf Γ (iffF (entry g i x) (stepF L U s g i x)) 132000 := by
  let A := histF L.succ U.succ s.succ 0 i.succ
  let B := stepF L.succ U.succ s.succ 0 i.succ x.succ
  refine atHistory (A:=A) (B:=B) g ?_ ?_ rep
    ((DecoderLookup.readDepth ..).le.trans (by decide)) (of_decide_eq_true rfl) ?_
  · unfold A
    rw [termHistoryMap]
    exact h
  · unfold B
    rw [renameTerm]
    rfl
  · intro h0
    let e := Strong.bind Γ (andF A B)
    have v := carry e h
    have k := carry e ni
    rw [termHistoryMap] at v
    rw [Line.rename_number] at k
    rw [renameTerm]
    exact (s0.map e).termCut (g:=0) (f:=g.succ) x.succ k h0 v

open Row.MP (hist sat stepEq)

theorem syntaxStep (U D g i x : Fin n) :
    Row.MP.step U D g i x = syntaxRec.formula U D g i x :=
  stepEq U D g i x

theorem syntaxHist (U D g i : Fin n) :
    hist U D g i = syntaxRec.historyF U D g i := by
  rw [hist,Row.MP.point,stepEq]
  rfl

theorem formulaAtHistory (s0 : Site Γ U) (ni : Pf Γ (number i) 512)
    (h : Pf Γ (hist U D g i) 51)
    (rep : Pf Γ (iffF (entry g i x) (sat U D i x)) 8400) :
    Pf Γ (iffF (entry g i x) (Row.MP.step U D g i x)) 132000 := by
  let A := hist U.succ D.succ 0 i.succ
  let B := Row.MP.step U.succ D.succ 0 i.succ x.succ
  refine atHistory (A:=A) (B:=B) g ?_ ?_ rep
    ((Row.MP.satDepth ..).le.trans (by decide)) (of_decide_eq_true rfl) ?_
  · unfold A
    rw [Row.MP.histMap]
    exact h
  · unfold B
    rw [Row.MP.stepMap]
    rfl
  · intro h0
    let e := Strong.bind Γ (andF A B)
    have v := carry e h
    have k := carry e ni
    rw [Row.MP.histMap] at v
    rw [Line.rename_number] at k
    have r : Pf (andF A B :: Γ.map (rename Fin.succ)) (syntaxRec.historyF U.succ D.succ 0 i.succ) 51 := by
      rw [← syntaxHist]
      exact h0
    rw [syntaxHist] at v
    have y := (s0.map e).formulaCut (D:=D.succ) (g:=0) (f:=g.succ) x.succ k r v
    rw [← syntaxStep,← syntaxStep] at y
    rw [Row.MP.stepMap]
    exact y

theorem Ground.termPoint (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select termRead) (σ 0) g σ) 0) (ni : Pf Γ (number i) 512)
    (h : Pf Γ (histF (σ 2) (σ 0) (σ 1) g i) 51) :
    Pf Γ (matchesF (σ 2) (σ 0) (σ 1) g i) 132004 := by
  have e : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
    fun _ v => List.mem_map_of_mem v
  have v := carry e h
  have k := carry e ni
  have z := carry e lawful
  rw [termHistoryMap] at v
  rw [Line.rename_number] at k
  rw [renameLaw] at z
  have w := termAtHistory (a.site.map e) k v ((a.map e).termEntry (σ:=Fin.succ ∘ σ) (g:=g.succ) z k 0)
  exact w.allI.enlarge (max_le le_rfl
    (fit (p:=matchesF (σ 2) (σ 0) (σ 1) g i)
      (by rw [DecoderLookup.matchesDepth]; decide))) le_rfl

theorem Ground.formulaPoint (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select formulaRead) (σ 0) g σ) 0) (ni : Pf Γ (number i) 512)
    (h : Pf Γ (hist (σ 0) (σ 1) g i) 51) :
    Pf Γ (Row.MP.point (σ 0) (σ 1) g i) 132004 := by
  have e : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
    fun _ v => List.mem_map_of_mem v
  have v := carry e h
  have k := carry e ni
  have z := carry e lawful
  rw [Row.MP.histMap] at v
  rw [Line.rename_number] at k
  rw [renameLaw] at z
  have rep := (a.map e).formulaEntry (σ:=Fin.succ ∘ σ) (g:=g.succ) z k 0
  rw [Row.MP.satAt] at rep
  have w := formulaAtHistory (a.site.map e) k v rep
  exact w.allI.enlarge (max_le le_rfl
    (fit (p:=Row.MP.point (σ 0) (σ 1) g i)
      (by rw [Row.MP.pointDepth]; decide))) le_rfl

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPoint

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementFixed
section


/-! # Strong induction gives the point equations at every internal number -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_and Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

open DecoderLookup (iffF iffDepth numberDepth entryDepth)
open GraphKit (depth_ex)
variable {w : Fin n} {σ : Fin 4 → Fin n} {P : HF.Formula 6}

open DecoderLookup (histF stepF matchesF)
variable {L s D : Fin n}

open Source.Forcing (Decoder)
open Row.MP (hist)

def termTest : HF.Formula 5 := matchesF 3 1 2 4 0
def formulaTest : HF.Formula 5 := Row.MP.point 1 2 3 0

theorem termTestPaid : before termTest ∈ DecoderLookup.tests := by
  have h : before termTest = DecoderLookup.termEq := by
    rw [before,termTest,termMatchesMap]
    rfl
  rw [h]
  exact List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem formulaTestPaid : before formulaTest ∈ DecoderLookup.tests := by
  have h : before formulaTest = DecoderLookup.formulaEq := by
    rw [before,formulaTest,Row.MP.pointMap,Row.MP.point,Row.MP.stepEq]
    rfl
  rw [h]
  exact List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem termTestAt (σ : Fin 4 → Fin n) (i : Fin n) :
    test termTest σ i = matchesF (σ 2) (σ 0) (σ 1) (σ 3) i := by
  rw [test,termTest,termMatchesMap]
  rfl

theorem formulaTestAt (σ : Fin 4 → Fin n) (i : Fin n) :
    test formulaTest σ i = Row.MP.point (σ 0) (σ 1) (σ 2) i := by
  rw [test,formulaTest,Row.MP.pointMap]
  rfl

def termSlots (σ : Fin 4 → Fin n) (g : Fin n) :=
  Decoder.four (σ 0) (σ 1) (σ 2) g

def formulaSlots (σ : Fin 4 → Fin n) (g : Fin n) :=
  Decoder.four (σ 0) (σ 1) g g

theorem Ground.termProgress (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select termRead) (σ 0) g σ) 0) :
    Progressive Γ termTest (termSlots σ g) 132004 := by
  intro m Δ f e i ni old
  rw [beforeAt,termTestAt] at old
  rw [termTestAt]
  have z := carry e lawful
  rw [renameLaw] at z
  exact (a.map e).termPoint (σ:=f ∘ σ) (g:=f g) z ni old

theorem Ground.formulaProgress (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select formulaRead) (σ 0) g σ) 0) :
    Progressive Γ formulaTest (formulaSlots σ g) 132004 := by
  intro m Δ f e i ni old
  rw [beforeAt,formulaTestAt] at old
  rw [formulaTestAt]
  have z := carry e lawful
  rw [renameLaw] at z
  exact (a.map e).formulaPoint (σ:=f ∘ σ) (g:=f g) z ni old

theorem Ground.termFixed (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select termRead) (σ 0) g σ) 0) (ni : Pf Γ (number i) 512) :
    Pf Γ (matchesF (σ 2) (σ 0) (σ 1) g i) 148588 := by
  obtain ⟨_,h⟩ := a.site.testInputs
  have p : Progressive Γ termTest (termSlots σ g) 132004 := a.termProgress (σ:=σ) (g:=g) lawful
  have v := p.fromRegion a.site.eq a.site.region h termTestPaid ni
  rw [termTestAt] at v
  exact v

theorem Ground.formulaFixed (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select formulaRead) (σ 0) g σ) 0) (ni : Pf Γ (number i) 512) :
    Pf Γ (Row.MP.point (σ 0) (σ 1) g i) 148588 := by
  obtain ⟨_,h⟩ := a.site.testInputs
  have p : Progressive Γ formulaTest (formulaSlots σ g) 132004 := a.formulaProgress (σ:=σ) (g:=g) lawful
  have v := p.fromRegion a.site.eq a.site.region h formulaTestPaid ni
  rw [formulaTestAt] at v
  exact v

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementFixed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementCompute
section


/-! # Passing directly between readings and steps on the fixed graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_and Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

open DecoderLookup (iffF iffDepth numberDepth entryDepth)
open GraphKit (depth_ex)
variable {w : Fin n} {σ : Fin 4 → Fin n} {P : HF.Formula 6}

open DecoderLookup (histF stepF matchesF)
variable {L s D : Fin n}

open Source.Forcing (Decoder)
open Row.MP (hist)

theorem commonEntry (l : Pf Γ (iffF t p) 8400) (r : Pf Γ (iffF t q) 148590)
    (st : depth t ≤ 500) (sp : depth p ≤ 500) (sq : depth q ≤ 500) :
    Pf Γ (iffF p q) 149000 := by
  have h : price (iffF t p) ≤ K := fit (by rw [iffDepth]; omega)
  have k : price (iffF t q) ≤ K := fit (by rw [iffDepth]; omega)
  have x := ap (extra p (l.right h)) (get (d:=0) List.mem_cons_self)
  have y := ap (extra q (r.right k)) (get (d:=0) List.mem_cons_self)
  have a : Pf Γ (.imp p q) 148617 :=
    (ap (extra p (r.left k)) x).impI.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  have b : Pf Γ (.imp q p) 148618 :=
    (ap (extra q (l.left h)) y).impI.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  exact pad (a.andI b (fit (by simp only [depth_and,depth]; omega))) (by decide)

theorem Ground.termCompute (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select termRead) (σ 0) g σ) 0) (ni : Pf Γ (number i) 512)
    (x : Fin n) :
    Pf Γ (iffF (DecoderLookup.readF (σ 2) (σ 0) (σ 1) i x)
      (stepF (σ 2) (σ 0) (σ 1) g i x)) 149000 := by
  have v := a.termFixed (σ:=σ) (g:=g) lawful ni
  have r := (v.allE x).enlarge (max_le le_rfl
    (fit (p:=matchesF (σ 2) (σ 0) (σ 1) g i) (by rw [DecoderLookup.matchesDepth]; decide))) le_rfl
  simp only [iffF,Line.rename_and,rename,Order.renameEntry,renameTerm] at r
  exact commonEntry (a.termEntry (σ:=σ) (g:=g) lawful ni x) r (of_decide_eq_true rfl)
    ((DecoderLookup.readDepth ..).le.trans (by decide))
    ((DecoderLookup.stepDepth ..).le.trans (by decide))

theorem Ground.formulaCompute (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select formulaRead) (σ 0) g σ) 0) (ni : Pf Γ (number i) 512)
    (x : Fin n) :
    Pf Γ (iffF (Row.MP.sat (σ 0) (σ 1) i x) (Row.MP.step (σ 0) (σ 1) g i x)) 149000 := by
  have v := a.formulaFixed (σ:=σ) (g:=g) lawful ni
  have r := Row.MP.atEntry v x
  have l := a.formulaEntry (σ:=σ) (g:=g) lawful ni x
  rw [Row.MP.satAt] at l
  exact commonEntry l r (of_decide_eq_true rfl)
    ((Row.MP.satDepth ..).le.trans (by decide))
    ((Row.MP.stepDepth ..).le.trans (by decide))

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementCompute

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementAccess
section


/-! # Using the actual separated graph at a guarded child -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong
open GuardRewrite (Bi lift)
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex Line.rename_or
  from Hub.ClassCost
open DecoderLookup (iffF iffDepth numberDepth entryDepth histF stepF matchesF child onlyF readF)
open Source.Forcing (Decoder)
open Source.Forcing.Arithmetic.Test (decoder)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {σ : Fin 4 → Fin n} {P : HF.Formula 6}
    {g f a b c x y i j U L s D : Fin n}

/-- Both readings retain the number guard and the graph law under every binder. -/
structure Access (Γ : List (HF.Formula n)) (P : HF.Formula 6) (σ : Fin 4 → Fin n)
    (g i : Fin n) : Prop where
  base : Ground Γ (σ 0)
  lawAt : Pf Γ (law (select P) (σ 0) g σ) 0
  num : Pf Γ (number i) 512

theorem Access.map (a : Access Γ P σ g i) (e : Force.extend ρ Γ Δ) :
    Access Δ P (ρ ∘ σ) (ρ g) (ρ i) := by
  have t := carry e a.lawAt
  have j := carry e a.num
  rw [renameLaw] at t
  rw [Line.rename_number] at j
  exact ⟨a.base.map e,t,j⟩

theorem Access.fresh (a : Access Γ P σ g i) :
    Access (lift Γ) P (Fin.succ ∘ σ) g.succ i.succ :=
  a.map (ρ:=Fin.succ) fun _ h => List.mem_map_of_mem h

theorem Access.next (a : Access Γ P σ g i) (p : HF.Formula (n+1)) :
    Access (p :: lift Γ) P (Fin.succ ∘ σ) g.succ i.succ :=
  a.map (Strong.bind Γ p)

theorem Access.push (a : Access Γ P σ g i) (p : HF.Formula n) :
    Access (p :: Γ) P σ g i := a.map (Force.addContext Γ p)

theorem Ground.childNumber (a : Ground Γ U) (ni : Pf Γ (number i) 512)
    (k : Pf Γ (.mem b i) 512) :
    Pf Γ (number b) 9120 := by
  obtain ⟨_,h⟩ := a.site.testInputs
  exact lower (goodCut a.site.eq a.site.region h ni) k

theorem Access.child (a : Access Γ P σ g i) (sm : depth P ≤ 500) (guard : Guard P)
    (k : Pf Γ (.mem b i) 512) (y : Fin n) :
    Bi Γ (entry g b y) (result P σ b y) K 12288 := by
  have nb := a.base.childNumber a.num k
  have u := a.push (number b)
  have t := u.base.entryIff (σ:=σ) (g:=g) sm guard u.lawAt (i:=b) (get List.mem_cons_self) y
  have c : depth (result P σ b y) ≤ 500 := by rw [result,depth_rename]; exact sm
  have j : Pf Γ (iffF (entry g b y) (result P σ b y)) 9121 := by
    apply (nb.cut t).enlarge _ le_rfl
    simp only [price,depth,iffDepth,entryDepth,numberDepth,K]
    omega
  have w : price (iffF (entry g b y) (result P σ b y)) ≤ K :=
    fit (by rw [iffDepth,entryDepth]; omega)
  exact Bi.ofProofs (pad (j.left w) (by decide)) (pad (j.right w) (by decide))

theorem Access.term (a : Access Γ termRead σ g i)
    (k : Pf Γ (.mem b i) 512) (y : Fin n) :
    Bi Γ (entry g b y) (readF (σ 2) (σ 0) (σ 1) b y) K 12288 := by
  have t := a.child termSize termGuard k y
  rw [termAt] at t
  exact t

theorem Access.formula (a : Access Γ formulaRead σ g i)
    (k : Pf Γ (.mem b i) 512) (y : Fin n) :
    Bi Γ (entry g b y) (Row.MP.sat (σ 0) (σ 1) b y) K 12288 := by
  have t := a.child formulaSize formulaGuard k y
  rw [formulaAt,Row.MP.satAt] at t
  exact t

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementAccess

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementView
section


/-! # Guarded substitution of the readings for all recursive children -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong
open GuardRewrite (Bi lift)
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex Line.rename_or
  from Hub.ClassCost
open DecoderLookup (iffF iffDepth numberDepth entryDepth histF stepF matchesF child onlyF readF)
open Source.Forcing (Decoder)
open Source.Forcing.Arithmetic.Test (decoder)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {σ : Fin 4 → Fin n} {P : HF.Formula 6}
    {g f a b c x y i j U L s D : Fin n}

def termView (L U s i x : Fin n) :=
  andF (.mem x U) (orF (ex (andF (rename (two i.succ 0) child) (readF L.succ U.succ s.succ 0 x.succ)))
    (andF (.imp (ex (rename (two i.succ 0) child)) .bot) (orF (onlyF L U s i x)
      (andF (empty x) (.imp (ex (onlyF L.succ U.succ s.succ i.succ 0)) .bot)))))

/-- The internal decoder uses recursive readings, including under both stack binders. -/
def formulaView (u d a x : Fin n) : HF.Formula n :=
  andF (.mem x u)
      (orF (andF (rename (two d a) decoder.atomic) (rename (Decoder.four u d a x) decoder.value))
      (orF (ex (andF (andF (.mem 0 a.succ) (rename (three d.succ a.succ 0) decoder.neg))
        (.imp (Row.MP.sat u.succ d.succ 0 x.succ) .bot)))
      (orF (ex (ex (andF (andF (.mem 1 a.succ.succ) (andF (.mem 0 a.succ.succ)
        (rename (Decoder.four d.succ.succ a.succ.succ 1 0) decoder.and)))
        (andF (Row.MP.sat u.succ.succ d.succ.succ 1 x.succ.succ) (Row.MP.sat u.succ.succ d.succ.succ 0 x.succ.succ)))))
      (orF (ex (ex (andF (andF (.mem 1 a.succ.succ) (andF (.mem 0 a.succ.succ)
        (rename (Decoder.four d.succ.succ a.succ.succ 1 0) decoder.or)))
        (orF (Row.MP.sat u.succ.succ d.succ.succ 1 x.succ.succ) (Row.MP.sat u.succ.succ d.succ.succ 0 x.succ.succ)))))
      (orF (ex (ex (andF (andF (.mem 1 a.succ.succ) (andF (.mem 0 a.succ.succ)
        (rename (Decoder.four d.succ.succ a.succ.succ 1 0) decoder.imp)))
        (.imp (Row.MP.sat u.succ.succ d.succ.succ 1 x.succ.succ) (Row.MP.sat u.succ.succ d.succ.succ 0 x.succ.succ)))))
      (orF (ex (ex (andF (andF (.mem 1 a.succ.succ) (andF (.mem 0 a.succ.succ)
        (rename (Decoder.four d.succ.succ a.succ.succ 1 0) decoder.iff)))
        (andF (.imp (Row.MP.sat u.succ.succ d.succ.succ 1 x.succ.succ) (Row.MP.sat u.succ.succ d.succ.succ 0 x.succ.succ)) (.imp (Row.MP.sat u.succ.succ d.succ.succ 0 x.succ.succ) (Row.MP.sat u.succ.succ d.succ.succ 1 x.succ.succ))))))
      (orF (ex (andF (andF (.mem 0 a.succ) (rename (three d.succ a.succ 0) decoder.all))
        (.all (.imp (.mem 0 u.succ.succ) (.all (.imp (VonNeumannArithmetic.ordered 1 x.succ.succ.succ 0) (Row.MP.sat u.succ.succ.succ d.succ.succ.succ 2 0)))))))
      (ex (andF (andF (.mem 0 a.succ) (rename (three d.succ a.succ 0) decoder.some))
        (ex (andF (.mem 0 u.succ.succ) (ex (andF (VonNeumannArithmetic.ordered 1 x.succ.succ.succ 0) (Row.MP.sat u.succ.succ.succ d.succ.succ.succ 2 0))))))))))))))

theorem renameRead (ρ : Fin n → Fin m) (L U s i x : Fin n) :
    rename ρ (readF L U s i x) = readF (ρ L) (ρ U) (ρ s) (ρ i) (ρ x) := by
  rw [readF,Line.rename_ex,Line.rename_and,termHistoryMap,renameTerm]
  rfl

theorem termViewMap (ρ : Fin n → Fin m) (L U s i x : Fin n) :
    rename ρ (termView L U s i x) = termView (ρ L) (ρ U) (ρ s) (ρ i) (ρ x) := by
  simp only [termView,Line.rename_and,Line.rename_ex,Line.rename_or,rename,Line.rename_comp,
    SetArithmetic.two_map,renameRead]
  rfl

theorem formulaViewMap (ρ : Fin n → Fin m) (U D i x : Fin n) :
    rename ρ (formulaView U D i x) = formulaView (ρ U) (ρ D) (ρ i) (ρ x) := by
  simp only [formulaView,Line.rename_and,Line.rename_ex,Line.rename_or,rename,Line.rename_comp,
    SetArithmetic.two_map,SetArithmetic.three_map,Decoder.four_map,Row.MP.satMap,
    Order.renameOrdered]
  rfl

theorem termViewDepth (L U s i x : Fin n) : depth (termView L U s i x) ≤ 500 := by
  have e : depth (empty x) = 2 := rfl
  simp only [termView,depth_and,DecoderLookup.orDepth,depth_ex,depth_rename,
    DecoderLookup.childDepth,DecoderLookup.onlyDepth,DecoderLookup.readDepth,e,depth]
  decide

theorem formulaViewDepth (U D i x : Fin n) : depth (formulaView U D i x) ≤ 500 := by
  simp only [formulaView,depth_and,DecoderLookup.orDepth,depth_ex,Row.MP.satDepth,depth_rename,
    DecoderLookup.orderedDepth,depth]
  decide +kernel

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementView

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementRewrite
section


/-! # Reading all children of a step, including both quantifier clauses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong
open GuardRewrite (Bi lift)
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex Line.rename_or
  from Hub.ClassCost
open DecoderLookup (iffF iffDepth numberDepth entryDepth histF stepF matchesF child onlyF readF)
open Source.Forcing (Decoder)
open Source.Forcing.Arithmetic.Test (decoder)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {σ : Fin 4 → Fin n} {P : HF.Formula 6}
    {g f a b c x y i j U L s D : Fin n}

open private HistoryAgreement.memChild HistoryAgreement.unary HistoryAgreement.binary
  from Hub.CodeRowLogicSpecialDiv

theorem Access.termRewrite (a : Access Γ termRead σ g i) (x : Fin n) :
    Bi Γ (stepF (σ 2) (σ 0) (σ 1) g i x) (termView (σ 2) (σ 0) (σ 1) i x) K 16384 := by
  let C := rename (two i.succ 0) DecoderLookup.child
  let Θ := C :: lift Γ
  have u : Pf Θ C 0 := get List.mem_cons_self
  have t := (a.next C).term (b:=0) (HistoryAgreement.memChild u) x.succ
  let fallback := andF (.imp (ex C) .bot) (orF (onlyF (σ 2) (σ 0) (σ 1) i x)
    (andF (empty x) (.imp (ex (onlyF (σ 2).succ (σ 0).succ (σ 1).succ i.succ 0)) .bot)))
  exact ((Bi.refl (.mem x (σ 0))).and
    (t.guardAnd.ex.or (Bi.refl fallback))).pad (by decide)

private theorem negative (a : Access Γ formulaRead σ g i)
    (p : HF.Formula (n+1)) (sm : depth p ≤ 500) (x : Fin n) :
    Bi (HistoryAgreement.unary i p :: lift Γ) (entry g.succ 0 x.succ)
      (Row.MP.sat (σ 0).succ (σ 1).succ 0 x.succ) K 12288 := by
  let C := HistoryAgreement.unary i p
  have u : Pf (C :: lift Γ) C 0 := get List.mem_cons_self
  have h := u.left (fit (by simp only [depth_and,depth]; omega))
  exact (a.next C).formula (b:=0) (pad h (by decide)) x.succ

private theorem twoSides (a : Access Γ formulaRead σ g i)
    (p : HF.Formula (n+2)) (sm : depth p ≤ 500) (x : Fin n) :
    let Δ := HistoryAgreement.binary i p :: lift (lift Γ)
    Bi Δ (entry g.succ.succ 1 x.succ.succ)
        (Row.MP.sat (σ 0).succ.succ (σ 1).succ.succ 1 x.succ.succ) K 12288 ∧
      Bi Δ (entry g.succ.succ 0 x.succ.succ)
        (Row.MP.sat (σ 0).succ.succ (σ 1).succ.succ 0 x.succ.succ) K 12288 := by
  let C := HistoryAgreement.binary i p
  have u : Pf (C :: lift (lift Γ)) C 0 := get List.mem_cons_self
  have h : price C ≤ K := fit (by simp only [C,HistoryAgreement.binary,depth_and,depth]; omega)
  have l := u.left h
  have r := (u.right h).left (fit (by simp only [depth_and,depth]; omega))
  have e := a.fresh.next C
  exact ⟨e.formula (b:=1) (pad l (by decide)) x.succ.succ,
    e.formula (b:=0) (pad r (by decide)) x.succ.succ⟩

private theorem atStack (a : Access Γ formulaRead σ g i)
    (p : HF.Formula (n+1)) (sm : depth p ≤ 500) :
    Bi (lift (lift (HistoryAgreement.unary i p :: lift Γ))) (entry g.succ.succ.succ 2 0)
      (Row.MP.sat (σ 0).succ.succ.succ (σ 1).succ.succ.succ 2 0) K 12288 := by
  let C := HistoryAgreement.unary i p
  let Δ := C :: lift Γ
  have u : Pf Δ C 0 := get List.mem_cons_self
  have h := u.left (fit (by simp only [depth_and,depth]; omega))
  have k : Pf (lift (lift Δ)) (.mem 2 i.succ.succ.succ) 512 :=
    pad ((h.subst Fin.succ).subst Fin.succ) (by decide)
  exact (a.next C).fresh.fresh.formula (b:=2) k 0

theorem Access.formulaRewrite (a : Access Γ formulaRead σ g i) (x : Fin n) :
    Bi Γ (Row.MP.step (σ 0) (σ 1) g i x) (formulaView (σ 0) (σ 1) i x) K 16384 := by
  rw [Row.MP.stepEq]
  let U := σ 0
  let D := σ 1
  let b := i
  let p := three D.succ b.succ 0
  let q := Decoder.four D.succ.succ b.succ.succ 1 0
  have neg := negative a (rename p decoder.neg) (by rw [depth_rename]; decide +kernel) x
  have h := twoSides a (rename q decoder.and) (by rw [depth_rename]; decide +kernel) x
  have o := twoSides a (rename q decoder.or) (by rw [depth_rename]; decide +kernel) x
  have i := twoSides a (rename q decoder.imp) (by rw [depth_rename]; decide +kernel) x
  have e := twoSides a (rename q decoder.iff) (by rw [depth_rename]; decide +kernel) x
  have u := atStack a (rename p decoder.all) (by rw [depth_rename]; decide +kernel)
  have v := atStack a (rename p decoder.some) (by rw [depth_rename]; decide +kernel)
  let ord := VonNeumannArithmetic.ordered (1 : Fin (n+3)) x.succ.succ.succ 0
  let mem := HF.Formula.mem 0 U.succ.succ
  have allR := ((Bi.refl mem).imp ((Bi.refl ord).imp u).all).all.guardAnd.ex
  have someR := ((Bi.refl mem).and ((Bi.refl ord).and v).ex).ex.guardAnd.ex
  have quants := allR.or someR
  have iffR := ((e.1.iff e.2).guardAnd.ex.ex).or quants
  have impR := ((i.1.imp i.2).guardAnd.ex.ex).or iffR
  have orR := ((o.1.or o.2).guardAnd.ex.ex).or impR
  have andR := ((h.1.and h.2).guardAnd.ex.ex).or orR
  have rest := neg.not.guardAnd.ex.or andR
  let atom := andF (rename (two D b) decoder.atomic) (rename (Decoder.four U D b x) decoder.value)
  exact ((Bi.refl (.mem x U)).and ((Bi.refl atom).or rest)).pad (by decide)

theorem follow (a : Pf Γ (iffF p q) 149000) (b : Bi Γ q t K 16384)
    (sp : depth p ≤ 500) (sq : depth q ≤ 500) (st : depth t ≤ 500) :
    Pf Γ (iffF p t) 150000 := by
  have k : price (iffF p q) ≤ K := fit (by rw [iffDepth]; omega)
  have first := ap (extra p (a.left k)) (get (d:=0) List.mem_cons_self)
  have x := (b.push p).use first (fit (by rw [depth]; omega))
  have y := (b.symm.push t).use (get (d:=0) List.mem_cons_self)
    (fit (by rw [depth]; omega))
  have l : Pf Γ (.imp p t) 149028 :=
    x.impI.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  have r : Pf Γ (.imp t p) 149027 :=
    (ap (extra t (a.right k)) y).impI.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  exact pad (l.andI r (fit (by simp only [depth_and,depth]; omega))) (by decide)

theorem mapIff (ρ : Fin n → Fin m) (p q : HF.Formula n) :
    rename ρ (iffF p q) = iffF (rename ρ p) (rename ρ q) := by
  simp only [iffF,Line.rename_and,rename]

theorem Access.termCompute (a : Access Γ termRead σ g i) (x : Fin n) :
    Pf Γ (iffF (readF (σ 2) (σ 0) (σ 1) i x) (termView (σ 2) (σ 0) (σ 1) i x)) 150000 :=
  follow (a.base.termCompute (σ:=σ) (g:=g) a.lawAt a.num x) (a.termRewrite x)
    ((DecoderLookup.readDepth ..).le.trans (by decide))
    ((DecoderLookup.stepDepth ..).le.trans (by decide)) (termViewDepth ..)

theorem Access.formulaCompute (a : Access Γ formulaRead σ g i) (x : Fin n) :
    Pf Γ (iffF (Row.MP.sat (σ 0) (σ 1) i x) (formulaView (σ 0) (σ 1) i x)) 150000 :=
  follow (a.base.formulaCompute (σ:=σ) (g:=g) a.lawAt a.num x) (a.formulaRewrite x)
    ((Row.MP.satDepth ..).le.trans (by decide))
    ((Row.MP.stepDepth ..).le.trans (by decide)) (formulaViewDepth ..)

/-- No separation witness or external graph is needed at the call site. -/
theorem Ground.termEquation (a : Ground Γ U) (ni : Pf Γ (number i) 512) (L s x : Fin n) :
    Pf Γ (iffF (readF L U s i x) (termView L U s i x)) 150048 := by
  let σ := Decoder.four U s L L
  apply Ground.withGraph (σ:=σ) (d:=150000) a paidTerm
  · rw [iffDepth,DecoderLookup.readDepth]
    have z := termViewDepth L U s i x
    omega
  intro m Δ ρ e b g h
  have v := carry e ni
  rw [Line.rename_number] at v
  rw [mapIff,renameRead,termViewMap]
  have r : Access Δ termRead (ρ ∘ σ) g (ρ i) := ⟨b,h,v⟩
  exact r.termCompute (ρ x)

/-- Every recursive formula occurrence now uses the original satisfaction relation.
The two quantifier clauses retain the actual stack extension. -/
theorem Ground.formulaEquation (a : Ground Γ U) (ni : Pf Γ (number i) 512) (D x : Fin n) :
    Pf Γ (iffF (Row.MP.sat U D i x) (formulaView U D i x)) 150048 := by
  let σ := Decoder.four U D D D
  apply Ground.withGraph (σ:=σ) (d:=150000) a paidFormula
  · rw [iffDepth,Row.MP.satDepth]
    have z := formulaViewDepth U D i x
    omega
  intro m Δ ρ e b g h
  have v := carry e ni
  rw [Line.rename_number] at v
  rw [mapIff,Row.MP.satMap,formulaViewMap]
  have r : Access Δ formulaRead (ρ ∘ σ) g (ρ i) := ⟨b,h,v⟩
  exact r.formulaCompute (ρ x)

theorem Ground.lineEquation (a : Ground Γ U) (ni : Pf Γ (number i) 512) (D x : Fin n) :
    Pf Γ (iffF (rename (Decoder.four U D i x) Line.satF) (formulaView U D i x)) 150048 := by
  rw [Row.MP.satAt]
  exact a.formulaEquation ni D x

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementRewrite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementStage
section


/-! # Using the decoder equations in both prepared response scopes -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong
open GuardRewrite (Bi lift)
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex Line.rename_or
  from Hub.ClassCost
open DecoderLookup (iffF iffDepth numberDepth entryDepth histF stepF matchesF child onlyF readF)
open Source.Forcing (Decoder)
open Source.Forcing.Arithmetic.Test (decoder)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {σ : Fin 4 → Fin n} {P : HF.Formula 6}
    {g f a b c x y i j U L s D : Fin n}

open private Prepared.parsedSize from Q5Bounds.Q5.Lower.Frontend.CodePreparedInside

/-- Slot 4 is the actual parsed output code in a prepared history. -/
theorem parsedNumber (Ω : List (HF.Formula 1)) (G : HF.Formula 1) :
    Pf (Prepared.history Ω G) (number 4) 512 := by
  have v : Pf (Prepared.history Ω G)
      (rename (Prepared.shiftSlots 4 3) Prepared.parsed) 0 :=
    get (.tail _ List.mem_cons_self)
  have z : depth (rename (Prepared.shiftSlots 4 3) Prepared.parsed) ≤ 2000 :=
    (depth_rename ..).le.trans Prepared.parsedSize
  rw [Prepared.parsed,Line.rename_and] at v z
  have r := v.right (fit (by omega))
  rw [depth_and,Line.rename_and] at z
  rw [Line.rename_and] at r
  have t := r.left (fit (by omega))
  rw [Line.rename_number] at t
  exact pad t (by decide)

/-- The actual response in Prepared.Stages.comparison supports one full
calculation without any externally supplied numerical guard. -/
theorem responseView (Ω : List (HF.Formula 1)) {G : HF.Formula 1}
    (sm : depth G ≤ 2^245) :
    Pf (Prepared.response :: Prepared.history (background Ω) G)
      (formulaView 0 1 4 5) 150073 := by
  let Γ := Prepared.history (background Ω) G
  have h := (ground Ω sm).formulaEquation (parsedNumber (background Ω) G) 1 5
  have b : Pf (Prepared.response :: Γ) Prepared.response 0 := get List.mem_cons_self
  have e : Prepared.response = Row.MP.sat 0 1 4 5 := by
    rw [Prepared.response,Line.Ground.response,Line.rename_comp,Decoder.four_map,
      Row.MP.satAt]
    rfl
  have y := (congrArg (fun p => Pf (Prepared.response :: Γ) p 0) e).mp b
  have d := formulaViewDepth (0 : Fin 7) 1 4 5
  have k : price (iffF (Row.MP.sat (0 : Fin 7) 1 4 5) (formulaView 0 1 4 5)) ≤ K :=
    fit (by rw [iffDepth,Row.MP.satDepth]; omega)
  exact ap (extra Prepared.response (h.left k)) y

open Source.Forcing.Arithmetic.Test (replay)
open private Line.encoded from Hub.ClassCost
open private Line.theory_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth

/-- The exact three-binder scope of Line.theoryF, with tag hypothesis
followed by the active row. -/
def tagScope (Γ : List (HF.Formula n)) (D : Fin n) :=
  Children.theoryTag (2 : Fin (n+3)) ::
    rename (Decoder.four D.succ.succ.succ 2 1 0) replay.line :: lift (lift (lift Γ))

theorem tagShape (U D : Fin n) :
    rename (two U D) Line.theoryF = .all (.all (.all
      (.imp (rename (Decoder.four D.succ.succ.succ 2 1 0) replay.line)
        (.imp (Children.theoryTag 2) (Row.MP.sat U.succ.succ.succ D.succ.succ.succ 1 0))))) := by
  rw [Line.theoryF,Line.encoded,rename,rename,rename,rename,rename,Line.rename_comp,
    Line.rename_comp,Line.rename_comp,Decoder.four_map,Decoder.four_map,Row.MP.satAt]
  rfl

theorem activeNumber (h : Pf Γ (rename (Decoder.four D j i x) replay.line) 0) :
    Pf Γ (number i) 512 := by
  have z : depth (rename (Decoder.four D j i x) replay.line) ≤ 800 := by
    rw [depth_rename]
    decide +kernel
  unfold replay at h z
  dsimp only at h z
  rw [Line.rename_and] at h z
  have t := h.right (fit (by omega))
  rw [depth_and,Line.rename_and] at z
  rw [Line.rename_and] at t
  have r := t.left (fit (by omega))
  rw [Line.rename_number] at r
  exact pad r (by decide)

theorem Ground.tagView (a : Ground Γ U) (D : Fin n)
    (proof : Pf (tagScope Γ D)
      (formulaView U.succ.succ.succ D.succ.succ.succ 1 0) d) :
    Pf Γ (rename (two U D) Line.theoryF) (max 150072 d + 17) := by
  have ext : Force.extend (Fin.succ ∘ Fin.succ ∘ Fin.succ) Γ (tagScope Γ D) := by
    intro p hp
    rw [← Line.rename_comp,← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hp))))
  have ni : Pf (tagScope Γ D) (number 1) 512 :=
    activeNumber (D:=D.succ.succ.succ) (j:=2) (x:=0) (get (.tail _ List.mem_cons_self))
  have h := (a.map ext).formulaEquation ni D.succ.succ.succ 0
  have z := formulaViewDepth ((Fin.succ ∘ Fin.succ ∘ Fin.succ) U) D.succ.succ.succ 1 0
  have k := h.right (fit (p:=iffF (Row.MP.sat ((Fin.succ ∘ Fin.succ ∘ Fin.succ) U)
    D.succ.succ.succ 1 0) (formulaView ((Fin.succ ∘ Fin.succ ∘ Fin.succ) U)
    D.succ.succ.succ 1 0)) (by rw [iffDepth,Row.MP.satDepth]; omega))
  have c : Pf (tagScope Γ D) (Row.MP.sat U.succ.succ.succ D.succ.succ.succ 1 0)
      (max 150072 d+1) := ap k proof
  have u : depth (rename (two U D) Line.theoryF) ≤ 900 :=
    (depth_rename ..).le.trans Line.theory_depth
  rw [tagShape] at u ⊢
  apply c.impI.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,K] at u ⊢
  omega

def comparisonScope (Ω : List (HF.Formula 1)) (G : HF.Formula 1) :=
  formulaView (0 : Fin 7) 1 4 5 :: Prepared.response :: Prepared.history (background Ω) G

private theorem compareCut (a : Pf Γ p 150073) (proof : Pf (p :: Γ) q (Prepared.stageCost - 32))
    (z : depth p ≤ 500) (w : depth q ≤ 2^245) : Pf Γ q Prepared.stageCost := by
  apply (a.cut proof).enlarge _ (by decide)
  simp only [price,depth,K]
  omega

private theorem posBound : depth Prepared.positive ≤ 2^245 := by
  rw [Prepared.positive,depth_rename,Line.Ground.positive,depth_rename]
  apply (Line.ScreenDepth.search_depth MatrixEval.check).trans
  have v := Search.positiveCost
  omega

theorem compareView (Ω : List (HF.Formula 1)) {G : HF.Formula 1}
    (sm : depth G ≤ 2^245)
    (proof : Pf (comparisonScope Ω G) Prepared.positive (Prepared.stageCost - 32)) :
    Pf (Prepared.response :: Prepared.history (background Ω) G) Prepared.positive
      Prepared.stageCost := by
  exact compareCut (responseView Ω sm) proof (formulaViewDepth ..) posBound

/-- The two remaining semantic deductions can now target the expanded views.
The parse and build fields retain their original statements. -/
theorem stagesFromViews (Ω : List (HF.Formula 1)) {G : HF.Formula 1}
    (sm : depth G ≤ 2^245)
    (parse : Pf (Prepared.inputs (background Ω))
      (Prepared.telescope 1 3 Prepared.parsed) Prepared.stageCost)
    (build : Pf (Prepared.numbers (background Ω))
      (Prepared.telescope 4 3 (Prepared.tables G)) Prepared.stageCost)
    (tag : Pf (tagScope (Prepared.history (background Ω) G) 1)
      (formulaView 3 4 1 0) (Prepared.stageCost - 32))
    (comparison : Pf (comparisonScope Ω G) Prepared.positive (Prepared.stageCost - 32)) :
    Prepared.Stages (background Ω) G :=
  ⟨sm,parse,build,pad ((ground Ω sm).tagView 1 tag) (by decide),
    compareView Ω sm comparison⟩

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementStage

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagBook
section




/-! # Fields available to the theory branch before the book is complete -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Row.MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test.Definable (pairAt reach head)
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)
open Strong (Pf pad carry ap get)
open HistoryAgreement (background)
open HistoryAgreement.Graph (Ground)
open private Line.rename_comp Line.rename_number Line.rename_and
  from Hub.ClassCost
open private Prepared.Field Prepared.Field.left Prepared.Field.right Prepared.Field.pf
  Prepared.field Prepared.numbersAt Prepared.tablesSize
  from Q5Bounds.Q5.Lower.Frontend.CodePreparedInside
open private HistoryAgreement.inputsToHistory
  from Hub.CodeRowLogicSpecialDiv
open private Children.headerPrice Children.identify
  from Hub.CodePreparedDeny
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {s : Fin 6 → Fin n} {g : Fin n → Fin m} {G : HF.Formula 1}

structure Book (Γ : List (HF.Formula n)) (G : HF.Formula 1) (s : Fin 6 → Fin n) : Prop where
  basis : Base Γ
  ground : Ground Γ (s 2)
  num : Pf Γ (number (s 1)) 24
  no : Pf Γ ((Row.Recognize.rejectAt (s 1)).imp .bot) 24
  root : Pf Γ (number (s 5)) 24
  request : Pf Γ (pairAt Line.requestRoot (s 1) (s 5)) 144
  header : Pf Γ (rename (three (s 2) (s 3) (s 5)) Line.headerF) 48
  terms : Pf Γ (rename (two (s 2) (s 4)) Line.termsF) 72
  diagram : Pf Γ (rename (three (s 2) (s 3) (s 4)) Line.diagramF) 96
  rank : Pf Γ (rename (fun _ => s 2) G) 24

theorem Book.map (a : Book Γ G s) (k : Force.extend g Γ Δ) : Book Δ G (g ∘ s) := by
  have nx := carry k a.num
  have nr := carry k a.root
  have req := carry k a.request
  have no := carry k a.no
  have hd := carry k a.header
  have te := carry k a.terms
  have di := carry k a.diagram
  have gr := carry k a.rank
  rw [Line.rename_number] at nx nr
  rw [Children.renamePairAt] at req
  rw [Row.Recognize.rejectAt,rename,Line.rename_comp,rename] at no
  rw [Line.rename_comp,SetArithmetic.three_map] at hd di
  rw [Line.rename_comp,SetArithmetic.two_map] at te
  rw [Line.rename_comp] at gr
  exact ⟨a.basis.map k,a.ground.map k,nx,no,nr,req,hd,te,di,gr⟩

theorem book {Ω : List (HF.Formula 1)} (inc : ∀ u ∈ Parse.extras, u ∈ Ω)
    (small : depth G ≤ 2^245) : Book (history (background Ω) G) G slots := by
  let Λ := background Ω
  have h := Prepared.numbersAt Λ G
  simp only [parsed,Line.rename_and,Line.rename_number,Children.renamePairAt] at h
  have b := Prepared.field (Γ:=history Λ G) (Prepared.tablesSize small) List.mem_cons_self
  unfold tables records at b
  have c : Pf (history Λ G)
      (rename (shiftSlots 4 3) (rename (shiftSlots 1 3) Line.acceptable)) 0 :=
    get (.tail _ (.tail _ List.mem_cons_self))
  rw [Line.rename_comp,show shiftSlots 4 3 ∘ shiftSlots 1 3 = (fun _ => 6)
    from funext (Fin.cases rfl fun i => i.elim0)] at c
  obtain ⟨nx,no⟩ := readGuarded (k:=Strong.K) (6 : Fin 7) (by decide) c
  have a := (Parse.basis inc).1.map (HistoryAgreement.inputsToHistory Λ G)
  exact ⟨a, HistoryAgreement.Graph.ground Ω small, nx, no, Prepared.Field.pf (Prepared.Field.left h),
    Prepared.Field.pf (Prepared.Field.left (Prepared.Field.right (Prepared.Field.right (Prepared.Field.right (Prepared.Field.right (Prepared.Field.right h)))))), Prepared.Field.pf (Prepared.Field.left (Prepared.Field.left b)), Prepared.Field.pf (Prepared.Field.left (Prepared.Field.right (Prepared.Field.left b))),
    Prepared.Field.pf (Prepared.Field.left (Prepared.Field.right (Prepared.Field.right (Prepared.Field.left b)))), Prepared.Field.pf (Prepared.Field.right b)⟩

theorem Book.identify {i y σ u v : Fin n} (a : Book Γ G s)
    (w : Children.Details Γ s i y σ u v 96) :
    Pf Γ (.eq u (s 2)) 145 ∧ Pf Γ (.eq v (s 5)) 145 := by
  have z : depth Line.headerF ≤ 900 := by decide +kernel
  have h := pad (e:=72) a.header (by decide)
  unfold Line.headerF at h z
  obtain ⟨r,t,l⟩ := Children.headerPrice z
  have y := (h.specialise u r).specialise v t
  have dep {z : HF.Formula 5} {ρ : Fin 5 → Fin n}
      (_ : Pf Γ (rename ρ z) 76) (low : depth z ≤ 900) : depth (rename ρ z) ≤ 900 :=
    (depth_rename ρ z).le.trans low
  exact Children.identify y (dep y l) w.table w.key

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagBook

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagCost
section


/-! The theory checker in the existing marked-path scanner. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction Row.Rejection
open MatrixEval.RejectPath
open private Line.ScreenDepth.cost_eq from Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth

theorem fits : Trail.Local TheoryCode.bad := by
  rw [Trail.Local, Line.ScreenDepth.cost_eq]
  decide +kernel

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagCost

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagOpen
section






/-! # Opening a theory node into the scanner's actual operands

The literal 27 in the node test has a numerical witness. Keep that
witness as the scanner's tag register and reuse the two pair graphs
in a trace for the ordinary node shape. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Row.Rejection
open Row.MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_rename depth_and)
open Strong (Pf pad carry room fit)
open DecoderArithmetic (Trace Build)
open private Line.rename_comp Line.rename_number from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Q : HF.Formula n}
  {i h v k a b c z : Fin n}

private theorem recover (A : Base Γ) (node : Pf Γ (.eq b i) 24)
    (head : Pf Γ (.eq a h) 24) (tail : Pf Γ (.eq z v) 48)
    (outer : Pf Γ (pairF a c b) 48) (inner : Pf Γ (pairF k z c) 48) :
    Pf Γ (Row.Recognize.shape i h k v) 300 := by
  let ρ := Row.Recognize.layout i h k v
  have l : Trace Γ ρ Strong.K 48 (.var 3) b := .var 3 (pad node (by decide))
  have r : Trace Γ ρ Strong.K 48 (.pair (.var 2) (.pair (.var 1) (.var 0))) b :=
    .pair (.var 2 (pad head (by decide)))
      (.pair (.var 1 ((A.facts.data.basis.env.refl k).enlarge (by decide) (by decide)))
        (.var 0 tail) inner) outer
  have u : Build Γ (Row.Recognize.shape i h k v) Strong.K (48+180) := l.equal r
  exact pad (u (fit ((Row.Recognize.shapeDepth ..).trans (by decide)))) (by decide)

private theorem unpack {P : HF.Formula (n+m)} {e : Nat}
    (h : Pf Γ (telescope n m P) e) (s : depth (telescope n m P) ≤ 800)
    (sq : depth Q ≤ 800)
    (b : ∀ {Δ : List (HF.Formula (n+m))}, Force.extend (shiftSlots n m) Γ Δ →
      AddSeed.Pf Δ P 0 → Pf Δ (rename (shiftSlots n m) Q) d) :
    Pf Γ Q (max e (d+m*48) + 3) :=
  openBlock h (b (fun _ i => .tail _ (List.mem_map_of_mem i)) (AddSeed.get List.mem_cons_self))
    (Strong.room (s.trans (by decide))) (Strong.room (sq.trans (by decide)))

private theorem grow {p : HF.Formula n} (v : AddSeed.Pf Γ p d) : Pf Γ p d :=
  v.enlarge (by decide) le_rfl

theorem openTag (A : Base Γ) (h : Pf Γ (Children.theoryTag i) 0) (sq : depth Q ≤ 800)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ h k v, Pf Δ (number h) 0 → Pf Δ (number k) 100000 → Pf Δ (number v) 0 →
      Pf Δ (numeralF k 27) 24 → Pf Δ (Row.Recognize.shape (f i) h k v) 300 →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+500) := by
  let I : HF.Formula (n+7) := andF (numeralF 1 27) (andF (.eq 0 5) (pairF 1 0 2))
  let O : HF.Formula (n+5) := andF (.eq 1 4) (andF (ex (ex I)) (pairF 1 0 2))
  let N : HF.Formula (n+3) := andF (.eq 0 i.succ.succ.succ) (ex (ex O))
  have small : depth (Children.theoryTag i) ≤ 800 := by
    rw [Children.theoryTag,depth_rename]
    decide +kernel
  rw [Children.theoryTag,Children.renameFormula] at h small
  change Pf Γ (DecoderArithmetic.Path.guard (DecoderArithmetic.Path.guard (ex N))) 0 at h
  change depth (DecoderArithmetic.Path.guard (DecoderArithmetic.Path.guard (ex N))) ≤ 800 at small
  refine pad (Trail.Native.take (d:=d+380) h small (Strong.room (sq.trans (by decide))) ?_) (by omega)
  intro Δ a nh more
  have s₁ := Trail.Native.inside small
  have sq₁ : depth (rename Fin.succ Q) ≤ 800 := by rwa [depth_rename]
  refine pad (Trail.Native.take (d:=d+280) more s₁ (Strong.room (sq₁.trans (by decide))) ?_) (by omega)
  intro Θ b nv tag
  rw [Line.rename_comp]
  have sq₂ : depth (rename (Fin.succ ∘ Fin.succ) Q) ≤ 800 := by rwa [depth_rename]
  refine pad (unpack (P:=N) (m:=1) (d:=d+220) tag (Trail.Native.inside s₁) sq₂ ?_) (by omega)
  intro Ω c node
  have e := Force.comp (Force.comp a b) c
  rw [Line.rename_comp]
  have sq₃ : depth (rename (shiftSlots (n+2) 1 ∘ Fin.succ ∘ Fin.succ) Q) ≤ 800 := by
    rwa [depth_rename]
  have s₃ : depth (ex N) ≤ 800 := Trail.Native.inside s₁
  simp only [N,depth_ex,depth_and] at s₃
  have p₃ : price N ≤ AddSeed.K := DecoderArithmetic.Values.fit (by unfold N; rw [depth_and,depth_ex,depth_ex]; omega)
  refine pad (unpack (P:=O) (m:=2) (d:=d+112) (grow (node.right p₃))
    (by change depth (ex (ex O)) ≤ 800; rw [depth_ex,depth_ex]; omega) sq₃ ?_) (by omega)
  intro Λ j outer
  rw [Line.rename_comp]
  have sq₄ : depth (rename (shiftSlots (n+3) 2 ∘ shiftSlots (n+2) 1 ∘ Fin.succ ∘ Fin.succ) Q) ≤ 800 := by
    rwa [depth_rename]
  simp only [O,depth_ex,depth_and] at s₃
  have p₄ : price O ≤ AddSeed.K := DecoderArithmetic.Values.fit (by
    simp only [O,depth_and,depth_ex]; omega)
  have p₄' : price (andF (ex (ex I)) (pairF (1 : Fin (n+5)) 0 2)) ≤ AddSeed.K :=
    DecoderArithmetic.Values.fit (by simp only [depth_and,depth_ex]; omega)
  refine pad (unpack (P:=I) (m:=2) (d:=d) (grow ((outer.right p₄).left p₄'))
    (by change depth (ex (ex I)) ≤ 800; rw [depth_ex,depth_ex]; omega) sq₄ ?_) (by omega)
  intro Ξ l inner
  rw [Line.rename_comp]
  have p₅ : price I ≤ AddSeed.K := DecoderArithmetic.Values.fit (by omega)
  have p₅' : price (andF (.eq 0 5) (pairF (1 : Fin (n+7)) 0 2)) ≤ AddSeed.K :=
    DecoderArithmetic.Values.fit (by unfold I at s₃; rw [depth_and] at s₃; omega)
  have ctx := Force.comp (Force.comp e j) l
  have h₁ := carry (Force.comp (Force.comp (Force.comp b c) j) l) nh
  have h₂ := carry (Force.comp (Force.comp c j) l) nv
  rw [Line.rename_number] at h₁ h₂
  have lit := inner.left p₅
  have nk := grow (Probe.literalNumber (A.map ctx).facts (by decide : 27 ≤ 31) lit)
  have tree := recover (i:=shiftSlots (n+5) 2 (shiftSlots (n+3) 2 i.succ.succ.succ))
    (h:=6) (k:=1) (v:=5) (a:=3) (b:=4) (c:=2) (z:=0) (A.map ctx)
    (carry (Force.comp j l) (grow (node.left p₃))) (carry l (grow (outer.left p₄)))
    (grow ((inner.right p₅).left p₅')) (Row.MP.Tag.mapPair l (grow ((outer.right p₄).right p₄')))
    (grow ((inner.right p₅).right p₅'))
  exact body ctx 6 1 5 h₁ (pad nk (by decide)) h₂ (grow lit) tree

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailEncode
section




/-! # The comparisons needed for a marked nonterminal row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_or
  from Hub.ClassCost
open Strong (Pf K get pad ap extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {a b : HF.Formula n} {B : SortContext sig} {f : Fin m → Fin n}

open SetArithmetic (three)

variable {x L Z X l D M i h k v r b₀ : Fin n} {p : P}

open MP.Witness.Reach (Base marked pointMap)
open private changeAt from Hub.CodeRowMPReachModulusOpen
open Loaded (after pairRule)

variable {w y : Fin n}

/-- Move the *same* path certificate to the child field selected
by the decoded rule. The flag proof then has no equality to resolve. -/
theorem retarget (E : Order.EqEnv Γ) (eq : Pf Γ (.eq x y) 0)
    (h : Pf Γ (DecoderArithmetic.Path.point y l M w) 0) :
    Pf Γ (DecoderArithmetic.Path.point x l M w) (2^55) := by
  let u := DecoderArithmetic.Path.point (0 : Fin 4) 1 2 3
  let f := three l M w
  have a : Pf Γ (rename (Fin.cases y f) u) 0 := by
    unfold u
    rw [pointMap]
    exact h
  have s : depth u ≤ 2^50 := (MP.Witness.Reach.sizes ..).1.trans (by decide)
  have b := changeAt E s eq a
  unfold u at b
  rw [pointMap] at b
  exact b

structure TreeRead (Γ : List (HF.Formula n)) (L Z X l D M i h k v : Fin n) : Prop where
  head : Small Γ L h (2^235)
  label : Small Γ L k (2^235)
  value : Small Γ L v (2^230)
  pair : Pf Γ (Probe.bad treeTest L Z X l D M i h k v) (2^235)

theorem TreeRead.map {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    (t : TreeRead Γ L Z X l D M i h k v) (j : Force.extend g Γ Δ) :
    TreeRead Δ (g L) (g Z) (g X) (g l) (g D) (g M) (g i) (g h) (g k) (g v) := by
  have p := Strong.carry j t.pair
  rw [Probe.badMap] at p
  exact ⟨t.head.map j,t.label.map j,t.value.map j,p⟩

theorem TreeRead.enter (t : TreeRead Γ L Z X l D M i h k v) (a : Local p)
    (hit : Pf Γ (Probe.bad child L Z X l D M i h k v) d) (hd : d ≤ 2^235) :
    Pf Γ (turn p L Z X l D M i) (2^235+206) :=
  descend p t.head t.label ⟨pad t.value.num (by decide),pad t.value.lt (by decide)⟩ t.pair (pad hit hd) ((turnDepth a ..).trans (by decide))

structure ForkRead (Γ : List (HF.Formula n)) (L Z X l D M i h k v x y : Fin n) : Prop where
  left : Small Γ L x (2^234)
  right : Small Γ L y (2^234)
  pair : Pf Γ (after pairRule L Z X l D M i h k v x y) (2^234)

/-- Arithmetical inputs for the two forms of child. They concern only
positive comparisons and flags at the selected operand. -/
structure Encoding (Γ : List (HF.Formula n)) (L Z X l D M w : Fin n) : Prop where
  tree {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} :
    Force.extend g Γ Δ → ∀ i h k v, Small Δ (g L) i 0 → Pf Δ (number h) 0 →
      Pf Δ (number k) 0 → Pf Δ (number v) 0 → Pf Δ (Recognize.shape i h k v) 0 →
      TreeRead Δ (g L) (g Z) (g X) (g l) (g D) (g M) i h k v
  fork {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} :
    Force.extend g Γ Δ → ∀ i h k v x y, Small Δ (g L) v (2^230) →
      Pf Δ (number x) 0 → Pf Δ (number y) 0 → Pf Δ (Native.pair v x y) 0 →
      ForkRead Δ (g L) (g Z) (g X) (g l) (g D) (g M) i h k v x y
  direct {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} :
    Force.extend g Γ Δ → ∀ i h k v, Pf Δ (number v) 0 →
      Pf Δ (DecoderArithmetic.Path.point v (g l) (g M) (g w)) (2^55) →
      Pf Δ (Probe.bad (flag 8) (g L) (g Z) (g X) (g l) (g D) (g M) i h k v) (2^234)
  left {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} :
    Force.extend g Γ Δ → ∀ i h k v x y, Pf Δ (number x) 0 →
      Pf Δ (DecoderArithmetic.Path.point x (g l) (g M) (g w)) (2^55) →
      Pf Δ (after (flag 9) (g L) (g Z) (g X) (g l) (g D) (g M) i h k v x y) (2^234)
  right {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} :
    Force.extend g Γ Δ → ∀ i h k v x y, Pf Δ (number y) 0 →
      Pf Δ (DecoderArithmetic.Path.point y (g l) (g M) (g w)) (2^55) →
      Pf Δ (after (flag 10) (g L) (g Z) (g X) (g l) (g D) (g M) i h k v x y) (2^234)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailEncode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagSetup
section



/-! # The five flag sites of the path scanner

The same two expression comparisons serve the root, the scan and
the three possible child positions. Passage to a later scope maps
every fixed numerical slot by the same substitution.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P)
open MatrixEval.RejectPath (flag)
open MP.Witness.Reach (Base)
open Trail (Stage Small Setup)
open Item1SchemaChallenge (sig)
open Strong (Pf pad)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {a l D M w L Z X r r' b i h j v x y : Fin n}
    {B : SortContext sig} {t : Stage B m} {ρ : Fin m → Fin n} {k : Nat}

open Trail (point root table origin path)
attribute [local irreducible] Stage.view Probe.bad
open Trail.Loaded (loaded after)

theorem limitOf (s : Setup Γ L Z X l D M w r r' b i h j v) : Limit Γ w D L :=
  ⟨s.bound.nl.enlarge (by decide) (by decide),s.nD.enlarge (by decide) (by decide),
   s.step.enlarge (by decide) (by decide),s.small.enlarge (by decide) (by decide)⟩

theorem valuesOf {Δ : List (HF.Formula m)} {f : Fin n → Fin m} {x : Fin m}
    (s : Setup Γ L Z X l D M w r r' b i h j v)
    (g : Force.extend f Γ Δ) (nx : Pf Δ (number x) 0) :
    Values Δ x (f l) (f w) (f D) (f M) :=
  ⟨pad nx (by decide),
    (DecoderArithmetic.Values.num g s.nl).enlarge (by decide) (by decide),
    (DecoderArithmetic.Values.num g s.nw).enlarge (by decide) (by decide),
    (DecoderArithmetic.Values.num g s.nD).enlarge (by decide) (by decide),
    (DecoderArithmetic.Values.num g s.nM).enlarge (by decide) (by decide),
    (DecoderArithmetic.Values.succMap g s.step).enlarge (by decide) (by decide)⟩

private theorem atPoint (L Z X l D M a : Fin n) :
    Registers point (Fin.cases a (Trail.table L Z X l D M)) 5 a l D M :=
  ⟨⟨.there (.there (.there .here)),rfl,rfl⟩,⟨.there (.there .here),rfl,rfl⟩,
    ⟨.there .here,rfl,rfl⟩,⟨.here,rfl,rfl⟩,by decide⟩

private theorem stepAt {u : Nat} (c : Registers t ρ k a l D M) (y : Fin n)
    (ne : k ≠ u) (hu : 4 < u) :
    Registers (t.push u) (Fin.cases y ρ) k a l D M :=
  ⟨c.len.push y (by omega), c.dividend.push y (by omega),c.factor.push y (by omega),
    c.index.push y ne,c.keep⟩

private theorem freshAt {u : Nat} (c : Registers t ρ k a l D M) (y : Fin n)
    (hu : 4 < u) (hu' : u ≠ 11) :
    Registers (t.push u) (Fin.cases y ρ) u y l D M := by
  refine ⟨c.len.push y (by omega),c.dividend.push y (by omega),c.factor.push y (by omega),
    ⟨.here,?_,rfl⟩,hu'⟩
  change MatrixEval.Limited.assign t.reg u u = _
  rw [MatrixEval.Limited.assign,if_pos rfl]
  rfl

private theorem atLoaded (L Z X l D M i h j v : Fin n) :
    Registers loaded (Probe.pack v j h i M D l L Z X) 8 v l D M :=
  freshAt (u:=8)
    (stepAt (u:=7) (stepAt (u:=6) (atPoint L Z X l D M i) h (by decide) (by decide))
      j (by decide) (by decide)) v (by decide) (by decide)

private theorem ready : Trail.Prepared point :=
  (((Trail.Prepared.start.push 2).push 3).push 4).push 5

private theorem loadedReady : Trail.Prepared loaded :=
  ((ready.push 6).push 7).push 8

private theorem atLoadedLimit (L Z X l D M i h j v : Fin n) :
    loaded.Limit (Probe.pack v j h i M D l L Z X) L :=
  ((((Trail.onPath L Z X l D M).push i 5).push h 6).push j 7).push v 8

theorem hit (ar : Arithmetic) (A : Base Γ) (s : Setup Γ L Z X l D M w r r' b i h j v) :
    Pf Γ (origin (flag 5) L Z X l D M r b) (2^239) := by
  have c := stepAt (u:=6) (atPoint L Z X l D M r) b (by decide) (by decide)
  have lim := ((Trail.onPath L Z X l D M).push r 5).push b 6
  have z : Values Γ r l w D M :=
    valuesOf (x:=r) s (Force.sameContext Γ) (s.line.root.enlarge (by decide) le_rfl)
  exact pad (report ar A c (ready.push 6) lim z (limitOf s) (pad s.marked (by decide)))
    (by decide)

theorem recoverAt (ar : Arithmetic) (A : Base Γ)
    (s : Setup Γ L Z X l D M w r r' b i h j v) : Trail.Recover Γ L Z X l D M w (2^239) := by
  intro m Δ f g y small mark
  have c := atPoint (f L) (f Z) (f X) (f l) (f D) (f M) y
  have lim := (Trail.onPath (f L) (f Z) (f X) (f l) (f D) (f M)).push y 5
  exact pad (read ar (A.map g) c ready lim (valuesOf s g small.num) mark) (by decide)

private theorem asLoaded (p : P) (L Z X l D M i h k v : Fin n) :
    Probe.bad p L Z X l D M i h k v = loaded.view (Probe.pack v k h i M D l L Z X) p := by
  unfold Probe.bad Stage.view
  rfl

theorem direct (ar : Arithmetic) (A : Base Γ)
    (s : Setup Γ L Z X l D M w r r' b i h j v)
    {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    (e : Force.extend g Γ Δ) (i h k v : Fin m) (nv : Pf Δ (number v) 0)
    (mark : Pf Δ (DecoderArithmetic.Path.point v (g l) (g M) (g w)) (2^55)) :
    Pf Δ (Probe.bad (flag 8) (g L) (g Z) (g X) (g l) (g D) (g M) i h k v) (2^234) := by
  rw [asLoaded]
  exact report ar (A.map e) (atLoaded (g L) (g Z) (g X) (g l) (g D) (g M) i h k v)
    loadedReady (atLoadedLimit ..) (valuesOf s e nv) ((limitOf s).map e) mark

theorem left (ar : Arithmetic) (A : Base Γ)
    (s : Setup Γ L Z X l D M w r r' b i h j v)
    {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    (e : Force.extend g Γ Δ) (i h k v x y : Fin m) (nx : Pf Δ (number x) 0)
    (mark : Pf Δ (DecoderArithmetic.Path.point x (g l) (g M) (g w)) (2^55)) :
    Pf Δ (after (flag 9) (g L) (g Z) (g X) (g l) (g D) (g M) i h k v x y) (2^234) := by
  have c := atLoaded (g L) (g Z) (g X) (g l) (g D) (g M) i h k v
  have lim := atLoadedLimit (g L) (g Z) (g X) (g l) (g D) (g M) i h k v
  have d := freshAt (u:=9) c x (by decide) (by decide)
  exact report ar (A.map e) (stepAt (u:=10) d y (by decide) (by decide))
    ((loadedReady.push 9).push 10) ((lim.push x 9).push y 10)
    (valuesOf s e nx) ((limitOf s).map e) mark

theorem right (ar : Arithmetic) (A : Base Γ)
    (s : Setup Γ L Z X l D M w r r' b i h j v)
    {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    (e : Force.extend g Γ Δ) (i h k v x y : Fin m) (ny : Pf Δ (number y) 0)
    (mark : Pf Δ (DecoderArithmetic.Path.point y (g l) (g M) (g w)) (2^55)) :
    Pf Δ (after (flag 10) (g L) (g Z) (g X) (g l) (g D) (g M) i h k v x y) (2^234) := by
  have c := atLoaded (g L) (g Z) (g X) (g l) (g D) (g M) i h k v
  have lim := atLoadedLimit (g L) (g Z) (g X) (g l) (g D) (g M) i h k v
  have d := freshAt (u:=9) c x (by decide) (by decide)
  exact report ar (A.map e) (freshAt (u:=10) d y (by decide) (by decide))
    ((loadedReady.push 9).push 10) ((lim.push x 9).push y 10)
    (valuesOf s e ny) ((limitOf s).map e) mark

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagSetup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeEdge
section


/-! # Opening a link without changing the chosen operand

The direct cases expose the comparison with register 8. In the nested
cases the pair witnesses provide the values for registers 9 and 10.
The tag-31 branch always compares the right component with the child.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_rename depth_and)
open Strong (Pf K ap extra get pad bind carry fit room)
open MP.Witness (link linkSmall)
open MP.Witness.Reach (same)
open DecoderArithmetic.Path (guard)
open private Line.rename_comp Line.rename_ex Line.rename_number Line.rename_num Line.rename_and
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {i t l M D k v x y : Fin n} {Q : HF.Formula n}

open private renameId from Hub.CodeSetBlock

theorem nativeEdge (E : Order.EqEnv Γ) (h : Pf Γ (Native.edge k v y) 0)
    (size : price Q + 64 ≤ Strong.K)
    (direct : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      (Pf Δ (Native.tag (f k) 29) 0 ∨ Pf Δ (Native.tag (f k) 30) 0) →
      Pf Δ (.eq (f v) (f y)) 0 → Pf Δ (rename f Q) d)
    (nested : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a b, Pf Δ (number a) 0 → Pf Δ (number b) 0 → Pf Δ (Native.pair (f v) a b) 0 →
      ((Pf Δ (Native.tag (f k) 28) 0 ∧ (Pf Δ (.eq a (f y)) 0 ∨ Pf Δ (.eq b (f y)) 0)) ∨
        (Pf Δ (Native.tag (f k) 31) 0 ∧ Pf Δ (.eq b (f y)) 0)) → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+3000) := by
  have small := Native.edgeSize k v y
  rw [Native.edgeEq] at h small
  obtain ⟨s,t⟩ := Native.orSize small
  refine pad (Native.casesAt (d:=d+436) h small size ?_ ?_) (by omega)
  · let P := Native.simple k v y
    let f := Force.addContext Γ P
    refine pad (Native.unpackSimple (d:=d) (E.push P) (get List.mem_cons_self) s size ?_) (by omega)
    intro Δ g tag eq
    have b := direct (Force.comp f g) tag eq
    change Pf Δ (rename id Q) d at b
    rwa [renameId] at b
  · let P := Native.fork k v y
    let f := Force.addContext Γ P
    have t' := Native.inside t
    have t'' := Native.inside t'
    refine Native.take (d:=d+340) (get List.mem_cons_self) t size ?_
    intro Δ g na q
    refine Native.take (d:=d+244) q t' (Native.lifted size) ?_
    intro Θ j nb r
    refine Native.fields (d:=d+196) r t'' ?_
    intro Λ u pair sides
    let e := Force.comp f (Force.comp g (Force.comp j u))
    refine Native.unpackSide (d:=d) (E.map e) sides (Native.andSize t'').2
      (Native.lifted (Native.lifted size)) ?_
    intro Ω w chosen
    have a := carry (Force.comp j (Force.comp u w)) na
    have b := carry (Force.comp u w) nb
    have p := carry w pair
    rw [Line.rename_number] at a b
    rw [renameId] at p
    rw [Line.rename_comp]
    have r' := nested (Force.comp e w) 1 0 a b p chosen
    exact r'

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeEdge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeDescent
section




/-! # From a native link to the child branch of a search row

The two tests receive the same shape and marked operand under the
actual extension of the row. Only the nested test adds pair witnesses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_rename depth_and)
open Strong (Pf K ap extra get pad bind carry fit room)
open MP.Witness (link linkSmall)
open MP.Witness.Reach (same)
open DecoderArithmetic.Path (guard)
open private Line.rename_comp Line.rename_ex Line.rename_number Line.rename_num Line.rename_and
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {i t l M D k v x y : Fin n} {Q : HF.Formula n}

open MP.Witness.Reach (Base marked num)
variable {L Z X w h : Fin n} {p : MatrixEval.P}

structure Field (Γ : List (HF.Formula n)) (L l M w i y h k v : Fin n) : Prop where
  node : Small Γ L i 0
  ny : Pf Γ (number y) 0
  nh : Pf Γ (number h) 0
  nk : Pf Γ (number k) 0
  nv : Pf Γ (number v) 0
  shape : Pf Γ (Recognize.shape i h k v) 0
  mark : Pf Γ (DecoderArithmetic.Path.point y l M w) 0

theorem Field.map {f : Fin n → Fin m} (u : Field Γ L l M w i y h k v)
    (c : Force.extend f Γ Δ) : Field Δ (f L) (f l) (f M) (f w) (f i) (f y) (f h) (f k) (f v) := by
  have r := carry c u.shape
  rw [Rejection.renameShape] at r
  exact ⟨u.node.map c,num c u.ny,num c u.nh,num c u.nk,num c u.nv,r,marked c u.mark⟩

theorem descent (A : Base Γ) (a : Local p)
    (direct : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ i y h k v, Field Δ (g L) (g l) (g M) (g w) i y h k v →
      (Pf Δ (Native.tag k 29) 0 ∨ Pf Δ (Native.tag k 30) 0) → Pf Δ (.eq v y) 0 →
      Pf Δ (turn p (g L) (g Z) (g X) (g l) (g D) (g M) i) (2^236))
    (nested : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ i y h k v, Field Δ (g L) (g l) (g M) (g w) i y h k v →
      ∀ x z, Pf Δ (number x) 0 → Pf Δ (number z) 0 → Pf Δ (Native.pair v x z) 0 →
      ((Pf Δ (Native.tag k 28) 0 ∧ (Pf Δ (.eq x y) 0 ∨ Pf Δ (.eq z y) 0)) ∨
        (Pf Δ (Native.tag k 31) 0 ∧ Pf Δ (.eq z y) 0)) →
      Pf Δ (turn p (g L) (g Z) (g X) (g l) (g D) (g M) i) (2^236)) :
    Descent Γ p L Z X l D M w (2^237) := by
  intro m Δ g c i y small ny link mark
  have bound := turnDepth a (g L) (g Z) (g X) (g l) (g D) (g M) i
  have cost : price (turn p (g L) (g Z) (g X) (g l) (g D) (g M) i)+64 ≤ Strong.K := by
    unfold price Strong.K
    omega
  refine pad (nativeRead (d:=2^236+3000) link cost ?_) (by decide)
  intro m' Θ f e h k v nh nk nv shape edge
  have row : Field Θ (f (g L)) (f (g l)) (f (g M)) (f (g w)) (f i) (f y) h k v :=
    ⟨small.map e,num e ny,nh,nk,nv,shape,marked e mark⟩
  refine nativeEdge ((A.eq.map c).map e) edge (Native.lifted cost) ?_ ?_
  · intro _ Λ u j tag eq
    rw [turnMap,turnMap]
    exact direct (Force.comp (Force.comp c e) j) _ _ _ _ _ (row.map j) tag eq
  · intro _ Λ u j x z nx nz pair sides
    rw [turnMap,turnMap]
    exact nested (Force.comp (Force.comp c e) j) _ _ _ _ _ (row.map j) x z nx nz pair sides

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeDescent
