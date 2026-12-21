import Hub.CodeForcedUniqueInduction
import Hub.CodeSetOrderPairs
import Hub.CodeDecoderUnpairCut
import Hub.CodeDecoderReachOpen
import Hub.CodeSetupArithmetic
import Hub.CodeDecoderExchange
import Two.Accept

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowInputBook
section


/-! # Extracting the numerical rule witnesses from the actual decoder book -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Input
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair Line.rename_comp
  Line.rename_number from Hub.ClassCost
open Children (D cap)
open Quantified (ax ap push)
open Recognize (triple safe carry)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {x y z w : Fin n} {p : HF.Formula n}

open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open private Line.book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open private Line.omegaF from Hub.ClassCost

private abbrev induct (w : Fin n) := LaverWA0.VonNeumannArithmetic.inductiveSet w

theorem labelsDepth : depth labels ≤ 980 := by decide +kernel

private theorem narrow (q : HF.Formula n) (i : D Γ (andF p q) d)
    (b : depth (andF p q) ≤ 950) :
    D Γ q (d+24) ∧ depth q ≤ 950 ∧ D Γ p (d+24) := by
  obtain ⟨u,v,x⟩ := Quantified.separate i b
  exact ⟨v,x,u⟩

private theorem closedPart {a b c e f g h : HF.Formula n}
    (t : D Γ (andF a (andF b (andF c (andF e (andF f (andF g h)))))) 0)
    (l : depth (andF a (andF b (andF c (andF e (andF f (andF g h)))))) ≤ 950) :
    D Γ g 144 := by
  obtain ⟨q,u,_⟩ := narrow _ t l
  obtain ⟨r,v,_⟩ := narrow _ q u
  obtain ⟨s,w,_⟩ := narrow _ r v
  obtain ⟨j,x,_⟩ := narrow _ s w
  obtain ⟨k,y,_⟩ := narrow _ j x
  exact (narrow _ k y).2.2

private theorem omegaPart {u : Fin n} (t : D Γ (rename (fun _ => u) Line.closedF) 144) :
    D Γ (rename (fun _ => u) Line.omegaF) 240 := by
  have b : depth (rename (fun _ => u) Line.closedF) ≤ 950 := by
    rw [depth_rename]
    decide +kernel
  rw [Line.closedF,Line.rename_and] at t b
  have k := (narrow _ t b).2.2
  have y : depth (rename (fun _ => u) Line.regionF) ≤ 950 := by
    rw [depth_rename]
    decide +kernel
  rw [Line.regionF,Line.rename_and,Line.rename_and,Line.rename_and] at k y
  obtain ⟨s,w,_⟩ := narrow _ k y
  obtain ⟨j,x,_⟩ := narrow _ s w
  exact (narrow _ j x).1

private theorem applyDomain {v : Fin n} (h : D Γ (andF (induct v) (domain v)) 24) :
    D Γ (rename Fin.elim0 labels) 4227 := by
  let R := andF (induct v) (domain v)
  have y : depth R ≤ 100 := of_decide_eq_true rfl
  have size : price R ≤ cap := by unfold price cap; omega
  have f : D (R :: Γ) R 0 := ax List.mem_cons_self
  have k := fromDomain (w:=v) (f.left size) (f.right size)
  have room : price (R.imp (rename (Fin.elim0 : Fin 0 → Fin n) labels)) ≤ cap := by
    rw [price,depth,depth_rename]
    have z := labelsDepth
    unfold cap
    omega
  exact (h.cut k).enlarge (max_le (max_le le_rfl room) le_rfl) (by decide)

private theorem fromOmega {u : Fin n} (a : D Γ (rename (fun _ => u) Line.omegaF) 240) :
    D Γ (rename Fin.elim0 labels) 4275 := by
  let M := andF (.mem (0 : Fin (n+1)) u.succ) (andF (induct 0) (domain 0))
  let Δ := M :: Γ.map (rename Fin.succ)
  have h : D Γ (ex M) 240 := by
    rw [Line.omegaF,Line.rename_ex,Line.rename_and,Line.rename_and] at a
    exact a
  have y : depth M ≤ 110 := of_decide_eq_true rfl
  have low : price M ≤ cap := by unfold price cap; omega
  have v : D Δ M 0 := ax List.mem_cons_self
  have g := applyDomain (v:=0) (v.right low)
  exact reduceLabels h g (by rw [price,depth_ex]; unfold cap; omega)

theorem bookAt {f : Fin 5 → Fin n} (h : D Γ (rename f Line.bookF) 0) :
    D Γ (rename Fin.elim0 labels) 4275 := by
  have b : depth (rename f Line.bookF) ≤ 950 := (depth_rename f _).le.trans Line.book_depth
  unfold Line.bookF at h b
  simp only [Line.rename_and] at h b
  have t := closedPart h b
  rw [Line.rename_comp] at t
  exact fromOmega (omegaPart (u:=f 1) t)

theorem fromBook (Ξ : List (HF.Formula 5)) :
    D (opened Ξ) (rename Fin.elim0 labels) 4275 :=
  bookAt (f:=Atomic.five (placement 1) (placement 2) (placement 3)
    (placement 4) (placement 5)) (frame Ξ).valid

end Q5Bounds.Frontend.SetProof.Row.Input
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowInputBook

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowInput
section



/-! # Unpacking a numerical proof line inside the decoder book

The two unpairings expose the header, tag and payload. Their graph
proofs supply the entire compiled equality. The last four witnesses
come from the book's own omega domain.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Input
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair Line.rename_comp
  Line.rename_number from Hub.ClassCost
open Children (D cap)
open Quantified (ax ap push)
open Recognize (triple safe carry)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {x y z w : Fin n} {p : HF.Formula n}

open DecoderArithmetic (Trace Build done Closed components unpair)
open Recognize (fields packet shape layout parts fieldsDepth whereAt)
open Prepared (telescope shiftSlots)

abbrev B := DecoderArithmetic.budget

private theorem shapeProof {i h k v b : Fin n} (refl : ∀ u, D Γ (.eq u u) d)
    (a : D Γ (pairF h b i) d) (c : D Γ (pairF k v b) d) :
    Build Γ (shape i h k v) cap (d+180) := by
  let ρ := layout i h k v
  have l : Trace Γ ρ cap d (.var 3) i := .var 3 (refl i)
  have r : Trace Γ ρ cap d (.pair (.var 2) (.pair (.var 1) (.var 0))) i :=
    .pair (.var 2 (refl h)) (.pair (.var 1 (refl k)) (.var 0 (refl v)) c) a
  exact l.equal r

private theorem limits (u : HF.Formula 17) (a : depth u ≤ 950) :
    price u ≤ cap ∧ price (telescope 10 7 u)+64 ≤ cap := by
  rw [price,price,Prepared.telescopeDepth]
  unfold cap
  omega

private theorem packetBlock : packet = telescope 10 7 fields := rfl

theorem pack {h k v j a b c t : Fin n} (ρ : Fin 10 → Fin n)
    (refl : ∀ u, D Γ (.eq u u) d)
    (nh : D Γ (number h) d) (nk : D Γ (number k) d) (nv : D Γ (number v) d)
    (l : D Γ (pairF h j (ρ 4)) d) (r : D Γ (pairF k v j) d)
    (base : D Γ (numeralF a 28) d) (step : D Γ (successor a b) d)
    (more : D Γ (triple (successor b c) (successor c t) (number t)) d) :
    D Γ (rename ρ packet) (d+360) := by
  let σ : Fin 17 → Fin n := Fin.cases t (Fin.cases c (Fin.cases b (Fin.cases a
    (Fin.cases v (Fin.cases k (Fin.cases h ρ))))))
  have proof : D Γ (rename σ fields) (d+276) := by
    have low : price (rename σ fields) ≤ cap := by
      rw [price,depth_rename]
      exact (limits fields fieldsDepth).1
    have p := (done nh).and ((done nk).and (done nv))
    have q := (shapeProof refl l r).and ((done base).and (done step))
    have m := p.and (q.and (done more))
    simp only [fields,triple,Line.rename_and,Line.rename_number,shape,
      Children.renameFormula,Line.rename_num] at low ⊢
    have z : σ ∘ layout 11 6 5 4 = layout (ρ 4) h k v := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            have a : i = 0 := Subsingleton.elim ..
            subst i
            rfl
    rw [z] at low ⊢
    exact (m low).enlarge le_rfl (by omega)
  have z := Prepared.closeBlock (r:=10) (m:=7) (u:=fields) (f:=σ) proof
    ((Nat.le_add_right _ _).trans (limits fields fieldsDepth).2)
  have eq : σ ∘ shiftSlots 10 7 = ρ := funext fun i => rfl
  rw [eq,← packetBlock,Nat.add_assoc] at z
  exact z

theorem room (ρ : Fin 10 → Fin n) :
    price (rename ρ packet)+64 ≤ cap := by
  rw [price,depth_rename,packetBlock]
  exact (limits fields fieldsDepth).2

structure PairRow (Γ : List (HF.Formula n)) (x y z : Fin n) : Prop where
  left : D Γ (number x) B
  right : D Γ (number y) B
  pair : D Γ (pairF x y z) B

variable {Δ : List (HF.Formula m)} {f : Fin n → Fin m}

theorem PairRow.map (a : PairRow Γ x y z) (i : Force.extend f Γ Δ) :
    PairRow Δ (f x) (f y) (f z) := by
  have t := carry i a.pair
  rw [Line.rename_pair] at t
  exact ⟨carry i a.left,carry i a.right,t⟩

open private DecoderArithmetic.eliminate DecoderArithmetic.componentSize
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticSplit

theorem split (ρ : Fin 10 → Fin n) (a : Closed Γ unpair) (h : D Γ (number z) B)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ {x y : Fin m},
      PairRow Δ x y (f z) → D Δ (rename (f ∘ ρ) packet) (B+d)) :
    D Γ (rename ρ packet) (B+(d+99)) := by
  have l := DecoderArithmetic.eliminate (u:=ex (ex (components 1 0 2))) a
    (by decide +kernel) h
  rw [Line.rename_ex,Line.rename_ex,components,Line.rename_and,Line.rename_number,
    Line.rename_and,Line.rename_number,Line.rename_pair] at l
  let g := shiftSlots n 2
  let u := components (1 : Fin (n+2)) 0 (g z)
  let Θ := u :: Γ.map (rename g)
  have i : Force.extend g Γ Θ := fun _ j => .tail _ (List.mem_map_of_mem j)
  have b : D Θ u 0 := ax List.mem_cons_self
  have s := DecoderArithmetic.componentSize (1 : Fin (n+2)) 0 (g z)
  have t : price u ≤ cap := by unfold price cap u; omega
  have v : price (andF (number 0) (pairF 1 0 (g z))) ≤ cap := by
    rw [components,depth_and] at s
    unfold price cap
    omega
  have row : PairRow Θ 1 0 (g z) := ⟨(b.left t).enlarge le_rfl (by decide),
    ((b.right t).left v).enlarge le_rfl (by decide),
    ((b.right t).right v).enlarge le_rfl (by decide)⟩
  have c : D Θ (rename g (rename ρ packet)) (B+d) := by
    rw [Line.rename_comp]
    exact use i row
  have q : D Γ (telescope n 2 u) (B+3) := l
  apply (Prepared.openBlock q c _ (room ρ)).enlarge le_rfl
  · omega
  · rw [price,Prepared.telescopeDepth]
    unfold cap u
    omega

private theorem closedMap {q : HF.Formula 0} (i : Force.extend f Γ Δ)
    (v : Order.closed n q ∈ Γ) : Order.closed m q ∈ Δ := by
  have h := i _ v
  rw [Order.closed,Line.rename_comp,show f ∘ Fin.elim0 = Fin.elim0
    from funext fun j => j.elim0] at h
  exact h

theorem openedAt (Ξ : List (HF.Formula 5)) :
    Force.extend (Children.up 5) Ξ (opened Ξ) := by
  intro q h
  have z : rename (Children.up 3) q ∈ other Ξ :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))))
  have t := Children.intoOpened (other Ξ) (Children.body Children.slots 2 1 0) _ z
  rw [Line.rename_comp] at t
  exact t

theorem liftEquality (i : Force.extend f Γ Δ) (e : Order.EqEnv Γ) : Order.EqEnv Δ :=
  ⟨closedMap i e.r,closedMap i e.s,closedMap i e.t,closedMap i e.m⟩

private theorem same (e : Order.EqEnv Γ) (t : D Γ (.eq x y) 0) (z : Fin n) :
    D Γ (Recognize.sameMembers x y z) 39 := by
  have v := Order.AtRank.refl (k:=cap) (by decide) e z
  have a := Order.AtRank.mem (by decide) e v t
  have b := Order.AtRank.mem (by decide) e v (Order.AtRank.symm (by decide) e t)
  exact a.andI b (of_decide_eq_true rfl)

theorem membership (e : Order.EqEnv Γ) : D Γ (Recognize.membershipLaw n) 53 := by
  let p := HF.Formula.eq (1 : Fin (n+2)) 0
  let Δ := p :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have h : D Δ p 0 := ax List.mem_cons_self
  have b := same (x:=2) (y:=1) (e.fresh.fresh.push p).fresh (h.subst Fin.succ) 0
  exact b.allI.impI.allI.allI.enlarge (of_decide_eq_true rfl) le_rfl

end Q5Bounds.Frontend.SetProof.Row.Input
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowInput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowInputPacket
section


/-! # Deriving three fields of the ordinary row from the internal unpairing law

The numeral witnesses come from the actual decoder book. Membership
transport and reflexivity use only the background equality laws.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Input
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair Line.rename_comp
  Line.rename_number from Hub.ClassCost
open Children (D cap)
open Quantified (ax ap push)
open Recognize (triple safe carry)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {x y z w : Fin n} {p : HF.Formula n}

open DecoderArithmetic (Closed unpair)
open Recognize (fields packet whereAt)
open Prepared (telescope shiftSlots)

private theorem withLabels {h k v j : Fin n} (ρ : Fin 10 → Fin n)
    (refl : D Γ (Quantified.reflexive n) 0) (a : Closed Γ labels)
    (outer : PairRow Γ h j (ρ 4)) (inner : PairRow Γ k v j) :
    D Γ (rename ρ packet) (B+555) := by
  let g := shiftSlots n 4
  let u := andF (andF (numeralF (3 : Fin (n+4)) 28) (successor 3 2))
    (triple (successor 2 1) (successor 1 0) (number 0))
  let Θ := u :: Γ.map (rename g)
  have i : Force.extend g Γ Θ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have p : D Γ (telescope n 4 u) B := by
    unfold Closed labels at a
    simp only [telescope,Line.rename_ex,ladder,Line.rename_and,Line.rename_num] at a
    exact a
  have s : D Θ u 0 := ax List.mem_cons_self
  have prior : depth (andF (numeralF (3 : Fin (n+4)) 28) (successor 3 2)) ≤ 900 := by
    have low := Recognize.numeralSize (i:=28) (by decide) (3 : Fin (n+4))
    have st : depth (successor (3 : Fin (n+4)) 2) ≤ 8 := of_decide_eq_true rfl
    rw [depth_and]
    omega
  have lim : depth u ≤ 950 := by
    have x : depth (triple (successor (2 : Fin (n+4)) 1) (successor 1 0) (number 0)) ≤ 100 :=
      of_decide_eq_true rfl
    unfold u
    rw [depth_and]
    omega
  have low : price u ≤ cap := by unfold price cap; omega
  have l := s.left low
  have t := s.right low
  have innerLow : price (andF (numeralF (3 : Fin (n+4)) 28) (successor 3 2)) ≤ cap :=
    by unfold price cap; omega
  have r : D Θ (Quantified.reflexive (n+4)) 0 := carry i refl
  have f : ∀ x, D Θ (.eq x x) B :=
    fun x => (r.allE x).enlarge (of_decide_eq_true rfl) (by decide)
  have b := outer.map i
  have c := inner.map i
  have w : D Θ (rename g (rename ρ packet)) (B+360) := by
    rw [Line.rename_comp]
    exact pack (g ∘ ρ) (a:=3) (b:=2) (c:=1) (t:=0) f
      b.left c.left c.right b.pair c.pair
      ((l.left innerLow).enlarge le_rfl (by decide))
      ((l.right innerLow).enlarge le_rfl (by decide))
      (t.enlarge le_rfl (by decide))
  have lim' : price (telescope n 4 u)+64 ≤ cap := by
    rw [price,Prepared.telescopeDepth]
    unfold cap
    omega
  exact (Prepared.openBlock p w lim' (room ρ)).enlarge
    le_rfl (by decide)

open private DecoderArithmetic.Closed.map from Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticSplit
open private renameId from Hub.CodeSetBlock

theorem unpack {Ξ : List (HF.Formula 5)} (a : Closed (opened Ξ) unpair)
    (r : D (opened Ξ) (Quantified.reflexive 10) 0) :
    D (opened Ξ) packet (B+753) := by
  have l : Closed (opened Ξ) labels := (fromBook Ξ).enlarge le_rfl (by decide)
  have num : D (opened Ξ) (number 4) B := (numeric Ξ).1.enlarge le_rfl (by decide)
  rw [← renameId packet]
  apply split (d:=654) id a num
  intro m₁ Δ₁ f₁ i₁ h j outer
  apply split (d:=555) _ (DecoderArithmetic.Closed.map a i₁) outer.right
  intro m₂ Δ₂ f₂ i₂ k v inner
  have refl : D Δ₂ (Quantified.reflexive m₂) 0 := carry i₂ (carry i₁ r)
  exact withLabels (f₂ ∘ (f₁ ∘ id)) refl (DecoderArithmetic.Closed.map (DecoderArithmetic.Closed.map l i₁) i₂)
    (outer.map i₂) inner

variable {Ξ : List (HF.Formula 5)}

theorem fromArithmetic (e : Order.EqEnv Ξ) (h : Closed (opened Ξ) unpair) :
    D (opened Ξ) packet Recognize.budget ∧
    D (whereAt Ξ) (Quantified.reflexive 17) Recognize.budget ∧
    D (whereAt Ξ) (Recognize.membershipLaw 17) Recognize.budget := by
  have a := liftEquality (openedAt Ξ) e
  have b := liftEquality (Recognize.into (opened Ξ) 7 fields) a
  have s : D (opened Ξ) (Quantified.reflexive 10) 0 := ax a.r
  have r : D (whereAt Ξ) (Quantified.reflexive 17) 0 := ax b.r
  exact ⟨(unpack h s).enlarge le_rfl (by decide),r.enlarge le_rfl (Nat.zero_le _),
    (membership b).enlarge le_rfl (by decide)⟩

end Q5Bounds.Frontend.SetProof.Row.Input
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowInputPacket

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowInputStep
section



/-! # The progress row uses the same unpairing successor as the parser

The background need only contain the set laws and the Separation instance
for representability. The book supplies an inductive set. Discharge that
temporary assumption at height 288 when importing the arithmetic proof
into the opened row.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Input
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair Line.rename_comp
  Line.rename_number from Hub.ClassCost
open Children (D cap)
open Quantified (ax ap push)
open Recognize (triple safe carry)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {x y z w : Fin n} {p : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open DecoderArithmetic (Closed unpair)
open DecoderArithmetic.Unpair (separation nextF byInduction firstFromSets)
open Recognize (fields packet whereAt)
open private Line.book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open private Line.omegaF from Hub.ClassCost

open AddAdvance (induct)

private theorem seedAt {u : Fin n} (a : D Γ (rename (fun _ => u) Line.omegaF) 240) :
    D Γ (Order.closed n NumberSetup.seed) 288 := by
  let M := andF (.mem (0 : Fin (n+1)) u.succ) (andF (induct 0) (domain 0))
  let Δ := M :: Γ.map (rename Fin.succ)
  have h : D Γ (ex M) 240 := by
    rw [Line.omegaF,Line.rename_ex,Line.rename_and,Line.rename_and] at a
    exact a
  have y : depth M ≤ 110 := of_decide_eq_true rfl
  have low : price M ≤ cap := by unfold price cap; omega
  have v : D Δ M 0 := ax List.mem_cons_self
  have s : D Δ (induct 0) 48 := (v.right low).left (of_decide_eq_true rfl)
  have t : D Δ (rename Fin.succ (ex (induct 0))) 60 :=
    s.exFresh (of_decide_eq_true rfl)
  have l : D Γ (ex (induct 0)) 288 :=
    h.exE t (by rw [price,depth_ex]; unfold cap; omega) (of_decide_eq_true rfl)
  exact l

theorem seedFromBook {f : Fin 5 → Fin n} (h : D Γ (rename f Line.bookF) 0) :
    D Γ (Order.closed n NumberSetup.seed) 288 := by
  have b : depth (rename f Line.bookF) ≤ 950 := (depth_rename f _).le.trans Line.book_depth
  unfold Line.bookF at h b
  simp only [Line.rename_and] at h b
  have t := closedPart h b
  rw [Line.rename_comp] at t
  exact seedAt (omegaPart (u:=f 1) t)

variable {Ξ : List (HF.Formula 5)}

def augmented (Ξ : List (HF.Formula 5)) := Order.closed 5 NumberSetup.seed :: Ξ

private theorem liftClosed {v : HF.Formula 0} (f : Fin n → Fin m) :
    rename f (Order.closed n v) = Order.closed m v := by
  rw [Order.closed,Line.rename_comp,show f ∘ Fin.elim0 = Fin.elim0
    from funext fun i => i.elim0]
  rfl

theorem openArithmetic (u : HF.Formula 0) (a : AddSeed.Pf (augmented Ξ) (Order.closed 5 u) d) :
    D (opened Ξ) (Order.closed 10 u) (288+d) := by
  rw [← liftClosed (n:=5) (Children.up 5)]
  apply a.supply (by decide)
  intro p i
  rcases List.mem_cons.mp i with rfl | h
  · rw [liftClosed]
    exact seedFromBook (f:=Atomic.five (placement 1) (placement 2) (placement 3)
      (placement 4) (placement 5)) (frame Ξ).valid
  exact (ax (openedAt Ξ _ h)).enlarge le_rfl (Nat.zero_le _)

theorem unpairAt (E : AddSeed.Env Ξ) (s : Order.closed 5 separation ∈ Ξ)
    (a : AddSeed.Pf (augmented Ξ) (Order.closed 5 nextF) (2^224)) :
    Closed (opened Ξ) unpair := by
  have b := firstFromSets (E.push (Order.closed 5 NumberSetup.seed))
  have z := byInduction (Γ:=augmented Ξ) (d:=2^224) List.mem_cons_self (.tail _ s)
    (AddSeed.pad b (by decide)) a
  exact (openArithmetic unpair z).enlarge le_rfl (by decide)

theorem fromStep (E : AddSeed.Env Ξ) (s : Order.closed 5 separation ∈ Ξ)
    (a : AddSeed.Pf (augmented Ξ) (Order.closed 5 nextF) (2^224)) :
    D (opened Ξ) packet Recognize.budget ∧
    D (whereAt Ξ) (Quantified.reflexive 17) Recognize.budget ∧
    D (whereAt Ξ) (Recognize.membershipLaw 17) Recognize.budget :=
  fromArithmetic E.toEqEnv (unpairAt E s a)

end Q5Bounds.Frontend.SetProof.Row.Input
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowInputStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowInputLeft
section



/-! # The row packet from the parser's arithmetic

The same thirteen closed tests can be used at either arity. On the row
the initial inductive set is derived from the book. The remaining
arithmetic deduction is the successor equation in the left factor.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Input
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open DecoderArithmetic
open GraphKit (depth depth_rename)
open Recognize (packet whereAt)


variable {n : Nat} {Ξ : List (HF.Formula 5)} {Ω Λ : List (HF.Formula 1)}

def sentences : List (HF.Formula 0) :=
  [Order.eqRefl, Order.eqSymm, Order.eqTrans, Order.eqMem, GroundMatrix.Equality.extF,
    PureZFCore.sentence .pairing, AddAdvance.noCycle, AddAdvance.patchF,
    Values.sep (Values.pred symbols.add), Values.sep (Values.pred symbols.mul),
    Values.sep (Unpair.before 1 0), Values.sep (Unpair.after 1 0), Unpair.separation]

def arithmetic (n : Nat) := sentences.map (Order.closed n)

theorem arithmeticDepth (n : Nat) : ∀ p ∈ arithmetic n, depth p ≤ 2^246 := by
  intro p i
  obtain ⟨q,j,rfl⟩ := List.mem_map.mp i
  rw [Order.closed,depth_rename]
  have h : ∀ z ∈ sentences, depth z ≤ 2^246 := by
    simp only [sentences,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true]
    decide +kernel
  exact h _ j

theorem rowData (i : ∀ p ∈ arithmetic 5, p ∈ Ξ) :
    AddSeed.Env Ξ ∧ Order.closed 5 Unpair.separation ∈ Ξ ∧
    Values.Data (augmented Ξ) ∧ Unpair.Comparisons (augmented Ξ) := by
  simp only [arithmetic,sentences,List.map_cons,List.map_nil,List.forall_mem_cons,
    List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true] at i
  obtain ⟨r,s,t,m,e,p,b,u,a,q,x,y,j⟩ := i
  have E : AddSeed.Env Ξ := ⟨⟨r,s,t,m⟩,e,p⟩
  have B : AddAdvance.Basis Ξ := ⟨E,b,u⟩
  exact ⟨E,j,⟨B.push _,List.mem_cons_self,.tail _ a,.tail _ q⟩,⟨.tail _ x,.tail _ y⟩⟩

theorem fromLeft (i : ∀ p ∈ arithmetic 5, p ∈ Ξ) (L : Unpair.Left (augmented Ξ)) :
    Children.D (opened Ξ) packet Recognize.budget ∧
    Children.D (whereAt Ξ) (Quantified.reflexive 17) Recognize.budget ∧
    Children.D (whereAt Ξ) (Recognize.membershipLaw 17) Recognize.budget := by
  obtain ⟨E,j,A,C⟩ := rowData i
  exact fromStep E j (Unpair.next A C L)

end Q5Bounds.Frontend.SetProof.Row.Input
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowInputLeft

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowInputOrder
section


/-! # Numerical trichotomy for the row tag

The induction index need not be numerical. In the third successor case
use the comparison lemma at the fixed numerical argument instead.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Input
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open DecoderArithmetic.Unpair (Comparisons before splitAt left right)
open private Unpair.beforeStart Unpair.beforeStep from Hub.CodeDecoderReachOpen
open GraphKit (depth)
open Recognize (compareAt comparison whereAt)
open AddSeed
open SetArithmetic (rename)
open private Line.rename_number from Hub.ClassCost
variable {n d : Nat} {Γ : List (HF.Formula n)} {a i j : Fin n}

def orderSep := Values.sep (compareAt 1 0)

private theorem reverseBefore (E : Env Γ) (b : Pf Γ (before i a) d) :
    Pf Γ (compareAt a i) (max d 20+24) := by
  let p := HF.Formula.mem i a
  let q := HF.Formula.eq i a
  have t : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have e : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have x : Pf (p :: Γ) (compareAt a i) 4 :=
    right (right t (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have y : Pf (q :: Γ) (compareAt a i) 20 :=
    right (left ((E.push q).symm e) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact splitAt b x y (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem initialOrder (A : Values.Data Γ) (C : Comparisons Γ)
    (na : Pf Γ (number a) 512) (e : Pf Γ (empty i) 24) :
    Pf Γ (compareAt a i) 3072 := by
  have c : Values.Cases Γ (before 1 0) i 320 := by
    refine ⟨by decide +kernel,?_,?_⟩
    · intro m Δ f k u z
      exact Unpair.beforeStart (A.map k).basis.env (Values.carry k e) z
    intro m Δ f k u v s h
    exact Unpair.beforeStep (a:=f i) s h
  have t : Pf Γ (before i a) 1016 := c.induct A.seed C.empty na
  exact pad (reverseBefore A.basis.env t) (by decide)

private theorem advanceOrder (A : Values.Data Γ) (C : Comparisons Γ)
    (na : Pf Γ (number a) 512) (s : Pf Γ (successor i j) 24)
    (h : Pf Γ (compareAt a i) 51) : Pf Γ (compareAt a j) 3072 := by
  let p := HF.Formula.mem a i
  let q := HF.Formula.eq a i
  let r := HF.Formula.mem i a
  let v := orF q r
  have run {Δ : List (HF.Formula n)} (inc : ∀ u ∈ Γ, u ∈ Δ)
      (b : Pf Δ (before a i) 51) : Pf Δ (compareAt a j) 320 := by
      have u := ap ((AddAdvance.successorTest (pad s (by decide)) a).2.weaken inc) b
      exact pad (left (q:=orF (.eq a j) (.mem j a)) u
        (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)
  have f : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have g : Pf (q :: v :: Γ) q 0 := get List.mem_cons_self
  have x := run (Δ:=p :: Γ) (fun _ h => .tail _ h)
    (pad (left (q:=q) f (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide))
  have y := run (Δ:=q :: v :: Γ) (fun _ h => .tail _ (.tail _ h))
    (pad (right (p:=p) g (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide))
  have k := Force.comp (Force.addContext Γ v) (Force.addContext _ r)
  have z := Unpair.successorBelow (A.map k) (C.map k) (extra r (extra v s))
    (extra r (extra v na)) (get List.mem_cons_self)
  have o := reverseBefore (A.map k).basis.env z
  have t : Pf (v :: Γ) v 0 := get List.mem_cons_self
  have l := splitAt t y o (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (splitAt h x l (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

private theorem compare (A : Values.Data Γ) (C : Comparisons Γ)
    (u : Order.closed n orderSep ∈ Γ) (na : Pf Γ (number a) 512) (ni : Pf Γ (number i) 512) :
    Pf Γ (compareAt a i) 3768 := by
  have c : Values.Cases Γ (compareAt 1 0) a 3072 := by
    refine ⟨by decide +kernel,?_,?_⟩
    · intro m Δ f k x z
      exact initialOrder (a:=f a) (i:=x) (A.map k) (C.map k) (Values.num k na) z
    intro m Δ f k x y s h
    exact advanceOrder (a:=f a) (A.map k) (C.map k) (Values.num k na) s h
  exact c.induct A.seed u ni

theorem trichotomy (A : Values.Data Γ) (C : Comparisons Γ)
    (u : Order.closed n orderSep ∈ Γ) : Pf Γ (comparison n) 3800 := by
  let Δ := number (0 : Fin (n+1)) :: Γ.map (rename Fin.succ)
  let Θ := number (0 : Fin (n+2)) :: Δ.map (rename Fin.succ)
  have b := Force.comp (Values.bind Γ (number 0)) (Values.bind Δ (number 0))
  have a : Pf Δ (number 0) 512 := get List.mem_cons_self
  have x := Values.num (Values.bind Δ (number 0)) a
  have y : Pf Θ (number 0) 512 := get List.mem_cons_self
  have z := compare (A.map b) (C.map b) (Values.closedMap b u) x y
  apply z.impI.allI.impI.allI.enlarge _ (by decide)
  have sm (x y : Fin (n+2)) : depth (compareAt x y) = 3 := rfl
  simp only [price,depth,AddAdvance.numDepth,sm]
  decide +kernel

private theorem comparisonMap {m : Nat} (f : Fin n → Fin m) :
    rename f (comparison n) = comparison m := by
  simp only [comparison,rename,Line.rename_number]
  rfl

theorem order {Ξ : List (HF.Formula 5)} (i : ∀ p ∈ arithmetic 5, p ∈ Ξ)
    (u : Order.closed 5 orderSep ∈ Ξ) :
    Children.D (whereAt Ξ) (comparison 17) Recognize.budget := by
  obtain ⟨_,_,A,C⟩ := rowData i
  have z := trichotomy A C (.tail _ u)
  have k : Pf (augmented Ξ) (Order.closed 5 (comparison 0)) 3800 := by
    rw [Order.closed,comparisonMap]
    exact z
  have h := openArithmetic (Ξ:=Ξ) (comparison 0) k
  rw [Order.closed,comparisonMap] at h
  have g := Recognize.carry (Recognize.into (opened Ξ) 7 Recognize.fields) h
  rw [comparisonMap] at g
  exact g.enlarge le_rfl (by decide)

open Source.Forcing.Arithmetic.Test (numeralF)
open Children (bindSlots)
open Recognize

structure Remaining (Ξ : List (HF.Formula 5)) : Prop where
  reject : Children.D (whereAt Ξ) overflow Recognize.budget
  mp : Children.D (.eq 5 3 :: whereAt Ξ) (twoChildren site 10 9 7) Recognize.budget
  generalize : Children.D (.eq 5 2 :: whereAt Ξ) (oneChild site 10 9 8 7) Recognize.budget
  weaken : Children.D (.eq 5 1 :: whereAt Ξ) (oneChild site 10 9 8 7) Recognize.budget
  substitute : Children.D (.eq 5 0 :: whereAt Ξ) (oneChild site 10 9 8 7) Recognize.budget
  prop : ∀ i : Nat, i < 20 →
    Children.D (numeralF 5 i :: whereAt Ξ)
      (move (Propositional.test Propositional.Layout.canonical i)) Recognize.budget
  quant : ∀ i : Nat, i < 7 →
    Children.D (numeralF 5 (20+i) :: whereAt Ξ)
      (move (bindSlots 8 (Quantified.matrix i))) Recognize.budget

theorem shared {Ξ : List (HF.Formula 5)}
    (i : ∀ p ∈ Order.closed 5 orderSep :: arithmetic 5, p ∈ Ξ)
    (L : DecoderArithmetic.Unpair.Left (augmented Ξ)) (r : Remaining Ξ) : Shared Ξ := by
  have a : ∀ p ∈ arithmetic 5, p ∈ Ξ := fun p h => i p (.tail _ h)
  obtain ⟨u,s,m⟩ := fromLeft a L
  exact ⟨⟨u,order a (i _ List.mem_cons_self),s,r.reject,r.mp,r.generalize,
    r.weaken,r.substitute⟩,m,r.prop,r.quant⟩

end Q5Bounds.Frontend.SetProof.Row.Input
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowInputOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowInputCombined
section



/-! # Reducing the shared row to additive interchange and the remaining tests

Add two Separation instances to the arithmetic fragment. One compares
iteration histories and the other keeps the two products in the same
induction. The book supplies the inductive set in both uses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Input
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open DecoderArithmetic
open GroundMatrix.Terms
open GraphKit (depth depth_rename)


variable {Ξ : List (HF.Formula 5)}

def combined (n : Nat) :=
  Order.closed n (Values.sep (Unpair.LeftProof.point 1 0)) ::
  Order.closed n (RawSeparate.sepF Iteration.P) ::
  Order.closed n orderSep :: arithmetic n

theorem combinedDepth (n : Nat) : ∀ p ∈ combined n, depth p ≤ 2^246 := by
  intro p h
  rcases List.mem_cons.mp h with rfl | h
  · rw [Order.closed,depth_rename]
    decide +kernel
  rcases List.mem_cons.mp h with rfl | h
  · rw [Order.closed,depth_rename]
    decide +kernel
  rcases List.mem_cons.mp h with rfl | h
  · rw [Order.closed,depth_rename]
    decide +kernel
  exact arithmeticDepth n p h

/-- The interchange rule can also be supplied at the one-slot arity on
the very same fragment, with the seed as a temporary hypothesis. -/
theorem useExchange (i : ∀ p ∈ combined 5, p ∈ Ξ)
    (X : Unpair.LeftProof.Exchange (Order.closed 1 NumberSetup.seed :: combined 1)) :
    Unpair.LeftProof.Exchange (augmented Ξ) := by
  apply Unpair.LeftProof.Exchange.map X (f:=fun _ => 0)
  intro p h
  rcases List.mem_cons.mp h with rfl | h
  · rw [liftClosed]
    exact List.mem_cons_self
  apply List.mem_cons_of_mem
  apply i
  rcases List.mem_cons.mp h with rfl | h
  · rw [liftClosed]
    exact List.mem_cons_self
  rcases List.mem_cons.mp h with rfl | h
  · rw [liftClosed]
    exact .tail _ List.mem_cons_self
  rcases List.mem_cons.mp h with rfl | h
  · rw [liftClosed]
    exact .tail _ (.tail _ List.mem_cons_self)
  obtain ⟨q,k,rfl⟩ := List.mem_map.mp h
  rw [liftClosed]
  exact .tail _ (.tail _ (.tail _ (List.mem_map_of_mem k)))

theorem fromExchange (i : ∀ p ∈ combined 5, p ∈ Ξ)
    (X : Unpair.LeftProof.Exchange (augmented Ξ)) (r : Remaining Ξ) : Shared Ξ := by
  have j : ∀ p ∈ Order.closed 5 orderSep :: arithmetic 5, p ∈ Ξ :=
    fun p h => i p (.tail _ (.tail _ h))
  obtain ⟨_,_,A,_⟩ := rowData (Ξ:=Ξ) (fun p h => j p (.tail _ h))
  have ind : Unpair.LeftProof.Ind (augmented Ξ) := .tail _ (i _ List.mem_cons_self)
  have cmp : Unpair.LeftProof.Compare (augmented Ξ) :=
    .tail _ (i _ (.tail _ List.mem_cons_self))
  exact shared j (Unpair.LeftProof.derive A X ind cmp) r

theorem combine (X : Unpair.LeftProof.Exchange (augmented (combined 5)))
    (r : Remaining (combined 5)) : Shared (combined 5) :=
  fromExchange (fun _ h => h) X r

end Q5Bounds.Frontend.SetProof.Row.Input
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowInputCombined

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchRowFacts
section



/-! # Reuse the numerical comparison laws at the actual verifier row

Eight of the sixteen closed row hypotheses are available without any
additional forcing inputs. The remaining eight are Separation instances.
The condition used below is the one projected from the proof row. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Input
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic Force DecoderArithmetic CodeInduction
open Search.Reflection Search.Reflection.Operation
open private Force.trRename from Hub.CodeSiteTagRank
variable {Ω : List (HF.Formula 1)}

def separations : List (HF.Formula 0) :=
  [Values.sep (Unpair.LeftProof.point 1 0),RawSeparate.sepF Iteration.P,orderSep,
   Values.sep (Values.pred symbols.add), Values.sep (Values.pred symbols.mul),
   Values.sep (Unpair.before 1 0), Values.sep (Unpair.after 1 0), Unpair.separation]

def known : List (HF.Formula 0) :=
  [Order.eqRefl, Order.eqSymm, Order.eqTrans, Order.eqMem, GroundMatrix.Equality.extF,
   PureZFCore.sentence .pairing, AddAdvance.noCycle, AddAdvance.patchF]

theorem splitCombined {u : HF.Formula 5} (i : u ∈ combined 5) :
    ∃ q ∈ known ++ separations, u = Order.closed 5 q := by
  have j : u ∈ ((separations.take 3 ++ sentences).map (Order.closed 5)) := i
  obtain ⟨q,k,rfl⟩ := List.mem_map.mp j
  refine ⟨q,?_,rfl⟩
  rcases List.mem_append.mp k with a | b
  · exact List.mem_append_right _ (List.mem_of_mem_take a)
  · have k' : q ∈ known ++ separations.drop 3 := b
    rcases List.mem_append.mp k' with g | g
    · exact List.mem_append_left _ g
    · exact List.mem_append_right _ (List.mem_of_mem_drop g)

abbrev contextAt (Ω : List (HF.Formula 1)) := common ++ raised (Operation.theory Ω)

theorem reuse (h : Forward.Fixed (site Ω) progressSite) :
    ∀ q ∈ known, Pf (contextAt Ω) (tr progressSite 0 Fin.elim0 q) (2^253) := by
  let Δ := Prepare.site :: contextAt Ω
  have i : Force.extend id (site Ω) Δ := by
    apply Atoms.EqLogic.keep
    intro u hu
    rcases List.mem_cons.mp hu with rfl | b
    · exact List.mem_cons_self
    · exact .tail _ (List.mem_append_right _ b)
  obtain ⟨a,v,_⟩ := progressData (Operation.theory Ω)
  have v' : Pf Δ (Force.valid progressSite 0) T := Order.extra _ v
  have c := (setupNumbers (checks Ω)).map i
  have laws := ForcedUnique.equalities c.data c.closed v' (h:=72*T) (by decide)
  intro q j
  have z : Pf Δ (tr progressSite 0 Fin.elim0 q) (72*T) := by
    simp only [known,List.mem_cons,List.not_mem_nil,or_false] at j
    rcases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact laws.refl
    · exact laws.symm
    · exact laws.trans
    · exact laws.mem
    · exact laws.ext
    · exact h.pair i v'
    · exact h.cycle i v'
    · exact h.patch i v'
  exact pad (z.inlineProof a) (by decide)

def Separated (Ω : List (HF.Formula 1)) : Prop :=
  ∀ q ∈ separations, Pf (contextAt Ω) (tr progressSite 0 Fin.elim0 q) (2^253)

theorem forcedCombined (h : Forward.Fixed (site Ω) progressSite) (s : Separated Ω) :
    ∀ u ∈ combined 5, Pf (contextAt Ω) (tr progressSite 0 progressSlots u) (2^253) := by
  intro u i
  obtain ⟨q,j,rfl⟩ := splitCombined i
  rw [Order.closed,Force.trRename,show progressSlots ∘ Fin.elim0 = Fin.elim0 from
    funext fun i => i.elim0]
  exact List.mem_append.mp j |>.elim (reuse h q) (s q)

end Q5Bounds.Frontend.SetProof.Row.Input
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchRowFacts

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowExchange
section



/-! # Shared proof rows after both addition inductions

The old theory is extended by the two Separation instances used
for left-successor addition and for interchange. Both have ground
deductions. Their translations at the progress site are exposed
together with the other eight Separation tests.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Input
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction DecoderArithmetic
open GraphKit (depth depth_rename)
open Search.Reflection Search.Reflection.Operation
open private Force.trRename from Hub.CodeSiteTagRank

variable {Ξ : List (HF.Formula 5)} {Ω : List (HF.Formula 1)}

def exchangeTheory (n : Nat) :=
  Order.closed n (Values.sep (Unpair.Interchange.point 1 0)) ::
  Order.closed n (Values.sep (Unpair.LeftProof.addPoint 1 0)) :: combined n

theorem exchangeDepth (n : Nat) : ∀ p ∈ exchangeTheory n, depth p ≤ 2^246 := by
  intro p h
  rcases List.mem_cons.mp h with rfl | h
  · rw [Order.closed,depth_rename]
    decide +kernel
  rcases List.mem_cons.mp h with rfl | h
  · rw [Order.closed,depth_rename]
    decide +kernel
  exact combinedDepth n p h

theorem exchange (i : ∀ p ∈ exchangeTheory 5, p ∈ Ξ) :
    Unpair.LeftProof.Exchange (augmented Ξ) := by
  have j : ∀ p ∈ combined 5, p ∈ Ξ := fun p h => i p (.tail _ (.tail _ h))
  have a : ∀ p ∈ arithmetic 5, p ∈ Ξ :=
    fun p h => j p (.tail _ (.tail _ (.tail _ h)))
  obtain ⟨_,_,A,_⟩ := rowData a
  have c : Unpair.LeftProof.Compare (augmented Ξ) :=
    .tail _ (j _ (.tail _ List.mem_cons_self))
  have l : Unpair.LeftProof.AddInd (augmented Ξ) :=
    .tail _ (i _ (.tail _ List.mem_cons_self))
  have e : Unpair.Interchange.Ind (augmented Ξ) := .tail _ (i _ List.mem_cons_self)
  intro m Δ f k x b y z t u v w sx sy p q r
  exact Unpair.Interchange.derive A c l e k sx sy p q r

theorem fromArithmeticLaws (i : ∀ p ∈ exchangeTheory 5, p ∈ Ξ)
    (r : Remaining Ξ) : Shared Ξ :=
  fromExchange (fun p h => i p (.tail _ (.tail _ h))) (exchange i) r

theorem atExchange (r : Remaining (exchangeTheory 5)) : Shared (exchangeTheory 5) :=
  fromArithmeticLaws (fun _ h => h) r

def exchangeSeparations : List (HF.Formula 0) :=
  Values.sep (Unpair.Interchange.point 1 0) ::
  Values.sep (Unpair.LeftProof.addPoint 1 0) :: separations

def ExchangeSeparated (Ω : List (HF.Formula 1)) : Prop :=
  ∀ q ∈ exchangeSeparations, Force.Pf (contextAt Ω)
    (Force.tr Force.progressSite 0 Fin.elim0 q) (2^253)

theorem forcedExchange (h : Forward.Fixed (site Ω) Force.progressSite)
    (s : ExchangeSeparated Ω) : ∀ u ∈ exchangeTheory 5, Force.Pf (contextAt Ω)
      (Force.tr Force.progressSite 0 Force.progressSlots u) (2^253) := by
  have a {q : HF.Formula 0} (j : q ∈ exchangeSeparations) :
      Force.Pf (contextAt Ω) (Force.tr Force.progressSite 0 Force.progressSlots
        (Order.closed 5 q)) (2^253) := by
    rw [Order.closed,Force.trRename,show Force.progressSlots ∘ Fin.elim0 = Fin.elim0 from
      funext fun i => i.elim0]
    exact s q j
  intro u i
  rcases List.mem_cons.mp i with rfl | i
  · exact a List.mem_cons_self
  rcases List.mem_cons.mp i with rfl | i
  · exact a (.tail _ List.mem_cons_self)
  exact forcedCombined h (fun q j => s q (.tail _ (.tail _ j))) u i

end Q5Bounds.Frontend.SetProof.Row.Input
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowExchange

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowRejectMap
section


/-! # Monotone subformula replacements in the ordinary row calculus

Use the final depth bound to pay for all intermediate formulas, even
when the local matrix sits under several bounded quantifiers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Children (D cap)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q r : HF.Formula n}

structure Lift (p q : HF.Formula n) (d : Nat) : Prop where
  mono : depth p ≤ depth q
  run (Γ : List (HF.Formula n)) : depth q ≤ 2^245 → D (p :: Γ) q d

namespace Lift

private theorem ax (i : p ∈ Γ) : D Γ p 0 := (Deriv.hyp i).enlarge (Nat.zero_le _) le_rfl

private theorem ap (u : D Γ (p.imp q) d) (v : D Γ p e) : D Γ q (max d e+1) :=
  (u.mp v).enlarge (max_le le_rfl le_rfl) le_rfl

private theorem room (h : depth p ≤ 2^245) : price p ≤ cap := by
  unfold price cap
  omega

theorem use (a : Lift p q d) (u : D Γ p e) (hq : depth q ≤ 2^245) :
    D Γ q (e+d) := (a.run Γ hq).inlineProof u

theorem chain (a : Lift p q d) (b : Lift q r e) : Lift p r (d+e) :=
  ⟨a.mono.trans b.mono,fun Γ h => b.use (a.run Γ (b.mono.trans h)) h⟩

theorem reindex (a : Lift p q d) (f : Fin n → Fin m) :
    Lift (rename f p) (rename f q) d := by
  refine ⟨by rw [depth_rename,depth_rename]; exact a.mono,?_⟩
  intro Γ h
  rw [depth_rename] at h
  apply ((a.run [] h).subst f).weaken
  intro v hv
  obtain rfl := List.mem_singleton.mp hv
  exact List.mem_cons_self

private theorem depthOr (p q : HF.Formula n) :
    depth (orF p q) = max (depth p + 1) (depth q) + 1 := by
  change depth (.imp (.imp p .bot) q) = _
  simp only [depth,Nat.max_zero]

theorem left (p q : HF.Formula n) : Lift p (orF p q) 13 := by
  refine ⟨by rw [depthOr]; omega,?_⟩
  intro Γ h
  rw [depthOr] at h
  let no := p.imp .bot
  have l : D (no :: p :: Γ) no 0 := ax List.mem_cons_self
  have v : D (no :: p :: Γ) p 0 := ax (.tail _ List.mem_cons_self)
  have t : D (q.imp .bot :: no :: p :: Γ) .bot 1 :=
    (ap l v).weaken fun _ i => .tail _ i
  apply t.impI.classical.impI.enlarge _ le_rfl
  simp only [no,price,depth,cap]
  omega

theorem right (p q : HF.Formula n) : Lift q (orF p q) 2 := by
  refine ⟨by rw [depthOr]; omega,?_⟩
  intro Γ h
  have v : D (p.imp .bot :: q :: Γ) q 0 := ax (.tail _ List.mem_cons_self)
  exact v.impI.enlarge (max_le le_rfl (room h)) le_rfl

theorem arrow (a : Lift p q d) (r : HF.Formula n) :
    Lift (r.imp p) (r.imp q) (d+3) := by
  have b := a.mono
  refine ⟨by simp only [depth]; omega,?_⟩
  intro Γ h
  have f : D (r :: r.imp p :: Γ) (r.imp p) 0 := ax (.tail _ List.mem_cons_self)
  have t := a.use (ap f (ax List.mem_cons_self)) (by rw [depth] at h; omega)
  exact t.impI.enlarge (max_le le_rfl (room h)) (by omega)

theorem andL (a : Lift p q d) (r : HF.Formula n) :
    Lift (andF p r) (andF q r) (d+48) := by
  have b := a.mono
  refine ⟨by simp only [depth_and]; omega,?_⟩
  intro Γ h
  have f : D (andF p r :: Γ) (andF p r) 0 := ax List.mem_cons_self
  have c : price (andF p r) ≤ cap := room (by rw [depth_and] at h ⊢; omega)
  have t := a.use (f.left c) (by rw [depth_and] at h; omega)
  exact (t.andI (f.right c) (room h)).enlarge le_rfl (by omega)

theorem andR (a : Lift p q d) (r : HF.Formula n) :
    Lift (andF r p) (andF r q) (d+48) := by
  have b := a.mono
  refine ⟨by simp only [depth_and]; omega,?_⟩
  intro Γ h
  have f : D (andF r p :: Γ) (andF r p) 0 := ax List.mem_cons_self
  have c : price (andF r p) ≤ cap := room (by rw [depth_and] at h ⊢; omega)
  have t := a.use (f.right c) (by rw [depth_and] at h; omega)
  exact ((f.left c).andI t (room h)).enlarge le_rfl (by omega)

theorem orL (a : Lift p q d) (r : HF.Formula n) :
    Lift (orF p r) (orF q r) (d+6) := by
  have b := a.mono
  refine ⟨by simp only [depthOr]; omega,?_⟩
  intro Γ h
  have h' := h
  rw [depthOr] at h'
  let Δ := q.imp .bot :: orF p r :: Γ
  have f : D Δ ((p.imp .bot).imp r) 0 := ax (.tail _ List.mem_cons_self)
  have t : D (p :: Δ) (q.imp .bot) 0 := ax (.tail _ List.mem_cons_self)
  have u := (ap t (a.run Δ (by omega))).impI
  apply (f.mp u).impI.enlarge _ (by omega)
  simp only [price,depth,cap]
  omega

variable {x y : HF.Formula (n+1)}

theorem universal (a : Lift x y d) : Lift (.all x) (.all y) (d+6) := by
  have b := a.mono
  refine ⟨by simp only [depth]; omega,?_⟩
  intro Γ h
  have f : D (.all x :: Γ) (.all x) 0 := ax List.mem_cons_self
  have c : price (.all x) ≤ cap := room (by rw [depth] at h ⊢; omega)
  have t := a.use (f.fresh.enlarge (max_le le_rfl c) le_rfl) (by rw [depth] at h; omega)
  exact t.allI.enlarge (max_le le_rfl (room h)) (by omega)

theorem exist (a : Lift x y d) : Lift (ex x) (ex y) (d+60) := by
  have b := a.mono
  refine ⟨by simp only [depth_ex]; omega,?_⟩
  intro Γ h
  have f : D (ex x :: Γ) (ex x) 0 := ax List.mem_cons_self
  have t := a.run ((ex x :: Γ).map (rename Fin.succ)) (by rw [depth_ex] at h; omega)
  apply (f.exE (t.exFresh (room h)) ?_ ?_).enlarge le_rfl (by omega)
  all_goals simp only [price,depth_ex,cap] at h ⊢; omega

end Lift
end Q5Bounds.Frontend.SetProof.Row.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowRejectMap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowRejectReport
section



/-! # Reusing a local report in the full compiled rejection formula -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open YesMetaZFC.Logic FirstOrder
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Children (D)
open GraphKit (depth depth_and depth_rename)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open SetArithmetic (Slots rename)
open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic

variable {n d e : Nat} {p q r : P}

def compiled {B : SortContext sig} (s : Slots B [] n)
    (L : Arg B) (ρ : Nat → Arg B) (p : P) :=
  SetArithmetic.formula ArithmeticPath.canonical s (MatrixEval.Limited.compile L ρ p)

structure Expand (p q : P) (d : Nat) : Prop where
  run {B : SortContext sig} {n : Nat} (s : Slots B [] n) (L : Arg B) (ρ : Nat → Arg B) :
    Lift (compiled s L ρ p) (compiled s L ρ q) d

namespace Expand

theorem chain (a : Expand p q d) (b : Expand q r e) : Expand p r (d+e) :=
  ⟨fun s L ρ => (a.run s L ρ).chain (b.run s L ρ)⟩

theorem left (p q : P) : Expand p (.either p q) 13 :=
  ⟨fun s L ρ => Lift.left (compiled s L ρ p) (compiled s L ρ q)⟩

theorem right (p q : P) : Expand q (.either p q) 2 :=
  ⟨fun s L ρ => Lift.right (compiled s L ρ p) (compiled s L ρ q)⟩

theorem arrow (a : Expand p q d) (r : P) : Expand (.imp r p) (.imp r q) (d+3) :=
  ⟨fun s L ρ => (a.run s L ρ).arrow (compiled s L ρ r)⟩

theorem andL (a : Expand p q d) (r : P) : Expand (.both p r) (.both q r) (d+48) :=
  ⟨fun s L ρ => (a.run s L ρ).andL (compiled s L ρ r)⟩

theorem andR (a : Expand p q d) (r : P) : Expand (.both r p) (.both r q) (d+48) :=
  ⟨fun s L ρ => (a.run s L ρ).andR (compiled s L ρ r)⟩

theorem orL (a : Expand p q d) (r : P) : Expand (.either p r) (.either q r) (d+6) :=
  ⟨fun s L ρ => (a.run s L ρ).orL (compiled s L ρ r)⟩

private def guard {B : SortContext sig} (s : Slots B [] n) (L : Arg B) :=
  SetArithmetic.formula ArithmeticPath.canonical s.bind
    (RawEndpoint.lt MatrixEval.Limited.top (shift L))

private def domain (n : Nat) : HF.Formula (n+1) :=
  rename (fun _ => 0) ArithmeticPath.canonical.domain

theorem exist (a : Expand p q d) (i : Nat) : Expand (.ex i p) (.ex i q) (d+156) := by
  constructor
  intro B n s L ρ
  have h := a.run s.bind (shift L) (MatrixEval.Limited.assign ρ i)
  exact ((h.andR (guard s L)).andR (domain n)).exist

theorem universal (a : Expand p q d) (i : Nat) : Expand (.all i p) (.all i q) (d+12) := by
  constructor
  intro B n s L ρ
  have h := a.run s.bind (shift L) (MatrixEval.Limited.assign ρ i)
  exact ((h.arrow (guard s L)).arrow (domain n)).universal

theorem inStep (a : Expand p q d) : Expand (MatrixEval.RejectPath.step p) (MatrixEval.RejectPath.step q) (d+522) := by
  let shape : P := .eq (.var 5)
    (MatrixEval.Coding.pair (.var 6) (MatrixEval.Coding.pair (.var 7) (.var 8)))
  exact ((((a.orL child).andR shape).exist 8).exist 7).exist 6

theorem inReport (a : Expand p q d) : Expand (report p) (report q) (d+1053) := by
  let root : P := .ex 5 (.ex 6 (.both
    (.eq (.var 1) (MatrixEval.Coding.pair (.var 6) (.var 5))) (flag 5)))
  have h := ((a.inStep.arrow (flag 5)).universal 5).andL root
  exact ((h.exist 4).exist 3).exist 2

theorem search (a : Expand p q d) :
    Lift (Line.searchF p) (Line.searchF q) (d+216) := by
  have h := a.run LaverWA0.SetArithmetic.noSlots.bind.bind.bind
    MatrixEval.Limited.top MatrixEval.registers
  exact (((h.andR (number 0)).exist).andR (number 0)).exist

end Expand
theorem localTag : Expand badTag unannotated 39 := by
  have a : Expand badTag badRule 13 := Expand.left badTag (.either badMP badUnary)
  have b : Expand badRule badLine 13 := Expand.left badRule badLogic
  exact (a.chain b).chain (Expand.left badLine badVacuity)

theorem outer : Expand (report unannotated) MatrixEval.reject 67 := by
  have a : Expand (report unannotated) MatrixEval.RejectChecks.plain 2 :=
    Expand.right MatrixEval.RejectRoot.badRoot (report unannotated)
  have b : Expand MatrixEval.RejectChecks.plain Inst.combined 13 :=
    Expand.left MatrixEval.RejectChecks.plain (report Inst.bad)
  have c : Expand Inst.combined Unary.combined 13 :=
    Expand.left Inst.combined (report Unary.bad)
  have f : Expand Unary.combined Unary.full 13 :=
    Expand.left Unary.combined (report TheoryCode.bad)
  have g : Expand Unary.full MatrixEval.RejectRoot.Numeric.combined 13 :=
    Expand.left Unary.full MatrixEval.RejectRoot.Numeric.bad
  have h : Expand MatrixEval.RejectRoot.Numeric.combined MatrixEval.reject 13 :=
    Expand.left MatrixEval.RejectRoot.Numeric.combined MatrixEval.compareRoot
  exact ((((a.chain b).chain c).chain f).chain g).chain h

theorem searchSmall : depth (Line.searchF MatrixEval.reject) ≤ 2^245 := by
  exact guardedSearchDepth

def alarm (z : Fin n) := rename (fun _ => z) (Line.searchF (report badTag))

theorem promote {Γ : List (HF.Formula n)} {z : Fin n}
    (a : D Γ (alarm z) d) : D Γ (Recognize.rejectAt z) (d+1375) := by
  have h := (localTag.inReport.chain outer).search.reindex (fun _ => z)
  exact h.use a (by rw [depth_rename]; exact searchSmall)

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowRejectReport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowRejectPremises
section



/-! # The numerical premises of a tag report in the opened row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Children (D cap)
open GraphKit (depth depth_and depth_rename)
open SetArithmetic (rename)
open Source.Forcing.Arithmetic.Test (numeralF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt reach)
open private Line.rename_and Line.rename_num Line.rename_number Line.rename_comp
  from Hub.ClassCost
open private Line.book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth

open Recognize (shape site whereAt fields)
open Quantified (ax)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Ξ : List (HF.Formula 5)}
  {Ω : List (HF.Formula 0)} {s : Fin 6 → Fin n}

theorem root (b : Children.Frame Γ s) :
    D Γ (number (s 5)) 24 ∧ D Γ (pairAt Line.requestRoot (s 1) (s 5)) 48 := by
  have t := b.valid
  unfold Children.book at t
  let f := Atomic.five (s 1) (s 2) (s 3) (s 4) (s 5)
  have h : depth (rename f Line.bookF) ≤ 950 := (depth_rename f _).le.trans Line.book_depth
  unfold Line.bookF at t h
  rw [Line.rename_and] at t h
  obtain ⟨i,j,k⟩ := Quantified.separate t h
  rw [Line.rename_number] at i
  rw [Line.rename_and] at j k
  have a := (Quantified.separate j k).1
  rw [Children.renamePairAt] at a
  exact ⟨i,a⟩

theorem input (b : Children.Frame Γ s) : D Γ (number (s 1)) 24 := by
  exact (readGuarded (k:=cap) (s 1) (by decide) b.checked).1

theorem renameShape (f : Fin n → Fin m) (t h k v : Fin n) :
    rename f (shape t h k v) = shape (f t) (f h) (f k) (f v) := by
  have a : f ∘ Recognize.layout t h k v = Recognize.layout (f t) (f h) (f k) (f v) :=
    funext (Fin.cases rfl fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i)
  rw [shape,Children.renameFormula,a]
  rfl

/-- Slots are the input, root, root from the table, current line, head,
tag, payload and the numeral 31, in this order. -/
def facts : List (HF.Formula 8) :=
  [number 0, number 1, pairAt Line.requestRoot 0 1, .eq 2 1, number 3,
    pairAt reach 2 3, number 4, number 5, number 6, shape 3 4 5 6,
    numeralF 7 31, .mem 7 5]

def slots : Fin 8 → Fin 17 :=
  Fin.cases 12 (Fin.cases 16 (Fin.cases 7 (Fin.cases 11 (Fin.cases 6
    (SetArithmetic.three 5 4 0)))))

def assumed (Ξ : List (HF.Formula 5)) :=
  HF.Formula.mem 0 5 :: numeralF 0 31 :: whereAt Ξ

theorem atRow (Ξ : List (HF.Formula 5)) : Children.Frame (whereAt Ξ) site :=
  (Row.frame Ξ).map (Recognize.into (opened Ξ) 7 fields)

theorem prior {p : HF.Formula 17} (a : D (whereAt Ξ) p d) (h : d ≤ 288) :
    D (assumed Ξ) p 288 :=
  (Quantified.push (.mem 0 5) (Quantified.push (numeralF 0 31) a)).enlarge le_rfl h

theorem supplyFacts (Ξ : List (HF.Formula 5)) :
    ∀ p ∈ facts, D (assumed Ξ) (rename slots p) 288 := by
  have f := atRow Ξ
  have i := Recognize.into (opened Ξ) 7 fields
  have e := Recognize.carry i (Row.header Ξ).2
  have n := Recognize.carry i (Row.numeric Ξ).1
  have a := Recognize.carry i (Row.details Ξ).path
  rw [Line.rename_number] at n
  rw [Children.renamePairAt] at a
  have b := Recognize.numbers Ξ
  simp only [facts,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,Line.rename_number,Children.renamePairAt,renameShape,Line.rename_num]
  refine ⟨prior (input f) (by decide),prior (root f).1 (by decide),
    prior (root f).2 (by decide),prior e (by decide),prior n (by decide),
    prior a (by decide),prior b.header (by decide),prior b.tag (by decide),
    prior b.payload (by decide),prior b.node (by decide),?_,?_⟩
  · exact (ax (.tail _ List.mem_cons_self)).enlarge le_rfl (Nat.zero_le _)
  · exact (ax List.mem_cons_self).enlarge le_rfl (Nat.zero_le _)

def premises (Ω : List (HF.Formula 0)) :=
  facts ++ (Order.closed 8 NumberSetup.seed :: Ω.map (Order.closed 8))

theorem supplyPremises (i : ∀ p ∈ Ω, Order.closed 5 p ∈ Ξ) :
    ∀ p ∈ premises Ω, D (assumed Ξ) (rename slots p) 288 := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact supplyFacts Ξ p h
  rcases List.mem_cons.mp h with rfl | h
  · rw [Input.liftClosed]
    exact prior (Input.seedFromBook (f:=Atomic.five (site 1) (site 2) (site 3)
      (site 4) (site 5)) (atRow Ξ).valid) le_rfl
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  have u := Input.openedAt Ξ _ (i _ hv)
  rw [Input.liftClosed] at u
  have t := Recognize.into (opened Ξ) 7 fields _ u
  rw [Input.liftClosed] at t ⊢
  exact prior (ax t) (Nat.zero_le _)

open Recognize (rejectAt overflow budget)

/-- The remaining arithmetic task. Its conclusion is the local tag
report alone. Extra inductions can be supplied through Ω. -/
def TagReport (Ω : List (HF.Formula 0)) :=
  D (premises Ω) (alarm 0) (2^245)

private theorem close {p : HF.Formula 17} (t : D (assumed Ξ) p (288+2^245+1375))
    (h : depth p ≤ 2^245) :
    D (whereAt Ξ) ((numeralF 0 31).imp ((HF.Formula.mem 0 5).imp p)) budget := by
  have l : depth (numeralF (0 : Fin 17) 31) ≤ 800 := by decide +kernel
  unfold assumed at t
  apply t.impI.impI.enlarge _ (by decide)
  simp only [price,cap,depth]
  omega

private theorem reportAt (i : ∀ p ∈ Ω, Order.closed 5 p ∈ Ξ) (a : TagReport Ω) :
    D (assumed Ξ) (alarm 12) (288+2^245) := by
  unfold TagReport at a
  have b := a.supply le_rfl (supplyPremises i)
  rw [alarm,Line.rename_comp,
    show slots ∘ (fun _ : Fin 1 => 0) = (fun _ => 12) from rfl] at b
  exact b

theorem reject (i : ∀ p ∈ Ω, Order.closed 5 p ∈ Ξ) (a : TagReport Ω) :
    D (whereAt Ξ) overflow budget := by
  have h : depth (rejectAt (12 : Fin 17)) ≤ 2^245 := by
    rw [rejectAt,depth_rename]
    exact searchSmall
  exact close (promote (reportAt i a)) h

open DecoderArithmetic in
def exchangeLaws : List (HF.Formula 0) :=
  Values.sep (Unpair.Interchange.point 1 0) ::
  Values.sep (Unpair.LeftProof.addPoint 1 0) ::
  Values.sep (Unpair.LeftProof.point 1 0) ::
  RawSeparate.sepF Iteration.P :: Input.orderSep :: Input.sentences

theorem atExchange (a : TagReport exchangeLaws) :
    D (whereAt (Input.exchangeTheory 5)) overflow budget := by
  refine reject ?_ a
  intro v i
  change Order.closed 5 v ∈ exchangeLaws.map (Order.closed 5)
  exact List.mem_map_of_mem i

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowRejectPremises

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowReportProbe
section


/-! # The local test inside the compiled rejection report

The ten slots come from the input, the two search binders and the
seven positions introduced by the path and line binders. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o L Z X D M h : Fin n}

open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic

def pack (v k h i M D l L Z X : Fin n) : Fin 10 → Fin n :=
  Fin.cases v (Fin.cases k (Fin.cases h (Fin.cases i (Fin.cases M
    (Fin.cases D (Fin.cases l (three L Z X)))))))

theorem packMap (f : Fin n → Fin m) (v k h i M D l L Z X : Fin n) :
    f ∘ pack v k h i M D l L Z X =
    pack (f v) (f k) (f h) (f i) (f M) (f D) (f l) (f L) (f Z) (f X) := by
  funext p
  refine Fin.cases rfl (fun p => ?_) p
  refine Fin.cases rfl (fun p => ?_) p
  refine Fin.cases rfl (fun p => ?_) p
  refine Fin.cases rfl (fun p => ?_) p
  refine Fin.cases rfl (fun p => ?_) p
  refine Fin.cases rfl (fun p => ?_) p
  refine Fin.cases rfl (fun p => ?_) p
  exact congrFun (SetArithmetic.three_map f L Z X) p

def indices := assign (assign (assign (assign (assign
    (assign (assign MatrixEval.registers 2) 3) 4) 5) 6) 7) 8

def payload (p : P) : HF.Formula 10 :=
  compiled LaverWA0.SetArithmetic.noSlots.bind.bind.bind.bind.bind.bind.bind.bind.bind.bind
    (shift (shift (shift (shift (shift (shift (shift top))))))) indices p

def bad (p : P) (L Z X l D M i h k v : Fin n) :=
  rename (pack v k h i M D l L Z X) (payload p)

theorem badMap (f : Fin n → Fin m) (p : P) (L Z X l D M i h k v : Fin n) :
    rename f (bad p L Z X l D M i h k v) =
      bad p (f L) (f Z) (f X) (f l) (f D) (f M) (f i) (f h) (f k) (f v) := by
  rw [bad,Line.rename_comp,packMap,bad]

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowReportProbe

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderDifferenceSetup
section


/-! # A single Separation instance for comparison and positive differences

The first conjunct describes an arbitrary initial sum. The second
supplies a positive difference and subset inclusion when the fixed
argument belongs to the index. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open Unpair (before plusMap plusNumber left right splitAt)

def tail (x i n' : Fin n) :=
  ex (andF (successor n'.succ 0) (plus x.succ 0 i.succ))

def gap (x i : Fin n) :=
  ex (andF (number 0) (tail x.succ i.succ 0))

def below (x i : Fin n) := HF.Formula.all (.imp (.mem 0 x.succ) (.mem 0 i.succ))
def positive (x i : Fin n) := andF (gap x i) (below x i)
def sum (x i : Fin n) := ex (andF (plus x.succ i.succ 0) (before x.succ 0))
def point (x i : Fin n) := andF (sum x i) ((HF.Formula.mem x i).imp (positive x i))

def separation := Values.sep (point 1 0)
abbrev Ind (Γ : List (HF.Formula n)) := Order.closed n separation ∈ Γ

theorem gapMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (gap x i) = gap (f x) (f i) := by
  simp only [gap,tail,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_plus]
  rfl

theorem posMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (positive x i) = positive (f x) (f i) := by
  rw [positive,Line.rename_and,gapMap]; rfl

theorem sumMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (sum x i) = sum (f x) (f i) := by
  rw [sum,Line.rename_ex,Line.rename_and,Line.rename_plus]; rfl

theorem pointMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (point x i) = point (f x) (f i) := by
  rw [point,Line.rename_and,sumMap,rename,posMap]; rfl

theorem testAt (x i : Fin n) :
    Values.test (point 1 0) x i = point x i := by
  rw [Values.test,pointMap]
  rfl

theorem gapSize (x i : Fin n) : depth (gap x i) ≤ 120 := by
  simp only [gap,tail,depth_ex,depth_and,AddAdvance.numDepth,AddAdvance.succDepth,Unpair.plusDepth]
  decide

theorem posSize (x i : Fin n) : depth (positive x i) ≤ 130 := by
  have q := gapSize x i
  rw [positive,depth_and,show depth (below x i) = 2 from rfl]
  omega

theorem sumSize (x i : Fin n) : depth (sum x i) ≤ 100 := by
  rw [sum,depth_ex,depth_and,Unpair.plusDepth,show depth (before x.succ 0) = 2 from rfl]
  decide

theorem pointSize (x i : Fin n) : depth (point x i) ≤ 140 := by
  have u := sumSize x i
  have v := posSize x i
  rw [point,depth_and,depth,depth]
  omega

theorem small : depth (Values.test (point 1 0) (1 : Fin 5) 0) ≤ 210 := by
  rw [testAt]
  exact (pointSize ..).trans (by decide)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderDifferenceSetup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderDifferenceWitness
section


/-! # Introducing and opening the witnesses for the order induction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open Unpair (before plusMap plusNumber left right splitAt)

theorem guards (a : Pf Γ (plus x i y) 48) :
    Pf Γ (number x) 512 ∧ Pf Γ (number i) 512 := by
  have z : Pf Γ (AddAdvance.graph x i y) 48 := a
  have r : price (AddAdvance.graph x i y) ≤ K := by rw [price,AddAdvance.graphDepth]; decide
  have t := (z.right r).left
    (by simp only [price,depth_and,AddAdvance.numDepth,AddAdvance.runDepth]; decide)
  exact ⟨pad (z.left r) (by decide),pad t (by decide)⟩

theorem emitSum (a : Pf Γ (plus x i y) d) (b : Pf Γ (before x y) d) :
    Pf Γ (sum x i) (d+36) := by
  have g : Build Γ (sum x i) K (d+36) := by
    apply Build.one (d:=d+24) y
    rw [Line.rename_and,Line.rename_plus]
    exact fun h => ((done a).and (done b) h).enlarge le_rfl (by omega)
  exact g (fit ((sumSize ..).trans (by decide)))

theorem takeSum (a : Pf Γ (sum x i) d) (sm : depth p ≤ 200)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {y : Fin m}, Pf Δ (plus (f x) (f i) y) 24 → Pf Δ (before (f x) y) 24 →
      Pf Δ (rename f p) e) : Pf Γ p (max d e+48) := by
  let v := andF (plus x.succ i.succ 0) (before x.succ 0)
  have s := sumSize x i
  change depth (ex v) ≤ 100 at s
  rw [depth_ex] at s
  have t : Pf (v :: Γ.map (rename Fin.succ)) v 0 := get List.mem_cons_self
  have r : price v ≤ K := fit (by omega)
  exact a.exE (use (bind Γ v) (t.left r) (t.right r))
    (room ((sumSize ..).trans (by decide))) (room (sm.trans (by decide)))

theorem emitGap (ni : Pf Γ (number i) d) (s : Pf Γ (successor i t) d)
    (a : Pf Γ (plus x t y) d) : Pf Γ (gap x y) (d+72) := by
  have l : Build Γ (tail x y i) K (d+36) := by
    apply Build.one (d:=d+24) t
    rw [Line.rename_and,Line.rename_plus]
    exact fun h => ((done s).and (done a) h).enlarge le_rfl (by omega)
  have g : Build Γ (gap x y) K (d+72) := by
    apply Build.one (d:=d+60) i
    rw [Line.rename_and,Line.rename_number,tail,Line.rename_ex,Line.rename_and,Line.rename_plus]
    exact fun h => ((done ni).and l h).enlarge le_rfl (by omega)
  exact g (fit ((gapSize ..).trans (by decide)))

theorem takeGap (a : Pf Γ (gap x y) d) (sm : depth p ≤ 200)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {i t : Fin m}, Pf Δ (number i) 24 → Pf Δ (successor i t) 24 →
        Pf Δ (plus (f x) t (f y)) 24 → Pf Δ (rename f p) e) :
    Pf Γ p (max d (max 24 e+48)+48) := by
  let v := andF (number (0 : Fin (n+1))) (tail x.succ y.succ 0)
  let w := andF (successor (1 : Fin (n+2)) 0) (plus x.succ.succ 0 y.succ.succ)
  let Θ := v :: Γ.map (rename Fin.succ)
  have h : Pf Θ v 0 := get List.mem_cons_self
  have k : Pf (w :: Θ.map (rename Fin.succ)) w 0 := get List.mem_cons_self
  have s := gapSize x y
  change depth (ex (andF (number (0 : Fin (n+1))) (ex w))) ≤ 120 at s
  rw [depth_ex,depth_and,depth_ex] at s
  have r : price v ≤ K := by
    change price (andF (number (0 : Fin (n+1))) (ex w)) ≤ K
    apply fit
    rw [depth_and,depth_ex]
    omega
  have q : price w ≤ K := fit (by omega)
  have j := Force.comp (bind Γ v) (bind Θ w)
  have ni := num (bind Θ w) (h.left r)
  have u := use j (i:=1) (t:=0) ni (k.left q) (k.right q)
  have t := (h.right r).exE (p:=w) (q:=rename Fin.succ p) (e:=e)
    (by rw [Line.rename_comp];exact u) (room (by rw [depth_ex];omega))
    (room (by rw [depth_rename];omega))
  exact a.exE (p:=v) t (room ((gapSize ..).trans (by decide))) (room (sm.trans (by decide)))

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderDifferenceWitness

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderDifferencePositive
section


/-! # Positive differences and inclusions at a successor index

At the equality boundary the new gap is one. In the strict case use
the old positive difference as the new predecessor. The graph guard
on this argument supplies the required numerical witness. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open Unpair (before plusMap plusNumber left right splitAt)

private theorem addOne (A : Data Γ) (g : Pf Γ (plus x t x) 4098)
    (a : Pf Γ (successor t u) 24) (b : Pf Γ (successor x j) 1100) :
    Pf Γ (plus x u j) 6518 := by
  let p := plus x t x
  let q := successor x j
  have h := Unpair.advanceSum (x:=x) (z:=x) (v:=j)
    ((A.map (Force.addContext Γ p)).map (Force.addContext _ q))
    (get (.tail _ List.mem_cons_self)) (extra q (extra p a)) (get List.mem_cons_self)
  exact (h.inlineProof (extra p b)).inlineProof g

theorem one (A : Data Γ) (nx : Pf Γ (number x) 512)
    (s : Pf Γ (successor x j) 1100) : Pf Γ (gap x j) 6686 := by
  refine Values.pickZero (p:=gap x j) (e:=6638) A ((gapSize ..).trans (by decide)) ?_
  intro m Δ f k t nt e
  rw [gapMap]
  have h := Unpair.sumZero (A.map k).basis.env (pad (num k nx) (by decide)) e
  refine Values.pickSucc (p:=gap (f x) (f j)) (e:=6590) (A.map k) (pad nt (by decide))
    ((gapSize ..).trans (by decide)) ?_
  intro l Θ g h' u nu st
  rw [gapMap]
  have q := addOne ((A.map k).map h') (plusMap h' h) st (succMap h' (succMap k s))
  exact emitGap (d:=6518) (pad (num h' nt) (by decide)) (pad st (by decide)) q

theorem extend (A : Data Γ) (h : Pf Γ (gap x i) 100)
    (s : Pf Γ (successor i j) 24) : Pf Γ (gap x j) 1536 := by
  refine takeGap (p:=gap x j) (e:=1440) h ((gapSize ..).trans (by decide)) ?_
  intro m Δ f k y t ny sy a
  rw [gapMap]
  have nt := (guards (pad a (by decide))).2
  refine Values.pickSucc (p:=gap (f x) (f j)) (e:=1392) (A.map k) nt
    ((gapSize ..).trans (by decide)) ?_
  intro l Θ g h' u nu st
  rw [gapMap]
  have q := Unpair.advanceSum ((A.map k).map h') (pad (plusMap h' a) (by decide))
    st (succMap h' (succMap k s))
  exact emitGap (d:=1320) (pad (num h' nt) (by decide)) (pad st (by decide)) q

theorem atMember (b : Pf Γ (below x i) d) (h : Pf Γ (.mem z x) e) :
    Pf Γ (.mem z i) (max (d+2) e+1) := by
  have a : Pf Γ (.imp (.mem z x) (.mem z i)) (d+2) :=
    (b.allE z).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap a h

theorem sameBelow (E : Env Γ) (h : Pf Γ (.eq x i) 0) : Pf Γ (below x i) 16 := by
  have v : Pf (Γ.map (rename Fin.succ)) (.eq x.succ i.succ) 0 := h.subst Fin.succ
  have g := E.fresh.mem (E.fresh.refl 0) v
  exact g.allI.enlarge (of_decide_eq_true rfl) le_rfl

theorem upBelow (h : Pf Γ (below x i) 100) (s : Pf Γ (successor i j) 24) :
    Pf Γ (below x j) 289 := by
  let p := HF.Formula.mem 0 x.succ
  have k := bind Γ p
  have b := atMember (x:=x.succ) (i:=i.succ) (z:=0) (carry k h) (get (d:=0) List.mem_cons_self)
  have g : Pf _ (before 0 i.succ) 116 :=
    left b (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have v := ap (successorTest (pad (succMap k s) (by decide)) 0).2 g
  exact v.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem inner (A : Data Γ) (s : Pf Γ (successor i j) 24)
    (old : Pf Γ (.imp (.mem x i) (positive x i)) 75) (m : Pf Γ (.mem x i) 0) :
    Pf Γ (positive x j) 1560 := by
  have h := ap old m
  have r := fit ((posSize x i).trans (by decide))
  have g := extend A (h.left r) s
  have k := upBelow (h.right r) s
  exact g.andI k (fit ((posSize ..).trans (by decide)))

private theorem edge (A : Data Γ) (nx : Pf Γ (number x) 512) (s : Pf Γ (successor i j) 24)
    (eq : Pf Γ (.eq x i) 0) : Pf Γ (positive x j) 6710 := by
  have E := A.basis.env
  have g := one A nx (Unpair.shiftSucc E (pad (E.symm eq) (by decide)) s)
  have l := upBelow (pad (sameBelow E eq) (by decide)) s
  exact g.andI l (fit ((posSize ..).trans (by decide)))

theorem positiveStep (A : Data Γ) (nx : Pf Γ (number x) 512)
    (s : Pf Γ (successor i j) 24) (old : Pf Γ (.imp (.mem x i) (positive x i)) 75) :
    Pf Γ (.imp (.mem x j) (positive x j)) 6736 := by
  let p := HF.Formula.mem x j
  let l := HF.Formula.mem x i
  let r := HF.Formula.eq x i
  have a := A.map (Force.addContext Γ p)
  have m : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have f := ap (extra p (successorTest (pad s (by decide)) x).1) m
  have u := inner (a.map (Force.addContext _ l)) (extra l (extra p s))
    (extra l (extra p old)) (get List.mem_cons_self)
  have v := edge (a.map (Force.addContext _ r)) (extra r (extra p nx)) (extra r (extra p s))
    (get List.mem_cons_self)
  have t := splitAt f u v (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    ((posSize ..).trans (by decide))
  apply t.impI.enlarge _ le_rfl
  have b := posSize x j
  simp only [p,price,depth,K,GroundMatrix.Terms.Addition.cap]
  omega

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderDifferencePositive
