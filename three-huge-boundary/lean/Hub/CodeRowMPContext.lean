import Hub.CodeJointLocalRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPContext
section


/-! # Recovering the registered induction and the number comparison from the row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q r : HF.Formula n} {U D g h a b c i j x s : Fin n}

open DecoderArithmetic
open DecoderLookup (mpTest)
open Q5Bounds.Choice.SetForcing
open private Input.closedPart from Hub.CodeRowInputBook
open private Line.book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open private Input.liftClosed from Hub.CodeRowInputBook

structure Context (Γ : List (HF.Formula n)) (U : Fin n) : Prop where
  facts : Commutative.Facts Γ
  paid : Order.closed n (RawSeparate.sepF mpTest) ∈ Γ
  reg : Pf Γ (rename (fun _ => U) Line.regionF) 168
  laws : ∀ p ∈ MP.laws, Order.closed n p ∈ Γ

theorem Context.map (A : Context Γ U) (i : Force.extend f Γ Δ) : Context Δ (f U) := by
  have b := carry i A.reg
  rw [Line.rename_comp] at b
  exact ⟨A.facts.map i, Values.closedMap i A.paid,b,fun p h => Values.closedMap i (A.laws p h)⟩

theorem Context.env (A : Context Γ U) : Order.EqEnv Γ :=
  A.facts.data.basis.env.toEqEnv

private theorem region {r : Fin 5 → Fin n} (h : Pf Γ (rename r Line.bookF) 0) :
    Pf Γ (rename (fun _ => r 1) Line.regionF) 168 := by
  have b : depth (rename r Line.bookF) ≤ 950 := (depth_rename r _).le.trans Line.book_depth
  unfold Line.bookF at h b
  simp only [Line.rename_and] at h b
  have t := Input.closedPart h b
  rw [Line.rename_comp] at t
  have sz : depth (rename (fun _ => r 1) Line.closedF) ≤ 950 := by
    rw [depth_rename]
    decide +kernel
  rw [Line.closedF,Line.rename_and] at t sz
  exact t.left (fit (sz.trans (by decide)))

abbrev prepared := Order.closed 21 NumberSetup.seed :: opened

theorem frame : Children.Frame opened shifted := by
  have t := Rejection.atRow (Rejection.rowOf laws)
  have i : Force.extend id (Rejection.tableOf laws) branch :=
    Force.addContext _ _
  exact (t.map i).map (Recognize.into branch 4 parsed)

theorem liftLaw {u : HF.Formula 0} (k : u ∈ laws) : Order.closed 21 u ∈ opened := by
  have a := Input.openedAt (Rejection.rowOf laws) _ (List.mem_map_of_mem k)
  rw [Input.liftClosed] at a
  have b := Recognize.into (Row.opened (Rejection.rowOf laws)) 7 Recognize.fields _ a
  rw [Input.liftClosed] at b
  exact Values.closedMap (Recognize.into branch 4 parsed) (.tail _ b)

theorem actual : Context prepared (shifted 2) := by
  have a := Commutative.rowFacts (Ξ:=Commutative.rowTheory 5) (fun _ k => k)
  have b : Commutative.Facts prepared := by
    apply a.map (f:=fun _ => 0)
    intro p hp
    change p ∈ (NumberSetup.seed :: Rejection.arithmeticLaws).map (Order.closed 5) at hp
    obtain ⟨u,j,rfl⟩ := List.mem_map.mp hp
    rw [Input.liftClosed]
    rcases List.mem_cons.mp j with rfl | j
    · exact List.mem_cons_self
    · exact .tail _ (liftLaw (.tail _ (.tail _ j)))
  refine ⟨b,.tail _ (liftLaw List.mem_cons_self),?_,fun _ h => .tail _ (liftLaw h)⟩
  exact extra _ (region (r:=Atomic.five (shifted 1) (shifted 2) (shifted 3)
    (shifted 4) (shifted 5)) frame.valid)

theorem paySeed {p : HF.Formula 21} (h : Pf prepared p d) : Pf opened p (288+d) := by
  exact h.inlineProof (Input.seedFromBook (f:=Atomic.five (shifted 1) (shifted 2)
    (shifted 3) (shifted 4) (shifted 5)) frame.valid)

theorem numMap (i : Force.extend f Γ Δ) (t : Pf Γ (number a) d) :
    Pf Δ (number (f a)) d := by
  have h := carry i t
  rwa [Line.rename_number] at h

theorem Context.trans (A : Context Γ U)
    (nb : Pf Γ (number b) 512) (nc : Pf Γ (number c) 512)
    (l : Pf Γ (.mem a b) d) (r : Pf Γ (.mem b c) e) :
    Pf Γ (.mem a c) (d+e+67000) := by
  let i := Force.addContext Γ (number b)
  let j := Force.addContext (number b :: Γ) (number c)
  let k := Force.addContext (number c :: number b :: Γ) (.mem a b)
  let u := Force.addContext (.mem a b :: number c :: number b :: Γ) (.mem b c)
  have t := A.facts.map (Force.comp i (Force.comp j (Force.comp k u)))
  have w := Difference.trans (x:=a) (y:=b) (z:=c) t.data t.difference
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have v := w.enlarge (show AddSeed.K ≤ K from by decide) le_rfl
  exact pad ((((v.inlineProof (extra _ (extra _ (extra _ r)))).inlineProof
    (extra _ (extra _ l))).inlineProof (extra _ nc)).inlineProof nb) (by omega)

theorem Context.restrict (A : Context Γ U) (nb : Pf Γ (number b) 512)
    (nc : Pf Γ (number c) 512) (l : Pf Γ (.mem b c) d) (H : Pf Γ (hist U D g c) e) :
    Pf Γ (hist U D g b) (d+e+67020) := by
  let w := HF.Formula.mem 0 b.succ
  have f := bind Γ w
  have v := (A.map f).trans (numMap f nb) (numMap f nc)
    (a:=0) (get (d:=0) List.mem_cons_self) (Strong.raise w l)
  have h := Strong.raise w H
  rw [histMap] at h
  have r := atPoint h v
  apply r.impI.allI.enlarge
  · simp only [price,depth,pointDepth,w]
    decide
  · omega

end Q5Bounds.Frontend.SetProof.Row.MP
end

/-! # The right child's history is sufficient for modus ponens -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q r : HF.Formula n} {U D g h a b c i j x s : Fin n}

/-- The tag inversion required of the numerical parser, independent of Sat. -/
def Invert : Prop := ∀ {n : Nat} {Γ : List (HF.Formula n)} {U D c b a g s : Fin n},
  Context Γ U → Pf Γ (number c) 512 → Pf Γ (number b) 512 → Pf Γ (number a) 512 →
  Pf Γ (readImp D c b a) 96 → Pf Γ (step U D g c s) 24 →
    Pf Γ (.mem b c) (2^227) ∧ Pf Γ (.mem a c) (2^227) ∧
    Pf Γ ((entry g b s).imp (entry g a s)) (2^227)

/-- Replacing the witness in the left child's final step. -/
def Replace : Prop := ∀ {n : Nat} {Γ : List (HF.Formula n)} {U D g h i x : Fin n},
  Context Γ U → Pf Γ (number i) 512 →
  Pf Γ (hist U D g i) (2^228) → Pf Γ (hist U D h i) 24 →
  Pf Γ (step U D h i x) 24 → Pf Γ (step U D g i x) (2^240)

theorem earlier (law : Replace) (A : Context Γ U) (ni : Pf Γ (number i) 512)
    (H : Pf Γ (hist U D g i) (2^228)) (t : Pf Γ (sat U D i s) 0) :
    Pf Γ (step U D g i s) (2^240+48) := by
  apply obtainStep (q:=step U D g i s) (e:=2^240) t ((stepDepth ..).le.trans (by decide))
  intro m Δ f v h K w
  have g' := carry v H
  rw [histMap] at g'
  rw [stepMap]
  exact law (A.map v) (numMap v ni) g' K w

theorem applyRight (law : Replace) (inv : Invert) (A : Context Γ U)
    (nc : Pf Γ (number c) 512) (nb : Pf Γ (number b) 512) (na : Pf Γ (number a) 512)
    (tag : Pf Γ (readImp D c b a) 96)
    (H : Pf Γ (hist U D g c) 24) (v : Pf Γ (step U D g c s) 24)
    (l : Pf Γ (sat U D b s) 0) : Pf Γ (sat U D a s) (2^241) := by
  obtain ⟨bc,ac,imp⟩ := inv A nc nb na tag v
  have bHist := pad (e:=2^228) (A.restrict nb nc bc H) (by decide)
  have aHist := A.restrict na nc ac H
  have bv := earlier law A nb bHist l
  have be := write (atPoint H bc) bv
  have ae := ap imp be
  exact pad (emit aHist (read (atPoint H ac) ae)) (by decide)

theorem applyBoth (law : Replace) (inv : Invert) (A : Context Γ U)
    (nc : Pf Γ (number c) 512) (nb : Pf Γ (number b) 512) (na : Pf Γ (number a) 512)
    (tag : Pf Γ (readImp D c b a) 96) (r : Pf Γ (sat U D c s) 0)
    (l : Pf Γ (sat U D b s) 0) : Pf Γ (sat U D a s) (2^241+48) := by
  apply obtainStep (q:=sat U D a s) (e:=2^241) r ((satDepth ..).le.trans (by decide))
  intro m Δ f v g H w
  have tg := carry v tag
  rw [readImp,Line.rename_comp,Decoder.four_map] at tg
  have t := carry v l
  rw [satMap] at t ⊢
  exact applyRight law inv (A.map v) (numMap v nc) (numMap v nb) (numMap v na) tg H w t

theorem imply (law : Replace) (inv : Invert) (A : Context Γ U)
    (nc : Pf Γ (number c) 512) (nb : Pf Γ (number b) 512) (na : Pf Γ (number a) 512)
    (tag : Pf Γ (readImp D c b a) 96) (s : Fin n) :
    Pf Γ (arrow U D c b a s) (2^241+52) := by
  let i := Force.addContext Γ (sat U D c s)
  let j := Force.addContext (sat U D c s :: Γ) (sat U D b s)
  have v := Force.comp i j
  have k := applyBoth (s:=s) law inv (A.map v) (extra _ (extra _ nc)) (extra _ (extra _ nb))
    (extra _ (extra _ na)) (extra _ (extra _ tag))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  simp only [arrow,satAt]
  apply k.impI.impI.enlarge
  · simp only [price,depth,satDepth]
    decide
  · decide

theorem logical (law : Replace) (inv : Invert) : Logical := by
  obtain ⟨b,c,a,r⟩ := atNode
  exact pad (paySeed (imply law inv actual (extra _ c) (extra _ b) (extra _ a)
    (extra _ r) 13)) (by decide)

theorem viaHistories (p : Needed) (law : Replace) (inv : Invert) :
    Children.D (.eq 5 3 :: Rejection.tableOf laws)
      (Recognize.twoChildren Recognize.site 10 9 7) Recognize.budget :=
  fromLogical p (logical law inv)

end Q5Bounds.Frontend.SetProof.Row.MP
end

/-! # Paying for history agreement with the single registered induction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q r : HF.Formula n} {U D g h a b c i j x s : Fin n}

open DecoderLookup (mpTest mpAssoc mpDist mpDepth)
open Strong (test before agrees agreementShape agreementAt Progressive Cases)
variable {σ : Fin 4 → Fin n}

def ringAt (i : Fin n) :=
  andF (rename (fun _ => i) mpAssoc) (rename (fun _ => i) mpDist)

theorem ringDepth (i : Fin n) : depth (ringAt i) = 143 := by
  rw [ringAt,depth_and,depth_rename,depth_rename]
  decide +kernel

def prefixAt (σ : Fin 4 → Fin n) (i : Fin n) := test (before agrees) σ i

theorem prefixDepth (σ : Fin 4 → Fin n) (i : Fin n) : depth (prefixAt σ i) = 32 := by
  rw [prefixAt,test,depth_rename,agreementShape]
  decide +kernel

theorem combined (σ : Fin 4 → Fin n) (i : Fin n) :
    test mpTest σ i = andF (ringAt i) (andF (number i) (prefixAt σ i)) := by
  simp only [test,mpTest,Line.rename_and,Line.rename_comp,Line.rename_number,ringAt,
    prefixAt,agreementShape]
  rfl

/-- The two arithmetic obligations involve no graph of truth values. -/
structure Arithmetic : Prop where
  zero : ∀ {n : Nat} {Γ : List (HF.Formula n)} {U i : Fin n}, Context Γ U →
    Pf Γ (empty i) 24 → Pf Γ (number i) 512 → Pf Γ (ringAt i) (2^227)
  next : ∀ {n : Nat} {Γ : List (HF.Formula n)} {U i j : Fin n}, Context Γ U →
    Pf Γ (successor i j) 24 → Pf Γ (number i) 512 → Pf Γ (number j) 512 →
    Pf Γ (ringAt i) 75 → Pf Γ (ringAt j) (2^227)

theorem project (u : Pf Γ (test mpTest σ i) d) :
    Pf Γ (ringAt i) (d+24) ∧ Pf Γ (prefixAt σ i) (d+48) := by
  have z : depth (test mpTest σ i) = 145 := by rw [test,depth_rename,mpDepth]
  rw [combined] at z u
  have h := fit (z.le.trans (by decide))
  exact ⟨u.left h,(u.right h).right (fit (by rw [depth_and] at z; omega))⟩

theorem combine (u : Pf Γ (ringAt i) (2^227)) (v : Pf Γ (number i) 512)
    (w : Pf Γ (prefixAt σ i) (2^229)) : Pf Γ (test mpTest σ i) (2^230) := by
  rw [combined]
  have a := v.andI w (fit (by rw [depth_and,prefixDepth,DecoderLookup.numberDepth]; decide))
  exact pad (u.andI a (fit (by rw [depth_and,ringDepth,depth_and,prefixDepth,
    DecoderLookup.numberDepth]; decide))) (by decide)

theorem joint (arith : Arithmetic) (A : Context Γ U)
    (p : Progressive Γ agrees σ (2^227)) : Cases Γ mpTest σ (2^230) := by
  have t := p.cases A.env (by rw [agreementShape]; decide +kernel)
  refine ⟨mpDepth.le.trans (by decide),?_,?_⟩
  · intro m Δ f b i z ni
    exact combine (arith.zero (A.map b) z ni) ni (pad (t.zero b z ni) (by decide))
  · intro m Δ f b i j s ni nj ih
    obtain ⟨u,v⟩ := project ih
    let k := Force.addContext Δ (prefixAt (f ∘ σ) i)
    have c := t.step (Force.comp b k) (extra _ s) (extra _ ni) (extra _ nj)
      (get List.mem_cons_self)
    exact combine (arith.next (A.map b) s ni nj u) nj (pad (c.inlineProof v) (by decide))

theorem induct (arith : Arithmetic) (A : Context Γ U)
    (p : Progressive Γ agrees σ (2^227)) (ni : Pf Γ (number i) 512) :
    Pf Γ (prefixAt σ i) (2^231) := by
  have t := joint arith A p
  suffices u : Pf Γ (test mpTest σ i) (max (2^230+648) 168 + 200) from
    pad (project u).2 (by decide)
  apply Strong.withDomain (d:=2^230+648) A.reg (by rw [test,depth_rename,mpDepth]; decide)
  intro m Δ f ext X w
  rw [Strong.renameTest]
  exact (t.map ext).induct w (DecoderArithmetic.Values.closedMap ext A.paid) (numMap ext ni)

end Q5Bounds.Frontend.SetProof.Row.MP
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPContext

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPAgreement
section


/-! # From agreement of histories below a node to agreement at the node -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q r : HF.Formula n} {U D g h a b c i j x s : Fin n}

open Strong (test before agrees agreementAt beforeAt Progressive)
open DecoderLookup (iffF iffDepth entryDepth)

def same (g h i : Fin n) : HF.Formula n :=
  .all (iffF (entry g.succ i.succ 0) (entry h.succ i.succ 0))

def below (g h i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (same g.succ h.succ 0))

theorem sameDepth (g h i : Fin n) : depth (same g h i) = 29 := by
  simp only [same,depth,iffDepth,entryDepth]
  decide

theorem belowDepth (g h i : Fin n) : depth (below g h i) = 31 := by
  rw [below,depth,depth,depth,sameDepth]
  decide

theorem sameMap (f : Fin n → Fin m) (g h i : Fin n) :
    rename f (same g h i) = same (f g) (f h) (f i) := by
  simp only [same,iffF,rename,Line.rename_and,Order.renameEntry]
  rfl

theorem belowMap (f : Fin n → Fin m) (g h i : Fin n) :
    rename f (below g h i) = below (f g) (f h) (f i) := by
  rw [below,rename,rename,rename,sameMap]
  rfl

theorem atPrefix (σ : Fin 4 → Fin n) (j : Fin n) :
    prefixAt σ j = .all (.imp (.mem 0 j.succ) (.imp (.mem 0 (σ 2).succ)
      (same (σ 0).succ (σ 1).succ 0))) := by
  rw [prefixAt,beforeAt,agreementAt]
  rfl

theorem strip {σ : Fin 4 → Fin n} (old : Pf Γ (prefixAt σ j) 51)
    (small : Pf (.mem 0 j.succ :: Γ.map (rename Fin.succ)) (.mem 0 (σ 2).succ) 67000) :
    Pf Γ (below (σ 0) (σ 1) j) 67100 := by
  have z := fit ((prefixDepth σ j).le.trans (by decide))
  rw [atPrefix] at old z
  have k := old.fresh.enlarge (max_le le_rfl z) le_rfl
  have r := ap (ap (extra (.mem 0 j.succ) k) (get (d:=0) List.mem_cons_self)) small
  apply r.impI.allI.enlarge
  · simp only [price,depth,sameDepth]
    decide
  · decide

/-- Purely local preservation under agreement on the entries below the current node. -/
def Congruent : Prop := ∀ {n : Nat} {Γ : List (HF.Formula n)} {U D i g h x : Fin n},
    Pf Γ (below g h i) 67100 → Pf Γ (step U D g i x) 128 →
    Pf Γ (step U D h i x) 500000

theorem reverseBelow (b : Pf Γ (below g h i) 67100) :
    Pf Γ (below h g i) 67300 := by
  let m := HF.Formula.mem 0 i.succ
  have s := ap (extra m (b.fresh.enlarge (max_le le_rfl
    (fit ((belowDepth g h i).le.trans (by decide)))) le_rfl))
      (get (d:=0) List.mem_cons_self)
  have t := s.fresh.enlarge (max_le le_rfl
    (fit ((sameDepth g.succ h.succ 0).le.trans (by decide)))) le_rfl
  have q := (t.right (fit (by simp only [depth_and,depth,entryDepth]; decide))).andI
    (t.left (fit (by simp only [depth_and,depth,entryDepth]; decide)))
    (fit (by simp only [depth_and,depth,entryDepth]; decide))
  apply q.allI.impI.allI.enlarge
  · simp only [price,depth,depth_and,m,entryDepth]
    decide
  · decide

private theorem one (cong : Congruent) (b : Pf Γ (below g h i) d)
    (l : Pf Γ (point U D g i) 8) (r : Pf Γ (point U D h i) 8)
    (x : Fin n) : Pf Γ ((entry g i x).imp (entry h i x)) (d+500010) := by
  have u := read (x:=x) (extra (entry g i x) l) (get (d:=0) List.mem_cons_self)
  have v := cong (Γ:=below g h i :: entry g i x :: Γ) (g:=g) (h:=h) (get List.mem_cons_self)
    (extra (below g h i) (pad u (by decide)))
  have k := write (extra (entry g i x) r) (v.inlineProof (extra _ b))
  exact pad (Recognize.close (by rw [entryDepth]; decide) (by rw [entryDepth]; decide) k) (by omega)

private theorem atCommon (cong : Congruent) (b : Pf Γ (below g h i) 67100)
    (l : Pf Γ (point U D g i) 8) (r : Pf Γ (point U D h i) 8) :
    Pf Γ (same g h i) 600000 := by
  have u := b.subst Fin.succ
  have v := l.subst Fin.succ
  have w := r.subst Fin.succ
  rw [belowMap] at u
  rw [pointMap] at v w
  have a := one cong u v w 0
  have z := one cong (reverseBelow u) w v 0
  have t := a.andI z (fit (by simp only [depth_and,depth,entryDepth]; decide))
  exact t.allI.enlarge (max_le le_rfl
    (fit ((sameDepth h g i).le.trans (by decide)))) (by decide)

theorem progress (cong : Congruent) (A : Context Γ U) (ni : Pf Γ (number i) 512)
    (l : Pf Γ (hist U D g i) 0) (r : Pf Γ (hist U D h i) 0) :
    Progressive Γ agrees (Decoder.four g h i i) (2^227) := by
  intro m Δ f ext j nj old
  let v := HF.Formula.mem j (f i)
  have k := Force.addContext Δ v
  have t := bind (v :: Δ) (.mem 0 j.succ)
  have E := A.map (Force.comp ext k)
  have d := (E.map t).trans (numMap t (extra v nj)) (numMap t (extra v (numMap ext ni)))
    (a:=0) (get (d:=0) List.mem_cons_self) (Strong.raise (.mem 0 j.succ) (get (p:=v) (Γ:=v::Δ) (d:=0) List.mem_cons_self))
  have b := strip (extra v old) d
  have l' := carry ext l
  have r' := carry ext r
  rw [histMap] at l' r'
  have w : Pf (v :: Δ) v 0 := get List.mem_cons_self
  have c := atCommon cong b (pad (atPoint (extra v l') w) (by decide))
    (pad (atPoint (extra v r') w) (by decide))
  rw [agreementAt]
  exact pad (Recognize.close (p:=v) (r:=same (f g) (f h) j)
    (of_decide_eq_true rfl) (by rw [sameDepth]; decide) c) (by decide)

theorem replacement (arith : Arithmetic) (cong : Congruent) : Replace := by
  intro n Γ U D g h i x A ni l r stepH
  let B := hist U D g i
  let C := hist U D h i
  have e := Force.comp (Force.addContext Γ B) (Force.addContext (B :: Γ) C)
  have E := A.map e
  have u := extra C (extra B ni)
  have p : Progressive (C :: B :: Γ) agrees (Decoder.four h g i i) (2^227) :=
    progress (g:=h) (h:=g) (D:=D) cong E u
      (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  have pre := induct arith E p u
  have z := strip (j:=i) (σ:=Decoder.four h g i i)
    (get (Γ:=prefixAt (Decoder.four h g i i) i :: C :: B :: Γ) List.mem_cons_self)
    (get List.mem_cons_self)
  have k := cong (U:=U) (D:=D) (x:=x) z (extra _ (extra C (extra B (pad stepH (by decide)))))
  exact pad (((k.inlineProof pre).inlineProof (extra _ r)).inlineProof l) (by decide)

theorem fromArithmetic (p : Needed) (arith : Arithmetic) (cong : Congruent)
    (inv : Invert) :
    Children.D (.eq 5 3 :: Rejection.tableOf laws)
      (Recognize.twoChildren Recognize.site 10 9 7) Recognize.budget :=
  viaHistories p (replacement arith cong) inv

end Q5Bounds.Frontend.SetProof.Row.MP
end
/-! # Transport through guarded decoder formulas -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q r : HF.Formula n} {U D g h a b c i j x s : Fin n}

/-- A one-way conversion. The final application supplies size bounds
for both formulas, so the builder need not reduce any of the parser fields. -/
def Move (Γ : List (HF.Formula n)) (p q : HF.Formula n) (d : Nat) : Prop :=
  depth p ≤ 2000 → depth q ≤ 2000 → Pf Γ (p.imp q) d

namespace Move
variable {s t u : HF.Formula n}

theorem refl (p : HF.Formula n) : Move Γ p p 2 :=
  fun a b => Recognize.close a b (get List.mem_cons_self)

theorem arrow (x : Move Γ s p d) (y : Move Γ q t e) :
    Move Γ (p.imp q) (s.imp t) (max d e + 7) := by
  intro a b
  rw [depth] at a b
  have l := x (by omega) (by omega)
  have r := y (by omega) (by omega)
  have z := ap (extra s (extra (p.imp q) l)) (get (d:=0) List.mem_cons_self)
  have h : Pf (s :: p.imp q :: Γ) (p.imp q) 0 := get (.tail _ List.mem_cons_self)
  have k := ap (extra s (extra (p.imp q) r)) (ap h z)
  exact pad (Recognize.close (by rw [depth]; omega) (by rw [depth]; omega)
    (Recognize.close (by omega) (by omega) k)) (by omega)

theorem neg (x : Move Γ p q d) : Move Γ (q.imp .bot) (p.imp .bot) (max d 2 + 7) :=
  arrow x (refl _)

theorem both (x : Move Γ p q d) (y : Move Γ s t e) :
    Move Γ (andF p s) (andF q t) (max d e + 32) :=
  fun a b => pad ((neg (arrow x (neg y))) a b) (by omega)

theorem either (x : Move Γ p q d) (y : Move Γ s t e) :
    Move Γ (orF p s) (orF q t) (max d e + 20) :=
  fun a b => pad ((arrow (neg x) y) a b) (by omega)

theorem given (x : depth s ≤ 2000 → Move (s :: Γ) p q d) :
    Move Γ (andF s p) (andF s q) (d+80) := by
  intro a b
  have c : depth s ≤ 2000 := by rw [depth_and] at a; omega
  have l := Recognize.close c (by rw [depth]; rw [depth_and] at a b; omega)
    (x c (by rw [depth_and] at a; omega) (by rw [depth_and] at b; omega))
  have h : Pf (andF s p :: Γ) (andF s p) 0 := get List.mem_cons_self
  have u := h.left (fit (by omega))
  have v := h.right (fit (by omega))
  have r := u.andI (ap (ap (extra _ l) u) v) (fit (by omega))
  exact pad (Recognize.close a b r) (by omega)

theorem allAt {p q : HF.Formula (n+1)}
    (x : Move (Γ.map (rename Fin.succ)) p q d) :
    Move Γ (.all p) (.all q) (d+12) := by
  intro a b
  have h : Pf (.all p :: Γ) (.all p) 0 := get List.mem_cons_self
  have c := h.fresh.enlarge (max_le le_rfl (fit (by omega))) le_rfl
  have z := x (by rw [depth] at a; omega) (by rw [depth] at b; omega)
  have k := ap (extra (rename Fin.succ (.all p)) z) c
  exact pad (Recognize.close a b ((k.allI (Δ:=.all p :: Γ)).enlarge (max_le le_rfl (fit (by omega))) le_rfl))
    (by omega)

theorem someAt {p q : HF.Formula (n+1)}
    (x : Move (Γ.map (rename Fin.succ)) p q d) :
    Move Γ (ex p) (ex q) (d+40) :=
  fun a b => pad ((neg (allAt (neg x))) a b) (by omega)

end Move

end Q5Bounds.Frontend.SetProof.Row.MP
end
/-! # Congruence at each of the eight decoder alternatives -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q r : HF.Formula n} {U D g h a b c i j x s : Fin n}

open DecoderLookup (iffF iffDepth entryDepth)
open private Decoder.test from Hub.ClassCost

theorem Move.widen (a : Move Γ p q d) (b : d ≤ e) : Move Γ p q e :=
  fun l r => pad (a l r) b

structure Access (Γ : List (HF.Formula n)) (g h i : Fin n) : Prop where
  val : Pf Γ (below g h i) 67100

structure Link (Γ : List (HF.Formula n)) (g h b : Fin n) : Prop where
  val : Pf Γ (same g h b) 67104

theorem Access.fresh (v : Access Γ g h i) :
    Access (Γ.map (rename Fin.succ)) g.succ h.succ i.succ := by
  have a := v.val.subst Fin.succ
  rw [belowMap] at a
  exact ⟨a⟩

theorem Link.fresh (v : Link Γ g h b) :
    Link (Γ.map (rename Fin.succ)) g.succ h.succ b.succ := by
  have a := v.val.subst Fin.succ
  rw [sameMap] at a
  exact ⟨a⟩

theorem Access.atKey (v : Access Γ g h i) (p : HF.Formula n)
    (m : Pf (p :: Γ) (.mem b i) 48) : Link (p :: Γ) g h b := by
  have t := (v.val.allE b).enlarge (max_le le_rfl
    (fit ((belowDepth g h i).le.trans (by decide)))) le_rfl
  rw [rename,rename,sameMap] at t
  exact ⟨pad (ap (extra p t) m) (by decide)⟩

theorem Link.atValue (v : Link Γ g h b) (x : Fin n) :
    Pf Γ (iffF (entry g b x) (entry h b x)) 67106 := by
  have z := (v.val.allE x).enlarge (max_le le_rfl
    (fit ((sameDepth g h b).le.trans (by decide)))) le_rfl
  simp only [iffF,Line.rename_and,rename,Order.renameEntry] at z
  exact z

theorem Link.out (v : Link Γ g h b) (x : Fin n) :
    Move Γ (entry g b x) (entry h b x) 67130 :=
  fun _ _ => (v.atValue x).left (fit (by simp only [depth_and,depth,entryDepth]; decide))

theorem Link.back (v : Link Γ g h b) (x : Fin n) :
    Move Γ (entry h b x) (entry g b x) 67130 :=
  fun _ _ => (v.atValue x).right (fit (by simp only [depth_and,depth,entryDepth]; decide))

theorem unary {k t u : HF.Formula (n+1)} (v : Access Γ g h i)
    (build : Link (andF (.mem 0 i.succ) k :: Γ.map (rename Fin.succ))
      g.succ h.succ 0 →
      Move (andF (.mem 0 i.succ) k :: Γ.map (rename Fin.succ)) t u 68000) :
    Move Γ (ex (andF (andF (.mem 0 i.succ) k) t))
      (ex (andF (andF (.mem 0 i.succ) k) u)) 68500 := by
  refine (Move.someAt (Move.given (d:=68000) ?_)).widen (by decide)
  intro z
  let w := andF (.mem 0 i.succ) k
  have t : Pf (w :: Γ.map (rename Fin.succ)) w 0 := get List.mem_cons_self
  exact build (v.fresh.atKey w (pad (t.left (fit (z.trans (by decide)))) (by decide)))

def bothKeys (i : Fin n) (k : HF.Formula (n+2)) :=
  andF (.mem 1 i.succ.succ) (andF (.mem 0 i.succ.succ) k)

theorem binary {k t u : HF.Formula (n+2)} (v : Access Γ g h i)
    (build : ∀ {Θ : List (HF.Formula (n+2))},
      Link Θ g.succ.succ h.succ.succ 1 → Link Θ g.succ.succ h.succ.succ 0 →
      Move Θ t u 68000) :
    Move Γ (ex (ex (andF (bothKeys i k) t))) (ex (ex (andF (bothKeys i k) u))) 68500 := by
  refine (Move.someAt (Move.someAt (Move.given (d:=68000) ?_))).widen (by decide)
  intro z
  let w := bothKeys i k
  have t : Pf (w :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)) w 0 := get List.mem_cons_self
  have s := fit (z.trans (by decide : 2000 ≤ 4000))
  have a := t.left s
  have b := t.right s
  have y := b.left (fit (by unfold bothKeys at z; rw [depth_and] at z; omega))
  exact build (v.fresh.fresh.atKey w (pad a (by decide))) (v.fresh.fresh.atKey w y)

private theorem eight {r b c d e j k l b' c' d' e' j' k' l' : HF.Formula n}
    (v : Move Γ b b' 68500) (w : Move Γ c c' 68500) (x : Move Γ d d' 68500)
    (y : Move Γ e e' 68500) (u : Move Γ j j' 68500)
    (z : Move Γ k k' 68500) (t : Move Γ l l' 68500) :
    Move Γ (andF p (orF r (orF b (orF c (orF d (orF e (orF j (orF k l))))))))
      (andF p (orF r (orF b' (orF c' (orF d' (orF e' (orF j' (orF k' l')))))))) 70000 :=
  (Move.both (Move.refl _) (Move.either (Move.refl _) (Move.either v (Move.either w
    (Move.either x (Move.either y (Move.either u (Move.either z t)))))))).widen (by decide)

theorem preserved (v : Access Γ g h i) (U D x : Fin n) :
    Move Γ (step U D g i x) (step U D h i x) 70000 := by
  rw [stepEq,stepEq]
  unfold Decoder.test
  apply eight
  · apply unary v
    intro u
    exact (Move.neg (u.back _)).widen (by decide)
  · apply binary v
    intro Θ u w
    exact (Move.both (u.out _) (w.out _)).widen (by decide)
  · apply binary v
    intro Θ u w
    exact (Move.either (u.out _) (w.out _)).widen (by decide)
  · apply binary v
    intro Θ u w
    exact (Move.arrow (u.back _) (w.out _)).widen (by decide)
  · apply binary v
    intro Θ u w
    exact (Move.both (Move.arrow (u.back _) (w.out _))
      (Move.arrow (w.back _) (u.out _))).widen (by decide)
  · apply unary v
    intro u
    exact (Move.allAt (Move.arrow (Move.refl _)
      (Move.allAt (Move.arrow (Move.refl _) (u.fresh.fresh.out 0))))).widen (by decide)
  · apply unary v
    intro u
    exact (Move.someAt (Move.both (Move.refl _)
      (Move.someAt (Move.both (Move.refl _) (u.fresh.fresh.out 0))))).widen (by decide)

theorem congruent : Congruent := by
  intro n Γ U D i g h x p a
  have m := preserved (g:=g) (h:=h) (i:=i) (Γ:=Γ) ⟨p⟩ U D x
  exact pad (ap (m ((stepDepth ..).le.trans (by decide))
    ((stepDepth ..).le.trans (by decide))) a) (by decide)

theorem mp (p : Needed) (arith : Arithmetic) (inv : Invert) :
    Children.D (.eq 5 3 :: Rejection.tableOf laws)
      (Recognize.twoChildren Recognize.site 10 9 7) Recognize.budget :=
  fromArithmetic p arith congruent inv

end Q5Bounds.Frontend.SetProof.Row.MP
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPAgreement

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
section


/-! # Inversion of the implication step from numerical parser laws -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q r : HF.Formula n} {U D g h a b c i j x s : Fin n}

open DecoderLookup (entryDepth orDepth)
open private Decoder.test from Hub.ClassCost
variable {y : Fin n}

structure Key (Γ : List (HF.Formula n)) (U D c b a : Fin n) : Prop where
  ctx : Context Γ U
  top : Pf Γ (number c) 512
  left : Pf Γ (number b) 512
  right : Pf Γ (number a) 512
  parse : Pf Γ (readImp D c b a) 96

theorem Key.map (v : Key Γ U D c b a) (k : Force.extend f Γ Δ) :
    Key Δ (f U) (f D) (f c) (f b) (f a) := by
  have w := carry k v.parse
  rw [readImp,Line.rename_comp,Decoder.four_map] at w
  exact ⟨v.ctx.map k,numMap k v.top,numMap k v.left,numMap k v.right,w⟩

theorem Key.fresh (v : Key Γ U D c b a) :
    Key (Γ.map (rename Fin.succ)) U.succ D.succ c.succ b.succ a.succ :=
  v.map (f:=Fin.succ) (fun _ h => List.mem_map_of_mem h)

/-- Only parsing tests occur here. There are no history or valuation arguments. -/
structure Tags : Prop where
  atom : ∀ {n : Nat} {Γ : List (HF.Formula n)} {U D c b a : Fin n},
    Key Γ U D c b a → Pf Γ (rename (two D c) decoder.atomic) 72 → Pf Γ .bot (2^225)
  unary : ∀ {n : Nat} {Γ : List (HF.Formula n)} {U D c b a x : Fin n} {k : Nat},
    Key Γ U D c b a → k ∈ [4,9,10] →
    Pf Γ (rename (three D c x) (unaryF k)) 72 → Pf Γ .bot (2^225)
  binary : ∀ {n : Nat} {Γ : List (HF.Formula n)} {U D c b a x y : Fin n} {k : Nat},
    Key Γ U D c b a → k ∈ [5,6,8] →
    Pf Γ (rename (Decoder.four D c x y) (binaryF k)) 72 → Pf Γ .bot (2^225)
  unique : ∀ {n : Nat} {Γ : List (HF.Formula n)} {U D c b a x y : Fin n},
    Key Γ U D c b a → Pf Γ (readImp D c x y) 72 →
    Pf Γ (.eq x b) (2^225) ∧ Pf Γ (.eq y a) (2^225)

def bundle (g s c b a : Fin n) :=
  andF (.mem b c) (andF (.mem a c) ((entry g b s).imp (entry g a s)))

theorem bundleDepth (g s c b a : Fin n) : depth (bundle g s c b a) = 31 := by
  simp only [bundle,depth_and,depth,entryDepth]
  decide

theorem bundleMap (f : Fin n → Fin m) (g s c b a : Fin n) :
    rename f (bundle g s c b a) = bundle (f g) (f s) (f c) (f b) (f a) := by
  simp only [bundle,Line.rename_and,rename,Order.renameEntry]

private theorem equalAt (v : Key Γ U D c b a)
    (l : Pf Γ (.eq x b) (2^225)) (r : Pf Γ (.eq y a) (2^225))
    (h : Pf Γ (bundle g s c x y) 128) :
    Pf Γ (bundle g s c b a) (2^225+512) := by
  have t := v.ctx.env
  let m := Q5Bounds.Choice.SetForcing.Atomic.five g s c x y
  let j := Q5Bounds.Choice.SetForcing.Atomic.five g s c b a
  have idt (w : Fin n) : Pf Γ (.eq w w) (2^225+5) :=
    pad (Order.AtRank.refl (by decide) t w) (by decide)
  have d : Order.AtRank.Agree K Γ m j (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))))
    · exact ⟨idt g,idt g⟩
    · exact ⟨idt s,idt s⟩
    · exact ⟨idt c,idt c⟩
    · exact ⟨pad l (by decide),Order.AtRank.symm (by decide) t l⟩
    · exact ⟨pad r (by decide),Order.AtRank.symm (by decide) t r⟩
  have z := Order.AtRank.congr t (bundle 0 1 2 3 4)
    (by rw [bundleDepth]; decide) _ _ d (by decide)
  rw [bundleMap,bundleMap,bundleDepth] at z
  exact pad (ap z h) (by decide)

namespace Move

theorem split (l : Move Γ p r d) (u : Move Γ q r e) :
    Move Γ (orF p q) r (max d e+24) := by
  intro a b
  rw [orDepth] at a
  let w := r.imp .bot
  let Θ := w :: orF p q :: Γ
  have no : Pf Θ w 0 := get List.mem_cons_self
  have first : Pf Θ (p.imp r) d := extra _ (extra _ (l (by omega) b))
  have last : Pf Θ (q.imp r) e := extra _ (extra _ (u (by omega) b))
  have pre := ap (extra p first) (get (d:=0) List.mem_cons_self)
  have neg := Recognize.close (by omega) (of_decide_eq_true rfl) (ap (extra p no) pre)
  have hit : Pf Θ ((p.imp .bot).imp q) 0 := get (.tail _ List.mem_cons_self)
  have bad := ap no (ap last (ap hit neg))
  apply bad.impI.classical.impI.enlarge
  · simp only [price,depth,orDepth,w,Strong.K]
    omega
  · omega

theorem eliminate {x : HF.Formula (n+1)}
    (c : Move (Γ.map (rename Fin.succ)) x (rename Fin.succ q) d) :
    Move Γ (ex x) q (d+54) := by
  intro l r
  have h : Pf (ex x :: Γ) (ex x) 0 := get List.mem_cons_self
  have m := c (by rw [depth_ex] at l; omega) (by rw [depth_rename]; exact r)
  have k := ap (extra x (extra (rename Fin.succ (ex x)) m)) (get (d:=0) List.mem_cons_self)
  exact pad (Recognize.close l r (h.exE k (room (by omega)) (room (by omega)))) (by omega)

theorem reject (z : Pf (p :: Γ) .bot (2^225)) (a : depth p ≤ 2000)
    (b : depth q ≤ 2000) : Pf Γ (.imp p q) (2^225+12) := by
  have t := (extra (q.imp .bot) z).impI.classical
  apply t.impI.enlarge
  · simp only [price,depth,Strong.K]; omega
  · decide

end Move

private theorem parts (t : Pf Γ (andF p q) d) (h : depth (andF p q) ≤ 2000) :
    Pf Γ p (d+24) ∧ Pf Γ q (d+24) ∧ depth p ≤ 2000 ∧ depth q ≤ 2000 := by
  have z := fit (h.trans (by decide : 2000 ≤ 4000))
  exact ⟨t.left z,t.right z,by rw [depth_and] at h; omega,by rw [depth_and] at h; omega⟩

private theorem atomCase (T : Tags) (v : Key Γ U D c b a) {z : HF.Formula n} :
    Move Γ (andF (rename (two D c) decoder.atomic) z) q (2^225+12) := by
  intro i j
  apply Move.reject _ i j
  have t := (parts (get (Γ:=andF (rename (two D c) decoder.atomic) z :: Γ) (d:=0) List.mem_cons_self) i).1
  exact T.atom (v.map (Force.addContext _ _)) (pad t (by decide))

private theorem oneCase (T : Tags) (v : Key Γ U D c b a) {k : Nat} (w : k ∈ [4,9,10])
    {x : Fin n} {z : HF.Formula n} :
    Move Γ (andF (andF (.mem x c) (rename (three D c x) (unaryF k))) z) q (2^225+12) := by
  intro i j
  apply Move.reject _ i j
  let u := andF (andF (.mem x c) (rename (three D c x) (unaryF k))) z
  obtain ⟨t,_,h,_⟩ := parts (get (Γ:=u::Γ) (d:=0) List.mem_cons_self) i
  exact T.unary (x:=x) (v.map (Force.addContext _ _)) w (pad (parts t h).2.1 (by decide))

def testPair (c x y : Fin n) (p : HF.Formula n) :=
  andF (.mem x c) (andF (.mem y c) p)

private theorem pairCase (T : Tags) (v : Key Γ U D c b a) {k : Nat} (w : k ∈ [5,6,8])
    {x y : Fin n} {z : HF.Formula n} :
    Move Γ (andF (testPair c x y (rename (Decoder.four D c x y) (binaryF k))) z)
      q (2^225+12) := by
  intro i j
  apply Move.reject _ i j
  let u := andF (testPair c x y (rename (Decoder.four D c x y) (binaryF k))) z
  obtain ⟨t,_,h,_⟩ := parts (get (Γ:=u::Γ) (d:=0) List.mem_cons_self) i
  obtain ⟨_,p,_,h⟩ := parts t h
  exact T.binary (x:=x) (y:=y) (v.map (Force.addContext _ _)) w (parts p h).2.1

private theorem matched (T : Tags) (v : Key Γ U D c b a) {x y : Fin n} :
    Move Γ (andF (testPair c x y (readImp D c x y)) ((entry g x s).imp (entry g y s)))
      (bundle g s c b a) (2^225+514) := by
  intro i j
  let u := andF (testPair c x y (readImp D c x y)) ((entry g x s).imp (entry g y s))
  obtain ⟨t,z,h,_⟩ := parts (get (Γ:=u::Γ) (d:=0) List.mem_cons_self) i
  obtain ⟨l,p,_,h⟩ := parts t h
  obtain ⟨r,k,_,_⟩ := parts p h
  have w := v.map (Force.addContext Γ u)
  obtain ⟨e,f⟩ := T.unique w k
  have n := r.andI z (fit (by simp only [depth_and,depth,entryDepth]; decide))
  have m := l.andI n (fit (by simp only [depth_and,depth,entryDepth]; decide))
  exact Recognize.close i j (equalAt w e f (pad m (by decide)))

private theorem select {t α β γ δ ε ζ η θ : HF.Formula n}
    (a : Move Γ α q (2^225+12)) (b : Move Γ β q (2^225+12+54))
    (c : Move Γ γ q (2^225+12+54+54)) (l : Move Γ δ q (2^225+12+54+54))
    (i : Move Γ ε q (2^225+514+54+54)) (f : Move Γ ζ q (2^225+12+54+54))
    (j : Move Γ η q (2^225+12+54)) (k : Move Γ θ q (2^225+12+54)) :
    Move Γ (andF t (orF α (orF β (orF γ (orF δ (orF ε (orF ζ (orF η θ)))))))) q
      (2^226) := by
  intro u v
  have h := Move.split a (Move.split b (Move.split c (Move.split l (Move.split i
    (Move.split f (Move.split j k))))))
  rw [depth_and] at u
  have z := h (by omega) v
  let w := andF t (orF α (orF β (orF γ (orF δ (orF ε (orF ζ (orF η θ)))))))
  have y : Pf (w :: Γ) w 0 := get List.mem_cons_self
  have x := y.right (fit (by rw [depth_and]; omega))
  exact pad (Recognize.close (by rw [depth_and]; omega) v (ap (extra w z) x)) (by decide)

private theorem decode (T : Tags) (v : Key Γ U D c b a) (g s : Fin n) :
    Move Γ (step U D g c s) (bundle g s c b a) (2^226) := by
  rw [stepEq]
  unfold Decoder.test
  apply select
  · exact atomCase T v
  · exact Move.eliminate (oneCase T v.fresh (k:=4) (by decide))
  · exact Move.eliminate (Move.eliminate (pairCase T v.fresh.fresh (k:=5) (by decide)))
  · exact Move.eliminate (Move.eliminate (pairCase T v.fresh.fresh (k:=6) (by decide)))
  · apply Move.eliminate
    apply Move.eliminate
    rw [bundleMap,bundleMap]
    exact matched T v.fresh.fresh
  · exact Move.eliminate (Move.eliminate (pairCase T v.fresh.fresh (k:=8) (by decide)))
  · exact Move.eliminate (oneCase T v.fresh (k:=9) (by decide))
  · exact Move.eliminate (oneCase T v.fresh (k:=10) (by decide))

theorem Tags.invert (T : Tags) : Invert := by
  intro n Γ U D c b a g s A nc nb na t v
  have k : Key Γ U D c b a := ⟨A,nc,nb,na,t⟩
  have r := (bundleDepth g s c b a).le.trans (by decide : 31 ≤ 2000)
  have h := ap (decode T k g s ((stepDepth ..).le.trans (by decide)) r) v
  obtain ⟨l,q,_,e⟩ := parts h r
  obtain ⟨u,w,_,_⟩ := parts q e
  exact ⟨pad l (by decide),pad u (by decide),pad w (by decide)⟩

theorem numerical (p : Needed) (arith : Arithmetic) (t : Tags) :
    Children.D (.eq 5 3 :: Rejection.tableOf laws)
      (Recognize.twoChildren Recognize.site 10 9 7) Recognize.budget :=
  mp p arith t.invert

end Q5Bounds.Frontend.SetProof.Row.MP
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPZero
section


/-! # The two zero clauses of the registered arithmetic induction

Distributivity specializes to the empty sum and associativity to a
right-zero product. In both cases a graph fixes all proposed outputs
by the already closed product uniqueness theorem. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename)
open DecoderArithmetic
open DecoderLookup (mpDist mpAssoc)
open private Line.rename_plus Line.rename_prod Line.rename_comp
  from Hub.ClassCost
open private Unpair.plusDepth Unpair.prodDepth
  from Hub.CodeAddSeedMul
variable {n m k d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z u v i j p q w : Fin n}

namespace Ring
open Commutative (Facts)
open AddSeed (Pf Env ap get pad extra)

/-- A single equality result for every product with an empty right factor. -/
theorem input (s : Pf Γ (prodF x i p) 0) : Pf Γ (number x) 512 := by
  have t : Pf Γ (MulAdvance.product x i p) 0 := s
  exact pad (t.left (show price (MulAdvance.product x i p) ≤ AddSeed.K by
    rw [price,MulAdvance.productDepth]; decide)) (by decide)

theorem emptyOutput (A : Facts Γ) (e : Pf Γ (empty i) 24) (s : Pf Γ (prodF x i p) 0) :
    Pf Γ (.eq i p) 18148 := by
  have t := Commutative.productSeed A.data.basis.env (input s) e
  let v := prodF x i i
  have B := A.map (Force.addContext Γ v)
  have h := Unpair.LeftProof.sameMul (x:=x) (y:=i) (u:=i) B.data B.compare
    (get List.mem_cons_self) (extra v (pad s (by decide)))
  exact h.inlineProof t

private theorem shift (E : Env Γ) (a : Pf Γ (.eq x p) 18148)
    (b : Pf Γ (.eq y q) 18148) (c : Pf Γ (.eq z w) 18148) :
    AddAdvance.Agree Γ (three x y z) (three p q w) 18200 := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun t => t.elim0))
  · exact ⟨pad a (by decide),pad (E.symm a) (by decide)⟩
  · exact ⟨pad b (by decide),pad (E.symm b) (by decide)⟩
  · exact ⟨pad c (by decide),pad (E.symm c) (by decide)⟩

theorem distAtZero (A : Facts Γ) (e : Pf Γ (empty i) 24)
    (l : Pf Γ (prodF x i p) 0) (r : Pf Γ (prodF y i q) 0) (t : Pf Γ (prodF u i w) 0) :
    Pf Γ (plus p q w) 20000 := by
  have E := A.data.basis.env
  have z := Commutative.emptyNumber E e
  have b := Unpair.sumZero E (pad z (by decide)) e
  have eq := shift E (emptyOutput A e l) (emptyOutput A e r) (emptyOutput A e t)
  have h := AddAdvance.congrFull E (plus 0 1 2) (by rw [Unpair.plusDepth]; decide)
    _ _ eq (by decide)
  rw [Line.rename_plus,Line.rename_plus,Unpair.plusDepth] at h
  exact pad (ap h b) (by decide)

theorem assocAtZero (A : Facts Γ) (e : Pf Γ (empty i) 24)
    (l : Pf Γ (prodF x y u) 0) (r : Pf Γ (prodF y i p) 0) (t : Pf Γ (prodF u i w) 0) :
    Pf Γ (prodF x p w) 20000 := by
  have E := A.data.basis.env
  have b := Commutative.productSeed E (input l) e
  have eq := shift E (pad (E.refl x) (by decide)) (emptyOutput A e r) (emptyOutput A e t)
  have h := AddAdvance.congrFull E (prodF 0 1 2) (by rw [Unpair.prodDepth]; decide)
    _ _ eq (by decide)
  rw [Line.rename_prod,Line.rename_prod,Unpair.prodDepth] at h
  exact pad (ap h b) (by decide)

/-- A reusable closure for the two arithmetic clauses, at arbitrary rank. -/
structure Rows (Γ : List (HF.Formula n)) (i : Fin n) (k d : Nat) : Prop where
  dist : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {x y u p q w : Fin m}, Deriv Δ (plus x y u) k 0 → Deriv Δ (prodF x (f i) p) k 0 →
    Deriv Δ (prodF y (f i) q) k 0 → Deriv Δ (prodF u (f i) w) k 0 →
    Deriv Δ (plus p q w) k d
  assoc : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {x y u p w : Fin m}, Deriv Δ (rename (fun _ => x) mpDist) k 0 →
    Deriv Δ (prodF x y u) k 0 → Deriv Δ (prodF y (f i) p) k 0 →
    Deriv Δ (prodF u (f i) w) k 0 → Deriv Δ (prodF x p w) k d

private theorem under {P : HF.Formula (n+1)} (t : Build (Γ.map (rename Fin.succ)) P k d) :
    Build Γ (.all P) k (d+4) := by
  intro b
  have r := b
  rw [price,depth] at r
  exact (t (by unfold price; omega)).allI.enlarge (max_le le_rfl b) le_rfl

private theorem assumeAt {P Q : HF.Formula n} (t : Build (P :: Γ) Q k d) :
    Build Γ (.imp P Q) k (d+2) := by
  intro b
  have r := b
  rw [price,depth] at r
  exact (t (by unfold price; omega)).impI.enlarge (max_le le_rfl b) le_rfl

private theorem fresh {r : Fin n → Fin m} (v : Force.extend r Γ Δ) :
    Force.extend (Fin.succ ∘ r) Γ (Δ.map (rename Fin.succ)) := by
  intro p i
  rw [← Line.rename_comp]
  exact List.mem_map_of_mem (v _ i)

private theorem push {r : Fin n → Fin m} (v : Force.extend r Γ Δ) (P : HF.Formula m) :
    Force.extend r Γ (P :: Δ) := fun _ i => .tail _ (v _ i)

private theorem ax {P : HF.Formula n} (h : P ∈ Γ) : Deriv Γ P k 0 :=
  (Deriv.hyp h).enlarge (Nat.zero_le _) le_rfl

theorem Rows.distLaw (a : Rows Γ i k d) :
    Build Γ (rename (fun _ => i) mpDist) k (d+32) := by
  simp only [mpDist,rename,Line.rename_plus,Line.rename_prod]
  refine under (under (under (under (under (under
    (assumeAt (assumeAt (assumeAt (assumeAt (done ?_))))))))))
  have f := fresh (fresh (fresh (fresh (fresh (fresh (Force.sameContext Γ))))))
  exact a.dist (push (push (push (push f _) _) _) _) (x:=5) (y:=4) (u:=3)
    (ax (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (ax (.tail _ (.tail _ List.mem_cons_self))) (ax (.tail _ List.mem_cons_self))
    (ax List.mem_cons_self)

theorem Rows.assocLaw (a : Rows Γ i k d) :
    Build Γ (rename (fun _ => i) mpAssoc) k (d+28) := by
  simp only [mpAssoc,rename,Line.rename_prod,Line.rename_comp]
  refine under (assumeAt (under (under (under (under
    (assumeAt (assumeAt (assumeAt (done ?_)))))))))
  have f := fresh (Force.sameContext Γ)
  have t := fresh (fresh (fresh (fresh (push f (rename (fun _ => 0) mpDist)))))
  refine a.assoc (push (push (push t _) _) _) (x:=4) (y:=3) (u:=2)
    ?_ (ax (.tail _ (.tail _ List.mem_cons_self))) (ax (.tail _ List.mem_cons_self))
    (ax List.mem_cons_self)
  apply ax
  have h := fresh (fresh (fresh (fresh (Force.sameContext
    (rename (fun _ => (0 : Fin (n+1))) mpDist :: Γ.map (rename Fin.succ))))))
  have j := h _ List.mem_cons_self
  rw [Line.rename_comp] at j
  exact .tail _ (.tail _ (.tail _ j))

theorem Rows.close (a : Rows Γ i k d) (h : 1000 ≤ k) :
    Deriv Γ (ringAt i) k (d+56) := by
  have s : price (ringAt i) ≤ k := by rw [price,ringDepth]; omega
  exact ((a.assocLaw.and a.distLaw) s).enlarge le_rfl (by omega)

theorem start (A : Facts Γ) (e : Pf Γ (empty i) 24) : Rows Γ i AddSeed.K 20000 := by
  constructor
  · intro m Δ f t x y u p q w _ l r z
    exact distAtZero (i:=f i) (A.map t) (Values.carry t e) l r z
  · intro m Δ f t x y u p w _ l r z
    exact assocAtZero (i:=f i) (A.map t) (Values.carry t e) l r z

end Ring

theorem ringZero {U : Fin n} (A : Context Γ U) (h : Strong.Pf Γ (empty i) 24) :
    Strong.Pf Γ (ringAt i) 20080 := by
  have b := A.facts.map (Force.addContext Γ (empty i))
  have m := Ring.start (i:=i) b (AddSeed.get List.mem_cons_self)
  exact ((m.close (by decide)).enlarge (show AddSeed.K ≤ Strong.K from by decide)
    le_rfl).inlineProof h

def Next : Prop := ∀ {n : Nat} {Γ : List (HF.Formula n)} {U i j : Fin n},
    Context Γ U → Strong.Pf Γ (successor i j) 24 → Strong.Pf Γ (number i) 512 →
    Strong.Pf Γ (number j) 512 → Strong.Pf Γ (ringAt i) 75 → Strong.Pf Γ (ringAt j) (2^227)

theorem arithmetic (next : Next) : Arithmetic :=
  ⟨fun A h _ => Strong.pad (ringZero A h) (by decide),next⟩

end Q5Bounds.Frontend.SetProof.Row.MP
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPZero

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPLaws
section


/-! # Local arithmetic rules for the joint induction in the MP row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Ring
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open DecoderArithmetic
open DecoderLookup (mpDist mpAssoc)
open private Line.rename_plus Line.rename_prod Line.rename_comp Line.rename_and
  from Hub.ClassCost
open private Unpair.plusDepth Unpair.prodDepth
  from Hub.CodeAddSeedMul
open Commutative (Facts)
open AddSeed (Pf Env ap get pad extra)
open Values (carry closedMap num succMap)
open Unpair (plusMap prodMap)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z u v i j p q w a b c : Fin n}

open private Unpair.Interchange.changeEnds
  from Hub.CodeSetupArithmetic

theorem distApply (l : Pf Γ (rename (fun _ => i) mpDist) 24)
    (s : Pf Γ (plus x y u) d) (t : Pf Γ (prodF x i p) d)
    (r : Pf Γ (prodF y i q) d) (h : Pf Γ (prodF u i w) d) :
    Pf Γ (plus p q w) (max 36 d + 4) := by
  let σ : Fin 7 → Fin n := Fin.cases w (Fin.cases q (Fin.cases p (Fin.cases u (three y x i))))
  have g := Deriv.specialiseBlock (n:=1) (m:=6) (ρ:=fun _ => i)
    (p:=.imp (plus 5 4 3) (.imp (prodF 5 6 2)
      (.imp (prodF 4 6 1) (.imp (prodF 3 6 0) (plus 2 1 0))))) l σ
    (Fin.cases rfl fun k => k.elim0) (by decide +kernel)
  simp only [rename,Line.rename_plus,Line.rename_prod] at g
  exact pad (ap (ap (ap (ap g s) t) r) h) (by omega)

theorem assocApply (l : Pf Γ (rename (fun _ => i) mpAssoc) 24)
    (v : Pf Γ (rename (fun _ => x) mpDist) 0) (t : Pf Γ (prodF x y u) 0)
    (r : Pf Γ (prodF y i p) 24) (h : Pf Γ (prodF u i w) 24) :
    Pf Γ (prodF x p w) 38 := by
  let body : HF.Formula 6 := .imp (prodF 4 3 2) (.imp (prodF 3 5 1)
    (.imp (prodF 2 5 0) (prodF 4 1 0)))
  have g := Deriv.specialiseBlock (n:=1) (m:=1) (ρ:=fun _ => i)
    (p:=.imp (rename (fun _ => 0) mpDist) (universals 2 4 body)) l (two x i)
    (Fin.cases rfl fun k => k.elim0) (by decide +kernel)
  rw [rename,Line.rename_comp] at g
  let σ : Fin 6 → Fin n := Fin.cases w (Fin.cases p (Fin.cases u (three y x i)))
  have z := Deriv.specialiseBlock (n:=2) (m:=4) (ρ:=two x i) (p:=body)
    (ap g v) σ (Fin.cases rfl (Fin.cases rfl fun k => k.elim0)) (by decide +kernel)
  simp only [body,rename,Line.rename_prod] at z
  exact ap (ap (ap z t) r) h

theorem previous (F : Facts Γ) (s : Pf Γ (successor i j) 24)
    (t : Pf Γ (prodF x i a) 24) (h : Pf Γ (prodF x j p) 0) :
    Pf Γ (plus a x p) 26048 := by
  have v := F.data.sum (Commutative.mulNumber t) (input h)
  refine Values.pick (p:=plus a x p) (e:=26000) Values.addSize v
    (by rw [Unpair.plusDepth]; decide) ?_
  intro m Δ f k z _ g
  rw [Line.rename_plus]
  have g' : Pf Δ (plus (f a) (f x) z) 24 := g
  have B := F.map k
  have j' := Unpair.LeftProof.move B.data (pad (prodMap k t) (by decide)) (succMap k s) g'
  let r := prodF (f x) (f j) z
  have C := B.map (Force.addContext Δ r)
  have e := Unpair.LeftProof.sameMul (x:=f x) (y:=f j) (u:=z) C.data C.compare
    (get List.mem_cons_self) (extra r (pad (prodMap k h) (by decide)))
  exact Unpair.LeftProof.moveOutput B.data.basis.env
    (pad (e.inlineProof j') (by decide)) (pad g' (by decide))

theorem exchange (F : Facts Γ) (H : Unpair.Interchange.Ind Γ)
    (r : Pf Γ (plus a b x) 48) (s : Pf Γ (plus a c y) 48) (t : Pf Γ (plus x c z) 48) :
    Pf Γ (plus y b z) 27119 := by
  have h := Unpair.Interchange.induct F.data F.compare F.addInd H a (Difference.guards s).2
  refine Unpair.Interchange.takeSums (p:=plus y b z) (e:=24000)
    (Unpair.Interchange.atValue h r) (by rw [Unpair.plusDepth]; decide) ?_
  intro m Δ f k u v l g w
  rw [Line.rename_plus]
  have B := F.map k
  have e := Unpair.LeftProof.sameAdd B.data B.compare (pad l (by decide)) (plusMap k s)
  have q := Unpair.LeftProof.sameAdd B.data B.compare (pad w (by decide)) (plusMap k t)
  exact Unpair.Interchange.changeEnds B.data.basis.env e q (pad g (by decide))

theorem commute (F : Facts Γ) (a : Pf Γ (plus x y z) 48) :
    Pf Γ (plus y x z) (2^219) :=
  Commutative.addSmall F.data F.compare F.left F.addInd F.ind (Difference.guards a).1
    (Difference.guards a).2 a

end Q5Bounds.Frontend.SetProof.Row.MP.Ring
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPLaws

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPSuccessor
section


/-! # Arithmetic at the successor of the MP induction index -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Ring
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open DecoderArithmetic
open DecoderLookup (mpDist mpAssoc)
open private Line.rename_plus Line.rename_prod Line.rename_comp Line.rename_and
  from Hub.ClassCost
open private Unpair.plusDepth Unpair.prodDepth
  from Hub.CodeAddSeedMul
open Commutative (Facts)
open AddSeed (Pf Env ap get pad extra)
open Values (carry closedMap num succMap)
open Unpair (plusMap prodMap)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z u v i j p q w a b c : Fin n}

private theorem swapAdd (F : Facts Γ) (a : Pf Γ (plus x y z) d) :
    Pf Γ (plus y x z) (d+2^219) := by
  let r := plus x y z
  have h := commute (x:=x) (y:=y) (z:=z) (F.map (Force.addContext Γ r))
    (get List.mem_cons_self)
  exact h.inlineProof a

private theorem switchAdd {e t : Nat} (F : Facts Γ) (H : Unpair.Interchange.Ind Γ)
    (r : Pf Γ (plus a b x) d) (s : Pf Γ (plus a c y) e) (u : Pf Γ (plus x c z) t) :
    Pf Γ (plus y b z) (d+(e+(t+27119))) := by
  let l := plus a b x
  let m := plus a c y
  let n := plus x c z
  have k := Force.comp (Force.addContext Γ l) (Force.comp
    (Force.addContext (l :: Γ) m) (Force.addContext (m :: l :: Γ) n))
  have h := exchange (a:=a) (b:=b) (c:=c) (x:=x) (y:=y) (z:=z)
    (F.map k) (closedMap k H) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact ((h.inlineProof (extra m (extra l u))).inlineProof (extra l s)).inlineProof r

private theorem arrange (F : Facts Γ) (H : Unpair.Interchange.Ind Γ)
    (l : Pf Γ (plus a b c) 40) (s : Pf Γ (plus x y u) 0)
    (t : Pf Γ (plus a x p) 26048) (r : Pf Γ (plus b y q) 26048)
    (v : Pf Γ (plus c u w) 26048) (k : Pf Γ (plus c x z) 24) :
    Pf Γ (plus p q w) (2^221+160000) := by
  have a₁ := switchAdd F H s (swapAdd F k) (swapAdd F v)
  have a₂ := switchAdd F H l t k
  have a₃ := switchAdd F H (swapAdd F a₂) r a₁
  exact pad (swapAdd F a₃) (by decide)

theorem distNext (F : Facts Γ) (H : Unpair.Interchange.Ind Γ)
    (s : Pf Γ (successor i j) 24) (ni : Pf Γ (number i) 512)
    (old : Pf Γ (rename (fun _ => i) mpDist) 24)
    (sum : Pf Γ (plus x y u) 0) (l : Pf Γ (prodF x j p) 0)
    (r : Pf Γ (prodF y j q) 0) (t : Pf Γ (prodF u j w) 0) :
    Pf Γ (plus p q w) (2^222) := by
  refine pad (Values.pick (p:=plus p q w) (e:=2^221+160144) Values.mulSize
    (F.data.mulAt (input l) ni) (by rw [Unpair.plusDepth]; decide) ?_) (by decide)
  intro m Δ f k a _ la
  rw [Line.rename_plus]
  refine Values.pick (p:=plus (f p) (f q) (f w)) (e:=2^221+160096) Values.mulSize
    ((F.map k).data.mulAt (num k (input r)) (num k ni)) (by rw [Unpair.plusDepth]; decide) ?_
  intro o Θ g h b _ rb
  rw [Line.rename_plus]
  have e := Force.comp k h
  refine Values.pick (p:=plus (g (f p)) (g (f q)) (g (f w))) (e:=2^221+160048)
    Values.mulSize ((F.map e).data.mulAt (num e (input t)) (num e ni))
    (by rw [Unpair.plusDepth]; decide) ?_
  intro v Λ u' j' c nc tc
  rw [Line.rename_plus]
  have m₁ := Force.comp e j'
  have B := F.map m₁
  have l₁ : Pf Λ (prodF (u' (g (f x))) (u' (g (f i))) (u' (g a))) 24 :=
    Values.relMap j' (Values.relMap h la)
  have r₁ : Pf Λ (prodF (u' (g (f y))) (u' (g (f i))) (u' b)) 24 := Values.relMap j' rb
  have t₁ : Pf Λ (prodF (u' (g (f u))) (u' (g (f i))) c) 24 := tc
  have d₁ := carry m₁ old
  rw [Line.rename_comp] at d₁
  have z := distApply d₁ (pad (plusMap j' (plusMap h (plusMap k sum))) (by decide : 0 ≤ 24)) l₁ r₁ t₁
  have v₁ := previous B (succMap m₁ s) l₁ (prodMap j' (prodMap h (prodMap k l)))
  have v₂ := previous B (succMap m₁ s) r₁ (prodMap j' (prodMap h (prodMap k r)))
  have v₃ := previous B (succMap m₁ s) t₁ (prodMap j' (prodMap h (prodMap k t)))
  refine Values.pick (p:=plus (u' (g (f p))) (u' (g (f q))) (u' (g (f w))))
    (e:=2^221+160000) Values.addSize (B.data.sum (pad nc (by decide)) (num m₁ (input l)))
    (by rw [Unpair.plusDepth]; decide) ?_
  intro n' Ψ f' a' w' _ last
  rw [Line.rename_plus]
  exact arrange (z:=w') (B.map a') (closedMap (Force.comp m₁ a') H) (plusMap a' z)
    (plusMap a' (plusMap m₁ sum)) (plusMap a' v₁) (plusMap a' v₂) (plusMap a' v₃) last

private theorem finishAssoc (F : Facts Γ)
    (guard : Pf Γ (rename (fun _ => x) mpDist) 0)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (na : Pf Γ (number a) 512) (np : Pf Γ (number p) 512)
    (u₁ : Pf Γ (prodF x a b) 38) (u₂ : Pf Γ (prodF x y u) 0)
    (u₃ : Pf Γ (prodF x p z) 24) (s : Pf Γ (plus a y p) 26048)
    (t : Pf Γ (plus b u w) 26048) : Pf Γ (prodF x p w) (2^220+52052) := by
  have l := Commutative.mul F.data F.compare F.left F.addInd F.ind nx na (pad u₁ (by decide))
  have r := Commutative.mul F.data F.compare F.left F.addInd F.ind nx ny (pad u₂ (by decide))
  have m := Commutative.mul F.data F.compare F.left F.addInd F.ind nx np (pad u₃ (by decide))
  have v := distApply (pad guard (by decide)) (pad s (by decide : 26048 ≤ 2^220)) l r m
  let h := plus b u z
  let k := plus b u w
  have B := (F.map (Force.addContext Γ h)).map (Force.addContext (h :: Γ) k)
  have e := Unpair.LeftProof.sameAdd (x:=b) (y:=u) (u:=z) (v:=w) B.data B.compare
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have c := Unpair.LeftProof.moveProduct B.data.basis.env e (extra k (extra h (pad u₃ (by decide))))
  exact (c.inlineProof (extra h t)).inlineProof v

theorem assocNext (F : Facts Γ)
    (s : Pf Γ (successor i j) 24) (ni : Pf Γ (number i) 512)
    (old : Pf Γ (rename (fun _ => i) mpAssoc) 24)
    (guard : Pf Γ (rename (fun _ => x) mpDist) 0)
    (l : Pf Γ (prodF x y u) 0) (r : Pf Γ (prodF y j p) 0) (t : Pf Γ (prodF u j w) 0) :
    Pf Γ (prodF x p w) (2^222) := by
  refine pad (Values.pick (p:=prodF x p w) (e:=2^220+52148) Values.mulSize
    (F.data.mulAt (input r) ni) (by rw [Unpair.prodDepth]; decide) ?_) (by decide)
  intro m Δ f k a na ra
  rw [Line.rename_prod]
  refine Values.pick (p:=prodF (f x) (f p) (f w)) (e:=2^220+52100) Values.mulSize
    ((F.map k).data.mulAt (num k (input t)) (num k ni)) (by rw [Unpair.prodDepth]; decide) ?_
  intro o Θ g h b _ tb
  rw [Line.rename_prod]
  have e := Force.comp k h
  have B := F.map e
  have r₁ : Pf Θ (prodF (g (f y)) (g (f i)) (g a)) 24 := Values.relMap h ra
  have t₁ : Pf Θ (prodF (g (f u)) (g (f i)) b) 24 := tb
  have d₁ := carry e old
  have d₂ := carry e guard
  rw [Line.rename_comp] at d₁ d₂
  have row := assocApply d₁ d₂ (prodMap h (prodMap k l)) r₁ t₁
  have v₁ := previous B (succMap e s) r₁ (prodMap h (prodMap k r))
  have v₂ := previous B (succMap e s) t₁ (prodMap h (prodMap k t))
  have np := Commutative.mulNumber (pad r (by decide))
  refine Values.pick (p:=prodF (g (f x)) (g (f p)) (g (f w))) (e:=2^220+52052)
    Values.mulSize (B.data.mulAt (num e (input l)) (num e np)) (by rw [Unpair.prodDepth]; decide) ?_
  intro n' Ψ f' a' z _ last
  rw [Line.rename_prod]
  have m₁ := Force.comp e a'
  have d₃ := carry m₁ guard
  rw [Line.rename_comp] at d₃
  exact finishAssoc (z:=z) (F.map m₁) d₃ (num a' (num h (num k (input l)))) (num a' (num h (num k (input r))))
    (pad (num a' (num h na)) (by decide)) (num a' (num h (num k np))) (prodMap a' row) (prodMap a' (prodMap h (prodMap k l))) last
    (plusMap a' v₁) (plusMap a' v₂)

theorem advance (F : Facts Γ) (H : Unpair.Interchange.Ind Γ)
    (s : Pf Γ (successor i j) 24) (ni : Pf Γ (number i) 512)
    (h : Pf Γ (ringAt i) 0) : Rows Γ j AddSeed.K (2^222) := by
  have b : price (ringAt i) ≤ AddSeed.K := by rw [price,ringDepth]; decide
  constructor
  · intro m Δ f k x y u p q w a v r z
    have old := carry k (h.right b)
    rw [Line.rename_comp] at old
    exact distNext (F.map k) (closedMap k H) (succMap k s) (num k ni) old a v r z
  · intro m Δ f k x y u p w g l r t
    have old := carry k (h.left b)
    rw [Line.rename_comp] at old
    exact assocNext (F.map k) (succMap k s) (num k ni) old g l r t

theorem successorLaw : Next := by
  intro n Γ U i j A s ni _ h
  have H : Unpair.Interchange.Ind Γ := A.laws (Values.sep (Unpair.Interchange.point 1 0))
    (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  let l := successor i j
  let r := number i
  let b := ringAt i
  have k := Force.comp (Force.addContext Γ l) (Force.comp
    (Force.addContext (l :: Γ) r) (Force.addContext (r :: l :: Γ) b))
  have m := advance (i:=i) (j:=j) (A.facts.map k) (closedMap k H)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have v := (m.close (by decide)).enlarge (show AddSeed.K ≤ Strong.K from by decide) le_rfl
  exact Strong.pad (((v.inlineProof (Strong.extra r (Strong.extra l h))).inlineProof
    (Strong.extra l ni)).inlineProof s) (by decide)

theorem arithmeticProof : Arithmetic := arithmetic successorLaw

end Q5Bounds.Frontend.SetProof.Row.MP.Ring
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPSuccessor

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPSplit
section


/-! # Numerical assumptions of the MP parse

Unpair v into l and r. Split each of l and r into a head and payload,
and each head into an index and formula. Thus the formulas B,C are
already named, including C when the implication test fails. In the
latter case the badMP report reads the right header as a pair and
the positive comparison in badMP would identify C as J(7,J(B,F)).
Use the negative of that comparison for the report.

The small context keeps arithmetic, the old root and the five graph
rows. It contains no decoder book or screen. Keep the denial of
rejection in the conclusion until after eliminating all ten witnesses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_pair
  Line.rename_num from Hub.ClassCost
open DecoderArithmetic (components unpair Closed)
open Prepared (telescope shiftSlots)
open Definable (pairAt reach head follows)
open Recognize (site shape)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b c i j x y z t h k v l r : Fin n}

open private Input.liftClosed from Hub.CodeRowInputBook
open private DecoderArithmetic.eliminate DecoderArithmetic.Closed.map
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticSplit
open private renameId from Hub.CodeSetBlock
open Q5Bounds.Choice.SetForcing

abbrev Ξ := Rejection.rowOf laws
def base : List (HF.Formula 17) :=
  [number 12,number 16,pairAt Line.requestRoot 12 16,.eq 7 16,number 11,
   pairAt reach 7 11,number 6,number 5,number 4,shape 11 6 5 4,numeralF 3 28,.eq 5 3,
   number 10,pairAt head 11 10] ++ (NumberSetup.seed :: laws).map (Order.closed 17)

theorem closedIn {u : HF.Formula 0} (i : u ∈ NumberSetup.seed :: laws) :
    Order.closed 17 u ∈ base :=
  List.mem_append_right _ (List.mem_map_of_mem i)

theorem fromRow : ∀ p ∈ base, Pf branch p 288 := by
  have g := Rejection.atRow Ξ
  have i := Recognize.into (Row.opened Ξ) 7 Recognize.fields
  have h := carry i (Row.header Ξ).2
  have nt := carry i (Row.numeric Ξ).1
  have na := carry i (Row.numeric Ξ).2
  have rr := carry i (Row.details Ξ).path
  have hh := carry i (Row.details Ξ).header
  rw [Line.rename_number] at nt na
  rw [Children.renamePairAt] at rr hh
  have w := Recognize.numbers Ξ
  have supply {p : HF.Formula 17} {d : Nat} (a : Pf (Rejection.tableOf laws) p d)
      (h : d ≤ 288) : Pf branch p 288 := extra _ (pad a h)
  intro p hp
  rcases List.mem_append.mp hp with a | a
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact supply (Rejection.input g) (by decide)
    · exact supply (Rejection.root g).1 (by decide)
    · exact supply (Rejection.root g).2 (by decide)
    · exact supply h (by decide)
    · exact supply nt (by decide)
    · exact supply rr (by decide)
    · exact supply w.header (by decide)
    · exact supply w.tag (by decide)
    · exact supply w.payload (by decide)
    · exact supply w.node (by decide)
    · exact supply w.base (by decide)
    · exact get List.mem_cons_self
    · exact supply na (by decide)
    exact supply hh (by decide)
  obtain ⟨u,j,rfl⟩ := List.mem_map.mp a
  rcases List.mem_cons.mp j with rfl|j
  · exact extra _ (Input.seedFromBook (f:=Atomic.five (site 1) (site 2) (site 3)
      (site 4) (site 5)) g.valid)
  have s := Input.openedAt Ξ _ (List.mem_map_of_mem j)
  rw [Input.liftClosed] at s
  have w := i _ s
  rw [Input.liftClosed] at w
  exact get (.tail _ w)

theorem arithmetic :
    DecoderArithmetic.Commutative.Facts base ∧ Closed base unpair := by
  have i : ∀ p ∈ DecoderArithmetic.Commutative.rowTheory 5, p ∈ Ξ :=
    fun _ j => .tail _ (.tail _ j)
  have F := DecoderArithmetic.Commutative.rowFacts i
  have j : ∀ p ∈ Input.arithmetic 5, p ∈ Ξ :=
    fun _ h => i _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))))
  obtain ⟨_,sep,_,C⟩ := Input.rowData j
  have e : Force.extend (fun _ => 0) (Input.augmented Ξ) base := by
    intro p hp
    change p ∈ (NumberSetup.seed :: laws).map (Order.closed 5) at hp
    obtain ⟨u,a,rfl⟩ := List.mem_map.mp hp
    rw [Input.liftClosed]
    exact closedIn a
  have B := F.map e
  exact ⟨B, DecoderArithmetic.Unpair.split B.data.basis.env B.data.seed
    (DecoderArithmetic.Values.closedMap e (.tail _ sep))
    (DecoderArithmetic.Unpair.next B.data (C.map e) B.left)⟩

abbrev fork (Γ : List (HF.Formula n)) (z : Fin n) :=
  components (1 : Fin (n+2)) 0 (shiftSlots n 2 z) :: Γ.map (rename (shiftSlots n 2))

theorem into (Γ : List (HF.Formula n)) (z : Fin n) :
    Force.extend (shiftSlots n 2) Γ (fork Γ z) :=
  fun _ h => .tail _ (List.mem_map_of_mem h)

abbrev one := fork base 4
abbrev twoL := fork one 1
abbrev threeL := fork twoL 1
abbrev fourR := fork threeL 4
abbrev allRows := fork fourR 1

def goal (ρ : Fin 17 → Fin n) :=
  HF.Formula.imp ((Recognize.rejectAt (ρ 12)).imp .bot) (rename ρ (Children.bindSlots 4 parsed))

theorem goalSize (ρ : Fin 17 → Fin n) : price (goal ρ)+64 ≤ Strong.K := by
  have h := Rejection.searchSmall
  have t := parsedDepth
  change price (.imp ((Recognize.rejectAt (ρ 12)).imp .bot)
    (rename ρ (telescope 17 4 parsed)))+64 ≤ Strong.K
  simp only [price,depth,Recognize.rejectAt,depth_rename,Prepared.telescopeDepth,Strong.K]
  omega

abbrev B := 2^244
theorem split (ρ : Fin 17 → Fin n) (a : Closed Γ unpair) (h : Pf Γ (number z) 512)
    (t : Pf (fork Γ z) (goal (shiftSlots n 2 ∘ ρ)) (B+d)) :
    Pf Γ (goal ρ) (B+(d+99)) := by
  have l := DecoderArithmetic.eliminate (u:=ex (ex (components 1 0 2))) a
    (by decide +kernel) (pad h (by decide))
  rw [Line.rename_ex,Line.rename_ex,components,Line.rename_and,Line.rename_number,
    Line.rename_and,Line.rename_number,Line.rename_pair] at l
  let g := shiftSlots n 2
  let u := components (1 : Fin (n+2)) 0 (g z)
  have m : Pf Γ (telescope n 2 u) (B+3) := l
  have c : Pf (fork Γ z) (rename g (goal ρ)) (B+d) := by
    simp only [goal,Recognize.rejectAt,rename,Line.rename_comp]
    exact t
  have b : price (telescope n 2 u)+64 ≤ Strong.K := by
    change price (DecoderArithmetic.Unpair.hit z)+64 ≤ Strong.K
    rw [price,DecoderArithmetic.Unpair.hitDepth]
    decide
  exact pad (Prepared.openBlock m c b (goalSize ρ)) (by omega)

theorem parts (Γ : List (HF.Formula n)) (z : Fin n) :
    Pf (fork Γ z) (number 1) 24 ∧ Pf (fork Γ z) (number 0) 48 ∧
    Pf (fork Γ z) (pairF 1 0 (shiftSlots n 2 z)) 48 := by
  have a : Pf (fork Γ z) (components 1 0 (shiftSlots n 2 z)) 0 := get List.mem_cons_self
  have b : price (components (1 : Fin (n+2)) 0 (shiftSlots n 2 z)) ≤ Strong.K := by
    have h := DecoderArithmetic.Unpair.hitDepth z
    rw [DecoderArithmetic.Unpair.hit,depth_ex,depth_ex] at h
    exact fit (by change depth (components 1 0 z.succ.succ) ≤ 4000; omega)
  have r : price (andF (number (0 : Fin (n+2))) (pairF 1 0 (shiftSlots n 2 z))) ≤ Strong.K := by
    rw [price,components,depth_and] at b
    unfold price
    omega
  exact ⟨a.left b,(a.right b).left r,(a.right b).right r⟩

abbrev lastMap := shiftSlots 25 2 ∘ shiftSlots 23 2 ∘ shiftSlots 21 2 ∘
  shiftSlots 19 2 ∘ shiftSlots 17 2

theorem assemble (w : Pf allRows (goal lastMap) B) : Needed := by
  have a := arithmetic.2
  have b := DecoderArithmetic.Closed.map a (into base 4)
  have c := DecoderArithmetic.Closed.map b (into one 1)
  have d := DecoderArithmetic.Closed.map c (into twoL 1)
  have e := DecoderArithmetic.Closed.map d (into threeL 4)
  have nv : Pf base (number 4) 512 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))))
  have nr := numMap (into twoL 1) (numMap (into one 1) (parts base 4).2.1)
  have t : Pf base (goal id) (B+495) := by
    apply split (d:=396) id a nv
    apply split (d:=297) _ b (pad (parts base 4).1 (by decide))
    apply split (d:=198) _ c (pad (parts one 1).1 (by decide))
    apply split (d:=99) _ d (pad nr (by decide))
    exact split (d:=0) _ e (pad (parts threeL 4).1 (by decide)) w
  have h := t.supplyAll le_rfl fromRow
  rw [goal,renameId] at h
  exact pad (ap h (extra _ (Recognize.noReject Ξ))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness
end

/-! # Writing both compiled 'follows' edges at a tag-28 parent -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_pair
  Line.rename_num from Hub.ClassCost
open DecoderArithmetic (components unpair Closed)
open Prepared (telescope shiftSlots)
open Definable (pairAt reach head follows)
open Recognize (site shape)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b c i j x y z t h k v l r : Fin n}

open DecoderArithmetic (Build done Trace choose)
open Definable (Formula Term edge)

private theorem left (u : Build Γ p Strong.K d) (b : depth q ≤ 2000) :
    Build Γ (orF p q) Strong.K (d+13) := by
  intro h
  have w : price p ≤ Strong.K := by
    change price (.imp (.imp p .bot) q) ≤ Strong.K at h
    rw [price,depth,depth] at h
    unfold price
    omega
  let no := p.imp .bot
  have l : Pf (no :: Γ) no 0 := get List.mem_cons_self
  have t := extra (q.imp .bot) (ap l (extra no (u w)))
  apply t.impI.classical.impI.enlarge _ (by omega)
  change price (.imp (.imp p .bot) q) ≤ Strong.K at h
  simp only [no,price,depth,Strong.K] at h w ⊢
  omega

private theorem right (u : Build Γ q Strong.K d) : Build Γ (orF p q) Strong.K (d+2) := by
  intro h
  have w : price q ≤ Strong.K := by
    change price (.imp (.imp p .bot) q) ≤ Strong.K at h
    rw [price,depth] at h
    unfold price
    omega
  exact (extra (p.imp .bot) (u w)).impI.enlarge (max_le le_rfl h) le_rfl

private theorem eitherSide (ρ : Fin 7 → Fin n) (E : Order.EqEnv Γ)
    (i : ρ 6 = ρ 1 ∨ ρ 6 = ρ 0) :
    Build Γ ((Formula.or (.eq (.var 1) (.var 6)) (.eq (.var 0) (.var 6))).compile ρ)
      Strong.K 145 := by
  have refl (x : Fin n) : Pf Γ (.eq x x) 96 := pad (Order.AtRank.refl (by decide) E x) (by decide)
  have eq : Trace Γ ρ Strong.K 96 (.var 6) (ρ 6) := .var 6 (refl _)
  rw [Formula.compile]
  rcases i with i | i
  · have a : Trace Γ ρ Strong.K 96 (.var 1) (ρ 6) := .var 1 (by rw [i]; exact refl _)
    exact left (a.equal eq) (of_decide_eq_true rfl)
  have a : Trace Γ ρ Strong.K 96 (.var 0) (ρ 6) := .var 0 (by rw [i]; exact refl _)
  intro sm
  exact pad (right (a.equal eq) sm) (by decide)

private theorem edgeProof (E : Order.EqEnv Γ) {σ : Fin 5 → Fin n}
    (i : σ 4 = l ∨ σ 4 = r) (a : Pf Γ (number l) 24) (b : Pf Γ (number r) 48)
    (p : Pf Γ (pairF l r (σ 0)) 48)
    (m : Pf Γ (.eq z (σ 1)) 5) (f : Pf Γ (numeralF z 28) 96) :
    Build Γ ((edge 1 0 4).compile σ) Strong.K 302 := by
  let η : Fin 6 → Fin n := Fin.cases l σ
  let ρ : Fin 7 → Fin n := Fin.cases r η
  have refl (x : Fin n) : Pf Γ (.eq x x) 96 := pad (Order.AtRank.refl (by decide) E x) (by decide)
  have t : Trace Γ ρ Strong.K 96 (.var 2) (σ 0) := .var 2 (refl _)
  have s : Trace Γ ρ Strong.K 96 (.pair (.var 1) (.var 0)) (σ 0) :=
    .pair (.var 1 (refl l)) (.var 0 (refl r)) (pad p (by decide))
  have u : Trace Γ ρ Strong.K 96 (.var 3) z := .var 3 (pad m (by decide))
  have v : Trace Γ ρ Strong.K 96 (.lit 28) z := .lit 28 f
  unfold edge
  rw [Formula.compile]
  intro sm
  refine right (choose (e:=264) σ a (choose (e:=228) η b ?_)) sm
  · rw [Formula.compile]
    have d := depth_rename ρ ((Formula.and (.eq (.var 3) (.lit 31)) (.eq (.var 0) (.var 6))).compile (id : Fin 7 → Fin 7))
    rw [Children.renameFormula,Function.comp_id] at d
    exact (t.equal s).and (left ((u.equal v).and (eitherSide ρ E i)) (d.le.trans (by decide +kernel)))

def link (x y : Fin n) := pairAt (follows 0 1) x y

theorem linkSmall (t y : Fin n) : depth (link t y) ≤ 800 := by
  have h := depth_rename (two t y) (link (0 : Fin 2) 1)
  rw [link,Children.renamePairAt] at h
  exact h.le.trans (by decide +kernel)

theorem edgeAt (E : Order.EqEnv Γ) (i : y = l ∨ y = r)
    (nh : Pf Γ (number h) 96) (nk : Pf Γ (number k) 96) (nv : Pf Γ (number v) 96)
    (s : Pf Γ (shape t h k v) 96) (a : Pf Γ (number l) 24) (b : Pf Γ (number r) 48)
    (p : Pf Γ (pairF l r v) 48) (m : Pf Γ (.eq z k) 5) (f : Pf Γ (numeralF z 28) 96) :
    Pf Γ (link t y) 434 := by
  let σ := two t y
  let η : Fin 3 → Fin n := Fin.cases h σ
  let τ : Fin 4 → Fin n := Fin.cases k η
  let ν : Fin 5 → Fin n := Fin.cases v τ
  have g := edgeProof (σ:=ν) E i a b p m f
  have u : Build Γ (link t y) Strong.K 434 := by
    unfold link pairAt follows
    refine choose (e:=398) σ nh (choose (e:=362) η nk (choose (e:=326) τ nv ?_))
    rw [Formula.compile]
    exact (done s).and g
  exact u (fit ((linkSmall t y).trans (by decide)))

end Q5Bounds.Frontend.SetProof.Row.MP.Witness
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPSplit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPPaths
section


/-! # Assembling the two children and the numerical implication

The last ten slots opened, newest first, are C,s,q,G,B,j,p,H,r,l.
Use the direct pair traces J(s,C)=G and J(G,q)=r for the second
header. The report detects a failed implication after both headers
have been read. The conclusion retains the original root, at slot 17.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_pair
  Line.rename_num from Hub.ClassCost
open DecoderArithmetic (components unpair Closed)
open Prepared (telescope shiftSlots)
open Definable (pairAt reach head follows)
open Recognize (site shape)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b c i j x y z t h k v l r : Fin n}

open Row.Rejection (Expand)
open MatrixEval.RejectPath
open DecoderArithmetic (Build done)
open Recognize (child)
open private Recognize.putFive from Hub.CodeLogicRowEquality

def alarm (z : Fin n) := rename (fun _ => z) (Line.searchF (report badMP))

def Report := Pf (((readImp 24 0 4 20).imp .bot) :: allRows) (alarm 22) (2^241)

def Smaller := ∀ y : Fin 19, y = 1 ∨ y = 0 → Pf one (.mem y 13) (2^230)

def Extend := ∀ y : Fin 19, y = 1 ∨ y = 0 →
    Pf (link 13 y :: HF.Formula.mem y 13 :: one) (pairAt reach 9 y) (2^240)

theorem promote (a : Pf Γ (alarm z) d) : Pf Γ (Recognize.rejectAt z) (d+1377) := by
  have w : Expand badMP badRule 15 :=
    (Expand.left badMP badUnary).chain (Expand.right badTag _)
  have t : Expand badMP badLine 28 := w.chain (Expand.left badRule badLogic)
  have c : Expand badMP unannotated 41 := t.chain (Expand.left badLine badVacuity)
  have v := (c.inReport.chain Rejection.outer).search.reindex (fun _ => z)
  exact v.use a (by rw [depth_rename]; exact Rejection.searchSmall)

private theorem linkAt {y : Fin 19} (i : y = 1 ∨ y = 0) : Pf one (link 13 y) 434 := by
  have k := into base 4
  have E := (arithmetic.1.map k).data.basis.env.toEqEnv
  have nh : Pf base (number 6) 96 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ List.mem_cons_self))))))
  have nk : Pf base (number 5) 96 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ List.mem_cons_self)))))))
  have nv : Pf base (number 4) 96 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))))
  have s : Pf base (shape 11 6 5 4) 96 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))
  have z : Pf base (numeralF 3 28) 96 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))))))
  have e : Pf base (.eq 5 3) 0 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))))
  have a := carry k s
  have b := carry k z
  rw [Rejection.renameShape] at a
  rw [Line.rename_num] at b
  obtain ⟨l,r,p⟩ := parts base 4
  have eq : Pf one (.eq 7 5) 0 := carry k e
  exact edgeAt (z:=5) (t:=13) E i (numMap k nh) (numMap k nk) (numMap k nv)
    a l r p (Order.AtRank.symm (by decide) E eq) b

theorem path (S : Smaller) (X : Extend) (y : Fin 19) (i : y = 1 ∨ y = 0) :
    Pf one (pairAt reach 9 y) (2^241) := by
  have a := (X y i).inlineProof (extra _ (linkAt i))
  exact pad (a.inlineProof (S y i)) (by decide)

theorem pairMap (k : Force.extend f Γ Δ) (a : Pf Γ (pairF x y z) d) :
    Pf Δ (pairF (f x) (f y) (f z)) d := by
  have b := carry k a
  rwa [Line.rename_pair] at b

theorem headAt {u : Fin n} (E : Order.EqEnv Γ)
    (a : Pf Γ (number j) 24) (b : Pf Γ (number v) 48)
    (l : Pf Γ (pairF j x u) 48) (r : Pf Γ (pairF u v y) 48) :
    Pf Γ (pairAt head y x) 300 := by
  have refl (z : Fin n) : Pf Γ (.eq z z) 48 :=
    pad (Order.AtRank.refl (by decide) E z) (by decide)
  have h := DecoderArithmetic.header refl (pad a (by decide)) b l r
  have t := depth_rename (two y x) (pairAt head (0 : Fin 2) 1)
  rw [Children.renamePairAt] at t
  exact h (fit (t.le.trans (by decide +kernel)))

end Q5Bounds.Frontend.SetProof.Row.MP.Witness
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPPaths
