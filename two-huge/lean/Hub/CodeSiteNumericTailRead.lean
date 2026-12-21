import Hub.CodeSiteRankCollectionListedNames
import Hub.CodeSitePositiveNumeric
import Hub.CodeRowMPReachModulusOpen
import Hub.CodeDecoderMonotoneRows
import Hub.CodeSitePositiveProofTail
import Hub.CodeRowDecoderWitness
import Hub.CodeRowLogicVacuous

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTailRead
section





/-! # Decoding a singleton answer at an arbitrary stack tail

All projection arguments refer to the unique address in W. Its leading
tag excludes every formula. A term at that address has program zero
and its result is the first component of the encoded assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf K pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open private Line.rename_pair Line.rename_num Line.rename_plus Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W w z a y i r t U x b p h l u v : Fin n}
  {P Q : HF.Formula n}

/-- The properties of the singleton needed to verify each law. -/
def Seed (Γ : List (HF.Formula n)) (W : Fin n) : Prop :=
  Base Γ ∧ ∃ U, Row.MP.Context Γ U ∧ ∃ z w a y i r t,
    AddSeed.Pf Γ (number z) 0 ∧ AddSeed.Pf Γ (numeralF z 0) 0 ∧
    AddSeed.Pf Γ (pairF w a y) 0 ∧ Address Γ 0 i z y w z r t ∧ SingleRow Γ W i

theorem Seed.map (B : Seed Γ W) (e : Force.extend g Γ Δ) : Seed Δ (g W) := by
  obtain ⟨A,U,C,z,w,a,y,i,r,t,nz,zero,st,addr,row⟩ := B
  have moved := DecoderArithmetic.Values.carry e st
  rw [Line.rename_pair] at moved
  exact ⟨A.map e,g U,C.map e,g z,g w,g a,g y,g i,g r,g t,DecoderArithmetic.Values.num e nz,
    Index.liftNum e zero,moved,addr.map e,row.map e⟩

private theorem project {f : Nat} (A : Base Γ) (eq : Pf Γ (.eq y t) d)
    (p : Pf Γ (pairF w a y) e) (q : Pf Γ (pairF z b t) f)
    (i j : Fin n) (side : (i = w ∧ j = z) ∨ (i = a ∧ j = b)) :
    Pf Γ (.eq i j) (d+e+f+2^225) := by
  let P := pairF w a y
  let Q := pairF z b t
  let R := HF.Formula.eq y t
  have m := Force.comp (Force.addContext Γ P) (Force.addContext _ Q)
  have h := Force.comp m (Force.addContext _ R)
  have r := Row.MP.Witness.Reach.Pure.pairProject (x:=w) (y:=a) (z:=y)
    (i:=z) (j:=b) (w:=t) (d:=0) (A.map h)
    (AddSeed.get List.mem_cons_self)
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) i j side
  have r' := r.enlarge (show AddSeed.K ≤ K by decide) le_rfl
  exact pad (((r'.inlineProof (extra Q (extra P eq))).inlineProof (extra P q)).inlineProof p)
    (by omega)

theorem Seed.noFormula (B : Seed Γ W) (E : Pf Γ (entryF 1 W p x b) 0) :
    Pf Γ .bot (2^229) := by
  obtain ⟨A,U,C,z,w,a,y,i,r,t,nz,zero,st,addr,row⟩ := B
  refine pad (withEntry (Q:=.bot) (d:=2^227) (by decide) E (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f e j h u v _ hit target
  have eq := (row.map e).only hit
  have label := project (A.map e) eq target.outer (addr.map e).outer h (f z) (.inl ⟨rfl,rfl⟩)
  exact pad (Row.MP.Tag.conflict (C.map e) (by decide) (by decide) (by decide)
    label target.label (addr.map e).label) (by decide)

private theorem readTerm (A : Base Γ) (row : SingleRow Γ W i)
    (addr : Address Γ 0 i z y w z r t) (E : Pf Γ (entryF 0 W p x b) 0)
    (sm : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → Pf Δ (.eq (g p) (g z)) (2^227) →
      Pf Δ (.eq (g x) (g y)) (2^227) → Pf Δ (.eq (g b) (g w)) (2^227) →
      Pf Δ (rename g Q) (2^228)) :
    Pf Γ Q (2^229) := by
  refine pad (withEntry (d:=2^228) (by decide) E sm ?_) (by decide)
  intro m Δ f e j h u v _ hit target
  have ref := addr.map e
  have eq := (row.map e).only hit
  have mid := project (A.map e) eq target.outer ref.outer u (f r) (.inr ⟨rfl,rfl⟩)
  have tail := project (A.map e) mid target.middle ref.middle v (f t) (.inr ⟨rfl,rfl⟩)
  refine go e ?_ ?_ ?_
  · exact pad (project (A.map e) mid target.middle ref.middle (f p) (f z) (.inl ⟨rfl,rfl⟩)) (by decide)
  · exact pad (project (A.map e) tail target.inner ref.inner (f x) (f y) (.inl ⟨rfl,rfl⟩)) (by decide)
  · exact pad (project (A.map e) tail target.inner ref.inner (f b) (f w) (.inr ⟨rfl,rfl⟩)) (by decide)

theorem Seed.head (B : Seed Γ W) (stack : Pf Γ (pairF l u x) 0)
    (E : Pf Γ (entryF 0 W p x b) 0) : Pf Γ (.eq b l) (2^229) := by
  obtain ⟨A,U,C,z,w,a,y,i,r,t,nz,zero,st,addr,row⟩ := B
  refine readTerm A row addr E (of_decide_eq_true rfl) ?_
  intro m Δ f e _ eq out
  have p₁ := carry e stack
  have p₂ := DecoderArithmetic.Values.carry e st
  rw [Line.rename_pair] at p₁ p₂
  have key := project (A.map e) eq p₁ (p₂.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
    (f l) (f w) (.inl ⟨rfl,rfl⟩)
  exact pad (Order.AtRank.trans (by decide) (A.map e).eq out
    (Order.AtRank.symm (by decide) (A.map e).eq key)) (by decide)

theorem Seed.noFunction (B : Seed Γ W) (tag : Pf Γ (numeralF h 2) 0)
    (node : Pf Γ (pairF h u p) 0) (E : Pf Γ (entryF 0 W p x b) 0) :
    Pf Γ .bot (2^229) := by
  obtain ⟨A,U,C,z,w,a,y,i,r,t,nz,zero,st,addr,row⟩ := B
  refine readTerm A row addr E (of_decide_eq_true rfl) ?_
  intro m Δ f e eq _ _
  have graph := carry e node
  rw [Line.rename_pair] at graph
  have p₀ := Tag.Scheme.zeroPair (A.map e) (DecoderArithmetic.Values.num e nz) (Index.liftNum e zero)
  have key := project (A.map e) eq graph p₀ (f h) (f z) (.inl ⟨rfl,rfl⟩)
  exact pad (Row.MP.Tag.conflict (C.map e) (by decide) (by decide) (by decide)
    key (Row.MP.Tag.mapLit e (pad tag (by decide))) (addr.map e).label) (by decide)

theorem Seed.noTail (B : Seed Γ W) (one : Pf Γ (numeralF l 1) 0)
    (sum : Pf Γ (plus v l u) 0) (node : Pf Γ (pairF h u p) 0)
    (E : Pf Γ (entryF 0 W p x b) 0) : Pf Γ .bot (2^229) := by
  obtain ⟨A,U,C,z,w,a,y,i,r,t,nz,zero,st,addr,row⟩ := B
  refine readTerm A row addr E (of_decide_eq_true rfl) ?_
  intro m Δ f e eq _ _
  have graph := carry e node
  rw [Line.rename_pair] at graph
  have p₀ := Tag.Scheme.zeroPair (A.map e) (DecoderArithmetic.Values.num e nz) (Index.liftNum e zero)
  have key := project (A.map e) eq graph p₀ (f u) (f z) (.inr ⟨rfl,rfl⟩)
  have lit := Row.MP.Tag.mapLit e one
  have size := Row.Recognize.numeralSize (i:=1) (by decide) (f l)
  rw [numeralF] at lit size
  refine pad (Row.Unary.Alignment.takeBoth (Q:=.bot) (d:=2^227+2^226)
    lit (size.trans (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j _ succ
  have k := Force.comp e j
  have D := A.map k
  have pos := AddAdvance.selfMember D.facts.data.basis.env (a:=0) (b:=(f l).succ)
    succ.arithmetic
  have add := carry k sum
  rw [Line.rename_plus] at add
  have lt := Row.MP.Strict.positive D.facts pos add.arithmetic
  have inc := Order.AtRank.mem (k:=K) (by decide) D.eq
    (Order.AtRank.refl (by decide) D.eq (f v).succ) (carry j key)
  have small := ap inc (lt.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
  have vac := Index.liftNum k zero
  rw [numeralF] at vac
  have no : Pf Θ ((HF.Formula.mem (f v).succ (f z).succ).imp .bot) 2 :=
    (vac.allE (f v).succ).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap no small) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTailRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRest
section


/-! # The six remaining laws of the numerical answer table

Each guard describes a numeral or the output of one arithmetic pairing.
The caller supplies a single representative of each literal in a code tree.
All rows share W, the sole free parameter of the resulting formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Source.Forcing.Arithmetic (prodF)
open Row.Propositional (law)
open private DecoderArithmetic.Unpair.plusDepth DecoderArithmetic.Unpair.prodDepth
  from Hub.CodeAddSeedMul
variable {n : Nat}

inductive Guard (n : Nat) where
  | lit (i : Fin n) (j : Fin 11)
  | pair (x y z : Fin n)

def Guard.test : Guard n → HF.Formula n
  | .lit i j => numeralF i j.val
  | .pair x y z => pairF x y z

theorem Guard.size (g : Guard n) : depth g.test ≤ 148 := by
  cases g with
  | lit i j =>
    have h := Row.Rejection.Probe.literalSizeAll i j.val
    rw [test]
    omega
  | pair x y z => rw [test,Row.MP.Tag.size]; decide

def guard (gs : List (Guard n)) (p : HF.Formula n) :=
  gs.foldr (fun g q => g.test.imp q) p

theorem guardSize (gs : List (Guard n)) {p : HF.Formula n} (h : depth p ≤ 228) :
    depth (guard gs p) ≤ 228 + gs.length := by
  induction gs with
  | nil => exact h
  | cons a l ih =>
    change depth (a.test.imp (guard l p)) ≤ _
    rw [depth,List.length_cons]
    have := a.size
    omega

inductive Kind where
  | add | mul | eq | lt

def Kind.relation (k : Kind) (b u v o : Fin n) : HF.Formula n :=
  match k with
  | .add => plus u v b
  | .mul => prodF u v b
  | .eq => law (.eq b o) (.eq u v)
  | .lt => law (.eq b o) (.mem u v)

theorem Kind.relationSize (k : Kind) (b u v o : Fin n) :
    depth (k.relation b u v o) ≤ 129 := by
  cases k with
  | add => rw [relation,DecoderArithmetic.Unpair.plusDepth]; decide
  | mul => rw [relation,DecoderArithmetic.Unpair.prodDepth]
  | eq | lt => exact of_decide_eq_true rfl

def Kind.second (k : Kind) (W y s b u o : Fin n) :=
  ex (andF (entryF 0 W.succ y.succ s.succ 0) (k.relation b.succ u.succ 0 o.succ))

def Kind.two (k : Kind) (W x y s b o : Fin n) :=
  ex (andF (entryF 0 W.succ x.succ s.succ 0)
    (k.second W.succ y.succ s.succ b.succ 0 o.succ))

theorem Kind.secondSize (k : Kind) (W y s b u o : Fin n) :
    depth (k.second W y s b u o) ≤ 196 := by
  have h := entrySize (k:=0) (by decide) W.succ y.succ s.succ 0
  have z := k.relationSize b.succ u.succ 0 o.succ
  rw [second,depth_ex,depth_and]
  omega

theorem Kind.twoSize (k : Kind) (W x y s b o : Fin n) :
    depth (k.two W x y s b o) ≤ 202 := by
  have h := entrySize (k:=0) (by decide) W.succ x.succ s.succ 0
  have z := k.secondSize W.succ y.succ s.succ b.succ 0 o.succ
  rw [two,depth_ex,depth_and]
  omega

def child (W y a i e : Fin n) :=
  ex (andF (pairF i.succ a.succ 0) (entryF 1 W.succ y.succ 0 e.succ))

def children (every : Bool) (W y a u e : Fin n) : HF.Formula n :=
  if every then
    .all (.imp (number 0) (.imp (.mem 0 u.succ) (child W.succ y.succ a.succ 0 e.succ)))
  else
    ex (andF (number 0) (andF (.mem 0 u.succ) (child W.succ y.succ a.succ 0 e.succ)))

def signs (every : Bool) (W y a b z o u : Fin n) :=
  andF ((HF.Formula.eq b o).imp (children every W y a u o))
    (((HF.Formula.eq b o).imp .bot).imp (children (!every) W y a u z))

def bindResult (every : Bool) (W x y a b z o : Fin n) :=
  let f := fun i : Fin n => i.succ.succ.succ
  ex (ex (ex (andF (pairF (f z) (f a) 2) (andF (pairF (f z) 2 1)
    (andF (entryF 0 (f W) (f x) 1 0) (signs every (f W) (f y) (f a) (f b) (f z) (f o) 0))))))

theorem childSize (W y a i e : Fin n) : depth (child W y a i e) ≤ 196 := by
  have h := entrySize (k:=1) (by decide) W.succ y.succ 0 e.succ
  rw [child,depth_ex,depth_and,Row.MP.Tag.size]
  omega

theorem childrenSize (every : Bool) (W y a u e : Fin n) :
    depth (children every W y a u e) ≤ 205 := by
  have h := childSize W.succ y.succ a.succ 0 e.succ
  have t : depth (number (0 : Fin (n+1))) = 19 := rfl
  unfold children
  split
  · rw [depth,depth,t,depth,depth]; omega
  · rw [depth_ex,depth_and,t,depth_and,depth]; omega

theorem signsSize (every : Bool) (W y a b z o u : Fin n) :
    depth (signs every W y a b z o u) ≤ 209 := by
  have h := childrenSize every W y a u o
  have g := childrenSize (!every) W y a u z
  rw [signs,depth_and,depth,depth,depth,depth,depth,depth]
  omega

theorem bindSize (every : Bool) (W x y a b z o : Fin n) :
    depth (bindResult every W x y a b z o) ≤ 227 := by
  let f := fun i : Fin n => i.succ.succ.succ
  have h := entrySize (k:=0) (by decide) (f W) (f x) 1 0
  have g := signsSize every (f W) (f y) (f a) (f b) (f z) (f o) 0
  simp only [bindResult,depth_ex,depth_and,Row.MP.Tag.size]
  unfold f at h g
  omega

/-- Pair nodes are listed in postorder. The sort component of the equality
and of the quantifier in the order test is always zero. -/
def orderTree (x y z o two three ten h i j k l m p q r s t u v : Fin n) : List (Guard n) :=
  [.pair z z h, .pair h z i, .pair o i j, .pair two j k,
   .pair k z l, .pair x l m, .pair two m p, .pair two p q,
   .pair q y r, .pair z r s, .pair three s t, .pair z t u, .pair ten u v]

def addBody : HF.Formula 11 :=
  guard [.lit 5 0, .lit 4 2, .pair 8 5 3, .pair 9 3 2, .pair 4 2 1, .pair 4 1 0]
    ((entryF 0 10 0 7 6).imp (Kind.add.two 10 9 8 7 6 5))

def mulBody : HF.Formula 12 :=
  guard [.lit 6 0, .lit 5 2, .lit 4 3, .pair 9 6 3, .pair 10 3 2, .pair 4 2 1, .pair 5 1 0]
    ((entryF 0 11 0 8 7).imp (Kind.mul.two 11 10 9 8 7 6))

def eqBody : HF.Formula 11 :=
  guard [.lit 5 0, .lit 4 1, .lit 3 3, .pair 9 8 2, .pair 5 2 1, .pair 3 1 0]
    ((entryF 1 10 0 7 6).imp (Kind.eq.two 10 9 8 7 6 4))

def ltBody : HF.Formula 24 :=
  guard ([.lit 18 0, .lit 17 1, .lit 16 2, .lit 15 3, .lit 14 10] ++
    orderTree 22 21 18 17 16 15 14 13 12 11 10 9 8 7 6 5 4 3 2 1 ++ [.pair 18 20 0])
    ((entryF 1 23 1 20 19).imp (Kind.lt.two 23 22 21 0 19 17))

def someBody : HF.Formula 29 :=
  guard ([.lit 23 0, .lit 22 1, .lit 21 2, .lit 20 3, .lit 19 5, .lit 18 10, .pair 23 22 17] ++
    orderTree 17 27 23 22 21 20 18 16 15 14 13 12 11 10 9 8 7 6 5 4 ++
    [.pair 4 26 3, .pair 19 3 2, .pair 23 2 1, .pair 18 1 0])
    ((entryF 1 28 0 25 24).imp (bindResult false 28 27 26 25 24 23 22))

def allBody : HF.Formula 30 :=
  guard ([.lit 24 0, .lit 23 1, .lit 22 2, .lit 21 3, .lit 20 7, .lit 19 9, .lit 18 10,
    .pair 24 23 17] ++ orderTree 17 28 24 23 22 21 18 16 15 14 13 12 11 10 9 8 7 6 5 4 ++
    [.pair 4 27 3, .pair 20 3 2, .pair 24 2 1, .pair 19 1 0])
    ((entryF 1 29 0 26 25).imp (bindResult true 29 28 27 26 25 24 23))

def addLaw := universals 1 10 addBody
def mulLaw := universals 1 11 mulBody
def eqLaw := universals 1 10 eqBody
def ltLaw := universals 1 23 ltBody
def someLaw := universals 1 28 someBody
def allLaw := universals 1 29 allBody

def laws : List (HF.Formula 1) := [addLaw,mulLaw,eqLaw,ltLaw,someLaw,allLaw]
def rest := bundle laws (.imp .bot .bot)

private theorem sized {k m : Nat} (g : List (Guard (1+m))) (W c a b : Fin (1+m))
    (r : HF.Formula (1+m)) (hk : k ≤ 1) (sm : depth r ≤ 227) (count : g.length + m ≤ 54) :
    depth (universals 1 m (guard g ((entryF k W c a b).imp r))) ≤ 282 := by
  have h := entrySize hk W c a b
  have q := guardSize g (p:=(entryF k W c a b).imp r) (by rw [depth];omega)
  rw [universalsDepth]
  omega

theorem addSize : depth addLaw ≤ 282 :=
  sized (k:=0) (m:=10) _ _ _ _ _ _ (by decide) ((Kind.add.twoSize ..).trans (by decide)) (by decide)
theorem mulSize : depth mulLaw ≤ 282 :=
  sized (k:=0) (m:=11) _ _ _ _ _ _ (by decide) ((Kind.mul.twoSize ..).trans (by decide)) (by decide)
theorem eqSize : depth eqLaw ≤ 282 :=
  sized (k:=1) (m:=10) _ _ _ _ _ _ (by decide) ((Kind.eq.twoSize ..).trans (by decide)) (by decide)
theorem ltSize : depth ltLaw ≤ 282 :=
  sized (k:=1) (m:=23) _ _ _ _ _ _ (by decide) ((Kind.lt.twoSize ..).trans (by decide)) (by decide)
theorem someSize : depth someLaw ≤ 282 :=
  sized (k:=1) (m:=28) _ _ _ _ _ _ (by decide) (bindSize ..) (by decide)
theorem allSize : depth allLaw ≤ 282 :=
  sized (k:=1) (m:=29) _ _ _ _ _ _ (by decide) (bindSize ..) (by decide)

theorem small : depth rest ≤ 300 := by
  have each : ∀ p ∈ laws, depth p ≤ 282 := by
    intro p h
    simp only [laws,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact addSize
    · exact mulSize
    · exact eqSize
    · exact ltSize
    · exact someSize
    · exact allSize
  exact (bundleSize each (last:=(show depth (HF.Formula.imp (.bot : HF.Formula 1) .bot) ≤ 282 from
    of_decide_eq_true rfl))).trans (by decide)

theorem clause {p : HF.Formula 1} (h : p ∈ laws) : Clause (combined rest) p := by
  have e : bundle (rows ++ laws) (.imp .bot .bot) = bundle rows rest := by
    rw [bundle,List.foldr_append]
    rfl
  have k : depth (bundle (rows ++ laws) (.imp .bot .bot)) ≤ 996 := by
    rw [e]
    exact rowsSize (small.trans (by decide))
  intro n Γ W v
  unfold combined at v
  rw [← e] at v
  exact registered k (by decide) (List.mem_append_right _ h) v

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRest

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTailGuards
section




/-! # Checking the singleton table against every numerical scan law

The deductions below are open in the slot W and all its future renamings.
A guard contributes a hypothesis, so each row only needs to point to the
pair and numeral graphs actually used in its verification.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf K pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open private Line.rename_pair Line.rename_num Line.rename_plus Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W w z a y i r t U x b p h l u v : Fin n}
  {P Q : HF.Formula n}

/-- Structural verification of the formula P with the listed hypotheses.
The 32 units per level cover conjunction introduction as well as binders. -/
structure Valid (W : Fin n) (P : HF.Formula n) (L : List (HF.Formula n) := []) : Prop where
  run : ∀ {m} {Δ : List (HF.Formula m)} (g : Fin n → Fin m), Seed Δ (g W) →
    (∀ H ∈ L, Pf Δ (rename g H) 0) → Fits Δ (rename g P) (2^230+32*depth P)

variable {L : List (HF.Formula n)}

theorem Valid.and (a : Valid W P) (b : Valid W Q) : Valid W (andF P Q) := by
  constructor
  intro m Δ g B h
  rw [Line.rename_and,depth_and]
  exact ((a.run g B h).and (b.run g B h)).pad (by omega)

theorem Valid.imp (b : Valid W Q (P :: L)) : Valid W (.imp P Q) L := by
  constructor
  intro m Δ g B h
  rw [rename,depth]
  have e := Force.addContext Δ (rename g P)
  have v := b.run (Δ:=rename g P :: Δ) g (B.map e) (by
    intro H mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact get List.mem_cons_self
    exact extra _ (h _ mem))
  exact v.imp.pad (by omega)

theorem Valid.skip (b : Valid W Q) : Valid W (.imp P Q) := by
  refine Valid.imp ?_
  constructor
  intro m Δ g B _
  exact b.run g B (by simp)

theorem Valid.all {q : HF.Formula (n+1)} (b : Valid W.succ q) :
    Valid W (.all q) := by
  constructor
  intro m Δ g B _
  rw [rename,depth]
  have e : Force.extend Fin.succ Δ (Δ.map (rename Fin.succ)) :=
    fun _ h => List.mem_map_of_mem h
  let f : Fin (n+1) → Fin (m+1) := Fin.cases 0 (Fin.succ ∘ g)
  have v := b.run (Δ:=Δ.map (rename Fin.succ)) f (B.map e) (by simp)
  exact v.all.pad (by omega)

theorem Valid.block {q : HF.Formula (n+k)} (v : Valid (shiftSlots n k W) q) :
    Valid W (universals n k q) := by
  induction k with
  | zero => exact v
  | succ k ih => exact ih (Valid.all v)

private theorem blocked {l : Nat} (Q : HF.Formula l) (a : Pf Γ .bot (2^229)) : Fits Γ P (2^230+32*depth Q) := by
  intro s
  apply (extra (P.imp .bot) a).impI.classical.enlarge _ (by omega)
  simp only [price,depth,Strong.K]
  omega

theorem Valid.formula (W p x b : Fin n) (Q : HF.Formula n) :
    Valid W (.imp (entryF 1 W p x b) Q) := by
  refine Valid.imp ?_
  constructor
  intro m Δ g B H
  have a := H _ List.mem_cons_self
  rw [entryMap] at a
  exact blocked Q (B.noFormula a)

theorem Valid.function (h u : Fin n)
    (label : numeralF h 2 ∈ L) (node : pairF h u p ∈ L) :
    Valid W (.imp (entryF 0 W p x b) Q) L := by
  refine Valid.imp ?_
  constructor
  intro m Δ g B H
  have j := H _ (.tail _ label)
  have v := H _ (.tail _ node)
  have e := H _ List.mem_cons_self
  rw [Line.rename_num] at j
  rw [Line.rename_pair] at v
  rw [entryMap] at e
  exact blocked Q (B.noFunction j v e)

theorem Valid.head (u : Fin n) (stack : pairF l u x ∈ L) :
    Valid W (.imp (entryF 0 W p x b) (.eq b l)) L := by
  refine Valid.imp ?_
  constructor
  intro m Δ g B H
  have v := H _ (.tail _ stack)
  have e := H _ List.mem_cons_self
  rw [Line.rename_pair] at v
  rw [entryMap] at e
  exact (done (B.head v e)).pad (by omega)

theorem Valid.tail (l v u h : Fin n)
    (lit : numeralF l 1 ∈ L) (add : plus v l u ∈ L) (node : pairF h u p ∈ L) :
    Valid W (.imp (entryF 0 W p x b) Q) L := by
  refine Valid.imp ?_
  constructor
  intro m Δ g B H
  have a := H _ (.tail _ lit)
  have s := H _ (.tail _ add)
  have v := H _ (.tail _ node)
  have e := H _ List.mem_cons_self
  rw [Line.rename_num] at a
  rw [Line.rename_plus] at s
  rw [Line.rename_pair] at v
  rw [entryMap] at e
  exact blocked Q (B.noTail a s v e)

theorem Valid.guards (gs : List (Rest.Guard n)) (ok : Valid W P) : Valid W (Rest.guard gs P) := by
  induction gs with
  | nil => exact ok
  | cons a gs ih => exact Valid.skip ih

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTailGuards

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTailLaws
section


/-! # Checking the singleton table against every numerical scan law

The deductions below are open in the slot W and all its future renamings.
A guard contributes a hypothesis, so each row only needs to point to the
pair and numeral graphs actually used in its verification.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf K pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W w z a y i r t U x b p h l u v : Fin n}
  {P Q : HF.Formula n}

private theorem head : Valid 0 headLaw := by
  refine Valid.block (n:=1) (k:=6) (W:=0) ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  exact Valid.head 4 List.mem_cons_self

private theorem zero : Valid 0 zeroLaw := by
  refine Valid.block (n:=1) (k:=5) (W:=0) ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  exact Valid.function 3 4 (.tail _ List.mem_cons_self) List.mem_cons_self

private theorem tail : Valid 0 tailLaw := by
  refine Valid.block (n:=1) (k:=10) (W:=0) ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  exact Valid.tail 8 7 6 9
    (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
    (.tail _ (.tail _ List.mem_cons_self))

private theorem next : Valid 0 nextLaw := by
  refine Valid.block (n:=1) (k:=9) (W:=0) ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  exact Valid.function 6 3 (.tail _ (.tail _ (.tail _ List.mem_cons_self))) List.mem_cons_self

private theorem constant (v : Bool) : Valid 0 (constLaw v) := by
  refine Valid.block (n:=1) (k:=6) (W:=0) ?_
  refine Valid.skip ?_
  refine Valid.skip ?_
  refine Valid.skip ?_
  refine Valid.skip ?_
  exact Valid.formula _ _ _ _ _

private theorem neg : Valid 0 negLaw := by
  refine Valid.block (n:=1) (k:=6) (W:=0) ?_
  refine Valid.skip ?_
  refine Valid.skip ?_
  refine Valid.skip ?_
  exact Valid.formula _ _ _ _ _

private theorem gate (v : GateKind) : Valid 0 v.rowLaw := by
  refine Valid.block (n:=1) (k:=8) (W:=0) ?_
  refine Valid.skip ?_
  refine Valid.skip ?_
  refine Valid.skip ?_
  refine Valid.skip ?_
  exact Valid.formula _ _ _ _ _

private theorem add : Valid 0 Rest.addLaw := by
  refine Valid.block (n:=1) (k:=10) (W:=0) ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  exact Valid.function 4 1 (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) List.mem_cons_self

private theorem mul : Valid 0 Rest.mulLaw := by
  refine Valid.block (n:=1) (k:=11) (W:=0) ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  refine Valid.imp ?_
  exact Valid.function 5 1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    List.mem_cons_self

private theorem eq : Valid 0 Rest.eqLaw := by
  refine Valid.block (n:=1) (k:=10) (W:=0) ?_
  unfold Rest.eqBody
  refine Valid.guards _ ?_
  exact Valid.formula _ _ _ _ _

private theorem lt : Valid 0 Rest.ltLaw := by
  refine Valid.block (n:=1) (k:=23) (W:=0) ?_
  unfold Rest.ltBody
  refine Valid.guards _ ?_
  exact Valid.formula _ _ _ _ _

private theorem some : Valid 0 Rest.someLaw := by
  refine Valid.block (n:=1) (k:=28) (W:=0) ?_
  unfold Rest.someBody
  refine Valid.guards _ ?_
  exact Valid.formula _ _ _ _ _

private theorem all : Valid 0 Rest.allLaw := by
  refine Valid.block (n:=1) (k:=29) (W:=0) ?_
  unfold Rest.allBody
  refine Valid.guards _ ?_
  exact Valid.formula _ _ _ _ _

private theorem truth : Valid 0 (HF.Formula.imp (.bot : HF.Formula 1) .bot) := by
  refine Valid.imp ?_
  constructor
  intro m Δ g B h
  exact done (h _ List.mem_cons_self |> fun v => pad v (Nat.zero_le _))

theorem test : Valid 0 (combined Rest.rest) := by
  have initial : Valid 0 basic := (head.and zero).and ((constant true).and (constant false))
  have last : Valid 0 Rest.rest :=
    add.and (mul.and (eq.and (lt.and (some.and (all.and truth)))))
  exact initial.and (tail.and (next.and (neg.and ((gate .both).and ((gate .either).and
    ((gate .arrow).and ((gate .iff).and last)))))))

theorem Valid.binding {p : HF.Formula 1} (checked : Valid 0 p) (size : depth p ≤ 1000)
    (A : Base Γ) (C : Row.MP.Context Γ U) : BindingLaw Γ p := by
  intro m Δ g e z w a y i r t W nz zero _ _ _ stack _ addr row
  have B : Seed Δ W := ⟨A.map e,g U,C.map e,z,w,a,y,i,r,t,nz,zero,stack,addr,row⟩
  have ok := checked.run (fun _ => W) B (by simp)
  exact pad (ok (by rw [depth_rename];omega)) (by omega)

theorem singleton (A : Base Γ) (C : Row.MP.Context Γ U) :
    BindingLaw Γ (combined Rest.rest) :=
  test.binding (combinedSize (Rest.small.trans (by decide))) A C

theorem forBook {G : HF.Formula 1} {s : Fin 6 → Fin n} (B : Tag.Book Γ G s) :
    BindingLaw Γ (combined Rest.rest) :=
  singleton B.basis (Row.Rejection.Gate.baseContext B.basis B.ground)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTailLaws

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRestArith
section


/-! # Reading the two arithmetic laws and returning their two term witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename three)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval (E P Op)
open DecoderArithmetic.Values (num)
open Prepared.Tag.Scheme (labelAt pairAt litTree)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_prod
  Line.rename_num Line.rename_pair from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

theorem Kind.twoMap (k : Kind) (g : Fin n → Fin m) (W x y a b z : Fin n) :
    rename g (k.two W x y a b z) = k.two (g W) (g x) (g y) (g a) (g b) (g z) := by
  cases k <;> simp only [two,second,relation,Line.rename_ex,Line.rename_and,entryMap,
    Line.rename_plus,Line.rename_prod,Row.Propositional.law,rename] <;> rfl

/-- Read the guard at each slot in the final context. -/
def supplied (Γ : List (HF.Formula n)) (ρ : Fin m → Fin n) : List (Guard m) → Prop
  | [] => True
  | .lit u k :: rest =>
    AddSeed.Pf Γ (numeralF (ρ u) k.val) 0 ∧ supplied Γ ρ rest
  | .pair u v w :: rest =>
    AddSeed.Pf Γ (pairF (ρ u) (ρ v) (ρ w)) 0 ∧ supplied Γ ρ rest

theorem discharge {d : Nat} {ρ : Fin m → Fin n} {gs : List (Guard m)} {P : HF.Formula m}
    (src : Pf Γ (rename ρ (guard gs P)) d) (ok : supplied Γ ρ gs) :
    Pf Γ (rename ρ P) (d+gs.length) := by
  induction gs generalizing d with
  | nil => exact src
  | cons a gs ih =>
    have arg : Pf Γ (rename ρ a.test) 0 := by
      cases a with
      | lit u k =>
        rw [Guard.test,Line.rename_num]
        exact ok.1.enlarge (by decide) le_rfl
      | pair u v w =>
        rw [Guard.test,Line.rename_pair]
        exact ok.1.enlarge (by decide) le_rfl
    have tail : supplied Γ ρ gs := by cases a <;> exact ok.2
    change Pf Γ (rename ρ (a.test.imp (guard gs P))) d at src
    rw [rename] at src
    exact pad (ih (ap src arg) tail) (by rw [List.length_cons];omega)

namespace Arithmetic

def kind (mul : Bool) : Kind := if mul then .mul else .add
def role (mul : Bool) := if mul then mulLaw else addLaw
def op (mul : Bool) : Op := if mul then .mul else .add
def tag (mul : Bool) := if mul then 3 else 2

private def addSlots (W x y a b z h i j r c : Fin n) (slot : Fin 11) : Fin n :=
  match slot.val with
  | 0 => c
  | 1 => r
  | 2 => j
  | 3 => i
  | 4 => h
  | 5 => z
  | 6 => b
  | 7 => a
  | 8 => y
  | 9 => x
  | _ => W

private def mulSlots (W x y a b z h w i j r c : Fin n) (slot : Fin 12) : Fin n :=
  match slot.val with
  | 0 => c
  | 1 => r
  | 2 => j
  | 3 => i
  | 4 => w
  | 5 => h
  | 6 => z
  | 7 => b
  | 8 => a
  | 9 => y
  | 10 => x
  | _ => W

private theorem useAdd (ok : Pf Γ (accepts addLaw W) 2048)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (two : AddSeed.Pf Γ (numeralF h 2) 0)
    (a₁ : AddSeed.Pf Γ (pairF y z i) 0)
    (a₂ : AddSeed.Pf Γ (pairF x i j) 0)
    (a₃ : AddSeed.Pf Γ (pairF h j r) 0)
    (a₄ : AddSeed.Pf Γ (pairF h r c) 0) :
    Pf Γ ((entryF 0 W c a b).imp (Kind.add.two W x y a b z)) 2100 := by
  have H := Deriv.specialiseBlock (n:=1) (m:=10) (ρ:=fun _ => W) (p:=addBody)
    ok (addSlots W x y a b z h i j r c) (Fin.cases rfl fun i => i.elim0) (by
      have sm := addSize
      rw [addLaw,universalsDepth] at sm
      unfold price K
      omega)
  unfold addBody at H
  have p := discharge H ⟨zero,two,a₁,a₂,a₃,a₄,trivial⟩
  rw [rename,entryMap,Kind.twoMap] at p
  exact pad p (by decide)

private theorem useMul (ok : Pf Γ (accepts mulLaw W) 2048)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (two : AddSeed.Pf Γ (numeralF h 2) 0)
    (three' : AddSeed.Pf Γ (numeralF w 3) 0)
    (a₁ : AddSeed.Pf Γ (pairF y z i) 0)
    (a₂ : AddSeed.Pf Γ (pairF x i j) 0)
    (a₃ : AddSeed.Pf Γ (pairF w j r) 0)
    (a₄ : AddSeed.Pf Γ (pairF h r c) 0) :
    Pf Γ ((entryF 0 W c a b).imp (Kind.mul.two W x y a b z)) 2100 := by
  have H := Deriv.specialiseBlock (n:=1) (m:=11) (ρ:=fun _ => W) (p:=mulBody)
    ok (mulSlots W x y a b z h w i j r c) (Fin.cases rfl fun i => i.elim0) (by
      have sm := mulSize
      rw [mulLaw,universalsDepth] at sm
      unfold price K
      omega)
  unfold mulBody at H
  have p := discharge H ⟨zero,two,three',a₁,a₂,a₃,a₄,trivial⟩
  rw [rename,entryMap,Kind.twoMap] at p
  exact pad p (by decide)

/-- Variable h represents 2. When adding, both occurrences of tag 2 use h. -/
theorem useLaw (mul : Bool)
    (ok : Pf Γ (accepts (role mul) W) 2048)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (two : AddSeed.Pf Γ (numeralF h 2) 0)
    (three' : AddSeed.Pf Γ (numeralF w 3) 0)
    (a₁ : AddSeed.Pf Γ (pairF y z i) 0)
    (a₂ : AddSeed.Pf Γ (pairF x i j) 0)
    (a₃ : AddSeed.Pf Γ (pairF (if mul then w else h) j r) 0)
    (a₄ : AddSeed.Pf Γ (pairF h r c) 0) :
    Pf Γ ((entryF 0 W c a b).imp ((kind mul).two W x y a b z)) 2100 := by
  cases mul
  · exact useAdd ok zero two a₁ a₂ a₃ a₄
  · exact useMul ok zero two three' a₁ a₂ a₃ a₄

def outcomes (mul : Bool) : P :=
  MatrixEval.Table.both (.both
    (MatrixEval.Table.t (.var 5) (.var 7) (.var 9))
    (.both (MatrixEval.Table.t (.var 6) (.var 7) (.var 10))
      (.eq (.var 8) (.bin (op mul) (.var 9) (.var 10)))))

theorem emit (mul : Bool) (B : Frame Γ good W L l M v c t f)
    (rx : Register t f 5 x) (ry : Register t f 6 y) (ra : Register t f 7 a)
    (rb : Register t f 8 b) (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (na : Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
    (src : Pf Γ ((kind mul).two W x y a b z) 2101) :
    Fits Γ (t.view f (outcomes mul)) (2^237) := by
  refine Fits.pad (B.child (d:=2^236) (by decide : 0 ≤ 1) (pad nx (by decide))
    (pad na (by decide)) src (((kind mul).secondSize ..).trans (by decide)) ?_) (by decide)
  intro Θ e left next su nu
  refine Fits.pad ((B.map e).child (d:=2^235) (by decide : 0 ≤ 1)
    (Row.MP.numMap e (pad ny (by decide))) (Row.MP.numMap e (pad na (by decide)))
    next (((kind mul).relationSize ..).trans (by decide)) ?_) (by decide)
  intro Ξ j right calcOut sv nv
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
  have ta : Tree Ξ t'.slots f'' t'.reg (.var 7) a.succ.succ 16 :=
    .reg (old ra (by decide) (by decide)) (Row.MP.numMap g na).arithmetic
  have tu : Tree Ξ t'.slots f'' t'.reg (.var 9) 1 0 :=
    .reg ⟨.there .here,rfl,rfl⟩ (num j (AddSeed.pad nu (by decide)))
  have tv : Tree Ξ t'.slots f'' t'.reg (.var 10) 0 0 :=
    .reg ⟨.here,rfl,rfl⟩ (AddSeed.pad nv (by decide))
  have l := carry j left
  rw [entryMap] at l
  have wa := V.write (by decide : 0 ≤ 1)
    (.reg (old rx (by decide) (by decide)) (Row.MP.numMap g nx).arithmetic) ta
    (tu.raise (by decide : 0 ≤ 16)) (by decide : 5 ≠ 11) (by decide : 7 ≠ 11)
    (by decide : 9 ≠ 11) l
  have wb := V.write (by decide : 0 ≤ 1)
    (.reg (old ry (by decide) (by decide)) (Row.MP.numMap g ny).arithmetic) ta
    (tv.raise (by decide : 0 ≤ 16)) (by decide : 6 ≠ 11) (by decide : 7 ≠ 11)
    (by decide : 10 ≠ 11) right
  have math : AddSeed.Pf Ξ (Probe.Calc.equation (op mul) 1 0 b.succ.succ) 48 := by
    cases mul <;> exact calcOut.arithmetic
  have nb' : AddSeed.Pf Ξ (number b.succ.succ) 512 := (Row.MP.numMap g nb).arithmetic
  have eq := Tree.checkVar (t:=t') (f:=f'') B'.base
    (old rb (by decide) (by decide)) nb' (Tree.binary nb' math tu tv) (by decide)
  have body := Stage.both wa (Stage.both (q:=.eq (.var 8) (.bin (op mul) (.var 9) (.var 10))) wb eq)
  exact (Stage.pick (j:=9) B'.lim (su.map j) (Stage.pick (j:=10) U.lim sv body)).pad
    (by decide)

end Arithmetic
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRestArith

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRestCheck
section


/-! # The two arithmetic tests from the actual common predicate -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename three)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval (E P Op)
open DecoderArithmetic.Values (num)
open Prepared.Tag.Scheme (labelAt pairAt litTree)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_prod
  Line.rename_num Line.rename_pair from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

namespace Arithmetic

private theorem liftPair {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    (e : Force.extend g Γ Δ) (p : AddSeed.Pf Γ (pairF x y z) 0) :
    AddSeed.Pf Δ (pairF (g x) (g y) (g z)) 0 := by
  have h := DecoderArithmetic.Values.carry e p
  rw [Line.rename_pair] at h
  exact h

/-- The outer application tag is always 2. The function tag reuses the
same representative for addition and uses the next numeral for multiplication. -/
theorem check (mul : Bool) (cl : Clause good (role mul)) :
    Check good (MatrixEval.Table.tm (tag mul) (.bin (op mul) (.var 9) (.var 10))) (2^242) := by
  refine Check.pad (binary (d:=2^238) ?_) (by decide)
  intro n m Γ C t f W L l M v c B x y a b rx ry ra rb sx sy sa sb
  refine Fits.pad (labelAt (j:=0) (d:=2^237+400000) B.base (by decide) ?_) (by decide)
  intro r1 Δ1 g1 e1 z nz zero
  refine Fits.pad (labelAt (j:=2) (d:=2^237+350000) (B.base.map e1) (by decide) ?_) (by decide)
  intro r2 Δ2 g2 e2 h nh two
  have m2 := Force.comp e1 e2
  refine Fits.pad (labelAt (j:=3) (d:=2^237+300000) (B.base.map m2) (by decide) ?_) (by decide)
  intro r3 Δ3 g3 e3 w nw three'
  have m3 := Force.comp m2 e3
  refine Fits.pad (pairAt (d:=2^237+250000) (B.base.map m3)
    (sy.map m3).num.arithmetic (AddSeed.pad (num (Force.comp e2 e3) nz) (by decide)) ?_) (by decide)
  intro r4 Δ4 g4 e4 i ni first
  have m4 := Force.comp m3 e4
  refine Fits.pad (pairAt (d:=2^237+200000) (B.base.map m4) (sx.map m4).num.arithmetic
    (AddSeed.pad ni (by decide)) ?_) (by decide)
  intro r5 Δ5 g5 e5 j nj second
  have m5 := Force.comp m4 e5
  have h5 := Force.comp e3 (Force.comp e4 e5)
  have n5 : AddSeed.Pf Δ5 (number (if mul then g5 (g4 w) else g5 (g4 (g3 h)))) 512 := by
    have n₂ := AddSeed.pad (num h5 nh) (by decide : 0 ≤ 512)
    have n₃ := AddSeed.pad (num (Force.comp e4 e5) nw) (by decide : 0 ≤ 512)
    cases mul
    · exact n₂
    · exact n₃
  refine Fits.pad (pairAt (d:=2^237+150000) (B.base.map m5) n5
    (AddSeed.pad nj (by decide)) ?_) (by decide)
  intro r6 Δ6 g6 e6 k nk third
  have m6 := Force.comp m5 e6
  refine Fits.pad (pairAt (d:=2^237+100000) (B.base.map m6)
    (AddSeed.pad (num (Force.comp h5 e6) nh) (by decide)) (AddSeed.pad nk (by decide)) ?_) (by decide)
  intro r7 Δ7 g7 e7 out no outer
  have m7 := Force.comp m6 e7
  let F := g7 ∘ g6 ∘ g5 ∘ g4 ∘ g3 ∘ g2 ∘ g1
  let f' := F ∘ f
  have t5 := Force.comp e6 e7
  have t4 := Force.comp e5 t5
  have t3 := Force.comp e4 t4
  have t2 := Force.comp e3 t3
  have t1 := Force.comp e2 t2
  have p0 := Index.liftNum t1 zero
  have p2 := Index.liftNum t2 two
  have p3 := Index.liftNum t3 three'
  have p4 := liftPair t4 first
  have p5 := liftPair t5 second
  have p6 := liftPair e7 third
  rw [apply_ite g6,apply_ite g7] at p6
  have tx : Tree Δ7 t.slots f' t.reg (.var 5) (F x) 14 :=
    .reg ((rx (by decide)).map F) (sx.map m7).num.arithmetic
  have ty : Tree Δ7 t.slots f' t.reg (.var 6) (F y) 13 :=
    .reg ((ry (by decide)).map F) (sy.map m7).num.arithmetic
  have ta : Tree Δ7 t.slots f' t.reg (.var 7) (F a) 17 :=
    .reg (ra.map F) (sa.map m7).num.arithmetic
  have tb : Tree Δ7 t.slots f' t.reg (.var 8) (F b) 17 :=
    .reg (rb.map F) (sb.map m7).num.arithmetic
  have tz := litTree (st:=t) (ρ:=f') (d:=13) (num t1 nz) p0 (by decide)
  have th := litTree (st:=t) (ρ:=f') (d:=16) (num t2 nh) p2 (by decide)
  have tt : Tree Δ7 t.slots f' t.reg (.lit (tag mul))
      (if mul then g7 (g6 (g5 (g4 w))) else g7 (g6 (g5 (g4 (g3 h))))) 15 := by
    have t₂ := litTree (st:=t) (ρ:=f') (d:=15) (num t2 nh) p2 (by decide)
    have t₃ := litTree (st:=t) (ρ:=f') (d:=15) (num t3 nw) p3 (by decide)
    cases mul
    · exact t₂
    · exact t₃
  have inner := Tree.node (AddSeed.pad (num t4 ni) (by decide)) (AddSeed.pad p4 (by decide)) ty tz
  have args := Tree.node (AddSeed.pad (num t5 nj) (by decide)) (AddSeed.pad p5 (by decide)) tx inner
  have funArgs := Tree.node (AddSeed.pad (num e7 nk) (by decide)) (AddSeed.pad p6 (by decide)) tt args
  have root := Tree.node (AddSeed.pad no (by decide)) (AddSeed.pad outer (by decide)) th funArgs
  have rule := useLaw (a:=F a) (b:=F b) mul (cl (B.map m7).ready.valid)
    p0 p2 p3 p4 p5 p6 outer
  refine Fits.pad ((B.map m7).require (d:=2^237) (by decide : 0 ≤ 1)
    root ta tb ⟨trivial,trivial,(by decide : 5 ≠ 11),(by decide : 6 ≠ 11),trivial⟩
    (by decide : 7 ≠ 11) (by decide : 8 ≠ 11) ?_) (by decide)
  intro Ω e prem
  have use := carry e rule
  rw [renameId] at use
  have ext := Force.comp m7 e
  exact emit mul ((B.map m7).map e) ((rx (by decide)).map F) ((ry (by decide)).map F)
    (ra.map F) (rb.map F) (sx.map ext).num (sy.map ext).num (sa.map ext).num (sb.map ext).num
    (ap use prem)

end Arithmetic

open MatrixEval.Table (tm u)

theorem checkAdd :
    Check (combined rest) (tm 2 (MatrixEval.Table.plus u MatrixEval.Table.v)) (2^242) :=
  Arithmetic.check false (clause (p:=addLaw) List.mem_cons_self)

theorem checkMul :
    Check (combined rest) (tm 3 (MatrixEval.Table.times u MatrixEval.Table.v)) (2^242) :=
  Arithmetic.check true (clause (p:=mulLaw) (.tail _ List.mem_cons_self))

open MatrixEval (equal ltCode exCode allCode)
open MatrixEval.Table (atom binder someChild allChildren one)

/-- The two comparisons and two bounded quantifiers use the same set
as the verified arithmetic operations. -/
theorem checksOf
    (eq : Check (combined rest) (atom (equal (.var 5) (.var 6)) (.var 7)
      (.eq (.var 9) (.var 10))) (2^242))
    (lt : Check (combined rest) (atom (ltCode (.var 5) (.var 6))
      (MatrixEval.Coding.pair (.lit 0) (.var 7)) (.lt (.var 9) (.var 10))) (2^242))
    (some : Check (combined rest) (binder (exCode (.var 5) (.var 6))
      (someChild one) (allChildren (.lit 0))) (2^242))
    (all : Check (combined rest) (binder (allCode (.var 5) (.var 6))
      (allChildren one) (someChild (.lit 0))) (2^242)) :
    CoreChecks (combined rest) :=
  ⟨checkAdd,checkMul,eq,lt,some,all⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRestCheck

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRestBuild
section


/-! # Constructing shared representatives for a finite list of coding operations -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename three)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval (E P Op)
open DecoderArithmetic.Values (num)
open Prepared.Tag.Scheme (labelAt pairAt litTree)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_prod
  Line.rename_num Line.rename_pair from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

open Row.MP.Witness.Reach (Base)
variable {d k : Nat} {gs : List (Guard k)} {ρ : Fin k → Fin n} {goal : P}

def Guard.dest : Guard k → Fin k
  | .lit i _ => i
  | .pair _ _ i => i

def Guard.ready : Guard k → Bool
  | .lit .. => true
  | .pair x y z => decide (z.val < x.val ∧ z.val < y.val ∧ x.val+1 < k ∧ y.val+1 < k)

def ordered : List (Guard k) → Bool
  | [] => true
  | q::qs => q.ready && (q.dest.val == qs.length) && ordered qs

/-- W is the last parameter and need not be a number. -/
def Built (Γ : List (HF.Formula n)) (ρ : Fin k → Fin n) (j : Nat) :=
  ∀ i, j ≤ i.val → i.val+1 < k → AddSeed.Pf Γ (number (ρ i)) 0

theorem emitGuard (A : Base Γ) (q : Guard k) (ok : q.ready)
    (vals : Built Γ ρ (q.dest.val+1))
    (run : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ → ∀ z,
      AddSeed.Pf Δ (number z) 0 →
      (∀ {p} {Ξ : List (HF.Formula p)} {h : Fin o → Fin p}, Force.extend h Δ Ξ →
        ∀ τ : Fin k → Fin p, τ q.dest = h z →
          (∀ i, q.dest.val < i.val → τ i = h (g (ρ i))) → supplied Ξ τ [q]) →
      Fits Δ (t.view (g ∘ f) goal) d) :
    Fits Γ (t.view f goal) (d+50000) := by
  cases q with
  | lit i j =>
    refine labelAt (j:=j.val) A (by omega) ?_
    intro o Δ g e z nz hz
    refine run e z nz ?_
    intro p Ξ h l τ r _
    change τ i = h z at r
    exact ⟨r.symm ▸ Index.liftNum l hz,trivial⟩
  | pair x y z =>
    have hy : z.val < x.val ∧ z.val < y.val ∧ x.val+1 < k ∧ y.val+1 < k :=
      of_decide_eq_true ok
    refine Fits.pad (pairAt (d:=d) A (AddSeed.pad (vals x hy.1 hy.2.2.1) (by decide))
      (AddSeed.pad (vals y hy.2.1 hy.2.2.2) (by decide)) ?_) (by omega)
    intro o Δ g e u nu hu
    refine run e u nu ?_
    intro p Ξ h l τ r keep
    change τ z = h u at r
    have pw := DecoderArithmetic.Values.carry l hu
    rw [Line.rename_pair] at pw
    refine ⟨?_,trivial⟩
    rw [keep x hy.1,keep y hy.2.1,r]
    exact pw

theorem build (A : Base Γ) (ok : ordered gs) (vals : Built Γ ρ gs.length)
    (run : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ τ : Fin k → Fin o, (∀ i, gs.length ≤ i.val → τ i = g (ρ i)) →
      Built Δ τ 0 → supplied Δ τ gs → Fits Δ (t.view (g ∘ f) goal) d) :
    Fits Γ (t.view f goal) (d+50000*gs.length) := by
  induction gs generalizing n with
  | nil =>
    exact run (Force.sameContext Γ) ρ (fun _ _ => rfl) vals trivial
  | cons q qs ih =>
    rw [ordered,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨valid,out⟩,tail⟩ := ok
    rw [List.length_cons] at vals ⊢
    refine Fits.pad (emitGuard (d:=d+50000*qs.length) (ρ:=ρ) A q valid (out.symm ▸ vals) ?_)
      (by omega)
    intro o Δ g e z nz hz
    let σ : Fin k → Fin o := fun i => if i = q.dest then z else g (ρ i)
    have rest : Built Δ σ qs.length := by
      intro i h sm
      unfold σ
      split
      · exact nz
      · exact num e (vals i (by omega) sm)
    refine ih (A.map e) tail rest ?_
    intro p Ξ h l τ agree numbers laws
    have unchanged : ∀ i, q.dest.val < i.val → τ i = h (g (ρ i)) := by
      intro i hi
      rw [agree i (by omega)]
      simp only [σ,if_neg (show i ≠ q.dest by omega)]
    have head := hz l τ (by rw [agree q.dest (by omega)]; simp [σ]) unchanged
    refine run (Force.comp e l) τ (fun i hi => unchanged i (by rw [List.length_cons] at hi; omega))
      numbers ?_
    cases q <;> exact ⟨head.1,laws⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRestBuild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRestCompare
section



/-! # Comparing terms after decoding their rows in the common table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename three)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval (E P Op)
open DecoderArithmetic.Values (num)
open Prepared.Tag.Scheme (labelAt pairAt litTree)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_prod
  Line.rename_num Line.rename_pair from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

open Row.MP.Witness.Reach (Base)
open GuardRewrite (Bi)
open Row.Propositional (law)

namespace Compare

def kind (less : Bool) : Kind := if less then .lt else .eq
def test (less : Bool) : P := if less then .lt (.var 9) (.var 10) else .eq (.var 9) (.var 10)
def rel (less : Bool) (u v : Fin n) : HF.Formula n := if less then .mem u v else .eq u v
def stack (less : Bool) : E :=
  if less then MatrixEval.Coding.pair (.lit 0) (.var 7) else .var 7

theorem read (less : Bool) (A : Base Γ) (rx : Register t f 9 x)
    (ry : Register t f 10 y) (nx : AddSeed.Pf Γ (number x) 512)
    (ny : AddSeed.Pf Γ (number y) 512) :
    Reads Γ (rel less x y) (t.view f (test less)) (2^234) := by
  have l : Tree Γ t.slots f t.reg (.var 9) x 3 := .reg rx nx
  have r : Tree Γ t.slots f t.reg (.var 10) y 3 := .reg ry ny
  let U := rel less x y
  let V := t.view f (test less)
  intro size
  change depth V ≤ _ at size
  have dp : depth U ≤ 1 := by cases less <;> exact of_decide_eq_true rfl
  have hr : price (U.imp V) ≤ K := by rw [price,depth];unfold K;omega
  have hl : price (V.imp U) ≤ K := by rw [price,depth];unfold K;omega
  let left := Force.addContext Γ U
  let right := Force.addContext Γ V
  have u : Pf (U::Γ) V (2^230) := by
    cases less
    · exact Tree.checkEq (t:=t) (A.map left) (l.map left) (r.map left)
        (AddSeed.get List.mem_cons_self) (by decide) (by decide) size
    · exact Tree.checkLess (t:=t) (A.map left) (l.map left) (r.map left)
        (AddSeed.get List.mem_cons_self) (by decide) (by decide) size
  have v : Pf (V::Γ) U (2^233) := by
    cases less
    · exact pad (Prepared.Tag.Scheme.Offset.readEqual (st:=t) (A.map right)
        (l.map right) ((r.map right).raise (by decide)) (Strong.get List.mem_cons_self) size)
        (by decide)
    · exact pad (Tree.readLess (t:=t) (A.map right)
        (l.map right) (r.map right) (Strong.get List.mem_cons_self) size) (by decide)
  exact Bi.ofProofs (u.impI.enlarge (max_le le_rfl hr) (by decide))
    (v.impI.enlarge (max_le le_rfl hl) (by decide))

def outcomes (less : Bool) : P :=
  MatrixEval.Table.both (.both
    (MatrixEval.Table.t (.var 5) (stack less) (.var 9))
    (.both (MatrixEval.Table.t (.var 6) (stack less) (.var 10))
      (.iff (MatrixEval.Table.yes (.var 8)) (test less))))

theorem avoids (less : Bool) {j : Nat} (h : 7 ≠ j) : Probe.Calc.avoids j (stack less) := by
  cases less
  · exact h
  · exact ⟨trivial,h⟩

theorem emit (less : Bool) (B : Frame Γ good W L l M v c t f)
    (rx : Register t f 5 x) (ry : Register t f 6 y)
    (rb : Register t f 8 b) (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (na : AddSeed.Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (one : AddSeed.Pf Γ (numeralF w 1) 0)
    (hs : Tree Γ t.slots f t.reg (stack less) a 16)
    (src : Pf Γ ((kind less).two W x y a b w) 2201) :
    Fits Γ (t.view f (outcomes less)) (2^237) := by
  refine Fits.pad (B.child (d:=2^236) (by decide : 0 ≤ 1) (pad nx (by decide))
    (na.enlarge (by decide) (by decide)) src (((kind less).secondSize ..).trans (by decide)) ?_)
    (by decide)
  intro Θ e left next su nu
  refine Fits.pad ((B.map e).child (d:=2^235) (by decide : 0 ≤ 1)
    (Row.MP.numMap e (pad ny (by decide))) ((num e na).enlarge (by decide) (by decide))
    next (((kind less).relationSize ..).trans (by decide)) ?_) (by decide)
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
  have ta : Tree Ξ t'.slots f'' t'.reg (stack less) a.succ.succ 16 :=
    ((hs.map g).install 1 (avoids less (by decide : 7 ≠ 9))).install 0
      (avoids less (by decide : 7 ≠ 10))
  have ru : Register t' f'' 9 1 := ⟨.there .here,rfl,rfl⟩
  have rv : Register t' f'' 10 0 := ⟨.here,rfl,rfl⟩
  have l := carry j left
  rw [entryMap] at l
  have wa := V.write (by decide : 0 ≤ 1)
    (.reg (old rx (by decide) (by decide)) (Row.MP.numMap g nx).arithmetic) ta
    (.reg ru (num j (AddSeed.pad nu (by decide)))) (by decide : 5 ≠ 11)
    (avoids less (by decide : 7 ≠ 11)) (by decide : 9 ≠ 11) l
  have wb := V.write (by decide : 0 ≤ 1)
    (.reg (old ry (by decide) (by decide)) (Row.MP.numMap g ny).arithmetic) ta
    (.reg rv (AddSeed.pad nv (by decide))) (by decide : 6 ≠ 11)
    (avoids less (by decide : 7 ≠ 11)) (by decide : 10 ≠ 11) right
  have rb' := readYes B'.base (old rb (by decide) (by decide)) (Row.MP.numMap g nb).arithmetic
    (num g nw) (Index.liftNum g one)
  have pred := read less B'.base ru rv (num j (AddSeed.pad nu (by decide)))
    (AddSeed.pad nv (by decide))
  have relEq : (kind less).relation b.succ.succ (1 : Fin (n+2)) 0 w.succ.succ =
      law (.eq b.succ.succ w.succ.succ) (rel less 1 0) := by cases less <;> rfl
  change Pf Ξ ((kind less).relation b.succ.succ 1 0 w.succ.succ) 0 at truth
  rw [relEq] at truth
  have eq := (rb'.iff pred).apply truth (by cases less <;> exact of_decide_eq_true rfl)
  have body := Stage.both wa (Stage.both (q:=.iff (MatrixEval.Table.yes (.var 8)) (test less))
    wb eq)
  exact (Stage.pick (j:=9) B'.lim (su.map j) (Stage.pick (j:=10) U.lim sv body)).pad
    (by decide)

end Compare

open MatrixEval.Coding (pair)
variable {d k : Nat}

def prior (k : Nat) (W x y a b : Fin n) (i : Fin (k+5)) :=
  if i.val = k then b else
  if i.val = k+1 then a else
  if i.val = k+2 then y else
  if i.val = k+3 then x else W

/-- After the last coding operation the four registers are unchanged and
all numeric slots are available for instantiating the local law. -/
theorem guarded {p : P} {gs : List (Guard (k+5))}
    (ok : ordered gs) (len : gs.length = k) (bound : k ≤ 25)
    (run : ∀ {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
      {t : Stage C m} {f : Fin m → Fin n} {L l M v c : Fin n} (τ : Fin (k+5) → Fin n),
      Frame Γ good (τ ⟨k+4,by omega⟩) L l M v c t f →
      Register t f 5 (τ ⟨k+3,by omega⟩) → Register t f 6 (τ ⟨k+2,by omega⟩) →
      Register t f 7 (τ ⟨k+1,by omega⟩) → Register t f 8 (τ ⟨k,by omega⟩) →
      Built Γ τ 0 → supplied Γ τ gs → Fits Γ (t.view f p) (2^238)) :
    Check good (MatrixEval.Table.two p) (2^242) := by
  refine Check.pad (binary (d:=2^239) ?_) (by decide)
  intro n m Γ C t f W L l M v c B x y a b rx ry ra rb sx sy sa sb
  have vals : Built Γ (prior k W x y a b) gs.length := by
    intro i lo hi
    unfold prior
    split
    · exact sb.num.arithmetic
    split
    · exact sa.num.arithmetic
    split
    · exact sy.num.arithmetic
    split
    · exact sx.num.arithmetic
    · omega
  refine Fits.pad (build (d:=2^238) B.base ok vals ?_) (by omega)
  intro o Δ g e τ same nums ready
  refine run (L:=g L) (l:=g l) (M:=g M) (v:=g v) (c:=g c) τ ?_ ?_ ?_ ?_ ?_ nums ready
  · rw [same _ (by simp only [len];omega)]
    simp only [prior,if_neg (show k+4 ≠ k by omega),if_neg (show k+4 ≠ k+1 by omega),
      if_neg (show k+4 ≠ k+2 by omega),if_neg (show k+4 ≠ k+3 by omega)]
    exact B.map e
  · rw [same _ (by simp only [len];omega)]
    simp only [prior,if_neg (show k+3 ≠ k by omega),if_neg (show k+3 ≠ k+1 by omega),
      if_neg (show k+3 ≠ k+2 by omega)]
    exact (rx (by decide)).map g
  · rw [same _ (by simp only [len];omega)]
    simp only [prior,if_neg (show k+2 ≠ k by omega),if_neg (show k+2 ≠ k+1 by omega)]
    exact (ry (by decide)).map g
  · rw [same _ (by simp only [len];omega)]
    simp only [prior,if_neg (show k+1 ≠ k by omega)]
    exact ra.map g
  · rw [same _ (by simp only [len];omega)]
    simp only [prior]
    exact rb.map g

/-- A pair of slots filled by a guard gives one node of the code tree. -/
theorem node {k : Nat} {ρ : Fin k → Fin n} (numbers : Built Γ ρ 0) (z : Fin k)
    (small : z.val + 1 < k) {α β : E} (p : AddSeed.Pf Γ (pairF x y (ρ z)) 0)
    (l : Tree Γ t.slots f t.reg α x d) (r : Tree Γ t.slots f t.reg β y d) :
    Tree Γ t.slots f t.reg (pair α β) (ρ z) (d+1) :=
  .node (AddSeed.pad (numbers z (Nat.zero_le _) small) (by decide))
    (AddSeed.pad p (by decide)) l r

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRestCompare

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRestCmp
section


/-! # The two arithmetic comparison rows with one common set of representatives -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename three)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval (E P Op)
open DecoderArithmetic.Values (num)
open Prepared.Tag.Scheme (labelAt pairAt litTree)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_prod
  Line.rename_num Line.rename_pair from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

namespace Compare
def goal (less : Bool) (code : E) : P :=
  .imp (MatrixEval.Table.f code (.var 7) (.var 8)) (outcomes less)

theorem assemble (less : Bool) (B : Frame Γ good W L l M v c t f)
    (rx : Register t f 5 x) (ry : Register t f 6 y)
    (ra : Register t f 7 a) (rb : Register t f 8 b)
    (nx : AddSeed.Pf Γ (number x) 0) (ny : AddSeed.Pf Γ (number y) 0)
    (na : AddSeed.Pf Γ (number a) 0) (nb : AddSeed.Pf Γ (number b) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (one : AddSeed.Pf Γ (numeralF w 1) 0)
    (ns : AddSeed.Pf Γ (number r) 0) (hs : Tree Γ t.slots f t.reg (stack less) r 16)
    {code : E} (root : Tree Γ t.slots f t.reg code i 17) (safe : Probe.Calc.avoids 11 code)
    (rule : Pf Γ ((entryF 1 W i a b).imp ((kind less).two W x y r b w)) 2200) :
    Fits Γ (t.view f (goal less code)) (2^238) := by
  have ta : Tree Γ t.slots f t.reg (.var 7) a 17 := .reg ra (AddSeed.pad na (by decide))
  have tb : Tree Γ t.slots f t.reg (.var 8) b 17 := .reg rb (AddSeed.pad nb (by decide))
  refine Fits.pad (B.require (d:=2^237) (by decide : 1 ≤ 1) root ta tb safe
    (by decide : 7 ≠ 11) (by decide : 8 ≠ 11) ?_) (by decide)
  intro Ω e prem
  have use := carry e rule
  rw [renameId] at use
  exact emit less (B.map e) rx ry rb
    ((num e nx).enlarge (by decide) le_rfl) ((num e ny).enlarge (by decide) le_rfl)
    (num e ns) ((num e nb).enlarge (by decide) le_rfl)
    (num e nw) (Index.liftNum e one) (hs.map e) (ap use prem)

def eqGuards : List (Guard 11) :=
  [.lit 5 0, .lit 4 1, .lit 3 3, .pair 9 8 2, .pair 5 2 1, .pair 3 1 0]

def ltGuards : List (Guard 24) :=
  [.lit 18 0, .lit 17 1, .lit 16 2, .lit 15 3, .lit 14 10] ++
    orderTree 22 21 18 17 16 15 14 13 12 11 10 9 8 7 6 5 4 3 2 1 ++ [.pair 18 20 0]

theorem useEq {ρ : Fin 11 → Fin n} (ok : Pf Γ (accepts eqLaw (ρ 10)) 2048)
    (data : supplied Γ ρ eqGuards) :
    Pf Γ ((entryF 1 (ρ 10) (ρ 0) (ρ 7) (ρ 6)).imp
      (Kind.eq.two (ρ 10) (ρ 9) (ρ 8) (ρ 7) (ρ 6) (ρ 4))) 2200 := by
  have H := Deriv.specialiseBlock (n:=1) (m:=10) (ρ:=fun _ => ρ 10) (p:=eqBody)
    ok ρ (Fin.cases rfl fun i => i.elim0) (by
      have sm := eqSize
      rw [eqLaw,universalsDepth] at sm
      unfold price K
      omega)
  unfold eqBody at H
  have p := discharge H data
  rw [rename,entryMap,Kind.twoMap] at p
  exact pad p (by decide)

theorem useLt {ρ : Fin 24 → Fin n} (ok : Pf Γ (accepts ltLaw (ρ 23)) 2048)
    (data : supplied Γ ρ ltGuards) :
    Pf Γ ((entryF 1 (ρ 23) (ρ 1) (ρ 20) (ρ 19)).imp
      (Kind.lt.two (ρ 23) (ρ 22) (ρ 21) (ρ 0) (ρ 19) (ρ 17))) 2200 := by
  have H := Deriv.specialiseBlock (n:=1) (m:=23) (ρ:=fun _ => ρ 23) (p:=ltBody)
    ok ρ (Fin.cases rfl fun i => i.elim0) (by
      have sm := ltSize
      rw [ltLaw,universalsDepth] at sm
      unfold price K
      omega)
  unfold ltBody at H
  have p := discharge H data
  rw [rename,entryMap,Kind.twoMap] at p
  exact pad p (by decide)
end Compare

open MatrixEval (equal ltCode exCode allCode)
open MatrixEval.Table (atom binder someChild allChildren one)
open Compare

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRestCmp

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRestTests
section

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename three)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval (E P Op)
open DecoderArithmetic.Values (num)
open Prepared.Tag.Scheme (labelAt pairAt litTree)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_prod
  Line.rename_num Line.rename_pair from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

open MatrixEval (equal ltCode exCode allCode)
open MatrixEval.Table (atom binder someChild allChildren one)

theorem checkEq :
    Check (combined rest) (atom (equal (.var 5) (.var 6)) (.var 7)
      (.eq (.var 9) (.var 10))) (2^242) := by
  refine guarded (k:=6) (gs:=Compare.eqGuards) (p:=Compare.goal false (equal (.var 5) (.var 6)))
    (by decide) (by decide) (by decide) ?_
  intro n m Γ C t f L l M v c ρ B rx ry ra rb ns S
  have law := Compare.useEq (clause (p:=eqLaw) (.tail _ (.tail _ List.mem_cons_self)) B.ready.valid) S
  change supplied Γ ρ Compare.eqGuards at S
  simp only [Compare.eqGuards,supplied] at S
  obtain ⟨zero,one',three',p₂,p₁,p₀,_⟩ := S
  have tx : Tree Γ t.slots f t.reg (.var 5) (ρ 9) 14 :=
    .reg rx (AddSeed.pad (ns 9 (by decide) (by decide)) (by decide))
  have ty : Tree Γ t.slots f t.reg (.var 6) (ρ 8) 14 :=
    .reg ry (AddSeed.pad (ns 8 (by decide) (by decide)) (by decide))
  have tz := litTree (st:=t) (ρ:=f) (d:=15) (ns 5 (by decide) (by decide)) zero (by decide)
  have tt := litTree (st:=t) (ρ:=f) (d:=16) (ns 3 (by decide) (by decide)) three' (by decide)
  have first := node ns 2 (by decide) p₂ tx ty
  have sec := node ns 1 (by decide) p₁ tz first
  have root := node ns 0 (by decide) p₀ tt sec
  exact Compare.assemble false B rx ry ra rb
    (ns 9 (by decide) (by decide)) (ns 8 (by decide) (by decide))
    (ns 7 (by decide) (by decide)) (ns 6 (by decide) (by decide))
    (ns 4 (by decide) (by decide)) one' (ns 7 (by decide) (by decide))
    (.reg ra (AddSeed.pad (ns 7 (by decide) (by decide)) (by decide)))
    root ⟨trivial,trivial,(by decide : 5 ≠ 11),(by decide : 6 ≠ 11)⟩ law

theorem checkLt :
    Check (combined rest) (atom (ltCode (.var 5) (.var 6))
      (MatrixEval.Coding.pair (.lit 0) (.var 7)) (.lt (.var 9) (.var 10))) (2^242) := by
  refine guarded (k:=19) (gs:=Compare.ltGuards) (p:=Compare.goal true (ltCode (.var 5) (.var 6)))
    (by decide) (by decide) (by decide) ?_
  intro n m Γ C t f L l M v c ρ B rx ry ra rb ns S
  have law := Compare.useLt (clause (p:=ltLaw)
    (.tail _ (.tail _ (.tail _ List.mem_cons_self))) B.ready.valid) S
  change supplied Γ ρ Compare.ltGuards at S
  simp only [Compare.ltGuards,orderTree,List.cons_append,List.nil_append,supplied] at S
  obtain ⟨zero,one',two,three',ten,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0,_⟩ := S
  have tx : Tree Γ t.slots f t.reg (.var 5) (ρ 22) 5 :=
    .reg rx (AddSeed.pad (ns 22 (by decide) (by decide)) (by decide))
  have ty : Tree Γ t.slots f t.reg (.var 6) (ρ 21) 8 :=
    .reg ry (AddSeed.pad (ns 21 (by decide) (by decide)) (by decide))
  have ta : Tree Γ t.slots f t.reg (.var 7) (ρ 20) 15 :=
    .reg ra (AddSeed.pad (ns 20 (by decide) (by decide)) (by decide))
  have tz := litTree (st:=t) (ρ:=f) (d:=0) (ns 18 (by decide) (by decide)) zero (by decide)
  have to' := litTree (st:=t) (ρ:=f) (d:=2) (ns 17 (by decide) (by decide)) one' (by decide)
  have ttwo := litTree (st:=t) (ρ:=f) (d:=3) (ns 16 (by decide) (by decide)) two (by decide)
  have tthree := litTree (st:=t) (ρ:=f) (d:=10) (ns 15 (by decide) (by decide)) three' (by decide)
  have tten := litTree (st:=t) (ρ:=f) (d:=12) (ns 14 (by decide) (by decide)) ten (by decide)
  have th := node ns 13 (by decide) p13 tz tz
  have ti := node ns 12 (by decide) p12 th (tz.raise (by decide : 0 ≤ 1))
  have tj := node ns 11 (by decide) p11 to' ti
  have tk := node ns 10 (by decide) p10 ttwo tj
  have tl := node ns 9 (by decide) p9 tk (tz.raise (by decide : 0 ≤ 4))
  have tm := node ns 8 (by decide) p8 tx tl
  have tp := node ns 7 (by decide) p7 (ttwo.raise (by decide : 3 ≤ 6)) tm
  have tq := node ns 6 (by decide) p6 (ttwo.raise (by decide : 3 ≤ 7)) tp
  have tr := node ns 5 (by decide) p5 tq ty
  have ts := node ns 4 (by decide) p4 (tz.raise (by decide : 0 ≤ 9)) tr
  have tt := node ns 3 (by decide) p3 tthree ts
  have tu := node ns 2 (by decide) p2 (tz.raise (by decide : 0 ≤ 11)) tt
  have tv := node ns 1 (by decide) p1 tten tu
  have stack := node ns 0 (by decide) p0 (tz.raise (by decide : 0 ≤ 15)) ta
  have root : Tree Γ t.slots f t.reg (ltCode (.var 5) (.var 6)) (ρ 1) 17 :=
    tv.raise (by decide)
  exact Compare.assemble true B rx ry ra rb
    (ns 22 (by decide) (by decide)) (ns 21 (by decide) (by decide))
    (ns 20 (by decide) (by decide)) (ns 19 (by decide) (by decide))
    (ns 17 (by decide) (by decide)) one' (ns 0 (by decide) (by decide))
    stack root
    ⟨trivial,trivial,trivial,trivial,
      ⟨trivial,trivial,(by decide : 5 ≠ 11),⟨trivial,trivial,⟨⟨trivial,trivial⟩,trivial⟩⟩,trivial⟩,
      (by decide : 6 ≠ 11)⟩ law

theorem checksOfBinders
    (some : Check (combined rest) (binder (exCode (.var 5) (.var 6))
      (someChild one) (allChildren (.lit 0))) (2^242))
    (all : Check (combined rest) (binder (allCode (.var 5) (.var 6))
      (allChildren one) (someChild (.lit 0))) (2^242)) :
    CoreChecks (combined rest) :=
  checksOf checkEq checkLt some all

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRestTests

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderIssue
section


/-! # The two bounded quantifier rows of the numerical verifier -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename three)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval (E P Op)
open DecoderArithmetic.Values (num)
open Prepared.Tag.Scheme (labelAt pairAt litTree)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_prod
  Line.rename_num Line.rename_pair Line.rename_number from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

open MatrixEval (exCode allCode)
open MatrixEval.Table (binder someChild allChildren one)
open MatrixEval.Coding (pair)

def binderBranch (every : Bool) (value : E) : P :=
  if every then allChildren value else someChild value

def binderResult (every : Bool) : P :=
  MatrixEval.Table.out (.both
    (MatrixEval.Table.t (.var 5) (pair (.lit 0) (pair (.lit 0) (.var 7))) (.var 9))
    (.both (.imp (MatrixEval.Table.yes (.var 8)) (binderBranch every one))
      (.imp (.neg (MatrixEval.Table.yes (.var 8))) (binderBranch (!every) (.lit 0)))))

/-- The signed child check is invoked *after* the common row has been
opened. The two numerals here are the ones used to construct the code. -/
def EmitBinder : Prop :=
  ∀ {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c x y a b z w : Fin n} (every : Bool),
    Frame Γ good W L l M v c t f →
    Register t f 5 x → Register t f 6 y → Register t f 7 a → Register t f 8 b →
    AddSeed.Pf Γ (number x) 0 → AddSeed.Pf Γ (number y) 0 →
    AddSeed.Pf Γ (number a) 0 → AddSeed.Pf Γ (number b) 0 →
    AddSeed.Pf Γ (number z) 0 → AddSeed.Pf Γ (numeralF z 0) 0 →
    AddSeed.Pf Γ (number w) 0 → AddSeed.Pf Γ (numeralF w 1) 0 →
    Pf Γ (bindResult every W x y a b z w) 2201 →
    Fits Γ (t.view f (binderResult every)) (2^237)

theorem signsMap (g : Fin n → Fin m) (every : Bool) (W y a b z w i : Fin n) :
    rename g (signs every W y a b z w i) = signs every (g W) (g y) (g a)
      (g b) (g z) (g w) (g i) := by
  cases every <;>
    simp only [signs,children,child,Bool.not_true,Bool.not_false,if_true,
      Bool.false_eq_true,if_false,Line.rename_ex,Line.rename_and,Line.rename_pair,
      Line.rename_number,entryMap,rename] <;> rfl

theorem bindMap (g : Fin n → Fin m) (every : Bool) (W x y a b z w : Fin n) :
    rename g (bindResult every W x y a b z w) = bindResult every (g W) (g x) (g y) (g a)
      (g b) (g z) (g w) := by
  simp only [bindResult,Line.rename_ex,Line.rename_and,Line.rename_pair,entryMap,signsMap]
  rfl

namespace Quantifier

def goal (every : Bool) (code : E) : P :=
  .imp (MatrixEval.Table.f code (.var 7) (.var 8)) (binderResult every)

theorem issue (emit : EmitBinder) (every : Bool) (B : Frame Γ good W L l M v c t f)
    (rx : Register t f 5 x) (ry : Register t f 6 y)
    (ra : Register t f 7 a) (rb : Register t f 8 b)
    (nx : AddSeed.Pf Γ (number x) 0) (ny : AddSeed.Pf Γ (number y) 0)
    (na : AddSeed.Pf Γ (number a) 0) (nb : AddSeed.Pf Γ (number b) 0)
    (nz : AddSeed.Pf Γ (number z) 0) (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (one : AddSeed.Pf Γ (numeralF w 1) 0)
    {code : E} (root : Tree Γ t.slots f t.reg code i 17) (safe : Probe.Calc.avoids 11 code)
    (rule : Pf Γ ((entryF 1 W i a b).imp (bindResult every W x y a b z w)) 2200) :
    Fits Γ (t.view f (goal every code)) (2^238) := by
  have ta : Tree Γ t.slots f t.reg (.var 7) a 17 := .reg ra (AddSeed.pad na (by decide))
  have tb : Tree Γ t.slots f t.reg (.var 8) b 17 := .reg rb (AddSeed.pad nb (by decide))
  refine Fits.pad (B.require (d:=2^237) (by decide : 1 ≤ 1) root ta tb safe
    (by decide : 7 ≠ 11) (by decide : 8 ≠ 11) ?_) (by decide)
  intro Ω e prem
  have use := carry e rule
  rw [renameId] at use
  exact emit every (B.map e) rx ry ra rb (num e nx) (num e ny) (num e na) (num e nb)
    (num e nz) (Index.liftNum e zero) (num e nw) (Index.liftNum e one) (ap use prem)

end Quantifier
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderIssue
