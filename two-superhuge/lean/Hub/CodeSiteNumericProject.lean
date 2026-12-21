import Hub.CodeSiteNumericTailRead
import Hub.CodeRowUnarySubstReadEntry
import Hub.CodeSiteNumericEmitPush
import Hub.CodeRowTrailProof
import Hub.CodeRowUnaryLookupBase
import Hub.CodeRowBinderAlignPush

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProject
section



/-! # Reading a proposed row at the singleton address

A table lookup can use an independent derivation of the three pairing
equations. Project their outputs, beginning at the two equal addresses.
This recovers the literal kind, program, numerical stack and answer.
No grammatical unambiguity assumption about the program is used.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Strong (Pf K pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
open private Initial.project from Hub.CodeSiteNumericTailRead
open private Row.Rejection.Probe.One.Counter.distinct
  from Hub.CodeRowUnarySubstReadEntry
open private Search.Reflection.Operation.Forward.Joint.getEmpty
  Search.Reflection.Operation.Forward.Joint.insert
  from Hub.ForcingHierarchyGuard
open private Line.rename_comp from Hub.ClassCost
variable {n m k t d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {c a b h r w x y z u v l i j S : Fin n} {Q : HF.Formula n}

structure Fields (Γ : List (HF.Formula n)) (h c a b u x y z : Fin n) (d : Nat) : Prop where
  kind : Pf Γ (.eq h u) d
  code : Pf Γ (.eq c x) d
  stack : Pf Γ (.eq a y) d
  value : Pf Γ (.eq b z) d

theorem Fields.map (s : Fields Γ h c a b u x y z d) (e : Force.extend f Γ Δ) :
    Fields Δ (f h) (f c) (f a) (f b) (f u) (f x) (f y) (f z) d :=
  ⟨carry e s.kind, carry e s.code, carry e s.stack, carry e s.value⟩

theorem project (A : Base Γ) (eq : Pf Γ (.eq i j) d)
    (p : Address Γ k i c a b h r w) (q : Address Γ t j x y z u v l) :
    Fields Γ h c a b u x y z (d+2^227) := by
  have mid := Initial.project A eq p.outer q.outer r v (.inr ⟨rfl,rfl⟩)
  have tail := Initial.project A mid p.middle q.middle w l (.inr ⟨rfl,rfl⟩)
  exact ⟨pad (Initial.project A eq p.outer q.outer h u (.inl ⟨rfl,rfl⟩)) (by omega),
    pad (Initial.project A mid p.middle q.middle c x (.inl ⟨rfl,rfl⟩)) (by omega),
    pad (Initial.project A tail p.inner q.inner a y (.inl ⟨rfl,rfl⟩)) (by omega),
    pad (Initial.project A tail p.inner q.inner b z (.inr ⟨rfl,rfl⟩)) (by omega)⟩

/-- Project either child at an internal node of a program, without
assuming the output equality belongs to the smaller arithmetic calculus. -/
theorem projectPair (A : Base Γ) (eq : Pf Γ (.eq i j) d)
    (p : Pf Γ (pairF c a i) 0) (q : Pf Γ (pairF x y j) 0) :
    Pf Γ (.eq c x) (d+2^225) ∧ Pf Γ (.eq a y) (d+2^225) :=
  ⟨Initial.project A eq p q c x (.inl ⟨rfl,rfl⟩),
    Initial.project A eq p q a y (.inr ⟨rfl,rfl⟩)⟩

theorem distinct (A : Base Γ) (hk : k ≤ 31) (ht : t ≤ 31) (ne : t ≠ k)
    (p : Pf Γ (numeralF h k) 24) (q : Pf Γ (numeralF u t) 24)
    (eq : Pf Γ (.eq u h) d) : Pf Γ .bot (d+66000) := by
  let P := numeralF h k
  let Q := numeralF u t
  let R := HF.Formula.eq u h
  have i := Force.comp (Force.addContext Γ P) (Force.addContext _ Q)
  have j := Force.comp i (Force.addContext _ R)
  have no := Row.Rejection.Probe.One.Counter.distinct (k:=h) (y:=u) (A.map j)
    hk ht (Ne.symm ne) (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have out := no.enlarge (show AddSeed.K ≤ K by decide) le_rfl
  exact pad (((out.inlineProof (extra Q (extra P eq))).inlineProof (extra P q)).inlineProof p)
    (by omega)

theorem readSingle (A : Base Γ) (row : SingleRow Γ S i)
    (addr : Address Γ k i c a b h r w) (hk : k ≤ 1) (ht : t ≤ 1)
    (E : Pf Γ (entryF t S x y z) 0) (sz : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → t = k → Pf Δ (.eq (f x) (f c)) (2^228) →
      Pf Δ (.eq (f y) (f a)) (2^228) → Pf Δ (.eq (f z) (f b)) (2^228) →
      Pf Δ (rename f Q) d) : Pf Γ Q (max d (2^229)+3000) := by
  refine pad (withEntry (d:=max d (2^229)) ht E sz ?_) (by omega)
  intro m Δ f j k' u v l _ hit target
  have eq := project (A.map j) ((row.map j).only hit) target (addr.map j)
  by_cases e : t = k
  · exact pad (go j e (pad eq.code (by decide)) (pad eq.stack (by decide))
      (pad eq.value (by decide))) (le_max_left ..)
  have bad := distinct (A.map j) (hk.trans (by decide)) (ht.trans (by decide)) e
    (addr.map j).label target.label eq.kind
  apply (extra ((rename f Q).imp .bot) bad).impI.classical.enlarge _ (by omega)
  simp only [price,K,depth,depth_rename]; omega

/-- Allocate the singleton for a new row from an empty member of the
inductive seed. Its validity as a table is not needed. -/
theorem withSingle (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ) (i : Fin n)
    (sz : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ S, SingleRow Δ S (f i) → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+2^226) := by
  have q := Search.Reflection.Operation.Forward.Joint.getEmpty
    (A.closed _ List.mem_cons_self)
  have zero := q.enlarge (show AddSeed.K ≤ K by decide) le_rfl
  let H := empty (0 : Fin (n+1))
  let Δ := H :: Γ.map (rename Fin.succ)
  let P := insertAt (0 : Fin (n+1)).succ i.succ.succ 0
  have e := Strong.bind Γ H
  have e' := Strong.bind Δ P
  have add := Search.Reflection.Operation.Forward.Joint.insert
    (DecoderArithmetic.Values.closedMap e paid) 0 i.succ
  have a := add.enlarge (show AddSeed.K ≤ K by decide) le_rfl
  have h : Pf Δ H 0 := get List.mem_cons_self
  have out : Pf (P :: Δ.map (rename Fin.succ)) (rename Fin.succ (rename Fin.succ Q)) d := by
    rw [Line.rename_comp]
    exact go (Force.comp e e') 0 ⟨(0 : Fin (n+1)).succ, carry e' h, get List.mem_cons_self⟩
  have t := a.exE (q:=rename Fin.succ Q) out (of_decide_eq_true rfl)
    (by simp only [price,K,depth_rename]; omega)
  exact pad (zero.exE t (of_decide_eq_true rfl) (by simp only [price,K]; omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProject

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitSelect
section



/-! # Selecting an emission rule -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open SetArithmetic (rename)
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Trail (Stage)
open Strong (Pf K pad get ap extra carry)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open DecoderArithmetic.Values (num)
open private Line.rename_num Line.rename_pair from Hub.ClassCost
variable {B : SortContext sig} {n m o j k d : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula o)} {g : Fin n → Fin o} {t : Stage B m} {f : Fin m → Fin n}
  {η : Nat → Fin n} {x y z a b c R L M l v H : Fin n} {α β γ : E} {p q : P}
open Probe.Logic.Special
open Root.Proof (entryF)
variable {mode : Bool} {s : Fin n}
open Row.Rejection.Trail (done)
open Probe.Logic.Special.Alignment (Address)
open Root.Proof (entryMap)
open Root.Proof.Scan
open Source.Forcing.Decoder (four)
namespace Emit
variable {U Y i N : Fin n} {Q : HF.Formula n} {r : Rule}

variable {F J : HF.Formula n} {P : HF.Formula (n+1)} {e : Nat}
open GraphKit (depth_and depth_ex)

/-! ## Reading the bounded witnesses of an emission constructor

Keep the graph of the emitted expression intact. A client can open
exactly the outer operation without expanding the formula below it.
-/

section
open private renameId from Hub.CodeSetBlock

theorem takeNum (h : Pf Γ (bindNum U P) 0) (size : depth (bindNum U P) ≤ 2^245)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      AddSeed.Pf Δ (number 0) 0 → Pf Δ P 0 → depth P ≤ 2^245 → Pf Δ .bot d) :
    Pf Γ .bot (d+150) := by
  let T := andF (HF.Formula.mem 0 U.succ) (andF (number 0) P)
  let Θ := T :: Γ.map (rename Fin.succ)
  have i := Strong.bind Γ T
  rw [bindNum,depth_ex,depth_and,depth_and] at size
  have t : Pf Θ T 0 := get List.mem_cons_self
  have r := t.right (by unfold price K; rw [depth_and,depth_and]; omega)
  have b : price (andF (number 0) P) ≤ K := by rw [price,depth_and]; unfold K; omega
  have j := Force.addContext Θ (number 0)
  have k := Force.addContext (number 0 :: Θ) P
  have c := go (Force.comp (Force.comp i j) k) (AddSeed.get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (by omega)
  apply pad (h.exE (p:=T) (q:=.bot)
    ((c.inlineProof (extra _ (r.right b))).inlineProof (r.left b)) ?_ (of_decide_eq_true rfl)) (by omega)
  unfold T price K
  rw [depth_ex,depth_and,depth_and]
  omega

theorem splitAnd (h : Pf Γ (andF F J) 0) (size : depth (andF F J) ≤ 2^245)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ F 0 → Pf Δ J 0 → depth F ≤ 2^245 → depth J ≤ 2^245 → Pf Δ .bot d) :
    Pf Γ .bot (d+48) := by
  have z : price (andF F J) ≤ K := by unfold price K; omega
  rw [depth_and] at size
  have i := Force.comp (Force.addContext Γ F) (Force.addContext (F::Γ) J)
  have t := go i (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (by omega) (by omega)
  exact pad ((t.inlineProof (extra F (h.right z))).inlineProof (h.left z)) (by omega)

theorem splitOr (h : Pf Γ (orF F J) 0) (size : depth (orF F J) ≤ 2^245)
    (l : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ F 0 → depth F ≤ 2^245 → Pf Δ .bot d)
    (r : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ J 0 → depth J ≤ 2^245 → Pf Δ .bot e) :
    Pf Γ .bot (max d e+6) := by
  change depth (.imp (F.imp .bot) J) ≤ 2^245 at size
  rw [depth,depth] at size
  have neg : Pf Γ (F.imp .bot) (d+2) := by
    apply (l (Force.addContext Γ F) (get List.mem_cons_self) (by omega)).impI.enlarge _ le_rfl
    simp only [price,K,depth]; omega
  have last : Pf Γ (J.imp .bot) (e+2) := by
    apply (r (Force.addContext Γ J) (get List.mem_cons_self) (by omega)).impI.enlarge _ le_rfl
    simp only [price,K,depth]; omega
  exact pad (ap last (ap h neg)) (by omega)

theorem openOp {op : MatrixEval.Op} (h : Pf Γ (graph (.bin op α β) U η z) 0)
    (size : depth (graph (.bin op α β) U η z) ≤ 2^245)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ x y, AddSeed.Pf Δ (number x) 0 → AddSeed.Pf Δ (number y) 0 →
      Pf Δ (graph α (g U) (g ∘ η) x) 0 → Pf Δ (graph β (g U) (g ∘ η) y) 0 →
      Pf Δ (opGraph op x y (g z)) 0 → depth (graph α (g U) (g ∘ η) x) ≤ 2^245 →
      depth (graph β (g U) (g ∘ η) y) ≤ 2^245 → Pf Δ .bot d) :
    Pf Γ .bot (d+396) := by
  rw [graph] at h size
  refine takeNum (d:=d+246) h size ?_
  intro Δ i nx a sa
  refine takeNum (d:=d+96) a sa ?_
  intro Θ j ny b sb
  refine splitAnd (d:=d+48) b sb ?_
  intro Λ k l m sl sm
  refine splitAnd (d:=d) m sm ?_
  intro Ξ u r s sr _
  let v := Force.comp k u
  exact go (Force.comp (Force.comp i j) v) 1 0 (num (Force.comp j v) nx)
    (num v ny) (l.weaken (fun _ hz => by simpa [renameId] using u _ hz)) r s sl sr
end

/-! ## One positive alternative at an actual emission address -/

section
structure Value (Γ : List (HF.Formula n)) (U : Fin n) (η : Nat → Fin n)
    (α : E) (x : Fin n) : Prop where
  num : AddSeed.Pf Γ (number x) 0
  val : Pf Γ (graph α U η x) 0
  size : depth (graph α U η x) ≤ 2^245

theorem Value.map (v : Value Γ U η α x) (e : Force.extend g Γ Δ) :
    Value Δ (g U) (g ∘ η) α (g x) := by
  have h := carry e v.val
  rw [graphMap] at h
  exact ⟨DecoderArithmetic.Values.num e v.num,h,by rw [← graphMap,depth_rename];exact v.size⟩

theorem Value.openBinary {op : MatrixEval.Op} (v : Value Γ U η (.bin op α β) z)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ x y, Value Δ (g U) (g ∘ η) α x → Value Δ (g U) (g ∘ η) β y →
      Pf Δ (opGraph op x y (g z)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+396) :=
  openOp v.val v.size
    (fun j x y nx ny l r p sl sr => go j x y ⟨nx,l,sl⟩ ⟨ny,r,sr⟩ p)

def Observed (Γ : List (HF.Formula n)) (U : Fin n) (η : Nat → Fin n) (α β γ : E)
    (Q : Fin n → Fin n → Fin n → HF.Formula n) :=
  ∃ x y z, Value Γ U η α x ∧ Value Γ U η β y ∧ Value Γ U η γ z ∧ Pf Γ (Q x y z) 0

def Branch (Γ : List (HF.Formula n)) (U H i : Fin n) (η : Nat → Fin n)
    (m : Bool) : Rule → Prop
  | .both l r => Branch Γ U H i η m l ∨ Branch Γ U H i η m r
  | .demand j h a b rest => Observed Γ U η h a b (entryF j H) ∧ Branch Γ U H i η m rest
  | .output a b => Observed Γ U η (key m) a b (Alignment.index (tag m) i)

theorem Observed.demand (v : Observed Γ U η α β γ (entryF j H)) (e : Force.extend g Γ Δ) :
    Observed Δ (g U) (g ∘ η) α β γ (entryF j (g H)) := by
  obtain ⟨x,y,z,h,a,b,t⟩ := v
  have p := carry e t
  rw [entryMap] at p
  exact ⟨g x,g y,g z,h.map e,a.map e,b.map e,p⟩

def toll : Rule → Nat
  | .both a b => max (toll a) (toll b)+6
  | .demand _ _ _ _ rest => toll rest+642
  | .output .. => 594

private theorem inspect {T : HF.Formula (n+3)}
    (h : Pf Γ (triple U η α β γ T) 0) (size : depth (triple U η α β γ T) ≤ 2^245)
    (go : ∀ {Δ : List (HF.Formula (n+3))}, Force.extend (Fin.succ ∘ Fin.succ ∘ Fin.succ) Γ Δ →
      Value Δ U.succ.succ.succ (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ η) α 2 →
      Value Δ U.succ.succ.succ (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ η) β 1 →
      Value Δ U.succ.succ.succ (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ η) γ 0 →
      Pf Δ T 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+594) := by
  unfold triple at h size
  refine takeNum (d:=d+444) h size ?_
  intro Δ i nx a sa
  refine takeNum (d:=d+294) a sa ?_
  intro Θ j ny b sb
  refine takeNum (d:=d+144) b sb ?_
  intro Λ k nz c sc
  refine splitAnd (d:=d+96) c sc ?_
  intro Ξ u hx p sx sp
  refine splitAnd (d:=d+48) p sp ?_
  intro Ψ v hy q sy sq
  refine splitAnd (d:=d) q sq ?_
  intro Φ w hz r sz _
  let t := Force.comp u (Force.comp v w)
  let a := Force.comp j (Force.comp k t)
  have left := carry (Force.comp v w) hx
  have mid := carry w hy
  rw [graphMap] at left mid
  have f := Force.comp i a
  have y := num (Force.comp k t) ny
  exact go f ⟨num a nx,left,sx⟩ ⟨y,mid,sy⟩
    ⟨num t nz,hz,sz⟩ r

theorem inspectRule (h : Pf Γ (applies U H i η mode r) 0)
    (size : depth (applies U H i η mode r) ≤ 2^245)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      Branch Δ (g U) (g H) (g i) (g ∘ η) mode r → Pf Δ .bot d) :
    Pf Γ .bot (d+toll r) := by
  induction r generalizing n with
  | output α β =>
    rw [applies] at h size
    rw [toll]
    refine inspect (d:=d) h size ?_
    intro Δ e x y z h
    exact go e ⟨2,1,0,x,y,z,h⟩
  | both a b l r =>
    rw [applies] at h size
    rw [toll]
    refine pad (splitOr (d:=d+toll a) (e:=d+toll b) h size ?_ ?_) (by omega)
    · intro Δ e h size
      exact l h size (fun u q => go (Force.comp e u) (.inl q))
    · intro Δ e h size
      exact r h size (fun u q => go (Force.comp e u) (.inr q))
  | demand j α β γ rest ih =>
    rw [applies] at h size
    rw [toll]
    refine pad (splitAnd (d:=d+toll rest+594) h size ?_) (by omega)
    intro Δ e x y sx sy
    refine inspect (d:=d+toll rest) x sx ?_
    intro Θ g a b c p
    have v : Observed Θ U.succ.succ.succ (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ η)
        α β γ (entryF j H.succ.succ.succ) := ⟨2,1,0,a,b,c,p⟩
    have w := carry g y
    rw [appliesMap] at w
    refine ih w (by rw [← appliesMap,depth_rename];exact sy) ?_
    intro m Φ f k result
    exact go (Force.comp e (Force.comp g k)) ⟨v.demand k,result⟩
end

/-! ## Recovering the emission constructor at an address

The least-set equation works on every address in H, including an
address that is nonstandard from the outside. Its six numerical
parameters are bound in the proof without an external search.
-/

section
open Root.Proof (withEntry)
variable {w : Fin n}

structure Available (Γ : List (HF.Formula n)) (η : Nat → Fin n) (m : Bool) : Prop where
  depth : AddSeed.Pf Γ (number (η 15)) 0
  srcA : AddSeed.Pf Γ (number (η 16)) 0
  srcB : AddSeed.Pf Γ (number (η 17)) 0
  dstA : AddSeed.Pf Γ (number (η 18)) 0
  dstB : AddSeed.Pf Γ (number (η 19)) 0
  target : AddSeed.Pf Γ (number (η 20)) 0
  bound : m = true → ∃ t, Pf Γ (numeralF t 2) 0 ∧ Pf Γ (.mem (η 20) t) 0

private theorem inspectChoose (h : Pf Γ (choose U H i w x y a b) 0)
    (size : depth (choose U H i w x y a b) ≤ 2^245)
    (nw : AddSeed.Pf Γ (number w) 0) (nx : AddSeed.Pf Γ (number x) 0)
    (ny : AddSeed.Pf Γ (number y) 0) (na : AddSeed.Pf Γ (number a) 0)
    (nb : AddSeed.Pf Γ (number b) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ η m, Available Δ η m →
      Branch Δ (g U) (g H) (g i) η m (if m then terms else formulas) → Pf Δ .bot d) :
    Pf Γ .bot (d+30000) := by
  rw [choose] at h size
  refine pad (splitOr (d:=d+20000) (e:=d+toll formulas) h size ?_ ?_)
    (by have : toll formulas ≤ 20000 := by decide
        omega)
  · intro Δ j p sp
    refine pad (takeNum (d:=d+19850) p sp ?_) (by omega)
    intro Θ k nz t st
    refine pad (splitAnd (d:=d+19000) t st ?_) (by omega)
    intro Λ l z u sz su
    rw [small] at z sz
    refine pad (takeNum (d:=d+18000) z sz ?_) (by omega)
    intro Φ m _ p sp
    refine pad (splitAnd (d:=d+toll terms) p sp ?_)
      (by have : toll terms ≤ 17000 := by decide
          omega)
    intro Ψ q two lt _ _
    let e := Force.comp m q
    let k' := Force.comp l e
    let f := Force.comp j (Force.comp k k')
    have src := carry e u
    rw [appliesMap] at src
    refine inspectRule (d:=d) src (by rw [← appliesMap,depth_rename];exact su) ?_
    intro o' Ξ g v br
    let r := Force.comp f v
    have t := carry v two
    rw [Line.rename_num] at t
    have grades := And.intro (num r nw) (And.intro (num r nx) (And.intro (num r ny) (And.intro (num r na) (num r nb))))
    obtain ⟨hw,hx,hy,ha,hb⟩ := grades
    exact go r ((g ∘ Fin.succ) ∘ args w.succ x.succ y.succ a.succ b.succ 0) true
      ⟨hw,hx,hy,ha,hb,
      num (Force.comp k' v) nz,fun _ => ⟨g 0,t,carry v lt⟩⟩ br
  · intro Δ e p sp
    refine inspectRule (d:=d) p sp ?_
    intro m Θ g u br
    let r := Force.comp e u
    exact go r _ false ⟨num r nw,num r nx,num r ny,num r na,num r nb,num r nw,by simp⟩ br

theorem inspectStep (h : Pf Γ (stepAt U H i) 0)
    (size : depth (stepAt U H i) ≤ 2^245)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ η m, Available Δ η m →
      Branch Δ (g U) (g H) (g i) η m (if m then terms else formulas) → Pf Δ .bot d) :
    Pf Γ .bot (d+30750) := by
  unfold stepAt at h size
  refine takeNum (d:=d+30600) h size ?_
  intro Δ j nw t st
  refine takeNum (d:=d+30450) t st ?_
  intro Θ k nx u su
  refine takeNum (d:=d+30300) u su ?_
  intro Λ l ny a sa
  refine takeNum (d:=d+30150) a sa ?_
  intro Φ m na b sb
  refine takeNum (d:=d+30000) b sb ?_
  intro Ξ p nb c sc
  let e := Force.comp m p
  let e' := Force.comp l e
  let e'' := Force.comp k e'
  have w := num e'' nw
  have x := num e' nx
  have y := num e ny
  refine inspectChoose c sc w x y (num p na) nb ?_
  intro m Δ f t
  exact go (Force.comp (Force.comp j e'') t)

theorem inspectEntry (h : Least.Fixed Γ operator N U U U H) (smallK : k ≤ 1)
    (row : Pf Γ (entryF k H x y z) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ i p r v, Address Δ k i (g x) (g y) (g z) p r v →
      ∀ η m, Available Δ η m →
      Branch Δ (g U) (g H) i η m (if m then terms else formulas) → Pf Δ .bot d) :
    Pf Γ .bot (d+34000) := by
  refine pad (withEntry (Q:=.bot) (d:=d+31000) smallK row (of_decide_eq_true rfl) ?_) (by omega)
  intro o Δ g j i p r v _ mem addr
  have read := ((h.map j).out mem).2
  have size := h.small
  let V := Source.Forcing.Decoder.four (g H) (g U) (g U) (g U)
  have sz : depth (Strong.test operator V i) ≤ 2^245 := by
    rw [Strong.test,depth_rename]
    omega
  unfold V at sz
  rw [operatorAt] at read sz
  let e := Force.addContext Δ (stepAt (g U) (g H) i)
  have bad := inspectStep (Γ:=stepAt (g U) (g H) i :: Δ) (d:=d) (get List.mem_cons_self) sz (by
    intro s Θ f l
    let u := Force.comp e l
    exact go (Force.comp j u) (f i) (f p) (f r) (f v) (addr.map u))
  exact pad (bad.inlineProof read) (by omega)
end

/-! ## Selecting an emission rule by its source tags

A short list of literal tags distinguishes all fifteen rules. After
checking the kind at the common address, read the first source pair.
Only applications in term position need the second source pair.
-/

section
variable {path : List Nat} {l' h s' w : Fin n}

inductive Path (Γ : List (HF.Formula n)) : List Nat → Fin n → Prop
  | done (x : Fin n) : Path Γ [] x
  | node {x y z : Fin n} {j : Nat} {rest : List Nat}
      (small : j ≤ 31) (lab : Pf Γ (numeralF x j) 0)
      (pair : Pf Γ (pairF x y z) 0) (next : Path Γ rest y) : Path Γ (j::rest) z

theorem Path.map (h : Path Γ path x) (e : Force.extend g Γ Δ) : Path Δ path (g x) := by
  induction h with
  | done => exact .done _
  | node small lab p _ ih =>
    have a := carry e lab
    have b := carry e p
    rw [Line.rename_num] at a
    rw [Line.rename_pair] at b
    exact .node small a b ih

def clash : List Nat → E → Bool
  | j::rest, .bin .pair (.lit k) γ => (decide (k ≤ 31 ∧ k ≠ j)) || clash rest γ
  | _,_ => false

theorem Path.different (A : Base Γ) (h : Path Γ path x) (v : Value Γ U η α y)
    (c : clash path α = true) (eq : Pf Γ (.eq y x) d) :
    Pf Γ .bot (d+2^226*path.length) := by
  induction path generalizing n α d with
  | nil => cases α <;> simp [clash] at c
  | cons j rest ih =>
    cases h with | @node x y z _ _ small lab p next =>
    obtain ⟨k,β,rfl⟩ : ∃ k β, α = E.bin .pair (.lit k) β := by
      cases α with
      | var | lit => simp [clash] at c
      | bin op a b =>
        cases op with
        | add | mul => simp [clash] at c
        | pair =>
          cases a with
          | var | bin => simp [clash] at c
          | lit i => exact ⟨i,b,rfl⟩
    rw [clash,Bool.or_eq_true,decide_eq_true_eq] at c
    rw [List.length_cons,Nat.mul_succ]
    refine pad (v.openBinary (d:=d+2^225+2^226*rest.length+66000) ?_) (by omega)
    intro o Δ g e i a l r pr
    have b := carry e p
    rw [Line.rename_pair] at b
    have w := projectPair (A.map e) (carry e eq) pr b
    rcases c with diff|tail
    · have lit := carry e lab
      rw [Line.rename_num] at lit
      exact pad (distinct (A.map e) small diff.1 diff.2 (pad lit (by decide))
        (k:=j) (pad l.val (by decide)) w.1) (by omega)
    exact pad (ih (A.map e) (next.map e) r tail w.2) (by omega)

def forbid (path : List Nat) : Rule → Bool
  | .both a b => forbid path a && forbid path b
  | .demand _ _ _ _ rest => forbid path rest
  | .output α _ => clash path α

theorem reject (A : Base Γ) (addr : Address Γ k i x y z h s' w)
    (hk : k ≤ 1) (u : Path Γ path y) (br : Branch Γ U H i η mode r)
    (blocked : tag mode ≠ k ∨ forbid path r = true) :
    Pf Γ .bot (2^229+2^226*path.length) := by
  induction r with
  | both a b left right =>
    rw [forbid,Bool.and_eq_true] at blocked
    rw [Branch] at br
    rcases br with h|h
    · exact left h (blocked.imp_right And.left)
    · exact right h (blocked.imp_right And.right)
  | demand _ _ _ _ _ ih =>
    rw [Branch] at br
    exact ih br.2 blocked
  | output α β =>
    rw [Branch] at br
    have hj : tag mode ≤ 1 := by cases mode <;> decide
    obtain ⟨d,a,b,v₁,v₂,v₃,t⟩ := br
    refine pad (Alignment.withAddress (p:=.bot) (d:=2^228+2^226*path.length)
      t hj (of_decide_eq_true rfl) ?_) (by omega)
    intro o Δ g e x' y' z' src
    have same := (A.map e).facts.data.basis.env.refl (g i)
    have fields := Root.Proof.Scan.project (A.map e) (same.enlarge (by decide) le_rfl)
      src (addr.map e)
    rcases blocked with ne|miss
    · exact pad (distinct (A.map e) (hk.trans (by decide)) (hj.trans (by decide))
        ne (addr.map e).label src.label fields.kind) (by omega)
    exact pad (Path.different (A.map e) (u.map e) (v₂.map e) miss fields.stack) (by omega)
end

/-! ## Keep just the alternatives compatible with the observed source tags -/

section
variable {path : List Nat} {h s' w : Fin n}

def trim (path : List Nat) : Rule → Rule
  | .both a b => if forbid path a then trim path b else
      if forbid path b then trim path a else .both (trim path a) (trim path b)
  | .demand j h a b rest => .demand j h a b (trim path rest)
  | .output a b => .output a b

theorem select (A : Base Γ) (addr : Address Γ k i x y z h s' w)
    (hk : k ≤ 1) (u : Path Γ path y) (br : Branch Γ U H i η mode r) :
    Branch Γ U H i η mode (trim path r) ∨ Pf Γ .bot (2^229+2^226*path.length) := by
  induction r with
  | output => exact .inl br
  | demand j a b c rest ih =>
    rw [Branch] at br
    rcases ih br.2 with t|bad
    · exact .inl ⟨br.1,t⟩
    · exact .inr bad
  | both a b left right =>
    rw [Branch] at br
    rw [trim]
    split
    · rename_i miss
      rcases br with h|h
      · exact .inr (reject A addr hk u h (.inr miss))
      · exact right h
    split
    · rename_i miss
      rcases br with h|h
      · exact left h
      · exact .inr (reject A addr hk u h (.inr miss))
    rw [Branch]
    rcases br with h|h
    · exact (left h).imp_left Or.inl
    · exact (right h).imp_left Or.inr

def selected (mode : Bool) (path : List Nat) :=
  trim path (if mode then terms else formulas)

theorem inversion (A : Base Γ) (h : Least.Fixed Γ operator N U U U H)
    (m : Bool) (u : Path Γ path y) (len : path.length ≤ 2)
    (row : Pf Γ (entryF (tag m) H x y z) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ i p r v, Address Δ (tag m) i (g x) (g y) (g z) p r v →
      ∀ η, Available Δ η m →
      Branch Δ (g U) (g H) i η m (selected m path) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+34000) := by
  have hk : tag m ≤ 1 := by cases m <;> decide
  refine inspectEntry (d:=max d (2^230)) h hk row ?_
  intro o Δ g e i p r v addr η m' names br
  by_cases eq : m' = m
  · subst m'
    rcases select (A.map e) addr hk (u.map e) br with chosen|bad
    · exact pad (go e i p r v addr η names chosen) (le_max_left ..)
    · exact pad bad (by omega)
  have ne : tag m' ≠ tag m := by cases m <;> cases m' <;> first | contradiction | decide
  exact pad (reject (A.map e) addr hk (u.map e) br (.inl ne)) (by omega)

theorem reveal (A : Base Γ) (addr : Address Γ (tag mode) i x y z h s' w)
    (br : Branch Γ U H i η mode (.output α β))
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ a b c, Value Δ (g U) (g ∘ η) (key mode) a →
      Value Δ (g U) (g ∘ η) α b → Value Δ (g U) (g ∘ η) β c →
      Pf Δ (.eq a (g x)) (2^228) → Pf Δ (.eq b (g y)) (2^228) →
      Pf Δ (.eq c (g z)) (2^228) → Pf Δ .bot d) :
    Pf Γ .bot (d+200) := by
  have hk : tag mode ≤ 1 := by cases mode <;> decide
  rw [Branch] at br
  obtain ⟨a,b,c,l,m,n,v⟩ := br
  refine Alignment.withAddress (p:=.bot) (d:=d) v hk (of_decide_eq_true rfl) ?_
  intro o Δ g e x' y' z' src
  have same := (A.map e).facts.data.basis.env.refl (g i)
  have f := Root.Proof.Scan.project (A.map e) (same.enlarge (by decide) le_rfl)
    src (addr.map e)
  exact go e (g a) (g b) (g c) (l.map e) (m.map e) (n.map e)
    (pad f.code (by decide)) (pad f.stack (by decide)) (pad f.value (by decide))
end

/-! ## Reading the exact emitted code of falsum or truth -/

section
open SetArithmetic (three)
open DecoderArithmetic.Commutative (pairDepth)

private theorem changeOutput (A : Base Γ) (h : Pf Γ (pairF x y z) 0)
    (eq : Pf Γ (.eq z a) (2^228)) :
    Pf Γ (pairF x y a) (2^229) := by
  have u : Order.AtRank.Agree K Γ (three x y z) (three x y a) (2^228+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · have t := Order.AtRank.refl (k:=K) (by decide) A.eq x
      exact ⟨pad t (by decide),pad t (by decide)⟩
    · have t := Order.AtRank.refl (k:=K) (by decide) A.eq y
      exact ⟨pad t (by decide),pad t (by decide)⟩
    exact ⟨pad eq (by decide),Order.AtRank.symm (by decide) A.eq eq⟩
  have t := Order.AtRank.congr A.eq (pairF 0 1 2)
    (by rw [pairDepth]; decide) _ _ u (by decide)
  rw [Line.rename_pair,Line.rename_pair,pairDepth] at t
  exact pad (ap t h) (by decide)

theorem Value.pairAt (v : Value Γ U η (.bin .pair α β) x) (A : Base Γ)
    (eq : Pf Γ (.eq x y) (2^228))
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ p q, Value Δ (g U) (g ∘ η) α p → Value Δ (g U) (g ∘ η) β q →
      Pf Δ (pairF p q (g y)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^229)+400) := by
  refine v.openBinary (d:=max d (2^229)+4) ?_
  intro o Δ g e p q l r h
  have m := changeOutput (A.map e) h (carry e eq)
  have i := Force.addContext Δ (pairF p q (g y))
  have u := go (Force.comp e i) p q (l.map i) (r.map i) (get List.mem_cons_self)
  exact (m.cut u).enlarge (max_le (max_le le_rfl (by simp only [price,depth,pairDepth];decide)) le_rfl) (by omega)

def lowCode := E.bin .pair (.lit 0) (.lit 0)
def highCode := E.bin .pair (.lit 7) (.bin .pair lowCode lowCode)

theorem zeroRule : selected false [0] = .output lowCode lowCode := rfl
theorem oneRule :
    selected false [1] = .output (.bin .pair (.lit 1) (.lit 0)) highCode := rfl

theorem bottom (A : Base Γ) (h : Least.Fixed Γ operator N U U U H)
    (t : Pf Γ (numeralF x 0) 0) (pr : Pf Γ (pairF x y a) 0) (row : Pf Γ (entryF 1 H z a b) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ u v, Pf Δ (numeralF u 0) 0 → Pf Δ (numeralF v 0) 0 →
      Pf Δ (pairF u v (g b)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+70000) := by
  refine pad (inversion (d:=max d (2^229)+600) A h false
    (.node (by decide) t pr (.done _)) (by decide) row ?_) (by omega)
  intro m Δ f e i p r v addr η _ br
  rw [zeroRule] at br
  refine reveal (d:=max d (2^229)+400) (A.map e) addr br ?_
  intro o Θ g k _ _ c _ _ w _ _ eq
  refine Value.pairAt (α:=.lit 0) (β:=.lit 0) (d:=d) w (A.map (Force.comp e k)) eq ?_
  intro o' Φ i u t v l r z
  exact go (Force.comp (Force.comp e k) u) t v l.val r.val z

private theorem pairCarry (e : Force.extend g Γ Δ) (h : Pf Γ (pairF x y z) 0) :
    Pf Δ (pairF (g x) (g y) (g z)) 0 := by
  have p := carry e h
  rw [Line.rename_pair] at p
  exact p

theorem top (A : Base Γ) (h : Least.Fixed Γ operator N U U U H)
    (t : Pf Γ (numeralF x 1) 0) (pr : Pf Γ (pairF x y a) 0) (row : Pf Γ (entryF 1 H z a b) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ i j p q t u v w, Pf Δ (numeralF i 7) 0 → Pf Δ (pairF i j (g b)) 0 →
      Pf Δ (pairF p q j) 0 → Pf Δ (numeralF t 0) 0 → Pf Δ (numeralF u 0) 0 →
      Pf Δ (pairF t u p) 0 → Pf Δ (numeralF v 0) 0 → Pf Δ (numeralF w 0) 0 →
      Pf Δ (pairF v w q) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+70000) := by
  refine pad (inversion (d:=max (d+1188) (2^229)+600) A h false
    (.node (by decide) t pr (.done _)) (by decide) row ?_) (by omega)
  intro m Δ f e i p r v addr η _ br
  rw [oneRule] at br
  refine reveal (d:=max (d+1188) (2^229)+400) (A.map e) addr br ?_
  intro o Θ g k _ _ c _ _ w _ _ eq
  refine Value.pairAt (α:=.lit 7) (β:=.bin .pair lowCode lowCode) (d:=d+1188)
    w (A.map (Force.comp e k)) eq ?_
  intro o' Φ a u i j seven lr root
  refine lr.openBinary (d:=d+792) ?_
  intro n' Ξ b h p q l r mid
  refine Value.openBinary (op:=.pair) (α:=.lit 0) (β:=.lit 0) (d:=d+396) l ?_
  intro n'' Ψ k' j' t z l1 l2 p'
  refine Value.openBinary (op:=.pair) (α:=.lit 0) (β:=.lit 0) (d:=d) (r.map j') ?_
  intro n''' Ω s v x y r1 r2 q'
  let y' := Force.comp j' v
  let r' := Force.comp h y'
  let total := Force.comp (Force.comp (Force.comp e k) u) r'
  have root' := pairCarry r' root
  have mid' := pairCarry y' mid
  exact go total (s (k' (b i))) (s (k' (b j))) (s (k' p)) (s (k' q)) (s t) (s z) x y
    (seven.map r').val root' mid' (l1.map v).val
    (l2.map v).val (pairCarry v p') r1.val r2.val q'
end

end Emit
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitSelect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitVariables
section





/-! # Emitting variables, zero and term requests -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Trail (Stage)
open Strong (Pf K pad get ap extra carry)
open GraphKit (depth)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open DecoderArithmetic.Values (num)
open private Line.rename_plus from Hub.ClassCost
variable {B : SortContext sig} {n m o j k d : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula o)} {g : Fin n → Fin o} {t : Stage B m} {f : Fin m → Fin n}
  {η : Nat → Fin n} {x y z a b c R L M l v H : Fin n} {α β γ : E} {p q : P}
open Probe.Logic.Special
open Root.Proof (entryF)
variable {mode : Bool} {s : Fin n}
open Row.Rejection.Trail (done)
open Root.Proof (entryMap)
open Root.Proof.Scan
open Source.Forcing.Decoder (four)
namespace Emit
variable {U Y i N : Fin n} {Q : HF.Formula n} {r : Rule}

variable {F J : HF.Formula n} {P : HF.Formula (n+1)} {e : Nat}

/-! ## The three variable slots of a term emission

The projected source contains index j, while its key is the pair r,z.
Recover the three register equalities before opening the emitted code.
-/

section
open Source.Forcing.Arithmetic.Test (tagged)
open Row.MP.Tag (mapPair mapTag)
open SetArithmetic (three)

open private DecoderArithmetic.Unpair.plusDepth from Hub.CodeAddSeedMul
variable {p' h j' r' k' u v' i' t' : Fin n}

def graphVar := MatrixEval.bvar (E.var 16)
def keyVar := MatrixEval.bvar (E.var 20)
def sumVar := MatrixEval.Table.plus (.var 16) (.var 15)
def targetVar := MatrixEval.op 3 keyVar (MatrixEval.bvar sumVar)

theorem varRule : selected true [0] = .output graphVar targetVar := rfl

structure SlotsAt (Γ : List (HF.Formula n)) (η : Nat → Fin n) (j r z : Fin n) : Prop where
  index : Pf Γ (.eq (η 16) j) (2^229)
  shift : Pf Γ (.eq (η 15) r) (2^229)
  target : Pf Γ (.eq (η 20) z) (2^229)

theorem SlotsAt.map (s : SlotsAt Γ η j' r' z) (e : Force.extend g Γ Δ) :
    SlotsAt Δ (g ∘ η) (g j') (g r') (g z) :=
  ⟨carry e s.index,carry e s.shift,carry e s.target⟩

private theorem combine (A : Base Γ) (p : Pf Γ (.eq a b) 0) (q : Pf Γ (.eq b c) (2^228+2^225)) :
    Pf Γ (.eq a c) (2^229) :=
  pad (Order.AtRank.trans (by decide) A.eq p q) (by decide)

theorem recoverSlots (A : Base Γ) (src : Pf Γ (pairF a j' x) 0) (keys : Pf Γ (pairF r' z h) 0)
    (head : Value Γ U η (key true) b) (code : Value Γ U η graphVar c)
    (eq : Pf Γ (.eq b h) (2^228)) (ev : Pf Γ (.eq c x) (2^228))
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      SlotsAt Δ (g ∘ η) (g j') (g r') (g z) → Pf Δ .bot d) :
    Pf Γ .bot (d+792) := by
  refine Value.openBinary (op:=.pair) (α:=.var 15) (β:=.var 20) (d:=d+396) head ?_
  intro m Δ g e r v hr hv p
  have w := projectPair (A.map e) (carry e eq) p (mapPair e keys)
  have er := combine (A.map e) (a:=g (η 15)) hr.val w.1
  have ez := combine (A.map e) (a:=g (η 20)) hv.val w.2
  refine Value.openBinary (op:=.pair) (α:=.lit 0) (β:=.var 16) (d:=d) (code.map e) ?_
  intro o Θ f u l y hl hy q
  let k := Force.comp e u
  have v := projectPair (A.map k) (carry k ev) q (mapPair k src)
  exact go k ⟨combine (A.map k) (a:=f (g (η 16))) hy.val v.2,carry u er,carry u ez⟩

private theorem argEq (A : Base Γ) (x : Pf Γ (.eq a b) 0) (y : Pf Γ (.eq a c) (2^229)) :
    Pf Γ (.eq b c) (2^229+8) :=
  (Order.AtRank.trans (by decide) A.eq (Order.AtRank.symm (by decide) A.eq x) y).enlarge
    le_rfl (by decide)

private theorem shiftSum (A : Base Γ) (eq : Pf Γ (.eq a j') (2^229+8))
    (er : Pf Γ (.eq b r') (2^229+8)) (p : Pf Γ (plus a b c) 0) :
    Pf Γ (plus j' r' c) (2^230) := by
  have u : Order.AtRank.Agree K Γ (three a b c) (three j' r' c) (2^229+13) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad eq (by decide),Order.AtRank.symm (by decide) A.eq eq⟩
    · exact ⟨pad er (by decide),Order.AtRank.symm (by decide) A.eq er⟩
    have t := Order.AtRank.refl (k:=K) (by decide) A.eq c
    exact ⟨pad t (by decide),pad t (by decide)⟩
  have t := Order.AtRank.congr A.eq (plus 0 1 2)
    (by rw [DecoderArithmetic.Unpair.plusDepth]; decide) _ _ u (by decide)
  rw [Line.rename_plus,Line.rename_plus,DecoderArithmetic.Unpair.plusDepth] at t
  exact pad (ap t p) (by decide)

theorem SlotsAt.readKey (s : SlotsAt Γ η j' r' z) (A : Base Γ)
    (code : Value Γ U η keyVar x)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      Pf Δ (tagged 0 (g x) (g z)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+500) := by
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 0) (β:=.var 20)
    (d:=max d (2^230)+100) code ?_) (by omega)
  intro o Δ g e t i tag arg p
  have R := A.map e
  have k := argEq (a:=g (η 20)) (b:=i) R arg.val (s.map e).target
  have pair := Probe.Calc.shiftPair (x:=t) (y:=i) (z:=g x) R p
    (Order.AtRank.refl (k:=K) (by decide) R.eq t) k
  let P := pairF t (g z) (g x)
  have i := Force.addContext Δ P
  have lab := Gate.taggedAt (k:=0) (t:=t) (x:=g z) (a:=g x) (by decide)
    (extra P tag.val) (get List.mem_cons_self)
  have q := go (Force.comp e (Force.comp i (Force.addContext (P::Δ) (tagged 0 (g x) (g z)))))
    (get List.mem_cons_self)
  apply (pair.cut (q.inlineProof lab)).enlarge _ (by omega)
  simp only [price,depth,K,DecoderArithmetic.Commutative.pairDepth];decide

theorem SlotsAt.readSum (s : SlotsAt Γ η j' r' z) (A : Base Γ)
    (code : Value Γ U η (MatrixEval.bvar sumVar) x)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ k, Pf Δ (number k) 0 → Pf Δ (plus (g j') (g r') k) 0 →
      Pf Δ (tagged 0 (g x) k) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+900) := by
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 0) (β:=sumVar)
    (d:=max d (2^230)+500) code ?_) (by omega)
  intro o Δ g e t k lab v pair
  have bound := Gate.taggedAt (k:=0) (t:=t) (x:=k) (a:=g x) (by decide) lab.val pair
  refine pad (Value.openBinary (op:=.add) (α:=.var 16) (β:=.var 15)
    (d:=max d (2^230)+100) v ?_) (by omega)
  intro m Θ f i y w yl wr p
  let h := Force.comp e i
  have B := A.map h
  have a := argEq (a:=f (g (η 16))) (b:=y) B yl.val (s.map h).index
  have b := argEq (a:=f (g (η 15))) (b:=w) B wr.val (s.map h).shift
  have out := shiftSum (c:=f k) B a b p
  let P := plus (f (g j')) (f (g r')) (f k)
  let T := tagged 0 (f (g x)) (f k)
  let u := Force.comp (Force.addContext Θ P) (Force.addContext (P::Θ) T)
  have no := go (Force.comp h u) (f k) (extra T (extra P ((v.map i).num.enlarge (by decide) le_rfl)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply (out.cut (no.inlineProof (extra P (mapTag i bound)))).enlarge _ (by omega)
  simp only [price,depth,K,DecoderArithmetic.Unpair.plusDepth];decide
end

/-! ## Inversion of the translation of a variable

For a variable at j, the two sides of the emitted equality query
the target at z and the shifted variable at j+r. This uses only the
observed row and the equations for its actual operands. -/

section
open Source.Forcing.Arithmetic.Test (tagged)
open Row.MP.Tag (mapPair mapTag)

variable {p' h j' r' k' u v' i' t' : Fin n}

private def Uses (Γ : List (HF.Formula n)) (j r z p : Fin n) (d : Nat) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
    ∀ k b c t s, Pf Δ (number k) 0 → Pf Δ (plus (g j) (g r) k) 0 →
      Pf Δ (tagged 0 b (g z)) 0 → Pf Δ (tagged 0 c k) 0 → Pf Δ (numeralF t 3) 0 →
      Pf Δ (pairF t s (g p)) 0 → Pf Δ (pairF b c s) 0 → Pf Δ .bot d

private theorem Uses.map (u : Uses Γ j' r' z p' d) (e : Force.extend g Γ Δ) :
    Uses Δ (g j') (g r') (g z) (g p') d := fun i => u (Force.comp e i)

private theorem readTarget (A : Base Γ) (s : SlotsAt Γ η j' r' z)
    (out : Value Γ U η targetVar y) (eq : Pf Γ (.eq y p') (2^228))
    (go : Uses Γ j' r' z p' d) : Pf Γ .bot (max d (2^230)+2300) := by
  refine pad (Value.pairAt (α:=.lit 3) (β:=.bin .pair keyVar (MatrixEval.bvar sumVar))
    (d:=max d (2^230)+1900) out A eq ?_) (by omega)
  intro o Δ g e t a lab rest root
  refine pad (rest.openBinary (d:=max d (2^230)+1500) ?_) (by omega)
  intro m Θ f i b c l r mid
  let k := Force.comp e i
  refine pad ((s.map k).readKey (d:=max d (2^230)+900) (A.map k) l ?_) (by omega)
  intro u Λ g' j lb
  let k' := Force.comp k j
  refine (s.map k').readSum (d:=d) (A.map k') (r.map j) ?_
  intro u' Φ f' h w nw add rb
  let b' := Force.comp j h
  let c' := Force.comp i b'
  have left := mapTag h lb
  have main := mapPair c' root
  have both := mapPair b' (show Pf Θ (pairF b c (f a)) 0 from mid)
  exact go (Force.comp k' h) w (f' (g' b)) (f' (g' c)) (f' (g' (f t)))
    (f' (g' (f a))) nw add left rb (lab.map c').val main both

theorem variableRow (A : Base Γ) (fixed : Least.Fixed Γ operator N U U U H)
    (tx : Pf Γ (tagged 0 x j') 0) (rz : Pf Γ (pairF r' z h) 0)
    (row : Pf Γ (entryF 0 H h x p') 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ k b c t s, Pf Δ (number k) 0 → Pf Δ (plus (g j') (g r') k) 0 →
        Pf Δ (tagged 0 b (g z)) 0 → Pf Δ (tagged 0 c k) 0 → Pf Δ (numeralF t 3) 0 →
        Pf Δ (pairF t s (g p')) 0 → Pf Δ (pairF b c s) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+70000) := by
  have main : Uses Γ j' r' z p' d := go
  refine pad (Row.Unary.Alignment.takeBoth (Q:=.bot) (d:=max d (2^230)+38000) tx
    ((Row.MP.Tag.tagSize (k:=0) (by decide) x j').trans (by decide)) (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ e tag pr
  have row' := carry e row
  rw [entryMap] at row'
  refine pad (inversion (d:=max d (2^230)+3292) (A.map e) (fixed.map e) true
    (.node (by decide) tag pr (.done _)) (by decide) row' ?_) (by omega)
  intro m Θ f i j h' r w addr η _ br
  rw [varRule] at br
  let k := Force.comp e i
  refine reveal (d:=max d (2^230)+3092) (A.map k) addr br ?_
  intro o Λ g l _ _ y key src out eq u v
  let w := Force.comp k l
  have a := mapPair (Force.comp i l) pr
  have b := mapPair w rz
  refine recoverSlots (d:=max d (2^230)+2300) (A.map w) a b key src eq u ?_
  intro o' Φ g' t slots
  let h := Force.comp w t
  exact readTarget (A.map h) slots (out.map t) (carry t v) (main.map h)
end

/-! ## The empty-set formula emitted for the numeral zero -/

section
open Row.MP.Tag (mapPair mapLit mapTag)
variable {h j' r' k' u v' i' t' : Fin n}

open Source.Forcing.Arithmetic.Test (tagged)
variable {ta body ti j₀ mem bot i₀ k₀ z₀ z' j₁ bt bv : Fin n}

def oldIndex := MatrixEval.Table.plus (.var 20) (.lit 1)
def memZero := E.bin .pair (.lit 2) (.bin .pair (MatrixEval.bvar (E.lit 0))
  (.bin .pair (MatrixEval.bvar oldIndex) (.lit 0)))
def zeroBody := MatrixEval.op 7 memZero lowCode
def zeroCode := E.bin .pair (.lit 9) zeroBody

theorem zeroTerm : selected true [2,0] = .output (MatrixEval.zero E) zeroCode := rfl

structure ZeroFields (Γ : List (HF.Formula n)) (z p ta body ti j mem bot i k z0 z' j1 bt bv : Fin n) : Prop where
  nta : Pf Γ (number ta) 0
  nbody : Pf Γ (number body) 0
  nti : Pf Γ (number ti) 0
  nj : Pf Γ (number j) 0
  nmem : Pf Γ (number mem) 0
  nbot : Pf Γ (number bot) 0
  ni : Pf Γ (number i) 0
  nk : Pf Γ (number k) 0
  nz0 : Pf Γ (number z0) 0
  nz' : Pf Γ (number z') 0
  nj1 : Pf Γ (number j1) 0
  nbt : Pf Γ (number bt) 0
  nbv : Pf Γ (number bv) 0
  allTag : Pf Γ (numeralF ta 9) 0
  allPair : Pf Γ (pairF ta body p) 0
  impTag : Pf Γ (numeralF ti 7) 0
  impPair : Pf Γ (pairF ti j body) 0
  parts : Pf Γ (pairF mem bot j) 0
  atom : Alignment.Atomic Γ 2 mem i k
  left : Pf Γ (tagged 0 i z0) 0
  zero : Pf Γ (numeralF z0 0) 0
  right : Pf Γ (tagged 0 k z') 0
  one : Pf Γ (numeralF j1 1) 0
  sum : Pf Γ (plus z j1 z') 0
  botTag : Pf Γ (numeralF bt 0) 0
  botValue : Pf Γ (numeralF bv 0) 0
  botPair : Pf Γ (pairF bt bv bot) 0

theorem ZeroFields.map {p ta body ti j mem bot i k z0 z' j1 bt bv : Fin n}
    (v : ZeroFields Γ z p ta body ti j mem bot i k z0 z' j1 bt bv) (e : Force.extend g Γ Δ) :
    ZeroFields Δ (g z) (g p) (g ta) (g body) (g ti) (g j) (g mem) (g bot) (g i) (g k) (g z0) (g z') (g j1) (g bt) (g bv) := by
  have out := carry e v.sum
  rw [Line.rename_plus] at out
  exact ⟨(num e (v.nta.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nbody.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nti.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nj.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nmem.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nbot.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.ni.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nk.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nz0.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nz'.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nj1.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nbt.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (v.nbv.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    mapLit e v.allTag,mapPair e v.allPair,mapLit e v.impTag,mapPair e v.impPair,mapPair e v.parts,
    v.atom.map e,mapTag e v.left,mapLit e v.zero,mapTag e v.right,mapLit e v.one,
    out,mapLit e v.botTag,mapLit e v.botValue,mapPair e v.botPair⟩
end

/-! ## Reading both variable arguments of the membership atom -/

section
open Row.MP.Tag (mapPair)
variable {h j' r' k' u v' i' t' : Fin n}

open Source.Forcing.Arithmetic.Test (tagged)
variable {ta body ti j₀ mem bot i₀ k₀ z₀ z' j₁ bt bv : Fin n}

open Row.MP.Tag (mapTag)
open private DecoderArithmetic.Unpair.plusDepth from Hub.CodeAddSeedMul
open SetArithmetic (three)

private theorem alignAdd (A : Base Γ) (eq : Pf Γ (.eq a z) (2^229+8)) (p : Pf Γ (plus a b c) 0) :
    Pf Γ (plus z b c) (2^230) := by
  have u : Order.AtRank.Agree K Γ (three a b c) (three z b c) (2^229+13) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad eq (by decide),Order.AtRank.symm (by decide) A.eq eq⟩
    · have t := Order.AtRank.refl (k:=K) (by decide) A.eq b
      exact ⟨pad t (by decide),pad t (by decide)⟩
    have t := Order.AtRank.refl (k:=K) (by decide) A.eq c
    exact ⟨pad t (by decide),pad t (by decide)⟩
  have t := Order.AtRank.congr A.eq (plus 0 1 2)
    (by rw [DecoderArithmetic.Unpair.plusDepth]; decide) _ _ u (by decide)
  rw [Line.rename_plus,Line.rename_plus,DecoderArithmetic.Unpair.plusDepth] at t
  exact pad (ap t p) (by decide)

private theorem oldVar (A : Base Γ) (arg : Pf Γ (.eq (η 20) z) (2^229))
    (v : Value Γ U η (MatrixEval.bvar oldIndex) x)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ k b, Pf Δ (number k) 0 → Pf Δ (number b) 0 → Pf Δ (tagged 0 (g x) k) 0 →
        Pf Δ (numeralF b 1) 0 → Pf Δ (plus (g z) b k) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+900) := by
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 0) (β:=oldIndex)
    (d:=max d (2^230)+500) v ?_) (by omega)
  intro o Δ g e t k lab w pair
  have bound := Gate.taggedAt (k:=0) (t:=t) (x:=k) (a:=g x) (by decide) lab.val pair
  refine pad (Value.openBinary (op:=.add) (α:=.var 20) (β:=.lit 1)
    (d:=max d (2^230)+100) w ?_) (by omega)
  intro m Θ f i y b l r p
  let h := Force.comp e i
  have B := A.map h
  have a := Order.AtRank.trans (by decide) B.eq
    (Order.AtRank.symm (x:=f (g (η 20))) (y:=y) (by decide) B.eq l.val) (carry h arg)
  have out := alignAdd (b:=b) (c:=f k) B (pad a (by decide)) p
  let P := plus (f (g z)) b (f k)
  let T := tagged 0 (f (g x)) (f k)
  let u := Force.comp (Force.addContext Θ P) (Force.addContext (P::Θ) T)
  have no := go (Force.comp h u) (f k) b
    ((w.map (Force.comp i u)).num.enlarge (by decide) le_rfl)
    ((r.map u).num.enlarge (by decide) le_rfl) (get List.mem_cons_self) (r.map u).val
    (get (.tail _ List.mem_cons_self))
  apply (out.cut (no.inlineProof (extra P (mapTag i bound)))).enlarge _ (by omega)
  simp only [price,depth,K,DecoderArithmetic.Unpair.plusDepth];decide

structure MemFields (Γ : List (HF.Formula n)) (z mem i k z0 z' j1 : Fin n) : Prop where
  ni : Pf Γ (number i) 0
  nk : Pf Γ (number k) 0
  nz0 : Pf Γ (number z0) 0
  nz' : Pf Γ (number z') 0
  nj1 : Pf Γ (number j1) 0
  atom : Alignment.Atomic Γ 2 mem i k
  left : Pf Γ (tagged 0 i z0) 0
  zero : Pf Γ (numeralF z0 0) 0
  right : Pf Γ (tagged 0 k z') 0
  one : Pf Γ (numeralF j1 1) 0
  sum : Pf Γ (plus z j1 z') 0

theorem readMem (A : Base Γ) (arg : Pf Γ (.eq (η 20) z) (2^229))
    (v : Value Γ U η memZero mem)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ i k z0 z' j1, MemFields Δ (g z) (g mem) i k z0 z' j1 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+2600) := by
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 2) (β:=.bin .pair (MatrixEval.bvar (.lit 0))
    (.bin .pair (MatrixEval.bvar oldIndex) (.lit 0))) (d:=max d (2^230)+2200) v ?_) (by omega)
  intro m Δ f e p q lab w outer
  refine pad (w.openBinary (d:=max d (2^230)+1800) ?_) (by omega)
  intro o Θ g j i u l r mid
  refine pad (r.openBinary (d:=max d (2^230)+1400) ?_) (by omega)
  intro o' Λ k t a b right nil inner
  have jt := Force.comp j t
  have ejt := Force.comp e jt
  have out := mapPair jt (show Pf Δ (pairF p q (f mem)) 0 from outer)
  have atom : Alignment.Atomic Λ 2 (k (g (f mem))) (k i) a :=
    ⟨(v.map ejt).num.enlarge (by decide) (by decide),(l.map t).num.enlarge (by decide) (by decide),
      right.num.enlarge (by decide) (by decide),k (g p),k (g q),k u,
      (lab.map jt).val,out,mapPair t mid,⟨b,nil.val,inner⟩⟩
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 0) (β:=.lit 0)
    (d:=max d (2^230)+1000) (l.map t) ?_) (by omega)
  intro o'' Ξ q j' lz z0 lab0 val0 p
  have left := Gate.taggedAt (k:=0) (t:=lz) (x:=z0) (a:=q (k i)) (by decide) lab0.val p
  let full := Force.comp ejt j'
  refine pad (oldVar (η:=q ∘ k ∘ g ∘ f ∘ η) (z:=q (k (g (f z)))) (d:=d+36) (A.map full) (carry full arg) (right.map j') ?_) (by omega)
  intro m' Ψ b' e z' j1 nz' nj1 rb one sum
  let e' := Force.addContext Ψ (tagged 0 (b' (q (k i))) (b' z0))
  let z := Force.comp e e'
  let tail := Force.comp j' z
  have got := go (Force.comp ejt tail) (b' (q (k i))) (b' (q a)) (b' z0) z' j1
    ⟨(l.map (Force.comp t tail)).num.enlarge (by decide) le_rfl,
      (right.map tail).num.enlarge (by decide) le_rfl,
      (val0.map z).num.enlarge (by decide) le_rfl,
      extra _ nz',extra _ nj1,atom.map tail,get List.mem_cons_self,
      (val0.map z).val,extra _ rb,extra _ one,extra _ sum⟩
  exact pad (got.inlineProof (mapTag e left)) (by omega)
end

/-! ## Inversion of the emitted arithmetic zero graph -/

section
open Row.MP.Tag (mapPair)
variable {h j' r' k' u v' i' t' : Fin n}

variable {ta body ti j₀ mem bot i₀ k₀ z₀ z' j₁ bt bv : Fin n}

def ZeroUse (Γ : List (HF.Formula n)) (z b : Fin n) (d : Nat) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
    ∀ ta body ti j mem bot i k z0 z' j1 bt bv, ZeroFields Δ (g z) (g b) ta body ti j mem bot i k z0 z' j1 bt bv → Pf Δ .bot d

theorem ZeroUse.map (u : ZeroUse Γ z b d) (e : Force.extend g Γ Δ) :
    ZeroUse Δ (g z) (g b) d := by
  intro m Θ f j
  have h := u (Force.comp e j)
  simp only [Function.comp_apply] at h
  exact h

private theorem bodyRead (A : Base Γ) (eq : Pf Γ (.eq (η 20) z) (2^229))
    (v : Value Γ U η zeroCode a) (ab : Pf Γ (.eq a b) (2^228))
    (use : ZeroUse Γ z b d) : Pf Γ .bot (max d (2^230)+4200) := by
  refine pad (Value.pairAt (d:=max d (2^230)+3800) (α:=.lit 9) (β:=zeroBody) v A ab ?_) (by omega)
  intro m Δ g e ta body ha hb allP
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 7) (β:=.bin .pair memZero lowCode)
    (d:=max d (2^230)+3400) hb ?_) (by omega)
  intro o Θ f i ti j hi hj impP
  refine pad (hj.openBinary (d:=max d (2^230)+3000) ?_) (by omega)
  intro o' Λ k l mem bot hm hbot mid
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 0) (β:=.lit 0)
    (d:=max d (2^230)+2600) hbot ?_) (by omega)

  intro o'' Ξ r u bt bv ht hv last
  let m := Force.comp e (Force.comp i (Force.comp l u))
  refine readMem (η:=r ∘ k ∘ f ∘ g ∘ η) (z:=r (k (f (g z)))) (d:=d) (A.map m) (carry m eq) (hm.map u) ?_
  intro n' Ψ a h x y z0 z' j1 t
  let e₃ := Force.comp u h
  let e₂ := Force.comp l e₃
  let e₁ := Force.comp i e₂
  have p1 := mapPair e₁ allP
  have p2 := mapPair e₂ (show Pf Θ (pairF ti j (f body)) 0 from impP)
  have p3 := mapPair e₃ (show Pf Λ (pairF mem bot (k j)) 0 from mid)
  have p4 := mapPair h (show Pf Ξ (pairF bt bv (r bot)) 0 from last)
  exact use (Force.comp e e₁) (a (r (k (f ta)))) (a (r (k (f body)))) (a (r (k ti)))
    (a (r (k j))) (a (r mem)) (a (r bot)) x y z0 z' j1 (a bt) (a bv)
    ⟨(ha.map e₁).num.enlarge (by decide) le_rfl,(hb.map e₁).num.enlarge (by decide) le_rfl,
     (hi.map e₂).num.enlarge (by decide) le_rfl,(hj.map e₂).num.enlarge (by decide) le_rfl,
     (hm.map e₃).num.enlarge (by decide) le_rfl,(hbot.map e₃).num.enlarge (by decide) le_rfl,
     t.ni,t.nk,t.nz0,t.nz',t.nj1,(ht.map h).num.enlarge (by decide) le_rfl,
     (hv.map h).num.enlarge (by decide) le_rfl,(ha.map e₁).val,p1,(hi.map e₂).val,p2,p3,
     t.atom,t.left,t.zero,t.right,t.one,t.sum,(ht.map h).val,(hv.map h).val,p4⟩

theorem zero {p : Fin n} (A : Base Γ) (fixed : Least.Fixed Γ operator N U U U H)
    (two : Pf Γ (numeralF t' 2) 0) (zero : Pf Γ (numeralF y 0) 0)
    (pr : Pf Γ (pairF t' y x) 0) (q : Pf Γ (pairF y y y) 0)
    (rz : Pf Γ (pairF r' z h) 0) (row : Pf Γ (entryF 0 H h x p) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ ta body ti j mem bot i k z0 z' j1 bt bv, ZeroFields Δ (g z) (g p) ta body ti j mem bot i k z0 z' j1 bt bv → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+70000) := by
  have main : ZeroUse Γ z p d := go
  refine pad (inversion (d:=max d (2^230)+4796) A fixed true
    (.node (by decide) two pr (.node (by decide) zero q (.done _))) (by decide) row ?_) (by omega)
  intro m Δ f e i p' r v addr η _ br
  rw [zeroTerm] at br
  refine reveal (d:=max d (2^230)+4596) (A.map e) addr br ?_
  intro o Θ g j _ _ _ key _ out eq _ vv
  refine Value.openBinary (op:=.pair) (α:=.var 15) (β:=.var 20) (d:=max d (2^230)+4200) key ?_
  intro o' Λ k l t x' _ atx pair
  let w := Force.comp j l
  let y := Force.comp e w
  have src := mapPair y rz
  have z' := projectPair (A.map y) (carry l eq) pair src
  have a' := Order.AtRank.trans (x:=k (g (η 20))) (y:=x') (by decide) (A.map y).eq atx.val z'.2
  exact bodyRead (η:=k ∘ g ∘ η) (A.map y) (pad a' (by decide)) (out.map l) (carry l vv) (main.map y)
end

/-! ## Inversion of the successor request and its bound target -/

section
open Row.MP.Tag (mapPair mapLit)
variable {h j' r' k' u v' i' t' : Fin n}

open private MatrixEval.RejectRoot.Numeric.Emit.unary from Hub.RootLink
open MatrixEval.RejectRoot.Numeric
variable {p' w o' h' i₀ : Fin n}

def succCode := MatrixEval.RejectRoot.Numeric.Emit.unary ArithmeticPath.canonical (.var 20) (.var 18)

def childKey (shift slot : Nat) : E :=
  .bin .pair (.bin .add (.var 15) (.lit shift)) (.lit slot)

theorem succRule : selected true [2,1] = .demand 0 (childKey 1 0) (.var 16) (.var 18)
    (.output (MatrixEval.succ (E.var 16)) succCode) := rfl

structure SuccFields (Γ : List (HF.Formula n)) (U H : Fin n) (η : Nat → Fin n)
    (r x z p r' w o h p' : Fin n) : Prop where
  nr : Pf Γ (number r') 0
  nw : Pf Γ (number w) 0
  no' : Pf Γ (number o) 0
  nh : Pf Γ (number h) 0
  child : Pf Γ (number (η 18)) 0
  one : Pf Γ (numeralF o 1) 0
  zero : Pf Γ (numeralF w 0) 0
  sum : Pf Γ (plus r o r') 0
  key : Pf Γ (pairF r' w h) 0
  row : Pf Γ (entryF 0 H h x (η 18)) 0
  target : Pf Γ (.eq (η 20) z) (2^229)
  out : Value Γ U η succCode p'
  eq : Pf Γ (.eq p' p) (2^228)

theorem SuccFields.map {r p : Fin n} (h : SuccFields Γ U H η r x z p r' w o' h' p')
    (e : Force.extend g Γ Δ) :
    SuccFields Δ (g U) (g H) (g ∘ η) (g r) (g x) (g z) (g p) (g r') (g w) (g o') (g h') (g p') := by
  have sum := carry e h.sum
  have row := carry e h.row
  rw [Line.rename_plus] at sum
  rw [entryMap] at row
  exact ⟨(num e (h.nr.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (h.nw.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (h.no'.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (h.nh.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (h.child.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    mapLit e h.one,mapLit e h.zero,sum,mapPair e h.key,row,carry e h.target,h.out.map e,carry e h.eq⟩

def SuccUse (Γ : List (HF.Formula n)) (U H r x z p : Fin n) (d : Nat) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
    ∀ η r' w o' h' p', SuccFields Δ (g U) (g H) η (g r) (g x) (g z) (g p) r' w o' h' p' →
    Pf Δ .bot d

theorem SuccUse.map {r p : Fin n} (t : SuccUse Γ U H r x z p d) (e : Force.extend g Γ Δ) :
    SuccUse Δ (g U) (g H) (g r) (g x) (g z) (g p) d := by
  intro m Θ f j
  have h := t (Force.comp e j)
  simp only [Function.comp_apply] at h
  exact h
end

/-! ## Reading a child request at the increased number of binders -/

section
open Row.MP.Tag (mapPair mapLit)
open Root.Proof (entrySize)
variable {h j' r' k' u v' i' t' : Fin n}

variable {p' w o' h' i₀ : Fin n}

open private DecoderArithmetic.Unpair.plusDepth from Hub.CodeAddSeedMul
private theorem shiftEntryZero (A : Base Γ) (row : Pf Γ (entryF 0 H x y z) 0)
    (ha : Pf Γ (.eq x a) (2^229+20)) (hb : Pf Γ (.eq y b) (2^229+20))
    (hc : Pf Γ (.eq z c) (2^229+20)) : Pf Γ (entryF 0 H a b c) (2^230) := by
  have u : Order.AtRank.Agree K Γ (Source.Forcing.Decoder.four H x y z)
      (Source.Forcing.Decoder.four H a b c) (2^229+25) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · have t := Order.AtRank.refl (k:=K) (by decide) A.eq H
      exact ⟨pad t (by decide),pad t (by decide)⟩
    · exact ⟨pad ha (by decide),Order.AtRank.symm (by decide) A.eq ha⟩
    · exact ⟨pad hb (by decide),Order.AtRank.symm (by decide) A.eq hb⟩
    exact ⟨pad hc (by decide),Order.AtRank.symm (by decide) A.eq hc⟩
  have s := entrySize (k:=0) (by decide) (0 : Fin 4) 1 2 3
  have t := Order.AtRank.congr A.eq (entryF 0 0 1 2 3)
    (by unfold K;omega) _ _ u (by decide)
  rw [entryMap,entryMap] at t
  exact pad (ap t row) (by omega)

structure ChildFields (Γ : List (HF.Formula n)) (H r x y r' w o h : Fin n)
    (shift slot : Nat) : Prop where
  nr : Pf Γ (number r') 0
  nw : Pf Γ (number w) 0
  no' : Pf Γ (number o) 0
  nh : Pf Γ (number h) 0
  tag : Pf Γ (numeralF o shift) 0
  slotTag : Pf Γ (numeralF w slot) 0
  sum : Pf Γ (plus r o r') 0
  key : Pf Γ (pairF r' w h) 0
  row : Pf Γ (entryF 0 H h x y) 0

variable {shift slot : Nat}
theorem ChildFields.map {r : Fin n} (s : ChildFields Γ H r x y r' w o' h' shift slot)
    (e : Force.extend g Γ Δ) :
    ChildFields Δ (g H) (g r) (g x) (g y) (g r') (g w) (g o') (g h') shift slot := by
  have sum := carry e s.sum
  have row := carry e s.row
  rw [Line.rename_plus] at sum
  rw [entryMap] at row
  exact ⟨(num e (s.nr.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (s.nw.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (s.no'.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    (num e (s.nh.arithmetic (e:=0))).enlarge (by decide) le_rfl,
    mapLit e s.tag,mapLit e s.slotTag,sum,mapPair e s.key,row⟩

def TermDemand (Γ : List (HF.Formula n)) (U H : Fin n) (η : Nat → Fin n)
    (shift slot j k : Nat) :=
  Observed Γ U η (childKey shift slot) (.var j) (.var k) (entryF 0 H)

theorem TermDemand.map (h : TermDemand Γ U H η shift slot j k) (e : Force.extend g Γ Δ) :
    TermDemand Δ (g U) (g H) (g ∘ η) shift slot j k := Observed.demand h e

theorem TermDemand.read {r : Fin n} (s : TermDemand Γ U H η shift slot j k) (A : Base Γ)
    (at15 : Pf Γ (.eq (η 15) r) (2^229)) (atj : Pf Γ (.eq (η j) x) (2^229))
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ r' w i h, ChildFields Δ (g H) (g r) (g x) (g (η k)) r' w i h shift slot → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+800) := by
  obtain ⟨h,u,v,key,left,right,row⟩ := s
  have l := argEq (a:=η j) (b:=u) A left.val atj
  have z := Order.AtRank.symm (x:=η k) (y:=v) (by decide) A.eq right.val
  have R := shiftEntryZero A row (pad (Order.AtRank.refl (by decide) A.eq h) (by decide))
    (pad l (by decide)) (pad z (by decide))
  refine Value.openBinary (op:=.pair) (α:=.bin .add (.var 15) (.lit shift)) (β:=.lit slot)
    (d:=max d (2^230)+404) key ?_
  intro o Δ f e r' w a b pair
  refine a.openBinary (d:=max d (2^230)+8) ?_
  intro m Θ g t y i p q sum
  let v := Force.comp e t
  have B := A.map v
  have ix := argEq (a:=g (f (η 15))) (b:=y) B p.val (carry v at15)
  have S := shiftSum (c:=g r') B ix (pad (Order.AtRank.refl (k:=K) (by decide) B.eq i) (by decide)) sum
  have F := carry v R
  rw [entryMap] at F
  let P := plus (g (f r)) i (g r')
  let Q := entryF 0 (g (f H)) (g (f h)) (g (f x)) (g (f (η k)))
  let u := Force.comp (Force.addContext Θ P) (Force.addContext (P::Θ) Q)
  let m := Force.comp t u
  let w' := Force.comp v u
  have pr := mapPair m (show Pf Δ (pairF r' w (f h)) 0 from pair)
  have no := go w' (g r') (g w) i (g (f h))
    ⟨(a.map m).num.enlarge (by decide) le_rfl,(b.map m).num.enlarge (by decide) le_rfl,
     (q.map u).num.enlarge (by decide) le_rfl,(key.map w').num.enlarge (by decide) le_rfl,
     (q.map u).val,(b.map m).val,get (.tail _ List.mem_cons_self),pr,get List.mem_cons_self⟩
  have small := entrySize (k:=0) (by decide) (g (f H)) (g (f h)) (g (f x)) (g (f (η k)))
  have step := (extra P F).cut no
  have cut := S.cut step
  apply cut.enlarge _ (by omega)
  simp only [Function.comp_apply,price,K,depth,DecoderArithmetic.Unpair.plusDepth]
  omega
end

end Emit
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitVariables

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitConnectives
section


/-! # Emission of binary connectives and negation -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Trail (Stage)
open Strong (Pf K pad get ap carry)
open GraphKit (depth)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open DecoderArithmetic.Values (num)
variable {B : SortContext sig} {n m o j k d : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula o)} {g : Fin n → Fin o} {t : Stage B m} {f : Fin m → Fin n}
  {η : Nat → Fin n} {x y z a b c R L M l v H : Fin n} {α β γ : E} {p q : P}
open Probe.Logic.Special
open Root.Proof (entryF)
variable {mode : Bool} {s : Fin n}
open Row.Rejection.Trail (done)
open Root.Proof (entryMap)
open Root.Proof.Scan
open Source.Forcing.Decoder (four)
namespace Emit
variable {U Y i N : Fin n} {Q : HF.Formula n} {r : Rule}

variable {F J : HF.Formula n} {P : HF.Formula (n+1)} {e : Nat}
open Row.MP.Tag (mapPair mapLit)
open Root.Proof (entrySize)
variable {h j' r' k' u v' i' t' : Fin n}

/-! ## Passing the actual emitted subformula to a child proof

The demand and the output may give different representatives of
zero or of a variable. Move the three arguments together, then add
the resulting row in the same context as the output fields. -/

section
private theorem shiftEntry (A : Base Γ) (row : Pf Γ (entryF 1 H x y z) 0)
    (ha : Pf Γ (.eq x a) (2^229+20)) (hb : Pf Γ (.eq y b) (2^229+20))
    (hc : Pf Γ (.eq z c) (2^229+20)) : Pf Γ (entryF 1 H a b c) (2^230) := by
  have u : Order.AtRank.Agree K Γ (Source.Forcing.Decoder.four H x y z)
      (Source.Forcing.Decoder.four H a b c) (2^229+25) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · have t := Order.AtRank.refl (k:=K) (by decide) A.eq H
      exact ⟨pad t (by decide),pad t (by decide)⟩
    · exact ⟨pad ha (by decide),Order.AtRank.symm (by decide) A.eq ha⟩
    · exact ⟨pad hb (by decide),Order.AtRank.symm (by decide) A.eq hb⟩
    exact ⟨pad hc (by decide),Order.AtRank.symm (by decide) A.eq hc⟩
  have s := entrySize (k:=1) (by decide) (0 : Fin 4) 1 2 3
  have t := Order.AtRank.congr A.eq (entryF 1 0 1 2 3)
    (by unfold K;omega) _ _ u (by decide)
  rw [entryMap,entryMap] at t
  exact pad (ap t row) (by omega)

def Demand (Γ : List (HF.Formula n)) (U H : Fin n) (η : Nat → Fin n) (j k : Nat) :=
  Observed Γ U η (.lit 0) (.var j) (.var k) (entryF 1 H)

theorem Demand.map (h : Demand Γ U H η j k) (e : Force.extend g Γ Δ) :
    Demand Δ (g U) (g H) (g ∘ η) j k := Observed.demand h e

theorem Demand.read (h : Demand Γ U H η j k) (A : Base Γ)
    (zero : Pf Γ (numeralF z 0) 0) (left : Pf Γ (.eq (η j) x) (2^229))
    (right : Pf Γ (.eq (η k) y) (2^229))
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (entryF 1 H z x y) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+4) := by
  obtain ⟨u,v,w,l,m,r,t⟩ := h
  have same := Row.MP.Witness.Reach.Pure.zeroUnique (x:=u) (y:=z) A
    l.val.arithmetic zero.arithmetic
  have a := Order.AtRank.trans (by decide) A.eq
    (Order.AtRank.symm (x:=η j) (y:=v) (by decide) A.eq m.val) left
  have b := Order.AtRank.trans (by decide) A.eq
    (Order.AtRank.symm (x:=η k) (y:=w) (by decide) A.eq r.val) right
  have ok := shiftEntry A t (same.enlarge (by decide) (by decide))
    (pad a (by decide)) (pad b (by decide))
  have q := go (Force.addContext Γ (entryF 1 H z x y)) (get List.mem_cons_self)
  apply (ok.cut q).enlarge _ (by omega)
  have := entrySize (k:=1) (by decide) H z x y
  simp only [price,K,depth]; omega
end

/-! ## Child requests of an emitted Boolean connective -/

section
open private MatrixEval.RejectRoot.Numeric.Emit.bi from Hub.RootLink

abbrev biCode (op : Nat) := MatrixEval.RejectRoot.Numeric.Emit.bi op (.var 18) (.var 19)

theorem binaryRule (op : Nat) (small : op ∈ [5,6,7,8]) :
    selected false [op] =
    .demand 1 (.lit 0) (.var 16) (.var 18)
      (.demand 1 (.lit 0) (.var 17) (.var 19)
        (.output (MatrixEval.op op (.var 16) (.var 17)) (biCode op))) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at small
  rcases small with rfl|rfl|rfl|rfl <;> rfl

def BinaryUse (Γ : List (HF.Formula n)) (U H z x y b : Fin n) (op d : Nat) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
    ∀ (η : Nat → Fin o) v, Pf Δ (number (η 18)) 0 → Pf Δ (number (η 19)) 0 →
    Pf Δ (entryF 1 (g H) (g z) (g x) (η 18)) 0 →
    Pf Δ (entryF 1 (g H) (g z) (g y) (η 19)) 0 →
    Value Δ (g U) η (biCode op) v → Pf Δ (.eq v (g b)) (2^228) → Pf Δ .bot d

variable {op : Nat}
theorem BinaryUse.map (t : BinaryUse Γ U H z x y b op d) (e : Force.extend g Γ Δ) :
    BinaryUse Δ (g U) (g H) (g z) (g x) (g y) (g b) op d := by
  intro m Θ f j
  have h := t (Force.comp e j)
  simp only [Function.comp_apply] at h
  exact h

theorem readBinary (A : Base Γ) (zero : Pf Γ (numeralF z 0) 0)
    (first : Demand Γ U H η 16 18) (second : Demand Γ U H η 17 19)
    (nx : AddSeed.Pf Γ (number (η 18)) 0) (ny : AddSeed.Pf Γ (number (η 19)) 0)
    (at16 : Pf Γ (.eq (η 16) x) (2^229)) (at17 : Pf Γ (.eq (η 17) y) (2^229))
    (out : Value Γ U η (biCode op) v) (eq : Pf Γ (.eq v b) (2^228))
    (go : BinaryUse Γ U H z x y b op d) : Pf Γ .bot (max d (2^230)+8) := by
  have left := Order.AtRank.refl (k:=K) (by decide) A.eq (η 18)
  have right := Order.AtRank.refl (k:=K) (by decide) A.eq (η 19)
  refine pad (first.read (d:=max d (2^230)+4) (y:=η 18) A zero at16 (pad left (by decide)) ?_) (by omega)
  intro Δ e l
  refine (second.map e).read (d:=d) (y:=η 19) (A.map e) (mapLit e zero)
    (x:=y) (carry e at17) (pad (carry e right) (by decide)) ?_
  intro Θ f r
  let h := Force.comp e f
  have ll := carry f l
  rw [entryMap] at ll
  exact go h η v ((num h nx).enlarge (by decide) le_rfl) ((num h ny).enlarge (by decide) le_rfl)
    ll r (out.map h) (carry h eq)
end

/-! ## Inversion at a binary propositional row in the least emission table -/

section
variable {op : Nat}

private theorem align (A : Base Γ) (outer : Pf Γ (pairF t' r' a) 0)
    (inner : Pf Γ (pairF x y r') 0) (zero : Pf Γ (numeralF z 0) 0)
    (first : Demand Γ U H η 16 18) (second : Demand Γ U H η 17 19)
    (nx : AddSeed.Pf Γ (number (η 18)) 0) (ny : AddSeed.Pf Γ (number (η 19)) 0)
    (code : Value Γ U η (MatrixEval.op op (.var 16) (.var 17)) c)
    (out : Value Γ U η (biCode op) v) (src : Pf Γ (.eq c a) (2^228))
    (dst : Pf Γ (.eq v b) (2^228)) (use : BinaryUse Γ U H z x y b op d) :
    Pf Γ .bot (max d (2^230)+800) := by
  refine Value.openBinary (op:=.pair) (α:=.lit op) (β:=.bin .pair (.var 16) (.var 17))
    (d:=max d (2^230)+404) code ?_
  intro m Δ f e t p _ val pr
  have r := projectPair (A.map e) (carry e src) pr (mapPair e outer)
  refine val.openBinary (d:=max d (2^230)+8) ?_
  intro o Θ g j p q l s pair
  let w := Force.comp e j
  have B := A.map w
  have ch := projectPair B (carry j r.2) pair (mapPair j (mapPair e inner))
  have a' := Order.AtRank.trans (x:=g (f (η 16))) (y:=p) (by decide) B.eq l.val ch.1
  have b' := Order.AtRank.trans (x:=g (f (η 17))) (y:=q) (by decide) B.eq s.val ch.2
  exact readBinary B (mapLit w zero) (first.map w) (second.map w) (num w nx) (num w ny)
    (pad a' (by decide)) (pad b' (by decide)) (out.map w) (carry w dst) (use.map w)

theorem binary (A : Base Γ) (fixed : Least.Fixed Γ operator N U U U H)
    (op : Nat) (small : op ∈ [5,6,7,8]) (tag : Pf Γ (numeralF t' op) 0)
    (outer : Pf Γ (pairF t' r' a) 0) (inner : Pf Γ (pairF x y r') 0)
    (zero : Pf Γ (numeralF z 0) 0) (row : Pf Γ (entryF 1 H z a b) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ (η : Nat → Fin o) v, Pf Δ (number (η 18)) 0 → Pf Δ (number (η 19)) 0 →
      Pf Δ (entryF 1 (g H) (g z) (g x) (η 18)) 0 →
      Pf Δ (entryF 1 (g H) (g z) (g y) (η 19)) 0 →
      Value Δ (g U) η (biCode op) v → Pf Δ (.eq v (g b)) (2^228) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^230)+70000) := by
  have lab : op ≤ 31 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    omega
  refine pad (inversion (d:=max d (2^230)+1000) A fixed false
    (.node lab tag outer (.done _)) (by simp) row ?_) (by omega)
  intro m Δ f e i p r v addr η names br
  rw [binaryRule op small,Branch] at br
  have first : Demand Δ (f U) (f H) η 16 18 := br.1
  have y' := br.2
  rw [Branch] at y'
  have second : Demand Δ (f U) (f H) η 17 19 := y'.1
  refine reveal (d:=max d (2^230)+800) (A.map e) addr y'.2 ?_
  intro o Θ g j _ _ _ _ code out _ eq vv
  let w := Force.comp e j
  have main : BinaryUse Γ U H z x y b op d := go
  exact align (A.map w) (mapPair w outer) (mapPair w inner) (mapLit w zero)
    (first.map j) (second.map j) (num j names.dstA) (num j names.dstB) code out eq vv (main.map w)
end

/-! ## The translated negation is an implication to falsum -/

section
def negCode := MatrixEval.op 7 (E.var 18) lowCode

theorem negRule : selected false [4] =
    .demand 1 (.lit 0) (.var 16) (.var 18) (.output (.bin .pair (.lit 4) (.var 16)) negCode) := rfl

def NegUse (Γ : List (HF.Formula n)) (H z x b : Fin n) (d : Nat) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
    ∀ i j p q t u, Pf Δ (numeralF i 7) 0 → Pf Δ (pairF i j (g b)) 0 →
    Pf Δ (pairF p q j) 0 → Pf Δ (numeralF t 0) 0 → Pf Δ (numeralF u 0) 0 →
    Pf Δ (pairF t u q) 0 → Pf Δ (number p) 0 → Pf Δ (entryF 1 (g H) (g z) (g x) p) 0 →
    Pf Δ .bot d

theorem readNeg (A : Base Γ) (zero : Pf Γ (numeralF z 0) 0)
    (child : Demand Γ U H η 16 18) (at16 : Pf Γ (.eq (η 16) x) (2^229))
    (out : Value Γ U η negCode y) (eq : Pf Γ (.eq y b) (2^228))
    (go : NegUse Γ H z x b d) : Pf Γ .bot (max d (2^230)+1200) := by
  refine pad (Value.pairAt (α:=.lit 7) (β:=.bin .pair (.var 18) lowCode)
    (d:=max d (2^230)+796) out A eq ?_) (by omega)
  intro m Δ g e i j num7 right pr
  refine right.openBinary (d:=max d (2^230)+400) ?_
  intro o Θ f h p q left low rest
  refine Value.openBinary (op:=.pair) (α:=.lit 0) (β:=.lit 0) (d:=max d (2^230)+4) low ?_
  intro o' Λ k m t u tt uu last
  let v := Force.comp h m
  let w := Force.comp e v
  refine (child.map w).read (d:=d) (A.map w) (mapLit w zero)
    (carry w at16) (y:=k p) (pad (left.map m).val (by decide)) ?_
  intro Φ s hit
  let r := Force.comp m s
  let r' := Force.comp v s
  have h₁ := mapPair r' pr
  have h₂ := mapPair r (show Pf Θ (pairF p q (f j)) 0 from rest)
  have h₃ := mapPair s (show Pf Λ (pairF t u (k q)) 0 from last)
  exact go (Force.comp w s) (k (f i)) (k (f j)) (k p) (k q) t u
    (num7.map r').val h₁ h₂ (tt.map s).val (uu.map s).val h₃
    ((left.map r).num.enlarge (by decide) le_rfl) hit

theorem NegUse.map (t : NegUse Γ H z x b d) (e : Force.extend g Γ Δ) :
    NegUse Δ (g H) (g z) (g x) (g b) d := by
  intro m Θ f j
  have h := t (Force.comp e j)
  simp only [Function.comp_apply] at h
  exact h
end

section
private theorem alignNegation (A : Base Γ) (src : Pf Γ (pairF t' x a) 0)
    (zero : Pf Γ (numeralF z 0) 0) (child : Demand Γ U H η 16 18)
    (code : Value Γ U η (.bin .pair (.lit 4) (.var 16)) c)
    (out : Value Γ U η negCode y) (eq : Pf Γ (.eq c a) (2^228))
    (vv : Pf Γ (.eq y b) (2^228)) (go : NegUse Γ H z x b d) :
    Pf Γ .bot (max d (2^230)+1596) := by
  refine code.openBinary (d:=max d (2^230)+1200) ?_
  intro o' Λ k l t x' _ atx pr
  have z' := projectPair (A.map l) (carry l eq) pr (mapPair l src)
  have a' := Order.AtRank.trans (x:=k (η 16)) (y:=x') (by decide) (A.map l).eq atx.val z'.2
  exact readNeg (A.map l) (mapLit l zero) (child.map l) (pad a' (by decide))
    (out.map l) (carry l vv) (go.map l)

theorem neg (A : Base Γ) (h : Least.Fixed Γ operator N U U U H)
    (lab : Pf Γ (numeralF t' 4) 0) (src : Pf Γ (pairF t' x a) 0)
    (zero : Pf Γ (numeralF z 0) 0) (row : Pf Γ (entryF 1 H z a b) 0)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ i j p q t u, Pf Δ (numeralF i 7) 0 → Pf Δ (pairF i j (g b)) 0 →
      Pf Δ (pairF p q j) 0 → Pf Δ (numeralF t 0) 0 → Pf Δ (numeralF u 0) 0 →
      Pf Δ (pairF t u q) 0 → Pf Δ (number p) 0 → Pf Δ (entryF 1 (g H) (g z) (g x) p) 0 →
      Pf Δ .bot d) : Pf Γ .bot (max d (2^230)+70000) := by
  refine pad (inversion (d:=max d (2^230)+1796) A h false
    (.node (by decide) lab src (.done _)) (by decide) row ?_) (by omega)
  intro m Δ f e i p r v addr η _ br
  rw [negRule,Branch] at br
  have child : Demand Δ (f U) (f H) η 16 18 := br.1
  refine reveal (d:=max d (2^230)+1596) (A.map e) addr br.2 ?_
  intro o Θ g j _ _ _ _ code out _ eq vv
  let w := Force.comp e j
  have Q : NegUse Γ H z x b d := go
  exact alignNegation (A.map w) (mapPair w src) (mapLit w zero) (child.map j) code out eq vv (Q.map w)
end

end Emit
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitConnectives
