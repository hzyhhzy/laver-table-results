import Hub.CodeJointProjectedRank
import Hub.CodeRowMPReachSyntax
import Hub.CodeRowMPContext
import Hub.CodeRecognizePacket

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderMonotoneRows
section


/-! # Using and abstracting a simultaneous comparison of two outputs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Monotone
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap rel relMap renRel)
open Unpair (before plusMap prodMap splitAt left right)
open Commutative (Facts)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v k : Fin n} {R : HF.Formula 3}

open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul

theorem pointCarry (h : Force.extend f Γ Δ) (p : Pf Γ (point x i) d) :
    Pf Δ (point (f x) (f i)) d := by
  have t := carry h p
  rw [pointMap] at t
  exact t

theorem index (h : Pf Γ (point x i) 51) : Pf Γ (number i) 512 :=
  pad (h.left (show price (point x i) ≤ K by rw [price,pointDepth]; decide)) (by decide)

theorem applyAt (h : Pf Γ (point x i) d) (le : Pf Γ (before j i) e) (u v : Fin n) :
    Pf Γ (both x i j u v) (max (d+30) e + 1) := by
  have a := h.right (show price (point x i) ≤ K by rw [price,pointDepth]; decide)
  have b := (a.allE j).enlarge (max_le le_rfl (show price (rows x i) ≤ K by rw [price,rowsDepth]; decide)) le_rfl
  rw [outputsMap] at b
  have c : Pf Γ (outputs x i j) (d+26) := b
  have g := (c.allE u).enlarge (max_le le_rfl (show price (outputs x i j) ≤ K by rw [price,outputsDepth]; decide)) le_rfl
  rw [lastMap] at g
  have k : Pf Γ (last x i j u) (d+28) := g
  have l := (k.allE v).enlarge (max_le le_rfl (show price (last x i j u) ≤ K by rw [price,lastDepth]; decide)) le_rfl
  rw [checkMap] at l
  have q : Pf Γ (check x i j u v) (d+30) := l
  exact ap q le

theorem sumAt (t : Pf Γ (both x i j u v) d) (a : Pf Γ (plus x j u) 48)
    (b : Pf Γ (plus x i v) 48) : Pf Γ (before u v) (max (d+24) 48 + 2) := by
  have g := t.left (show price (both x i j u v) ≤ K by rw [price,bothDepth]; decide)
  exact pad (ap (ap g a) b) (by omega)

theorem productAt (t : Pf Γ (both x i j u v) d) (a : Pf Γ (prodF x j u) 48)
    (b : Pf Γ (prodF x i v) 48) : Pf Γ (before u v) (max (d+24) 48 + 2) := by
  have g := t.right (show price (both x i j u v) ≤ K by rw [price,bothDepth]; decide)
  exact pad (ap (ap g a) b) (by omega)

theorem pairRules (a : Pf (plus x i v :: plus x j u :: Γ) (before u v) d)
    (b : Pf (prodF x i v :: prodF x j u :: Γ) (before u v) d) :
    Pf Γ (both x i j u v) (d+28) := by
  have p : Pf Γ (rule symbols.add x i j u v) (d+4) :=
    a.impI.impI.enlarge (by simp only [price,depth,Unpair.plusDepth,show depth (before u v) = 2 from rfl]; decide) le_rfl
  have q : Pf Γ (rule symbols.mul x i j u v) (d+4) :=
    b.impI.impI.enlarge (by simp only [price,depth,Unpair.prodDepth,show depth (before u v) = 2 from rfl]; decide) le_rfl
  exact pad (p.andI q (show price (both x i j u v) ≤ K by rw [price,bothDepth]; decide)) (by omega)

theorem underTwo (Γ : List (HF.Formula n)) (p q : HF.Formula n) :
    Force.extend id Γ (q :: p :: Γ) :=
  Force.comp (Force.addContext Γ p) (Force.addContext _ q)

private theorem diagonal (F : Facts Γ) (x i u v : Fin n) :
    Pf Γ (both x i i u v) 23028 := by
  apply pairRules (d:=23000)
  · have h := F.map (underTwo Γ (plus x i u) (plus x i v))
    have e := Unpair.LeftProof.sameAdd (x:=x) (y:=i) (u:=u) (v:=v)
      h.data h.compare (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    exact pad (right (p:=.mem u v) e (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)
  · have h := F.map (underTwo Γ (prodF x i u) (prodF x i v))
    have e := Unpair.LeftProof.sameMul (x:=x) (y:=i) (u:=u) (v:=v)
      h.data h.compare (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    exact pad (right (p:=.mem u v) e (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem equal (F : Facts Γ) (x u v : Fin n) (h : Pf Γ (.eq j i) 48) :
    Pf Γ (both x i j u v) 24000 := by
  have E := F.data.basis.env
  have a : AddAdvance.Agree Γ (atSlot i) (atSlot j) 512 := by
    refine Fin.cases ?_ ?_
    · exact ⟨pad (E.symm h) (by decide),pad h (by decide)⟩
    intro z
    exact ⟨pad (E.refl z) (by decide),pad (E.refl z) (by decide)⟩
  have k := AddAdvance.congrFull E (both x.succ i.succ 0 u.succ v.succ)
    (by rw [bothDepth]; decide) _ _ a (by decide)
  rw [bothMap,bothMap,bothDepth] at k
  exact pad (ap k (diagonal F x i u v)) (by decide)

def branch (Γ : List (HF.Formula n)) (i : Fin n) :=
  before 2 i.succ.succ.succ ::
    ((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)

theorem into (Γ : List (HF.Formula n)) (i : Fin n) :
    Force.extend (Fin.succ ∘ Fin.succ ∘ Fin.succ) Γ (branch Γ i) := by
  intro p h
  rw [← Line.rename_comp,← Line.rename_comp]
  exact .tail _ (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem h)))

theorem allRows (a : Pf (branch Γ i) (both x.succ.succ.succ i.succ.succ.succ 2 1 0) d) :
    Pf Γ (rows x i) (d+14) := by
  unfold branch at a
  apply a.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,bothDepth,show depth (before (2 : Fin (n+3)) i.succ.succ.succ) = 2 from rfl]
  decide

theorem start (F : Facts Γ) (x : Fin n) (a : Pf Γ (empty i) 24) :
    Pf Γ (point x i) 24038 := by
  have t := into Γ i
  have b : Pf (branch Γ i) (before 2 i.succ.succ.succ) 0 := get List.mem_cons_self
  have h : Pf (branch Γ i) (empty i.succ.succ.succ) 24 := carry t a
  have c := (h.allE 2).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  have eq := pad (ap b c) (by decide : max 0 (24+2) + 1 ≤ 48)
  have o : Pf Γ (rows x i) (24000+14) :=
    allRows (equal (F.map t) x.succ.succ.succ 1 0 eq)
  have ni := Commutative.emptyNumber F.data.basis.env a
  exact ni.andI o (show price (point x i) ≤ K by rw [price,pointDepth]; decide)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Monotone
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderMonotoneRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderMonotone
section


/-! # Simultaneous monotonicity of addition and multiplication

The sum output advances by a successor. For a product the update
adds the first factor. This proof keeps a small height by using the
strict transitivity rule in one branch of the weak-order split.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Monotone
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap rel relMap renRel)
open Unpair (before plusMap prodMap splitAt left right)
open Commutative (Facts)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v k : Fin n} {R : HF.Formula 3}

open AddAdvance (successorTest)
open Commutative (transfer firstSum)
open Unpair.LeftProof (sameAdd sameMul)

private theorem strictStep (F : Facts Γ) (nw : Pf Γ (number w) 512)
    (nz : Pf Γ (number z) 512) (a : Pf Γ (before u w) 1024) (b : Pf Γ (.mem w z) 0) :
    Pf Γ (before u z) 65600 := by
  let p := HF.Formula.mem u w
  let q := HF.Formula.eq u w
  have h := F.map (Force.addContext Γ p)
  have c := Difference.trans (x:=u) h.data h.difference (extra p nw) (extra p nz)
    (get List.mem_cons_self) (extra p (pad b (by decide)))
  have E := F.data.basis.env.push q
  have t : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have l := ap (E.mem (E.symm t) (E.refl z)) (extra q b)
  exact pad (splitAt a (left (q:=.eq u z) c (of_decide_eq_true rfl) (of_decide_eq_true rfl))
    (left (q:=.eq u z) l (of_decide_eq_true rfl) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem chain (F : Facts Γ) (nw : Pf Γ (number w) 512)
    (nz : Pf Γ (number z) 512) (a : Pf Γ (before u w) 1024) (b : Pf Γ (before w z) 22150) :
    Pf Γ (before u z) 66000 := by
  let p := HF.Formula.mem w z
  let q := HF.Formula.eq w z
  have l := strictStep (F.map (Force.addContext Γ p)) (extra p nw) (extra p nz)
    (extra p a) (get List.mem_cons_self)
  have r := transfer (F.data.basis.env.push q) (extra q a)
    (show Pf (q :: Γ) q 0 from get List.mem_cons_self)
  exact pad (splitAt b l r (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

private theorem sumFinish (F : Facts Γ) (s : Pf Γ (successor i k) 24)
    (r : Pf Γ (plus x k v) 48) (g : Pf Γ (plus x i w) 24)
    (p : Pf Γ (before u w) 1024) (t : Pf Γ (successor w z) 24) :
    Pf Γ (before u v) 23000 := by
  have a := ap (successorTest (pad t (by decide)) u).2 p
  have b := Unpair.advanceSum F.data (pad g (by decide)) s t
  have e := sameAdd F.data F.compare (pad b (by decide)) r
  have l := left (q:=.eq u z) a (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (transfer F.data.basis.env l e) (by decide)

theorem sumStep (F : Facts Γ) (nx : Pf Γ (number x) 512) (s : Pf Γ (successor i k) 24)
    (h : Pf Γ (point x i) 51) (le : Pf Γ (before j i) 512)
    (l : Pf Γ (plus x j u) 48) (r : Pf Γ (plus x k v) 48) :
    Pf Γ (before u v) 23096 := by
  have g := F.data.sum nx (index h)
  refine Values.pick (p:=before u v) (e:=23048) Values.addSize g (of_decide_eq_true rfl) ?_
  intro m Δ f e w nw old
  have p := applyAt (pointCarry e h) (j:=f j) (carry e le) (f u) w
  have old' : Pf Δ (plus (f x) (f i) w) 24 := old
  have a := sumAt p (plusMap e l) (pad old' (by decide))
  refine Values.pickSucc (p:=before (f u) (f v)) (e:=23000) (F.map e).data
    (pad nw (by decide)) (of_decide_eq_true rfl) ?_
  intro n Θ g b z _ t
  exact sumFinish (u:=g (f u)) ((F.map e).map b) (succMap b (succMap e s))
    (plusMap b (plusMap e r)) (plusMap b (x:=f x) (y:=f i) (z:=w) old')
    (pad (carry b a) (by decide)) t

private theorem productNext (A : Data Γ) (g : Pf Γ (prodF x i w) 24)
    (s : Pf Γ (successor i k) 24) (p : Pf Γ (plus w x z) 24) :
    Pf Γ (prodF x k z) 1696 := by
  let a := MulAdvance.product x i w
  let b := AddAdvance.graph w x z
  have h := MulAdvance.nextProduct (x:=x) (y:=i) (c:=w) (v:=k) (w:=z)
    ((A.basis.push a).push b) (get (.tail _ List.mem_cons_self))
    (extra _ (extra _ s)) (get List.mem_cons_self)
  exact (h.inlineProof (extra _ p)).inlineProof g

private theorem productFinish (F : Facts Γ) (s : Pf Γ (successor i k) 24)
    (r : Pf Γ (prodF x k v) 48) (g : Pf Γ (prodF x i w) 24)
    (p : Pf Γ (before u w) 1024) (t : Pf Γ (plus w x z) 24) :
    Pf Γ (before u v) 67000 := by
  have a := firstSum F.data F.compare F.difference (pad t (by decide))
  have b := chain F (Commutative.mulNumber g) (pad (Unpair.plusNumber t) (by decide)) p a
  let q := prodF x k z
  have H := F.map (Force.addContext Γ q)
  have e := sameMul (u:=z) H.data H.compare (get List.mem_cons_self) (extra q r)
  have h := e.inlineProof (productNext F.data g s t)
  exact pad (transfer F.data.basis.env b h) (by decide)

theorem productStep (F : Facts Γ) (nx : Pf Γ (number x) 512) (s : Pf Γ (successor i k) 24)
    (h : Pf Γ (point x i) 51) (le : Pf Γ (before j i) 512)
    (l : Pf Γ (prodF x j u) 48) (r : Pf Γ (prodF x k v) 48) :
    Pf Γ (before u v) 67096 := by
  have g := F.data.mulAt nx (index h)
  refine Values.pick (p:=before u v) (e:=67048) Values.mulSize g (of_decide_eq_true rfl) ?_
  intro m Δ f e w nw old
  have p := applyAt (pointCarry e h) (j:=f j) (carry e le) (f u) w
  have old' : Pf Δ (prodF (f x) (f i) w) 24 := old
  have a := productAt p (prodMap e l) (pad old' (by decide))
  have b := (F.map e).data.sum (pad nw (by decide)) (num e nx)
  refine Values.pick (p:=before (f u) (f v)) (e:=67000) Values.addSize b
    (of_decide_eq_true rfl) ?_
  intro n Θ g c z _ t
  have t' : Pf Θ (plus (g w) (g (f x)) z) 24 := t
  exact productFinish (u:=g (f u)) ((F.map e).map c) (succMap c (succMap e s))
    (prodMap c (prodMap e r)) (prodMap c (x:=f x) (y:=f i) (z:=w) old')
    (pad (carry c a) (by decide)) t'

/-! ## Simultaneous induction and guarded universal closure -/

private theorem below (F : Facts Γ) (nx : Pf Γ (number x) 512) (s : Pf Γ (successor i k) 24)
    (h : Pf Γ (point x i) 51) (m : Pf Γ (.mem j k) 0) (u v : Fin n) :
    Pf Γ (both x k j u v) 68028 := by
  have le : Pf Γ (before j i) 512 :=
    pad (ap (AddAdvance.successorTest (pad s (by decide)) j).1 m) (by decide)
  refine pairRules (d:=68000) ?_ ?_
  · have b := underTwo Γ (plus x j u) (plus x k v)
    exact pad (sumStep (x:=x) (i:=i) (k:=k) (u:=u) (v:=v) (j:=j)
      (F.map b) (num b nx) (succMap b s) (pointCarry b h) (carry b le)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)) (by decide)
  · have b := underTwo Γ (prodF x j u) (prodF x k v)
    exact pad (productStep (x:=x) (i:=i) (k:=k) (u:=u) (v:=v) (j:=j)
      (F.map b) (num b nx) (succMap b s) (pointCarry b h) (carry b le)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)) (by decide)

theorem stepAt (F : Facts Γ) (nx : Pf Γ (number x) 512) (s : Pf Γ (successor i k) 24)
    (h : Pf Γ (point x i) 51) (b : Pf Γ (before j k) 0) (u v : Fin n) :
    Pf Γ (both x k j u v) 68052 := by
  let p := HF.Formula.mem j k
  let q := HF.Formula.eq j k
  have a := below (j:=j) (F.map (Force.addContext Γ p)) (extra p nx) (extra p s)
    (extra p h) (get List.mem_cons_self) u v
  have r := equal (j:=j) (i:=k) (F.map (Force.addContext Γ q)) x u v (get List.mem_cons_self)
  exact splitAt b a r (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by rw [bothDepth]; decide)

theorem step (F : Facts Γ) (nx : Pf Γ (number x) 512) (s : Pf Γ (successor i k) 24)
    (h : Pf Γ (point x i) 51) : Pf Γ (point x k) 68090 := by
  have e := into Γ k
  have a : Pf Γ (rows x k) (68052+14) :=
    allRows (stepAt (F.map e) (num e nx) (succMap e s) (pointCarry e h) (j:=2)
      (get List.mem_cons_self) 1 0)
  have n := AddAdvance.isSuccNumber F.data.basis.env (index h) s
  exact n.andI a (show price (point x k) ≤ K by rw [price,pointDepth]; decide)

theorem induct (F : Facts Γ) (I : Ind Γ) (nx : Pf Γ (number x) 512) (ni : Pf Γ (number i) 512) :
    Pf Γ (point x i) (2^18+696) := by
  have c : Values.Cases Γ (point 1 0) x (2^18) := by
    refine ⟨by rw [pointDepth]; decide,?_,?_⟩
    · intro m Δ f t j h
      rw [testAt]
      exact pad (start (F.map t) (f x) h) (by decide)
    intro m Δ f t i j s h
    rw [testAt] at h ⊢
    exact pad (step (F.map t) (num t nx) s h) (by decide)
  rw [← testAt]
  exact c.induct F.data.seed I ni

theorem sum (F : Facts Γ) (I : Ind Γ) (nx : Pf Γ (number x) 512) (ni : Pf Γ (number i) 512)
    (le : Pf Γ (before j i) 48) (a : Pf Γ (plus x j u) 48) (b : Pf Γ (plus x i v) 48) :
    Pf Γ (before u v) (2^19) :=
  pad (sumAt (applyAt (induct F I nx ni) le u v) a b) (by decide)

theorem product (F : Facts Γ) (I : Ind Γ) (nx : Pf Γ (number x) 512) (ni : Pf Γ (number i) 512)
    (le : Pf Γ (before j i) 48) (a : Pf Γ (prodF x j u) 48) (b : Pf Γ (prodF x i v) 48) :
    Pf Γ (before u v) (2^19) :=
  pad (productAt (applyAt (induct F I nx ni) le u v) a b) (by decide)

theorem add (F : Facts Γ) (I : Ind Γ) (le : Pf Γ (before j i) 48)
    (a : Pf Γ (plus x j u) 48) (b : Pf Γ (plus x i v) 48) :
    Pf Γ (before u v) (2^19) :=
  sum F I (Difference.guards b).1 (Difference.guards b).2 le a b

theorem mul (F : Facts Γ) (I : Ind Γ) (le : Pf Γ (before j i) 48)
    (a : Pf Γ (prodF x j u) 48) (b : Pf Γ (prodF x i v) 48) :
    Pf Γ (before u v) (2^19) := by
  have m : Pf Γ (MulAdvance.product x i v) 48 := b
  have r : price (MulAdvance.product x i v) ≤ K := by rw [price,MulAdvance.productDepth]; decide
  have t := (m.right r).left
    (by simp only [price,depth_and,AddAdvance.numDepth,MulAdvance.runDepth]; decide)
  exact product F I (pad (m.left r) (by decide)) (pad t (by decide)) le a b

/-- Both arithmetic comparisons under two numerical guards. -/
def statement : HF.Formula 0 :=
  .all (.imp (number 0) (.all (.imp (number 0) (point 1 0))))

theorem statementDepth : depth statement = 145 := by
  simp only [statement,depth,AddAdvance.numDepth,pointDepth]
  rfl

theorem closed (F : Facts Γ) (I : Ind Γ) :
    Pf Γ (Order.closed n statement) (2^18+708) := by
  let p := number (0 : Fin (n+1))
  let q := number (0 : Fin (n+2))
  let Δ := p :: Γ.map (rename Fin.succ)
  let Θ := q :: Δ.map (rename Fin.succ)
  have a := bind Γ p
  have b := bind Δ q
  have nx : Pf Δ (number 0) 512 := get List.mem_cons_self
  have ni : Pf Θ (number 0) 512 := get List.mem_cons_self
  have h := induct ((F.map a).map b) (closedMap b (closedMap a I)) (num b nx) ni
  rw [Order.closed,statement,rename,rename,Line.rename_number,rename,rename,
    Line.rename_number,pointMap]
  apply h.impI.allI.impI.allI.enlarge _ le_rfl
  simp only [p,q,price,depth,pointDepth,AddAdvance.numDepth]
  decide

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Monotone
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderMonotone

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagSum
section




/-! # Cancelling the final common summand in a pair shell

For i < j choose successor slots a for i and b for x+i. The successor
equation gives x+a=b. Since a ≤ j, monotonicity yields b ≤ x+j, hence
x+i < x+j. Trichotomy then rules out distinct right summands at the
same output.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed
open SetArithmetic (rename)
open Unpair (plusMap before plusNumber splitAt)
open private Input.compare from Hub.CodeRowInputBook
variable {n d : Nat} {Γ : List (HF.Formula n)} {x i j u v : Fin n}

/-- The arithmetic of the pair code is shared by row parsing and
address cancellation. Both use only the numerical facts and laws. -/
structure Numeric (Γ : List (HF.Formula n)) : Prop where
  facts : Commutative.Facts Γ
  laws : ∀ p ∈ MP.laws, Order.closed n p ∈ Γ

theorem Numeric.map {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (A : Numeric Γ) (i : Force.extend f Γ Δ) : Numeric Δ :=
  ⟨A.facts.map i, fun p h => Values.closedMap i (A.laws p h)⟩

namespace Sum

theorem comparisons (A : Numeric Γ) : Unpair.Comparisons Γ :=
  ⟨A.laws _ (.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ List.mem_cons_self))))))))))))))))))))))))))))))))))))), A.laws _ (.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))))))))))⟩

theorem trichotomy (A : Numeric Γ) (ni : Pf Γ (number i) 512)
    (nj : Pf Γ (number j) 512) : Pf Γ (Recognize.compareAt i j) 3768 :=
  Input.compare A.facts.data (comparisons A) (A.laws _ (.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ (List.mem_cons_self))))))))))))))))) ni nj

theorem strict (A : Numeric Γ) (lt : Pf Γ (.mem i j) 24)
    (l : Pf Γ (plus x i u) 48) (r : Pf Γ (plus x j v) 48) :
    Pf Γ (.mem u v) 600000 := by
  have F := A.facts
  refine pad (Values.pickSucc (p:=.mem u v) (e:=590000) F.data
    (Difference.guards l).2 (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f t a _ si
  refine pad (Values.pickSucc (p:=.mem (f u) (f v)) (e:=580000) (F.data.map t)
    (pad (plusNumber (plusMap t l)) (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Δ' g h b nb su
  let k := Force.comp t h
  have B := A.map k
  have L := plusMap k l
  have R := plusMap k r
  have s := Values.succMap h si
  have q := Unpair.successorBelow B.facts.data (comparisons B) s
    (Difference.guards R).2 (Values.carry k lt)
  have a₀ := Unpair.advanceSum B.facts.data (pad L (by decide)) s su
  let p := plus (g (f x)) (g a) b
  let w := before (g a) (g (f j))
  have T := B.map (Force.comp (Force.addContext Δ' p) (Force.addContext (p :: Δ') w))
  have bound : Pf (w :: p :: Δ') (before b (g (f v))) (2^19) :=
    DecoderArithmetic.Monotone.add (x:=g (f x)) (j:=g a) T.facts (T.laws _ (.tail _ List.mem_cons_self))
      (get List.mem_cons_self) (get (.tail _ List.mem_cons_self)) (extra _ (extra _ R))
  have limit := (bound.inlineProof (extra p q)).inlineProof a₀
  have e := AddAdvance.selfMember B.facts.data.basis.env (pad su (by decide))
  exact pad (Strict.strictWeak B.facts (pad nb (by decide)) (pad (plusNumber R) (by decide))
    e limit) (by decide)

private theorem blocked (A : Numeric Γ) (lt : Pf Γ (.mem i j) 24)
    (l : Pf Γ (plus x i u) 48) (r : Pf Γ (plus x j u) 48) :
    Pf Γ .bot 600002 := by
  have a : Deriv Γ (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp A.facts.data.basis.reg
  have q := strict A lt l r
  exact ((((a.allE u).allE u).mp q).mp q).enlarge (of_decide_eq_true rfl) (by decide)

theorem cancel (A : Numeric Γ) (l : Pf Γ (plus x i u) 48) (r : Pf Γ (plus x j u) 48) :
    Pf Γ (.eq i j) 601000 := by
  have t := trichotomy A (Difference.guards l).2 (Difference.guards r).2
  let p := HF.Formula.mem i j
  let q := HF.Formula.mem j i
  let e := HF.Formula.eq i j
  have a : Pf (p :: Γ) e 600012 := by
    have z := blocked (i:=i) (j:=j) (A.map (Force.addContext Γ p))
      (get List.mem_cons_self) (extra p l) (extra p r)
    exact (extra (e.imp .bot) z).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)
  have w : Pf (q :: Γ) e 600012 := by
    have z := blocked (i:=j) (j:=i) (A.map (Force.addContext Γ q))
      (get List.mem_cons_self) (extra q r) (extra q l)
    exact (extra (e.imp .bot) z).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)
  let H := orF e q
  have step : Pf (H :: Γ) e 600100 := by
    have he : Pf (e :: H :: Γ) e 0 := get List.mem_cons_self
    have hq : Pf (q :: H :: Γ) e 600012 :=
      w.weaken (fun _ h => (List.mem_cons.mp h).elim (fun t => List.mem_cons.mpr (Or.inl t))
        (fun t => .tail _ (.tail _ t)))
    exact pad (splitAt (get (p:=H) (d:=0) List.mem_cons_self) he hq (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)
  exact pad (splitAt t a step (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

end Sum
end Q5Bounds.Frontend.SetProof.Row.MP.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagSum

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagSquare
section


/-! # Intervals of the numerical pairing function

A shell with index k stores the two graph rows p=k² and q=p+k.
Below its midpoint, the code is p+x with x<k. From its midpoint
onwards, it is q+y with y≤k. The right boundary is q+(k+1).
The product successor equations identify that boundary with (k+1)².
For k<l the boundary is at most l², by monotonicity in both factors.
-/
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
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s : Fin n}

inductive Part (Γ : List (HF.Formula n)) (k p q z : Fin n) : Fin n → Fin n → Prop where
  | low (x : Fin n) (lt : Pf Γ (.mem x k) 24) (last : Pf Γ (plus p x z) 48) :
      Part Γ k p q z x k
  | high (y : Fin n) (le : Pf Γ (before y k) 48) (last : Pf Γ (plus q y z) 48) :
      Part Γ k p q z k y

structure RowAt (Γ : List (HF.Formula n)) (k p q z x y : Fin n) : Prop where
  square : Pf Γ (prodF k k p) 24
  middle : Pf Γ (plus p k q) 48
  part : Part Γ k p q z x y

theorem RowAt.map (R : RowAt Γ k p q z x y) (h : Force.extend f Γ Δ) :
    RowAt Δ (f k) (f p) (f q) (f z) (f x) (f y) := by
  refine ⟨prodMap h R.square,plusMap h R.middle,?_⟩
  cases R.part with
  | low a l t => exact .low _ (carry h l) (plusMap h t)
  | high b l t => exact .high _ (carry h l) (plusMap h t)

theorem RowAt.index (R : RowAt Γ k p q z x y) : Pf Γ (number k) 512 :=
  (Difference.guards R.middle).2

theorem RowAt.value (R : RowAt Γ k p q z x y) : Pf Γ (number z) 512 := by
  cases R.part with
  | low a l t => exact pad (plusNumber t) (by decide)
  | high b l t => exact pad (plusNumber t) (by decide)

theorem first (A : Numeric Γ) (t : Pf Γ (plus x y z) 48) : Pf Γ (before x z) 22150 :=
  Commutative.firstSum A.facts.data A.facts.compare A.facts.difference t

theorem RowAt.lower (R : RowAt Γ k p q z x y) (A : Numeric Γ) :
    Pf Γ (before p z) (2^222) := by
  have nz := R.value
  have m := R.middle
  cases R.part with
  | low a l t => exact pad (first A t) (by decide)
  | high b l t =>
    exact Commutative.chain A.facts.data A.facts.difference (pad (plusNumber m) (by decide))
      nz (pad (first A m) (by decide)) (pad (first A t) (by decide))

theorem RowAt.upper (R : RowAt Γ k p q z x y) (A : Numeric Γ)
    (h : Pf Γ (successor k a) 24) (t : Pf Γ (plus q a b) 48) :
    Pf Γ (.mem z b) 720000 := by
  have m := R.middle
  cases R.part with
  | low x l w =>
    have g := Sum.strict A l w m
    exact pad (Strict.strictWeak A.facts (pad (plusNumber m) (by decide))
      (pad (plusNumber t) (by decide)) g (first A t)) (by decide)
  | high y l w =>
    let P := HF.Formula.mem y a
    have v := ap (AddAdvance.successorTest (pad h (by decide)) y).2 l
    have g := Sum.strict (i:=y) (j:=a) (A.map (Force.addContext Γ P))
      (get List.mem_cons_self) (extra P w) (extra P t)
    exact pad (g.inlineProof v) (by decide)

theorem RowAt.next (R : RowAt Γ k p q z x y) (A : Numeric Γ)
    (h : Pf Γ (successor k a) 24) (t : Pf Γ (plus q a b) 48) :
    Pf Γ (prodF a a b) (2^218+4081) :=
  Unpair.advanceProduct A.facts.data (A.facts.left.atRow (pad h (by decide))
    (pad R.square (by decide)) (pad R.middle (by decide))) (pad h (by decide))
    (pad t (by decide))

theorem squares (A : Numeric Γ) (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (l : Pf Γ (before a b) 48) (x : Pf Γ (prodF a a p) 48)
    (y : Pf Γ (prodF b b q) 24) : Pf Γ (before p q) (2^222+128) := by
  have D := A.facts.data
  refine pad (Values.pick (p:=before p q) (e:=2^222) Values.mulSize (D.mulAt na nb)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f g t nt h
  have B := A.map g
  have F := B.facts
  have lt : Pf Δ (before (f a) (f b)) 48 := carry g l
  have u : Pf Δ (prodF (f a) (f b) t) 48 := pad h (by decide)
  have v := Commutative.mul F.data F.compare F.left F.addInd F.ind (num g na) (num g nb) u
  have J : DecoderArithmetic.Monotone.Ind Δ := B.laws _ (.tail _ List.mem_cons_self)
  have left := DecoderArithmetic.Monotone.mul F J lt (prodMap g x) u
  let P := prodF (f b) (f a) t
  have c := Force.addContext Δ P
  have r := DecoderArithmetic.Monotone.mul (x:=f b) (u:=t) (F.map c)
    (Values.closedMap c J) (extra P lt) (get List.mem_cons_self) (extra P (pad (prodMap g y) (by decide)))
  exact Commutative.chain (x:=f p) (t:=t) (z:=f q) F.data F.difference
    (pad nt (by decide)) (num g (Commutative.mulNumber y))
    (pad left (by decide)) (pad (r.inlineProof v) (by decide))

end Q5Bounds.Frontend.SetProof.Row.MP.Tag.Shell
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagSquare

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachGrowth
section



/-! The address of a child stays within the old limit. Use the two
pair intervals in the pure arithmetic context of the path, keeping
the two old zero arguments opaque. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Grow
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf ap get extra pad)
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open Unpair (plusMap before plusNumber splitAt)
open Values (carry bind room fit)
open GraphKit (depth depth_and depth_ex)
open Tag.Shell (RowAt)
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open private Unpair.twoOpen Unpair.underTwo from Hub.CodeDecoderReachOpen
open private Input.compare from Hub.CodeRowInputBook
open private Values.lower Values.upper from Hub.CodePathSeparate
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_pair Line.rename_plus Line.rename_prod
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o : Fin n}

theorem laws (A : Base Γ) : ∀ u ∈ MP.laws, Order.closed n u ∈ Γ :=
  fun _ h => A.closed _ (.tail _ h)

theorem comparisons (A : Base Γ) : Unpair.Comparisons Γ :=
  ⟨laws A _ (.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ List.mem_cons_self))))))))))))))))))))))))))))))))))))), laws A _ (.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))))))))))⟩

theorem trichotomy (A : Base Γ) (ni : Pf Γ (number i) 512)
    (nj : Pf Γ (number j) 512) : Pf Γ (Recognize.compareAt i j) 3768 :=
  Input.compare A.facts.data (comparisons A) (laws A _ (.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ (List.mem_cons_self))))))))))))))))) ni nj

theorem squares (A : Base Γ) (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (l : Pf Γ (before a b) 48) (x : Pf Γ (prodF a a p) 48)
    (y : Pf Γ (prodF b b q) 24) : Pf Γ (before p q) (2^222+128) := by
  have D := A.facts.data
  refine pad (Values.pick (p:=before p q) (e:=2^222) Values.mulSize (D.mulAt na nb)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f g t nt h
  have B := A.map g
  have F := B.facts
  have lt : Pf Δ (before (f a) (f b)) 48 := carry g l
  have u : Pf Δ (prodF (f a) (f b) t) 48 := pad h (by decide)
  have v := Commutative.mul F.data F.compare F.left F.addInd F.ind (Values.num g na) (Values.num g nb) u
  have J : DecoderArithmetic.Monotone.Ind Δ := laws B _ (.tail _ List.mem_cons_self)
  have left := DecoderArithmetic.Monotone.mul F J lt (Unpair.prodMap g x) u
  let P := prodF (f b) (f a) t
  have c := Force.addContext Δ P
  have r := DecoderArithmetic.Monotone.mul (x:=f b) (u:=t) (F.map c)
    (Values.closedMap c J) (extra P lt) (get List.mem_cons_self) (extra P (pad (Unpair.prodMap g y) (by decide)))
  exact Commutative.chain (x:=f p) (t:=t) (z:=f q) F.data F.difference
    (pad nt (by decide)) (Values.num g (Commutative.mulNumber y))
    (pad left (by decide)) (pad (r.inlineProof v) (by decide))

def CaseAt (Γ : List (HF.Formula n)) (x y z u v : Fin n) (d : Nat) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ k p q, RowAt Δ k p q (f z) (f x) (f y) →
    Pf Δ (before (f u) (f v)) d

theorem lowCase (A : Base Γ) (h : Pf Γ (Unpair.lower x y z) 0)
    (use : CaseAt Γ x y z u v d) :
    Pf Γ (before u v) (d+3000) := by
  let p := andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ)
  have r : price (Unpair.lower x y z) ≤ AddSeed.K := by rw [price,Unpair.lowerDepth]; decide
  have l : Pf Γ (.mem x y) 24 := h.left r
  have sz : depth p ≤ 200 := by simp only [p,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
  let Δ := p :: Γ.map (rename Fin.succ)
  have a : Pf Δ p 0 := get List.mem_cons_self
  have k := bind Γ p
  have B := A.map k
  have w := fit (sz.trans (by decide))
  have m : Pf Δ (prodF y.succ y.succ 0) 24 := a.left w
  have s : Pf Δ (plus 0 x.succ z.succ) 48 := pad (a.right w) (by decide)
  have t : Pf Δ (MulAdvance.product y.succ y.succ 0) 24 := m
  have ny : Pf Δ (number y.succ) 512 := pad (t.left
    (show price (MulAdvance.product y.succ y.succ 0) ≤ AddSeed.K by
      rw [price,MulAdvance.productDepth]; decide)) (by decide)
  have g := B.facts.data.sum (Commutative.mulNumber m) ny
  have b : Pf Δ (before u.succ v.succ) (max 2076 d+48) := by
    refine Values.pick (p:=before u.succ v.succ) Values.addSize g (of_decide_eq_true rfl) ?_
    intro a Ω f j q _ e
    have e' : Pf Ω (plus (f 0) (f y.succ) q) 48 := pad e (by decide)
    have lt := carry (Force.comp k j) l
    exact use (Force.comp k j) (f y.succ) (f 0) q
      ⟨Unpair.prodMap j m,e',.low _ lt (plusMap j s)⟩
  exact pad ((h.right r).exE (p:=p) (q:=before u v) b
    (room (by rw [depth_ex]; omega)) (of_decide_eq_true rfl)) (by omega)

private theorem reverseOrder (A : Base Γ) (nx : Pf Γ (number x) 512)
    (ny : Pf Γ (number y) 512) (h : Pf Γ (.imp (.mem x y) .bot) 24) :
    Pf Γ (before y x) 4000 := by
  let t := HF.Formula.eq x y
  let q := HF.Formula.mem y x
  have s : Pf Γ (orF t q) 3769 := ap (trichotomy A nx ny) h
  have a : Pf (t :: Γ) t 0 := get List.mem_cons_self
  have b : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have l : Pf (t :: Γ) (before y x) 7 := Unpair.right ((A.facts.data.basis.env.push t).symm a)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have r : Pf (q :: Γ) (before y x) 13 := Unpair.left b
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (splitAt s l r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

theorem highCase (A : Base Γ) (h : Pf Γ (Unpair.upper x y z) 0)
    (use : CaseAt Γ x y z u v d) :
    Pf Γ (before u v) (d+5000) := by
  let q := andF (plus (1 : Fin (n+2)) x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ)
  let p := andF (prodF x.succ.succ x.succ.succ 1) q
  have r : price (Unpair.upper x y z) ≤ AddSeed.K := by rw [price,Unpair.upperDepth]; decide
  have sz : depth p ≤ 200 := by simp only [p,q,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
  let Δ := Unpair.twoOpen Γ p
  have a : Pf Δ p 0 := get List.mem_cons_self
  have rp := fit (sz.trans (by decide))
  have rq : price q ≤ AddSeed.K := by simp only [q,price,depth_and,Unpair.plusDepth]; decide
  have k := Unpair.underTwo Γ p
  have m : Pf Δ (prodF x.succ.succ x.succ.succ 1) 24 := a.left rp
  have i : Pf Δ (plus 1 x.succ.succ 0) 48 := (a.right rp).left rq
  have j : Pf Δ (plus 0 y.succ.succ z.succ.succ) 48 := (a.right rp).right rq
  have l : Pf Γ (.imp (.mem x y) .bot) 24 := h.left r
  have e := reverseOrder (A.map k) (Difference.guards i).2 (Difference.guards j).2 (carry k l)
  let P := before y.succ.succ x.succ.succ
  have c := Force.addContext Δ P
  have w := use (Force.comp k c) x.succ.succ 1 0
    ⟨extra P m,extra P i,.high _ (get List.mem_cons_self) (extra P j)⟩
  have b : Pf (ex p :: Γ.map (rename Fin.succ)) (ex p) 0 := get List.mem_cons_self
  have t := b.exE (q:=before u.succ v.succ) (w.inlineProof e)
    (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)
  exact pad ((h.right r).exE (p:=ex p) (q:=before u v) t
    (room (by rw [depth_ex,depth_ex];omega)) (of_decide_eq_true rfl)) (by omega)

theorem expose (A : Base Γ) (h : Pf Γ (pairF x y z) 0)
    (use : CaseAt Γ x y z u v d) : Pf Γ (before u v) (d+5100) := by
  let l := Unpair.lower x y z
  let w := Unpair.upper x y z
  have t : Pf Γ (orF l w) 0 := h
  have a := Force.addContext Γ l
  have b := Force.addContext Γ w
  have g := lowCase (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) (d:=d) (A.map a)
    (get List.mem_cons_self) (fun k => use (Force.comp a k))
  have j := highCase (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) (d:=d) (A.map b)
    (get List.mem_cons_self) (fun k => use (Force.comp b k))
  exact pad (splitAt t g j (by rw [Unpair.lowerDepth];decide) (by rw [Unpair.upperDepth];decide)
    (of_decide_eq_true rfl)) (by omega)

theorem first (A : Base Γ) (h : Pf Γ (plus x y z) 48) : Pf Γ (before x z) 22150 :=
  Commutative.firstSum A.facts.data A.facts.compare A.facts.difference h

theorem chain (A : Base Γ) (ny : Pf Γ (number y) 512) (nz : Pf Γ (number z) 512)
    (a : Pf Γ (before x y) d) (b : Pf Γ (before y z) e) :
    Pf Γ (before x z) (d+(e+2^222)) := by
  let p := before x y
  let q := before y z
  have B := A.map (Force.comp (Force.addContext Γ p) (Force.addContext (p :: Γ) q))
  have k := Commutative.chain (x:=x) B.facts.data B.facts.difference
    (extra q (extra p ny)) (extra q (extra p nz))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact (k.inlineProof (extra p b)).inlineProof a

theorem low (A : Base Γ) (R : RowAt Γ k p q z x y) :
    Pf Γ (before p z) (2^223) := by
  have v := R.value
  have h := R.middle
  cases R.part with
  | low x l t => exact pad (first A t) (by decide)
  | high y l t => exact pad (chain A (pad (plusNumber h) (by decide)) v (first A h)
      (first A t)) (by decide)

theorem fixed (A : Base Γ) (a : Pf Γ (before x y) d)
    (l : Pf Γ (prodF z x i) e) (r : Pf Γ (prodF z y j) m) :
    Pf Γ (before i j) (d+(e+(m+2^19))) := by
  let p := before x y
  let q := prodF z x i
  let s := prodF z y j
  have B := A.map (Force.comp (Force.addContext Γ p) (Force.comp (Force.addContext (p :: Γ) q)
    (Force.addContext (q :: p :: Γ) s)))
  have h := DecoderArithmetic.Monotone.mul (x:=z) (j:=x) (i:=y) (u:=i) (v:=j)
    B.facts (laws B _ (.tail _ List.mem_cons_self)) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact ((h.inlineProof (extra q (extra p r))).inlineProof (extra p l)).inlineProof a

theorem toSquare (A : Base Γ) (g : Pf Γ (prodF y y u) 24)
    (s : Pf Γ (plus u y v) 48) (h : Pf Γ (.mem y k) 24) (p : Pf Γ (prodF k k w) 24)
    (nk : Pf Γ (number k) 512) : Pf Γ (before v w) (2^224) := by
  have F := A.facts
  have ny := (Difference.guards s).2
  refine pad (Values.pickSucc (p:=before v w) (e:=2^223+1024) F.data ny (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i j _ sj
  have B := A.map i
  have H := B.facts
  have lt := Unpair.successorBelow H.data (comparisons B) sj (Values.num i nk) (carry i h)
  have mul := H.left.atRow (pad sj (by decide)) (pad (Unpair.prodMap i g) (by decide))
    (pad (plusMap i s) (by decide))
  refine pad (Values.pick (p:=before (f v) (f w)) (e:=2^223) Values.mulSize
    (H.data.mulAt (Values.num i ny) (Values.num i nk)) (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Θ u' a t nt mid
  have C := B.map a
  have G := C.facts
  have z : Pf Θ (prodF (u' (f y)) (u' (f k)) t) 24 := mid
  have p' := Unpair.prodMap (Force.comp i a) p
  have left : Pf Θ (before (u' j) (u' (f k))) 4096 := pad (carry a lt) (by decide)
  have ry : Pf Θ (before (u' (f y)) (u' (f k))) 37 :=
    Unpair.left (carry (Force.comp i a) h) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  let z' := prodF (u' j) (u' (f y)) (u' (f v))
  have first := (G.map (Force.addContext Θ z')).mulAt (x:=u' j) (y:=u' (f y)) (z:=u' (f v))
    (get List.mem_cons_self)
  have first := first.inlineProof (Unpair.prodMap a mul)
  have l := fixed C left first z
  have r := fixed C ry (G.mulAt (pad z (by decide))) p'
  exact pad (chain C (pad nt (by decide)) (Commutative.mulNumber p') l r) (by decide)

theorem middle (A : Base Γ) (g : Pf Γ (prodF y y u) 24)
    (s : Pf Γ (plus u y v) 48) (h : Pf Γ (.mem y t) 24)
    (a : Pf Γ (pairF t b z) 0) : Pf Γ (before v z) (2^227) := by
  refine pad (expose (x:=t) (y:=b) (z:=z) (d:=2^226) A a ?_) (by decide)
  intro m Δ f i k p q R
  have B := A.map i
  have lt : Pf Δ (.mem (f y) k) 65536 := by
    have a := R.middle
    cases R.part with
    | low x l w =>
      exact Difference.trans B.facts.data B.facts.difference (Difference.guards w).2
        (Difference.guards a).2 (pad (carry i h) (by decide)) (pad l (by decide))
    | high _ _ _ => exact pad (carry i h) (by decide)
  let H := HF.Formula.mem (f y) k
  have j := Force.addContext Δ H
  have e := toSquare (B.map j) (extra H (Unpair.prodMap i g)) (extra H (plusMap i s))
    (get List.mem_cons_self) (extra H R.square) (extra H R.index)
  exact pad (chain B (Commutative.mulNumber R.square) R.value (e.inlineProof lt) (low B R))
    (by decide)

theorem outer (A : Base Γ) (ny : Pf Γ (number y) 512) (g : Pf Γ (prodF y y v) 24)
    (h : Pf Γ (before y t) 48) (a : Pf Γ (pairF b t z) 0) :
    Pf Γ (before v z) (2^227) := by
  refine pad (expose (x:=b) (y:=t) (z:=z) (d:=2^226) A a ?_) (by decide)
  intro m Δ f i k p q R
  have B := A.map i
  have lt : Pf Δ (before (f y) k) (2^223) := by
    have a := R.middle
    have t : Pf Δ (before (f y) (f t)) 48 := carry i h
    cases R.part with
    | low _ _ _ => exact pad t (by decide)
    | high x l w =>
      exact pad (chain B (Difference.guards w).2 (Difference.guards a).2 t l) (by decide)
  let H := before (f y) k
  have j := Force.addContext Δ H
  have e := squares (B.map j) (extra H (Values.num i ny)) (extra H R.index)
    (get List.mem_cons_self) (extra H (pad (Unpair.prodMap i g) (by decide))) (extra H R.square)
  exact pad (chain B (Commutative.mulNumber R.square) R.value (e.inlineProof lt) (low B R))
    (by decide)

theorem outputGuard (g : Pf Γ (pairF x y z) 48) : Pf Γ (number z) 2048 := by
  let l := Unpair.lower x y z
  let u := Unpair.upper x y z
  have h : Pf Γ (orF l u) 48 := g
  have low : Pf (l :: Γ) (number z) 1024 := by
    let p := andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ)
    have a : Pf (p :: (l :: Γ).map (rename Fin.succ)) p 0 := get List.mem_cons_self
    have d : depth p ≤ 200 := by simp only [p,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
    have b := a.right (fit (d.trans (by decide)))
    have v := plusNumber (x:=0) (y:=x.succ) (z:=z.succ) b
    have r : Pf (l :: Γ) l 0 := get List.mem_cons_self
    exact pad ((r.right (show price l ≤ AddSeed.K by unfold l; rw [price,Unpair.lowerDepth]; decide)).exE (p:=p) (q:=number z) v
      (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)) (by decide)
  have high : Pf (u :: Γ) (number z) 1024 := by
    let q := andF (plus (1 : Fin (n+2)) x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ)
    let p := andF (prodF x.succ.succ x.succ.succ 1) q
    have a : Pf (Unpair.twoOpen (u :: Γ) p) p 0 := get List.mem_cons_self
    have d : depth p ≤ 200 := by simp only [p,q,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
    have dq : price q ≤ AddSeed.K := by simp only [q,price,depth_and,Unpair.plusDepth]; decide
    have w := (a.right (fit (d.trans (by decide)))).right dq
    have v := plusNumber (x:=0) (y:=y.succ.succ) (z:=z.succ.succ) w
    have b : Pf (ex p :: (u :: Γ).map (rename Fin.succ)) (ex p) 0 := get List.mem_cons_self
    have c := b.exE (q:=number z.succ) v (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)
    have r : Pf (u :: Γ) u 0 := get List.mem_cons_self
    exact pad ((r.right (show price u ≤ AddSeed.K by unfold u; rw [price,Unpair.upperDepth]; decide)).exE (p:=ex p) (q:=number z) c
      (room (by rw [depth_ex,depth_ex];omega)) (of_decide_eq_true rfl)) (by decide)
  exact pad (splitAt h low high (by rw [Unpair.lowerDepth];decide)
    (by rw [Unpair.upperDepth];decide) (of_decide_eq_true rfl)) (by decide)

private theorem branch {P Q : HF.Formula n} (u : Pf (P :: Γ) Q (2^231)) (v : Pf (P.imp .bot :: Γ) Q (2^231))
    (a : depth P ≤ 100) (b : depth Q ≤ 2000) : Pf Γ Q (2^232) := by
  let t := Q.imp .bot
  have k : Pf (t :: Γ) t 0 := get List.mem_cons_self
  have n := ((extra P k).mp (u.weaken (Θ:=P :: t :: Γ) (by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    exact .tail _ (.tail _ hr)))).impI
  have bad := k.mp ((v.impI.weaken (Θ:=t :: Γ) (fun _ i => .tail _ i)).mp n)
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [t,price,depth,AddSeed.K,GroundMatrix.Terms.Addition.cap]
  omega

open private DecoderArithmetic.Path.boundMap from Hub.CodeDecoderReachOpen
open Source.Forcing.Arithmetic.Test (numeralF)
open Source.Forcing.Arithmetic.Test.Definable (addr)
open GraphKit (depth_rename)

theorem small (y l : Fin n) : depth (DecoderArithmetic.Path.bound y l) ≤ 2000 := by
  have k := (sizes y l y y).1
  rw [DecoderArithmetic.Path.point,depth_and] at k
  omega

theorem high (h : Pf Γ (.imp (.mem x y) .bot) 26)
    (m : Pf Γ (prodF x x u) 826) (s : Pf Γ (plus u x v) 4098)
    (t : Pf Γ (plus v y z) (2^221)) : Pf Γ (pairF x y z) (2^222) := by
  let H := HF.Formula.imp (.mem x y) .bot
  let M := prodF x x u
  let S := plus u x v
  let T := plus v y z
  have w : Pf (T :: S :: M :: H :: Γ) (Values.rel Values.pair x y z) 122 :=
    Values.upper (u:=u) (v:=v) (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
      (get List.mem_cons_self)
  rw [Values.asPair] at w
  have a := ((w.inlineProof (extra S (extra M (extra H t)))).inlineProof
    (extra M (extra H s))).inlineProof (extra H m)
  exact pad (a.inlineProof h) (by decide)

theorem out (A : Base Γ) (e : Pf Γ (empty o) 24)
    (inner : Pf Γ (pairF y o v) (2^222)) (last : Pf Γ (pairF o v z) (2^222))
    (h : Pf Γ (.mem z l) (2^229)) : Pf Γ (DecoderArithmetic.Path.bound y l) (2^231) := by
  have E := A.facts.data.basis.env
  have no := pad (Commutative.emptyNumber E e) (show 184 ≤ 512 by decide)
  have t := Unpair.sumZero E (pad no (by decide)) e
  have b := high (x:=o) ((e.allE o).enlarge (of_decide_eq_true rfl) le_rfl)
    (Commutative.productSeed E no e) t (pad t (by decide))
  let ρ := two y l
  have a : Trace Γ ρ AddSeed.K (2^229) (.lit 0) o :=
    .lit 0 (by rw [numeralF]; exact pad e (by decide))
  have c : Trace Γ ρ AddSeed.K (2^229) (.var 0) y := .var 0 (pad (E.refl _) (by decide))
  have d : Trace Γ ρ AddSeed.K (2^229) (.var 1) l := .var 1 (pad (E.refl _) (by decide))
  have r : Trace Γ ρ AddSeed.K (2^229) (addr 0) z :=
    .pair a (.pair c (.pair a a (pad b (by decide))) (pad inner (by decide))) (pad last (by decide))
  exact pad (r.less d h (fit ((small y l).trans (by decide)))) (by decide)

theorem finish (A : Base Γ) (e : Pf Γ (empty o) 24)
    (g : Pf Γ (prodF y y u) 24) (s : Pf Γ (plus u y v) 48)
    (j : Pf Γ (prodF v v c) 24) (h : Pf Γ (.mem y t) 24)
    (a : Pf Γ (pairF t b z) 0) (p : Pf Γ (pairF x z w) 0)
    (nw : Pf Γ (number w) 512) (nl : Pf Γ (number l) 512)
    (lt : Pf Γ (.mem w l) 512) : Pf Γ (DecoderArithmetic.Path.bound y l) (2^232) := by
  have F := A.facts
  have E := F.data.basis.env
  have nv : Pf Γ (number v) 512 := pad (plusNumber s) (by decide)
  have v0 := Unpair.sumZero E (pad nv (by decide)) e
  have inner := high (x:=y) ((e.allE y).enlarge (of_decide_eq_true rfl) le_rfl)
    (pad g (by decide)) (pad s (by decide)) (pad v0 (by decide))
  have m := middle A g s h a
  let P := before v z
  have k := Force.addContext Γ P
  have bound := (outer (A.map k) (extra P nv) (extra P j) (get List.mem_cons_self)
    (extra P p)).inlineProof m
  have lc := Strict.weakStrict F nw nl bound lt
  let V := HF.Formula.mem o v
  let N := V.imp .bot
  refine branch (P:=V) ?_ ?_ (of_decide_eq_true rfl) (small y l)
  · let R := plus c o c
    have add := Unpair.sumZero E (pad (Commutative.mulNumber j) (by decide)) e
    have b' : Pf (R :: V :: Γ) (Values.rel Values.pair o v c) 97 :=
      Values.lower (u:=c) (get (.tail _ List.mem_cons_self)) (extra R (extra V j)) (get List.mem_cons_self)
    rw [Values.asPair] at b'
    exact out (A.map (Force.addContext Γ V)) (extra V e) (extra V inner)
      (pad (b'.inlineProof (extra V add)) (by decide)) (pad (extra V lc) (by decide))
  · have no := pad (Commutative.emptyNumber E e) (show 184 ≤ 512 by decide)
    have s₀ := Unpair.sumZero E (pad no (by decide)) e
    let R := plus v o v
    have add := (F.map (Force.addContext Γ R)).addAt (x:=v) (y:=o) (z:=v) (get List.mem_cons_self)
    have b' := high (x:=o) (y:=v) (get (Γ:=N :: Γ) List.mem_cons_self)
      (extra N (Commutative.productSeed E no e)) (extra N s₀)
      (pad (extra N (add.inlineProof v0)) (by decide))
    have c' := Commutative.square F.data F.compare F.left F.addInd F.ind F.difference nv (pad j (by decide))
    have r := Strict.weakStrict F (Commutative.mulNumber j) nl c' lc
    exact out (A.map (Force.addContext Γ N)) (extra N e) (extra N inner) b'
      (pad (extra N r) (by decide))

theorem atGraphs (A : Base Γ) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (.mem y t) 24) (a : Pf Γ (pairF t b z) 0) (p : Pf Γ (pairF x z w) 0)
    (nw : Pf Γ (number w) 512) (nl : Pf Γ (number l) 512)
    (lt : Pf Γ (.mem w l) 512) : Pf Γ (DecoderArithmetic.Path.bound y l) (2^232+192) := by
  refine Values.pickZero (e:=2^232+144) A.facts.data ((small ..).trans (by decide)) ?_
  intro m Δ f i o _ e
  rw [DecoderArithmetic.Path.boundMap]
  have B := A.map i
  have n := Values.num i ny
  refine Values.pick (e:=2^232+96) Values.mulSize (B.facts.data.mulAt n n)
    ((small ..).trans (by decide)) ?_
  intro k Θ g j u nu sq
  rw [DecoderArithmetic.Path.boundMap]
  have C := B.map j
  refine Values.pick (e:=2^232+48) Values.addSize (C.facts.data.sum (pad nu (by decide)) (Values.num j n))
    ((small ..).trans (by decide)) ?_
  intro d Φ r b' v nv s
  rw [DecoderArithmetic.Path.boundMap]
  have D := C.map b'
  have n' : Pf Φ (number v) 512 := pad nv (by decide)
  refine Values.pick (e:=2^232) Values.mulSize (D.facts.data.mulAt n' n')
    ((small ..).trans (by decide)) ?_
  intro l' Λ l₀ c q _ m
  rw [DecoderArithmetic.Path.boundMap]
  have u₀ := Force.comp b' c
  have v₀ := Force.comp j u₀
  have w₀ := Force.comp i v₀
  have p' := carry w₀ p
  have a' := carry w₀ a
  rw [Line.rename_pair] at p' a'
  have sq' : Pf Θ (prodF (g (f y)) (g (f y)) u) 24 := sq
  have s' : Pf Φ (plus (r u) (r (g (f y))) v) 48 := pad s (by decide)
  have sq'' := Unpair.prodMap u₀ sq'
  have nw' := Values.num w₀ nw
  have nl' := Values.num w₀ nl
  have s'' := plusMap c s'
  exact finish (A.map w₀) (o:=l₀ (r (g o))) (carry v₀ e)
    sq'' s'' m (carry w₀ h) a' p' nw' nl' (carry w₀ lt)

def mid (t z : Fin n) :=
  (Source.Forcing.Arithmetic.Test.Definable.Term.pair (.var 0) (.pair (.lit 0) (.lit 0))).compile (two t t) z

def code (t z : Fin n) := (addr 0).compile (two t t) z

def litPair (z : Fin n) := (Source.Forcing.Arithmetic.Test.Definable.Term.pair (.lit 0) (.lit 0)).compile (two z z) z

theorem midEq (t z : Fin n) :
    mid t z = ex (ex (andF (.eq 1 t.succ.succ) (andF (litPair 0) (pairF 1 0 z.succ.succ)))) := rfl

theorem codeEq (t z : Fin n) :
    code t z = ex (ex (andF (numeralF 1 0) (andF (mid t.succ.succ 0) (pairF 1 0 z.succ.succ)))) := rfl

theorem boundEq (t l : Fin n) :
    DecoderArithmetic.Path.bound t l = ex (ex (andF (code t.succ.succ 1)
      (andF (.eq 0 l.succ.succ) (.mem 1 0)))) := rfl

private theorem readTwo {P Q R : HF.Formula (n+2)} (h : Pf Γ (ex (ex (andF P (andF Q R)))) d)
    (sm : depth (ex (ex (andF P (andF Q R)))) ≤ 2000)
    (use : ∀ {Δ : List (HF.Formula (n+2))}, Force.extend (Prepared.shiftSlots n 2) Γ Δ →
      Pf Δ P 24 → Pf Δ Q 48 → Pf Δ R 48 → depth P ≤ 2000 → depth Q ≤ 2000 →
      Pf Δ (DecoderArithmetic.Path.bound y.succ.succ l.succ.succ) e) :
    Pf Γ (DecoderArithmetic.Path.bound y l) (max d (e+96)+3) := by
  let p := andF P (andF Q R)
  have g : Pf (p :: Γ.map (rename (Prepared.shiftSlots n 2))) p 0 := get List.mem_cons_self
  refine Prepared.openBlock (n:=n) (m:=2) (u:=p) (v:=DecoderArithmetic.Path.bound y l) h ?_
    (room (sm.trans (by decide))) (room ((small ..).trans (by decide)))
  rw [DecoderArithmetic.Path.boundMap]
  rw [depth_ex,depth_ex] at sm
  have b := fit (p:=andF P (andF Q R)) (by omega)
  rw [depth_and] at sm
  have c := fit (p:=andF Q R) (by omega)
  rw [depth_and] at sm
  exact use (fun _ i => .tail _ (List.mem_map_of_mem i)) (g.left b) ((g.right b).left c)
    ((g.right b).right c) (by omega) (by omega)

theorem atParent (A : Base Γ) (ny : Pf Γ (number y) 512) (nl : Pf Γ (number l) 512)
    (h : Pf Γ (.mem y t) 0) (b : Pf Γ (DecoderArithmetic.Path.bound t l) 0) :
    Pf Γ (DecoderArithmetic.Path.bound y l) (2^233) := by
  have s := small t l
  rw [boundEq] at b s
  refine pad (readTwo (y:=y) (l:=l) (e:=2^232+20000) b s ?_) (by decide)
  intro Δ i g el lt sg _
  rw [codeEq] at g sg
  refine pad (readTwo (y:=y.succ.succ) (l:=l.succ.succ) (e:=2^232+19000) g sg ?_) (by decide)
  intro Θ j _ m out _ sm
  rw [midEq] at m sm
  refine pad (readTwo (y:=y.succ.succ.succ.succ) (l:=l.succ.succ.succ.succ)
    (e:=2^232+18000) m sm ?_) (by decide)
  intro Ξ k eq _ inn _ _
  have u := Force.comp j k
  have v := Force.comp i u
  have B := A.map v
  have E := B.facts.data.basis.env
  have ll : Pf Ξ (.eq 4 l.succ.succ.succ.succ.succ.succ) 48 := carry u el
  have mm : Pf Ξ (.mem 5 4) 48 := carry u lt
  have y' : Pf Ξ (.mem y.succ.succ.succ.succ.succ.succ t.succ.succ.succ.succ.succ.succ) 0 := carry v h
  have out' := carry k out
  rw [Line.rename_pair] at out'
  have earlier := ap (E.mem (E.refl _) (E.symm eq)) y'
  have upper := ap (E.mem (E.refl _) ll) mm
  let P := pairF (1 : Fin (n+6)) 0 2
  let Q := pairF (3 : Fin (n+6)) 2 5
  let R := number (5 : Fin (n+6))
  let S := HF.Formula.mem y.succ.succ.succ.succ.succ.succ 1
  have ext := Force.comp (Force.addContext Ξ P) (Force.comp (Force.addContext (P :: Ξ) Q)
    (Force.comp (Force.addContext (Q :: P :: Ξ) R) (Force.addContext (R :: Q :: P :: Ξ) S)))
  have ny' := Values.num ext (Values.num v ny)
  have nl' := Values.num ext (Values.num v nl)
  have q := atGraphs (t:=1) (b:=0) (z:=2) (x:=3) (w:=5) (B.map ext)
    ny' (get List.mem_cons_self)
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) nl'
    (pad (extra S (extra R (extra Q (extra P upper)))) (by decide))
  have z := ((q.inlineProof (extra R (extra Q (extra P earlier)))).inlineProof
    (extra Q (extra P (outputGuard out')))).inlineProof (extra P out')
  exact pad (z.inlineProof inn) (by decide)

theorem growth : Growth := by
  intro n Γ y t l A ny _ nl h b
  let P := number y
  let Q := number l
  let R := HF.Formula.mem y t
  let S := DecoderArithmetic.Path.bound t l
  have ext := Force.comp (Force.addContext Γ P) (Force.comp (Force.addContext (P :: Γ) Q)
    (Force.comp (Force.addContext (Q :: P :: Γ) R) (Force.addContext (R :: Q :: P :: Γ) S)))
  have q := atParent (y:=y) (t:=t) (l:=l) (A.map ext)
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have m := q.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have z := ((m.inlineProof (Strong.extra R (Strong.extra Q (Strong.extra P b)))).inlineProof
    (Strong.extra Q (Strong.extra P h))).inlineProof (Strong.extra P nl)
  exact Strong.pad (z.inlineProof ny) (by decide)

theorem fromPull (Q : Pull) : Extend := byCancellation growth Q

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Grow
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachGrowth

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagInterval
section


/-! # Distinct square intervals are disjoint

For two rows with the same output, suppose k<l. Introduce a=k+1 and
b=q+a. The first row forces its output to be less than b, which equals
a². From a≤l obtain b≤l², and from the second row obtain l²≤z.
This contradicts irreflexivity at z. The argument works in either order.
-/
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
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s : Fin n}

theorem crossing (A : Numeric Γ) (L : RowAt Γ k p q z x y) (R : RowAt Γ l r s z i j)
    (lt : Pf Γ (.mem k l) 24) (su : Pf Γ (successor k a) 24) (na : Pf Γ (number a) 24)
    (t : Pf Γ (plus q a b) 48) (nb : Pf Γ (number b) 24) : Pf Γ .bot (2^223+2^219) := by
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
  have no : Deriv Γ (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp A.facts.data.basis.reg
  exact ((((no.allE z).allE z).mp u).mp u).enlarge (of_decide_eq_true rfl) (by decide)

theorem disjoint (A : Numeric Γ) (L : RowAt Γ k p q z x y) (R : RowAt Γ l r s z i j)
    (lt : Pf Γ (.mem k l) 24) : Pf Γ .bot (2^223+2^220) := by
  refine pad (Values.pickSucc (p:=.bot) (e:=2^223+2^219+100) A.facts.data L.index
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f h a na su
  have nq : Pf Γ (number q) 512 := pad (plusNumber L.middle) (by decide)
  refine pad (Values.pick (p:=.bot) (e:=2^223+2^219) Values.addSize
    ((A.facts.data.map h).sum (num h nq) (pad na (by decide))) (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Δ' g h' b nb t
  have J := Force.comp h h'
  have su' := succMap h' su
  have na' := num h' na
  have t' : Pf Δ' (plus (g (f q)) (g a) b) 48 := pad t (by decide)
  exact crossing (a:=g a) (b:=b) (A.map J) (L.map J) (R.map J) (carry J lt) su' na' t' nb

theorem agree (A : Numeric Γ) (L : RowAt Γ k p q z x y) (R : RowAt Γ l r s z i j) :
    Pf Γ (.eq k l) (2^223+2^221) := by
  have t := Sum.trichotomy A L.index R.index
  let p := HF.Formula.mem k l
  let q := HF.Formula.mem l k
  let e := HF.Formula.eq k l
  have a : Pf (p :: Γ) e (2^223+2^220+12) := by
    have c := Force.addContext Γ p
    have z := disjoint (A.map c) (L.map c) (R.map c) (get List.mem_cons_self)
    exact (extra (e.imp .bot) z).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)
  have w : Pf (q :: Γ) e (2^223+2^220+12) := by
    have c := Force.addContext Γ q
    have z := disjoint (A.map c) (R.map c) (L.map c) (get List.mem_cons_self)
    exact (extra (e.imp .bot) z).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)
  let H := orF e q
  have step : Pf (H :: Γ) e (2^223+2^220+100) := by
    have he : Pf (e :: H :: Γ) e 0 := get List.mem_cons_self
    have hq : Pf (q :: H :: Γ) e (2^223+2^220+12) :=
      w.weaken (fun _ h => (List.mem_cons.mp h).elim (fun t => List.mem_cons.mpr (Or.inl t))
        (fun t => .tail _ (.tail _ t)))
    exact pad (splitAt (get (p:=H) (d:=0) List.mem_cons_self) he hq (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)
  exact pad (splitAt t a step (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

/-! # Equality of both coordinates on the same square interval

At equal indices congruence and functionality identify both the
initial square and the midpoint. Opposite halves are incompatible
since one output is strictly below the midpoint and the other is
at least the midpoint. On the same half, cancel the common initial
summand, transporting the addition graph across its equality first.
-/

open private Line.rename_plus Line.rename_prod from Hub.ClassCost
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open Unpair.LeftProof (sameAdd sameMul)

private theorem arguments (E : Env Γ) (a : Pf Γ (.eq x i) d)
    (b : Pf Γ (.eq y j) d) (z : Fin n) :
    AddAdvance.Agree Γ (three x y z) (three i j z) (d+12) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun t => t.elim0))
  · exact ⟨pad a (by omega),pad (E.symm a) (by omega)⟩
  · exact ⟨pad b (by omega),pad (E.symm b) (by omega)⟩
  exact ⟨pad (E.refl z) (by omega),pad (E.refl z) (by omega)⟩

private theorem squareEq (A : Numeric Γ) (L : RowAt Γ k p q z x y)
    (R : RowAt Γ l r s z i j) (a : Pf Γ (.eq k l) 0) :
    Pf Γ (.eq p r) 40000 := by
  have E := A.facts.data.basis.env
  have h := arguments E a a p
  have w := AddAdvance.congrFull E (prodF 0 1 2) (by rw [Unpair.prodDepth]; decide) _ _ h (by decide)
  rw [Line.rename_prod,Line.rename_prod,Unpair.prodDepth] at w
  have b : Pf Γ (prodF l l p) 5000 := pad (ap w L.square) (by decide)
  let P := prodF l l p
  have B := (A.map (Force.addContext Γ P)).facts
  have e := sameMul (x:=l) (y:=l) (u:=p) B.data B.compare
    (get List.mem_cons_self) (extra P (pad R.square (by decide)))
  exact pad (e.inlineProof b) (by decide)

private theorem sumMove (E : Env Γ) (a : Pf Γ (.eq x i) d)
    (b : Pf Γ (.eq y j) d) (v : Pf Γ (plus x y z) 48) :
    Pf Γ (plus i j z) (d+5000) := by
  have h := arguments E a b z
  have w := AddAdvance.congrFull E (plus 0 1 2) (by rw [Unpair.plusDepth]; decide) _ _ h (by omega)
  rw [Line.rename_plus,Line.rename_plus,Unpair.plusDepth] at w
  exact pad (ap w v) (by omega)

private theorem middleEq (A : Numeric Γ) (L : RowAt Γ k p q z x y)
    (R : RowAt Γ l r s z i j) (a : Pf Γ (.eq k l) 0) (b : Pf Γ (.eq p r) 40000) :
    Pf Γ (.eq q s) 135000 := by
  have w := sumMove A.facts.data.basis.env b (pad a (by decide)) L.middle
  let P := plus r l q
  have B := (A.map (Force.addContext Γ P)).facts
  have e := sameAdd (x:=r) (y:=l) (u:=q) B.data B.compare (get List.mem_cons_self) (extra P R.middle)
  exact pad (e.inlineProof w) (by decide)

private theorem lastEq (A : Numeric Γ) (a : Pf Γ (.eq p q) 135000)
    (l : Pf Γ (plus p x z) 48) (r : Pf Γ (plus q i z) 48) :
    Pf Γ (.eq x i) 750000 := by
  have E := A.facts.data.basis.env
  have w := sumMove E a (pad (E.refl x) (by decide)) l
  let P := plus q x z
  have e := Sum.cancel (i:=x) (A.map (Force.addContext Γ P)) (get List.mem_cons_self) (extra P r)
  exact pad (e.inlineProof w) (by decide)

private theorem conflict (A : Numeric Γ) (lt : Pf Γ (.mem z q) 600000)
    (eq : Pf Γ (.eq q s) 135005) (t : Pf Γ (plus s x z) 48) : Pf Γ .bot 750000 := by
  have E := A.facts.data.basis.env
  have e := ap (E.mem (E.refl z) eq) lt
  have v := Strict.strictWeak A.facts (Difference.guards t).1 (pad (plusNumber t) (by decide))
    e (first A t)
  have no : Deriv Γ (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp A.facts.data.basis.reg
  exact ((((no.allE z).allE z).mp v).mp v).enlarge (of_decide_eq_true rfl) (by decide)

private theorem absurdEq (h : Pf Γ .bot 750000) : Pf Γ (.eq x y) 760000 :=
  (extra ((HF.Formula.eq x y).imp .bot) h).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

theorem atIndex (A : Numeric Γ) (L : RowAt Γ k p q z x y)
    (R : RowAt Γ l r s z i j) (a : Pf Γ (.eq k l) 0) :
    Pf Γ (.eq x i) 760000 ∧ Pf Γ (.eq y j) 760000 := by
  have b := squareEq A L R a
  have e := middleEq A L R a b
  have l := L.middle
  have r := R.middle
  cases L.part with
  | low x t w =>
    cases R.part with
    | low i h v => exact ⟨pad (lastEq A (pad b (by decide)) w v) (by decide),pad a (by decide)⟩
    | high j h v =>
      have f := conflict A (Sum.strict A t w l) (pad e (by decide)) v
      exact ⟨absurdEq f,absurdEq f⟩
  | high y t w =>
    cases R.part with
    | low i h v =>
      have f := conflict A (Sum.strict A h v r) (A.facts.data.basis.env.symm e) w
      exact ⟨absurdEq f,absurdEq f⟩
    | high j h v => exact ⟨pad a (by decide),pad (lastEq A e w v) (by decide)⟩

theorem coords (A : Numeric Γ) (L : RowAt Γ k p q z x y)
    (R : RowAt Γ l r s z i j) :
    Pf Γ (.eq x i) (2^223+2^221+760000) ∧ Pf Γ (.eq y j) (2^223+2^221+760000) := by
  have w := agree A L R
  have c := Force.addContext Γ (.eq k l)
  obtain ⟨b,e⟩ := atIndex (A.map c) (L.map c) (R.map c) (get List.mem_cons_self)
  exact ⟨b.inlineProof w,e.inlineProof w⟩

end Q5Bounds.Frontend.SetProof.Row.MP.Tag.Shell
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagInterval

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagNumerals
section



/-! # Distinct literal tags inside a proof row

If the same slot has a small numeral label and a larger successor
label, the predecessor in the latter belongs to the small numeral.
Finite elimination puts a still smaller label on that predecessor.
This is an external induction on the larger literal. It uses no
induction over the internally decoded line number.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  Line.rename_num Line.rename_pair from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U D a b c i j x y u v t s z : Fin n}

theorem apart {l k : Nat} (A : Context Γ U) (lt : l < k) (hk : k ≤ 28)
    (a : Pf Γ (numeralF x l) 24) (b : Pf Γ (numeralF x k) 24) :
    Pf Γ .bot (4000*k+64) := by
  induction k generalizing n l with
  | zero => omega
  | succ k ih =>
    have h := Recognize.numeralSize (i:=k+1) (by omega) x
    rw [numeralF,depth_ex] at h
    rw [numeralF] at b
    let P := andF (numeralF 0 k) (successor 0 x.succ)
    let Δ := P :: Γ.map (rename Fin.succ)
    have w : Pf Δ P 0 := get List.mem_cons_self
    have c : price P ≤ K := fit (by unfold P; omega)
    have f := bind Γ P
    have B := A.map f
    have sm : Pf Δ (.mem 0 x.succ) 536 := by
      have h₀ : AddSeed.Pf (successor 0 x.succ :: Δ) (successor 0 x.succ) 256 :=
        AddSeed.get List.mem_cons_self
      have t := AddAdvance.selfMember (B.facts.data.basis.env.push _) h₀
      exact pad ((t.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof
        (w.right c)) (by decide)
    have pa := carry f a
    rw [Line.rename_num] at pa
    let r := 4000*k+600
    have no : Pf Δ .bot (r+80*l+200) := by
      apply Recognize.belowNumeral (a:=x.succ) (k:=0) (by omega : l ≤ 28)
        (by unfold r; omega) (of_decide_eq_true rfl) (pad (Input.membership B.env) (by unfold r; omega))
        (pad pa (by unfold r; omega)) (pad sm (by unfold r; omega))
      intro i hi
      have kk := ih (B.map (Force.addContext Δ (numeralF 0 i))) (by omega : i < k)
        (by omega) (get List.mem_cons_self) (extra _ (w.left c))
      apply kk.impI.enlarge
      · have d := Recognize.numeralSize (i:=i) (by omega) (0 : Fin (n+1))
        exact max_le le_rfl (fit (by simp only [depth]; omega))
      · unfold r
        omega
    apply (b.exE (q:=.bot) no (room (by rw [depth_ex]; omega)) (of_decide_eq_true rfl)).enlarge
    · exact le_rfl
    · unfold r
      omega

theorem conflict {l k : Nat} (A : Context Γ U) (ne : l ≠ k)
    (hl : l ≤ 28) (hk : k ≤ 28) (u : Pf Γ (.eq x y) d)
    (a : Pf Γ (numeralF x l) 24) (b : Pf Γ (numeralF y k) 24) :
    Pf Γ .bot (max d 53+120000) := by
  have z := Recognize.moveNumber (x:=x) (y:=y) (i:=k) (d:=max d 53)
    (by omega) (pad (Input.membership A.env) (by omega)) (pad u (by omega)) (pad b (by omega))
  let p := numeralF x k
  have w : Pf (p :: Γ) p 24 := get List.mem_cons_self
  have B := A.map (Force.addContext Γ p)
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact pad ((apart B lt hk (extra p a) w).inlineProof z) (by omega)
  · exact pad ((apart B gt hl w (extra p a)).inlineProof z) (by omega)

end Q5Bounds.Frontend.SetProof.Row.MP.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagNumerals

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagOpen
section


/-! # Exposing the exact operands of a parser test

All three test shapes are existential. Keep the caller's conclusion
independent of the opened witnesses. A binary test gives two pair
equations, first the outer tag and payload, then the two children at
that very payload. Equalities between payloads can therefore be used
before returning through the existential scopes.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  Line.rename_num Line.rename_pair from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U D a b c i j x y u v t s z : Fin n}

theorem size (x y z : Fin n) : depth (pairF x y z) = 141 := by
  change depth (.imp (.imp (DecoderArithmetic.Unpair.lower x y z) .bot)
    (DecoderArithmetic.Unpair.upper x y z)) = 141
  simp only [depth,DecoderArithmetic.Unpair.lowerDepth,DecoderArithmetic.Unpair.upperDepth]
  rfl

theorem mapPair (h : Force.extend f Γ Δ) (a : Pf Γ (pairF x y z) d) :
    Pf Δ (pairF (f x) (f y) (f z)) d := by
  have t := carry h a
  rw [Line.rename_pair] at t
  exact t

variable {k : Nat}

theorem mapLit (h : Force.extend f Γ Δ) (a : Pf Γ (numeralF x k) d) :
    Pf Δ (numeralF (f x) k) d := by
  have t := carry h a
  rw [Line.rename_num] at t
  exact t

theorem mapTag (h : Force.extend f Γ Δ) (a : Pf Γ (tagged k c x) d) :
    Pf Δ (tagged k (f c) (f x)) d := by
  have t := carry h a
  rw [tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair] at t
  exact t

theorem tagSize (hk : k ≤ 28) (c x : Fin n) : depth (tagged k c x) ≤ 810 := by
  rw [tagged,depth_ex,depth_and,size]
  have := Recognize.numeralSize (i:=k) (by omega) (0 : Fin (n+1))
  omega

def binary (k : Nat) (c x y : Fin n) :=
  ex (andF (pairF x.succ y.succ 0) (tagged k c.succ 0))

theorem unaryEq (D c x : Fin n) (k : Nat) :
    rename (three D c x) (unaryF k) = tagged k c x := by
  rw [unaryF,tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
  rfl

theorem binaryEq (D c x y : Fin n) (k : Nat) :
    rename (Decoder.four D c x y) (binaryF k) = binary k c x y := by
  rw [binaryF,Line.rename_ex,Line.rename_and,Line.rename_pair,tagged,
    Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
  rfl

theorem readEq (D c x y : Fin n) : readImp D c x y = binary 7 c x y :=
  binaryEq D c x y 7

theorem openTag (hk : k ≤ 28) (a : Pf Γ (tagged k c x) d)
    (sm : depth p ≤ 2000)
    (child : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t, Pf Δ (numeralF t k) 24 → Pf Δ (pairF t (f x) (f c)) 24 → Pf Δ (rename f p) e) :
    Pf Γ p (max d e + 48) := by
  let q := andF (numeralF 0 k) (pairF 0 x.succ c.succ)
  have t := tagSize hk c x
  rw [tagged,depth_ex] at t
  have r : price q ≤ K := fit (by unfold q; omega)
  have w : Pf (q :: Γ.map (rename Fin.succ)) q 0 := get List.mem_cons_self
  exact a.exE (child (bind Γ q) 0 (w.left r) (w.right r)) (room (tagSize hk c x |>.trans (by decide)))
    (room (sm.trans (by decide)))

theorem wrapped (hk : k ≤ 28) {r : HF.Formula (n+1)} (sr : depth r ≤ 200)
    (a : Pf Γ (ex (andF r (tagged k c.succ 0))) d) (sm : depth p ≤ 2000)
    (child : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin (n+1) → Fin m},
      Force.extend f (Γ.map (rename Fin.succ)) Δ → ∀ t,
      Pf Δ (numeralF t k) 24 → Pf Δ (pairF t (f 0) (f c.succ)) 24 →
      Pf Δ (rename f r) 24 → Pf Δ (rename f (rename Fin.succ p)) e) :
    Pf Γ p (max d (max 24 e + 48)+48) := by
  let q := andF r (tagged k c.succ 0)
  have t : depth q ≤ 820 := by
    unfold q
    rw [depth_and]
    have := tagSize hk c.succ 0
    omega
  have roomq : price q ≤ K := fit (t.trans (by decide))
  have w : Pf (q :: Γ.map (rename Fin.succ)) q 0 := get List.mem_cons_self
  have h₁ : Pf (q :: Γ.map (rename Fin.succ)) (tagged k c.succ 0) 24 := w.right roomq
  have h₂ : Pf (q :: Γ.map (rename Fin.succ)) r 24 := w.left roomq
  refine a.exE (q:=p) (e:=max 24 e + 48) ?_ (room (by rw [depth_ex]; change depth q + 3 ≤ 4000; omega)) (room (sm.trans (by decide)))
  refine openTag (p:=rename Fin.succ p) (e:=e) hk h₁ (by rw [depth_rename]; exact sm) ?_
  intro m Δ f h z v u
  exact child (Force.comp (Force.addContext _ q) h) z v u (carry h h₂)

theorem openCode (hk : k ≤ 28) (a : Pf Γ (binary k c x y) d)
    (sm : depth p ≤ 2000)
    (child : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t s, Pf Δ (numeralF t k) 24 → Pf Δ (pairF t s (f c)) 24 →
      Pf Δ (pairF (f x) (f y) s) 24 → Pf Δ (rename f p) e) :
    Pf Γ p (max d (max 24 e + 48)+48) := by
  refine wrapped (p:=p) (c:=c) (r:=pairF x.succ y.succ 0) (e:=e) hk
    (by rw [size]; decide) a sm ?_
  intro m Δ f h l u v z
  rw [Line.rename_pair] at z
  rw [Line.rename_comp]
  have t : Force.extend (f ∘ Fin.succ) Γ Δ :=
    Force.comp (f:=Fin.succ) (fun _ h' => List.mem_map_of_mem h') h
  exact child t l (f 0) u v z

theorem openAtom (hk : k ≤ 28) (a : Pf Γ (tagF k c) d)
    (sm : depth p ≤ 2000)
    (child : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t s, Pf Δ (numeralF t k) 24 → Pf Δ (pairF t s (f c)) 24 → Pf Δ (rename f p) e) :
    Pf Γ p (max d (max 24 e + 48)+48) := by
  refine wrapped (p:=p) (c:=c) (r:=number 0) (e:=e) hk
    (by rw [DecoderLookup.numberDepth]; decide) a sm ?_
  intro m Δ f h l u v _
  rw [Line.rename_comp]
  have t : Force.extend (f ∘ Fin.succ) Γ Δ :=
    Force.comp (f:=Fin.succ) (fun _ h' => List.mem_map_of_mem h') h
  exact child t l (f 0) u v

end Q5Bounds.Frontend.SetProof.Row.MP.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagCases
section


/-! # All four tag obligations from a single arithmetic cancellation

The outer equation for an implication always has first coordinate
seven. The other cases use a different numeral in this position.
After opening the two existential witnesses, cancel the pair and
apply literal disjointness. Two implication tests instead give
equal payloads. Transport the output of one inner pair along that
equality, then cancel the inner pairs as well.

The arithmetic lemma is asked only about graph hypotheses in the
current context. This allows its proof to be carried out at the
smaller rank used for the arithmetic of the row.

For the arithmetic premise, square shells suffice. Split a graph
equation at the outer disjunction. In the lower branch set k = y,
giving k² ≤ z < k²+k from z = k²+x and x < k. In the upper
branch set k = x, giving k²+k ≤ z ≤ k²+k+k from z = k²+k+y
and y ≤ k. Every number guard needed here is a projection from one
of the arithmetic graphs. If k < l then k+1 ≤ l. The two monotonicity
instances for multiplication imply (k+1)² ≤ l². For the endpoint
identity use Unpair.Left.atRow at k² and k²+k, then
Unpair.advanceProduct with the sum (k²+k)+(k+1). This is the
successor of k²+k+k by Unpair.advanceSum. Hence two rows with the
same output must have equal shell index by Input.trichotomy.
The strict middle bound forces the branches to agree. Align the
square witnesses by Unpair.LeftProof.sameMul and, for the upper
branch, the first sums by sameAdd. Cancel the common summand in
the two last sums using strict increase. To derive strict increase
for a < b, use Unpair.successorBelow for a+1 ≤ b, Unpair.advanceSum
for x+(a+1) and Monotone.add to conclude x+a < x+b.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_or Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  Line.rename_num Line.rename_pair from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U D a b c i j x y u v t s z : Fin n}

def Cancellation : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {U x y u v z : Fin n}, Context Γ U →
  pairF x y z ∈ Γ → pairF u v z ∈ Γ →
  Pf Γ (.eq x u) (2^224) ∧ Pf Γ (.eq y v) (2^224)

theorem cancel (J : Cancellation) (A : Context Γ U)
    (l : Pf Γ (pairF x y z) d) (r : Pf Γ (pairF u v z) e) :
    Pf Γ (.eq x u) (max (2^224) (max d e)+8) ∧
    Pf Γ (.eq y v) (max (2^224) (max d e)+8) := by
  let L := pairF x y z
  let R := pairF u v z
  have F := A.map (Force.comp (Force.addContext Γ L) (Force.addContext (L :: Γ) R))
  obtain ⟨h,g⟩ := J (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) F
    (.tail _ List.mem_cons_self) List.mem_cons_self
  constructor
  · exact (l.cut ((extra L r).cut h)).enlarge
      (by simp only [price,depth,size]; decide) (by omega)
  · exact (l.cut ((extra L r).cut g)).enlarge
      (by simp only [price,depth,size]; decide) (by omega)

theorem misread {k : Nat} (J : Cancellation) (A : Key Γ U D c b a)
    (ne : k ≠ 7) (hk : k ≤ 28) (num : Pf Γ (numeralF t k) 24)
    (eq : Pf Γ (pairF t s c) 24) : Pf Γ .bot (2^224+130000) := by
  have u := A.parse
  rw [readEq] at u
  refine pad (openCode (p:=.bot) (e:=2^224+125000) (by decide) u
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i l r n h _
  have B := A.ctx.map i
  have j := (cancel J B (mapPair i eq) h).1
  exact pad (conflict B ne hk (by decide) j (mapLit i num) n) (by decide)

private theorem single {k : Nat} (J : Cancellation) (A : Key Γ U D c b a)
    (hk : k < 4) : Move Γ (tagF k c) .bot (2^224+135000) := by
  intro i j
  refine pad (Recognize.close (d:=2^224+134000) i j ?_) (by decide)
  let p := tagF k c
  have t : Pf (p :: Γ) p 0 := get List.mem_cons_self
  refine pad (openAtom (p:=.bot) (e:=2^224+130000) (by omega) t j ?_) (by decide)
  intro m Δ f h l r v e
  exact misread J (A.map (Force.comp (Force.addContext Γ p) h)) (by omega) (by omega) v e

theorem atom (J : Cancellation) (A : Key Γ U D c b a)
    (r : Pf Γ (rename (two D c) decoder.atomic) 72) : Pf Γ .bot (2^225) := by
  have S := Move.split (single (k:=0) J A (by decide)) (Move.split (single (k:=1) J A (by decide))
    (Move.split (single (k:=2) J A (by decide)) (single (k:=3) J A (by decide))))
  have sz (k : Nat) (hk : k < 4) : depth (tagF k c) ≤ 830 := by
    have h := tagSize (k:=k) (by omega) c.succ 0
    rw [tagF,depth_ex,depth_and,DecoderLookup.numberDepth]
    omega
  change Pf Γ (rename (two D c) (orF (tagF 0 1) (orF (tagF 1 1)
    (orF (tagF 2 1) (tagF 3 1))))) 72 at r
  simp only [Line.rename_or,tagF,Line.rename_ex,Line.rename_and,Line.rename_number,
    tagged,Line.rename_num,Line.rename_pair] at r
  have h := S (by
    simp only [DecoderLookup.orDepth]
    have h₀ := sz 0 (by decide)
    have h₁ := sz 1 (by decide)
    have h₂ := sz 2 (by decide)
    have h₃ := sz 3 (by decide)
    omega) (of_decide_eq_true rfl)
  exact pad (ap h r) (by decide)

theorem unary (J : Cancellation) (A : Key Γ U D c b a) {k : Nat}
    (w : k ∈ [4,9,10]) (r : Pf Γ (rename (three D c x) (unaryF k)) 72) :
    Pf Γ .bot (2^225) := by
  rw [unaryEq] at r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at w
  refine pad (openTag (p:=.bot) (e:=2^224+130000) (by omega) r
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f h l v u
  exact misread J (A.map h) (by omega) (by omega) v u

theorem incompatible (J : Cancellation) (A : Key Γ U D c b a) {k : Nat}
    (w : k ∈ [5,6,8]) (r : Pf Γ (rename (Decoder.four D c x y) (binaryF k)) 72) :
    Pf Γ .bot (2^225) := by
  rw [binaryEq] at r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at w
  refine pad (openCode (p:=.bot) (e:=2^224+130000) (by omega) r
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f h l v u t _
  exact misread J (A.map h) (by omega) (by omega) u t

private theorem changeOutput (A : Context Γ U) (eq : Pf Γ (.eq s t) (2^224+8))
    (h : Pf Γ (pairF x y s) 24) : Pf Γ (pairF x y t) (2^224+2000) := by
  have r (z : Fin n) : Pf Γ (.eq z z) (2^224+13) :=
    pad (Order.AtRank.refl (by decide) A.env z) (by decide)
  have a : Order.AtRank.Agree K Γ (three x y s) (three x y t) (2^224+13) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨r _,r _⟩
    · exact ⟨r _,r _⟩
    · exact ⟨pad eq (by decide),Order.AtRank.symm (by decide) A.env eq⟩
  have l := Order.AtRank.congr A.env (pairF 0 1 2) (by rw [size]; decide) _ _ a (by decide)
  rw [Line.rename_pair,Line.rename_pair,size] at l
  exact pad (ap l h) (by decide)

private theorem same (J : Cancellation) (A : Key Γ U D c b a)
    (r : Pf Γ (readImp D c x y) 72) :
    Pf Γ (andF (.eq x b) (.eq y a)) (2^225-32) := by
  rw [readEq] at r
  refine pad (openCode (e:=2^224+5000) (p:=andF (.eq x b) (.eq y a)) (by decide)
    r (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f h l v _ ov iv
  have t := (A.map h).parse
  rw [readEq] at t
  rw [Line.rename_and,rename,rename]
  refine pad (openCode (e:=2^224+4000) (p:=andF (.eq (f x) (f b)) (.eq (f y) (f a)))
    (by decide) t (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Δ' g i w u _ ou iu
  have B := A.ctx.map (Force.comp h i)
  have j := (cancel J B (mapPair i ov) ou).2
  have q := changeOutput B j (mapPair i iv)
  obtain ⟨left,right⟩ := cancel J B q iu
  rw [Line.rename_and,rename,rename]
  exact pad (left.andI right (of_decide_eq_true rfl)) (by decide)

theorem unique (J : Cancellation) (A : Key Γ U D c b a)
    (r : Pf Γ (readImp D c x y) 72) :
    Pf Γ (.eq x b) (2^225) ∧ Pf Γ (.eq y a) (2^225) := by
  have w := same J A r
  exact ⟨pad (w.left (of_decide_eq_true rfl)) (by decide),
    pad (w.right (of_decide_eq_true rfl)) (by decide)⟩

theorem tags (J : Cancellation) : Tags :=
  ⟨fun a h => atom J a h, fun a w h => unary J a w h,
    fun a w h => incompatible J a w h, fun a h => unique J a h⟩

end Q5Bounds.Frontend.SetProof.Row.MP.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagCases
