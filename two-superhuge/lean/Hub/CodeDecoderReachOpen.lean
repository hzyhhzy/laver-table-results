import Hub.CodePathSeparate
import Hub.CodeSetOrderPairs
import Hub.CodeSearchProject
import Hub.CodeDecoderUnpairCut
import Q5Bounds.Q5.Lower.Frontend.CodeTermMulRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen
section



/-! # Arithmetic witness selection at arbitrary internal numbers

Starting from r, first take an upper bound l and next a common
multiple M for that bound. Open the product with quotient one at
M and r, producing d. The arithmetic cancellation law is now
specialized to exactly these four slots. Applying the path
certificate lets us close d, M and l in reverse order. The final
universal introduction takes place inside the set calculus.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Path
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing (Decoder)
open Source.Forcing.Arithmetic.Test (numeralF)
open Source.Forcing.Arithmetic.Test.Definable (Term Formula addr mult marked follows reach pairAt)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}

private def takeBound : HF.Formula 2 := andF (number 0) (bound 1 0)
private def takeCommon : HF.Formula 3 := andF (number 0) (multiple 1 0)
private def takeProduct : HF.Formula 4 := andF (number 0) (output 3 1 0)

def laws : List (HF.Formula 0) := HF.Formula.all (.eq 0 0) :: arithmetic
private def atRoot := number 0 :: laws.map (rename Fin.succ)
private def atBound := takeBound :: atRoot.map (rename Fin.succ)
private def atCommon := takeCommon :: atBound.map (rename Fin.succ)
private def atProduct := takeProduct :: atCommon.map (rename Fin.succ)

private theorem boundMap (f : Fin n → Fin m) (x y : Fin n) :
    rename f (bound x y) = bound (f x) (f y) := by
  rw [bound,Children.renameFormula,SetArithmetic.two_map,bound]

private theorem multipleMap (f : Fin n → Fin m) (x y : Fin n) :
    rename f (multiple x y) = multiple (f x) (f y) := by
  rw [multiple,Children.renameFormula,SetArithmetic.two_map,multiple]

private theorem outputMap (f : Fin n → Fin m) (r M d : Fin n) :
    rename f (output r M d) = output (f r) (f M) (f d) := by
  simp only [output,Line.rename_ex,Line.rename_and,Line.rename_num,
    factor,Line.rename_number,product,Children.renameFormula,Decoder.four_map]
  rfl

private theorem numSize (i : Fin n) : depth (number i) ≤ 100 := by
  have t := depth_rename (fun _ => i) (number (0 : Fin 1))
  rw [Line.rename_number] at t
  exact t.le.trans (by decide +kernel)

private theorem boundSize : depth takeBound ≤ 2100 := by
  have t := depth_rename (two (2 : Fin 4) 3) (bound (1 : Fin 2) 0)
  rw [boundMap] at t
  change depth (bound (3 : Fin 4) 2) = _ at t
  have s := rowSize
  rw [row,depth_and,depth_and,point,depth_and] at s
  have a := numSize (0 : Fin 2)
  rw [takeBound,depth_and,← t]
  omega

private theorem commonSize : depth takeCommon ≤ 2100 := by
  have t := depth_rename (Prepared.shiftSlots 3 1) (multiple (1 : Fin 3) 0)
  rw [multipleMap] at t
  change depth (multiple (2 : Fin 4) 1) = _ at t
  have s := rowSize
  rw [row,depth_and] at s
  have a := numSize (0 : Fin 3)
  rw [takeCommon,depth_and,← t]
  omega

private theorem productSize : depth takeProduct ≤ 2100 := by
  have t := outputSize
  have a := numSize (0 : Fin 4)
  rw [takeProduct,depth_and]
  omega

private theorem openCost (h : depth p ≤ 2100) : price p ≤ cap := by unfold price cap; omega

private theorem instanceAt {u : HF.Formula (n+1)} (q : HF.Formula (n+1))
    (h : D Γ (.all u) d) (b : depth (.all u) ≤ 2200) :
    D (q :: Γ.map (rename Fin.succ)) u (d+2) :=
  push _ (h.fresh.enlarge (max_le le_rfl (by unfold price cap; omega)) le_rfl)

private theorem limitAt : D atRoot (ex takeBound) 3 := by
  have a : D laws limit 0 := ax (.tail _ List.mem_cons_self)
  have sm : depth limit ≤ 2200 := by
    have t := boundSize
    have x := numSize (0 : Fin 1)
    rw [limit,depth,depth,depth_ex]
    unfold takeBound at t
    omega
  exact ap (instanceAt (number 0) a sm) (ax List.mem_cons_self)

private theorem commonAt : D atBound (ex takeCommon) 25 := by
  have a : D laws common 0 := ax (.tail _ (.tail _ List.mem_cons_self))
  have p : D atBound takeBound 0 := ax List.mem_cons_self
  have u : D atRoot (.all (.imp (number 0) (ex takeCommon))) 0 := by
    have b := next (number 0) a
    simp only [common,rename,Line.rename_ex,Line.rename_and,Line.rename_number,multipleMap] at b
    exact b
  have sm : depth (.all (.imp (number (0 : Fin 2)) (ex takeCommon))) ≤ 2200 := by
    have t := commonSize
    have x := numSize (0 : Fin 2)
    rw [depth,depth,depth_ex]
    omega
  exact ap (instanceAt takeBound u sm) (p.left (openCost boundSize))

private theorem productAt : D atCommon (ex takeProduct) 25 := by
  have a : D laws unit 0 := ax (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have t := productSize
  have sm : depth (.all (.imp (number (2 : Fin 3)) (.imp (number 0) (ex takeProduct)))) ≤ 2180 := by
    have x := numSize (2 : Fin 3)
    have y := numSize (0 : Fin 3)
    rw [depth,depth,depth,depth_ex]
    omega
  have u : D atBound (.all (.imp (number 2) (.imp (number 0) (ex takeProduct)))) 2 := by
    let f : Fin 1 → Fin 2 := Fin.succ
    have eq : rename f (.all (.imp (number 1) (.imp (number 0)
        (ex (andF (number 0) (output 2 1 0)))))) =
        .all (.imp (number 2) (.imp (number 0) (ex takeProduct))) := by
      simp only [rename,Line.rename_ex,Line.rename_and,Line.rename_number,outputMap]
      rfl
    have ss : depth unit ≤ 2200 := by
      rw [← eq,depth_rename] at sm
      rw [unit,depth]
      omega
    have b := instanceAt (number 0) a ss
    rw [← eq]
    exact next takeBound b
  have f := instanceAt takeCommon u (sm.trans (by decide))
  have x : D atRoot (number 0) 0 := ax List.mem_cons_self
  have y : D atCommon (number 2) 0 := next takeCommon (next takeBound x)
  have g : D atCommon takeCommon 0 := ax List.mem_cons_self
  exact ap (ap f y) (g.left (openCost commonSize))

private theorem addOne {k : Nat} (a : depth p ≤ 2060) (b : depth q ≤ k)
    (lo : 2060 ≤ k) : depth (p.imp q) ≤ k+1 := by
  rw [depth]
  omega

private theorem cancelSize : depth cancelAt ≤ 2100 := by
  have h := rowSize
  rw [row,depth_and,depth_and,point,depth_and] at h
  have a : depth (bound (3 : Fin 4) 2) ≤ 2060 := by omega
  have b : depth (multiple (2 : Fin 4) 1) ≤ 2060 := by omega
  have num (i : Fin 4) : depth (number i) ≤ 2060 := (numSize i).trans (by decide)
  have t := addOne outputSize uniqueSize (by decide)
  have u := addOne a (addOne b t (by decide)) (by decide)
  have v := addOne (num 1) (addOne (num 0) u (by decide)) (by decide)
  exact (addOne (num 3) (addOne (num 2) v (by decide)) (by decide)).trans (by decide)

private theorem four {u : HF.Formula 4}
    (t : D laws (.all (.all (.all (.all u)))) 0) (s : depth u ≤ 2100) :
    D atProduct u 8 := by
  have a := instanceAt (number 0) t (by simp only [depth]; omega)
  have b := instanceAt takeBound a (by simp only [depth]; omega)
  have c := instanceAt takeCommon b (by simp only [depth]; omega)
  exact instanceAt takeProduct c (by simp only [depth]; omega)

private theorem here : D atProduct row 512 := by
  have f : D laws (.all (.eq 0 0)) 0 := ax List.mem_cons_self
  have r : D atRoot (number 0) 0 := ax List.mem_cons_self
  have l : D atBound takeBound 0 := ax List.mem_cons_self
  have m : D atCommon takeCommon 0 := ax List.mem_cons_self
  have v : D atProduct takeProduct 0 := ax List.mem_cons_self
  have c : D laws cancel 0 :=
    ax (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have a := openCost boundSize
  have b := openCost commonSize
  have g := openCost productSize
  have ba := next takeProduct (next takeCommon (l.right a))
  have mu := next takeProduct (m.right b)
  rw [boundMap,boundMap] at ba
  rw [multipleMap] at mu
  exact certificate (next takeProduct (next takeCommon (next takeBound (next (number 0) f))))
    (four c cancelSize)
    (pad (next takeProduct (next takeCommon (next takeBound r))) (by decide))
    (pad (next takeProduct (next takeCommon (l.left a))) (by decide))
    (pad (next takeProduct (m.left b)) (by decide)) (pad (v.left g) (by decide))
    (pad ba (by decide)) (pad mu (by decide)) (pad (v.right g) (by decide))

private theorem pack {f u : HF.Formula (n+1)}
    (s : depth (andF (number 0) f) ≤ 2100)
    (h : D Γ (guard f) d) (g : D (andF (number 0) f :: Γ.map (rename Fin.succ)) u e)
    (t : depth u ≤ 2300) : D Γ (guard u) (max d (max 24 e+36)+48) := by
  have a : D (andF (number 0) f :: Γ.map (rename Fin.succ)) (andF (number 0) f) 0 :=
    ax List.mem_cons_self
  have b := a.left (openCost s)
  have x := numSize (0 : Fin (n+1))
  have c : price (andF (number 0) u) ≤ cap := by rw [price,depth_and]; unfold cap; omega
  have v : price (guard u)+64 ≤ cap := by rw [price,guard,depth_ex,depth_and]; unfold cap; omega
  have w : price (guard f)+64 ≤ cap := by rw [price,guard,depth_ex]; unfold cap; omega
  exact h.exE ((b.andI g c).exFresh ((Nat.le_add_right ..).trans v)) w v

private theorem guarded {u : HF.Formula (n+1)} {k : Nat}
    (t : depth u ≤ k) (a : 100 ≤ k) : depth (guard u) ≤ k+10 := by
  have b := numSize (0 : Fin (n+1))
  rw [guard,depth_ex,depth_and]
  omega

private theorem abstractRoot {u : HF.Formula 1}
    (t : D atRoot u 764) (a : depth u ≤ 2300) : D laws (.all (.imp (number 0) u)) 770 := by
  have b := numSize (0 : Fin 1)
  apply t.impI.allI.enlarge _ le_rfl
  simp only [price,depth,cap]
  omega

theorem assemble : D laws reflexive 770 := by
  have t := guarded rowSize (by decide)
  have v := guarded t (by decide)
  have w := guarded v (by decide)
  have a : D atCommon (guard row) 596 :=
    pack (f:=output 3 1 0) productSize productAt here (rowSize.trans (by decide))
  have b : D atBound (guard (guard row)) 680 :=
    pack (f:=multiple 1 0) commonSize commonAt a (t.trans (by decide))
  have c : D atRoot (guard (guard (guard row))) 764 :=
    pack (f:=bound 1 0) boundSize limitAt b (v.trans (by decide))
  rw [exactReach]
  exact abstractRoot c (w.trans (by decide))

/-- Proving the four arithmetic facts in the current context suffices.
The parser already has equality reflexivity. -/
theorem fromProofs {Λ : List (HF.Formula 1)}
    (h : ∀ u ∈ arithmetic, D (Prepared.inputs Λ) (rename Fin.elim0 u) d) :
    D (Prepared.inputs Λ) (rename Fin.elim0 reflexive) (d+770) := by
  apply assemble.supply le_rfl
  intro u hu
  rcases List.mem_cons.mp hu with rfl | i
  · exact pad (ax (.tail _ List.mem_cons_self)) (Nat.zero_le _)
  · exact h _ i

theorem closed {Λ : List (HF.Formula 1)}
    (h : ∀ u ∈ arithmetic, rename Fin.elim0 u ∈ Λ) :
    Closed (Prepared.inputs Λ) reflexive :=
  pad (fromProofs (Λ:=Λ) (d:=0) (fun u i => ax (.tail _ (.tail _ (h u i))))) (by decide)

theorem parseFromArithmetic {Λ : List (HF.Formula 1)}
    (h : ∀ u ∈ arithmetic, D (Prepared.inputs Λ) (rename Fin.elim0 u) (2^243))
    (split : Closed (Prepared.inputs Λ) unpair)
    (zero : Closed (Prepared.inputs Λ) origin) :
    D (Prepared.inputs Λ) (Prepared.telescope 1 3 Prepared.parsed) Prepared.stageCost :=
  parse split (pad (fromProofs h) (by decide)) zero

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Path
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderParseSetup
section





/-! # Common premises of the parser

The Separation formula for the pair code has depth 153 before closing.
It is an instance of the same scheme used for paths. The ground instance
and the corresponding premise in the inner parser are kept separate. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower LaverWA0
open DecoderArithmetic
variable {Ω : List (HF.Formula 1)}

theorem Background.unpairSeparation (b : Background Ω) :
    Background (closedAtInput Unpair.separation :: Ω) := by
  have small : GraphKit.depth Unpair.predicate ≤ 1000 :=
    (Unpair.hitDepth 0).le.trans (by decide)
  exact b.consClosed (p:=Unpair.separation)
    (PathSeparate.sepAtSetup (n:=4) Unpair.predicate (by decide) small)
    (by decide) (by decide)

namespace DecoderArithmetic

/-- Arithmetic sufficient for the first decoder stage. All five deductions
    concern the model's numbers. No external enumeration is used. -/
theorem parseFromFive {Λ : List (HF.Formula 1)}
    (eqs : Order.Equality Λ)
    (ext : closedAtInput (PureZFCore.sentence .extensionality) ∈ Λ)
    (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Λ)
    (seed : closedAtInput NumberSetup.seed ∈ Λ)
    (sep : closedAtInput Unpair.separation ∈ Λ)
    (step : AddSeed.Pf Λ (closedAtInput Unpair.nextF) (2^224))
    (laws : ∀ u ∈ Path.arithmetic, D (Prepared.inputs Λ) (closedAtInput u) (2^243)) :
    D (Prepared.inputs Λ) (Prepared.telescope 1 3 Prepared.parsed) Prepared.stageCost := by
  have e : AddSeed.Env Λ := ⟨⟨eqs.refl,eqs.symm,eqs.trans,eqs.mem⟩,ext,pair⟩
  exact Path.parseFromArithmetic laws (Unpair.forParser e seed sep step)
    (originOfLaws eqs ext pair seed)

end DecoderArithmetic
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderParseSetup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitLimit
section



/-! # Address choices and a strict bound for the decoder

Open one empty number and three successive numerical pairs. The
trace retains the individual graph rows, so it works with either
slot map used by the path formulas. A successor witnesses the strict
address bound by self-membership of the predecessor. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num
  Line.rename_plus Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open AddAdvance (induct)
open Iteration (starts closed existsNext zeroMem stepMem)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z i j X B u v w : Fin n} {P : HF.Formula 2}

open Source.Forcing.Arithmetic.Test.Definable (addr Formula Term)
open Source.Forcing (Decoder)


variable {r c o M : Fin n}

def Address (Γ : List (HF.Formula n)) (r o c : Fin n) : Prop :=
  Pf Γ (empty o) 24 ∧ Pf Γ (number o) 24 ∧ Pf Γ (number c) 24 ∧
  ∃ a b, Pf Γ (rel pair o o a) 24 ∧ Pf Γ (rel pair r a b) 24 ∧ Pf Γ (rel pair o b c) 24

theorem Address.map (a : Address Γ r o c) (i : Force.extend f Γ Δ) :
    Address Δ (f r) (f o) (f c) := by
  obtain ⟨e,no,nc,u,v,g,h,t⟩ := a
  exact ⟨carry i e,num i no,num i nc,f u,f v,relMap i g,relMap i h,relMap i t⟩

theorem Address.trace {l : Nat} (ρ : Fin l → Fin n) (i : Fin l)
    (a : Address Γ (ρ i) o c) (E : Env Γ) :
    Trace Γ ρ K 512 (addr i) c := by
  obtain ⟨e,_,_,u,v,g,h,t⟩ := a
  rw [asPair] at g h t
  have z : Trace Γ ρ K 512 (.lit 0) o := .lit 0 (by rw [numeralF]; exact pad e (by decide))
  have x : Trace Γ ρ K 512 (.var i) (ρ i) := .var i (pad (E.refl _) (by decide))
  exact .pair z (.pair x (.pair z z (pad g (by decide))) (pad h (by decide))) (pad t (by decide))

theorem Data.address (a : Data Γ) (nr : Pf Γ (number r) 512)
    (small : depth p ≤ 4000)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ {o c : Fin m}, Address Δ (f r) o c → Pf Δ (rename f p) 4096) :
    Pf Γ p 4288 := by
  apply pickZero (e:=4240) a small
  intro m Δ f i o no e
  have t := (a.map i).pairAt (pad no (by decide)) (pad no (by decide))
  apply pick (e:=4192) pairSize t (by rw [depth_rename]; exact small)
  intro k Θ g j x nx q
  have ij := Force.comp i j
  have u := (a.map ij).pairAt (num ij nr) (pad nx (by decide))
  apply pick (e:=4144) pairSize u (by simp only [depth_rename]; exact small)
  intro l Λ h b y ny w
  have jb := Force.comp j b
  have v := (a.map (Force.comp i jb)).pairAt (pad (num jb no) (by decide)) (pad ny (by decide))
  apply pick (e:=4096) pairSize v (by simp only [depth_rename]; exact small)
  intro m' Ξ t s c nc z
  have js := Force.comp jb s
  have em := carry js e
  have oz := num js no
  have base := relMap (Force.comp b s) q
  have mid := relMap s w
  have addr : Address Ξ (t (h (g (f r)))) (t (h (g o))) c :=
    ⟨em,oz,nc,t (h x),t y,base,mid,z⟩
  simp only [Line.rename_comp]
  have ik := Force.comp i js
  have goal := use ik addr
  exact goal

def boundAt (r : Fin n) := ex (andF (number 0) (Path.bound r.succ 0))

theorem renBoundAt (f : Fin n → Fin m) (r : Fin n) :
    rename f (boundAt r) = boundAt (f r) := by
  rw [boundAt,Line.rename_ex,Line.rename_and,Line.rename_number,Path.boundMap,boundAt]
  rfl

theorem boundAtSize (r : Fin n) : depth (boundAt r) ≤ 2200 := by
  have t := depth_rename (fun _ => r) (boundAt (0 : Fin 1))
  rw [renBoundAt] at t
  apply t.le.trans
  have a := Path.boundSize
  change depth (ex Path.takeBound) ≤ 2200
  rw [depth_ex]
  omega

private theorem boundWitness (E : Env Γ) (b : Address Γ r o c)
    (nz : Pf Γ (number z) 24) (s : Pf Γ (successor c z) 24) :
    Pf Γ (boundAt r) 836 := by
  let ρ := two r z
  have x := Address.trace ρ 0 b E
  have y : Trace Γ ρ K 512 (.var 1) z := .var 1 (pad (E.refl z) (by decide))
  have t : Build Γ (Path.bound r z) K 800 :=
    x.less y (AddAdvance.selfMember E (pad s (by decide)))
  have u : Build Γ (boundAt r) K 836 := by
    apply Build.one (d:=824) z
    rw [Line.rename_and,Line.rename_number,Path.boundMap]
    exact (done nz).and t
  exact u (fit ((boundAtSize r).trans (by decide)))

theorem Data.bound (a : Data Γ) (nr : Pf Γ (number r) 512) :
    Pf Γ (boundAt r) 4288 := by
  apply a.address nr ((boundAtSize r).trans (by decide))
  intro m Δ f i o c b
  rw [renBoundAt]
  apply pickSucc (e:=4048) (a.map i) (pad b.2.2.1 (by decide))
    ((boundAtSize _).trans (by decide))
  intro k Λ g t v nv s
  rw [renBoundAt]
  exact pad (boundWitness ((a.map i).map t).basis.env (b.map t) nv s) (by decide)

theorem Data.limit (a : Data Γ) : Pf Γ (Order.closed n Path.limit) 4294 := by
  let p := number (0 : Fin (n+1))
  have b := (a.map (bind Γ p)).bound (r:=0) (get List.mem_cons_self)
  change Pf Γ (rename Fin.elim0 (.all (.imp (number 0) (boundAt 0)))) 4294
  rw [rename,rename,Line.rename_number,renBoundAt]
  apply b.impI.allI.enlarge _ le_rfl
  have s := boundAtSize (0 : Fin (n+1))
  change max (max K (price (p.imp (boundAt 0)))) (price (.all (p.imp (boundAt 0)))) ≤ K
  simp only [p,price,depth,AddAdvance.numDepth,K,GroundMatrix.Terms.Addition.cap]
  omega

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitLimit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnit
section


/-! # The path modulus times one has a numerical output

Use the same empty slot as in the address. A successor gives the
quotient one. Take the successor of the address, multiply by M,
take a successor again and multiply by the quotient. The final
product output itself is the witness for d. This argument requires
totality and never uses uniqueness of either arithmetic graph. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num
  Line.rename_plus Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open AddAdvance (induct)
open Iteration (starts closed existsNext zeroMem stepMem)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z i j X B u v w : Fin n} {P : HF.Formula 2}

open Source.Forcing.Arithmetic.Test.Definable (addr Formula Term)
open Source.Forcing (Decoder)


variable {r c o M t a b : Fin n}

def result (r M : Fin n) := ex (andF (number 0) (Path.output r.succ M.succ 0))

theorem renResult (f : Fin n → Fin m) (r M : Fin n) :
    rename f (result r M) = result (f r) (f M) := by
  rw [result,Line.rename_ex,Line.rename_and,Line.rename_number,Path.outputMap,result]
  rfl

theorem outputSize (r M z : Fin n) : depth (Path.output r M z) ≤ 2060 := by
  have h := depth_rename (Decoder.four z M z r) (Path.output 3 1 0)
  rw [Path.outputMap] at h
  exact h.le.trans Path.outputSize

theorem resultSize (r M : Fin n) : depth (result r M) ≤ 2200 := by
  have h := outputSize r.succ M.succ 0
  rw [result,depth_ex,depth_and,AddAdvance.numDepth]
  omega

private theorem short (r M : Fin n) : depth (result r M) ≤ 4000 :=
  (resultSize r M).trans (by decide)

private theorem equation (E : Env Γ) (B : Address Γ r o c)
    (cs : Pf Γ (successor c a) 24)
    (mul : Pf Γ (rel symbols.mul M a b) 24)
    (ms : Pf Γ (successor b t) 24)
    (out : Pf Γ (rel symbols.mul t y z) 24) :
    Build Γ (Path.product y r M z) K 980 := by
  let ρ := Decoder.four y r M z
  have address := Address.trace ρ 1 B E
  have scale : Trace Γ ρ K 512 (.var 2) M := .var 2 (pad (E.refl M) (by decide))
  have quotient : Trace Γ ρ K 512 (.var 0) y := .var 0 (pad (E.refl y) (by decide))
  have answer : Trace Γ ρ K 512 (.var 3) z := .var 3 (pad (E.refl z) (by decide))
  have x : Trace Γ ρ K 512 (.succ (addr 1)) a := .succ address (pad cs (by decide))
  have v : Trace Γ ρ K 512 (.mul (.var 2) (.succ (addr 1))) b := .mul scale x (pad mul (by decide))
  have w : Trace Γ ρ K 512 (.succ (.mul (.var 2) (.succ (addr 1)))) t :=
    .succ v (pad ms (by decide))
  have l : Trace Γ ρ K 512 (.mul (.succ (.mul (.var 2) (.succ (addr 1)))) (.var 0)) z :=
    .mul w quotient (pad out (by decide))
  exact l.equal answer

private theorem witness (E : Env Γ) (B : Address Γ r o c)
    (one : Pf Γ (successor o y) 24) (ny : Pf Γ (number y) 24)
    (cs : Pf Γ (successor c a) 24) (mul : Pf Γ (rel symbols.mul M a b) 24)
    (ms : Pf Γ (successor b t) 24) (nz : Pf Γ (number z) 24)
    (out : Pf Γ (rel symbols.mul t y z) 24) : Pf Γ (result r M) 1076 := by
  have lit : Pf Γ (numeralF y 1) 60 := by
    rw [numeralF,numeralF]
    exact Deriv.exI o (B.1.andI one (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have eq := equation E B cs mul ms out
  have hit : Build Γ (Path.output r M z) K 1040 := by
    apply Build.one (d:=1028) y
    rw [Line.rename_and,Line.rename_num,Path.factor,Line.rename_and,Line.rename_number,
      Path.product,Children.renameFormula,Decoder.four_map]
    exact (done lit).and ((done ny).and eq)
  have give : Build Γ (result r M) K 1076 := by
    apply Build.one (d:=1064) z
    rw [Line.rename_and,Line.rename_number,Path.outputMap]
    exact (done nz).and hit
  exact give (fit (short r M))

private theorem modulus (A : Data Γ) (B : Address Γ r o c) (nM : Pf Γ (number M) 512) :
    Pf Γ (result r M) 4096 := by
  apply pickSucc (e:=4048) A (pad B.2.1 (by decide)) (short _ _)
  intro m Δ f i y ny one
  rw [renResult]
  apply pickSucc (e:=4000) (A.map i) (pad (num i B.2.2.1) (by decide)) (short _ _)
  intro l Θ g j v nv cs
  rw [renResult]
  have ij := Force.comp i j
  have a := (A.map ij).mulAt (num ij nM) (pad nv (by decide))
  apply pick (e:=3952) mulSize a (short _ _)
  intro k Λ h u b nb mul
  rw [renResult]
  have k₀ := Force.comp ij u
  apply pickSucc (e:=3904) (A.map k₀) (pad nb (by decide)) (short _ _)
  intro q Ξ t s z nz ms
  rw [renResult]
  have k₁ := Force.comp k₀ s
  have j₁ := Force.comp (Force.comp j u) s
  have p := (A.map k₁).mulAt (pad nz (by decide)) (pad (num j₁ ny) (by decide))
  apply pick (e:=3856) mulSize p (short _ _)
  intro w Φ l' e d nd out
  rw [renResult]
  have k₂ := Force.comp k₁ e
  have j₂ := Force.comp j₁ e
  have u₂ := Force.comp (Force.comp u s) e
  have s₂ := Force.comp s e
  have co := succMap j₂ one
  have cn := num j₂ ny
  have cc := succMap u₂ cs
  have cm := relMap s₂ mul
  have cz := succMap e ms
  have hit := witness (A.map k₂).basis.env (B.map k₂) co cn cc cm cz nd out
  exact pad hit (by decide)

theorem Data.give (A : Data Γ) (nr : Pf Γ (number r) 512) (nM : Pf Γ (number M) 512) :
    Pf Γ (result r M) 4288 := by
  apply A.address nr (short _ _)
  intro m Δ f i o c B
  rw [renResult]
  exact modulus (A.map i) B (num i nM)

theorem Data.unit (A : Data Γ) : Pf Γ (Order.closed n Path.unit) 4300 := by
  let p := number (1 : Fin (n+2))
  let q := number (0 : Fin (n+2))
  let Ξ := q :: p :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have ext : Force.extend (Fin.succ ∘ Fin.succ) Γ Ξ := by
    intro u hu
    rw [← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem hu)))
  have b := (A.map ext).give (r:=1) (M:=0) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  change Pf Γ (rename Fin.elim0 (.all (.all (.imp (number 1) (.imp (number 0)
    (result 1 0)))))) 4300
  rw [rename,rename,rename,Line.rename_number,rename,Line.rename_number,renResult]
  apply b.impI.impI.allI.allI.enlarge _ le_rfl
  have s := resultSize (1 : Fin (n+2)) 0
  simp only [p,q,price,depth,AddAdvance.numDepth,K,GroundMatrix.Terms.Addition.cap]
  omega

theorem parseFromThree {Λ : List (HF.Formula 1)} (A : Data Λ)
    (sep : closedAtInput Unpair.separation ∈ Λ)
    (step : Pf Λ (closedAtInput Unpair.nextF) (2^224))
    (common : D (Prepared.inputs Λ) (closedAtInput Path.common) (2^243))
    (cancel : D (Prepared.inputs Λ) (closedAtInput Path.cancel) (2^243)) :
    D (Prepared.inputs Λ) (Prepared.telescope 1 3 Prepared.parsed) Prepared.stageCost := by
  have inc : ∀ u ∈ Λ, u ∈ Prepared.inputs Λ := fun _ h => .tail _ (.tail _ h)
  have facts : ∀ u ∈ Path.arithmetic, D (Prepared.inputs Λ) (rename Fin.elim0 u) (2^243) := by
    intro u h
    simp only [Path.arithmetic,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact (A.limit.weaken inc).enlarge (by decide) (by decide)
    · exact common
    · exact (A.unit.weaken inc).enlarge (by decide) (by decide)
    exact cancel
  exact Path.parseFromArithmetic facts (Unpair.forParser A.basis.env A.seed sep step)
    (((zero A).weaken inc).enlarge (by decide) (by decide))

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitSetup
section


/-! # Obtaining the parser arithmetic premises at ground setup

Adjoin three fixed Separation instances, including the one for the
pair decomposition, and the two fixed set laws for updating graphs.
Setup supplies the remaining equality, pairing, extensionality and
number seed axioms. The arbitrary inner theory still requires its
own copies of these laws. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open AddSeed (Pf)

variable {Ω : List (HF.Formula 1)}

def extras (Ω : List (HF.Formula 1)) :=
  closedAtInput Unpair.separation ::
  closedAtInput (sep (pred symbols.add)) ::
  closedAtInput (sep (pred symbols.mul)) ::
  closedAtInput AddAdvance.noCycle ::
  closedAtInput AddAdvance.patchF :: Ω

theorem setupSeparationFor {F : HF.Formula 3} (s : depth F ≤ 200) (b : Background Ω) :
    Background (closedAtInput (sep (pred F)) :: Ω) := by
  have small : depth (test (pred F) (1 : Fin 5) 0) ≤ 1000 := by
    rw [testValue]
    exact (valueSize s _ _).trans (by decide)
  exact b.consClosed (p:=sep (pred F))
    (PathSeparate.sepAtSetup (n:=4) (test (pred F) (1 : Fin 5) 0) (by decide) small)
    (by decide) (by decide)

theorem provided (b : Background Ω) : Background (extras Ω) := by
  have a := b.consClosed (p:=AddAdvance.patchF)
    (Patch.update Patch.separation) (by decide) (by decide)
  have c := a.consClosed (p:=AddAdvance.noCycle)
    AddAdvance.Cycle.asymmetry (by decide) (by decide)
  exact (setupSeparationFor addSize (setupSeparationFor mulSize c)).unpairSeparation

theorem ofExtras {Λ : List (HF.Formula 1)} (i : ∀ u ∈ extras Ω, u ∈ Λ) :
    Data (setupTheory Λ) := by
  have a := (orderInputs Λ).equality
  have E : AddSeed.Env (setupTheory Λ) :=
    ⟨⟨a.refl,a.symm,a.trans,a.mem⟩,setupExt Λ,inputPairing _⟩
  have k {u : HF.Formula 1} (h : u ∈ extras Ω) : u ∈ setupTheory Λ := setupKept (i _ h)
  exact ⟨⟨E,k (.tail _ (.tail _ (.tail _ List.mem_cons_self))),
      k (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))⟩,
    inductionKept (.tail _ (numberSeed _)),k (.tail _ List.mem_cons_self),
    k (.tail _ (.tail _ List.mem_cons_self))⟩

theorem atSetup (Ω : List (HF.Formula 1)) :
    Data (setupTheory (extras Ω)) :=
  ofExtras (Ω:=Ω) (fun _ h => h)

theorem parseAtSetup (Ω : List (HF.Formula 1))
    (step : Pf (setupTheory (extras Ω)) (closedAtInput Unpair.nextF) (2^224))
    (common : D (Prepared.inputs (setupTheory (extras Ω))) (closedAtInput Path.common) (2^243))
    (cancel : D (Prepared.inputs (setupTheory (extras Ω))) (closedAtInput Path.cancel) (2^243)) :
    D (Prepared.inputs (setupTheory (extras Ω))) (Prepared.telescope 1 3 Prepared.parsed)
      Prepared.stageCost :=
  parseFromThree (atSetup Ω) (setupKept List.mem_cons_self) step common cancel

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitSetup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderNextOrder
section


/-! # The two order facts for unpairing a successor

Each comparison uses one predicate with one fixed parameter.
The induction step may concern an arbitrary member of the original
inductive set. Only the final index needs a number proof. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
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
    {x y z w a b i j t u : Fin n}

def before (a i : Fin n) := orF (.mem a i) (.eq a i)
def after (a i : Fin n) := HF.Formula.all (.imp (successor 0 a.succ)
  (.imp (.mem 0 i.succ) (before a.succ i.succ)))

structure Comparisons (Γ : List (HF.Formula n)) : Prop where
  empty : Order.closed n (Values.sep (before 1 0)) ∈ Γ
  step : Order.closed n (Values.sep (after 1 0)) ∈ Γ

theorem Comparisons.map (h : Comparisons Γ) (v : Force.extend f Γ Δ) : Comparisons Δ :=
  ⟨closedMap v h.empty,closedMap v h.step⟩

theorem shiftSucc (E : Env Γ) (e : Pf Γ (.eq x y) 512) (s : Pf Γ (successor x a) 24) :
    Pf Γ (successor y a) 1100 := by
  have h : AddAdvance.Agree Γ (two x a) (two y a) 520 := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · exact ⟨pad e (by decide),pad (E.symm e) (by decide)⟩
    exact ⟨pad (E.refl a) (by decide),pad (E.refl a) (by decide)⟩
  have t := congrFull E (successor 0 1) (by decide +kernel) _ _ h (by decide)
  exact pad (ap t s) (by decide +kernel)

private theorem beforeStart (E : Env Γ) (ea : Pf Γ (empty a) 24) (ei : Pf Γ (empty i) 24) :
    Pf Γ (before a i) 320 :=
  pad (right (p:=.mem a i) (E.emptyEq ea ei) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

private theorem beforeStep (s : Pf Γ (successor i j) 24) (h : Pf Γ (before a i) 51) :
    Pf Γ (before a j) 320 := by
  have m := ap (successorTest (pad s (by decide)) a).2 h
  exact pad (left (q:=.eq a j) m (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

theorem emptyBelow (A : Data Γ) (C : Comparisons Γ) (ea : Pf Γ (empty a) 24)
    (nx : Pf Γ (number x) 512) (s : Pf Γ (successor x b) 24) : Pf Γ (.mem a b) 1017 := by
  have c : Values.Cases Γ (before 1 0) a 320 := by
    refine ⟨by decide +kernel,?_,?_⟩
    · intro m Δ f k i e
      exact beforeStart (A.map k).basis.env (carry k ea) e
    intro m Δ f k i j t h
    exact beforeStep (a:=f a) t h
  exact ap (successorTest (pad s (by decide)) a).2 (c.induct A.seed C.empty nx)

private theorem afterBase (ei : Pf Γ (empty i) 24) (a : Fin n) : Pf Γ (after a i) 2048 := by
  let p := successor (0 : Fin (n+1)) a.succ
  have h : Pf (p :: Γ.map (rename Fin.succ)) (.imp (.mem 0 i.succ) .bot) 26 :=
    extra _ (ei.fresh.enlarge (of_decide_eq_true rfl) le_rfl)
  let q := before a.succ i.succ
  have t := extra (q.imp .bot) (extra (.mem 0 i.succ) h)
  have u := ap t (extra _ (get (d:=0) List.mem_cons_self))
  exact u.impI.classical.impI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem afterAt (h : Pf Γ (after a i) 51) (s : Pf Γ (successor x a) 24)
    (t : Pf Γ (.mem x i) 0) : Pf Γ (before a i) 55 := by
  have u : Pf Γ (.imp (successor x a) (.imp (.mem x i) (before a i))) 53 :=
    (h.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap (ap u s) t

private theorem afterMove (E : Env Γ) (h : Pf Γ (after a i) 51)
    (s : Pf Γ (successor i j) 24) (t : Pf Γ (successor x a) 24)
    (l : Pf Γ (.mem x j) 0) : Pf Γ (before a j) 2000 := by
  have alt := ap (successorTest (pad s (by decide)) x).1 l
  have u := afterAt (extra (.mem x i) h) (extra _ t) (get List.mem_cons_self)
  have r := ap (extra (.mem x i) (successorTest (pad s (by decide)) a).2) u
  have f := left (q:=.eq a j) r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  let p := HF.Formula.eq x i
  have v := shiftSucc (y:=i) (E.push p) (get List.mem_cons_self) (extra _ t)
  have k := sameSucc ((E.push p).push (successor i a)) (get List.mem_cons_self)
    (extra _ (extra _ s))
  have b := right (p:=.mem a j) (k.inlineProof v) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (AddAdvance.choose alt f b (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

private theorem afterStep (E : Env Γ) (h : Pf Γ (after a i) 51) (s : Pf Γ (successor i j) 24) :
    Pf Γ (after a j) 2048 := by
  let p := successor (0 : Fin (n+1)) a.succ
  let q := HF.Formula.mem 0 j.succ
  have u := afterMove (x:=0) (a:=a.succ) (i:=i.succ) (j:=j.succ) ((E.next p).push q)
    (extra _ (AddSeed.raise p h)) (extra _ (AddSeed.raise p s))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact u.impI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem successorBelow (A : Data Γ) (C : Comparisons Γ) (s : Pf Γ (successor x a) 24)
    (ny : Pf Γ (number y) 512) (l : Pf Γ (.mem x y) 24) : Pf Γ (before a y) 2748 := by
  have c : Values.Cases Γ (after 1 0) a 2048 := by
    refine ⟨by decide +kernel,?_,?_⟩
    · intro m Δ f k i e
      exact afterBase e (f a)
    intro m Δ f k i j t h
    exact afterStep (a:=f a) (A.map k).basis.env h t
  have b : Pf Γ (after a y) 2744 := c.induct A.seed C.step ny
  have u : Pf Γ (.imp (successor x a) (.imp (.mem x y) (before a y))) 2746 :=
    (b.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap (ap u s) l

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderNextOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderNextRows
section


/-! # Specializations of the arithmetic graph rules for an adjacent index

Only the left successor equation for multiplication remains a separate
arithmetic input. It is quantified over arbitrary internal numbers
through the number guards already contained in the graphs. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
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
    {x y z w a b i j t u : Fin n}

open private plusDepth prodDepth from Hub.CodeAddSeedMul

theorem plusMap (k : Force.extend f Γ Δ) (h : Pf Γ (plus x y z) d) :
    Pf Δ (plus (f x) (f y) (f z)) d := by
  have v := carry k h
  rw [Line.rename_plus] at v
  exact v

theorem prodMap (k : Force.extend f Γ Δ) (h : Pf Γ (prodF x y z) d) :
    Pf Δ (prodF (f x) (f y) (f z)) d := by
  have v := carry k h
  rw [Line.rename_prod] at v
  exact v

theorem plusNumber (h : Pf Γ (plus x y z) d) : Pf Γ (number z) (d+72) := by
  change Pf Γ (AddAdvance.graph x y z) d at h
  have r := h.right (show price (AddAdvance.graph x y z) ≤ K by rw [price,AddAdvance.graphDepth]; decide)
  have t := r.right (by simp only [price,depth_and,AddAdvance.numDepth,AddAdvance.runDepth]; decide)
  exact t.left (by rw [price,depth_and,AddAdvance.numDepth,AddAdvance.runDepth]; decide)

theorem sumZero (E : Env Γ) (nx : Pf Γ (number x) 4096) (b : Pf Γ (empty i) 24) :
    Pf Γ (plus x i x) 4098 := by
  have t := seedLaw E AddSeed.add.initial
  have a := Deriv.specialiseBlock (n:=0) (m:=2) (ρ:=Fin.elim0)
    (p:=.imp (number 1) (.imp (empty 0) (plus 1 0 1)))
    t (two i x) (fun j => j.elim0) (by decide +kernel)
  rw [rename,Line.rename_number,rename,Line.rename_plus] at a
  exact ap (ap a nx) b

theorem advanceSum {v : Fin n} (A : Data Γ) (g : Pf Γ (plus x i z) 96)
    (s : Pf Γ (successor i j) 24) (w : Pf Γ (successor z v) 24) :
    Pf Γ (plus x j v) 1320 := by
  let t := AddAdvance.graph x i z
  have b := (A.basis.push t).sum (x:=x) (y:=i) (c:=z) (v:=j) (w:=v)
    (get List.mem_cons_self) (extra _ s) (extra _ w)
  exact b.inlineProof g

theorem shiftPlus (E : Env Γ) (e : Pf Γ (.eq a b) 512) (s : Pf Γ (plus x a z) 1320) :
    Pf Γ (plus x b z) 1510 := by
  have h : AddAdvance.Agree Γ (three x a z) (three x b z) 520 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad (E.refl x) (by decide),pad (E.refl x) (by decide)⟩
    · exact ⟨pad e (by decide),pad (E.symm e) (by decide)⟩
    exact ⟨pad (E.refl z) (by decide),pad (E.refl z) (by decide)⟩
  have t := congrFull E (plus 0 1 2) (by rw [plusDepth]; decide) _ _ h (by decide)
  rw [Line.rename_plus,Line.rename_plus,plusDepth] at t
  exact pad (ap t s) (by decide)

def mulLeftAt : HF.Formula 5 :=
  .imp (successor 4 3) (.imp (prodF 4 2 1) (.imp (plus 1 2 0) (prodF 3 2 0)))

def mulLeft : HF.Formula 0 := Atoms.Equation.closeFive mulLeftAt

def Left (Γ : List (HF.Formula n)) := Pf Γ (Order.closed n mulLeft) (2^218)

theorem Left.map (a : Left Γ) (k : Force.extend f Γ Δ) : Left Δ := by
  have g := carry k a
  rw [Order.closed,Line.rename_comp,show f ∘ Fin.elim0 = Fin.elim0 from
    funext fun j => j.elim0] at g
  exact g

theorem Left.atRow (a : Left Γ) (s : Pf Γ (successor x b) 1100)
    (m : Pf Γ (prodF x y t) 96) (h : Pf Γ (plus t y u) 96) :
    Pf Γ (prodF b y u) (2^218+13) := by
  let σ : Fin 5 → Fin n := Fin.cases u (Fin.cases t (three y b x))
  have l := Deriv.specialiseBlock (n:=0) (m:=5) (ρ:=Fin.elim0)
    (p:=mulLeftAt) (d:=2^218)
    a σ (fun j => j.elim0) (by
      simp only [mulLeftAt,price,depth,plusDepth,prodDepth,AddAdvance.succDepth]
      decide)
  simp only [mulLeftAt,rename,Line.rename_plus,Line.rename_prod] at l
  exact ap (ap (ap l s) m) h

theorem advanceProduct (A : Data Γ)
    (g : Pf Γ (prodF b x u) (2^218+13))
    (s : Pf Γ (successor x b) 1100) (h : Pf Γ (plus u b w) 1320) :
    Pf Γ (prodF b b w) (2^218+4081) := by
  let p := MulAdvance.product b x u
  let q := AddAdvance.graph u b w
  let r := successor x b
  have a := MulAdvance.nextProduct (x:=b) (y:=x) (c:=u) (v:=b) (w:=w)
    (((A.basis.push p).push q).push r) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  exact ((a.inlineProof (extra _ (extra _ s))).inlineProof (extra _ h)).inlineProof g

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderNextRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderNextBranches
section


/-! # Advancing an exhibited pair by one

Continue along the same branch when the incremented argument passes
the branch test. At the lower boundary use the old square with a
fresh empty second argument. At the upper boundary form the new
square by the two successor rules for multiplication. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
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
    {x y z w a b i j t u : Fin n}

theorem splitAt {r : HF.Formula n} {k : Nat} (t : Pf Γ (orF p q) k)
    (a : Pf (p :: Γ) r d) (b : Pf (q :: Γ) r e)
    (hp : depth p ≤ 200) (hq : depth q ≤ 200) (hr : depth r ≤ 200) :
    Pf Γ r (max k (max d e)+24) := by
  let neg := r.imp .bot
  have h : Pf (neg :: Γ) neg 0 := get List.mem_cons_self
  have u : Pf (p :: neg :: Γ) r d := a.weaken (by
    intro v i
    rcases List.mem_cons.mp i with rfl | j
    · exact List.mem_cons_self
    exact .tail _ (.tail _ j))
  have nq := (ap (extra p h) u).impI
  have out := (extra neg t).mp nq
  have bad := h.mp ((b.impI.weaken (Θ:=neg :: Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · simp only [neg,price,depth,K,GroundMatrix.Terms.Addition.cap]
    omega
  omega

private theorem lowerEdge (A : Data Γ) (ny : Pf Γ (number y) 512) (e : Pf Γ (.eq a y) 512)
    (m : Pf Γ (prodF y y t) 96) (s : Pf Γ (plus t a w) 1320) :
    Pf Γ (hit w) 4316 := by
  have v := shiftPlus A.basis.env e s
  have nw := plusNumber v
  apply Values.pickZero (e:=4268) A (by rw [hitDepth]; decide)
  intro k Δ f i o no eo
  rw [renameHit]
  have neg : Pf Δ (.imp (.mem (f y) o) .bot) 26 :=
    (eo.allE (f y)).enlarge (of_decide_eq_true rfl) le_rfl
  have g := sumZero (A.map i).basis.env (pad (num i nw) (by decide)) eo
  exact fromUpper (d:=4098) (pad (num i ny) (by decide)) (pad no (by decide))
    (pad neg (by decide)) (pad (prodMap i m) (by decide)) (pad (plusMap i v) (by decide)) g

theorem lowerNext (A : Data Γ) (C : Comparisons Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (l : Pf Γ (.mem x y) 24) (m : Pf Γ (prodF y y t) 96)
    (h : Pf Γ (plus t x z) 96) (s : Pf Γ (successor z w) 24) :
    Pf Γ (hit w) 4388 := by
  apply Values.pickSucc (e:=4340) A nx (by rw [hitDepth]; decide)
  intro k Δ f i a na g
  rw [renameHit]
  have b := A.map i
  have n := num i ny
  have v := successorBelow b (C.map i) g n (carry i l)
  have u := advanceSum b (plusMap i h) g (succMap i s)
  have m' := prodMap i m
  let p := HF.Formula.mem a (f y)
  let q := HF.Formula.eq a (f y)
  have left : Pf (p :: Δ) (hit (f w)) 1465 :=
    fromLower (d:=1320) (pad (extra _ na) (by decide)) (pad (extra _ n) (by decide))
      (get List.mem_cons_self) (pad (extra _ m') (by decide)) (extra _ u)
  have right : Pf (q :: Δ) (hit (f w)) 4316 :=
    lowerEdge (b.map (Force.addContext _ _)) (extra _ n) (get List.mem_cons_self)
      (extra _ m') (extra _ u)
  exact splitAt v left right (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (by rw [hitDepth]; decide)

private theorem upperEdge (A : Data Γ) (C : Comparisons Γ) (L : Left Γ)
    (ny : Pf Γ (number y) 512) (nb : Pf Γ (number b) 24)
    (g : Pf Γ (successor y b) 24) (neg : Pf Γ (.imp (.mem x y) .bot) 24)
    (inside : Pf Γ (.mem x b) 0) (m : Pf Γ (prodF x x t) 96)
    (h : Pf Γ (plus t x u) 96) (s : Pf Γ (plus u b w) 1320) :
    Pf Γ (hit w) (2^218+4274) := by
  have eq : Pf Γ (.eq x y) 284 := ap (ap (successorTest (pad g (by decide)) x).1 inside) neg
  have v := shiftSucc A.basis.env (pad (A.basis.env.symm eq) (by decide)) g
  have sq := advanceProduct A (L.atRow v m h) v s
  have nw := plusNumber s
  refine pad (Values.pickZero (p:=hit w) (e:=2^218+4226) A (by rw [hitDepth]; decide) ?_) (by decide)
  intro k Δ f i o no eo
  rw [renameHit]
  have l := emptyBelow (A.map i) (C.map i) eo (num i ny) (succMap i g)
  have t := sumZero (A.map i).basis.env (pad (num i nw) (by decide)) eo
  exact fromLower (d:=2^218+4081) (pad no (by decide)) (pad (num i nb) (by decide))
    (pad l (by decide)) (prodMap i sq) (pad t (by decide))

theorem upperNext (A : Data Γ) (C : Comparisons Γ) (L : Left Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (neg : Pf Γ (.imp (.mem x y) .bot) 24)
    (m : Pf Γ (prodF x x t) 96) (h : Pf Γ (plus t x u) 96)
    (r : Pf Γ (plus u y z) 96) (s : Pf Γ (successor z w) 24) :
    Pf Γ (hit w) (2^218+4346) := by
  refine pad (Values.pickSucc (p:=hit w) (e:=2^218+4298) A ny (by rw [hitDepth]; decide) ?_) (by decide)
  intro k Δ f i b nb g
  rw [renameHit]
  have m' := prodMap i m
  have h' := plusMap i h
  have v := advanceSum (A.map i) (plusMap i r) g (succMap i s)
  let p := HF.Formula.mem (f x) b
  let q := p.imp .bot
  have left : Pf (p :: Δ) (hit (f w)) (2^218+4274) :=
    upperEdge ((A.map i).map (Force.addContext _ _)) ((C.map i).map (Force.addContext _ _))
      ((L.map i).map (Force.addContext _ _)) (extra _ (num i ny)) (extra _ nb) (extra _ g)
      (extra _ (carry i neg)) (get List.mem_cons_self) (extra _ m') (extra _ h') (extra _ v)
  have right : Pf (q :: Δ) (hit (f w)) 1490 :=
    fromUpper (d:=1320) (pad (extra _ (num i nx)) (by decide)) (pad (extra _ nb) (by decide))
      (get List.mem_cons_self) (pad (extra _ m') (by decide)) (pad (extra _ h') (by decide))
      (extra _ v)
  have alt : Pf Δ (orF p q) 2 :=
    (get (Γ:=q :: Δ) (p:=q) (d:=0) List.mem_cons_self).impI.enlarge (of_decide_eq_true rfl) le_rfl
  exact splitAt alt left right (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (by rw [hitDepth]; decide)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderNextBranches

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderNext
section


/-! # Unpairing the successor of any represented code

The argument does not assume the current index belongs to the number
domain. Opening the two witnesses of the pairing supplies both number
tests. The final sum in each branch supplies the output number test.
The same proof applies under the extra variables of a row. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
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
    {x y z w a b i j t u : Fin n}

open private plusDepth prodDepth from Hub.CodeAddSeedMul

private def twoOpen (Γ : List (HF.Formula n)) (p : HF.Formula (n+2)) :=
  p :: (ex p :: Γ.map (rename Fin.succ)).map (rename Fin.succ)

private theorem underTwo (Γ : List (HF.Formula n)) (p : HF.Formula (n+2)) :
    Force.extend (Fin.succ ∘ Fin.succ) Γ (twoOpen Γ p) :=
  Force.comp (bind Γ (ex p)) (bind _ p)

private theorem closeTwo {v : HF.Formula (n+2)} (h : Pf Γ (ex (ex v)) 24)
    (sm : depth v ≤ 200) (a : Pf (twoOpen Γ v) (hit w.succ.succ) d) :
    Pf Γ (hit w) (max 24 (max 0 d+48)+48) := by
  let Δ := ex v :: Γ.map (rename Fin.succ)
  have b : Pf Δ (ex v) 0 := get List.mem_cons_self
  have l := b.exE (q:=hit w.succ) (e:=d) (by rw [renameHit]; exact a)
    (room (by rw [depth_ex]; omega)) (room (by rw [hitDepth]; decide))
  exact h.exE (q:=hit w) (e:=max 0 d+48) (by rw [renameHit]; exact l)
    (room (by rw [depth_ex,depth_ex]; omega)) (room (by rw [hitDepth]; decide))

private theorem lowerAt (A : Data Γ) (C : Comparisons Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (lower x y z) 0) (s : Pf Γ (successor z w) 24) :
    Pf Γ (hit w) 4436 := by
  let p := andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ)
  have r : price (lower x y z) ≤ K := by rw [price,lowerDepth]; decide
  have d : depth p ≤ 200 := by simp only [p,depth_and,prodDepth,plusDepth]; decide
  have a : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have b := bind Γ p
  have l := lowerNext (A.map b) (C.map b) (num b nx) (num b ny)
    (carry b (h.left r)) (pad (a.left (fit (d.trans (by decide)))) (by decide))
    (pad (a.right (fit (d.trans (by decide)))) (by decide)) (succMap b s)
  exact (h.right r).exE (p:=p) (q:=hit w) (e:=4388) (by rw [renameHit]; exact l)
    (room (by rw [depth_ex]; omega)) (room (by rw [hitDepth]; decide))

private theorem upperAt (A : Data Γ) (C : Comparisons Γ) (L : Left Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (upper x y z) 0) (s : Pf Γ (successor z w) 24) :
    Pf Γ (hit w) (2^218+4442) := by
  let q := andF (plus (1 : Fin (n+2)) x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ)
  let p := andF (prodF x.succ.succ x.succ.succ 1) q
  have r : price (upper x y z) ≤ K := by rw [price,upperDepth]; decide
  have d : depth p ≤ 200 := by simp only [p,q,depth_and,prodDepth,plusDepth]; decide
  have a : Pf (twoOpen Γ p) p 0 := get List.mem_cons_self
  have rp := fit (d.trans (by decide))
  have rq : price q ≤ K := by simp only [q,price,depth_and,plusDepth]; decide
  have b := underTwo Γ p
  have vs := succMap b s
  have l := upperNext (A.map b) (C.map b) (L.map b) (num b nx) (num b ny)
    (carry b (h.left r)) (pad (a.left rp) (by decide)) (pad ((a.right rp).left rq) (by decide))
    (pad ((a.right rp).right rq) (by decide)) vs
  exact pad (closeTwo (v:=p) (w:=w) (h.right r) d l) (by decide)

private theorem atPair (A : Data Γ) (C : Comparisons Γ) (L : Left Γ)
    (h : Pf Γ (components x y z) 0) (s : Pf Γ (successor z w) 24) :
    Pf Γ (hit w) (2^218+4466) := by
  have l : depth (pairF x y z) = 141 := by
    change depth (.imp (.imp (lower x y z) .bot) (upper x y z)) = 141
    simp only [depth,lowerDepth,upperDepth]
    rfl
  have r : price (components x y z) ≤ K := by
    simp only [price,components,depth_and,AddAdvance.numDepth,l]
    decide
  have q : price (andF (number y) (pairF x y z)) ≤ K := by
    rw [price,depth_and,AddAdvance.numDepth,l]
    decide
  have a := h.left r
  have v := h.right r
  have b := v.left q
  have p : Pf Γ (orF (lower x y z) (upper x y z)) 48 :=
    v.right q
  let l := lower x y z
  let u := upper x y z
  have i := Force.addContext Γ l
  have j := Force.addContext Γ u
  have left := lowerAt (A.map i) (C.map i) (pad (extra l a) (by decide))
    (pad (extra l b) (by decide)) (z:=z) (get List.mem_cons_self) (extra l s)
  have right := upperAt (A.map j) (C.map j) (L.map j) (pad (extra u a) (by decide))
    (pad (extra u b) (by decide)) (z:=z) (get List.mem_cons_self) (extra u s)
  exact pad (splitAt p left right (by rw [lowerDepth]; decide)
    (by rw [upperDepth]; decide) (by rw [hitDepth]; decide)) (by decide)

theorem advance (A : Data Γ) (C : Comparisons Γ) (L : Left Γ)
    (h : Pf Γ (hit z) 24) (s : Pf Γ (successor z w) 24) :
    Pf Γ (hit w) (2^218+4562) := by
  let p := components 1 0 z.succ.succ
  have b := underTwo Γ p
  have vs := succMap b s
  have t := atPair (x:=1) (y:=0) (z:=z.succ.succ) (A.map b) (C.map b) (L.map b)
    (get List.mem_cons_self) vs
  have sm : depth p ≤ 200 := by
    have a := hitDepth z
    change depth (ex (ex p)) = 153 at a
    rw [depth_ex,depth_ex] at a
    omega
  exact pad (closeTwo (v:=p) (w:=w) h sm t) (by decide)

theorem next (A : Data Γ) (C : Comparisons Γ) (L : Left Γ) :
    Pf Γ (Order.closed n nextF) (2^224) := by
  let p := successor (1 : Fin (n+2)) 0
  let q := hit (1 : Fin (n+2))
  let Ξ := q :: p :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have ext : Force.extend (Fin.succ ∘ Fin.succ) Γ Ξ := by
    intro u hu
    rw [← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem hu)))
  have b := advance (z:=1) (w:=0) (A.map ext) (C.map ext) (L.map ext)
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  rw [Order.closed,nextF,rename,rename,rename,rename,renameHit,renameHit]
  apply b.impI.impI.allI.allI.enlarge _ (by decide)
  simp only [p,q,price,depth,hitDepth,AddAdvance.succDepth,K,GroundMatrix.Terms.Addition.cap]
  decide

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderNext

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderLeftRows
section


/-! # Paired witnesses for multiplication by a successor
The induction parameter is x. Only after opening the predicate
do we take an arbitrary successor b of x. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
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

open GroundMatrix.Terms

def rows (x b i t u : Fin n) :=
  andF (prodF x i t) (andF (plus t i u) (prodF b i u))
def pair (x b i : Fin n) := ex (ex (rows x.succ.succ b.succ.succ i.succ.succ 1 0))
def point (x i : Fin n) :=
  HF.Formula.all (.imp (successor x.succ 0) (pair x.succ 0 i.succ))

theorem pairSize (x b i : Fin n) : depth (pair x b i) ≤ 200 := by
  simp only [pair,depth_ex,rows,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide

theorem pairMap (f : Fin n → Fin m) (x b i : Fin n) :
    rename f (pair x b i) = pair (f x) (f b) (f i) := by
  simp only [pair,Line.rename_ex,rows,Line.rename_and,Line.rename_plus,Line.rename_prod]
  rfl

theorem pointMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (point x i) = point (f x) (f i) := by
  rw [point,rename,rename,pairMap]
  rfl

theorem testAt (x i : Fin n) : Values.test (point 1 0) x i = point x i := by
  rw [Values.test,pointMap]; rfl

theorem emit (l : Pf Γ (prodF x i t) d) (a : Pf Γ (plus t i u) d)
    (r : Pf Γ (prodF b i u) d) : Pf Γ (pair x b i) (d+72) := by
  have v : Build Γ (pair x b i) K (d+72) := by
    refine Build.two (P:=rows x.succ.succ b.succ.succ i.succ.succ 1 0) (d:=d+48) t u ?_
    rw [rows,Line.rename_and,Line.rename_and,Line.rename_prod,Line.rename_plus,Line.rename_prod]
    exact fun h => ((done l).and ((done a).and (done r)) h).enlarge le_rfl (by omega)
  exact v (fit ((pairSize ..).trans (by decide)))

theorem takePair (h : Pf Γ (pair x b i) d)
    (sm : depth p ≤ 200)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {t u : Fin m}, Pf Δ (prodF (f x) (f i) t) 48 →
        Pf Δ (plus t (f i) u) 48 → Pf Δ (prodF (f b) (f i) u) 48 → Pf Δ (rename f p) e) :
    Pf Γ p (max d (max 0 e+48)+48) := by
  let v := rows x.succ.succ b.succ.succ i.succ.succ 1 0
  have d₀ := pairSize x b i
  change depth (ex (ex v)) ≤ 200 at d₀
  rw [depth_ex,depth_ex] at d₀
  let Θ := ex v :: Γ.map (rename Fin.succ)
  have j := Unpair.underTwo Γ v
  have u : Pf (Unpair.twoOpen Γ v) v 0 := get List.mem_cons_self
  have r : price v ≤ K := fit (by omega)
  have h₁ := u.right r
  have s : price (andF (plus (1 : Fin (n+2)) i.succ.succ 0) (prodF b.succ.succ i.succ.succ 0)) ≤ K := by
    simp only [price,depth_and,Unpair.plusDepth,Unpair.prodDepth]; decide
  have l := use j (t:=1) (u:=0) (pad (u.left r) (by decide)) (h₁.left s) (h₁.right s)
  have w : Pf Θ (ex v) 0 := get List.mem_cons_self
  have f := w.exE (q:=rename Fin.succ p) (e:=e) (by rw [Line.rename_comp];exact l)
    (room (by rw [depth_ex];omega)) (room (by rw [depth_rename];omega))
  exact h.exE (p:=ex v) f (room ((pairSize ..).trans (by decide))) (room (sm.trans (by decide)))

theorem specialize (h : Pf Γ (point x i) d) (s : Pf Γ (successor x b) 24) :
    Pf Γ (pair x b i) (max (d+2) 24+1) := by
  have l := pairSize x.succ (0 : Fin (n+1)) i.succ
  have a := (h.allE b).enlarge (max_le le_rfl (show price (point x i) ≤ K by
    rw [price,point,depth,depth,AddAdvance.succDepth]
    unfold K GroundMatrix.Terms.Addition.cap
    omega)) le_rfl
  rw [rename,pairMap] at a
  exact ap a s

theorem close (h : Pf (successor x.succ 0 :: Γ.map (rename Fin.succ))
    (pair x.succ 0 i.succ) d) : Pf Γ (point x i) (d+6) := by
  have l := pairSize x.succ (0 : Fin (n+1)) i.succ
  apply h.impI.allI.enlarge _ le_rfl
  simp only [price,depth,AddAdvance.succDepth,K,GroundMatrix.Terms.Addition.cap]
  omega

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderLeftRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderLeftStep
section


/-! # The numerical induction for a successor on the left of a product

Only the additive interchange of two successor summands is used beyond
the set laws and Separation for this predicate. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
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

open GroundMatrix.Terms

def Exchange (Γ : List (HF.Formula n)) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {x b i j t u v w : Fin m}, Pf Δ (successor x b) 24 → Pf Δ (successor i j) 24 →
      Pf Δ (plus t i u) 48 → Pf Δ (plus t x v) 24 → Pf Δ (plus v j w) 24 →
      Pf Δ (plus u b w) (2^210)

theorem move (A : Data Γ) (h : Pf Γ (prodF x i t) 48)
    (s : Pf Γ (successor i j) 24) (a : Pf Γ (plus t x v) d) :
    Pf Γ (prodF x j v) (48+(d+1648)) := by
  let p := MulAdvance.product x i t
  let q := AddAdvance.graph t x v
  have l := MulAdvance.nextProduct (x:=x) (y:=i) (c:=t) (v:=j) (w:=v)
    ((A.basis.push p).push q) (get (.tail _ List.mem_cons_self))
    (extra _ (extra _ s)) (get List.mem_cons_self)
  exact (l.inlineProof (extra p a)).inlineProof h

private theorem advance (A : Data Γ) (X : Exchange Γ)
    (nx : Pf Γ (number x) 512) (sx : Pf Γ (successor x b) 24)
    (si : Pf Γ (successor i j) 24) (m : Pf Γ (prodF x i t) 48)
    (h : Pf Γ (plus t i u) 48) (r : Pf Γ (prodF b i u) 48) :
    Pf Γ (pair x b j) (2^210+1864) := by
  have hh : Pf Γ (AddAdvance.graph t i u) 48 := h
  have a := hh.left (show price (plus t i u) ≤ K by rw [price,Unpair.plusDepth];decide)
  have ni := (hh.right (show price (plus t i u) ≤ K by rw [price,Unpair.plusDepth];decide)).left
    (by simp only [price,depth_and,AddAdvance.numDepth,AddAdvance.runDepth];decide)
  have nj := AddAdvance.isSuccNumber A.basis.env (pad ni (by decide)) si
  have f := A.sum (pad a (by decide)) nx
  refine pad (Values.pick (p:=pair x b j) (e:=2^210+1816) Values.addSize f
    ((pairSize ..).trans (by decide)) ?_) (by decide)
  intro k Δ g p v nv l
  rw [pairMap]
  have l' : Pf Δ (plus (g t) (g x) v) 24 := l
  let q := number (g j)
  have s := ((A.map p).map (Force.addContext Δ q)).sum (x:=v) (y:=g j)
    (extra q (pad nv (by decide))) (get List.mem_cons_self)
  have f' := s.inlineProof (num p nj)
  refine pad (Values.pick (p:=pair (g x) (g b) (g j)) (e:=2^210+1768) Values.addSize f'
    ((pairSize ..).trans (by decide)) ?_) (by decide)
  intro k' Θ f e w nw z
  rw [pairMap]
  have c := Force.comp p e
  have z' : Pf Θ (plus (f v) (f (g j)) w) 24 := z
  have sum := plusMap e l'
  have add := X c (succMap c sx) (succMap c si) (plusMap c h) sum z'
  have m₁ := move (A.map c) (prodMap c m) (succMap c si) sum
  have m₂ := move (A.map c) (prodMap c r) (succMap c si) add
  exact emit (d:=2^210+1696) (pad m₁ (by decide)) (pad z' (by decide)) m₂

private theorem initial (E : Env Γ) (nx : Pf Γ (number x) 600) (e : Pf Γ (empty i) 24) :
    Pf Γ (prodF x i i) 826 := by
  have t := seedLaw E AddSeed.multiply.initial
  have a := Deriv.specialiseBlock (n:=0) (m:=2) (ρ:=Fin.elim0)
    (p:=.imp (number 1) (.imp (empty 0) (prodF 1 0 0)))
    t (two i x) (fun j => j.elim0) (by decide +kernel)
  rw [rename,Line.rename_number,rename,Line.rename_prod] at a
  exact ap (ap a nx) e

theorem start (E : Env Γ) (nx : Pf Γ (number x) 512) (e : Pf Γ (empty i) 24)
    (s : Pf Γ (successor x b) 24) : Pf Γ (pair x b i) 4170 := by
  have nb := AddAdvance.isSuccNumber E nx s
  have ni := ((E.push (empty i)).zero (get List.mem_cons_self)).inlineProof e
  exact emit (d:=4098) (pad (initial E (pad nx (by decide)) e) (by decide))
    (sumZero E (pad ni (by decide)) e) (pad (initial E nb e) (by decide))

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderLeftStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTermMulNative
section


/-! # Equality and predecessor instantiation in the multiplication graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Multiplication
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open Root (Num zero succ plus times)
open RawEventualStage (numeralLaw)
open Translation
open private Numeric.shift from Hub.CodeChild
open Q5Bounds.Frontend.Proof hiding budget
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Hub.CodeForcedFinish
variable {F : Ctx} {Γ : Assumptions F} {d e : Nat}
variable {k : Nat}

open private Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.substGraph
  from Hub.CodeTermOutput
open private Reflection.erase from Hub.CodeGroundReflection
open private Root.Eqn Root.sym Root.mulZero Root.mulSucc Root.mulRight
  from Hub.CodeSetBlock
open private Root.hasPred Root.predecessor from Hub.CodeSetBlock
open Addition (One Two first second param pivot cap D Good Fact liftFact
  fresh low openedPrior rankLimit heightLimit)
open private Addition.replaceAt from Hub.CodeSearchProject
open Line.CheckChild (assume)

private abbrev opGraph (op : Guards.Op) (r t c : Num F) := graph3 op r t (nu c)

private theorem opMap (op : Guards.Op) {J : Ctx} (r t c : Num F) (τ : Actual F J) :
    inst (opGraph op r t c) τ = opGraph op (r.substituteMapped VariableSubstitution.boundId τ)
      (t.substituteMapped VariableSubstitution.boundId τ)
      (c.substituteMapped VariableSubstitution.boundId τ) :=
  Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.substGraph op r t c τ

private theorem outputOp (op : Guards.Op) {r t c z : Num F} (h : Deduction Γ (.equal c z) k e) (g : D Γ (opGraph op r t c) d)
    (k₀ : k ≤ cap) : D Γ (opGraph op r t z) (max d (e+1)+1) := by
  let p := opGraph op (r.weakenFree Kind.num) (t.weakenFree Kind.num) (number .here)
  have atArg (x : Num F) : p.instantiateFreeTop x = opGraph op r t x := by
    change inst p (VariableSubstitution.instantiateFreeTop x) = _
    unfold p
    rw [opMap,Reflection.erase,Reflection.erase]
    rfl
  rw [← atArg c] at g
  rw [← atArg z]
  exact Addition.replaceAt p (graphRank op ..) h g k₀

private theorem inputOp (op : Guards.Op) {r t c z : Num F} (h : Deduction Γ (.equal t z) k e) (g : D Γ (opGraph op r t c) d)
    (k₀ : k ≤ cap) : D Γ (opGraph op r z c) (max d (e+1)+1) := by
  let p := opGraph op (r.weakenFree Kind.num) (number .here) (c.weakenFree Kind.num)
  have atArg (x : Num F) : p.instantiateFreeTop x = opGraph op r x c := by
    change inst p (VariableSubstitution.instantiateFreeTop x) = _
    unfold p
    rw [opMap,Reflection.erase,Reflection.erase]
    rfl
  rw [← atArg t] at g
  rw [← atArg z]
  exact Addition.replaceAt p (graphRank op ..) h g k₀

private theorem opLift (op : Guards.Op) (r t c : Num F) :
    (opGraph op r t c).weakenFree Kind.num =
      opGraph op (r.weakenFree Kind.num) (t.weakenFree Kind.num) (c.weakenFree Kind.num) := by
  rw [Line.Gen.wk,opMap]
  have wk (u : Num F) : u.substituteMapped VariableSubstitution.boundId
      (VariableSubstitution.of_renaming (VariableRenaming.weaken Kind.num)) =
      u.weakenFree Kind.num :=
    Term.substituteMapped_of_renaming (sourceFree := F) (targetFree := .num :: F)
      (VariableRenaming.weaken Kind.num) u
  rw [wk,wk,wk]

theorem output {r t c z : Num F} (h : Deduction Γ (.equal c z) k e) (g : D Γ (product r t c) d)
    (k₀ : k ≤ cap) : D Γ (product r t z) (max d (e+1)+1) :=
  outputOp .mul h g k₀

theorem input {r t c z : Num F} (h : Deduction Γ (.equal t z) k e) (g : D Γ (product r t c) d)
    (k₀ : k ≤ cap) : D Γ (product r z c) (max d (e+1)+1) :=
  inputOp .mul h g k₀

theorem productLift (r t c : Num F) :
    (product r t c).weakenFree Kind.num =
      product (r.weakenFree Kind.num) (t.weakenFree Kind.num) (c.weakenFree Kind.num) :=
  opLift .mul r t c

abbrev withSum := statement .add base :: start
abbrev init := guard (name (F:=One) .here) :: liftHyps .num withSum
abbrev predAt := product first second (times first second)
abbrev scope := Numeric.hypotheses init predAt
abbrev atZero := Formula.equal second zero :: scope
abbrev before := Root.hasPred .here :: scope
abbrev atNext := Formula.equal pivot (succ Addition.last) :: liftHyps .num before

theorem smaller : D atNext (numLess Addition.last pivot) 10 := by
  have e : Root.Eqn atNext pivot (succ Addition.last) 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  let p := (numLess (number (F:=.num :: Addition.Three) (.there .here)) top).abstractFreeTop
  have m : Deduction atNext (p.instantiateTop (succ Addition.last)) 8 8 := Root.ltSucc Addition.last
  apply ((Root.sym e).eqSubstBound p m).enlarge <;> decide +kernel

private theorem opKept (op : Guards.Op) :
    Numeric.keep .num (opGraph op first second (times first second)) =
      opGraph op param Addition.last (times param Addition.last) := by
  let p := opGraph op first second (times first second)
  have h : Numeric.keep .num p =
      inst p (VariableSubstitution.of_renaming (VariableRenaming.lift
        (VariableRenaming.weaken Kind.num))) :=
    (Formula.substituteMapped_of_renaming _ _).symm
  unfold p at h
  rw [h,opMap]
  rfl

theorem kept : Numeric.keep .num predAt = product param Addition.last (times param Addition.last) := opKept .mul

theorem beforePrior : D (liftHyps .num before) ((numLess Addition.last pivot).imp (Numeric.keep .num predAt)) 2 :=
  openedPrior (graphRank .mul first second (nu (times first second))) (.there .here)

theorem prior : D atNext (product param Addition.last (times param Addition.last)) 11 := by
  have u : D atNext (Numeric.keep .num predAt) 11 :=
    ((beforePrior.weaken _).mp smaller).enlarge (max_le le_rfl le_rfl) le_rfl
  exact Eq.mp (congrArg (fun a => D atNext a 11) kept) u

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Multiplication
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTermMulNative

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTermMulCases
section


/-! # Zero and successor cases for multiplication under the closed addition law -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Multiplication
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open Root (Num zero succ plus times)
open RawEventualStage (numeralLaw)
open Translation
open private Numeric.shift from Hub.CodeChild
open Q5Bounds.Frontend.Proof hiding budget
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Hub.CodeForcedFinish
variable {F : Ctx} {Γ : Assumptions F} {d e : Nat}
variable {k : Nat}

open private Root.Eqn Root.sym Root.mulZero Root.mulSucc Root.mulRight
  from Hub.CodeSetBlock
open private Root.hasPred Root.predecessor from Hub.CodeSetBlock
open Addition (One Two first second param pivot cap D Good Fact liftFact
  fresh low openedPrior rankLimit heightLimit)
open Line.CheckChild (assume)

private def shiftAdd (h : Ref Γ (statement .add F)) :
    Ref (liftHyps .num Γ) (statement .add (.num::F)) := by
  have q := Numeric.shift .num h
  rw [Line.Gen.wk,substStatement] at q
  exact q

private def addAtNext : Ref atNext (statement .add Addition.Three) := by
  have a : Ref init (statement .add One) := .there (shiftAdd .here)
  have b : Ref before (statement .add Two) := .there (.there (.there (shiftAdd a)))
  exact .there (shiftAdd b)

private def lawAtInit : Ref init (numeralLaw One) :=
  .there (Numeric.shift .num (.there Link.Accept.law))

private theorem naturalFirst : D init (Positive.natural (name .here)) 67026 := by
  let p : Form One := (guard (name .here)).imp (Positive.natural (name .here))
  have e : formulaRank (Positive.natural (name (F:=One) .here)) ≤ 16384 :=
    (Line.read_rank _ _).trans (by decide +kernel)
  have u : D withSum (p.forallFreeTop Kind.num) 67022 :=
    (Guards.naturalAtStart.weaken _).enlarge (by decide) le_rfl
  have rp : formulaRank p ≤ 90000 := by simp only [p,formulaRank,rank_guard]; omega
  have t := Addition.fresh u rp
  exact ((t.weaken _).mp (.hyp .here)).enlarge (by simp) le_rfl

theorem initialGraph (law : Fact start seedF cap) :
    D atZero (product first zero zero) (cap+38) := by
  have s : Fact atZero seedF (cap+32) :=
    ((((liftFact ((liftFact (law.weaken _)).weaken _)).weaken _).weaken _).weaken _).enlarge le_rfl (by omega)
  have n : Ref atZero (numeralLaw Two) := .there (.there (.there
    (Numeric.shift .num lawAtInit)))
  have p := naturalFirst.lift .num
  unfold Positive.natural at p
  rw [shiftRead] at p
  have l := low
  have m : atZero.length ≤ 100 := by decide +kernel
  exact getSeed s first (assume (.there (.there (.there .here))))
    ((zeroGuard n).enlarge (by omega) (by omega))
    ((((p.weaken _).weaken _).weaken _).enlarge le_rfl (by omega))
    ((Link.Accept.emptyNumeral n m).enlarge (by omega) (by omega))

theorem zeroCase (law : Fact start seedF cap) : D atZero predAt (cap+41) := by
  have e : Root.Eqn atZero second zero 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have s := output (Root.sym (Root.mulZero first)) (initialGraph law) (by decide)
  have u := input (Root.sym e) s (by decide)
  have f := Root.sym (Root.mulRight first e)
  exact (output f u (by decide)).enlarge le_rfl (by omega)

def nextLaw : Ref atNext (numeralLaw Addition.Three) :=
  .there (Numeric.shift .num (.there (.there (.there
    (Numeric.shift .num lawAtInit)))))

theorem advancedGraph (law : Fact start advanceF cap) :
    D atNext (product param (succ Addition.last) (plus (times param Addition.last) param)) (cap+45) := by
  have u : Fact scope advanceF (cap+6) :=
    ((liftFact ((liftFact (law.weaken _)).weaken _)).weaken _).weaken _
  have f : Fact atNext advanceF (cap+24) :=
    ((liftFact (u.weaken _)).weaken _).enlarge le_rfl (by omega)
  have l := low
  have m : atNext.length ≤ 100 := by decide +kernel
  have a : Good atNext (nu param) 0 := assume (.there (.there (.there (.there .here))))
  have b : Good atNext (nu pivot) 0 := assume (.there (.there (.there .here)))
  have c : Good atNext (nu Addition.last) 400 := by
    apply (((Guards.down nextLaw Addition.last pivot).mp b).mp smaller).enlarge <;> omega
  have d : Good atNext (nu (times param Addition.last)) 1000 := by
    apply (((Guards.mul nextLaw param Addition.last).mp a).mp c).enlarge <;> omega
  have w : Good atNext (nu (plus (times param Addition.last) param)) 1100 := by
    apply (((Guards.add nextLaw (times param Addition.last) param).mp d).mp a).enlarge <;> omega
  exact advanceBySum f addAtNext param Addition.last (times param Addition.last)
    (a.enlarge le_rfl (by omega)) (c.enlarge le_rfl (by omega))
    (d.enlarge le_rfl (by omega))
    (((Guards.successor nextLaw Addition.last).mp c).enlarge (by omega) (by omega))
    (w.enlarge le_rfl (by omega))
    ((Link.Accept.successorNumeral .here nextLaw m).enlarge (by omega) (by omega))
    (prior.enlarge le_rfl (by omega))

theorem nextCase (law : Fact start advanceF cap) :
    D atNext (predAt.weakenFree Kind.num) (cap+48) := by
  have e : Root.Eqn atNext pivot (succ Addition.last) 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have s := output (Root.sym (Root.mulSucc param Addition.last)) (advancedGraph law) (by decide)
  have u := input (Root.sym e) s (by decide)
  have f := Root.sym (Root.mulRight param e)
  rw [predAt,productLift]
  exact (output f u (by decide)).enlarge le_rfl (by omega)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Multiplication
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTermMulCases

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTermMul
section


/-! # Guarded induction for multiplication at numeral names

Use the closed addition sentence as a temporary hypothesis in the induction.
Discharge it with the addition proof before its final height enlargement. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Multiplication
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open Root (Num zero succ plus times)
open RawEventualStage (numeralLaw)
open Translation
open private Numeric.shift from Hub.CodeChild
open Q5Bounds.Frontend.Proof hiding budget
open private Root.Eqn Root.sym
  from Hub.CodeSetBlock
open private Root.hasPred Root.predecessor from Hub.CodeSetBlock
open Addition (One Two first second param pivot cap D Good Fact liftFact
  fresh low openedPrior rankLimit heightLimit)

open private Addition.choose Addition.byIndex Addition.assemble Addition.price
  from Hub.CodeSearchProject
open Line.CheckChild (assume)

theorem split (h : Laws) : Deduction scope predAt rankLimit rankLimit := by
  let c := Formula.equal pivot (succ Addition.last)
  have r : formulaRank predAt ≤ 900 := graphRank .mul ..
  have a : Deduction before predAt cap (cap+52) := by
    apply (Deduction.exE (b:=c) (q:=predAt) (Deduction.hyp .here) (nextCase h.advance)).enlarge
    · have l := low
      have rc : formulaRank c = 0 := rfl
      omega
    · omega
  exact Addition.choose r rfl rfl (Root.predecessor (Γ:=scope) .here) (zeroCase h.seed) a

abbrev doubleScope := guard (name (F:=Two) .here) :: liftHyps .num init
abbrev tripleScope := guard (name (F:=Addition.Three) .here) :: liftHyps .num doubleScope
abbrev result := times param pivot
abbrev canonical := product param pivot result
abbrev candidate := product param pivot Addition.last
abbrev eqn : Form Addition.Three := .equal Addition.last result

private theorem atIndex (h : Laws) :
    Deduction doubleScope predAt heightLimit heightLimit :=
  Addition.byIndex (graphRank .mul first second (nu (times first second)))
    lawAtInit (by decide +kernel) (split h)

theorem canonicalGraph (h : Laws) :
    Deduction tripleScope canonical heightLimit (heightLimit+2) := by
  have t := (atIndex h).lift .num
  rw [predAt,productLift] at t
  exact t.weaken _

private def lastLaw : Ref tripleScope (numeralLaw Addition.Three) :=
  .there (Numeric.shift .num (.there (Numeric.shift .num lawAtInit)))

private theorem functional (h : Laws) :
    D (candidate::canonical::tripleScope) (nameEquality (nu Addition.last) (nu result)) (cap+42) := by
  have a : Fact init uniqueF (cap+3) := (liftFact (h.unique.weaken _)).weaken _
  have b : Fact doubleScope uniqueF (cap+5) := (liftFact a).weaken _
  have c : Fact tripleScope uniqueF (cap+7) := (liftFact b).weaken _
  have f := Guards.mul lastLaw param pivot
  have g : Good tripleScope (nu result) 1000 := by
    have lo := low
    have m : tripleScope.length ≤ 100 := by decide +kernel
    apply ((f.mp (.hyp (.there (.there .here)))).mp (.hyp (.there .here))).enlarge <;> omega
  have l := low
  have u : Fact (candidate::canonical::tripleScope) uniqueF (cap+32) :=
    ((c.weaken _).weaken _).enlarge le_rfl (by omega)
  apply getUnique u param pivot Addition.last result
  · exact assume (.there (.there (.there (.there .here))))
  · exact assume (.there (.there (.there .here)))
  · exact assume (.there (.there .here))
  · exact ((g.weaken _).weaken _).enlarge le_rfl (by omega)
  · exact assume .here
  · exact assume (.there .here)

private theorem reflected (h : Laws) :
    D (candidate::canonical::tripleScope) eqn (cap+43) := by
  have q := ((Reflection.carry .num ((Reflection.carry .num
    ((Reflection.carry .num (Reflection.atStart.weaken (statement .add base))).weaken (guard (name .here)))).weaken
    (guard (name .here)))).weaken (guard (name .here)))
  have z := Reflection.applyAt ((q.weaken canonical).weaken candidate) (by decide) Addition.last result
  have l := low
  have m : tripleScope.length ≤ 100 := by decide +kernel
  have b : Good tripleScope (nu result) 1000 := by
    have f := Guards.mul lastLaw param pivot
    apply ((f.mp (.hyp (.there (.there .here)))).mp (.hyp (.there .here))).enlarge <;> omega
  apply (((z.mp (.hyp (.there (.there .here)))).mp ((b.weaken _).weaken _)).mp
    (functional h)).enlarge <;> omega

private theorem reverse :
    D (eqn::canonical::tripleScope) candidate 5 := by
  have e : Root.Eqn (eqn::canonical::tripleScope) Addition.last result 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  have p : D (eqn::canonical::tripleScope) canonical 0 := assume (.there .here)
  exact (output (Root.sym e) p (by decide)).enlarge le_rfl (by decide)

abbrev both := (candidate.imp eqn).conj (eqn.imp candidate)

theorem atTriple (h : Laws) :
    Deduction tripleScope both heightLimit (heightLimit+8) := by
  have a : formulaRank candidate ≤ 900 := graphRank .mul ..
  have b : formulaRank canonical ≤ 900 := graphRank .mul ..
  have c : formulaRank eqn = 0 := rfl
  exact Addition.assemble b a c (canonicalGraph h) (reflected h) reverse

private abbrev guarded (Δ : Assumptions base) : Assumptions Addition.Three :=
  guard (name .here) :: liftHyps .num
    (guard (name .here) :: liftHyps .num (guard (name .here) :: liftHyps .num Δ))

private theorem closeAt {Δ : Assumptions base} {P : Form Addition.Three} (r : formulaRank P ≤ 1024)
    (body : Deduction (guarded Δ) P heightLimit (heightLimit+8)) :
    Deduction Δ ((((guard (nu param)).imp ((guard (nu pivot)).imp
      ((guard (nu Addition.last)).imp P))).forallFreeTop Kind.num).forallFreeTop Kind.num
        |>.forallFreeTop Kind.num) heightLimit (heightLimit+14) := by
  have l : 10000 ≤ heightLimit := by decide
  apply body.intro.intro.intro.allI.allI.allI.enlarge _ le_rfl
  simp only [formulaRank,rank_guard,formulaRank_all,formulaRank_weaken]
  omega

theorem withAddition (h : Laws) :
    Deduction withSum (statement .mul base) heightLimit (heightLimit+14) := by
  have r : formulaRank candidate ≤ 900 := graphRank .mul ..
  have c : formulaRank eqn = 0 := rfl
  have p : formulaRank both ≤ 1024 := Addition.price r c
  exact closeAt (Δ:=withSum) p (atTriple h)

/-- Retain the original price of the six introductions for addition. -/
theorem tightAddition (h : Addition.Laws) :
    Deduction start (statement .add base) heightLimit (heightLimit+14) := by
  have r : formulaRank Addition.candidate ≤ 900 := graphRank .add ..
  have c : formulaRank Addition.eqn = 0 := rfl
  have p : formulaRank Addition.both ≤ 1024 := Addition.price r c
  exact closeAt (Δ:=start) p (Addition.atTriple h)

private theorem compose {A M : Form base} (ra : formulaRank A ≤ 2048)
    (rm : formulaRank M ≤ 2048) (a : Deduction start A heightLimit (heightLimit+14))
    (m : Deduction (A::start) M heightLimit (heightLimit+14)) :
    Deduction start M heightLimit (heightLimit+16) := by
  apply (a.cut m).enlarge
  · have l : 4096 ≤ heightLimit := by decide
    simp only [formulaRank]; omega
  · omega

theorem tightProduct (a : Addition.Laws) (m : Laws) :
    Deduction start (statement .mul base) heightLimit (heightLimit+16) :=
  compose (statementRank .add base) (statementRank .mul base) (tightAddition a) (withAddition m)

theorem closed (a : Addition.Laws) (m : Laws) : Closed .mul :=
  (tightProduct a m).enlarge (by decide) (by decide)

theorem convert (a : Addition.Laws) (m : Laws) : TermConversion :=
  fromClosed (Addition.closed a) (closed a m)

theorem calibration (a : Addition.Laws) (m : Laws) : Calibration :=
  calibrateClosed (Addition.closed a) (closed a m)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Multiplication
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTermMul
