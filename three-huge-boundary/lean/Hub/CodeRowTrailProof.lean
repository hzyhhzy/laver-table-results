import Hub.CodeRowInputBook
import Hub.CodeJointLocalRow
import Hub.CodeRowMPTagInjective
import Hub.CodeDecoderDifferenceInduction
import Hub.CodeRowMPReachSyntax

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailProof
section



/-! # Introducing the bounded tests inside a decoder report

Carry the register assignment and the syntax of the search limit alongside
the slots. A binder installs the new witness in both representations.
The depth bound on the final search suffices for all its subformulas.
-/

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

def Fits (Γ : List (HF.Formula n)) (a : HF.Formula n) (d : Nat) :=
  depth a ≤ 2^245 → Pf Γ a d

theorem done (h : Pf Γ a d) : Fits Γ a d := fun _ => h

theorem Fits.pad (h : Fits Γ a d) (l : d ≤ e) : Fits Γ a e := fun i => Strong.pad (h i) l

private theorem room (i : depth a ≤ 2^245) : price a ≤ K := by
  unfold price K; omega

theorem Fits.and (h : Fits Γ a d) (t : Fits Γ b e) :
    Fits Γ (andF a b) (max d e+24) := by
  intro i
  have k := room i
  rw [depth_and] at i
  exact (h (by omega)).andI (t (by omega)) k

theorem Fits.some {a : HF.Formula (n+1)} (x : Fin n)
    (h : Fits Γ (rename (atSlot x) a) d) : Fits Γ (ex a) (d+12) := by
  intro i
  refine Deriv.exI x (h ?_) (room i)
  rw [depth_ex] at i
  rw [depth_rename]; omega

theorem Fits.imp (h : Fits (a :: Γ) b d) : Fits Γ (.imp a b) (d+2) := by
  intro i
  exact (h (by rw [depth] at i; omega)).impI.enlarge (max_le le_rfl (room i)) le_rfl

theorem Fits.all {a : HF.Formula (n+1)} (h : Fits (Γ.map (rename Fin.succ)) a d) :
    Fits Γ (.all a) (d+4) := by
  intro i
  exact (h (by rw [depth] at i; omega)).allI.enlarge (max_le le_rfl (room i)) le_rfl

theorem Fits.left (b : HF.Formula n) (h : Fits Γ a d) : Fits Γ (orF a b) (d+13) := by
  let u := a.imp .bot
  intro i
  have c := room i
  change depth (.imp (.imp a .bot) b) ≤ _ at i
  simp only [depth] at i
  have v : Pf (u :: Γ) u 0 := get List.mem_cons_self
  have t := extra (b.imp .bot) (ap v (extra u (h (by omega))))
  apply t.impI.classical.impI.enlarge _ (by omega)
  simp only [u,price,depth,Strong.K]; omega

theorem Fits.right (a : HF.Formula n) (h : Fits Γ b d) : Fits Γ (orF a b) (d+2) := by
  intro i
  have t := room i
  change depth (.imp (.imp a .bot) b) ≤ _ at i
  rw [depth] at i
  exact (extra _ (h (by omega))).impI.enlarge (max_le le_rfl t) le_rfl

structure Stage (B : SortContext sig) (m : Nat) where
  slots : Slots B [] m
  lim : Arg B
  reg : Nat → Arg B

namespace Stage

def push (u : Stage B m) (j : Nat) : Stage (N::B) (m+1) :=
  ⟨u.slots.bind, shift u.lim, assign u.reg j⟩

def view (u : Stage B m) (f : Fin m → Fin n) (p : P) :=
  rename f (compiled u.slots u.lim u.reg p)

def below (u : Stage B m) (f : Fin m → Fin n) (x : Fin n) :=
  rename (Fin.cases x f) (SetArithmetic.formula ArithmeticPath.canonical u.slots.bind
    (RawEndpoint.lt top (shift u.lim)))

variable {u : Stage B m} {p q : P} {j : Nat}

theorem both (h : Fits Γ (u.view f p) d) (g : Fits Γ (u.view f q) e) :
    Fits Γ (u.view f (.both p q)) (max d e+24) := h.and g

theorem left (q : P) (h : Fits Γ (u.view f p) d) :
    Fits Γ (u.view f (.either p q)) (d+13) := h.left (u.view f q)

theorem right (p : P) (h : Fits Γ (u.view f q) d) :
    Fits Γ (u.view f (.either p q)) (d+2) := h.right (u.view f p)

theorem arrow (h : Fits (u.view f p :: Γ) (u.view f q) d) :
    Fits Γ (u.view f (.imp p q)) (d+2) := h.imp

private theorem extend (f : Fin m → Fin n) (x : Fin n) :
    atSlot x ∘ Fin.cases 0 (Fin.succ ∘ f) = Fin.cases x f :=
  funext (Fin.cases rfl fun _ => rfl)

theorem some (x : Fin n) (nx : Pf Γ (number x) e) (lt : Pf Γ (u.below f x) e)
    (h : Fits Γ ((u.push j).view (Fin.cases x f) p) d) :
    Fits Γ (u.view f (.ex j p)) (max e (max e d + 24) + 36) := by
  let g := SetArithmetic.formula ArithmeticPath.canonical u.slots.bind
    (RawEndpoint.lt top (shift u.lim))
  let t := compiled u.slots.bind (shift u.lim) (assign u.reg j) p
  change Fits Γ (rename f (ex (andF (number 0) (andF g t)))) _
  rw [Line.rename_ex]
  apply Fits.some (d:=max e (max e d+24)+24) x
  rw [Line.rename_comp,extend,Line.rename_and,Line.rename_number,Line.rename_and]
  exact (done nx).and ((done lt).and h)

theorem every
    (h : Fits (u.below (Fin.succ ∘ f) 0 :: number 0 :: Γ.map (rename Fin.succ))
      ((u.push j).view (Fin.cases 0 (Fin.succ ∘ f)) p) d) :
    Fits Γ (u.view f (.all j p)) (d+8) := by
  let g := SetArithmetic.formula ArithmeticPath.canonical u.slots.bind
    (RawEndpoint.lt top (shift u.lim))
  let t := compiled u.slots.bind (shift u.lim) (assign u.reg j) p
  change Fits Γ (rename f (.all (.imp (number 0) (.imp g t)))) _
  rw [rename,rename,Line.rename_number,rename]
  exact h.imp.imp.all

end Stage
end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailProof

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedGraph
section




/-! # An operand of the bounded graph compiler

Keep the proof of the strict bound with the output graph. It is then
available both for the binder that names the output and for computing
the bound of its parent. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (Arg E shift)
open MatrixEval.Limited (bound wks top prev graph exLt cap)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Search.Reflection (valueAt)
open MP.Witness.Reach (Base)
open Trail (Fits)
open private Search.Reflection.reindex from Hub.CodeCheckSuccessor
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_comp
  from Hub.ClassCost
local notation "S" => ArithmeticPath.canonical
variable {B : SortContext sig} {n m d e : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E}

def test (s : Slots B [] m) (f : Fin m → Fin n) (p : MatrixEval.Limited.Form B) :=
  rename f (SetArithmetic.formula S s p)

def ceiling (s : Slots B [] m) (f : Fin m → Fin n) (t : Arg B) :=
  valueAt (Search.Reflection.reindex s f).up 0 t

theorem ignore (s : Slots B [] m) (f : Fin m → Fin n) (x : Fin n) (a : Arg B) :
    ceiling s.bind (Fin.cases x f) (shift a) = ceiling s f a :=
  Cap.shifted _ _ (fun _ => rfl) _ a

private theorem numShift (i : Nat) :
    MatrixEval.Limited.numeral (B:=N::B) i = shift (MatrixEval.Limited.numeral (B:=B) i) := by
  induction i with
  | zero => rfl
  | succ i h =>
    rw [MatrixEval.Limited.numeral,h,MatrixEval.Limited.numeral.eq_2]
    rfl

theorem slide (ρ : Nat → Arg B) (a : E) :
    bound (wks ρ) a = shift (bound ρ a) := by
  induction a with
  | var => rfl
  | lit i =>
    rw [bound,bound,numShift (B:=B)]
    rfl
  | bin o a b l r =>
    rw [bound,bound,l,r]
    rfl

structure Value (Γ : List (HF.Formula n)) (s : Slots B [] m) (f : Fin m → Fin n)
    (ρ : Nat → Arg B) (a : E) (x : Fin n) (d : Nat) : Prop where
  num : Pf Γ (number x) 512
  size : depth (ceiling s f (bound ρ a)) ≤ 1800
  guard : Pf Γ (ltGraph x (ceiling s f (bound ρ a))) d
  body : Fits Γ (test s.bind (Fin.cases x f) (graph (wks ρ) top a)) d

theorem introBound {t : Arg B} {p : MatrixEval.Limited.Form (N::B)}
    (nx : Pf Γ (number x) 512)
    (l : Pf Γ (ltGraph x (ceiling s f t)) d)
    (h : Fits Γ (test s.bind (Fin.cases x f) p) e) :
    Fits Γ (test s f (exLt t p)) (max 512 (max d e+24)+36) := by
  let q := SetArithmetic.formula S s.bind (RawEndpoint.lt top (shift t))
  change Fits Γ (rename f (ex (andF (number 0) (andF q (SetArithmetic.formula S s.bind p))))) _
  rw [Line.rename_ex]
  apply Fits.some (d:=max 512 (max d e+24)+24) x
  have w : atSlot x ∘ Fin.cases 0 (Fin.succ ∘ f) = Fin.cases x f :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [Line.rename_comp,w,Line.rename_and,Line.rename_number,Line.rename_and]
  have u : rename (Fin.cases x f) q = ltGraph x (ceiling s f t) := by
    unfold q
    rw [MatrixEval.Limited.top,Cap.formulaLt,ltGraphMap,Cap.mapped]
    exact congrArg (ltGraph x) (ignore s f x t)
  rw [u]
  exact (Trail.done (nx.enlarge (by decide) le_rfl)).and
    ((Trail.done (l.enlarge (by decide) le_rfl)).and h)

theorem Value.into {p : MatrixEval.Limited.Form (N::B)} (v : Value Γ s f ρ a x d)
    (h : Fits Γ (test s.bind (Fin.cases x f) p) e) :
    Fits Γ (test s f (exLt (bound ρ a) ((graph (wks ρ) top a).conj p)))
      (max 512 (max d (max d e + 24)+24)+36) :=
  introBound v.num v.guard (v.body.and h)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssembleOpen
section


/-! # Inverting a bounded operand of the compiled comparison

Keep the actual result slot when opening a bounded graph. The two
conjuncts over the new register and its numerical guard are put in
the context by cuts, so their next elimination has local height zero.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (Arg E shift)
open MatrixEval.Limited (bound wks top prev graph exLt Form)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_comp
  from Hub.ClassCost
local notation "S" => ArithmeticPath.canonical
variable {B : SortContext sig} {n m c d e : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z G : Fin n} {a b : E}

private theorem readBody {g p q : HF.Formula (n+1)}
    (h : Strong.Pf Γ (ex (andF (number 0) (andF g (andF p q)))) 0)
    (sm : depth (ex (andF (number 0) (andF g (andF p q)))) ≤ c) (hc : c ≤ 2^245)
    (body : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      AddSeed.Pf Δ (number 0) 0 → Strong.Pf Δ p 0 → Strong.Pf Δ q 0 →
      depth p ≤ c → depth q ≤ c → Strong.Pf Δ .bot d) :
    Strong.Pf Γ .bot (d+240) := by
  let num := number (0 : Fin (n+1))
  let T := andF num (andF g (andF p q))
  let Δ := T :: Γ.map (rename Fin.succ)
  have r : Strong.Pf Δ T 0 := Strong.get List.mem_cons_self
  have w : price (ex T) + 64 ≤ Strong.K := by
    change depth (ex T) ≤ c at sm
    unfold price Strong.K
    omega
  rw [depth_ex] at sm
  have f : price T ≤ Strong.K := by
    change depth T + 3 ≤ c at sm
    unfold price Strong.K
    omega
  have k := r.right f
  rw [depth_and] at sm
  have u := k.right (by unfold price Strong.K; omega)
  rw [depth_and] at sm
  have t : price (andF p q) ≤ Strong.K := by unfold price Strong.K; omega
  rw [depth_and] at sm
  have ext := Force.comp (Strong.bind Γ T) (Force.comp (Force.addContext Δ num)
    (Force.comp (Force.addContext (num :: Δ) p) (Force.addContext (p :: num :: Δ) q)))
  have a := body ext (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (Strong.get (.tail _ List.mem_cons_self)) (Strong.get List.mem_cons_self) (by omega) (by omega)
  have b := ((a.inlineProof (Strong.extra p (Strong.extra num (u.right t)))).inlineProof
    (Strong.extra num (u.left t))).inlineProof (r.left f)
  exact Strong.pad (h.exE (q:=.bot) b w (of_decide_eq_true rfl)) (by omega)

theorem openBound {t : Arg B} {p q : Form (N::B)}
    (h : Strong.Pf Γ (test s f (exLt t (.conj p q))) 0)
    (sm : depth (test s f (exLt t (.conj p q))) ≤ c) (hc : c ≤ 2^245)
    (body : ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
      Force.extend g Γ Δ → ∀ x, AddSeed.Pf Δ (number x) 0 →
      Strong.Pf Δ (test s.bind (Fin.cases x (g ∘ f)) p) 0 →
      Strong.Pf Δ (test s.bind (Fin.cases x (g ∘ f)) q) 0 →
      depth (test s.bind (Fin.cases x (g ∘ f)) p) ≤ c →
      depth (test s.bind (Fin.cases x (g ∘ f)) q) ≤ c → Strong.Pf Δ .bot d) :
    Strong.Pf Γ .bot (d+240) := by
  let a := SetArithmetic.formula S s.bind (RawEndpoint.lt MatrixEval.Limited.top (shift t))
  let b := SetArithmetic.formula S s.bind p
  let u := SetArithmetic.formula S s.bind q
  have v : test s f (exLt t (.conj p q)) =
      ex (andF (number 0)
        (andF (rename (Fin.cases 0 (Fin.succ ∘ f)) a)
          (andF (test s.bind (Fin.cases 0 (Fin.succ ∘ f)) p)
            (test s.bind (Fin.cases 0 (Fin.succ ∘ f)) q)))) := by
    change rename f (ex (andF (number 0) (andF a (andF b u)))) = _
    rw [Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_and,Line.rename_and]
    rfl
  rw [v] at h sm
  exact readBody h sm hc (fun i => body i 0)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssembleOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedInvertPair
section


/-! # Inversion of the bounded expression for pairing

Open both operands in evaluation order. Keep their slots when
passing the component proofs to the continuation, including the
depth bound needed to inspect another pair in the right operand.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF)
open Strong (Pf extra pad get)
open SetArithmetic (rename Slots)
open GraphKit (depth)
open MatrixEval (Arg E shift)
open MatrixEval.Limited (wks top prev graph operation)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E}

private theorem operationProof (s : Slots B [] m) (x y z : Fin n) (g : Fin m → Fin n)
    (op : Pf Γ (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases z g))) (operation prev top (shift (shift top)) .pair)) 0) :
    Pf Γ (pairOp x y z) 0 := by
  change Pf Γ (rename _ (SetArithmetic.formula ArithmeticPath.canonical s.bind.bind.bind
    (operation (.bvar (.there .here)) (.bvar .here)
      (.bvar (.there (.there .here))) .pair))) 0 at op
  rw [operationPair,pairOpMap] at op
  exact op

private theorem recover (A : Base Γ)
    (nx : AddSeed.Pf Γ (number x) 0) (ny : AddSeed.Pf Γ (number y) 0)
    (op : Pf Γ (pairOp x y z) 0) : Pf Γ (pairF x y z) (2^222) := by
  let P := pairOp x y z
  have h := pairOpTo (x:=x) (y:=y) (z:=z) (A.facts.map (Force.addContext Γ P))
    (AddSeed.extra P (AddSeed.pad nx (by decide))) (AddSeed.extra P (AddSeed.pad ny (by decide)))
    (AddSeed.get List.mem_cons_self)
  have h' : Pf (P :: Γ) (pairF x y z) (2^222) := h.enlarge (by decide) le_rfl
  exact h'.inlineProof op

private theorem twice {n' n'' : Nat} (g : Fin n → Fin n') (u : Fin n' → Fin n'')
    (z : Fin n) (x : Fin n') (f : Fin m → Fin n) :
    u ∘ (Fin.cases x (g ∘ Fin.cases z f) : Fin (m+2) → Fin n') =
      Fin.cases (u x) (Fin.cases (u (g z)) ((u ∘ g) ∘ f)) := by
  funext c
  cases c using Fin.cases with
  | zero => rfl
  | succ b => cases b using Fin.cases <;> rfl

private theorem room (d : Nat) : d + 2^225 + 240 + 240 ≤ d + 2^226 := by omega
private theorem room' (d : Nat) : 2^222 + d ≤ d + 2^225 := by omega

theorem openPairShort (A : Base Γ)
    (t : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .pair a b))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .pair a b))) ≤ 2^245)
    (body : ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
      Force.extend g Γ Δ → ∀ x y, Pf Δ (pairF x y (g z)) 0 →
      Pf Δ (test s.bind.bind (Fin.cases x (Fin.cases (g z) (g ∘ f)))
        (graph (wks (wks ρ)) top a)) 0 →
      Pf Δ (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases (g z) (g ∘ f))))
        (graph (wks (wks (wks ρ))) top b)) 0 →
      depth (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases (g z) (g ∘ f))))
        (graph (wks (wks (wks ρ))) top b)) ≤ 2^245 →
      Pf Δ .bot d) : Pf Γ .bot (d+2^226) := by
  rw [MatrixEval.Limited.graph] at t small
  refine pad (openBound (d:=d+2^225+240) t small le_rfl ?_) (room d)
  intro n' Δ g j x nx l q _ sq
  refine openBound (d:=d+2^225) q sq le_rfl ?_
  intro n'' Θ u k y ny r op sr _
  have i := Force.comp j k
  have eq := twice g u z x f
  have l' := Strong.carry k l
  unfold test at l'
  rw [Line.rename_comp,eq] at l'
  rw [eq] at r sr op
  have v := operationProof s (u x) y (u (g z)) ((u ∘ g) ∘ f) op
  have pair := recover (A.map i) (Values.num k nx) ny v
  let P := pairF (u x) y (u (g z))
  have j' := Force.comp i (Force.addContext Θ P)
  have w := body (g:=u ∘ g) j' (u x) y (get List.mem_cons_self) (extra P l') (extra P r) sr
  exact pad (w.inlineProof pair) (room' d)

theorem openPair (A : Base Γ)
    (t : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .pair a b))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .pair a b))) ≤ 2^245)
    (body : ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
      Force.extend g Γ Δ → ∀ x y, Pf Δ (pairF x y (g z)) 0 →
      Pf Δ (test s.bind.bind (Fin.cases x (Fin.cases (g z) (g ∘ f)))
        (graph (wks (wks ρ)) top a)) 0 →
      Pf Δ (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases (g z) (g ∘ f))))
        (graph (wks (wks (wks ρ))) top b)) 0 →
      depth (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases (g z) (g ∘ f))))
        (graph (wks (wks (wks ρ))) top b)) ≤ 2^245 →
      Pf Δ .bot d) : Pf Γ .bot (d+2^230) := by
  exact pad (openPairShort A t small body) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedInvertPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTag
section


/-! The literal used to test the rejection cutoff is a number even
before the arithmetic comparison is opened. This needs only a finite
induction on its external label. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and)
open AddSeed (Pf pad get extra)
open Values (bind room fit)
variable {n j : Nat} {Γ : List (HF.Formula n)} {x : Fin n}

theorem literalSizeAll (x : Fin n) (j : Nat) : depth (numeralF x j) ≤ 14*j+8 := by
  induction j generalizing n with
  | zero => rw [numeralF]; exact of_decide_eq_true rfl
  | succ j ih =>
    rw [numeralF,depth_ex,depth_and,AddAdvance.succDepth]
    have := ih (0 : Fin (n+1))
    omega

theorem literalNumber (A : Commutative.Facts Γ) (small : j ≤ 31)
    (t : Pf Γ (numeralF x j) 24) : Pf Γ (number x) (700*j+200) := by
  induction j generalizing n with
  | zero => rw [numeralF] at t; exact pad (Commutative.emptyNumber A.data.basis.env t) (by decide)
  | succ j ih =>
    let P := andF (numeralF 0 j) (successor 0 x.succ)
    let Δ := P :: Γ.map (rename Fin.succ)
    have sm := literalSizeAll x (j+1)
    rw [numeralF] at sm t
    change depth (ex P) ≤ 14*(j+1)+8 at sm
    have w : Pf Δ P 0 := get List.mem_cons_self
    have b : price P ≤ AddSeed.K := fit (by rw [depth_ex] at sm; omega)
    have F := A.map (bind Γ P)
    have a := ih F (by omega) (w.left b)
    let Q := number (0 : Fin (n+1))
    have c := AddAdvance.isSuccNumber (x:=0) (F.data.basis.env.push Q)
      (get List.mem_cons_self) (extra Q (w.right b))
    exact pad (t.exE (p:=P) (q:=number x) (c.inlineProof a)
      (room (by omega)) (of_decide_eq_true rfl)) (by omega)

theorem tagNumber (A : Commutative.Facts Γ) (t : Pf Γ (numeralF x 31) 0) :
    Pf Γ (number x) 100000 :=
  pad (literalNumber A (by decide : 31 ≤ 31) (pad t (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTag

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailLimit
section



/-! Identify the actual search bound after any sequence of assignments. -/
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

open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic

def initial : Stage [N,N,N] 3 :=
  ⟨LaverWA0.SetArithmetic.noSlots.bind.bind.bind, top, MatrixEval.registers⟩

namespace Stage

variable {u : Stage B m} {L x : Fin n} {p : P} {j : Nat}

def Limit (u : Stage B m) (f : Fin m → Fin n) (L : Fin n) :=
  ∃ i, u.lim = .bvar i ∧ f (u.slots.bound i) = L

theorem Limit.push (h : u.Limit f L) (x : Fin n) (r : Nat) :
    (u.push r).Limit (Fin.cases x f) L := by
  obtain ⟨i,c,rfl⟩ := h
  refine ⟨.there i,?_,rfl⟩
  change shift u.lim = _
  rw [c]
  rfl

theorem Limit.belowEq (h : u.Limit f L) (x : Fin n) :
    u.below f x = Probe.ltAt x L := by
  obtain ⟨i,c,rfl⟩ := h
  rw [below,c]
  have r : SetArithmetic.formula ArithmeticPath.canonical u.slots.bind
      (RawEndpoint.lt top (shift (.bvar i))) = Probe.ltAt 0 (u.slots.bound i).succ := by
    exact Probe.less u.slots.bind .here (.there i)
  rw [r, Probe.ltAtMap]
  rfl

end Stage

variable {u : Stage B m} {L x : Fin n} {p : P} {j : Nat}

structure Small (Γ : List (HF.Formula n)) (L x : Fin n) (d : Nat) : Prop where
  num : Pf Γ (number x) d
  lt : Pf Γ (Probe.ltAt x L) d

theorem Small.mkFrom (A : DecoderArithmetic.Commutative.Facts Γ)
    (nx : AddSeed.Pf Γ (number x) 512) (ny : AddSeed.Pf Γ (number L) 512)
    (g : AddSeed.Pf Γ (.mem x L) 48) : Small Γ L x (2^220) :=
  ⟨nx.enlarge (by decide) (by decide),(Probe.ltFrom A nx ny g).enlarge (by decide) le_rfl⟩

theorem Small.map {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r}
    (h : Small Γ L x d) (k : Force.extend g Γ Δ) : Small Δ (g L) (g x) d := by
  have a := Strong.carry k h.num
  have b := Strong.carry k h.lt
  rw [Line.rename_number] at a
  rw [Probe.ltAtMap] at b
  exact ⟨a,b⟩

theorem Stage.pick (lim : u.Limit f L) (h : Small Γ L x e)
    (g : Fits Γ ((u.push j).view (Fin.cases x f) p) d) :
    Fits Γ (u.view f (.ex j p)) (max e d+60) := by
  refine Fits.pad (Stage.some x h.num ?_ g) (by omega)
  rw [lim.belowEq]
  exact h.lt

theorem Stage.check (lim : u.Limit f L)
    (h : Fits (Probe.ltAt 0 L.succ :: number 0 :: Γ.map (rename Fin.succ))
      ((u.push j).view (Fin.cases 0 (Fin.succ ∘ f)) p) d) :
    Fits Γ (u.view f (.all j p)) (d+8) := by
  have q : u.Limit (Fin.succ ∘ f) L.succ := by
    obtain ⟨i,a,rfl⟩ := lim
    exact ⟨i,a,rfl⟩
  apply Stage.every
  rw [q.belowEq]
  exact h

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailLimit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailSearch
section


/-! # Apply local row and path witnesses to the actual search predicate. -/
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

def path := ((initial.push 2).push 3).push 4
def point := path.push 5
def root := point.push 6

def table (L Z X l D M : Fin n) : Fin 6 → Fin n :=
  Fin.cases M (Fin.cases D (Fin.cases l (three L Z X)))

def mark (L Z X l D M i : Fin n) :=
  point.view (Fin.cases i (table L Z X l D M)) (flag 5)

def turn (p : P) (L Z X l D M i : Fin n) :=
  point.view (Fin.cases i (table L Z X l D M)) (MatrixEval.RejectPath.step p)

def pairTest : P := .eq (.var 1) (MatrixEval.Coding.pair (.var 6) (.var 5))
def treeTest : P := .eq (.var 5)
    (MatrixEval.Coding.pair (.var 6) (MatrixEval.Coding.pair (.var 7) (.var 8)))

def origin (p : P) (L Z X l D M r b : Fin n) :=
  root.view (Fin.cases b (Fin.cases r (table L Z X l D M))) p

theorem start (L Z X : Fin n) : initial.Limit (three L Z X) L :=
  ⟨.here,rfl,rfl⟩

theorem onPath (L Z X l D M : Fin n) : path.Limit (table L Z X l D M) L :=
  (((start L Z X).push l 2).push D 3).push M 4

/-- Supply all three fields of a marked row. The local test and the
child test use the very same ten-slot assignment. -/
theorem fields (sh : Small Γ L h d) (sk : Small Γ L k d) (sv : Small Γ L v d)
    (pair : Pf Γ (Probe.bad treeTest L Z X l D M i h k v) d)
    (why : Fits Γ (Probe.bad (.either p child) L Z X l D M i h k v) e) :
    Fits Γ (turn p L Z X l D M i) (max d e + 204) := by
  have lim := (onPath L Z X l D M).push i 5
  let u := (point.push 6).push 7
  have t : Fits Γ ((u.push 8).view (Probe.pack v k h i M D l L Z X)
      (.both treeTest (.either p child))) (max d e+24) :=
    Stage.both (u:=u.push 8) (f:=Probe.pack v k h i M D l L Z X)
      (p:=treeTest) (q:=.either p child) (done pair) why
  let w := (.both treeTest (.either p child) : P)
  have a := Stage.pick (j:=8) (p:=w) ((lim.push h 6).push k 7) sv t
  have b := Stage.pick (j:=7) (p:=.ex 8 w) (lim.push h 6) sk a
  exact (Stage.pick (j:=6) (p:=.ex 7 (.ex 8 w)) lim sh b).pad (by omega)

theorem terminal (sh : Small Γ L h d) (sk : Small Γ L k d) (sv : Small Γ L v d)
    (pair : Pf Γ (Probe.bad treeTest L Z X l D M i h k v) d)
    (hit : Pf Γ (Probe.bad p L Z X l D M i h k v) d) :
    Fits Γ (turn p L Z X l D M i) (d + 217) := by
  refine (fields (p:=p) sh sk sv pair (e:=d+13) ?_).pad (by omega)
  exact Stage.left (u:=((point.push 6).push 7).push 8)
    (f:=Probe.pack v k h i M D l L Z X) (p:=p) child (done hit)

theorem descend (p : P) (sh : Small Γ L h d) (sk : Small Γ L k d) (sv : Small Γ L v d)
    (pair : Pf Γ (Probe.bad treeTest L Z X l D M i h k v) d)
    (hit : Pf Γ (Probe.bad child L Z X l D M i h k v) d) :
    Fits Γ (turn p L Z X l D M i) (d + 206) := by
  refine (fields (p:=p) sh sk sv pair (e:=d+2) ?_).pad (by omega)
  exact Stage.right (u:=((point.push 6).push 7).push 8)
    (f:=Probe.pack v k h i M D l L Z X) (q:=child) p (done hit)

def initialTest : P := .ex 5 (.ex 6 (.both pairTest (flag 5)))

private theorem matchAt {p q : P} (sr : Small Γ L r d) (sb : Small Γ L b₀ d)
    (pair : Pf Γ (origin p L Z X l D M r b₀) d)
    (hit : Pf Γ (origin q L Z X l D M r b₀) d) :
    Fits Γ (path.view (table L Z X l D M) (.ex 5 (.ex 6 (.both p q)))) (d+144) := by
  unfold origin at pair hit
  have lim := onPath L Z X l D M
  have t := Stage.both (u:=root) (f:=Fin.cases b₀ (Fin.cases r (table L Z X l D M)))
    (p:=p) (q:=q) (done pair) (done hit)
  unfold root point at t
  have a := Stage.pick (j:=6) (p:=.both p q) (lim.push r 5) sb t
  have b := Stage.pick (j:=5) (p:=.ex 6 (.both p q)) lim sr a
  exact Fits.pad b (by omega)

theorem matchRoot (sr : Small Γ L r d) (sb : Small Γ L b₀ d)
    (pair : Pf Γ (origin pairTest L Z X l D M r b₀) d)
    (hit : Pf Γ (origin (flag 5) L Z X l D M r b₀) d) :
    Fits Γ (path.view (table L Z X l D M) initialTest) (d+144) :=
  matchAt (p:=pairTest) (q:=flag 5) sr sb pair hit

private theorem bindWitness {U : HF.Formula (m+1)}
    (x : Fin n) (nx : Pf Γ (number x) e)
    (h : Fits Γ (rename (Fin.cases x f) U) d) :
    Fits Γ (rename f (ex (andF (number 0) U))) (max e d+36) := by
  rw [Line.rename_ex]
  apply Fits.some (d:=max e d+24) x
  have k : atSlot x ∘ Fin.cases 0 (Fin.succ ∘ f) = Fin.cases x f :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [Line.rename_comp,k,Line.rename_and,Line.rename_number]
  exact (done nx).and h

theorem search (nz : Pf Γ (number Z) e) (nl : Pf Γ (number L) e)
    (h : Fits Γ (initial.view (three L Z X) p) d) :
    Fits Γ (rename (fun _ => X) (Line.searchF p)) (max d e+72) := by
  unfold Line.searchF
  refine Fits.pad (bindWitness (d:=max e d+36) Z nz ?_) (by omega)
  exact bindWitness (d:=d) L nl h

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailSearch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailDepth
section


/-! # Controlling the price of the row tested after each register assignment -/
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

open private Line.ScreenDepth.Ready Line.ScreenDepth.Ready.form
  Line.ScreenDepth.Ready.assignAt Line.ScreenDepth.init Line.ScreenDepth.childCost
  Line.ScreenDepth.reportBound from Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth
open Line.ScreenDepth (cost)
variable {u : Stage B m} {p : P}

structure Prepared (u : Stage B m) : Prop where
  reg : Line.ScreenDepth.Ready u.reg
  lim : Line.ScreenDepth.Small u.lim 0

theorem Prepared.start : Prepared initial := ⟨Line.ScreenDepth.init,.var .here⟩

theorem Prepared.push (g : Prepared u) (i : Nat) : Prepared (u.push i) :=
  ⟨Line.ScreenDepth.Ready.assignAt g.reg i,g.lim.shifted⟩

theorem Prepared.bound (g : Prepared u) (f : Fin m → Fin n) (p : P) :
    depth (u.view f p) ≤ 1000 + 400 * cost p := by
  rw [Stage.view,depth_rename]
  exact Line.ScreenDepth.Ready.form g.reg g.lim p u.slots

def Local (p : P) : Prop := cost p ≤ 80000000

theorem tagLocal : Local badTag := by unfold Local; decide +kernel
theorem mpLocal : Local badMP := by unfold Local; decide +kernel
theorem childLocal : Local child := Line.ScreenDepth.childCost

theorem Local.price (h : Local p) :
    depth (Line.searchF (report p)) ≤ 2^245 := by
  have k := Line.ScreenDepth.reportBound p
  exact (Line.ScreenDepth.search_depth _).trans (by unfold Local at h; omega)

theorem Local.step (h : Local p) (v : Prepared u) (f : Fin m → Fin n) :
    depth (u.view f (MatrixEval.RejectPath.step p)) ≤ 2^50 := by
  apply (v.bound ..).trans
  have k := Line.ScreenDepth.reportBound p
  unfold Local at h
  simp only [report,cost] at k
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailDepth

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailChild
section



/-! # Reconstruct a marked child from the decoded rule and its operands. -/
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

namespace Loaded

def tag (a : Nat) : P := .eq (.var 7) (.lit a)
def directRule := P.both (.either (tag 29) (tag 30)) (flag 8)
def binaryRule := P.both (tag 28) (.either (flag 9) (flag 10))
def substRule := P.both (tag 31) (flag 10)
def pairRule := P.eq (.var 8) (MatrixEval.Coding.pair (.var 9) (.var 10))
def branch := P.both pairRule (.either binaryRule substRule)
def nestedRule := P.ex 9 (.ex 10 branch)

def loaded := ((point.push 6).push 7).push 8
def split := (loaded.push 9).push 10

variable {u : Stage B m} {x y : Fin n}

private theorem choose {q : P}
    (t : Pf Γ (u.view f p) d ∨ Pf Γ (u.view f q) d) :
    Fits Γ (u.view f (.either p q)) (d+13) := by
  rcases t with t | t
  · exact Stage.left q (done t)
  · exact (Stage.right p (done t)).pad (by omega)

private theorem commandSize (s : Fin 10 → Fin n) :
    depth (loaded.view s child) ≤ 2^245 := by
  have h : Prepared loaded :=
    (((((((Prepared.start.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
  have e := childLocal
  unfold Local at e
  exact (h.bound ..).trans (by omega)

theorem direct
    (test : Pf Γ (Probe.bad (tag 29) L Z X l D M i h k v) d ∨
      Pf Γ (Probe.bad (tag 30) L Z X l D M i h k v) d)
    (hit : Pf Γ (Probe.bad (flag 8) L Z X l D M i h k v) d) :
    Pf Γ (Probe.bad child L Z X l D M i h k v) (d+50) := by
  let s := Probe.pack v k h i M D l L Z X
  have a := choose (u:=loaded) (f:=s) (p:=tag 29) (q:=tag 30) test
  have z := Stage.both (q:=flag 8) a (done hit)
  exact (Stage.left nestedRule z).pad (e:=d+50) (by omega) (commandSize s)

def after (p : P) (L Z X l D M i h k v x y : Fin n) :=
  split.view (Fin.cases y (Fin.cases x (Probe.pack v k h i M D l L Z X))) p

def Uses (Γ : List (HF.Formula n)) (s : Fin 12 → Fin n) (d : Nat) :=
  (Pf Γ (split.view s (tag 28)) d ∧
    (Pf Γ (split.view s (flag 9)) d ∨ Pf Γ (split.view s (flag 10)) d)) ∨
  (Pf Γ (split.view s (tag 31)) d ∧ Pf Γ (split.view s (flag 10)) d)

theorem Uses.rules {s : Fin 12 → Fin n} (g : Uses Γ s d) :
    Fits Γ (split.view s (.either binaryRule substRule)) (d+50) := by
  rcases g with ⟨a,b⟩ | ⟨a,b⟩
  · exact (Stage.left substRule (Stage.both (done a) (choose b))).pad (by omega)
  · exact (Stage.right binaryRule (Stage.both (done a) (done b))).pad (by omega)

theorem nested (sx : Small Γ L x d) (sy : Small Γ L y d)
    (pair : Pf Γ (after pairRule L Z X l D M i h k v x y) d)
    (g : Uses Γ (Fin.cases y (Fin.cases x (Probe.pack v k h i M D l L Z X))) d) :
    Pf Γ (Probe.bad child L Z X l D M i h k v) (d+196) := by
  let s := Probe.pack v k h i M D l L Z X
  have lim : loaded.Limit s L :=
    ((((onPath L Z X l D M).push i 5).push h 6).push k 7).push v 8
  have k := Stage.both (p:=pairRule) (done pair) g.rules
  have r := Stage.pick (j:=10) (p:=branch) (lim.push x 9) sy k
  have t := Stage.pick (j:=9) (p:=.ex 10 branch) lim sx r
  exact (Stage.right directRule t).pad (e:=d+196) (by omega) (commandSize s)

end Loaded

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailChild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNative
section


/-! # Reading a nonterminal row of a certified path

Specialise the path law at the current index. Its existential witness
is both the operand named by the parent link and a marked entry.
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
open MP.Witness.Reach (pointMap diffMap onwardMap)
open private Line.rename_comp Line.rename_ex Line.rename_number Line.rename_num Line.rename_and
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {i t l M D k v x y : Fin n} {Q : HF.Formula n}

namespace Native

def tag (k : Fin n) (j : Nat) := ex (andF (.eq 0 k.succ) (numeralF 0 j))

def pair (v x y : Fin n) := (Definable.Formula.eq (.var 2)
  (.pair (.var 1) (.var 0))).compile (Fin.cases y (two x v))

def edge (k v y : Fin n) := (Definable.edge 1 0 2).compile (Fin.cases v (two k y))

end Native

set_option maxHeartbeats 4000000 in
theorem nativeNext (E : Order.EqEnv Γ)
    (step : Pf Γ (MP.Witness.Reach.step t l M D) 96)
    (ni : Pf Γ (number i) 512) (mark : Pf Γ (DecoderArithmetic.Path.point i l M D) 512)
    (diff : Pf Γ ((HF.Formula.eq i t).imp .bot) 0) (size : price Q + 64 ≤ K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (number y) 0 → Pf Δ (link (f i) y) 0 →
        Pf Δ (DecoderArithmetic.Path.point y (f l) (f M) (f D)) 0 →
        Pf Δ (rename f Q) d) : Pf Γ Q (d+1000) := by
  have a := step.allE i
  rw [rename,Line.rename_number,rename,pointMap,rename,diffMap,onwardMap] at a
  have s : Pf Γ (.imp (number i) (.imp (DecoderArithmetic.Path.point i l M D)
      (.imp (MP.Witness.Reach.different i t) (MP.Witness.Reach.onward i l M D)))) 98 :=
    a.enlarge (max_le le_rfl (fit ((MP.Witness.Reach.sizes t l M D).2.trans (by decide)))) le_rfl
  have next := ap (ap (ap s ni) mark) (MP.Witness.Reach.apart E diff)
  let P := MP.Witness.Reach.hop i l M D
  let R := number (0 : Fin (n+1))
  let L := link i.succ 0
  let W := DecoderArithmetic.Path.point 0 l.succ M.succ D.succ
  let Θ := P :: Γ.map (rename Fin.succ)
  have h : Pf Θ (andF R (andF L W)) 0 := get List.mem_cons_self
  have c : depth (andF R (andF L W)) ≤ 2100 := MP.Witness.Reach.hopSize i l M D
  have u := h.left (fit (c.trans (by decide)))
  have z := h.right (fit (c.trans (by decide)))
  have sm : price (andF L W) ≤ K := by rw [depth_and] at c; exact fit (by omega)
  let g := Force.comp (bind Γ P) (Force.comp (Force.addContext Θ R)
    (Force.comp (Force.addContext (R :: Θ) L) (Force.addContext (L :: R :: Θ) W)))
  have b := body g 0 (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have o := ((b.inlineProof (extra L (extra R (z.right sm)))).inlineProof
    (extra R (z.left sm))).inlineProof u
  exact pad (Deriv.exE (p:=P) (q:=Q) next o
    (Strong.room ((MP.Witness.Reach.onwardSize i l M D).trans (by decide))) size) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNative

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedLabel
section





/-! # Comparing the live tag register to a numeral

The native link reads the tag by one equality and one numeral graph.
The bounded compiler evaluates each side under its own strict bound.
Use the actual tag as both witnesses, since the two bounds are its
successor and the successor numeral. Identifying the register is
independent of the other registers pushed after the tag.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail.Loaded
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open YesMetaZFC.Logic FirstOrder
open MatrixEval (P Arg shift)
open MatrixEval.Limited (numeral)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_rename depth_ex)
open Source.Forcing.Arithmetic.Test (numeralF)
open MP.Witness.Reach (Base)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Hub.ClassCost
variable {n m d j : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
  {x y k L Z X l D M i h v : Fin n}

open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open Probe (same ltSucc cmp suc)

def litLimit (x : Fin n) (j : Nat) := cmp x (numeralF 0 (j+1))
def isLit (x : Fin n) (j : Nat) := ex (andF (numeralF 0 j) (.eq 0 x.succ))
def rightLit (x : Fin n) (j : Nat) := ex (andF (number 0) (andF (litLimit 0 j)
    (andF (isLit 0 j) (same x.succ 0))))
def label (x : Fin n) (j : Nat) := ex (andF (number 0) (andF (ltSucc 0 x.succ)
    (andF (same x.succ 0) (rightLit 0 j))))

theorem litLimitMap (f : Fin n → Fin m) (x : Fin n) (j : Nat) :
    rename f (litLimit x j) = litLimit (f x) j := by
  rw [litLimit,Probe.cmp,Line.rename_ex,Line.rename_and,Line.rename_number,
    Line.rename_ex,Line.rename_and,Probe.addSMap,Line.rename_num]
  rfl

theorem rightLitMap (f : Fin n → Fin m) (x : Fin n) (j : Nat) :
    rename f (rightLit x j) = rightLit (f x) j := by
  simp only [rightLit,isLit,Probe.same,Line.rename_ex,Line.rename_and,
    Line.rename_number,litLimitMap,Line.rename_num]
  rfl

theorem labelMap (f : Fin n → Fin m) (x : Fin n) (j : Nat) :
    rename f (label x j) = label (f x) j := by
  simp only [label,Probe.same,Line.rename_ex,Line.rename_and,
    Line.rename_number,Probe.ltSuccMap,rightLitMap]
  rfl

private theorem numeralShift (j : Nat) :
    shift (numeral (B:=B) j) = numeral (B:=N::B) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg MatrixEval.Limited.succ ih

theorem labelAt (s : Slots B [] n) (a : Variable B N) (l : Arg B) (ρ : Nat → Arg B)
    (r j : Nat) (t : ρ r = .bvar a) :
    compiled s l ρ (.eq (.var r) (.lit j)) = label (s.bound a) j := by
  simp only [compiled,MatrixEval.Limited.compile,MatrixEval.Limited.compareAt,
    MatrixEval.Limited.exLt,MatrixEval.Limited.bound,MatrixEval.Limited.graph,
    MatrixEval.Limited.wks,MatrixEval.Limited.prev,MatrixEval.Limited.top,t,
    SetArithmetic.formula,Probe.ltExpr]
  change ex (andF (number 0) (andF
    (cmp 0 (SetArithmetic.graph ArithmeticPath.canonical s.bind.bind.up 0
      (MatrixEval.Limited.succ (.bvar (.there (.there a))))))
    (andF (ex (andF (SetArithmetic.graph ArithmeticPath.canonical s.bind.up 0
      (.bvar (.there a))) (SetArithmetic.graph ArithmeticPath.canonical s.bind.up 0 (.bvar .here))))
    (ex (andF (number 0) (andF
      (cmp 0 (SetArithmetic.graph ArithmeticPath.canonical s.bind.bind.bind.up 0
        (shift (shift (numeral (j+1))))))
      (andF (ex (andF (SetArithmetic.graph ArithmeticPath.canonical s.bind.bind.up 0
        (numeral j)) (SetArithmetic.graph ArithmeticPath.canonical s.bind.bind.up 0 (.bvar .here))))
        (ex (andF (SetArithmetic.graph ArithmeticPath.canonical s.bind.bind.up 0 (.bvar (.there .here)))
          (SetArithmetic.graph ArithmeticPath.canonical s.bind.bind.up 0 (.bvar .here))))))))))) = _
  rw [numeralShift,numeralShift,Probe.sucGraph,Probe.varGraph,Probe.varGraph,
    Probe.numGraph,Probe.numGraph,Probe.varGraph,Probe.varGraph]
  rfl

open AddSeed (Pf get pad extra ap)
open Values (carry fit)
open Probe (literalSizeAll)

private theorem litSize (x : Fin n) (j : Nat) (hj : j ≤ 31) :
    depth (litLimit x j) ≤ 2000 := by
  have a := Probe.ltGraphSize x (Q:=numeralF 0 (j+1))
    ((literalSizeAll ..).trans (by omega))
  rw [Probe.ltGraph,Line.rename_num] at a
  exact a

theorem labelSize (x : Fin n) (j : Nat) (hj : j ≤ 31) : depth (label x j) ≤ 2200 := by
  have a : depth (ltSucc (0 : Fin (n+1)) x.succ) ≤ 1000 := by
    have r := depth_rename (SetArithmetic.two 0 x.succ) (ltSucc 0 1)
    rw [Probe.ltSuccMap] at r
    exact r.le.trans (by decide +kernel)
  have b := litSize (0 : Fin (n+2)) j hj
  have c := literalSizeAll (0 : Fin (n+3)) j
  simp only [label,rightLit,isLit,Probe.same,depth_ex,depth_and,AddAdvance.numDepth,depth]
  omega

/-- The literal bound is evaluated at the successor of its value. -/
private theorem litGuard (A : Base Γ) (hj : j ≤ 31) (lit : Pf Γ (numeralF x j) 0)
    (nx : Pf Γ (number x) 512) : Pf Γ (litLimit x j) 70000 := by
  refine pad (Values.pickSucc (p:=litLimit x j) (e:=69000) A.facts.data nx
    ((litSize x j hj).trans (by decide)) ?_) (by decide)
  intro m Δ f i z nz s
  rw [litLimitMap]
  have g := carry i lit
  rw [Line.rename_num] at g
  have b := A.map i
  have h := AddAdvance.selfMember b.facts.data.basis.env (pad s (by decide))
  have w : Pf Δ (numeralF z (j+1)) 60 := by
    have u : Build Δ (numeralF z (j+1)) AddSeed.K 60 := by
      rw [numeralF]
      apply Build.one (d:=48) (f x)
      rw [Line.rename_and,Line.rename_num]
      exact (DecoderArithmetic.done g).and (DecoderArithmetic.done s)
    exact u (fit ((literalSizeAll ..).trans (by omega)))
  let P := HF.Formula.mem (f x) z
  have v : Pf (P :: Δ) (rename (atSlot z) (numeralF 0 (j+1))) 60 := by
    rw [Line.rename_num]
    exact extra P w
  have u := Probe.cmpFromGraph (Q:=numeralF 0 (j+1))
    (b.facts.map (Force.addContext Δ P)) (extra P (Values.num i nx)) (pad (extra P nz) (by decide))
    (get List.mem_cons_self) v ((literalSizeAll ..).trans (by omega))
  rw [Probe.ltGraph,Line.rename_num] at u
  exact pad (u.inlineProof h) (by decide)

private theorem sameSelf (E : AddSeed.Env Γ) (x : Fin n) :
    Build Γ (same x x) AddSeed.K 38 := by
  apply Build.one (d:=26) x
  rw [Line.rename_and]
  exact (DecoderArithmetic.done (E.refl x)).and (DecoderArithmetic.done (E.refl x))

private theorem writeLabel (A : Base Γ) (hj : j ≤ 31)
    (lit : Pf Γ (numeralF x j) 0) (nx : Pf Γ (number x) 512) :
    Pf Γ (label x j) 70168 := by
  have t := Probe.guardProof false A.facts nx (by intro h; contradiction)
  have g := litGuard A hj lit nx
  have E := A.facts.data.basis.env
  have eq := sameSelf E x
  have is : Build Γ (isLit x j) AddSeed.K 38 := by
    apply Build.one (d:=26) x
    rw [Line.rename_and,Line.rename_num]
    exact (DecoderArithmetic.done lit).and (DecoderArithmetic.done (E.refl x))
  have r : Build Γ (rightLit x j) AddSeed.K 70060 := by
    apply Build.one (d:=70048) x
    rw [Line.rename_and,Line.rename_number,Line.rename_and,litLimitMap,Line.rename_and]
    change Build Γ (andF (number x) (andF (litLimit x j) (andF _ _))) _ _
    have w := is.and eq
    have k : rename (atSlot x) (isLit 0 j) = isLit x j := by
      simp only [isLit,Line.rename_ex,Line.rename_and,Line.rename_num]
      rfl
    rw [k]
    exact (DecoderArithmetic.done nx).and ((DecoderArithmetic.done g).and w)
  have p : Build Γ (label x j) AddSeed.K 70144 := by
    apply Build.one (d:=70132) x
    rw [Line.rename_and,Line.rename_number,Line.rename_and,Probe.ltSuccMap,Line.rename_and,rightLitMap]
    exact (DecoderArithmetic.done nx).and ((DecoderArithmetic.done t).and (eq.and r))
  exact pad (p (fit ((labelSize x j hj).trans (by decide)))) (by decide)

private theorem literalFromTag (A : Base Γ) (hj : j ≤ 31)
    (t : Pf Γ (Native.tag k j) 0) : Pf Γ (numeralF k j) 10000 := by
  have sz : depth (Native.tag k j) ≤ 2000 := by
    have e := literalSizeAll (0 : Fin (n+1)) j
    simp only [Native.tag,depth_ex,depth_and,depth]
    omega
  refine pad (Probe.read (T:=numeralF k j) (e:=9000) t sz
    ((literalSizeAll ..).trans (by omega)) ?_) (by decide)
  intro Δ i a b
  rw [Line.rename_num]
  have E := (A.map i).facts.data.basis.env
  have c : AddAdvance.Agree Δ (fun _ : Fin 1 => 0) (fun _ => k.succ) 29 :=
    fun _ => ⟨pad a (by decide), E.symm a⟩
  have h := literalSizeAll (0 : Fin 1) j
  have u := AddAdvance.congrFull E (numeralF 0 j) (by omega) _ _ c (by decide)
  rw [Line.rename_num,Line.rename_num] at u
  exact pad (ap u b) (by omega)

theorem labelFromTag (A : Base Γ) (hj : j ≤ 31) (t : Strong.Pf Γ (Native.tag k j) 0) :
    Strong.Pf Γ (label k j) (2^220) := by
  let P := Native.tag k j
  let Q := numeralF k j
  let R := number k
  let i := Force.addContext Γ P
  let a := Force.addContext (P :: Γ) Q
  let b := Force.addContext (Q :: P :: Γ) R
  have L := literalFromTag (k:=k) (A.map i) hj (get List.mem_cons_self)
  have B := (A.map i).map a
  have N := Probe.literalNumber (x:=k) B.facts hj (get List.mem_cons_self)
  have z := writeLabel (x:=k) (B.map b) hj (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have u := (z.inlineProof N).inlineProof L
  have r := u.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact Strong.pad (r.inlineProof t) (by omega)

/-- A register remains readable at any stage at which it denotes the
same bound variable, including under pushes of unrelated registers. -/
theorem tagView {u : Stage B m} {f : Fin m → Fin n}
    (a : Variable B N) (reg : u.reg 7 = .bvar a) (val : f (u.slots.bound a) = k)
    (A : Base Γ) (hj : j ≤ 31) (t : Strong.Pf Γ (Native.tag k j) 0) :
    Strong.Pf Γ (u.view f (tag j)) (2^220) := by
  rw [Stage.view,tag,labelAt _ a _ _ _ _ reg,labelMap,val]
  exact labelFromTag A hj t

def Reads (u : Stage B m) (f : Fin m → Fin n) (k : Fin n) :=
  ∃ a : Variable B N, u.reg 7 = .bvar a ∧ f (u.slots.bound a) = k

theorem Reads.push {u : Stage B m} {f : Fin m → Fin n} (t : Reads u f k)
    (x : Fin n) (r : Nat) (h : 7 ≠ r) : Reads (u.push r) (Fin.cases x f) k := by
  obtain ⟨a,reg,val⟩ := t
  refine ⟨.there a,?_,val⟩
  change MatrixEval.Limited.assign u.reg r 7 = _
  rw [MatrixEval.Limited.assign,if_neg h,reg]
  rfl

theorem Reads.view {u : Stage B m} {f : Fin m → Fin n} (t : Reads u f k)
    (A : Base Γ) (hj : j ≤ 31) (g : Strong.Pf Γ (Native.tag k j) 0) :
    Strong.Pf Γ (u.view f (tag j)) (2^220) := by
  obtain ⟨a,reg,val⟩ := t
  exact tagView a reg val A hj g

theorem atTag (v k h i M D l L Z X : Fin n) :
    Reads loaded (Probe.pack v k h i M D l L Z X) k :=
  ⟨.there .here,rfl,rfl⟩

theorem tagBefore (A : Base Γ) (hj : j ≤ 31) (t : Strong.Pf Γ (Native.tag k j) 0) :
    Strong.Pf Γ (Probe.bad (tag j) L Z X l D M i h k v) (2^220) :=
  (atTag v k h i M D l L Z X).view A hj t

theorem tagAfter (A : Base Γ) (hj : j ≤ 31) (t : Strong.Pf Γ (Native.tag k j) 0) :
    Strong.Pf Γ (after (tag j) L Z X l D M i h k v x y) (2^220) := by
  have r := ((atTag v k h i M D l L Z X).push x 9 (by decide)).push y 10 (by decide)
  exact r.view A hj t

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail.Loaded
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedLabel

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedGraphLit
section



/-! # Literal operands of bounded expression comparisons

A closed literal is evaluated independently of the slot assignment.
Its graph test is exactly equality with the given numeral, and its
ceiling is the graph of the successor numeral. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (numeralF)
open AddSeed (Pf get ap pad extra)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (Arg E shift)
open MatrixEval.Limited (bound wks top prev graph numeral)
open Item1SchemaChallenge (sig)
open Search.Reflection (valueAt)
open MP.Witness.Reach (Base)
open Trail (Fits)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num
  from Hub.ClassCost

variable {B : SortContext sig} {n m d j : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n}

theorem literalTest (s : Slots B [] m) (f : Fin m → Fin n) (ρ : Nat → Arg B)
    (x : Fin n) (j : Nat) :
    test s.bind (Fin.cases x f) (graph (wks ρ) top (.lit j)) = Trail.Loaded.isLit x j := by
  rw [test,MatrixEval.Limited.graph,MatrixEval.Limited.top,SetArithmetic.formula,
    numGraph,varGraph]
  change rename (Fin.cases x f) (ex (andF (numeralF 0 j) (.eq 0 (0 : Fin (m+1)).succ))) = _
  rw [Line.rename_ex,Line.rename_and,Line.rename_num]
  rfl

theorem Value.literal (A : Base Γ) (hj : j ≤ 31) (nx : Pf Γ (number x) 512)
    (lit : Pf Γ (numeralF x j) 24) : Value Γ s f ρ (.lit j) x 70024 := by
  have c : ceiling s f (bound ρ (.lit j)) = numeralF 0 (j+1) := by
    rw [ceiling,bound,valueAt,← numeral.eq_2,numGraph]
  refine ⟨nx,?_,?_,?_⟩
  · rw [c]
    exact (literalSizeAll ..).trans (by omega)
  · let P := numeralF x j
    have t := Trail.Loaded.litGuard (x:=x) (A.map (Force.addContext Γ P)) hj
      (get List.mem_cons_self) (extra P nx)
    rw [c,ltGraph,Line.rename_num]
    exact t.inlineProof lit
  · rw [literalTest]
    have e := A.facts.data.basis.env.refl x
    refine Fits.pad (Trail.Fits.some (d:=48) x ?_) (by decide)
    rw [Line.rename_and,Line.rename_num]
    exact (Trail.done (lit.enlarge (by decide) le_rfl)).and
      (Trail.done (e.enlarge (by decide) le_rfl))

theorem literalRead (A : Base Γ) (hj : j ≤ 31)
    (lit : Pf Γ (test s.bind (Fin.cases x f) (graph (wks ρ) top (.lit j))) d) :
    Pf Γ (numeralF x j) (max d 9000 + 48) := by
  rw [literalTest] at lit
  have sm : depth (Trail.Loaded.isLit x j) ≤ 2000 := by
    have h := literalSizeAll (0 : Fin (n+1)) j
    rw [Trail.Loaded.isLit,depth_ex,depth_and,depth]
    omega
  refine Probe.read (T:=numeralF x j) (e:=9000) lit sm
    ((literalSizeAll ..).trans (by omega)) ?_
  intro Δ i b a
  rw [Line.rename_num]
  have E := (A.map i).facts.data.basis.env
  have c : AddAdvance.Agree Δ (fun _ : Fin 1 => 0) (fun _ => x.succ) 29 :=
    fun _ => ⟨pad a (by decide), E.symm a⟩
  have h := literalSizeAll (0 : Fin 1) j
  have u := AddAdvance.congrFull E (numeralF 0 j) (by omega) _ _ c (by decide)
  rw [Line.rename_num,Line.rename_num] at u
  exact pad (ap u b) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedGraphLit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeRead
section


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

namespace Native

theorem take {P : HF.Formula (n+1)} (h : Pf Γ (guard P) 0)
    (small : depth (guard P) ≤ 800) (size : price Q + 64 ≤ K)
    (body : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (number 0) 0 → Pf Δ P 0 → Pf Δ (rename Fin.succ Q) d) :
    Pf Γ Q (d+96) := by
  let R := number (0 : Fin (n+1))
  let T := andF R P
  let Θ := T :: Γ.map (rename Fin.succ)
  have t : Pf Θ T 0 := get List.mem_cons_self
  have c : price T ≤ K := by rw [DecoderArithmetic.Path.guard,depth_ex] at small; exact fit (by unfold T R; omega)
  have b := body (Force.comp (bind Γ T) (Force.comp (Force.addContext Θ R)
    (Force.addContext (R :: Θ) P))) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have a := (b.inlineProof (extra R (t.right c))).inlineProof (t.left c)
  exact pad (Deriv.exE (p:=T) (q:=Q) h a (Strong.room (small.trans (by decide))) size) (by omega)

theorem inside {P : HF.Formula (n+1)} (small : depth (guard P) ≤ 800) :
    depth P ≤ 800 := by rw [DecoderArithmetic.Path.guard,depth_ex,depth_and] at small; omega

theorem lifted {f : Fin n → Fin m} (size : price Q + 64 ≤ K) : price (rename f Q)+64 ≤ K := by
  rwa [price,depth_rename]

theorem fields {P R : HF.Formula n} (h : Pf Γ (andF P R) 0)
    (small : depth (andF P R) ≤ 800)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ P 0 → Pf Δ R 0 → Pf Δ Q d) : Pf Γ Q (d+48) := by
  have c := fit (small.trans (by decide))
  have b := body (Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) R))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((b.inlineProof (extra P (h.right c))).inlineProof (h.left c)) (by omega)

end Native

theorem nativeRead (h : Pf Γ (link i y) 0) (size : price Q + 64 ≤ K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ h k v, Pf Δ (number h) 0 → Pf Δ (number k) 0 → Pf Δ (number v) 0 →
        Pf Δ (Recognize.shape (f i) h k v) 0 → Pf Δ (Native.edge k v (f y)) 0 →
        Pf Δ (rename f Q) d) : Pf Γ Q (d+500) := by
  let P := andF (Recognize.shape i.succ.succ.succ 2 1 0) (Native.edge 1 0 y.succ.succ.succ)
  have small : depth (guard (guard (guard P))) ≤ 800 := linkSmall i y
  have a := Native.inside small
  have b := Native.inside a
  refine pad (Native.take (d:=d+240) h small size ?_) (by omega)
  intro Δ u nh p
  refine Native.take (d:=d+144) p a (Native.lifted size) ?_
  intro Θ v nk q
  refine Native.take (d:=d+48) q b (Native.lifted (Native.lifted size)) ?_
  intro Λ w nv r
  refine Native.fields r (Native.inside b) ?_
  intro Ω c shape edge
  have h1 := carry (Force.comp v (Force.comp w c)) nh
  have h2 := carry (Force.comp w c) nk
  have h3 := carry c nv
  rw [Line.rename_number] at h1 h2 h3
  rw [Line.rename_comp,Line.rename_comp]
  exact body (Force.comp u (Force.comp v (Force.comp w c))) 2 1 0 h1 h2 h3 shape edge

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeCases
section


/-! # Equality and the two choices of tag in a path link -/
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

namespace Native

def simple (k v y : Fin n) :=
  andF (orF (tag k 29) (tag k 30)) (same v y)

def side (k a b y : Fin n) := orF
  (andF (tag k 28) (orF (same a y) (same b y)))
  (andF (tag k 31) (same b y))

def fork (k v y : Fin n) :=
  guard (guard (andF (pair v.succ.succ 1 0) (side k.succ.succ 1 0 y.succ.succ)))

theorem edgeEq (k v y : Fin n) : edge k v y = orF (simple k v y) (fork k v y) := rfl

theorem edgeSize (k v y : Fin n) : depth (edge k v y) ≤ 800 := by
  have h := depth_rename (Fin.cases v (two k y))
    ((Definable.edge 1 0 2).compile (id : Fin 3 → Fin 3))
  rw [Children.renameFormula,Function.comp_id] at h
  exact h.le.trans (by decide +kernel)

theorem orSize {P R : HF.Formula n} (s : depth (orF P R) ≤ 800) :
    depth P ≤ 800 ∧ depth R ≤ 800 := by
  change depth ((P.imp .bot).imp R) ≤ 800 at s
  simp only [depth] at s
  constructor <;> omega

theorem andSize {P R : HF.Formula n} (s : depth (andF P R) ≤ 800) :
    depth P ≤ 800 ∧ depth R ≤ 800 := by
  rw [depth_and] at s
  constructor <;> omega

theorem casesAt {P R : HF.Formula n} (h : Pf Γ (orF P R) 0)
    (small : depth (orF P R) ≤ 800) (size : price Q + 64 ≤ Strong.K)
    (a : Pf (P :: Γ) Q d) (b : Pf (R :: Γ) Q d) : Pf Γ Q (d+24) := by
  let neg := Q.imp .bot
  have u : Pf (neg :: Γ) neg 0 := get List.mem_cons_self
  have v : Pf (P :: neg :: Γ) Q d := a.weaken (by
    intro z g
    rcases List.mem_cons.mp g with rfl | j
    · exact List.mem_cons_self
    exact .tail _ (.tail _ j))
  have no := (ap (extra P u) v).impI
  have out := (extra neg h).mp no
  have bad := u.mp ((b.impI.weaken (Θ:=neg :: Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · obtain ⟨p,r⟩ := orSize small
    have bound : 9000 ≤ Strong.K := by decide
    simp only [neg,price,depth] at size ⊢
    omega
  omega

theorem equalAt (E : Order.EqEnv Γ) (h : Pf Γ (same x y) 0) :
    Pf Γ (.eq x y) 100 := by
  let P := andF (HF.Formula.eq 0 x.succ) (.eq 0 y.succ)
  have t : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have e := E.next P
  have c := Order.AtRank.trans (by decide) e
    (Order.AtRank.symm (by decide) e (t.left (of_decide_eq_true rfl)))
    (t.right (of_decide_eq_true rfl))
  exact pad (Deriv.exE (p:=P) (q:=.eq x y) h c (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

theorem unpackSimple (E : Order.EqEnv Γ) (h : Pf Γ (simple k v y) 0)
    (small : depth (simple k v y) ≤ 800) (size : price Q + 64 ≤ Strong.K)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      (Pf Δ (tag k 29) 0 ∨ Pf Δ (tag k 30) 0) → Pf Δ (.eq v y) 0 → Pf Δ Q d) :
    Pf Γ Q (d+172) := by
  refine fields (d:=d+124) h small ?_
  intro Δ c alt eq
  let L := HF.Formula.eq v y
  have t := equalAt (E.map c) eq
  let u := Force.comp c (Force.addContext Δ L)
  have w : Pf (L :: Δ) Q (d+24) := by
    refine casesAt (extra L alt) (andSize small).1 size ?_ ?_
    · exact body (Force.comp u (Force.addContext _ _))
        (.inl (get List.mem_cons_self)) (get (.tail _ List.mem_cons_self))
    · exact body (Force.comp u (Force.addContext _ _))
        (.inr (get List.mem_cons_self)) (get (.tail _ List.mem_cons_self))
  exact pad (w.inlineProof t) (by omega)

variable {a b : Fin n}

def Chosen (Γ : List (HF.Formula n)) (k a b y : Fin n) : Prop :=
  (Pf Γ (tag k 28) 0 ∧ (Pf Γ (.eq a y) 0 ∨ Pf Γ (.eq b y) 0)) ∨
  (Pf Γ (tag k 31) 0 ∧ Pf Γ (.eq b y) 0)

theorem unpackSide (E : Order.EqEnv Γ) (h : Pf Γ (side k a b y) 0)
    (small : depth (side k a b y) ≤ 800) (size : price Q + 64 ≤ Strong.K)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → Chosen Δ k a b y →
      Pf Δ Q d) : Pf Γ Q (d+196) := by
  obtain ⟨left,right⟩ := orSize small
  refine casesAt (d:=d+172) h small size ?_ ?_
  · let P := andF (tag k 28) (orF (same a y) (same b y))
    refine fields (d:=d+124) (get List.mem_cons_self) left ?_
    intro Δ g t s
    let u := Force.comp (Force.addContext Γ P) g
    refine casesAt (d:=d+100) s (andSize left).2 size ?_ ?_
    · let c := Force.addContext Δ (same a y)
      have r := equalAt ((E.map u).map c) (get (p:=same a y) List.mem_cons_self)
      have k' := Force.comp (Force.comp u c) (Force.addContext _ (.eq a y))
      have z := body k' (.inl ⟨extra _ (extra _ t),.inl (get List.mem_cons_self)⟩)
      exact pad (z.inlineProof r) (by omega)
    · let c := Force.addContext Δ (same b y)
      have r := equalAt ((E.map u).map c) (get (p:=same b y) List.mem_cons_self)
      have k' := Force.comp (Force.comp u c) (Force.addContext _ (.eq b y))
      have z := body k' (.inl ⟨extra _ (extra _ t),.inr (get List.mem_cons_self)⟩)
      exact pad (z.inlineProof r) (by omega)
  · let P := andF (tag k 31) (same b y)
    refine pad (fields (d:=d+100) (get List.mem_cons_self) right ?_) (by omega)
    intro Δ g t s
    let u := Force.comp (Force.addContext Γ P) g
    have r := equalAt (E.map u) s
    have z := body (Force.comp u (Force.addContext _ (.eq b y)))
      (.inr ⟨extra _ t,get List.mem_cons_self⟩)
    exact pad (z.inlineProof r) (by omega)

end Native

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeCases

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedRead
section



/-! # Recovering the operands of a bounded comparison

The register graph has a common equality witness. For a literal,
cut the graph into the context to reuse the numerical reading proof.
Pair transport uses a single congruence at the maximum of the two
input heights.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf ap pad)
open SetArithmetic (rename three Slots)
open MatrixEval (Arg)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open private Line.rename_pair
  from Hub.ClassCost
variable {B : SortContext sig} {n m d e : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z u v : Fin n}

theorem openRegister (A : Base Γ) (j : Nat) (i : Variable B N)
    (h : ρ j = .bvar i) (v : f (s.bound i) = y)
    (t : Pf Γ (test s.bind (Fin.cases x f) (graph (wks ρ) top (.var j))) 0) :
    Pf Γ (.eq x y) (2^225) := by
  rw [test,MatrixEval.Limited.graph,wks,h] at t
  change Pf Γ (rename (Fin.cases x f) (SetArithmetic.formula ArithmeticPath.canonical
    s.bind (.equal (.bvar (.there i)) (.bvar .here)))) _ at t
  rw [SetArithmetic.formula,varGraph,varGraph] at t
  subst y
  have eq := Trail.Native.equalAt (x:=f (s.bound i)) (y:=x) A.eq t
  exact pad (Order.AtRank.symm (by decide) A.eq eq) (by decide)

theorem openLiteral (A : Base Γ) (j : Nat) (hj : j ≤ 31)
    (t : Pf Γ (test s.bind (Fin.cases x f) (graph (wks ρ) top (.lit j))) 0) :
    Pf Γ (numeralF x j) (2^225) := by
  let P := test s.bind (Fin.cases x f) (graph (wks ρ) top (.lit j))
  have read := literalRead (s:=s) (f:=f) (ρ:=ρ) (x:=x) (d:=0)
    (A.map (Force.addContext Γ P)) hj (AddSeed.get List.mem_cons_self)
  have k : Pf (P :: Γ) (numeralF x j) 9048 := read.enlarge (by decide) le_rfl
  exact pad (k.inlineProof t) (by decide)

theorem shiftPair (A : Base Γ) (p : Pf Γ (pairF x y z) 0)
    (l : Pf Γ (.eq x u) d) (r : Pf Γ (.eq y v) e) :
    Pf Γ (pairF u v z) (max d e + 2^220) := by
  have a : Order.AtRank.Agree Strong.K Γ (three x y z) (three u v z) (max d e+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad l (by omega),pad (Order.AtRank.symm (by decide) A.eq l) (by omega)⟩
    · exact ⟨pad r (by omega),pad (Order.AtRank.symm (by decide) A.eq r) (by omega)⟩
    have g := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq z
    exact ⟨pad g (by omega),pad g (by omega)⟩
  have h := Order.AtRank.congr A.eq (pairF 0 1 2)
    (by rw [Commutative.pairDepth]; decide) _ _ a (by omega)
  rw [Line.rename_pair,Line.rename_pair,Commutative.pairDepth] at h
  exact pad (ap h p) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachModulus
section


/-! Extract divisibility from the guarded multiple test at a predecessor. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open AddSeed (Pf ap get extra pad raise)
open DecoderArithmetic
open Values (carry room fit bind closedMap)
open DecoderLookup (mpTest mpAssoc mpDist)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Hub.ClassCost
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i j x y z t l r M u v w X B D s O : Fin n}

open private Line.rename_prod from Hub.ClassCost
open private Unpair.prodDepth from Hub.CodeAddSeedMul

/-- Change all three slots of a multiplication graph at once. -/
theorem rewriteMul (A : Base Γ) (xu : Pf Γ (.eq x u) 1488) (yv : Pf Γ (.eq y v) 1488)
    (zw : Pf Γ (.eq z w) 1488) (p : Pf Γ (prodF x y z) 48) :
    Pf Γ (prodF u v w) 3400 := by
  have g : Order.AtRank.Agree AddSeed.K Γ (three x y z) (three u v w) 1493 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    · exact ⟨pad xu (by decide),Order.AtRank.symm (by decide) A.eq xu⟩
    · exact ⟨pad yv (by decide),Order.AtRank.symm (by decide) A.eq yv⟩
    · exact ⟨pad zw (by decide),Order.AtRank.symm (by decide) A.eq zw⟩
  have s := Order.AtRank.congr A.eq (prodF 0 1 2)
    (by rw [Unpair.prodDepth]; decide) _ _ g (by decide)
  rw [Line.rename_prod,Line.rename_prod,Unpair.prodDepth] at s
  exact pad (ap s p) (by decide)

theorem useSlot {U : HF.Formula (n+1)} (h : Pf Γ (ex U) d)
    (small : depth (ex U) ≤ 4000) (goal : depth p ≤ 4000)
    (body : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
       Pf Δ U 0 → Pf Δ (rename Fin.succ p) e) :
    Pf Γ p (max d e + 48) :=
  h.exE (body (bind Γ U) (get List.mem_cons_self)) (room small) (room goal)

namespace Multiple

def less (i l : Fin n) :=
  ex (ex (andF (.eq 1 i.succ.succ) (andF (.eq 0 l.succ.succ) (.mem 1 0))))

def inc (i u : Fin n) := ex (andF (.eq 0 i.succ) (successor 0 u.succ))

def mul (i x z : Fin n) := ex (ex (andF (inc i.succ.succ 1)
  (andF (.eq 0 x.succ.succ) (prodF 1 0 z.succ.succ))))

def eqn (i x M : Fin n) := ex (andF (mul i.succ x.succ 0) (.eq 0 M.succ))

def row (i M : Fin n) := ex (andF (number 0) (eqn i.succ 0 M.succ))

def positive (M : Fin n) :=
  ex (ex (andF (numeralF 1 0) (andF (.eq 0 M.succ.succ) (.mem 1 0))))

def check (l M : Fin n) := HF.Formula.all
  (.imp (number 0) (.imp (less 0 l.succ) (row 0 M.succ)))

theorem checkPrice (l M : Fin n) : price (check l M) ≤ AddSeed.K := by
  simp only [price, check, less, row, eqn, mul, inc, depth_ex, depth_and, depth,
    Unpair.prodDepth, AddAdvance.succDepth, AddAdvance.numDepth]
  decide

theorem atRow (b : Pf Γ (check l M) 24) (i : Fin n) :
    Pf Γ (.imp (number i) (.imp (less i l) (row i M))) 26 := by
  have a := b.allE i
  rw [rename,Line.rename_number,rename,less,row,eqn,mul,inc] at a
  simp only [Line.rename_and,Line.rename_ex,Line.rename_number,Line.rename_prod,rename] at a
  exact a.enlarge (max_le le_rfl (checkPrice l M)) le_rfl

theorem pick (A : Base Γ) (multi : Pf Γ (DecoderArithmetic.Path.multiple l M) 0)
    (nd : Pf Γ (number i) 512) (dd : Pf Γ (.mem i l) 0) : Pf Γ (row i M) 514 := by
  have c : Pf Γ (andF (positive M) (check l M)) 0 := multi
  have b : Pf Γ (check l M) 24 := c.right (by
    simp only [price, depth_and, positive, numeralF, empty, check, less, row, eqn, mul, inc,
      depth_ex, depth, Unpair.prodDepth, AddAdvance.succDepth, AddAdvance.numDepth]
    exact of_decide_eq_true rfl)
  have h := atRow b i
  have E := A.facts.data.basis.env
  have s : Build Γ (less i l) AddSeed.K 74 := by
    apply Build.two (d:=50) i l
    rw [Line.rename_and,Line.rename_and,rename,rename,rename]
    exact (done (E.refl i)).and ((done (E.refl l)).and (done dd))
  exact ap (ap h nd) (s (of_decide_eq_true rfl))

theorem align (A : Base Γ) (h : Pf Γ (inc i u) 24) (step : Pf Γ (successor i t) 24) :
    Pf Γ (.eq u t) 1488 := by
  refine useSlot (e:=1440) h (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ k g
  have E := (A.map k).facts.data.basis.env
  have c := Unpair.shiftSucc E (pad (g.left (of_decide_eq_true rfl)) (by decide))
    (g.right (of_decide_eq_true rfl))
  let p := successor i.succ u.succ
  have a : Pf (p :: Δ) p 24 := pad (get (d:=0) List.mem_cons_self) (by decide)
  exact (AddAdvance.sameSucc (E.push p) a (extra p (Values.succMap k step))).inlineProof c

end Multiple

open Multiple

local macro "multiPrice" : tactic =>
  `(tactic| (simp only [price, Multiple.eqn, Multiple.mul, Multiple.inc, depth_ex, depth_and, depth,
    Unpair.prodDepth, AddAdvance.succDepth, AddAdvance.numDepth]; decide))

theorem common (A : Base Γ) (multi : Pf Γ (DecoderArithmetic.Path.multiple l M) 0)
    (nd : Pf Γ (number i) 512) (dd : Pf Γ (.mem i l) 0) (step : Pf Γ (successor i t) 24) :
    Pf Γ (Div t M) (2^227) := by
  have h := Multiple.pick A multi nd dd
  refine pad (useSlot (p:=Div t M) (e:=3580) h (by multiPrice)
    ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro Δ k hx
  rw [divRename]
  have nx := hx.left (by multiPrice)
  have he := hx.right (by multiPrice)
  refine useSlot (e:=3532) he (by multiPrice)
    ((divSizeSmall ..).trans (by decide)) ?_
  intro Θ j hz
  rw [divRename]
  have zm := hz.right (by multiPrice)
  have mul := hz.left (by multiPrice)
  refine useSlot (e:=3484) mul (by multiPrice)
    ((divSizeSmall ..).trans (by decide)) ?_
  intro Ξ h pair
  rw [divRename]
  refine useSlot (e:=3436) pair (by multiPrice)
    ((divSizeSmall ..).trans (by decide)) ?_
  intro Ω o result
  rw [divRename]
  have g := Force.comp h o
  have f := Force.comp (Force.comp k j) g
  have r := result.right (by multiPrice)
  have succ := Values.succMap f step
  have c := Multiple.align (A.map f) (result.left (by multiPrice)) succ
  have z' : Pf Ω (.eq 2 M.succ.succ.succ.succ) 24 := carry g zm
  have p := rewriteMul (A.map f) (pad c (by decide))
    (pad (r.left (by multiPrice)) (by decide))
    (pad z' (by decide)) (r.right (by multiPrice))
  have n₁ := Values.num (Force.comp j g) nx
  exact divIntro (pad n₁ (by decide)) p

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachModulus
