import Hub.CodeSearchZero
import Hub.CodeSetupArithmetic
import Hub.CodeDecoderExchange
import Hub.CodeRecognizePacket
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticSplit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueInduction
section


/-! # Ground induction on the checked index of an iteration

Keep the condition, endpoint, and both graph names fixed throughout
the induction. Only the index needs a check. At each successor use the
live check of a predecessor supplied by the numerical case split.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Indices
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open Force Decide
open Decide.Numericity (Cases)
open private Force.trRename from Hub.CodeSiteTagRank
attribute [local irreducible] Force.tr checkAt

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b x y : Fin n} {σ : Fin 3 → Fin n}
open Line.Ground (beforeF inductionF progressiveF depth_induction)
open Foundation (close reopenAt)
open private Line.rename_number from Hub.ClassCost

def atCheck (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (a x : Fin n) :=
  (checkAt x a).imp ((named w x).imp (target w p σ x))

def claim (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (a : Fin n) :=
  (number a).imp (.all (atCheck (w.map Fin.succ) p.succ (Fin.succ ∘ σ) a.succ 0))

def earlier (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (a : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 a.succ) (claim (w.map Fin.succ) p.succ (Fin.succ ∘ σ) 0))

def stage (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) : HF.Formula n :=
  .all (.imp (earlier (w.map Fin.succ) p.succ (Fin.succ ∘ σ) 0)
    (claim (w.map Fin.succ) p.succ (Fin.succ ∘ σ) 0))

def allChecks (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) : HF.Formula n :=
  .all (claim (w.map Fin.succ) p.succ (Fin.succ ∘ σ) 0)

theorem renAt (f : Fin n → Fin m) (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (a x : Fin n) :
    rename f (atCheck w p σ a x) = atCheck (w.map f) (f p) (f ∘ σ) (f a) (f x) := by
  rw [atCheck,rename,renCheck,rename,renTarget]
  rfl

theorem renClaim (f : Fin n → Fin m) (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (a : Fin n) :
    rename f (claim w p σ a) = claim (w.map f) (f p) (f ∘ σ) (f a) := by
  rw [claim,rename,Line.rename_number,rename,renAt]
  rfl

theorem renEarlier (f : Fin n → Fin m) (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (a : Fin n) :
    rename f (earlier w p σ a) = earlier (w.map f) (f p) (f ∘ σ) (f a) := by
  rw [earlier,rename,rename,renClaim]
  rfl

theorem atDepth (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (a x : Fin n) :
    depth (atCheck w p σ a x) ≤ 432 := by
  have h := targetDepth w p σ x
  have c := checkDepth x a
  simp only [atCheck,named,depth]
  omega

theorem claimDepth (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (a : Fin n) :
    depth (claim w p σ a) ≤ 1001 := by
  have h := atDepth (w.map Fin.succ) p.succ (Fin.succ ∘ σ) a.succ 0
  have c : depth (number a) ≤ 1000 := of_decide_eq_true rfl
  simp only [claim,depth]
  omega

theorem useClaim {e : Nat} (u : Pf Γ (claim w p σ a) d)
    (na : Pf Γ (number a) e) (ck : Pf Γ (checkAt x a) e) (lx : Pf Γ (named w x) e) :
    Pf Γ (target w p σ x) (max d e + 5) := by
  have h := atDepth (w.map Fin.succ) p.succ (Fin.succ ∘ σ) a.succ 0
  have z := ((ap u na).allE x).enlarge
    (max_le le_rfl (Numericity.room (by rw [depth]; omega))) le_rfl
  rw [renAt] at z
  exact pad (ap (ap z ck) lx) (by omega)

theorem useEarlier (h : Pf Γ (earlier w p σ a) 512)
    (m : Pf Γ (.mem b a) 512) (nb : Pf Γ (number b) 512)
    (ck : Pf Γ (checkAt y b) 512) (ly : Pf Γ (named w y) 512) :
    Pf Γ (target w p σ y) 1024 := by
  have z := claimDepth (w.map Fin.succ) p.succ (Fin.succ ∘ σ) 0
  have t := (h.allE b).enlarge
    (max_le le_rfl (Numericity.room (by simp only [depth]; omega))) le_rfl
  rw [rename,renClaim] at t
  exact pad (useClaim (ap t m) nb ck ly) (by decide)

theorem advanceCheck (r : Rules Γ w p σ) (h : Pf Γ (earlier w p σ a) 512)
    (na : Pf Γ (number a) 512) (ck : Pf Γ (checkAt x a) 512)
    (lx : Pf Γ (named w x) 512) : Pf Γ (target w p σ x) (2^250) := by
  apply r.cases (sameContext Γ) a x na ck _ ((targetDepth ..).trans (by decide))
  · intro m Δ f i z
    rw [renTarget]
    exact start (r.map i) (carry i lx) z
  · intro m Δ f i b y mem nb read live step
    have prev := carry i h
    rw [renEarlier] at prev
    rw [renTarget]
    exact next (r.map i) live (carry i lx) step (useEarlier prev mem nb read live)

theorem progress (r : Rules Γ w p σ) : Pf Γ (stage w p σ) (2^250+16) := by
  let w' := w.map Fin.succ
  let w'' := w'.map Fin.succ
  let σ' := Fin.succ ∘ σ
  let σ'' := Fin.succ ∘ σ'
  let E := earlier w' p.succ σ' 0
  let D := number 0 :: E :: Γ.map (rename Fin.succ)
  let R := named w'' 0 :: checkAt 0 1 :: D.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ D := fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have j : Force.extend Fin.succ D R := fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have eh : Pf D (earlier w' p.succ σ' 0) 512 := get (.tail _ List.mem_cons_self)
  have nh : Pf D (number 0) 512 := get List.mem_cons_self
  have a := carry j eh
  have b := carry j nh
  rw [renEarlier] at a
  rw [Line.rename_number] at b
  have ck : Pf R (checkAt 0 1) 512 := get (.tail _ List.mem_cons_self)
  have nm : Pf R (named w'' 0) 512 := get List.mem_cons_self
  have out := advanceCheck (r.map (Force.comp i j)) a b ck nm
  change Pf R (target w'' p.succ.succ σ'' 0) (2^250) at out
  have at0 : Pf (D.map (rename Fin.succ)) (atCheck w'' p.succ.succ σ'' 1 0) (2^250+4) := by
    apply out.impI.impI.enlarge _ le_rfl
    have h := checkDepth (0 : Fin (n+2)) 1
    have t := targetDepth w'' p.succ.succ σ'' 0
    simp only [price,named,depth,K]
    omega
  have u : Pf (E :: Γ.map (rename Fin.succ)) (claim w' p.succ σ' 0) (2^250+10) := by
    apply at0.allI.impI.enlarge _ le_rfl
    have s := atDepth w'' p.succ.succ σ'' 1 0
    have t : depth (number (0 : Fin (n+1))) ≤ 1000 := of_decide_eq_true rfl
    simp only [price,depth,K]
    omega
  apply u.impI.allI.enlarge _ le_rfl
  have h := claimDepth w' p.succ σ' 0
  have t := claimDepth w'' p.succ.succ σ'' 0
  simp only [price,depth,K,E,earlier,w'',σ''] at h t ⊢
  omega

def predicate : HF.Formula 8 := claim ⟨1,2,3⟩ 4 (fun i => i.succ.succ.succ.succ.succ) 0

def ax : HF.Formula 0 := close (inductionF predicate)

def augment (Ω : List (HF.Formula 1)) := closedAtInput ax :: Ω

theorem predDepth : depth predicate ≤ 1001 := claimDepth ..

theorem insert {Ω : List (HF.Formula 1)} (h : Background Ω) : Background (augment Ω) :=
  h.consClosed (Foundation.ordinary predicate (by decide)
    (predDepth.trans (by decide))) le_rfl le_rfl

theorem run (r : Rules Γ w p σ) (law : Order.closed n ax ∈ Γ) :
    Pf Γ (allChecks w p σ) (2^250+17) := by
  let f : Fin 7 → Fin n := Fin.cases w.carrier
    (Fin.cases w.order (Fin.cases w.names (Fin.cases p σ)))
  have h := reopenAt (p:=inductionF predicate) f
    (by rw [depth_induction]; have := predDepth; omega) law
  simp only [inductionF,progressiveF,beforeF,predicate,rename,renClaim] at h
  have k : Pf Γ ((stage w p σ).imp (allChecks w p σ)) 14 := h
  exact ap k (progress r)

theorem atIndex (r : Rules Γ w p σ) (law : Order.closed n ax ∈ Γ)
    (na : Pf Γ (number a) T) (ck : Pf Γ (checkAt x a) T) (lx : Pf Γ (named w x) T) :
    Pf Γ (target w p σ x) (2^250+24) := by
  have z := claimDepth (w.map Fin.succ) p.succ (Fin.succ ∘ σ) 0
  have t := ((run r law).allE a).enlarge
    (max_le le_rfl (Numericity.room (by rw [depth]; omega))) le_rfl
  rw [renClaim] at t
  exact useClaim t na ck lx

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Indices
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueInduction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueDecide
section


/-! # Deciding an arbitrary index under two fixed iteration clauses

Below a condition forcing that x is numerical, a further condition
identifies x with a live check. Transfer the checked comparison along
that one equality. Keep the endpoint and both graph names fixed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Indices
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open Force Decide
open Decide.Numericity (Cases)
open private Force.trRename from Hub.CodeSiteTagRank
attribute [local irreducible] Force.tr checkAt

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b x y : Fin n} {σ : Fin 3 → Fin n}
open private Line.rename_comp from Hub.ClassCost
open Atoms.EqLogic (eqAt)
variable {q t : Fin n}

structure Facts (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  data : Foundation.Data Γ w
  cases : Cases Γ w
  decide : Decisions Γ w
  law : Order.closed n ax ∈ Γ

theorem Facts.map (s : Facts Γ w) (i : Force.extend f Γ Δ) : Facts Δ (w.map f) := by
  have h := i _ s.law
  rw [Order.closed,Line.rename_comp,
    show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from funext fun i => i.elim0] at h
  exact ⟨s.data.map i,Numericity.Cases.map s.cases i,Decisions.map s.decide i,h⟩

structure Rows (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (σ : Fin 3 → Fin n) (d : Nat) : Prop where
  valid : Pf Γ (Force.valid w p) T
  live (i : Fin 3) : Pf Γ (named w (σ i)) T
  first : Pf Γ (tr w p σ base) (T+d)
  step : Pf Γ (tr w p σ advance) (T+d)

theorem Rows.map (r : Rows Γ w p σ d) (i : Force.extend f Γ Δ) :
    Rows Δ (w.map f) (f p) (f ∘ σ) d :=
  ⟨carryValid i r.valid,fun j => carry i (r.live j),carryTr i r.first,carryTr i r.step⟩

theorem Rows.lower (r : Rows Γ w p σ d) (L : Laws Γ w)
    (v : Pf Γ (Force.valid w q) T) (l : Pf Γ (edge w q p) T) : Rows Γ w q σ (d+600) := by
  have e := pad l (Nat.le_add_right T 5)
  refine ⟨v,r.live,?_,?_⟩
  · exact pad (Force.down L (depthBase.trans (by decide)) r.valid v e r.first)
      (by have := depthBase; omega)
  · exact pad (Force.down L (depthAdvance.trans (by decide)) r.valid v e r.step)
      (by have := depthAdvance; omega)

private theorem fits {a b c : HF.Formula n}
    (ha : depth a ≤ 2^248) (hb : depth b ≤ 2^248) (hc : depth c ≤ 202)
    (w : Site n) (p : Fin n) :
    max (max (max K (price (a.imp c))) (price (b.imp (a.imp c))))
      (price ((Force.valid w p).imp (b.imp (a.imp c)))) ≤ K := by
  have e : depth (a.imp c) ≤ 2^248+1 :=
    Nat.add_le_add_right (max_le ha (hc.trans (by decide))) _
  have u : depth (b.imp (a.imp c)) ≤ 2^248+2 :=
    Nat.add_le_add_right (max_le (hb.trans (Nat.le_succ _)) e) _
  have v : depth ((Force.valid w p).imp (b.imp (a.imp c))) ≤ 2^248+3 :=
    Nat.add_le_add_right (max_le (by exact of_decide_eq_true rfl) u) _
  refine max_le (max_le (max_le le_rfl ?_) ?_) ?_ <;> unfold price K <;> omega

theorem checked (s : Facts Γ w) (r : Rows Γ w p σ d) (small : d ≤ T)
    (na : Pf Γ (number a) T) (ck : Pf Γ (checkAt x a) T) (lx : Pf Γ (named w x) T) :
    Pf Γ (target w p σ x) (2^250+33) := by
  let V := Force.valid w p
  let I := tr w p σ base
  let S := tr w p σ advance
  let D := S :: I :: V :: Γ
  have i : Force.extend id Γ D := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ (.tail _ h))
  have u : Facts D w := s.map i
  have k : Rules D w p σ := ⟨u.data,u.cases,get (.tail _ (.tail _ List.mem_cons_self)),
    get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩
  have m := atIndex k u.law (Order.extra S (Order.extra I (Order.extra V na)))
    (Order.extra S (Order.extra I (Order.extra V ck))) (Order.extra S (Order.extra I (Order.extra V lx)))
  apply (((m.impI.impI.impI.mp r.valid).mp r.first).mp r.step).enlarge
  · have z := targetDepth w p σ x
    have h := lowTr (a:=base) w p σ (depthBase.trans (by decide))
    have b := lowTr (a:=advance) w p σ (depthAdvance.trans (by decide))
    exact max_le (max_le (max_le (fits b h z w p) le_rfl) le_rfl) le_rfl
  · unfold T at *
    omega

theorem replaceIndex (s : Facts Γ w) (r : Rows Γ w p σ d)
    (lx : Pf Γ (named w x) T) (ly : Pf Γ (named w y) T) (e : Pf Γ (eqAt w p x y) T)
    (old : Pf Γ (target w p σ y) (2^250+33)) :
    Pf Γ (tr w p (Fin.cases x σ) test) (2^250+34) := by
  have h := pad r.valid (Nat.le_add_right T 64)
  have eqs : Congruence Γ w := s.data.congruence
  have left : ∀ i, Pf Γ (named w (Fin.cases x σ i)) (T+64) :=
    Fin.cases (pad lx (by decide)) (fun i => pad (r.live i) (by decide))
  have right : ∀ i, Pf Γ (named w (Fin.cases y σ i)) (T+64) :=
    Fin.cases (pad ly (by decide)) (fun i => pad (r.live i) (by decide))
  have same : ∀ i, Pf Γ (eqAt w p (Fin.cases x σ i) (Fin.cases y σ i)) (2^248) :=
    Fin.cases (pad e (by decide))
      (fun i => Congruence.refl eqs h (pad (r.live i) (by decide)))
  have a := Congruence.relate eqs h left right same
  have t := a.flip.transfer s.data.order eqs le_rfl h (depthTest.le.trans (by decide))
  rw [depthTest] at t
  exact pad (ap t old) (by decide)

theorem refute (s : Facts Γ w) (r : Rows Γ w q σ d) (small : d ≤ 5000)
    (lx : Pf Γ (named w x) T) (num : Pf Γ (tr w q (Fin.cases x σ) (number 0)) (2^248))
    (no : Pf Γ (tr w q (Fin.cases x σ) (N test)) 512) :
    Pf Γ .bot (2^250+183) := by
  have u := num
  rw [Reflection.numeric] at u
  have pick := ap (ap (ap (s.decide (sameContext Γ) q x) r.valid) lx) u
  refine pad (openDecision (goal:=.bot) (d:=2^250+39) (of_decide_eq_true rfl) pick ?_) (by decide)
  intro m Δ f i a y t v l na ck ly eq
  have S := s.map i
  have R := (r.map i).lower S.data.order v l
  have z := checked S R (by unfold T; omega) na ck ly
  have h := replaceIndex (x:=f x) S R (carry i lx) ly eq z
  have neg := carryTr i no
  rw [show f ∘ Fin.cases x σ = Fin.cases (f x) (f ∘ σ) from funext (Fin.cases rfl fun _ => rfl)]
    at neg
  have sm : depth (N test) ≤ B+4 := by rw [depth,depthTest]; decide
  have b := Force.mp sm neg (pad v (by decide)) (pad l (by decide)) h
  unfold tr at b
  exact b

theorem atName (s : Facts Γ w) (r : Rows Γ w p σ d) (small : d ≤ 4400)
    (lx : Pf Γ (named w x) T) (num : Pf Γ (tr w p (Fin.cases x σ) (number 0)) 512) :
    Pf Γ (tr w p (Fin.cases x σ) test) (2^250+196) := by
  have sm : depth (N (N test)) ≤ B+4 := by simp only [depth,depthTest]; decide
  have nn : Pf Γ (tr w p (Fin.cases x σ) (N (N test))) (2^250+193) := by
    refine belowI (a:=N test) (b:=.bot) (d:=2^250+183) sm ?_
    intro m Δ f i q v l no
    have h := s.map i
    have u := r.map i
    have t := u.lower h.data.order (pad v (by decide)) (pad l (by decide))
    have z := decisionDown h.data.order (u:=number (0 : Fin 4)) (of_decide_eq_true rfl) (pad u.valid (by decide))
      t.valid (pad l (by decide)) (pad (carryTr i num) (by decide))
    rw [show f ∘ Fin.cases x σ = Fin.cases (f x) (f ∘ σ) from funext (Fin.cases rfl fun _ => rfl)]
      at no z
    have b := refute h t (by omega) (carry i lx) z no
    unfold tr
    exact b
  have z := feed (a:=test) (σ:=Fin.cases x σ) (d:=T+80*depth test+80) s.data.order r.valid
    sm (depthTest.le.trans (by decide)) nn
    (fun l v t => stable l v (depthTest.le.trans (by decide)) t)
  rw [depthTest] at z
  exact pad z (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Indices
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueDecide

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueLaw
section


/-! # A closed forced comparison principle for iteration graphs

For arbitrary names for the endpoint and the two graphs, the initial
and successor clauses imply agreement at every numerical index. This
uses one ordinary ground induction and no forced Separation instance.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Indices
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open Force Decide
open Decide.Numericity (Cases)
open private Force.trRename from Hub.CodeSiteTagRank
attribute [local irreducible] Force.tr checkAt

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b x y : Fin n} {σ : Fin 3 → Fin n}

def indices : HF.Formula 3 := .all (.imp (number 0) test)
def clauses := base.imp (advance.imp indices)
def law : HF.Formula 0 := .all (.all (.all clauses))

theorem depthIndices : depth indices ≤ 1002 := by
  have h : depth (number (0 : Fin 4)) ≤ 1000 := of_decide_eq_true rfl
  simp only [indices,depth,depthTest]
  omega

theorem depthClauses : depth clauses ≤ 1004 := by
  have a := depthBase
  have b := depthAdvance
  have c := depthIndices
  simp only [clauses,depth]
  omega

theorem depthLaw : depth law ≤ 1007 := by
  have h := depthClauses
  simp only [law,depth]
  omega

theorem allIndices (s : Facts Γ w) (r : Rows Γ w p σ 600) :
    Pf Γ (tr w p σ indices) (2^250+212) := by
  have sm : depth ((number (0 : Fin 4)).imp test) ≤ B+4 := by
    have h := depthIndices
    rw [indices,depth] at h
    unfold B; omega
  refine forallI (u:=.imp (number 0) test) (d:=2^250+206)
    (depthIndices.trans (by decide)) ?_
  intro m Δ f i x live
  refine belowI (a:=number 0) (b:=test) (d:=2^250+196) sm ?_
  intro k Θ g j q v l num
  have a := (s.map i).map j
  have b := ((r.map i).map j).lower a.data.order (pad v (by decide)) (pad l (by decide))
  rw [show g ∘ Fin.cases x (f ∘ σ) = Fin.cases (g x) (g ∘ f ∘ σ) from
    funext (Fin.cases rfl fun _ => rfl)] at num ⊢
  exact atName (x:=g x) a b (by decide) (pad (carry j live) (by decide)) num

theorem forceClauses (s : Facts Γ w) (p : Fin n) (σ : Fin 3 → Fin n)
    (live : ∀ j, Pf Γ (named w (σ j)) 512) :
    Pf Γ (tr w p σ clauses) (2^250+232) := by
  have sm : depth (advance.imp indices) ≤ B+4 := by
    have h := depthClauses
    rw [clauses,depth] at h
    unfold B; omega
  refine belowI (a:=base) (b:=advance.imp indices) (d:=2^250+222)
    (depthClauses.trans (by decide)) ?_
  intro m Δ f i q v _ init
  refine belowI (a:=advance) (b:=indices) (d:=2^250+212) sm ?_
  intro k Θ g j t vt l step
  have S := (s.map i).map j
  have z := Force.down S.data.order (depthBase.trans (by decide))
    (pad (carryValid j v) (by decide)) (pad vt (by decide)) (pad l (by decide)) (carryTr j init)
  refine allIndices S ⟨pad vt (by decide),?_,?_,pad step (by decide)⟩
  · intro a
    exact pad (carry (Force.comp i j) (live a)) (by decide)
  · exact pad z (by have h := depthBase; unfold T; omega)

theorem forceLaw (s : Facts Γ w) (p : Fin n) :
    Pf Γ (tr w p Fin.elim0 law) (2^250+250) := by
  have h := depthClauses
  refine forallI (u:=.all (.all clauses)) (d:=2^250+244) (depthLaw.trans (by decide)) ?_
  intro m Δ f i z lz
  refine forallI (u:=.all clauses) (d:=2^250+238) (by simp only [depth,B]; omega) ?_
  intro k Θ g j y ly
  refine forallI (u:=clauses) (d:=2^250+232) (by rw [depth]; unfold B; omega) ?_
  intro r Λ u t x lx
  apply forceClauses (((s.map i).map j).map t)
  exact Fin.cases lx (Fin.cases (carry t ly)
    (Fin.cases (carry (Force.comp j t) lz) fun a => a.elim0))

variable {Ω : List (HF.Formula 1)}

theorem setupFacts (i : Atoms.Equation.Instances Ω) (h : closedAtInput ax ∈ Ω) :
    Facts (atSite (setupTheory Ω)) progressSite := by
  have F := setupFamily Ω
  have k := setupChecks i F
  have a := setupSite i
  exact ⟨a.data,(setupNumbers k).cases,DecisionInput.expand (setupDecision a F k),
    .tail _ (Order.Compose.source (k:=11) (setupKept h))⟩

theorem setup {g : Fin 12 → Fin n} (i : Atoms.Equation.Instances Ω)
    (h : closedAtInput ax ∈ Ω) (e : Force.extend g (atSite (setupTheory Ω)) Γ) (p : Fin n) :
    Pf Γ (tr (progressSite.map g) p Fin.elim0 law) (2^250+250) :=
  forceLaw ((setupFacts i h).map e) p

theorem built {g : Fin 12 → Fin n}
    (e : Force.extend g (atSite (setupTheory (withCollection (augment Ω)))) Γ) (p : Fin n) :
    Pf Γ (tr (progressSite.map g) p Fin.elim0 law) (2^250+250) :=
  setup (collectionInputs _) (collectionKept List.mem_cons_self) e p

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Indices
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueLaw

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueInputs
section



/-! # Uniqueness from the single closed comparison principle

Instantiate the forced index law's source at the two unrelated graphs.
Apply the universal statement at the endpoint and read the final entries.
The pure environment contains only this law and the five equality laws.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Source
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open Iteration (inside test first advance testDepth)
variable {n : Nat} {Γ : List (HF.Formula n)} {g h u v y : Fin n}
open private renameId from Hub.CodeSetBlock

def theory := Indices.law :: NumberLaws.Pure.theory

theorem compareOutputs (law : Order.closed n Indices.law ∈ Γ)
    (num : Pf Γ (number y) 48) (init : Pf Γ (first y g h) 760)
    (step : Pf Γ (advance y g h) 8000) (l : Pf Γ (entry g y u) 96)
    (r : Pf Γ (entry h y v) 96) : Pf Γ (.eq u v) 8348 := by
  have a : Pf Γ (rename Fin.elim0 (universals 0 3 Indices.clauses)) 0 := get law
  have b : Pf Γ ((first y g h).imp ((advance y g h).imp (.all
      (.imp (number 0) (test y.succ g.succ h.succ 0))))) 6 :=
    Deriv.specialiseBlock (n:=0) (m:=3) (p:=Indices.clauses) (ρ:=Fin.elim0)
      a (three y g h) (fun i => i.elim0)
      (by have := Indices.depthClauses; unfold price K cap; omega)
  have z : Pf Γ ((number y).imp (test y g h y)) 8003 := by
    apply ((ap (ap b init) step).allE y).enlarge _ le_rfl
    simp only [price,depth,AddAdvance.numDepth,testDepth,K,cap]
    exact of_decide_eq_true rfl
  have t := ap z num
  have m : Pf (.mem (0 : Fin (n+1)) y.succ :: Γ.map (rename Fin.succ)) (.mem 0 y.succ) 0 :=
    get List.mem_cons_self
  have self : Pf Γ (inside y y) 6 :=
    m.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl
  have both := ap t self
  have p : Pf Γ ((entry g y u).imp ((entry h y v).imp (.eq u v))) (8009) :=
    ((both.allE u).allE v).enlarge
      (by simp only [price,depth_rename,depth,entryDepth]; exact of_decide_eq_true rfl) (by omega)
  exact pad (ap (ap p l) r) (by omega)

theorem method : Iteration.Opening.Method theory := by
  have law : Order.closed 0 Indices.law ∈ theory := by
    rw [Order.closed,show (Fin.elim0 : Fin 0 → Fin 0) = id from funext (fun i => i.elim0),
      renameId]
    exact List.mem_cons_self
  refine ⟨NumberLaws.Pure.basis.push _,?_⟩
  intro m Δ y g h u v save
  exact compareOutputs (save _ law)

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Source
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueInputs

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueClose
section


/-! # Uniqueness for arithmetic graphs from the closed index law -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Source
open Q5Bounds.Q5.Lower
open GroundMatrix.Terms.Addition (uniqueF)
open AddSeed (Pf)

theorem pureAdd : Pf theory uniqueF 8656 :=
  Iteration.proveAdd Iteration.addNext method

theorem pureMul :
    Pf (uniqueF :: theory) GroundMatrix.Terms.Multiplication.uniqueF 8656 :=
  Iteration.proveMul Iteration.mulNext method

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Source
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueClose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueFinal
section



/-! # Forced uniqueness from the checked-index argument

Cut uniqueness for addition into the proof for multiplication before
translation. Only equality, Extensionality and the closed comparison law
need forcing. The site supplies the last law by ground induction.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open GroundMatrix.Terms
open Force Decide
variable {n d : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}

attribute [local irreducible] Force.tr

theorem Source.productProof :
    Deriv Source.theory Multiplication.uniqueF Addition.cap 8659 := by
  apply (Source.pureAdd.cut Source.pureMul).enlarge _ le_rfl
  rw [price,depth,addDepth,Multiplication.uniqueDepth]
  exact of_decide_eq_true rfl

private theorem sourceDepth : ∀ u ∈ Source.theory, depth u ≤ 2^238 := by
  intro u hu
  simp only [Source.theory,NumberLaws.Pure.theory,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Indices.depthLaw.trans (by decide)
  all_goals exact of_decide_eq_true rfl

private theorem translateOne {φ : HF.Formula 0} (L : Laws Γ w)
    (v : Pf Γ (Force.valid w p) T)
    (h : ∀ u ∈ Source.theory, Pf Γ (tr w p Fin.elim0 u) (2^250+250))
    (t : Deriv Source.theory φ Addition.cap d) :
    Pf Γ (tr w p Fin.elim0 φ) (2^250+250+20*d) :=
  forceFromBound (cap:=2^238) (base:=3*T) (by decide) (by decide)
    (persistBound (by decide) (by decide)) (dneBound (by decide) (by decide))
    t (by decide) sourceDepth L v (fun i => i.elim0) h (by decide)

theorem ofIndices (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (v : Pf Γ (Force.valid w p) T)
    (law : Pf Γ (tr w p Fin.elim0 Indices.law) (2^250+250)) :
    Results Γ w p (2^250+173430) := by
  have e := equalities (h:=2^250+250) A C v (by decide)
  have h : ∀ u ∈ Source.theory, Pf Γ (tr w p Fin.elim0 u) (2^250+250) := by
    intro u hu
    simp only [Source.theory,NumberLaws.Pure.theory,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact law
    · exact e.refl
    · exact e.symm
    · exact e.trans
    · exact e.mem
    · exact e.ext
  exact ⟨pad (translateOne A.order v h Source.pureAdd) (by decide),
    translateOne A.order v h Source.productProof⟩

variable {Ω : List (HF.Formula 1)}

theorem setup {g : Fin 12 → Fin n} (i : Atoms.Equation.Instances Ω)
    (h : closedAtInput Indices.ax ∈ Ω) (e : Force.extend g (atSite (setupTheory Ω)) Γ)
    (v : Pf Γ (Force.valid (progressSite.map g) p) T) :
    Results Γ (progressSite.map g) p (2^250+173430) :=
  ofIndices ((setupSite i).data.map e) (NameClosure.map (NameClosure.atSite (orderInputs Ω)) e)
    v (Indices.setup i h e p)

theorem built {g : Fin 12 → Fin n}
    (e : Force.extend g (atSite (setupTheory (withCollection (Indices.augment Ω)))) Γ)
    (v : Pf Γ (Force.valid (progressSite.map g) p) T) :
    Results Γ (progressSite.map g) p (2^250+173430) :=
  setup (collectionInputs _) (collectionKept List.mem_cons_self) e v

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueFinal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchComparison
section



/-! # Numerical equation comparison from three fixed forcing tests

The input theory supplies all ground inductions. The uniqueness
argument uses the graph-index induction only in the ground theory. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 Force
variable {Ω : List (HF.Formula 1)}

abbrev input (Ω : List (HF.Formula 1)) := extra (ForcedUnique.Indices.augment Ω)

theorem inputBackground (h : Background Ω) : Background (base (input Ω)) :=
  background (extraBackground (ForcedUnique.Indices.insert h))

theorem uniqueAt (Ω : List (HF.Formula 1)) :
    Uniqueness (site (input Ω)) progressSite := by
  have law : closedAtInput ForcedUnique.Indices.ax ∈ base (input Ω) :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ List.mem_cons_self))))))))
  intro m Δ f i p v
  have t := ForcedUnique.setup (collectionInputs _) (collectionKept law) i v
  exact ⟨pad t.add (by decide), pad t.mul (by decide)⟩

theorem equationsAt (h : Fixed (site (input Ω)) progressSite) :
    Equations (site (input Ω)) progressSite := by
  intro B r σ x y
  exact combine (Ω:=ForcedUnique.Indices.augment Ω) h (uniqueAt Ω) σ x y

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchComparison

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowInputLabels
section



/-! # Numerical witnesses for the rule packet

Use the actual omega member of the region retained by the book.
The number 28 is constructed internally by 28 applications of
inductiveness. Keep the following three successive pairs for the
packet, using the reverse omega clause to type the last member.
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

open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic

private abbrev induct (w : Fin n) := LaverWA0.VonNeumannArithmetic.inductiveSet w

private def label (w : Fin n) (j : Nat) :=
  ex (andF (numeralF 0 j) (.mem 0 w.succ))

def ladder : HF.Formula 4 :=
  andF (andF (numeralF 3 28) (successor 3 2))
    (triple (successor 2 1) (successor 1 0) (number 0))

def labels : HF.Formula 0 := Prepared.telescope 0 4 ladder

private theorem raise (u : HF.Formula (n+1)) (a : D Γ p d) :
    D (u :: Γ.map (rename Fin.succ)) (rename Fin.succ p) d :=
  Quantified.push _ (a.subst Fin.succ)

private theorem labelSize {j : Nat} (w : Fin n) (hj : j ≤ 30) :
    price (label w j)+64 ≤ cap := by
  have h := Recognize.numeralSize hj (0 : Fin (n+1))
  rw [price,label,depth_ex,depth_and,depth]
  unfold cap
  omega

private theorem further (a : D Γ (induct w) 24) (u : D Γ (.mem x w) 24) :
    D Γ (ex (andF (successor x.succ 0) (.mem 0 w.succ))) 51 := by
  have h := a.right (of_decide_eq_true rfl)
  exact ((h.allE x).mp u).enlarge (of_decide_eq_true rfl) le_rfl

private theorem first (a : D Γ (induct w) 24) {j : Nat} (hj : j ≤ 28) :
    D Γ (label w j) (144 + 144*j) := by
  induction j with
  | zero =>
    rw [label,numeralF]
    exact (a.left (of_decide_eq_true rfl)).enlarge le_rfl (by decide)
  | succ j ih =>
    let t := andF (numeralF (0 : Fin (n+1)) j) (.mem 0 w.succ)
    let u := andF (successor (1 : Fin (n+2)) 0) (.mem 0 w.succ.succ)
    let Δ := t :: Γ.map (rename Fin.succ)
    let Θ := u :: Δ.map (rename Fin.succ)
    have b : D Δ t 0 := ax List.mem_cons_self
    have c : D Θ u 0 := ax List.mem_cons_self
    have low : price t ≤ cap := by
      have h := labelSize w (show j ≤ 30 by omega)
      rw [price,label,depth_ex] at h
      unfold t price
      omega
    have h : D Δ (ex u) 51 := further (raise t a) (b.right low)
    have v := raise u (b.left low)
    rw [Line.rename_num] at v
    have f := Recognize.nextNumeral (by omega) v (c.left (of_decide_eq_true rfl))
    have g : D Θ (rename Fin.succ (label w.succ (j+1))) 96 := by
      have lim := labelSize w.succ (show j+1 ≤ 30 by omega)
      unfold label at lim ⊢
      apply Deriv.exFresh
      · exact f.andI (c.right (of_decide_eq_true rfl)) (by
          rw [price,depth_ex] at lim
          unfold price
          omega)
      · omega
    have z : D Δ (label w.succ (j+1)) 144 :=
      h.exE g (of_decide_eq_true rfl) (labelSize _ (by omega))
    have lifted : D Δ (rename Fin.succ (label w (j+1))) 144 := by
      rw [label,Line.rename_ex,Line.rename_and,Line.rename_num]
      exact z
    exact ((ih (by omega)).exE lifted (labelSize w (by omega))
      (labelSize w (by omega))).enlarge le_rfl (by omega)

def domain (w : Fin n) : HF.Formula n := .all (Superhuge.both (.mem 0 w.succ) (number 0))

private theorem memberType (a : D Γ (domain w) 24) (u : D Γ (.mem x w) 24) :
    D Γ (number x) 51 := by
  have g : D Γ (Superhuge.both (.mem x w) (number x)) 26 :=
    (a.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap (g.left (of_decide_eq_true rfl)) u

private theorem make (t : D Γ (numeralF x 28) 24) (u : D Γ (successor x y) 24)
    (v : D Γ (successor y z) 24) {j : Fin n} (a : D Γ (successor z j) 24)
    (b : D Γ (number j) 51) :
    D Γ (rename Fin.elim0 labels) 171 := by
  let f : Fin 4 → Fin n := Fin.cases j (Fin.cases z (Fin.cases y (fun _ => x)))
  have k : D Γ (rename f ladder) 123 := by
    rw [ladder,triple,Line.rename_and,Line.rename_and,Line.rename_num,
      Line.rename_and,Line.rename_and,Line.rename_number]
    have q := v.andI (a.andI b (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    have r := Recognize.numeralSize (i:=28) (by decide) x
    have v₁ : depth (successor x y) ≤ 8 := of_decide_eq_true rfl
    have v₂ : depth (triple (successor y z) (successor z j) (number j)) ≤ 100 :=
      of_decide_eq_true rfl
    have v₃ : depth (andF (numeralF x 28) (successor x y)) ≤ 900 := by
      rw [depth_and]
      omega
    exact (t.andI u (by unfold price cap; omega)).andI q (by
      rw [price,depth_and]
      unfold cap
      unfold triple at v₂
      omega)
  have h := Prepared.closeBlock (r:=0) (m:=4) (f:=f) (u:=ladder) k
    (by decide +kernel)
  rw [show f ∘ Prepared.shiftSlots 0 4 = Fin.elim0 from funext fun i => i.elim0] at h
  exact h

theorem reduceLabels {a : HF.Formula (n+1)} (h : D Γ (ex a) d)
    (g : D (a :: Γ.map (rename Fin.succ)) (rename Fin.elim0 labels) e)
    (low : price (ex a)+64 ≤ cap) :
    D Γ (rename Fin.elim0 labels) (max d e+48) := by
  apply h.exE _ low (by rw [price,depth_rename]; decide +kernel)
  rw [Line.rename_comp,show Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
    from funext fun i => i.elim0]
  exact g

theorem fromDomain (a : D Γ (induct w) 24) (b : D Γ (domain w) 24) :
    D Γ (rename Fin.elim0 labels) 4224 := by
  let A := andF (numeralF (0 : Fin (n+1)) 28) (.mem 0 w.succ)
  let B := andF (successor (1 : Fin (n+2)) 0) (.mem 0 w.succ.succ)
  let C := andF (successor (1 : Fin (n+3)) 0) (.mem 0 w.succ.succ.succ)
  let F := andF (successor (1 : Fin (n+4)) 0) (.mem 0 w.succ.succ.succ.succ)
  let Δ := A :: Γ.map (rename Fin.succ)
  let Θ := B :: Δ.map (rename Fin.succ)
  let Φ := C :: Θ.map (rename Fin.succ)
  let Ψ := F :: Φ.map (rename Fin.succ)
  have x : D Δ A 0 := ax List.mem_cons_self
  have y : D Θ B 0 := ax List.mem_cons_self
  have z : D Φ C 0 := ax List.mem_cons_self
  have t : D Ψ F 0 := ax List.mem_cons_self
  have l := first a (j:=28) (by decide)
  have low : price A ≤ cap := by
    have o := labelSize w (j:=28) (by decide)
    rw [price,label,depth_ex] at o
    unfold price A
    omega
  have m : D Δ (ex B) 51 :=
    further (x:=0) (w:=w.succ) (raise A a) (x.right low)
  have r : D Θ (ex C) 51 :=
    further (x:=0) (w:=w.succ.succ) (raise B (raise A a)) (y.right (of_decide_eq_true rfl))
  have s : D Φ (ex F) 51 :=
    further (x:=0) (w:=w.succ.succ.succ) (raise C (raise B (raise A a))) (z.right (of_decide_eq_true rfl))
  have p := raise F (raise C (raise B (x.left low)))
  simp only [Line.rename_num] at p
  have q := memberType (x:=(0 : Fin (n+4))) (w:=w.succ.succ.succ.succ)
    (raise F (raise C (raise B (raise A b)))) (t.right (of_decide_eq_true rfl))
  have k : D Ψ (rename Fin.elim0 labels) 171 :=
    make (x:=3) (y:=2) (z:=1) (j:=0) p
      (raise F (raise C (y.left (of_decide_eq_true rfl))))
      (raise F (z.left (of_decide_eq_true rfl))) (t.left (of_decide_eq_true rfl)) q
  have i := reduceLabels s k (of_decide_eq_true rfl)
  have j := reduceLabels r i (of_decide_eq_true rfl)
  have o := reduceLabels m j (of_decide_eq_true rfl)
  exact reduceLabels l o (labelSize w (by decide))

end Q5Bounds.Frontend.SetProof.Row.Input
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowInputLabels
