import Hub.CodeRowMPReachModulusOpen
import Hub.CodeRowMPReachSyntax
import Hub.CodeRowTrailEnter
import Hub.CodeRowFlagCompare
import Hub.CodeRowTheory
import Hub.CodeRowTrailProof

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowReportRequest
section


/-! # Opening the registered root-pair test at its actual input

The request relation binds its own witnesses for the request, root,
and output. Move the pair graph along the three resulting equalities
before passing it to the path search. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o L Z X D M h : Fin n}

open DecoderArithmetic
open AddSeed (Pf get ap extra pad K)
open Values (carry room fit)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_plus from Hub.ClassCost
open private Unpair.plusDepth from Hub.CodeAddSeedMul

open Source.Forcing.Arithmetic.Test (pairF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (openTwo pairChange)
open private Line.rename_pair from Hub.ClassCost
variable {r' : Fin n} {P : HF.Formula n}

def requestRow (r X : Fin n) := ex (andF (number 0) (pairF 0 r.succ X.succ))

theorem rowSize (r X : Fin n) : depth (requestRow r X) ≤ 2000 := by
  rw [requestRow,depth_ex,depth_and,MP.Tag.size,AddAdvance.numDepth]
  decide

theorem rowMap (f : Fin n → Fin m) (r X : Fin n) :
    rename f (requestRow r X) = requestRow (f r) (f X) := by
  rw [requestRow,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_pair]
  rfl

theorem requestMini (A : Base Γ) (a : Probe.LineData Γ X r r' i h k v) :
    Pf Γ (requestRow r X) 6000 := by
  let core : HF.Formula (n+4) :=
    andF (.eq 1 3) (andF (.eq 0 r.succ.succ.succ.succ) (pairF 1 0 2))
  let body : HF.Formula (n+2) := andF (.eq 0 X.succ.succ) (ex (ex core))
  have m : Pf Γ (ex (andF (number 0) (ex body))) 0 := a.inputPair
  have z : depth (ex (andF (number 0) (ex body))) ≤ 2000 := by
    simp only [body,core,depth_ex,depth_and,MP.Tag.size,AddAdvance.numDepth,depth]
    decide
  refine pad (Probe.read (T:=requestRow r X) (e:=5900) m z (rowSize ..) ?_) (by decide)
  intro Δ e b g
  rw [rowMap]
  rw [depth_ex,depth_and] at z
  refine pad (Probe.read (T:=requestRow r.succ X.succ) (e:=5800) g (show depth (ex body) ≤ 2000 by omega)
    (rowSize ..) ?_) (by decide)
  intro Θ j o t
  rw [rowMap]
  unfold body at z
  rw [depth_ex,depth_and] at z
  refine pad (openTwo (T:=requestRow r.succ.succ X.succ.succ) (e:=5600)
    t (show depth (ex (ex core)) ≤ 2000 by omega) (rowSize ..) ?_) (by decide)
  intro Ξ l left right graph
  rw [rowMap]
  have B := A.map (Force.comp e (Force.comp j l))
  have eo : Pf Ξ (.eq 2 X.succ.succ.succ.succ) 24 := carry l o
  have nb : Pf Ξ (number 3) 24 := Values.num (Force.comp j l) b
  have u := pairChange (x:=1) (y:=0) (z:=2) (i:=3) (j:=r.succ.succ.succ.succ)
    (w:=X.succ.succ.succ.succ) (d:=48) B (pad left (by decide)) right
    (pad eo (by decide)) graph
  have t : Build Ξ (requestRow r.succ.succ.succ.succ X.succ.succ.succ.succ) AddSeed.K 5084 := by
    apply Build.one (d:=5072) 3
    rw [Line.rename_and,Line.rename_number,Line.rename_pair]
    exact (DecoderArithmetic.done nb).and (DecoderArithmetic.done u)
  exact pad (t (fit ((rowSize ..).trans (by decide)))) (by decide)

theorem requestOpen (A : Base Γ) (a : Probe.LineData Γ X r r' i h k v) (s : depth P ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ b, Pf Δ (number b) 0 → Pf Δ (pairF b (f r) (f X)) 0 →
        Strong.Pf Δ (rename f P) d) : Strong.Pf Γ P (d+2^230) := by
  let N := number (0 : Fin (n+1))
  let R := pairF 0 r.succ X.succ
  let T := andF N R
  let Δ := T :: Γ.map (rename Fin.succ)
  have e := Force.comp (Values.bind Γ T)
    (Force.comp (Force.addContext Δ N) (Force.addContext (N :: Δ) R))
  have t := body e 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have p : Strong.Pf Δ T 0 := Strong.get List.mem_cons_self
  have g : price T ≤ Strong.K := by
    simp only [T,N,R,price,depth_and,MP.Tag.size,AddAdvance.numDepth]
    decide
  have q : Strong.Pf Δ (rename Fin.succ P) (24+(24+d)) :=
    (t.inlineProof (Strong.extra N (p.right g))).inlineProof (p.left g)
  have u : Strong.Pf Γ (ex T) 6000 := (requestMini A a).enlarge (by decide) le_rfl
  exact Strong.pad (u.exE (q:=P) q (Strong.room ((rowSize r X).trans (by decide)))
    (by unfold price Strong.K;omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowReportRequest

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeOpen
section



/-! # Opening the line's own path

The decoder names the root twice. Transfer reachability to the input
root once and then open the three guarded parameters. Cut the numerical
guards into the context so the smaller arithmetic calculus can use them.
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

open MP.Witness.Reach (Base matrix matrixSize reachSize exactReach)
open DecoderArithmetic.Path (point)
open Definable (pairAt reach)
variable {X r r' h w : Fin n} {P : HF.Formula n}

private theorem rootPath (A : Base Γ) (a : Probe.LineData Γ X r r' i h k v) :
    Pf Γ (pairAt reach r i) 25000 := by
  have eq : Pf Γ (.eq r' r) 0 := a.matchRoot.enlarge (by decide) le_rfl
  have g : Order.AtRank.Agree Strong.K Γ (two r' i) (two r i) 5 := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0))
    · exact ⟨pad eq (by decide),Order.AtRank.symm (by decide) A.eq eq⟩
    · have u := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq i
      exact ⟨pad u (by decide),pad u (by decide)⟩
  have b := reachSize (0 : Fin 2) 1
  have t := Order.AtRank.congr A.eq (pairAt reach 0 1) (by unfold Strong.K; omega)
    _ _ g (by decide)
  rw [Children.renamePairAt,Children.renamePairAt] at t
  exact pad (ap t (a.path.enlarge (by decide) le_rfl)) (by omega)

private theorem openParameter {B : HF.Formula (n+1)} (h : Pf Γ (guard B) e)
    (small : depth (guard B) ≤ 2000) (size : depth P ≤ 2^245)
    (body : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      AddSeed.Pf Δ (number 0) 0 → Pf Δ B 24 → Pf Δ (rename Fin.succ P) d) :
    Pf Γ P (max e d + 72) := by
  let N := number (0 : Fin (n+1))
  let T := andF N B
  let Θ := T :: Γ.map (rename Fin.succ)
  have t : Pf Θ T 0 := get List.mem_cons_self
  have c : price T ≤ Strong.K := by
    rw [DecoderArithmetic.Path.guard,depth_ex] at small
    exact fit (by unfold T N; omega)
  have a := body (Force.comp (bind Γ T) (Force.addContext Θ N))
    (AddSeed.get List.mem_cons_self) (extra N (t.right c))
  exact pad (Deriv.exE (p:=T) (q:=P) h (a.inlineProof (t.left c))
    (Strong.room (small.trans (by decide))) (by unfold price Strong.K; omega)) (by omega)

set_option maxHeartbeats 4000000 in
private theorem originAndLaw (t : Pf Γ (matrix r i l M w) 24) :
    Pf Γ (DecoderArithmetic.Path.point r l M w) 96 ∧ Pf Γ (MP.Witness.Reach.step i l M w) 96 := by
  have s := matrixSize r i l M w
  have a := t.right (fit (s.trans (by decide)))
  rw [matrix,depth_and,depth_and,depth_and] at s
  have b : price (andF (DecoderArithmetic.Path.point r l M w) (andF (DecoderArithmetic.Path.point i l M w)
      (MP.Witness.Reach.step i l M w))) ≤ Strong.K := by
    apply fit
    rw [depth_and,depth_and]; omega
  have c : price (andF (DecoderArithmetic.Path.point i l M w) (MP.Witness.Reach.step i l M w)) ≤ Strong.K := by
    apply fit
    rw [depth_and]; omega
  exact ⟨pad (a.left b) (by decide),(a.right b).right c⟩

theorem openPath (A : Base Γ) (a : Probe.LineData Γ X r r' i h k v) (s : depth P ≤ 2^245)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ l M w, AddSeed.Pf Δ (number l) 0 → AddSeed.Pf Δ (number M) 0 →
        AddSeed.Pf Δ (number w) 0 → Pf Δ (DecoderArithmetic.Path.point (f r) l M w) 96 →
        Pf Δ (MP.Witness.Reach.step (f i) l M w) 96 → Pf Δ (rename f P) d) :
    Pf Γ P (d+2^230) := by
  have path := rootPath A a
  have small := reachSize r i
  rw [exactReach] at path small
  have inside {n} {b : HF.Formula (n+1)} (t : depth (guard b) ≤ 2000) : depth b ≤ 2000 := by
    rw [DecoderArithmetic.Path.guard,depth_ex,depth_and] at t
    omega
  have left := inside small
  have right := inside left
  refine pad (openParameter (d:=max 24 (max 24 d+72)+72) path small s ?_) (by omega)
  intro Δ g nl p
  refine openParameter (d:=max 24 d+72) p left (by rwa [depth_rename]) ?_
  intro Θ j nM q
  refine openParameter (d:=d) q right (by rwa [depth_rename,depth_rename]) ?_
  intro Λ u nw t
  obtain ⟨mark,law⟩ := originAndLaw t
  rw [Line.rename_comp,Line.rename_comp]
  exact body (Force.comp g (Force.comp j u)) 2 1 0
    (DecoderArithmetic.Values.num (Force.comp j u) nl)
    (DecoderArithmetic.Values.num u nM) nw mark law

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailObtain
section




/-! # Opening the request and the path before choosing the search bound

Only the local proof and its input need to be fixed before the path
parameters are known. The auxiliary search register Z can reuse w
since both report translations work at every value of that register. -/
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
  {B : SortContext sig} {f : Fin m → Fin n}

open SetArithmetic (three)

variable {x L Z X l D M i h k v r b₀ : Fin n} {p : P}

variable {t w : Fin n}

open MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (pairF)
variable {r' b z : Fin n}

open DecoderArithmetic.Values (num carry succMap)
open MP.Witness.Reach (marked stepMap)
open private Line.rename_pair from Hub.ClassCost

private theorem chooseLimit {Q : HF.Formula n} (nz : AddSeed.Pf Γ (number z) 0)
    (A : Base Γ) (line : Probe.LineData Γ X r r' i h k v)
    (a : depth Q ≤ 2^245) (nb : AddSeed.Pf Γ (number b) 0) (req : AddSeed.Pf Γ (pairF b r X) 0)
    (nl : AddSeed.Pf Γ (number l) 0) (nM : AddSeed.Pf Γ (number M) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (nD : AddSeed.Pf Γ (number D) 0)
    (s : AddSeed.Pf Γ (successor w D) 0)
    (root : Pf Γ (DecoderArithmetic.Path.point r l M w) 96)
    (path : Pf Γ (MP.Witness.Reach.step i l M w) 96)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ L, Setup Δ L (g w) (g X) (g l) (g D) (g M)
        (g w) (g r) (g r') (g b) (g i) (g h) (g k) (g v) →
      AddSeed.Pf Δ (.mem (g z) L) 0 → Pf Δ (rename g Q) d) :
    Pf Γ Q (d+2^234) := by
  let xs := [X,i,h,k,v,D,l,M,r,b,z]
  have terms : ∀ t ∈ xs, AddSeed.Pf Γ (number t) 0 := by
    simp only [xs,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true]
    exact ⟨line.input,line.node,line.head,line.label,line.payload,nD,nl,nM,line.root,nb,nz⟩
  refine above A xs nw terms (of_decide_eq_true rfl) a ?_
  intro m Δ g j L nL strict
  simp only [xs,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true] at strict
  obtain ⟨sX,si,sh,sk,sv,sD,sl,sM,sr,sb,sz⟩ := strict
  have rp := carry j req
  rw [Line.rename_pair] at rp
  have t := Strong.carry j path
  rw [stepMap] at t
  exact body j L ⟨line.map j,⟨nL,sX,si,sh,sk,sv⟩,num j nw,num j nl,num j nD,num j nw,
    num j nM,num j nb,succMap j s,sD,sl,sM,sr,sb,rp,marked j root,t⟩ sz

private theorem chooseNext {Q : HF.Formula n} (nz : AddSeed.Pf Γ (number z) 0)
    (A : Base Γ) (line : Probe.LineData Γ X r r' i h k v)
    (sm : depth Q ≤ 2^245)
    (nb : AddSeed.Pf Γ (number b) 0) (req : AddSeed.Pf Γ (pairF b r X) 0)
    (nl : AddSeed.Pf Γ (number l) 0) (nM : AddSeed.Pf Γ (number M) 0)
    (nw : AddSeed.Pf Γ (number w) 0)
    (root : Pf Γ (DecoderArithmetic.Path.point r l M w) 96)
    (path : Pf Γ (MP.Witness.Reach.step i l M w) 96)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ L D,
      Setup Δ L (g w) (g X) (g l) D (g M) (g w) (g r) (g r') (g b) (g i) (g h) (g k) (g v) →
      AddSeed.Pf Δ (.mem (g z) L) 0 → Pf Δ (rename g Q) d) : Pf Γ Q (d+2^234+1000) := by
  refine nextNumber (d:=d+2^234) A nw sm ?_
  intro z Ξ u e D nD s
  have rp := carry e req
  rw [Line.rename_pair] at rp
  have t := Strong.carry e path
  rw [stepMap] at t
  have si : depth (rename u Q) ≤ 2^245 := by rwa [depth_rename]
  refine chooseLimit (d:=d) (num e nz) (A.map e) (line.map e) si
    (num e nb) rp (num e nl) (num e nM) (num e nw) nD s (marked e root) t ?_
  intro k Y f j L y sz
  rw [Line.rename_comp]
  exact body (Force.comp e j) L (f D) y sz

private theorem chooseAll {Q : HF.Formula n} (nz : AddSeed.Pf Γ (number z) 0)
    (A : Base Γ)
    (line : Probe.LineData Γ X r r' i h k v) (sm : depth Q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ L Z l D M w b,
      Setup Δ L Z (g X) l D M w (g r) (g r') b (g i) (g h) (g k) (g v) →
      AddSeed.Pf Δ (.mem (g z) L) 0 → Pf Δ (rename g Q) d) : Pf Γ Q (d+2^234+1000+2^230+2^230) := by
  refine requestOpen (d:=d+2^234+1000+2^230) A line sm ?_
  intro m Δ f j b nb req
  have sm₁ : depth (rename f Q) ≤ 2^245 := by rwa [depth_rename]
  refine openPath (d:=d+2^234+1000) (A.map j) (line.map j) sm₁ ?_
  intro q Θ g o l M w nl nM nw root path
  rw [Line.rename_comp]
  have h₁ := Force.comp j o
  have sm₂ : depth (rename (g ∘ f) Q) ≤ 2^245 := by rwa [depth_rename]
  have rp := carry o req
  rw [Line.rename_pair] at rp
  refine chooseNext (d:=d) (num h₁ nz) (A.map h₁) (line.map h₁) sm₂ (num o nb) rp nl nM nw root path ?_
  intro k Y z m L D y sz
  rw [Line.rename_comp]
  exact body (Force.comp h₁ m) L (z w) (z l) D (z M) (z w) (z (g b)) y sz

/-- One limit suffices for every slot, even if the slots are not distinct. -/
theorem obtainSetup : Obtain := by
  intro n Γ X r r' i h k v p A line a body
  refine pad (chooseAll (d:=2^240+2^57) line.input A line (by rw [depth_rename]; exact a.price) ?_) (by decide)
  intro m Δ f j L Z l D M w b s _
  rw [Line.rename_comp]
  exact body j L Z l D M w b s

/-- The extra register z may code a proposed counterexample to a
substitution or renaming computation. It is chosen before the search
limit and after the line is known. -/
theorem searchAbove (lift : Lifted) (loc : Local p) (A : Base Γ)
    (line : Probe.LineData Γ X r r' i h k v) (nz : AddSeed.Pf Γ (number z) 0)
    (fail : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ L Z l D M, Probe.Bounded Δ L (g X) (g i) (g h) (g k) (g v) →
      AddSeed.Pf Δ (.mem (g z) L) 0 →
      Pf Δ (Probe.bad p L Z (g X) l D M (g i) (g h) (g k) (g v)) (2^239)) :
    Pf Γ (rename (fun _ => X) (Line.searchF (report p))) (2^241) := by
  refine pad (chooseAll (d:=2^240+2^57) nz A line (by rw [depth_rename]; exact loc.price) ?_)
    (by decide)
  intro m Δ g j L Z l D M w b s sz
  rw [Line.rename_comp]
  exact s.apply (A.map j) loc (fail j L Z l D M s.bound sz) (lift (A.map j) loc s)

theorem fromLifted (lift : Lifted) : Probe.Shared := shared obtainSetup lift

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailObtain

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailScanner
section




/-! # Both positive pairing comparisons of the search

All numerical premises have height zero in the extended context. The
resulting proof may therefore use the arithmetic rules at their own
rank. Instantiating its input list gives the required search proof.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing.Arithmetic.Test (pairF)
open MP.Witness.Reach (Base)
open Strong (Pf get)
open Loaded (loaded)
open MatrixEval.RejectPath (flag)
variable {n : Nat} {Γ : List (HF.Formula n)}

theorem comparisons : Comparisons := by
  constructor
  · intro n m Γ B u f x y z c a b A ready i j k nx ny nz g
    let rows := [number x, number y, number z, pairF x y z]
    have e : Force.extend id Γ (rows ++ Γ) :=
      fun p hp => List.mem_append_right _ (Force.sameContext Γ p hp)
    have row (j : Fin 4) : AddSeed.Pf (rows ++ Γ) (rows.get j) 0 :=
      AddSeed.get (List.mem_append_left Γ (List.get_mem rows j))
    have out := readOne (A.map e) ready i j k (row 0) (row 1) (row 2) (row 3)
    refine out.supplyAll (e:=0) le_rfl ?_
    simp only [rows,List.cons_append,List.nil_append,List.forall_mem_cons]
    exact ⟨nx,ny,nz,g,fun _ hz => get hz⟩
  · intro n Γ L Z X l D M i h k v t A ni nh nk nv nt inner outer
    let rows := [number h,number k,number v,number t,number i,pairF k v t,pairF h t i]
    have e : Force.extend id Γ (rows ++ Γ) :=
      fun p hp => List.mem_append_right _ (Force.sameContext Γ p hp)
    have row (j : Fin 7) : AddSeed.Pf (rows ++ Γ) (rows.get j) 0 :=
      AddSeed.get (List.mem_append_left Γ (List.get_mem rows j))
    let f := Probe.pack v k h i M D l L Z X
    have ready : Prepared loaded :=
      (((((((Prepared.start.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
    have out := readTwo (f:=f) (c:=5) (j:=6) (a:=7) (b:=8) (z:=i) (h:=h) (x:=k) (y:=v)
      (t:=t) (A.map e) ready ⟨.there (.there (.there .here)),rfl,rfl⟩
      ⟨.there (.there .here),rfl,rfl⟩ ⟨.there .here,rfl,rfl⟩ ⟨.here,rfl,rfl⟩
      (row 0) (row 1) (row 2) (row 3) (row 4) (row 5) (row 6)
    refine out.supplyAll (e:=0) le_rfl ?_
    simp only [rows,List.cons_append,List.nil_append,List.forall_mem_cons]
    exact ⟨nh,nk,nv,nt,ni,inner,outer,fun _ hz => get hz⟩

theorem scanner (ar : Flag.Arithmetic) : Probe.Shared :=
  fromLifted (comparisonsLifted ar comparisons)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailScanner

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTransferReport
section



/-! # Testing a proposed substitution or unary transfer table

The two extra reports are alternatives at the outer level of rejection.
Their table code z can be chosen after the current assignment is opened.
The path scanner then chooses its limit above z as well as the fields
of the line. No fixed maximum on table codes is imposed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test.Definable (pairAt reach)
open SetArithmetic (rename)
open GraphKit (depth_rename)
open Strong (Pf ap get extra pad carry)
open MatrixEval.RejectPath
open private Line.rename_number Line.rename_comp
  from Hub.ClassCost

open private observed observations scanLine from Hub.CodeRowFlagCompare
open private Line.ScreenDepth.cost_eq from Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth
variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n} {z : Fin n}
    {p : MatrixEval.P} {d : Nat}

def FailureAbove (p : MatrixEval.P) (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n) (z : Fin n) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ L Z l D M,
    Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    LineData Δ (g (f 12)) (g (f 16)) (g (f 7)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    AddSeed.Pf Δ (.mem (g z) L) 0 →
    Pf Δ (bad p L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4))) (2^239)

theorem contradictAbove (ar : Flag.Arithmetic) (loc : Trail.Local p)
    (path : Expand (report p) MatrixEval.reject d) (dh : d ≤ 2^230)
    (hf : Force.extend f seeded Γ) (nz : AddSeed.Pf Γ (number z) 0)
    (fail : FailureAbove p Γ f z) : Pf Γ .bot (2^242) := by
  let row := observed.map (rename f) ++ Γ
  have old : Force.extend id Γ row :=
    fun p hp => List.mem_append_right _ (Force.sameContext Γ p hp)
  have data : Force.extend f observed row :=
    fun _ hp => List.mem_append_left _ (List.mem_map_of_mem hp)
  have hit := Trail.searchAbove (p:=p) (Trail.comparisonsLifted ar Trail.comparisons)
    loc ((lookupBase.map hf).map old) (scanLine.map data) (DecoderArithmetic.Values.num old nz)
    (by
      intro m Δ g e L Z l D M b sz
      exact fail (Force.comp old e) L Z l D M b ((scanLine.map data).map e) sz)
  have ready : ∀ p ∈ row, Pf Γ p 288 := by
    intro p hp
    rcases List.mem_append.mp hp with u | u
    · obtain ⟨q,v,rfl⟩ := List.mem_map.mp u
      exact carry hf (observations _ v)
    exact get u
  have promote := path.search.reindex (fun _ => f 12)
  have report := promote.use (hit.supplyAll le_rfl ready)
    (by rw [depth_rename]; exact Rejection.searchSmall)
  have deny : Pf seeded ((Recognize.rejectAt 12).imp .bot) 24 :=
    extra _ (Recognize.noReject (rowOf lookupLaws))
  have h := carry hf deny
  rw [Recognize.rejectAt,rename,rename,Line.rename_comp] at h
  exact pad (ap h report) (by omega)

private theorem upUnary : Expand Unary.combined MatrixEval.reject 39 :=
  ((Expand.left Unary.combined (report TheoryCode.bad)).chain
    (Expand.left Unary.full MatrixEval.RejectRoot.Numeric.bad)).chain
    (Expand.left MatrixEval.RejectRoot.Numeric.combined MatrixEval.compareRoot)

private theorem localUnary : Trail.Local Unary.bad := by
  unfold Trail.Local
  rw [Line.ScreenDepth.cost_eq]
  decide +kernel

private theorem localInstance : Trail.Local Inst.bad := by
  unfold Trail.Local
  rw [Line.ScreenDepth.cost_eq]
  decide +kernel

theorem contradictUnaryTransfer (ar : Flag.Arithmetic) (hf : Force.extend f seeded Γ)
    (nz : AddSeed.Pf Γ (number z) 0) (fail : FailureAbove Unary.bad Γ f z) :
    Pf Γ .bot (2^242) :=
  contradictAbove ar localUnary ((Expand.right Inst.combined (report Unary.bad)).chain upUnary)
    (by decide) hf nz fail

theorem contradictInstance (ar : Flag.Arithmetic) (hf : Force.extend f seeded Γ)
    (nz : AddSeed.Pf Γ (number z) 0) (fail : FailureAbove Inst.bad Γ f z) :
    Pf Γ .bot (2^242) :=
  contradictAbove ar localInstance (((Expand.right MatrixEval.RejectChecks.plain (report Inst.bad)).chain
    (Expand.left Inst.combined (report Unary.bad))).chain upUnary) (by decide) hf nz fail

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTransferReport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTester
section


/-! # Reusable access to an arbitrarily large comparison test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test.Definable (pairAt reach)
open SetArithmetic (rename)
open GraphKit (depth_rename)
open Strong (Pf ap get extra pad carry)
open MatrixEval.RejectPath
open private Line.rename_number Line.rename_comp
  from Hub.ClassCost

variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n} {z : Fin n}
    {p : MatrixEval.P} {d : Nat}

def FailureAt (p : MatrixEval.P) (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n) (z : Fin n) (d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ L Z l D M,
    Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    LineData Δ (g (f 12)) (g (f 16)) (g (f 7)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    AddSeed.Pf Δ (.mem (g z) L) 0 →
    Pf Δ (bad p L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4))) d

/-- The table code and the context in which it is supplied may both
be chosen after the caller has installed the test. -/
structure Tester (p : MatrixEval.P) (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n) : Prop where
  run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} {z : Fin m} {d : Nat},
    Force.extend g Γ Δ → AddSeed.Pf Δ (number z) 0 →
    FailureAt p Δ (g ∘ f) z d → Pf Δ .bot (d+4096)

theorem Tester.map {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    (t : Tester p Γ f) (e : Force.extend g Γ Δ) : Tester p Δ (g ∘ f) :=
  ⟨fun h nz fail => t.run (Force.comp e h) nz fail⟩

theorem Tester.refute (t : Tester p Γ f) (nz : AddSeed.Pf Γ (number z) 0)
    (fail : FailureAt p Γ f z d) : Pf Γ .bot (d+4096) :=
  t.run (Force.sameContext Γ) nz fail

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTester

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTesterLaw
section



/-! # A uniform comparison law for later uses at arbitrary table codes -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test.Definable (pairAt reach)
open SetArithmetic (rename)
open GraphKit (depth_rename)
open Strong (Pf ap get extra pad carry)
open MatrixEval.RejectPath
open private Line.rename_number Line.rename_comp
  from Hub.ClassCost

open Prepared (telescope shiftSlots telescopeDepth)
open MatrixEval (P)
open GraphKit (depth depth_and)
open private Line.rename_ex Line.rename_and from Hub.ClassCost
namespace TestLaw
variable {n m d : Nat} {p : P} {Γ : List (HF.Formula n)}
  {f : Fin 17 → Fin n} {z L Z l D M : Fin n}

def fields (p : P) (f : Fin 17 → Fin n) (z L Z l D M : Fin n) :=
  andF (number L) (andF (.mem (f 12) L) (andF (.mem (f 11) L)
    (andF (.mem (f 6) L) (andF (.mem (f 5) L) (andF (.mem (f 4) L)
      (andF (.mem z L) ((bad p L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)).imp .bot)))))))

def statement (p : P) (f : Fin 17 → Fin n) (z : Fin n) :=
  telescope n 5 (fields p (shiftSlots n 5 ∘ f) (shiftSlots n 5 z) 4 3 2 1 0)

def law (p : P) (f : Fin 17 → Fin n) :=
  HF.Formula.all ((number 0).imp (statement p (Fin.succ ∘ f) 0))

theorem fieldsMap (g : Fin n → Fin m) :
    rename g (fields p f z L Z l D M) =
      fields p (g ∘ f) (g z) (g L) (g Z) (g l) (g D) (g M) := by
  simp only [fields,Line.rename_and,Line.rename_number,rename,badMap,Function.comp_apply]

theorem statementMap (g : Fin n → Fin m) :
    rename g (statement p f z) = statement p (g ∘ f) (g z) := by
  unfold statement
  simp only [telescope,Line.rename_ex,fieldsMap]
  rfl

theorem lawMap (g : Fin n → Fin m) :
    rename g (law p f) = law p (g ∘ f) := by
  rw [law,rename,rename,Line.rename_number,statementMap]
  rfl

theorem fieldsDepth (loc : Trail.Local p) :
    depth (fields p f z L Z l D M) ≤ 2^100 := by
  have a := Trail.Prepared.start
  have b := (((((((a.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
  have h : depth (bad p L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)) ≤
      1000 + 400 * Line.ScreenDepth.cost p :=
    b.bound (pack (f 4) (f 5) (f 6) (f 11) M D l L Z (f 12)) p
  have u : depth (number L) ≤ 1000 := of_decide_eq_true rfl
  unfold Trail.Local at loc
  simp only [fields,depth_and,depth]
  omega

theorem statementDepth (loc : Trail.Local p) : depth (statement p f z) ≤ 2^101 := by
  rw [statement,telescopeDepth]
  have h := fieldsDepth (f:=shiftSlots n 5 ∘ f) (z:=shiftSlots n 5 z)
    (L:=4) (Z:=3) (l:=2) (D:=1) (M:=0) loc
  omega

theorem lawDepth (loc : Trail.Local p) : depth (law p f) ≤ 2^102 := by
  have h := statementDepth (f:=Fin.succ ∘ f) (z:=0) loc
  have u : depth (number (0 : Fin (n+1))) ≤ 1000 := of_decide_eq_true rfl
  rw [law,depth,depth]
  omega

end TestLaw
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTesterLaw

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTesterUse
section


/-! # Using the saved comparison law

Open the five witnesses at the caller's actual table code. The proof
of the local failure may then use the seven bounds and the complete
decoded line at height zero. All those hypotheses are discharged
together, so their cost is paid once.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test.Definable (pairAt reach)
open SetArithmetic (rename)
open GraphKit (depth_rename)
open Strong (Pf ap get extra pad carry)
open MatrixEval.RejectPath
open private Line.rename_number Line.rename_comp
  from Hub.ClassCost

open Prepared (telescope shiftSlots telescopeDepth)
open MatrixEval (P)
open GraphKit (depth depth_and)
open private Line.rename_ex Line.rename_and from Hub.ClassCost
namespace TestLaw
variable {n m d : Nat} {p : P} {Γ : List (HF.Formula n)}
  {f : Fin 17 → Fin n} {z L Z l D M : Fin n}

open private observed observations scanLine from Hub.CodeRowFlagCompare

private theorem split {u v : HF.Formula n} (a : Pf Γ (andF u v) d)
    (s : depth (andF u v) ≤ 2^100) :
    Pf Γ u (d+24) ∧ Pf Γ v (d+24) ∧ depth v ≤ 2^100 := by
  have small : price (andF u v) ≤ Strong.K := by unfold price Strong.K; omega
  exact ⟨a.left small,a.right small,by rw [depth_and] at s; omega⟩

private theorem read (loc : Trail.Local p) (hf : Force.extend f seeded Γ)
    (a₀ : Pf Γ (fields p f z L Z l D M) 0)
    (fail : FailureAt p Γ f z d) : Pf Γ .bot (d+512) := by
  have s0 := fieldsDepth (f:=f) (z:=z) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) loc
  unfold fields at s0 a₀
  obtain ⟨v1,a1,s1⟩ := split a₀ s0
  obtain ⟨v2,a2,s2⟩ := split a1 s1
  obtain ⟨v3,a3,s3⟩ := split a2 s2
  obtain ⟨v4,a4,s4⟩ := split a3 s3
  obtain ⟨v5,a5,s5⟩ := split a4 s4
  obtain ⟨v6,a6,s6⟩ := split a5 s5
  obtain ⟨v7,a7,s7⟩ := split a6 s6
  let N := (bad p L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)).imp .bot
  let rows : List (HF.Formula n) := [number L, .mem (f 12) L, .mem (f 11) L,
    .mem (f 6) L, .mem (f 5) L, .mem (f 4) L, .mem z L, N]
  let Δ := rows ++ (observed.map (rename f) ++ Γ)
  have row (j : Fin 8) : AddSeed.Pf Δ (rows.get j) 0 :=
    AddSeed.get (List.mem_append_left _ (List.get_mem rows j))
  have h : Force.extend id Γ Δ :=
    fun _ i => List.mem_append_right _ (List.mem_append_right _ (Force.sameContext Γ _ i))
  have e : Force.extend f observed Δ :=
    fun _ i => List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem i))
  have no : Pf Δ N 0 := get (List.mem_append_left _ (List.get_mem rows (7 : Fin 8)))
  have b := fail h L Z l D M ⟨row 0,row 1,row 2,row 3,row 4,row 5⟩ (scanLine.map e) (row 6)
  refine pad ((ap no b).supplyAll (e:=288) le_rfl ?_) (by omega)
  intro u i
  rcases List.mem_append.mp i with hr|hr
  · clear i
    revert u
    simp only [rows,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨pad v1 (by decide),
      pad v2 (by decide),
      pad v3 (by decide),
      pad v4 (by decide),
      pad v5 (by decide),
      pad v6 (by decide),
      pad v7 (by decide),pad a7 (by decide)⟩
  rcases List.mem_append.mp hr with k|k
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp k
    exact carry hf (observations q hq)
  exact get k

theorem useAt (loc : Trail.Local p) (hf : Force.extend f seeded Γ)
    (a : Pf Γ (law p f) 0) (nz : AddSeed.Pf Γ (number z) 0)
    (fail : FailureAt p Γ f z d) : Pf Γ .bot (d+4096) := by
  have s : price (law p f) ≤ Strong.K := by
    have := lawDepth (f:=f) loc
    unfold price Strong.K
    omega
  have u := (a.allE z).enlarge (max_le le_rfl s) le_rfl
  rw [rename,Line.rename_number,statementMap] at u
  have h : Pf Γ (statement p f z) 3 := ap u (nz.enlarge (by decide) le_rfl)
  have sm : price (statement p f z)+64 ≤ Strong.K := by
    have := statementDepth (f:=f) (z:=z) loc
    unfold price Strong.K
    omega
  let g := shiftSlots n 5
  let W := fields p (g ∘ f) (g z) 4 3 2 1 0
  have e : Force.extend g Γ (W :: Γ.map (rename g)) := fun _ i => .tail _ (List.mem_map_of_mem i)
  refine pad (Prepared.openBlock (v:=.bot) (m:=5) (u:=W) (e:=d+512) h ?_ sm
    (of_decide_eq_true rfl)) (by omega)
  refine read (f:=g ∘ f) (z:=g z) (L:=4) (Z:=3) (l:=2) (D:=1) (M:=0) loc
    (Force.comp hf e) (get List.mem_cons_self) ?_
  intro k Θ σ j
  exact fail (Force.comp e j)

theorem tester (loc : Trail.Local p) (hf : Force.extend f seeded Γ)
    (a : Pf Γ (law p f) 0) : Tester p Γ f := by
  constructor
  intro m Δ g z d e nz fail
  have b := carry e a
  rw [lawMap] at b
  exact useAt loc (Force.comp hf e) b nz fail

end TestLaw
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTesterUse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTesterIntro
section


/-! # Introducing the uniform table test

A refutation of the existential statement would force every local
test to fail. The witnesses returned by a successful test are the
five actual parameters of that test, even if the context has grown.
The line scanner refutes simultaneous failure for the given numeral.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.TestLaw
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Strong (Pf ap get extra pad carry)
open MatrixEval.RejectPath
open MatrixEval (P)
open Prepared (shiftSlots telescope closeBlock)
open private renameId from Hub.CodeSetBlock

variable {n d : Nat} {Γ : List (HF.Formula n)} {p : P}
    {f : Fin 17 → Fin n} {z L Z l D M : Fin n} {a b : HF.Formula n}

private theorem attach (x : AddSeed.Pf Γ a 0) (y : price b ≤ Strong.K → Pf Γ b d)
    (room : price (andF a b) ≤ Strong.K) :
    Pf Γ (andF a b) (d+24) := by
  have r : price b ≤ Strong.K := by rw [price,depth_and] at room; unfold price; omega
  have u : Pf Γ a 0 := x.enlarge (by decide) le_rfl
  exact pad (u.andI (y r) room) (by omega)

private theorem collect (loc : Trail.Local p)
    (r : Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4)) (m : AddSeed.Pf Γ (.mem z L) 0)
    (t : Pf Γ ((bad p L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)).imp .bot) 0) :
    Pf Γ (fields p f z L Z l D M) 168 := by
  have h := fieldsDepth (f:=f) (z:=z) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) loc
  have sm : price (fields p f z L Z l D M) ≤ Strong.K := by unfold price Strong.K; omega
  exact attach r.nl (attach r.input (attach r.node (attach r.head
    (attach r.label (attach r.payload (attach m (fun _ => t))))))) sm

private theorem witness (loc : Trail.Local p) (x : Pf Γ (fields p f z L Z l D M) 168) :
    Pf Γ (statement p f z) 228 := by
  let e := shiftSlots n 5
  let q := fields p (e ∘ f) (e z) 4 3 2 1 0
  let r : Fin (n+5) → Fin n := Fin.cases M (Fin.cases D
    (Fin.cases l (Fin.cases Z (Fin.cases L id))))
  have y : Pf Γ (rename r q) 168 := by
    unfold q
    rw [fieldsMap]
    exact x
  have room : price (statement p f z) ≤ Strong.K := by
    have h := statementDepth (f:=f) (z:=z) loc
    unfold price Strong.K
    omega
  have t := closeBlock (r:=n) (m:=5) (u:=q) (f:=r) y room
  rw [show r ∘ e = id from funext (fun _ => rfl), renameId] at t
  exact t

private theorem failure (loc : Trail.Local p)
    (h : Pf Γ ((statement p f z).imp .bot) 0) : FailureAbove p Γ f z := by
  intro m Δ g ext L Z l D M r _ below
  let B := bad p L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4))
  let N := B.imp .bot
  have j := Force.addContext Δ N
  have t : Pf (N :: Δ) N 0 := get List.mem_cons_self
  have u := collect (f:=g ∘ f) (l:=l) (Z:=Z) (D:=D) (M:=M) loc
    (r.map j) (AddSeed.extra N below) t
  have y := carry ext h
  rw [rename,statementMap,rename] at y
  have no := ap (extra N y) (witness loc u)
  have b := fieldsDepth (f:=g ∘ f) (z:=g z) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) loc
  have c : depth B ≤ 2^100 := by
    simp only [fields,depth_and,depth,Function.comp_apply] at b
    unfold B
    omega
  apply no.impI.classical.enlarge
  · simp only [N,price,depth]
    unfold Strong.K
    omega
  · decide

theorem intro (ar : Flag.Arithmetic) (loc : Trail.Local p)
    (path : Expand (report p) MatrixEval.reject d) (dh : d ≤ 2^230)
    (hf : Force.extend f seeded Γ) : Pf Γ (law p f) (2^242+1000) := by
  let t := number (0 : Fin (n+1))
  let Δ := t :: Γ.map (rename Fin.succ)
  let b := statement p (Fin.succ ∘ f) 0
  let N := b.imp .bot
  have bind : Force.extend (Fin.succ ∘ f) seeded (N :: Δ) :=
    Force.comp hf (fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h)))
  have m : AddSeed.Pf (N :: Δ) (number 0) 0 := AddSeed.get (.tail _ List.mem_cons_self)
  have no := contradictAbove ar loc path dh bind m
    (failure loc (get (p:=N) List.mem_cons_self))
  have r : depth b ≤ 2^101 := statementDepth loc
  have u : depth t ≤ 1000 := (DecoderLookup.numberDepth ..).le.trans (by decide)
  apply no.impI.classical.impI.allI.enlarge
  · simp only [price,depth,N]
    unfold Strong.K
    omega
  · decide

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.TestLaw
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTesterIntro

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedOne
section


/-! # Reading the arithmetic successor from a compiled sum

The graph for the literal one provides an empty set and its successor.
Advance the zero row of addition by that successor. Uniqueness of the
sum identifies the output with the successor of the left argument.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (numeralF)
open AddSeed (Pf get pad)
open SetArithmetic (rename two)
open MP.Witness.Reach (Base)
open private Difference.addOne from Hub.CodeRowInputBook
variable {n : Nat} {Γ : List (HF.Formula n)} {x y z t : Fin n}

private theorem nextSum (A : Commutative.Facts Γ)
    (add : Pf Γ (plus x y z) 48) (e : Pf Γ (empty t) 24)
    (s : Pf Γ (successor t y) 24) : Pf Γ (successor x z) 24048 := by
  have nx := (Difference.guards add).1
  have zero := Unpair.sumZero A.data.basis.env (pad nx (by decide)) e
  refine Values.pickSucc (e:=24000) A.data nx (of_decide_eq_true rfl) ?_
  intro m Δ g u j _ r
  have B := A.map u
  have plusOne := Difference.addOne B.data (Unpair.plusMap u zero) (Values.succMap u s)
    (pad r (by decide))
  have eq := Unpair.LeftProof.sameAdd B.data B.compare (pad plusOne (by decide))
    (Unpair.plusMap u add)
  have E := B.data.basis.env
  have ag : AddAdvance.Agree Δ (two (g x) j) (two (g x) (g z)) 23000 := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · exact ⟨pad (E.refl _) (by decide),pad (E.refl _) (by decide)⟩
    exact ⟨pad eq (by decide),pad (E.symm eq) (by decide)⟩
  have h := AddAdvance.congrFull E (successor 0 1) (by decide +kernel) _ _ ag (by decide)
  exact pad (AddSeed.ap h r) (by decide +kernel)

private theorem fromOne (A : Commutative.Facts Γ) (add : Pf Γ (plus x y z) 0)
    (one : Pf Γ (numeralF y 1) 0) : Pf Γ (successor x z) 24096 := by
  rw [numeralF,numeralF] at one
  let L := andF (empty 0) (successor 0 y.succ)
  have u := Values.bind Γ L
  have a : Pf (L :: Γ.map (rename Fin.succ)) L 0 := get List.mem_cons_self
  have p := nextSum (A.map u) (pad (Unpair.plusMap u add) (by decide))
    (a.left (of_decide_eq_true rfl)) (a.right (of_decide_eq_true rfl))
  exact one.exE p (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem readSucc (A : Base Γ) (add : Strong.Pf Γ (plus x y z) 0)
    (one : Strong.Pf Γ (numeralF y 1) (2^225)) :
    Strong.Pf Γ (successor x z) (2^225+24096) := by
  let P := plus x y z
  let Q := numeralF y 1
  have u := Force.comp (Force.addContext Γ P) (Force.addContext _ Q)
  have a := fromOne (x:=x) (y:=y) (z:=z) (A.facts.map u)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have b : Strong.Pf (Q :: P :: Γ) (successor x z) 24096 := a.enlarge (by decide) le_rfl
  exact (b.inlineProof (Strong.extra P one)).inlineProof add

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedOne

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedInvertArith
section




/-! # Inversion for bounded arithmetic expressions

Open the operands in evaluation order and retain both graph size bounds.
The numeric operation is available as an assumption at the two actual
slots. For a literal one on the right, the continuation receives the
successor equation directly.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Strong (Pf extra pad get)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_rename)
open MatrixEval (Arg E Op shift)
open MatrixEval.Limited (wks top prev graph operation)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open private Line.rename_comp from Hub.ClassCost
open private twice from Hub.CodeRowTrailProof
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E}

abbrev BothOperands (Γ : List (HF.Formula n)) (s : Slots B [] m) (f : Fin m → Fin n)
    (ρ : Nat → Arg B) (z : Fin n) (a b : E)
    (R : ∀ {p}, Fin p → Fin p → Fin p → HF.Formula p) (d : Nat) :=
  ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
    Force.extend g Γ Δ → ∀ x y, Pf Δ (R x y (g z)) 0 →
    Pf Δ (test s.bind.bind (Fin.cases x (Fin.cases (g z) (g ∘ f)))
      (graph (wks (wks ρ)) top a)) 0 →
    Pf Δ (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases (g z) (g ∘ f))))
      (graph (wks (wks (wks ρ))) top b)) 0 →
    depth (test s.bind.bind (Fin.cases x (Fin.cases (g z) (g ∘ f)))
      (graph (wks (wks ρ)) top a)) ≤ 2^245 →
    depth (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases (g z) (g ∘ f))))
      (graph (wks (wks (wks ρ))) top b)) ≤ 2^245 →
    Pf Δ .bot d

private theorem openArith (op : Op) (R : ∀ {p}, Fin p → Fin p → Fin p → HF.Formula p)
    (decode : ∀ {l} {Δ : List (HF.Formula l)}, Base Δ → ∀ (x y z : Fin l) (g : Fin m → Fin l),
      AddSeed.Pf Δ (number x) 0 → AddSeed.Pf Δ (number y) 0 →
      Pf Δ (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases z g)))
        (operation prev top (shift (shift top)) op)) 0 → Pf Δ (R x y z) (2^222))
    (A : Base Γ)
    (t : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin op a b))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin op a b))) ≤ 2^245)
    (body : BothOperands Γ s f ρ z a b (@R) d) : Pf Γ .bot (d+2^226) := by
  rw [MatrixEval.Limited.graph] at t small
  refine pad (openBound (d:=d+2^222+240) t small le_rfl ?_) (by omega)
  intro n' Δ g j x nx l q sl sq
  refine openBound (d:=d+2^222) q sq le_rfl ?_
  intro n'' Θ u k y ny r h sr _
  have i := Force.comp j k
  have eq := twice g u z x f
  have l' := Strong.carry k l
  unfold test at l' sl
  rw [Line.rename_comp,eq] at l'
  rw [depth_rename] at sl
  rw [eq] at r sr h
  have recov := decode (A.map i) (u x) y (u (g z)) ((u ∘ g) ∘ f) (Values.num k nx) ny h
  let P := R (u x) y (u (g z))
  have j' := Force.comp i (Force.addContext Θ P)
  have w := body (g:=u ∘ g) j' (u x) y (get List.mem_cons_self)
    (extra P l') (extra P r) (by rw [test,depth_rename]; exact sl) sr
  exact pad (w.inlineProof recov) (by omega)

theorem openAdd (A : Base Γ)
    (t : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .add a b))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .add a b))) ≤ 2^245)
    (body : BothOperands Γ s f ρ z a b (@plus) d) : Pf Γ .bot (d+2^226) := by
  refine pad (openArith .add (@plus) (s:=s) (f:=f) (ρ:=ρ) (z:=z) (a:=a) (b:=b) ?_
    A t small body) (by exact le_rfl)
  intro l Δ C x y z g nx ny h
  change Pf Δ (rename _ (SetArithmetic.formula ArithmeticPath.canonical s.bind.bind.bind
    (operation (.bvar (.there .here)) (.bvar .here)
      (.bvar (.there (.there .here))) .add))) 0 at h
  rw [operationAdd,addOpMap] at h
  let P := addOp x y z
  have k := addOpTo (x:=x) (y:=y) (z:=z) (C.facts.map (Force.addContext Δ P))
    (AddSeed.extra P (AddSeed.pad nx (by decide))) (AddSeed.extra P (AddSeed.pad ny (by decide)))
    (AddSeed.get List.mem_cons_self)
  have k' : Pf (P :: Δ) (plus x y z) (2^222) := k.enlarge (by decide) le_rfl
  exact k'.inlineProof h

theorem openMul (A : Base Γ)
    (t : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .mul a b))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .mul a b))) ≤ 2^245)
    (body : BothOperands Γ s f ρ z a b (@prodF) d) : Pf Γ .bot (d+2^227) := by
  refine pad (openArith .mul (@prodF) (s:=s) (f:=f) (ρ:=ρ) (z:=z) (a:=a) (b:=b) ?_
    A t small body) (by omega)
  intro l Δ C x y z g nx ny h
  change Pf Δ (rename _ (SetArithmetic.formula ArithmeticPath.canonical s.bind.bind.bind
    (operation (.bvar (.there .here)) (.bvar .here)
      (.bvar (.there (.there .here))) .mul))) 0 at h
  rw [operationMul,mulOpMap] at h
  let P := mulOp x y z
  have k := mulOpTo (x:=x) (y:=y) (z:=z) (C.facts.map (Force.addContext Δ P))
    (AddSeed.extra P (AddSeed.pad nx (by decide))) (AddSeed.extra P (AddSeed.pad ny (by decide)))
    (AddSeed.get List.mem_cons_self)
  have k' : Pf (P :: Δ) (prodF x y z) (2^222) := k.enlarge (by decide) le_rfl
  exact k'.inlineProof h

theorem openSucc (A : Base Γ)
    (t : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .add a (.lit 1)))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .add a (.lit 1)))) ≤ 2^245)
    (body : ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
      Force.extend g Γ Δ → ∀ x, Pf Δ (successor x (g z)) 0 →
      Pf Δ (test s.bind.bind (Fin.cases x (Fin.cases (g z) (g ∘ f)))
        (graph (wks (wks ρ)) top a)) 0 →
      depth (test s.bind.bind (Fin.cases x (Fin.cases (g z) (g ∘ f)))
        (graph (wks (wks ρ)) top a)) ≤ 2^245 →
      Pf Δ .bot d) : Pf Γ .bot (d+2^227) := by
  refine pad (openAdd (s:=s) (f:=f) (ρ:=ρ) (z:=z) (a:=a) (b:=.lit 1)
    (d:=2^225+24096+d) A t small ?_) (by omega)
  intro l Δ g u x y sum left right sl _
  have one := openLiteral (s:=s.bind.bind)
    (f:=Fin.cases x (Fin.cases (g z) (g ∘ f))) (ρ:=wks (wks ρ)) (x:=y)
    (A.map u) 1 (by decide) right
  have su := readSucc (A.map u) sum one
  let P := successor x (g z)
  have v := Force.comp u (Force.addContext Δ P)
  have w := body (g:=g) v x (get List.mem_cons_self) (extra P left) sl
  exact w.inlineProof su

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedInvertArith

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagReadValue
section



/-! # Inverting the bounded product test for a marked address

Open the two occurrences of r · b + 1 starting with the quotient
register and then the multiplier register. At each opening, all prior
registers remain readable in the extended assignment. The last successor
exposes the address graph. The resulting eleven arithmetic rows contradict
a denial of the native product at the same output.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Strong (Pf pad get extra carry)
open SetArithmetic (Slots rename three)
open GraphKit (depth)
open MatrixEval (Arg E)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open Probe.Calc (test openRegister)
open private Line.rename_prod Line.rename_ex Line.rename_and
  from Hub.ClassCost
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a M q D : Fin n} {k : Nat}

open Probe.Calc (openSucc openMul)
open MatrixEval.Table (plus times one)

namespace Read

theorem factor {b : E} (A : Base Γ) (reg : Reg s f ρ k a)
    (h : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (plus (times (.var k) b) one))) 0)
    (sm : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (plus (times (.var k) b) one))) ≤ 2^245)
    (body : ∀ {n'} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'}, Force.extend g Γ Δ →
      ∀ {C : SortContext sig} {m'} (u : Slots C [] m') (v : Fin m' → Fin n') (τ : Nat → Arg C)
        (y w : Fin n'), (∀ {i x}, Reg s f ρ i x → Reg u v τ i (g x)) →
        Pf Δ (prodF (g a) y w) 0 → Pf Δ (successor w (g z)) 0 →
        Pf Δ (test u.bind (Fin.cases y v) (graph (wks τ) top b)) 0 →
        depth (test u.bind (Fin.cases y v) (graph (wks τ) top b)) ≤ 2^245 →
        Pf Δ .bot d) : Pf Γ .bot (d+2^229) := by
  refine pad (openSucc (a:=.bin .mul (.var k) b) (d:=d+2^226+2^227) A h sm ?_) (by omega)
  intro n' Δ g e w step mul size
  refine openMul (d:=d+2^226) (A.map e) mul size ?_
  intro n'' Θ j u x y p lhs rhs _ good
  let c := Force.comp e u
  have left := changeLeft (A.map c) ((reg.push g (g z)).push j (j w)) lhs p
  let P := prodF (j (g a)) y (j w)
  let F : Fin (m+3) → Fin n'' := Fin.cases x (Fin.cases (j w) (j ∘ Fin.cases (g z) (g ∘ f)))
  have use := body (Force.comp c (Force.addContext Θ P)) s.bind.bind.bind F
    (wks (wks (wks ρ))) y (j w) (fun r => ((r.push g (g z)).push j (j w)).push id x)
    (get List.mem_cons_self) (extra P (carry u step)) (extra P rhs) good
  exact pad (use.inlineProof left) (by omega)

end Read

theorem readValueGraph (A : Base Γ) (s : Slots B [] m) (f : Fin m → Fin n) (ρ : Nat → Arg B)
    (regA : Read.Reg s f ρ k a) (regM : Read.Reg s f ρ 4 M) (regQ : Read.Reg s f ρ 11 q)
    (t : Pf Γ (test s.bind (Fin.cases D f) (graph (wks ρ) top
      (plus (times (.var 11) (plus (times (.var 4) (plus (index k) one)) one)) one))) 0)
    (sm : depth (test s.bind (Fin.cases D f) (graph (wks ρ) top
      (plus (times (.var 11) (plus (times (.var 4) (plus (index k) one)) one)) one))) ≤ 2^245)
    (neg : Pf Γ ((value a M q D).imp .bot) 0) : Pf Γ .bot (2^231+2^229) := by
  refine pad (Read.factor (d:=601+2^229+2^227+2^229) A regQ t sm ?_) (by decide)
  intro n₁ Γ₁ g₁ e₁ B₁ m₁ s₁ f₁ ρ₁ u w keep₁ qm sw h₁ sm₁
  refine Read.factor (d:=601+2^229+2^227) (A.map e₁) (keep₁ regM) h₁ sm₁ ?_
  intro n₂ Γ₂ g₂ e₂ B₂ m₂ s₂ f₂ ρ₂ r v keep₂ ms sv h₂ sm₂
  let c := Force.comp e₁ e₂
  refine openSucc (d:=601+2^229) (A.map c) h₂ sm₂ ?_
  intro n₃ Γ₃ g₃ e₃ z sz h₃ sm₃
  let c' := Force.comp c e₃
  have ra := (keep₂ (keep₁ regA)).push g₃ (g₃ r)
  refine parseIndexShort (d:=601) (A.map c') _ _ _ ra h₃ sm₃ ?_
  intro n₄ Γ₄ g₄ e₄ o i j p t eo ei ej first middle last
  let e := Force.comp c' e₄
  have out := Read.stepMap (Force.comp e₂ (Force.comp e₃ e₄)) qm sw
  have inner := Read.stepMap (Force.comp e₃ e₄) ms sv
  have endStep : Pf Γ₄ (successor (g₄ z) (g₄ (g₃ r))) 0 := carry e₄ sz
  have answer := closeValue (A.map e) eo ei ej first middle last endStep
    inner.1 inner.2 out.1 out.2
  exact Strong.ap (Read.deny e neg) answer

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagReadValue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagValueRows
section


/-! # Numerical rows of the flag product -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Grow (small)
open Strong (Pf pad get extra carry)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open private Line.rename_pair Line.rename_num Line.rename_number Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {x y a l o i j p t z : Fin n} {Q : HF.Formula n}

open Source.Forcing.Arithmetic (prodF)
open MP.Witness.Reach.Pure (modulus modulusMap)
open private Line.rename_and Line.rename_prod Line.rename_plus
  from Hub.ClassCost
variable {M q D s v u w : Fin n}

structure ValueRows (Γ : List (HF.Formula n)) (a M q D o i j p t z s v u w x : Fin n) : Prop where
  idx : IndexRows Γ a s o i j p t z
  nM : Pf Γ (number M) 0
  nq : Pf Γ (number q) 0
  nD : Pf Γ (number D) 0
  nv : Pf Γ (number v) 0
  nu : Pf Γ (number u) 0
  nw : Pf Γ (number w) 0
  nx : Pf Γ (number x) 0
  one : Pf Γ (numeralF x 1) 0
  sz : Pf Γ (plus z x s) 0
  ms : Pf Γ (prodF M s v) 0
  sv : Pf Γ (plus v x u) 0
  qm : Pf Γ (prodF q u w) 0
  sw : Pf Γ (plus w x D) 0

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagValueRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagNativeAddress
section

/-! # Opening the native address at a specified result

The successor used by the modulus supplies the final bound by the
membership of z in its own successor. The computed output z is
retained throughout rather than replaced by a fresh variable.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Grow (small)
open Strong (Pf pad get extra carry)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open private Line.rename_pair Line.rename_num Line.rename_number Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {x y a l o i j p t z : Fin n} {Q : HF.Formula n}

open MP.Witness.Reach.Pure (address addrSize addressEq litEq)
open MP.Witness.Reach.Grow (midEq)
open private Flag.readTwo Flag.assumeRows Flag.assembled
  from Hub.CodeRowFlagCompare

private theorem beforeSucc (A : Base Γ) (sz : Pf Γ (successor z l) 0) :
    Pf Γ (.mem z l) 512 := by
  let P := successor z l
  have E := (A.map (Force.addContext Γ P)).facts.data.basis.env
  have b := AddAdvance.selfMember (a:=z) (b:=l) E (AddSeed.get List.mem_cons_self)
  exact pad ((b.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof sz)
    (by decide)

theorem openAddress (A : Base Γ) (na : Pf Γ (number a) 512)
    (nl : Pf Γ (number l) 512) (sz : Pf Γ (successor z l) 0)
    (v : Pf Γ (address a z) 0) (sm : depth Q ≤ 2^50)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ o i j p t, IndexRows Δ (f a) (f l) o i j p t (f z) →
      Pf Δ (rename f Q) h) : Pf Γ Q (h+10000) := by
  have sv := addrSize a z
  rw [addressEq] at v sv
  refine pad (Flag.readTwo (h:=h+8000) v sv sm ?_) (by omega)
  intro Θ j eo m p₃ _ mu
  rw [midEq] at m mu
  refine pad (Flag.readTwo (h:=h+7000) m mu (by rw [depth_rename];exact sm) ?_) (by omega)
  intro Ξ k ea u p₂ _ su
  rw [litEq] at u su
  refine pad (Flag.readTwo (h:=h+6000) u su (by simp only [depth_rename];exact sm) ?_) (by omega)
  intro Λ r ei ej p₁ _ _
  have kr := Force.comp k r
  have jr := Force.comp j kr
  have b := A.map jr
  have o := carry kr eo
  have t := carry r p₂
  have p := carry kr p₃
  rw [Line.rename_num] at o
  rw [Line.rename_pair] at t p
  let B := HF.Formula.mem z.succ.succ.succ.succ.succ.succ l.succ.succ.succ.succ.succ.succ
  have g := Force.addContext Λ B
  have jg := Force.comp jr g
  have lt := beforeSucc A sz
  let y := l.succ.succ.succ.succ.succ.succ
  have u₀ := Order.AtRank.refl (k:=Strong.K) (by decide) b.eq y
  have rows := Flag.assembled (x:=3) (y:=y) (o:=5) (i:=1) (j:=0) (p:=2) (t:=4)
    (z:=z.succ.succ.succ.succ.succ.succ) (b.map g)
    (MP.Witness.Reach.num jg na) (MP.Witness.Reach.num jg nl)
    (extra B o) (extra B ei) (extra B ej) (extra B p₁) (extra B t) (extra B p)
    (extra B (carry r ea)) (extra B (pad u₀ (by decide))) (get List.mem_cons_self)
  refine pad ((Flag.assumeRows (h:=h)  rows ?_).inlineProof
    (carry jr lt)) (by omega)
  intro Ω incl facts
  rw [Line.rename_comp,Line.rename_comp]
  have out := body (Force.comp jg incl) 5 1 0 2 4 facts
  exact out

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagNativeAddress

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagChain
section


/-! # Decoding the modulus and product as a chain of equations -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Grow (small)
open Strong (Pf pad get extra carry)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open private Line.rename_pair Line.rename_num Line.rename_number Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {x y a l o i j p t z : Fin n} {Q : HF.Formula n}

open Source.Forcing.Arithmetic (prodF)
open MP.Witness.Reach.Pure (modulus modulusMap)
open private Line.rename_and Line.rename_prod Line.rename_plus
  from Hub.ClassCost
variable {M q D s v u w : Fin n}

open MP.Witness.Reach.Pure (address addressMap)
open MP.Witness.Reach (num)

open private Flag.readTwo from Hub.CodeRowFlagCompare
open private MP.Witness.Reach.Pure.modShape MP.Witness.Reach.Pure.rowAt
  MP.Witness.Reach.Pure.successorAddress
  from Hub.CodeRowMPReachModulusOpen
open private Unpair.prodDepth from Hub.CodeAddSeedMul

structure Chain (Γ : List (HF.Formula n)) (a M q D z s v u w : Fin n) (d : Nat) : Prop where
  na : Pf Γ (number a) d
  nM : Pf Γ (number M) d
  nq : Pf Γ (number q) d
  nD : Pf Γ (number D) d
  addr : Pf Γ (address a z) d
  sz : Pf Γ (successor z s) d
  ms : Pf Γ (prodF M s v) d
  sv : Pf Γ (successor v u) d
  qm : Pf Γ (prodF q u w) d
  sw : Pf Γ (successor w D) d

theorem Chain.map (c : Chain Γ a M q D z s v u w d) (g : Force.extend f Γ Δ) :
    Chain Δ (f a) (f M) (f q) (f D) (f z) (f s) (f v) (f u) (f w) d := by
  have i := carry g c.addr
  have j := carry g c.ms
  have k := carry g c.qm
  rw [addressMap] at i
  rw [Line.rename_prod] at j k
  exact ⟨num g c.na,num g c.nM,num g c.nq,num g c.nD,i,
    carry g c.sz,j,carry g c.sv,k,carry g c.sw⟩

theorem slot {P R : HF.Formula (n+1)} (g : Pf Γ (ex (andF P R)) d)
    (sp : depth (ex (andF P R)) ≤ 2000) (sq : depth Q ≤ 2^50)
    (go : ∀ {Θ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Θ →
      Pf Θ P 24 → Pf Θ R 24 → depth P ≤ 2000 → Pf Θ (rename Fin.succ Q) h) :
    Pf Γ Q (max d h + 48) := by
  let U := andF P R
  have b : Pf (U :: Γ.map (rename Fin.succ)) U 0 := get List.mem_cons_self
  refine g.exE (p:=U) ?_ (Strong.room (sp.trans (by decide))) (by unfold price Strong.K;omega)
  rw [depth_ex] at sp
  have p := Strong.fit (p:=andF P R) (by omega)
  rw [depth_and] at sp
  exact go (Strong.bind _ _) (b.left p) (b.right p) (by omega)

private theorem changeArg (A : Base Γ) (e : Pf Γ (.eq x M) 24)
    (g : Pf Γ (prodF x s v) 48) : Pf Γ (prodF M s v) 4096 := by
  have he : Order.AtRank.Agree Strong.K Γ (three x s v) (three M s v) 29 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun k => k.elim0))
    · exact ⟨pad e (by decide), Order.AtRank.symm (by decide) A.eq e⟩
    · have r := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq s
      exact ⟨pad r (by decide),pad r (by decide)⟩
    have r := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq v
    exact ⟨pad r (by decide),pad r (by decide)⟩
  have u := Order.AtRank.congr A.eq (prodF 0 1 2) (by rw [Unpair.prodDepth]; decide)
    _ _ he (by decide)
  rw [Line.rename_prod,Line.rename_prod,Unpair.prodDepth] at u
  exact pad (Strong.ap u g) (by decide)

theorem openChain (A : Base Γ) (na : Pf Γ (number a) 512)
    (nD : Pf Γ (number D) 512) (nM : Pf Γ (number M) 512) (nq : Pf Γ (number q) 48)
    (v : Pf Γ (value a M q D) 572) (sm : depth Q ≤ 2^50)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ z s v u w, Chain Δ (f a) (f M) (f q) (f D) z s v u w 4096 →
      Pf Δ (rename f Q) h) : Pf Γ Q (h+4000) := by
  refine pad (slot (h:=h+3000) v ((valueSize ..).trans (by decide)) sm ?_) (by omega)
  intro Θ i r sw sr
  refine pad (slot (h:=h+2000) r sr (by rw [depth_rename]; exact sm) ?_) (by omega)
  intro Ξ j b qm sb
  rw [MP.Witness.Reach.Pure.modShape] at b sb
  refine pad (slot (h:=h+1000) b sb (by simp only [depth_rename]; exact sm) ?_) (by omega)
  intro Λ k row sv srow
  refine pad (Flag.readTwo (h:=h+500) row srow (by simp only [depth_rename]; exact sm) ?_) (by omega)
  intro Τ l eq sa ms _ ssa
  refine pad (slot (h:=h) sa ssa (by simp only [depth_rename]; exact sm) ?_) (by omega)
  intro Ω g az sz _
  have lg := Force.comp l g
  have kg := Force.comp k lg
  have jg := Force.comp j kg
  have ig := Force.comp i jg
  have qm' := carry kg qm
  have ms' := carry g ms
  rw [Line.rename_prod] at qm' ms'
  have fixed := changeArg (x:=2) (s:=1) (v:=3) (M:=M.succ.succ.succ.succ.succ.succ)
    (A.map ig) (carry g eq) ms'
  simp only [Line.rename_comp]
  have out := body ig 0 1 3 4 5
    ⟨pad (num ig na) (by decide),pad (num ig nM) (by decide),pad (num ig nq) (by decide),
      pad (num ig nD) (by decide),pad az (by decide),pad sz (by decide),fixed,
      pad (carry lg sv) (by decide),pad qm' (by decide),pad (carry jg sw) (by decide)⟩
  exact out

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagChain

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagUnit
section

/-! # Passing each of the three successor tests to addition by one -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Grow (small)
open Strong (Pf pad get extra carry)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open private Line.rename_pair Line.rename_num Line.rename_number Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {x y a l o i j p t z : Fin n} {Q : HF.Formula n}

open Source.Forcing.Arithmetic (prodF)
open MP.Witness.Reach.Pure (modulus modulusMap)
open private Line.rename_and Line.rename_prod Line.rename_plus
  from Hub.ClassCost
variable {M q D s v u w : Fin n}

open MP.Witness.Reach.Pure (address addressMap)
open MP.Witness.Reach (num)

open private Difference.addOne
  from Hub.CodeRowInputBook

theorem Chain.assumeAt (c : Chain Γ a M q D z s v u w d)
    (go : ∀ {Θ : List (HF.Formula n)}, Force.extend id Γ Θ →
      Chain Θ a M q D z s v u w 0 → Pf Θ Q h) : Pf Γ Q (d+h) := by
  let xs := [number a,number M,number q,number D,address a z,successor z s,
    prodF M s v,successor v u,prodF q u w,successor w D]
  have inc : Force.extend id Γ (xs ++ Γ) :=
    fun q h => List.mem_append_right _ (Force.sameContext Γ q h)
  have row (j : Fin 10) : Pf (xs ++ Γ) (xs.get j) 0 :=
    get (List.mem_append_left _ (List.get_mem xs j))
  refine (go inc ⟨row 0,row 1,row 2,row 3,row 4,row 5,row 6,row 7,row 8,row 9⟩).supplyAll le_rfl ?_
  simp only [xs,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨c.na,c.nM,c.nq,c.nD,c.addr,c.sz,c.ms,c.sv,c.qm,c.sw,fun _ h => get h⟩

theorem IndexRows.map (c : IndexRows Γ a l o i j p t z) (g : Force.extend f Γ Δ) :
    IndexRows Δ (f a) (f l) (f o) (f i) (f j) (f p) (f t) (f z) := by
  have eo := carry g c.eo
  have ei := carry g c.ei
  have ej := carry g c.ej
  have u := carry g c.first
  have v := carry g c.middle
  have w := carry g c.last
  rw [Line.rename_num] at eo ei ej
  rw [Line.rename_pair] at u v w
  exact ⟨num g c.na,num g c.nl,num g c.no,num g c.ni,num g c.nj,num g c.np,
    num g c.nt,num g c.nz,eo,ei,ej,u,v,w,carry g c.lt⟩

theorem rightGuard (p : Pf Γ (prodF x y z) 0) : Pf Γ (number y) 512 := by
  have h : Pf Γ (MulAdvance.product x y z) 0 := p
  have r := h.right (show price (MulAdvance.product x y z) ≤ Strong.K by
    rw [price,MulAdvance.productDepth]; decide)
  exact pad (r.left (by
    simp only [price,depth_and,AddAdvance.numDepth,MulAdvance.runDepth]; decide)) (by decide)

theorem outputGuard (p : Pf Γ (prodF x y z) 0) : Pf Γ (number z) 512 := by
  have q := Commutative.mulNumber (x:=x) (i:=y) (z:=z) (Γ:=prodF x y z :: Γ)
    (AddSeed.get List.mem_cons_self)
  exact (q.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof p

theorem addAtOne (A : Base Γ) (e : Pf Γ (numeralF o 0) 0)
    (b : Pf Γ (successor o x) 24) (ny : Pf Γ (number y) 512)
    (s : Pf Γ (successor y z) 0) : Pf Γ (plus y x z) 8000 := by
  rw [numeralF] at e
  let xs := [empty o,successor o x,number y,successor y z]
  have inc : Force.extend id Γ (xs ++ Γ) :=
    fun q h => List.mem_append_right _ (Force.sameContext Γ q h)
  have row (j : Fin 4) {k : Nat} : AddSeed.Pf (xs ++ Γ) (xs.get j) k :=
    AddSeed.get (List.mem_append_left _ (List.get_mem xs j))
  have data := (A.map inc).facts.data
  have base := Unpair.sumZero (x:=y) (i:=o) data.basis.env (row 2) (row 0)
  have u := Difference.addOne (x:=y) (t:=o) (u:=x) (j:=z) data base (row 1) (row 3)
  refine pad (u.supplyAll (e:=512) (show AddSeed.K ≤ Strong.K by decide) ?_) (by decide)
  simp only [xs,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨pad e (by decide),pad b (by decide),ny,pad s (by decide),fun _ h => get h⟩

theorem pickUnit (A : Base Γ) (no : Pf Γ (number o) 0) (sm : depth Q ≤ 2^50)
    (go : ∀ {Θ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Θ →
      Pf Θ (number 0) 24 → Pf Θ (successor o.succ 0) 24 →
      Pf Θ (rename Fin.succ Q) h) : Pf Γ Q (h+800) := by
  let X := number o
  have v := DecoderArithmetic.Values.successorAt (x:=o)
    (A.map (Force.addContext Γ X)).facts.data (AddSeed.get List.mem_cons_self)
  have a := (v.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof no
  refine pad (slot (h:=h) a (of_decide_eq_true rfl) sm ?_) (by omega)
  intro Θ i nx sx _
  exact go i nx sx

theorem unitTest (e : Pf Γ (numeralF o 0) 0) (s : Pf Γ (successor o x) 24) :
    Pf Γ (numeralF x 1) 60 := by
  rw [numeralF] at e
  rw [numeralF,numeralF]
  exact Deriv.exI o ((pad e (show 0 ≤ 24 by decide)).andI s (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagUnit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagOpenValue
section

/-! # Opening the full product in the native marked-address test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Grow (small)
open Strong (Pf pad get extra carry)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open private Line.rename_pair Line.rename_num Line.rename_number Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {x y a l o i j p t z : Fin n} {Q : HF.Formula n}

open Source.Forcing.Arithmetic (prodF)
open MP.Witness.Reach.Pure (modulus modulusMap)
open private Line.rename_and Line.rename_prod Line.rename_plus
  from Hub.ClassCost
variable {M q D s v u w : Fin n}

open MP.Witness.Reach.Pure (address addressMap)
open MP.Witness.Reach (num)

private theorem finishValue (A : Base Γ) (c : Chain Γ a M q D z s v u w 0)
    (r : IndexRows Γ a s o i j p t z)
    (nx : Pf Γ (number x) 24) (one : Pf Γ (successor o x) 24)
    (go : ∀ {Θ : List (HF.Formula n)}, Force.extend id Γ Θ →
      ValueRows Θ a M q D o i j p t z s v u w x → Pf Θ Q h) :
    Pf Γ Q (8000+h) := by
  let rows := [number v,number u,number w,number x,numeralF x 1,
    plus z x s,plus v x u,plus w x D]
  let Δ := rows ++ Γ
  have inc : Force.extend id Γ Δ :=
    fun q h => List.mem_append_right _ (Force.sameContext Γ q h)
  have row (j : Fin 8) : Pf Δ (rows.get j) 0 := get (List.mem_append_left _ (List.get_mem rows j))
  have n := c.map inc
  have z₀ := go inc ⟨r.map inc,n.nM,n.nq,n.nD,row 0,row 1,row 2,row 3,row 4,row 5,n.ms,row 6,n.qm,row 7⟩
  have nv := outputGuard c.ms
  have nw := outputGuard c.qm
  refine z₀.supplyAll le_rfl ?_
  simp only [Δ,rows,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨pad nv (by decide),pad (rightGuard c.qm) (by decide),pad nw (by decide),
    pad nx (by decide),pad (unitTest r.eo one) (by decide),
    addAtOne A r.eo one (pad r.nz (by decide)) c.sz,addAtOne A r.eo one nv c.sv,
    addAtOne A r.eo one nw c.sw,fun _ hk => get hk⟩

/-- All of the original multiplication witnesses are retained. The
three successor operations share the same unit, chosen in the final
scope from the outer zero witness of the address. -/
theorem openValue (A : Base Γ) (na : Pf Γ (number a) 512)
    (nD : Pf Γ (number D) 512) (nM : Pf Γ (number M) 512) (nq : Pf Γ (number q) 48)
    (v : Pf Γ (value a M q D) 572) (sm : depth Q ≤ 2^50)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ o i j p t z s v u w x,
      ValueRows Δ (f a) (f M) (f q) (f D) o i j p t z s v u w x →
      Pf Δ (rename f Q) h) : Pf Γ Q (h+2^227) := by
  refine pad (openChain (h:=4096+((8000+h+800)+10000)) A na nD nM nq v sm ?_) (by omega)
  intro k Θ g b z s v u w c
  have B := A.map b
  refine c.assumeAt ?_
  intro Ω e r
  have C := B.map e
  refine openAddress C (pad r.na (by decide)) (rightGuard r.ms) r.sz r.addr
    (by rw [depth_rename];exact sm) ?_
  intro l Λ f j o i i' p t idx
  have E := C.map j
  refine pickUnit E idx.no (by simp only [depth_rename];exact sm) ?_
  intro Τ h₀ nx sx
  have z₀ := Force.comp j h₀
  refine finishValue (x:=0) (E.map h₀) (r.map z₀) (idx.map h₀) nx sx ?_
  intro Φ h₁ rows
  have fin := Force.comp (Force.comp b e) (Force.comp z₀ h₁)
  rw [Line.rename_comp,Line.rename_comp]
  have out := body fin o.succ i.succ i'.succ p.succ t.succ
    (f z).succ (f s).succ (f v).succ (f u).succ (f w).succ 0 rows
  exact out

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagOpenValue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagPremise
section



/-! # Reading an arithmetic premise at a smaller rank

Every logical inference increases the height. A height-zero deduction
therefore reads a hypothesis, even after renaming, weakening or enlarging
the rank. This lets the arithmetic evaluator use rows unpacked by an
outer proof at any rank.
-/
namespace Q5Bounds.Frontend.SetProof
open LaverWA0

variable {n d k e : Nat} {Γ : List (HF.Formula n)} {p : HF.Formula n}

theorem Deriv.premise (h : Deriv Γ p k d) (z : d = 0) : p ∈ Γ := by
  induction h with
  | hyp i => exact i
  | impI | mp | classical | allI | allE => omega
  | subst _ _ ih => exact List.mem_map_of_mem (ih z)
  | weaken _ incl ih => exact incl _ (ih z)
  | enlarge _ _ ht ih => exact ih (by omega)

theorem Deriv.arithmetic (h : Deriv Γ p k 0) : AddSeed.Pf Γ p e :=
  AddSeed.get (h.premise rfl)

end Q5Bounds.Frontend.SetProof

namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0
open Probe.Calc (Tree)
open Item1SchemaChallenge (sig)
open YesMetaZFC.Logic FirstOrder

/-- The length and divisibility tests both read the same address. -/
theorem IndexRows.tree {n m : Nat} {Γ : List (HF.Formula n)}
    {B : SortContext sig} {t : Trail.Stage B m} {ρ : Fin m → Fin n} {k : Nat}
    {a l o i j p y z : Fin n} (b : IndexRows Γ a l o i j p y z)
    (ra : Register t ρ k a) : Tree Γ t.slots ρ t.reg (index k) z 3 :=
  .node (x:=o) (y:=y) b.nz.arithmetic b.last.arithmetic
    (.lit b.no.arithmetic (by decide) b.eo.arithmetic)
    (.node (x:=a) (y:=p) b.nt.arithmetic b.middle.arithmetic
      (.reg ra b.na.arithmetic)
      (.node (x:=i) (y:=j) b.np.arithmetic b.first.arithmetic
        (.lit b.ni.arithmetic (by decide) b.ei.arithmetic)
        (.lit b.nj.arithmetic (by decide) b.ej.arithmetic)))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagPremise

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagValueTest
section



/-! # Replaying a product row as a bounded equality

The three pairs use the literal witnesses read from the address.
The five arithmetic nodes reuse the same numeral one for each
successor. The resulting expression has height eight.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open GraphKit (depth)
open MP.Witness.Reach (Base)
open Strong (Pf)
open Probe.Calc (Tree)
open Item1SchemaChallenge (sig)
open YesMetaZFC.Logic FirstOrder
open MatrixEval.Table (one plus times)
variable {n m : Nat} {Γ : List (HF.Formula n)}
    {B : SortContext sig} {t : Trail.Stage B m} {ρ : Fin m → Fin n} {k : Nat}
    {a D M q o i j p z s v u w x y : Fin n}

theorem equalitySize (r : Trail.Prepared t) (ρ : Fin m → Fin n) (k : Nat) :
    depth (t.view ρ (equality k)) ≤ 2^50 := by
  apply (r.bound ρ (equality k)).trans
  rw [show Line.ScreenDepth.cost (equality k) = Line.ScreenDepth.cost (equality 0) by rfl]
  decide +kernel

theorem writeEquality (A : Base Γ) (r : Trail.Prepared t)
    (ra : Register t ρ k a) (rD : Register t ρ 3 D)
    (rM : Register t ρ 4 M) (rq : Register t ρ 11 q)
    (b : ValueRows Γ a M q D o i j p y z s v u w x) :
    Pf Γ (t.view ρ (equality k)) (2^230) := by
  have h := b.idx.tree ra
  have unit {e : Nat} : Tree Γ t.slots ρ t.reg one x e :=
    .lit b.nx.arithmetic (by decide) b.one.arithmetic
  have g : Tree Γ t.slots ρ t.reg
      (plus (times (.var 11) (plus (times (.var 4) (plus (index k) one)) one)) one) D 8 :=
    Tree.add (x:=w) (y:=x) b.nD.arithmetic b.sw.arithmetic
      (Tree.mul (x:=q) (y:=u) b.nw.arithmetic b.qm.arithmetic (.reg rq b.nq.arithmetic)
        (Tree.add (x:=v) (y:=x) b.nu.arithmetic b.sv.arithmetic
          (Tree.mul (x:=M) (y:=s) b.nv.arithmetic b.ms.arithmetic (.reg rM b.nM.arithmetic)
            (Tree.add (x:=z) (y:=x) b.idx.nl.arithmetic b.sz.arithmetic h unit)) unit)) unit
  exact Tree.checkVar (t:=t) A rD b.nD.arithmetic g (by decide)
    ((equalitySize r ρ k).trans (by decide))

open private Line.rename_comp from Hub.ClassCost

theorem writeProduct (A : Base Γ) (r : Trail.Prepared t)
    (ra : Register t ρ k a) (rD : Register t ρ 3 D)
    (rM : Register t ρ 4 M) (rq : Register t ρ 11 q)
    (na : Pf Γ (number a) 512) (nD : Pf Γ (number D) 512)
    (nM : Pf Γ (number M) 512) (nq : Pf Γ (number q) 48)
    (h : Pf Γ (value a M q D) 572) : Pf Γ (t.view ρ (equality k)) (2^232) := by
  refine Strong.pad (openValue (Q:=t.view ρ (equality k)) (h:=2^230)
    A na nD nM nq h (equalitySize r ρ k) ?_) (by decide)
  intro m Δ f inc o i j p y z s v u w x b
  rw [Trail.Stage.view,Line.rename_comp]
  exact writeEquality (A.map inc) r (ra.map f) (rD.map f) (rM.map f) (rq.map f) b

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagValueTest

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagReadProduct
section





/-! # Recovering the product from the flag equality

The comparator can return two auxiliary numbers different from the
register in the syntax. Substitute their equality into the native test
before reading the graph. The graph reader then has only the three
input registers and the actual output to account for.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open GraphKit (depth)
open MP.Witness.Reach (Base)
open Strong (Pf pad carry extra get)
open Probe.Calc (test readTest)
open Read (Reg)
open Item1SchemaChallenge (sig)
open YesMetaZFC.Logic FirstOrder
open SetArithmetic (rename Slots three)
open MatrixEval (Arg E)
open MatrixEval.Limited (wks graph)
open private Trail.changeAt from Hub.CodeRowMPReachModulusOpen
open private Line.rename_ex Line.rename_and from Hub.ClassCost

variable {n m : Nat} {Γ : List (HF.Formula n)}
    {B : SortContext sig} {s : Trail.Stage B m} {f : Fin m → Fin n} {k : Nat}
    {a D M q z : Fin n}

private theorem moved (g : Fin n → Fin m) (a M q D : Fin n) :
    rename g ((value a M q D).imp .bot) =
      (value (g a) (g M) (g q) (g D)).imp .bot := by
  rw [rename,value,Line.rename_ex,Line.rename_and,resultMap]
  rfl

private theorem rejectOutput (A : Base Γ) (eq : Pf Γ (.eq z D) 0)
    (no : Pf Γ ((value a M q D).imp .bot) 0) :
    Pf Γ ((value a M q z).imp .bot) (0+2^55) := by
  let T := (value (1 : Fin 4) 2 3 0).imp .bot
  have sm : depth T ≤ 2^50 := by
    have h := valueSize (1 : Fin 4) 2 3 0
    rw [show T = (value 1 2 3 0).imp .bot from rfl,depth,depth]; omega
  have h := Trail.changeAt (d:=0) (f:=three a M q) A.eq sm eq
  unfold T at h
  rw [moved,moved] at h
  exact h no

open MatrixEval.Table (plus times one) in
private def rhs (k : Nat) : E :=
  plus (times (.var 11) (plus (times (.var 4) (plus (index k) one)) one)) one

theorem readProduct (A : Base Γ) (r : Trail.Prepared s)
    (u : Register s f k a) (v : Register s f 3 D)
    (p : Register s f 4 M) (w : Register s f 11 q)
    (h : Pf Γ (s.view f (equality k)) 48) : Pf Γ (value a M q D) (2^232) := by
  have sm : depth (s.view f (equality k)) ≤ 2^245 :=
    (equalitySize r f k).trans (by decide)
  let P := (value a M q D).imp .bot
  let T := s.view f (equality k)
  have i := Force.addContext Γ P
  have j := Force.addContext (P :: Γ) T
  have inc := Force.comp i j
  have no : Pf (T :: P :: Γ) P 0 := get (.tail _ List.mem_cons_self)
  have bad : Pf (T :: P :: Γ) .bot (2^231+2^229+(0+2^55)+2^230) := by
    obtain ⟨b,hb,hd⟩ := v
    refine readTest (s:=s) (f:=f) (a:=rhs k) (A.map inc) 3 b hb hd
      (get List.mem_cons_self) sm le_rfl ?_
    intro l Δ g e x z eq t st
    have neg := carry e no
    rw [show P = (value a M q D).imp .bot from rfl,moved] at neg
    have A' := A.map (Force.comp inc e)
    have clash := rejectOutput A' eq neg
    let U := (value (g a) (g M) (g q) z).imp .bot
    have ra : Reg s.slots f s.reg k a := u
    have rm : Reg s.slots f s.reg 4 M := p
    have rq : Reg s.slots f s.reg 11 q := w
    have q' := readValueGraph (A'.map (Force.addContext Δ U)) s.slots.bind (Fin.cases x (g ∘ f))
      (wks s.reg) (ra.push g x) (rm.push g x) (rq.push g x)
      (extra U t) st (get List.mem_cons_self)
    exact q'.inlineProof clash
  apply (bad.inlineProof (extra P h)).impI.classical.enlarge _ (by decide)
  have sz := valueSize a M q D
  simp only [P,price,depth,Strong.K]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagReadProduct
