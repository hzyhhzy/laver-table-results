import Hub.CodeLinkUnary
import Hub.CodeSetBlock
import Hub.CodeForcedFinish
import Two.Theory

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetNumeral
section


/-! # Retaining the input number in the return context

Move the arithmetic deduction across the eleven setup fields. The six
formulas at the front of the return context only require weakening. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish

theorem liftInput {F : Ctx} {Γ : Assumptions F} {k d : Nat}
    (B : Ctx) (i : Variable F Kind.num) {p : HF.Formula 1}
    (h : Deduction Γ (Line.read p (fun _ => name i)) k d) :
    Deduction (Telescope.extend Γ B) (Line.read p (fun _ => name (GraphKit.after B i))) k (d+B.length) := by
  induction B with
  | nil => exact h
  | cons s B ih =>
    rw [Line.read_ambient] at ih ⊢
    have t := ih.lift s
    rw [Link.Accept.Natural.shift] at t
    exact t

theorem returnNumber
    (transfer : Deduction start (Line.read Link.Accept.transferF Fin.elim0) 16384 16384) :
    Deduction (returned Link.kept) (Line.read (VonNeumannArithmetic.number 0)
      (fun _ : Fin 1 => name z)) (2^256) (2^255) := by
  have h := Link.Accept.numberAtInput (Link.Accept.Natural.membershipStep transfer)
  have t := liftInput fields Link.Accept.input (p := VonNeumannArithmetic.number 0) h
  exact ((((((t.weaken _).weaken _).weaken _).weaken _).weaken _).weaken _).enlarge
    (by decide) (by decide)

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetNumeral

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetPacket
section



/-! # Reuse one set theory at all three stages of reflection

The setup proof uses one slot for the numerical input. The two later
proofs use this same slot after the eleven fields. Each supplied
theorem is lifted once along a branch. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open CodeInduction CodeInduction.ForcedFinish
open CodeInduction.Line (read)
open SetArithmetic (rename two two_map)
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open Line.Ground (progressiveF invariantF positive)
open Source.Forcing.Realize.Critical
open Q5Bounds.Theory

variable {Ω : List (HF.Formula 1)}

/-- All background facts must have raw proofs in the original context. -/
def Background (Ω : List (HF.Formula 1)) :=
  ∀ u ∈ Ω, Deduction start (read u Link.input) (2^256) (2^254)

def raised (Ω : List (HF.Formula 1)) :=
  Ω.map (rename (fun _ => Fin.last 11))

def progressF : HF.Formula 12 :=
  rename (Link.fixedFields Fin.castSucc)
    (Restricted.test atomic (progressiveF (invariantF Line.acceptable)))

def forcedF : HF.Formula 12 :=
  rename (Link.rowFields Fin.castSucc) (Restricted.test atomic positive)

def last (p : HF.Formula 1) : HF.Formula 12 :=
  rename (fun _ => Fin.last 11) p

def outputF := last (Line.searchF MatrixEval.check)

def returning := forcedF :: last (VonNeumannArithmetic.number 0) :: common

private theorem last_eq (p : HF.Formula 1) :
    read (last p) atFields = read p (fun _ => name z) := by
  rw [last,Line.read_rename]
  apply congrArg (read p)
  exact funext fun _ => Fin.snoc_last (α := fun _ => Raw Env) (name z) field

private theorem field_eq : atFields ∘ Link.fixedFields Fin.castSucc = fixed :=
  funext fun j => Fin.snoc_castSucc (α := fun _ => Raw Env) (name z) field ⟨j.val,by omega⟩

private theorem row_eq : atFields ∘ Link.rowFields Fin.castSucc = η := by
  funext j
  repeat' first | rfl | exact Fin.elim0 j |
    refine Fin.cases ?_ ?_ j <;> clear j <;> try intro j

private theorem atPositive : Deduction (returned Link.kept) (read forcedF atFields) (2^256) 0 := by
  rw [forcedF,Line.read_rename,row_eq]
  exact (Deduction.hyp .here).enlarge (Nat.zero_le _) le_rfl

private theorem Background.after (b : Background Ω) :
    ∀ u ∈ raised Ω, Deduction afterSetup (read u atFields) (2^256) (2^255) := by
  intro u hu
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
  change Deduction afterSetup (read (last p) atFields) _ _
  rw [last_eq]
  have t := liftInput fields Link.Accept.input (p := p) (b p hp)
  exact ((((t.weaken _).weaken _).weaken _).weaken _).enlarge le_rfl (by decide)

private theorem Background.atReturn (b : Background Ω) :
    ∀ u ∈ raised Ω, Deduction (returned Link.kept) (read u atFields) (2^256) (2^255+2) :=
  fun u hu => ((b.after u hu).weaken _).weaken _

theorem atProgress (b : Background Ω) :
    Supply afterSetup atFields (common ++ raised Ω) (2^256) (2^255) := by
  refine ⟨fun i => (atSetup.live i).enlarge le_rfl (by decide), ?_⟩
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · exact (atSetup.facts u h).enlarge le_rfl (by decide)
  · exact b.after u h

theorem atOutput (b : Background Ω)
    (transfer : Deduction start (read Link.Accept.transferF Fin.elim0) 16384 16384) :
    Supply (returned Link.kept) atFields (returning ++ raised Ω) (2^256) (2^255+2) := by
  refine ⟨fun i => (atReadout.live i).enlarge le_rfl (by decide), ?_⟩
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · rcases List.mem_cons.mp h with rfl | h
    · exact atPositive.enlarge le_rfl (by decide)
    rcases List.mem_cons.mp h with rfl | h
    · rw [last_eq]
      exact (returnNumber transfer).enlarge le_rfl (by decide)
    exact (atReadout.facts u h).enlarge le_rfl (by decide)
  exact b.atReturn u h

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetPacket

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetFinish
section


/-! # Three set deductions over the same finite background

The rank cap and height cap apply to each derivation independently.
The construction has a single free input. The other two proofs
receive eleven more parameters from that very construction.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open CodeInduction CodeInduction.ForcedFinish
open CodeInduction.Line (read)
open SetArithmetic (rename two two_map)
open Source.Forcing.Realize.Critical
open Q5Bounds.Theory


variable {Ω : List (HF.Formula 1)}

/-- These are proof objects in the costed frontend. Their semantic
counterparts are Link.construction_holds, Link.progress and Link.output. -/
structure Three (Ω : List (HF.Formula 1)) : Prop where
  setup : Deriv Ω Link.construction (2^256) (2^254)
  progress : Deriv (common ++ raised Ω) progressF (2^256) (2^254)
  output : Deriv (returning ++ raised Ω) outputF (2^256) (2^254)

/-- The remaining conversions take place at the boundary between the
raw number sort and its set-theoretic copy. -/
structure Calibration : Prop where
  transfer : Deduction start (read Link.Accept.transferF Fin.elim0) 16384 16384
  reject : Deduction Link.Accept.branch Link.Accept.certificate (2^254) (2^254-4)
  positive : Deduction
    (read (Line.searchF MatrixEval.check) (fun _ => name z) :: returned Link.kept)
    (ReturnCheck.guarded z) (2^256) (2^256-2)

theorem Three.stepAt (p : Three Ω) (b : Background Ω) :
    Deduction afterSetup (ForcedFinish.step Line.acceptable) (2^256) (2^256+19) := by
  have h := p.progress.transport le_rfl (atProgress b)
  rw [progressF,Line.read_rename,field_eq] at h
  exact h.enlarge le_rfl (by decide)

theorem Three.answerAt (p : Three Ω) (b : Background Ω) (a : Calibration) :
    Deduction (returned Link.kept) (ReturnCheck.guarded z) (2^256) (2^256) := by
  have h := p.output.transport le_rfl (atOutput b a.transfer)
  rw [outputF,last_eq] at h
  have rank := Line.read_rank (Line.searchF MatrixEval.check)
    (fun _ => name z)
  have cap := rank.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 Line.check_depth) 18)
  have low := ReturnCheck.guarded_rank z
  apply (h.cut a.positive).enlarge _ (by decide)
  rw [formulaRank]
  omega

theorem Three.compile (p : Three Ω) (b : Background Ω) (a : Calibration) :
    Deduction context conclusion (2^256+101) (2^256+101) :=
  fromProgressGuarded Link.kept Link.keptRank
    (p.setup.atInput (h := 2^254) le_rfl (by decide) b a.transfer a.reject)
    (p.stepAt b) (p.answerAt b a)

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetFinish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetForce
section



/-! # Forcing inside an open deduction in the pure language of sets

A site consists of the three slots naming the carrier, the order and
the domain of names. A new condition varies independently of these.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)

variable {n m r s d e k : Nat} {Γ : List (HF.Formula n)}
    {Δ : List (HF.Formula m)} {a b : HF.Formula r}
    {p q : Fin n} {σ : Fin r → Fin n}

open private Line.Ground.depth_bound from Hub.ClassCost
open private Line.rename_comp from Hub.ClassCost

abbrev K : Nat := 2^256
abbrev B : Nat := 2^250
abbrev Pf (Γ : List (HF.Formula n)) (a : HF.Formula n) (d : Nat) := Deriv Γ a K d

structure Site (n : Nat) where
  carrier : Fin n
  order : Fin n
  names : Fin n

variable {w : Site n}

def Site.map (w : Site n) (f : Fin n → Fin m) : Site m :=
  ⟨f w.carrier, f w.order, f w.names⟩

def tr (w : Site n) (p : Fin n) (σ : Fin r → Fin n) (a : HF.Formula r) :=
  Restricted.translate atomic a p w.carrier w.order w.names σ

def valid (w : Site n) (p : Fin n) := HF.Formula.mem p w.carrier
def edge (w : Site n) (q p : Fin n) := entry w.order q p
def named (w : Site n) (x : Fin n) := HF.Formula.mem x w.names

def extend (f : Fin n → Fin m) (Γ : List (HF.Formula n)) (Δ : List (HF.Formula m)) :=
  ∀ u ∈ Γ, rename f u ∈ Δ

theorem carry {f : Fin n → Fin m} (ι : extend f Γ Δ)
    {u : HF.Formula n} (a : Pf Γ u d) : Pf Δ (rename f u) d := by
  apply (a.subst f).weaken
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  exact ι u hu

theorem carryTr {f : Fin n → Fin m} (ι : extend f Γ Δ)
    (a' : Pf Γ (tr w p σ a) d) : Pf Δ (tr (w.map f) (f p) (f ∘ σ) a) d := by
  have t := carry ι a'
  rw [tr,Line.Ground.renameTranslate] at t
  exact t

theorem comp {f : Fin n → Fin m} {g : Fin m → Fin s} {Λ : List (HF.Formula s)}
    (ι : extend f Γ Δ) (j : extend g Δ Λ) : extend (g ∘ f) Γ Λ := by
  intro u hu
  rw [← Line.rename_comp]
  exact j _ (ι u hu)

theorem priceTr (w : Site n) (p : Fin n) (σ : Fin r → Fin n) (h : depth a ≤ B+4) :
    price (tr w p σ a) ≤ K := by
  have d : depth (tr w p σ a) ≤ 86 + 4 * depth a := Line.Ground.depth_bound ..
  unfold price K
  unfold B at h
  omega

def below (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n) (σ : Fin r → Fin n)
    (a : HF.Formula r) :=
  tr (w.map Fin.succ) 0 (Fin.succ ∘ σ) a ::
    edge (w.map Fin.succ) 0 p.succ :: valid (w.map Fin.succ) 0 :: Γ.map (rename Fin.succ)

def binder (Γ : List (HF.Formula n)) (w : Site n) :=
  named (w.map Fin.succ) 0 :: Γ.map (rename Fin.succ)

theorem intoBelow (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n) (σ : Fin r → Fin n)
    (a : HF.Formula r) : extend Fin.succ Γ (below Γ w p σ a) := by
  intro u h
  exact .tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))

theorem intoBinder (Γ : List (HF.Formula n)) (w : Site n) :
    extend Fin.succ Γ (binder Γ w) :=
  fun _ h => .tail _ (List.mem_map_of_mem h)

theorem impI (bound : depth (.imp a b) ≤ B+4)
    (h : Pf (below Γ w p σ a) (tr (w.map Fin.succ) 0 (Fin.succ ∘ σ) b) d) :
    Pf Γ (tr w p σ (.imp a b)) (d+10) := by
  have h₁ := priceTr w p σ bound
  rw [tr,Restricted.translate] at h₁ ⊢
  unfold below tr Site.map valid edge at h
  apply h.impI.impI.impI.allI.enlarge _ le_rfl
  simp only [price,depth] at h₁ ⊢
  omega

theorem allI {u : HF.Formula (r+1)} (bound : depth (.all u) ≤ B+4)
    (h : Pf (binder Γ w) (tr (w.map Fin.succ) p.succ (Fin.cases 0 (Fin.succ ∘ σ)) u) d) :
    Pf Γ (tr w p σ (.all u)) (d+6) := by
  have h₁ := priceTr w p σ bound
  rw [tr,Restricted.translate] at h₁ ⊢
  unfold binder tr Site.map named at h
  apply h.impI.allI.enlarge _ le_rfl
  simp only [price,depth] at h₁ ⊢
  omega

private theorem fill (t : Fin n) (σ : Fin r → Fin n) :
    atSlot t ∘ (Fin.succ ∘ σ) = σ := rfl

theorem mp (bound : depth (.imp a b) ≤ B+4)
    (f : Pf Γ (tr w p σ (.imp a b)) d)
    (v : Pf Γ (valid w q) e) (l : Pf Γ (edge w q p) e)
    (x : Pf Γ (tr w q σ a) e) : Pf Γ (tr w q σ b) (max d e + 5) := by
  have s := priceTr w p σ bound
  rw [tr,Restricted.translate] at s f
  have t := f.allE q
  simp only [rename,Line.Ground.renameTranslate,fill] at t
  apply (((t.mp v).mp l).mp x).enlarge
  · omega
  · omega

theorem allE {u : HF.Formula (r+1)} {x : Fin n} (bound : depth (.all u) ≤ B+4)
    (f : Pf Γ (tr w p σ (.all u)) d)
    (h : Pf Γ (named w x) e) :
    Pf Γ (tr w p (Fin.cases x σ) u) (max d e+3) := by
  have s := priceTr w p σ bound
  rw [tr,Restricted.translate] at s f
  have t := f.allE x
  have changeSlot : atSlot x ∘ Fin.cases 0 (Fin.succ ∘ σ) = Fin.cases x σ :=
    funext (Fin.cases rfl fun _ => rfl)
  simp only [rename,Line.Ground.renameTranslate,changeSlot] at t
  exact (t.mp h).enlarge (by omega) (by omega)

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetForce

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRules
section




/-! # Bounded ordinary deductions for the two measure tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Q5.Lower
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open CodeInduction
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {u k l b a g : Fin n} {p q : HF.Formula n} {f : Fin n → Fin m}

def Ready (Γ : List (HF.Formula n)) (u k l : Fin n) : Prop :=
  ∀ z ∈ inputs u k l, z ∈ Γ

theorem Ready.map (s : Ready Γ u k l) (i : Force.extend f Γ Δ) :
    Ready Δ (f u) (f k) (f l) := by
  intro z h
  rw [← inputs_map] at h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  exact i _ (s t ht)

theorem take {d : Nat} (h : p ∈ Γ) : Pr Γ p d :=
  (Deriv.hyp h).enlarge (Nat.zero_le _) (Nat.zero_le _)

theorem pad (h : Pr Γ p d) (le : d ≤ e) : Pr Γ p e :=
  h.enlarge le_rfl le

theorem ap (h : Pr Γ (.imp p q) d) (a : Pr Γ p e) : Pr Γ q (max d e+1) :=
  (h.mp a).enlarge (max_le le_rfl le_rfl) le_rfl

theorem move (i : Force.extend f Γ Δ) (h : Pr Γ p d) : Pr Δ (rename f p) d := by
  apply (h.subst f).weaken
  intro v hv
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
  exact i _ hy

theorem room (h : depth p ≤ 1024) : price p + 64 ≤ R := by
  unfold price R
  omega

theorem cost (h : depth p ≤ 1024) : price p ≤ R :=
  (Nat.le_add_right _ 64).trans (room h)

theorem specialize {v : HF.Formula (n+1)} (h : Pr Γ (.all v) d) (x : Fin n)
    (sm : depth (.all v) ≤ 1024) : Pr Γ (rename (atSlot x) v) (d+2) :=
  (h.allE x).enlarge (max_le le_rfl (cost sm)) le_rfl

theorem askI {v : HF.Formula (n+1)} (t : Fin n)
    (live : Pr Γ (.mem t u) d) (yes : Pr Γ (rename (atSlot t) v) e)
    (sm : depth (ask u v) ≤ 1024) : Pr Γ (ask u v) (max d e+6) := by
  let bad := HF.Formula.all (.imp (.mem 0 u.succ) (.imp v .bot))
  have z : Pr (bad :: Γ) bad 0 := take List.mem_cons_self
  have i : Pr (bad :: Γ) (.imp (.mem t u) (.imp (rename (atSlot t) v) .bot)) 2 :=
    specialize z t (by simp only [ask,depth] at sm ⊢; omega)
  have no := ap (ap i (live.weaken (fun _ h => .tail _ h))) (yes.weaken (fun _ h => .tail _ h))
  exact no.impI.enlarge (max_le le_rfl (cost sm)) (by omega)

theorem Ready.lt (s : Ready Γ u k l) : Pr Γ (.mem k l) 0 :=
  take (s _ List.mem_cons_self)

theorem Ready.huge (s : Ready Γ u k l) : Pr Γ (big k l) 0 :=
  take (s _ (.tail _ List.mem_cons_self))

theorem Ready.old (s : Ready Γ u k l) (i : Pr Γ (.mem a k) d) :
    Pr Γ (.mem a u) (d+3) := by
  have z : Pr Γ (low u k) 0 := take (s _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have x : Pr Γ (.imp (.mem a k) (.mem a u)) 2 := specialize z a (by simp only [depth]; decide)
  exact pad (ap x i) (by omega)

theorem Ready.descend (s : Ready Γ u k l) (i : Pr Γ (.mem a u) d)
    (j : Pr Γ (.mem b u) d) (h : Pr Γ (big a b) e) :
    Pr Γ (inner u a b) (max d e+8) := by
  have z : Pr Γ (down u) 0 := take (s _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have y := depthInner
  have t := depthBig
  have v := specialize z a (by
    simp only [depth,inner,big,depth_rename]; omega)
  simp only [rename,atBig,atInner] at v
  have w : Pr Γ (.all (.imp (.mem 0 u.succ) (.imp (big a.succ 0) (inner u.succ a.succ 0))))
      (max 2 d+1) := ap v i
  have r := specialize w b (by simp only [depth,inner,big,depth_rename]; omega)
  simp only [rename,atBig,atInner] at r
  exact pad (ap (ap r j) h) (by omega)

theorem Ready.source (s : Ready Γ u k l) (i : Pr Γ (.mem b k) d) :
    Pr Γ (ex (firstRow b k)) (d+96) := by
  have z : Pr Γ (first k l) 0 :=
    take (s _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
  have v := depthBig
  have f := specialize z b (by
    simp only [firstRow,big,depth,depth_and,depth_ex,depth_rename]; omega)
  simp only [rename,Line.rename_ex,firstRow,Line.rename_and,atBig] at f
  have c : Pr Γ (ex (firstRow b l)) (d+60) := by
    refine Deriv.exI k ?_ (cost (by
      simp only [firstRow,big,depth,depth_and,depth_ex,depth_rename]; omega))
    simp only [firstRow,Line.rename_and,rename,atBig]
    have a := s.lt.andI s.huge (cost (by simp only [depth_and,depth,big,depth_rename]; omega))
    exact pad (i.andI a (cost (by simp only [depth_and,depth,big,depth_rename]; omega))) (by omega)
  exact pad (ap (ap f i) c) (by omega)

theorem Ready.target (s : Ready Γ u k l) (i : Pr Γ (.mem g k) d)
    (j : Pr Γ (.mem a k) d) (y : Pr Γ (big a k) d) :
    Pr Γ (ex (nextRow g a k)) (d+96) := by
  have z : Pr Γ (next k l) 0 :=
    take (s _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))
  have v := depthBig
  have b := specialize z g (by
    simp only [nextRow,big,depth,depth_and,depth_ex,depth_rename]; omega)
  simp only [rename,Line.rename_ex,nextRow,Line.rename_and,atBig] at b
  have w : Pr Γ (.all (.imp (.mem 0 k.succ)
      (.imp (ex (nextRow g.succ 0 l.succ)) (ex (nextRow g.succ 0 k.succ))))) (max 2 d+1) :=
    ap b i
  have f := specialize w a (by
    simp only [nextRow,big,depth,depth_and,depth_ex,depth_rename]; omega)
  simp only [rename,Line.rename_ex,nextRow,Line.rename_and,atBig] at f
  have c : Pr Γ (ex (nextRow g a l)) (d+60) := by
    refine Deriv.exI k ?_ (cost (by
      simp only [nextRow,big,depth,depth_and,depth_ex,depth_rename]; omega))
    simp only [nextRow,Line.rename_and,rename,atBig]
    have r := s.lt.andI y (cost (by simp only [depth_and,depth,big,depth_rename]; omega))
    exact pad (i.andI r (cost (by simp only [depth_and,depth,big,depth_rename]; omega))) (by omega)
  exact pad (ap (ap f j) c) (by omega)

/-- An ordinal of the critical rank is an arbitrary fresh argument. -/
def branch (Γ : List (HF.Formula n)) (u : Fin n) :=
  ord u.succ 0 :: HF.Formula.mem 0 u.succ :: Γ.map (rename Fin.succ)

theorem into (Γ : List (HF.Formula n)) (u : Fin n) : Force.extend Fin.succ Γ (branch Γ u) :=
  fun _ i => .tail _ (.tail _ (List.mem_map_of_mem i))

theorem Ready.bound (s : Ready Γ u k l) : Pr (branch Γ u) (.mem 0 k.succ) 8 := by
  have z : Pr (branch Γ u) (cut u.succ k.succ) 0 :=
    take ((s.map (into Γ u)) _ (.tail _ (.tail _ List.mem_cons_self)))
  have v := depthOrd
  have f := specialize z 0 (by simp only [ord,depth,depth_rename]; omega)
  simp only [rename,atOrd] at f
  have a : Pr (branch Γ u) (.mem 0 u.succ) 0 := take (.tail _ List.mem_cons_self)
  have b : Pr (branch Γ u) (ord u.succ 0) 0 := take List.mem_cons_self
  exact pad (ap (ap f a) b) (by decide)

theorem close {v : HF.Formula (n+1)}
    (h : Pr (branch Γ u) v d) (sm : depth v ≤ 768) :
    Pr Γ (.all (.imp (.mem 0 u.succ) (.imp (ord u.succ 0) v))) (d+8) := by
  have e := depthOrd
  unfold branch at h
  apply h.impI.impI.allI.enlarge _ le_rfl
  simp only [price,R,ord,depth_rename,depth]
  omega

end Q5Bounds.Frontend.SetProof.Measure
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureReflection
section



/-! # One ambient pointed pair yields a single relativized 2-huge cardinal

The first reflected source stays fixed while the second ordinal bound
varies. All witnesses are bound in the ordinary deduction before forcing.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Q5.Lower
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open CodeInduction
open private Line.rename_and from Hub.ClassCost

variable {n : Nat} {Γ : List (HF.Formula n)} {u k l b a g : Fin n}

private theorem atRow (Γ : List (HF.Formula n)) (p : HF.Formula (n+1)) :
    Force.extend Fin.succ Γ (p :: Γ.map (rename Fin.succ)) :=
  fun _ i => .tail _ (List.mem_map_of_mem i)

private theorem secondWitness (s : Ready Γ u k l) (x : Pr Γ (.mem a k) 64)
    (q : Pr Γ (ex (nextRow a a k)) 160) :
    Pr Γ (ask u (inner u.succ a.succ 0)) 224 := by
  have i := depthInner
  have v := depthBig
  let Δ := nextRow a a k :: Γ.map (rename Fin.succ)
  have j := atRow Γ (nextRow a a k)
  have h := s.map j
  have law : Pr Δ (nextRow a a k) 0 := take List.mem_cons_self
  have size : price (nextRow a a k) ≤ R :=
    cost (by simp only [nextRow,depth_and,depth,big,depth_rename]; omega)
  have sub : price (andF (.mem 0 k.succ) (big a.succ 0)) ≤ R :=
    cost (by simp only [depth_and,depth,big,depth_rename]; omega)
  have upper := (law.right size).left sub
  have pair := (law.right size).right sub
  have ha : Pr Δ (.mem a.succ k.succ) 64 := move j x
  have old := h.old (pad upper (by decide : 48 ≤ 64))
  have inside := h.descend (h.old ha) old pair
  have go : Pr Δ (rename Fin.succ (ask u (inner u.succ a.succ 0))) 176 := by
    rw [atAsk,atInner]
    refine pad (askI 0 old (v:=inner u.succ.succ a.succ.succ 0) (e:=75) ?_ ?_) (by decide)
    · rw [atInner]; exact inside
    · simp only [ask,inner,depth,depth_rename]; omega
  exact q.exE go
    (room (by simp only [nextRow,depth_ex,depth_and,depth,big,depth_rename]; omega))
    (room (by simp only [ask,inner,depth,depth_rename]; omega))

private theorem firstWitness (s : Ready Γ u k l) (q : Pr Γ (ex (firstRow b k)) 120) :
    Pr Γ (conclusion u) 320 := by
  have v := depthBig
  let Δ := firstRow b k :: Γ.map (rename Fin.succ)
  have j := atRow Γ (firstRow b k)
  have h := s.map j
  have law : Pr Δ (firstRow b k) 0 := take List.mem_cons_self
  have size : price (firstRow b k) ≤ R :=
    cost (by simp only [firstRow,depth_and,depth,big,depth_rename]; omega)
  have sub : price (andF (.mem 0 k.succ) (big 0 k.succ)) ≤ R :=
    cost (by simp only [depth_and,depth,big,depth_rename]; omega)
  have upper := (law.right size).left sub
  have pair := (law.right size).right sub
  have old := h.old upper
  have low := pad upper (by decide : 48 ≤ 64)
  have next := secondWitness h low (h.target low low (pad pair (by decide)))
  have go : Pr Δ (rename Fin.succ (conclusion u)) 272 := by
    rw [conclusion_map]
    refine pad (askI 0 old (v:=ask u.succ.succ (inner u.succ.succ.succ 1 0)) (e:=224) ?_
      ((conclusionDepth _).trans (by decide))) (by decide)
    rw [atAsk,atInner]; exact next
  exact q.exE go
    (room (by simp only [firstRow,depth_ex,depth_and,depth,big,depth_rename]; omega))
    (room ((conclusionDepth _).trans (by decide)))

private theorem cardPart {a b c q d : HF.Formula 2} (f : Fin 2 → Fin n)
    (sz : depth (andF a (andF (andF c (andF q d)) b)) ≤ 210)
    (h : Pr Γ (rename f (andF a (andF (andF c (andF q d)) b))) 0) :
    Pr Γ (rename f q) 96 := by
  simp only [Line.rename_and] at h
  simp only [depth_and] at sz
  have p (u v : HF.Formula n) (g : depth (andF u v) ≤ 210) : price (andF u v) ≤ R :=
    cost (g.trans (by decide))
  exact (((h.right (p _ _ (by simp only [depth_and,depth_rename];omega))).left
      (p _ _ (by simp only [depth_and,depth_rename];omega))).right
      (p _ _ (by simp only [depth_and,depth_rename];omega))).left
      (p _ _ (by simp only [depth_and,depth_rename];omega))

/-- The cardinal clause supplies a bound b ∈ k. Reflect a source above
b and then a target above that source. We use no extra ordinal constants. -/
theorem reflect (s : Ready Γ u k l) : Pr Γ (conclusion u) 376 := by
  let b : HF.Formula (n+1) := andF (.mem 0 k.succ)
    (.all (Superhuge.both (.mem 0 1) (number 0)))
  have z : Pr Γ (ex b) 96 := by
    exact cardPart (SetArithmetic.two k l) depthBig s.huge
  let Δ := b :: Γ.map (rename Fin.succ)
  have y : Pr Δ b 0 := take List.mem_cons_self
  have low : Pr Δ (.mem 0 k.succ) 24 := y.left (of_decide_eq_true rfl)
  have j := atRow Γ b
  have h := s.map j
  have go : Pr Δ (rename Fin.succ (conclusion u)) 328 := by
    rw [conclusion_map]
    exact pad (firstWitness h (h.source low)) (by decide)
  exact z.exE go (of_decide_eq_true rfl) (room ((conclusionDepth _).trans (by decide)))

theorem ordinary : Pr (inputs (0 : Fin 3) 1 2) (conclusion 0) 376 :=
  reflect (k:=1) (l:=2) (fun _ i => i)

open Q5Bounds.Choice.Relativize (rel)

def inRank := rel Two.single (0 : Fin 1) Fin.succ

theorem rankDepth : depth inRank ≤ 530 := by
  rw [inRank, ← conclusion_exact]
  exact conclusionDepth 0

end Q5Bounds.Frontend.SetProof.Measure
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureReflection
