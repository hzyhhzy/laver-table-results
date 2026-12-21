import Hub.CodeAddSeedBase
import Hub.CodeNumeralMoveQuot
import Hub.CodeSetOrderPairs
import Hub.CodeForceCongruence
import Hub.CodeQuotMergeEdge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeUnionAgreement
section




/-! # A bounded set predicate is invariant under changes of representatives -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawSeparate
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx up lower)

open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
  {x y z a b t w : Idx F}

open SetProof.Order (eqRefl eqSymm eqTrans eqMem closed EqEnv)
open private Order.Input.refl Order.Input.symm Order.Input.trans Order.Input.member from Hub.CodeNumeralMoveQuot
open private Line.read_imp from Hub.ClassCost

def laws := [Order.eqRefl,Order.eqSymm,Order.eqTrans,Order.eqMem]

def Laws (Γ : Assumptions F) (d : Nat) : Prop :=
  ∀ p ∈ laws, Deduction Γ (ambient p Fin.elim0) 16000 d

theorem startLaws : Laws context 14140 := by
  intro p hp
  simp only [laws,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Order.Input.refl Quot.Input.pairsAtContext (by decide) (by decide)
  · exact Order.Input.symm Quot.Input.pairsAtContext (by decide) (by decide)
  · exact Order.Input.trans Quot.Input.pairsAtContext (by decide) (by decide)
  · exact Order.Input.member Quot.Input.pairsAtContext (by decide) (by decide)

theorem Laws.lift (h : Laws Γ d) (s : Kind) : Laws (liftHyps s Γ) (d+1) := by
  intro p hp
  have a := (h p hp).lift s
  rw [shift] at a
  have he : (fun i : Fin 0 => (Fin.elim0 i : Raw F).weakenFree s) = Fin.elim0 :=
    funext fun i => i.elim0
  rwa [he] at a

theorem Laws.weaken (h : Laws Γ d) (q : Form F) : Laws (q :: Γ) (d+1) :=
  fun p hp => (h p hp).weaken q

variable {n : Nat}
def atArg (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (x : Idx F) : Form F :=
  ambient P (Fin.cases (nm x) (nm ∘ σ))

theorem argRank (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (x : Idx F)
    (h : depth P ≤ 100) : formulaRank (atArg P σ x) ≤ 418 :=
  (ambientCost P _).trans (by omega)

theorem argShift (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (x : Idx F) :
    (atArg P σ x).weakenFree Kind.raw = atArg P (up ∘ σ) (up x) := by
  rw [atArg,shift,atArg]
  exact congrArg (ambient P) (funext (Fin.cases rfl fun _ => rfl))

def matrix (n : Nat) := HF.Formula.eq (0 : Fin (n+2)) 1 :: laws.map (closed (n+2))

def slots (σ : Fin n → Idx F) (x y : Idx F) : Fin (n+2) → Raw F :=
  Fin.cases (nm x) (Fin.cases (nm y) (nm ∘ σ))

def selectArg (n : Nat) (i : Fin (n+2)) : Fin (n+1) → Fin (n+2) :=
  Fin.cases i (fun k => k.succ.succ)

theorem readAt (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (x y : Idx F)
    (i : Fin (n+2)) (t : Idx F) (h : slots σ x y i = nm t) :
    Line.read (SetArithmetic.rename (selectArg n i) P) (slots σ x y) = atArg P σ t := by
  rw [Line.read_rename,Line.read_ambient,atArg]
  exact congrArg (ambient P) (funext (Fin.cases h fun _ => rfl))

/-- A small fixed rank suffices for the whole Separation proof. -/
abbrev sepK := 32768

theorem changeArg (P : HF.Formula (n+1)) (small : depth P ≤ 100)
    (i j : Fin (n+2)) (e : Deriv (matrix n) (.eq i j) sepK 5) :
    Deriv (matrix n) ((SetArithmetic.rename (selectArg n i) P).imp
      (SetArithmetic.rename (selectArg n j) P)) sepK 1274 := by
  have h : EqEnv (matrix n) :=
    ⟨.tail _ (.head _),.tail _ (.tail _ (.head _)),
      .tail _ (.tail _ (.tail _ (.head _))),.tail _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
  have agree : Order.AtRank.Agree sepK (matrix n) (selectArg n i) (selectArg n j) 10 := by
    refine Fin.cases ⟨e.enlarge le_rfl (by decide),Order.AtRank.symm (by decide) h e⟩ ?_
    intro s
    have r := Order.AtRank.refl (k:=sepK) (by decide) h s.succ.succ
    exact ⟨r.enlarge le_rfl (by decide),r.enlarge le_rfl (by decide)⟩
  exact (Order.AtRank.congr h P (by unfold sepK; omega) _ _ agree (by decide)).enlarge
    le_rfl (by omega)

def Live (Γ : Assumptions F) (σ : Fin n → Idx F) :=
  ∀ i, Deduction Γ (guard (nm (σ i))) 100 0

theorem supply (l : Laws Γ d) (len : d ≤ 15000) (σ : Fin n → Idx F) (h : Live Γ σ)
    (gx : Deduction Γ (guard (nm x)) 100 100) (gy : Deduction Γ (guard (nm y)) 5961 100)
    (e : Deduction Γ (ep x y) 100 1) : Supply Γ (slots σ x y) (matrix n) sepK 15000 := by
  constructor
  · refine Fin.cases (gx.enlarge (by decide) (by decide))
      (Fin.cases (gy.enlarge (by decide) (by decide)) ?_)
    intro i
    exact (h i).enlarge (by decide) (by decide)
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [Line.read_ambient]
      change Deduction Γ (RawEventualHeredity.nameEquality (nm x) (nm y)) _ _
      rw [Quot.Move.eqAt]
      exact e.enlarge (by decide) (by decide)
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    rw [closed,Line.read_rename,Line.read_ambient,
      show slots σ x y ∘ (Fin.elim0 : Fin 0 → Fin (n+2)) = Fin.elim0 from
        funext fun i => i.elim0]
    exact (l _ hq).enlarge (by decide) len

theorem agreement (P : HF.Formula (n+1)) (small : depth P ≤ 100)
    {σ : Fin n → Idx F} (a : Supply Γ (slots σ x y) (matrix n) sepK 15000) :
    Deduction Γ ((atArg P σ x).imp (atArg P σ y)) sepK 16274 ∧
    Deduction Γ ((atArg P σ y).imp (atArg P σ x)) sepK 16274 := by
  have h : EqEnv (matrix n) :=
    ⟨.tail _ (.head _),.tail _ (.tail _ (.head _)),
      .tail _ (.tail _ (.tail _ (.head _))),.tail _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
  have u : Deriv (matrix n) (.eq 0 1) sepK 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (by decide) le_rfl
  have f := (changeArg P small 0 1 (u.enlarge le_rfl (by decide))).transport le_rfl a
  have r := (changeArg P small 1 0 (Order.AtRank.symm (by decide) h u)).transport le_rfl a
  rw [Line.read_imp,readAt P σ x y 0 x rfl,readAt P σ x y 1 y rfl] at f r
  exact ⟨f,r⟩

end Q5Bounds.Frontend.SetProof.RawSeparate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeUnionAgreement

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeUnionRestrict
section


/-! # Restricting a literal domain by an ambient predicate with four parameters -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawSeparate
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx up lower)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
  {x y z a b t w : Idx F}

open Uniform (inputScope)
open private Local.outerTheorem from Hub.CodeCoordBase
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
variable {G : Ctx} {P : HF.Formula 5} {σ : Fin 4 → Idx F}

def select (P : HF.Formula 5) (σ : Fin 4 → Idx F) (a t : Idx F) :=
  (lit t a).conj (atArg P σ t)
def point (P : HF.Formula 5) (σ : Fin 4 → Idx F) (a b t : Idx F) :=
  (lit t b).iff (select P σ a t)
def owner (P : HF.Formula 5) (σ : Fin 4 → Idx F) (a b : Idx F) : Form F :=
  (point P (up ∘ σ) (up a) (up b) .here).forallFreeTop Kind.raw

theorem selectRank (p : depth P ≤ 100) (σ : Fin 4 → Idx F) (a t : Idx F) :
    formulaRank (select P σ a t) ≤ 420 := by
  have h := argRank P σ t p
  have g : formulaRank (lit t a) = 0 := rfl
  simp only [select,formulaRank,g]
  omega

theorem pointRank (p : depth P ≤ 100) (σ : Fin 4 → Idx F) (a b t : Idx F) :
    formulaRank (point P σ a b t) ≤ 430 := by
  have h := selectRank p σ a t
  have g : formulaRank (lit t b) = 0 := rfl
  simp only [point,formulaRank,g]; omega

theorem ownerRank (p : depth P ≤ 100) (σ : Fin 4 → Idx F) (a b : Idx F) :
    formulaRank (owner P σ a b) ≤ 432 := by
  have r := pointRank p (up ∘ σ) (up a) (up b) .here
  rw [owner,formulaRank_all]; omega

theorem renameSelect (P : HF.Formula 5) (σ : Fin 4 → Idx F) (a t : Idx F)
    (ρ : VariableRenaming F G) :
    (select P σ a t).renameFree ρ = select P (fun i => ρ (σ i)) (ρ a) (ρ t) := by
  refine congrArg₂ Formula.conj rfl ?_
  change (atArg P σ t).renameFree ρ = _
  refine Eq.trans (Formula.substituteMapped_of_renaming ρ (atArg P σ t)).symm ?_
  change inst (ambient P (Fin.cases (nm t) (nm ∘ σ))) (VariableSubstitution.of_renaming ρ) = _
  rw [Local.substAmbient]
  exact congrArg (ambient P) (funext (Fin.cases rfl fun _ => rfl))

theorem renameOwner (P : HF.Formula 5) (σ : Fin 4 → Idx F) (a b : Idx F)
    (ρ : VariableRenaming F G) :
    (owner P σ a b).renameFree ρ = owner P (fun i => ρ (σ i)) (ρ a) (ρ b) := by
  rw [owner,rename_forall,owner]
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  exact congrArg₂ Formula.iff rfl (renameSelect (G:=.raw :: G) P (up ∘ σ) (up a) .here
    (VariableRenaming.lift ρ))

abbrev Q : Ctx := .raw :: .raw :: .raw :: .raw :: .raw :: inputScope
abbrev base : Assumptions Q :=
  Quot.Input.add (Quot.Input.add (Quot.Input.add (Quot.Input.add (Quot.Input.add context))))
abbrev src : Idx Q := .here
def env : Fin 4 → Idx Q := Fin.cases (up .here) (Fin.cases (up (up .here))
  (Fin.cases (up (up (up .here))) (Fin.cases (up (up (up (up .here)))) Fin.elim0)))
abbrev classBody (P : HF.Formula 5) := select P (up ∘ env) (up src) .here
abbrev C : Ctx := .cls :: Q
abbrev B : Ctx := .raw :: C
abbrev X : Cls C := .fvar .here
abbrev arg : Idx C := .there src
abbrev inc (z : Idx Q) : Idx C := .there z
abbrev shownAt : Form (.raw :: B) :=
  Q5Bounds.Frontend.belongs top ((X.weakenFree Kind.raw).weakenFree Kind.raw)
abbrev slot : Idx B := .here
abbrev declaredAt : Form (.raw :: B) :=
  (lit .here (up slot)).iff ((lower .here (up slot)).conj shownAt)
abbrev issued : Form B :=
  (lower (up arg) slot).conj (declaredAt.forallFreeTop Kind.raw)
abbrev classified (P : HF.Formula 5) := classLaw (classBody P) :: liftHyps .cls base
abbrev published (P : HF.Formula 5) := issued :: liftHyps .raw (classified P)
abbrev checked (P : HF.Formula 5) := liftHyps .raw (published P)
def keys := up ∘ up ∘ inc ∘ env

private theorem under {u : Form F} (h : Deduction Γ u k d) :
    Deduction (Quot.Input.add Γ) (u.weakenFree Kind.raw) k (d+2) :=
  (h.lift .raw).weaken _

private theorem issue : Deduction (liftHyps .cls base) (issued.existsFreeTop Kind.raw) 5961 145 := by
  have h := (under (under (under (under (under Local.outerTheorem))))).lift .cls
  apply (((h.allEBound (nm arg)).allEBound X).allEBound X).enlarge <;> decide +kernel

private theorem classShift (P : HF.Formula 5) :
    (classLaw (classBody P)).weakenFree Kind.raw =
    (shownAt.iff (select P keys (up (up arg)) .here)).forallFreeTop Kind.raw := by
  rw [classLaw,weaken_forall]
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  refine congrArg₂ Formula.iff rfl ?_
  change ((classBody P).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.cls))).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.raw)) = _
  rw [classBody,renameSelect,renameSelect]
  rfl

private theorem classAt (p : depth P ≤ 100) :
    Deduction (checked P) (shownAt.iff (select P keys (up (up arg)) .here)) 5961 4 := by
  have d : Deduction (classified P) (classLaw (classBody P)) 0 0 := .hyp .here
  have a := (d.lift .raw).weaken issued
  rw [classShift] at a
  apply (Local.Owner.opened a).enlarge _ le_rfl
  have c := selectRank p keys (up (up arg)) .here
  have r : formulaRank shownAt ≤ 10 := by decide
  simp only [formulaRank]; omega

private theorem tests (P : HF.Formula 5) : RawUnion.OrderTests (checked P) 123 := by
  have o : RawUnion.OrderTests base 118 :=
    ((((RawUnion.tests.lift.weaken _).lift.weaken _).lift.weaken _).lift.weaken _).lift.weaken _
  have u : RawUnion.OrderTests (liftHyps .cls base) 119 :=
    ⟨o.down.lift .cls,o.trans.lift .cls⟩
  exact ((u.weaken _).lift.weaken _).lift

open private Local.Owner.compare from Hub.CodeCoordBase

private theorem compare {M B X A P T : Form F}
    (issued : Deduction Γ (M.iff (B.conj X)) 5961 130)
    (cl : Deduction Γ (X.iff (A.conj P)) 5961 130)
    (higher : Deduction Γ T 5961 130)
    (chain : Deduction Γ (A.imp (T.imp B)) 5961 130)
    (m : formulaRank M ≤ 500) (b : formulaRank B ≤ 500)
    (x : formulaRank X ≤ 500) (a : formulaRank A ≤ 500) (p : formulaRank P ≤ 500) :
    Deduction Γ (M.iff (A.conj P)) 5961 142 := by
  obtain ⟨u,ur,uh⟩ := issued
  obtain ⟨v,vr,vh⟩ := cl
  obtain ⟨w,wr,wh⟩ := higher
  obtain ⟨z,zr,zh⟩ := chain
  refine ⟨Local.Owner.compare u v w z,?_,?_⟩
  · have dist (a b c : Nat) : max a b + c = max (a+c) (b+c) := by omega
    simp only [Local.Owner.compare,rank_iffI,rank_andI,rank_forward,rank_backward,rank_left,
      rank_right,Proof.rank,formulaRank,dist,max_le_iff]
    repeat' apply And.intro
    all_goals omega
  · simp only [Local.Owner.compare,height_iffI,height_andI,height_forward,height_backward,
      height_left,height_right,height]
    omega

private theorem checkPoint (p : depth P ≤ 100) :
    Deduction (checked P) (point P keys (up (up arg)) (up slot) .here) 5961 142 := by
  have g : Deduction (published P) issued 0 0 := .hyp .here
  have law : Deduction (checked P) declaredAt 5961 130 := by
    apply (Local.Owner.opened g.right).enlarge <;> decide +kernel
  have above : Deduction (checked P) (lower (up (up arg)) (up slot)) 5961 130 :=
    (g.left.lift .raw).enlarge (of_decide_eq_true rfl) (by decide)
  let a := up (up arg)
  let b := up slot
  have rule : Deduction (checked P) ((lit .here a).imp ((lower a b).imp (lower .here b)))
      5961 130 := by
    have l := ((tests P).down.allEBound (nm a)).allEBound top
    have t := (((tests P).trans.allEBound (nm b)).allEBound (nm a)).allEBound top
    have h : Deduction (lit .here a :: checked P) (lit .here a) 0 0 := .hyp .here
    apply ((t.weaken _).mp ((l.weaken _).mp h)).intro.enlarge <;> decide +kernel
  apply compare (A:=lit .here a) (P:=atArg P keys .here) law
    ((classAt p).enlarge le_rfl (by decide)) above rule
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (argRank _ _ _ p).trans (by decide)

abbrev result (P : HF.Formula 5) := owner P (up ∘ env) (up src) .here
abbrev selected (P : HF.Formula 5) := owner P (up ∘ inc ∘ env) (up arg) slot

private theorem closeRestrictionAt (p : depth P ≤ 100) :
    Deduction (published P) (selected P) 5961 143 := by
  apply (checkPoint p).allI.enlarge _ le_rfl
  exact max_le le_rfl ((Nat.add_le_add_right (pointRank p ..) 2).trans (by decide))

private theorem inClass (p : depth P ≤ 100) :
    Deduction (classified P) (((result P).existsFreeTop Kind.raw : Form Q).weakenFree Kind.cls)
      5961 150 := by
  change Deduction (classified P) (((result P).existsFreeTop Kind.raw : Form Q).renameFree
    (VariableRenaming.weaken Kind.cls)) _ _
  rw [Q5Bounds.Frontend.Sets.rename_exists,result,renameOwner]
  change Deduction (classified P) ((selected P).existsFreeTop Kind.raw) _ _
  obtain ⟨u,ur,uh⟩ := issue.weaken (classLaw (classBody P))
  obtain ⟨w,wr,wh⟩ := closeRestrictionAt p
  refine ⟨u.exE w.exIHere,?_,?_⟩
  · erw [rank_exE,rank_exIHere,formulaRank_ex]
    have h : formulaRank (selected P) ≤ 432 := ownerRank p _ _ _
    have b : formulaRank issued ≤ 100 := by decide
    simp only [sortRank]; omega
  · erw [height_exE,height_exIHere]; omega

theorem restrict (p : depth P ≤ 100) :
    Deduction base ((result P).existsFreeTop Kind.raw) 5961 154 := by
  obtain ⟨w,wr,wh⟩ := inClass p
  refine ⟨Proof.classCase (classBody P) w,?_,?_⟩
  · apply (rank_classCase w).trans
    have d : formulaRank (classBody P) ≤ 420 := selectRank p _ _ _
    have e : formulaRank (result P) ≤ 432 := ownerRank p _ _ _
    have f : Q.length ≤ 20 := by decide
    rw [formulaRank_ex]
    simp only [sortRank]; omega
  · rw [height_classCase]
    have f : Q.length ≤ 20 := by decide
    have g : base.length ≤ 20 := by decide
    omega

open private Quot.moveMem from Hub.CodeRankDown
open private ForcedFinish.Link.Convert.get from Hub.CodeRootPairOrder

theorem pointOut (small : depth P ≤ 100) (o : Deduction Γ (point P σ a b t) 5961 4)
    (m : Deduction Γ (lit t b) 100 1) :
    Deduction Γ (select P σ a t) 5961 6 := by
  have u := selectRank small σ a t
  have l : formulaRank (lit t b) = 0 := rfl
  unfold point at o
  obtain ⟨h,hr,hh⟩ := o
  have f : Deduction Γ ((lit t b).imp (select P σ a t)) 5961 5 := by
    refine ⟨h.forward,?_,?_⟩
    · rw [rank_forward]
      simp only [formulaRank,l]; omega
    · rw [height_forward]; omega
  exact f.mp m

theorem pointIn (small : depth P ≤ 100) (o : Deduction Γ (point P σ a b t) 5961 4)
    (m : Deduction Γ (lit t a) 100 1) (k : Deduction Γ (atArg P σ t) sepK 16275) :
    Deduction Γ (lit t b) sepK 16277 := by
  apply (o.backward.mp (m.andI k)).enlarge _ (by decide)
  have u := argRank P σ t small
  have l : formulaRank (lit t b) = 0 := rfl
  have s : formulaRank (lit t a) = 0 := rfl
  simp only [formulaRank,l,s,select,sepK]; omega

theorem dissect (small : depth P ≤ 100) (o : Deduction Γ (select P σ a t) 5961 6) :
    Deduction Γ (lit t a) 5961 7 ∧ Deduction Γ (atArg P σ t) 5961 7 := by
  have u := argRank P σ t small
  have s : formulaRank (lit t a) = 0 := rfl
  constructor
  · apply o.left.enlarge _ le_rfl
    simp only [formulaRank,s]; omega
  · apply o.right.enlarge _ le_rfl
    simp only [formulaRank,s]; omega

private theorem liveChild (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (g : Deduction Γ (guard (nm a)) 100 0)
    (m : Deduction Γ (lit t a) 5961 7) : Deduction Γ (guard (nm t)) 5961 66 := by
  have ind := Local.RankStep.hereditaryChildren (F:=F) (Γ:=Γ) small short
  unfold hereditary at ind
  have h : Deduction Γ (((lit .here (up a)).imp (guard top)).forallFreeTop Kind.raw)
      100 64 := by
    apply ((ind.allE (nm a)).mp g).enlarge (of_decide_eq_true rfl) le_rfl
  apply ((h.allE (nm t)).mp m).enlarge <;> exact of_decide_eq_true rfl

abbrev Owners : Ctx := .raw :: Q
abbrev J : Ctx := .raw :: Owners
abbrev T : Ctx := .raw :: J
abbrev scope (P : HF.Formula 5) := result P :: liftHyps .raw base
abbrev container : Idx Owners := .here
abbrev zed : Idx J := .here
abbrev A : Idx J := up (up src)
abbrev H : Idx J := up container
abbrev params := up ∘ up ∘ env
abbrev candidate (P : HF.Formula 5) := guard top :: liftHyps .raw (scope P)
abbrev predAt (P : HF.Formula 5) (z : Idx J) := atArg P params z
abbrev target (P : HF.Formula 5) := both (mem zed A) (predAt P zed)

theorem openResult (p : depth P ≤ 100) :
    Deduction (liftHyps .raw (scope P)) (point P params A H zed) 5961 2 := by
  have d : Deduction (scope P) (result P) 0 0 := .hyp .here
  apply (Local.Owner.opened d).enlarge _ le_rfl
  have c := pointRank p params A H zed
  change max 0 (formulaRank (point P params A H zed)+3) ≤ _
  omega

theorem guardOwner (p : depth P ≤ 100) : Deduction (scope P) (guard top) 5961 80 := by
  let Δ := lit zed H :: liftHyps .raw (scope P)
  have i : Deduction Δ (lit zed H) 100 1 :=
    (Deduction.hyp .here).enlarge (by decide) (by decide)
  have h := pointOut p (((openResult p).weaken _).enlarge le_rfl (by decide)) i
  have g : Deduction Δ (guard (nm A)) 100 0 :=
    (Deduction.hyp (.there (.there .here))).enlarge (by decide) le_rfl
  have live := liveChild (by decide) (of_decide_eq_true rfl) g (dissect p h).1
  have c : Deduction (scope P) (Local.RankStep.guardedChildren Q) 5961 68 := by
    apply live.intro.allI.enlarge <;> decide +kernel
  have r : Deduction (Local.RankStep.guardedChildren Q :: scope P) (guard top) 100 33 :=
    Local.RankStep.guardI ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply (c.cut r).enlarge <;> decide +kernel

abbrev branch (P : HF.Formula 5) (q : Form J) (b : Idx J) :=
  Quot.pick zed b :: liftHyps .raw (q :: candidate P)
abbrev lifted := up ∘ params

variable {b' : Idx J} {q : Form J}

theorem branchPoint (p : depth P ≤ 100) :
    Deduction (branch P q b') (point P lifted (up A) (up H) .here) 5961 4 := by
  have m : Deduction (candidate P) (owner P params A H) 0 0 := by
    have t : (result P).renameFree (VariableRenaming.weaken Kind.raw) = owner P params A H :=
      renameOwner P (up ∘ env) (up src) .here (VariableRenaming.weaken Kind.raw)
    rw [← t]
    exact .hyp (.there .here)
  have l := (Local.Owner.opened (m.weaken q)).weaken (Quot.pick zed b')
  apply l.enlarge _ le_rfl
  have r := pointRank p lifted (up A) (up H) .here
  change max 0 (formulaRank (point P lifted (up A) (up H) .here) + 3) ≤ _
  omega

private theorem branchLaws (P : HF.Formula 5) (q : Form J) (b' : Idx J) :
    Laws (branch P q b') 14157 := by
  have pushLaws {F : Ctx} {Γ : Assumptions F} {d : Nat} (h : Laws Γ d) :
      Laws (Quot.Input.add Γ) (d+2) := (h.lift .raw).weaken _
  have b : Laws base 14150 := pushLaws (pushLaws (pushLaws (pushLaws (pushLaws startLaws))))
  have g : Laws (scope P) 14152 := (b.lift .raw).weaken _
  have j : Laws (candidate P) 14154 := (g.lift .raw).weaken _
  exact ((j.weaken q).lift .raw).weaken _

theorem branchParams (P : HF.Formula 5) (q : Form J) (b' : Idx J) :
    Live (branch P q b') lifted := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0))))
  · exact (Deduction.hyp (.there (.there (.there (.there (.there .here)))))).enlarge
      (by decide) le_rfl
  · exact (Deduction.hyp (.there (.there (.there (.there (.there (.there .here))))))).enlarge
      (by decide) le_rfl
  · exact (Deduction.hyp (.there (.there (.there (.there (.there (.there (.there .here)))))))).enlarge
      (by decide) le_rfl
  · exact (Deduction.hyp (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))).enlarge
      (by decide) le_rfl

abbrev pair (b : Idx J) := (lit .here (up b)).conj (ep (up zed) .here)

theorem picked (P : HF.Formula 5) (q : Form J) (b' : Idx J) :
    Deduction (branch P q b') (lit .here (up b')) 100 1 ∧
    Deduction (branch P q b') (ep (up zed) .here) 100 1 := by
  have h : Ref (branch P q b') (pair b') := .here
  exact ⟨RawUnion.litOfPick h,RawUnion.eqOfPick h⟩

theorem transfer (p : depth P ≤ 100) (q : Form J) (b' : Idx J)
    (t : Deduction (branch P q b') (lit .here (up A)) 5961 7) :
    Deduction (branch P q b') ((atArg P lifted (up zed)).imp (atArg P lifted .here)) sepK 16274 ∧
    Deduction (branch P q b') ((atArg P lifted .here).imp (atArg P lifted (up zed))) sepK 16274 := by
  let Δ := branch P q b'
  have a : Deduction Δ (guard (nm (up A))) 100 0 :=
    (Deduction.hyp (.there (.there (.there (.there .here))))).enlarge (by decide) le_rfl
  have z : Deduction Δ (guard (nm (up zed))) 100 100 :=
    (Deduction.hyp (.there (.there .here))).enlarge (by decide) (by decide)
  have c := liveChild (by decide) (of_decide_eq_true rfl) a t
  exact agreement P p (supply (branchLaws P q b') (by decide) lifted (branchParams P q b') z
    (c.enlarge le_rfl (by decide)) (picked P q b').2)

end Q5Bounds.Frontend.SetProof.RawSeparate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeUnionRestrict

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeUnionSeparation
section



/-! # Separation for the filter in the equality-graph construction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawSeparate
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx up lower)
open Force (K Pf)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
  {x y z a b t w : Idx F}

open private Quot.moveMem from Hub.CodeRankDown
open private ForcedFinish.Link.Convert.get from Hub.CodeRootPairOrder
variable {P : HF.Formula 5}

theorem bothAt (room : 4096 ≤ k) {p q : Form F} (rp : formulaRank p ≤ 512) (rq : formulaRank q ≤ 512)
    (h : Deduction Γ p k d) (i : Deduction Γ q k d) :
    Deduction Γ (both p q) k (d+4) := by
  have r : Deduction (p.imp (q.imp .falsum) :: Γ) (p.imp (q.imp .falsum)) 0 0 := .hyp .here
  apply ((r.mp (h.weaken _)).mp (i.weaken _)).intro.enlarge
  · simp only [formulaRank]; omega
  · omega

theorem bothI {p q : Form F} (rp : formulaRank p ≤ 512) (rq : formulaRank q ≤ 512)
    (h : Deduction Γ p K d) (i : Deduction Γ q K d) :
    Deduction Γ (both p q) K (d+4) :=
  bothAt (by decide) rp rq h i

theorem targetRank (p : depth P ≤ 100) : formulaRank (target P) ≤ 430 := by
  have a := argRank P params zed p
  have b := memRank zed A
  simp only [target,predAt,both,formulaRank]; omega

theorem put {Ξ : Assumptions T} (b : Idx J)
    (h : Deduction Ξ (lit .here (up b)) sepK 16277)
    (e : Deduction Ξ (ep (up zed) .here) 100 1) :
    Deduction Ξ ((mem zed b).weakenFree Kind.raw) sepK 16280 := by
  rw [memOpen]
  have m : Deduction Ξ (Quot.pick zed b) sepK 16279 := by
    apply (h.andI e).enlarge _ (by decide)
    have a : formulaRank (lit .here (up b)) = 0 := rfl
    have c := epRank (up zed) .here
    simp only [sepK,formulaRank,a]; omega
  obtain ⟨u,ur,uh⟩ := m
  refine ⟨u.exIHere,?_,?_⟩
  · erw [rank_exIHere]
    have a := pickRank zed b
    simp only [sortRank,sepK] at ur ⊢
    omega
  · erw [height_exIHere]; omega

theorem openMember {q r : Form J} {b : Idx J} (rq : formulaRank q ≤ 512) (rp : formulaRank r ≤ 512)
    (m : Deduction (q :: candidate P) (mem zed b) sepK 8)
    (h : Deduction (branch P q b) (r.weakenFree Kind.raw) sepK 16284) :
    Deduction (candidate P) (q.imp r) sepK 16289 := by
  rw [memOpen] at m
  apply (m.exE (q:=r) (b:=Quot.pick zed b) h).intro.enlarge _ (by decide)
  have a := pickRank zed b
  simp only [sepK,formulaRank]; omega

theorem outgoing (p : depth P ≤ 100) :
    Deduction (candidate P) ((mem zed H).imp (target P)) sepK 16289 := by
  refine openMember (b:=H) ((memRank ..).trans (by decide)) ((targetRank p).trans (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide)) ?_
  let q := mem zed H
  obtain ⟨m,e⟩ := picked P q H
  obtain ⟨l,hit⟩ := dissect p (pointOut p (branchPoint p) m)
  have f := (transfer p q H l).2
  have z := (f.mp hit).enlarge (show _ ≤ sepK from by decide) (show _ ≤ 16280 from by decide)
  have u := put A (l.enlarge (by decide) (by decide)) e
  change Deduction (branch P q H)
    (both ((mem zed A).weakenFree Kind.raw) ((atArg P params zed).weakenFree Kind.raw)) sepK 16284
  rw [argShift]
  refine bothAt (k:=sepK) (by decide) ?_ ((argRank _ _ _ p).trans (by decide)) u z
  rw [formulaRank_weaken]
  exact (memRank ..).trans (by decide)

theorem incoming (p : depth P ≤ 100) :
    Deduction (candidate P) ((target P).imp (mem zed H)) sepK 16289 := by
  have h : Deduction (target P :: candidate P) (target P) sepK 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  obtain ⟨m,r⟩ := ForcedFinish.Link.Convert.get (p:=mem zed A) (q:=atArg P params zed)
    (show formulaRank (target P)+16 ≤ sepK from
      (Nat.add_le_add_right (targetRank p) 16).trans (by decide)) h
  refine openMember ((targetRank p).trans (by decide)) ((memRank ..).trans (by decide)) m ?_
  obtain ⟨a,e⟩ := picked P (target P) A
  have y := (transfer p (target P) A (a.enlarge (by decide) (by decide))).1
  have z := (r.lift .raw).weaken (Quot.pick zed A)
  rw [argShift] at z
  have l := pointIn p (branchPoint p) a ((y.mp z).enlarge (by decide) (by decide))
  exact (put H l e).enlarge le_rfl (by decide)

def describe (P : HF.Formula 5) : Form Owners :=
  ((guard top).imp (both ((mem zed H).imp (target P))
    ((target P).imp (mem zed H)))).forallFreeTop Kind.raw

private theorem guardRank {F : Ctx} (x : Raw F) : formulaRank (guard x) = 11 := rfl

theorem descRank (p : depth P ≤ 100) : formulaRank (describe P) ≤ 470 := by
  have a := targetRank p
  have b := memRank zed H
  simp only [describe,target,both,formulaRank,formulaRank_all,guardRank] at a ⊢
  omega

theorem specified (p : depth P ≤ 100) : Deduction (scope P) (describe P) sepK 16295 := by
  have a := targetRank p
  have b := memRank zed H
  have m := bothAt (k:=sepK) (by decide) (p:=(mem zed H).imp (target P)) (q:=(target P).imp (mem zed H))
    (by rw [formulaRank]; omega) (by rw [formulaRank]; omega) (outgoing p) (incoming p)
  apply m.intro.allI.enlarge _ le_rfl
  simp only [target,both,formulaRank,sepK,guardRank] at a ⊢
  omega

theorem freshAt (room : 4096 ≤ k) {p : Form (.raw :: F)} {Ξ : Assumptions (.raw :: F)}
    (r : formulaRank p ≤ 512) (a : Deduction Ξ (guard top) k d)
    (b : Deduction Ξ p k d) :
    Deduction Ξ ((quantified p).weakenFree Kind.raw) k (d+4) := by
  let test := (guard (top : Raw (.raw :: F))).imp (p.imp .falsum)
  let no := Formula.weakenFree (σ:=language) Kind.raw (test.forallFreeTop Kind.raw)
  have t : Deduction (no :: Ξ) test k 1 := by
    let q : Proof (no :: Ξ) no := .hyp .here
    refine ⟨Proof.allEHere (p:=test) q,?_,?_⟩
    · have z : q.rank = 0 := rfl
      rw [rank_allEHere,z]
      simp only [test,formulaRank,guardRank]; omega
    · rw [height_allEHere]; exact le_rfl
  apply ((t.mp (a.weaken _)).mp (b.weaken _)).intro.enlarge
  · simp only [no,test,formulaRank_weaken,formulaRank_all,formulaRank,guardRank]; omega
  · omega

theorem fresh {p : Form (.raw :: F)} {Ξ : Assumptions (.raw :: F)}
    (r : formulaRank p ≤ 512) (a : Deduction Ξ (guard top) K d)
    (b : Deduction Ξ p K d) :
    Deduction Ξ ((quantified p).weakenFree Kind.raw) K (d+4) :=
  freshAt (by decide) r a b

theorem existsAt (p : depth P ≤ 100) : Deduction base (quantified (describe P)) sepK 16303 := by
  have body := freshAt (k:=sepK) (by decide) ((descRank p).trans (by decide))
    ((guardOwner p).enlarge (by decide) (by decide)) (specified p)
  apply ((restrict p).exE (q:=quantified (describe P)) body).enlarge _ (by decide)
  have u := descRank p
  have v : formulaRank (result P) ≤ 432 := ownerRank p _ _ _
  simp only [quantified,formulaRank_all,formulaRank,guardRank,sepK]; omega

def closeAt {F : Ctx} (p : Form (.raw :: F)) : Form F :=
  ((guard top).imp p).forallFreeTop Kind.raw

def statement (P : HF.Formula 5) : Form Uniform.inputScope :=
  closeAt (closeAt (closeAt (closeAt (closeAt (quantified (describe P))))))

theorem close (p : depth P ≤ 100) : Deduction context (statement P) sepK 16313 := by
  have t := existsAt p
  unfold base Quot.Input.add at t
  apply t.intro.allI.intro.allI.intro.allI.intro.allI.intro.allI.enlarge _ le_rfl
  have u := descRank p
  simp only [quantified,formulaRank_all,formulaRank,guardRank,sepK]; omega

def predicate := Atoms.Equation.eligible ⟨3,4,4⟩ 1 2 (0 : Fin 5)

theorem predSmall : depth predicate ≤ 100 :=
  (Atoms.Equation.eligibleDepth ..).trans (by decide)

def indices : Fin 5 → Fin 7 := Fin.cases 0 (fun i => i.succ.succ.succ)

def sepF (P : HF.Formula 5) : HF.Formula 0 :=
  let a := VonNeumannArithmetic.andF (.mem 0 2) (SetArithmetic.rename indices P)
  Atoms.Equation.closeFive (VonNeumannArithmetic.ex (.all
    (VonNeumannArithmetic.andF ((HF.Formula.mem 0 1).imp a) (a.imp (.mem 0 1)))))

private def extend {n : Nat} (v : Fin n → Raw F) : Fin (n+1) → Raw (.raw :: F) :=
  Fin.cases top (fun i => (v i).weakenFree Kind.raw)

private def full : Fin 7 → Raw J :=
  extend (extend (extend (extend (extend (extend (extend Fin.elim0))))))

private theorem atSlot (P : HF.Formula 5) :
    ambient (SetArithmetic.rename indices P) full = predAt P zed := by
  rw [Local.ambientRename,predAt,atArg]
  apply congrArg (ambient P)
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl fun i => i.elim0)))))

private def wrapper (p : Form J) : Form Uniform.inputScope :=
  let t := both (mem zed A) p
  let m := both ((mem zed H).imp t) (t.imp (mem zed H))
  closeAt (closeAt (closeAt (closeAt (closeAt (quantified (closeAt m))))))

theorem sepSmall (p : depth P ≤ 100) :
    Deduction context (ambient (sepF P) Fin.elim0) sepK 16313 := by
  change Deduction context (wrapper (ambient (SetArithmetic.rename indices P) full)) sepK 16313
  rw [atSlot]
  exact close p

theorem sepGround (p : depth P ≤ 100) :
    Deduction context (ambient (sepF P) Fin.elim0) K 16313 :=
  (sepSmall p).enlarge (by decide) le_rfl

theorem shape : sepF predicate = Atoms.Equation.separation := rfl

theorem ground :
    Deduction context (ambient Atoms.Equation.separation Fin.elim0) K 16313 := by
  rw [← shape]
  exact sepGround predSmall

end Q5Bounds.Frontend.SetProof.RawSeparate

namespace Q5Bounds.Frontend.SetProof
open LaverWA0
open CodeInduction CodeInduction.ForcedFinish
open Source (Deduction)
open Atoms.Equation (separation)

theorem filterAtSetup : Deduction start (Line.read separation Fin.elim0) (2^256) 16323 :=
  Source.Forcing.Realize.Critical.Local.Vacant.closedAtSetup (p:=separation) RawSeparate.ground

def withFilter (Ω : List (HF.Formula 1)) :=
  closedAtInput separation :: withUnion Ω

theorem Background.withFilter {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (SetProof.withFilter Ω) :=
  h.withUnion.consClosed filterAtSetup le_rfl (by decide)

theorem filterInput (Ω : List (HF.Formula 1)) :
    closedAtInput separation ∈ withFilter Ω := List.mem_cons_self

theorem filterUnion (Ω : List (HF.Formula 1)) :
    closedAtInput (PureZFCore.sentence .union) ∈ withFilter Ω := .tail _ (unionInput Ω)

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeUnionSeparation

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeUnionRelation
section



/-! # Reading the guarded binary relation of a Collection instance -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawCollect
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up coded edgeRank codedRank)
open Compose (atRaw rCoord rEdge rConj rIff rImp)
open Merge (liftC)
open Force (K Pf)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d n : Nat}
  {x y z a b t w u v : Idx F} {c l : C F}
  {P : HF.Formula (n+2)} {σ : Fin n → Idx F}

open private fwd raiseRef from Hub.CodeCoordBase

def readAt (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (x y : Idx F) : Form F :=
  ambient P (Fin.cases (nm y) (Fin.cases (nm x) (nm ∘ σ)))

def relation (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (x y : Idx F) : Form F :=
  (guard (nm y)).conj (readAt P σ x y)

def readCode (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (z x y : Idx F) : Form F :=
  (coord (nm x) (nm y) (nm z)).imp (relation P σ x y)

def row (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (z x : Idx F) : Form F :=
  (readCode P (up ∘ σ) (up z) (up x) .here).forallFreeTop Kind.raw

def block (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (z : Idx F) : Form F :=
  (row P (up ∘ σ) (up z) .here).forallFreeTop Kind.raw

abbrev predicate (P : HF.Formula (n+2)) (σ : Fin n → Idx F) := block P (up ∘ σ) .here

def law (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (c : C F) : Form F :=
  ((belongs top (.fvar (up c))).iff (predicate P σ)).forallFreeTop Kind.raw

theorem guardRank (x : Raw F) : formulaRank (guard x) = 11 := rfl

theorem readRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (x y : Idx F) :
    formulaRank (readAt P σ x y) ≤ 378 :=
  (ambientCost P _).trans (by omega)

theorem relRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (x y : Idx F) :
    formulaRank (relation P σ x y) ≤ 378 := by
  rw [relation,formulaRank,guardRank]
  exact max_le (by decide) (readRank p ..)

theorem codeRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (z x y : Idx F) :
    formulaRank (readCode P σ z x y) ≤ 380 := by
  have h := relRank p σ x y
  rw [readCode,formulaRank,rank_coord]; omega

theorem rowRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (z x : Idx F) :
    formulaRank (row P σ z x) ≤ 382 := by
  rw [row,formulaRank_all]
  exact Nat.add_le_add_right (codeRank p ..) 2

theorem blockRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (z : Idx F) :
    formulaRank (block P σ z) ≤ 384 := by
  rw [block,formulaRank_all]
  exact Nat.add_le_add_right (rowRank p ..) 2

theorem rRead (ρ : VariableRenaming F G) (P : HF.Formula (n+2)) (σ : Fin n → Idx F)
    (x y : Idx F) :
    (readAt P σ x y).renameFree ρ = readAt P (fun i => ρ (σ i)) (ρ x) (ρ y) := by
  refine Eq.trans (Formula.substituteMapped_of_renaming ρ (readAt P σ x y)).symm ?_
  change inst (ambient P (Fin.cases (nm y) (Fin.cases (nm x) (nm ∘ σ))))
    (VariableSubstitution.of_renaming ρ) = _
  rw [Local.substAmbient]
  exact congrArg (ambient P) (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

theorem rRel (ρ : VariableRenaming F G) (P : HF.Formula (n+2)) (σ : Fin n → Idx F)
    (x y : Idx F) :
    (relation P σ x y).renameFree ρ = relation P (fun i => ρ (σ i)) (ρ x) (ρ y) :=
  congrArg₂ Formula.conj rfl (rRead ρ P σ x y)

theorem rCode (ρ : VariableRenaming F G) (P : HF.Formula (n+2)) (σ : Fin n → Idx F)
    (z x y : Idx F) : (readCode P σ z x y).renameFree ρ =
      readCode P (fun i => ρ (σ i)) (ρ z) (ρ x) (ρ y) :=
  congrArg₂ Formula.imp (rCoord ρ x y z) (rRel ρ P σ x y)

theorem rRow (ρ : VariableRenaming F G) (P : HF.Formula (n+2)) (σ : Fin n → Idx F)
    (z x : Idx F) : (row P σ z x).renameFree ρ = row P (fun i => ρ (σ i)) (ρ z) (ρ x) := by
  rw [row,rename_forall,rCode]
  rfl

theorem rBlock (ρ : VariableRenaming F G) (P : HF.Formula (n+2)) (σ : Fin n → Idx F)
    (z : Idx F) : (block P σ z).renameFree ρ = block P (fun i => ρ (σ i)) (ρ z) := by
  rw [block,rename_forall,rRow]
  rfl

theorem rLaw (ρ : VariableRenaming F G) (P : HF.Formula (n+2)) (σ : Fin n → Idx F)
    (c : C F) : (law P σ c).renameFree ρ = law P (fun i => ρ (σ i)) (ρ c) := by
  simp only [law,rename_forall,rIff,predicate,rBlock]
  rfl

theorem lawAtClass (P : HF.Formula (n+2)) (σ : Fin n → Idx F) :
    classLaw (predicate P σ) = law P (liftC ∘ σ) .here := by
  unfold classLaw law
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  refine congrArg₂ Formula.iff rfl ?_
  rw [underParam,predicate,rBlock]
  rfl

def raise (h : Ref Γ (law P σ c)) :
    Ref (liftHyps .raw Γ) (law P (up ∘ σ) (up c)) := by
  have t := raiseRef h
  rw [Compose.weaken,rLaw] at t
  exact t

theorem readLaw (p : depth P ≤ 90) (h : Ref Γ (law P σ c)) (q : Form (.raw :: F)) :
    Deduction (q :: liftHyps .raw Γ)
      ((belongs top (.fvar (up c))).iff (predicate P σ)) 512 1 := by
  have a : Deduction (q :: liftHyps .raw Γ) (law P (up ∘ σ) (up c)) 0 0 :=
    .hyp (.there (raise h))
  unfold law at a
  have t := a.allE (nm .here)
  rw [atRaw,rIff,predicate,rBlock] at t
  apply t.enlarge _ le_rfl
  simp only [formulaRank,rank_belongs]
  have a := blockRank p (up ∘ (up ∘ σ)) .here
  omega

private theorem useBlock (p : depth P ≤ 90) (u v : Idx F)
    (h : Deduction Γ (block P σ z) 512 4) : Deduction Γ (readCode P σ z u v) 512 6 := by
  have t : Deduction Γ (row P σ z u) 512 5 := by
    unfold block at h
    have w := h.allE (nm u)
    rw [atRaw,rRow] at w
    apply w.enlarge _ le_rfl
    exact max_le le_rfl ((Nat.add_le_add_right (rowRank p ..) 3).trans (by decide))
  unfold row at t
  have w := t.allE (nm v)
  rw [atRaw,rCode] at w
  apply w.enlarge _ le_rfl
  exact max_le le_rfl ((Nat.add_le_add_right (codeRank p ..) 3).trans (by decide))

theorem collapse (p : depth P ≤ 90) (h : Ref Γ (law P σ c)) (u v : Idx F) :
    Deduction Γ ((Graph.edge c u v).imp (relation P σ u v)) 512 16 := by
  let Δ := Graph.edge c u v :: Γ
  let Θ := coded c u v :: liftHyps .raw Δ
  have d : Deduction Δ ((coded c u v).existsFreeTop Kind.raw) 0 0 := .hyp .here
  have w : Deduction Θ (coded c u v) 0 0 := .hyp .here
  unfold coded at w
  have b : Deduction Θ (predicate P σ) 512 4 := by
    apply ((fwd (readLaw p (.there (q := Graph.edge c u v) h) (coded c u v))).mp w.right).enlarge
    · have r : formulaRank (predicate P σ) ≤ 384 := blockRank p _ _
      simp only [formulaRank,rank_coord,rank_belongs]; omega
    · decide
  have a := (useBlock p (up u) (up v) b).mp w.left
  have s : Deduction Θ ((relation P σ u v).weakenFree Kind.raw) 512 7 := by
    rw [Compose.weaken,rRel]
    apply a.enlarge _ le_rfl
    simp only [formulaRank,rank_coord,rank_belongs]; decide
  apply (d.exE (q:=relation P σ u v) s).intro.enlarge
  · have t := relRank p σ u v
    simp only [formulaRank,codedRank,edgeRank]; omega
  · decide

end Q5Bounds.Frontend.SetProof.RawCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeUnionRelation

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeUnionEncode
section


/-! # Coding a guarded witness by an ordered pair -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawCollect
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up coded edgeRank codedRank)
open Compose (atRaw rCoord rEdge rConj rIff rImp)
open Merge (liftC)
open Force (K Pf)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d n : Nat}
  {x y z a b t w u v : Idx F} {c l : C F}
  {P : HF.Formula (n+2)} {σ : Fin n → Idx F}

open Graph (codeAt codeFor uniqueAt)
open Merge (pairs)

private theorem subst {q : Form (.raw :: F)} (e : Deduction Γ (Diagonal.same a b) 1100 1040)
    (h : Deduction Γ (q.instantiateFreeTop (nm a)) 1100 d) (r : formulaRank q ≤ 378) :
    Deduction Γ (q.instantiateFreeTop (nm b)) 1100 (max d 1041 + 1) := by
  obtain ⟨u,ur,uh⟩ := e
  obtain ⟨w,wr,wh⟩ := h
  refine ⟨u.eqSubst q w,?_,?_⟩
  · rw [rank_eqSubst]; omega
  · rw [height_eqSubst]; omega

private theorem transport (p : depth P ≤ 90) (h : Deduction Γ (relation P σ a b) 512 8)
    (ha : Deduction Γ (Diagonal.same a u) 1100 1040)
    (hb : Deduction Γ (Diagonal.same b v) 1100 1040) :
    Deduction Γ (relation P σ u v) 1100 1050 := by
  let q := relation P (up ∘ σ) .here (up b)
  have g : Deduction Γ (q.instantiateFreeTop (nm a)) 1100 8 := by
    rw [atRaw,rRel]; exact h.enlarge (by decide) le_rfl
  have t := subst (q:=q) ha g (relRank p ..)
  rw [atRaw,rRel] at t
  let r := relation P (up ∘ σ) (up u) .here
  have s : Deduction Γ (r.instantiateFreeTop (nm b)) 1100 1042 := by
    rw [atRaw,rRel]; exact t
  have k := subst (q:=r) hb s (relRank p ..)
  rw [atRaw,rRel] at k
  exact k.enlarge le_rfl (by decide)

private theorem unique (p : depth P ≤ 90) (u v : Idx F)
    (w : Deduction Γ (coord (nm a) (nm b) (nm z)) 16 6)
    (h : Deduction Γ (relation P σ a b) 512 7) :
    Deduction Γ (readCode P σ z u v) 1100 1051 := by
  let q := coord (nm u) (nm v) (nm z)
  let Δ := q :: Γ
  have i : Deduction Δ q 0 0 := .hyp .here
  have d := (uniqueAt (Γ:=Δ) a b u v z |>.mp (w.weaken _)).mp i
  have l : Deduction Δ (Diagonal.same a u) 1100 1040 := by
    apply d.left.enlarge <;> exact of_decide_eq_true rfl
  have r : Deduction Δ (Diagonal.same b v) 1100 1040 := by
    apply d.right.enlarge <;> exact of_decide_eq_true rfl
  apply (transport p (h.weaken _) l r).intro.enlarge _ le_rfl
  exact max_le le_rfl ((codeRank p ..).trans (by decide))

private theorem build (p : depth P ≤ 90) (w : Deduction Γ (coord (nm a) (nm b) (nm z)) 0 0)
    (h : Deduction Γ (relation P σ a b) 512 4) :
    Deduction Γ (block P σ z) 1100 1053 := by
  let Δ := liftHyps .raw (liftHyps .raw Γ)
  have t : Deduction Δ (coord (nm (up (up a))) (nm (up (up b))) (nm (up (up z)))) 0 2 :=
    (w.lift .raw).lift .raw
  have l : Deduction Δ (relation P (up ∘ up ∘ σ) (up (up a)) (up (up b))) 512 6 := by
    have w := (h.lift .raw).lift .raw
    simp only [Compose.weaken,rRel] at w
    exact w
  have r := unique p (up .here) .here (t.enlarge (by decide) (by decide))
    (l.enlarge le_rfl (by decide))
  apply r.allI.allI.enlarge _ le_rfl
  rw [formulaRank_all]
  have h := codeRank p (up ∘ up ∘ σ) (up (up z)) (up .here) .here
  omega

private theorem onCode (p : depth P ≤ 90) (h : Ref Γ (law P σ c))
    (r : Ref Γ (relation P σ a b)) :
    Deduction (coord (nm (up a)) (nm (up b)) top :: liftHyps .raw Γ)
      ((Graph.edge c a b).weakenFree Kind.raw) 1200 1064 := by
  let q := coord (nm (up a)) (nm (up b)) top
  let Δ := q :: liftHyps .raw Γ
  have w : Deduction Δ q 0 0 := .hyp .here
  have l : Deduction Δ (relation P (up ∘ σ) (up a) (up b)) 512 4 := by
    have t := (Deduction.hyp r).lift .raw
    rw [Compose.weaken,rRel] at t
    exact (t.weaken q).enlarge (by decide) (by decide)
  have e := build p w l
  have t : Deduction Δ (coded c a b) 1200 1060 := by
    apply (w.andI ((readLaw p h q).backward.mp e)).enlarge
    · have j : formulaRank (predicate P σ) ≤ 384 := blockRank p _ _
      simp only [q,formulaRank,rank_belongs,rank_coord]; omega
    · decide
  obtain ⟨g,gr,gh⟩ := t
  refine ⟨g.exIHere,?_,?_⟩
  · erw [rank_exIHere,codedRank]; exact max_le gr (by decide)
  · erw [height_exIHere]; omega

theorem install (p : depth P ≤ 90) (h : Ref Γ (law P σ c)) (w : pairs Γ 155)
    (r : Ref Γ (relation P σ a b)) :
    Deduction Γ (Graph.edge c a b) 6000 1600 := by
  have q := codeAt a b (pairAll_cost (w.enlarge le_rfl (by decide)))
  unfold codeFor at q
  apply (q.exE (q:=Graph.edge c a b) (onCode p h r)).enlarge
  · simp only [edgeRank,rank_coord]; decide
  · decide

def found (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (x : Idx F) : Form F :=
  (relation P (up ∘ σ) (up x) .here).existsFreeTop Kind.raw

def inside (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (x b : Idx F) : Form F :=
  (lit .here (up b)).conj (relation P (up ∘ σ) (up x) .here) |>.existsFreeTop Kind.raw

def choice (c : C F) (x : Idx F) : Form F :=
  (Graph.edge (up c) (up x) .here).existsFreeTop Kind.raw

def low (c : C F) (x b : Idx F) : Form F :=
  ((lower .here (up b)).conj (Graph.edge (up c) (up x) .here)).existsFreeTop Kind.raw

theorem foundRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (x : Idx F) :
    formulaRank (found P σ x) ≤ 378 := by
  rw [found,formulaRank_ex]
  exact max_le (by decide) (relRank p ..)

theorem insideRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (x b : Idx F) :
    formulaRank (inside P σ x b) ≤ 378 := by
  rw [inside,formulaRank_ex,formulaRank]
  exact max_le (by decide) (max_le (Nat.zero_le _) (relRank p ..))

theorem someEdge (p : depth P ≤ 90) (h : Ref Γ (law P σ c)) (w : pairs Γ 153)
    (r : Deduction Γ (found P σ x) 0 0) :
    Deduction Γ (choice c x) 6000 1605 := by
  let l := relation P (up ∘ σ) (up x) .here
  let Δ := l :: liftHyps .raw Γ
  have i : Ref Δ (law P (up ∘ σ) (up c)) := .there (raise h)
  have t := install p i ((Merge.liftPairs .raw w).weaken l)
    (show Ref Δ (relation P (up ∘ σ) (up x) .here) from .here)
  obtain ⟨u,ur,uh⟩ := t
  have s : Deduction Δ ((choice c x).weakenFree Kind.raw) 6000 1601 := by
    refine ⟨u.exIHere,?_,?_⟩
    · erw [rank_exIHere,edgeRank]; exact max_le ur (by decide)
    · erw [height_exIHere]; omega
  unfold found at r
  apply (r.exE (q:=choice c x) s).enlarge _ le_rfl
  have t := relRank p (up ∘ σ) (up x) .here
  simp only [choice,formulaRank_ex,edgeRank,sortRank]; omega

end Q5Bounds.Frontend.SetProof.RawCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeUnionEncode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeUnionRegistration
section


/-! # Retaining the registered collection rule of the outer declaration -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawCollect
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up coded edgeRank codedRank)
open Compose (atRaw rCoord rEdge rConj rIff rImp)
open Merge (liftC)
open Force (K Pf)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d n : Nat}
  {x y z a b t w u v : Idx F} {c l : C F}
  {P : HF.Formula (n+2)} {σ : Fin n → Idx F}

open GraphKit
open GraphSetup (names)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open private Q5Bounds.Frontend.Source.Forcing.Realize.Critical.project enter from Hub.Bundle

def sequent (c : C F) (x b : Idx F) :=
  ((lower x b).conj (choice c x)).imp (low c x b)

def one (c : C F) (b : Idx F) : Form F :=
  (sequent (up c) .here (up b)).forallFreeTop Kind.raw

def unary (l : C F) (x b : Idx F) :=
  (lit x b).iff ((lower x b).conj (belongs (nm x) (.fvar l)))

def members (l : C F) (b : Idx F) : Form F :=
  (unary (up l) .here (up b)).forallFreeTop Kind.raw

def packet (a : Idx F) (l c : C F) (b : Idx F) :=
  (lower a b).conj ((members l b).conj (one c b))

def issue (a : Idx F) (l c : C F) : Form F :=
  (packet (up a) (up l) (up c) .here).existsFreeTop Kind.raw

def scheme (F : Ctx) : Form F :=
  (((issue (liftC (liftC .here)) (liftC .here) .here).forallFreeTop Kind.cls).forallFreeTop
    Kind.cls).forallFreeTop Kind.raw

theorem rChoice (ρ : VariableRenaming F G) (c : C F) (x : Idx F) :
    (choice c x).renameFree ρ = choice (ρ c) (ρ x) := by
  rw [choice,Q5Bounds.Frontend.Sets.rename_exists,rEdge]; rfl

theorem rLow (ρ : VariableRenaming F G) (c : C F) (x b : Idx F) :
    (low c x b).renameFree ρ = low (ρ c) (ρ x) (ρ b) := by
  rw [low,Q5Bounds.Frontend.Sets.rename_exists,rConj,rEdge]; rfl

theorem rSequent (ρ : VariableRenaming F G) (c : C F) (x b : Idx F) :
    (sequent c x b).renameFree ρ = sequent (ρ c) (ρ x) (ρ b) := by
  rw [sequent,rImp,rConj,rChoice,rLow]; rfl

theorem rPacket (ρ : VariableRenaming F G) (a : Idx F) (l c : C F) (b : Idx F) :
    (packet a l c b).renameFree ρ = packet (ρ a) (ρ l) (ρ c) (ρ b) := by
  rw [packet,rConj,rConj,one,rename_forall,rSequent]; rfl

theorem rScheme (ρ : VariableRenaming F G) : (scheme F).renameFree ρ = scheme G := by
  rw [scheme,rename_forall,rename_forall,rename_forall,issue,
    Q5Bounds.Frontend.Sets.rename_exists,rPacket]; rfl

theorem packetRank (a : Idx F) (l c : C F) (b : Idx F) :
    formulaRank (packet a l c b) ≤ 100 := by
  have m : formulaRank (members l b) ≤ 10 := of_decide_eq_true rfl
  have r : formulaRank (lower a b) = 0 := rfl
  have s : formulaRank (lower .here (up b)) = 0 := rfl
  have t : formulaRank (lower .here (up (up b))) = 0 := rfl
  simp only [packet,one,sequent,choice,low,formulaRank,formulaRank_all,
    formulaRank_ex,edgeRank,r,s,t,sortRank]
  omega

private abbrev shell (a : Form (.raw :: Outer.inputs)) : Form names :=
  (((a.existsFreeTop Kind.raw).forallFreeTop Kind.cls).forallFreeTop Kind.cls).forallFreeTop Kind.raw

private def narrow {Γ : Assumptions names} {a b c r e : Form (.raw :: Outer.inputs)}
    (d : Proof Γ (shell (a.conj (b.conj (r.conj (c.conj e)))))) :
    Proof Γ (shell (a.conj (b.conj c))) := by
  let w := (((((d.lift .raw).allEHere).lift .cls).allEHere).lift .cls).allEHere
  refine .allI (.allI (.allI (w.exE ?_)))
  let p := a.conj (b.conj (r.conj (c.conj e)))
  let Δ := p :: liftHyps .raw (liftHyps .cls (liftHyps .cls (liftHyps .raw Γ)))
  have v : Proof Δ p := .hyp .here
  exact (v.left.andI (v.right.left.andI v.right.right.right.left)).exIHere

private theorem dist (a b c : Nat) : max a b + c = max (a+c) (b+c) := by omega

set_option maxHeartbeats 650000 in
private theorem narrowCost {Γ : Assumptions names} {a b c r e : Form (.raw :: Outer.inputs)}
    (k : formulaRank (a.conj (b.conj (r.conj (c.conj e)))) ≤ 5900)
    (d : Deduction Γ (shell (a.conj (b.conj (r.conj (c.conj e))))) 5961 105) :
    Deduction Γ (shell (a.conj (b.conj c))) 5961 128 := by
  obtain ⟨u,ru,hu⟩ := d
  refine ⟨narrow u,?_,?_⟩
  · simp only [formulaRank,max_le_iff] at k
    simp only [narrow,Proof.rank,rank_exE,rank_exIHere,rank_andI,rank_left,
      rank_right,rank_allEHere,rank_lift,formulaRank_all,formulaRank_ex,
      formulaRank,sortRank,dist,max_le_iff]
    repeat' apply And.intro
    all_goals omega
  · simp only [narrow,height,height_exE,height_exIHere,height_andI,height_left,
      height_right,height_allEHere,height_lift]
    omega

abbrev Issuing (Γ : Assumptions F) (d : Nat) := Deduction Γ (scheme F) 5961 d

set_option maxHeartbeats 800000 in
theorem startIssuing : Issuing context 131 := by
  have ht : Outer.test ∈ GraphKit.standard requests := List.mem_append_right _ (.head _)
  have d : Deduction (assumptions (GraphKit.standard requests)) Outer.test.statement 5961 105 :=
    Q5Bounds.Frontend.Source.Forcing.Realize.Critical.project ⟨_,ht,rfl⟩
  have k : formulaRank (ScopedFinite.OuterScheme.packet Outer.subject Outer.desc [Outer.binary]) ≤ 5900 :=
    (ScopedFinite.OuterScheme.packetRank ..).trans (by decide +kernel)
  have h : Deduction (assumptions (GraphKit.standard requests)) (scheme names) 5961 128 :=
    narrowCost k d
  have j := enter h
  rw [Compose.weaken,rScheme] at j
  exact j

theorem liftIssue (h : Issuing Γ d) (s : Kind) : Issuing (liftHyps s Γ) (d+1) := by
  have g := h.lift s
  rw [Compose.weaken,rScheme] at g
  exact g

theorem rIssue (ρ : VariableRenaming F G) (a : Idx F) (l c : C F) :
    (issue a l c).renameFree ρ = issue (ρ a) (ρ l) (ρ c) := by
  rw [issue,Q5Bounds.Frontend.Sets.rename_exists,rPacket]; rfl

def subCls (x : C F) : VariableRenaming (.cls :: F) F := fun {_} i =>
  match i with
  | .here => x
  | .there j => j

theorem atCls (p : Form (.cls :: F)) (x : C F) :
    p.instantiateFreeTop (.fvar x) = p.renameFree (subCls x) := by
  rw [show p.renameFree (subCls x) =
      inst p (VariableSubstitution.of_renaming (subCls x))
      from (Formula.substituteMapped_of_renaming _ _).symm]
  simp only [inst,Formula.substituteFree,Substitution.free_map,Formula.instantiateFreeTop,
    Substitution.instantiateFreeTop,Formula.substitute]
  congr 1
  funext s i
  cases i <;> rfl

theorem issueRank (a : Idx F) (l c : C F) :
    formulaRank (issue a l c) ≤ 100 := by
  rw [issue,formulaRank_ex]
  exact max_le (by decide) (packetRank ..)

theorem issueAt (h : Issuing Γ d) (a : Idx F) (l c : C F) :
    Deduction Γ (issue a l c) 5961 (d+3) := by
  have s : Deduction Γ (((issue (liftC (liftC a)) (liftC .here) .here).forallFreeTop
        Kind.cls).forallFreeTop Kind.cls) 5961 (d+1) := by
    unfold Issuing scheme at h
    have t := h.allE (nm a)
    rw [atRaw,rename_forall,rename_forall,rIssue] at t
    apply t.enlarge _ le_rfl
    rw [formulaRank_all,formulaRank_all]
    exact max_le le_rfl ((Nat.add_le_add_right (issueRank ..) 7).trans (by decide))
  have u : Deduction Γ ((issue (liftC a) (liftC l) .here).forallFreeTop Kind.cls) 5961 (d+2) := by
    have t := s.allE (.fvar l)
    rw [atCls,rename_forall,rIssue] at t
    apply t.enlarge _ le_rfl
    rw [formulaRank_all]
    exact max_le le_rfl ((Nat.add_le_add_right (issueRank ..) 5).trans (by decide))
  have t := u.allE (.fvar c)
  rw [atCls,rIssue] at t
  apply t.enlarge _ le_rfl
  exact max_le le_rfl ((Nat.add_le_add_right (issueRank ..) 3).trans (by decide))

end Q5Bounds.Frontend.SetProof.RawCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeUnionRegistration

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeUnionBound
section


/-! # The registered relation gives bounded literal witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawCollect
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up coded edgeRank codedRank)
open Compose (atRaw rCoord rEdge rConj rIff rImp)
open Merge (liftC)
open Force (K Pf)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d n : Nat}
  {x y z a b t w u v : Idx F} {c l : C F}
  {P : HF.Formula (n+2)} {σ : Fin n → Idx F}

open private fwd raiseRef from Hub.CodeCoordBase
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

def marks (l : C F) : Form F :=
  ((belongs top (.fvar (up l))).iff (guard top)).forallFreeTop Kind.raw

def raisePacket (h : Ref Γ (packet a l c b)) :
    Ref (liftHyps .raw Γ) (packet (up a) (up l) (up c) (up b)) := by
  have t := raiseRef h
  rw [Compose.weaken,rPacket] at t
  exact t

theorem getMark (h : Ref Γ (marks l)) (x : Idx F) :
    Deduction Γ ((belongs (nm x) (.fvar l)).iff (guard (nm x))) 100 1 := by
  have t := Deduction.hyp h
  unfold marks at t
  apply (t.allE (nm x)).enlarge _ le_rfl
  exact of_decide_eq_true rfl

theorem oneRank (c : C F) (b : Idx F) : formulaRank (one c b) = 12 := by
  simp only [one,sequent,choice,low,formulaRank_all,formulaRank_ex,formulaRank,edgeRank]
  rfl

theorem membersRank (l : C F) (b : Idx F) : formulaRank (members l b) = 5 := rfl

theorem memberAt (h : Ref Γ (packet a l c b)) (x : Idx F) :
    Deduction Γ (unary l x b) 100 3 := by
  have t : Deduction Γ (packet a l c b) 0 0 := .hyp h
  unfold packet at t
  have j := t.right.left
  unfold members at j
  apply (j.allE (nm x)).enlarge _ le_rfl
  simp only [formulaRank,oneRank]
  exact of_decide_eq_true rfl

theorem lowerRank (a b : Idx F) : formulaRank (lower a b) = 0 := rfl

theorem guardOwner {Ξ : Assumptions (.raw :: F)} {a : Idx (.raw :: F)} {l c : C (.raw :: F)}
    (h : Ref Ξ (packet a l c .here)) (i : Ref Ξ (marks l)) :
    Deduction Ξ (guard top) 100 33 := by
  apply Local.RankStep.guardI
  let q := lit .here (up (.here : Idx (.raw :: F)))
  let Δ := q :: liftHyps .raw Ξ
  have u : Ref Δ (marks (up l)) := .there (raiseRef i)
  have r := memberAt (.there (q:=q) (raisePacket h)) .here
  have t := (fwd (getMark u .here)).mp ((fwd r).mp (Deduction.hyp .here)).right
  apply t.intro.allI.enlarge _ (by decide)
  simp only [q,formulaRank,lowerRank,Graph.litRank,rank_belongs,guardRank]
  decide

theorem putLow (h : Ref Γ (packet a l c b)) (i : Ref Γ (marks l))
    (r : Deduction Γ (lower x b) 100 1)
    (g : Deduction Γ (guard (nm x)) 512 18) :
    Deduction Γ (lit x b) 512 24 := by
  have u := (getMark i x).backward.mp g
  apply ((memberAt h x).backward.mp (r.andI u)).enlarge _ (by decide)
  simp only [formulaRank,lowerRank,Graph.litRank,rank_belongs,guardRank]
  decide

theorem sequentAt (h : Ref Γ (packet a l c b)) (x : Idx F) :
    Deduction Γ (sequent c x b) 100 3 := by
  have t : Deduction Γ (packet a l c b) 0 0 := .hyp h
  unfold packet at t
  have g : Deduction Γ (one c b) 100 2 := by
    apply t.right.right.enlarge _ le_rfl
    simp only [formulaRank,membersRank,oneRank,lowerRank]
    decide
  unfold one at g
  have k := g.allE (nm x)
  rw [atRaw,rSequent] at k
  apply k.enlarge _ le_rfl
  simp only [formulaRank,sequent,choice,formulaRank_ex,low,edgeRank,lowerRank,sortRank]
  decide

private theorem belowAt (h : Ref Γ (packet a l c b)) (o : RawUnion.OrderTests Γ 130)
    (m : Ref Γ (lit x a)) : Deduction Γ (lower x b) 6000 136 := by
  have y : Deduction Γ ((lit x a).imp (lower x a)) 5961 132 := by
    apply ((o.down.allEBound (nm a)).allEBound (nm x)).enlarge <;> exact of_decide_eq_true rfl
  have v : Deduction Γ ((lower x a).imp ((lower a b).imp (lower x b))) 5961 133 := by
    apply (((o.trans.allEBound (nm b)).allEBound (nm a)).allEBound (nm x)).enlarge
      <;> exact of_decide_eq_true rfl
  have g := Deduction.hyp h
  unfold packet at g
  apply ((v.mp (y.mp (Deduction.hyp m))).mp g.left).enlarge _ (by decide)
  simp only [formulaRank,membersRank,oneRank]
  exact of_decide_eq_true rfl

private theorem smallEdge (p : depth P ≤ 90) (f : Ref Γ (packet a l c b))
    (h : Ref Γ (law P σ c)) (o : RawUnion.OrderTests Γ 130) (w : Merge.pairs Γ 153)
    (m : Ref Γ (lit x a)) (r : Ref Γ (found P σ x)) :
    Deduction Γ (low c x b) 6000 1607 := by
  have y := (belowAt f o m).andI (someEdge p h w (Deduction.hyp r))
  apply ((sequentAt f x).mp y).enlarge _ (by decide)
  simp only [formulaRank,choice,formulaRank_ex,edgeRank]
  exact of_decide_eq_true rfl

theorem finishLow (p : depth P ≤ 90) (f : Ref Γ (packet a l c b))
    (i : Ref Γ (marks l)) (h : Ref Γ (law P σ c))
    (r : Deduction Γ (low c x b) 6000 1607) :
    Deduction Γ (inside P σ x b) 6000 1608 := by
  let q := (lower .here (up b)).conj (Graph.edge (up c) (up x) .here)
  let Δ := q :: liftHyps .raw Γ
  have j : Ref Δ (law P (up ∘ σ) (up c)) := .there (raise h)
  have u : Ref Δ (marks (up l)) := .there (raiseRef i)
  have w : Deduction Δ q 0 0 := .hyp .here
  have g : Deduction Δ (relation P (up ∘ σ) (up x) .here) 512 17 := by
    apply ((collapse p j (up x) .here).mp w.right).enlarge _ le_rfl
    simp only [formulaRank,lowerRank,edgeRank]
    decide
  have z : Deduction Δ (guard top) 512 18 := by
    apply g.left.enlarge _ le_rfl
    have k := readRank p (up ∘ σ) (up x) .here
    simp only [formulaRank,guardRank]; omega
  have l := putLow (.there (q:=q) (raisePacket f)) u
    (w.left.enlarge (by simp only [formulaRank,lowerRank,edgeRank]; decide) le_rfl) z
  have t : Deduction Δ ((lit .here (up b)).conj (relation P (up ∘ σ) (up x) .here)) 512 26 := by
    apply (l.andI g).enlarge _ le_rfl
    have k := relRank p (up ∘ σ) (up x) .here
    simp only [formulaRank,Graph.litRank]; omega
  obtain ⟨e,er,eh⟩ := t
  have s : Deduction Δ ((inside P σ x b).weakenFree Kind.raw) 512 27 := by
    refine ⟨e.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      have k := relRank p (up ∘ σ) (up x) .here
      simp only [formulaRank,Graph.litRank,sortRank]; omega
    · erw [height_exIHere]; omega
  unfold low at r
  apply (r.exE (q:=inside P σ x b) s).enlarge _ (by decide)
  have r := insideRank p σ x b
  simp only [formulaRank,lowerRank,edgeRank]; omega

def propertyAt (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (x a b : Idx F) :=
  (lit x a).imp ((found P σ x).imp (inside P σ x b))

def owner (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (a b : Idx F) : Form F :=
  (propertyAt P (up ∘ σ) .here (up a) (up b)).forallFreeTop Kind.raw

theorem propRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (x a b : Idx F) :
    formulaRank (propertyAt P σ x a b) ≤ 382 := by
  have u := foundRank p σ x
  have v := insideRank p σ x b
  simp only [propertyAt,formulaRank,Graph.litRank]; omega

theorem ownerRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (a b : Idx F) :
    formulaRank (owner P σ a b) ≤ 384 := by
  rw [owner,formulaRank_all]
  exact Nat.add_le_add_right (propRank p ..) 2

theorem boundAt (p : depth P ≤ 90) (f : Ref Γ (packet a l c b))
    (i : Ref Γ (marks l)) (h : Ref Γ (law P σ c)) (o : RawUnion.OrderTests Γ 127)
    (w : Merge.pairs Γ 150) : Deduction Γ (owner P σ a b) 6000 1611 := by
  let m := lit .here (up a)
  let r := found P (up ∘ σ) .here
  let Δ := r :: m :: liftHyps .raw Γ
  have u : Ref Δ (law P (up ∘ σ) (up c)) := .there (.there (raise h))
  have v : Ref Δ (marks (up l)) := .there (.there (raiseRef i))
  have j : Ref Δ (packet (up a) (up l) (up c) (up b)) := .there (.there (raisePacket f))
  have t := smallEdge p j u ((o.lift.weaken m).weaken r)
    (((Merge.liftPairs .raw w).weaken m).weaken r) (x:=.here) (.there .here) .here
  have q := finishLow p j v u t
  apply q.intro.intro.allI.enlarge _ le_rfl
  have k := foundRank p (up ∘ σ) .here
  have s := insideRank p (up ∘ σ) .here (up b)
  simp only [m,r,formulaRank,Graph.litRank]; omega

end Q5Bounds.Frontend.SetProof.RawCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeUnionBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeUnionLiteral
section


/-! # One guarded set bounds all literal witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawCollect
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up coded edgeRank codedRank)
open Compose (atRaw rCoord rEdge rConj rIff rImp)
open Merge (liftC)
open Force (K Pf)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d n : Nat}
  {x y z a b t w u v : Idx F} {c l : C F}
  {P : HF.Formula (n+2)} {σ : Fin n → Idx F}

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

theorem rFound (ρ : VariableRenaming F G) (P : HF.Formula (n+2))
    (σ : Fin n → Idx F) (x : Idx F) :
    (found P σ x).renameFree ρ = found P (fun i => ρ (σ i)) (ρ x) := by
  rw [found,Q5Bounds.Frontend.Sets.rename_exists,rRel]; rfl

theorem rInside (ρ : VariableRenaming F G) (P : HF.Formula (n+2))
    (σ : Fin n → Idx F) (x b : Idx F) :
    (inside P σ x b).renameFree ρ = inside P (fun i => ρ (σ i)) (ρ x) (ρ b) := by
  rw [inside,Q5Bounds.Frontend.Sets.rename_exists,rConj,rRel]; rfl

theorem rProp (ρ : VariableRenaming F G) (P : HF.Formula (n+2))
    (σ : Fin n → Idx F) (x a b : Idx F) :
    (propertyAt P σ x a b).renameFree ρ =
    propertyAt P (fun i => ρ (σ i)) (ρ x) (ρ a) (ρ b) := by
  rw [propertyAt,rImp,rImp,rFound,rInside]; rfl

theorem rOwner (ρ : VariableRenaming F G) (P : HF.Formula (n+2))
    (σ : Fin n → Idx F) (a b : Idx F) :
    (owner P σ a b).renameFree ρ = owner P (fun i => ρ (σ i)) (ρ a) (ρ b) := by
  rw [owner,rename_forall,rProp]; rfl

def claim (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (a : Idx F) : Form (.raw :: F) :=
  (guard top).conj (owner P (up ∘ σ) (up a) .here)

def promise (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (a : Idx F) : Form F :=
  (claim P σ a).existsFreeTop Kind.raw

theorem rPromise (ρ : VariableRenaming F G) (P : HF.Formula (n+2))
    (σ : Fin n → Idx F) (a : Idx F) :
    (promise P σ a).renameFree ρ = promise P (fun i => ρ (σ i)) (ρ a) := by
  rw [promise,Q5Bounds.Frontend.Sets.rename_exists,claim,rConj,rOwner]; rfl

theorem claimRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (a : Idx F) :
    formulaRank (claim P σ a) ≤ 384 := by
  rw [claim,formulaRank,guardRank]
  exact max_le (by decide) (ownerRank p ..)

theorem promiseRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (a : Idx F) :
    formulaRank (promise P σ a) ≤ 384 := by
  rw [promise,formulaRank_ex]
  exact max_le (by decide) (claimRank p ..)

/-- The four tests and quotient laws brought into an open parameter context. -/
structure Inputs (Γ : Assumptions F) (d : Nat) : Prop where
  issue : Issuing Γ (131+d)
  pairs : Merge.pairs Γ (108+d)
  order : RawUnion.OrderTests Γ (108+d)
  laws : RawSeparate.Laws Γ (14140+d)

theorem inputs : Inputs context 0 :=
  ⟨startIssuing, Quot.Input.pairsAtContext, RawUnion.tests, RawSeparate.startLaws⟩

theorem Inputs.push (h : Inputs Γ d) (s : Kind) (q : Form (s :: F)) :
    Inputs (q :: liftHyps s Γ) (d+2) := by
  have j : RawUnion.OrderTests (liftHyps s Γ) (108+d+1) :=
    ⟨h.order.down.lift s,h.order.trans.lift s⟩
  exact ⟨(liftIssue h.issue s).weaken _,(Merge.liftPairs s h.pairs).weaken _,
    j.weaken _,(h.laws.lift s).weaken _⟩

theorem Inputs.add (h : Inputs Γ d) : Inputs (Quot.Input.add Γ) (d+2) :=
  h.push .raw _

private def refUp {q : Form F} (i : Ref Γ q) (s : Kind) :
    Ref (liftHyps s Γ) (q.weakenFree s) := by
  induction i with
  | here => exact .here
  | there _ ih => exact .there ih

private theorem realize (p : depth P ≤ 90) (h : Inputs Γ d) (e : d ≤ 14)
    (a : Idx F) (i : Ref Γ (marks l)) (g : Ref Γ (law P σ c)) :
    Deduction Γ (promise P σ a) 6000 1620 := by
  let q := packet (up a) (up l) (up c) (.here : Idx (.raw :: F))
  let Δ := q :: liftHyps .raw Γ
  have j := h.push .raw q
  have o : RawUnion.OrderTests Δ 127 :=
    ⟨j.order.down.enlarge le_rfl (by omega),j.order.trans.enlarge le_rfl (by omega)⟩
  have m : Ref Δ (marks (up l)) := .there (refUp i .raw)
  have w : Ref Δ (law P (up ∘ σ) (up c)) := .there (raise g)
  have f : Ref Δ (packet (up a) (up l) (up c) .here) := .here
  have u := boundAt p f m w o (j.pairs.enlarge le_rfl (by omega))
  have v : Deduction Δ (claim P σ a) 6000 1612 := by
    apply ((guardOwner f m).andI u).enlarge _ le_rfl
    have k := ownerRank p (up ∘ σ) (up a) .here
    simp only [formulaRank,guardRank]; omega
  obtain ⟨r,rr,rh⟩ := v
  have k := claimRank p σ a
  have y : Deduction Δ ((promise P σ a).weakenFree Kind.raw) 6000 1613 := by
    refine ⟨r.exIHere,?_,?_⟩
    · erw [rank_exIHere]; simp only [sortRank]; omega
    · erw [height_exIHere]; omega
  have t := issueAt h.issue a l c
  unfold issue at t
  apply (t.exE (q:=promise P σ a) y).enlarge _ (by omega)
  have r := promiseRank p σ a
  have b : formulaRank q ≤ 100 := packetRank ..
  change max 5961 (max 6000 (max (formulaRank q) (formulaRank (promise P σ a)+1)+4)) ≤ _
  omega

private theorem classify {Q : Form F} {A : Form (.raw :: F)}
    (small : F.length ≤ 20) (short : Γ.length ≤ 20) (w : 100 ≤ d)
    (qr : formulaRank Q ≤ 384) (ar : formulaRank A ≤ 384)
    (h : Deduction (classLaw A :: liftHyps .cls Γ) (Q.weakenFree Kind.cls) 6000 d) :
    Deduction Γ Q 6000 (d+4) := by
  obtain ⟨u,ur,uh⟩ := h
  refine ⟨Proof.classCase A u,?_,?_⟩
  · apply (rank_classCase u).trans
    omega
  · rw [height_classCase]; omega

private theorem withMarks (p : depth P ≤ 90) (h : Inputs Γ d) (e : d ≤ 12)
    (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (σ : Fin n → Idx F) (a : Idx F) (i : Ref Γ (marks l)) :
    Deduction Γ (promise P σ a) 6000 1624 := by
  refine classify (A:=predicate P σ) small short (by decide) (promiseRank p ..) (blockRank p ..) ?_
  rw [Compose.weaken,rPromise,lawAtClass]
  have j := h.push .cls (law P (liftC ∘ σ) .here)
  have u : Ref (liftHyps .cls Γ) (marks (liftC l)) := refUp i .cls
  exact realize p j (by omega) (liftC a) (.there u) (c:=.here) .here

theorem literal (p : depth P ≤ 90) (h : Inputs Γ d) (e : d ≤ 10)
    (small : F.length ≤ 19) (short : Γ.length ≤ 19)
    (σ : Fin n → Idx F) (a : Idx F) : Deduction Γ (promise P σ a) 6000 1628 := by
  refine classify (A:=guard top) (small.trans (by decide)) (short.trans (by decide))
    (by decide) (promiseRank p ..) (by rw [guardRank]; decide) ?_
  rw [Compose.weaken,rPromise]
  exact withMarks p (h.push .cls (marks .here)) (by omega)
    (by rw [List.length_cons]; omega)
    (by simp only [List.length_cons,liftHyps,List.length_map]; omega)
    (liftC ∘ σ) (liftC a) (l:=.here) .here

end Q5Bounds.Frontend.SetProof.RawCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeUnionLiteral

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeUnionCollectionFormula
section


/-! # Guarded interpretation of a bounded collection argument -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawCollect
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up coded edgeRank codedRank)
open Compose (atRaw rCoord rEdge rConj rIff rImp)
open Merge (liftC)
open Force (K Pf)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d n : Nat}
  {x y z a b t w u v : Idx F} {c l : C F}
  {P : HF.Formula (n+2)} {σ : Fin n → Idx F}

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open private ForcedFinish.Link.price from Hub.CodeRootPairOrder
open VonNeumannArithmetic (ex andF)
open GraphKit (depth_ex depth_and depth_rename)
open SetArithmetic (rename)

def need (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (x : Idx F) : Form F :=
  quantified (readAt P (up ∘ σ) (up x) .here)

def answer (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (x b : Idx F) : Form F :=
  quantified (both (mem .here (up b)) (readAt P (up ∘ σ) (up x) .here))

def total (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (a : Idx F) : Form F :=
  ((guard top).imp ((mem .here (up a)).imp (need P (up ∘ σ) .here))).forallFreeTop Kind.raw

def bounded (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (a b : Idx F) : Form F :=
  ((guard top).imp ((mem .here (up a)).imp (answer P (up ∘ σ) .here (up b)))).forallFreeTop Kind.raw

def collection (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (a : Idx F) : Form F :=
  (total P σ a).imp (quantified (bounded P (up ∘ σ) (up a) .here))

theorem needRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (x : Idx F) :
    formulaRank (need P σ x) ≤ 390 := by
  have h := readRank p (up ∘ σ) (up x) .here
  simp only [need,quantified,formulaRank,formulaRank_all,guardRank]; omega

theorem answerRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (x b : Idx F) :
    formulaRank (answer P σ x b) ≤ 400 := by
  have h := readRank p (up ∘ σ) (up x) .here
  have u := memRank .here (up b)
  simp only [answer,quantified,both,formulaRank,formulaRank_all,guardRank]; omega

theorem totalRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (a : Idx F) :
    formulaRank (total P σ a) ≤ 400 := by
  have h := needRank p (up ∘ σ) .here
  have u := memRank .here (up a)
  simp only [total,formulaRank,formulaRank_all,guardRank]; omega

theorem boundedRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (a b : Idx F) :
    formulaRank (bounded P σ a b) ≤ 410 := by
  have h := answerRank p (up ∘ σ) .here (up b)
  have u := memRank .here (up a)
  simp only [bounded,formulaRank,formulaRank_all,guardRank]; omega

theorem collectionRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (a : Idx F) :
    formulaRank (collection P σ a) ≤ 425 := by
  have h := totalRank p σ a
  have u := boundedRank p (up ∘ σ) (up a) .here
  simp only [collection,quantified,formulaRank,formulaRank_all,guardRank]; omega

theorem rMem (ρ : VariableRenaming F G) (x y : Idx F) :
    (mem x y).renameFree ρ = mem (ρ x) (ρ y) := by
  rw [memOpen,Q5Bounds.Frontend.Sets.rename_exists,rConj,Compose.rEp,memOpen]; rfl

theorem rNeed (ρ : VariableRenaming F G) (P : HF.Formula (n+2))
    (σ : Fin n → Idx F) (x : Idx F) :
    (need P σ x).renameFree ρ = need P (fun i => ρ (σ i)) (ρ x) := by
  simp only [need,quantified,rImp,rename_forall,rRead]; rfl

theorem rAnswer (ρ : VariableRenaming F G) (P : HF.Formula (n+2))
    (σ : Fin n → Idx F) (x b : Idx F) :
    (answer P σ x b).renameFree ρ = answer P (fun i => ρ (σ i)) (ρ x) (ρ b) := by
  simp only [answer,quantified,both,rImp,rename_forall,rRead,rMem]; rfl

theorem rTotal (ρ : VariableRenaming F G) (P : HF.Formula (n+2))
    (σ : Fin n → Idx F) (a : Idx F) :
    (total P σ a).renameFree ρ = total P (fun i => ρ (σ i)) (ρ a) := by
  simp only [total,rImp,rename_forall,rNeed,rMem]; rfl

/-- Keep the output and input, skipping the extra slot for the collecting set. -/
def omitBound (n : Nat) : Fin (n+2) → Fin (n+3) :=
  Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ))

def boundedEx (P : HF.Formula (n+2)) : HF.Formula (n+2) :=
  ex (andF (.mem 0 2) (rename (omitBound n) P))

theorem exDepth (p : depth P ≤ 90) : depth (boundedEx P) ≤ 100 := by
  simp only [boundedEx,depth_ex,depth_and,depth,depth_rename]; omega

def extend {m : Nat} (v : Fin m → Raw F) : Fin (m+1) → Raw (.raw :: F) :=
  Fin.cases top (fun i => (v i).weakenFree Kind.raw)

theorem answerEq (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (x b : Idx F) :
    RawSeparate.atArg (boundedEx P) (Fin.cases b σ) x = answer P σ x b := by
  let v : Fin (n+2) → Raw F := Fin.cases (nm x) (nm ∘ Fin.cases b σ)
  change quantified (both (mem .here (up b))
    (ambient (rename (omitBound n) P) (extend v))) = _
  rw [Local.ambientRename,answer,readAt]
  apply congrArg quantified
  apply congrArg (both (mem .here (up b)))
  exact congrArg (ambient P) (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

theorem unpack (p : depth P ≤ 90) (σ : Fin n → Idx F) (x : Idx F) :
    Deduction Γ ((need P σ x).imp (found P σ x)) K 27 := by
  let q := readAt P (up ∘ σ) (up x) .here
  let Δ := q :: guard top :: liftHyps .raw Γ
  have k : formulaRank q ≤ 378 := readRank p ..
  have r : Deduction Δ ((guard top).conj q) K 2 := by
    have a : Deduction Δ (guard top) 0 0 := .hyp (.there .here)
    have b : Deduction Δ q 0 0 := .hyp .here
    apply (a.andI b).enlarge _ le_rfl
    simp only [K,formulaRank,guardRank]; omega
  obtain ⟨u,ur,uh⟩ := r
  have h : Deduction (need P σ x :: Γ) (found P σ x) K 26 :=
    ForcedFinish.Link.price (p:=q) (q:=(guard top).conj q) (by unfold K; omega)
      (by simp only [K,formulaRank,guardRank]; omega) (by decide) u ur uh rfl
  apply h.intro.enlarge _ le_rfl
  have t := needRank p σ x
  have y := foundRank p σ x
  simp only [K,formulaRank]; omega

end Q5Bounds.Frontend.SetProof.RawCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeUnionCollectionFormula
