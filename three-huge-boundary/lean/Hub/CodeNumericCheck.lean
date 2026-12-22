import Hub.CodeDecideChecks
import Hub.CodeSetExtractInput
import Hub.CodeUnionAgreement
import Hub.CodeUnionQuotient

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumericCheck
section


/-! # Numericity of check names for zero and successors -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

variable {r : Nat} {σ : Fin r → Fin n} {P : HF.Formula (r+1)}

def Realizes (Γ : List (HF.Formula n)) (w : Site n) (σ : Fin r → Fin n)
    (P : HF.Formula (r+1)) (x : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p, Pf Δ (valid (w.map f) p) 512 →
      Pf Δ (tr (w.map f) p (Fin.cases (f x) (f ∘ σ)) P) Fh

private theorem matched (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (v : Pf Γ (valid w p) 512) (l : Pf Γ (named w x) 512) (a : Pf Γ (named w y) 512)
    (s : depth P ≤ 1000) (D : Determines P) (j : Fin r)
    (h : Pf Γ (tr w p (Fin.cases x σ) P) Fh)
    (g : Pf Γ (tr w p (Fin.cases y σ) (andF P (.mem 0 j.succ))) 512) :
    Pf Γ (memAt w p x (σ j)) (2^247+1000) := by
  have u := firstAt A.order v s (by rw [depth]; decide) g
  have t := secondAt A.order v s (by rw [depth]; decide) g
  have u' := pad u (show max 512 T + 81000 ≤ Fh by decide)
  have eq := equalByMembers A C v a l (D σ A v u' h) (D σ A v h u')
  have e := ap (A.here.refl p (σ j)) v
  have b : Pf Γ (memAt w p y (σ j)) (max 512 T+91000) := t
  exact pad (transport A v eq e b) (by decide)

/-- No existential witness is selected at the original condition. -/
theorem useWitness (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (v : Pf Γ (valid w p) 512) (l : Pf Γ (named w x) 512)
    (s : depth P ≤ 1000) (D : Determines P) (j : Fin r)
    (h : Realizes Γ w σ P x)
    (g : Pf Γ (tr w p σ (ex (andF P (.mem 0 j.succ)))) (2^248)) :
    Pf Γ (memAt w p x (σ j)) (2^248+100) := by
  let u := andF P (.mem 0 j.succ)
  have sz : depth u ≤ 1010 := by simp only [u,depth_and,depth]; omega
  have sz' : depth (N (.all (N u))) ≤ B+4 := by simp only [depth,B]; omega
  apply pad (regular (σ:=two x (σ j)) (d:=2^248+40) A v (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq link no
  have k : Pf Δ (notMem (w.map f) q (f x) (f (σ j))) 512 := no
  have refute : Pf Δ (tr (w.map f) q (f ∘ σ) (.all (N u))) (2^248) := by
    apply pad (forallI (u:=N u) (d:=2^247+1100) (by simp only [depth,B]; omega) ?_) (by decide)
    intro r' Θ g' i' b live
    apply pad (belowI (a:=u) (b:=.bot) (d:=2^247+1050)
      (by simp only [depth,B]; omega) ?_) (by decide)
    intro m' Λ g'' j' t vt le yes
    have ext := comp i (comp i' j')
    let G := g'' ∘ g' ∘ f
    have u' : g'' ∘ Fin.cases b (g' ∘ f ∘ σ) = Fin.cases (g'' b) (G ∘ σ) :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [u'] at yes
    have z := matched (σ:=G ∘ σ) (x:=G x) (y:=g'' b) (A.map ext) (C.map ext)
      vt (carry ext l) (carry j' live) s D j (h ext t vt) yes
    have no' := carryNotMem (comp i' j') k
    exact pad (denyMem (p:=g'' (g' q)) (q:=t) (x:=G x) (y:=G (σ j)) vt le no' z)
      (by decide)
  exact pad (Force.mp (a:=.all (N u)) (b:=.bot) sz' (carryTr i g)
    (pad vq (by decide)) (pad link (by decide)) refute) (by decide)

open private Line.Ground.depth_bound from Hub.ClassCost
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
private theorem sameInd (w : Site n) (p U t y : Fin n) :
    tr w p (env U t) ind = tr w p (env U y) ind := by
  let h : HF.Formula 1 := LaverWA0.VonNeumannArithmetic.inductiveSet 0
  have eq : ind = rename (fun _ : Fin 1 => 0) h := rfl
  rw [eq,tr,tr,Line.Ground.translateRename,Line.Ground.translateRename]
  rfl

private theorem readMem (w : Site n) (p : Fin n) (σ : Fin r → Fin n) (i j : Fin r) :
    tr w p σ (.mem i j) = memAt w p (σ i) (σ j) := rfl

attribute [local irreducible] Force.tr
theorem emptyRealizes {σ : Fin 2 → Fin n}
    (A : Foundation.Data Γ w) (zero : EmptyAt Γ w x) :
    Realizes Γ w σ (empty 0) x := by
  intro m Δ f i q _
  have e : EmptyAt Δ (w.map f) (f x) := fun j => zero (comp i j)
  exact pad (forceEmpty (Fin.cases (f x) (f ∘ σ)) (A.map i) q e) (by decide)

private theorem succAt (σ : Fin 4 → Fin n) (A : Foundation.Data Γ w)
    (v : Pf Γ (valid w p) 512) (next : Extension Γ w (σ 1) (σ 0)) :
    Pf Γ (tr w p σ (successor 1 0)) Fh := by
  let D := eqAt w p (σ 1) (σ 1) :: Γ
  have i : Force.extend id Γ D := Atoms.EqLogic.keep (fun _ h => .tail _ h)
  have e : Pf D (eqAt w p (σ 1) (σ 1)) 512 := get List.mem_cons_self
  have h : Pf D (tr w p σ (successor 1 0)) (H+50000) :=
    successorLaw σ (A.map i) (next.map i) (carryValid i v) e
  have a := ap (A.here.refl p (σ 1)) v
  apply (a.cut h).enlarge _ (by decide)
  have l := Atoms.EqLogic.eqDepth w p (σ 1) (σ 1)
  have r : depth (tr w p σ (successor 1 0)) ≤ 1000 := by
    rw [tr]
    exact Nat.le_trans (Line.Ground.depth_bound (successor (1 : Fin 4) 0) p w.carrier w.order w.names σ)
      (show 86 + 4 * depth (successor (1 : Fin 4) 0) ≤ 1000 by decide +kernel)
  simp only [price,depth,K]; omega

theorem succRealizes {σ : Fin 3 → Fin n}
    (A : Foundation.Data Γ w) (next : Extension Γ w (σ 0) x) :
    Realizes Γ w σ (successor 1 0) x := by
  intro m Δ f i q v
  exact succAt (Fin.cases (f x) (f ∘ σ)) (A.map i) v (next.map i)

theorem emptyMember (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (v : Pf Γ (valid w p) 512) (l : Pf Γ (named w x) 512)
    (zero : EmptyAt Γ w x) (h : Pf Γ (tr w p (env U t) ind) 512) :
    Pf Γ (memAt w p x U) (2^248+100) := by
  have u : Pf Γ (tr w p (env U t) (andF (ex first) clause)) 512 := h
  have a := firstAt A.order v (by decide +kernel) (by decide +kernel) u
  exact useWitness (σ:=env U t) A C v l (by decide +kernel)
    emptyDetermines 0 (emptyRealizes A zero) (pad a (by decide))

theorem successorMember (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (v : Pf Γ (valid w p) 512) (l : Pf Γ (named w x) 512) (a : Pf Γ (named w y) 512)
    (next : Extension Γ w y x) (h : Pf Γ (tr w p (env U t) ind) 512)
    (hy : Pf Γ (numeric w p y) H) (u : Pf Γ (named w U) 512) :
    Pf Γ (memAt w p x U) (2^248+100) := by
  have b : Pf Γ (tr w p (env U t) (andF (ex first) clause)) 512 := h
  have c := secondAt A.order v (by decide +kernel) (by decide +kernel) b
  have atY := Force.allE (u:=.imp (.mem 0 1) (ex pair)) (by decide +kernel) c a
  have e := self A.order (pad v (by decide))
  have atU := Force.allE (u:=ind.imp (.mem 1 0)) (σ:=fun _ : Fin 1 => y)
    (by decide +kernel) hy u
  have hy' := Force.mp (a:=ind) (b:=.mem 1 0) (by decide +kernel)
    atU (e:=T+5) (pad v (by decide)) (pad e (by decide)) (pad (show Pf Γ (tr w p (env U y) ind) 512 from (sameInd w p U t y) ▸ h) (by decide))
  have m : Pf Γ (tr w p (Fin.cases y (env U t)) (.mem 0 1)) (2^247+16) := by
    rw [readMem] at hy' ⊢
    exact pad hy' (by decide)
  have exY := Force.mp (a:=.mem 0 1) (b:=ex pair) (by decide +kernel) atY
    (e:=2^247+16) (pad v (by decide)) (pad e (by decide)) m
  exact useWitness (σ:=Fin.cases y (env U t)) A C v l (by decide +kernel)
    successorDetermines 1 (succRealizes A next) (pad exY (by decide))

/-- To verify a number, work below the current condition with an arbitrary
    live name for a set forced inductive there. -/
theorem introNumber (test : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ q U, Pf Δ (valid (w.map f) q) 512 →
    Pf Δ (edge (w.map f) q (f p)) 512 → Pf Δ (named (w.map f) U) 512 →
    Pf Δ (tr (w.map f) q (env U (f x)) ind) 512 →
    Pf Δ (memAt (w.map f) q (f x) U) (2^248+100)) :
    Pf Γ (numeric w p x) (2^248+116) := by
  apply forallI (σ:=fun _ : Fin 1 => x) (u:=ind.imp (.mem 1 0)) (d:=2^248+110)
    (by decide +kernel)
  intro m Δ f i U live
  apply belowI (a:=ind) (b:=.mem 1 0) (d:=2^248+100) (by decide +kernel)
  intro k Θ g j q v l h
  have a : g ∘ Fin.cases U (f ∘ (fun _ : Fin 1 => x)) = env (g U) (g (f x)) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [a] at h
  rw [readMem]
  exact test (comp i j) q (g U) v l (carry j live) h

theorem numericEmpty (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (p : Fin n) (l : Pf Γ (named w x) 512) (zero : EmptyAt Γ w x) :
    Pf Γ (numeric w p x) (2^248+116) := by
  apply introNumber
  intro m Δ f i q U v _ _ h
  have z : EmptyAt Δ (w.map f) (f x) := fun j => zero (comp i j)
  exact emptyMember (A.map i) (C.map i) v (carry i l) z h

theorem numericSucc (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (v : Pf Γ (valid w p) 512) (l : Pf Γ (named w x) 512) (a : Pf Γ (named w y) 512)
    (next : Extension Γ w y x) (hy : Pf Γ (numeric w p y) 530) :
    Pf Γ (numeric w p x) (2^248+116) := by
  apply introNumber
  intro m Δ f i q U vq link u h
  have y' : Pf Γ (tr w p (fun _ : Fin 1 => y) (number 0)) 530 := hy
  have e := down (A.map i).order (a:=number (0 : Fin 1)) (by decide +kernel)
    (pad (carryValid i v) (by decide)) (pad vq (by decide))
    (pad link (by decide)) (carryTr i y')
  exact successorMember (A.map i) (C.map i) vq (carry i l) (carry i a)
    (next.map i) h (pad e (by decide +kernel)) u

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumericCheck

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumericInduction
section





/-! # Ground induction for the forcing translation of the number test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

attribute [local irreducible] Force.tr

namespace Numericity
open Line.Ground (beforeF inductionF progressiveF depth_induction)
open Foundation (close reopenAt)
open private Line.rename_number from Hub.ClassCost

def atCheck (w : Site n) (p a x : Fin n) :=
  (checkAt x a).imp ((named w x).imp (numeric w p x))

def claim (w : Site n) (p a : Fin n) :=
  (number a).imp (.all (atCheck (w.map Fin.succ) p.succ a.succ 0))

def earlier (w : Site n) (p a : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 a.succ) (claim (w.map Fin.succ) p.succ 0))

def allChecks (w : Site n) (p : Fin n) : HF.Formula n :=
  .all (claim (w.map Fin.succ) p.succ 0)

theorem renNumeric (f : Fin n → Fin m) (w : Site n) (p x : Fin n) :
    rename f (numeric w p x) = numeric (w.map f) (f p) (f x) := by
  rw [numeric,tr,Line.Ground.renameTranslate,numeric,tr]; rfl

theorem renAt (f : Fin n → Fin m) (w : Site n) (p a x : Fin n) :
    rename f (atCheck w p a x) = atCheck (w.map f) (f p) (f a) (f x) := by
  rw [atCheck,rename,renCheck,rename,renNumeric]; rfl

theorem renClaim (f : Fin n → Fin m) (w : Site n) (p a : Fin n) :
    rename f (claim w p a) = claim (w.map f) (f p) (f a) := by
  rw [claim,rename,Line.rename_number,rename,renAt]; rfl

theorem renEarlier (f : Fin n → Fin m) (w : Site n) (p a : Fin n) :
    rename f (earlier w p a) = earlier (w.map f) (f p) (f a) := by
  rw [earlier,rename,rename,renClaim]; rfl

theorem atDepth (w : Site n) (p a x : Fin n) : depth (atCheck w p a x) ≤ 5000 := by
  have h := numericDepth w p x
  have b := checkDepth x a
  simp only [atCheck,depth,named]; omega

theorem claimDepth (w : Site n) (p a : Fin n) : depth (claim w p a) ≤ 5010 := by
  have h := atDepth (w.map Fin.succ) p.succ a.succ 0
  have b : depth (number a) ≤ 1000 := of_decide_eq_true rfl
  simp only [claim,depth]; omega

theorem room {P : HF.Formula n} (h : depth P ≤ 10000) : price P ≤ K := by
  unfold price K; omega

variable {b : Fin n}

theorem useClaim (u : Pf Γ (claim w p a) d) (na : Pf Γ (number a) 512)
    (chk : Pf Γ (checkAt x a) 512) (live : Pf Γ (named w x) 512) :
    Pf Γ (numeric w p x) (max d 512+8) := by
  have s := atDepth (w.map Fin.succ) p.succ a.succ 0
  have q := ((ap u na).allE x).enlarge
    (max_le le_rfl (room (by rw [depth]; omega))) le_rfl
  rw [renAt] at q
  exact pad (ap (ap q chk) live) (by omega)

theorem useEarlier (h : Pf Γ (earlier w p a) 512)
    (mem : Pf Γ (.mem b a) 512) (num : Pf Γ (number b) 512)
    (chk : Pf Γ (checkAt y b) 512) (live : Pf Γ (named w y) 512) :
    Pf Γ (numeric w p y) 530 := by
  have s := claimDepth (w.map Fin.succ) p.succ 0
  have q := (h.allE b).enlarge
    (max_le le_rfl (room (by simp only [depth]; omega))) le_rfl
  rw [rename,renClaim] at q
  exact pad (useClaim (ap q mem) num chk live) (by decide)

/-- Split a ground number and its live check. The old world can be
    renamed when opening the two new witnesses in the successor case.
    No forced arithmetic is among these premises. -/
def Cases (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a x, Pf Δ (number a) 512 → Pf Δ (checkAt x a) 512 →
      ∀ u : HF.Formula m, depth u ≤ 5000 →
      (∀ {k} {Θ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Θ →
        EmptyAt Θ ((w.map f).map g) (g x) → Pf Θ (rename g u) (2^249)) →
      (∀ {k} {Θ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Θ →
        ∀ b y, Pf Θ (.mem b (g a)) 512 → Pf Θ (number b) 512 →
          Pf Θ (checkAt y b) 512 → Pf Θ (named ((w.map f).map g) y) 512 →
          Extension Θ ((w.map f).map g) y (g x) → Pf Θ (rename g u) (2^249)) →
      Pf Δ u (2^250)

theorem Cases.map (h : Cases Γ w) (i : Force.extend f Γ Δ) :
    Cases Δ (w.map f) := fun j => h (comp i j)

theorem advance (A : Foundation.Data Γ w) (C : NameClosure Γ w) (c : Cases Γ w)
    (v : Pf Γ (valid w p) 512) (h : Pf Γ (earlier w p a) 512)
    (na : Pf Γ (number a) 512) (chk : Pf Γ (checkAt x a) 512)
    (l : Pf Γ (named w x) 512) : Pf Γ (numeric w p x) (2^250) := by
  apply c (Atoms.EqLogic.keep (fun _ i => i)) a x na chk _ ((numericDepth ..).trans (by decide))
  · intro m Δ f i z
    rw [renNumeric]
    exact pad (numericEmpty (A.map i) (C.map i) (f p) (carry i l) z) (by decide)
  · intro m Δ f i b y mem nb read live step
    have prev := carry i h
    rw [renEarlier] at prev
    rw [renNumeric]
    have hy := useEarlier prev mem nb read live
    exact pad (numericSucc (A.map i) (C.map i) (carryValid i v) (carry i l) live
      step hy) (by decide)

def stage (w : Site n) (p : Fin n) : HF.Formula n :=
  .all (.imp (earlier (w.map Fin.succ) p.succ 0) (claim (w.map Fin.succ) p.succ 0))

theorem progress (A : Foundation.Data Γ w) (C : NameClosure Γ w) (c : Cases Γ w)
    (v : Pf Γ (valid w p) 512) : Pf Γ (stage w p) (2^250+16) := by
  let w' := w.map Fin.succ
  let w'' := w'.map Fin.succ
  let E := earlier w' p.succ 0
  let D := number 0 :: E :: Γ.map (rename Fin.succ)
  let R := named w'' 0 :: checkAt 0 1 :: D.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ D := fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have j : Force.extend Fin.succ D R := fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have eh : Pf D (earlier w' p.succ 0) 512 := get (.tail _ List.mem_cons_self)
  have nh : Pf D (number 0) 512 := get List.mem_cons_self
  have a := carry j eh
  have b := carry j nh
  rw [renEarlier] at a
  rw [Line.rename_number] at b
  have ck : Pf R (checkAt 0 1) 512 := get (.tail _ List.mem_cons_self)
  have nm : Pf R (named w'' 0) 512 := get List.mem_cons_self
  have k := comp i j
  have val := carryValid k v
  have out := advance (A.map k) (C.map k) (c.map k) val a b ck nm
  change Pf R (numeric w'' p.succ.succ 0) (2^250) at out
  have at0 : Pf (D.map (rename Fin.succ)) (atCheck w'' p.succ.succ 1 0) (2^250+4) := by
    apply out.impI.impI.enlarge _ le_rfl
    have h := checkDepth (0 : Fin (n+2)) 1
    have t := numericDepth w'' p.succ.succ 0
    simp only [price,named,depth,K]
    omega
  have r : Pf (E :: Γ.map (rename Fin.succ)) (claim w' p.succ 0) (2^250+10) := by
    apply at0.allI.impI.enlarge _ le_rfl
    have s := atDepth w'' p.succ.succ 1 0
    have t : depth (number (0 : Fin (n+1))) ≤ 1000 := of_decide_eq_true rfl
    simp only [price,depth,K]
    omega
  apply r.impI.allI.enlarge _ le_rfl
  have a := claimDepth w' p.succ 0
  have b := claimDepth w'' p.succ.succ 0
  simp only [price,depth,K,E,earlier,w'',w'] at a b ⊢
  omega

/-- The only parameters of this instance of ground induction are the
    site and condition. No code or input number occurs in the axiom. -/
def predicate : HF.Formula 5 := claim ⟨1,2,3⟩ 4 0

def ax : HF.Formula 0 := close (inductionF predicate)

theorem predDepth : depth predicate ≤ 5010 := claimDepth ..

theorem insert {Ω : List (HF.Formula 1)} (s : Background Ω) :
    Background (closedAtInput ax :: Ω) :=
  s.consClosed (Foundation.ordinary predicate (by decide)
    (predDepth.trans (by decide))) le_rfl le_rfl

theorem run (A : Foundation.Data Γ w) (C : NameClosure Γ w) (c : Cases Γ w)
    (v : Pf Γ (valid w p) 512) (law : Order.closed n ax ∈ Γ) :
    Pf Γ (allChecks w p) (2^250+17) := by
  let f : Fin 4 → Fin n := Fin.cases w.carrier (Fin.cases w.order (Fin.cases w.names (fun _ : Fin 1 => p)))
  have h := reopenAt (p:=inductionF predicate) f
    (by rw [depth_induction]; have := predDepth; omega) law
  simp only [inductionF,progressiveF,beforeF,predicate,rename,renClaim] at h
  have s : Pf Γ ((stage w p).imp (allChecks w p)) 8 := h
  exact ap s (progress A C c v)

theorem consequence (u : Pf Γ (allChecks w p) (2^250+17))
    (na : Pf Γ (number a) J) (chk : Pf Γ (checkAt x a) J)
    (l : Pf Γ (named w x) J) : Pf Γ (numeric w p x) (2^251) := by
  have s := claimDepth (w.map Fin.succ) p.succ 0
  have q := (u.allE a).enlarge (max_le le_rfl (room (by rw [depth]; omega))) le_rfl
  rw [renClaim] at q
  change Pf Γ (claim w p a) (2^250+17+2) at q
  have b := atDepth (w.map Fin.succ) p.succ a.succ 0
  have i := ((ap q na).allE x).enlarge
    (max_le le_rfl (room (by rw [depth]; omega))) le_rfl
  rw [renAt] at i
  exact pad (ap (ap i chk) l) (by decide)

end Numericity

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumericInduction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumericCoverage
section


/-! # Numericity at the initial site and under arbitrary extension -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

attribute [local irreducible] Force.tr
namespace Numericity
open Search.Reflection (representative cover Coverage)
open private Line.rename_comp Line.rename_number from Hub.ClassCost

structure Facts (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  data : Foundation.Data Γ w
  closed : NameClosure Γ w
  cases : Cases Γ w
  law : Order.closed n ax ∈ Γ

theorem Facts.map (h : Facts Γ w) (i : Force.extend f Γ Δ) :
    Facts Δ (w.map f) := by
  have a := i _ h.law
  rw [Order.closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from
    funext (fun j => j.elim0)] at a
  exact ⟨h.data.map i,NameClosure.map h.closed i,Cases.map h.cases i,a⟩

theorem Facts.use (h : Facts Γ w) (v : Pf Γ (valid w p) T)
    (na : Pf Γ (number a) J) (chk : Pf Γ (checkAt x a) J)
    (l : Pf Γ (named w x) J) : Pf Γ (numeric w p x) (2^251+3) := by
  let D := valid w p :: Γ
  have i : Force.extend id Γ D := Atoms.EqLogic.keep fun _ h => .tail _ h
  have r : Facts D w := h.map i
  have u := run (p:=p) r.data r.closed r.cases (get List.mem_cons_self) r.law
  have a := consequence (x:=x) (a:=a) u (na.weaken (fun _ j => .tail _ j))
    (chk.weaken (fun _ j => .tail _ j)) (l.weaken (fun _ j => .tail _ j))
  apply (v.cut a).enlarge _ (by decide)
  have u := numericDepth w p x
  simp only [price,depth,valid,K]; omega

theorem repDepth (w : Site n) (p a x : Fin n) : depth (representative w p a x) ≤ 5000 := by
  have h := numericDepth w p x
  have s := checkDepth x a
  unfold numeric at h
  simp only [representative,depth_and,named,depth]
  omega

theorem Facts.coverAt (h : Facts Γ w) (v : Pf Γ (valid w p) T)
    (num : Pf Γ (number a) 512) (all : Pf Γ (ex (checkAt 0 a.succ)) J)
    (live : Live Γ w) : Pf Γ (cover w p a) (2^251+200) := by
  let w' := w.map Fin.succ
  let D := checkAt 0 a.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ D := Atoms.Mem.bind
  have g : Pf D (checkAt 0 a.succ) 512 := get List.mem_cons_self
  have na := carry i num
  rw [Line.rename_number] at na
  have l : Pf D (named w' 0) J := live i _ _ na g
  have b := (h.map i).use (carryValid i v) (pad na (by decide)) (pad g (by decide)) l
  have k := checkDepth (0 : Fin (n+1)) a.succ
  have s := numericDepth w' p.succ 0
  have t := repDepth w' p.succ a.succ 0
  have sub : price (andF (named w' 0) (numeric w' p.succ 0)) ≤ K :=
    room (by simp only [depth_and,named,depth]; omega)
  have yes : Pf D (representative w' p.succ a.succ 0) (2^251+51) :=
    g.andI (l.andI b sub) (room (t.trans (by decide)))
  have cp : price (cover w p a) + 64 ≤ K := by
    rw [cover,price,depth_ex]
    unfold w' at t
    unfold K; omega
  have out := yes.exFresh (le_trans (Nat.le_add_right _ 64) cp)
  apply pad (all.exE (q:=cover w p a) out _ cp) (by decide)
  rw [price,depth_ex]
  unfold K; omega

theorem Facts.coverage (h : Facts Γ w) (all : Total Γ) (live : Live Γ w) :
    Coverage Γ w := by
  intro m Δ f i p x v num
  let D := number x :: Δ
  have j : Force.extend id Δ D := Atoms.EqLogic.keep fun _ k => .tail _ k
  have na : Pf D (number x) 512 := get List.mem_cons_self
  have a := comp i j
  have z : Facts D (w.map f) := h.map a
  have l : Live D (w.map f) := fun t => live (comp a t)
  have s := z.coverAt (p:=p) (carryValid j v) na (all a _ na) l
  apply (num.cut s).enlarge _ (by decide)
  have r := repDepth ((w.map f).map Fin.succ) p.succ x.succ 0
  have k : depth (number x) ≤ 1000 := of_decide_eq_true rfl
  simp only [price,cover,depth_ex,depth,K]; omega

open Prepared (checkSlots localAt location)
open private Prepared.numericInput from Hub.CodeSetExtractInput
open private Prepared.fiveFields from Hub.CodeEquationForward
open private Prepared.bearingSize from Hub.CodeForceCongruence

/-- Exactly the number field needed for the initial rejection test. -/
theorem Facts.input {Ω : List (HF.Formula 1)} {R : HF.Formula 6}
    (h : Facts (localAt Ω R) location) (sm : depth R ≤ 2^252) :
    Pf (localAt Ω R) (tr location 0 checkSlots (number (0 : Fin 1))) (2^252) := by
  have b : Pf (localAt Ω R) (rename (fun _ => 5) Line.acceptable) 0 := by
    rw [show (fun _ : Fin 1 => (5 : Fin 6)) = Prepared.shiftSlots 1 5
      from funext (Fin.cases rfl fun i => i.elim0)]
    exact get (.tail _ (.tail _ (List.mem_map_of_mem List.mem_cons_self)))
  have f := Prepared.fiveFields (Γ:=localAt Ω R) (Prepared.bearingSize sm)
    (.tail _ List.mem_cons_self)
  exact pad (h.use (x:=4) (a:=5) f.2.2.1 (pad (Prepared.numericInput b) (by decide))
    (pad f.2.1 (by decide)) (pad f.2.2.2.1 (by decide))) (by decide)

open private Prepared.point from Hub.CodeEquationForward

/-- The live input and numerical reflection use the same site data. -/
theorem Facts.atInput {Ω : List (HF.Formula 1)} {R : HF.Formula 6}
    (h : Facts (atSite Ω) progressSite) (sm : depth R ≤ 2^252) :
    Pf (localAt Ω R) (tr location 0 checkSlots (number (0 : Fin 1))) (2^252) := by
  have i : Force.extend Prepared.point (atSite Ω) (localAt Ω R) := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [Prepare.site,Line.rename_comp,SetArithmetic.three_map]
      exact List.mem_cons_self
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      have e : Prepared.point ∘ (fun _ : Fin 1 => Fin.last 11) = Prepared.shiftSlots 1 5 :=
        funext (Fin.cases rfl fun j => j.elim0)
      rw [Line.rename_comp,e]
      exact .tail _ (.tail _ (List.mem_map_of_mem (.tail _ ha)))
  exact (h.map i).input sm

end Numericity

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumericCoverage

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumericCases
section




/-! # Opening the actual predecessor and its live check name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

namespace Numericity
attribute [local irreducible] checkAt
open private Line.rename_number Line.rename_comp from Hub.ClassCost
open private renameId from Hub.CodeSetBlock

structure CheckRules (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  eq : Order.EqEnv Γ
  data : Foundation.Data Γ w
  live : Live Γ w
  total : Total Γ
  realise : Realise Γ w
  unique : Unique Γ

theorem CheckRules.map (k : CheckRules Γ w) (i : Force.extend f Γ Δ) :
    CheckRules Δ (w.map f) :=
  ⟨k.eq.map i,k.data.map i,fun j => k.live (comp i j),fun j => k.total (comp i j),
    fun j => k.realise (comp i j),fun j => k.unique (comp i j)⟩

def FromPredecessor (Γ : List (HF.Formula n)) (w : Site n) (a x : Fin n) (u : HF.Formula n) :=
  ∀ {k} {Θ : List (HF.Formula k)} {g : Fin n → Fin k}, Force.extend g Γ Θ →
    ∀ b y, Pf Θ (.mem b (g a)) 512 → Pf Θ (number b) 512 →
      Pf Θ (checkAt y b) 512 → Pf Θ (named (w.map g) y) 512 →
      Extension Θ (w.map g) y (g x) → Pf Θ (rename g u) (2^249)

variable {u : HF.Formula n} {b : Fin n}

theorem FromPredecessor.map (h : FromPredecessor Γ w a x u) (i : Force.extend f Γ Δ) :
    FromPredecessor Δ (w.map f) (f a) (f x) (rename f u) := by
  intro k Θ g j b y mem num chk live step
  rw [Line.rename_comp]
  exact h (comp i j) b y mem num chk live step

private theorem atName (r : CheckRules Γ w) (h : FromPredecessor Γ w a x u)
    (size : depth u ≤ 5000) (chk : Pf Γ (checkAt x a) 512)
    (m : Pf Γ (.mem b a) 512) (num : Pf Γ (number b) 512)
    (s : Pf Γ (successor b a) 256) (cy : Pf Γ (checkAt y b) 512) :
    Pf Γ u (2^249+3) := by
  have c : Children Γ w := children r.eq w
  have step : Extension Γ w y x := extension r.eq r.data c r.realise r.unique cy chk s
  have live : Pf Γ (named w y) J := r.live (sameContext Γ) b y num cy
  have i := addContext Γ (named w y)
  have l : Pf (named w y :: Γ) (named w y) 512 := get List.mem_cons_self
  have sy : Extension (named w y :: Γ) w y x := Extension.map step i
  have yes : Pf (named w y :: Γ) (rename id u) (2^249) :=
    h i b y (Order.extra _ m) (Order.extra _ num) (Order.extra _ cy) l sy
  rw [renameId] at yes
  apply (live.cut yes).enlarge _ (by decide)
  simp only [price,depth,named,K]; omega

private theorem withPredecessor (r : CheckRules Γ w) (h : FromPredecessor Γ w a x u)
    (size : depth u ≤ 5000) (chk : Pf Γ (checkAt x a) 512)
    (m : Pf Γ (.mem b a) 512) (num : Pf Γ (number b) 512)
    (s : Pf Γ (successor b a) 256) : Pf Γ u (2^249+51) := by
  have t := r.total (sameContext Γ) b num
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=checkAt 0 b.succ)
  have nb := carry i num
  rw [Line.rename_number] at nb
  have y := atName (y:=0) (r.map i) (h.map i)
    ((depth_rename ..).le.trans size) (carryCheck i chk) (carry i m) nb (carrySucc i s)
    (get List.mem_cons_self)
  apply pad (t.exE (q:=u) y ?_ ?_) (by decide)
  · have c := checkDepth 0 b.succ
    simp only [price,depth_ex,K]; omega
  · unfold price K; omega

def part (b a : Fin n) := andF (.mem b a) (andF (number b) (successor b a))

theorem partDepth (b a : Fin n) : depth (part b a) ≤ 5000 := by
  have t : depth (number b) ≤ 1000 := of_decide_eq_true rfl
  have s : depth (successor b a) ≤ 1000 := of_decide_eq_true rfl
  simp only [part,depth_and,depth]; omega

private theorem hasPredecessor (r : CheckRules Γ w) (h : FromPredecessor Γ w a x u)
    (size : depth u ≤ 5000) (chk : Pf Γ (checkAt x a) 512)
    (g : Pf Γ (ex (part 0 a.succ)) (2^249+4)) : Pf Γ u (2^249+99) := by
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=part 0 a.succ)
  have b : Pf (part 0 a.succ :: Γ.map (rename Fin.succ)) (part 0 a.succ) 0 :=
    get List.mem_cons_self
  have s := partDepth 0 a.succ
  have l := room (s.trans (by decide))
  have t := b.right l
  have v := partDepth 0 a.succ
  rw [part,depth_and] at v
  have j : price (andF (number 0) (successor 0 a.succ)) ≤ K := room (by omega)
  have z := withPredecessor (b:=0) (r.map i) (h.map i)
    ((depth_rename ..).le.trans size) (carryCheck i chk)
    (pad (b.left l) (by decide)) (pad (t.left j) (by decide)) (pad (t.right j) (by decide))
  apply pad (g.exE (q:=u) z ?_ ?_) (by decide)
  · rw [price,depth_ex]; unfold K; omega
  · unfold price K; omega

def Decompose (Γ : List (HF.Formula n)) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a, Pf Δ (number a) 512 → Pf Δ (orF (empty a) (ex (part 0 a.succ))) (2^248)

theorem fromGround (E : Order.EqEnv Γ) (S : NumberCases.Separate Γ)
    (seed : Pf Γ NumberCases.seed 0) : Decompose Γ := by
  intro m Δ f i a na
  have h : Pf Δ NumberCases.seed 0 := carry i seed
  exact pad (NumberCases.decompose (E.map i) (S.map i) h na) (by decide)

theorem CheckRules.cases (r : CheckRules Γ w) (d : Decompose Γ) : Cases Γ w := by
  intro m Δ f i a x na ck u size zero succ
  have D := d i a na
  let E := empty a :: N u :: Δ
  have j := addContext Δ (N u)
  have k := comp j (addContext (N u :: Δ) (empty a))
  have emp : Pf E (empty a) 256 := get List.mem_cons_self
  have ch : Children E (w.map f) := children (r.eq.map (comp i k)) _
  have z : EmptyAt E (w.map f) x := emptyCheck ch (carryCheck k ck) emp
  have y := zero k z
  rw [show id ∘ id = (id : Fin m → Fin m) from rfl,renameId] at y
  have no : Pf E (N u) 0 := get (.tail _ List.mem_cons_self)
  have nz : Pf (N u :: Δ) (N (empty a)) (2^249+3) :=
    (ap no y).impI.enlarge (of_decide_eq_true rfl) le_rfl
  have g : Pf (N u :: Δ) (ex (part 0 a.succ)) (2^249+4) :=
    ap (D.weaken fun _ t => .tail (N u) t) nz
  have h : FromPredecessor Δ (w.map f) a x u := succ
  have h' : FromPredecessor (N u :: Δ) (w.map f) a x (rename id u) := h.map j
  rw [renameId] at h'
  have r' := r.map (comp i j)
  have ans := hasPredecessor r' h' size (Order.extra _ ck) g
  have block : Pf (N u :: Δ) (N u) 0 := get List.mem_cons_self
  have bad := ap block ans
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,depth,K]; omega

end Numericity

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumericCases

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumeralDecision
section



/-! # Inductiveness of the checked family -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q b X : Fin n} {f : Fin n → Fin m}

open Numericity (CheckRules)
open private Line.rename_number from Hub.ClassCost
attribute [local irreducible] checkAt

structure FamilyRules (Γ : List (HF.Formula n)) (w : Site n) (U X : Fin n) : Prop where
  ground : GroundNaturals Γ
  checks : CheckRules Γ w
  nums : Pf Γ (numbers X) 48
  check : Pf Γ (checkAt U X) 48

namespace FamilyRules

theorem map (r : FamilyRules Γ w U X) (i : Force.extend f Γ Δ) :
    FamilyRules Δ (w.map f) (f U) (f X) :=
  ⟨r.ground.map i,r.checks.map i,carryNumbers i r.nums,carryCheck i r.check⟩

def Receiver (Γ : List (HF.Formula n)) (w : Site n) (p U a : Fin n) (d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ z, Pf Δ (named (w.map f) z) 512 → Pf Δ (child (w.map f) (f p) z (f U)) 512 →
      Pf Δ (checkAt z (f a)) 512 → Pf Δ .bot d

theorem Receiver.map (h : Receiver Γ w p U a d) (i : Force.extend f Γ Δ) :
    Receiver Δ (w.map f) (f p) (f U) (f a) d :=
  fun j => h (comp i j)

private theorem send (r : FamilyRules Γ w U X)
    (v : Pf Γ (valid w p) 512) (n : Pf Γ (number a) 500)
    (h : Receiver Γ w p U a d) (ck : Pf Γ (checkAt z a) 512) :
    Pf Γ .bot (max d J+6) := by
  have m := ap (testNumber r.nums a).2 n
  have live : Pf Γ (named w z) J := r.checks.live (sameContext Γ) a z (pad n (by decide)) ck
  have act : Pf Γ (child w p z U) J :=
    r.checks.realise (sameContext Γ) p U X a z v (pad r.check (by decide))
      (pad m (by decide)) ck
  let c := child w p z U
  let l := named w z
  have i := comp (addContext Γ c) (addContext (c :: Γ) l)
  have u : Pf (l :: c :: Γ) l 512 := get List.mem_cons_self
  have b : Pf (l :: c :: Γ) c 512 := get (.tail _ List.mem_cons_self)
  have bad := h i z u b (Order.extra l (Order.extra c ck))
  have t : Pf (c :: Γ) .bot (max d J+3) := by
    apply ((Order.extra c live).cut bad).enlarge _ (by omega)
    simp only [price,depth,named,K]; omega
  apply (act.cut t).enlarge _ (by omega)
  have m := Atoms.EqLogic.activeDepth w p z U
  change max (max K (price ((Atoms.EqLogic.active w p z U).imp .bot))) K ≤ K
  simp only [price,depth,K]; omega

private theorem give (r : FamilyRules Γ w U X)
    (v : Pf Γ (valid w p) 512) (na : Pf Γ (number a) 500)
    (h : Receiver Γ w p U a d) : Pf Γ .bot (max d J+54) := by
  have e := r.checks.total (sameContext Γ) a (pad na (by decide))
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=checkAt 0 a.succ)
  have n' := carry i na
  rw [Line.rename_number] at n'
  have b := (r.map i).send (z:=0) (carryValid i v) n' (h.map i) (get List.mem_cons_self)
  apply pad (e.exE (q:=.bot) b ?_ (of_decide_eq_true rfl)) (by omega)
  have s := checkDepth 0 a.succ
  rw [price,depth_ex]; unfold K; omega

private theorem request (r : FamilyRules Γ w U X)
    (v : Pf Γ (valid w p) 512) (na : Pf Γ (number a) 600)
    (h : Receiver Γ w p U a d) : Pf Γ .bot (max d J+57) := by
  have i := addContext Γ (number a)
  have b := (r.map i).give (carryValid i v) (get List.mem_cons_self) (h.map i)
  exact (na.cut b).enlarge (max_le (max_le le_rfl (of_decide_eq_true rfl)) le_rfl)
    (by unfold J; omega)

theorem zero (r : FamilyRules Γ w U X) : Initial Γ w U := by
  intro m Δ f d i q v k
  have s := r.map i
  have e := NumberCases.obtainZero s.ground.seed
  have j := Atoms.Mem.bind (Γ:=Δ) (a:=empty 0)
  have t := s.map j
  have l : Pf (empty 0 :: Δ.map (rename Fin.succ)) (empty 0) 24 := get List.mem_cons_self
  have u := t.ground.isZeroNumber l
  refine pad (e.exE (q:=.bot) (t.request (d:=d) (carryValid j v) (pad u (by decide)) ?_)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by unfold J H; omega)
  intro n Θ g a z live act ck
  have E := (t.ground.map a).eq
  have h : Pf Θ (empty (g 0)) 24 := carry a l
  exact k (comp j a) z live act (emptyCheck (children E _) ck (pad h (by decide)))

/-- The continuation of the successor branch keeps the original child y. -/
def NextBody (Γ : List (HF.Formula n)) (w : Site n) (t U y : Fin n) (d : Nat) :=
  ∀ {j : Nat} {Λ : List (HF.Formula j)} {g : Fin n → Fin j}, Force.extend g Γ Λ →
    ∀ z, Pf Λ (named (w.map g) z) 512 → Pf Λ (child (w.map g) (g t) z (g U)) 512 →
      Extension Λ (w.map g) (g y) z → Pf Λ .bot d

theorem NextBody.map (k : NextBody Γ w t U y d) (i : Force.extend f Γ Δ) :
    NextBody Δ (w.map f) (f t) (f U) (f y) d := fun j => k (comp i j)

private theorem fromNumber (r : FamilyRules Γ w U X)
    (v : Pf Γ (valid w t) 512) (na : Pf Γ (number a) 512)
    (cy : Pf Γ (checkAt y a) 512) (k : NextBody Γ w t U y d) :
    Pf Γ .bot (max d J+105) := by
  have e := NumberCases.obtainSucc r.ground.seed na
  let P := successor a.succ 0
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have t' := r.map i
  have l : Pf (P :: Γ.map (rename Fin.succ)) P 24 := get List.mem_cons_self
  have n' := carry i na
  rw [Line.rename_number] at n'
  have b := t'.ground.isSuccNumber n' l
  refine pad (e.exE (q:=.bot) (t'.request (d:=d) (carryValid i v) b ?_)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by unfold J; omega)
  intro j Λ g i' z live act ck
  have D := t'.checks.map i'
  have h : Children Λ ((w.map Fin.succ).map g) := children D.eq _
  exact k (comp i i') z live act (extension D.eq D.data h D.realise D.unique
    (carryCheck i' (carryCheck i cy)) ck (pad (carrySucc i' l) (by decide)))

theorem step (r : FamilyRules Γ w U X) : Next Γ w U := by
  intro m Δ f d i t y v act k
  have s := r.map i
  have u := children s.ground.eq (w.map f) (sameContext Δ) t (f U) (f X) y v
    (pad s.check (by decide)) act
  let P := andF (HF.Formula.mem 0 (f X).succ) (checkAt y.succ 0)
  have j := Atoms.Mem.bind (Γ:=Δ) (a:=P)
  have l : Pf (P :: Δ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have pr : price P ≤ K := by
    have cap := checkDepth y.succ 0
    simp only [price,P,depth_and,depth,K]; omega
  have t' := s.map j
  have n' := ap (testNumber t'.nums 0).1 (l.left pr)
  have h : NextBody Δ (w.map f) t (f U) y d := k
  have b := t'.fromNumber (carryValid j v) (pad n' (by decide)) (pad (l.right pr) (by decide))
    (h.map j)
  exact pad (u.exE (q:=.bot) b (childPrice y (f X)) (of_decide_eq_true rfl))
    (by unfold J H; omega)

end FamilyRules

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumeralDecision

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationData
section



/-! # Four filters for the check graph

The raw Separation lemma takes a predicate with slots (candidate,B,C,_,_).
Its closure adds a separate slot A for the bounding set. To obtain the
following sets, specialize the five universally quantified slots as follows.

* D uses (W,W,L,L,L). Keep x if x ⊆ W, x has a check in L, and checks
  are unique both at x and at each member of x.
* S₀ uses (L,W,W,W,W). Keep y if y checks some member of W.
* G₀ uses (M,W,L,L,L). Keep p if p codes (x,y) with x ∈ W, y ∈ L and
  y checking x.
* U uses (L,S₀,S₀,S₀,S₀). Keep p if p is the tag of a member of S₀.

These are predicates of depths 64, 55, 63 and 31. Adjoining membership
in A adds three levels. The two implications, their conjunction, a
universal and an existential add eight more. The open Separation formula
therefore fits the depth limit 110 of the five-slot specialization rule.
No closure properties of the given bounds are needed to form the sets.
 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckSeparation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K checkAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {A B C H x : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

def included (x W : Fin n) : HF.Formula n := .all (.imp (.mem 0 x.succ) (.mem 0 W.succ))

def hasCheck (L x : Fin n) := ex (andF (.mem 0 L.succ) (checkAt 0 x.succ))

def uniqueAt (x : Fin n) : HF.Formula n :=
  .all (.all (.imp (checkAt 1 x.succ.succ) (.imp (checkAt 0 x.succ.succ) (.eq 1 0))))

def uniqueBelow (x : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 x.succ) (uniqueAt 0))

def domain (W L x : Fin n) :=
  andF (included x W) (andF (hasCheck L x) (andF (uniqueAt x) (uniqueBelow x)))

def value (W y : Fin n) := childAt y W

def pairAt (L x p : Fin n) :=
  ex (andF (.mem 0 L.succ) (andF (checkAt 0 x.succ) (ordered x.succ 0 p.succ)))

def graph (W L p : Fin n) :=
  ex (andF (.mem 0 W.succ) (pairAt L.succ 0 p.succ))

def tagged (S p : Fin n) := ex (andF (.mem 0 S.succ) (Graph.tag 0 p.succ))

inductive Filter where
  | domain | values | graph | tags

def test (k : Filter) (B C x : Fin n) : HF.Formula n :=
  match k with
  | .domain => domain B C x
  | .values => value B x
  | .graph => graph B C x
  | .tags => tagged B x

def selected (k : Filter) (A B C x : Fin n) := andF (.mem x A) (test k B C x)

def point (k : Filter) (A B C H x : Fin n) :=
  andF ((HF.Formula.mem x H).imp (selected k A B C x))
    ((selected k A B C x).imp (.mem x H))

def describe (k : Filter) (A B C H : Fin n) :=
  HF.Formula.all (point k A.succ B.succ C.succ H.succ 0)

def separate (k : Filter) (A B C : Fin n) :=
  ex (describe k A.succ B.succ C.succ 0)

def predicate (k : Filter) : HF.Formula 5 := test k 1 2 0

def sentence (k : Filter) := RawSeparate.sepF (predicate k)

theorem checkHeight (y x : Fin n) : depth (checkAt y x) = 49 := by
  have h := depth_rename (two y x) (checkAt 0 1)
  rw [renCheck] at h
  refine h.trans ?_
  rw [Graph.checkEq]
  decide +kernel

theorem orderedHeight (x y p : Fin n) : depth (ordered x y p) = 19 := by
  have h := depth_rename (three x y p) (ordered 0 1 2)
  rw [Graph.orderedEq] at h
  exact h.trans (by decide +kernel)

theorem tagHeight (y p : Fin n) : depth (Graph.tag y p) = 25 := by
  rw [Graph.tag,depth_ex,depth_and,orderedHeight]
  rfl

theorem uniqueDepth (x : Fin n) : depth (uniqueAt x) = 53 := by
  simp only [uniqueAt,depth,checkHeight]
  rfl

theorem domainDepth (W L x : Fin n) : depth (domain W L x) = 64 := by
  simp only [domain,depth_and,included,hasCheck,uniqueBelow,uniqueDepth,depth_ex,depth,checkHeight]
  rfl

theorem valueDepth (W y : Fin n) : depth (value W y) = 55 := by
  rw [value,childAt,depth_ex,depth_and,checkHeight,depth]
  rfl

theorem graphDepth (W L p : Fin n) : depth (graph W L p) = 63 := by
  simp only [graph,pairAt,depth_ex,depth_and,depth,checkHeight,orderedHeight]
  rfl

theorem taggedDepth (S p : Fin n) : depth (tagged S p) = 31 := by
  rw [tagged,depth_ex,depth_and,tagHeight,depth]
  rfl

theorem testDepth (k : Filter) (B C x : Fin n) : depth (test k B C x) ≤ 64 := by
  cases k <;> simp only [test,domainDepth,valueDepth,graphDepth,taggedDepth] <;> decide

theorem selectedDepth (k : Filter) (A B C x : Fin n) : depth (selected k A B C x) ≤ 67 := by
  have h := testDepth k B C x
  rw [selected,depth_and,depth]; omega

theorem pointDepth (k : Filter) (A B C H x : Fin n) : depth (point k A B C H x) ≤ 71 := by
  have h := selectedDepth k A B C x
  simp only [point,depth_and,depth]; omega

theorem descDepth (k : Filter) (A B C H : Fin n) : depth (describe k A B C H) ≤ 72 := by
  rw [describe,depth]
  exact Nat.succ_le_succ (pointDepth ..)

theorem sepDepth (k : Filter) (A B C : Fin n) : depth (separate k A B C) ≤ 75 := by
  rw [separate,depth_ex]
  exact Nat.add_le_add_right (descDepth ..) 3

end Q5Bounds.Frontend.SetProof.Decide.CheckSeparation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationData

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationMap
section


/-! # Specializing a closed filter in an extended set context -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckSeparation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K checkAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {A B C H x : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open private Line.rename_ex Line.rename_and from Hub.ClassCost
open Atoms.Equation (Closed fiveAt closeFive)
variable {k : Filter}

theorem renTag (f : Fin n → Fin m) (y p : Fin n) :
    rename f (Graph.tag y p) = Graph.tag (f y) (f p) := rfl

theorem renUnique (f : Fin n → Fin m) (x : Fin n) :
    rename f (uniqueAt x) = uniqueAt (f x) := by
  simp only [uniqueAt,rename,renCheck]; rfl

theorem renHasCheck (f : Fin n → Fin m) (L x : Fin n) :
    rename f (hasCheck L x) = hasCheck (f L) (f x) := by
  rw [hasCheck,Line.rename_ex,Line.rename_and,renCheck]; rfl

theorem renDomain (f : Fin n → Fin m) (W L x : Fin n) :
    rename f (domain W L x) = domain (f W) (f L) (f x) := by
  simp only [domain,Line.rename_and,renHasCheck,renUnique,uniqueBelow,rename]; rfl

theorem renPairAt (f : Fin n → Fin m) (L x p : Fin n) :
    rename f (pairAt L x p) = pairAt (f L) (f x) (f p) := by
  rw [pairAt,Line.rename_ex,Line.rename_and,Line.rename_and,renCheck,Graph.orderedEq]
  rfl

theorem renGraph (f : Fin n → Fin m) (W L p : Fin n) :
    rename f (graph W L p) = graph (f W) (f L) (f p) := by
  rw [graph,Line.rename_ex,Line.rename_and,renPairAt]; rfl

theorem renTagged (f : Fin n → Fin m) (S p : Fin n) :
    rename f (tagged S p) = tagged (f S) (f p) := by
  rw [tagged,Line.rename_ex,Line.rename_and,renTag]; rfl

theorem renTest (f : Fin n → Fin m) (k : Filter) (B C x : Fin n) :
    rename f (test k B C x) = test k (f B) (f C) (f x) := by
  cases k with
  | domain => exact renDomain ..
  | values => exact renChild ..
  | graph => exact renGraph ..
  | tags => exact renTagged ..

theorem renSelected (f : Fin n → Fin m) (k : Filter) (A B C x : Fin n) :
    rename f (selected k A B C x) = selected k (f A) (f B) (f C) (f x) := by
  rw [selected,Line.rename_and,renTest]; rfl

theorem renPoint (f : Fin n → Fin m) (k : Filter) (A B C H x : Fin n) :
    rename f (point k A B C H x) = point k (f A) (f B) (f C) (f H) (f x) := by
  simp only [point,Line.rename_and,rename,renSelected]

theorem renDescribe (f : Fin n → Fin m) (k : Filter) (A B C H : Fin n) :
    rename f (describe k A B C H) = describe k (f A) (f B) (f C) (f H) := by
  rw [describe,rename,renPoint]; rfl

theorem renSeparate (f : Fin n → Fin m) (k : Filter) (A B C : Fin n) :
    rename f (separate k A B C) = separate k (f A) (f B) (f C) := by
  rw [separate,Line.rename_ex,renDescribe]; rfl

theorem shape (k : Filter) : sentence k = closeFive (separate k 0 1 2) := by
  simp only [sentence,RawSeparate.sepF,predicate,renTest]
  rfl

theorem special (h : Closed Γ Ω) (a : closedAtInput (sentence k) ∈ Ω)
    (A B C : Fin n) : Pf Γ (separate k A B C) 10 := by
  rw [shape] at a
  have s := fiveAt h a ((sepDepth ..).trans (by decide)) A B C C C
  rw [renSeparate] at s
  exact s

theorem carryDescription (i : Force.extend f Γ Δ) (u : Pf Γ (describe k A B C H) d) :
    Pf Δ (describe k (f A) (f B) (f C) (f H)) d := by
  rw [← renDescribe]; exact Force.carry i u

end Q5Bounds.Frontend.SetProof.Decide.CheckSeparation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationMap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparation
section


/-! # Closed Separation deductions for the check graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckSeparation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K checkAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {A B C H x : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open Source (Deduction)
open Source.Forcing.Realize.Critical.Local.Vacant (closedAtSetup)
open CodeInduction.ForcedFinish (start)
open Atoms.Equation (Closed)

theorem atSetup (k : Filter) : Deduction start (Line.read (sentence k) Fin.elim0) K 16323 :=
  closedAtSetup (p:=sentence k) (RawSeparate.sepGround (P:=predicate k)
    ((testDepth ..).trans (by decide)))

structure Inputs (Ω : List (HF.Formula 1)) : Prop where
  domain : closedAtInput (sentence .domain) ∈ Ω
  values : closedAtInput (sentence .values) ∈ Ω
  graph : closedAtInput (sentence .graph) ∈ Ω
  tags : closedAtInput (sentence .tags) ∈ Ω

theorem Inputs.lift {Ξ : List (HF.Formula 1)} (a : Inputs Ω)
    (i : ∀ {q}, q ∈ Ω → q ∈ Ξ) : Inputs Ξ :=
  ⟨i a.domain,i a.values,i a.graph,i a.tags⟩

theorem Inputs.domainAt (a : Inputs Ω) (h : Closed Γ Ω) (W L : Fin n) :
    Pf Γ (separate .domain W W L) 10 :=
  special h a.domain W W L

theorem Inputs.valuesAt (a : Inputs Ω) (h : Closed Γ Ω) (L W : Fin n) :
    Pf Γ (separate .values L W W) 10 :=
  special h a.values L W W

theorem Inputs.graphAt (a : Inputs Ω) (h : Closed Γ Ω) (M W L : Fin n) :
    Pf Γ (separate .graph M W L) 10 :=
  special h a.graph M W L

theorem Inputs.tagsAt (a : Inputs Ω) (h : Closed Γ Ω) (L S : Fin n) :
    Pf Γ (separate .tags L S S) 10 :=
  special h a.tags L S S

end Q5Bounds.Frontend.SetProof.Decide.CheckSeparation

namespace Q5Bounds.Frontend.SetProof
open LaverWA0
open Decide.CheckSeparation (sentence Inputs)

def withCheckSeparation (Ω : List (HF.Formula 1)) :=
  closedAtInput (sentence .domain) :: closedAtInput (sentence .values) ::
    closedAtInput (sentence .graph) :: closedAtInput (sentence .tags) :: Ω

variable {Ω : List (HF.Formula 1)}

theorem Background.withCheckSeparation (h : Background Ω) :
    Background (SetProof.withCheckSeparation Ω) := by
  have u := h.consClosed (Decide.CheckSeparation.atSetup .tags) le_rfl (by decide)
  have g := u.consClosed (Decide.CheckSeparation.atSetup .graph) le_rfl (by decide)
  have s := g.consClosed (Decide.CheckSeparation.atSetup .values) le_rfl (by decide)
  exact s.consClosed (Decide.CheckSeparation.atSetup .domain) le_rfl (by decide)

theorem checkSeparationKept {q : HF.Formula 1} (h : q ∈ Ω) :
    q ∈ withCheckSeparation Ω :=
  .tail _ (.tail _ (.tail _ (.tail _ h)))

theorem checkSeparationInputs (Ω : List (HF.Formula 1)) :
    Inputs (withCheckSeparation Ω) :=
  ⟨.head _,.tail _ (.head _),.tail _ (.tail _ (.head _)),.tail _ (.tail _ (.tail _ (.head _)))⟩

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparation

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationRead
section


/-! # Opening and applying each filter's membership equivalence

Specialize the universal law at a candidate x. Its projections respectively
supply the bound and the test, or turn those two premises into membership.
The existential elimination also exposes the description itself to a proof
with further hypotheses or variables.
 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckSeparation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K checkAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {A B C H x : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open Force (pad ap)
variable {k : Filter} {r : Nat}

private theorem cost {q : HF.Formula n} (t : depth q ≤ 100) : price q ≤ K := by
  unfold price K; omega

theorem atPoint (h : Pf Γ (describe k A B C H) d) (x : Fin n) :
    Pf Γ (point k A B C H x) (d+2) := by
  unfold describe at h
  have u := h.allE x
  rw [renPoint] at u
  exact u.enlarge (max_le le_rfl (cost ((descDepth ..).trans (by decide)))) le_rfl

theorem takeSelected (h : Pf Γ (describe k A B C H) d) (v : Pf Γ (.mem x H) e) :
    Pf Γ (selected k A B C x) (max (d+26) e + 1) :=
  ap ((atPoint h x).left (cost ((pointDepth ..).trans (by decide)))) v

theorem takeBound (h : Pf Γ (describe k A B C H) d) (v : Pf Γ (.mem x H) e) :
    Pf Γ (.mem x A) (max (d+26) e + 25) :=
  (takeSelected h v).left (cost ((selectedDepth ..).trans (by decide)))

theorem takeTest (h : Pf Γ (describe k A B C H) d) (v : Pf Γ (.mem x H) e) :
    Pf Γ (test k B C x) (max (d+26) e + 25) :=
  (takeSelected h v).right (cost ((selectedDepth ..).trans (by decide)))

theorem put (h : Pf Γ (describe k A B C H) d)
    (a : Pf Γ (.mem x A) e) (t : Pf Γ (test k B C x) r) :
    Pf Γ (.mem x H) (max (d+26) (max e r+24) + 1) :=
  ap ((atPoint h x).right (cost ((pointDepth ..).trans (by decide))))
    (a.andI t (cost ((selectedDepth ..).trans (by decide))))

def branch (Γ : List (HF.Formula n)) (k : Filter) (A B C : Fin n) :=
  describe k A.succ B.succ C.succ 0 :: Γ.map (rename Fin.succ)

theorem useFilter {q : HF.Formula n} (h : Pf Γ (separate k A B C) d)
    (r : price q + 64 ≤ K)
    (body : let Ξ := branch Γ k A B C
      Force.extend Fin.succ Γ Ξ →
      Pf Ξ (describe k A.succ B.succ C.succ 0) 0 →
      Pf Ξ (rename Fin.succ q) e) :
    Pf Γ q (max d e + 48) := by
  have a : price (separate k A B C) + 64 ≤ K := by
    have s := sepDepth k A B C
    unfold price K; omega
  exact h.exE (body Atoms.Mem.bind (Force.get List.mem_cons_self)) a r

end Q5Bounds.Frontend.SetProof.Decide.CheckSeparation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationTotal
section



/-! # Totality from the local inductiveness of the separated domain

Open D once and assume its description. The remaining local obligation
is that D contains an empty set and is closed under successors. Given this
obligation, specialize the definition of number at D. Each number x now
belongs to D and satisfies the entire test. Generalize over x before
eliminating D to keep the bound L and both uniqueness clauses available.
For Total, forget membership in L by projecting the second conjunct of
the existential witness.
 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckSeparation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K checkAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {A B C H x : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open Force (ap pad get carry)
open private Line.rename_number from Hub.ClassCost
variable {W L D : Fin n}

def covered (W L : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (domain W.succ L.succ 0))

theorem renCovered (f : Fin n → Fin m) (W L : Fin n) :
    rename f (covered W L) = covered (f W) (f L) := by
  rw [covered,rename,rename,Line.rename_number,renDomain]; rfl

theorem coveredDepth (W L : Fin n) : depth (covered W L) = 66 := by
  rw [covered,depth,depth,domainDepth]
  rfl

theorem applyCoverage (h : Pf Γ (covered W L) d) (num : Pf Γ (number x) 512) :
    Pf Γ (domain W L x) (max (d+2) 512+1) := by
  have r : price (covered W L) ≤ K := by rw [price,coveredDepth]; decide
  unfold covered at h
  have t := h.allE x
  rw [rename,Line.rename_number,renDomain] at t
  exact ap (t.enlarge (max_le le_rfl r) le_rfl) num

theorem fromInduction (h : Pf Γ (describe .domain W W L D) 0)
    (i : Pf Γ (NumberCases.induct D) d) :
    Pf Γ (covered W L) (max d 26 + 32) := by
  let q := number (0 : Fin (n+1))
  let Ξ := q :: Γ.map (rename Fin.succ)
  have j := Atoms.Mem.bind (Γ:=Γ) (a:=q)
  have a : Pf Ξ q 0 := get List.mem_cons_self
  have t : Pf Ξ ((NumberCases.induct D.succ).imp (.mem 0 D.succ)) 2 :=
    (a.allE D.succ).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  have k : Pf Ξ (NumberCases.induct D.succ) d := carry j i
  have v : Pf Ξ (domain W.succ L.succ 0) (max 26 (max 2 d + 1) + 25) :=
    takeTest (carryDescription j h) (ap t k)
  apply v.impI.allI.enlarge _ (by omega)
  simp only [q,price,depth,domainDepth,K]
  have b : depth (number (0 : Fin (n+1))) = 19 := rfl
  omega

/-- Inductiveness is required only in the one context opened by Separation. -/
theorem Inputs.coverage (a : Inputs Ω) (h : Atoms.Equation.Closed Γ Ω)
    (i : Pf (branch Γ .domain W W L) (NumberCases.induct 0) d) :
    Pf Γ (covered W L) (max d 26 + 80) := by
  have r : price (covered W L) + 64 ≤ K := by rw [price,coveredDepth]; decide
  apply pad (useFilter (a.domainAt h W L) r (e:=max d 26+32) ?_) (by omega)
  intro _ _ g
  rw [renCovered]
  exact fromInduction g i

theorem checkInLevel (u : Pf Γ (domain W L x) d) : Pf Γ (hasCheck L x) (d+48) := by
  have r : price (domain W L x) ≤ K := by rw [price,domainDepth]; decide
  have v := u.right r
  apply v.left
  unfold domain price at r
  rw [depth_and] at r
  unfold price K
  unfold K at r
  omega

theorem forgetLevel (b : Pf Γ (hasCheck L x) d) :
    Pf Γ (ex (checkAt 0 x.succ)) (max d 36+48) := by
  let witness := andF (HF.Formula.mem 0 L.succ) (checkAt 0 x.succ)
  let Ξ := witness :: Γ.map (rename Fin.succ)
  have g : Pf Ξ witness 0 := get List.mem_cons_self
  have r : price witness ≤ K := by
    simp only [price,witness,depth_and,depth,checkHeight]; decide
  have s : price (ex witness) + 64 ≤ K := by
    simp only [price,depth_ex,witness,depth_and,depth,checkHeight]; decide
  have t : price (ex (checkAt 0 x.succ)) + 64 ≤ K := by
    rw [price,depth_ex,checkHeight]; decide
  exact b.exE ((g.right r).exFresh (by omega)) s t

theorem totalOfCovered (h : Pf Γ (covered W L) d) (room : d + 1024 ≤ J) :
    Total Γ := by
  intro m Δ f i x num
  have g := carry i h
  rw [renCovered] at g
  apply pad (forgetLevel (checkInLevel (applyCoverage g num)))
  unfold J at room ⊢
  omega

theorem Inputs.total (a : Inputs Ω) (h : Atoms.Equation.Closed Γ Ω)
    (i : Pf (branch Γ .domain W W L) (NumberCases.induct 0) (2^244)) :
    Total Γ :=
  totalOfCovered (a.coverage h i) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.CheckSeparation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationTotal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinMono
section



/-! # Preserving check rows when the witness graph is enlarged

Every predecessor entry in an old row can be reused with the same
witnesses. The second clause retains the universal statement about tags.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K ap get pad carry comp)
open Order.Compose (Hit Goal done sub)
open private Line.rename_and from Hub.ClassCost

variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {g h p t a b x y z : Fin n}

private theorem sameWitness {P Q : HF.Formula (n+1)} (r : Hit Γ (ex P) d)
    (k : let Δ := P :: Γ.map (rename Fin.succ)
      Force.extend Fin.succ Γ Δ → Hit Δ P 0 → Goal Δ Q e) :
    Goal Γ (ex Q) (max d (e+12)+48) := by
  refine r.elim ?_
  intro t
  rw [depth_rename] at t
  have b := t
  rw [depth_ex] at b
  exact (k (Order.added P Γ) r.opened (by omega)).exFresh (Order.fits t)

theorem carrySub (i : Force.extend f Γ Δ) (u : Pf Γ (sub g h) d) :
    Pf Δ (sub (f g) (f h)) d := carry i u

theorem entryMono (u : Pf Γ (sub g h) d) (r : Pf Γ (entry g a z) e) :
    Pf Γ (entry h a z) (max d e+120) := by
  have old := Hit.mk r ((entDepth g a z).trans (by decide))
  have step : Goal Γ (entry h a z) (max d e+120) := by
    apply Goal.raise (sameWitness (e:=max d 24+27) old ?_) (by omega)
    intro Δ i l
    have atPair : Pf Δ ((HF.Formula.mem 0 g.succ).imp (.mem 0 h.succ)) (d+2) :=
      ((carrySub i u).allE 0).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
    exact Goal.raise ((done l.left.pf).leftRight (done (ap atPair l.right.pf))) (by omega)
  exact step ((entDepth h a z).trans (by decide))

private theorem transferOutput {P : HF.Formula (n+1)} (u : Pf Γ (sub g h) d)
    (r : Hit Γ (ex (andF (entry g.succ b.succ 0) P)) e) :
    Goal Γ (ex (andF (entry h.succ b.succ 0) P)) (max d e+228) := by
  apply Goal.raise (sameWitness (e:=max d 24+144) r ?_) (by omega)
  intro Δ i l
  have v := entryMono (carrySub i u) l.left.pf
  exact Goal.raise ((done v).leftRight (done l.right.pf)) (by omega)

theorem reasonMono (u : Pf Γ (sub g h) d) (r : Hit Γ (reason g a t) e) :
    Goal Γ (reason h a t) (max d e+340) := by
  apply Goal.raise (sameWitness (e:=max d 24+252) r ?_) (by omega)
  intro Δ i l
  have v := transferOutput (b:=0) (carrySub i u) l.right
  exact Goal.raise ((done l.left.pf).leftRight v) (by omega)

theorem rowsMono (u : Pf Γ (sub g h) d) (r : Pf Γ (rows g a z) e) :
    Pf Γ (rows h a z) (max d e+420) := by
  have old := Hit.mk r (rowsDepth ..)
  have one : Goal Γ (firstRow h a z) (max d e+380) := by
    have l := old.left.fresh.start
    have m := reasonMono (a:=a.succ) (t:=0) (carrySub (Order.added (.mem 0 z.succ) Γ) u) l
    exact Goal.raise m.imp.all (by omega)
  have two : Goal Γ (secondRow h a z) (max d e+380) := by
    have l := old.right.fresh.start
    have m := transferOutput (b:=0) (carrySub (Order.added (.mem 0 a.succ) Γ) u) l
    exact Goal.raise m.imp.all (by omega)
  exact pad (one.leftRight two (rowsDepth ..)) (by omega)

theorem rowsAt (o : Pf Γ (good g) d) (e' : Pf Γ (entry g a z) e) :
    Pf Γ (rows g a z) (max (d+4) e+1) := by
  have k := Hit.mk o (goodDepth ..)
  rw [goodEq] at k
  have v := k.atSlot a
  rw [rename,rename,entryEq,rowsMap] at v
  have l := v.atSlot z
  rw [rename,entryEq,rowsMap] at l
  exact ap l.pf e'

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinMono

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinBase
section


/-! # The set obtained by adjoining one element

The element is the middle argument. Membership is specified in the same
order as in the ground successor formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K N ap get pad carry comp)
open Order.Compose (Hit Goal done sub)
open private Line.rename_and from Hub.ClassCost

variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {g h p t a b x y z : Fin n}

def atElement (g p h t : Fin n) :=
  let a := orF (.mem t g) (.eq t p)
  andF ((HF.Formula.mem t h).imp a) (a.imp (.mem t h))

def adjoin (g p h : Fin n) : HF.Formula n :=
  .all (atElement g.succ p.succ h.succ 0)

theorem mapAdjoin (i : Force.extend f Γ Δ) (u : Pf Γ (adjoin g p h) d) :
    Pf Δ (adjoin (f g) (f p) (f h)) d := carry i u

theorem atAdjoin (u : Pf Γ (adjoin g p h) d) (t : Fin n) :
    Hit Γ (atElement g p h t) (d+2) :=
  (Hit.mk u (of_decide_eq_true rfl)).atSlot t

theorem oldMember (u : Pf Γ (adjoin g p h) d) (m : Pf Γ (.mem t g) e) :
    Pf Γ (.mem t h) (max d e+27) := by
  let D := N (.eq t p) :: N (.mem t g) :: Γ
  have r : Pf D (N (.mem t g)) 0 := get (.tail _ List.mem_cons_self)
  have b := ap r (m.weaken fun _ i => .tail _ (.tail _ i))
  have q : Pf Γ (orF (.mem t g) (.eq t p)) (e+13) := by
    apply b.impI.classical.impI.enlarge _ (by omega)
    simp only [price,depth,K]; omega
  exact pad (ap (atAdjoin u t).right.pf q) (by omega)

theorem newMember (E : Order.EqEnv Γ) (u : Pf Γ (adjoin g p h) d) :
    Pf Γ (.mem p h) (d+27) := by
  have q : Pf Γ (orF (.mem p g) (.eq p p)) 4 :=
    ((E.push (N (.mem p g))).refl p).impI.enlarge
      (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  exact pad (ap (atAdjoin u p).right.pf q) (by omega)

theorem subsetOfAdjoin (u : Pf Γ (adjoin g p h) d) :
    Pf Γ (sub g h) (d+33) := by
  have i := Order.added (.mem 0 g.succ) Γ
  have v := oldMember (t:=0) (mapAdjoin i u) (get (d:=0) List.mem_cons_self)
  have g' : Goal Γ (sub g h) (max d 0+27+2+4) := (done v).imp.all
  exact pad (g' (of_decide_eq_true rfl)) (by omega)

theorem entryIntro (k : Pf Γ (ordered x y t) d) (m : Pf Γ (.mem t h) e) :
    Pf Γ (entry h x y) (max d e+36) := by
  have r : Goal Γ (entry h x y) (max d e+36) := by
    refine Goal.witness t ?_
    rw [Line.rename_and,orderedEq,rename]
    exact (done k).leftRight (done m)
  exact r ((entDepth ..).trans (by decide))

theorem adjoinEntry (E : Order.EqEnv Γ) (u : Pf Γ (adjoin g p h) d)
    (k : Pf Γ (ordered a z p) e) :
    Pf Γ (entry h a z) (max d e+63) :=
  pad (entryIntro k (newMember E u)) (by omega)

/-- Use either branch of the ground disjunction under an arbitrary goal. -/
theorem casesOr {A B R : HF.Formula n} (s : Hit Γ (orF A B) d)
    (r : depth R ≤ 430) (l : Pf (A :: Γ) R e) (z : Pf (B :: Γ) R j) :
    Pf Γ R (max d (max e j)+20) := by
  have v := s.size
  change depth ((N A).imp B) ≤ 430 at v
  let D := N R :: Γ
  have no : Pf D (N R) 0 := get List.mem_cons_self
  have n : Pf D (N A) (e+3) := by
    have t : Pf (A :: D) R e := l.weaken (fun _ i => by
      rcases List.mem_cons.mp i with rfl | i
      · exact List.mem_cons_self
      · exact .tail _ (.tail _ i))
    apply (ap (Order.extra A no) t).impI.enlarge _ (by omega)
    simp only [depth,price,K] at v ⊢; omega
  have b := ap (Order.extra (N R) s.pf) n
  have pos : Pf Γ (B.imp R) (j+2) := by
    apply z.impI.enlarge _ le_rfl
    simp only [depth,price,K] at v ⊢; omega
  have ans := ap (Order.extra (N R) pos) b
  apply (ap no ans).impI.classical.enlarge _ (by omega)
  simp only [depth,price,K]; omega

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoin
section


/-! # Decoding the new pair in a check graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K ap get pad carry comp)
open Order.Compose (Hit Goal done sub)
open private Line.rename_comp Line.rename_and from Hub.ClassCost

variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {g h p t a b x y z : Fin n}

theorem relabelRows (E : Order.EqEnv Γ)
    (l : Pf Γ (ordered a z p) d) (s : Pf Γ (ordered x y p) e)
    (r : Pf Γ (rows h a z) j) :
    Pf Γ (rows h x y) (max d (max e j)+1200) := by
  let D := ordered x y p :: ordered a z p :: Γ
  have E' : Order.EqEnv D := (E.push (ordered a z p)).push (ordered x y p)
  obtain ⟨ax,zy⟩ := E'.injective (x:=a) (y:=z) (u:=x) (v:=y) (w:=p)
    (.tail _ List.mem_cons_self) List.mem_cons_self
  have k : ∀ i, Pf D (.eq (three h a z i) (three h x y i)) 496 :=
    Fin.cases (pad (E'.refl h) (by decide))
      (Fin.cases ax (Fin.cases zy (fun i => i.elim0)))
  have cost : depth (rows (0 : Fin 3) 1 2) ≤ 44 := by decide +kernel
  have u := E'.substitute (rows (0 : Fin 3) 1 2) (cost.trans (by decide))
    (three h a z) (three h x y) k
  rw [rowsMap,rowsMap] at u
  have u' : Pf D ((rows h a z).imp (rows h x y)) 1093 :=
    pad u (Nat.add_le_add_left (Nat.mul_le_mul_left 12 cost) (496+69))
  apply (((u'.impI.impI.mp l).mp s).mp r).enlarge _ (by omega)
  have a' := ordDepth a z p
  have b' := ordDepth x y p
  have c' := rowsDepth h a z
  have d' := rowsDepth h x y
  simp only [depth,price,K]; omega

theorem changePair (E : Order.EqEnv Γ)
    (s : Pf Γ (ordered x y t) 24) (eq : Pf Γ (.eq t p) 0) :
    Pf Γ (ordered x y p) 400 := by
  have k : ∀ i, Pf Γ (.eq (three x y t i) (three x y p i)) 2 :=
    Fin.cases (E.refl x) (Fin.cases (E.refl y)
      (Fin.cases (pad eq (by decide)) (fun i => i.elim0)))
  have u := E.substitute (ordered (0 : Fin 3) 1 2) (by decide +kernel)
    (three x y t) (three x y p) k
  rw [orderedEq,orderedEq] at u
  exact pad (ap u s) (by decide +kernel)

private theorem atPair (E : Order.EqEnv Γ) (old : Pf Γ (good g) d)
    (aj : Pf Γ (adjoin g p h) d) (ord : Pf Γ (ordered a z p) d)
    (row : Pf Γ (rows h a z) d) (s : Pf Γ (ordered x y t) 24)
    (m : Pf Γ (.mem t h) 24) :
    Pf Γ (rows h x y) (d+2000) := by
  have split := (atAdjoin aj t).left.ap m
  have left : Pf (HF.Formula.mem t g :: Γ) (rows h x y) (d+600) := by
    let b := HF.Formula.mem t g
    have fresh : Pf (b :: Γ) b 0 := get List.mem_cons_self
    have ent := entryIntro (Order.extra b s) fresh
    have w := rowsAt (Order.extra b old) ent
    exact pad (rowsMono (Order.extra b (subsetOfAdjoin aj)) w) (by omega)
  have right : Pf (HF.Formula.eq t p :: Γ) (rows h x y) (d+1600) := by
    let b := HF.Formula.eq t p
    have fresh : Pf (b :: Γ) b 0 := get List.mem_cons_self
    have w := changePair (E.push b) (Order.extra b s) fresh
    exact pad (relabelRows (E.push b) (Order.extra b ord) w (Order.extra b row)) (by omega)
  exact pad (casesOr split (rowsDepth ..) left right) (by omega)

theorem adjoinRows (E : Order.EqEnv Γ) (old : Pf Γ (good g) d)
    (aj : Pf Γ (adjoin g p h) d) (ord : Pf Γ (ordered a z p) d)
    (row : Pf Γ (rows h a z) d) (e' : Pf Γ (entry h x y) 0) :
    Pf Γ (rows h x y) (d+2048) := by
  let P := andF (ordered x.succ y.succ 0) (.mem 0 h.succ)
  have i := Order.added P Γ
  have ent := Hit.mk e' ((entDepth ..).trans (by decide))
  have k := carry i old
  have l := carry i ord
  have r := carry i row
  rw [goodMap] at k
  rw [orderedEq] at l
  rw [rowsMap] at r
  have v := atPair (E.map i) k (mapAdjoin i aj) l r ent.opened.left.pf ent.opened.right.pf
  apply pad (d:=max 0 (d+2000)+48) _ (by omega)
  refine ent.elim (e:=d+2000) ?_ (rowsDepth ..)
  rw [rowsMap]
  exact done v

/-- Abstract the two coordinates of an arbitrary graph entry. -/
theorem goodOf (g : Fin n)
    (rowsAtEntry : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ x y, Pf Δ (entry (f g) x y) 0 → Pf Δ (rows (f g) x y) d) :
    Pf Γ (good g) (d+10) := by
  let P := entry g.succ.succ 1 0
  have i : Force.extend (Fin.succ ∘ Fin.succ) Γ
      (P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)) :=
    fun _ h => by
      rw [← Line.rename_comp]
      exact .tail _ (List.mem_map_of_mem (List.mem_map_of_mem h))
  have v := rowsAtEntry i 1 0 (get List.mem_cons_self)
  have b := goodDepth g
  rw [goodEq] at b ⊢
  exact (done v).imp.all.all b

/-- Old entries keep their witnesses. The two equations for the new
entry are the only additional row assumptions. -/
theorem adjoinGood (E : Order.EqEnv Γ) (old : Pf Γ (good g) d)
    (aj : Pf Γ (adjoin g p h) d) (ord : Pf Γ (ordered a z p) d)
    (row : Pf Γ (rows h a z) d) : Pf Γ (good h) (d+4096) := by
  apply pad (goodOf (d:=d+2048) h ?_) (by omega)
  intro m Δ f i x y r
  have k := carry i old
  have l := carry i ord
  have t := carry i row
  rw [goodMap] at k
  rw [orderedEq] at l
  rw [rowsMap] at t
  exact adjoinRows (E.map i) k (mapAdjoin i aj) l t r

theorem checkOfGood (k : Pf Γ (good h) d) (m : Pf Γ (entry h a z) e) :
    Pf Γ (Force.checkAt z a) (max d e + 36) := by
  have b := checkDepth z a
  rw [checkEq] at b ⊢
  refine Goal.witness h ?_ b
  rw [Line.rename_and,goodMap,entryEq]
  exact (done k).leftRight (done m)

theorem adjoinCheck (E : Order.EqEnv Γ) (old : Pf Γ (good g) d)
    (aj : Pf Γ (adjoin g p h) d) (ord : Pf Γ (ordered a z p) d)
    (row : Pf Γ (rows h a z) d) : Pf Γ (Force.checkAt z a) (d+4132) := by
  exact pad (checkOfGood (adjoinGood E old aj ord row) (adjoinEntry E aj ord)) (by omega)

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoin

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckSuccessorFirst
section



/-! # The first rule for an extended check row

Keep the previous explanation of each old output. For the new output,
the old input and its checked value witness the two existential quantifiers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K ap get pad carry comp)
open Order.Compose (Hit Goal done sub)
open private Line.rename_and from Hub.ClassCost

variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {g h p t a b x y z : Fin n}

variable {q u v : Fin n}


theorem valueMap (f : Fin n → Fin m) (g b t : Fin n) :
    rename f (value g b t) = value (f g) (f b) (f t) := rfl

private theorem reasonSmall (g a t : Fin n) : depth (reason g a t) ≤ 430 := by
  have e := depth_rename (three g a t) (reason 0 1 2)
  rw [reasonMap] at e
  exact e.le.trans (by decide +kernel)

theorem reasonIntro (m : Pf Γ (.mem x a) d) (r : Pf Γ (entry h x y) e)
    (w : Pf Γ (tag y t) j) : Pf Γ (reason h a t) (max d (max e j+36)+36) := by
  have u : Goal Γ (value h x t) (max e j+36) := by
    refine Goal.witness y ?_
    rw [Line.rename_and,entryEq,tagMap]
    exact (done r).leftRight (done w)
  have k : Goal Γ (reason h a t) (max d (max e j+36)+36) := by
    refine Goal.witness x ?_
    rw [Line.rename_and,valueMap]
    exact (done m).leftRight u
  exact k (reasonSmall ..)

private theorem replaceTagCode (E : Order.EqEnv Γ)
    (eq : Pf Γ (.eq t p) 0) (v : Pf Γ (tag y p) d) : Pf Γ (tag y t) (d+512) := by
  have k : ∀ i, Pf Γ (.eq (two y p i) (two y t i)) 5 :=
    Fin.cases (pad (E.refl y) (by decide)) (Fin.cases (E.symm eq) (fun i => i.elim0))
  have s := E.substitute (tag (0 : Fin 2) 1) (by decide +kernel) (two y p) (two y t) k
  rw [tagMap,tagMap] at s
  have w : Pf Γ ((tag y p).imp (tag y t)) 500 := pad s (by decide +kernel)
  exact pad (ap w v) (by omega)

private theorem includeReason (u : Pf Γ (adjoin x x a) d)
    (r : Hit Γ (reason h x t) e) : Pf Γ (reason h a t) (max d e+160) := by
  have v : Goal Γ (reason h a t) (max d e+160) := by
    apply Goal.raise (sameWitness (e:=max d 24+51) r ?_) (by omega)
    intro Δ i l
    have t' := oldMember (t:=0) (mapAdjoin i u) l.left.pf
    exact Goal.raise ((done t').leftRight (done l.right.pf)) (by omega)
  exact v (reasonSmall ..)

private theorem firstCase (E : Order.EqEnv Γ) (o : Pf Γ (rows h x y) d)
    (ent : Pf Γ (entry h x y) d) (ax : Pf Γ (adjoin x x a) d)
    (tp : Pf Γ (tag y p) d) (ay : Pf Γ (adjoin y p z) d)
    (m : Pf Γ (.mem t z) 0) : Pf Γ (reason h a t) (d+760) := by
  have split := (atAdjoin ay t).left.ap m
  have l : Pf (.mem t y :: Γ) (reason h a t) (d+200) := by
    have b := (Hit.mk o (rowsDepth ..)).left.atSlot t
    rw [rename,rename,reasonMap] at b
    exact pad (includeReason (Order.extra _ ax) b.start) (by omega)
  have r : Pf (.eq t p :: Γ) (reason h a t) (d+640) := by
    let b := HF.Formula.eq t p
    have w := replaceTagCode (t:=t) (E.push b) (get List.mem_cons_self) (Order.extra b tp)
    exact pad (reasonIntro (Order.extra b (newMember E ax)) (Order.extra b ent) w) (by omega)
  exact pad (casesOr split (reasonSmall ..) l r) (by omega)

theorem successorFirst (E : Order.EqEnv Γ) (o : Pf Γ (rows h x y) d)
    (ent : Pf Γ (entry h x y) d) (ax : Pf Γ (adjoin x x a) d)
    (tp : Pf Γ (tag y p) d) (ay : Pf Γ (adjoin y p z) d) :
    Goal Γ (firstRow h a z) (d+766) := by
  have i := Order.added (.mem 0 z.succ) Γ
  have l := carry i o
  have r := carry i ent
  have w := carry i tp
  rw [rowsMap] at l
  rw [entryEq] at r
  rw [tagMap] at w
  have b := firstCase (t:=0) (E.map i) l r (mapAdjoin i ax) w (mapAdjoin i ay)
    (get List.mem_cons_self)
  exact (done b).imp.all

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckSuccessorFirst
