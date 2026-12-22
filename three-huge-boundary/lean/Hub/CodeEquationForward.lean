import Hub.CodeChainActive
import Hub.CodeSetOrderPairs
import Hub.CodeGroundUniversal
import Hub.CodePreparedDeny
import Hub.CodeRowTheory
import Hub.CodeGroundReflection

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeEquationForward
section


/-! # The five hypotheses of a side of a graph certificate -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Hub.CodeOwnerNames

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

open private Q5Bounds.Choice.SetForcing.Certificate.goodF
  from Q5Bounds.Choice.AtomicConstruction

def good (w : Site n) (g : Fin n) :=
  Q5Bounds.Choice.SetForcing.Certificate.goodF g w.carrier w.order
def cert (w : Site n) (g p x y : Fin n) := andF (good w g) (tripleF g p x y)

theorem goodDepth (w : Site n) (g : Fin n) : depth (good w g) ≤ 67 := by
  have r := depth_rename (SetArithmetic.three g w.carrier w.order) (good ⟨1,2,2⟩ 0)
  exact r.le.trans (by decide +kernel)

theorem certDepth (w : Site n) (g p x y : Fin n) : depth (cert w g p x y) ≤ 69 := by
  have h := goodDepth w g
  have k : depth (tripleF g p x y) = 30 := rfl
  rw [cert,depth_and,k]
  omega

theorem renGood (f : Fin n → Fin m) : rename f (good w g) = good (w.map f) (f g) := rfl
theorem renCert (f : Fin n → Fin m) : rename f (cert w g p x y) =
    cert (w.map f) (f g) (f p) (f x) (f y) := rfl

theorem carryGood (i : Force.extend f Γ Δ) (h : Pf Γ (good w g) d) :
    Pf Δ (good (w.map f) (f g)) d := carry i h

theorem eqShape (w : Site n) (p x y : Fin n) : eqAt w p x y =
    ex (cert (w.map Fin.succ) 0 p.succ x.succ y.succ) := rfl

theorem certify (hg : Pf Γ (good w g) d) (t : Pf Γ (tripleF g p x y) e) :
    Pf Γ (eqAt w p x y) (max d e+36) := by
  have h := hg.andI t (Mem.cap (certDepth w g p x y) (by decide))
  have r := Mem.cap (EqLogic.eqDepth w p x y) (by decide)
  rw [eqShape] at r ⊢
  exact Deriv.exI g h r

def first (w : Site n) (p : Fin n) :=
  belowF 0 p.succ w.carrier.succ w.order.succ
def leftChild (w : Site n) (x : Fin n) :=
  Certificate.activeF 1 0 x.succ.succ w.carrier.succ.succ w.order.succ.succ
def second (w : Site n) :=
  belowF (0 : Fin (n+3)) 2 w.carrier.succ.succ.succ w.order.succ.succ.succ
def third (w : Site n) :=
  belowF (0 : Fin (n+4)) 1 w.carrier.succ.succ.succ.succ w.order.succ.succ.succ.succ
def rightChild (w : Site n) (y : Fin n) :=
  Certificate.activeF 1 0 y.succ.succ.succ.succ.succ
    w.carrier.succ.succ.succ.succ.succ w.order.succ.succ.succ.succ.succ

/-- Slots v,s,r,u,q followed by the original environment. -/
def line (w : Site n) (p x y : Fin n) (j : HF.Formula (n+5)) :=
  HF.Formula.all ((first w p).imp (.all ((leftChild w x).imp (.all ((second w).imp
    (ex (andF (third w) (ex (andF (rightChild w y) j)))))))))

def inner (Γ : List (HF.Formula n)) (w : Site n) (p x y : Fin n) :=
  bind (bind (bind (bind (bind Γ (first w p)) (leftChild w x)) (second w))
    (third w)) (rightChild w y)

theorem mapLine {u v : HF.Formula (n+5)}
    (h : Step (inner Γ w p x y) u v d) :
    Step Γ (line w p x y u) (line w p x y v) (d+264) :=
  keepAll (keepAll (keepAll (keepEx (keepEx h))))

abbrev shift (i : Fin n) : Fin (n+5) := i.succ.succ.succ.succ.succ
def side (w : Site n) (g p x y : Fin n) := line w p x y (tripleF (shift g) 1 3 0)
def direct (w : Site n) (p x y : Fin n) := line w p x y (eqAt (w.map shift) 1 3 0)

theorem sideDepth (w : Site n) (g p x y : Fin n) : depth (side w g p x y) ≤ 60 := by
  have r := depth_rename (Fin.cases g (Atomic.five p x y w.carrier w.order)) (side ⟨4,5,5⟩ 0 1 2 3)
  exact r.le.trans (by decide +kernel)

theorem directDepth (w : Site n) (p x y : Fin n) : depth (direct w p x y) ≤ 90 := by
  have h := EqLogic.childDepth (w.map Fin.succ) 0 x.succ y.succ
  have e : depth (first w p) ≤ 88 := by
    change depth (Mem.link (w.map Fin.succ) 0 p.succ) ≤ 88
    rw [Mem.link,depth_and,EqLogic.edgeDepth]
    exact Nat.add_le_add_right (max_le (by decide : 0 ≤ 86) (by decide)) 2
  exact Nat.succ_le_succ (Nat.succ_le_succ (max_le e h))

theorem intoInner (Γ : List (HF.Formula n)) (w : Site n) (p x y : Fin n) :
    Force.extend shift Γ (inner Γ w p x y) := by
  let t := bind Γ (first w p)
  let u := bind t (leftChild w x)
  let r := bind u (second w)
  let s := bind r (third w)
  exact Force.comp (liftBind (Γ:=Γ) (a:=first w p))
    (Force.comp (liftBind (Γ:=t) (a:=leftChild w x))
      (Force.comp (liftBind (Γ:=u) (a:=second w))
        (Force.comp (liftBind (Γ:=r) (a:=third w)) (liftBind (Γ:=s) (a:=rightChild w y)))))

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end

/-! # A graph certifying equality proves both forced inclusions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Hub.CodeOwnerNames

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

open private Q5Bounds.Choice.SetForcing.Certificate.goodF from Q5Bounds.Choice.AtomicConstruction
open private Line.rename_and from Hub.ClassCost
def sides (w : Site n) (g p x y : Fin n) :=
  andF (side w g p x y) (side w g p y x)

theorem applyGood (hg : Pf Γ (good w g) d) (t : Pf Γ (tripleF g p x y) d) :
    Pf Γ (sides w g p x y) (d+7) := by
  have rank := Mem.cap (goodDepth w g) (by decide)
  have u : Pf Γ ((tripleF g p x y).imp (sides w g p x y)) (d+6) :=
    (((hg.allE p).allE x).allE y).enlarge (by
      unfold good Q5Bounds.Choice.SetForcing.Certificate.goodF at rank
      simp only [price,depth,depth_rename,rename] at rank ⊢
      omega) le_rfl
  exact pad (ap u t) (by omega)

theorem sidesDepth (w : Site n) (g p x y : Fin n) : depth (sides w g p x y) ≤ 63 := by
  have a := sideDepth w g p x y
  have b := sideDepth w g p y x
  rw [sides,depth_and]; omega

theorem bothDepth (w : Site n) (p x y : Fin n) : depth (bothSides w p x y) ≤ 94 := by
  have a := EqLogic.inclDepth w p x y
  have b := EqLogic.inclDepth w p y x
  rw [bothSides,depth_and]; omega

theorem directShape (w : Site n) (p x y : Fin n) :
    direct w p x y = .all ((first w p).imp (EqLogic.children (w.map Fin.succ) 0 x.succ y.succ)) :=
  rfl

theorem curry (h : Pf Γ (direct w p x y) d) : Pf Γ (included w p x y) (max d 24+12) := by
  let Λ := EqLogic.lower Γ w p
  have a : Pf Λ (first w p) 24 :=
    (get (.tail _ List.mem_cons_self) : Pf Λ (valid (w.map Fin.succ) 0) 0).andI
      (get List.mem_cons_self : Pf Λ (edge (w.map Fin.succ) 0 p.succ) 0)
      (of_decide_eq_true rfl)
  have k := Mem.cap (directDepth w p x y) (by decide)
  rw [directShape] at h k
  have u := h.fresh.enlarge (max_le le_rfl k) le_rfl
  have f := u.weaken (Θ:=Λ) fun _ i => .tail _ (.tail _ i)
  exact pad (EqLogic.introLower (ap f a)) (by omega)

theorem useStep {a b : HF.Formula n} (h : Step Γ a b d) (t : Pf Γ a e)
    (ha : depth a ≤ 1024) (hb : depth b ≤ 1024) : Pf Γ b (max d e+3) := by
  apply (t.cut (h (Mem.cheap ha le_rfl) (Mem.cheap hb le_rfl))).enlarge
  · simp only [price,K,depth]; omega
  · omega

theorem liftSide (hg : Pf Γ (good w g) 24) (t : Pf Γ (side w g p x y) 55) :
    Pf Γ (included w p x y) 340 := by
  have j := carryGood (intoInner Γ w p x y) hg
  have m : Step Γ (side w g p x y) (direct w p x y) (60+264) := by
    apply mapLine
    intro _ _
    exact certify (j.weaken fun _ i => .tail _ i)
      (get List.mem_cons_self : Pf _ (tripleF (shift g) 1 3 0) 0)
  have h := useStep m t ((sideDepth ..).trans (by decide)) ((directDepth ..).trans (by decide))
  exact pad (curry h) (by decide)

theorem unpack (h : Pf Γ (cert w g p x y) 0) :
    Pf Γ (bothSides w p x y) 364 := by
  have room := Mem.cap (certDepth w g p x y) (by decide)
  have good := h.left room
  have both := applyGood good (h.right room)
  have cap := Mem.cap (sidesDepth w g p x y) (by decide)
  exact (liftSide good (both.left cap)).andI (liftSide good (both.right cap))
    (Mem.cap (bothDepth ..) (by decide))

theorem forward (Γ : List (HF.Formula n)) (w : Site n) (p x y : Fin n) :
    Pf Γ ((eqAt w p x y).imp (bothSides w p x y)) 512 := by
  let Ξ := eqAt w p x y :: Γ
  have h : Pf Ξ (eqAt w p x y) 0 := get List.mem_cons_self
  have a := EqLogic.eqDepth w p x y
  have b := bothDepth w p x y
  have k := Mem.cheap a (by decide)
  rw [eqShape] at h k
  have body : Pf (cert (w.map Fin.succ) 0 p.succ x.succ y.succ :: Ξ.map (rename Fin.succ))
      (rename Fin.succ (bothSides w p x y)) 364 := by
    rw [bothSides,Line.rename_and,EqLogic.renIncl,EqLogic.renIncl]
    exact unpack (g:=0) (get List.mem_cons_self)
  apply (h.exE (q:=bothSides w p x y) body k (Mem.cheap b (by decide))).impI.enlarge _ (by decide)
  simp only [price,depth,K]; omega

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeEquationForward

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeEquationChoice
section


/-! # Totalising a relation before applying Collection -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Hub.CodeOwnerNames

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

open private Line.rename_comp from Hub.ClassCost
open private renameId from Hub.CodeSetBlock

/-- If a witness exists, the supplied value must witness the relation. -/
def conditional (b : HF.Formula (n+1)) := (rename Fin.succ (ex b)).imp b

private theorem forbid (b : HF.Formula (n+1)) (hb : depth b ≤ 100) :
    Pf ((ex (conditional b)).imp .bot :: Γ) ((ex b).imp .bot) 65 := by
  let goal := ex (conditional b)
  let Δ := ex b :: goal.imp .bot :: Γ
  let Λ := b :: Δ.map (rename Fin.succ)
  have h : Pf (rename Fin.succ (ex b) :: Λ) b 0 := get (.tail _ List.mem_cons_self)
  have r : Pf Λ (conditional b) 2 := by
    apply h.impI.enlarge _ le_rfl
    simp only [K,price,depth,depth_ex,depth_rename]; omega
  have c : price (ex (conditional b)) ≤ K := by
    simp only [K,price,conditional,depth,depth_ex,depth_rename]; omega
  have no : Pf Λ ((rename Fin.succ goal).imp .bot) 0 :=
    get (.tail _ (.tail _ List.mem_cons_self))
  have a : Pf Δ (ex b) 0 := get List.mem_cons_self
  have clash : Pf Λ (rename Fin.succ .bot) 15 := ap no (r.exFresh c)
  have t := a.exE (q:=.bot) clash (by simp only [K,price,depth_ex]; omega) (of_decide_eq_true rfl)
  apply t.impI.enlarge _ le_rfl
  simp only [K,price,depth,depth_ex]; omega

private theorem vacuous (b : HF.Formula (n+1)) (hb : depth b ≤ 100) (t : Fin n) :
    Pf ((ex (conditional b)).imp .bot :: Γ) (ex (conditional b)) 90 := by
  let Δ := (ex (conditional b)).imp .bot :: Γ
  let Θ := ex b :: Δ
  have a : Pf Θ (ex b) 0 := get List.mem_cons_self
  have bad := ap ((forbid (Γ:=Γ) b hb).weaken (Θ:=Θ) fun _ i => .tail _ i) a
  have c : Pf Θ (rename (atSlot t) b) 76 := by
    apply ((bad.weaken (Θ:=(rename (atSlot t) b).imp .bot :: Θ)
      fun _ i => .tail _ i).impI.classical).enlarge _ le_rfl
    simp only [price,depth,depth_rename,K]; omega
  apply Deriv.exI t
  · rw [conditional,rename,Line.rename_comp,show atSlot t ∘ Fin.succ = id from rfl,renameId]
    apply c.impI.enlarge _ le_rfl
    simp only [price,depth,depth_ex,depth_rename,K]; omega
  · simp only [price,conditional,depth_ex,depth,depth_rename,K]; omega

theorem totalise (Γ : List (HF.Formula n)) (b : HF.Formula (n+1))
    (hb : depth b ≤ 100) (t : Fin n) : Pf Γ (ex (conditional b)) 101 := by
  let Δ := (ex (conditional b)).imp .bot :: Γ
  have no : Pf Δ ((ex (conditional b)).imp .bot) 0 := get List.mem_cons_self
  apply (ap no (vacuous b hb t)).impI.classical.enlarge _ le_rfl
  simp only [K,price,conditional,depth_ex,depth,depth_rename]; omega

/-- Domain restriction and collection bounds are expressed in the
membership language. The two innermost slots are output, input. -/
def allIn (A : Fin n) (b : HF.Formula (n+1)) := HF.Formula.all (.imp (.mem 0 A.succ) b)
def forEach (A B : Fin n) (b : HF.Formula (n+2)) :=
  allIn A (ex (andF (.mem 0 B.succ.succ) b))

def cell (w : Site n) (s u : Fin n) : HF.Formula (n+2) :=
  conditional (cert (w.map (Fin.succ ∘ Fin.succ)) 0 s.succ.succ u.succ.succ 1)

def row (w : Site n) (D s u W : Fin n) : HF.Formula n := forEach D W (cell w s u)
def block (w : Site n) (D s U : Fin n) : HF.Formula n :=
  forEach D U (row (w.map (Fin.succ ∘ Fin.succ)) D.succ.succ s.succ.succ 1 0)
def table (w : Site n) (D L : Fin n) : HF.Formula n :=
  forEach w.carrier L (block (w.map (Fin.succ ∘ Fin.succ)) D.succ.succ 1 0)

def rows (w : Site n) (D s u : Fin n) :=
  ex (row (w.map Fin.succ) D.succ s.succ u.succ 0)
def blocks (w : Site n) (D s : Fin n) :=
  ex (block (w.map Fin.succ) D.succ s.succ 0)
def tables (w : Site n) (D : Fin n) :=
  ex (table (w.map Fin.succ) D.succ 0)

def collectV (w : Site n) (D s u : Fin n) :=
  (allIn D (ex (cell w s u))).imp (rows w D s u)

def collectU (w : Site n) (D s : Fin n) :=
  (allIn D (rows (w.map Fin.succ) D.succ s.succ 0)).imp (blocks w D s)

def collectS (w : Site n) (D : Fin n) :=
  (allIn w.carrier (blocks (w.map Fin.succ) D.succ 0)).imp (tables w D)

def fresh (Γ : List (HF.Formula n)) := Γ.map (rename Fin.succ)

structure Collection (Γ : List (HF.Formula n)) (w : Site n) (D : Fin n) : Prop where
  atV : Pf (fresh (fresh Γ))
    (collectV (w.map (Fin.succ ∘ Fin.succ)) D.succ.succ 1 0) 10
  atU : Pf (fresh Γ) (collectU (w.map Fin.succ) D.succ 0) 10
  atS : Pf Γ (collectS w D) 10

theorem forEachDepth (a b : Fin n) (u : HF.Formula (n+2)) :
    depth (forEach a b u) = depth u + 8 := by
  simp only [forEach,allIn,depth,depth_ex,depth_and,Nat.zero_max]

theorem cellDepth (w : Site n) (s u : Fin n) : depth (cell w s u) ≤ 73 := by
  have k := certDepth (w.map (Fin.succ ∘ Fin.succ)) 0 s.succ.succ u.succ.succ 1
  simp only [cell,conditional,depth,depth_rename,depth_ex]; omega

theorem rowDepth (w : Site n) (D s u W : Fin n) : depth (row w D s u W) ≤ 81 := by
  rw [row,forEachDepth]; exact Nat.add_le_add_right (cellDepth ..) 8

theorem blockDepth (w : Site n) (D s U : Fin n) : depth (block w D s U) ≤ 89 := by
  rw [block,forEachDepth]; exact Nat.add_le_add_right (rowDepth ..) 8

theorem tableDepth (w : Site n) (D L : Fin n) : depth (table w D L) ≤ 97 := by
  rw [table,forEachDepth]; exact Nat.add_le_add_right (blockDepth ..) 8

theorem tablesDepth (w : Site n) (D : Fin n) : depth (tables w D) ≤ 100 := by
  rw [tables,depth_ex]; exact Nat.add_le_add_right (tableDepth ..) 3

private theorem total {b : HF.Formula (n+1)} (A : Fin n)
    (h : Pf (fresh Γ) b d) (r : depth b ≤ 100) : Pf Γ (allIn A b) (d+6) := by
  apply (h.weaken (Θ:=HF.Formula.mem 0 A.succ :: fresh Γ)
    fun _ i => .tail _ i).impI.allI.enlarge _ le_rfl
  simp only [K,price,depth]; omega

theorem collect {D : Fin n} (c : Collection Γ w D) : Pf Γ (tables w D) 122 := by
  let w₁ := w.map Fin.succ
  let w₂ := w.map (Fin.succ ∘ Fin.succ)
  have a : Pf (fresh (fresh (fresh Γ))) (ex (cell w₂ 1 0)) 101 :=
    totalise _ _ ((certDepth ..).trans (by decide)) 0
  have ra : depth (ex (cell w₂ 1 0)) ≤ 100 := by
    rw [depth_ex]; exact (Nat.add_le_add_right (cellDepth ..) 3).trans (by decide)
  have b : Pf (fresh (fresh Γ)) (rows w₂ D.succ.succ 1 0) 108 :=
    ap c.atV (total D.succ.succ a ra)
  have rb : depth (rows w₂ D.succ.succ 1 0) ≤ 100 := by
    rw [rows,depth_ex]; exact (Nat.add_le_add_right (rowDepth ..) 3).trans (by decide)
  have t : Pf (fresh Γ) (blocks w₁ D.succ 0) 115 := ap c.atU (total D.succ b rb)
  have rt : depth (blocks w₁ D.succ 0) ≤ 100 := by
    rw [blocks,depth_ex]; exact (Nat.add_le_add_right (blockDepth ..) 3).trans (by decide)
  exact ap c.atS (total w.carrier t rt)

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeEquationChoice

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeEquationLookup
section


/-! # Reading a certificate from three nested collections -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Hub.CodeOwnerNames

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

open private Line.rename_ex Line.rename_and from Hub.ClassCost
variable {s u v D L H : Fin n}

private theorem choose {a b i : Fin n} {r : HF.Formula (n+2)} {q : HF.Formula n}
    (h : Pf Γ (forEach a b r) d) (hi : Pf Γ (.mem i a) d)
    (hr : depth (forEach a b r) ≤ 100) (hq : depth q ≤ 100)
    (next : ∀ {Ξ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Ξ →
      Pf Ξ (.mem 0 b.succ) 24 →
      Pf Ξ (rename (Fin.cases 0 (Fin.succ ∘ atSlot i)) r) 24 →
      Pf Ξ (rename Fin.succ q) e) :
    Pf Γ q (max (d+3) e + 48) := by
  have s := Mem.cap hr (by decide)
  have spec := (h.allE i).enlarge (max_le le_rfl s) le_rfl
  rw [rename,Line.rename_ex,Line.rename_and] at spec
  let u := andF (.mem 0 b.succ) (rename (Fin.cases 0 (Fin.succ ∘ atSlot i)) r)
  have bdy : Pf Γ (ex u) (d+3) := pad (ap spec hi) (by omega)
  have room : price (ex u) + 64 ≤ K := by
    rw [forEachDepth] at hr
    simp only [K,price,u,depth_ex,depth_and,depth_rename,depth]; omega
  have a' : Pf (bind Γ u) u 0 := get List.mem_cons_self
  have cap : price u ≤ K := by simp only [price,depth_ex] at room ⊢; omega
  exact bdy.exE (next liftBind (a'.left cap) (a'.right cap)) room (Mem.cheap hq (by decide))

/-- An entry of a good graph in the filtered double union survives
in the new graph. This condition concerns arbitrary triples. -/
def Retain (Γ : List (HF.Formula n)) (w : Site n) (L H : Fin n) : Prop :=
  ∀ {m : Nat} {Ξ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Ξ → ∀ U W g s u v,
    Pf Ξ (.mem U (f L)) 24 → Pf Ξ (.mem W U) 24 → Pf Ξ (.mem g W) 24 →
    Pf Ξ (good (w.map f) g) 1024 → Pf Ξ (tripleF g s u v) 1024 →
    Pf Ξ (tripleF (f H) s u v) (2^230)

theorem Retain.map (h : Retain Γ w L H) (i : Force.extend f Γ Δ) :
    Retain Δ (w.map f) (f L) (f H) := fun j => h (Force.comp i j)

theorem keepTable (i : Force.extend f Γ Δ) (h : Pf Γ (table w D L) d) :
    Pf Δ (table (w.map f) (f D) (f L)) d := carry i h

private theorem readCell {W U : Fin n} (h : Retain Γ w L H)
    (r : Pf Γ (row w D s u W) 24)
    (a : Pf Γ (.mem U L) 24) (b : Pf Γ (.mem W U) 24)
    (j : Pf Γ (.mem v D) 512) (e : Pf Γ (eqAt w s u v) 512) :
    Pf Γ (tripleF H s u v) (2^230+48) := by
  apply pad (choose (e:=2^230) (q:=tripleF H s u v)
    (pad r (by decide : 24 ≤ 512)) j ((rowDepth ..).trans (by decide))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Ξ i t c
  have k : Pf Ξ ((eqAt (w.map Fin.succ) s.succ u.succ v.succ).imp
      (cert (w.map Fin.succ) 0 s.succ u.succ v.succ)) 24 := c
  have g := ap k (EqLogic.carryEq i e)
  have cap := Mem.cap (certDepth (w.map Fin.succ) 0 s.succ u.succ v.succ) (by decide)
  exact h i U.succ W.succ 0 s.succ u.succ v.succ (carry i a) (carry i b) t
    (pad (g.left cap) (by decide)) (pad (g.right cap) (by decide))

private theorem readRow {U : Fin n} (h : Retain Γ w L H)
    (r : Pf Γ (block w D s U) 24) (a : Pf Γ (.mem U L) 24)
    (i : Pf Γ (.mem u D) 512) (j : Pf Γ (.mem v D) 512)
    (e : Pf Γ (eqAt w s u v) 512) : Pf Γ (tripleF H s u v) (2^230+96) := by
  apply pad (choose (e:=2^230+48) (q:=tripleF H s u v)
    (pad r (by decide : 24 ≤ 512)) i ((blockDepth ..).trans (by decide))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Ξ f t c
  exact readCell (D:=D.succ) (s:=s.succ) (u:=u.succ) (v:=v.succ) (h.map f) c
    (U:=U.succ) (W:=0) (carry f a) t (carry f j) (EqLogic.carryEq f e)

set_option maxHeartbeats 520000 in
theorem lookup (h : Retain Γ w L H) (r : Pf Γ (table w D L) 512)
    (k : Pf Γ (valid w s) 512) (i : Pf Γ (.mem u D) 512) (j : Pf Γ (.mem v D) 512)
    (e : Pf Γ (eqAt w s u v) 512) : Pf Γ (tripleF H s u v) (2^230+144) := by
  apply pad (choose (e:=2^230+96) (q:=tripleF H s u v)
    r k ((tableDepth ..).trans (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro Ξ f t c
  exact readRow (D:=D.succ) (s:=s.succ) (u:=u.succ) (v:=v.succ) (h.map f) c
    (U:=0) t (carry f i) (carry f j) (EqLogic.carryEq f e)

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeEquationLookup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeEquationReverse
section


/-! # Building the reverse equality implication from a bounded family of graphs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Hub.CodeOwnerNames

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

variable {s u v a b D L H : Fin n}

def bounded (w : Site n) (D x : Fin n) :=
  HF.Formula.all (.all (.imp (leftChild w x) (.mem 0 D.succ.succ)))

def bounds (w : Site n) (D x y : Fin n) := andF (bounded w D x) (bounded w D y)

def domain (w : Site n) (x y : Fin n) :=
  ex (bounds (w.map Fin.succ) 0 x.succ y.succ)

theorem boundedDepth (w : Site n) (D x : Fin n) : depth (bounded w D x) ≤ 89 := by
  have a := EqLogic.activeDepth (w.map (Fin.succ ∘ Fin.succ)) 1 0 x.succ.succ
  exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (max_le a (Nat.zero_le _))))

theorem boundsDepth (w : Site n) (D x y : Fin n) : depth (bounds w D x y) ≤ 92 := by
  have a := boundedDepth w D x
  have b := boundedDepth w D y
  rw [bounds,depth_and]; omega

theorem child (t : Pf Γ (bounded w D x) 24) (act : Pf Γ (EqLogic.active w s u x) 0) :
    Pf Γ (.mem u D) 512 := by
  have a := boundedDepth w D x
  have h : Pf Γ ((EqLogic.active w s u x).imp (.mem u D)) 28 := by
    apply ((t.allE s).allE u).enlarge _ le_rfl
    simp only [bounded,K,price,depth,depth_rename,rename] at a ⊢; omega
  exact pad (ap h act) (by decide)

theorem uncurry (h : Pf Γ (included w p x y) 24) : Pf Γ (direct w p x y) 40 := by
  have r := Mem.cap (EqLogic.inclDepth w p x y) (by decide)
  have k := Mem.cap (directDepth w p x y) (by decide)
  rw [directShape] at k ⊢
  let Λ := bind Γ (first w p)
  have v : Pf Λ (first w p) 0 := get List.mem_cons_self
  have f := (h.fresh.enlarge (max_le le_rfl r) le_rfl).weaken (Θ:=Λ) fun _ i => .tail _ i
  have c : price (first w p) ≤ K := of_decide_eq_true rfl
  have b := ap (ap f (v.left c)) (v.right c)
  apply b.impI.allI.enlarge _ (by decide)
  simp only [price,depth] at k ⊢; omega

private theorem grant (keep : Retain Γ w L H) (tableAt : Pf Γ (table w D L) 512)
    (left : Pf Γ (bounded w D x) 24) (right : Pf Γ (bounded w D y) 24) (p : Fin n) :
    Step Γ (direct w p x y) (side w H p x y) (2^230+144+264) := by
  apply mapLine
  intro _ _
  let Λ := eqAt (w.map shift) 1 3 0 :: inner Γ w p x y
  let w' := w.map shift
  have i : Force.extend shift Γ Λ := fun _ hu => .tail _ (intoInner Γ w p x y _ hu)
  have lx : Pf Λ (EqLogic.active w' 4 3 (shift x)) 0 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have ry : Pf Λ (EqLogic.active w' 1 0 (shift y)) 0 := get (.tail _ List.mem_cons_self)
  have low : Pf Λ (Mem.link w' 1 2) 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have a : Pf Λ (bounded w' (shift D) (shift x)) 24 := carry i left
  have b : Pf Λ (bounded w' (shift D) (shift y)) 24 := carry i right
  have validAt := low.left (Mem.cap (Mem.linkDepth ..) (by decide))
  exact lookup (keep.map i) (keepTable i tableAt) (pad validAt (by decide))
    (child a lx) (child b ry) (get List.mem_cons_self)

theorem rootSides (keep : Retain Γ w L H) (tableAt : Pf Γ (table w D L) 512)
    (domainAt : Pf Γ (bounds w D x y) 0) (both : Pf Γ (bothSides w p x y) 0) :
    Pf Γ (sides w H p x y) (2^231) := by
  have cap := Mem.cap (boundsDepth w D x y) (by decide)
  have room := Mem.cap (bothDepth w p x y) (by decide)
  have l := grant keep tableAt (domainAt.left cap) (domainAt.right cap) p
  have r := grant keep tableAt (domainAt.right cap) (domainAt.left cap) p
  have a := useStep l (uncurry (both.left room))
    ((directDepth ..).trans (by decide)) ((sideDepth ..).trans (by decide))
  have b := useStep r (uncurry (both.right room))
    ((directDepth ..).trans (by decide)) ((sideDepth ..).trans (by decide))
  exact pad (a.andI b (Mem.cap (sidesDepth ..) (by decide))) (by decide)

private theorem inherited (keep : Retain Γ w L H) {U W : Fin n}
    (a : Pf Γ (.mem U L) 24) (b : Pf Γ (.mem W U) 24)
    (c : Pf Γ (.mem g W) 24) (h : Pf Γ (good w g) 1024) (p x y : Fin n) :
    Step Γ (side w g p x y) (side w H p x y) (2^230+264) := by
  apply mapLine
  intro _ _
  let Λ := tripleF (shift g) 1 3 0 :: inner Γ w p x y
  have i : Force.extend shift Γ Λ := fun _ hu => .tail _ (intoInner Γ w p x y _ hu)
  exact keep i (shift U) (shift W) (shift g) 1 3 0 (carry i a) (carry i b) (carry i c)
    (carryGood i h) (get List.mem_cons_self)

theorem oldSides (keep : Retain Γ w L H) {U W : Fin n}
    (a : Pf Γ (.mem U L) 24) (b : Pf Γ (.mem W U) 24)
    (c : Pf Γ (.mem g W) 24) (h : Pf Γ (good w g) 1024)
    (old : Pf Γ (tripleF g p x y) 1024) : Pf Γ (sides w H p x y) (2^231) := by
  have s := applyGood h old
  have cap := Mem.cap (sidesDepth w g p x y) (by decide)
  have l := useStep (inherited keep a b c h p x y) (s.left cap)
    ((sideDepth ..).trans (by decide)) ((sideDepth ..).trans (by decide))
  have r := useStep (inherited keep a b c h p y x) (s.right cap)
    ((sideDepth ..).trans (by decide)) ((sideDepth ..).trans (by decide))
  exact pad (l.andI r (Mem.cap (sidesDepth ..) (by decide))) (by decide)

/-- Instantiate the displayed slots t,a,b of a test on decoded triples. -/
def test (Q : HF.Formula (n+3)) (f : Fin n → Fin m) (t a b : Fin m) :=
  rename (Fin.cases b (Fin.cases a (Fin.cases t f))) Q

def every (H : Fin n) (Q : HF.Formula (n+3)) :=
  HF.Formula.all (.all (.all (.imp (tripleF H.succ.succ.succ 2 1 0) Q)))

/-- The two cases are independent of the forcing clauses of the test. -/
def Cases (Γ : List (HF.Formula n)) (w : Site n) (L H p x y : Fin n) : Prop :=
  ∀ (Q : HF.Formula (n+3)), depth Q ≤ 100 →
  Pf Γ (test Q id p x y) (2^231) →
  (∀ {m : Nat} {Ξ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Ξ → ∀ U W g t a b,
    Pf Ξ (.mem U (f L)) 24 → Pf Ξ (.mem W U) 24 → Pf Ξ (.mem g W) 24 →
    Pf Ξ (good (w.map f) g) 1024 → Pf Ξ (tripleF g t a b) 1024 →
    Pf Ξ (test Q f t a b) (2^231)) → Pf Γ (every H Q) (2^232)

structure Graph (Γ : List (HF.Formula n)) (w : Site n) (L H p x y : Fin n) : Prop where
  root : Pf Γ (tripleF H p x y) (2^232)
  retain : Retain Γ w L H
  cases : ∀ {m : Nat} {Ξ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Ξ → Cases Ξ (w.map f) (f L) (f H) (f p) (f x) (f y)

theorem certifyGraph (g : Graph Γ w L H p x y)
    (tableAt : Pf Γ (table w D L) 512) (domainAt : Pf Γ (bounds w D x y) 0)
    (both : Pf Γ (bothSides w p x y) 0) : Pf Γ (eqAt w p x y) (2^232+36) := by
  let up : Fin n → Fin (n+3) := fun i => i.succ.succ.succ
  let Q := sides (w.map up) (up H) 2 1 0
  have h : Pf Γ (good w H) (2^232) := by
    apply g.cases (EqLogic.keep (Γ:=Γ) (Δ:=Γ) fun _ h => h) Q ((sidesDepth ..).trans (by decide))
    · exact rootSides g.retain tableAt domainAt both
    · intro m Ξ f j U W g' t a b i k l valid old
      exact oldSides (Retain.map g.retain j) i k l valid old
  exact certify h g.root

/-- Construct the union of the good graphs and adjoin one entry.
The input family L may be arbitrary. -/
def Adjoin (Γ : List (HF.Formula n)) (w : Site n) (L p x y : Fin n) : Prop :=
  ∀ (q : HF.Formula n), depth q ≤ 100 →
  (∀ {m : Nat} {Ξ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Ξ → ∀ H, Graph Ξ (w.map f) (f L) H (f p) (f x) (f y) →
    Pf Ξ (rename f q) (2^233)) → Pf Γ q (2^234)

def backwards (w : Site n) (p x y : Fin n) := (bothSides w p x y).imp (eqAt w p x y)

theorem backDepth (w : Site n) (p x y : Fin n) : depth (backwards w p x y) ≤ 95 :=
  Nat.succ_le_succ (max_le (bothDepth ..) ((EqLogic.eqDepth ..).trans (by decide)))

open private Line.rename_and from Hub.ClassCost
theorem renBack (f : Fin n → Fin m) :
    rename f (backwards w p x y) = backwards (w.map f) (f p) (f x) (f y) := by
  rw [backwards,rename,EqLogic.renEq,bothSides,Line.rename_and,EqLogic.renIncl,EqLogic.renIncl]
  rfl

/-- The graph can be made before using either inclusion. -/
theorem withTable (join : Adjoin Γ w L p x y)
    (tableAt : Pf Γ (table w D L) 512) (domainAt : Pf Γ (bounds w D x y) 0) :
    Pf Γ (backwards w p x y) (2^234) := by
  apply join _ ((backDepth ..).trans (by decide))
  intro m Ξ f i H g
  rw [renBack]
  let w' := w.map f
  let Θ := bothSides w' (f p) (f x) (f y) :: Ξ
  have j : Force.extend id Ξ Θ := EqLogic.keep fun _ h => .tail _ h
  have raised : Graph Θ w' (f L) H (f p) (f x) (f y) :=
    ⟨g.root.weaken (fun _ h => .tail _ h),Retain.map g.retain j,fun k => g.cases (Force.comp j k)⟩
  have b : Pf Θ (bounds w' (f D) (f x) (f y)) 0 := carry (Force.comp i j) domainAt
  have kj := Force.comp i j
  have kq := keepTable kj tableAt
  have k := certifyGraph raised kq b (get List.mem_cons_self)
  apply k.impI.enlarge _ (by decide)
  exact max_le le_rfl (Mem.cap (backDepth ..) (by decide))

def withDomain (Γ : List (HF.Formula n)) (w : Site n) (x y : Fin n) :=
  bind Γ (bounds (w.map Fin.succ) 0 x.succ y.succ)
def withFamily (Γ : List (HF.Formula n)) (w : Site n) (x y : Fin n) :=
  bind (withDomain Γ w x y) (table (w.map (Fin.succ ∘ Fin.succ)) 1 0)

theorem reverse (bound : Pf Γ (domain w x y) (2^234))
    (c : Collection (withDomain Γ w x y) (w.map Fin.succ) 0)
    (add : Adjoin (withFamily Γ w x y) (w.map (Fin.succ ∘ Fin.succ)) 0
      p.succ.succ x.succ.succ y.succ.succ) :
    Pf Γ (backwards w p x y) (2^234+96) := by
  let w' := w.map Fin.succ
  have s := collect c
  have r := Mem.cheap (backDepth w p x y) (by decide)
  have k : price (domain w x y) + 64 ≤ K := by
    have a := boundsDepth w' 0 x.succ y.succ
    rw [domain,price,depth_ex]; unfold w' at a; unfold K; omega
  refine bound.exE (e:=2^234+48) ?_ k r
  rw [renBack]
  refine (s.exE (e:=2^234) (q:=backwards w' p.succ x.succ y.succ) ?_
    (Mem.cheap (tablesDepth ..) (by decide)) (Mem.cheap (backDepth ..) (by decide))).enlarge
    le_rfl (by decide)
  rw [renBack]
  exact withTable (D:=1) add (get List.mem_cons_self)
    (get (.tail _ List.mem_cons_self))

structure Construction (Ω : List (HF.Formula 1)) : Prop where
  boundedChildren : Pf (context Ω) (domain site 2 3) (2^234)
  collection : Collection (withDomain (context Ω) site 2 3) (site.map Fin.succ) 0
  adjoin : Adjoin (withFamily (context Ω) site 2 3) (site.map (Fin.succ ∘ Fin.succ))
    0 2 4 5

theorem ofConstruction {Ω : List (HF.Formula 1)} (h : Construction Ω) : EqLaw Ω := by
  have a := forward (context Ω) site 0 2 3
  have b := reverse (p:=0) h.boundedChildren h.collection h.adjoin
  have k := EqLogic.eqDepth site 0 2 3
  have l := bothDepth site 0 2 3
  have tst := a.andI b (by
    simp only [price,depth_and,backwards,depth,K]; omega)
  apply (tst.weaken (Θ:=valid site 0 :: context Ω) fun _ i => .tail _ i).impI.enlarge _ (by decide)
  simp only [price,depth_and,backwards,depth,K,valid]; omega

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeEquationReverse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
section


/-! # Regularity from the sixth stage of the order witness -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open GraphKit
open GraphKit.Orders (regular regularF)
open private Link.height_depth from Hub.CodeSearchSite

theorem regularDepth : depth regular ≤ 200 := by
  have q := Orders.dep_coord (0 : Fin 1)
  rw [Orders.coordinateF,depth_rename,depth_and] at q
  omega

theorem lastDepth : depth Link.lastHeight ≤ 710 := Link.height_depth

private structure Given (Γ : List (HF.Formula n)) (p : HF.Formula n) (d : Nat) : Prop where
  pf : Pf Γ p d
  size : depth p ≤ 710

private theorem space (r : depth p ≤ 710) : price p + 64 ≤ K :=
  (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 r) 24) 64).trans
    (by decide)

private theorem Given.left (a : Given Γ (andF p q) d) : Given Γ p (d+24) := by
  have r := a.size
  refine ⟨a.pf.left ((Nat.le_add_right _ 64).trans (space r)),?_⟩
  rw [depth_and] at r
  omega

private theorem Given.right (a : Given Γ (andF p q) d) : Given Γ q (d+24) := by
  have r := a.size
  refine ⟨a.pf.right ((Nat.le_add_right _ 64).trans (space r)),?_⟩
  rw [depth_and] at r
  omega

private theorem Given.split {P Q : HF.Formula m} {f : Fin m → Fin n}
    (a : Given Γ (rename f (andF P Q)) d) :
    Given Γ (andF (rename f P) (rename f Q)) d := by
  rw [Line.rename_and] at a
  exact a

private theorem sixth {laws : HF.Formula 1} {f : Fin 8 → Fin n}
    (a : Given Γ (rename f (Premise.data Orders.both laws)) d) :
    Pf Γ (regularF (f 6)) (d+192) := by
  have st := a.split.left
  have last := st.split.right.split.right.split.right.split.right.split.right
  rw [Premise.atIndex,Line.rename_comp] at last
  exact last.split.right.split.left.pf

private def Extract (p : HF.Formula n) (x : Fin n) (d : Nat) :=
  ∀ {Δ : List (HF.Formula n)}, EqEnv Δ → Given Δ p 0 → Pf Δ (regularF x) d

private theorem start {laws : HF.Formula 1} :
    Extract (andF (.eq (6 : Fin 9) 8)
      (rename Fin.castSucc (Premise.data Orders.both laws))) 8 4096 := by
  intro Δ a u
  have f := a.substitute regular (regularDepth.trans (by decide))
    (fun _ => 6) (fun _ => 8) (d:=24) (fun _ => u.left.pf)
  have g := pad f (Nat.add_le_add_left (Nat.mul_le_mul_left 12 regularDepth) (24+69))
  exact pad (ap g (sixth u.right)) (by decide)

private theorem openOne {P : HF.Formula (n+1)} (a : Extract P x.succ d) :
    Extract (ex P) x (d+48) := by
  intro Δ h u
  have r := u.size
  rw [depth_ex] at r
  have v : Given (P :: Δ.map (rename Fin.succ)) P 0 :=
    ⟨get List.mem_cons_self,(Nat.le_add_right _ 3).trans r⟩
  have t := a (h.next P) v
  have e : depth (regularF x) ≤ 710 := by
    rw [regularF,depth_rename]
    exact regularDepth.trans (by decide)
  have b : Pf (P :: Δ.map (rename Fin.succ)) (rename Fin.succ (regularF x)) d := by
    rw [regularF,Line.rename_comp]
    exact t
  exact pad (u.pf.exE (q:=regularF x) b (space u.size) (space e)) (by omega)

private theorem extract : Extract Link.lastHeight 0 4480 :=
  openOne (openOne (openOne (openOne (openOne (openOne (openOne (openOne start)))))))

private def theory : List (HF.Formula 1) :=
  [closed 1 eqRefl, closed 1 eqSymm, closed 1 eqTrans, closed 1 eqMem]

private theorem resultFrom (a : HF.Formula 1) (r : depth a ≤ 710)
    (u : Extract a 0 4480) : Pf theory (a.imp (regularF 0)) 4482 := by
  have h : EqEnv theory :=
    ⟨.head _,.tail _ (.head _),.tail _ (.tail _ (.head _)),.tail _ (.tail _ (.tail _ (.head _)))⟩
  have b : Pf (a :: theory) (regularF 0) 4480 :=
    u (h.push a) ⟨get List.mem_cons_self,r⟩
  apply b.impI.enlarge (max_le le_rfl ?_) le_rfl
  have h₂ := regularDepth
  simp only [price,depth,regularF,depth_rename,K]
  omega

theorem EqEnv.lastRegular (h : EqEnv Γ) (s : Fin n) :
    Pf Γ ((atHeight s).imp (regularF s)) 4482 := by
  have a : Force.extend (fun _ => s) theory Γ := by
    intro u hu
    simp only [theory,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact h.r
    · exact h.s
    · exact h.t
    · exact h.m
  have t := Force.carry a (resultFrom Link.lastHeight lastDepth extract)
  rw [rename,regularF,Line.rename_comp] at t
  exact t

end Q5Bounds.Frontend.SetProof.Order
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeOrderCompose
section



/-! # Composing comparisons from histories of a single regular stage -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.StageTest (historyTemplate)
open GraphKit.Orders (regularF stepF)
open private Order.step from Hub.CodeSetOrderSyntax

variable {s i g f k : Fin n}

def history (g s : Fin n) := historyTemplate stepF g s

def record (g s x y : Fin n) := andF (history g s) (stepF g s x y)

def witness (s x y : Fin n) : HF.Formula (n+1) := record 0 s.succ x.succ y.succ

theorem renameStep (σ : Fin n → Fin m) (g s x y : Fin n) :
    rename σ (stepF g s x y) = stepF (σ g) (σ s) (σ x) (σ y) := Order.step σ g s x y

theorem renameHistory (σ : Fin n → Fin m) (g s : Fin n) :
    rename σ (history g s) = history (σ g) (σ s) := by
  simp only [history,historyTemplate,Line.rename_and,rename,renameStep]
  rfl

theorem renameRecord (σ : Fin n → Fin m) (g s x y : Fin n) :
    rename σ (record g s x y) = record (σ g) (σ s) (σ x) (σ y) := by
  rw [record,Line.rename_and,renameStep,renameHistory]
  rfl

private theorem recordFits (g s x y : Fin n) : price (record g s x y) ≤ K := by
  have r : depth (ex (witness s x y)) ≤ 380 := dep_relation s x y
  rw [depth_ex] at r
  have e : rename (atSlot g) (witness s x y) = record g s x y :=
    renameRecord (atSlot g) 0 s.succ x.succ y.succ
  apply fits
  rw [← e,depth_rename]
  omega

theorem introduce (a : Pf Γ (record g s x y) d) : Pf Γ (relationF s x y) (d+12) := by
  change Pf Γ (ex (witness s x y)) _
  refine Deriv.exI g ?_ (fits ((dep_relation s x y).trans (by decide)))
  rw [witness,renameRecord]
  exact a

/-- Both open deductions have independent set variables in slots 0 to 4.
Slot 5 carries the input from the background. -/
structure Steps (Ω : List (HF.Formula 1)) : Prop where
  changeHistory : Pf (base 5 Ω) ((regularF 0).imp ((history 1 0).imp
    ((history 2 0).imp ((stepF 2 0 3 4).imp (stepF 1 0 3 4))))) (2^225)
  compose : Pf (base 5 Ω) ((regularF 0).imp ((history 1 0).imp ((stepF 1 0 2 3).imp
    ((stepF 1 0 3 3).imp ((stepF 1 0 3 4).imp (stepF 1 0 2 4)))))) (2^225)

private structure Here (Ω : List (HF.Formula 1)) (Γ : List (HF.Formula n)) (i s : Fin n) :
    Prop where
  inputs : Inputs Ω Γ i
  regular : Pf Γ (regularF s) 4483

private theorem Here.next (a : Here Ω Γ i s) (p : HF.Formula (n+1)) :
    Here Ω (p :: Γ.map (rename Fin.succ)) i.succ s.succ := by
  have u := Force.carry (added p Γ) a.regular
  rw [regularF,Line.rename_comp] at u
  exact ⟨a.inputs.next p,u⟩

private theorem changeAt (l : Steps Ω) (a : Here Ω Γ i s)
    (b : Pf Γ (history g s) 24) (c : Pf Γ (record f s x y) 0) :
    Pf Γ (stepF g s x y) (2^225+4) := by
  let σ : Fin 6 → Fin n := Fin.cases s (Fin.cases g (Fin.cases f
    (Fin.cases x (Fin.cases y (fun _ => i)))))
  have t := Force.carry (a.inputs.fill σ rfl) l.changeHistory
  simp only [rename,regularF,Line.rename_comp,renameHistory,renameStep] at t
  have q := recordFits f s x y
  exact ap (ap (ap (ap t a.regular) b) (c.left q)) (c.right q)

private theorem combineAt (l : Steps Ω) (a : Here Ω Γ i s)
    (u : Pf Γ (record g s x y) 0) (v : Pf Γ (record f s y y) 0)
    (w : Pf Γ (record k s y z) 0) : Pf Γ (relationF s x z) (2^225+42) := by
  let σ : Fin 6 → Fin n := Fin.cases s (Fin.cases g (Fin.cases x
    (Fin.cases y (Fin.cases z (fun _ => i)))))
  have t := Force.carry (a.inputs.fill σ rfl) l.compose
  simp only [rename,regularF,Line.rename_comp,renameHistory,renameStep] at t
  have h := u.left (recordFits g s x y)
  have q := u.right (recordFits g s x y)
  have b := ap (ap (ap t a.regular) h) q
  have j := ap (ap b (changeAt l a h v)) (changeAt l a h w)
  exact introduce (h.andI j (recordFits g s x z))

private theorem eliminate (h : Pf Γ (relationF s x y) 0)
    (t : Pf (witness s x y :: Γ.map (rename Fin.succ))
      (relationF s.succ u.succ v.succ) d) : Pf Γ (relationF s u v) (d+48) := by
  change Pf Γ (ex (witness s x y)) 0 at h
  refine pad (h.exE (q:=relationF s u v) (e:=d) ?_
    (room ((dep_relation s x y).trans (by decide)))
    (room ((dep_relation s u v).trans (by decide)))) (by omega)
  rw [renameRelation]
  exact t

private theorem recordNext (a : Pf Γ (record g s x y) 0) (P : HF.Formula (n+1)) :
    Pf (P :: Γ.map (rename Fin.succ)) (record g.succ s.succ x.succ y.succ) 0 := by
  have t := Force.carry (added P Γ) a
  rw [renameRecord] at t
  exact t

private theorem relationNext (a : Pf Γ (relationF s x y) 0) (P : HF.Formula (n+1)) :
    Pf (P :: Γ.map (rename Fin.succ)) (relationF s.succ x.succ y.succ) 0 := by
  have t := Force.carry (added P Γ) a
  rw [renameRelation] at t
  exact t

private theorem third (l : Steps Ω) (a : Here Ω Γ i s)
    (u : Pf Γ (record g s x y) 0) (v : Pf Γ (record f s y y) 0)
    (w : Pf Γ (relationF s y z) 0) : Pf Γ (relationF s x z) (2^225+90) := by
  let P := witness s y z
  have h : Pf (P :: Γ.map (rename Fin.succ)) (record 0 s.succ y.succ z.succ) 0 :=
    get List.mem_cons_self
  exact eliminate w (combineAt l (a.next P) (recordNext u P) (recordNext v P) h)

private theorem second (l : Steps Ω) (a : Here Ω Γ i s)
    (u : Pf Γ (record g s x y) 0) (v : Pf Γ (relationF s y y) 0)
    (w : Pf Γ (relationF s y z) 0) : Pf Γ (relationF s x z) (2^225+138) := by
  let P := witness s y y
  have h : Pf (P :: Γ.map (rename Fin.succ)) (record 0 s.succ y.succ y.succ) 0 :=
    get List.mem_cons_self
  exact eliminate v (third l (a.next P) (recordNext u P) h (relationNext w P))

theorem Steps.chain (l : Steps Ω) (a : Inputs Ω Γ i) (b : Pf Γ (regularF s) 4483)
    (u : Pf Γ (relationF s x y) 0) (v : Pf Γ (relationF s y y) 0)
    (w : Pf Γ (relationF s y z) 0) : Pf Γ (relationF s x z) (2^225+186) := by
  let P := witness s x y
  have h : Pf (P :: Γ.map (rename Fin.succ)) (record 0 s.succ x.succ y.succ) 0 :=
    get List.mem_cons_self
  have r : Here Ω Γ i s := ⟨a,b⟩
  exact eliminate u (second l (r.next P) h (relationNext v P) (relationNext w P))

private theorem discharge {a b c d e : HF.Formula n}
    (p : Pf (d :: c :: b :: a :: Γ) e (2^225+186))
    (ra : depth a ≤ 710) (rb : depth b ≤ 380) (rc : depth c ≤ 380)
    (rd : depth d ≤ 380) (re : depth e ≤ 380) :
    Pf Γ (a.imp (b.imp (c.imp (d.imp e)))) (2^225+194) := by
  apply p.impI.impI.impI.impI.enlarge _ le_rfl
  simp only [K,price,depth]
  omega

theorem Steps.composeBound (h : Steps Ω) (a : Equality Ω) :
    Pf (base 4 Ω) ((atHeight 0).imp ((relationF 0 1 2).imp
      ((relationF 0 2 2).imp ((relationF 0 2 3).imp (relationF 0 1 3))))) (2^225+194) := by
  let D := relationF (0 : Fin 5) 2 3
  let C := relationF (0 : Fin 5) 2 2
  let B := relationF (0 : Fin 5) 1 2
  let A := atHeight (0 : Fin 5)
  let Δ := D :: C :: B :: A :: base 4 Ω
  have e : EqEnv Δ := ((((a.atBase 4).push A).push B).push C).push D
  have i : Inputs Ω (base 4 Ω) 4 := fun _ m => List.mem_map_of_mem m
  have j : Inputs Ω Δ 4 := (((i.push A).push B).push C).push D
  have r : Pf Δ (regularF 0) 4483 :=
    ap (e.lastRegular 0) (get (d:=0) (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have t := h.chain (x:=1) (y:=2) (z:=3) j r
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have bound : depth A ≤ 710 := by
    unfold A atHeight
    rw [depth_rename]
    exact lastDepth
  exact discharge t bound (dep_relation ..) (dep_relation ..) (dep_relation ..) (dep_relation ..)

theorem Steps.composition (h : Steps Ω) (a : Equality Ω) : Composition Ω :=
  pad (h.composeBound a) (by decide)

theorem Steps.rules (h : Steps Ω) (a : Equality Ω) : Rules Ω :=
  Order.rules a (h.composition a)

end Q5Bounds.Frontend.SetProof.Order
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeOrderCompose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePrepared
section


/-! # Ground extraction of the prepared verifier row

The initial condition is chosen together with a site and its checked
input. The six other names are quantified inside the forcing test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Line.Ground (premise readout)
open Force
open private Line.rename_comp from Hub.ClassCost

open private Line.Ground.depth_bound from Hub.ClassCost
open private Search.orderDepth from Hub.CodeRowTheory

variable {n d : Nat} {Γ : List (HF.Formula n)} {w : Site n} {x z p : Fin n}
    {Ω : List (HF.Formula 1)}

def location : Site 6 := ⟨1,2,3⟩

def seed : HF.Formula 6 :=
  andF (siteAt location) <| andF (inputAt 4 5) <| andF (valid location 0) <|
  andF (named location 4) (tr location 0 (fun _ => 4) success)

def initial := telescope 1 5 seed

private theorem siteDepth (w : Site n) : depth (siteAt w) ≤ 760 :=
  (depth_rename _ _).le.trans Search.orderDepth

private theorem seedDepth : depth seed ≤ 2^253 := by
  have h : depth (tr location 0 (fun _ => 4) success) ≤ 86+4*depth success :=
    Line.Ground.depth_bound ..
  have a := siteDepth location
  have b : depth (inputAt (4 : Fin 6) 5) ≤ 430 :=
    (depth_rename _ _).le.trans GraphKit.Checks.small
  have c : depth (valid location 0) ≤ 1 := by decide
  have e : depth (named location 4) ≤ 1 := by decide
  have sm := successDepth
  unfold B at sm
  rw [seed,depth_and,depth_and,depth_and,depth_and]
  omega

private theorem fivePrice {u : HF.Formula 6} (a : depth u ≤ 2^253) :
    price (telescope 1 5 u)+64 ≤ K := by
  rw [price,telescopeDepth]
  unfold K
  omega

theorem initialPrice : price (telescope 1 5 seed)+64 ≤ K := fivePrice (u:=seed) seedDepth

private theorem rankRename {u : HF.Formula 1} (z : Fin n)
    (sm : price u+128 ≤ K) : price (rename (fun _ => z) u)+128 ≤ K := by
  rwa [price,depth_rename]

private theorem goalPrice (z : Fin n) : price (goal z)+128 ≤ K :=
  rankRename z Prepare.blockPrice

private theorem raa {u : HF.Formula n} (h : Pf (N u :: Γ) .bot d)
    (sm : price u+128 ≤ K) : Pf Γ u (d+10) := by
  apply h.impI.classical.enlarge _ le_rfl
  simp only [price,depth] at sm ⊢
  omega

private theorem weaken {u : HF.Formula n} (v : HF.Formula n) (h : Pf Γ u d) :
    Pf (v :: Γ) u d := h.weaken (fun _ t => .tail _ t)

/-- The denial forces the forbidden universal at the initial condition.
Reflexivity is the only comparison needed to apply its forced negation. -/
theorem extract (laws : Force.Laws (N (goal z) :: Γ) w)
    (site : Pf Γ (siteAt w) T) (check : Pf Γ (inputAt x z) T)
    (v : Pf Γ (valid w p) T) (live : Pf Γ (named w x) T)
    (yes : Pf Γ (tr w p (fun _ => x) success) T) :
    Pf Γ (goal z) (descent+372) := by
  have b : Denial (N (goal z) :: Γ) w z (r:=0) (fun _ => x) :=
    ⟨laws,weaken _ site,weaken _ check,fun _ => weaken _ live,get List.mem_cons_self⟩
  have u := deny b p
  have vp := weaken (N (goal z)) v
  have eq := Force.self laws vp
  have bad := Force.mp (a:=noneAtRoot) (b:=.bot)
    (successDepth.trans (Nat.le_add_right _ 4)) (weaken (N (goal z)) yes)
    (pad vp (by decide : T ≤ descent+357)) (pad eq (by decide)) u
  exact pad (raa bad (goalPrice _)) (by decide)

private def context (Ω : List (HF.Formula 1)) :=
  seed :: (Line.acceptable :: Ω).map (rename (shiftSlots 1 5))

private def point : Fin 12 → Fin 6 := fun i => ⟨min i.val 5,by omega⟩

private theorem specialize (h : Force.Laws (Prepare.site :: raised Ω) ⟨1,2,3⟩) :
    Force.Laws (N (goal 5) :: siteAt location :: context Ω) location := by
  have ι : Force.extend point (Prepare.site :: raised Ω)
      (N (goal 5) :: siteAt location :: context Ω) := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [Prepare.site,Line.rename_comp,SetArithmetic.three_map]
      exact .tail _ List.mem_cons_self
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      have eq : point ∘ (fun _ : Fin 1 => Fin.last 11) = shiftSlots 1 5 :=
        funext (Fin.cases rfl fun i => i.elim0)
      rw [Line.rename_comp,eq]
      exact .tail _ (.tail _ (.tail _ (List.mem_map_of_mem (.tail _ ha))))
  intro m Δ f j
  exact h (Force.comp ι j)

private structure Paid (Γ : List (HF.Formula n)) (u : HF.Formula n) (d : Nat) : Prop where
  pf : Pf Γ u d
  cap : price u ≤ K

private theorem Paid.split {u v : HF.Formula n} (h : Paid Γ (andF u v) d) :
    Paid Γ u (d+24) ∧ Paid Γ v (d+24) := by
  have a := h.cap
  rw [price,depth_and] at a
  exact ⟨⟨h.pf.left h.cap,by unfold price; omega⟩,⟨h.pf.right h.cap,by unfold price; omega⟩⟩

private theorem pay {u : HF.Formula n} (h : Paid Γ u d) (le : d ≤ T) : Pf Γ u T :=
  pad h.pf le

private theorem cutSite (h : Pf Γ (siteAt w) T)
    (g : Pf (siteAt w :: Γ) (goal z) (descent+372)) : Pf Γ (goal z) (descent+375) := by
  apply (h.cut g).enlarge _ (by decide)
  have a := goalPrice z
  have b := siteDepth w
  rw [price] at a
  rw [price,depth]
  unfold K at *
  omega

private theorem fiveFields {a b c e g : HF.Formula n}
    (sm : depth (andF a (andF b (andF c (andF e g)))) ≤ 2^253)
    (i : andF a (andF b (andF c (andF e g))) ∈ Γ) :
    Pf Γ a T ∧ Pf Γ b T ∧ Pf Γ c T ∧ Pf Γ e T ∧ Pf Γ g T := by
  have h := Paid.mk (get (d:=0) i)
    ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 sm) 24).trans (by decide))
  obtain ⟨a,h⟩ := Paid.split h
  obtain ⟨b,h⟩ := Paid.split h
  obtain ⟨c,h⟩ := Paid.split h
  obtain ⟨e,g⟩ := Paid.split h
  exact ⟨pay a (by decide),pay b (by decide),pay c (by decide),pay e (by decide),pay g (by decide)⟩

private theorem openSeed (laws : Force.Laws (Prepare.site :: raised Ω) ⟨1,2,3⟩) :
    Pf (context Ω) (goal 5) (descent+375) := by
  have h := fiveFields (Γ:=context Ω) seedDepth List.mem_cons_self
  exact cutSite (z:=5) (w:=location) h.1
    (extract (p:=0) (x:=4) (specialize laws) (get List.mem_cons_self)
      (weaken _ h.2.1) (weaken _ h.2.2.1)
      (weaken _ h.2.2.2.1) (weaken _ h.2.2.2.2))

private theorem finish {u : HF.Formula 6} {v : HF.Formula 1} {Θ : List (HF.Formula 1)}
    (start : Pf Θ (telescope 1 5 u) (2^253-1024))
    (body : Pf (u :: Θ.map (rename (shiftSlots 1 5))) (rename (fun _ => 5) v) (descent+375))
    (sm : price (telescope 1 5 u)+64 ≤ K) (sv : price v+128 ≤ K) :
    Pf Θ v (2^253) := by
  have e : (fun _ : Fin 1 => (5 : Fin 6)) = shiftSlots 1 5 :=
    funext (Fin.cases rfl fun i => i.elim0)
  rw [e] at body
  exact pad (openBlock (n:=1) (m:=5) (u:=u) start body sm
    ((Nat.add_le_add_left (by decide : 64 ≤ 128) _).trans sv)) (by decide)

/-- Reduce the prepared-block premise of the verifier theorem to a
single forced assertion about the checked input at a chosen site. -/
theorem core (laws : Force.Laws (Prepare.site :: raised Ω) ⟨1,2,3⟩)
    (start : Deriv (Line.acceptable :: Ω) initial (2^256) (2^253-1024)) :
    Deriv (Line.acceptable :: Ω) (Prepare.eleven Prepare.prepared) (2^256) (2^253) :=
  finish (u:=seed) start (openSeed laws) initialPrice Prepare.blockPrice

end Q5Bounds.Frontend.SetProof.Prepared
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePrepared

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeVerifierSetup
section







/-! # Connecting the prepared block and the verifier row at one site -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force (Pf T valid progressSite)
variable {Ω : List (HF.Formula 1)} {Ξ : List (HF.Formula 5)}

theorem verifiedSite (steps : Order.Steps (inputTheory Ω))
    (build : Atoms.Equation.Construction (inputTheory Ω))
    (u : EquationInputs (inputTheory Ω)) : SiteInfo (inputTheory Ω) :=
  siteFromInputs (steps.composition (inputEquality Ω)) (Atoms.Equation.ofConstruction build) u

theorem SiteInfo.setup (a : SiteInfo Ω)
    (seed : Pf (Line.acceptable :: Ω) Prepared.initial (2^253-1024))
    (induction : Pf (atSite Ω) Foundation.nameInduction Foundation.D) :
    Pf Ω ForcedFinish.Link.construction (2^254) :=
  Prepare.setup (Prepared.core a.data.order seed)
    ⟨a.data.order, Foundation.foundation a.data induction⟩

theorem SiteInfo.progress (a : SiteInfo Ω)
    (row : Deriv (Row.context Ξ) Row.response Row.K Row.H)
    (bound : ∀ u ∈ Ξ, GraphKit.depth u ≤ 2^246)
    (facts : ∀ u ∈ Ξ, Pf (common ++ raised Ω)
      (Force.tr progressSite 0 Force.progressSlots u) (2^253)) :
    Pf (common ++ raised Ω) progressF (2^254) :=
  Force.progressOfOrder Force.logic a.data.order (Row.progress row) bound facts

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeVerifierSetup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeExtractOpen
section



/-! # Opening a forced existential in a set deduction

The fresh name and stronger condition stay inside the scope of a refutation.
The witness step only uses the order laws on valid conditions.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)

variable {n m r d e : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula m)} {w : Site n} {p q t : Fin n}
  {σ : Fin r → Fin n} {u : HF.Formula (r+1)}

theorem refineEdge (o : Preorder Γ w)
    (hp : Pf Γ (valid w p) T) (hq : Pf Γ (valid w q) T) (ht : Pf Γ (valid w t) T)
    (tq : Pf Γ (edge w t q) T) (qp : Pf Γ (edge w q p) (T+5)) :
    Pf Γ (edge w t p) (T+6) :=
  pad (ap (ap (ap (ap (ap (o.trans p q t) hp) hq) ht) tq) qp) (by unfold T; omega)

private theorem applyReflexive {a : HF.Formula r} (o : Preorder Γ w)
    (hp : Pf Γ (valid w p) T) (bound : depth (N a) ≤ B+4)
    (h : Pf Γ (tr w p σ (N a)) e) (pos : Pf Γ (tr w p σ a) d) :
    Pf Γ .bot (max (max e d) T + 6) := by
  have link : Pf Γ (edge w p p) (T+1) := pad (ap (o.refl p) hp) (by unfold T; omega)
  have clash := mp (a:=a) (b:=.bot) bound h
    (pad hp (by omega : T ≤ max d (T+1))) (pad link (by omega)) (pad pos (by omega))
  exact pad clash (by omega)

/-- Open the two binders of the forcing test for an existential. -/
theorem refuteEx (o : Preorder Γ w) (v : Pf Γ (valid w p) T)
    (small : depth (ex u) ≤ B+4)
    (h : Pf Γ (tr w p σ (ex u)) e)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      extend f Γ Δ → ∀ x q, Pf Δ (named (w.map f) x) T →
      Pf Δ (valid (w.map f) q) T → Pf Δ (edge (w.map f) q (f p)) T →
      Pf Δ (tr (w.map f) q (Fin.cases x (f ∘ σ)) u) T → Pf Δ .bot d) :
    Pf Γ .bot (max (max e d) T + 22) := by
  let w' := w.map Fin.succ
  let Γ' := binder Γ w
  let τ : Fin (r+1) → Fin (n+1) := Fin.cases (0 : Fin (n+1)) (Fin.succ ∘ σ)
  have i := intoBinder Γ w
  have j := intoBelow Γ' w' p.succ τ u
  have live := carry j (topName Γ w)
  have step := topForced Γ' w' p.succ τ u
  have shift : Fin.succ ∘ τ =
      Fin.cases (Fin.succ 0) ((Fin.succ ∘ Fin.succ) ∘ σ) :=
    funext (Fin.cases rfl (fun _ => rfl))
  rw [shift] at step
  have bad := body (comp i j) _ _ live (topValid Γ' w' p.succ τ u)
    (topEdge Γ' w' p.succ τ u) step
  change depth (N (.all (N u))) ≤ B+4 at small
  have room : depth (N u) ≤ B+4 := by simp only [depth] at small ⊢; omega
  have no := impI (Γ:=Γ') (w:=w') (p:=p.succ) (σ:=τ) (a:=u) (b:=.bot) room bad
  have all := allI (Γ:=Γ) (w:=w) (p:=p) (σ:=σ) (u:=N u)
    (by simp only [depth] at small ⊢; omega) no
  exact pad (applyReflexive (a:=.all (N u)) o v small h all) (by omega)

/-- Universal formulas with an implication body persist by transitivity alone. -/
theorem descendUniversal {a b : HF.Formula (r+1)} (o : Preorder Γ w)
    (hp : Pf Γ (valid w p) T) (hq : Pf Γ (valid w q) T) (qp : Pf Γ (edge w q p) T)
    (small : depth (.all (.imp a b)) ≤ B+4)
    (h : Pf Γ (tr w p σ (.all (.imp a b))) T) :
    Pf Γ (tr w q σ (.all (.imp a b))) (T+32) := by
  let Γ' := binder Γ w
  let w' := w.map Fin.succ
  let τ : Fin (r+1) → Fin (n+1) := Fin.cases 0 (Fin.succ ∘ σ)
  have i := intoBinder Γ w
  have j := intoBelow Γ' w' q.succ τ a
  have step := allE small (carryTr i h) (topName Γ w)
  have v := topValid Γ' w' q.succ τ a
  have link := refineEdge (o.map (comp i j))
    (carryValid (comp i j) hp) (carryValid (comp i j) hq) v
    (topEdge Γ' w' q.succ τ a) (pad (carryEdge (comp i j) qp) (by omega))
  have room : depth (.imp a b) ≤ B+4 := by rw [depth] at small; omega
  have hit := mp room (carryTr j step) (pad v (Nat.le_add_right T 6)) link
    (pad (topForced Γ' w' q.succ τ a) (by omega))
  have arrow := impI (Γ:=Γ') (w:=w') (p:=q.succ) (σ:=τ) room hit
  exact pad (allI small arrow) (by omega)

variable {a b : HF.Formula r}

/-- Split a forced conjunction with the two forcing tests in adjacent conditions. -/
theorem refutePair (o : Preorder Γ w) (v : Pf Γ (valid w p) T)
    (small : depth (andF a b) ≤ B+4)
    (h : Pf Γ (tr w p σ (andF a b)) T)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      extend f Γ Δ → ∀ q t, Pf Δ (valid (w.map f) q) T →
      Pf Δ (valid (w.map f) t) T → Pf Δ (edge (w.map f) q (f p)) T →
      Pf Δ (edge (w.map f) t q) T →
      Pf Δ (tr (w.map f) q (f ∘ σ) a) T →
      Pf Δ (tr (w.map f) t (f ∘ σ) b) T → Pf Δ .bot d) :
    Pf Γ .bot (max d T + 26) := by
  let Γ' := below Γ w p σ a
  let w' := w.map Fin.succ
  let τ := Fin.succ ∘ σ
  have i := intoBelow Γ w p σ a
  have j := intoBelow Γ' w' 0 τ b
  have older := carryValid j (topValid Γ w p σ a)
  have before := carryEdge j (topEdge Γ w p σ a)
  have first := carryTr j (topForced Γ w p σ a)
  have bad := body (comp i j) (Fin.succ 0) 0 older
    (topValid Γ' w' 0 τ b) before (topEdge Γ' w' 0 τ b) first (topForced Γ' w' 0 τ b)
  change depth (N (.imp a (N b))) ≤ B+4 at small
  have room : depth (.imp a (N b)) ≤ B+4 := by rw [depth] at small; omega
  have no := impI (Γ:=Γ') (w:=w') (p:=0) (σ:=τ) (a:=b) (b:=.bot)
    (by change depth (N b) ≤ B+4; rw [depth] at room; omega) bad
  have arrow := impI (Γ:=Γ) (w:=w) (p:=p) (σ:=σ) room no
  exact pad (applyReflexive (a:=.imp a (N b)) o v small h arrow) (by omega)

end Q5Bounds.Frontend.SetProof.Force
end

/-! # Eliminating one forced numerical existential

The input body can be any formula within the depth cap. Neither atomic
regularity nor a rule for equality of names is needed to reach this point.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open private renameId from Hub.CodeSetBlock

variable {n r d e : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}
  {σ : Fin r → Fin n} {u : HF.Formula (r+1)} {goal : HF.Formula n}

private theorem refuteSomeNat (o : Preorder Γ w) (v : Pf Γ (valid w p) T)
    (small : depth (Search.someNat u) ≤ B+4)
    (h : Pf Γ (tr w p σ (Search.someNat u)) e)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      extend f Γ Δ → ∀ x q, Pf Δ (named (w.map f) x) (T+64) →
      Pf Δ (valid (w.map f) q) (T+64) → Pf Δ (edge (w.map f) q (f p)) (T+64) →
      Pf Δ (tr (w.map f) q (Fin.cases x (f ∘ σ)) (number 0)) (T+64) →
      Pf Δ (tr (w.map f) q (Fin.cases x (f ∘ σ)) u) (T+64) → Pf Δ .bot d) :
    Pf Γ .bot (max (max e d) T + 48) := by
  have pair : depth (andF (number 0) u) ≤ B+4 := by
    rw [Search.someNat,depth_ex] at small
    omega
  apply pad (d:=max (max e (max d T + 26)) T + 22) _ (by omega)
  apply refuteEx (u:=andF (number 0) u) (d:=max d T+26) o v small h
  intro m Δ f i x q live hq qp conj
  apply refutePair (d:=d) (o.map i) hq pair conj
  intro l Λ g j y t hy ht yq ty num hit
  have order := o.map (comp i j)
  have old := carryValid j hq
  have older := carryValid (comp i j) v
  have before := carryEdge j qp
  have yp := refineEdge order older old hy yq (pad before (by omega))
  have link := ap (ap (ap (ap (ap (order.trans (g (f p)) y t) older) hy) ht) ty) yp
  have room : depth (number (0 : Fin (r+1))) ≤ B+4 := by
    rw [depth_and] at pair
    omega
  have guard := descendUniversal order hy ht ty room num
  have shift : g ∘ Fin.cases x (f ∘ σ) =
      Fin.cases (g x) ((g ∘ f) ∘ σ) := funext (Fin.cases rfl (fun _ => rfl))
  rw [shift] at guard hit
  have live' := carry j live
  exact body (comp i j) (g x) t (pad live' (by omega)) (pad ht (by omega))
    (pad link (by unfold T; omega)) (pad guard (by omega)) (pad hit (by omega))

/-- It suffices to prove the conclusion with a live witness and a single
stronger valid condition forcing both the numeric guard and the body. -/
theorem openSomeNat (o : Preorder Γ w) (v : Pf Γ (valid w p) T)
    (small : depth (Search.someNat u) ≤ B+4) (room : price goal + 8 ≤ K)
    (h : Pf Γ (tr w p σ (Search.someNat u)) e)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      extend f Γ Δ → ∀ x q, Pf Δ (named (w.map f) x) (T+64) →
      Pf Δ (valid (w.map f) q) (T+64) → Pf Δ (edge (w.map f) q (f p)) (T+64) →
      Pf Δ (tr (w.map f) q (Fin.cases x (f ∘ σ)) (number 0)) (T+64) →
      Pf Δ (tr (w.map f) q (Fin.cases x (f ∘ σ)) u) (T+64) →
      Pf Δ (rename f goal) d) :
    Pf Γ goal (max (max e d) T + 96) := by
  have i : extend id Γ (N goal :: Γ) := by
    intro a ha
    rw [renameId]
    exact .tail _ ha
  have no : Pf (N goal :: Γ) (N goal) 0 := get List.mem_cons_self
  have bad : Pf (N goal :: Γ) .bot (max (max e (d+1)) T + 48) := by
    apply refuteSomeNat (d:=d+1) (o.map i) (carryValid i v) small (carryTr i h)
    intro m Δ f j x q live hq qp num hit
    have yes := body (comp i j) x q live hq qp num hit
    have deny : Pf Δ (N (rename f goal)) 0 := carry j no
    exact pad (ap deny yes) (by omega)
  apply bad.impI.classical.enlarge _ (by omega)
  simp only [price,depth,Nat.max_zero] at room ⊢
  omega

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeExtractOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeExtractDecision
section




/-! # Ground decisions for a name forced to be a number

A decision consists of a ground number, its live check name, and a stronger
condition forcing equality. No matrix or proof code enters this formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open private Line.rename_comp Line.rename_number from Hub.ClassCost
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n d e : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p x : Fin n}
    {goal : HF.Formula n}

def checkAt (y a : Fin n) := rename (three y a a) GraphKit.Checks.formula

def selection (w : Site n) (p x t y a : Fin n) :=
  andF (valid w t) <| andF (edge w t p) <| andF (number a) <|
    andF (checkAt y a) <| andF (named w y) (tr w t (two x y) (.eq 0 1))

private def skip (i : Fin n) : Fin (n+3) := i.succ.succ.succ

def decision (w : Site n) (p x : Fin n) :=
  ex (ex (ex (selection (w.map skip) (skip p) (skip x) 0 1 2)))

private theorem selectionDepth (w : Site n) (p x t y a : Fin n) :
    depth (selection w p x t y a) ≤ 1100 := by
  have g : depth (number a) ≤ 1000 := by
    have l := depth_rename (fun _ : Fin 1 => a) (number 0)
    rw [Line.rename_number] at l
    exact l.le.trans (by decide +kernel)
  have c : depth (checkAt y a) ≤ 430 := (depth_rename _ _).le.trans GraphKit.Checks.small
  have link : depth (edge w t p) = 24 := rfl
  have eq : depth (tr w t (two x y) (.eq 0 1)) ≤ 86 :=
    Line.Ground.depth_bound (.eq 0 1 : HF.Formula 2) t w.carrier w.order w.names (two x y)
  simp only [selection,depth_and,valid,named,depth]
  omega

theorem decisionDepth (w : Site n) (p x : Fin n) :
    depth (decision w p x) ≤ 1110 := by
  have := selectionDepth (w.map skip) (skip p) (skip x) 0 1 2
  simp only [decision,depth_ex]
  omega

private theorem addSlot (Γ : List (HF.Formula n)) (a : HF.Formula (n+1)) :
    extend Fin.succ Γ (a :: Γ.map (rename Fin.succ)) :=
  fun _ h => .tail _ (List.mem_map_of_mem h)

private theorem openThree {a : HF.Formula (n+3)}
    (room : price goal + 64 ≤ K) (cheap : price (ex (ex (ex a))) + 64 ≤ K)
    (h : Pf Γ (ex (ex (ex a))) e)
    (k : ∀ {Δ : List (HF.Formula (n+3))},
      extend skip Γ Δ → Pf Δ a 0 → Pf Δ (rename skip goal) d) :
    Pf Γ goal (max d e + 144) := by
  let Δ := ex (ex a) :: Γ.map (rename Fin.succ)
  let Λ := ex a :: Δ.map (rename Fin.succ)
  have i := addSlot Γ (ex (ex a))
  have j := addSlot Δ (ex a)
  have l := addSlot Λ a
  have out := k (comp (comp i j) l) (get List.mem_cons_self)
  have final : Pf (a :: Λ.map (rename Fin.succ)) (rename Fin.succ (rename Fin.succ (rename Fin.succ goal))) d := by
    rw [Line.rename_comp,Line.rename_comp]
    exact out
  have z : Pf Λ (ex a) 0 := get List.mem_cons_self
  have y : Pf Δ (ex (ex a)) 0 := get List.mem_cons_self
  have one := z.exE (q:=rename Fin.succ (rename Fin.succ goal)) final
    (by simp only [price,depth_ex] at cheap ⊢; omega)
    (by simpa only [price,depth_rename] using room)
  have two := y.exE (q:=rename Fin.succ goal) one
    (by simp only [price,depth_ex] at cheap ⊢; omega)
    (by simpa only [price,depth_rename] using room)
  exact pad (h.exE two cheap room) (by omega)

/-- All six fields become ordinary low-height hypotheses in the fresh scope. -/
theorem openDecision (room : price goal + 64 ≤ K) (h : Pf Γ (decision w p x) e)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, extend f Γ Δ →
      ∀ a y t, Pf Δ (valid (w.map f) t) T → Pf Δ (edge (w.map f) t (f p)) T →
      Pf Δ (number a) T → Pf Δ (checkAt y a) T → Pf Δ (named (w.map f) y) T →
      Pf Δ (tr (w.map f) t (two (f x) y) (.eq 0 1)) T → Pf Δ (rename f goal) d) :
    Pf Γ goal (max d e + 144) := by
  have cheap : price (decision w p x) + 64 ≤ K := by
    have := decisionDepth w p x
    unfold price K
    omega
  unfold decision at h cheap
  apply openThree room cheap h
  intro Δ i sel
  have s := selectionDepth (w.map skip) (skip p) (skip x) 0 1 2
  simp only [selection,depth_and] at s
  unfold selection at sel
  have small : ∀ {a : HF.Formula (n+3)}, depth a ≤ 1100 → price a ≤ K := by
    intro a ha
    unfold price K
    omega
  have rest := sel.right (small (by simp only [depth_and]; omega))
  have rest' := rest.right (small (by simp only [depth_and]; omega))
  have tail := rest'.right (small (by simp only [depth_and]; omega))
  have last := tail.right (small (by simp only [depth_and]; omega))
  apply body i 2 1 0
  · exact pad (sel.left (small (by simp only [depth_and]; omega))) (by decide)
  · exact pad (rest.left (small (by simp only [depth_and]; omega))) (by decide)
  · exact pad (rest'.left (small (by simp only [depth_and]; omega))) (by decide)
  · exact pad (tail.left (small (by simp only [depth_and]; omega))) (by decide)
  · exact pad (last.left (small (by simp only [depth_and]; omega))) (by decide)
  · exact pad (last.right (small (by simp only [depth_and]; omega))) (by decide)

/-- The sole numeral decision law concerns a single name at a valid condition. -/
def decisionLaw (w : Site n) (p x : Fin n) :=
  (valid w p).imp ((named w x).imp
    ((tr w p (fun _ : Fin 1 => x) (number 0)).imp (decision w p x)))

def Decisions (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    extend f Γ Δ → ∀ p x, Pf Δ (decisionLaw (w.map f) p x) (2^248)

theorem Decisions.map {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (law : Decisions Γ w) (i : extend f Γ Δ) : Decisions Δ (w.map f) :=
  fun j => law (comp i j)

theorem Decisions.apply {r : Nat} {σ : Fin r → Fin n}
    (law : Decisions Γ w) (v : Pf Γ (valid w p) (T+64))
    (c : Pf Γ (named w x) (T+64))
    (h : Pf Γ (tr w p (Fin.cases x σ) (number 0)) (T+64)) :
    Pf Γ (decision w p x) (2^248+3) := by
  have num : tr w p (Fin.cases x σ) (number 0) =
      tr w p (fun _ : Fin 1 => x) (number 0) := by
    have eq := Line.Ground.translateRename (number (0 : Fin 1))
      (fun _ => (0 : Fin (r+1))) p w.carrier w.order w.names (Fin.cases x σ)
    rw [Line.rename_number] at eq
    exact eq
  rw [num] at h
  exact pad (ap (ap (ap (law (sameContext Γ) p x) v) c) h) (by decide)

/-- Cut the proof of validity once before descent. -/
theorem decisionDown {r : Nat} {σ : Fin r → Fin n} {u : HF.Formula r} {t : Fin n}
    (laws : Laws Γ w) (small : depth u ≤ 2^244) (vp : Pf Γ (valid w p) (T+64))
    (vt : Pf Γ (valid w t) T) (link : Pf Γ (edge w t p) T)
    (h : Pf Γ (tr w p σ u) (T+64)) :
    Pf Γ (tr w t σ u) (2^248) := by
  have i := addContext Γ (valid w p)
  have result := down (laws.map i) (small.trans (by decide : 2^244 ≤ B+3))
    (p:=p) (get List.mem_cons_self) (carryValid i vt)
    (pad (carryEdge i link) (by omega)) (carryTr i h)
  apply (vp.cut result).enlarge
  · have a : depth (tr (w.map id) (id t) (id ∘ σ) u) ≤ 86 + 4 * depth u := Line.Ground.depth_bound ..
    simp only [price,valid,depth,K]
    omega
  · unfold T
    omega

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeExtractDecision

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeVerifierDecision
section



/-! # Reuse one decision proof at every renamed condition and name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open private Line.rename_ex Line.rename_number Line.rename_and Line.rename_comp
  from Hub.ClassCost
open private Atoms.extension from Hub.CodeOwnerNames

variable {m n : Nat} {Ω : List (HF.Formula 1)}

private theorem mapSelection (f : Fin n → Fin m) (w : Site n) (p x t y a : Fin n) :
    rename f (selection w p x t y a) = selection (w.map f) (f p) (f x) (f t) (f y) (f a) := by
  simp only [selection,Line.rename_and,Line.rename_number,checkAt,Line.rename_comp,
    SetArithmetic.three_map,tr,Line.Ground.renameTranslate,SetArithmetic.two_map]
  rfl

theorem mapDecision (f : Fin n → Fin m) (w : Site n) (p x : Fin n) :
    rename f (decisionLaw w p x) = decisionLaw (w.map f) (f p) (f x) := by
  rw [decisionLaw,rename,rename,rename,tr,Line.Ground.renameTranslate,decision,
    Line.rename_ex,Line.rename_ex,Line.rename_ex,mapSelection]
  rfl

/-- The formula concerns a single name. It has no index for the
arithmetic matrix, and no parameter for a remaining proof length. -/
def DecisionInput (Ω : List (HF.Formula 1)) : Prop :=
  Pf (Atoms.context Ω) (decisionLaw Atoms.site 0 2) (2^248)

theorem DecisionInput.expand (h : DecisionInput Ω) :
    Decisions (atSite Ω) progressSite := by
  intro m Δ f i p x
  have a := carry (Atoms.extension i p p x x) h
  rw [mapDecision] at a
  exact a

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeVerifierDecision

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForceMember
section


/-! # Two-place congruence for forced membership at the Foundation site

Membership at a condition is witnessed densely by an active child. In
the second use of density the original member and its representative
may already have different names. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force (Pf K T Site valid edge ap pad get carry carryValid carryEdge)
open Atoms.Mem (link hit found cap cheap foundDepth linkDepth sampleDepth moveLink moveFound moveHit)
open private CodeInduction.Line.rename_and from Hub.ClassCost
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex)
open Atoms.EqLogic
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t s b l : Fin n} {f : Fin n → Fin m}
    {σ τ : Fin r → Fin n} {u : HF.Formula r}

variable {r₀ : Fin n}

private theorem contradict (a : Data Γ w) (vp : Pf Γ (valid w p) 512)
    (vq : Pf Γ (valid w q) 512) (vr : Pf Γ (valid w r₀) 512) (vs : Pf Γ (valid w s) 512)
    (qp : Pf Γ (edge w q p) 512) (rq : Pf Γ (edge w r₀ q) 512) (sr : Pf Γ (edge w s r₀) 512)
    (xy : Pf Γ (eqAt w p x y) 512) (xb : Pf Γ (eqAt w r₀ x b) 512)
    (bl : Pf Γ (eqAt w s b l) 512) (act : Pf Γ (Atoms.EqLogic.active w s l t) 512)
    (no : Pf Γ ((found w q y t).imp .bot) 512) : Pf Γ .bot (T+256) := by
  have b₀ : 512 ≤ T := by decide
  have sq := chain a (pad vq b₀) (pad vr b₀) (pad vs b₀) sr rq
  have sp := chain a (pad vp b₀) (pad vq b₀) (pad vs b₀) sq qp
  have yx := a.lowerEq vp vs sp (a.symmetry vp xy)
  have xl := combineEq a vs (descendEq a vr vs sr xb) bl
  have yl := ap (ap (ap (a.here.trans s y x l) vs) yx) xl
  exact pad (ap no (putFound vs sq (putHit act yl))) (by omega)

private theorem secondMemberWitness (a : Data Γ w) (vp : Pf Γ (valid w p) 512)
    (vq : Pf Γ (valid w q) 512) (vr : Pf Γ (valid w r₀) 512)
    (qp : Pf Γ (edge w q p) 512) (rq : Pf Γ (edge w r₀ q) 512)
    (xy : Pf Γ (eqAt w p x y) 512) (zt : Pf Γ (eqAt w p z t) 512)
    (act : Pf Γ (Atoms.EqLogic.active w r₀ b z) 512) (xb : Pf Γ (eqAt w r₀ x b) 512)
    (no : Pf Γ ((found w q y t).imp .bot) 512) : Pf Γ .bot (T+448) := by
  have c : 512 ≤ T := by decide
  have rp := chain a (pad vp c) (pad vq c) (pad vr c) rq qp
  have bt := includeChild a vp vr rp zt act
  have step := Force.self a.order (pad vr c)
  apply pad (witness (k:=T+256) bt (pad vr (by omega)) step ?_) (by omega)
  intro m Δ f i s l vs sr lt bl
  exact contradict (a.map i) (carryValid i vp) (carryValid i vq) (carryValid i vr) vs
    (carryEdge i qp) (carryEdge i rq) sr (carryEq i xy) (carryEq i xb) bl lt (denyFound i no)

private theorem firstMemberWitness (a : Data Γ w) (vp : Pf Γ (valid w p) 512)
    (vq : Pf Γ (valid w q) 512) (qp : Pf Γ (edge w q p) 512)
    (xy : Pf Γ (eqAt w p x y) 512) (zt : Pf Γ (eqAt w p z t) 512)
    (xz : Pf Γ (memAt w p x z) 512)
    (no : Pf Γ ((found w q y t).imp .bot) 512) : Pf Γ .bot (T+608) := by
  apply pad (witness (k:=T+448) xz vq qp ?_) (by unfold T; omega)
  intro m Δ f i r₀ b vr rq act xb
  exact secondMemberWitness (a.map i) (carryValid i vp) (carryValid i vq) vr
    (carryEdge i qp) rq (carryEq i xy) (carryEq i zt) act xb (denyFound i no)

private theorem meet (a : Data Γ w) (vp : Pf Γ (valid w p) 512)
    (vq : Pf Γ (valid w q) 512) (qp : Pf Γ (edge w q p) 512)
    (xy : Pf Γ (eqAt w p x y) 512) (zt : Pf Γ (eqAt w p z t) 512)
    (xz : Pf Γ (memAt w p x z) 512) : Pf Γ (found w q y t) (T+624) := by
  have i := Force.addContext Γ ((found w q y t).imp .bot)
  have h := firstMemberWitness (a.map i) (carryValid i vp) (carryValid i vq) (carryEdge i qp)
    (carryEq i xy) (carryEq i zt) (carryMem i xz) (get List.mem_cons_self)
  apply h.impI.classical.enlarge _ (by omega)
  have b := foundDepth w q y t
  simp only [price,depth,K]
  omega

theorem Data.member (a : Data Γ w) (vp : Pf Γ (valid w p) 512)
    (xy : Pf Γ (eqAt w p x y) 512) (zt : Pf Γ (eqAt w p z t) 512)
    (xz : Pf Γ (memAt w p x z) 512) : Pf Γ (memAt w p y t) (T+630) := by
  let l := link (w.map Fin.succ) 0 p.succ
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=l)
  have b : Pf (l :: Γ.map (rename Fin.succ)) l 0 := get List.mem_cons_self
  have c := cap (linkDepth (w.map Fin.succ) 0 p.succ) (by decide)
  have u := meet (a.map i) (carryValid i vp) (pad (b.left c) (by decide))
    (pad (b.right c) (by decide)) (carryEq i xy) (carryEq i zt) (carryMem i xz)
  exact Atoms.Mem.introMem u

end Q5Bounds.Frontend.SetProof.Foundation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForceMember

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForceRelated
section


/-! # Carrying two pointwise equal lists of live names through a forced binder -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename two)
open GraphKit (depth)
open Atoms.EqLogic
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t : Fin n} {f : Fin n → Fin m}
    {σ τ : Fin r → Fin n} {u : HF.Formula r}

/-- Save both directions once. Implication will reverse them for its domain. -/
structure Related (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (σ τ : Fin r → Fin n) (h : Nat) : Prop where
  first (i : Fin r) : Pf Γ (named w (σ i)) (T+64)
  second (i : Fin r) : Pf Γ (named w (τ i)) (T+64)
  go (i : Fin r) : Pf Γ (eqAt w p (σ i) (τ i)) h
  back (i : Fin r) : Pf Γ (eqAt w p (τ i) (σ i)) h

theorem Related.flip (a : Related Γ w p σ τ h) : Related Γ w p τ σ h :=
  ⟨a.second, a.first, a.back, a.go⟩

theorem Related.map (a : Related Γ w p σ τ h) (i : extend f Γ Δ) :
    Related Δ (w.map f) (f p) (f ∘ σ) (f ∘ τ) h :=
  ⟨fun j => carry i (a.first j), fun j => carry i (a.second j),
   fun j => carryEq i (a.go j), fun j => carryEq i (a.back j)⟩

theorem Related.add (a : Related Γ w p σ τ h) (b : HF.Formula n) :
    Related (b :: Γ) w p σ τ h := a.map (addContext Γ b)

private theorem eqBelow (laws : Laws Γ w) (large : 2^249 ≤ h)
    (v : Pf Γ (valid w p) (T+64)) (u : Pf Γ (valid w q) (T+64))
    (l : Pf Γ (edge w q p) (T+64)) (a : Pf Γ (eqAt w p x y) h) :
    Pf Γ (eqAt w q x y) (h+4) := by
  have b := laws.here.down (r:=2) (.eq 0 1) p q (two x y)
  exact pad (ap (ap (ap (ap b v) u) l) a) (by unfold T; omega)

theorem Related.below (a : Related Γ w p σ τ h) (laws : Laws Γ w) (large : 2^249 ≤ h)
    (v : Pf Γ (valid w p) (T+64)) (u : Pf Γ (valid w q) (T+64))
    (l : Pf Γ (edge w q p) (T+64)) : Related Γ w q σ τ (h+4) :=
  ⟨a.first, a.second, fun j => eqBelow laws large v u l (a.go j),
    fun j => eqBelow laws large v u l (a.back j)⟩

theorem Related.fresh (a : Related Γ w p σ τ h) (eqs : Congruence Γ w)
    (large : 2^249 ≤ h) (v : Pf Γ (valid w p) (T+64)) :
    Related (binder Γ w) (w.map Fin.succ) p.succ
      (Fin.cases 0 (Fin.succ ∘ σ)) (Fin.cases 0 (Fin.succ ∘ τ)) h := by
  have i := intoBinder Γ w
  have b := a.map i
  have n := pad (topName Γ w) (Nat.le_add_right T 64)
  have e := pad ((eqs i).refl (carryValid i v) n) (by omega : 2^248 ≤ h)
  constructor
  · intro j; refine Fin.cases ?_ (fun i => ?_) j
    · exact n
    · exact b.first i
  · intro j; refine Fin.cases ?_ (fun i => ?_) j
    · exact n
    · exact b.second i
  · intro j; refine Fin.cases ?_ (fun i => ?_) j
    · exact e
    · exact b.go i
  · intro j; refine Fin.cases ?_ (fun i => ?_) j
    · exact e
    · exact b.back i

theorem Congruence.relate (eqs : Congruence Γ w) (v : Pf Γ (valid w p) (T+64))
    (a : ∀ i, Pf Γ (named w (σ i)) (T+64)) (b : ∀ i, Pf Γ (named w (τ i)) (T+64))
    (e : ∀ i, Pf Γ (eqAt w p (σ i) (τ i)) (2^248)) :
    Related Γ w p σ τ (2^249) :=
  ⟨a, b, fun i => pad (e i) (by decide),
    fun i => pad (ap (eqs.here.symm v (a i) (b i)) (e i)) (by decide)⟩

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForceRelated
