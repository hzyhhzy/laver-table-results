import Hub.CodeGroundReflection
import Hub.CodeOwnerNames

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetEqRegular
section


/-! # Double-negated equality gives both inclusions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction Force
open SetArithmetic (rename two)
open GraphKit (depth depth_and)
open private Line.rename_and from Hub.ClassCost
open private extension from Hub.CodeOwnerNames

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z : Fin n} {f : Fin n → Fin m}

namespace EqLogic

variable {a b : Fin n}

def denseEq (w : Site n) (p x y : Fin n) :=
  tr w p (two x y) (N (N (.eq 0 1)))

theorem carryDense (i : Force.extend f Γ Δ) (h : Pf Γ (denseEq w p x y) 512) :
    Pf Δ (denseEq (w.map f) (f p) (f x) (f y)) 512 :=
  carryTwo i h

/-- A fresh condition forcing non-membership would force inequality,
contradicting double-negated equality at the original condition. -/
theorem denseChild (o : Force.Preorder Γ w) (law : Expansion Γ w)
    (side : Side x y a b) (vp : Pf Γ (valid w p) 512) (vq : Pf Γ (valid w q) 512)
    (qp : Pf Γ (edge w q p) 512) (act : Pf Γ (active w q z a) 512)
    (nn : Pf Γ (denseEq w p x y) 512) :
    Pf Γ (tr w q (two z b) (N (N (.mem 0 1)))) (H+37) := by
  let Λ := below Γ w q (two z b) (N (.mem 0 1))
  have i := intoBelow Γ w q (two z b) (N (.mem 0 1))
  have r : Pf Λ (valid (w.map Fin.succ) 0) 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have rq : Pf Λ (edge (w.map Fin.succ) 0 q.succ) 512 := get (.tail _ List.mem_cons_self)
  have no : Pf Λ (tr (w.map Fin.succ) 0 (two z.succ b.succ) (N (.mem 0 1))) 512 := by
    rw [← SetArithmetic.two_map Fin.succ]
    exact get List.mem_cons_self
  have link := transAt (o.map i) (carryValid i vp) (carryValid i vq) r rq (carryEdge i qp)
  have deny := denyEq (o.map i) (law.map i) (side.map Fin.succ)
    (carryValid i vq) r rq (carryActive i act) no
  have bad := Force.mp (a:=N (.eq 0 1)) (b:=.bot) (by decide)
    (carryDense i nn) (pad r (by decide : 512 ≤ H+22)) (pad link (by decide)) deny
  exact Force.impI (a:=N (.mem 0 1)) (b:=.bot) (σ:=two z b) (w:=w) (p:=q) (Γ:=Γ)
    (by decide) bad

theorem regularChildren (o : Force.Preorder Γ w) (law : Expansion Γ w) (mem : MemberLaw Γ w)
    (side : Side x y a b) (vp : Pf Γ (valid w p) 512) (vq : Pf Γ (valid w q) 512)
    (qp : Pf Γ (edge w q p) 512) (nn : Pf Γ (denseEq w p x y) 512) :
    Pf Γ (children w q a b) (H+44) := by
  have i := liftChild Γ w q a
  have act : Pf (selectChild Γ w q a) (active (w.map Fin.succ) q.succ 0 a.succ) 512 :=
    get List.mem_cons_self
  have h := denseChild (o.map i) (law.map i) (side.map Fin.succ)
    (carryValid i vp) (carryValid i vq) (carryEdge i qp) act (carryDense i nn)
  have reg := (mem.map i).regular q.succ 0 b.succ
  exact introChild (ap (ap reg (carryValid i vq)) h)

theorem regularIncl (o : Force.Preorder Γ w) (law : Expansion Γ w) (mem : MemberLaw Γ w)
    (side : Side x y a b) (vp : Pf Γ (valid w p) 512) (nn : Pf Γ (denseEq w p x y) 512) :
    Pf Γ (included w p a b) (2^241) := by
  have i := liftLower Γ w p
  have q : Pf (lower Γ w p) (valid (w.map Fin.succ) 0) 512 :=
    get (.tail _ List.mem_cons_self)
  have qp : Pf (lower Γ w p) (edge (w.map Fin.succ) 0 p.succ) 512 := get List.mem_cons_self
  have h := regularChildren (o.map i) (law.map i) (mem.map i) (side.map Fin.succ)
    (carryValid i vp) q qp (carryDense i nn)
  exact pad (introLower h) (by decide)

open private Line.Ground.depth_bound from Hub.ClassCost

theorem regular (o : Force.Preorder Γ w) (law : Expansion Γ w) (mem : MemberLaw Γ w)
    (p x y : Fin n) :
    Pf Γ ((valid w p).imp ((denseEq w p x y).imp (eqAt w p x y))) (2^242) := by
  let Δ := denseEq w p x y :: valid w p :: Γ
  have i : Force.extend id Γ Δ := keep fun _ hu => .tail _ (.tail _ hu)
  have o' : Force.Preorder Δ w := o.map i
  have law' : Expansion Δ w := law.map i
  have mem' : MemberLaw Δ w := mem.map i
  have hp : Pf Δ (valid w p) 512 := get (.tail _ List.mem_cons_self)
  have h : Pf Δ (denseEq w p x y) 512 := get List.mem_cons_self
  have g := merge law' hp (regularIncl o' law' mem' (.inl ⟨rfl,rfl⟩) hp h)
    (regularIncl o' law' mem' (.inr ⟨rfl,rfl⟩) hp h)
  apply g.impI.impI.enlarge _ (by decide)
  have a := eqDepth w p x y
  have b : depth (denseEq w p x y) ≤ 94 :=
    Line.Ground.depth_bound (N (N (.eq 0 1 : HF.Formula 2))) p w.carrier w.order w.names (two x y)
  simp only [price,depth,valid,K]
  omega

end EqLogic

theorem eqRegular {Ω : List (HF.Formula 1)}
    (o : Force.Preorder (context Ω) site) (h : EqLaw Ω) (mem : MemberLaw (context Ω) site) :
    Pf (context Ω) (regularity (.eq 0 1)) (2^242) :=
  EqLogic.regular o h.expand mem 0 2 3

end Q5Bounds.Frontend.SetProof.Atoms
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetEqRegular

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetMemTest
section


/-! # Opening a forced membership test

Membership requires a witness below every stronger condition. Only
the condition of the witness matters to order reasoning, so the
child and its equality certificate stay together in a single formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Mem
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open Atomic (five)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf Site valid edge tr N K get pad ap extend carry carryValid carryEdge carryTr)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q s x y : Fin n}

open private Line.rename_comp Line.rename_ex Line.rename_and
  from Hub.ClassCost
open private Q5Bounds.Choice.SetForcing.Certificate.equalF
  from Q5Bounds.Choice.AtomicConstruction
open private Line.Ground.depth_bound from Hub.ClassCost

abbrev V := 2^238

def mem (w : Site n) (p x y : Fin n) := tr w p (two x y) (.mem 0 1)

def link (w : Site n) (q p : Fin n) := andF (valid w q) (edge w q p)

def point : HF.Formula 5 :=
  ex (andF (Certificate.activeF 1 0 3 4 5) (Q5Bounds.Choice.SetForcing.Certificate.equalF 1 2 0 4 5))

def hit (w : Site n) (s x y : Fin n) :=
  rename (five s x y w.carrier w.order) point

def sample (w : Site n) (q x y : Fin n) :=
  andF (link (w.map Fin.succ) 0 q.succ) (hit (w.map Fin.succ) 0 x.succ y.succ)

def found (w : Site n) (q x y : Fin n) := ex (sample w q x y)

theorem memEq (w : Site n) (p x y : Fin n) :
    mem w p x y = .all (.imp (link (w.map Fin.succ) 0 p.succ)
      (found (w.map Fin.succ) 0 x.succ y.succ)) := rfl

theorem moveLink (f : Fin n → Fin m) :
    rename f (link w q p) = link (w.map f) (f q) (f p) := rfl

theorem moveHit (f : Fin n → Fin m) :
    rename f (hit w s x y) = hit (w.map f) (f s) (f x) (f y) := by
  rw [hit,Line.rename_comp,Atomic.mapFive]
  rfl

theorem moveFound (f : Fin n → Fin m) :
    rename f (found w q x y) = found (w.map f) (f q) (f x) (f y) := by
  rw [found,Line.rename_ex,sample,Line.rename_and,moveLink,moveHit]
  rfl

theorem validDepth (w : Site n) (q : Fin n) : depth (valid w q) ≤ 10 := Nat.zero_le _

theorem edgeDepth (w : Site n) (q p : Fin n) : depth (edge w q p) ≤ 86 := by
  have e := depth_rename (SetArithmetic.three w.order q p) (entry 0 1 2)
  exact e.le.trans (by decide +kernel)

theorem linkDepth (w : Site n) (q p : Fin n) : depth (link w q p) ≤ 90 := by
  rw [link,depth_and]
  have a := validDepth w q
  have b := edgeDepth w q p
  omega

theorem sampleDepth (w : Site n) (q x y : Fin n) : depth (sample w q x y) ≤ 256 := by
  rw [sample,depth_and,hit,depth_rename]
  have a := linkDepth (w.map Fin.succ) 0 q.succ
  have b : depth point ≤ 240 := by decide +kernel
  omega

theorem foundDepth (w : Site n) (q x y : Fin n) : depth (found w q x y) ≤ 260 := by
  rw [found,depth_ex]
  have a := sampleDepth w q x y
  omega

theorem memDepth (w : Site n) (p x y : Fin n) : depth (mem w p x y) ≤ 86 :=
  (Line.Ground.depth_bound (.mem 0 1 : HF.Formula 2) p w.carrier w.order w.names
    (two x y)).trans (by decide)

theorem cheap {a : HF.Formula n} {r : Nat} (h : depth a ≤ r) (hr : r ≤ 1024) :
    price a + 64 ≤ K := by
  unfold price K
  omega

theorem cap {a : HF.Formula n} {r : Nat} (h : depth a ≤ r) (hr : r ≤ 1024) :
    price a ≤ K := (Nat.le_add_right _ 64).trans (cheap h hr)

theorem introMem
    (b : Pf (link (w.map Fin.succ) 0 p.succ :: Γ.map (rename Fin.succ))
      (found (w.map Fin.succ) 0 x.succ y.succ) d) :
    Pf Γ (mem w p x y) (d+6) := by
  have h := cap (memDepth w p x y) (by decide)
  rw [memEq] at h ⊢
  apply b.impI.allI.enlarge _ le_rfl
  simp only [price,depth] at h ⊢
  omega

theorem useMem (a : Pf Γ (mem w p x y) d) (l : Pf Γ (link w q p) e) :
    Pf Γ (found w q x y) (max d e+3) := by
  have h := cap (memDepth w p x y) (by decide)
  rw [memEq] at h a
  have t := a.allE q
  rw [rename,moveLink,moveFound] at t
  exact (t.mp l).enlarge (by omega) (by omega)

end Q5Bounds.Frontend.SetProof.Atoms.Mem
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetMemTest

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetMemOrder
section



/-! # Moving a membership witness through the order -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Mem
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open Atomic (five)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf Site valid edge tr N K get pad ap extend carry carryValid carryEdge carryTr)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q s x y : Fin n}

theorem bind {a : HF.Formula (n+1)} :
    Force.extend Fin.succ Γ (a :: Γ.map (rename Fin.succ)) :=
  fun _ h => .tail _ (List.mem_map_of_mem h)

theorem compose (o : Force.Preorder Γ w)
    (v : Pf Γ (valid w p) d) (a : Pf Γ (link w s q) d) (b : Pf Γ (link w q p) d)
    (ok : V ≤ d) : Pf Γ (link w s p) (d+60) := by
  have sa := cap (linkDepth w s q) (by decide)
  have sb := cap (linkDepth w q p) (by decide)
  have sc := cap (linkDepth w s p) (by decide)
  have f := pad (o.trans p q s) ok
  have h := ap (ap (ap (ap (ap f v) (b.left sb)) (a.left sa)) (a.right sa)) (b.right sb)
  exact pad ((a.left sa).andI h sc) (by omega)

theorem downward (o : Force.Preorder Γ w) (v : Pf Γ (valid w p) V)
    (l : Pf Γ (link w q p) V) (h : Pf Γ (mem w p x y) V) :
    Pf Γ (mem w q x y) (V+80) := by
  have ι := bind (Γ:=Γ) (a:=link (w.map Fin.succ) 0 q.succ)
  have b := carry ι l
  rw [moveLink] at b
  have t := compose (o.map ι) (carryValid ι v) (get List.mem_cons_self) b le_rfl
  have m : Pf _ (mem (w.map Fin.succ) p.succ x.succ y.succ) V := carryTr ι h
  exact pad (introMem (useMem m t)) (by omega)

theorem relax (o : Force.Preorder Γ w) (v : Pf Γ (valid w p) d)
    (l : Pf Γ (link w q p) d) (h : Pf Γ (found w q x y) d) (ok : V ≤ d) :
    Pf Γ (found w p x y) (d+200) := by
  have ι := bind (Γ:=Γ) (a:=sample w q x y)
  have b := carry ι l
  rw [moveLink] at b
  have sampleAt : Pf (sample w q x y :: Γ.map (rename Fin.succ)) (sample w q x y) d :=
    get List.mem_cons_self
  have u := cap (sampleDepth w q x y) (by decide)
  have right := sampleAt.right u
  have t := compose (o.map ι) (pad (carryValid ι v) (Nat.le_add_right d 24))
    (sampleAt.left u) (pad b (Nat.le_add_right d 24)) (by omega)
  have pair := t.andI right (cap (sampleDepth w p x y) (by decide))
  have fresh := pair.exFresh (cap (foundDepth w p x y) (by decide))
  exact pad (h.exE (q:=found w p x y) fresh (cheap (foundDepth w q x y) (by decide))
    (cheap (foundDepth w p x y) (by decide))) (by omega)

end Q5Bounds.Frontend.SetProof.Atoms.Mem
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetMemOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetMemRegular
section


/-! # Double negation elimination for forced membership

If no witness is available below a given stronger condition, then
every further extension refutes membership. Applying the forced
double negation at that condition gives a contradiction.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Mem
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open Atomic (five)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf Site valid edge tr N K get pad ap extend carry carryValid carryEdge carryTr)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q s x y : Fin n}
open private renameId from Hub.CodeSetBlock

theorem plus {a : HF.Formula n} : Force.extend id Γ (a :: Γ) := by
  intro u i
  rw [renameId]
  exact .tail _ i

abbrev atom : HF.Formula 2 := .mem 0 1

theorem deny (o : Force.Preorder Γ w) (v : Pf Γ (valid w q) (V+24))
    (no : Pf Γ ((found w q x y).imp .bot) V) :
    Pf Γ (tr w q (two x y) (N atom)) (V+300) := by
  let Δ := Force.below Γ w q (two x y) atom
  let z := w.map Fin.succ
  have ι := Force.intoBelow Γ w q (two x y) atom
  have u : Pf Δ (valid z 0) V := get (.tail _ (.tail _ List.mem_cons_self))
  have l : Pf Δ (edge z 0 q.succ) V := get (.tail _ List.mem_cons_self)
  have m : Pf Δ (mem z 0 x.succ y.succ) V := get List.mem_cons_self
  have refl := ap ((o.map ι).refl 0) u
  have self := u.andI refl (cap (linkDepth z 0 0) (by decide))
  have witness := useMem m self
  have sub := u.andI l (cap (linkDepth z 0 q.succ) (by decide))
  have old := relax (o.map ι) (pad (carryValid ι v) (by omega : V+24 ≤ V+40))
    (pad sub (by omega)) (pad witness (by unfold V; omega)) (by omega)
  have bad := carry ι no
  rw [rename,moveFound,rename] at bad
  have clash := ap bad old
  exact pad (Force.impI (Γ:=Γ) (w:=w) (p:=q) (σ:=two x y) (a:=atom) (b:=.bot)
    (by decide) clash) (by omega)

theorem fromNN (o : Force.Preorder Γ w) (l : Pf Γ (link w q p) V)
    (h : Pf Γ (tr w p (two x y) (N (N atom))) V) :
    Pf Γ (found w q x y) (V+350) := by
  have ι := plus (Γ:=Γ) (a:=(found w q x y).imp .bot)
  have room := cap (linkDepth w q p) (by decide)
  have v := (l.left room)
  have e := (l.right room)
  have raised : Force.Preorder ((found w q x y).imp .bot :: Γ) w := o.map ι
  have no := deny (x:=x) (y:=y) raised
    (q:=q) (v.weaken (fun _ i => .tail _ i)) (get List.mem_cons_self)
  have clash := Force.mp (a:=N atom) (b:=.bot) (σ:=two x y) (w:=w) (p:=p) (q:=q)
    (by decide) (h.weaken (fun _ i => .tail _ i))
    (pad (v.weaken (fun _ i => .tail _ i)) (by omega))
    (pad (e.weaken (fun _ i => .tail _ i)) (by omega)) no
  have hd := foundDepth w q x y
  change Pf _ (.bot : HF.Formula n) _ at clash
  apply clash.impI.classical.enlarge
  · simp only [price,depth]
    unfold K
    omega
  · omega

theorem regular (o : Force.Preorder Γ w) (h : Pf Γ (tr w p (two x y) (N (N atom))) V) :
    Pf Γ (mem w p x y) (V+360) := by
  have ι := bind (Γ:=Γ) (a:=link (w.map Fin.succ) 0 p.succ)
  have k := carryTr ι h
  rw [SetArithmetic.two_map] at k
  exact pad (introMem (fromNN (o.map ι) (get List.mem_cons_self) k)) (by omega)

end Q5Bounds.Frontend.SetProof.Atoms.Mem
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetMemRegular

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetMem
section


/-! # The two atomic membership laws from the order alone -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (two)
open GraphKit (depth)
open Force (Pf Site valid edge tr N K get pad)
open private CodeInduction.Line.Ground.depth_bound
  from Hub.ClassCost
open Mem

variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {Ω : List (HF.Formula 1)}

private theorem add (o : Force.Preorder Γ w) (a : HF.Formula n) :
    Force.Preorder (a :: Γ) w :=
  o.map Mem.plus

theorem memDownAt (o : Force.Preorder Γ w) (p q x y : Fin n) :
    Pf Γ ((valid w p).imp ((valid w q).imp ((edge w q p).imp
      ((tr w p (two x y) (.mem 0 1)).imp (tr w q (two x y) (.mem 0 1)))))) (2^240) := by
  let Δ := mem w p x y :: edge w q p :: valid w q :: valid w p :: Γ
  have l : Force.Preorder Δ w :=
    add (add (add (add o (valid w p)) (valid w q)) (edge w q p)) (mem w p x y)
  have vp : Pf Δ (valid w p) V := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have vq : Pf Δ (valid w q) 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have e : Pf Δ (edge w q p) 0 := get (.tail _ List.mem_cons_self)
  have linkQP := vq.andI e (cap (linkDepth w q p) (by decide))
  have h := downward (x:=x) (y:=y) l vp (pad linkQP (by decide)) (get List.mem_cons_self)
  apply h.impI.impI.impI.impI.enlarge _ (by decide)
  have da := validDepth w p
  have db := validDepth w q
  have dc := edgeDepth w q p
  have dd := memDepth w p x y
  have de := memDepth w q x y
  simp only [price,depth,K]
  omega

theorem memRegularAt (o : Force.Preorder Γ w) (p x y : Fin n) :
    Pf Γ (Force.regMem w p x y) (2^240) := by
  let nn := tr w p (two x y) (N (N Mem.atom))
  have l := add (add o (valid w p)) nn
  have h := regular (x:=x) (y:=y) (p:=p) l (get List.mem_cons_self)
  apply h.impI.impI.enlarge _ (by decide)
  have da := validDepth w p
  have db := memDepth w p x y
  have dc : depth nn ≤ 100 :=
    (CodeInduction.Line.Ground.depth_bound (N (N Mem.atom)) p w.carrier w.order w.names
      (two x y)).trans (by decide)
  simp only [price,depth,K]
  omega

theorem memberLaw (o : Force.Preorder Γ w) : Force.MemberLaw Γ w :=
  ⟨memRegularAt o, fun ι => memRegularAt (o.map ι)⟩

theorem downMemOfOrder (o : Force.Preorder (context Ω) site) :
    Pf (context Ω) (descent (.mem 0 1)) (2^240) := memDownAt o 0 1 2 3

theorem regularMemOfOrder (o : Force.Preorder (context Ω) site) :
    Pf (context Ω) (regularity (.mem 0 1)) (2^240) := memRegularAt o 0 2 3

end Q5Bounds.Frontend.SetProof.Atoms
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetMem

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetBaseLift
section


/-! # Using the four free slots of a fixed law in any future context -/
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

open private Atoms.extension from Hub.CodeOwnerNames
open private renameId from Hub.CodeSetBlock
variable {Ω : List (HF.Formula 1)}

private theorem future {f : Fin 16 → Fin m} (h : extend f (Atoms.context Ω) Δ) :
    extend (f ∘ Atoms.old) (Prepare.site :: raised Ω) Δ :=
  comp (fun _ i => List.mem_map_of_mem i) h

private theorem here (Ω : List (HF.Formula 1)) :
    extend id (Atoms.context Ω) (Atoms.context Ω) := by
  intro u hu
  rwa [renameId]

private theorem orderOf {f : Fin 16 → Fin m}
    (r : Pf (Atoms.context Ω) Atoms.reflexivity (2^238))
    (t : Pf (Atoms.context Ω) Atoms.transitivity (2^238))
    (h : extend f (Atoms.context Ω) Δ) : OrderAt Δ (Atoms.site.map f) where
  refl p := carry (Atoms.extension (future h) p p p p) r
  trans p q u := carry (Atoms.extension (future h) p q u u) t

theorem order
    (r : Pf (Atoms.context Ω) Atoms.reflexivity (2^238))
    (t : Pf (Atoms.context Ω) Atoms.transitivity (2^238)) :
    Preorder (Atoms.context Ω) Atoms.site :=
  ⟨orderOf r t (here Ω), fun h => orderOf r t h⟩

private theorem regularOf {f : Fin 16 → Fin m}
    (r : Pf (Atoms.context Ω) (Atoms.regularity (.mem 0 1)) (2^240))
    (h : extend f (Atoms.context Ω) Δ) (p x y : Fin m) :
    Pf Δ (regMem (Atoms.site.map f) p x y) (2^240) := by
  have t := carry (Atoms.extension (future h) p p x y) r
  simp only [Atoms.regularity,rename,tr,Line.Ground.renameTranslate,SetArithmetic.two_map] at t
  exact t

theorem membership (r : Pf (Atoms.context Ω) (Atoms.regularity (.mem 0 1)) (2^240)) :
    MemberLaw (Atoms.context Ω) Atoms.site :=
  ⟨regularOf r (here Ω), fun h => regularOf r h⟩

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetBaseLift

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetEqFinish
section




/-! # The four atomic rules from the preorder and the equality equation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms
open LaverWA0
open Force (Pf pad)
variable {Ω : List (HF.Formula 1)}

theorem ofEquation (o : Force.Preorder (context Ω) site) (h : EqLaw Ω) : Atoms Ω where
  refl := pad (o.refl 0) (by decide)
  trans := pad (o.trans 0 1 2) (by decide)
  downEq := pad (eqDown o h) (by decide)
  downMem := pad (downMemOfOrder o) (by decide)
  regularEq := pad (eqRegular o h (memberLaw o)) (by decide)
  regularMem := pad (regularMemOfOrder o) (by decide)

theorem ofFixedEquation (r : Pf (context Ω) reflexivity (2^238))
    (t : Pf (context Ω) transitivity (2^238)) (h : EqLaw Ω) : Atoms Ω :=
  ofEquation (Force.order r t) h

end Q5Bounds.Frontend.SetProof.Atoms
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetEqFinish
