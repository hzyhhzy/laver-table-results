import Hub.CodeSiteRankCollection
import Two.Theory

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLogic
section


/-! # Implication and universal comparison on old names -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt eqAt)
open private atomicAt from Hub.CodeSiteBuildRows
open private Union.botAt from Hub.CodeSiteRankPowerEntry

theorem eqTr (w : Site n) (p : Fin n) (σ : Fin r → Fin n) (i j : Fin r) :
    tr w p σ (.eq i j) = eqAt w p (σ i) (σ j) := by unfold eqAt tr; rfl

attribute [local irreducible] memAt eqAt

theorem upBot : Up (.bot : HF.Formula r) 512 := by
  intro n Γ α D S p c σ s pt ns yes
  rw [Union.botAt] at yes ⊢
  exact yes

theorem downBot : Down (.bot : HF.Formula r) 512 := by
  intro n Γ α D S p c σ s pt ns yes
  rw [Union.botAt] at yes ⊢
  exact yes

theorem upMem (i j : Fin r) : Up (.mem i j) (3*T) := by
  intro n Γ α D S p c σ s pt ns yes
  rw [atomicAt] at yes ⊢
  exact pad ((s.atoms pt (ns i) (ns j)).right.right.ap yes).pf (by decide)

theorem downMem (i j : Fin r) : Down (.mem i j) (3*T) := by
  intro n Γ α D S p c σ s pt ns yes
  rw [atomicAt] at yes ⊢
  exact pad ((s.atoms pt (ns i) (ns j)).right.left.ap yes).pf (by decide)

theorem upEq (i j : Fin r) : Up (.eq i j) (3*T) := by
  intro n Γ α D S p c σ s pt ns yes
  rw [eqTr] at yes ⊢
  exact pad ((s.atoms pt (ns i) (ns j)).left.right.ap yes).pf (by decide)

theorem downEq (i j : Fin r) : Down (.eq i j) (3*T) := by
  intro n Γ α D S p c σ s pt ns yes
  rw [eqTr] at yes ⊢
  exact pad ((s.atoms pt (ns i) (ns j)).left.left.ap yes).pf (by decide)

private theorem earlyJoin (s : State Γ α D S) (pt : Literal.Point Γ α p c)
    (vb : Pf Γ (Force.valid (sourceSite α D S) b) 512)
    (vu : Pf Γ (Force.valid (sourceSite α D S) u) 512)
    (ub : Pf Γ (edge (sourceSite α D S) u b) 512)
    (bc : Pf Γ (edge (sourceSite α D S) b c) 512) :
    Pf Γ (edge (sourceSite α D S) u c) (3*T+5) := by
  let P := Force.valid (sourceSite α D S) c
  have i := Force.addContext Γ P
  have r := Force.join (w:=sourceSite α D S) (p:=c) (q:=b) (u:=u) (s.map i).old
    (get List.mem_cons_self) (pad (Order.extra P vb) (by decide))
    (pad (Order.extra P vu) (by decide)) (pad (Order.extra P ub) (by decide))
    (pad (Order.extra P bc) (by decide))
  exact pad (r.inlineProof (s.valid pt)) (by decide)

private theorem earlyDown (s : State Γ α D S) (pt : Literal.Point Γ α p c)
    (sm : depth A ≤ 1000)
    (vb : Pf Γ (Force.valid (sourceSite α D S) b) 512)
    (pb : Pf Γ (edge (targetSite α) p b) T)
    (yes : Pf Γ (tr (sourceSite α D S) b σ A) 512) :
    Pf Γ (tr (sourceSite α D S) c σ A) (6*T) := by
  let P := Force.valid (sourceSite α D S) c
  let Q := edge (sourceSite α D S) c b
  let Ξ := Q :: P :: Γ
  have i : Force.extend id Γ Ξ := Atoms.EqLogic.keep fun _ m => .tail _ (.tail _ m)
  have r := Force.down (w:=sourceSite α D S) (p:=b) (q:=c) (s.map i).old
    (sm.trans (by decide)) (pad (carryValid i vb) (by decide))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (carryTr i yes)
  have l := s.project pt (pad vb (by decide)) pb
  exact pad ((r.inlineProof (Order.extra P l)).inlineProof (s.valid pt)) (by unfold T; omega)

/-- A comparison may carry additional hypotheses, such as the upper
listing. Logical rules need the ordinary state and the ability to move
the complete state along a context extension. -/
structure StateFamily where
  frame : ∀ {n}, List (HF.Formula n) → (Fin 19 → Fin n) → Fin n → Fin n → Prop
  base : ∀ {n Γ α D S}, frame (n:=n) Γ α D S → State Γ α D S
  map : ∀ {n m Γ Δ α D S} {f : Fin n → Fin m},
    frame Γ α D S → Force.extend f Γ Δ → frame Δ (f ∘ α) (f D) (f S)

namespace StateFamily
variable (C : StateFamily)
open private Cross.reset from Hub.CodeSiteRankCollection

def Up (A : HF.Formula r) (d : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p c : Fin n} {σ : Fin r → Fin n},
    C.frame Γ α D S → Literal.Point Γ α p c → Names Γ S σ →
    Pf Γ (tr (sourceSite α D S) c σ A) 512 → Pf Γ (tr (targetSite α) p σ A) d

def Down (A : HF.Formula r) (d : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p c : Fin n} {σ : Fin r → Fin n},
    C.frame Γ α D S → Literal.Point Γ α p c → Names Γ S σ →
    Pf Γ (tr (targetSite α) p σ A) 512 → Pf Γ (tr (sourceSite α D S) c σ A) d

theorem Up.take (a : Up C A d) (sz : depth A ≤ 1000)
    (s : C.frame Γ α D S) (pt : Literal.Point Γ α p c) (hσ : Names Γ S σ)
    (yes : Pf Γ (tr (sourceSite α D S) c σ A) h) :
    Pf Γ (tr (targetSite α) p σ A) (max d h+3) := by
  have i := Force.addContext Γ (tr (sourceSite α D S) c σ A)
  exact Cross.reset sz yes (a (C.map (f:=id) s i) (pt.map i) (hσ.map i) (get List.mem_cons_self))

theorem Down.take (a : Down C A d) (sz : depth A ≤ 1000)
    (s : C.frame Γ α D S) (pt : Literal.Point Γ α p c) (hσ : Names Γ S σ)
    (yes : Pf Γ (tr (targetSite α) p σ A) h) :
    Pf Γ (tr (sourceSite α D S) c σ A) (max d h+3) := by
  have i := Force.addContext Γ (tr (targetSite α) p σ A)
  exact Cross.reset sz yes (a (C.map (f:=id) s i) (pt.map i) (hσ.map i) (get List.mem_cons_self))

theorem upBot : Up C (.bot : HF.Formula r) 512 :=
  fun s => Cross.upBot (C.base s)

theorem downBot : Down C (.bot : HF.Formula r) 512 :=
  fun s => Cross.downBot (C.base s)

theorem upImp (a : Down C A d) (b : Up C B h) (sm : depth (A.imp B) ≤ 1000) :
    Up C (A.imp B) (max (max d h) (3*T)+200) := by
  intro n Γ α D S p c σ s pt ns yes
  refine pad (belowI (d:=max (max d h) (3*T)+180) (sm.trans (by decide)) ?_) (by omega)
  intro m Δ f i q v l x
  let P := tr (targetSite (f ∘ α)) q (f ∘ σ) B
  let Q := P.imp .bot
  have j := Force.addContext Δ Q
  have t : Pf (Q :: Δ) .bot (max (max d h) (3*T)+120) := by
    refine pad (((C.base s).map i |>.map j).cut (p:=q) (d:=max (max d h) (3*T)+20)
      (pad (Order.extra Q v) (by decide)) ?_) (by unfold T; omega)
    intro k Θ g o u qt
    have r := comp j o
    have z := comp i r
    have m := C.map s z
    have f' := (C.base m).restrict (pt.map z) qt (pad (carryEdge r l) (by decide))
    have arg := a m qt (ns.map z) (carryTr r x)
    have old := Force.mp (e:=max d (3*T)) (sm.trans (by decide)) (carryTr z yes)
      (pad ((C.base m).valid qt) (by unfold T; omega)) (pad f' (by unfold T; omega))
      (pad arg (by omega))
    have now := b.take C (by rw [depth] at sm; omega) m qt (ns.map z) old
    have no : Pf (Q :: Δ) Q 0 := get List.mem_cons_self
    have bad := carry o no
    unfold Q P at bad
    rw [rename,tr,Line.Ground.renameTranslate] at bad
    unfold tr at now
    exact pad (ap bad now) (by unfold T; omega)
  apply t.impI.classical.enlarge _ (by omega)
  have sz : depth P ≤ 86+4*depth B := by unfold P tr; exact Line.Ground.depth_bound ..
  rw [depth] at sm
  simp only [Q,price,depth,K]
  omega

private theorem dispute (a : Up C A d) (b' : Down C B h) (sm : depth (A.imp B) ≤ 1000)
    (s : C.frame Γ α D S) (pt : Literal.Point Γ α p c) (ns : Names Γ S σ)
    (yes : Pf Γ (tr (targetSite α) p σ (A.imp B)) 512)
    (vu : Pf Γ (Force.valid (sourceSite α D S) b) 512)
    (uc : Pf Γ (edge (sourceSite α D S) b c) T)
    (arg : Pf Γ (tr (sourceSite α D S) b σ A) (2*T))
    (no : Pf Γ (tr (sourceSite α D S) b σ (N B)) 512) :
    Pf Γ .bot (max (max d h) (8*T)+180) := by
  let P := tr (sourceSite α D S) b σ A
  have j := Force.addContext Γ P
  have z : Pf (P :: Γ) (tr (sourceSite α D S) b σ A) 512 := get List.mem_cons_self
  have r : Pf (P :: Γ) .bot (max (max d h) (8*T)+160) := by
    refine pad (((C.base s).map j).joint (d:=max (max d h) (8*T)+90) (pt.map j)
      (b:=b) (Order.extra P uc) ?_) (by unfold T; omega)
    intro m Δ f i q v l w
    have ji := comp j i
    refine pad (((C.base s).map ji).cut (d:=max (max d h) (8*T)+40)
      (p:=q) v ?_) (by unfold T; omega)
    intro k Θ g o u qt
    have io := comp i o
    have jo := comp ji o
    have t := C.map s jo
    have sz : depth A ≤ 1000 := by rw [depth] at sm; omega
    have sz' : depth B ≤ 1000 := by rw [depth] at sm; omega
    have x := earlyDown (C.base t) qt sz (carryValid jo vu) (carryEdge o w) (carryTr io z)
    have now := a.take C sz t qt (ns.map jo) x
    have ans := Force.mp (e:=max d (6*T)+3) (sm.trans (by decide)) (carryTr jo yes)
      (pad qt.live (by unfold T; omega)) (pad (carryEdge o l) (by unfold T; omega)) now
    have old := b'.take C sz' t qt (ns.map jo) ans
    have zu := (C.base t).project qt (pad (carryValid jo vu) (by decide)) (carryEdge o w)
    have bad := Force.mp (a:=B) (b:=.bot) (e:=max (max d h) (8*T)+15)
      (by simp only [depth,Force.B]; omega) (carryTr jo no)
      (pad ((C.base t).valid qt) (by unfold T; omega)) (pad zu (by unfold T; omega))
      (pad old (by unfold T; omega))
    rw [Union.botAt] at bad
    exact pad bad (by unfold T; omega)
  apply (arg.cut r).enlarge _ (by unfold T; omega)
  have sz : depth (tr (sourceSite α D S) b σ A) ≤ 86+4*depth A := by
    unfold tr
    exact Line.Ground.depth_bound ..
  rw [depth] at sm
  simp only [K,price,depth]
  omega

theorem downImp (a : Up C A d) (b' : Down C B h) (sm : depth (A.imp B) ≤ 1000) :
    Down C (A.imp B) (max (max d h) (8*T)+82000) := by
  intro n Γ α D S p c σ s pt ns yes
  refine pad (belowI (d:=max (max d h) (8*T)+81900) (sm.trans (by decide)) ?_) (by omega)
  intro m Δ f i b v l x
  have sb : depth B ≤ 1000 := by rw [depth] at sm; omega
  have sa : depth A ≤ 1000 := by rw [depth] at sm; omega
  refine pad (smallStable ((C.base s).map i).old v sb
    (belowI (d:=max (max d h) (8*T)+200) (by simp only [depth,Force.B]; omega) ?_))
    (by unfold T; omega)
  intro k Θ g j u vu ub no
  rw [Union.botAt]
  have ij := comp i j
  have t := C.map s ij
  have arg := Force.down (C.base t).old (sa.trans (by decide)) (pad (carryValid j v) (by decide))
    (pad vu (by decide)) (pad ub (by decide)) (carryTr j x)
  have uc := earlyJoin (b:=g b) (u:=u) (C.base t) (pt.map ij) (carryValid j v) vu ub (carryEdge j l)
  let P := edge (sourceSite (g ∘ f ∘ α) (g (f D)) (g (f S))) u (g (f c))
  have o := Force.addContext Θ P
  have r := dispute C (b:=u) a b' sm (C.map t o) ((pt.map ij).map o) ((ns.map ij).map o)
    (Order.extra P (carryTr ij yes)) (Order.extra P vu) (get List.mem_cons_self)
    (pad (Order.extra P arg) (by unfold T; omega)) (Order.extra P no)
  exact (uc.cut r).enlarge (of_decide_eq_true rfl) (by unfold T; omega)

theorem downAll {A : HF.Formula (r+1)} (a : Down C A d) (sz : depth (.all A) ≤ 1000) :
    Down C (.all A) (max d (5*T) + 12) := by
  intro n Γ α D S p c σ s pt ns yes
  refine pad (forallI (d:=max d (5*T)+6) (sz.trans (by decide)) ?_) (by omega)
  intro m Δ f i z h
  have l : Pf Δ (.mem z (f S)) T := pad h (by decide)
  have y := Force.allE (sz.trans (by decide)) (carryTr i yes) (((C.base s).map i).live l)
  exact pad (a.take C (by rw [depth] at sz; omega) (C.map s i) (pt.map i)
    ((ns.map i).add l) y) (by unfold T; omega)

theorem Up.raise (a : Up C A d) (l : d ≤ h) : Up C A h :=
  fun s p n v => pad (a s p n v) l

theorem Down.raise (a : Down C A d) (l : d ≤ h) : Down C A h :=
  fun s p n v => pad (a s p n v) l

theorem upNot (a : Down C A d) (sm : depth (N A) ≤ 1000) :
    Up C (N A) (max d (3*T)+200) :=
  Up.raise C (upImp C a (upBot C) sm) (by unfold T;omega)

theorem downNot (a : Up C A d) (sm : depth (N A) ≤ 1000) :
    Down C (N A) (max d (8*T)+82000) :=
  Down.raise C (downImp C a (downBot C) sm) (by unfold T;omega)

theorem upAnd (a : Up C A d) (b : Up C B h) (sm : depth (andF A B) ≤ 1000) :
    Up C (andF A B) (max (max d h) (8*T)+165000) := by
  have sz : depth (N (A.imp (N B))) ≤ 1000 := sm
  simp only [depth] at sz
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upNot C (downImp C a (downNot C b (by simp only [depth]; omega))
    (by simp only [depth]; omega)) sm s pt ns yes) (by unfold T; omega)

theorem downAnd (a : Down C A d) (b : Down C B h) (sm : depth (andF A B) ≤ 1000) :
    Down C (andF A B) (max (max d h) (8*T)+165000) := by
  have sz : depth (N (A.imp (N B))) ≤ 1000 := sm
  simp only [depth] at sz
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downNot C (upImp C a (upNot C b (by simp only [depth]; omega))
    (by simp only [depth]; omega)) sm s pt ns yes) (by unfold T; omega)

theorem upEx {A : HF.Formula (r+1)} (a : Up C A d) (sm : depth (ex A) ≤ 1000) :
    Up C (ex A) (max d (8*T)+83000) := by
  have sz : depth (N (.all (N A))) ≤ 1000 := sm
  simp only [depth] at sz
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upNot C (downAll C (downNot C a (by simp only [depth]; omega))
    (by simp only [depth]; omega)) sm s pt ns yes) (by unfold T; omega)

end StateFamily

private def view : StateFamily := ⟨@State, fun s => s, fun s i => s.map i⟩

theorem upImp (a : Down A d) (b : Up B h) (sm : depth (A.imp B) ≤ 1000) :
    Up (A.imp B) (max (max d h) (3*T)+200) := StateFamily.upImp view a b sm

theorem downImp (a : Up A d) (b' : Down B h) (sm : depth (A.imp B) ≤ 1000) :
    Down (A.imp B) (max (max d h) (8*T)+82000) := StateFamily.downImp view a b' sm

theorem downAll {A : HF.Formula (r+1)} (a : Down A d) (sz : depth (.all A) ≤ 1000) :
    Down (.all A) (max d (5*T) + 12) := StateFamily.downAll view a sz

theorem Up.raise (a : Up A d) (l : d ≤ h) : Up A h := StateFamily.Up.raise view a l

theorem Down.raise (a : Down A d) (l : d ≤ h) : Down A h := StateFamily.Down.raise view a l

theorem upNot (a : Down A d) (sm : depth (N A) ≤ 1000) :
    Up (N A) (max d (3*T)+200) := StateFamily.upNot view a sm

theorem downNot (a : Up A d) (sm : depth (N A) ≤ 1000) :
    Down (N A) (max d (8*T)+82000) := StateFamily.downNot view a sm

theorem upAnd (a : Up A d) (b : Up B h) (sm : depth (andF A B) ≤ 1000) :
    Up (andF A B) (max (max d h) (8*T)+165000) := StateFamily.upAnd view a b sm

theorem downAnd (a : Down A d) (b : Down B h) (sm : depth (andF A B) ≤ 1000) :
    Down (andF A B) (max (max d h) (8*T)+165000) := StateFamily.downAnd view a b sm

theorem upEx {A : HF.Formula (r+1)} (a : Up A d) (sm : depth (ex A) ≤ 1000) :
    Up (ex A) (max d (8*T)+83000) := StateFamily.upEx view a sm

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLogic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionGuard
section


/-! # Representatives for guarded arguments -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt eqAt)
open private atomicAt from Hub.CodeSiteBuildRows
open private Union.botAt from Hub.CodeSiteRankPowerEntry
attribute [local irreducible] memAt eqAt

/-- If the guard holds, the new slot has a representative in the old
domain at a refinement. Use the representative by refutation. -/
def Guard (G : HF.Formula (r+1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p x : Fin n} {σ : Fin r → Fin n}
    {k : Nat}, 32*T ≤ k → State Γ α D S → Names Γ S σ →
    Pf Γ (Force.valid (targetSite α) p) 512 → Pf Γ (named (targetSite α) x) 512 →
    Pf Γ (tr (targetSite α) p (Fin.cases x σ) G) (2*T) →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q y, Pf Δ (Force.valid (targetSite (f ∘ α)) q) 512 →
        Pf Δ (edge (targetSite (f ∘ α)) q (f p)) (T+5) →
        Pf Δ (.mem y (f S)) T → Pf Δ (eqAt (targetSite (f ∘ α)) q (f x) y) 512 →
        Pf Δ .bot k) → Pf Γ .bot (k+5000)

theorem State.child (s : State Γ α D S) (m : Pf Γ (.mem x S) T)
    (act : Pf Γ (Atoms.EqLogic.active (targetSite α) p y x) 512) :
    Pf Γ (.mem y S) (2*T) := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  have t : Literal.Scope Γ (earlyTheory Ω) α D S x :=
    ⟨oldHead e,paidCollection Ω,a.carrier,s.desc,pad a.namesAt (by decide),m⟩
  exact t.activeName (A:=targetSite α) (p:=p) (pad act (by decide))

theorem guardMem (l : Fin r) : Guard (.mem 0 l.succ) := by
  intro n Γ α D S p x σ k hk s ns v _ yes go
  rw [atomicAt] at yes
  have refl := Force.self s.last.order (pad v (by decide))
  refine pad (Foundation.witness (k:=k+3) (x:=x) (y:=σ l) yes
    (pad v (by decide)) refl ?_) (by unfold T at *; omega)
  intro m Δ f i q y vq lq act eq
  have child := (s.map i).child (p:=q) (y:=y) (carry i (ns l)) act
  let P := HF.Formula.mem y (f S)
  have j := Force.addContext Δ P
  have bad := go (comp i j) q y (Order.extra P vq) (pad (Order.extra P lq) (by decide))
    (get List.mem_cons_self) (Order.extra P eq)
  exact (child.cut bad).enlarge (of_decide_eq_true rfl) (by unfold T at *; omega)

theorem guardEither (i j : Fin r) : Guard (orF (.eq 0 i.succ) (.eq 0 j.succ)) := by
  intro n Γ α D S p x σ k hk s ns v _ yes go
  have no : Pf Γ (tr (targetSite α) p (Fin.cases x σ) (N (.eq 0 i.succ))) (k+10) := by
    refine belowI (d:=k) (of_decide_eq_true rfl) ?_
    intro m Δ f l q vq qp eq
    rw [Union.botAt]
    rw [eqTr] at eq
    exact go l q (f (σ i)) vq (pad qp (by decide)) (carry l (ns i)) eq
  have refl := Force.self s.last.order (pad v (by decide))
  have right := Force.mp (a:=N (.eq 0 i.succ)) (b:=.eq 0 j.succ)
    (e:=k+10) (of_decide_eq_true rfl) yes (pad v (by unfold T at hk; omega))
    (pad refl (by unfold T at hk ⊢; omega)) no
  rw [eqTr] at right
  let P := eqAt (targetSite α) p x (σ j)
  have l := Force.addContext Γ P
  have bad := go l p (σ j) (Order.extra P v) (pad (Order.extra P refl) (by decide))
    (Order.extra P (ns j)) (get List.mem_cons_self)
  apply (right.cut bad).enlarge _ (by unfold T at hk ⊢; omega)
  have sm : depth (eqAt (targetSite α) p (Fin.cases x σ 0)
      (Fin.cases x σ j.succ)) ≤ 86 := Atoms.EqLogic.eqDepth ..
  simp only [price,K,depth]
  omega

def Inclusion (α : Fin 19 → Fin n) (S : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 S.succ) (.mem 0 (α 16).succ))

theorem State.inclusion (s : State Γ α D S) : Pf Γ (Inclusion α S) (5*T+6) := by
  let P := HF.Formula.mem 0 S.succ
  have i := Order.added P Γ
  have t := (s.map i).live (x:=0) (get List.mem_cons_self)
  exact t.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

theorem nameOfInclusion (h : Pf Γ (Inclusion α S) 0)
    (m : Pf Γ (.mem x S) T) : Pf Γ (named (targetSite α) x) (T+64) := by
  have k := Hit.mk h (show depth (Inclusion α S) ≤ 430 from of_decide_eq_true rfl)
  exact pad ((k.atSlot x).ap m).pf (by decide)

theorem changed (s : State Γ α D S) (ns : Names Γ S σ) (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (nx : Pf Γ (named (targetSite α) x) 512) (ny : Pf Γ (.mem y S) T)
    (eq : Pf Γ (eqAt (targetSite α) p x y) 512)
    {G : HF.Formula (r+1)} (sm : depth G ≤ 1000)
    (yes : Pf Γ (tr (targetSite α) p (Fin.cases y σ) G) d) :
    Pf Γ (tr (targetSite α) p (Fin.cases x σ) G) (max d (32*T)+34000) := by
  let P := Inclusion α S
  have i := Force.addContext Γ P
  have h : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have a := (s.map i).last
  have u : Pf (P :: Γ) (Force.valid (targetSite α) p) 512 := Order.extra P v
  have names : ∀ j, Pf (P :: Γ) (named (targetSite α) (σ j)) (T+64) :=
    fun j => nameOfInclusion h (Order.extra P (ns j))
  have l : Force.Related (P :: Γ) (targetSite α) p (Fin.cases x σ) (Fin.cases y σ) (2^249) := by
    apply Force.Congruence.relate a.congruence (pad u (by decide))
    · exact Fin.cases (pad (Order.extra P nx) (by decide)) names
    · exact Fin.cases (nameOfInclusion h (Order.extra P ny)) names
    · refine Fin.cases (pad (Order.extra P eq) (by decide)) ?_
      exact fun j => pad (ap (a.here.refl p (σ j)) u) (by decide)
  have r := l.flip.transfer a.order a.congruence le_rfl (pad u (by decide))
    (sm.trans (by decide))
  have z := ap r (Order.extra P yes)
  apply (s.inclusion.cut z).enlarge _ (by unfold T; omega)
  have sz : depth (tr (targetSite α) p (Fin.cases x σ) G) ≤ 86 + 4*depth G := by
    unfold tr
    exact Line.Ground.depth_bound ..
  have sp : depth (Inclusion α S) ≤ 430 := of_decide_eq_true rfl
  simp only [K,price,depth]
  omega

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionGuard

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionOver
section


/-! # Universal quantification with an old representative -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (eqAt)
open private Union.botAt from Hub.CodeSiteRankPowerEntry
attribute [local irreducible] eqAt

variable {G H : HF.Formula (r+1)}

def Over (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (S p : Fin n)
    (σ : Fin r → Fin n) (G : HF.Formula (r+1)) (d : Nat) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ y, Pf Δ (.mem y (f S)) T →
    Pf Δ (tr (targetSite (f ∘ α)) (f p) (Fin.cases y (f ∘ σ)) G) d

theorem Over.lower {q : Fin m} (a : Over Γ α S p σ G d) (sm : depth G ≤ 1000)
    (s : State Γ α D S) (v : Pf Γ (Force.valid (targetSite α) p) T)
    (i : Force.extend f Γ Δ) (vq : Pf Δ (Force.valid (targetSite (f ∘ α)) q) 512)
    (qp : Pf Δ (edge (targetSite (f ∘ α)) q (f p)) (T+5)) :
    Over Δ (f ∘ α) (f S) q (f ∘ σ) G (max d T+10000) := by
  intro k Θ g j y h
  have t := a (comp i j) y h
  have u := Force.down (s.map (comp i j)).last.order (sm.trans (by decide))
    (carryValid (comp i j) v) (pad (carryValid j vq) (by decide)) (carryEdge j qp) t
  exact pad u (by omega)

theorem overAll (a : Up G d) (sm : depth (.all G) ≤ 1000)
    (s : State Γ α D S) (pt : Literal.Point Γ α p c) (ns : Names Γ S σ)
    (yes : Pf Γ (tr (sourceSite α D S) c σ (.all G)) 512) :
    Over Γ α S p σ G (max d T+6) := by
  intro m Δ f i y l
  have t := Force.allE (x:=y) (sm.trans (by decide)) (carryTr i yes) l
  exact pad (a.take (by rw [depth] at sm;omega) (s.map i) (pt.map i)
    ((ns.map i).add l) t) (by unfold T;omega)

theorem insertMap (x : Fin n) (σ : Fin r → Fin n) (f : Fin n → Fin m) :
    f ∘ Fin.cases x σ = Fin.cases (f x) (f ∘ σ) :=
  funext (Fin.cases rfl fun _ => rfl)

private theorem solveGuard (z : Over Γ α S p σ (G.imp H) d)
    (sm : depth (G.imp H) ≤ 1000) (guard : Guard G)
    (s : State Γ α D S) (ns : Names Γ S σ)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (nx : Pf Γ (named (targetSite α) x) 512)
    (g : Pf Γ (tr (targetSite α) p (Fin.cases x σ) G) (2*T))
    (no : Pf Γ (tr (targetSite α) p (Fin.cases x σ) (N H)) 512) :
    Pf Γ .bot (max d (32*T)+70000) := by
  refine pad (guard (k:=max d (32*T)+60000) (by omega) s ns vp nx g ?_) (by omega)
  intro m Δ f i q y vq qp ny eq
  have h : Over Δ (f ∘ α) (f S) q (f ∘ σ) (G.imp H) (max d T+10000) := z.lower sm s (pad vp (by decide)) i vq qp
  have l : Pf Δ (tr (targetSite (f ∘ α)) q (Fin.cases y (f ∘ σ)) (G.imp H))
      (max d T+10000) :=
    h (Force.sameContext Δ) y ny
  have t := changed (s.map i) (ns.map i) vq (carry i nx) ny eq sm l
  have x' := carryTr i g
  have no' := carryTr i no
  rw [insertMap] at x' no'
  have arg := Force.down (s.map i).last.order (a:=G) (by rw [depth] at sm; unfold Force.B; omega)
    (pad (carryValid i vp) (by decide)) (pad vq (by decide)) qp x'
  have self := Force.self (s.map i).last.order (pad vq (by decide))
  rw [depth] at sm
  have y' := Force.mp (a:=G) (b:=H) (e:=3*T) (by rw [depth]; unfold Force.B; omega)
    t (pad vq (by decide)) (pad self (by decide)) (pad arg (by unfold T;omega))
  exact pad (contradict (by omega) vq qp no' y') (by unfold T; omega)

theorem overImp (z : Over Γ α S p σ (G.imp H) d)
    (sm : depth (G.imp H) ≤ 1000) (guard : Guard G)
    (s : State Γ α D S) (ns : Names Γ S σ)
    (vp : Pf Γ (Force.valid (targetSite α) p) T) :
    Pf Γ (tr (targetSite α) p σ (.all (G.imp H))) (max d (32*T)+175000) := by
  have a : depth G ≤ 1000 := by rw [depth] at sm; omega
  have b : depth H ≤ 1000 := by rw [depth] at sm; omega
  refine pad (forallI (d:=max d (32*T)+174000)
    (by rw [depth]; unfold Force.B;omega) ?_) (by omega)
  intro m Δ f i x nx
  refine pad (belowI (d:=max d (32*T)+173000) (sm.trans (by decide)) ?_) (by omega)
  intro k Ξ g j q vq qp arg
  have c := comp i j
  have t : Over Ξ (g ∘ f ∘ α) (g (f S)) q ((g ∘ f) ∘ σ) (G.imp H) (max d T+10000) :=
    z.lower sm s vp c vq (pad qp (by decide))
  rw [insertMap] at arg ⊢
  refine pad (smallStable (s.map c).last.order vq b
    (belowI (d:=max d (32*T)+91000) (by simp only [depth,Force.B]; omega) ?_))
    (by unfold T; omega)
  intro l Θ h o u vu uq no
  have t' : Over Θ (h ∘ g ∘ f ∘ α) (h (g (f S))) u (h ∘ (g ∘ f) ∘ σ)
      (G.imp H) (max (max d T+10000) T+10000) :=
    t.lower sm (s.map c) (pad vq (by decide)) o vu (pad uq (by decide))
  have z' := Force.down (s.map (comp c o)).last.order (a.trans (by decide))
    (pad (carryValid o vq) (by decide)) (pad vu (by decide))
    (pad uq (by decide)) (carryTr o arg)
  rw [insertMap] at z' no
  rw [Union.botAt]
  exact pad (solveGuard t' sm guard (s.map (comp c o)) (ns.map (comp c o)) vu
    (carry (comp j o) nx) (pad z' (by unfold T;omega)) no) (by unfold T;omega)

theorem upGuard (guard : Guard G) (a : Down G d) (b : Up H h)
    (sm : depth (.all (G.imp H)) ≤ 1000) :
    Up (.all (G.imp H)) (max (max d h) (32*T)+176000) := by
  intro n Γ α D S p c σ s pt ns yes
  have q : depth (G.imp H) ≤ 1000 := by rw [depth] at sm; omega
  exact pad (overImp (overAll (upImp a b q) sm s pt ns yes)
    q guard s ns pt.live) (by unfold T;omega)

theorem downEx (guard : Guard G) (a : Down G d) (sm : depth (ex G) ≤ 1000) :
    Down (ex G) (max d (32*T)+260000) := by
  intro n Γ α D S p c σ s pt ns yes
  have q : depth (N (.all (N G))) ≤ 1000 := sm
  simp only [depth] at q
  exact pad (downNot (upGuard guard a upBot (by simp only [depth]; omega))
    sm s pt ns yes) (by unfold T;omega)

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionOver

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionPair
section


/-! # Ascending doubletons, graph entries and bounds -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

variable {G H : HF.Formula (r+1)} {w : Site n}

private theorem split (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) (2*T))
    (sm : depth (.all (andF G H)) ≤ 1000)
    (yes : Pf Γ (tr w p σ (.all (andF G H))) 512) :
    Pf Γ (tr w p σ (.all G)) (4*T) ∧ Pf Γ (tr w p σ (.all H)) (4*T) := by
  let P := Force.valid w p
  have i := Force.addContext Γ P
  have vp : Pf (P :: Γ) P 512 := get List.mem_cons_self
  have src := Order.extra P yes
  have sx := sm
  rw [depth,GraphKit.depth_and] at sx
  constructor
  · refine pad (Deriv.inlineProof (d:=2*T) ?_ v) (by decide)
    refine pad (forallI (d:=T+82000) (by rw [depth]; unfold Force.B;omega) ?_) (by decide)
    intro m Δ f j x nx
    have arg := Force.allE (sm.trans (by decide)) (carryTr j src) nx
    exact pad (firstAt (L.map (comp i j)) (carryValid j vp) (by omega) (by omega) arg) (by decide)
  · refine pad (Deriv.inlineProof (d:=2*T) ?_ v) (by decide)
    refine pad (forallI (d:=T+92000) (by rw [depth]; unfold Force.B;omega) ?_) (by decide)
    intro m Δ f j x nx
    have arg := Force.allE (sm.trans (by decide)) (carryTr j src) nx
    exact pad (secondAt (L.map (comp i j)) (carryValid j vp) (by omega) (by omega) arg) (by decide)

private theorem merge (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) T)
    (sm : depth (.all (andF G H)) ≤ 1000)
    (a : Pf Γ (tr w p σ (.all G)) d) (b : Pf Γ (tr w p σ (.all H)) d) :
    Pf Γ (tr w p σ (.all (andF G H))) (T + max d T + 9200) := by
  let P := Force.valid w p
  have i := Force.addContext Γ P
  have vp : Pf (P :: Γ) P 512 := get List.mem_cons_self
  have sx := sm
  rw [depth,GraphKit.depth_and] at sx
  refine pad (Deriv.inlineProof (d:=max d T+9190) ?_ v) (by omega)
  refine pad (forallI (d:=max d T+9180) (sm.trans (by decide)) ?_) (by omega)
  intro m Δ f j x nx
  have l := Force.allE (u:=G) (by rw [depth]; unfold Force.B;omega) (carryTr (comp i j) a) nx
  have t := Force.allE (u:=H) (by rw [depth]; unfold Force.B;omega) (carryTr (comp i j) b) nx
  exact pad (Decide.both (L.map (comp i j)) (carryValid j vp) (by omega) (by omega)
    l t) (by unfold T; omega)

theorem upEither (i j : Fin r) : Up (orF (.eq 0 i.succ) (.eq 0 j.succ)) (9*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upImp (downNot (upEq 0 i.succ) (of_decide_eq_true rfl))
    (upEq 0 j.succ) (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem downEither (i j : Fin r) : Down (orF (.eq 0 i.succ) (.eq 0 j.succ)) (9*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downImp (upNot (downEq 0 i.succ) (of_decide_eq_true rfl))
    (downEq 0 j.succ) (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem upPair (i j l : Fin r) : Up (doubleton i j l) (35*T) := by
  intro n Γ α D S p c σ s pt ns yes
  let G : HF.Formula (r+1) := .mem 0 l.succ
  let H : HF.Formula (r+1) := orF (.eq 0 i.succ) (.eq 0 j.succ)
  have sm : depth (.all (andF (G.imp H) (H.imp G))) ≤ 1000 := of_decide_eq_true rfl
  obtain ⟨a,b⟩ := split s.old (s.valid pt) sm yes
  have m : Up (.all (G.imp H)) (33*T) :=
    Up.raise (upGuard (guardMem l) (downMem 0 l.succ) (upEither i j)
      (of_decide_eq_true rfl)) (by decide)
  have t : Up (.all (H.imp G)) (33*T) :=
    Up.raise (upGuard (guardEither i j) (downEither i j) (upMem 0 l.succ)
      (of_decide_eq_true rfl)) (by decide)
  exact pad (merge s.last.order pt.live sm (m.take (of_decide_eq_true rfl) s pt ns a)
    (t.take (of_decide_eq_true rfl) s pt ns b)) (by decide)

theorem downPair (i j l : Fin r) : Down (doubleton i j l) (10*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downAll (downAnd
    (downImp (upMem 0 l.succ) (downEither i j) (of_decide_eq_true rfl))
    (downImp (upEither i j) (downMem 0 l.succ) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem upOrdered (i j l : Fin r) : Up (VonNeumannArithmetic.ordered i j l) (36*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upEx (upEx (upAnd (upPair i.succ.succ i.succ.succ 1)
    (upAnd (upPair i.succ.succ j.succ.succ 0) (upPair 1 0 l.succ.succ)
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem upEntry (l i j : Fin r) : Up (entry l i j) (37*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upEx (upAnd (upOrdered i.succ j.succ 0) (upMem 0 l.succ)
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem upCollect (l i j : Fin r) : Up (Prepared.Tag.collectOn l i j) (38*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upGuard (guardMem i) (downMem 0 i.succ)
    (upEx (upAnd (upMem 0 j.succ.succ) (upEntry l.succ.succ 1 0)
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem upBound : Up bound (39*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upEx (upAnd (upMem (r:=4) 0 3) (upCollect 1 2 0)
    (by decide)) (by decide) s pt ns yes) (by decide)

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionExpose
section


/-! # Membership guards inside an ordered pair -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt eqAt)
open private atomicAt from Hub.CodeSiteBuildRows
open private Union.botAt from Hub.CodeSiteRankPowerEntry
attribute [local irreducible] memAt eqAt
variable {w : Site n} {i j l : Fin r}

/-- An existential guard may expose its membership constraint only
after opening a conjunction or a second existential. -/
def ShowsMember (A : HF.Formula r) (i j : Fin r) (d : Nat) :=
  ∀ {n} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n} {σ : Fin r → Fin n},
    Foundation.Data Γ w → Pf Γ (Force.valid w p) 512 → Pf Γ (named w (σ i)) 512 →
    Pf Γ (tr w p σ A) (2*T) → Pf Γ (memAt w p (σ i) (σ j)) d

theorem memberShows (i j : Fin r) : ShowsMember (.mem i j) i j (2*T) := by
  intro n Γ w p σ _ _ _ h
  rw [atomicAt] at h
  exact h

theorem ShowsMember.right (v : ShowsMember B i j d)
    (sm : depth (andF A B) ≤ 1000) : ShowsMember (andF A B) i j (max d (3*T)+4) := by
  intro n Γ w p σ s vp n' h
  rw [GraphKit.depth_and] at sm
  have t := secondAt s.order vp (by omega) (by omega) h
  let P := tr w p σ B
  have a := Force.addContext Γ P
  have z := v (σ:=σ) (s.map a) (Order.extra P vp) (Order.extra P n') (get List.mem_cons_self)
  apply (t.cut z).enlarge _ (by unfold T; omega)
  have y : depth (tr w p σ B) ≤ 86 + 4*depth B := by
    unfold tr
    exact Line.Ground.depth_bound ..
  have l : depth (memAt (w.map id) p (σ i) (σ j)) ≤ 86 := by
    unfold memAt
    exact Atoms.Mem.memDepth (w.map id) p (σ i) (σ j)
  change max (max K (price ((tr w p σ B).imp (memAt (w.map id) p (σ i) (σ j))))) K ≤ K
  simp only [K,price,depth]
  omega

private theorem eitherAt (s : Foundation.Data Γ w) (_vp : Pf Γ (Force.valid w p) 512)
    (σ : Fin r → Fin n) (i j a : Fin r) (e : a = i ∨ a = j) :
    Pf Γ (tr w p (Fin.cases (σ a) σ) (orF (.eq 0 i.succ) (.eq 0 j.succ))) (2*T) := by
  refine pad (belowI (d:=T+500) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f k q v _ h
  have D := s.map k
  have z := ap (D.here.refl q (f (σ a))) v
  rcases e with e | e
  · subst i
    have no := Force.mp (a:=.eq 0 a.succ) (b:=.bot)
      (e:=T+100) (of_decide_eq_true rfl) h (pad v (by decide))
      (pad (Force.self D.order (pad v (by decide))) (by decide)) (by
        rw [eqTr]
        exact pad z (by decide))
    rw [Union.botAt] at no
    rw [eqTr]
    have sz := Atoms.EqLogic.eqDepth (w.map f) q (f (σ a)) (f (σ j))
    apply (Order.extra ((eqAt (w.map f) q (f (σ a)) (f (σ j))).imp .bot) no).impI.classical.enlarge _
      (by decide)
    simp only [K,price,depth]
    omega
  · subst j
    rw [eqTr]
    exact pad z (by decide)

theorem pairShows (i j l a : Fin r) (e : a = i ∨ a = j) :
    ShowsMember (doubleton i j l) a l (3*T) := by
  intro n Γ w p σ s vp n' h
  let A : HF.Formula (r+1) := .mem 0 l.succ
  let B : HF.Formula (r+1) := orF (.eq 0 i.succ) (.eq 0 j.succ)
  have g := Force.allE (u:=andF (A.imp B) (B.imp A)) (x:=σ a)
    (of_decide_eq_true rfl) h n'
  have t := secondAt s.order vp (of_decide_eq_true rfl) (of_decide_eq_true rfl) g
  have r := Force.mp (e:=2*T) (of_decide_eq_true rfl) t (pad vp (by decide))
    (pad (Force.self s.order (pad vp (by decide))) (by decide)) (eitherAt s vp σ i j a e)
  unfold A at r
  rw [atomicAt] at r
  exact pad r (by decide)

theorem ShowsMember.existsAt {G : HF.Formula (r+1)} (v : ShowsMember G i.succ j.succ d)
    (sm : depth (ex G) ≤ 1000) : ShowsMember (ex G) i j (max d (3*T)+81000) := by
  intro n Γ w p σ s vp n' h
  rw [← atomicAt w p σ i j]
  refine pad (smallStable s.order vp (of_decide_eq_true rfl)
    (belowI (d:=max d (3*T)+500) (of_decide_eq_true rfl) ?_)) (by unfold T; omega)
  intro m Δ f a q vq qp no
  have z : Pf Δ (tr (w.map f) q (f ∘ σ) (.all (N G))) (max d (3*T)+300) := by
    rw [GraphKit.depth_ex] at sm
    refine pad (forallI (d:=max d (3*T)+200)
      (by simp only [depth,Force.B]; omega) ?_) (by omega)
    intro k Θ g b y _
    refine pad (belowI (d:=max d (3*T)+100)
      (by simp only [depth,Force.B]; omega) ?_) (by omega)
    intro l Ξ r c t vt tq yes
    have bc := comp b c
    have ac := comp a bc
    have x := v (σ:=r ∘ Fin.cases (motive:=fun _ => Fin k) y (g ∘ f ∘ σ)) (s.map ac) vt
      (carry ac n') (pad yes (by decide))
    have now : Pf Ξ (tr (w.map (r ∘ g ∘ f)) t ((r ∘ g ∘ f) ∘ σ) (.mem i j)) d := by
      rw [atomicAt]
      exact x
    rw [Union.botAt]
    have denied := carryTr bc no
    exact pad (Decide.contradict (of_decide_eq_true rfl) vt tq denied now)
      (by unfold T; omega)
  exact pad (Force.mp (e:=max d (3*T)+300) (a:=.all (N G)) (b:=.bot)
    (sm.trans (by decide)) (carryTr a h) (pad vq (by unfold T;omega))
    (pad qp (by unfold T;omega)) z) (by unfold T; omega)

theorem guardShows {G : HF.Formula (r+1)} (v : ShowsMember G 0 j.succ d)
    (cost : d ≤ 32*T) : Guard G := by
  intro n Γ α D S p x σ k hk s ns vp nx yes go
  have m := v (σ:=Fin.cases (motive:=fun _ => Fin n) x σ) s.last vp nx yes
  have refl := Force.self s.last.order (pad vp (by decide))
  refine pad (Foundation.witness (k:=k+3) (x:=x) (y:=σ j) m
    (pad vp (by decide)) refl ?_) (by unfold T at hk cost ⊢; omega)
  intro l Δ f i q y vq lq act eq
  have child := (s.map i).child (p:=q) (y:=y) (carry i (ns j)) act
  let P := HF.Formula.mem y (f S)
  have o := Force.addContext Δ P
  have bad := go (comp i o) q y (Order.extra P vq) (pad (Order.extra P lq) (by decide))
    (get List.mem_cons_self) (Order.extra P eq)
  exact (child.cut bad).enlarge (of_decide_eq_true rfl) (by unfold T at hk ⊢; omega)

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionExpose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionFinish
section


/-! # Descending graph entries at the cut -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

private def pairRows (i j l : Fin r) :=
  andF (doubleton i.succ.succ i.succ.succ 1)
    (andF (doubleton i.succ.succ j.succ.succ 0) (doubleton 1 0 l.succ.succ))

private theorem eitherGuard (i j l : Fin r) (a : Fin (r+2)) (e : a = 1 ∨ a = 0) :
    ShowsMember (pairRows i j l) a l.succ.succ (3*T+8) := by
  unfold pairRows
  intro n Γ w p σ s vp nx yes
  exact ShowsMember.right (A:=doubleton i.succ.succ i.succ.succ 1)
    (ShowsMember.right (A:=doubleton i.succ.succ j.succ.succ 0)
      (pairShows 1 0 l.succ.succ a e)
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (σ:=σ) s vp nx yes

private theorem outerGuard (i j l : Fin r) : Guard (ex (pairRows i j l)) :=
  guardShows (j:=l) (ShowsMember.existsAt (G:=pairRows i j l) (i:=0) (j:=l.succ)
    (eitherGuard i j l 1 (.inl rfl)) (of_decide_eq_true rfl)) (by decide)

private theorem innerGuard (i j l : Fin r) : Guard (pairRows i j l) :=
  guardShows (j:=l.succ) (eitherGuard i j l 0 (.inr rfl)) (by decide)

theorem downOrdered (i j l : Fin r) : Down (VonNeumannArithmetic.ordered i j l) (33*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downEx (outerGuard i j l)
    (downEx (innerGuard i j l)
      (downAnd (downPair i.succ.succ i.succ.succ 1)
        (downAnd (downPair i.succ.succ j.succ.succ 0) (downPair 1 0 l.succ.succ)
          (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem downEntry (l i j : Fin r) : Down (entry l i j) (34*T) := by
  intro n Γ α D S p c σ s pt ns yes
  have guard : Guard (andF (VonNeumannArithmetic.ordered i.succ j.succ 0) (.mem 0 l.succ)) :=
    guardShows (j:=l) (ShowsMember.right (A:=VonNeumannArithmetic.ordered i.succ j.succ 0)
      (memberShows 0 l.succ)
      (of_decide_eq_true rfl)) (by decide)
  exact pad (downEx guard (downAnd (downOrdered i.succ j.succ 0) (downMem 0 l.succ)
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

def SignedAction (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {D},
      Pf Γ (Order.describes edgeF D (α 9)) 0 →
      ∀ (σ τ : Fin 3 → Fin n) (u : HF.Formula 3), (u = row ∨ u = Force.N bound) →
      (∀ i, Pf Γ (.mem (σ i) S) T) → (∀ i, Pf Γ (entry (α 5) (σ i) (τ i)) T) →
      Pf (Measure.Pinned.linked Γ (sourceSite α D S) (α 5))
        (Measure.Pinned.atImages (sourceSite α D S) (targetSite α) (α 5) σ τ u) (220*T)

def ListedAction (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {U}, Universe Γ α U W M →
    ∀ {L V}, Middle Γ α L V W M → Pf Γ (entry (α 5) U V) (60*T)

theorem graphComparison (h : Payment Ω) (images : SignedAction Ω) (listed : ListedAction Ω) :
    Comparison Ω := by
  refine ⟨images,listed,?_,?_⟩
  · intro n Γ α e W M A S a D p c d q σ ns yes
    have s : State Γ α D S := ⟨⟨Ω,W,M,A,h,e,a⟩,d,⟨σ 0,ns 0⟩⟩
    exact pad (Down.take (downEntry (r:=3) 2 0 1) (by decide) s q ns yes) (by decide)
  · intro n Γ α e W M A S a D p c d q σ ns yes
    have s : State Γ α D S := ⟨⟨Ω,W,M,A,h,e,a⟩,d,⟨σ 0,ns 0⟩⟩
    exact pad (Up.take upBound (by decide) s q ns yes) (by decide)

end Cross

theorem ofGraph {ps : List (HF.Formula 5)} (run : Upper.AtHead (Funded.inputs ps))
    (images : Cross.SignedAction (Funded.inputs ps)) (listed : Cross.ListedAction (Funded.inputs ps)) :
    Test (Funded.inputs ps) Prepared.Tag.collectionF :=
  ofComparison run Funded.collectionPaid (Cross.graphComparison Funded.collectionPaid images listed)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionFinish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrderSeek
section


/-! # Representatives along a forced membership path -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open private atomicAt from Hub.CodeSiteBuildRows
open private Union.botAt from Hub.CodeSiteRankPowerEntry
attribute [local irreducible] memAt eqAt
variable {w : Site n} {i j l : Fin r} {G : HF.Formula (r+1)}

/-- The contradictory continuation for a representative below p. -/
def Seeking (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (S p x : Fin n) (k : Nat) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q y, Pf Δ (Force.valid (targetSite (f ∘ α)) q) 512 →
      Pf Δ (edge (targetSite (f ∘ α)) q (f p)) 512 →
      Pf Δ (.mem y (f S)) T → Pf Δ (eqAt (targetSite (f ∘ α)) q (f x) y) 512 →
      Pf Δ .bot k

theorem Seeking.map (s : Seeking Γ α S p x k) (i : Force.extend f Γ Δ) :
    Seeking Δ (f ∘ α) (f S) (f p) (f x) k :=
  fun j => s (comp i j)

theorem Seeking.lower (s : Seeking Γ α S p x k) (a : State Γ α D S)
    (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (u : Pf Γ (Force.valid (targetSite α) q) 512)
    (l : Pf Γ (edge (targetSite α) q p) 512) :
    Seeking Γ α S q x (max k (2*T)+3) := by
  intro m Δ f i r y vr rq ny eq
  have link := Force.join (a.map i).last.order (pad (carryValid i v) (by decide))
    (pad (carryValid i u) (by decide)) (pad vr (by decide))
    (pad rq (by decide)) (pad (carryEdge i l) (by decide))
  let P := edge (targetSite (f ∘ α)) r (f p)
  have j := Force.addContext Δ P
  have bad := s (comp i j) r y (Order.extra P vr) (get List.mem_cons_self)
    (Order.extra P ny) (Order.extra P eq)
  exact (link.cut bad).enlarge (of_decide_eq_true rfl) (by unfold T; omega)

theorem Seeking.close (s : Seeking Γ α S p x k) (a : State Γ α D S)
    (v : Pf Γ (Force.valid (targetSite α) p) 512) (n : Pf Γ (.mem x S) T) :
    Pf Γ .bot (max k (2*T)+10) := by
  let P := edge (targetSite α) p p
  let Q := eqAt (targetSite α) p x x
  have i := comp (Force.addContext Γ P) (Force.addContext _ Q)
  have bad := s i p x (carryValid i v) (get (.tail _ List.mem_cons_self)) (carry i n)
    (get List.mem_cons_self)
  have refl := ap (a.last.here.refl p x) v
  have z : Pf (P :: Γ) .bot (max k (2*T)+5) := by
    apply ((Order.extra P refl).cut bad).enlarge _ (by unfold T; omega)
    have sz := Atoms.EqLogic.eqDepth (targetSite α) p x x
    simp only [K,price,depth]
    omega
  exact ((Force.self a.last.order (pad v (by decide))).cut z).enlarge
    (of_decide_eq_true rfl) (by unfold T;omega)

private theorem moveMember (a : Foundation.Data Γ w)
    (v : Pf Γ (Force.valid w p) 512) (m : Pf Γ (memAt w p x y) (17*T))
    (yz : Pf Γ (eqAt w p y z) 512) : Pf Γ (memAt w p x z) (20*T) := by
  let P := memAt w p x y
  let Q := eqAt w p x x
  have i := comp (Force.addContext Γ P) (Force.addContext _ Q)
  have out := (a.map i).member (x:=x) (y:=x) (z:=y) (t:=z)
    (carryValid i v) (get List.mem_cons_self) (carryEq i yz) (get (.tail _ List.mem_cons_self))
  have refl := ap (a.here.refl p x) v
  exact pad ((out.inlineProof (Order.extra P refl)).inlineProof m) (by decide)

theorem Seeking.parent (s : Seeking Γ α S p x k) (a : State Γ α D S)
    (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (m : Pf Γ (memAt (targetSite α) p x y) (16*T)) :
    Seeking Γ α S p y (max k (20*T)+200) := by
  intro r Δ f i q z vq qp nz yz
  have t := a.map i
  have l := Force.down (d:=16*T) t.last.order (a:=.mem (0 : Fin 2) 1)
    (σ:=two (f x) (f y)) (by decide) (pad (carryValid i v) (by decide))
    (pad vq (by decide)) (pad qp (by decide)) (by
      rw [atomicAt]
      exact carryMem i m)
  rw [atomicAt] at l
  have hit := moveMember (x:=f x) (y:=f y) (z:=z) t.last vq (pad l (by decide)) yz
  have self := Force.self t.last.order (pad vq (by decide))
  refine pad (Foundation.witness (k:=max k (20*T)+12) hit (pad vq (by decide)) self ?_)
    (by unfold T; omega)
  intro l Θ g j b u vb bq act eq
  have child := (t.map j).child (p:=b) (y:=u) (carry j nz) act
  have seek : Seeking Δ (f ∘ α) (f S) q (f x) (max k (2*T)+3) :=
    Seeking.lower (s.map i) t (carryValid i v) vq qp
  let P := HF.Formula.mem u (g (f S))
  have o := Force.addContext Θ P
  have bad := seek (comp j o) b u (Order.extra P vb) (Order.extra P bq)
    (get List.mem_cons_self) (Order.extra P eq)
  exact (child.cut bad).enlarge (of_decide_eq_true rfl) (by unfold T; omega)

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrderSeek

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrderPath
section


/-! # Old representatives for both coordinates of a forced entry -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open private atomicAt from Hub.CodeSiteBuildRows
open private Union.botAt from Hub.CodeSiteRankPowerEntry
attribute [local irreducible] memAt eqAt
variable {w : Site n} {i j l : Fin r} {G : HF.Formula (r+1)}

private theorem witnessAt (a : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (sz : depth (ex G) ≤ 1000) (h : Pf Γ (tr w p σ (ex G)) (2*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q y, Pf Δ (Force.valid (w.map f) q) 512 →
        Pf Δ (edge (w.map f) q (f p)) 512 → Pf Δ (named (w.map f) y) 512 →
        Pf Δ (tr (w.map f) q (Fin.cases y (f ∘ σ)) G) 512 → Pf Δ .bot k) :
    Pf Γ .bot (max k (2*T)+30) := by
  have b : depth (N (.all (N G))) ≤ 1000 := sz
  simp only [depth] at b
  have no : Pf Γ (tr w p σ (.all (N G))) (k+16) := by
    refine forallI (d:=k+10) (by simp only [depth,Force.B]; omega) ?_
    intro m Δ f i y ny
    refine belowI (d:=k) (by simp only [depth,Force.B];omega) ?_
    intro l Θ g j q vq qp yes
    rw [insertMap] at yes
    rw [Union.botAt]
    exact go (comp i j) q (g y) vq qp (carry j ny) yes
  have bad := Force.mp (a:=.all (N G)) (b:=.bot) (e:=max k (2*T)+16)
    (sz.trans (by decide)) h (pad v (by unfold T; omega))
    (pad (Force.self a.order (pad v (by decide))) (by unfold T;omega)) (pad no (by omega))
  rw [Union.botAt] at bad
  exact pad bad (by omega)

private theorem lowerMem (a : Foundation.Data Γ w)
    (v : Pf Γ (Force.valid w p) 512) (u : Pf Γ (Force.valid w q) 512)
    (e : Pf Γ (edge w q p) 512) (h : Pf Γ (memAt w p x y) d) :
    Pf Γ (memAt w q x y) (max d T+20) := by
  have src : Pf Γ (tr w p (two x y) (.mem 0 1)) d := by rw [atomicAt]; exact h
  have t := Force.down a.order (by decide) (pad v (by decide)) (pad u (by decide))
    (pad e (by decide)) src
  rw [atomicAt] at t
  exact t

private theorem outerRight {i j l z : Fin r} (e : z = i ∨ z = j)
    (a : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (nx : Pf Γ (named w (σ z)) 512)
    (yes : Pf Γ (tr w p σ (andF (doubleton i j l) A)) (2*T)) (sm : depth A ≤ 1000) :
    Pf Γ (memAt w p (σ z) (σ l)) (6*T) := by
  let P := tr w p σ (doubleton i j l)
  have o := Force.addContext Γ P
  have h := firstAt a.order v (of_decide_eq_true rfl) sm yes
  have m := pairShows i j l z e (σ:=σ) (a.map o) (Order.extra P v)
    (Order.extra P nx) (get List.mem_cons_self)
  exact pad (m.inlineProof h) (by decide)

private theorem throughPair {z a b : Fin r} (e : z = i ∨ z = j)
    (s : State Γ α D S) (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (nx : Pf Γ (named (targetSite α) (σ z)) 512)
    (nu : Pf Γ (named (targetSite α) (σ b)) 512)
    (m : Pf Γ (memAt (targetSite α) p (σ l) y) (16*T)) (ny : Pf Γ (.mem y S) T)
    (yes : Pf Γ (tr (targetSite α) p σ
      (andF (doubleton i i a) (andF (doubleton i j b) (doubleton a b l)))) 512)
    (seek : Seeking Γ α S p (σ z) k) :
    Pf Γ .bot (max k (20*T)+650) := by
  have u := secondAt s.last.order v (of_decide_eq_true rfl) (of_decide_eq_true rfl) yes
  have t := outerRight (l:=b) (σ:=σ) (A:=doubleton a b l) e s.last v nx (pad u (by decide)) (of_decide_eq_true rfl)
  have hit := ShowsMember.right (A:=doubleton i j b) (pairShows a b l b (.inr rfl))
    (of_decide_eq_true rfl) (σ:=σ) s.last v nu (pad u (by decide))
  have u' : Seeking Γ α S p (σ b) (max k (20*T)+200) :=
    seek.parent s v (pad t (by decide))
  have w' : Seeking Γ α S p (σ l) (max k (20*T)+400) := by
    have z : max (max k (20*T)+200) (20*T)+200 = max k (20*T)+400 := by omega
    rw [← z]
    intro m Δ f o
    exact u'.parent s v (pad hit (by decide)) o
  exact pad (Seeking.close (w'.parent s v m) s v ny) (by unfold T;omega)

private theorem throughOrdered {z : Fin r} (e : z = i ∨ z = j)
    (s : State Γ α D S) (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (nx : Pf Γ (named (targetSite α) (σ z)) 512)
    (m : Pf Γ (memAt (targetSite α) p (σ l) y) (2*T)) (ny : Pf Γ (.mem y S) T)
    (yes : Pf Γ (tr (targetSite α) p σ (VonNeumannArithmetic.ordered i j l)) (2*T))
    (seek : Seeking Γ α S p (σ z) k) :
    Pf Γ .bot (max k (20*T)+750) := by
  unfold VonNeumannArithmetic.ordered at yes
  refine pad (witnessAt (k:=max k (20*T)+710) s.last v (of_decide_eq_true rfl) yes ?_)
    (by unfold T;omega)
  intro m₁ Δ f o q u vq qp _ first
  have d := s.map o
  have w := lowerMem d.last (carryValid o v) vq qp (carryMem o m)
  have z' : Seeking Δ (f ∘ α) (f S) q (f (σ z)) (max k (2*T)+3) :=
    Seeking.lower (seek.map o) d (carryValid o v) vq qp
  refine pad (witnessAt (k:=max k (20*T)+670) d.last vq (of_decide_eq_true rfl)
    (pad first (by decide)) ?_) (by unfold T;omega)
  intro m₂ Θ g h t b vt tq nb pair
  have a := comp o h
  have d' := s.map a
  have w' := lowerMem d'.last (carryValid h vq) vt tq (carryMem h w)
  have es : z.succ.succ = i.succ.succ ∨ z.succ.succ = j.succ.succ :=
    e.imp (congrArg (Fin.succ ∘ Fin.succ)) (congrArg (Fin.succ ∘ Fin.succ))
  let τ : Fin (r+2) → Fin m₂ :=
    Fin.cases b (g ∘ Fin.cases (motive:=fun _ => Fin m₁) u (f ∘ σ))
  exact pad (throughPair (σ:=τ) (a:=1) (b:=0) (l:=l.succ.succ) (y:=g (f y))
    es d' vt (carry a nx) nb (pad w' (by decide)) (carry a ny) pair
    (Seeking.lower (z'.map h) d' (carryValid h vq) vt tq)) (by unfold T;omega)

/-- Either component of a forced entry in an old graph admits an old
representative. The second doubleton of its Kuratowski pair contains
both components, so the same membership path handles both cases. -/
theorem throughEntry {z : Fin r} (e : z = i ∨ z = j)
    (s : State Γ α D S) (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (nx : Pf Γ (named (targetSite α) (σ z)) 512) (ny : Pf Γ (.mem (σ l) S) T)
    (yes : Pf Γ (tr (targetSite α) p σ (entry l i j)) 512)
    (seek : Seeking Γ α S p (σ z) k) : Pf Γ .bot (max k (20*T)+800) := by
  unfold entry at yes
  refine pad (witnessAt (k:=max k (20*T)+760) s.last v (of_decide_eq_true rfl)
    (pad yes (by decide)) ?_) (by unfold T;omega)
  intro m Δ f o q u vq qp _ row
  have d := s.map o
  have left := firstAt d.last.order vq (of_decide_eq_true rfl) (of_decide_eq_true rfl) row
  have right := secondAt d.last.order vq (of_decide_eq_true rfl) (of_decide_eq_true rfl) row
  rw [atomicAt] at right
  have es : z.succ = i.succ ∨ z.succ = j.succ := e.imp (congrArg Fin.succ) (congrArg Fin.succ)
  let τ : Fin (r+1) → Fin m := Fin.cases u (f ∘ σ)
  exact pad (throughOrdered (σ:=τ) (l:=0) (y:=f (σ l)) es d vq (carry o nx)
    (pad right (by decide)) (carry o ny) (pad left (by decide))
    (Seeking.lower (seek.map o) d (carryValid o v) vq qp)) (by unfold T;omega)

/-- The middle value of a pair of graph entries belongs to the transitive
closure of the graph. First expose its incoming edge at the current point. -/
theorem guardPair (l i j : Fin r) :
    Guard (andF (entry l.succ i.succ 0) (entry l.succ 0 j.succ)) := by
  intro n Γ α D S p x σ k hk s ns v nx yes go
  have seek : Seeking Γ α S p x k := by
    intro m Δ f a q y vq qp ny eq
    exact go a q y vq (pad qp (by decide)) ny eq
  let τ := Fin.cases (motive:=fun _ => Fin n) x σ
  let P := tr (targetSite α) p τ (entry l.succ i.succ 0)
  have o := Force.addContext Γ P
  have left := firstAt s.last.order v (of_decide_eq_true rfl) (of_decide_eq_true rfl) yes
  have b := throughEntry (σ:=τ) (l:=l.succ) (z:=0) (i:=i.succ) (j:=0) (Or.inr rfl)
    (s.map o) (Order.extra P v) (Order.extra P nx) (Order.extra P (ns l))
    (get List.mem_cons_self) (seek.map o)
  have sz : depth P ≤ 86 + 4 * 24 := by
    change depth (tr (targetSite α) p τ (entry l.succ i.succ 0)) ≤ 86 + 4 * depth (entry l.succ i.succ 0)
    unfold tr
    exact Line.Ground.depth_bound ..
  apply (left.cut b).enlarge _ (by unfold T at hk ⊢;omega)
  change max (max K (price (P.imp .bot))) K ≤ K
  simp only [price,depth,K]
  omega

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrderPath

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrderSupport
section


/-! # Vacuous truth away from old graph arguments -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open private atomicAt from Hub.CodeSiteBuildRows
open private Union.botAt from Hub.CodeSiteRankPowerEntry
attribute [local irreducible] memAt eqAt
variable {w : Site n} {i j l : Fin r} {G : HF.Formula (r+1)}

/-- A formula which holds vacuously if the designated slot has no old
representative. The slot l contains an old graph. -/
def Supported (A : HF.Formula r) (i l : Fin r) (d : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p : Fin n}
    {σ : Fin r → Fin n} {k : Nat}, State Γ α D S →
    Pf Γ (Force.valid (targetSite α) p) 512 →
    Pf Γ (named (targetSite α) (σ i)) 512 → Pf Γ (.mem (σ l) S) T →
    Seeking Γ α S p (σ i) k → Pf Γ (tr (targetSite α) p σ A) (max k (32*T)+d)

theorem supportedEntry {z : Fin r} (l : Fin r) (e : z = i ∨ z = j)
    (sm : depth B ≤ 1000) : Supported ((entry l i j).imp B) z l 900 := by
  intro n Γ α D S p σ k s v nx ny seek
  have se : depth (entry l i j) ≤ 100 := of_decide_eq_true rfl
  refine pad (belowI (d:=max k (32*T)+880)
    (by rw [depth]; unfold Force.B;omega) ?_) (by omega)
  intro m Δ f o q vq qp yes
  have t := s.map o
  have bad := throughEntry (σ:=f ∘ σ) (l:=l) e t vq (carry o nx) (carry o ny) yes
    (Seeking.lower (seek.map o) t (carryValid o v) vq qp)
  let P := tr ((targetSite α).map f) q (f ∘ σ) B
  apply (Order.extra (P.imp .bot) bad).impI.classical.enlarge _ (by unfold T; omega)
  have sp : depth P ≤ 86+4*depth B := by unfold P tr; exact Line.Ground.depth_bound ..
  simp only [K,price,depth]
  omega

theorem Supported.imp (b : Supported B i l d) (sm : depth (A.imp B) ≤ 1000) :
    Supported (A.imp B) i l (d+20) := by
  intro n Γ α D S p σ k s v nx ny seek
  refine pad (belowI (d:=max k (32*T)+d+5) (sm.trans (by decide)) ?_) (by omega)
  intro m Δ f o q vq qp _
  have t := s.map o
  exact pad (b (σ:=f ∘ σ) t vq (carry o nx) (carry o ny)
    (Seeking.lower (seek.map o) t (carryValid o v) vq qp)) (by unfold T; omega)

theorem Supported.all (g : Supported G i.succ l.succ d) (sm : depth (.all G) ≤ 1000) :
    Supported (.all G) i l (d+6) := by
  intro n Γ α D S p σ k s v nx ny seek
  refine forallI (d:=max k (32*T)+d) (sm.trans (by decide)) ?_
  intro m Δ f o y _
  exact g (σ:=Fin.cases (motive:=fun _ => Fin m) y (f ∘ σ)) (s.map o)
    (carryValid o v) (carry o nx) (carry o ny) (seek.map o)

private theorem solveSupported (l : Fin r) (g : Supported G 0 l.succ d)
    (z : Over Γ α S p σ G h) (sm : depth G ≤ 1000)
    (s : State Γ α D S) (ns : Names Γ S σ)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (nx : Pf Γ (named (targetSite α) x) 512)
    (no : Pf Γ (tr (targetSite α) p (Fin.cases x σ) (N G)) 512) :
    Pf Γ .bot (max h (32*T)+d+70000) := by
  have seek : Seeking Γ α S p x (max h (32*T)+60000) := by
    intro m Δ f i q y vq qp ny eq
    have data : Over Δ (f ∘ α) (f S) q (f ∘ σ) G (max h T+10000) :=
      z.lower sm s (pad vp (by decide)) i vq (pad qp (by decide))
    have arg : Pf Δ (tr (targetSite (f ∘ α)) q (Fin.cases y (f ∘ σ)) G)
        (max h T+10000) := data (Force.sameContext Δ) y ny
    have t := changed (s.map i) (ns.map i) vq (carry i nx) ny eq sm arg
    have no' := carryTr i no
    rw [insertMap] at no'
    exact pad (contradict sm vq qp no' t) (by unfold T;omega)
  have out := g (σ:=Fin.cases (motive:=fun _=>Fin n) x σ) s vp nx (ns l) seek
  exact pad (contradict sm vp (Force.self s.last.order (pad vp (by decide))) no out)
    (by unfold T;omega)

/-- An arbitrary name can be tested against a law for old arguments. Either
it has a representative covered by the law or its graph premise is false. -/
theorem upSupported (l : Fin r) (g : Supported G 0 l.succ d)
    (a : Up G h) (sm : depth (.all G) ≤ 1000) :
    Up (.all G) (max h (32*T)+d+T+180000) := by
  intro n Γ α D S p c σ s pt ns yes
  have z : Over Γ α S p σ G (max h T+6) := overAll a sm s pt ns yes
  have sz : depth G ≤ 1000 := by rw [depth] at sm;omega
  refine pad (forallI (d:=max h (32*T)+d+T+179000) (sm.trans (by decide)) ?_) (by omega)
  intro m Δ f i x nx
  let P := Force.valid (targetSite (f ∘ α)) (f p)
  have j := Force.addContext Δ P
  have v : Pf (P :: Δ) (Force.valid (targetSite (f ∘ α)) (f p)) 512 :=
    get List.mem_cons_self
  refine pad (Deriv.inlineProof (d:=max h (32*T)+d+178000) ?_ (carry i pt.live))
    (by unfold T; omega)
  refine pad (smallStable (s.map (comp i j)).last.order v sz
    (belowI (d:=max h (32*T)+d+91000) (by simp only [depth,Force.B];omega) ?_))
    (by unfold T;omega)
  intro k Θ f' o q vq qp no
  have io := comp i (comp j o)
  have t : Over Θ (f' ∘ f ∘ α) (f' (f S)) q ((f' ∘ f) ∘ σ) G
      (max (max h T+6) T+10000) :=
    z.lower sz s pt.live io vq (pad qp (by decide))
  rw [Union.botAt]
  rw [insertMap] at no
  exact pad (solveSupported l g t sz (s.map io) (ns.map io) vq
    (carry (comp j o) nx) no) (by unfold T;omega)

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrderSupport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrderBijection
section


/-! # Ascent of bijections between old sets -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open private atomicAt from Hub.CodeSiteBuildRows
open private Union.botAt from Hub.CodeSiteRankPowerEntry
attribute [local irreducible] memAt eqAt
variable {w : Site n} {i j l : Fin r} {G : HF.Formula (r+1)}

private theorem supportedTwo (g i j u v z : Fin r) (B : HF.Formula r)
    (e : (z = i ∨ z = j) ∨ (z = u ∨ z = v)) (sm : depth B ≤ 100) :
    Supported (.imp (entry g i j) (.imp (entry g u v) B)) z g 1000 := by
  have a : depth (entry g i j) ≤ 100 := of_decide_eq_true rfl
  have b : depth (entry g u v) ≤ 100 := of_decide_eq_true rfl
  intro n Γ α D S p σ k s vq nx ny seek
  rcases e with e|e
  · exact pad (supportedEntry (B:=.imp (entry g u v) B) g e (by rw [depth];omega)
      (σ:=σ) s vq nx ny seek) (by omega)
  · exact pad (Supported.imp (A:=entry g i j)
      (supportedEntry (B:=B) g e (by omega)) (by simp only [depth];omega)
      (σ:=σ) s vq nx ny seek) (by omega)

private theorem singleUp (g : Fin r) (i j u v x y : Fin (r+3))
    (e₀ : (0 = i ∨ 0 = j) ∨ (0 = u ∨ 0 = v))
    (e₁ : (1 = i ∨ 1 = j) ∨ (1 = u ∨ 1 = v))
    (e₂ : (2 = i ∨ 2 = j) ∨ (2 = u ∨ 2 = v)) :
    Up (.all (.all (.all (.imp (entry g.succ.succ.succ i j)
      (.imp (entry g.succ.succ.succ u v) (.eq x y)))))) (48*T) := by
  intro n Γ α D S p c σ s pt ns yes
  let g' := g.succ.succ.succ
  let P := (entry g' i j).imp ((entry g' u v).imp (.eq x y))
  have a : Up P (36*T) := Up.raise (upImp (downEntry g' i j)
    (upImp (downEntry g' u v) (upEq x y) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (by decide)
  have h₀ : Supported P 0 g.succ.succ.succ 1000 :=
    supportedTwo g' i j u v 0 (.eq x y) e₀ (of_decide_eq_true rfl)
  have h₁ : Supported (.all P) 0 g.succ.succ 1006 :=
    Supported.all (i:=0) (l:=g.succ.succ)
      (supportedTwo g' i j u v 1 (.eq x y) e₁ (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have h₂ : Supported (.all (.all P)) 0 g.succ 1012 :=
    Supported.all (i:=0) (l:=g.succ)
      (Supported.all (i:=1) (l:=g.succ.succ)
      (supportedTwo g' i j u v 2 (.eq x y) e₂ (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact pad (upSupported g h₂ (upSupported g.succ h₁ (upSupported g.succ.succ h₀ a (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

private theorem totalUp (g a b : Fin r) (i j : Fin (r+2)) :
    Up (.all (.imp (.mem 0 a.succ)
      (ex (andF (.mem 0 b.succ.succ) (entry g.succ.succ i j))))) (40*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upGuard (guardMem a) (downMem 0 a.succ)
    (upEx (upAnd (upMem 0 b.succ.succ) (upEntry g.succ.succ i j)
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) s pt ns yes) (by decide)

private theorem rangeUp (g a b : Fin r) :
    Up (.all (.imp (.mem 0 g.succ) (ex (ex (andF (.mem 1 a.succ.succ.succ)
      (andF (.mem 0 b.succ.succ.succ) (VonNeumannArithmetic.ordered 1 0 2))))))) (40*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upGuard (guardMem g) (downMem 0 g.succ)
    (upEx (upEx (upAnd (upMem 1 a.succ.succ.succ)
      (upAnd (upMem 0 b.succ.succ.succ) (upOrdered 1 0 2)
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem upBijective (g a b : Fin r) : Up (Superhuge.bijective g a b) (60*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upAnd
    (upAnd (singleUp g 2 1 2 0 1 0 (.inr (.inr rfl)) (.inl (.inr rfl)) (.inl (.inl rfl)))
      (upAnd (totalUp g a b 1 0) (rangeUp g a b) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl))
    (upAnd (totalUp g b a 0 1)
      (singleUp g 2 0 1 0 2 1 (.inl (.inr rfl)) (.inr (.inl rfl)) (.inl (.inl rfl)))
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    s pt ns yes) (by decide)

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrderBijection

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrder
section



/-! # Ascent of order types -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open private atomicAt from Hub.CodeSiteBuildRows
open private Union.botAt from Hub.CodeSiteRankPowerEntry
attribute [local irreducible] memAt eqAt
variable {w : Site n} {i j l : Fin r} {G : HF.Formula (r+1)}



private theorem entrySize (i j k : Fin r) : depth (entry i j k) = 24 := rfl
private theorem pairSize (i j k : Fin r) :
    depth (VonNeumannArithmetic.ordered i j k) = 19 := rfl

theorem bijectiveSize (g a b : Fin r) : depth (Superhuge.bijective g a b) ≤ 80 := by
  simp only [Superhuge.bijective,Superhuge.mapOn,functional,GraphKit.depth_and,
    GraphKit.depth_ex,entrySize,pairSize,depth]
  decide

private theorem orderSize (i j : Fin r) : depth (Superhuge.orderType i j) ≤ 1000 := by
  have b := bijectiveSize 0 j.succ i.succ
  simp only [Superhuge.orderType,Superhuge.both,GraphKit.depth_and,GraphKit.depth_ex,
    entrySize,depth]
  omega

private theorem orderLaw (g : Fin r) :
    Up (.all (.all (.all (.all (.imp (entry g.succ.succ.succ.succ 3 1)
      (.imp (entry g.succ.succ.succ.succ 2 0)
        (Superhuge.both (.mem 3 2) (.mem 1 0)))))))) (70*T) := by
  intro n Γ α D S p c σ s pt ns yes
  let g' := g.succ.succ.succ.succ
  let B := Superhuge.both (.mem (3 : Fin (r+4)) 2) (.mem 1 0)
  let P := (entry g' 3 1).imp ((entry g' 2 0).imp B)
  have b : Up B (10*T) := Up.raise (upAnd
    (upImp (downMem (3 : Fin (r+4)) 2) (upMem 1 0) (of_decide_eq_true rfl))
    (upImp (downMem 1 0) (upMem 3 2) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (by decide)
  have a : Up P (36*T) := Up.raise (upImp (downEntry g' 3 1)
    (upImp (downEntry g' 2 0) b (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (by decide)
  have h₀ : Supported P 0 g.succ.succ.succ.succ 1000 :=
    supportedTwo g' 3 1 2 0 0 B (.inr (.inr rfl)) (of_decide_eq_true rfl)
  have h₁ : Supported (.all P) 0 g.succ.succ.succ 1006 :=
    Supported.all (i:=0) (l:=g.succ.succ.succ)
      (supportedTwo g' 3 1 2 0 1 B (.inl (.inr rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)
  have h₂ : Supported (.all (.all P)) 0 g.succ.succ 1012 :=
    Supported.all (i:=0) (l:=g.succ.succ)
      (Supported.all (i:=1) (l:=g.succ.succ.succ)
        (supportedTwo g' 3 1 2 0 2 B (.inr (.inl rfl)) (of_decide_eq_true rfl))
        (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)
  have h₃ : Supported (.all (.all (.all P))) 0 g.succ 1018 :=
    Supported.all (i:=0) (l:=g.succ)
      (Supported.all (i:=1) (l:=g.succ.succ)
        (Supported.all (i:=2) (l:=g.succ.succ.succ)
          (supportedTwo g' 3 1 2 0 3 B (.inl (.inl rfl)) (of_decide_eq_true rfl))
          (of_decide_eq_true rfl))
        (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)
  exact pad (upSupported g h₃
      (upSupported g.succ h₂
        (upSupported g.succ.succ h₁
          (upSupported g.succ.succ.succ h₀ a (of_decide_eq_true rfl))
          (of_decide_eq_true rfl))
        (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) s pt ns yes) (by decide)

/-- A forced isomorphism of the membership orders still witnesses the
same order type in the target. Its four universally quantified arguments
are covered by the two graph entries. -/
theorem upOrderType (i j : Fin r) : Up (Superhuge.orderType i j) (150*T) := by
  intro n Γ α D S p c σ s pt ns yes
  have sz := orderSize i j
  unfold Superhuge.orderType at sz yes ⊢
  exact pad (upEx (upAnd (upBijective 0 j.succ i.succ) (orderLaw 0)
    (by rw [GraphKit.depth_ex] at sz; exact (Nat.le_add_right _ _).trans sz))
    sz s pt ns yes) (by decide)

theorem pointedPairSize (r : Nat) (j : Fin r) :
    depth (andF (Two.increasing (0 : Fin (r+2))) (twoStep 0 j.succ.succ 1)) ≤ 100 := by
  simp only [Two.increasing,twoStep,Superhuge.both,GraphKit.depth_and,GraphKit.depth_ex,entrySize,depth]
  decide

set_option maxHeartbeats 320000 in
/-- A source witness for the distinguished ordinal and the isomorphism
also witnesses the pointed order type in the target. -/
theorem upPointed (i j : Fin r) : Up (Two.orderType i j) (150*T) := by
  let P := andF (Two.increasing (0 : Fin (r+2))) (twoStep 0 j.succ.succ 1)
  let Q := andF (Superhuge.bijective 0 1 i.succ.succ) P
  have h₁ : depth P ≤ 100 := pointedPairSize r j
  have h₂ : depth Q ≤ 200 := by
    have b := bijectiveSize (0 : Fin (r+2)) 1 i.succ.succ
    unfold Q
    rw [GraphKit.depth_and]
    omega
  have h₃ : depth (ex Q) ≤ 300 := by rw [GraphKit.depth_ex];omega
  have h₄ : depth (andF (.mem 0 i.succ) (ex Q)) ≤ 400 := by rw [GraphKit.depth_and,depth];omega
  have h₅ : depth (Two.orderType i j) ≤ 1000 := by
    change depth (ex (andF (.mem 0 i.succ) (ex Q))) ≤ 1000
    rw [GraphKit.depth_ex];omega
  intro n Γ α D S p c σ s pt ns yes
  unfold Two.orderType Two.increasing at h₅ yes ⊢
  exact pad (upEx
    (upAnd (upMem 0 i.succ)
      (upEx (upAnd (upBijective 0 1 i.succ.succ)
        (upAnd (orderLaw (0 : Fin (r+2)))
          (upEx (upAnd (upEntry 1 j.succ.succ.succ 0) (upEntry 1 0 2)
            (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
          (h₁.trans (by decide))) (h₂.trans (by decide)))
        (h₃.trans (by decide)))
      (h₄.trans (by decide)))
    h₅ s pt ns yes) (by decide)

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrder
