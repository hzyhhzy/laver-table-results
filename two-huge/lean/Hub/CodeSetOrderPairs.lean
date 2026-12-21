import Hub.CodeSetOrderSyntax
import Hub.CodeOwnerNames
import Hub.ForcingMeasureSeed
import Hub.CodeSetBlock
import Two.Theory
import Hub.ClassCost

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetOrderPairs
section


/-! # Kuratowski pairs for the forcing relation

Use Pairing successively for the singleton, the doubleton, and
the doubleton of those two sets. No uniqueness is needed to put
an entry into the edge set.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open Force (Pf K get)
variable {n : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}

def pairLaw (n : Nat) : HF.Formula n := rename Fin.elim0 (PureZFCore.sentence .pairing)

def pairs (x y : Fin n) : HF.Formula n := ex (ordered x.succ y.succ 0)

theorem pairIn (h : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω) :
    pairLaw 16 ∈ Atoms.context Ω := by
  have a : last (closedAtInput (PureZFCore.sentence .pairing)) ∈ raised Ω := List.mem_map_of_mem h
  exact List.mem_map_of_mem (List.mem_cons_of_mem Prepare.site a)

private theorem make (h : pairLaw n ∈ Γ) (x y : Fin n) :
    Pf Γ (ex (doubleton x.succ y.succ 0)) 4 := by
  have g : Deriv Γ (.all (.all (ex (doubleton 2 1 0)))) 0 0 := .hyp h
  exact ((g.allE x).allE y).enlarge (of_decide_eq_true rfl) le_rfl

private theorem step {p : HF.Formula (n+1)} (h : pairLaw n ∈ Γ) :
    pairLaw (n+1) ∈ p :: Γ.map (rename Fin.succ) :=
  .tail _ (List.mem_map_of_mem (f:=rename Fin.succ) h)

private theorem introduce (x y u v w : Fin n) (a : doubleton x x u ∈ Γ)
    (b : doubleton x y v ∈ Γ) (c : doubleton u v w ∈ Γ) :
    Pf Γ (ordered x y w) 72 := by
  have x₀ : Pf Γ (doubleton x x u) 0 := get a
  have x₁ : Pf Γ (doubleton x y v) 0 := get b
  have x₂ : Pf Γ (doubleton u v w) 0 := get c
  have t := x₀.andI (x₁.andI x₂ (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  unfold ordered
  refine Deriv.exI u ?_ (of_decide_eq_true rfl)
  change Pf Γ (ex (andF (doubleton x.succ x.succ u.succ)
    (andF (doubleton x.succ y.succ 0) (doubleton u.succ 0 w.succ)))) 60
  exact Deriv.exI v t (of_decide_eq_true rfl)

theorem makePairs (h : pairLaw n ∈ Γ) (x y : Fin n) :
    Pf Γ (pairs x y) 228 := by
  let a := doubleton x.succ x.succ 0
  let Δ := a :: Γ.map (rename Fin.succ)
  let b := doubleton x.succ.succ y.succ.succ 0
  let Ξ := b :: Δ.map (rename Fin.succ)
  let c : HF.Formula (n+3) := doubleton 2 1 0
  let Θ := c :: Ξ.map (rename Fin.succ)
  have h' : pairLaw (n+1) ∈ Δ := step h
  have h'' : pairLaw (n+2) ∈ Ξ := step h'
  have t : Pf Θ (ordered x.succ.succ.succ y.succ.succ.succ 0) 72 :=
    introduce _ _ 2 1 0 (.tail _ (.tail _ List.mem_cons_self)) (.tail _ List.mem_cons_self)
      List.mem_cons_self
  have k : Pf Ξ (pairs x.succ.succ y.succ.succ) 132 :=
    (make h'' 1 0).exE (q:=pairs x.succ.succ y.succ.succ) (t.exFresh (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have j : Pf Δ (pairs x.succ y.succ) 180 :=
    (make h' x.succ y.succ).exE (q:=pairs x.succ y.succ) k
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact (make h x x).exE (q:=pairs x y) j (of_decide_eq_true rfl) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Order
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetOrderPairs

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead
section



/-! # Membership in the carrier and in the relation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF carrierF edgeF setF dep_relation dep_edge dep_set)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {s C D : Fin n}

theorem room {P : HF.Formula n} (h : depth P ≤ 430) : price P + 64 ≤ K :=
  (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) 24) 64).trans
    (by decide)

theorem fits {P : HF.Formula n} (h : depth P ≤ 430) : price P ≤ K :=
  (Nat.le_add_right _ 64).trans (room h)

private theorem spec {P : HF.Formula 2}
    (t : Pf Γ (describes P C s) 128) (x : Fin n) (r : depth P ≤ 420) :
    Pf Γ ((HF.Formula.mem x C).imp (rename (two x s) P)) 154 ∧
    Pf Γ ((rename (two x s) P).imp (.mem x C)) 154 := by
  have a := t.specialise x (fits (dep_set P r))
  have b : Pf Γ (andF ((HF.Formula.mem x C).imp (rename (two x s) P))
      ((rename (two x s) P).imp (.mem x C))) 130 := by
    simp only [Line.rename_and,rename,Line.rename_comp,SetArithmetic.two_map] at a
    exact a
  have h : price (andF ((HF.Formula.mem x C).imp (rename (two x s) P))
      ((rename (two x s) P).imp (.mem x C))) ≤ K := by
    apply fits
    simp only [depth_and,depth,depth_rename]
    omega
  exact ⟨b.left h,b.right h⟩

theorem Frame.diagonal (a : Frame Γ s C D) (x : Fin n)
    (v : HF.Formula.mem x C ∈ Γ) : Pf Γ (relationF s x x) 160 := by
  have r : depth carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have t := (spec a.carrier x r).1
  rw [renameCarrier] at t
  exact pad (ap t (get (d:=0) v)) (by decide)

theorem Frame.inEdges (a : Frame Γ s C D) (z : Fin n) :
    Pf Γ ((ex (ex (body s z))).imp (.mem z D)) 154 := by
  have t := (spec a.edges z dep_edge).2
  rw [renameEdge] at t
  exact t

theorem Frame.fromEdges (a : Frame Γ s C D) (z : Fin n) :
    Pf Γ ((HF.Formula.mem z D).imp (ex (ex (body s z)))) 154 := by
  have t := (spec a.edges z dep_edge).1
  rw [renameEdge] at t
  exact t

end Q5Bounds.Frontend.SetProof.Order
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetOrder
section


/-! # Constructing graph entries and reflexivity from Pairing -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF carrierF edgeF setF dep_relation dep_edge dep_set)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {s C D : Fin n}

private theorem twoWitnesses {b : HF.Formula (n+2)} (p q : Fin n)
    (t : Pf Γ (rename (atSlot q) (rename (Fin.cases 0 (Fin.succ ∘ atSlot p)) b)) d)
    (h : depth (ex (ex b)) ≤ 420) : Pf Γ (ex (ex b)) (d+24) := by
  refine Deriv.exI p ?_ (fits (h.trans (by decide)))
  rw [Line.rename_ex]
  refine Deriv.exI q t (fits ?_)
  simp only [depth_ex,depth_rename] at h ⊢
  omega

private theorem join {a b c : HF.Formula n} (x : Pf Γ a 0) (y : Pf Γ b d)
    (z : Pf Γ c d) (ha : depth a ≤ 60) (hb : depth b ≤ 380) (hc : depth c ≤ 380) :
    Pf Γ (andF a (andF b c)) (d+48) := by
  have r : depth (andF b c) ≤ 400 := by rw [depth_and]; omega
  have h : depth (andF a (andF b c)) ≤ 430 := by rw [depth_and]; omega
  exact pad (x.andI (y.andI z (fits (r.trans (by decide)))) (fits h)) (by omega)

private theorem putBody {z p q : Fin n} (ord : Pf Γ (ordered p q z) 0)
    (pq : Pf Γ (relationF s p q) d) (qq : Pf Γ (relationF s q q) d) :
    Pf Γ (ex (ex (body s z))) (d+72) := by
  refine twoWitnesses (d:=d+48) p q ?_ (bodyDepth s z)
  rw [fillBody]
  exact join ord pq qq (of_decide_eq_true rfl) (dep_relation ..) (dep_relation ..)

theorem Frame.write {p q : Fin n} (a : Frame Γ s C D) (h : pairLaw n ∈ Γ)
    (pq : Pf Γ (relationF s p q) d) (qq : Pf Γ (relationF s q q) d) :
    Pf Γ (entry D p q) (max d 512 + 256) := by
  let uv := ordered p.succ q.succ 0
  let Δ := uv :: Γ.map (rename Fin.succ)
  have pp := Force.carry (added uv Γ) pq
  have vv := Force.carry (added uv Γ) qq
  rw [renameRelation] at pp vv
  have ord : Pf Δ uv 0 := get List.mem_cons_self
  have edge := ap ((a.openedAt uv).inEdges 0) (putBody ord pp vv)
  have w := ord.andI edge (of_decide_eq_true rfl)
  have z := w.exFresh (of_decide_eq_true rfl)
  exact pad ((makePairs h p q).exE (q:=entry D p q) z (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by omega)

theorem openedPair (h : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω) :
    pairLaw 17 ∈ opened Ω :=
  .tail _ (List.mem_map_of_mem (f:=rename Fin.succ) (pairIn h))

theorem refl (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω) :
    Pf (Atoms.context Ω) Atoms.reflexivity (2^238) := by
  apply atStage (of_decide_eq_true rfl)
  change Pf (opened Ω) ((HF.Formula.mem 1 6).imp (entry 7 1 1)) _
  have a := (frame (Ω:=Ω)).push (.mem 1 6)
  have u := a.diagonal 1 List.mem_cons_self
  have edge := a.write (.tail _ (openedPair pair)) u u
  exact edge.impI.enlarge (of_decide_eq_true rfl) (by decide)

/-! Open deductions needed about the recursive order -/
/-- The extra slots for the height and the pair components are independent
of the original input, which remains in the last slot. -/
def base (k : Nat) (Ω : List (HF.Formula 1)) :=
  Ω.map (rename (fun _ => Fin.last k))

/-- Neither law mentions the chosen carrier or graph. The first expresses
invariance of the relation under decoding a Kuratowski pair. The second is
the recursive order's composition law at a last height. -/
structure Rules (Ω : List (HF.Formula 1)) : Prop where
  decode : Pf (base 6 Ω) ((ordered 1 2 3).imp ((ordered 4 5 3).imp
    ((relationF 0 4 5).imp (relationF 0 1 2)))) (2^230)
  compose : Pf (base 4 Ω) ((atHeight 0).imp ((relationF 0 1 2).imp
    ((relationF 0 2 2).imp ((relationF 0 2 3).imp (relationF 0 1 3))))) (2^230)

def Inputs (Ω : List (HF.Formula 1)) (Γ : List (HF.Formula n)) (z : Fin n) : Prop :=
  ∀ u ∈ Ω, rename (fun _ => z) u ∈ Γ

variable {z : Fin n}

theorem inputs : Inputs Ω (opened Ω) 16 := by
  intro u hu
  have a : last u ∈ raised Ω := List.mem_map_of_mem hu
  have b : rename Atoms.old (last u) ∈ Atoms.context Ω :=
    List.mem_map_of_mem (List.mem_cons_of_mem Prepare.site a)
  have c := added stage (Atoms.context Ω) _ b
  simp only [last,Line.rename_comp] at c
  exact c

theorem Inputs.push (a : Inputs Ω Γ z) (p : HF.Formula n) :
    Inputs Ω (p :: Γ) z :=
  fun _ h => .tail _ (a _ h)

theorem Inputs.next (a : Inputs Ω Γ z) (p : HF.Formula (n+1)) :
    Inputs Ω (p :: Γ.map (rename Fin.succ)) z.succ := by
  intro u hu
  have b := added p Γ _ (a _ hu)
  rw [Line.rename_comp] at b
  exact b

theorem Inputs.fill (a : Inputs Ω Γ z) (f : Fin (m+1) → Fin n) (e : f (Fin.last m) = z) :
    Force.extend f (base m Ω) Γ := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  rw [Line.rename_comp]
  subst z
  exact a v hv

theorem Rules.decodeAt (h : Rules Ω) (a : Inputs Ω Γ z) (s x y w p q : Fin n) :
    Pf Γ ((ordered x y w).imp ((ordered p q w).imp
      ((relationF s p q).imp (relationF s x y)))) (2^230) := by
  let f : Fin 7 → Fin n := Fin.cases s (Fin.cases x (Fin.cases y (Fin.cases w
    (Fin.cases p (Fin.cases q (fun _ => z))))))
  have u := Force.carry (a.fill f rfl) h.decode
  simp only [rename,renameOrdered,renameRelation] at u
  exact u

theorem Rules.composeAt (h : Rules Ω) (a : Inputs Ω Γ z) (b : Frame Γ s C D)
    (x y w : Fin n) : Pf Γ ((relationF s x y).imp ((relationF s y y).imp
      ((relationF s y w).imp (relationF s x w)))) (2^230+1) := by
  let f : Fin 5 → Fin n := Fin.cases s (Fin.cases x (Fin.cases y (Fin.cases w (fun _ => z))))
  have u := Force.carry (a.fill f rfl) h.compose
  simp only [rename,renameRelation,atHeight,Line.rename_comp] at u
  exact ap u b.last

/-! Recovering a recursive comparison from a stored graph entry -/
variable {x y u : Fin n}

private theorem elimR {p : HF.Formula (n+1)} {e : Nat} (a : Pf Γ (ex p) d)
    (t : Pf (p :: Γ.map (rename Fin.succ)) (relationF s.succ x.succ y.succ) e)
    (size : price (ex p) + 64 ≤ K) : Pf Γ (relationF s x y) (max d e + 48) := by
  refine a.exE ?_ size (room ((dep_relation ..).trans (by decide)))
  rw [renameRelation]
  exact t

private theorem ordNext (a : Pf Γ (ordered x y u) 24) (p : HF.Formula (n+1)) :
    Pf (p :: Γ.map (rename Fin.succ)) (ordered x.succ y.succ u.succ) 24 := by
  have b := Force.carry (added p Γ) a
  rw [renameOrdered] at b
  exact b

private theorem select {p q : Fin n} (h : Rules Ω) (a : Inputs Ω Γ z)
    (f : Pf Γ (ordered x y u) 24)
    (g : Pf Γ (andF (ordered p q u) (andF (relationF s p q) (relationF s q q))) 0)
    (cap : depth (andF (ordered p q u) (andF (relationF s p q) (relationF s q q))) ≤ 430) :
    Pf Γ (relationF s x y) (2^230+3) := by
  have t := g.left (fits cap)
  have w := g.right (fits cap)
  have r : depth (andF (relationF s p q) (relationF s q q)) ≤ 430 := by
    rw [depth_and] at cap
    omega
  exact ap (ap (ap (h.decodeAt a s x y u p q) f) t) (w.left (fits r))

private theorem readBody (h : Rules Ω) (a : Inputs Ω Γ z)
    (f : Pf Γ (ordered x y u) 24) (g : Pf Γ (ex (ex (body s u))) 155) :
    Pf Γ (relationF s x y) (2^230+99) := by
  let p := ex (body s u)
  let Δ := p :: Γ.map (rename Fin.succ)
  let Θ := body s u :: Δ.map (rename Fin.succ)
  have r := bodyDepth s u
  have r₁ : depth (ex (body s u)) ≤ 430 := by
    rw [depth_ex] at r
    exact (Nat.le_add_right _ 3).trans
      (r.trans (by decide))
  have r₂ : depth (body s u) ≤ 430 := by rw [depth_ex] at r₁; omega
  have t : Pf Θ (body s u) 0 := get List.mem_cons_self
  have b := select h ((a.next p).next (body s u)) (ordNext (ordNext f p) (body s u)) t r₂
  have c : Pf Δ p 0 := get List.mem_cons_self
  have e := elimR (s:=s.succ) (x:=x.succ) (y:=y.succ) c b (room r₁)
  exact elimR g e (room (r.trans (by decide)))

theorem Frame.read (b : Frame Γ s C D) (h : Rules Ω) (a : Inputs Ω Γ z)
    (i : entry D x y ∈ Γ) : Pf Γ (relationF s x y) (2^230+147) := by
  let p := andF (ordered x.succ y.succ 0) (.mem 0 D.succ)
  let Δ := p :: Γ.map (rename Fin.succ)
  have g : Pf Δ p 0 := get List.mem_cons_self
  have f := g.left (of_decide_eq_true rfl)
  have m := g.right (of_decide_eq_true rfl)
  have e := ap ((b.openedAt p).fromEdges 0) m
  have j : Pf Γ (ex p) 0 := get i
  exact elimR j (readBody h (a.next p) f e) (of_decide_eq_true rfl)

/-! The order laws in the four fresh slots -/
private theorem combine {z : Fin n} (h : Rules Ω) (a : Frame Γ s C D) (i : Inputs Ω Γ z)
    (pair : pairLaw n ∈ Γ) (x y w : Fin n)
    (vy : HF.Formula.mem y C ∈ Γ) (vw : HF.Formula.mem w C ∈ Γ)
    (xy : entry D x y ∈ Γ) (yw : entry D y w ∈ Γ) :
    Pf Γ (entry D x w) (2^236) := by
  have t := ap (ap (ap (h.composeAt i a x y w) (a.read h i xy))
    (a.diagonal y vy)) (a.read h i yw)
  exact pad (a.write pair t (pad (a.diagonal w vw) (by decide))) (by decide)

theorem trans (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω) (h : Rules Ω) :
    Pf (Atoms.context Ω) Atoms.transitivity (2^238) := by
  apply atStage (of_decide_eq_true rfl)
  let v : Fin 17 → HF.Formula 17 := fun x => .mem x 6
  let e : Fin 17 → Fin 17 → HF.Formula 17 := entry 7
  change Pf (opened Ω) ((v 1).imp ((v 2).imp ((v 3).imp
    ((e 3 2).imp ((e 2 1).imp (e 3 1)))))) _
  have a := (((((frame (Ω:=Ω)).push (v 1)).push (v 2)).push (v 3)).push (e 3 2)).push (e 2 1)
  have i := (((((inputs (Ω:=Ω)).push (v 1)).push (v 2)).push (v 3)).push (e 3 2)).push (e 2 1)
  have t := combine h a i (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (openedPair pair))))))
    3 2 1 (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
    (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (.tail _ List.mem_cons_self) List.mem_cons_self
  exact t.impI.impI.impI.impI.impI.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Order
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeOrderTransport
section



/-! # Equality in any renamed set context -/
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

def closed (n : Nat) (a : HF.Formula 0) : HF.Formula n := rename Fin.elim0 a

structure EqEnv (Γ : List (HF.Formula n)) : Prop where
  r : closed n eqRefl ∈ Γ
  s : closed n eqSymm ∈ Γ
  t : closed n eqTrans ∈ Γ
  m : closed n eqMem ∈ Γ

theorem Equality.atBase (a : Equality Ω) (k : Nat) : EqEnv (base k Ω) :=
  ⟨List.mem_map_of_mem a.refl, List.mem_map_of_mem a.symm,
    List.mem_map_of_mem a.trans,List.mem_map_of_mem a.mem⟩

theorem EqEnv.push (a : EqEnv Γ) (p : HF.Formula n) : EqEnv (p :: Γ) :=
  ⟨.tail _ a.r,.tail _ a.s,.tail _ a.t,.tail _ a.m⟩

theorem EqEnv.fresh (a : EqEnv Γ) : EqEnv (Γ.map (rename Fin.succ)) :=
  ⟨List.mem_map_of_mem a.r,List.mem_map_of_mem a.s,List.mem_map_of_mem a.t,
    List.mem_map_of_mem a.m⟩

theorem EqEnv.next (a : EqEnv Γ) (p : HF.Formula (n+1)) :
    EqEnv (p :: Γ.map (rename Fin.succ)) := a.fresh.push p

namespace AtRank

abbrev D (k : Nat) (Γ : List (HF.Formula n)) (u : HF.Formula n) (d : Nat) := Deriv Γ u k d

variable {k : Nat}

private theorem pad (a : D k Γ p d) (h : d ≤ e) : D k Γ p e :=
  a.enlarge le_rfl h

private theorem get (h : p ∈ Γ) : D k Γ p d :=
  (Deriv.hyp h).enlarge (Nat.zero_le _) (Nat.zero_le _)

private theorem ap (f : D k Γ (p.imp q) d) (a : D k Γ p e) : D k Γ q (max d e+1) :=
  (f.mp a).enlarge (max_le le_rfl le_rfl) le_rfl

theorem refl (room : 64 ≤ k) (a : EqEnv Γ) (x : Fin n) : D k Γ (.eq x x) 2 := by
  have h : Deriv Γ (.all (.eq 0 0)) 0 0 := .hyp a.r
  exact (h.allE x).enlarge (le_trans (of_decide_eq_true rfl) room) le_rfl

theorem symm (room : 64 ≤ k) (a : EqEnv Γ) (t : D k Γ (.eq x y) d) :
    D k Γ (.eq y x) (d+5) := by
  have h : Deriv Γ (.all (.all (.imp (.eq 1 0) (.eq 0 1)))) 0 0 := .hyp a.s
  have f : D k Γ (.imp (.eq x y) (.eq y x)) 4 :=
    ((h.allE x).allE y).enlarge (le_trans (of_decide_eq_true rfl) room) le_rfl
  exact pad (ap f t) (by omega)

theorem trans (room : 64 ≤ k) (a : EqEnv Γ) (t : D k Γ (.eq x y) d) (r : D k Γ (.eq y z) e) :
    D k Γ (.eq x z) (max d e+8) := by
  have h : Deriv Γ (.all (.all (.all (.imp (.eq 2 1) (.imp (.eq 1 0) (.eq 2 0)))))) 0 0 :=
    .hyp a.t
  have f : D k Γ (.imp (.eq x y) (.imp (.eq y z) (.eq x z))) 6 :=
    (((h.allE x).allE y).allE z).enlarge (le_trans (of_decide_eq_true rfl) room) le_rfl
  exact pad (ap (ap f t) r) (by omega)

theorem mem (room : 64 ≤ k) (a : EqEnv Γ) (t : D k Γ (.eq x u) d) (r : D k Γ (.eq y v) e) :
    D k Γ (.imp (.mem x y) (.mem u v)) (max d e+10) := by
  have h : Deriv Γ (.all (.all (.all (.all
    (.imp (.eq 3 2) (.imp (.eq 1 0) (.imp (.mem 3 1) (.mem 2 0)))))))) 0 0 := .hyp a.m
  have f : D k Γ (.imp (.eq x u) (.imp (.eq y v) (.imp (.mem x y) (.mem u v)))) 8 :=
    ((((h.allE x).allE u).allE y).allE v).enlarge (le_trans (of_decide_eq_true rfl) room) le_rfl
  exact pad (ap (ap f t) r) (by omega)

theorem extra (p : HF.Formula n) (a : D k Γ q d) : D k (p :: Γ) q d :=
  a.weaken fun _ i => .tail _ i

private theorem impCongr {r s : HF.Formula n}
    (f : D k Γ (r.imp p) d) (g : D k Γ (q.imp s) e)
    (small : price ((p.imp q).imp (r.imp s)) ≤ k) :
    D k Γ ((p.imp q).imp (r.imp s)) (max d e+7) := by
  let Δ := r :: p.imp q :: Γ
  have h : D k Δ (p.imp q) 0 := get (.tail _ List.mem_cons_self)
  have t : D k Δ r 0 := get List.mem_cons_self
  have u := ap (extra r (extra (p.imp q) g)) (ap h (ap (extra r (extra (p.imp q) f)) t))
  apply u.impI.impI.enlarge
  · simp only [price,depth] at small ⊢
    omega
  · omega

private theorem allCongr {u v : HF.Formula (n+1)}
    (f : D k (Γ.map (rename Fin.succ)) (u.imp v) d)
    (small : price ((HF.Formula.all u).imp (.all v)) ≤ k) :
    D k Γ ((HF.Formula.all u).imp (.all v)) (d+9) := by
  have h : D k (HF.Formula.all u :: Γ) (.all u) 0 := get List.mem_cons_self
  have a := (extra (rename Fin.succ (.all u)) f).mp h.fresh
  apply (Deriv.allI (Δ:=HF.Formula.all u :: Γ) a).impI.enlarge
  · simp only [price,depth] at small ⊢
    omega
  · omega

def Agree (k : Nat) (Γ : List (HF.Formula n)) (ρ τ : Fin m → Fin n) (d : Nat) :=
  ∀ i, D k Γ (.eq (ρ i) (τ i)) d ∧ D k Γ (.eq (τ i) (ρ i)) d

/-- Equality rewriting under arbitrary binders, at the caller's rank.
The charge is linear in depth and does not depend on the number of slots. -/
theorem congr (a : EqEnv Γ) (P : HF.Formula m) (small : 64 + 4 * depth P ≤ k)
    (ρ τ : Fin m → Fin n) (h : Agree k Γ ρ τ d) (pos : 2 ≤ d) :
    D k Γ ((rename ρ P).imp (rename τ P)) (d+64+12*depth P) := by
  have room : 64 ≤ k := by omega
  induction P generalizing n with
  | bot =>
    have b : D k (.bot :: Γ) .bot 0 := get List.mem_cons_self
    exact b.impI.enlarge (max_le le_rfl (le_trans (of_decide_eq_true rfl) room)) (by rw [depth]; omega)
  | eq i j =>
    have b : D k (.eq (ρ i) (ρ j) :: Γ) (.eq (ρ i) (ρ j)) 0 := get List.mem_cons_self
    have t := a.push (.eq (ρ i) (ρ j))
    have c := trans room t (extra _ (h i).2) (trans room t b (extra _ (h j).1))
    exact c.impI.enlarge (max_le le_rfl (le_trans (of_decide_eq_true rfl) room)) (by rw [depth]; omega)
  | mem i j =>
    exact pad (mem room a (h i).1 (h j).1) (by rw [depth]; omega)
  | imp P Q ih jh =>
    rw [depth] at small ⊢
    have b := ih a (by omega) τ ρ (fun i => (h i).symm)
    have c := jh a (by omega) ρ τ h
    rw [rename,rename]
    apply pad (impCongr b c ?_) (by omega)
    simp only [price,depth,depth_rename]
    omega
  | all P ih =>
    rw [depth] at small ⊢
    have t : Agree k (Γ.map (rename Fin.succ)) (Fin.cases 0 (Fin.succ ∘ ρ))
        (Fin.cases 0 (Fin.succ ∘ τ)) d := by
      refine Fin.cases ?_ (fun i => ?_)
      · exact ⟨pad (refl room a.fresh 0) pos,pad (refl room a.fresh 0) pos⟩
      · exact ⟨(h i).1.subst Fin.succ,(h i).2.subst Fin.succ⟩
    have b := ih a.fresh (by omega) _ _ t
    rw [rename,rename]
    apply pad (allCongr b ?_) (by omega)
    simp only [price,depth,depth_rename]
    omega

end AtRank

theorem EqEnv.refl (a : EqEnv Γ) (x : Fin n) : Pf Γ (.eq x x) 2 :=
  AtRank.refl (by decide) a x

theorem EqEnv.symm (a : EqEnv Γ) (t : Pf Γ (.eq x y) d) :
    Pf Γ (.eq y x) (d+5) :=
  AtRank.symm (by decide) a t

theorem EqEnv.trans (a : EqEnv Γ) (t : Pf Γ (.eq x y) d) (r : Pf Γ (.eq y z) e) :
    Pf Γ (.eq x z) (max d e+8) :=
  AtRank.trans (by decide) a t r

theorem EqEnv.mem (a : EqEnv Γ) (t : Pf Γ (.eq x u) d) (r : Pf Γ (.eq y v) e) :
    Pf Γ (.imp (.mem x y) (.mem u v)) (max d e+10) :=
  AtRank.mem (by decide) a t r

theorem extra (p : HF.Formula n) (a : Pf Γ q d) : Pf (p :: Γ) q d :=
  a.weaken fun _ i => .tail _ i

private theorem impCongr {r s : HF.Formula n}
    (f : Pf Γ (r.imp p) d) (g : Pf Γ (q.imp s) e)
    (small : depth ((p.imp q).imp (r.imp s)) ≤ 2^252 + 6) :
    Pf Γ ((p.imp q).imp (r.imp s)) (max d e+7) :=
  AtRank.impCongr f g (by unfold price K; omega)

private theorem allCongr {u v : HF.Formula (n+1)}
    (f : Pf (Γ.map (rename Fin.succ)) (u.imp v) d)
    (small : depth ((HF.Formula.all u).imp (.all v)) ≤ 2^252 + 6) :
    Pf Γ ((HF.Formula.all u).imp (.all v)) (d+9) :=
  AtRank.allCongr f (by unfold price K; omega)

def Agree (Γ : List (HF.Formula n)) (ρ τ : Fin m → Fin n) (d : Nat) :=
  ∀ i, Pf Γ (.eq (ρ i) (τ i)) d ∧ Pf Γ (.eq (τ i) (ρ i)) d

theorem EqEnv.congrFull (a : EqEnv Γ) (P : HF.Formula m) (small : depth P ≤ 2^252)
    (ρ τ : Fin m → Fin n) (h : Agree Γ ρ τ d) (pos : 2 ≤ d) :
    Pf Γ ((rename ρ P).imp (rename τ P)) (d+64+12*depth P) :=
  AtRank.congr a P (by unfold K; omega) ρ τ h pos

theorem EqEnv.congr (a : EqEnv Γ) (P : HF.Formula m) (small : depth P ≤ 1024)
    (ρ τ : Fin m → Fin n) (h : Agree Γ ρ τ d) (pos : 2 ≤ d) :
    Pf Γ ((rename ρ P).imp (rename τ P)) (d+64+12*depth P) :=
  a.congrFull P (small.trans (by decide)) ρ τ h pos

/-- Substitution of equals, given one proof for each pair of corresponding free slots. -/
theorem EqEnv.substitute (a : EqEnv Γ) (P : HF.Formula m) (small : depth P ≤ 2^252)
    (ρ τ : Fin m → Fin n) (h : ∀ i, Pf Γ (.eq (ρ i) (τ i)) d) :
    Pf Γ ((rename ρ P).imp (rename τ P)) (d+69+12*depth P) :=
  a.congrFull P small ρ τ (d:=d+5)
    (fun i => ⟨pad (h i) (by omega),a.symm (h i)⟩) (by omega)

theorem EqEnv.map {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (a : EqEnv Γ) (i : Force.extend f Γ Δ) : EqEnv Δ :=
  ⟨i _ a.r,i _ a.s,i _ a.t,i _ a.m⟩

theorem EqEnv.weaken {Δ : List (HF.Formula n)}
    (a : EqEnv Γ) (i : ∀ p ∈ Γ, p ∈ Δ) : EqEnv Δ :=
  ⟨i _ a.r,i _ a.s,i _ a.t,i _ a.m⟩

end Q5Bounds.Frontend.SetProof.Order
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeOrderTransport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureIntersection
section


/-! # The trace test for an indexed intersection -/
noncomputable section

namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (subset both mapOn)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open CodeInduction
open private Line.rename_and Line.rename_ex from Hub.ClassCost

variable {n m : Nat} {Γ : List (HF.Formula n)}
  {M D J s l k δ g c i : Fin n}

def indexed (g δ : Fin n) : HF.Formula n :=
  .all (.all (.imp (entry g.succ.succ 1 0) (.mem 1 δ.succ.succ)))

def hasHit (g i J s : Fin n) :=
  ex (andF (entry g.succ i.succ 0) (hit J.succ s.succ 0))

def atEach (g δ J s : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 δ.succ) (hasHit g.succ 0 J.succ s.succ))

def inAll (x δ g : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 δ.succ)
    (.all (.imp (entry g.succ.succ 1 0) (.mem x.succ.succ 0))))

def sliced (c D δ g : Fin n) : HF.Formula n :=
  .all (both (.mem 0 c.succ) (andF (.mem 0 D.succ) (inAll 0 δ.succ g.succ)))

def traced (c D δ g J s : Fin n) :=
  andF (sliced c D δ g)
    (.imp (hit J s D) (.imp (atEach g δ J s) (hit J s c)))

def intersection (k M D J s : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 k.succ) (.all (.imp (mapOn 0 1 M.succ.succ)
    (andF (indexed 0 1) (ex (traced 0 D.succ.succ.succ 2 1
      J.succ.succ.succ s.succ.succ.succ))))))

def belowEach (c g : Fin n) : HF.Formula n :=
  .all (.all (.imp (entry g.succ.succ 1 0) (subset c.succ.succ 0)))

def lowerBound (M g : Fin n) := ex (andF (.mem 0 M.succ) (belowEach 0 g.succ))

theorem mapEach (f : Fin n → Fin m) (g δ J s : Fin n) :
    rename f (atEach g δ J s) = atEach (f g) (f δ) (f J) (f s) := by
  simp only [atEach,hasHit,Line.rename_ex,Line.rename_and,mapHit,rename]
  rfl

theorem entDepth (g i a : Fin n) :
    depth (entry g i a) = 24 := by
  change depth (rename (SetArithmetic.three g i a) (entry 0 1 2)) = _
  rw [depth_rename]
  decide +kernel

theorem graphDepth (g i a : Fin n) :
    depth (mapOn g i a) = 39 := by
  change depth (rename (SetArithmetic.three g i a) (mapOn 0 1 2)) = _
  rw [depth_rename]
  decide +kernel

theorem ordDepth (g i a : Fin n) :
    depth (ordered g i a) = 19 := by
  change depth (rename (SetArithmetic.three g i a) (ordered 0 1 2)) = _
  rw [depth_rename]
  decide +kernel

macro "intersection_bound" : tactic =>
  `(tactic| (simp only [price,R,intersection,lowerBound,belowEach,traced,sliced,inAll,
    indexed,atEach,hasHit,hit,both,subset,depth_and,depth_ex,depth_rename,depth,
    entDepth,graphDepth,ordDepth,functional] <;> decide +kernel))

theorem intersectionDepth (k M D J s : Fin n) : depth (intersection k M D J s) ≤ 512 := by
  intersection_bound

private theorem Has.chooseHit (h : Has Γ M D J s l)
    (v : Pr Γ (ex (andF (.mem 0 M.succ) (entry g.succ i.succ 0))) 64) :
    Pr Γ (hasHit g i J s) 160 := by
  let r := andF (.mem 0 M.succ) (entry g.succ i.succ 0)
  let Δ := r :: Γ.map (rename Fin.succ)
  have f : Pr Δ r 0 := take List.mem_cons_self
  unfold r at f
  have x := ((h.fresh.push r).read (f.left (by intersection_bound))).2
  have p := (f.right (by intersection_bound)).andI x (by intersection_bound)
  have out : Pr Δ (rename Fin.succ (hasHit g i J s)) 112 := by
    refine pad ?_ (show 111 ≤ 112 by decide)
    rw [hasHit,Line.rename_ex]
    refine Deriv.exI 0 (d:=99) ?_ ?_
    · simp only [Line.rename_and,mapHit]
      exact p
    · simp only [Line.rename_and,mapHit]
      intersection_bound
  exact v.exE out (by intersection_bound) (by intersection_bound)

/-- Project totality of the actual map and open a witness inside the
index binder. Only its entry and the seed hit pass through the binder. -/
theorem Has.hitEach (h : Has Γ M D J s l) (v : Pr Γ (mapOn g δ M) 0) :
    Pr Γ (atEach g δ J s) 166 := by
  have t : Pr Γ (.all (.imp (.mem 0 δ.succ)
      (ex (andF (.mem 0 M.succ.succ) (entry g.succ.succ 1 0))))) 48 := by
    have q := v.right (by intersection_bound)
    exact q.left (by intersection_bound)
  let Δ := HF.Formula.mem 0 δ.succ :: Γ.map (rename Fin.succ)
  have i : Pr Δ (.mem 0 δ.succ) 0 := take List.mem_cons_self
  have b := t.fresh.enlarge (show _ ≤ R by intersection_bound) le_rfl
  have u := ap (b.weaken (fun _ j => .tail _ j)) i
  have x := (h.fresh.push (.mem 0 δ.succ)).chooseHit (g:=g.succ) (i:=0)
    (pad u (by decide))
  exact x.impI.allI.enlarge (by intersection_bound) le_rfl

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureIntersection

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSupportPair
section



/-! # Decoding an entry at the rank of the measure argument

The doubleton argument of CodeOrderDoubleton and CodeOrderDecode, specialized
to the measure rank. The equality rules are the rank-parametric Order.AtRank
proofs. Only the four ordinary equality axioms need to survive each binder.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open Order.AtRank (extra)
variable {n d e : Nat} {Γ : List (HF.Formula n)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

abbrev Env (Γ : List (HF.Formula n)) := Order.EqEnv Γ

theorem Env.refl (h : Env Γ) (x : Fin n) : Pr Γ (.eq x x) 2 :=
  Order.AtRank.refl (by decide) h x

theorem Env.symm (h : Env Γ) (a : Pr Γ (.eq x y) d) : Pr Γ (.eq y x) (d+5) :=
  Order.AtRank.symm (by decide) h a

theorem Env.trans (h : Env Γ) (a : Pr Γ (.eq x y) d) (b : Pr Γ (.eq y z) e) :
    Pr Γ (.eq x z) (max d e+8) := Order.AtRank.trans (by decide) h a b

theorem Env.mem (h : Env Γ) (a : Pr Γ (.eq x u) d) (b : Pr Γ (.eq y v) e) :
    Pr Γ (.imp (.mem x y) (.mem u v)) (max d e+10) := Order.AtRank.mem (by decide) h a b

theorem Env.push (a : Env Γ) (p : HF.Formula n) : Env (p :: Γ) :=
  Order.EqEnv.push a p

theorem Env.next (a : Env Γ) (p : HF.Formula (n+1)) :
    Env (p :: Γ.map (rename Fin.succ)) := Order.EqEnv.next a p

variable {r : HF.Formula n} {f : Nat}

private theorem orLeft (t : Pr Γ p d) (hp : depth p ≤ 2) (hq : depth q ≤ 2) :
    Pr Γ (orF p q) (d+16) := by
  let neg := p.imp .bot
  have b : Pr (neg :: Γ) neg 0 := take List.mem_cons_self
  have c := extra (q.imp .bot) (ap b (extra neg t))
  apply c.impI.classical.impI.enlarge
  · simp only [price,neg,depth,R]
    omega
  · omega

private theorem orRight (t : Pr Γ q d) (hp : depth p ≤ 2) (hq : depth q ≤ 2) :
    Pr Γ (orF p q) (d+16) := by
  apply (extra (p.imp .bot) t).impI.enlarge
  · simp only [price,depth,R]
    omega
  · omega

theorem orCases (t : Pr Γ (orF p q) d)
    (a : Pr (p :: Γ) r e) (b : Pr (q :: Γ) r f)
    (hp : depth p ≤ 2) (hq : depth q ≤ 2) (hr : depth r ≤ 4) :
    Pr Γ r (max d (max e f)+24) := by
  let neg := r.imp .bot
  have h : Pr (neg :: Γ) neg 0 := take List.mem_cons_self
  have u : Pr (p :: neg :: Γ) r e := a.weaken (by
    intro v i
    rcases List.mem_cons.mp i with rfl | j
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ j))
  have nq := (ap (extra p h) u).impI
  have out := (extra neg t).mp nq
  have bad := h.mp ((b.impI.weaken (Θ:=neg :: Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · simp only [neg,price,depth,R]
    omega
  · omega

theorem Env.leftMem (a : Env Γ) (t : Pr Γ (doubleton x y z) 48) :
    Pr Γ (.mem x z) 80 := by
  have hit : Pr Γ (andF ((HF.Formula.mem x z).imp (orF (.eq x x) (.eq x y)))
      ((orF (.eq x x) (.eq x y)).imp (.mem x z))) 50 :=
    (t.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (hit.right (of_decide_eq_true rfl))
    (orLeft (a.refl x) (of_decide_eq_true rfl) (of_decide_eq_true rfl))) (by decide)

theorem Env.rightMem (a : Env Γ) (t : Pr Γ (doubleton x y z) 48) :
    Pr Γ (.mem y z) 80 := by
  have hit : Pr Γ (andF ((HF.Formula.mem y z).imp (orF (.eq y x) (.eq y y)))
      ((orF (.eq y x) (.eq y y)).imp (.mem y z))) 50 :=
    (t.allE y).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (hit.right (of_decide_eq_true rfl))
    (orRight (a.refl y) (of_decide_eq_true rfl) (of_decide_eq_true rfl))) (by decide)

theorem doubletonOut (t : Pr Γ (doubleton x y z) 48) (u : Pr Γ (.mem w z) d) :
    Pr Γ (orF (.eq w x) (.eq w y)) (max d 74+1) := by
  have hit : Pr Γ (andF ((HF.Formula.mem w z).imp (orF (.eq w x) (.eq w y)))
      ((orF (.eq w x) (.eq w y)).imp (.mem w z))) 50 :=
    (t.allE w).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (hit.left (of_decide_eq_true rfl)) u) (by omega)

theorem singletonOut (t : Pr Γ (doubleton x x z) 48) (u : Pr Γ (.mem w z) d) :
    Pr Γ (.eq w x) (max d 74+25) :=
  pad (orCases (doubletonOut t u) (take (d:=0) List.mem_cons_self)
    (take (d:=0) List.mem_cons_self) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

theorem Env.move (a : Env Γ) (b : Pr Γ (.eq x y) 0) (c : Pr Γ (.mem z x) 80) :
    Pr Γ (.mem z y) 81 := ap (a.mem (a.refl z) b) c

theorem Env.back (a : Env Γ) (b : Pr Γ (.eq x y) 0) (c : Pr Γ (.mem z y) 80) :
    Pr Γ (.mem z x) 81 := ap (a.mem (a.refl z) (a.symm b)) c

structure Parts (Γ : List (HF.Formula n)) (x y w s b : Fin n) : Prop where
  singleton : Pr Γ (doubleton x x s) 48
  both : Pr Γ (doubleton x y b) 48
  outer : Pr Γ (doubleton s b w) 48

variable {s b t c : Fin n}

theorem Parts.first (a : Parts Γ x y w s b) (j : Parts Γ u v w t c)
    (h : Env Γ) : Pr Γ (.eq x u) 160 := by
  have tw := doubletonOut a.outer (h.leftMem j.outer)
  have xs := h.leftMem a.singleton
  have xb := h.leftMem a.both
  have x₁ : Pr (.eq t s :: Γ) (.mem x t) 81 :=
    (h.push _).back (take List.mem_cons_self) (extra _ xs)
  have x₂ : Pr (.eq t b :: Γ) (.mem x t) 81 :=
    (h.push _).back (take List.mem_cons_self) (extra _ xb)
  have xt := orCases tw x₁ x₂ (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (singletonOut j.singleton xt) (by decide)

theorem Parts.union (a : Parts Γ x y w s b) (j : Parts Γ u v w t c)
    (h : Env Γ) : Pr Γ (orF (.eq y u) (.eq y v)) 160 := by
  have bw := doubletonOut j.outer (h.rightMem a.outer)
  have yb := h.rightMem a.both
  have y₁ : Pr (.eq b t :: Γ) (.mem y t) 81 :=
    (h.push _).move (take List.mem_cons_self) (extra _ yb)
  have y₂ : Pr (.eq b c :: Γ) (.mem y c) 81 :=
    (h.push _).move (take List.mem_cons_self) (extra _ yb)
  have r₁ := orLeft (q:=.eq y v) (singletonOut (extra _ j.singleton) y₁)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have r₂ := doubletonOut (extra _ j.both) y₂
  exact pad (orCases bw r₁ r₂ (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem Parts.second (a : Parts Γ x y w s b) (j : Parts Γ u v w t c)
    (h : Env Γ) : Pr Γ (.eq y v) 256 := by
  have yu := a.union j h
  have vx := j.union a h
  let Δ := HF.Formula.eq y u :: Γ
  have yx := (h.push (.eq y u)).trans (take (d:=0) List.mem_cons_self)
    (extra _ (j.first a h))
  have x₁ : Pr (.eq v x :: Δ) (.eq y v) 176 :=
    (h.push _ |>.push _).trans (extra _ yx) ((h.push _ |>.push _).symm
      (take (d:=0) List.mem_cons_self))
  have x₂ : Pr (.eq v y :: Δ) (.eq y v) 5 :=
    (h.push _ |>.push _).symm (take (d:=0) List.mem_cons_self)
  have r := orCases (extra _ vx) x₁ x₂ (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (orCases yu r (take (d:=0) List.mem_cons_self)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

private def support (x y w i j : Fin n) :=
  andF (doubleton x x i) (andF (doubleton x y j) (doubleton i j w))

private def witnesses (x y w : Fin n) : HF.Formula (n+2) :=
  support x.succ.succ y.succ.succ w.succ.succ 1 0

private def scope (Γ : List (HF.Formula n)) (x y w : Fin n) :=
  witnesses x y w :: (ex (witnesses x y w) :: Γ.map (rename Fin.succ)).map (rename Fin.succ)

private theorem scopeEnv (h : Env Γ) (x y w : Fin n) : Env (scope Γ x y w) :=
  (h.next (ex (witnesses x y w))).next (witnesses x y w)

private theorem scopeMem (a : p ∈ Γ) (x y w : Fin n) :
    rename Fin.succ (rename Fin.succ p) ∈ scope Γ x y w :=
  .tail _ (List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem a)))

private theorem openOrdered (a : ordered x y w ∈ Γ)
    (b : Pr (scope Γ x y w) (rename Fin.succ (rename Fin.succ p)) d)
    (r : price p + 64 ≤ R) : Pr Γ p (d+96) := by
  have t : Pr Γ (ex (ex (witnesses x y w))) 0 := take a
  have k : Pr (ex (witnesses x y w) :: Γ.map (rename Fin.succ))
      (ex (witnesses x y w)) 0 := take List.mem_cons_self
  have r' : price (rename Fin.succ p) + 64 ≤ R := by rw [price,depth_rename]; exact r
  exact pad (t.exE (q:=p) (k.exE (q:=rename Fin.succ p) b (of_decide_eq_true rfl) r')
    (of_decide_eq_true rfl) r) (by omega)

private theorem partsOf {i j : Fin n} (a : support x y w i j ∈ Γ) :
    Parts Γ x y w i j := by
  have t : Pr Γ (andF (doubleton x x i) (andF (doubleton x y j) (doubleton i j w))) 0 :=
    take a
  have b := t.right (of_decide_eq_true rfl)
  exact ⟨pad (t.left (of_decide_eq_true rfl)) (by decide),
    b.left (of_decide_eq_true rfl), b.right (of_decide_eq_true rfl)⟩

theorem Env.components (h : Env Γ) (a : ordered x y w ∈ Γ) (b : ordered u v w ∈ Γ) :
    Pr Γ (andF (.eq x u) (.eq y v)) 472 := by
  let Δ := scope Γ x y w
  let Θ := scope Δ u.succ.succ v.succ.succ w.succ.succ
  have k : Env Θ := scopeEnv (scopeEnv h x y w) u.succ.succ v.succ.succ w.succ.succ
  have left : Parts Θ x.succ.succ.succ.succ y.succ.succ.succ.succ
      w.succ.succ.succ.succ 3 2 :=
    partsOf (scopeMem (Γ:=Δ) (p:=witnesses x y w) List.mem_cons_self
      u.succ.succ v.succ.succ w.succ.succ)
  have right : Parts Θ u.succ.succ.succ.succ v.succ.succ.succ.succ
      w.succ.succ.succ.succ 1 0 := partsOf List.mem_cons_self
  have out := (left.first right k).andI (left.second right k) (of_decide_eq_true rfl)
  have i : ordered u.succ.succ v.succ.succ w.succ.succ ∈ Δ := scopeMem b x y w
  refine openOrdered (d:=376) a ?_ (of_decide_eq_true rfl)
  exact openOrdered (d:=280) i out (of_decide_eq_true rfl)

theorem Env.injective (h : Env Γ) (a : ordered x y w ∈ Γ) (b : ordered u v w ∈ Γ) :
    Pr Γ (.eq x u) 496 ∧ Pr Γ (.eq y v) 496 :=
  ⟨(h.components a b).left (of_decide_eq_true rfl),
    (h.components a b).right (of_decide_eq_true rfl)⟩

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSupportPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetSupply
section


/-! # Simultaneously filling the formal hypotheses of a deduction

The additional height is the largest height of a supplied proof. Repeated
uses do not multiply that height. Neither variables nor assumptions need
to be mapped injectively. -/
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private CodeInduction.Line.rename_comp from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n m k e r d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {u : HF.Formula n} {f : Fin n → Fin m}

private theorem priceMove (u : HF.Formula n) (f : Fin n → Fin m) :
    price (rename f u) = price u := by rw [price,depth_rename,price]

theorem Deriv.supply (a : Deriv Γ u r d) (room : r ≤ k)
    (provide : ∀ z ∈ Γ, Deriv Δ (rename f z) k e) :
    Deriv Δ (rename f u) k (e+d) := by
  induction a generalizing m with
  | hyp i => exact provide _ i
  | @impI n Γ p q r d a ih =>
    have body := ih (Δ:=rename f p :: Δ) (f:=f) (max_le_iff.mp room).1 (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) (Nat.zero_le _)
      · exact (provide z hz).weaken fun _ i => .tail _ i)
    have bound := (priceMove (p.imp q) f).le.trans (max_le_iff.mp room).2
    exact body.impI.enlarge (max_le le_rfl bound) (by omega)
  | mp _ _ ih jh =>
    have b := ih (max_le_iff.mp room).1 provide
    rw [rename] at b
    exact (b.mp (jh (max_le_iff.mp room).2 provide)).enlarge (max_le le_rfl le_rfl) (by omega)
  | @classical n Γ p _ _ _ ih =>
    have b := ih (max_le_iff.mp room).1 provide
    have bound := (priceMove p f).le.trans (max_le_iff.mp room).2
    exact b.classical.enlarge (max_le le_rfl bound) (by omega)
  | @allI n Γ p _ _ _ ih =>
    let g : Fin (n+1) → Fin (m+1) := Fin.cases 0 (Fin.succ ∘ f)
    have b := ih (Δ:=Δ.map (rename Fin.succ)) (f:=g) (max_le_iff.mp room).1 (by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      have s := (provide _ hv).subst Fin.succ
      rw [CodeInduction.Line.rename_comp] at s ⊢
      exact s)
    have bound := (priceMove (.all p) f).le.trans (max_le_iff.mp room).2
    exact (b.allI (Δ:=Δ)).enlarge (max_le le_rfl bound) (by omega)
  | @allE n Γ p _ _ _ i ih =>
    have b := (ih (max_le_iff.mp room).1 provide).specialise (f i) (max_le_iff.mp room).2
    rw [CodeInduction.Line.rename_comp,
      show f ∘ atSlot i = Fin.cases (f i) f from funext (Fin.cases rfl fun _ => rfl)]
    exact b.enlarge le_rfl (by omega)
  | subst _ σ ih =>
    rw [CodeInduction.Line.rename_comp]
    apply ih room
    intro z hz
    have b := provide _ (List.mem_map_of_mem (f:=rename σ) hz)
    rwa [CodeInduction.Line.rename_comp] at b
  | weaken _ incl ih => exact ih room fun z hz => provide z (incl z hz)
  | enlarge _ rk ht ih =>
    exact (ih (rk.trans room) provide).enlarge le_rfl (Nat.add_le_add_left ht e)

theorem Deriv.supplyAll {Θ : List (HF.Formula n)} (a : Deriv Γ u r d) (room : r ≤ k)
    (provide : ∀ z ∈ Γ, Deriv Θ z k e) : Deriv Θ u k (e+d) := by
  rw [← renameId u]
  apply a.supply room
  intro v hv
  rw [renameId]
  exact provide _ hv

/-- Inline a proof of the first hypothesis without constructing an
implication whose rank would have to include both formulas. -/
theorem Deriv.inlineProof {v : HF.Formula n} (a : Deriv (v :: Γ) u k d)
    (p : Deriv Γ v k e) : Deriv Γ u k (e+d) := by
  apply a.supplyAll le_rfl
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact p
  · exact (Deriv.hyp hz).enlarge (Nat.zero_le _) (Nat.zero_le _)

end Q5Bounds.Frontend.SetProof
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetSupply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRestrictTransfer
section





/-! # Restricting a huge pair to a region -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Restrict
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.Relativize (rel)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Seed.Support (Env)
open Order.AtRank (extra)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
variable {r n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U x y z a b c : Fin n} {P Q : HF.Formula n}
  {σ : Fin r → Fin n} {i j l : Fin r} {p q : HF.Formula r} {v : HF.Formula (r+1)}

/-! Ordinary deductions for restricting a huge pair to a region.
A guard may use the old values of all but the first k slots, so it can
account for a witness before nested quantifiers have all been opened. -/

structure Assumptions (Γ : List (HF.Formula n)) (U : Fin n) : Prop where
  eq : Env Γ
  region : Pr Γ (rename (fun _ => U) Line.regionF) 0

theorem Assumptions.map (s : Assumptions Γ U) (i : Force.extend f Γ Δ) :
    Assumptions Δ (f U) := by
  have l := move i s.region
  rw [Line.rename_comp] at l
  exact ⟨s.eq.map i,l⟩

theorem Assumptions.push (s : Assumptions Γ U) (P : HF.Formula n) :
    Assumptions (P :: Γ) U := ⟨s.eq.push P,extra P s.region⟩

theorem Assumptions.fresh (s : Assumptions Γ U) :
    Assumptions (Γ.map (rename Fin.succ)) U.succ :=
  s.map (fun _ h => List.mem_map_of_mem h)

theorem Assumptions.below (s : Assumptions Γ U) (l : Pr Γ (.mem x U) d)
    (h : Pr Γ (.mem y x) e) : Pr Γ (.mem y U) (max (max 28 d+1) e+1) := by
  have reg := s.region
  have size : depth (rename (fun _ => U) Line.regionF) ≤ 800 :=
    (depth_rename ..).le.trans Line.region_depth
  rw [Line.regionF,Line.rename_and] at reg size
  have t : Pr Γ (.imp (.mem x U) (.imp (.mem y x) (.mem y U))) 28 :=
    (((reg.left (cost (size.trans (by decide)))).allE x).allE y).enlarge
      (of_decide_eq_true rfl) le_rfl
  exact ap (ap t l) h

def Live (Γ : List (HF.Formula n)) (U : Fin n) (σ : Fin r → Fin n) (k : Nat) :=
  ∀ i, k ≤ i.val → Pr Γ (.mem (σ i) U) 0

def push (σ : Fin r → Fin n) : Fin (r+1) → Fin (n+1) := Fin.cases 0 (Fin.succ ∘ σ)

theorem Live.add (b : Live Γ U σ k) (P : HF.Formula n) : Live (P :: Γ) U σ k :=
  fun i h => extra P (b i h)

theorem Live.lift (b : Live Γ U σ k) :
    Live (Γ.map (rename Fin.succ)) U.succ (push σ) (k+1) := by
  intro i
  cases i using Fin.cases with
  | zero => intro h; change k+1 ≤ 0 at h; omega
  | succ j =>
    intro h
    exact (b j (Nat.le_of_succ_le_succ h)).subst Fin.succ

theorem Live.next (b : Live Γ U σ 0) :
    Live (.mem 0 U.succ :: Γ.map (rename Fin.succ)) U.succ (push σ) 0 := by
  intro i _
  cases i using Fin.cases with
  | zero => exact take List.mem_cons_self
  | succ j => exact extra _ (b.lift j.succ (Nat.succ_pos _))

def guardCost (p : HF.Formula r) : Nat := (depth p+1)*100000
def height (p : HF.Formula r) : Nat := (depth p+1)*1000000

def Guard (p : HF.Formula r) (i : Fin r) (k : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {U : Fin n} {σ : Fin r → Fin n},
    Assumptions Γ U → Live Γ U σ k → depth p ≤ 500 → Pr Γ (rename σ p) 0 →
      Pr Γ (.mem (σ i) U) (guardCost p)

def Down (p : HF.Formula r) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {U : Fin n} {σ : Fin r → Fin n},
    Assumptions Γ U → Live Γ U σ 0 → depth p ≤ 420 → Pr Γ (rename σ p) 0 →
      Pr Γ (rel p U σ) (height p)

def Up (p : HF.Formula r) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {U : Fin n} {σ : Fin r → Fin n},
    Assumptions Γ U → Live Γ U σ 0 → depth p ≤ 420 → Pr Γ (rel p U σ) 0 →
      Pr Γ (rename σ p) (height p)

theorem useAt (h : Pr Γ P d) (g : Pr (P::Γ) Q e)
    (l : depth P ≤ 1000) (r : depth Q ≤ 1000) :
    Pr Γ Q (max d e + 3) :=
  (h.cut g).enlarge (max_le (max_le le_rfl (cost (by rw [depth]; omega))) le_rfl) (by omega)

theorem Down.imp (a : Up p) (b : Down q) : Down (p.imp q) := by
  intro n Γ U σ s v bd h
  rw [rename] at h
  rw [rel]
  have l := relDepth p U σ
  have r := relDepth q U σ
  have size := depth_rename σ q
  rw [depth] at bd
  let A := rel p U σ
  have t := a (s.push A) (v.add A) (by omega) (take List.mem_cons_self)
  have u := ap (extra A h) t
  have w := b ((s.push A).push (rename σ q)) ((v.add A).add _) (by omega) (take List.mem_cons_self)
  exact (useAt u w (by omega) (by omega)).impI.enlarge
    (max_le le_rfl (cost (by simp only [A,depth]; omega))) (by simp only [height,depth]; omega)

theorem Up.imp (a : Down p) (b : Up q) : Up (p.imp q) := by
  intro n Γ U σ s v bd h
  rw [rel] at h
  rw [rename]
  have r := relDepth q U σ
  have size := depth_rename σ q
  have size' := depth_rename σ p
  rw [depth] at bd
  let A := rename σ p
  have t := a (s.push A) (v.add A) (by omega) (take List.mem_cons_self)
  have u := ap (extra A h) t
  have w := b ((s.push A).push (rel q U σ)) ((v.add A).add _) (by omega) (take List.mem_cons_self)
  exact (useAt u w (by omega) (by omega)).impI.enlarge
    (max_le le_rfl (cost (by simp only [A,depth]; omega))) (by simp only [height,depth]; omega)

theorem Down.all (a : Down v) : Down (.all v) := by
  intro n Γ U σ s b bd h
  rw [rename] at h
  rw [rel]
  rw [depth] at bd
  have r := relDepth v U.succ (push σ)
  have l := depth_rename (push σ) v
  let G : HF.Formula (n+1) := .mem 0 U.succ
  let X := rename (push σ) v
  have hx : Pr (Γ.map (rename Fin.succ)) X 2 :=
    h.fresh.enlarge (max_le le_rfl (cost (by rw [depth]; change depth (rename (push σ) v) + 1 ≤ _; omega))) le_rfl
  have w := a ((s.fresh.push G).push X) (b.next.add X) (by omega) (take List.mem_cons_self)
  exact (w.inlineProof (extra G hx)).impI.allI.enlarge
    (max_le (max_le le_rfl (cost (by simp only [G,depth]; omega)))
      (cost (by simp only [G,depth]; omega))) (by simp only [height,depth]; omega)

theorem Up.all (g : Guard (.imp v .bot) 0 1) (a : Up v) : Up (.all v) := by
  intro n Γ U σ s b bd h
  rw [rel] at h
  rw [rename]
  rw [depth] at bd
  have r := relDepth v U.succ (push σ)
  have l := depth_rename (push σ) v
  let G : HF.Formula (n+1) := .mem 0 U.succ
  let X := rename (push σ) v
  let Y := rel v U.succ (push σ)
  have hx : Pr (Γ.map (rename Fin.succ)) (G.imp Y) 2 :=
    h.fresh.enlarge (max_le le_rfl (cost (by change depth (.all (G.imp Y)) ≤ _; simp only [G,Y,depth]; omega))) le_rfl
  have w := a ((s.fresh.push G).push Y) (b.next.add Y) (by omega) (take List.mem_cons_self)
  have u := (w.inlineProof (ap (extra G hx) (take (d:=0) List.mem_cons_self))).impI.enlarge
    (max_le le_rfl (cost (by change depth (G.imp X) ≤ _; simp only [G,X,depth]; omega))) le_rfl
  have e := g (s.fresh.push (X.imp .bot)) (b.lift.add _) (by simp only [depth]; omega)
    (take List.mem_cons_self)
  have t := ap (take (d:=0) (p:=X.imp .bot) List.mem_cons_self) (ap (extra _ u) e)
  exact t.impI.classical.allI.enlarge
    (max_le (max_le (max_le le_rfl (cost (by simp only [X,depth]; omega)))
      (cost (by dsimp only [X]; omega))) (cost (by simp only [depth,X]; omega)))
    (by simp only [height,guardCost,depth]; omega)

theorem Guard.dn (a : Guard p i k) : Guard (.imp (.imp p .bot) .bot) i k := by
  intro n Γ U σ s b bd h
  simp only [rename] at h
  simp only [depth] at bd
  have t := h.classical.enlarge (max_le le_rfl (cost (by rw [depth_rename]; omega))) le_rfl
  have u := a (s.push (rename σ p)) (b.add _) (by omega) (take List.mem_cons_self)
  exact pad (u.inlineProof t) (by simp only [guardCost,depth]; omega)

theorem Down.bot : Down (.bot : HF.Formula r) := fun _ _ _ h => pad h (Nat.zero_le _)
theorem Up.bot : Up (.bot : HF.Formula r) := fun _ _ _ h => pad h (Nat.zero_le _)
theorem Down.neg (a : Up p) : Down (p.imp .bot) := Down.imp a Down.bot
theorem Up.neg (a : Down p) : Up (p.imp .bot) := Up.imp a Up.bot
theorem Down.and (a : Down p) (b : Down q) : Down (andF p q) :=
  Down.neg (Up.imp a (Up.neg b))
theorem Up.and (a : Up p) (b : Up q) : Up (andF p q) :=
  Up.neg (Down.imp a (Down.neg b))
theorem Down.or (a : Down p) (b : Down q) : Down (orF p q) := Down.imp (Up.neg a) b
theorem Up.or (a : Up p) (b : Up q) : Up (orF p q) := Up.imp (Down.neg a) b
theorem Down.exists (g : Guard v 0 1) (a : Down v) : Down (ex v) :=
  Down.neg (Up.all g.dn (Up.neg a))
theorem Up.exists (a : Up v) : Up (ex v) := Up.neg (Down.all (Down.neg a))

structure Abs (p : HF.Formula r) : Prop where
  down : Down p
  up : Up p

theorem Abs.mem (i j : Fin r) : Abs (.mem i j) :=
  ⟨fun _ _ _ h => pad h (Nat.zero_le _), fun _ _ _ h => pad h (Nat.zero_le _)⟩
theorem Abs.eq (i j : Fin r) : Abs (.eq i j) :=
  ⟨fun _ _ _ h => pad h (Nat.zero_le _), fun _ _ _ h => pad h (Nat.zero_le _)⟩
theorem Abs.bot : Abs (.bot : HF.Formula r) := ⟨Down.bot, Up.bot⟩
theorem Abs.imp (a : Abs p) (b : Abs q) : Abs (p.imp q) := ⟨Down.imp a.up b.down,Up.imp a.down b.up⟩
theorem Abs.neg (a : Abs p) : Abs (p.imp .bot) := a.imp Abs.bot
theorem Abs.and (a : Abs p) (b : Abs q) : Abs (andF p q) := ⟨Down.and a.down b.down,Up.and a.up b.up⟩
theorem Abs.or (a : Abs p) (b : Abs q) : Abs (orF p q) := ⟨Down.or a.down b.down,Up.or a.up b.up⟩
theorem Abs.all (g : Guard (.imp v .bot) 0 1) (a : Abs v) : Abs (.all v) :=
  ⟨Down.all a.down,Up.all g a.up⟩
theorem Abs.exists (g : Guard v 0 1) (a : Abs v) : Abs (ex v) :=
  ⟨Down.exists g a.down,Up.exists a.up⟩

theorem Guard.mem (h : k ≤ j.val) : Guard (.mem i j) i k := by
  intro n Γ U σ s v _ t
  rw [rename] at t
  exact pad (s.below (v j h) t) (by simp only [guardCost,depth]; omega)

theorem Guard.eq (h : k ≤ j.val) : Guard (.eq i j) i k := by
  intro n Γ U σ s v _ t
  rw [rename] at t
  exact pad (ap (s.eq.mem (s.eq.symm t) (s.eq.refl U)) (v j h))
    (by simp only [guardCost,depth]; omega)

theorem Guard.left (g : Guard p i k) : Guard (andF p q) i k := by
  intro n Γ U σ s v bd t
  rw [depth_and] at bd
  rw [Line.rename_and] at t
  have u := t.left (cost (by rw [depth_and,depth_rename,depth_rename]; omega))
  have a := g (s.push _) (v.add _) (by omega) (take List.mem_cons_self)
  exact pad (a.inlineProof u) (by simp only [guardCost,depth_and]; omega)

theorem Guard.right (g : Guard q i k) : Guard (andF p q) i k := by
  intro n Γ U σ s v bd t
  rw [depth_and] at bd
  rw [Line.rename_and] at t
  have u := t.right (cost (by rw [depth_and,depth_rename,depth_rename]; omega))
  have a := g (s.push _) (v.add _) (by omega) (take List.mem_cons_self)
  exact pad (a.inlineProof u) (by simp only [guardCost,depth_and]; omega)

theorem Guard.exists (g : Guard v i.succ (k+1)) : Guard (ex v) i k := by
  intro n Γ U σ s b bd t
  rw [depth_ex] at bd
  rw [Line.rename_ex] at t
  have u := g (s.fresh.push _) (b.lift.add _) (by omega) (take List.mem_cons_self)
  exact pad (t.exE (q:=.mem (σ i) U) u
    (room (by rw [depth_ex,depth_rename]; omega)) (room (by rw [depth]; decide)))
    (by simp only [guardCost,depth_ex]; omega)

theorem Guard.antiLeft (g : Guard p i k) : Guard (.imp (.imp p q) .bot) i k := by
  intro n Γ U σ s v bd t
  simp only [rename] at t
  simp only [depth] at bd
  let P := rename σ p
  let Q := rename σ q
  let N := P.imp .bot
  have f := ap (extra P (take (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self))
    (take (d:=0) List.mem_cons_self)
  have l := depth_rename σ p
  have r := depth_rename σ q
  have a : Pr (N::Γ) (.imp P Q) 16 :=
    (extra (Q.imp .bot) f).impI.classical.impI.enlarge (r:=R)
      (by simp only [P,Q,price,R,depth]; omega) (by decide)
  have u := (ap (extra N t) a).impI.classical.enlarge (r:=R)
    (by simp only [N,P,depth,price,R]; omega) le_rfl
  have c := g (s.push _) (v.add _) (by omega) (take List.mem_cons_self)
  exact pad (c.inlineProof u) (by simp only [guardCost,depth]; omega)

theorem Guard.antiRight (g : Guard (.imp q .bot) i k) :
    Guard (.imp (.imp p q) .bot) i k := by
  intro n Γ U σ s v bd t
  simp only [rename] at t
  simp only [depth] at bd
  let P := rename σ p
  let Q := rename σ q
  have l := depth_rename σ p
  have r := depth_rename σ q
  have a : Pr (Q::Γ) (.imp P Q) 2 :=
    (extra P (take (d:=0) List.mem_cons_self)).impI.enlarge (r:=R)
      (by simp only [P,Q,price,R,depth]; omega) le_rfl
  have u := (ap (extra Q t) a).impI.enlarge (r:=R)
    (by simp only [Q,depth,price,R]; omega) le_rfl
  have c := g (s.push _) (v.add _) (by rw [depth,depth]; omega) (take List.mem_cons_self)
  exact pad (c.inlineProof u) (by simp only [guardCost,depth]; omega)

theorem Guard.antiAll (g : Guard (.imp v .bot) i.succ (k+1)) :
    Guard (.imp (.all v) .bot) i k := by
  intro n Γ U σ s b bd t
  simp only [rename] at t
  simp only [depth] at bd
  let N := (HF.Formula.mem (σ i) U).imp .bot
  let X := rename (push σ) v
  have a := g ((s.push N).fresh.push _) ((b.add N).lift.add _)
    (by rw [depth,depth]; omega) (take List.mem_cons_self)
  have nf : Pr ((N::Γ).map (rename Fin.succ)) (.imp (.mem (σ i).succ U.succ) .bot) 0 := (take (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self).subst Fin.succ
  have l := depth_rename (push σ) v
  have z := (ap (extra (X.imp .bot) nf) a).impI.classical.allI.enlarge (r:=R)
    (by simp only [X,price,R,depth]; omega) le_rfl
  exact (ap (extra N t) z).impI.classical.enlarge (r:=R)
    (by simp only [N,depth,price,R]; omega) (by simp only [guardCost,depth]; omega)

open private VonNeumannArithmetic.neg from Q5Bounds.Theory.VonNeumannArithmetic

theorem Guard.or (a : Guard p i k) (b : Guard q i k) :
    Guard (orF p q) i k := by
  intro n Γ U σ s v bd t
  simp only [orF,VonNeumannArithmetic.neg,depth] at bd
  simp only [orF,VonNeumannArithmetic.neg,rename] at t
  let N := (HF.Formula.mem (σ i) U).imp .bot
  let P := rename σ p
  let Q := rename σ q
  have f : Pr (N::Γ) N 0 := take List.mem_cons_self
  have u := a ((s.push N).push P) ((v.add N).add _) (by omega) (take List.mem_cons_self)
  have l := depth_rename σ p
  have r := depth_rename σ q
  have w := (ap (extra P f) u).impI.enlarge (r:=R) (by simp only [P,price,R,depth]; omega) le_rfl
  have z := b ((s.push N).push Q) ((v.add N).add _) (by omega) (take List.mem_cons_self)
  have e := useAt (ap (extra N t) w) z (by change depth Q ≤ _; dsimp only [Q]; omega) (by rw [depth]; decide)
  exact (ap f e).impI.classical.enlarge (r:=R) (by simp only [N,depth,price,R]; omega)
    (by simp only [guardCost,orF,VonNeumannArithmetic.neg,depth]; omega)

theorem Guard.antiBoth (a : Guard p i k) (b : Guard q i k) :
    Guard (.imp (Superhuge.both p q) .bot) i k := by
  intro n Γ U σ s v bd t
  simp only [depth,Superhuge.both,depth_and] at bd
  rw [rename,Superhuge.both,Line.rename_and,rename,rename,rename] at t
  let N := (HF.Formula.mem (σ i) U).imp .bot
  let P := rename σ p
  let Q := rename σ q
  have f : Pr (N::Γ) N 0 := take List.mem_cons_self
  have u := a ((s.push N).push P) ((v.add N).add _) (by omega) (take List.mem_cons_self)
  have z := b ((s.push N).push Q) ((v.add N).add _) (by omega) (take List.mem_cons_self)
  have l := depth_rename σ p
  have r := depth_rename σ q
  have w := (extra (Q.imp .bot) (ap (extra P f) u)).impI.classical.impI.enlarge (r:=R)
    (by simp only [P,Q,price,R,depth]; omega) le_rfl
  have v' := (extra (P.imp .bot) (ap (extra Q f) z)).impI.classical.impI.enlarge (r:=R)
    (by simp only [P,Q,price,R,depth]; omega) le_rfl
  have e := w.andI v' (by simp only [P,Q,price,R,depth_and,depth]; omega)
  exact (ap (extra N t) e).impI.classical.enlarge (r:=R) (by simp only [N,depth,price,R]; omega)
    (by simp only [guardCost,Superhuge.both,depth_and,depth]; omega)

section
open Superhuge
open private Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

def power (x b : Fin n) : HF.Formula n := .all (both (.mem 0 b.succ) (subset 0 x.succ))

theorem powerMap (f : Fin n → Fin m) : rename f (power x b) = power (f x) (f b) := rfl

theorem powerUse (h : Pr Γ (power x b) 24) (c : Pr Γ (subset a x) e) :
    Pr Γ (.mem a b) (max 50 e+1) := by
  have p : Pr Γ (both (.mem a b) (subset a x)) 26 :=
    specialize h a (of_decide_eq_true rfl)
  exact ap (p.right (of_decide_eq_true rfl)) c

theorem Assumptions.withPower (s : Assumptions Γ U) (l : Pr Γ (.mem x U) 24)
    (sz : depth P ≤ 1024)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Assumptions Δ (f U) → ∀ b, Pr Δ (.mem b (f U)) 24 → Pr Δ (power (f x) b) 24 →
      Pr Δ (rename f P) d) : Pr Γ P (d+180) := by
  have reg := s.region
  have sz₁ : depth (rename (fun _ => U) Line.regionF) ≤ 800 :=
    (depth_rename ..).le.trans Line.region_depth
  rw [Line.regionF,Line.rename_and,Line.rename_and,Line.rename_and] at reg sz₁
  have h₁ := reg.right (cost (sz₁.trans (by decide)))
  simp only [depth_and] at sz₁
  have sm : depth (andF (rename (fun _ => U) Line.powersF)
      (andF (rename (fun _ => U) Line.commonF) (rename (fun _ => U) Line.omegaF))) ≤ 1024 := by
    simp only [depth_and]; omega
  let p := andF (.mem 0 U.succ) (power x.succ 0)
  have h : Pr Γ (.imp (.mem x U) (ex p)) 50 :=
    specialize (h₁.left (cost sm)) x (of_decide_eq_true rfl)
  have a : Pr (p::Γ.map (rename Fin.succ)) p 0 := take List.mem_cons_self
  exact pad ((ap h l).exE (q:=P) (go (f:=Fin.succ) (fun _ i => .tail _ (List.mem_map_of_mem i))
    (s.fresh.push p) 0 (a.left (of_decide_eq_true rfl)) (a.right (of_decide_eq_true rfl)))
    (of_decide_eq_true rfl) (room sz)) (by omega)

theorem Assumptions.withCommon (s : Assumptions Γ U) (hx : Pr Γ (.mem x U) 0)
    (hy : Pr Γ (.mem y U) 0) (sz : depth P ≤ 1024)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Assumptions Δ (f U) → ∀ b, Pr Δ (.mem b (f U)) 24 →
      Pr Δ (subset (f x) b) 48 → Pr Δ (subset (f y) b) 48 →
      Pr Δ (rename f P) d) : Pr Γ P (d+200) := by
  have reg := s.region
  have sz₁ : depth (rename (fun _ => U) Line.regionF) ≤ 800 :=
    (depth_rename ..).le.trans Line.region_depth
  rw [Line.regionF,Line.rename_and,Line.rename_and,Line.rename_and] at reg sz₁
  have h₁ := reg.right (cost (sz₁.trans (by decide)))
  simp only [depth_and] at sz₁
  have sm : depth (andF (rename (fun _ => U) Line.powersF)
      (andF (rename (fun _ => U) Line.commonF) (rename (fun _ => U) Line.omegaF))) ≤ 1024 := by
    simp only [depth_and]; omega
  let p := andF (.mem 0 U.succ) (andF (subset x.succ 0) (subset y.succ 0))
  have h : Pr Γ (.imp (.mem x U) (.imp (.mem y U) (ex p))) 76 :=
    ((((h₁.right (cost sm)).left
      (cost (by simp only [depth_and]; omega))).allE x).allE y).enlarge (of_decide_eq_true rfl) le_rfl
  have a : Pr (p::Γ.map (rename Fin.succ)) p 0 := take List.mem_cons_self
  have r := a.right (of_decide_eq_true rfl)
  exact pad ((ap (ap h hx) hy).exE (q:=P) (go (f:=Fin.succ) (fun _ i => .tail _ (List.mem_map_of_mem i))
    (s.fresh.push p) 0 (a.left (of_decide_eq_true rfl))
    (r.left (of_decide_eq_true rfl)) (r.right (of_decide_eq_true rfl)))
    (of_decide_eq_true rfl) (room sz)) (by omega)

theorem Assumptions.subset (s : Assumptions Γ U) (l : Pr Γ (.mem x U) 24)
    (q : Pr Γ (subset y x) d) : Pr Γ (.mem y U) (d+300) := by
  refine s.withPower (P:=.mem y U) (d:=d+120) l (by rw [depth]; decide) ?_
  intro m Δ f i t b h p
  have a := powerUse p (a:=f y) (move i q)
  exact pad (t.below h a) (by omega)

theorem Guard.subset (h : k ≤ j.val) : Guard (subset i j) i k := by
  intro n Γ U σ s v _ t
  exact pad (s.subset (pad (v j h) (by decide)) (y:=σ i) t) (by unfold guardCost; omega)
end

section
open Superhuge

theorem Assumptions.family (s : Assumptions Γ U) (l : Pr Γ (.mem x U) 0)
    (q : Pr Γ (.all (.imp (.mem 0 y.succ) (Superhuge.subset 0 x.succ))) d) :
    Pr Γ (.mem y U) (d+600) := by
  refine s.withPower (P:=.mem y U) (d:=d+420) (pad l (by decide)) (by rw [depth]; decide) ?_
  intro m Δ f i t b h p
  refine t.subset (y:=f y) (d:=d+120) h ?_
  let H := HF.Formula.mem 0 (f y).succ
  have r : Pr Δ (.all (.imp H (Superhuge.subset 0 (f x).succ))) d := move i q
  have a := ap (extra H (r.fresh.enlarge (r:=R) (of_decide_eq_true rfl) le_rfl))
    (take (d:=0) List.mem_cons_self)
  have pw : Pr (H::Δ.map (rename Fin.succ)) (power (f x).succ b.succ) 24 := extra H (p.subst Fin.succ)
  exact (powerUse pw a).impI.allI.enlarge (of_decide_eq_true rfl) (by omega)

theorem Guard.filter (h : k ≤ j.val) : Guard (ultrafilter i j) i k := by
  refine Guard.right (Guard.left ?_)
  intro n Γ U σ s v _ t
  have q : Pr Γ (.all (.imp (.mem 0 (σ i).succ)
    (andF (Superhuge.subset 0 (σ j).succ) (ex (.mem 0 1))))) 0 := t
  refine pad (s.family (y:=σ i) (d:=100) (v j h) ?_) (by unfold guardCost; omega)
  let H := HF.Formula.mem 0 (σ i).succ
  have a := ap (extra H (q.fresh.enlarge (r:=R) (of_decide_eq_true rfl) le_rfl))
    (take (d:=0) List.mem_cons_self)
  exact (a.left (of_decide_eq_true rfl)).impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem Guard.domain (h : k ≤ l.val) : Guard (Two.domain i j l) i k := by
  intro n Γ U σ s v sm t
  have sz : depth (Two.domain (σ i) (σ j) (σ l)) ≤ 500 :=
    (depth_rename σ (Two.domain i j l)).le.trans sm
  have w : Pr Γ (Two.domain (σ i) (σ j) (σ l)) 0 := t
  refine pad (s.family (y:=σ i) (d:=100) (v l h) ?_) (by unfold guardCost; omega)
  let H := HF.Formula.mem 0 (σ i).succ
  have q := w.fresh.enlarge (r:=R) (max_le le_rfl (cost (sz.trans (by decide)))) le_rfl
  rw [Two.domain,depth] at sz
  have cut := q.left (cost (by unfold both at sz; omega))
  have a := ap (extra H cut) (take (d:=0) List.mem_cons_self)
  have proj := a.left (cost (by simp only [both,depth_and,depth] at sz ⊢; omega))
  exact proj.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)
end

section


theorem guardCheap (p : HF.Formula r) : 50000 ≤ guardCost p := by unfold guardCost; omega

theorem Guard.doubleLeft (h : k ≤ l.val) : Guard (doubleton i j l) i k := by
  intro n Γ U σ s v _ t
  have u := s.eq.leftMem (x:=σ i) (y:=σ j) (z:=σ l) (pad t (by decide))
  exact pad (s.below (v l h) u) (of_decide_eq_true rfl)

theorem Guard.doubleRight (h : k ≤ l.val) : Guard (doubleton i j l) j k := by
  intro n Γ U σ s v _ t
  have u := s.eq.rightMem (x:=σ i) (y:=σ j) (z:=σ l) (pad t (by decide))
  exact pad (s.below (v l h) u) (of_decide_eq_true rfl)

theorem Abs.doubleton (i j l : Fin r) : Abs (doubleton i j l) := by
  have a := Abs.mem (0 : Fin (r+1)) l.succ
  have b := (Abs.eq (0 : Fin (r+1)) i.succ).or (Abs.eq 0 j.succ)
  exact Abs.all (Guard.antiBoth (Guard.mem (Nat.succ_pos _))
    (Guard.or (Guard.eq (Nat.succ_pos _)) (Guard.eq (Nat.succ_pos _))))
    ((a.imp b).and (b.imp a))

attribute [local irreducible] Guard in
theorem Abs.ordered (i j l : Fin r) : Abs (ordered i j l) := by
  unfold VonNeumannArithmetic.ordered
  exact Abs.exists (Guard.exists (i:=0) (k:=1) (Guard.right (Guard.right (Guard.doubleLeft
    (i:=1) (j:=0) (l:=l.succ.succ) (Nat.succ_le_succ (Nat.succ_pos l.val))))))
    (Abs.exists (Guard.right (Guard.right (Guard.doubleRight (i:=1) (j:=0) (l:=l.succ.succ) (Nat.succ_pos _))))
    ((Abs.doubleton _ _ _).and ((Abs.doubleton _ _ _).and (Abs.doubleton _ _ _))))

theorem Abs.entry (i j l : Fin r) : Abs (entry i j l) :=
  Abs.exists (Guard.right (Guard.mem (Nat.succ_pos _)))
    ((Abs.ordered _ _ _).and (Abs.mem _ _))

theorem Assumptions.row (s : Assumptions Γ U) (zOld : Pr Γ (.mem z U) 56)
    (ord : ordered x y z ∈ Γ) :
    Pr Γ (.mem x U) 240 ∧ Pr Γ (.mem y U) 240 := by
  have t : Assumptions (Seed.Support.scope Γ x y z) U.succ.succ := ((s.fresh.push (ex (Seed.Support.witnesses x y z))).fresh.push (Seed.Support.witnesses x y z))
  have so : Pr (Seed.Support.scope Γ x y z) (.mem z.succ.succ U.succ.succ) 56 := extra (Seed.Support.witnesses x y z) ((extra (ex (Seed.Support.witnesses x y z)) (zOld.subst Fin.succ)).subst Fin.succ)
  have parts := Seed.Support.partsOf (Γ:=Seed.Support.scope Γ x y z)
    (x:=x.succ.succ) (y:=y.succ.succ) (w:=z.succ.succ) (i:=1) (j:=0) List.mem_cons_self
  have head := t.below so (t.eq.rightMem parts.outer)
  have l := t.below head (t.eq.leftMem parts.both)
  have r := t.below head (t.eq.rightMem parts.both)
  exact ⟨pad (Seed.Support.openOrdered (p:=.mem x U) ord l (of_decide_eq_true rfl)) (by decide),
    pad (Seed.Support.openOrdered (p:=.mem y U) ord r (of_decide_eq_true rfl)) (by decide)⟩

theorem Guard.components (h : k ≤ i.val) (j l : Fin r) :
    Guard (entry i j l) j k ∧ Guard (entry i j l) l k := by
  have child : ∀ {n} {Γ : List (HF.Formula n)} {U : Fin n} {σ : Fin r → Fin n},
      Assumptions Γ U → Live Γ U σ k → Pr Γ (rename σ (entry i j l)) 0 →
      Pr Γ (andF (.mem (σ j) U) (.mem (σ l) U)) 440 := by
    intro n Γ U σ s b w
    let p := andF (ordered (σ j).succ (σ l).succ 0) (.mem 0 (σ i).succ)
    have e : Pr Γ (ex p) 0 := w
    have s' := s.fresh.push p
    have t : Pr (p::Γ.map (rename Fin.succ)) p 0 := take List.mem_cons_self
    have ord := t.left (of_decide_eq_true rfl)
    have m := t.right (of_decide_eq_true rfl)
    have z := s'.below (x:=(σ i).succ) (y:=0) (extra p ((b i h).subst Fin.succ)) m
    have row := (s'.push (ordered (σ j).succ (σ l).succ 0)).row (x:=(σ j).succ) (y:=(σ l).succ) (z:=0)
      (pad (extra _ z) (by decide)) List.mem_cons_self
    have a := (row.1.andI row.2 (of_decide_eq_true rfl)).inlineProof ord
    exact pad (e.exE (q:=andF (.mem (σ j) U) (.mem (σ l) U)) a
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)
  constructor
  · intro n Γ U σ s b _ w
    exact pad ((child s b w).left (of_decide_eq_true rfl)) ((show 440+24 ≤ 50000 by decide).trans (guardCheap _))
  · intro n Γ U σ s b _ w
    exact pad ((child s b w).right (of_decide_eq_true rfl)) ((show 440+24 ≤ 50000 by decide).trans (guardCheap _))

theorem Guard.first (h : k ≤ i.val) : Guard (entry i j l) j k :=
  (Guard.components h j l).1

theorem Guard.second (h : k ≤ i.val) : Guard (entry i j l) l k :=
  (Guard.components h j l).2
end

end Q5Bounds.Frontend.SetProof.Measure.Restrict
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRestrictTransfer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRestrictMap
section

/-! # Restriction of maps and bijections

In a counterexample to functionality or injectivity, each of the three
quantified objects occurs in an entry of the old graph. Recover it from
that entry, even if it is bound before the other two objects. -/
set_option pp.maxSteps 1300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Restrict
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.Relativize (rel)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Seed.Support (Env)
open Order.AtRank (extra)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost

variable {r n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U x y z a b c : Fin n} {P Q : HF.Formula n}
  {σ : Fin r → Fin n} {i j l : Fin r} {p q : HF.Formula r} {v : HF.Formula (r+1)}

open Superhuge
open Q5Bounds.Theory (ordinalFormula transitiveFormula)

theorem Abs.both (a : Abs p) (b : Abs q) : Abs (both p q) := (a.imp b).and (b.imp a)

theorem Abs.forMem (l : Fin r) (a : Abs v) : Abs (.all (.imp (.mem 0 l.succ) v)) :=
  Abs.all (Guard.antiLeft (Guard.mem (Nat.succ_pos l.val))) ((Abs.mem _ _).imp a)

theorem Abs.subset (i j : Fin r) : Abs (subset i j) :=
  Abs.forMem i (Abs.mem _ _)

theorem Abs.transitive (i : Fin r) : Abs (transitiveFormula i) :=
  Abs.forMem i (Abs.forMem 0 (Abs.mem 0 i.succ.succ))

theorem Abs.ordinal (i : Fin r) : Abs (ordinalFormula i) :=
  (Abs.transitive i).and (Abs.forMem i (Abs.transitive 0))

theorem Abs.exMem (l : Fin r) (a : Abs v) : Abs (ex (andF (.mem 0 l.succ) v)) :=
  Abs.exists (Guard.left (Guard.mem (Nat.succ_pos l.val))) ((Abs.mem _ _).and a)

attribute [local irreducible] Guard

theorem Abs.functional (i : Fin r) : Abs (functional i) := by
  unfold VonNeumannArithmetic.functional
  refine Abs.all (Guard.antiAll (i:=0) (Guard.antiAll (Guard.antiLeft
    (Guard.first (i:=i.succ.succ.succ) (j:=2) (l:=1)
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_pos i.val))))))) ?_
  refine Abs.all (Guard.antiAll (i:=0) (Guard.antiLeft
    (Guard.second (i:=i.succ.succ.succ) (j:=2) (l:=1)
      (Nat.succ_le_succ (Nat.succ_pos _))))) ?_
  refine Abs.all (Guard.antiRight (Guard.antiLeft
    (Guard.second (i:=i.succ.succ.succ) (j:=2) (l:=0) (Nat.succ_pos _)))) ?_
  exact (Abs.entry _ _ _).imp ((Abs.entry _ _ _).imp (Abs.eq _ _))

theorem Abs.mapOn (g i j : Fin r) : Abs (mapOn g i j) := by
  unfold Superhuge.mapOn
  refine (Abs.functional g).and ((Abs.forMem i (Abs.exMem j.succ (Abs.entry g.succ.succ 1 0))).and
    (Abs.forMem g ?_))
  refine Abs.exists (Guard.exists (i:=0) (k:=1) (Guard.left
    (Guard.mem (j:=i.succ.succ.succ) (Nat.succ_le_succ (Nat.succ_pos _))))) ?_
  exact Abs.exists (Guard.right (Guard.left (Guard.mem (j:=j.succ.succ.succ) (Nat.succ_pos _))))
    ((Abs.mem _ _).and ((Abs.mem _ _).and (Abs.ordered _ _ _)))

theorem Abs.bijective (g i j : Fin r) : Abs (bijective g i j) := by
  unfold Superhuge.bijective
  refine (Abs.mapOn g i j).and ((Abs.forMem j (Abs.exMem i.succ (Abs.entry g.succ.succ 0 1))).and ?_)
  refine Abs.all (Guard.antiAll (i:=0) (Guard.antiAll (Guard.antiLeft
    (Guard.first (i:=g.succ.succ.succ) (j:=2) (l:=0)
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_pos g.val))))))) ?_
  refine Abs.all (Guard.antiAll (i:=0) (Guard.antiRight (Guard.antiLeft
    (Guard.first (i:=g.succ.succ.succ) (j:=1) (l:=0)
      (Nat.succ_le_succ (Nat.succ_pos _)))))) ?_
  refine Abs.all (Guard.antiLeft (Guard.second (i:=g.succ.succ.succ) (j:=2) (l:=0)
    (Nat.succ_pos _))) ?_
  exact (Abs.entry _ _ _).imp ((Abs.entry _ _ _).imp (Abs.eq _ _))

end Q5Bounds.Frontend.SetProof.Measure.Restrict
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRestrictMap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRestrictNumber
section

/-! # Number absoluteness in the old domain

Every ambient number belongs to the old inductive set supplied with
the region. Conversely, apply the restricted definition of number to
this same set, using absoluteness of the inductive-set test. -/
set_option pp.maxSteps 1400
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Restrict
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.Relativize (rel)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Seed.Support (Env)
open Order.AtRank (extra)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost

variable {r n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U x y z a b c : Fin n} {P Q : HF.Formula n}
  {σ : Fin r → Fin n} {i j l : Fin r} {p q : HF.Formula r} {v : HF.Formula (r+1)}

open Superhuge
open private Line.omegaF from Hub.ClassCost
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
local notation "Ind" => LaverWA0.VonNeumannArithmetic.inductiveSet

theorem Abs.empty (i : Fin r) : Abs (empty i) :=
  Abs.forMem i Abs.bot

theorem Abs.successor (i j : Fin r) : Abs (successor i j) :=
  Abs.all (Guard.antiBoth (Guard.mem (Nat.succ_pos j.val))
    (Guard.or (Guard.mem (Nat.succ_pos i.val)) (Guard.eq (Nat.succ_pos i.val))))
    ((Abs.mem _ _).both ((Abs.mem _ _).or (Abs.eq _ _)))

theorem Abs.inductiveSet (i : Fin r) : Abs (Ind i) :=
  (Abs.exists (Guard.right (Guard.mem (Nat.succ_pos i.val))) ((Abs.empty 0).and (Abs.mem 0 i.succ))).and
    (Abs.forMem i (Abs.exists (Guard.right (Guard.mem (Nat.succ_pos _)))
      ((Abs.successor 1 0).and (Abs.mem 0 i.succ.succ))))

def exactNumbers (w : Fin n) : HF.Formula n := .all (both (.mem 0 w.succ) (number 0))
def witness (U : Fin n) : HF.Formula (n+1) :=
  andF (.mem 0 U.succ) (andF (Ind 0) (exactNumbers 0))

theorem Assumptions.omega (s : Assumptions Γ U) : Pr Γ (ex (witness U)) 72 := by
  have r := s.region
  have size : depth (rename (fun _ => U) Line.regionF) ≤ 800 :=
    (depth_rename ..).le.trans Line.region_depth
  simp only [Line.regionF,Line.rename_and] at r size
  have r' := r.right (cost (size.trans (by decide)))
  simp only [depth_and] at size
  have r'' := r'.right (cost (by rw [depth_and,depth_and]; omega))
  have h := r''.right (cost (by rw [depth_and]; omega))
  rw [Line.omegaF,Line.rename_ex,Line.rename_and,Line.rename_and] at h
  exact h

theorem omegaAt {Θ : List (HF.Formula (n+1))} (l : Pr Θ (witness U) 0)
    (i : Fin (n+1)) : Pr Θ (both (.mem i 0) (number i)) 50 := by
  exact specialize ((l.right (of_decide_eq_true rfl)).right (of_decide_eq_true rfl))
    i (of_decide_eq_true rfl)

theorem Guard.number (i : Fin r) : Guard (number i) i k := by
  intro n Γ U σ s _ _ t
  let Ω := witness U::Γ.map (rename Fin.succ)
  have h : Pr Ω (witness U) 0 := take List.mem_cons_self
  have q := omegaAt h (σ i).succ
  have m := ap (q.right (of_decide_eq_true rfl)) (extra _ (t.subst Fin.succ))
  have out := (s.fresh.push (witness U)).below (h.left (of_decide_eq_true rfl)) m
  exact pad (s.omega.exE (q:=.mem (σ i) U) out
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by unfold guardCost; omega)

private theorem inductiveAt (s : Assumptions Γ U) (v : Live Γ U σ 0) :
    Pr (witness U::Γ.map (rename Fin.succ)) (rel (Ind 0) U.succ (push σ))
      (24+(48+height (Ind (0:Fin (r+1))))) := by
  let Ω := witness U::Γ.map (rename Fin.succ)
  have h : Pr Ω (witness U) 0 := take List.mem_cons_self
  have old := h.left (of_decide_eq_true rfl)
  have ind := (h.right (of_decide_eq_true rfl)).left (of_decide_eq_true rfl)
  have ind' : Pr Ω (rename (push σ) (Ind 0)) 48 := ind
  let A := HF.Formula.mem 0 U.succ
  have indLive : Live (A::Ω) U.succ (push σ) 0 :=
    fun j b => by
      cases j using Fin.cases with
      | zero => exact take List.mem_cons_self
      | succ i => exact extra A (extra _ ((v i (Nat.zero_le _)).subst Fin.succ))
  have hi := (Abs.inductiveSet (0 : Fin (r+1))).down
    (((s.fresh.push (witness U)).push A).push (rename (push σ) (Ind 0)))
    (indLive.add _) (of_decide_eq_true rfl) (take List.mem_cons_self)
  exact (hi.inlineProof (extra A ind')).inlineProof old

private theorem readNumber (sm : depth (number i) ≤ 420)
    (t : Pr Γ (rel (number i) U σ) 0) :
    Pr (Γ.map (rename Fin.succ)) (.imp (.mem 0 U.succ)
      (.imp (rel (Ind 0) U.succ (push σ)) (.mem (σ i).succ 0))) 2 := by
  have sz := (relDepth (number i) U σ).trans (Nat.mul_le_mul_left 2 sm)
  rw [VonNeumannArithmetic.number, rel] at t sz
  exact t.fresh.enlarge (max_le le_rfl (cost (sz.trans (by decide)))) le_rfl

theorem Abs.number (i : Fin r) : Abs (number i) := by
  constructor
  · exact Down.all (Down.imp (Abs.inductiveSet 0).up (Abs.mem i.succ 0).down)
  intro n Γ U σ s v sm t
  let Ω := witness U::Γ.map (rename Fin.succ)
  have h : Pr Ω (witness U) 0 := take List.mem_cons_self
  have old := h.left (of_decide_eq_true rfl)
  have m := ap (ap (extra (witness U) (readNumber sm t)) old) (inductiveAt s v)
  have q := omegaAt h (σ i).succ
  have out := ap (q.left (of_decide_eq_true rfl)) m
  have len : depth (VonNeumannArithmetic.number i) =
      depth (Ind (0:Fin (r+1))) + 2 := by
    simp only [VonNeumannArithmetic.number,depth]
    omega
  exact pad (s.omega.exE (q:=rename σ (VonNeumannArithmetic.number i)) out
    (of_decide_eq_true rfl) (room (by rw [depth_rename]; omega))) (by unfold height; rw [len]; omega)

end Q5Bounds.Frontend.SetProof.Measure.Restrict
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRestrictNumber

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSupportGraph
section


/-! # Both coordinates of an entry of a map lie in the indicated sets -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (mapOn)
open SetArithmetic (rename)
open Order.AtRank (extra)

variable {n : Nat} {Γ : List (HF.Formula n)}
  {g i a j b w δ M : Fin n}

private theorem compare (h : Env Γ)
    (x : Pr Γ (ordered i a w) 24) (y : Pr Γ (ordered j b w) 48)
    (u : Pr Γ (.mem j δ) 24) (v : Pr Γ (.mem b M) 48) :
    Pr Γ (andF (.mem i δ) (.mem a M)) 537 := by
  let p := ordered i a w
  let q := ordered j b w
  have e := (h.push p).push q
  obtain ⟨ji,ba⟩ := e.injective (x:=j) (y:=b) (u:=i) (v:=a) (w:=w)
    List.mem_cons_self (.tail _ List.mem_cons_self)
  have k := ap (e.mem ji (e.refl δ)) (extra q (extra p u))
  have l := ap (e.mem ba (e.refl M)) (extra q (extra p v))
  have pair := k.andI l (by intersection_bound)
  exact (x.cut ((extra p y).cut pair)).enlarge (by intersection_bound) le_rfl

def recordF (w δ M : Fin n) : HF.Formula (n+2) :=
  andF (.mem 1 δ.succ.succ) (andF (.mem 0 M.succ.succ) (ordered 1 0 w.succ.succ))

private theorem recover (h : Env Γ) (x : Pr Γ (ordered i a w) 24)
    (t : Pr Γ (ex (ex (recordF w δ M))) 80) :
    Pr Γ (andF (.mem i δ) (.mem a M)) 633 := by
  let r := recordF w δ M
  let Δ := ex r :: Γ.map (rename Fin.succ)
  let Θ := r :: Δ.map (rename Fin.succ)
  have z : Pr Δ (ex r) 0 := take List.mem_cons_self
  have f : Pr Θ r 0 := take List.mem_cons_self
  unfold r recordF at f
  have v := f.right (by intersection_bound)
  have x' : Pr Θ (ordered i.succ.succ a.succ.succ w.succ.succ) 24 :=
    extra r ((extra (ex r) (x.subst Fin.succ)).subst Fin.succ)
  have p := compare (i:=i.succ.succ) (a:=a.succ.succ)
    (δ:=δ.succ.succ) (M:=M.succ.succ) (j:=1) (b:=0) ((h.next (ex r)).next r)
    x' (v.right (by intersection_bound)) (f.left (by intersection_bound))
    (v.left (by intersection_bound))
  have out : Pr Δ (andF (.mem i.succ δ.succ) (.mem a.succ M.succ)) 585 :=
    z.exE p (by unfold r recordF; intersection_bound) (by intersection_bound)
  exact t.exE (q:=andF (.mem i δ) (.mem a M)) out
    (by unfold recordF; intersection_bound) (by intersection_bound)

theorem Env.supported (h : Env Γ) (f : Pr Γ (mapOn g δ M) 0)
    (t : Pr Γ (entry g i a) 0) :
    Pr Γ (andF (.mem i δ) (.mem a M)) 681 := by
  let r := andF (ordered i.succ a.succ 0) (.mem 0 g.succ)
  let Δ := r :: Γ.map (rename Fin.succ)
  have b : Pr Δ r 0 := take List.mem_cons_self
  unfold r at b
  have m : Pr Γ (.all (.imp (.mem 0 g.succ)
      (ex (ex (recordF 0 δ.succ M.succ))))) 48 :=
    (f.right (by intersection_bound)).right (by intersection_bound)
  have z := m.fresh.enlarge (show _ ≤ R by unfold recordF; intersection_bound) le_rfl
  have c := ap (extra r z) (b.right (by intersection_bound))
  have out := recover (δ:=δ.succ) (M:=M.succ) (w:=0) (h.next r)
    (b.left (by intersection_bound)) (pad c (by decide))
  exact t.exE out (by intersection_bound) (by intersection_bound)

theorem Env.indices (h : Env Γ) (f : Pr Γ (mapOn g δ M) 0) :
    Pr Γ (indexed g δ) 715 := by
  let r := entry g.succ.succ 1 0
  let Δ := r :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have y : Env Δ := (h.fresh.fresh).push r
  have a : Pr Δ (mapOn g.succ.succ δ.succ.succ M.succ.succ) 0 :=
    extra r ((f.subst Fin.succ).subst Fin.succ)
  have v : Pr Δ (entry g.succ.succ 1 0) 0 := take List.mem_cons_self
  have z := (y.supported a v).left (by intersection_bound)
  exact z.impI.allI.allI.enlarge (by unfold r; intersection_bound) le_rfl

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSupportGraph
