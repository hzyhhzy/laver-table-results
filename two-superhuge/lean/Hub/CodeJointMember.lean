import Hub.CodeSearchAdjoinPatch
import Hub.CodePathSeparate
import Hub.CodeSetupArithmetic
import Hub.CodeRowInputBook
import Hub.CodeFamilyCleanValue
import Hub.CodeGroundReflection

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointMember
section


/-! # Selecting by a formula at dense refinements -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)
open Atoms.EqLogic (memAt eqAt carryActive carryEq active)
open private Force.trRename from Hub.CodeSiteTagRank
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q x y z h : Fin n} {σ : Fin 4 → Fin n} {f : Fin n → Fin m} {P : HF.Formula 5}
attribute [local irreducible] Force.tr

open private Line.Ground.depth_bound from Hub.ClassCost

private theorem useLive {u : HF.Formula n} {k : Nat} (nx : Pf Γ (named w x) Decide.H)
    (sm : depth u ≤ 36086) (large : Decide.H ≤ k)
    (a : Pf (named w x :: Γ) u k) : Pf Γ u (k+3) := by
  apply (nx.cut a).enlarge _ (by omega)
  simp only [price,named,depth,Force.K]; omega

private theorem replaceAt (A : Foundation.Data Γ w) (s : depth P ≤ 9000)
    (v : Pf Γ (Force.valid w p) 512) (l : Live Γ w σ)
    (nx : Pf Γ (named w x) Decide.H) (ny : Pf Γ (named w y) Decide.H)
    (e : Pf Γ (eqAt w p x y) T) (u : Pf Γ (At w p x σ P) (12*T)) :
    Pf Γ (At w p y σ P) (36*T) := by
  have sm : depth (At w p y σ P) ≤ 36086 := by
    have a : depth (At w p y σ P) ≤ 86+4*depth P := by
      unfold At tr; exact Line.Ground.depth_bound ..
    omega
  apply pad (useLive (k:=34*T+3) nx sm (by decide) ?_) (by decide)
  have i := addContext Γ (named w x)
  apply useLive (k:=34*T) (Foundation.carryName i ny) sm (by decide)
  have j := addContext (named w x :: Γ) (named w y)
  have k := comp i j
  exact pad (substitute (A.map k) s (carryValid k v) (liveMap l k)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (carryEq k e) (carryAt k u)) (by decide)

theorem Filtered.includeAt (a : Filtered Γ w y h σ P)
    (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (m : Pf Γ (memAt w p x h) 512) : Pf Γ (memAt w p x y) (15*T) := by
  apply pad (regular (σ:=two x y) (d:=14*T) A v (.mem 0 1) (by decide) ?_) (by decide)
  intro n' Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have neg : Pf Δ (notMem (w.map f) q (f x) (f y)) 512 := no
  apply pad (Foundation.witness (k:=13*T) (Foundation.carryMem i m) vq qp ?_) (by decide)
  intro r Θ g j u t vu uq act eq
  have k := comp i j
  have D := A.map k
  have c := (a.extract k u t vu act).1
  have b := Decide.transport D vu (D.symmetry vu eq) (ap (D.here.refl u (g (f y))) vu)
    (childMember D vu c)
  exact pad (denyMem vu uq (carryNotMem j neg) b) (by decide)

theorem Filtered.keep (a : Filtered Γ w y h σ P)
    (A : Foundation.Data Γ w) (C : NameClosure Γ w) (s : depth P ≤ 9000)
    (v : Pf Γ (Force.valid w p) 512) (l : Live Γ w σ)
    (nx : Pf Γ (named w x) 512) (nh : Pf Γ (named w h) 512)
    (m : Pf Γ (memAt w p x h) 512) : Pf Γ (At w p x σ P) (39*T) := by
  apply pad (stableAt (σ:=Fin.cases x σ) (d:=38*T+10) A.order v (s.trans (by decide)) ?_)
    (by decide)
  apply belowI (d:=38*T) (by simp only [depth,B]; omega)
  intro n' Δ f i q vq qp no
  rw [show tr (w.map f) q (f ∘ Fin.cases x σ) .bot = .bot by unfold tr; rfl]
  apply pad (Foundation.witness (k:=37*T) (Foundation.carryMem i m) vq qp ?_) (by decide)
  intro r Θ g j u t vu uq act eq
  have k := comp i j
  have nt := C k u _ t vu (Foundation.carryName k nh) act
  have e := (a.extract k u t vu act).2
  have b := replaceAt (A.map k) s vu (liveMap l k) nt
    (pad (Foundation.carryName k nx) (by decide)) ((A.map k).symmetry vu eq) e
  have o := carryTr j no
  rw [show g ∘ (f ∘ Fin.cases x σ) = Fin.cases (g (f x)) ((g ∘ f) ∘ σ) from
    funext (Fin.cases rfl fun _ => rfl)] at o
  exact pad (conflictAt (s.trans (by decide)) vu uq o b) (by decide)

theorem Filtered.receive (a : Filtered Γ w y h σ P)
    (A : Foundation.Data Γ w) (C : NameClosure Γ w) (s : depth P ≤ 9000)
    (v : Pf Γ (Force.valid w p) 512) (l : Live Γ w σ)
    (nx : Pf Γ (named w x) 512) (ny : Pf Γ (named w y) 512)
    (m : Pf Γ (memAt w p x y) (2*T)) (e : Pf Γ (At w p x σ P) (2*T)) :
    Pf Γ (memAt w p x h) (45*T) := by
  apply pad (regular (σ:=two x h) (d:=44*T) A v (.mem 0 1) (by decide) ?_) (by decide)
  intro n' Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have neg : Pf Δ (notMem (w.map f) q (f x) (f h)) 512 := no
  apply pad (Foundation.witness (k:=43*T) (Foundation.carryMem i m) vq qp ?_) (by decide)
  intro r Θ g j u t vu uq act eq
  have k := comp i j
  have D := A.map k
  have nt := C k u _ t vu (Foundation.carryName k ny) act
  have vp := pad (carryValid k v) (show 512 ≤ T by decide)
  have vu' := pad vu (show 512 ≤ T by decide)
  have vq' := carryValid j vq
  have qp' := carryEdge j qp
  have link := Foundation.chain D vp (pad vq' (by decide)) vu' uq qp'
  have b := Force.down D.order (s.trans (by decide)) vp vu' (pad link (by decide)) (carryAt k e)
  have c := replaceAt D s vu (liveMap l k) (pad (Foundation.carryName k nx) (by decide))
    nt (pad eq (by decide)) (pad b (by unfold T; omega))
  have r := a.accept k u t vu act c
  have d := Decide.transport D vu (D.symmetry vu eq) (ap (D.here.refl u (g (f h))) vu)
    (childMember D vu r)
  exact pad (denyMem vu uq (carryNotMem j neg) d) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointMember

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointExact
section


/-! # Forcing the membership law for the selected subset -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)
open Atoms.EqLogic (memAt eqAt carryActive carryEq active)
open private Force.trRename from Hub.CodeSiteTagRank
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q x y z h : Fin n} {f : Fin n → Fin m}

/- Local conjunction rules for the separation predicate. The ordinary
numerical rules use a smaller depth cap. -/
section
variable {r : Nat} {σ : Fin r → Fin n} {P Q a b : HF.Formula r}

private theorem joinAt (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) 512)
    (sa : depth a ≤ 10000) (sb : depth b ≤ 10000)
    (h : Pf Γ (tr w p σ a) d) (g : Pf Γ (tr w p σ b) d) :
    Pf Γ (tr w p σ (andF a b)) (max d T + 91000) := by
  have da : depth (a.imp (N b)) ≤ B+3 := by simp only [depth]; unfold B; omega
  have db : depth (N b) ≤ B+3 := by simp only [depth]; unfold B; omega
  apply pad (belowI (a:=a.imp (N b)) (b:=.bot) (d:=max d T+90080)
    (by rw [depth,depth]; omega) ?_) (by omega)
  intro m Δ f i t vt tp test
  have laws : Force.Laws Δ (w.map f) := Force.Laws.map L i
  have move {c : HF.Formula r} (sc : depth c ≤ 10000) (a : Pf Γ (tr w p σ c) d) :
      Pf Δ (tr (w.map f) t (f ∘ σ) c) (max d T + 90020) := by
    have l := down laws (sc.trans (by decide)) (pad (carryValid i v) (by decide))
      (pad vt (by decide)) (pad tp (by decide)) (carryTr i a)
    exact pad l (by omega)
  have refl := Force.self laws (pad vt (by decide))
  have big : 512 ≤ max d T + 90020 := by unfold T; omega
  have neg := Force.mp (a:=a) (b:=N b) (da.trans (by omega)) test
    (pad vt big) (pad refl (by omega)) (move sa h)
  have bad := Force.mp (a:=b) (b:=.bot) (db.trans (by omega)) neg
    (pad vt big) (pad refl (by omega)) (move sb g)
  exact pad bad (by omega)

private theorem limit (s : depth P ≤ 10000) (t : depth Q ≤ 10000) :
    depth (N (P.imp (N Q))) ≤ B+3 := by simp only [depth,B]; omega

private theorem projectFirst (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) 512)
    (s : depth P ≤ 10000) (t : depth Q ≤ 10000)
    (a : Pf Γ (tr w p σ (andF P Q)) d) :
    Pf Γ (tr w p σ P) (max d T + 1000000) := by
  have h := limit s t
  apply pad (stableAt L v s (d:=max d T + 100) ?_) (by omega)
  apply pad (belowI (a:=N P) (b:=.bot) (d:=max d T+80)
    (by simp only [depth,B]; omega) ?_) (by omega)
  intro m Δ f i q vq l no
  have b : Pf Δ (tr (w.map f) q (f ∘ σ) (P.imp (N Q))) (T+60) := by
    apply pad (belowI (a:=P) (b:=N Q) (d:=T+40)
      (by simp only [depth,B]; omega) ?_) (by omega)
    intro k Θ g j z vz r yes
    have bad := conflictAt s vz r (carryTr j no) yes
    apply pad (belowI (a:=Q) (b:=.bot) (d:=517)
      (by simp only [depth,B]; omega) ?_) (by unfold T; omega)
    intro _ _ _ k' _ _ _ _
    exact carry k' bad
  exact pad (Force.mp (a:=P.imp (N Q)) (b:=.bot) (h.trans (by omega))
    (carryTr i a) (pad vq (by decide)) (pad l (by decide)) b) (by omega)

private theorem projectSecond (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) 512)
    (s : depth P ≤ 10000) (t : depth Q ≤ 10000)
    (a : Pf Γ (tr w p σ (andF P Q)) d) :
    Pf Γ (tr w p σ Q) (max d T + 1000000) := by
  have h := limit s t
  apply pad (stableAt L v t (d:=max d T + 91200) ?_) (by omega)
  apply pad (belowI (a:=N Q) (b:=.bot) (d:=max d T+91180)
    (by simp only [depth,B]; omega) ?_) (by omega)
  intro m Δ f i q vq l no
  have b : Pf Δ (tr (w.map f) q (f ∘ σ) (P.imp (N Q))) (T+91100) := by
    apply pad (belowI (a:=P) (b:=N Q) (d:=T+91000)
      (by simp only [depth,B]; omega) ?_) (by omega)
    intro k Θ g j z vz r _
    have cap : depth (N Q) ≤ B+3 := by simp only [depth,B]; omega
    exact pad (down (Force.Laws.map L (comp i j)) cap
      (pad (carryValid j vq) (by decide)) (pad vz (by decide))
      (pad r (by decide)) (carryTr j no)) (by simp only [depth,T]; omega)
  exact pad (Force.mp (a:=P.imp (N Q)) (b:=.bot) (h.trans (by omega))
    (carryTr i a) (pad vq (by decide)) (pad l (by decide)) b) (by omega)

end

attribute [local irreducible] Force.tr
variable {P : HF.Formula 5}

def criteria (P : HF.Formula 5) : HF.Formula 7 :=
  andF (.mem 0 2) (rename RawSeparate.indices P)

def iffAt (P : HF.Formula 5) := andF ((HF.Formula.mem 0 1).imp (criteria P))
  ((criteria P).imp (.mem 0 1))

def result (P : HF.Formula 5) : HF.Formula 5 := ex (.all (iffAt P))

theorem smallCriteria (s : depth P ≤ d) : depth (criteria P) ≤ d + 10 := by
  rw [criteria,depth_and,depth_rename]; simp only [depth]; omega

theorem smallIff (s : depth P ≤ d) : depth (iffAt P) ≤ d + 20 := by
  have a := smallCriteria s
  rw [iffAt,depth_and]; simp only [depth]; omega

theorem smallResult (s : depth P ≤ d) : depth (result P) ≤ d + 30 := by
  have a := smallIff s
  rw [result,depth_ex]; simp only [depth]; omega

def other (τ : Fin 7 → Fin n) (i : Fin 4) := τ i.succ.succ.succ

theorem predicate (w : Site n) (p : Fin n) (τ : Fin 7 → Fin n) (P : HF.Formula 5) :
    tr w p τ (rename RawSeparate.indices P) = At w p (τ 0) (other τ) P := by
  rw [Force.trRename,show τ ∘ RawSeparate.indices = Fin.cases (τ 0) (other τ)
    from funext (Fin.cases rfl fun _ => rfl)]
  rfl

theorem mem (w : Site n) (p : Fin n) (τ : Fin 7 → Fin n) (j : Fin 7) :
    tr w p τ (.mem 0 j) = memAt w p (τ 0) (τ j) := by
  unfold memAt tr; rfl

theorem exactAt (τ : Fin 7 → Fin n) (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (s : depth P ≤ 9000) (v : Pf Γ (Force.valid w p) 512)
    (a : Filtered Γ w (τ 2) (τ 1) (other τ) P) (l : ∀ i, Pf Γ (named w (τ i)) 512) :
    Pf Γ (tr w p τ (iffAt P)) (47*T) := by
  have b := smallCriteria s
  have l' : Live Γ w (other τ) := fun _ => l _
  have c : depth (rename RawSeparate.indices P) ≤ 10000 := by rw [depth_rename]; omega
  apply pad (joinAt (a:=(HF.Formula.mem 0 1).imp (criteria P)) (b:=(criteria P).imp (.mem 0 1))
    (d:=46*T) A.order v _ _ _ _) (by decide)
  · simp only [depth]; omega
  · simp only [depth]; omega
  · apply pad (belowI (d:=40*T) (by simp only [depth,B]; omega) ?_) (by decide)
    intro m Δ f i q vq _ h
    rw [mem] at h
    have D := A.map i
    have x := Foundation.carryName i (l 0)
    have t := (a.map i).keep D (C.map i) s vq (liveMap l' i) x
      (Foundation.carryName i (l 1)) h
    apply pad (joinAt (a:=.mem 0 2) (d:=39*T) D.order vq (by decide) c _ _) (by decide)
    · rw [mem]
      exact pad ((a.map i).includeAt D vq h) (by decide)
    · rw [predicate]
      exact t
  · apply pad (belowI (d:=45*T) (by simp only [depth,B]; omega) ?_) (by decide)
    intro m Δ f i q vq _ h
    have D := A.map i
    have m := projectFirst (P:=.mem 0 2) D.order vq (by decide) c h
    have t := projectSecond (P:=.mem 0 2) D.order vq (by decide) c h
    rw [mem] at m ⊢
    rw [predicate] at t
    exact (a.map i).receive D (C.map i) s vq (liveMap l' i)
      (Foundation.carryName i (l 0)) (Foundation.carryName i (l 2))
      (pad m (by decide)) (pad t (by decide))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointExact

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointClose
section


/-! # One allocation suffices for all five parameters of Separation

The construction of the selected name may extend the ground proof
context. The candidate slot and its new membership law are used
together under precisely this extension. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)
open Atoms.EqLogic (memAt eqAt carryActive carryEq active)
open private Force.trRename from Hub.CodeSiteTagRank
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q x y z h : Fin n} {σ : Fin 4 → Fin n} {f : Fin n → Fin m} {P : HF.Formula 5}
attribute [local irreducible] Force.tr

abbrev tail (τ : Fin 5 → Fin n) (i : Fin 4) := τ i.succ

def Offers (Γ : List (HF.Formula n)) (w : Site n) (P : HF.Formula 5) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ τ : Fin 5 → Fin m, (∀ i, Pf Δ (named (w.map f) (τ i)) 512) →
    (∀ {k} {Θ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Θ →
      ∀ h, Pf Θ (named ((w.map f).map g) h) (2^230) →
      Filtered Θ ((w.map f).map g) (g (τ 0)) h (g ∘ tail τ) P →
      Pf Θ .bot (49*T)) → Pf Δ .bot (55*T)

private theorem witness (τ : Fin 5 → Fin n) (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (s : depth P ≤ 9000) (v : Pf Γ (Force.valid w p) 512)
    (a : Filtered Γ w (τ 0) h (tail τ) P) (l : ∀ i, Pf Γ (named w (τ i)) 512)
    (live : Pf Γ (named w h) 512) :
    Pf Γ (tr w p (Fin.cases h τ) (.all (iffAt P))) (48*T) := by
  have b := smallIff s
  apply pad (forallI (d:=47*T) (by simp only [depth,B]; omega) ?_) (by decide)
  intro m Δ f i x lx
  refine exactAt _ (A.map i) (C.map i) s (carryValid i v) (a.map i) ?_
  exact Fin.cases lx (Fin.cases (Foundation.carryName i live)
    (fun t => Foundation.carryName i (l t)))

private theorem refute (τ : Fin 5 → Fin n) (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (s : depth P ≤ 9000) (v : Pf Γ (Force.valid w p) 512)
    (a : Filtered Γ w (τ 0) h (tail τ) P) (l : ∀ i, Pf Γ (named w (τ i)) 512)
    (live : Pf Γ (named w h) (2^230))
    (no : Pf Γ (tr w p τ (.all (N (.all (iffAt P))))) 512) : Pf Γ .bot (49*T) := by
  let z := named w h
  have i := addContext Γ z
  have g : Pf (z :: Γ) (named w h) 512 := get List.mem_cons_self
  have e := witness τ (A.map i) (C.map i) s (Order.extra z v) (a.map i)
    (fun t => Order.extra z (l t)) g
  have small := smallIff s
  have cap : depth (N (.all (iffAt P))) ≤ B + 3 := by
    simp only [depth,B]; omega
  have denial := Force.allE (w:=w) (p:=p) (σ:=τ) (u:=N (.all (iffAt P)))
    (by rw [depth]; omega) (Order.extra z no) g
  have r := Force.mp (a:=.all (iffAt P)) (b:=.bot) (e:=48*T) (cap.trans (by omega))
    denial (Order.extra z (pad v (by decide)))
    (Order.extra z (pad (Force.self A.order (pad v (by decide))) (by decide))) e
  unfold Force.tr at r
  change Pf (z :: Γ) .bot _ at r
  exact pad (r.inlineProof live) (by decide)

/-- Validity of the condition is supplied when a denial of the existential
is opened, so the parameter block itself needs only liveness. -/
theorem Offers.atFive (o : Offers Γ w P) (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (s : depth P ≤ 9000) (i : Force.extend f Γ Δ) (τ : Fin 5 → Fin m)
    (l : ∀ i, Pf Δ (named (w.map f) (τ i)) 512) (q : Fin m) :
    Pf Δ (tr (w.map f) q τ (result P)) (55*T+10) := by
  have b := smallResult s
  apply belowI (a:=.all (N (.all (iffAt P)))) (b:=.bot) (d:=55*T)
    (show depth (result P) ≤ B+4 by unfold B; omega)
  intro r Θ g j u v _ no
  unfold tr
  apply o (comp i j) (g ∘ τ) (fun t => Foundation.carryName j (l t))
  intro k Λ b z c live a
  have e := comp j z
  have va := carryValid z v
  have neg := carryTr z no
  have ls := fun t => Foundation.carryName e (l t)
  exact refute (b ∘ (g ∘ τ)) (A.map (comp i e)) (C.map (comp i e)) s va a ls live neg

theorem Offers.separate (o : Offers Γ w P) (A : Foundation.Data Γ w)
    (C : NameClosure Γ w) (s : depth P ≤ 9000) :
    AtEach Γ w (RawSeparate.sepF P) (60*T) := by
  intro m Δ f i q _
  have room := smallResult s
  apply pad (d:=55*T+40) _ (by decide)
  unfold RawSeparate.sepF Atoms.Equation.closeFive
  apply forallI (u:=(.all (.all (.all (.all (result P)))))) (d:=55*T+34)
    (by simp only [depth,B]; omega)
  intro m1 Δ1 f1 i1 x1 l1
  apply forallI (u:=(.all (.all (.all (result P))))) (d:=55*T+28)
    (by simp only [depth,B]; omega)
  intro m2 Δ2 f2 i2 x2 l2
  apply forallI (u:=(.all (.all (result P)))) (d:=55*T+22)
    (by simp only [depth,B]; omega)
  intro m3 Δ3 f3 i3 x3 l3
  apply forallI (u:=(.all (result P))) (d:=55*T+16)
    (by simp only [depth,B]; omega)
  intro m4 Δ4 f4 i4 x4 l4
  apply forallI (u:=(result P)) (d:=55*T+10)
    (by simp only [depth,B]; omega)
  intro m5 Δ5 f5 i5 x5 l5
  apply o.atFive A C s (comp (comp (comp (comp (comp i i1) i2) i3) i4) i5)
  refine Fin.cases l5 (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))))
  · exact carry i5 l4
  · exact carry (comp i4 i5) l3
  · exact carry (comp (comp i3 i4) i5) l2
  · exact carry (comp (comp (comp i2 i3) i4) i5) l1

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointClose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointFilterBase
section



/-! # A bounded ground filter for forced Separation

Use the source name A and four predicate parameters. Each retained
child t is tagged by a singleton condition r at which it is active and
the predicate is forced. The level bound applies to the whole row.
For joint adjunction A already contains the new unconditionally active
child. The same filter syntax accommodates the eight row predicates. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {A j r z t h L : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}
    {Ω : List (HF.Formula 1)}

open private Line.Ground.depth_bound from Hub.ClassCost

def row (P : HF.Formula 5) (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n)
    (j t z r : Fin n) :=
  andF (VonNeumannArithmetic.ordered t z j) (andF (doubleton r r z)
    (andF (Force.valid w r) (andF (Atoms.EqLogic.active w r t A) (tr w r (Fin.cases t ρ) P))))

abbrev up (i : Fin n) := i.succ.succ.succ

def test (P : HF.Formula 5) (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n)
    (j : Fin n) :=
  ex (ex (ex (row P (w.map up) (up A) (up ∘ ρ) (up j) 2 1 0)))

/-- Slots are row, source, the four parameters, carrier, order and names. -/
def body (P : HF.Formula 5) : HF.Formula 9 :=
  test P ⟨6,7,8⟩ 1 (Fin.cases 2 (three 3 4 5)) 0

def slots (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n) : Fin 8 → Fin n :=
  Fin.cases A (Fin.cases (ρ 0) (Fin.cases (ρ 1) (Fin.cases (ρ 2)
    (Fin.cases (ρ 3) (three w.carrier w.order w.names)))))

theorem renRow (f : Fin n → Fin m) :
    rename f (row P w A ρ j t z r) =
    row P (w.map f) (f A) (f ∘ ρ) (f j) (f t) (f z) (f r) := by
  have s : f ∘ Fin.cases t ρ = Fin.cases (f t) (f ∘ ρ) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [row,Line.rename_and,Line.rename_and,Line.rename_and,Line.rename_and,
    tr,Line.Ground.renameTranslate,s]
  rfl

theorem renTest (f : Fin n → Fin m) :
    rename f (test P w A ρ j) = test P (w.map f) (f A) (f ∘ ρ) (f j) := by
  rw [test,Line.rename_ex,Line.rename_ex,Line.rename_ex,renRow]
  rfl

theorem atSlots (P : HF.Formula 5) (w : Site n) (A j : Fin n) (ρ : Fin 4 → Fin n) :
    rename (Fin.cases j (slots w A ρ)) (body P) = test P w A ρ j := by
  let f : Fin 9 → Fin n := Fin.cases j (slots w A ρ)
  have s : f ∘ (Fin.cases 2 (three 3 4 5) : Fin 4 → Fin 9) = ρ :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  rw [body,renTest,s]
  rfl

theorem rowDepth (P : HF.Formula 5) (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n)
    (j t z r : Fin n) : depth (row P w A ρ j t z r) ≤ 98 + 4*depth P := by
  have k : depth (tr w r (Fin.cases t ρ) P) ≤ 86 + 4*depth P := by
    unfold tr
    exact Line.Ground.depth_bound ..
  have a := activeDepth w r t A
  have l : depth (VonNeumannArithmetic.ordered t z j) ≤ 60 := of_decide_eq_true rfl
  have u : depth (doubleton r r z) ≤ 60 := of_decide_eq_true rfl
  simp only [row,depth_and,Force.valid,depth]
  omega

theorem testDepth (P : HF.Formula 5) (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n)
    (j : Fin n) : depth (test P w A ρ j) ≤ 107 + 4*depth P := by
  have s := rowDepth P (w.map up) (up A) (up ∘ ρ) (up j) 2 1 0
  simp only [test,depth_ex]
  omega

theorem roomForRow {R : HF.Formula n} (s : depth R ≤ 40000) : price R ≤ K := by
  unfold price K
  omega

theorem bodyDepth (s : depth P ≤ 9000) : depth (body P) ≤ 36107 :=
  (testDepth P _ _ _ _).trans (by omega)

theorem selected (s : depth P ≤ 9000)
    (law : Order.closed n (PathSeparate.sepF (body P)) ∈ Γ) (w : Site n)
    (L A : Fin n) (ρ : Fin 4 → Fin n) :
    Pf Γ (rename (Fin.cases L (slots w A ρ)) (PathSeparate.schema (body P))) 18 :=
  Foundation.reopenAt (p:=PathSeparate.schema (body P)) (Fin.cases L (slots w A ρ))
    (by rw [PathSeparate.schemaDepth]; have := bodyDepth s; omega) law

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointFilterBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointFilterSpec
section


/-! # Opening and reading the ground filter

The bound L is supplied independently of A, the site and the four
parameters. The witness equation can be used in either direction
after a fresh slot is opened. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {A j r z t h L : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}
    {Ω : List (HF.Formula 1)}
attribute [local irreducible] Force.tr Atoms.EqLogic.active

open Order.Compose (iffF)
abbrev twice (i : Fin n) := i.succ.succ

def clause (P : HF.Formula 5) (w : Site n) (L A : Fin n) (ρ : Fin 4 → Fin n)
    (h j : Fin n) :=
  iffF (.mem j h) (andF (.mem j L) (test P w A ρ j))

def spec (P : HF.Formula 5) (w : Site n) (L A : Fin n) (ρ : Fin 4 → Fin n)
    (h : Fin n) :=
  HF.Formula.all (clause P (w.map Fin.succ) L.succ A.succ (Fin.succ ∘ ρ) h.succ 0)

def choose (P : HF.Formula 5) (w : Site n) (L A : Fin n) (ρ : Fin 4 → Fin n) :=
  ex (spec P (w.map Fin.succ) L.succ A.succ (Fin.succ ∘ ρ) 0)

theorem renClause (f : Fin n → Fin m) :
    rename f (clause P w L A ρ h j) =
      clause P (w.map f) (f L) (f A) (f ∘ ρ) (f h) (f j) := by
  simp only [clause,iffF,Line.rename_and,rename,renTest]

theorem renSpec (f : Fin n → Fin m) :
    rename f (spec P w L A ρ h) =
      spec P (w.map f) (f L) (f A) (f ∘ ρ) (f h) := by
  rw [spec,rename,renClause]
  rfl

theorem renChoose (f : Fin n → Fin m) :
    rename f (choose P w L A ρ) =
      choose P (w.map f) (f L) (f A) (f ∘ ρ) := by
  rw [choose,Line.rename_ex,renSpec]
  rfl

theorem shape (P : HF.Formula 5) (w : Site n) (L A : Fin n) (ρ : Fin 4 → Fin n) :
    rename (Fin.cases L (slots w A ρ)) (PathSeparate.schema (body P)) =
      choose P w L A ρ := by
  have e : (Fin.cases 0 (Fin.succ ∘ Fin.cases 0
      (Fin.succ ∘ Fin.cases L (slots w A ρ))) : Fin 11 → Fin (n+2)) ∘ PathSeparate.indices 8 =
      Fin.cases 0 (slots (w.map twice) (twice A) (twice ∘ ρ)) := by
    exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl fun i => i.elim0)))))))))
  simp only [PathSeparate.schema,Line.rename_ex,rename,Line.rename_and,Line.rename_comp,e,atSlots]
  rfl

theorem separate (s : depth P ≤ 9000)
    (law : Order.closed n (PathSeparate.sepF (body P)) ∈ Γ) (w : Site n)
    (L A : Fin n) (ρ : Fin 4 → Fin n) :
    Pf Γ (choose P w L A ρ) 18 := by
  rw [← shape]
  exact selected s law w L A ρ

theorem clauseDepth (s : depth P ≤ 9000) (w : Site n) (L A : Fin n)
    (ρ : Fin 4 → Fin n) (h j : Fin n) : depth (clause P w L A ρ h j) ≤ 36114 := by
  have a := testDepth P w A ρ j
  simp only [clause,iffF,depth_and,depth]
  omega

theorem specDepth (s : depth P ≤ 9000) (w : Site n) (L A : Fin n)
    (ρ : Fin 4 → Fin n) (h : Fin n) : depth (spec P w L A ρ h) ≤ 36115 :=
  Nat.succ_le_succ (clauseDepth s _ _ _ _ _ _)

theorem chooseDepth (s : depth P ≤ 9000) (w : Site n) (L A : Fin n)
    (ρ : Fin 4 → Fin n) : depth (choose P w L A ρ) ≤ 36118 := by
  rw [choose,depth_ex]
  exact Nat.add_le_add_right (specDepth s ..) 3

theorem atRow (s : depth P ≤ 9000) (u : Pf Γ (spec P w L A ρ h) d) (j : Fin n) :
    Pf Γ (clause P w L A ρ h j) (d+2) := by
  have q := (u.allE j).enlarge (max_le le_rfl
    (roomForRow ((specDepth s w L A ρ h).trans (by decide)))) le_rfl
  rw [renClause] at q
  exact q

theorem read {e : Nat} (s : depth P ≤ 9000) (u : Pf Γ (spec P w L A ρ h) d)
    (a : Pf Γ (.mem j h) e) :
    Pf Γ (.mem j L) (max d e+51) ∧ Pf Γ (test P w A ρ j) (max d e+51) := by
  have b := roomForRow ((clauseDepth s w L A ρ h j).trans (by decide))
  have q := ap ((atRow s u j).left b) a
  have z : price (andF (.mem j L) (test P w A ρ j)) ≤ K := by
    apply roomForRow
    have := testDepth P w A ρ j
    rw [depth_and,depth]; omega
  exact ⟨pad (q.left z) (by omega),pad (q.right z) (by omega)⟩

theorem write {e k : Nat} (s : depth P ≤ 9000) (u : Pf Γ (spec P w L A ρ h) d)
    (a : Pf Γ (.mem j L) e) (t : Pf Γ (test P w A ρ j) k) :
    Pf Γ (.mem j h) (max d (max e k)+27) := by
  have b := roomForRow ((clauseDepth s w L A ρ h j).trans (by decide))
  have z : price (andF (.mem j L) (test P w A ρ j)) ≤ K := by
    apply roomForRow
    have := testDepth P w A ρ j
    rw [depth_and,depth]; omega
  exact pad (ap ((atRow s u j).right b) (a.andI t z)) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointFilterSpec

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointFilterSupply
section




/-! # Supplying the eleven bounded ground filters

The predicates cover joint adjunction, the eight common row separation
tests and the two interchange tests. The resulting deductions choose
bounded sets of rows. Their use as names depends separately on liveness
and the existence of suitable low tags. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {A j r z t h L : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}
    {Ω : List (HF.Formula 1)}
attribute [local irreducible] Force.tr Atoms.EqLogic.active

open DecoderArithmetic

theorem atSetup (s : depth P ≤ 9000) :
    Source.Deduction ForcedFinish.start
      (Line.read (PathSeparate.sepF (body P)) Fin.elim0) (2^20) 500000 :=
  PathSeparate.deepSetup _ (by decide) ((bodyDepth s).trans (by decide))

def lift (P : HF.Formula 2) : HF.Formula 5 := Values.test P 1 0

def rowTests : List (HF.Formula 5) :=
  [lift (Unpair.LeftProof.point 1 0), Iteration.P, lift (Row.Recognize.compareAt 1 0),
   lift (Values.pred symbols.add), lift (Values.pred symbols.mul),
   lift (Unpair.before 1 0), lift (Unpair.after 1 0), Unpair.predicate]

def tests : List (HF.Formula 5) :=
  Patch.P :: lift (Unpair.LeftProof.addPoint 1 0) :: lift (Unpair.Interchange.point 1 0) :: rowTests

theorem rowShape : rowTests.map RawSeparate.sepF = Row.Input.separations := rfl

theorem bounds {P : HF.Formula 5} (k : P ∈ tests) : depth P ≤ 9000 := by
  simp only [tests,rowTests,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try rw [lift,Values.test,depth_rename]
  all_goals decide +kernel

def law (P : HF.Formula 5) := PathSeparate.sepF (body P)

def augment (Ω : List (HF.Formula 1)) :=
  tests.map (fun P => closedAtInput (law P)) ++ Ω

theorem background (b : Background Ω) : Background (augment Ω) := by
  intro u i
  rcases List.mem_append.mp i with h | h
  · obtain ⟨P,k,rfl⟩ := List.mem_map.mp h
    exact b.consClosed (atSetup (bounds k)) (by decide) (by decide) _ List.mem_cons_self
  · exact b u h

theorem retain (i : closedAtInput (law P) ∈ Ω) :
    Order.closed 12 (law P) ∈ site (prepared Ω) :=
  extraAt (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ i)))))

theorem available (Ω : List (HF.Formula 1)) (k : P ∈ tests) :
    Order.closed 12 (law P) ∈ site (prepared (augment Ω)) :=
  retain (List.mem_append_left _ (List.mem_map_of_mem (f:=fun P => closedAtInput (law P)) k))

theorem use {f : Fin 12 → Fin n} (k : P ∈ tests)
    (i : Force.extend f (site (prepared (augment Ω))) Γ) (L A : Fin n) (ρ : Fin 4 → Fin n) :
    Pf Γ (choose P (progressSite.map f) L A ρ) 18 :=
  separate (bounds k) (Values.closedMap i (available Ω k)) _ L A ρ

theorem patch {f : Fin 12 → Fin n}
    (i : Force.extend f (site (prepared (augment Ω))) Γ) (L A p g v : Fin n) :
    Pf Γ (choose Patch.P (progressSite.map f) L A (Fin.cases p (three g v v))) 18 :=
  use List.mem_cons_self i L A _

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointFilterSupply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointReady
section






/-! # The precise Separation instances for the decoder

Use the first predicate for graph update. The other ten tests are
instantiated at the same progress site and the same condition.
Ordinary Pairing and both interchange inductions are obtained here. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
variable {Ω : List (HF.Formula 1)} {P : HF.Formula 5}

abbrev context (Ω : List (HF.Formula 1)) := prepared (augment Ω)

def Ready (Ω : List (HF.Formula 1)) : Prop :=
  ∀ P ∈ tests, Select.Offers (site (context Ω)) progressSite P

theorem Ready.atSite (r : Ready Ω) (h : P ∈ tests) :
    AtEach (site (context Ω)) progressSite (RawSeparate.sepF P) (60*T) :=
  Select.Offers.separate (r _ h) (checks (context Ω)).data (setupNumbers (checks (context Ω))).closed
    ((bounds h).trans (by decide))

theorem Ready.fixed (r : Ready Ω) : Fixed (site (context Ω)) progressSite :=
  Joint.fixed (Joint.combine (adjoinAt (context Ω)) (r.atSite List.mem_cons_self))

theorem lists : Row.Input.exchangeSeparations =
    ([lift (DecoderArithmetic.Unpair.Interchange.point 1 0),
      lift (DecoderArithmetic.Unpair.LeftProof.addPoint 1 0)] ++ rowTests).map RawSeparate.sepF := rfl

theorem Ready.separated (r : Ready Ω) : Row.Input.ExchangeSeparated (context Ω) := by
  let Δ := Prepare.site :: Row.Input.contextAt (context Ω)
  have i : Force.extend id (site (context Ω)) Δ := by
    apply Atoms.EqLogic.keep
    intro u hu
    rcases List.mem_cons.mp hu with rfl | b
    · exact List.mem_cons_self
    · exact .tail _ (List.mem_append_right _ b)
  obtain ⟨a,v,_⟩ := progressData (Operation.theory (context Ω))
  have v' : Pf Δ (Force.valid progressSite 0) T := Order.extra _ v
  intro q k
  rw [lists] at k
  obtain ⟨u,j,rfl⟩ := List.mem_map.mp k
  have t : u ∈ tests := by
    simp only [tests,List.cons_append,List.nil_append,List.mem_cons] at j ⊢
    tauto
  have z : Pf Δ (tr progressSite 0 Fin.elim0 (RawSeparate.sepF u)) (60*T) := r.atSite t i v'
  exact pad (z.inlineProof a) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointReady

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSite
section


/-! # The family and the order at the same height

When restricting a condition to a regular initial segment we need
both the edge relation and the availability of intermediate regular
heads at the very height that bounds the names. The continuation
below keeps that height fixed through all eleven eliminations. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.FamilySite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open GraphKit.Orders (regularF carrierF)
open Force (Pf K Site get ap pad carry comp progressSite)
open Q5Bounds.Frontend.SetProof.Order.Compose
open private Line.rename_comp Line.rename_ex Line.rename_and
  from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {κ L W t M : Fin n} {q : HF.Formula n}

private def AtHeight (Γ : List (HF.Formula n)) (w : Site n) (t : Fin n)
    (q : HF.Formula n) (d : Nat) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ W κ L M, Data Δ (w.map f) W κ L (f t) M → Pf Δ (rename f q) d

private theorem AtHeight.map (h : AtHeight Γ w t q d) (i : Force.extend f Γ Δ) :
    AtHeight Δ (w.map f) (f t) (rename f q) d := by
  intro l Θ g j W κ L M a
  rw [Line.rename_comp]
  exact h (comp i j) W κ L M a

open private renameId from Hub.CodeSetBlock

/-- Supply the six derived fields simultaneously to the short hypotheses
of the rank calculations. Only the maximum of their heights is charged. -/
private theorem Basis.runAt (h : Basis Γ w κ L t) (l : Pf Γ (level t M) 0)
    (i : Pf Γ (.mem W κ) 24) (num : Pf Γ (numbers W) 24)
    (body : AtHeight Γ w t q d) : Pf Γ q (8192+d) := by
  let A := regularF κ :: level κ L :: regularF t :: HF.Formula.mem κ t ::
    Order.describes carrierF w.carrier t :: rename (two w.names t) GraphKit.NameTests.nameSet :: Γ
  have incl : ∀ u ∈ Γ, u ∈ A := fun _ r => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ r)))))
  have j := Atoms.EqLogic.keep incl
  have k := h.ground.map j
  have data : Data A w W κ L t M := {
    low := ⟨k,get List.mem_cons_self,get (.tail _ List.mem_cons_self)⟩
    high := ⟨k,get (.tail _ (.tail _ List.mem_cons_self)),pad (l.weaken incl) (by decide)⟩
    small := i.weaken incl
    rise := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
    nums := pad (num.weaken incl) (by decide)
    carrier := get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    names := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))) }
  have r := body j W κ L M data
  rw [renameId] at r
  apply r.supplyAll le_rfl
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.regular
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.levelAt
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.last
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.rise
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.carrier
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.names
  exact get hu

private theorem Basis.setsAt (h : Basis Γ w κ L t) (low : Pf Γ (above κ) 8192)
    (high : Pf Γ (ex (level t.succ 0)) 8192) (sm : price q + 64 ≤ K)
    (body : AtHeight Γ w t q d) : Pf Γ q (8192+d+96) := by
  let p := andF (.mem 0 κ.succ) (numbers 0)
  let q' := rename Fin.succ q
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=p)
  let A := p :: Γ.map (rename Fin.succ)
  let r := level t.succ.succ 0
  have j := Atoms.Mem.bind (Γ:=A) (a:=r)
  have cap : price (above κ) + 64 ≤ K := by
    have b := numbersDepth (0 : Fin (n+1))
    rw [price,above,depth_ex,depth_and,depth]
    unfold K
    omega
  have a : Pf A p 0 := get List.mem_cons_self
  have b : price p ≤ K := by
    rw [price,above,depth_ex] at cap
    unfold p price
    omega
  have u := ((h.map i).map j).runAt (M:=0) (W:=1) (get List.mem_cons_self)
    (carry j (a.left b)) (carryNumbers j (a.right b)) (AtHeight.map (AtHeight.map body i) j)
  have v := carry i high
  rw [Line.rename_ex,renLevel] at v
  have g : price (ex r) + 64 ≤ K := by
    have b := levelDepth t.succ.succ 0
    rw [price,depth_ex]
    unfold r K
    omega
  have size : price q' + 64 ≤ K := by
    unfold q'
    rw [price,depth_rename]
    exact sm
  have e := v.exE (q:=q') u g size
  exact pad (low.exE (q:=q) e cap sm) (by omega)

open Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Theory (ordinalFormula)
open private Given Given.mk Given.pf Given.size Given.left Given.right Given.split
  from Hub.CodeEquationForward

open private omegaField from Hub.CodeFamilyCleanValue
private theorem Head.graphAt {a : Fin 8 → Fin n} (h : Head Γ w t)
    (r : Pf Γ (link a t) 0) (size : depth (link a t) ≤ 710)
    (sm : price q + 64 ≤ K) (body : AtHeight Γ w t q d) : Pf Γ q (8192+d+96) := by
  have root := Given.mk r size
  have eq : Pf Γ (.eq (a 6) t) 24 := Given.pf (Given.left root)
  have g := Given.right root
  have k := Given.left (Given.split (Given.left (Given.split g)))
  rw [GraphKit.Premise.atIndex,Line.rename_comp] at k
  have st : Pf Γ (rename (fun _ => a 1) GraphKit.stage) 5000 :=
    pad (Given.pf (Given.left (Given.split k))) (by decide)
  have reg : Pf Γ (regularF (a 1)) 8192 :=
    pad (Given.pf (Given.left (Given.split (Given.right (Given.split k))))) (by decide)
  have hi := ap (h.ground.equality.lastRegular t) h.height
  have shown := Hit.mk hi (Order.Compose.small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at shown
  have ord : Pf Γ (ordinalFormula t) 4507 := shown.left.pf
  have tail := Given.right (Given.split g)
  have c := Given.left (Given.split tail)
  have c₂ := Given.right (Given.split c)
  have c₃ := Given.right (Given.split c₂)
  have c₄ := Given.right (Given.split c₃)
  have tr {x y : Fin 8} {i j : Nat} (q : Pf Γ (.mem (a y) t) i)
      (l : Given Γ (rename a (.mem x y)) j) := trans ord q (Given.pf l)
  have vb : Pf Γ (.mem (a 5) (a 6)) 168 := Given.pf (Given.right (Given.split c₄))
  have v₅ := ap (h.ground.equality.mem (h.ground.equality.refl (a 5)) eq) vb
  have v₄ := tr (y:=5) v₅ (Given.left (Given.split c₄))
  have v₃ := tr v₄ (Given.left (Given.split c₃))
  have v₂ := tr v₃ (Given.left (Given.split c₂))
  have v₁ := tr v₂ (Given.left (Given.split c))
  have upper := NameLevel.ofStage st (pad ord (by decide)) (pad v₁ (by decide))
  have fixed := Given.right (Given.split (Given.right (Given.split tail)))
  have lev := Given.pf (Given.left (Given.split (Given.left (Given.split fixed))))
  rw [Line.rename_comp,SetArithmetic.two_map] at lev
  have nums := Given.pf (Given.left (Given.split (Given.right (Given.split fixed))))
  rw [omegaField] at nums
  have b : Basis Γ w (a 1) (a 7) t :=
    ⟨h.ground,reg,pad lev (by decide),pad hi (by decide),pad v₁ (by decide),
      pad h.carrier (by decide),pad h.names (by decide)⟩
  exact b.setsAt (pad nums (by decide)) (pad upper.pf (by decide)) sm body

open Prepared (telescope telescopeDepth shiftSlots openBlock)
open private NameChild.stage NameChild.stageDepth NameChild.shape
  from Hub.CodeFamilyCleanValue
open private Order.split from Hub.CodeSetOrderSyntax

open private slots heightShape from Hub.CodeFamilyCleanValue
private theorem Head.runAt (h : Head Γ w t) (sm : price q + 64 ≤ K)
    (body : AtHeight Γ w t q d) : Pf Γ q (8192+d+483) := by
  let s := shiftSlots n 8
  let p := link (slots n) (s t)
  have b : depth (Order.atHeight t) ≤ 710 := by
    rw [Order.atHeight,depth_rename]
    exact Order.lastDepth
  have a := h.height
  rw [heightShape] at a b
  have cap : price (telescope n 8 p) + 64 ≤ K := by
    unfold p s price K
    omega
  rw [telescopeDepth] at b
  have low : depth p ≤ 710 := by unfold p s; omega
  have i : Force.extend s Γ (p :: Γ.map (rename s)) :=
    fun _ u => .tail _ (List.mem_map_of_mem u)
  have sm' : price (rename s q) + 64 ≤ K := by rw [price,depth_rename]; exact sm
  have e := (h.map i).graphAt (a:=slots n) (get List.mem_cons_self) low sm' (body.map i)
  exact pad (openBlock (m:=8) (u:=p) (v:=q) a e cap sm) (by omega)

open Source.Forcing.Realize (cofinalHeads)

def Framed (Γ : List (HF.Formula n)) (w : Site n) (q : HF.Formula n) (d : Nat) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ W κ L b M, Data Δ (w.map f) W κ L b M →
      Order.Frame Δ b (f w.carrier) (f w.order) →
      Pf Δ (rename (fun _ => b) cofinalHeads) 48 → Pf Δ (rename f q) d

/-- Eliminate the entire order and graph scope for a goal in the original slots. -/
theorem withFrame (k : Ground Γ) (h : Pf Γ (Prepared.siteAt w) 0)
    (sm : price q + 64 ≤ K) (body : Framed Γ w q d) : Pf Γ q (8192+d+531) := by
  rw [NameChild.shape] at h
  have r := NameChild.stageDepth w
  have cap : price (ex (NameChild.stage w)) + 64 ≤ K := by
    unfold price K
    omega
  rw [depth_ex] at r
  let A := NameChild.stage w
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=A)
  have a : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
  obtain ⟨last,u,c⟩ := Order.split a ((Nat.le_add_right _ 3).trans r)
  obtain ⟨co,u,c⟩ := Order.split u c
  obtain ⟨car,u,c⟩ := Order.split u c
  obtain ⟨edges,names,_⟩ := Order.split u c
  have head : Head (A :: Γ.map (rename Fin.succ)) (w.map Fin.succ) 0 :=
    ⟨k.map i,last,car,names⟩
  have sm' : price (rename Fin.succ q) + 64 ≤ K := by rw [price,depth_rename]; exact sm
  have frame : Order.Frame (A :: Γ.map (rename Fin.succ)) 0 w.carrier.succ w.order.succ :=
    ⟨pad last (by decide),pad car (by decide),pad edges (by decide)⟩
  apply pad (h.exE (q:=q) (head.runAt (d:=d) sm' ?_) cap sm) (by omega)
  intro l Θ g j W κ L M a
  have hc := carry j co
  rw [Line.rename_comp] at hc
  rw [Line.rename_comp]
  exact body (comp i j) W κ L (g 0) M a (frame.map j) hc

end Q5Bounds.Frontend.SetProof.Decide.FamilySite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointFilterEntry
section


/-! # Decoding an entry of the bounded filter

An arbitrary ordered-pair proof for a row need not use the witnesses
from Separation. Injectivity restores both coordinates, followed by
substitution in the predicate at the retained label. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {A j r z t h L : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}
    {Ω : List (HF.Formula 1)}
attribute [local irreducible] Force.tr Atoms.EqLogic.active

open Prepared (openBlock shiftSlots)
open private renameId from Hub.CodeSetBlock
variable {x y : Fin n}

def facts (P : HF.Formula 5) (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n)
    (t z r : Fin n) :=
  andF (doubleton r r z) (andF (Force.valid w r)
    (andF (Atoms.EqLogic.active w r t A) (tr w r (Fin.cases t ρ) P)))

def label (P : HF.Formula 5) (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n)
    (t z : Fin n) :=
  ex (facts P (w.map Fin.succ) A.succ (Fin.succ ∘ ρ) t.succ z.succ 0)

theorem renFacts (f : Fin n → Fin m) :
    rename f (facts P w A ρ t z r) =
      facts P (w.map f) (f A) (f ∘ ρ) (f t) (f z) (f r) := by
  have e : f ∘ Fin.cases t ρ = Fin.cases (f t) (f ∘ ρ) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [facts,Line.rename_and,Line.rename_and,Line.rename_and,tr,Line.Ground.renameTranslate,e]
  rw [facts,tr]
  unfold Atoms.EqLogic.active
  rfl

theorem renLabel (f : Fin n → Fin m) :
    rename f (label P w A ρ t z) = label P (w.map f) (f A) (f ∘ ρ) (f t) (f z) := by
  rw [label,Line.rename_ex,renFacts]
  rfl

theorem factsDepth (s : depth P ≤ 9000) (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n)
    (t z r : Fin n) : depth (facts P w A ρ t z r) ≤ 36098 := by
  have a := rowDepth P w A ρ t t z r
  change depth (andF (VonNeumannArithmetic.ordered t z t) (facts P w A ρ t z r)) ≤ _ at a
  rw [depth_and] at a
  omega

theorem labelDepth (s : depth P ≤ 9000) (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n)
    (t z : Fin n) : depth (label P w A ρ t z) ≤ 36101 := by
  rw [label,depth_ex]
  exact Nat.add_le_add_right (factsDepth s ..) 3

private theorem move (E : Order.EqEnv Γ) (s : depth P ≤ 9000)
    (a : Pf Γ (.eq x t) 600) (b : Pf Γ (.eq y z) 600)
    (l : Pf Γ (label P w A ρ x y) 36) : Pf Γ (label P w A ρ t z) 460000 := by
  let F := label P (w.map twice) (twice A) (twice ∘ ρ) 1 0
  let f : Fin (n+2) → Fin n := Fin.cases y (Fin.cases x id)
  let g : Fin (n+2) → Fin n := Fin.cases z (Fin.cases t id)
  have k : ∀ i, Pf Γ (.eq (f i) (g i)) 600 :=
    Fin.cases b (Fin.cases a (fun i => pad (E.refl i) (by decide)))
  have size : depth F ≤ 36101 := labelDepth s ..
  have u := E.substitute F (size.trans (by decide)) f g k
  dsimp only [F] at u
  rw [renLabel,renLabel] at u
  have v : Pf Γ ((label P w A ρ x y).imp (label P w A ρ t z)) (600+69+12*depth F) := u
  exact pad (ap v l) (by omega)

private theorem recover (E : Order.EqEnv Γ) (s : depth P ≤ 9000)
    (o : Pf Γ (VonNeumannArithmetic.ordered t z j) 24)
    (k : Pf Γ (row P w A ρ j x y r) 0) : Pf Γ (label P w A ρ t z) 460000 := by
  have sz := roomForRow ((rowDepth P w A ρ j x y r).trans (by omega))
  let B := VonNeumannArithmetic.ordered x y j
  let C := VonNeumannArithmetic.ordered t z j
  have h : Pf Γ B 24 := k.left sz
  have u := ((E.push B).push C).injective (x:=x) (y:=y) (u:=t) (v:=z) (w:=j)
    (.tail _ List.mem_cons_self) List.mem_cons_self
  have a := (u.1.inlineProof (Order.extra _ o)).inlineProof h
  have b := (u.2.inlineProof (Order.extra _ o)).inlineProof h
  apply move E s (pad a (by decide)) (pad b (by decide))
  apply Deriv.exI r _ (roomForRow ((labelDepth s w A ρ x y).trans (by decide)))
  rw [renFacts]
  exact k.right sz

private theorem atOrdered (E : Order.EqEnv Γ) (s : depth P ≤ 9000)
    (o : Pf Γ (VonNeumannArithmetic.ordered t z j) 24)
    (k : Pf Γ (test P w A ρ j) 100) : Pf Γ (label P w A ρ t z) 460147 := by
  let R := row P (w.map up) (up A) (up ∘ ρ) (up j) 2 1 0
  let D := R :: Γ.map (rename (shiftSlots n 3))
  have i : Force.extend up Γ D := fun _ b => .tail _ (List.mem_map_of_mem b)
  have u : Pf D (VonNeumannArithmetic.ordered (up t) (up z) (up j)) 24 := carry i o
  have h : Pf D R 0 := get List.mem_cons_self
  have b := recover (E.map i) s u h
  have g : Pf D (rename up (label P w A ρ t z)) 460000 := by rw [renLabel]; exact b
  apply openBlock (m:=3) (u:=R) (v:=label P w A ρ t z) k g
  · change price (test P w A ρ j)+64 ≤ K
    have := testDepth P w A ρ j
    unfold price K; omega
  · have := labelDepth s w A ρ t z
    unfold price K; omega

theorem entryRows (E : Order.EqEnv Γ) (s : depth P ≤ 9000)
    (a : Pf Γ (spec P w L A ρ h) 0) (e : Pf Γ (entry h t z) 0) :
    Pf Γ (label P w A ρ t z) 470000 := by
  let B := andF (VonNeumannArithmetic.ordered t.succ z.succ 0) (.mem 0 h.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=B)
  have k : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have o := k.left (of_decide_eq_true rfl)
  have c := carry i a
  rw [renSpec] at c
  have t₀ := (read s c (k.right (of_decide_eq_true rfl))).2
  have b := atOrdered (E.map i) s o (pad t₀ (by decide))
  change Pf Γ (ex B) 0 at e
  apply pad (e.exE (e:=460147) (q:=label P w A ρ t z) ?_ (of_decide_eq_true rfl) ?_) (by decide)
  · rw [renLabel]; exact b
  · have := labelDepth s w A ρ t z
    unfold price K; omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointFilterEntry

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointFilterLive
section



/-! # The retained entries are clean

The original name supplies liveness of the first coordinate. A singleton
in the second coordinate identifies the very condition in the filter. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {A j r z t h L : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}
    {Ω : List (HF.Formula 1)}
attribute [local irreducible] Force.tr Atoms.EqLogic.active

open Decide
variable {W κ U b M : Fin n}

theorem split (s : depth P ≤ 9000) (u : Pf Γ (facts P w A ρ t z r) 0) :
    Pf Γ (doubleton r r z) 48 ∧ Pf Γ (Force.valid w r) 512 ∧
    Pf Γ (Atoms.EqLogic.active w r t A) 512 ∧ Pf Γ (tr w r (Fin.cases t ρ) P) 512 := by
  have h := factsDepth s w A ρ t z r
  have i := roomForRow (h.trans (by decide))
  have l := u.right i
  simp only [facts,depth_and] at h
  have j : price (andF (Force.valid w r) (andF (Atoms.EqLogic.active w r t A)
      (tr w r (Fin.cases t ρ) P))) ≤ K := roomForRow (by simp only [depth_and]; omega)
  have m := l.right j
  have k : price (andF (Atoms.EqLogic.active w r t A)
      (tr w r (Fin.cases t ρ) P)) ≤ K := roomForRow (by rw [depth_and]; omega)
  exact ⟨pad (u.left i) (by decide),pad (l.left j) (by decide),
    pad (m.left k) (by decide),pad (m.right k) (by decide)⟩

theorem labelValid (E : Order.EqEnv Γ) (v : Pf Γ (Force.valid w r) 512)
    (c : Pf Γ (doubleton r r z) 48) : Pf Γ (Live.label w.carrier z) 1024 := by
  let D := doubleton 0 0 z.succ
  have i := Order.added D Γ
  have u : Pf (D :: Γ.map (rename Fin.succ)) D 48 := get List.mem_cons_self
  have g : Pf _ (doubleton r.succ r.succ z.succ) 48 := carry i c
  have l := Order.singletonOut g ((E.map i).leftMem u)
  have a := ap ((E.map i).mem ((E.map i).symm l) ((E.map i).refl w.carrier.succ)) (carry i v)
  exact a.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem entryClean (a : FamilySite.Data Γ w W κ U b M) (s : depth P ≤ 9000)
    (v : Pf Γ (named w A) 512) (u : Pf Γ (label P w A ρ t z) 470000) :
    Pf Γ (Family.entryClauses w.carrier w.names t z) (2^140) := by
  let B := facts P (w.map Fin.succ) A.succ (Fin.succ ∘ ρ) t.succ z.succ 0
  have i := Order.added B Γ
  have e : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  obtain ⟨c,q,h,_⟩ := split s e
  have k := a.map i
  have l := NameChild.ofActive k.high.ground (Order.Compose.ordOfReg k.high.reg)
    k.names (Foundation.carryName i v) h
  have g := labelValid k.high.ground.equality q c
  change Pf Γ (ex B) 470000 at u
  apply pad (u.exE (e:=2^130) (q:=Family.entryClauses w.carrier w.names t z)
    ?_ ?_ (of_decide_eq_true rfl)) (by decide)
  · exact pad (l.andI g (of_decide_eq_true rfl)) (by decide)
  · have := labelDepth s w A ρ t z
    change price (label P w A ρ t z) + 64 ≤ K
    unfold price K; omega

theorem rows (a : FamilySite.Data Γ w W κ U b M) (s : depth P ≤ 9000)
    (v : Pf Γ (named w A) 512) (u : Pf Γ (spec P w L A ρ h) 0) :
    Live.Rows Γ w h := by
  intro m Δ f i t z e
  have g := carry i u
  rw [renSpec] at g
  exact entryClean (a.map i) s (Foundation.carryName i v)
    (entryRows (a.map i).high.ground.equality s g e)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointFilterLive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointFilterAccept
section



/-! # Retention using a weaker tag

It suffices to find a small row labelled by a condition above the current
one, provided activity and the predicate hold at that label. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {A j r z t h L : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}
    {Ω : List (HF.Formula 1)}
attribute [local irreducible] Force.tr Atoms.EqLogic.active

open Decide Q5Bounds.Choice.SetForcing
variable {q : Fin n}

def Low (Γ : List (HF.Formula n)) (w : Site n) (L A : Fin n) (ρ : Fin 4 → Fin n)
    (P : HF.Formula 5) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q t, Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (Atoms.EqLogic.active (w.map f) q t (f A)) 512 →
      Pf Δ (Select.At (w.map f) q t (f ∘ ρ) P) (36*T) →
      ∀ X : HF.Formula m, depth X ≤ 430 →
        (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
          ∀ r z j, Pf Ξ (Force.valid (w.map (g ∘ f)) r) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) (g q) r) (2^239) →
          Pf Ξ (Atoms.EqLogic.active (w.map (g ∘ f)) r (g t) (g (f A))) 512 →
          Pf Ξ (Select.At (w.map (g ∘ f)) r (g t) (g ∘ f ∘ ρ) P) (38*T) →
          Pf Ξ (doubleton r r z) 0 → Pf Ξ (VonNeumannArithmetic.ordered (g t) z j) 0 →
          Pf Ξ (.mem j (g (f L))) (2^220) → Pf Ξ (rename g X) (39*T)) →
        Pf Δ X (42*T)

theorem Low.map {f : Fin n → Fin m} (l : Low Γ w L A ρ P) (i : Force.extend f Γ Δ) :
    Low Δ (w.map f) (f L) (f A) (f ∘ ρ) P := fun k => l (comp i k)

private theorem introduce (s : depth P ≤ 9000) (v : Pf Γ (Force.valid w r) 512)
    (a : Pf Γ (Atoms.EqLogic.active w r t A) 512)
    (u : Pf Γ (Select.At w r t ρ P) (38*T)) (c : Pf Γ (doubleton r r z) 0)
    (o : Pf Γ (VonNeumannArithmetic.ordered t z j) 0) :
    Pf Γ (test P w A ρ j) (38*T+132) := by
  have l := rowDepth P w A ρ j t z r
  simp only [row,depth_and] at l
  have k := a.andI (show Pf Γ (tr w r (Fin.cases t ρ) P) (38*T) from u)
    (roomForRow (by rw [depth_and]; omega))
  have b := v.andI k (roomForRow (by simp only [depth_and]; omega))
  have h := c.andI b (roomForRow (by simp only [depth_and]; omega))
  have g := o.andI h (roomForRow (by simp only [depth_and]; omega))
  apply Deriv.exI t _ (roomForRow ((testDepth P w A ρ j).trans (by omega)))
  rw [Line.rename_ex,Line.rename_ex,renRow]
  apply Deriv.exI z _ (roomForRow (by
    rw [depth_ex,depth_ex]; exact Nat.le_trans (Nat.add_le_add_right
      (Nat.add_le_add_right (rowDepth ..) 3) 3) (by omega)))
  rw [Line.rename_ex,renRow]
  apply Deriv.exI r _ (roomForRow (by
    rw [depth_ex]; exact Nat.le_trans (Nat.add_le_add_right (rowDepth ..) 3) (by omega)))
  rw [renRow]
  exact pad g (by unfold T; omega)

def condition (w : Site n) (q z : Fin n) :=
  ex (andF (doubleton 0 0 z.succ) (andF (.mem 0 w.carrier.succ)
    (Certificate.belowF q.succ 0 w.carrier.succ w.order.succ)))

def mark (w : Site n) (q z : Fin n) := orF (empty z) (condition w q z)

/-- Price the activation by the actual cost of the entry proof. The same
row rule serves a large separation test and a direct union of names. -/
theorem activateAt (v : Pf Γ (Force.valid w q) 512) (u : Pf Γ (Force.valid w r) 512)
    (l : Pf Γ (edge w q r) (2^239)) (c : Pf Γ (doubleton r r z) 0)
    (e : Pf Γ (entry h t z) d) (room : 2^240+2 ≤ d) :
    Pf Γ (Atoms.EqLogic.active w q t h) (d+36) := by
  have b := v.andI l (of_decide_eq_true rfl)
  have g := c.andI (u.andI b (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have a : Pf Γ (condition w q z) (2^240) := by
    unfold condition
    apply pad (d:=2^239+84) _ (by decide)
    exact Deriv.exI r g (of_decide_eq_true rfl)
  have k : Pf Γ (mark w q z) (2^240+2) :=
    (Order.extra (N (empty z)) a).impI.enlarge (of_decide_eq_true rfl) (by decide)
  unfold Atoms.EqLogic.active Certificate.activeF
  apply Deriv.exI (d:=d+24) z _ (of_decide_eq_true rfl)
  have a' := e.andI (pad k room) (of_decide_eq_true rfl)
  rw [Nat.max_self] at a'
  exact a'

theorem accept {f : Fin n → Fin m} (s : depth P ≤ 9000) (b : Pf Γ (spec P w L A ρ h) 0)
    (l : Low Γ w L A ρ P) (i : Force.extend f Γ Δ) (q t : Fin m)
    (v : Pf Δ (Force.valid (w.map f) q) 512)
    (a : Pf Δ (Atoms.EqLogic.active (w.map f) q t (f A)) 512)
    (u : Pf Δ (Select.At (w.map f) q t (f ∘ ρ) P) (36*T)) :
    Pf Δ (Atoms.EqLogic.active (w.map f) q t (f h)) (42*T) := by
  apply l i q t v a u _ ((activeDepth ..).trans (by decide))
  intro k Ξ g e r z j vr qr ac p c o m
  have y := introduce s vr ac p c o
  have d := carry (comp i e) b
  rw [renSpec] at d
  have m' := write s d m y
  have z' := activateAt (d:=38*T+300) (carryValid e v) vr qr c
    (pad (Graph.entryIntro o m') (by unfold T; omega)) (by decide)
  unfold Atoms.EqLogic.active at z' ⊢
  exact pad z' (by unfold T; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointFilterAccept

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointFilterLink
section



/-! # An active retained row satisfies the forced predicate

The tag cannot be empty. Its two singleton descriptions identify the
witnesses, so downward closure applies at the current condition. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {A j r z t h L : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}
    {Ω : List (HF.Formula 1)}
attribute [local irreducible] Force.tr Atoms.EqLogic.active

open Decide Q5Bounds.Choice.SetForcing
variable {q x : Fin n}

private theorem transport (E : Order.EqEnv Γ) (e : Pf Γ (.eq x r) 128)
    (l : Pf Γ (edge w q x) 72) : Pf Γ (edge w q r) 1024 := by
  have k : ∀ i, Pf Γ (.eq (three w.order q x i) (three w.order q r i)) 128 :=
    Fin.cases (pad (E.refl _) (by decide)) (Fin.cases (pad (E.refl _) (by decide))
      (Fin.cases e (fun i => i.elim0)))
  have g := E.substitute (entry (0 : Fin 3) 1 2) (of_decide_eq_true rfl)
    (three w.order q x) (three w.order q r) k
  rw [Graph.entryEq,Graph.entryEq] at g
  exact pad (ap g l) (of_decide_eq_true rfl)

theorem link (E : Order.EqEnv Γ) (a : Pf Γ (mark w q z) 24)
    (c : Pf Γ (doubleton r r z) 48) : Pf Γ (edge w q r) 2048 := by
  have ne : Pf Γ (N (empty z)) 100 := by
    have e : Pf (empty z :: Γ) (empty z) 0 := get List.mem_cons_self
    have no : Pf (empty z :: Γ) (N (.mem r z)) 2 :=
      (e.allE r).enlarge (of_decide_eq_true rfl) le_rfl
    exact (ap no (Order.extra _ (E.leftMem c))).impI.enlarge (of_decide_eq_true rfl) (by decide)
  let B := andF (doubleton 0 0 z.succ) (andF (.mem 0 w.carrier.succ)
    (Certificate.belowF q.succ 0 w.carrier.succ w.order.succ))
  have u : Pf Γ (ex B) 101 := ap a ne
  have i := Order.added B Γ
  have b : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have d : Pf _ (doubleton r.succ r.succ z.succ) 48 := carry i c
  have h := Order.singletonOut d ((E.map i).leftMem
    (pad (b.left (of_decide_eq_true rfl)) (by decide)))
  have m := ((b.right (of_decide_eq_true rfl)).right (of_decide_eq_true rfl)).right
    (of_decide_eq_true rfl)
  have o := transport (w:=w.map Fin.succ) (q:=q.succ) (E.map i) (pad h (by decide)) m
  exact pad (u.exE (q:=edge w q r) o (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointFilterLink

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointFilterExtract
section


/-! # Downward closure on retained entries -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {A j r z t h L : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}
    {Ω : List (HF.Formula 1)}
attribute [local irreducible] Force.tr Atoms.EqLogic.active

open Decide Q5Bounds.Choice.SetForcing
variable {q x : Fin n}

def both (P : HF.Formula 5) (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n)
    (q t : Fin n) := andF (Atoms.EqLogic.active w q t A) (tr w q (Fin.cases t ρ) P)

private theorem renBoth (f : Fin n → Fin m) :
    rename f (both P w A ρ q t) =
      both P (w.map f) (f A) (f ∘ ρ) (f q) (f t) := by
  have e : f ∘ Fin.cases t ρ = Fin.cases (f t) (f ∘ ρ) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [both,Line.rename_and,tr,Line.Ground.renameTranslate,e,both,tr]
  unfold Atoms.EqLogic.active
  rfl

private theorem bothPrice (s : depth P ≤ 9000) (w : Site n) (A : Fin n)
    (ρ : Fin 4 → Fin n) (q t : Fin n) : price (both P w A ρ q t) + 64 ≤ K := by
  have l := factsDepth s w A ρ t t q
  simp only [facts,depth_and] at l
  rw [price,both,depth_and]; unfold K; omega

private theorem lower (E : Order.EqEnv Γ) (o : Force.Preorder Γ w) (d : Force.Laws Γ w)
    (s : depth P ≤ 9000) (v : Pf Γ (Force.valid w q) 512)
    (a : Pf Γ (mark w q z) 24) (u : Pf Γ (facts P w A ρ t z r) 0) :
    Pf Γ (both P w A ρ q t) (2*T) := by
  obtain ⟨c,b,h,k⟩ := split s u
  have e := link E a c
  have l := Force.down d (s.trans (by decide)) (pad b (by decide)) (pad v (by decide))
    (pad e (by decide)) k
  have f : Pf Γ (Atoms.EqLogic.active w q t A) (2^240) := by
    unfold Atoms.EqLogic.active at h ⊢
    exact active_down o b v (pad e (by decide)) h
  have p := bothPrice s w A ρ q t
  exact pad (f.andI l (show price (both P w A ρ q t) ≤ K by omega)) (by unfold T; omega)

private theorem underLabel (E : Order.EqEnv Γ) (o : Force.Preorder Γ w) (d : Force.Laws Γ w)
    (s : depth P ≤ 9000) (v : Pf Γ (Force.valid w q) 512)
    (a : Pf Γ (mark w q z) 24) (u : Pf Γ (label P w A ρ t z) 470024) :
    Pf Γ (both P w A ρ q t) (2*T+48) := by
  let B := facts P (w.map Fin.succ) A.succ (Fin.succ ∘ ρ) t.succ z.succ 0
  have i := Order.added B Γ
  have e : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have b := lower (E.map i) (o.map i) (d.map i) s (carryValid i v) (z:=z.succ) (carry i a) e
  change Pf Γ (ex B) 470024 at u
  apply pad (u.exE (e:=2*T) (q:=both P w A ρ q t) ?_ ?_ (bothPrice s ..)) (by decide)
  · rw [renBoth]; exact b
  · have := labelDepth s w A ρ t z
    change price (label P w A ρ t z) + 64 ≤ K
    unfold price K; omega

theorem extract (E : Order.EqEnv Γ) (o : Force.Preorder Γ w) (d : Force.Laws Γ w)
    (s : depth P ≤ 9000) (g : Pf Γ (spec P w L A ρ h) 0)
    (v : Pf Γ (Force.valid w q) 512)
    (u : Pf Γ (Atoms.EqLogic.active w q t h) 512) :
    Pf Γ (Atoms.EqLogic.active w q t A) (12*T) ∧
    Pf Γ (Select.At w q t ρ P) (12*T) := by
  let B := andF (entry h.succ t.succ 0) (mark (w.map Fin.succ) q.succ 0)
  let X := entry h.succ t.succ 0
  have i := Order.added B Γ
  have b : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have c := carry i g
  rw [renSpec] at c
  have e := entryRows (((E.map i).push X)) s (Order.extra X c)
    (t:=t.succ) (z:=0) (get List.mem_cons_self)
  have a := e.inlineProof (b.left (of_decide_eq_true rfl))
  have l := underLabel (E.map i) (o.map i) (d.map i) s (carryValid i v)
    (b.right (of_decide_eq_true rfl)) a
  have p := bothPrice s w A ρ q t
  have r : price (both P w A ρ q t) ≤ K := by omega
  have k : Pf Γ (both P w A ρ q t) (2*T+96) := by
    unfold Atoms.EqLogic.active at u
    change Pf Γ (ex B) 512 at u
    apply pad (u.exE (e:=2*T+48) (q:=both P w A ρ q t) ?_ (of_decide_eq_true rfl) p) (by decide)
    rw [renBoth]; exact l
  exact ⟨pad (k.left r) (by unfold T; omega),pad (k.right r) (by unfold T; omega)⟩

theorem filtered (E : Order.EqEnv Γ) (o : Force.Preorder Γ w) (d : Force.Laws Γ w)
    (s : depth P ≤ 9000) (g : Pf Γ (spec P w L A ρ h) 0)
    (l : Low Γ w L A ρ P) : Select.Filtered Γ w A h ρ P := by
  refine ⟨?_,fun i => accept s g l i⟩
  intro m Δ f i q t v u
  have a := carry i g
  rw [renSpec] at a
  exact extract (E.map i) (o.map i) (d.map i) s a v u

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointFilterExtract

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointLiveFilter
section



/-! # Hereditary liveness of a filtered name

A bound on the members of L also bounds the members of each subset h.
Read the containment directly from the filter. Cut the rank witness at
the end so it may have arbitrary height independently of the clean proof.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (carrierF inLevelF)
open Force (Pf K Site named pad get ap carry comp)
open Order.Compose (Hit Goal done)
open Decide
variable {n m d l : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w : Site n} {W κ L b M g p c t A S C y z u v x r : Fin n}

open Order.Compose
variable {U h : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}

theorem filterSubset (s : depth P ≤ 9000) (u : Pf Γ (Filter.spec P w L A ρ h) 0) :
    Pf Γ (sub h L) 57 := by
  let D := HF.Formula.mem 0 h.succ
  have i := Order.added D Γ
  have j := carry i u
  rw [Filter.renSpec] at j
  have a := (Filter.read (j:=0) s j (get (d:=0) List.mem_cons_self)).1
  exact (done a).imp.all (of_decide_eq_true rfl)

theorem subBound (l : Pf Γ (bounded L b) 24) (s : Pf Γ (sub h L) 57) :
    Pf Γ (bounded h b) 67 := by
  let D := HF.Formula.mem 0 h.succ
  let Δ := D :: Γ.map (rename Fin.succ)
  have a := Hit.mk l (small (boundedDepth ..))
  have t := Hit.mk s (of_decide_eq_true rfl)
  have m : Pf Δ (.mem 0 L.succ) 60 := t.fresh.start.pf
  have q := (a.fresh.under D).ap m
  exact (done q.pf).imp.all (small (boundedDepth ..))

theorem subsetRank (a : CheckRank.Frame Γ b M) (rank : Pf Γ (.mem L M) 24)
    (subH : Pf Γ (sub h L) 57) : Pf Γ (.mem h M) (2^140) := by
  let D := andF (.mem 0 b.succ) (bounded L.succ 0)
  have i := Order.added D Γ
  have j := a.bound rank
  have k := subBound j.opened.right.pf (Graph.carrySub i subH)
  have m := (a.map i).into j.opened.left.pf k
  refine pad (j.elim (p:=.mem h M) (e:=2^100+128) ?_ (of_decide_eq_true rfl)) (by decide)
  rw [rename]
  exact done (pad m (by decide))

theorem ofFilter (a : FamilySite.Data Γ w W κ U b M) (pair : Order.pairLaw n ∈ Γ)
    (unions : Atoms.Equation.Unions Γ) (s : depth P ≤ 9000)
    (u : Pf Γ (Filter.spec P w L A ρ h) 0) (rows : Rows Γ w h) (rank : Pf Γ (.mem L M) d) :
    Pf Γ (named w h) (max d (2^142)+3) := by
  let D := HF.Formula.mem L M
  have i := Force.addContext Γ D
  have m := subsetRank (L:=L) (a.map i).high (get List.mem_cons_self)
    (Order.extra D (filterSubset s u))
  have z := ofRows (a.map i) (Graph.carryPair i pair) (unions.map i) (rows.map i) m
  exact (rank.cut z).enlarge (of_decide_eq_true rfl) (by omega)

/-- The bounding set can also be the whole level at any c below b. -/
theorem filterRankAt (a : CheckRank.Frame Γ b M) (j : Pf Γ (.mem c b) d)
    (lev : Pf Γ (level c L) l) (s : depth P ≤ 9000) (u : Pf Γ (Filter.spec P w L A ρ h) 0) :
    Pf Γ (.mem h M) (max (max d l) (2^100)+256) := by
  let D := HF.Formula.mem 0 h.succ
  have m := carry (Order.added D Γ) lev
  rw [renLevel] at m
  have z := Hit.mk (filterSubset s u) (of_decide_eq_true rfl)
  have low := inOfMem m z.fresh.start.pf
  have r := (done low).imp.all (small (boundedDepth h c))
  exact pad (ap (a.values.character h).right.pf (lowerOfBound j r)) (by omega)

theorem ofFilterLevel (a : FamilySite.Data Γ w W κ U b M) (pair : Order.pairLaw n ∈ Γ)
    (unions : Atoms.Equation.Unions Γ) (s : depth P ≤ 9000)
    (u : Pf Γ (Filter.spec P w L A ρ h) 0) (rows : Rows Γ w h)
    (j : Pf Γ (.mem c b) d) (lev : Pf Γ (level c L) l) :
    Pf Γ (named w h) (max (max d l) (2^142)+259) := by
  let D := HF.Formula.mem h M
  have i := Force.addContext Γ D
  have rank := filterRankAt a.high j lev s u
  have z := ofRows (a.map i) (Graph.carryPair i pair) (unions.map i) (rows.map i)
    (get List.mem_cons_self)
  exact (rank.cut z).enlarge (of_decide_eq_true rfl) (by omega)

/-- If L itself is in the level at c, lift its bound into the high stage. -/
theorem ofFilterIn (a : FamilySite.Data Γ w W κ U b M) (pair : Order.pairLaw n ∈ Γ)
    (unions : Atoms.Equation.Unions Γ) (s : depth P ≤ 9000)
    (u : Pf Γ (Filter.spec P w L A ρ h) 0) (rows : Rows Γ w h)
    (j : Pf Γ (.mem c b) d) (lev : Pf Γ (inLevelF L c) l) :
    Pf Γ (named w h) (max (max d l) (2^142)+400) := by
  have ord := ordOfReg a.high.reg
  have un := a.high.ground.uniformAt (ordinalDown ord j)
  have high := liftBound ord j (lowerOfIn un lev)
  have rank := ap (a.high.values.character L).right.pf high
  exact pad (ofFilter a pair unions s u rows rank) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointLiveFilter

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointFilterOffers
section





/-! # From low enough tags to a named forced separation witness

Only the choice of the bounding set L and the projection of active
instances to tags in that bound remain as predicate-specific input.
The bound may depend on the current five names. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {A j r z t h L : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}
    {Ω : List (HF.Formula 1)}
attribute [local irreducible] Force.tr Atoms.EqLogic.active

open Decide
variable {W κ U b M : Fin n} {f : Fin n → Fin m}

def Targets (Γ : List (HF.Formula n)) (w : Site n) (M : Fin n) (P : HF.Formula 5) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ τ : Fin 5 → Fin m, (∀ i, Pf Δ (named (w.map f) (τ i)) 512) →
    (∀ {k} {Θ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Θ →
      ∀ L, Pf Θ (.mem L (g (f M))) (2^220) →
      Low Θ ((w.map f).map g) L (g (τ 0)) (g ∘ Select.tail τ) P →
      Pf Θ .bot (50*T)) → Pf Δ .bot (53*T)

theorem Targets.map (u : Targets Γ w M P) (i : Force.extend f Γ Δ) :
    Targets Δ (w.map f) (f M) P := fun j => u (comp i j)

theorem offersAt (a : FamilySite.Data Γ w W κ U b M)
    (pair : Order.pairLaw n ∈ Γ) (unions : Atoms.Equation.Unions Γ)
    (o : Force.Preorder Γ w) (d : Force.Laws Γ w) (s : depth P ≤ 9000)
    (back : Order.closed n (law P) ∈ Γ) (u : Targets Γ w M P)
    (i : Force.extend f Γ Δ) (τ : Fin 5 → Fin m)
    (live : ∀ j, Pf Δ (named (w.map f) (τ j)) 512)
    (k : ∀ {r} {Θ : List (HF.Formula r)} {g : Fin m → Fin r}, Force.extend g Δ Θ →
      ∀ h, Pf Θ (named ((w.map f).map g) h) (2^230) →
      Select.Filtered Θ ((w.map f).map g) (g (τ 0)) h (g ∘ Select.tail τ) P →
      Pf Θ .bot (49*T)) : Pf Δ .bot (54*T) := by
  apply pad (u i τ live ?_) (by decide)
  intro r Θ g j L l h
  let Y := (w.map f).map g
  let B := spec P (Y.map Fin.succ) L.succ (g (τ 0)).succ (Fin.succ ∘ g ∘ Select.tail τ) 0
  have e := Order.added B Θ
  have z : Pf (B :: Θ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have ij := comp i j
  have ijk := comp ij e
  have F := a.map ijk
  have y := Foundation.carryName (comp j e) (live 0)
  have m := Live.ofFilter F (Graph.carryPair ijk pair) (unions.map ijk)
    s z (rows F s y z) (carry e l)
  have t := filtered F.high.ground.equality (o.map ijk) (d.map ijk) s z (h.map e)
  have c := k (comp j e) 0 (pad m (by decide)) t
  have x := separate s (DecoderArithmetic.Values.closedMap ij back) Y L (g (τ 0))
    (g ∘ Select.tail τ)
  change Pf Θ (ex B) 18 at x
  apply pad (x.exE (q:=.bot) c ?_ (of_decide_eq_true rfl)) (by decide)
  have := chooseDepth s Y L (g (τ 0)) (g ∘ Select.tail τ)
  change price (choose P Y L (g (τ 0)) (g ∘ Select.tail τ)) + 64 ≤ K
  unfold price K; omega

theorem offers (a : FamilySite.Data Γ w W κ U b M)
    (pair : Order.pairLaw n ∈ Γ) (unions : Atoms.Equation.Unions Γ)
    (o : Force.Preorder Γ w) (d : Force.Laws Γ w) (s : depth P ≤ 9000)
    (back : Order.closed n (law P) ∈ Γ) (u : Targets Γ w M P) :
    Select.Offers Γ w P := by
  intro m Δ f i τ live k
  exact pad (offersAt a pair unions o d s back u i τ live k) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointFilterOffers

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointBounded
section




/-! # Bounding the tags suffices for every separation used in the row

The five parameters may be chosen in any extension of the site.
Only then is the underlying order opened. Its high level M is
the one in which the filter must find a bounding set of tags. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
variable {Ω : List (HF.Formula 1)} {P : HF.Formula 5}

open private Line.rename_comp from Hub.ClassCost
open private setupLaws from Hub.CodeSearchProject
open Order.Compose (Ground source levelsOf)

/-- The tag construction can use the whole context of the actual row,
including all the input laws and any extra ground deductions in Ω. -/
def Bounded (Ω : List (HF.Formula 1)) : Prop :=
  ∀ P ∈ tests, ∀ {m} {Δ : List (HF.Formula m)} {f : Fin 12 → Fin m},
    Force.extend f (site (context Ω)) Δ →
    ∀ W κ L b M, FamilySite.Data Δ (progressSite.map f) W κ L b M →
      Order.Frame Δ b (f progressSite.carrier) (f progressSite.order) →
      Pf Δ (rename (fun _ => b) Source.Forcing.Realize.cofinalHeads) 48 →
      Targets Δ (progressSite.map f) M P

theorem Bounded.ready (r : Bounded Ω) : Ready Ω := by
  intro P h n Γ f i τ live next
  let U := withCollection (base (context Ω))
  have o := orderInputs U
  have k : Ground (Order.base 11 (setupTheory U)) :=
    ⟨o.equality.atBase 11,source o.meet,levelsOf (source o.levels)⟩
  have s : Pf (site (context Ω)) (Prepared.siteAt progressSite) 0 := get List.mem_cons_self
  have u := carry i s
  rw [Prepared.siteAt,Line.rename_comp,SetArithmetic.three_map] at u
  apply pad (FamilySite.withFrame (q:=.bot) (w:=progressSite.map f) (d:=54*T)
    ((k.push Prepare.site).map i) u (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ g j W κ L b M a frame co
  have e := comp i j
  have c := (setupLaws U).map e
  have o' := (setupSite (collectionInputs (base (context Ω)))).order.map e
  have laws : Force.Laws Δ (progressSite.map (g ∘ f)) := Force.Laws.map (checks (context Ω)).data.order e
  have back := DecoderArithmetic.Values.closedMap e (available Ω h)
  have tar : Targets Δ (progressSite.map (g ∘ f)) M P := r P h e W κ L b M a frame co
  apply offersAt a c.pair c.unions o' laws (bounds h) back tar (sameContext Δ)
    (g ∘ τ) (fun t => carry j (live t))
  intro l Θ b' z h' live' ok
  exact next (comp j z) h' live' ok

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointBounded
