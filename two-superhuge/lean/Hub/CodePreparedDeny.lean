import Hub.CodeRowTheory
import Hub.CodeSiteTagRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePreparedDeny
section




/-! # Extracting simultaneous forced facts without a generic filter -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Line.Ground (premise readout)
open Force
open private Line.rename_comp from Hub.ClassCost

variable {n m r d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p z : Fin n}

abbrev descent := 2^250

/-- To rule out a pair of forced facts it suffices to refute them at
one common condition. The first fact descends to the second condition. -/
theorem refutePair {a b : HF.Formula r} {σ : Fin r → Fin n}
    (laws : Laws Γ w) (ha : depth a ≤ 2^246) (hb : depth b ≤ 2^246)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ q, Pf Δ (valid (w.map f) q) T →
      Pf Δ (tr (w.map f) q (f ∘ σ) a) descent →
      Pf Δ (tr (w.map f) q (f ∘ σ) b) T → Pf Δ .bot d) :
    Pf Γ (tr w p σ (a.imp (N b))) (d+20) := by
  let Γ' := below Γ w p σ a
  let w' := w.map Fin.succ
  let τ := Fin.succ ∘ σ
  have ι := intoBelow Γ w p σ a
  have j := intoBelow Γ' w' 0 τ b
  have v := topValid Γ' w' 0 τ b
  have old := carryValid j (topValid Γ w p σ a)
  have e := topEdge Γ' w' 0 τ b
  have h := Force.down (Force.Laws.map laws (Force.comp ι j)) (ha.trans (by decide)) old v
    (pad e (by omega)) (carryTr j (topForced Γ w p σ a))
  have hit := body (Force.comp ι j) 0 v (pad h (by unfold descent T; omega)) (topForced Γ' w' 0 τ b)
  have neg := impI (Γ:=Γ') (a:=b) (b:=.bot) (σ:=τ) (w:=w') (p:=0)
    (by rw [depth,depth]; unfold B; omega) hit
  exact impI (a:=a) (b:=N b) (by simp only [depth]; unfold B; omega) neg

def book := rename row (premise Line.acceptable)
def answer := rename row readout
def conflict := book.imp (N answer)
def noneAtRoot : HF.Formula 1 := .all (.all (.all (.all (.all (.all conflict)))))
def success := N noneAtRoot

theorem bookDepth : depth book ≤ 2^246 := by
  have h := Line.Ground.depth_line Line.acceptable_depth245
  rw [Line.Ground.lineF,depth_rename,depth] at h
  rw [book,depth_rename]
  omega

theorem answerDepth : depth answer ≤ 2^246 := by
  have h := Line.Ground.depth_line Line.acceptable_depth245
  rw [Line.Ground.lineF,depth_rename,depth] at h
  have u := Line.ScreenDepth.search_depth MatrixEval.check
  have a := Search.positiveCost
  rw [answer,depth_rename,readout,depth,Line.Ground.positive,depth_rename]
  omega

private theorem quantifiedDepth {a b : HF.Formula 7}
    (ha : depth a ≤ 2^246) (hb : depth b ≤ 2^246) :
    depth (N (HF.Formula.all (.all (.all (.all (.all (.all (a.imp (N b))))))))) ≤ B := by
  simp only [depth]
  unfold B
  omega

theorem successDepth : depth success ≤ B :=
  quantifiedDepth bookDepth answerDepth

/-- The checked name always occupies the last free slot as the name
binders are introduced. The original input is a ground parameter. -/
structure Denial (Γ : List (HF.Formula n)) (w : Site n) (z : Fin n)
    (σ : Fin (r+1) → Fin n) : Prop where
  laws : Laws Γ w
  site : Pf Γ (siteAt w) T
  input : Pf Γ (inputAt (σ (Fin.last r)) z) T
  live : ∀ i, Pf Γ (named w (σ i)) T
  deny : Pf Γ (N (goal z)) T

variable {σ : Fin (r+1) → Fin n}

theorem Denial.map {f : Fin n → Fin m} (h : Denial Γ w z σ) (ι : Force.extend f Γ Δ) :
    Denial Δ (w.map f) (f z) (f ∘ σ) := by
  refine ⟨Force.Laws.map h.laws ι,?_,?_,fun i => carry ι (h.live i),?_⟩
  · have a := carry ι h.site
    rw [siteAt,Line.rename_comp,SetArithmetic.three_map] at a
    exact a
  · have a := carry ι h.input
    rw [inputAt,Line.rename_comp,SetArithmetic.three_map] at a
    exact a
  · have a := carry ι h.deny
    rw [N,rename,goal,Line.rename_comp] at a
    exact a

theorem Denial.bind (h : Denial Γ w z σ) :
    Denial (binder Γ w) (w.map Fin.succ) z.succ (Fin.cases 0 (Fin.succ ∘ σ)) := by
  have b := h.map (intoBinder Γ w)
  refine ⟨b.laws,b.site,b.input,?_,b.deny⟩
  intro i
  exact Fin.cases (topName Γ w) b.live i

private def Avoid (u : HF.Formula (r+1)) (d : Nat) :=
  depth u ≤ B → ∀ {n : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {z : Fin n} {σ : Fin (r+1) → Fin n}, Denial Γ w z σ → ∀ p, Pf Γ (tr w p σ u) d

private theorem more {u : HF.Formula (r+2)} (h : Avoid u d) : Avoid (.all u) (d+6) := by
  intro small n Γ w z σ b p
  rw [depth] at small
  exact allI (by rw [depth]; omega) (h (by omega) b.bind _)

private theorem finishDeny {σ : Fin 7 → Fin n} (h : Denial Γ w z σ)
    (v : Pf Γ (valid w p) T) (a : Pf Γ (tr w p σ book) descent)
    (b : Pf Γ (tr w p σ answer) T) : Pf Γ .bot (descent+301) := by
  rw [book,tr,Line.Ground.translateRename] at a
  rw [answer,tr,Line.Ground.translateRename] at b
  have le : T ≤ descent := by decide
  have g := pack (σ:=σ) (w:=w) (z:=z) (p:=p) (pad h.site le) (pad h.input le)
    (pad v le) (fun i => pad (h.live i) le) a (pad b le)
  exact pad (ap h.deny g) (by omega)

private theorem avoidRow : Avoid conflict (descent+321) := by
  intro _ n Γ w z σ h p
  exact refutePair (p:=p) (d:=descent+301) (σ:=σ) h.laws bookDepth answerDepth
    (fun ι _ v a b => finishDeny (h.map ι) v a b)

theorem deny {σ : Fin 1 → Fin n} (h : Denial Γ w z σ) (p : Fin n) :
    Pf Γ (tr w p σ noneAtRoot) (descent+357) := by
  have sm := successDepth
  rw [success,N,depth] at sm
  have t : Avoid noneAtRoot (descent+357) :=
    more (more (more (more (more (more avoidRow)))))
  exact t (by omega) h p

end Q5Bounds.Frontend.SetProof.Prepared
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePreparedDeny

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowActive
section


/-! # Opening and rebuilding an active row at two chosen witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
open private Line.rename_ex from Hub.ClassCost

namespace Children
open Definable (pairAt reach head)
open GraphKit (depth_ex)
variable {e : Nat} {i a σ u v : Fin n}

private theorem prices {x y z : HF.Formula n} (h : depth (andF x (andF y z)) ≤ 800) :
    price (andF x (andF y z)) ≤ cap ∧ price (andF y z) ≤ cap ∧ depth z ≤ 800 := by
  simp only [price,depth_and,cap] at h ⊢
  omega

private theorem small {x : HF.Formula n} (h : depth x ≤ 800) : price x + 64 ≤ cap := by
  unfold price cap
  omega

private theorem enterTwo {p : HF.Formula (n+2)} (u v : Fin n)
    (h : D Γ (rename (Fin.cases v (Fin.cases u id)) p) d)
    (hp : depth (ex (ex p)) ≤ 800) : D Γ (ex (ex p)) (d+24) := by
  let θ : Fin (n+2) → Fin (n+1) := Fin.cases 0 (Fin.succ ∘ atSlot u)
  have eq : atSlot v ∘ θ = Fin.cases v (Fin.cases u id) := by
    funext j
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j
  have a : D Γ (rename (atSlot v) (rename θ p)) d := by
    rw [Line.rename_comp,eq]
    exact h
  apply Deriv.exI u _ ((Nat.le_add_right _ 64).trans (small hp))
  rw [Line.rename_ex]
  apply Deriv.exI v a
  simp only [depth_ex,depth_rename,price,cap] at hp ⊢
  omega

def opened (Γ : List (HF.Formula n)) (p : HF.Formula (n+2)) :=
  p :: (ex p :: Γ.map (rename Fin.succ)).map (rename Fin.succ)

theorem intoOpened (Γ : List (HF.Formula n)) (p : HF.Formula (n+2)) :
    Force.extend lift Γ (opened Γ p) := by
  intro z hz
  rw [show rename lift z = rename Fin.succ (rename Fin.succ z) from (Line.rename_comp ..).symm]
  exact .tail _ (List.mem_map_of_mem (.tail _ (List.mem_map_of_mem hz)))

private theorem exitTwo {p : HF.Formula (n+2)} {q : HF.Formula n}
    (h : D Γ (ex (ex p)) d) (b : D (opened Γ p) (rename lift q) e)
    (hp : depth (ex (ex p)) ≤ 800) (hq : depth q ≤ 800) :
    D Γ q (max d e + 96) := by
  have fact : D (ex p :: Γ.map (rename Fin.succ)) (ex p) 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have sub : depth (ex p) ≤ 800 := by rw [depth_ex] at hp; omega
  have sub' : depth (rename Fin.succ q) ≤ 800 := by rw [depth_rename]; exact hq
  rw [show rename lift q = rename Fin.succ (rename Fin.succ q) from (Line.rename_comp ..).symm] at b
  have inner := fact.exE (q:=rename Fin.succ q) b (small sub) (small sub')
  exact (h.exE inner (small hp) (small hq)).enlarge le_rfl (by omega)

/-- All five tests performed with the fixed decoder key and root. -/
structure Details (Γ : List (HF.Formula n)) (s : Fin 6 → Fin n)
    (i a σ u v : Fin n) (d : Nat) : Prop where
  table : D Γ (entry (s 3) u v) d
  key : D Γ ((VonNeumannArithmetic.number u).imp .bot) d
  assigned : D Γ (.mem σ u) d
  path : D Γ (pairAt reach v i) d
  header : D Γ (pairAt head i a) d

private theorem activePiece {s : Nat} {u v : HF.Formula s} {t : HF.Formula (s+2)}
    (a : depth (andF u (andF v (ex (ex t)))) ≤ 800) : depth t ≤ 800 := by
  simp only [depth_and,GraphKit.depth_ex] at a
  omega

private theorem witnessDepth (r u v i a σ : Fin n) :
    depth (witness r u v i a σ) ≤ 800 := by
  let ρ : Fin 6 → Fin n := Fin.cases v (Fin.cases u (Decoder.four r i a σ))
  have h := depth_rename ρ (witness 2 1 0 3 4 5)
  rw [renameWitness] at h
  have k := activeDepth (fun _ => (0 : Fin 4)) 1 2 3
  rw [openActive] at k
  exact h.le.trans (activePiece k)

private theorem fivePrices {p q r t w : HF.Formula n}
    (h : depth (andF p (andF q (andF r (andF t w)))) ≤ 800) :
    price (andF p (andF q (andF r (andF t w)))) ≤ cap ∧
    price (andF q (andF r (andF t w))) ≤ cap ∧
    price (andF r (andF t w)) ≤ cap ∧ price (andF t w) ≤ cap := by
  have a := prices h
  have b := prices a.2.2
  exact ⟨a.1,a.2.1,b.1,b.2.1⟩

theorem detailsAt (h : D Γ (witness (s 3) u v i a σ) d) :
    Details Γ s i a σ u v (d+96) := by
  obtain ⟨c₁,c₂,c₃,c₄⟩ := fivePrices (witnessDepth (s 3) u v i a σ)
  have t := h.right c₁
  have j := t.right c₂
  have k := j.right c₃
  exact ⟨(h.left c₁).enlarge le_rfl (by omega), (t.left c₂).enlarge le_rfl (by omega),
    (j.left c₃).enlarge le_rfl (by omega), k.left c₄, k.right c₄⟩

private theorem Details.collect (h : Details Γ s i a σ u v d) :
    D Γ (witness (s 3) u v i a σ) (d+96) := by
  obtain ⟨c₁,c₂,c₃,c₄⟩ := fivePrices (witnessDepth (s 3) u v i a σ)
  have last := h.path.andI h.header c₄
  have l := h.assigned.andI last c₃
  exact (h.table.andI (h.key.andI l c₂) c₁).enlarge le_rfl (by omega)

theorem Details.activate (h : Details Γ s i a σ u v d)
    (ni : D Γ (VonNeumannArithmetic.number i) d) (na : D Γ (VonNeumannArithmetic.number a) d) :
    D Γ (active s i a σ) (d+168) := by
  have dep := activeDepth s i a σ
  rw [openActive] at dep ⊢
  obtain ⟨left,right,last⟩ := prices dep
  have t : D Γ (rename (Fin.cases v (Fin.cases u id)) (body s i a σ)) (d+96) := by
    rw [body,renameWitness]
    exact h.collect
  have inner := enterTwo u v t last
  exact (ni.andI (na.andI inner right) left).enlarge le_rfl (by omega)

theorem numbers (h : D Γ (active s i a σ) d) :
    D Γ (VonNeumannArithmetic.number i) (d+24) ∧ D Γ (VonNeumannArithmetic.number a) (d+48) := by
  have dep := activeDepth s i a σ
  rw [openActive] at dep h
  obtain ⟨left,right,_⟩ := prices dep
  exact ⟨h.left left,(h.right left).left right⟩

theorem withRow {q : HF.Formula n} (h : D Γ (active s i a σ) d) (hq : depth q ≤ 800)
    (b : D (opened Γ (body s i a σ)) (rename lift q) e) :
    D Γ q (max (d+48) e + 96) := by
  have dep := activeDepth s i a σ
  rw [openActive] at dep h
  obtain ⟨left,right,last⟩ := prices dep
  exact exitTwo ((h.right left).right right) b last hq

theorem openedDetails (Γ : List (HF.Formula n)) (s : Fin 6 → Fin n) (i a σ : Fin n) :
    Details (opened Γ (body s i a σ)) (lift ∘ s) (lift i) (lift a) (lift σ) 1 0 96 := by
  exact detailsAt (d:=0) ((Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl)

/-- The new row reuses the entry and assignment from the parent. -/
theorem Frame.earlierAt (f : Frame Γ s) (h : Details Γ s i a σ u v d) {l b : Fin n}
    (nl : D Γ (VonNeumannArithmetic.number l) d) (nb : D Γ (VonNeumannArithmetic.number b) d)
    (path : D Γ (pairAt reach v l) d) (header : D Γ (pairAt head l b) d)
    (link : D Γ (.mem l (s 0)) d) :
    D Γ (answer s b σ) (d+217) := by
  have k : Details Γ s l b σ u v d := ⟨h.table,h.key,h.assigned,path,header⟩
  exact f.child l b σ (link.enlarge le_rfl (Nat.le_add_right d 168)) (k.activate nl nb)

end Children
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowActive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowOpen
section


/-! # The two witnesses of an ordinary non-theory row

The first two slots after opening are the value and key of the
non-numeric decoder entry. The header identifies these with the
designated root and universe while both slots remain available.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
open private Line.book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open private Line.rename_number from Hub.ClassCost

namespace Children

private theorem third {x y z w : HF.Formula m} {ρ : Fin m → Fin n}
    (h : D Γ (rename ρ (andF x (andF y (andF z w)))) 0)
    (b : depth (andF x (andF y (andF z w))) ≤ 950) :
    D Γ (rename ρ z) 72 := by
  rw [Line.rename_and,Line.rename_and,Line.rename_and] at h
  apply Deriv.left (Deriv.right (Deriv.right h _) _)
  all_goals
    simp only [price,depth_and,depth_rename,cap] at b ⊢
    omega

theorem Frame.headerField (f : Frame Γ s) :
    D Γ (rename (three (s 2) (s 3) (s 5)) Line.headerF) 72 := by
  have h := f.valid
  unfold book Line.bookF at h
  have t := third h Line.book_depth
  rw [Line.rename_comp,SetArithmetic.three_map] at t
  exact t

def keyAt (s : Fin 6 → Fin n) (u v : Fin n) :=
  andF (entry (s 3) u v) ((VonNeumannArithmetic.number u).imp .bot)

def roots (s : Fin 6 → Fin n) (u v : Fin n) :=
  andF (.eq u (s 2)) (.eq v (s 5))

def identifies (s : Fin 6 → Fin n) (u v : Fin n) :=
  andF ((keyAt s u v).imp (roots s u v)) ((roots s u v).imp (keyAt s u v))

private theorem headerPrice {z : HF.Formula 5}
    (h : depth (.all (.all z)) ≤ 900) :
    price (.all (.all z)) ≤ cap ∧ price (.all z) ≤ cap ∧ depth z ≤ 900 := by
  simp only [price,depth,cap] at h ⊢
  omega

theorem Frame.headerAt (f : Frame Γ s) (u v : Fin n) :
    D Γ (identifies s u v) 76 ∧ depth (identifies s u v) ≤ 900 := by
  have bound : depth Line.headerF ≤ 900 := by decide +kernel
  have h := f.headerField
  unfold Line.headerF at h bound
  obtain ⟨a,b,c⟩ := headerPrice bound
  have t := (h.specialise u a).specialise v b
  have dep {k : Nat} (z : HF.Formula 5) (ρ : Fin 5 → Fin n)
      (_ : D Γ (rename ρ z) k) (low : depth z ≤ 900) : depth (rename ρ z) ≤ 900 :=
    (depth_rename ρ z).le.trans low
  exact ⟨t,dep _ _ t c⟩

private theorem identify {a b c e : HF.Formula n}
    (h : D Γ (andF ((andF a b).imp (andF c e)) ((andF c e).imp (andF a b))) 76)
    (bound : depth (andF ((andF a b).imp (andF c e)) ((andF c e).imp (andF a b))) ≤ 900)
    (u : D Γ a d) (v : D Γ b d) :
    D Γ c (max 100 (d+24)+25) ∧ D Γ e (max 100 (d+24)+25) := by
  have r : price (andF ((andF a b).imp (andF c e)) ((andF c e).imp (andF a b))) ≤ cap ∧
      price (andF a b) ≤ cap ∧ price (andF c e) ≤ cap := by
    simp only [price,depth_and,depth,cap] at bound ⊢
    omega
  have t := ((h.left r.1).mp (u.andI v r.2.1)).enlarge (max_le le_rfl le_rfl) le_rfl
  rw [max_self] at t
  exact ⟨t.left r.2.2,t.right r.2.2⟩

theorem Frame.identifyEntry {i a σ u v : Fin n}
    (f : Frame Γ s) (h : Details Γ s i a σ u v d) :
    D Γ (.eq u (s 2)) (max 100 (d+24)+25) ∧ D Γ (.eq v (s 5)) (max 100 (d+24)+25) :=
  identify (f.headerAt u v).1 (f.headerAt u v).2 h.table h.key

end Children

namespace Row
open Children (D slots lift)

def opened (Ξ : List (HF.Formula 5)) :=
  Children.opened (other Ξ) (Children.body slots 2 1 0)

def placement : Fin 6 → Fin 10 := lift ∘ slots

theorem frame (Ξ : List (HF.Formula 5)) : Children.Frame (opened Ξ) placement := by
  apply (Children.rowFrame Ξ).map (ι:=lift)
  intro z hz
  exact Children.intoOpened (other Ξ) (Children.body slots 2 1 0) z (.tail _ hz)

theorem details (Ξ : List (HF.Formula 5)) :
    Children.Details (opened Ξ) placement 4 3 2 1 0 96 :=
  Children.openedDetails (other Ξ) slots 2 1 0

theorem header (Ξ : List (HF.Formula 5)) :
    D (opened Ξ) (.eq 1 6) 145 ∧ D (opened Ξ) (.eq 0 9) 145 :=
  (frame Ξ).identifyEntry (details Ξ)

private theorem current (Ξ : List (HF.Formula 5)) :
    D (other Ξ) (Children.active slots 2 1 0) 0 := by
  rw [← activeEq]
  exact (Deriv.hyp (.tail _ List.mem_cons_self)).enlarge (Nat.zero_le _) le_rfl

private theorem carry {Ξ : List (HF.Formula 5)} {p : HF.Formula 8}
    (h : D (other Ξ) p d) : D (opened Ξ) (rename lift p) d := by
  apply (h.subst lift).weaken
  intro u hu
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
  exact Children.intoOpened (other Ξ) (Children.body slots 2 1 0) z hz

theorem numeric (Ξ : List (HF.Formula 5)) :
    D (opened Ξ) (VonNeumannArithmetic.number 4) 24 ∧
    D (opened Ξ) (VonNeumannArithmetic.number 3) 48 := by
  obtain ⟨u,v⟩ := Children.numbers (current Ξ)
  have a := carry u
  have b := carry v
  rw [Line.rename_number] at a b
  exact ⟨a,b⟩

theorem nonTheory (Ξ : List (HF.Formula 5)) :
    D (opened Ξ) ((Children.theoryTag 4).imp .bot) 0 := by
  have h : D (other Ξ) (tag.imp .bot) 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have t := carry h
  rw [rename,tag,Children.theoryTag,Line.rename_comp,rename] at t
  exact t

theorem ofOpened {Ξ : List (HF.Formula 5)}
    (b : D (opened Ξ) (Children.answer placement 3 2) (H-112)) :
    Deriv (context Ξ) response K H := by
  apply ofOther
  have t : D (opened Ξ) (rename lift response) (H-112) := by
    rw [responseEq,Children.answer,Line.rename_comp,Decoder.four_map]
    exact b
  exact (Children.withRow (current Ξ) responseDepth t).enlarge le_rfl (by decide)

end Row
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowOpen
