import Hub.CodePermutationStep
import Hub.ForcingCrossStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationIndex
section



/-! # A condition row has exactly one possible image -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

open Q5Bounds.Choice.SetForcing.Term (rowF)
variable {τ τ' i i' j j' k a' b' w' y' p' q' : Fin n}

theorem rowMatchDepth (G S v w τ i y a j b : Fin n) :
    depth (rowMatch G S v w τ i y a j b) = 48 := by
  simp only [rowMatch,depth_and,rowDepth,Switch.swapDepth,entryDepth]; rfl

theorem sameIndex (E : EqEnv Γ) (D : Determines Γ .condition T)
    (a : Pf Γ (.eq τ τ') 2048) (b : Pf Γ (.eq i i') 2048)
    (l : Pf Γ (swap T τ i j) 512) (r : Pf Γ (swap T τ' i' j') 512) :
    Pf Γ (.eq j j') (2^200+3) := by
  have c : Pf Γ (swap T τ' i' j) (max 2048 512 + 12200) :=
    changeTwo E (swap (2 : Fin 4) 0 1 3) (by rw [Switch.swapDepth]; decide) (two T j) a b l
  exact cite (Q:=.eq j j') c (by rw [Switch.swapDepth]; decide) (of_decide_eq_true rfl)
    (D (plusHyp Γ (swap T τ' i' j)) (τ:=τ') (i:=i') (j:=j) (k:=j')
      (get List.mem_cons_self) (extra _ r))

open Order.Compose (Hit)
theorem sameRow (E : EqEnv Γ) (ext : Ext Γ) (D : Determines Γ .condition T)
    (L : Pf Γ (layer 4 G v) 1024)
    (h : Pf Γ (rowMatch G T v w τ i y a j b) 0)
    (h' : Pf Γ (rowMatch G T v w' τ' i' y' a' j' b') 0)
    (l : Row Γ v τ i y a p q)
    (r : Row Γ v τ' i' y' a' p' q') : Pf Γ (.eq w w') (2^200+53000) := by
  obtain ⟨tt,ii,yy,aa⟩ := l.compare r E
  have uniq := l.recursiveAt E L
  have hl := Hit.mk h ((rowMatchDepth ..).le.trans (by decide))
  have hr := Hit.mk h' ((rowMatchDepth ..).le.trans (by decide))
  have bb := matchEntry (x:=a) (x':=a') (y:=b) (z:=b') E uniq
    (pad hl.right.right.right.pf (by decide)) (pad hr.right.right.right.pf (by decide))
    (pad aa (by decide))
  have jj := sameIndex (j:=j) (j':=j') E D tt ii
    (pad hl.right.right.left.pf (by decide)) (pad hr.right.right.left.pf (by decide))
  exact pad (rowsEq E ext hl.right.left.pf hr.right.left.pf
    (pad tt (by decide)) jj (pad yy (by decide)) (pad bb (by decide))) (by decide)

theorem agreeRows (E : EqEnv Γ) (ext : Ext Γ) (D : Determines Γ .condition T)
    (L : Pf Γ (layer 4 G v) 1024)
    (h : Pf Γ (rowMatch G T v w τ i y a j b) 0)
    (h' : Pf Γ (rowMatch G T v w' τ' i' y' a' j' b') 0) :
    Pf Γ (.eq w w') (2^200+54000) := by
  have hl := Hit.mk h ((rowMatchDepth ..).le.trans (by decide))
  have hr := Hit.mk h' ((rowMatchDepth ..).le.trans (by decide))
  refine pad (openRow (Q:=.eq w w') hl.left.pf (e:=2^200+53500)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f k p q l
  have rr : Pf Δ (rowF (f v) (f τ') (f i') (f y') (f a')) 24 := carry k hr.left.pf
  refine pad (openRow (Q:=.eq (f w) (f w')) rr (e:=2^200+53000)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro n Θ g k' p' q' r
  have z := comp k k'
  have old := carry z L
  rw [renLayer] at old
  exact sameRow (E.map z) (ext.map z) (D.map z) old
    (w:=g (f w)) (w':=g (f w')) (j:=g (f j)) (j':=g (f j'))
    (b:=g (f b)) (b':=g (f b')) (carry z h) (carry z h') (l.map k') r
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationIndex

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTranspose
section


noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K N get ap pad carry comp)
open SetArithmetic (rename two three)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit iffF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide.Graph (casesOr)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

namespace Switch

theorem outSmall (S τ i : Fin n) : depth (ex (swap S.succ τ.succ i.succ 0)) ≤ 430 := by
  rw [depth_ex,swapDepth]
  decide

theorem split {r : Nat} (a : Pf Γ (swap S τ i j) d) (s : depth X ≤ 430)
    (l : Pf (incident S τ i j :: Γ) X e) (u : Pf (Switch.fixed S τ i j :: Γ) X r) :
    Pf Γ X (max d (max e r)+20) :=
  casesOr (A:=incident S τ i j) (B:=Switch.fixed S τ i j) (Hit.mk a (swapSmall S τ i j)) s l u

theorem reverseFixed (E : Order.EqEnv Γ) (a : Pf Γ (Switch.fixed S τ i j) 0) :
    Pf Γ (Switch.fixed S τ j i) 2048 := by
  let P : HF.Formula 4 := fixed 0 1 2 3
  have u := a.left (Order.fits (fixSmall S τ i j))
  let σ : Fin 4 → Fin n := Fin.cases S (three τ i j)
  let ρ : Fin 4 → Fin n := Fin.cases S (three τ j i)
  have b : ∀ l, Pf Γ (.eq (σ l) (ρ l)) 29 :=
    Fin.cases (pad (E.refl S) (by decide)) (Fin.cases (pad (E.refl τ) (by decide))
      (Fin.cases (pad u (by decide)) (Fin.cases (E.symm u) fun l => l.elim0)))
  have z : depth P = 39 := fixedDepth (0 : Fin 4) 1 2 3
  have v := E.substitute P (z.le.trans (by decide)) σ ρ b
  rw [z] at v
  exact pad (ap v a) (of_decide_eq_true rfl)

theorem existsOn (a : Pf Γ (moved S τ i) 0) :
    Pf Γ (ex (swap S.succ τ.succ i.succ 0)) 76 := by
  let B := incident S.succ τ.succ i.succ 0
  have v : Pf (B :: Γ.map (rename Fin.succ)) (swap S.succ τ.succ i.succ 0) 16 :=
    left (A:=B) (B:=Switch.fixed S.succ τ.succ i.succ 0) (get (d:=0) List.mem_cons_self)
      (swapSmall S.succ τ.succ i.succ 0)
  exact a.exE (v.exFresh (Order.fits (outSmall S τ i))) (Order.room (movSmall S τ i))
    (Order.room (outSmall S τ i))

theorem identity (E : Order.EqEnv Γ) (a : Pf Γ (N (moved S τ i)) d) :
    Pf Γ (swap S τ i i) (max 2 d+26) :=
  right (A:=incident S τ i i) (B:=Switch.fixed S τ i i)
    ((E.refl i).andI a (Order.fits (fixSmall S τ i i))) (swapSmall S τ i i)

theorem existsOff (E : Order.EqEnv Γ) (a : Pf Γ (N (moved S τ i)) 0) :
    Pf Γ (ex (swap S.succ τ.succ i.succ 0)) 40 :=
  Deriv.exI (p:=swap S.succ τ.succ i.succ 0) i (identity E a) (Order.fits (outSmall S τ i))

theorem collision (a : Pf Γ (incident S τ i j) 0) (b : Pf Γ (Switch.fixed S τ i k) 0) :
    Pf Γ .bot 25 :=
  ap (b.right (Order.fits (fixSmall S τ i k))) (some a)

end Switch

open Switch (moved swapSmall fixSmall outSmall)

theorem Swaps.reverse (s : Swaps Γ S) (a : Pf Γ (swap S τ i j) 512) :
    Pf Γ (swap S τ j i) (2^200) := by
  have l : Pf (incident S τ i j :: Γ) (swap S τ j i) 52 :=
    Switch.left (A:=incident S τ j i) (B:=Switch.fixed S τ j i)
      (Switch.reverseIncident (get List.mem_cons_self)) (swapSmall S τ j i)
  have r : Pf (Switch.fixed S τ i j :: Γ) (swap S τ j i) 2050 :=
    Switch.right (A:=incident S τ j i) (B:=Switch.fixed S τ j i)
      (Switch.reverseFixed (s.eq.push _) (get List.mem_cons_self)) (swapSmall S τ j i)
  exact pad (Switch.split a (swapSmall S τ j i) l r) (by decide)

theorem Swaps.total (s : Swaps Γ S) (τ i : Fin n) :
    Pf Γ (ex (swap S.succ τ.succ i.succ 0)) (2^200) := by
  let A := moved S τ i
  have l : Pf (A :: Γ) (ex (swap S.succ τ.succ i.succ 0)) 76 :=
    Switch.existsOn (get List.mem_cons_self)
  have r : Pf (N A :: Γ) (ex (swap S.succ τ.succ i.succ 0)) 40 :=
    Switch.existsOff (s.eq.push _) (get List.mem_cons_self)
  have u : depth (orF A (N A)) ≤ 430 := by
    simp only [A,Switch.orDepth,depth,Switch.movedDepth]
    decide
  have a : Pf Γ (orF A (N A)) 2 :=
    (get (d:=0) (Γ:=N A :: Γ) List.mem_cons_self).impI.enlarge (max_le le_rfl (Order.fits u)) le_rfl
  exact pad (casesOr (A:=A) (B:=N A) (Hit.mk a u) (outSmall S τ i) l r) (by decide)

theorem Swaps.bound (s : Swaps Γ S) (a : Pf Γ (swap S τ i j) 512) :
    Pf Γ (orF (.eq i j) (.mem j τ)) (2^200) := by
  have l : Pf (incident S τ i j :: Γ) (.mem j τ) (2^199) :=
    s.below (Force.addContext Γ (incident S τ i j)) (i:=i) (get List.mem_cons_self)
  have r : Pf (Switch.fixed S τ i j :: Γ) (.eq i j) 24 :=
    (get (d:=0) (u:=Switch.fixed S τ i j) List.mem_cons_self).left (Order.fits (fixSmall S τ i j))
  exact pad (Switch.split a (of_decide_eq_true rfl)
    (Switch.right l (of_decide_eq_true rfl)) (Switch.left r (of_decide_eq_true rfl))) (by decide)

private theorem extraIncident (s : Swaps Γ S) (a : Pf Γ (incident S τ i j) 0)
    (b : Pf Γ (swap S τ i k) 512) : Pf Γ (.eq j k) (2^199+20) := by
  have u := Force.addContext Γ (incident S τ i k)
  have h : Pf (incident S τ i k :: Γ) (.eq j k) (2^199) :=
    s.single u (extra _ a) (get List.mem_cons_self)
  have p : Pf (Switch.fixed S τ i k :: Γ) .bot 25 :=
    Switch.collision (extra _ a) (get (u:=Switch.fixed S τ i k) List.mem_cons_self)
  exact Switch.split b (of_decide_eq_true rfl)
    h (Switch.fromFalse p (of_decide_eq_true rfl))

private theorem extraFixed (E : Order.EqEnv Γ) (a : Pf Γ (Switch.fixed S τ i j) 0)
    (b : Pf Γ (swap S τ i k) 512) : Pf Γ (.eq j k) 532 := by
  have p : Pf (incident S τ i k :: Γ) .bot 25 :=
    Switch.collision (get (u:=incident S τ i k) List.mem_cons_self) (extra _ a)
  have q : Pf (Switch.fixed S τ i k :: Γ) (Switch.fixed S τ i k) 0 := get List.mem_cons_self
  have h := (E.push (Switch.fixed S τ i k)).trans (extra _ (E.symm (a.left (Order.fits (fixSmall S τ i j)))))
    (q.left (Order.fits (fixSmall S τ i k)))
  exact Switch.split b (of_decide_eq_true rfl)
    (Switch.fromFalse p (of_decide_eq_true rfl)) h

theorem Swaps.unique (s : Swaps Γ S) (a : Pf Γ (swap S τ i j) 512)
    (b : Pf Γ (swap S τ i k) 512) : Pf Γ (.eq j k) (2^200) := by
  have h := Force.addContext Γ (incident S τ i j)
  have l := extraIncident (s.map h)
    (get (u:=incident S τ i j) List.mem_cons_self) (extra _ b)
  have r := extraFixed (s.eq.push (Switch.fixed S τ i j))
    (get (u:=Switch.fixed S τ i j) List.mem_cons_self) (extra _ b)
  exact pad (Switch.split a (of_decide_eq_true rfl) l r) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTranspose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationCondition
section



/-! # Functionality of the two concrete permutation graphs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

open Q5Bounds.Choice.SetForcing.Term (rowF)

private abbrev matchesRow (G T x y : Fin n) :=
  ex (ex (ex (ex (ex (ex (rowMatch (up6 G) (up6 T) (up6 x) (up6 y) 5 4 3 2 1 0))))))

private theorem matchesDepth (G T x y : Fin n) : depth (matchesRow G T x y) = 66 := by
  simp only [matchesRow,depth_ex,rowMatchDepth]

theorem isRowDepth (x : Fin n) : depth (isRow x) = 43 := by
  simp only [isRow,depth_ex,rowDepth]

theorem rowImpl {τ i : Fin n} (p : Pf Γ (rowF v τ i y a) 24) : Pf Γ (isRow v) 72 := by
  unfold isRow
  apply Deriv.exI τ (d:=60) _ (by simp only [price,depth_ex,rowDepth]; decide)
  rw [Line.rename_ex]
  apply Deriv.exI i (d:=48) _ (by simp only [price,depth_ex,depth_rename,rowDepth]; decide)
  rw [Line.rename_ex,Line.rename_ex]
  apply Deriv.exI y (d:=36) _ (by simp only [price,depth_ex,depth_rename,rowDepth]; decide)
  rw [Line.rename_ex,Line.rename_ex,Line.rename_ex]
  apply Deriv.exI a (d:=24) _ (by simp only [price,depth_ex,depth_rename,rowDepth]; decide)
  exact p

private theorem seenRow (h : Pf Γ (matchesRow G T x y) 0) :
    Pf Γ (isRow x) 1024 := by
  refine pad (openSix h (by rw [rowMatchDepth]; decide)
    (Q:=isRow x) (by rw [isRowDepth]; decide) (e:=72) ?_) (by decide)
  intro Δ i p
  have k : price (rowMatch (up6 G) (up6 T) (up6 x) (up6 y) 5 4 3 2 1 0) ≤ K := by
    rw [price,rowMatchDepth]; decide
  exact rowImpl (p.left k)

theorem conditionDeterminate (E : EqEnv Γ) (ext : Ext Γ) (D : Determines Γ .condition T) :
    Determinate Γ .condition G T := by
  intro m Δ f i x y z L l r
  let P := matchesRow (f G) (f T) x y
  let Q := matchesRow (f G) (f T) x z
  refine pad (branch (E.map i) (P:=P) (Q:=Q) (R:=isRow x) (x:=x) (d:=2^200+55000)
    ((matchesDepth ..).le.trans (by decide)) ((matchesDepth ..).le.trans (by decide))
    (by rw [isRowDepth]; decide) l r
    (seenRow (G:=f G) (T:=f T) (y:=y) (get List.mem_cons_self))
    (seenRow (G:=f G) (T:=f T) (y:=z) (get List.mem_cons_self)) ?_) (by decide)
  let Θ := Q :: P :: Δ
  have j := comp (plusHyp Δ P) (plusHyp (P :: Δ) Q)
  have a : Pf Θ P 0 := get (.tail _ List.mem_cons_self)
  have b : Pf Θ Q 0 := get List.mem_cons_self
  refine pad (openSix (Q:=.eq y z) a (e:=2^200+54500) (by rw [rowMatchDepth]; decide)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Ξ k left
  have b' : Pf Ξ (matchesRow (up6 (f G)) (up6 (f T)) (up6 x) (up6 z)) 0 := carry k b
  refine pad (openSix (Q:=.eq (up6 y) (up6 z)) b' (e:=2^200+54000)
    (by rw [rowMatchDepth]; decide) (of_decide_eq_true rfl) ?_) (by decide)
  intro Λ u right
  have v := comp j (comp k u)
  have w := comp i v
  have s := carry v L
  rw [renLayer] at s
  exact agreeRows (E.map w) (ext.map w) (D.map w) s
    (w:=up6 (up6 y)) (w':=up6 (up6 z))
    (τ:=11) (i:=10) (y:=9) (a:=8) (j:=7) (b:=6)
    (τ':=5) (i':=4) (y':=3) (a':=2) (j':=1) (b':=0) (carry u left) right

theorem Swaps.determines (s : Swaps Γ T) : Determines Γ .condition T := by
  intro m Δ f i τ a b c
  exact (s.map i).unique (τ:=τ) (i:=a) (j:=b) (k:=c)

/-- Functionality of the condition graph, given just the matching
laws of its input table and the two registered ground laws. -/
theorem functionalCondition (s : Swaps Γ T) (ext : Ext Γ)
    (law : Order.closed n uniqueAx ∈ Γ) (h : Pf Γ (graph .condition G M T) 0) :
    Pf Γ (functional G) (2^205) :=
  functionalIf s.eq ext law h (conditionDeterminate s.eq ext s.determines)

/-- First the condition graph, then the name graph using that condition graph. -/
theorem functionalBoth {F : Fin n} (s : Swaps Γ T) (ext : Ext Γ)
    (law : Order.closed n uniqueAx ∈ Γ) (h : Pf Γ (graph .condition F M T) 0)
    (a : Pf Γ (graph .name G M F) 0) :
    Pf Γ (functional F) (2^205) ∧ Pf Γ (functional G) (2^205+3) := by
  have l := functionalCondition s ext law h
  exact ⟨l,functionalName s.eq ext law a l⟩
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationCondition

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseBranch
section



/-! # Reversal of fixed alternatives and singleton labels -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Reverse
open Order.Compose (Hit Goal done)
def same (A : HF.Formula 1) (x y : Fin n) := unchanged (rename (fun _ => x) A) x y

private theorem sameDepth {A : HF.Formula 1} (h : depth A ≤ 100) (x y : Fin n) :
    depth (same A x y) ≤ 200 := by simp only [same,unchanged,depth_and,depth,depth_rename]; omega

private theorem sameReverse (E : EqEnv Γ) (A : HF.Formula 1) (s : depth A ≤ 100)
    (p : Pf Γ (same A x y) 0) : Pf Γ (same A y x) 13000 := by
  have i := p.left (Order.fits ((sameDepth s x y).trans (by decide)))
  have ai := pad i (show _ ≤ 29 by decide)
  have b := changeTwo E (same A (0:Fin 2) 1) ((sameDepth s ..).trans (by decide))
    Fin.elim0 ai (E.symm i) (e:=0)
  simp only [same,unchanged,Line.rename_and,rename,Line.rename_comp] at b
  exact pad (b p) (by decide)

theorem reverseBranch (E : EqEnv Γ) (A : HF.Formula 1) (s : depth A ≤ 100)
    (l : depth (orF P (same A x y)) ≤ 430) (r : depth (orF Q (same A y x)) ≤ 430)
    (h : Pf Γ (orF P (same A x y)) d) (a : Pf (P :: Γ) Q e) :
    Pf Γ (orF Q (same A y x)) (max d (max (e+16) 13002)+20) :=
  Decide.Graph.casesOr ⟨h,l⟩ r (Switch.left a r)
    (Switch.right (sameReverse (E.push _) A s (get List.mem_cons_self)) r)

private theorem reverseTagged (s : Pf Γ (symmetric T) 0) (l : Pf Γ (tagged T x y p q) 0) :
    Pf Γ (taggedAt T y x) 200 := by
  have a := Hit.mk l ((tagDepth ..).le.trans (by decide))
  have u : Pf Γ (reverseAt T p) 2 := (s.allE p).enlarge (of_decide_eq_true rfl) le_rfl
  have k := reverseUse u a.right.right.pf
  have g : Goal Γ (taggedAt T y x) 123 := by
    unfold taggedAt
    apply Goal.witness q
    rw [Line.rename_ex]
    apply Goal.witness p
    exact (done a.right.left.pf).leftRight ((done a.left.pf).leftRight (done k))
  exact pad (g ((tagAtDepth ..).le.trans (by decide))) (by decide)

theorem reverseLabel (E : EqEnv Γ) (s : Pf Γ (symmetric T) 0)
    (h : Pf Γ (label T x y) 72) : Pf Γ (label T y x) 14000 := by
  let A : HF.Formula 1 := ex (doubleton 0 0 1)
  refine pad (reverseBranch (P:=taggedAt T x y) (Q:=taggedAt T y x) (x:=x) (y:=y)
    E A (of_decide_eq_true rfl) ((labelDepth T x y).le.trans (by decide))
    ((labelDepth T y x).le.trans (by decide)) h (e:=300) ?_) (by decide)
  have u : Pf (taggedAt T x y :: Γ) (taggedAt T x y) 0 := get List.mem_cons_self
  apply pad (openPair (Q:=taggedAt T y x) u (by rw [tagDepth]; decide)
    (by rw [tagAtDepth]; decide) (e:=200) ?_) (by decide)
  intro Δ i p
  exact reverseTagged (T:=T.succ.succ) (x:=x.succ.succ) (y:=y.succ.succ)
    (p:=1) (q:=0) (carry i (extra _ s)) p
end Reverse
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseBranch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseName
section


/-! # A symmetric condition graph gives a symmetric name graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Reverse
open Order.Compose (Hit Goal done)

private abbrev positive (G T x y : Fin n) :=
  ex (ex (ex (ex (nameMatch (up4 G) (up4 T) (up4 x) (up4 y) 3 2 1 0))))

private theorem positiveDepth (G T x y : Fin n) : depth (positive G T x y) = 59 := by
  simp only [positive,depth_ex,depNameMatch]

private theorem switchPositive (E : EqEnv Γ) (s : Pf Γ (symmetric T) 0)
    (L : Pf Γ (layer 4 G x) 1024)
    (l : Pf Γ (nameMatch G T x y u p a b) 0) :
    Pf Γ (positive G T y x) 14120 := by
  have h := Hit.mk l ((depNameMatch ..).le.trans (by decide))
  have r := (descendParts (a:=2) (d:=0) (by decide) E L (pad h.left.pf (by decide))).1
  have k := reverseUse (takeReverse (i:=1) (by decide) r) h.right.right.left.pf
  have t := reverseLabel E s h.right.right.right.pf
  have g : Goal Γ (positive G T y x) 14120 := by
    unfold positive
    apply Goal.witness a
    rw [Line.rename_ex]
    apply Goal.witness b
    rw [Line.rename_ex,Line.rename_ex]
    apply Goal.witness u
    rw [Line.rename_ex,Line.rename_ex,Line.rename_ex]
    apply Goal.witness p
    exact (done h.right.left.pf).leftRight ((done h.left.pf).leftRight
      ((done k).leftRight (done t)))
  exact g ((positiveDepth ..).le.trans (by decide))

/-- The recursive name component uses only the hypothesis at a strict
descendant. The label uses symmetry of the previously chosen graph. -/
theorem nameCase (E : EqEnv Γ) (s : Pf Γ (symmetric T) 0) : Member Γ .name G T := by
  intro m Δ f i x y L h
  let A : HF.Formula 1 := ex (ex (ordered 1 0 2))
  let P := positive (f G) (f T) x y
  let Q := positive (f G) (f T) y x
  refine pad (reverseBranch (P:=P) (Q:=Q) (x:=x) (y:=y) (E.map i) A
    (of_decide_eq_true rfl) ((depMember .name (f G) (f T) x y).trans (by decide))
    ((depMember .name (f G) (f T) y x).trans (by decide)) h (e:=14312) ?_) (by decide)
  have l : Pf (P :: Δ) P 0 := get List.mem_cons_self
  refine openFour (Q:=Q) l (e:=14120) (by rw [depNameMatch]; decide)
    (by unfold Q; rw [positiveDepth]; decide) ?_
  intro Θ j p
  have k := comp (plusHyp Δ P) j
  have ld := carry k L
  rw [renLayer] at ld
  exact switchPositive (E.map (comp i k)) (T:=up4 (f T)) (carry (comp i k) s) ld
    (y:=up4 y) (u:=3) (p:=2) (a:=1) (b:=0) p

/-- Cutting the condition graph's symmetry proof into the deduction
keeps its height out of the recursive induction step. -/
theorem nameGraph (E : EqEnv Γ) (h : Pf Γ (graph .name G M T) 0)
    (law : Order.closed n reverseAx ∈ Γ)
    (a : Decide.CheckRank.Frame Γ b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (ex (empty 0)) 512) (s : Pf Γ (symmetric T) d) :
    Pf Γ (symmetric G) (max d (2^220+83)+3) := by
  have i := plusHyp Γ (symmetric T)
  exact cite s (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (symmetricIf (E.map i) (extra _ h) (nameCase (E.map i) (get List.mem_cons_self))
      (.tail _ law) (a.map i) (.tail _ pair) (extra _ e))
end Reverse
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseName
