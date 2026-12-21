import Hub.CodeSetBlock
import Hub.CodePreparedScreen
import Hub.CodeEquationForward
import Hub.CodeOwnerNames
import Hub.CodeSetOrderPairs
import Hub.CodeForceCongruence
import Hub.CodeChainActive
import Hub.CodePreparedDeny
import Hub.GraphRank
import Hub.RejectPath
import Hub.CodeSetChild
import Hub.CodeGroundUniversal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetExtractInput
section



/-! # Introducing the actual input name and the original condition -/
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename three_map)
open GraphKit (depth depth_ex depth_rename depth_and)
open private CodeInduction.Line.rename_comp CodeInduction.Line.rename_and
  CodeInduction.Line.rename_ex from Hub.ClassCost

variable {n r k d : Nat}

private theorem witness {p : HF.Formula (n+1)} {Γ : List (HF.Formula r)}
    (σ : Fin n → Fin r) (i : Fin r)
    (a : Deriv Γ (rename (Fin.cases i σ) p) k d) (h : price (ex p) ≤ k) :
    Deriv Γ (rename σ (ex p)) k (d+12) := by
  rw [CodeInduction.Line.rename_ex]
  apply Deriv.exI i
  · rw [CodeInduction.Line.rename_comp,
      show atSlot i ∘ Fin.cases 0 (Fin.succ ∘ σ) = Fin.cases i σ
        from funext (Fin.cases rfl fun _ => rfl)]
    exact a
  · simpa only [price,depth_ex,depth_rename] using h

variable {Δ : List (HF.Formula 12)}

private theorem assemble {a b c f : HF.Formula 12}
    (da : Deriv Δ a 0 0) (db : Deriv Δ b (2^256) 48)
    (dc : Deriv Δ c (2^256) 72) (df : Deriv Δ f 0 0)
    (room : depth (andF a (andF b (andF c f))) ≤ 2^253) :
    Deriv Δ (andF a (andF b (andF c f))) (2^256) 144 := by
  simp only [depth_and] at room
  have s := dc.andI (df.enlarge (Nat.zero_le _) le_rfl)
    (by simp only [price,depth_and]; omega)
  have t := db.andI s (by simp only [price,depth_and]; omega)
  exact (da.enlarge (Nat.zero_le _) le_rfl).andI t (by simp only [price,depth_and]; omega)

private theorem mapMem (σ : Fin n → Fin r) (i j : Fin n) :
    rename σ (.mem i j) = .mem (σ i) (σ j) := rfl

end Q5Bounds.Frontend.SetProof.Search
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetExtractInput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeExtractPack
section



/-! # Repacking two decided numbers with the original check name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Site Pf K T named tr checkAt pad)
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open private Line.rename_comp Line.rename_and Line.rename_number
  from Hub.ClassCost


variable {n r d e : Nat} {Γ : List (HF.Formula n)} {u : HF.Formula 3}

def destination (σ : Fin 4 → Fin n) : Site n := ⟨σ 0,σ 1,σ 2⟩

private def Paid (Γ : List (HF.Formula n)) (v : HF.Formula n) (d : Nat) :=
  price v ≤ K → Pf Γ v d

private theorem offer {v : HF.Formula n} (h : Pf Γ v d) : Paid Γ v d :=
  fun _ => h

private theorem join {v z : HF.Formula n} (a : Paid Γ v d) (b : Paid Γ z e) :
    Paid Γ (andF v z) (max d e+24) := by
  intro room
  have sub : price v ≤ K ∧ price z ≤ K := by
    simp only [price,depth_and] at room ⊢
    omega
  exact (a sub.1).andI (b sub.2) room

private theorem put {σ : Fin r → Fin n} {v : HF.Formula (r+1)}
    (x : Fin n) (h : Paid Γ (rename (Fin.cases x σ) v) d) :
    Paid Γ (rename σ (ex v)) (d+12) := by
  intro room
  rw [price,depth_rename] at room
  apply witness σ x _ room
  apply h
  rw [depth_ex] at room
  rw [price,depth_rename]
  omega

private theorem putNumber {σ : Fin r → Fin n} {v : HF.Formula (r+1)} {x : Fin n}
    (a : Pf Γ (number x) T) (h : Paid Γ (rename (Fin.cases x σ) v) d) :
    Paid Γ (rename σ (someNat v)) (max T d+24+12) := by
  apply put x
  rw [Line.rename_and,Line.rename_number]
  exact join (offer a) h

private def testSlots : Fin 7 → Fin 10 :=
  Fin.cases 0 (Fin.cases 6 (Fin.cases 7 (Fin.cases 8 (three 1 2 3))))

private theorem written (σ : Fin 4 → Fin n) (a b x y z t : Fin n) (u : HF.Formula 3) :
    rename (Fin.cases t (Fin.cases x (Fin.cases y (Fin.cases z
      (Fin.cases a (Fin.cases b σ)))))) (rename testSlots (Restricted.test atomic u)) =
      tr (destination σ) t (three x y z) u := by
  rw [Line.rename_comp,Restricted.test,Line.Ground.renameTranslate]
  have slots : (Fin.cases t (Fin.cases x (Fin.cases y (Fin.cases z
      (Fin.cases a (Fin.cases b σ))))) ∘ testSlots) ∘ Restricted.slots = three x y z := by
    funext i
    repeat' first | rfl | exact Fin.elim0 i |
      refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i
  rw [slots]
  rfl

private theorem memAt (σ : Fin r → Fin n) (i j : Fin r) :
    rename σ (.mem i j) = .mem (σ i) (σ j) := rfl

/-- Slots a,b are the bound and candidate. The input lives at σ 3. -/
theorem repack {σ : Fin 4 → Fin n} {a b x y z t : Fin n} (small : depth u ≤ 2^250)
    (na : Pf Γ (number a) T) (nb : Pf Γ (number b) T)
    (cx : Pf Γ (checkAt x a) T) (cy : Pf Γ (checkAt y b) T)
    (cz : Pf Γ (checkAt z (σ 3)) T)
    (nx : Pf Γ (named (destination σ) x) T) (ny : Pf Γ (named (destination σ) y) T)
    (nz : Pf Γ (named (destination σ) z) T)
    (vt : Pf Γ (Force.valid (destination σ) t) T)
    (h : Pf Γ (tr (destination σ) t (three x y z) u) (2^252)) :
    Pf Γ (rename σ (bothNat (checked u))) (2^252+288) := by
  have cost : price (rename σ (bothNat (checked u))) ≤ K := by
    have cap := checkedPrice small
    rw [price,depth_rename]
    unfold price at cap
    unfold K
    omega
  have out : Paid Γ (rename σ (bothNat (checked u))) (2^252+288) := by
    unfold bothNat
    refine putNumber (d:=2^252+252) nb (putNumber (d:=2^252+216) na ?_)
    unfold checked
    refine put (d:=2^252+204) z (put (d:=2^252+192) y
      (put (d:=2^252+180) x (put (d:=2^252+168) t ?_)))
    simp only [Line.rename_and]
    have test := written σ a b x y z t u
    unfold testSlots at test
    rw [test]
    simp only [Line.rename_comp,SetArithmetic.three_map,memAt]
    exact join (offer vt) (join (offer cx) (join (offer cy) (join (offer cz)
      (join (offer nx) (join (offer ny) (join (offer nz) (offer h)))))))
  exact out cost

end Q5Bounds.Frontend.SetProof.Search
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeExtractPack

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeExtractReturn
section








/-! # The return deduction with a single local law for numerical witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open Force (Site Pf K T named tr checkAt pad carry)
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open private Line.rename_comp Line.rename_number
  from Hub.ClassCost
open private reflectNumbers from Hub.CodePreparedScreen

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x a : Fin n} {u : HF.Formula 3} {Ω : List (HF.Formula 1)}

private theorem checkMap (i : Force.extend f Γ Δ) (h : Pf Γ (checkAt x a) d) :
    Pf Δ (checkAt (f x) (f a)) d := by
  have t := carry i h
  rw [checkAt,Line.rename_comp,SetArithmetic.three_map] at t
  exact t

def returnSite : Site 12 := destination orderSlots

private def inputName : Fin 1 → Fin 12 := fun _ => 4

private theorem asTest (u : HF.Formula 3) :
    forced u = tr returnSite 0 inputName (bothNat u) := by
  rw [forced,Restricted.test,Line.Ground.renameTranslate]
  have slots : Atomic.five (0 : Fin 12) 1 2 3 4 ∘ Restricted.slots = inputName :=
    funext (Fin.cases rfl fun j => j.elim0)
  rw [slots]
  rfl

private theorem firstNames {w : Site n} {z : Fin n}
    (h : Pf Γ (named w z) T) : ∀ i : Fin 1, Pf Γ (named w ((fun _ => z) i)) (T+64) :=
  fun _ => pad h (by omega)

theorem packageRoom (σ : Fin 4 → Fin n) (small : depth u ≤ 2^244) :
    price (rename σ (bothNat (checked u))) + 64 ≤ K := by
  have cap := checkedPrice (small.trans (by decide : 2^244 ≤ 2^250))
  rw [price,depth_rename]
  unfold price at cap
  unfold K
  omega

private theorem finishNames {w : Site n} {τ : Fin 2 → Fin n}
    (h : Pf Γ (named w (τ 0)) T) (g : Pf Γ (named w (τ 1)) T) :
    ∀ i : Fin 2, Pf Γ (named w (τ i)) (T+64) := by
  intro i
  exact Fin.cases (pad h (by omega)) (Fin.cases (pad g (by omega)) fun k => k.elim0) i

theorem decideLast {σ : Fin 4 → Fin n} {τ : Fin 2 → Fin n} {b q : Fin n}
    (o : Force.Preorder Γ (destination σ)) (laws : Force.Laws Γ (destination σ))
    (eqs : Force.Congruence Γ (destination σ)) (dec : Force.Decisions Γ (destination σ))
    (small : depth u ≤ 2^244) (nb : Pf Γ (number b) T)
    (cy : Pf Γ (checkAt (τ 0) b) T) (cz : Pf Γ (checkAt (τ 1) (σ 3)) T)
    (ny : Pf Γ (named (destination σ) (τ 0)) T) (nz : Pf Γ (named (destination σ) (τ 1)) T)
    (v : Pf Γ (Force.valid (destination σ) q) T)
    (answer : Pf Γ (tr (destination σ) q τ (@someNat 2 u)) (2^252)) :
    Pf Γ (rename σ (bothNat (checked u))) (2^252+544) := by
  refine pad (d:=max (max (2^252) (2^252+288)) (2^248) + 256) ?_ (by decide)
  have step := Force.decideSomeNat (n:=n) (r:=2) (u:=u) (e:=2^252) (d:=2^252+288)
    (w:=destination σ) (p:=q) (Γ:=Γ) (goal:=rename σ (bothNat (checked u)))
    (σ:=τ) o laws eqs dec v (finishNames (τ:=τ) ny nz)
    (small.trans (by decide)) (packageRoom σ small) answer
  apply step
  intro l Λ g j a x t na cx nx vt hit
  have shift : (Fin.cases x (g ∘ τ) : Fin 3 → Fin l) =
      three x (g (τ 0)) (g (τ 1)) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun b => b.elim0))) i
  rw [shift] at hit
  have nb' := carry j nb
  rw [Line.rename_number] at nb'
  have cy' := checkMap j cy
  have cz' := checkMap j cz
  have ny' := carry j ny
  have nz' := carry j nz
  rw [Line.rename_comp]
  exact repack (σ:=g ∘ σ) (a:=a) (b:=g b) (x:=x) (y:=g (τ 0)) (z:=g (τ 1)) (t:=t)
    (small.trans (by decide)) na nb' cx cy' cz' nx ny' nz' vt hit

-- Keep the translated matrix opaque when comparing two slot maps.
attribute [local irreducible] Force.tr

private theorem destinationMap (f : Fin 12 → Fin n) :
    returnSite.map f = destination (f ∘ orderSlots) := rfl

private theorem applyLast {f : Fin 12 → Fin n} {y q b : Fin n}
    (o : Force.Preorder Γ (returnSite.map f)) (laws : Force.Laws Γ (returnSite.map f))
    (eqs : Force.Congruence Γ (returnSite.map f)) (dec : Force.Decisions Γ (returnSite.map f))
    (small : depth u ≤ 2^41) (nb : Pf Γ (number b) T)
    (cy : Pf Γ (checkAt y b) T) (cz : Pf Γ (checkAt (f 4) (f 11)) T)
    (ny : Pf Γ (named (returnSite.map f) y) T) (nz : Pf Γ (named (returnSite.map f) (f 4)) T)
    (v : Pf Γ (Force.valid (returnSite.map f) q) T)
    (answer : Pf Γ (tr (returnSite.map f) q (Fin.cases y (f ∘ inputName)) (@someNat 2 u)) (2^252)) :
    Pf Γ (rename f (rename orderSlots (bothNat (checked u)))) (2^252+544) := by
  rw [Line.rename_comp]
  rw [destinationMap] at o laws eqs dec ny nz v answer
  generalize he : (Fin.cases y (f ∘ inputName) : Fin 2 → Fin n) = τ at answer
  have h0 : y = τ 0 := by rw [← he]; rfl
  have h1 : f 4 = τ 1 := by rw [← he]; rfl
  have h3 : f 11 = (f ∘ orderSlots) 3 := rfl
  rw [h0] at cy ny
  rw [h1] at cz nz
  rw [h3] at cz
  exact decideLast (Γ:=Γ) (u:=u) (σ:=f ∘ orderSlots) (τ:=τ) (b:=b) (q:=q) o laws eqs dec
    (small.trans (by decide)) nb cy cz ny nz v answer

/-- Two decisions preserve the checked input and the first decided name. -/
theorem decideTwice {Γ : List (HF.Formula 12)} (inc : ∀ v ∈ context Ω, v ∈ Γ)
    (o : Force.Preorder Γ returnSite)
    (laws : Force.Laws Γ returnSite)
    (eqs : Force.Congruence Γ returnSite)
    (dec : Force.Decisions Γ returnSite)
    (small : depth u ≤ 2^41) (h : Deriv (context Ω) (forced u) 0 0) :
    Pf Γ (rename orderSlots (bothNat (checked u))) (2^252+800) := by
  obtain ⟨_,c,live⟩ := data Ω
  have initial : Pf Γ (Force.valid returnSite 0) T :=
    ((valid Ω).weaken inc).enlarge (by decide) (by decide)
  have z : Pf Γ (named returnSite 4) T := pad (live.weaken inc) (by decide)
  have inputCheck : Pf Γ (checkAt 4 11) T := pad (c.weaken inc) (by decide)
  have bound : depth (someNat u) ≤ 2^244 := by
    have := stepDepth u
    omega
  have cheap := packageRoom orderSlots (small.trans (by decide))
  rw [asTest] at h
  have start : Pf Γ (tr returnSite 0 inputName (@someNat 1 (@someNat 2 u))) 0 :=
    (h.weaken inc).enlarge (Nat.zero_le K) le_rfl
  refine pad (d:=max (max 0 (2^252+544)) (2^248) + 256) ?_ (by decide)
  have step := Force.decideSomeNat (r:=1) (n:=12) (u:=@someNat 2 u) (σ:=inputName)
    (w:=returnSite) (p:=0) (Γ:=Γ) (goal:=rename orderSlots (bothNat (checked u)))
    (d:=2^252+544) (e:=0) o laws eqs dec initial (firstNames z) bound cheap start
  apply step
  intro m Δ f i b y q nb cy ny v first
  have input' := checkMap i inputCheck
  have old := carry i z
  exact applyLast (Γ:=Δ) (u:=u) (f:=f) (b:=b) (q:=q) (y:=y)
    (o.map i) (laws.map i) (eqs.map i) (dec.map i) small nb cy input' ny old v first

private theorem outputAux {Γ : List (HF.Formula 12)} (inc : ∀ v ∈ context Ω, v ∈ Γ)
    (o : Force.Preorder Γ returnSite) (laws : Force.Laws Γ returnSite)
    (eqs : Force.Congruence Γ returnSite) (dec : Force.Decisions Γ returnSite)
    (reflect : reflectF MatrixEval.check ∈ Ω) :
    Pf Γ outputF (2^252+1067) := by
  have src := decideTwice inc o laws eqs dec matrixDepth (positive Ω)
  have b := threeAt (p:=reflectBody (matrix MatrixEval.check)) reflect
    (reflectDepth matrixBound)
  have law := (reflectNumbers b (data Ω).1 (numeric Ω)).weaken inc
  exact atInput (law.enlarge le_rfl (by decide : 76 ≤ 2^252+800)) src
    (checkedPrice matrixBound) (matrixPrice matrixBound)

/-- Both ground witnesses use the same one-name decision law. -/
theorem outputFromDecisions (o : Force.Preorder (context Ω) returnSite)
    (laws : Force.Laws (context Ω) returnSite)
    (eqs : Force.Congruence (context Ω) returnSite)
    (dec : Force.Decisions (context Ω) returnSite)
    (reflect : reflectF MatrixEval.check ∈ Ω) :
    Deriv (returning ++ raised Ω) outputF (2^256) (2^254) :=
  pad (outputAux (fun _ i => i) o laws eqs dec reflect) (by decide)

/-- The order formula is a projection of the actual return hypotheses.
The four forcing laws use that projection as an additional hypothesis. -/
theorem outputAtSite (o : Force.Preorder (Prepare.site :: context Ω) returnSite)
    (laws : Force.Laws (Prepare.site :: context Ω) returnSite)
    (eqs : Force.Congruence (Prepare.site :: context Ω) returnSite)
    (dec : Force.Decisions (Prepare.site :: context Ω) returnSite)
    (reflect : reflectF MatrixEval.check ∈ Ω) :
    Deriv (returning ++ raised Ω) outputF (2^256) (2^254) := by
  have inc : ∀ v ∈ context Ω, v ∈ Prepare.site :: context Ω :=
    fun _ i => .tail _ i
  have a := outputAux inc o laws eqs dec reflect
  have site : Pf (context Ω) Prepare.site 24 := (data Ω).1
  exact pad (a.inlineProof site) (by decide)

end Q5Bounds.Frontend.SetProof.Search
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeExtractReturn

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePreparedReject
section




/-! # Reflecting a rejection on a fresh stronger condition -/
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

open Search (destination someNat bothNat checked matrix)
open private Line.rename_number Line.rename_and from Hub.ClassCost

open private Search.moveBoth Search.movePoint Search.underTwo
  from Hub.CodePreparedScreen
open private Search.bindAt from Hub.CodePreparedScreen
open private Search.mapImp from Hub.CodePreparedScreen

variable {n : Nat} {Γ : List (HF.Formula n)} {σ : Fin 4 → Fin n}
    {x p : Fin n} {u : HF.Formula 3}

attribute [local irreducible] Force.tr

private theorem second {y b : Fin n}
    (o : Force.Preorder Γ (destination σ)) (l : Laws Γ (destination σ))
    (e : Congruence Γ (destination σ)) (a : Decisions Γ (destination σ))
    (small : depth u ≤ 2^244) (nb : Pf Γ (number b) T)
    (cy : Pf Γ (checkAt y b) T) (cx : Pf Γ (checkAt x (σ 3)) T)
    (ny : Pf Γ (named (destination σ) y) T) (nx : Pf Γ (named (destination σ) x) T)
    (v : Pf Γ (valid (destination σ) p) T)
    (h : Pf Γ (tr (destination σ) p (Fin.cases y (fun _ => x)) (@someNat 2 u)) (2^252)) :
    Pf Γ (rename σ (bothNat (checked u))) (2^252+544) := by
  generalize he : (Fin.cases y (fun _ => x) : Fin 2 → Fin n) = τ at h
  have h0 : y = τ 0 := by rw [← he]; rfl
  have h1 : x = τ 1 := by rw [← he]; rfl
  rw [h0] at cy ny
  rw [h1] at cx nx
  exact Search.decideLast (Γ:=Γ) (u:=u) (σ:=σ) (τ:=τ) (b:=b) (q:=p)
    o l e a small nb cy cx ny nx v h

private theorem decidePair
    (o : Force.Preorder Γ (destination σ)) (l : Laws Γ (destination σ))
    (e : Congruence Γ (destination σ)) (a : Decisions Γ (destination σ))
    (sa : depth (someNat u) ≤ 2^244) (sb : depth u ≤ 2^244)
    (v : Pf Γ (valid (destination σ) p) T)
    (xname : Pf Γ (named (destination σ) x) T) (cx : Pf Γ (checkAt x (σ 3)) T)
    (h : Pf Γ (tr (destination σ) p (fun _ => x) (bothNat u)) T) :
    Pf Γ (rename σ (bothNat (checked u))) (2^252+800) := by
  refine pad (d:=max (max T (2^252+544)) (2^248) + 256) ?_ (by decide)
  have step := decideSomeNat (r:=1) (n:=n) (u:=@someNat 2 u) (σ:=fun _ => x)
    (w:=destination σ) (p:=p) (Γ:=Γ) (goal:=rename σ (bothNat (checked u)))
    (d:=2^252+544) (e:=T) o l e a v (Search.firstNames xname) sa (Search.packageRoom σ sb) h
  apply step
  intro m Δ f i b y q nb cy ny valid hit
  rw [Line.rename_comp]
  exact second (Γ:=Δ) (u:=u) (σ:=f ∘ σ) (b:=b) (p:=q) (y:=y) (x:=f x)
    (o.map i) (l.map i) (e.map i) (a.map i) sb nb cy (Search.checkMap i cx)
    ny (carry i xname) valid hit

private theorem atThree {a : HF.Formula 4}
    (sm : depth a ≤ 2^253)
    (h : Pf Γ (rename (fun _ => σ 3) (.all (.all (.all a)))) T) :
    Pf Γ (rename σ a) (T+6) := by
  have e : Fin.cases (σ 0) (Fin.cases (σ 1) (Fin.cases (σ 2) (fun _ => σ 3))) = σ := by
    funext j
    repeat' first | rfl | exact Fin.elim0 j | refine Fin.cases ?_ ?_ j <;> clear j <;> try intro j
  have t := Search.bindAt (Search.bindAt (Search.bindAt h (σ 2)) (σ 1)) (σ 0)
  rw [e] at t
  exact t.enlarge (by simp only [price,depth,K]; omega) le_rfl

private theorem testPoint
    (o : Pf Γ (siteAt (destination σ)) T) (z : Pf Γ (number (σ 3)) T)
    (h : Pf Γ (rename σ (Search.reflectBody u)) (T+6)) :
    Pf Γ (rename σ (Search.pointwise (checked u) (rename (three 0 1 5) u))) (2^252+800) := by
  simp only [Search.reflectBody,Search.mapImp,Line.rename_comp,Line.rename_number,
    SetArithmetic.three_map] at h
  exact pad (ap (ap h o) z) (by decide)

private theorem moveRight (σ : Fin 4 → Fin n) (u : HF.Formula 3) :
    rename σ (bothNat (rename (three 0 1 5) u)) = rename (fun _ => σ 3) (bothNat u) := by
  rw [Search.moveBoth,Line.rename_comp,Search.moveBoth]
  apply congrArg bothNat
  apply congrArg (fun ρ => rename ρ u)
  funext i
  repeat' first | rfl | exact Fin.elim0 i | refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i

private theorem reflect
    (sm : depth u ≤ 2^250)
    (law : Pf Γ (rename σ (Search.pointwise (checked u) (rename (three 0 1 5) u))) (2^252+800))
    (src : Pf Γ (rename σ (bothNat (checked u))) (2^252+800)) :
    Pf Γ (rename (fun _ => σ 3) (bothNat u)) (2^252+1067) := by
  rw [← moveRight σ]
  rw [Search.moveBoth] at src ⊢
  rw [Search.movePoint] at law
  apply Search.mapBoth law src
  · rw [← Search.moveBoth,price,depth_rename]
    exact Search.checkedPrice sm
  · rw [← Search.moveBoth,moveRight,price,depth_rename]
    exact Search.matrixPrice sm

/-- The two witness decisions are local. The pointwise rejection
implication is used only after both arguments have been decided. -/
theorem returnAt {w : Site n} {z : Fin n}
    (o : Force.Preorder Γ w) (L : Foundation.Data Γ w) (a : Decisions Γ w)
    (site : Pf Γ (siteAt w) T) (nz : Pf Γ (number z) T)
    (v : Pf Γ (valid w p) T) (nx : Pf Γ (named w x) T) (cx : Pf Γ (checkAt x z) T)
    (r : Pf Γ (rename (fun _ => z) (Search.reflectF MatrixEval.reject)) T)
    (h : Pf Γ (tr w p (fun _ => x) (Line.searchF MatrixEval.reject)) T) :
    Pf Γ (rename (fun _ => z) (Line.searchF MatrixEval.reject)) (2^252+4000) := by
  let args : Fin 4 → Fin n :=
    Fin.cases w.carrier (Fin.cases w.order (Fin.cases w.names (fun _ => z)))
  have sa := (Nat.le_add_right _ 2048).trans RejectSize.first
  have sb := (Nat.le_add_right _ 2048).trans RejectSize.last
  rw [RejectSize.searchEq] at h ⊢
  have src := decidePair (σ:=args) (x:=x) (p:=p) o L.order L.congruence a sa sb v nx cx h
  have sm : depth (matrix MatrixEval.reject) ≤ 2^250 := sb.trans (by decide)
  have law := atThree (σ:=args) (Search.reflectDepth sm) r
  exact pad (reflect (σ:=args) sm (testPoint (σ:=args) site nz law) src) (by decide)

open private point fiveFields from Hub.CodeEquationForward
open private bearingSize from Hub.CodeForceCongruence

private theorem numericInput {z : Fin n}
    (a : Pf Γ (rename (fun _ => z) Line.acceptable) 0) : Pf Γ (number z) T := by
  have sm := Line.acceptable_depth245
  have room : price (rename (fun _ => z) Line.acceptable) ≤ K := by
    rw [price,depth_rename]
    unfold K
    omega
  rw [Line.acceptable,Line.rename_and] at a room
  have h := a.left room
  rw [Line.rename_number] at h
  exact pad h (by decide)

private theorem back {w : Site n} {z : Fin n}
    (o : Force.Preorder Γ w) (L : Foundation.Data Γ w) (a : Decisions Γ w)
    (site : Pf Γ (siteAt w) T) (nz : Pf Γ (number z) T)
    (nx : Pf Γ (named w x) T) (cx : Pf Γ (checkAt x z) T)
    (r : Pf Γ (rename (fun _ => z) (Search.reflectF MatrixEval.reject)) T) :
    Pf (denialScope Γ w p x) (rename (fun _ => z.succ)
      (Line.searchF MatrixEval.reject)) (2^252+4000) := by
  have i := intoBelow Γ w p (fun _ => x) (Line.searchF MatrixEval.reject)
  have q := topValid Γ w p (fun _ => x) (Line.searchF MatrixEval.reject)
  have hit := topForced Γ w p (fun _ => x) (Line.searchF MatrixEval.reject)
  have ord := carry i site
  rw [siteAt,Line.rename_comp,SetArithmetic.three_map] at ord
  have num := carry i nz
  rw [Line.rename_number] at num
  have rule := carry i r
  rw [Line.rename_comp] at rule
  exact returnAt (p:=0) (w:=w.map Fin.succ) (z:=z.succ) (x:=x.succ)
    (o.map i) (L.map i) (a.map i) ord num q (carry i nx) (Search.checkMap i cx) rule hit

variable {Ω : List (HF.Formula 1)} {R : HF.Formula 6}

/-- It remains to prove that the canonical name denotes a number.
The rejection search needs only the same decisions as positive readout
and the pointwise reflection rule for the rejection matrix. -/
theorem screenAt
    (o : Force.Preorder (Prepare.site :: raised Ω) ⟨1,2,3⟩)
    (L : Foundation.Data (Prepare.site :: raised Ω) ⟨1,2,3⟩)
    (a : Decisions (Prepare.site :: raised Ω) ⟨1,2,3⟩)
    (sm : depth R ≤ 2^252)
    (rejection : Search.reflectF MatrixEval.reject ∈ Ω)
    (live : Pf (localAt Ω R) (tr location 0 checkSlots (number (0 : Fin 1))) (2^252)) :
    Pf (localAt Ω R) (tr location 0 checkSlots Line.acceptable) floorHeight := by
  have j : Force.extend point (Prepare.site :: raised Ω) (localAt Ω R) := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [Prepare.site,Line.rename_comp,SetArithmetic.three_map]
      exact List.mem_cons_self
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
      have eq : point ∘ (fun _ : Fin 1 => Fin.last 11) = shiftSlots 1 5 :=
        funext (Fin.cases rfl fun i => i.elim0)
      rw [Line.rename_comp,eq]
      exact .tail _ (.tail _ (List.mem_map_of_mem (.tail _ hb)))
  have provide {u : HF.Formula 1} (h : u ∈ Line.acceptable :: Ω) :
      Pf (localAt Ω R) (rename (fun _ => 5) u) 0 := by
    rw [show (fun _ : Fin 1 => (5 : Fin 6)) = shiftSlots 1 5
      from funext (Fin.cases rfl fun i => i.elim0)]
    exact get (.tail _ (.tail _ (List.mem_map_of_mem h)))
  have b := provide List.mem_cons_self
  have f := fiveFields (Γ:=localAt Ω R) (bearingSize sm) (.tail _ List.mem_cons_self)
  have h : Foundation.Data (localAt Ω R) location := L.map j
  have r := provide (.tail _ rejection)
  exact screened (p:=0) (w:=location) (z:=5) (x:=4) h.order f.2.2.1 live
    (pad b (Nat.zero_le _)) (back (w:=location) (p:=0) (z:=5) (x:=4)
      (o.map j) h (a.map j) f.1 (numericInput b) f.2.2.2.1 f.2.1 (pad r (Nat.zero_le _)))

end Q5Bounds.Frontend.SetProof.Prepared
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePreparedReject

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFoundationRefl
section


/-! # Forced reflexivity by induction on active children -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and)
open Force (Pf K T B Site valid named edge tr N Laws ap pad get carry carryTr carryValid carryEdge comp)
open Atoms.EqLogic (eqAt memAt renEq renMem carryEq carryActive Expansion)
open Line.Ground (beforeF progressiveF inductionF invariantF)
variable {r n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {σ : Fin r → Fin n} {φ : HF.Formula (r+1)}
  {x y p q z b s : Fin n}

namespace AtomicInduction
open Atoms.EqLogic (included introLower introChild liftLower lower selectChild liftChild)
open Atoms.Mem (link linkDepth cap bind found introMem)

def reflexiveAt (w : Site n) (x : Fin n) :=
  HF.Formula.all ((valid (w.map Fin.succ) 0).imp
    (eqAt (w.map Fin.succ) 0 x.succ x.succ))

def reflexiveTest : Predicate where
  test := reflexiveAt
  move f w x := by rw [reflexiveAt,rename,rename,renEq]; rfl
  small w x := by
    have d := Atoms.EqLogic.eqDepth (w.map Fin.succ) 0 x.succ x.succ
    simp only [reflexiveAt,valid,depth]
    omega

theorem specializeRefl (h : Pf Γ (reflexiveTest.test w x) d) (p : Fin n) :
    Pf Γ ((valid w p).imp (eqAt w p x x)) (d+2) := by
  have b := (h.allE p).enlarge
    (max_le le_rfl (cap (reflexiveTest.small w x) (by decide))) le_rfl
  rw [rename,renEq] at b
  exact b

theorem reflexiveMember (o : Force.Preorder Γ w)
    (vq : Pf Γ (valid w q) 512) (act : Pf Γ (Atoms.EqLogic.active w q z x) 512)
    (refl : Pf Γ (reflexiveTest.test w z) 517) :
    Pf Γ (memAt w q z x) (2^240+78) := by
  let w' := w.map Fin.succ
  let Δ := link w' 0 q.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := bind
  have l : Pf Δ (link w' 0 q.succ) 0 := get List.mem_cons_self
  have b := cap (linkDepth w' 0 q.succ) (by decide)
  have vs : Pf Δ (valid w' 0) 512 := pad (l.left b) (by decide)
  have sq : Pf Δ (edge w' 0 q.succ) (2^239) := pad (l.right b) (by decide)
  have active' := Force.active_down (o.map i) (carryValid i vq) vs sq (carryActive i act)
  have sr := carry i refl
  rw [reflexiveTest.move] at sr
  have eq := ap (specializeRefl sr 0) vs
  have self := ap ((o.map i).refl 0) vs
  have hit := putHit active' eq
  exact introMem (putFound vs self hit)

theorem reflexiveInclusion (o : Force.Preorder Γ w)
    (ih : Pf Γ (childIH reflexiveTest w x) 512) (p : Fin n) :
    Pf Γ (included w p x x) (2^241) := by
  let w' := w.map Fin.succ
  let Δ := lower Γ w p
  have i := liftLower Γ w p
  have j := liftChild Δ w' 0 x.succ
  have k := comp i j
  have vq : Pf Δ (valid w' 0) 512 := get (.tail _ List.mem_cons_self)
  have act : Pf (selectChild Δ w' 0 x.succ)
      (Atoms.EqLogic.active (w'.map Fin.succ) (Fin.succ 0) 0 x.succ.succ) 512 :=
    get List.mem_cons_self
  have hi := carryIH k ih
  have refl := atChild hi act
  have mb := reflexiveMember ((o.map i).map j) (carryValid j vq) act refl
  have body := introChild (Γ:=Δ) (w:=w') (q:=0) (x:=x.succ) (y:=x.succ) mb
  exact pad (introLower (Γ:=Γ) (w:=w) (p:=p) (x:=x) (y:=x) body) (by decide)

theorem reflexiveStep (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH reflexiveTest w x) 512) :
    Pf Γ (reflexiveTest.test w x) (2^243) := by
  have i := bind (Γ:=Γ) (a:=valid (w.map Fin.succ) 0)
  have inc := reflexiveInclusion (o.map i) (carryIH i ih) 0
  have eq := Atoms.EqLogic.merge (e.map i) (get List.mem_cons_self) inc inc
  have d := Atoms.EqLogic.eqDepth (w.map Fin.succ) 0 x.succ x.succ
  apply eq.impI.allI.enlarge _ (by decide)
  simp only [price,depth,valid,K]
  omega

theorem reflexivity (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ground : Pf Γ (instanceFor reflexiveTest w) (2^243)) (p x : Fin n) :
    Pf Γ ((valid w p).imp (eqAt w p x x)) T := by
  have refl := useSchema ground (fun i _ ih => reflexiveStep (o.map i) (e.map i) ih) x
  exact pad (specializeRefl refl p) (by decide)

end AtomicInduction

end Q5Bounds.Frontend.SetProof.Foundation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFoundationRefl

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowCases
section


/-! # Three inference cases for the ordinary verifier

Each test is a formula of the pure set language. Opening witnesses
keeps the earlier-line assumption and the ambient decoder fixed.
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
open private renameId from Hub.CodeSetBlock

namespace Children
open GraphKit (depth_ex)
variable {a σ : Fin n} {b : Nat}

theorem answerDepth (s : Fin 6 → Fin n) (a σ : Fin n) :
    depth (answer s a σ) ≤ 800 := by
  rw [answer,depth_rename]
  decide +kernel

structure Solves (s : Fin 6 → Fin n) (a σ : Fin n) (p : HF.Formula n) (b d : Nat) : Prop where
  bound : depth p ≤ b
  run {Γ : List (HF.Formula n)} : Frame Γ s → p ∈ Γ → D Γ (answer s a σ) d

theorem Solves.bind {p : HF.Formula (n+1)}
    (h : Solves (Fin.succ ∘ s) a.succ σ.succ p b d) (small : b ≤ 2000) :
    Solves s a σ (ex p) (b+3) (d+48) := by
  have hb := h.bound
  constructor
  · rw [depth_ex]
    omega
  · intro Γ f i
    have inc : Force.extend Fin.succ Γ (p :: Γ.map (rename Fin.succ)) :=
      fun _ j => .tail _ (List.mem_map_of_mem j)
    have k : D (p :: Γ.map (rename Fin.succ)) (rename Fin.succ (answer s a σ)) d := by
      rw [answer,Line.rename_comp,Decoder.four_map]
      exact h.run (f.map inc) List.mem_cons_self
    have z : D Γ (ex p) 0 := (Deriv.hyp i).enlarge (Nat.zero_le _) le_rfl
    have hd := answerDepth s a σ
    have low {v : HF.Formula n} (bound : depth v ≤ 800) : price v + 64 ≤ cap := by
      unfold price cap
      omega
    exact (z.exE (q:=answer s a σ) k (by rw [price,depth_ex,cap]; omega)
      (low hd)).enlarge le_rfl (by omega)

theorem Solves.arrow {p : HF.Formula n} (h : Solves s a σ p b d)
    (f : Frame Γ s) (small : b ≤ 2000) :
    D Γ (p.imp (answer s a σ)) (d+2) := by
  have inc : Force.extend id Γ (p :: Γ) := by
    intro z i
    rw [renameId]
    exact .tail _ i
  have u : D (p :: Γ) (answer s a σ) d := h.run (f.map inc) List.mem_cons_self
  refine u.impI.enlarge ?_ le_rfl
  have hd := answerDepth s a σ
  have hb := h.bound
  have low {v : HF.Formula n} (bound : depth v ≤ 800) : max cap (price (p.imp v)) ≤ cap := by
    simp only [price,cap,depth]
    omega
  exact low hd

private theorem separate {x y z : HF.Formula n}
    (t : D Γ (andF x (andF y z)) d) (small : depth (andF x (andF y z)) ≤ 1000) :
    D Γ x (d+48) ∧ D Γ y (d+48) ∧ D Γ z (d+48) ∧ depth z ≤ 1000 := by
  have r : price (andF x (andF y z)) ≤ cap ∧ price (andF y z) ≤ cap ∧ depth z ≤ 1000 := by
    simp only [price,depth_and,cap] at small ⊢
    omega
  have u := t.right r.1
  exact ⟨(t.left r.1).enlarge le_rfl (by omega), u.left r.2.1, u.right r.2.1, r.2.2⟩

private theorem appDepth {u v x y z : HF.Formula n} (l r i : Fin n)
    (hu : depth u ≤ 800) (hv : depth v ≤ 800)
    (hx : depth x ≤ 800) (hy : depth y ≤ 800) (hz : depth z ≤ 800) :
    depth (andF (.mem l i) (andF (.mem r i) (andF u (andF v (x.imp (y.imp z)))))) ≤ 1000 := by
  simp only [depth_and,depth]
  omega

def appBody (s : Fin 6 → Fin n) (a σ l r b f : Fin n) :=
  andF (.mem l (s 0)) (andF (.mem r (s 0)) (andF (active s l b σ)
    (andF (active s r f σ) ((answer s f σ).imp ((answer s b σ).imp (answer s a σ))))))

theorem appAt (s : Fin 6 → Fin n) (a σ l r b f : Fin n) :
    Solves s a σ (appBody s a σ l r b f) 1000 147 := by
  have small : depth (appBody s a σ l r b f) ≤ 1000 := by
    exact appDepth l r (s 0) (activeDepth s l b σ) (activeDepth s r f σ)
      (answerDepth s f σ) (answerDepth s b σ) (answerDepth s a σ)
  refine ⟨small, ?_⟩
  intro Γ g i
  have t : D Γ (appBody s a σ l r b f) 0 := (Deriv.hyp i).enlarge (Nat.zero_le _) le_rfl
  obtain ⟨hl,hr,w,hw⟩ := separate t small
  obtain ⟨u,v,c,_⟩ := separate w hw
  exact g.application (d:=96) (hl.enlarge le_rfl (by decide)) (hr.enlarge le_rfl (by decide)) u v c

private theorem transferDepth {u x y : HF.Formula n} (l i : Fin n)
    (hu : depth u ≤ 900) (hx : depth x ≤ 900) (hy : depth y ≤ 800) :
    depth (andF (.mem l i) (andF u (x.imp y))) ≤ 1000 := by
  simp only [depth_and,depth]
  omega

def shiftBody (s : Fin 6 → Fin n) (a σ l b τ : Fin n) :=
  andF (.mem l (s 0)) (andF (active s l b τ) ((answer s b τ).imp (answer s a σ)))

theorem shiftAt (s : Fin 6 → Fin n) (a σ l b τ : Fin n) :
    Solves s a σ (shiftBody s a σ l b τ) 1000 98 := by
  have small : depth (shiftBody s a σ l b τ) ≤ 1000 := by
    exact transferDepth l (s 0) ((activeDepth s l b τ).trans (by decide))
      ((answerDepth s b τ).trans (by decide)) (answerDepth s a σ)
  refine ⟨small, ?_⟩
  intro Γ g i
  have t : D Γ (shiftBody s a σ l b τ) 0 := (Deriv.hyp i).enlarge (Nat.zero_le _) le_rfl
  obtain ⟨hl,u,c,_⟩ := separate t small
  exact g.substitution hl u c

def moreAt (s : Fin 6 → Fin n) (l b σ : Fin n) : HF.Formula n :=
  .all (.imp (member s) (.all (.imp (more σ) (active (lift ∘ s) (lift l) (lift b) 0))))

def genBody (s : Fin 6 → Fin n) (a σ l b : Fin n) :=
  andF (.mem l (s 0)) (andF (moreAt s l b σ) ((allAt s b σ).imp (answer s a σ)))

private theorem openGuard {p q : HF.Formula (n+1)}
    (h : D Γ (.all (.imp p q)) d) (hd : depth (.all (.imp p q)) ≤ 1000) :
    D (p :: Γ.map (rename Fin.succ)) q (d+3) := by
  have x := h.fresh.weaken (Θ:=p :: Γ.map (rename Fin.succ)) (fun _ i => .tail _ i)
  apply (x.mp (.hyp List.mem_cons_self)).enlarge
  · unfold price cap
    omega
  · omega

private theorem guardedDepth {p : HF.Formula (n+1)} {q x : HF.Formula (n+2)}
    (hp : depth p ≤ 800) (hq : depth q ≤ 800) (hx : depth x ≤ 800) :
    depth (.all (.imp p (.all (.imp q x)))) ≤ 900 ∧ depth (.all (.imp q x)) ≤ 1000 := by
  simp only [depth]
  omega

theorem genAt (s : Fin 6 → Fin n) (a σ l b : Fin n) :
    Solves s a σ (genBody s a σ l b) 1000 116 := by
  have o : depth (more σ) ≤ 800 := of_decide_eq_true rfl
  have m : depth (member s) ≤ 800 := of_decide_eq_true rfl
  have u₀ := guardedDepth m o (activeDepth (lift ∘ s) (lift l) (lift b) 0)
  have v₀ := guardedDepth m o (answerDepth (lift ∘ s) (lift b) 0)
  have small : depth (genBody s a σ l b) ≤ 1000 :=
    transferDepth l (s 0) u₀.1 v₀.1 (answerDepth s a σ)
  refine ⟨small, ?_⟩
  intro Γ g i
  have t : D Γ (genBody s a σ l b) 0 := (Deriv.hyp i).enlarge (Nat.zero_le _) le_rfl
  obtain ⟨hl,u,c,_⟩ := separate t small
  have x := openGuard u (u₀.1.trans (by decide))
  have y := openGuard x u₀.2
  exact g.generalisation (d:=54) (hl.enlarge le_rfl (by decide)) y (c.enlarge le_rfl (by decide))

def appCase (s : Fin 6 → Fin n) (a σ : Fin n) : HF.Formula n :=
  ex (ex (ex (ex (appBody (lift ∘ lift ∘ s) (lift (lift a)) (lift (lift σ)) 3 2 1 0))))

def shiftCase (s : Fin 6 → Fin n) (a σ : Fin n) : HF.Formula n :=
  ex (ex (ex (shiftBody (Fin.succ ∘ lift ∘ s) (lift a).succ (lift σ).succ 2 1 0)))

def genCase (s : Fin 6 → Fin n) (a σ : Fin n) : HF.Formula n :=
  ex (ex (genBody (lift ∘ s) (lift a) (lift σ) 1 0))

theorem appRule (s : Fin 6 → Fin n) (a σ : Fin n) :
    Solves s a σ (appCase s a σ) 1012 339 := by
  unfold appCase
  refine Solves.bind (b:=1009) (d:=291) ?_ (by decide)
  refine Solves.bind (b:=1006) (d:=243) ?_ (by decide)
  refine Solves.bind (b:=1003) (d:=195) ?_ (by decide)
  refine Solves.bind (b:=1000) (d:=147) ?_ (by decide)
  exact appAt _ _ _ 3 2 1 0

theorem shiftRule (s : Fin 6 → Fin n) (a σ : Fin n) :
    Solves s a σ (shiftCase s a σ) 1009 242 := by
  unfold shiftCase
  refine Solves.bind (b:=1006) (d:=194) ?_ (by decide)
  refine Solves.bind (b:=1003) (d:=146) ?_ (by decide)
  refine Solves.bind (b:=1000) (d:=98) ?_ (by decide)
  exact shiftAt _ _ _ 2 1 0

theorem genRule (s : Fin 6 → Fin n) (a σ : Fin n) :
    Solves s a σ (genCase s a σ) 1006 212 := by
  unfold genCase
  refine Solves.bind (b:=1003) (d:=164) ?_ (by decide)
  refine Solves.bind (b:=1000) (d:=116) ?_ (by decide)
  exact genAt _ _ _ 1 0

end Children
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowCases

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowProp
section



/-! # The fixed propositional patterns and their truth-table directions

The finite Boolean check concerns only the syntax of the twenty
schemata. The signed tests are formulas of the set language.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Propositional
open MatrixEval.RejectPath
variable {t : Pattern → HF.Formula n}

inductive Tree where
  | x | y | z | const (v : Bool)
  | neg (p : Tree)
  | bin (op : Nat) (p q : Tree)

namespace Tree

def code : Tree → Pattern
  | .x => .x
  | .y => .y
  | .z => .z
  | .const true => .node (.lit 1) (.lit 0)
  | .const false => .node (.lit 0) (.lit 0)
  | .neg p => .node (.lit 4) p.code
  | .bin op p q => .node (.lit op) (.node p.code q.code)

def parse : Pattern → Tree
  | .x => .x
  | .y => .y
  | .z => .z
  | .node (.lit 0) (.lit 0) => .const false
  | .node (.lit 1) (.lit 0) => .const true
  | .node (.lit 4) p => .neg (parse p)
  | .node (.lit op) (.node p q) => .bin op (parse p) (parse q)
  | _ => .const false

def height : Tree → Nat
  | .neg p => p.height + 1
  | .bin _ p q => max p.height q.height + 1
  | _ => 0

def binary : Nat → Bool → Bool → Bool
  | 5, a, b => a && b
  | 6, a, b => a || b
  | 7, a, b => !a || b
  | 8, a, b => a == b
  | _, _, _ => false

def value (a b c : Bool) : Tree → Bool
  | .x => a
  | .y => b
  | .z => c
  | .const v => v
  | .neg p => !(p.value a b c)
  | .bin op p q => binary op (p.value a b c) (q.value a b c)

end Tree

def schema (k : Nat) := Tree.parse (Pattern.logical k)

theorem schema_code {k : Nat} (h : k < 20) : (schema k).code = Pattern.logical k := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rfl

theorem checked : ∀ k : Fin 20, (schema k).height ≤ 4 ∧
    ∀ a b c : Bool, (schema k).value a b c = true := by
  decide +kernel

def signed (b : Bool) (p : HF.Formula n) := if b then p else p.imp .bot

def tick : HF.Formula n := .imp .bot .bot

def lit (t : Pattern → HF.Formula n) (a b c : Bool) (p : Tree) : HF.Formula n :=
  signed (p.value a b c) (t p.code)

/-- Each condition relates a node only to immediate children. -/
def checksAt (t : Pattern → HF.Formula n) (a b c : Bool) : Tree → HF.Formula n
  | .x | .y | .z => tick
  | .const v =>  .imp tick (lit t a b c (.const v))
  | .neg p => andF ((lit t a b c p).imp (lit t a b c (.neg p))) (checksAt t a b c p)
  | .bin op p q =>
    andF ((lit t a b c p).imp ((lit t a b c q).imp (lit t a b c (.bin op p q))))
      (andF (checksAt t a b c p) (checksAt t a b c q))

def block (f : Bool → HF.Formula n) := andF (f true) (f false)

def table (t : Pattern → HF.Formula n) (p : Tree) :=
  block fun a => block fun b => block fun c => checksAt t a b c p

def Small (t : Pattern → HF.Formula n) := ∀ p, depth (t p) ≤ 800

theorem litDepth (low : Small t) (a b c : Bool) (p : Tree) :
    depth (lit t a b c p) ≤ 801 := by
  have hp := low p.code
  unfold lit signed
  split
  · omega
  · rw [depth,depth]
    omega

theorem traceDepth (low : Small t) (a b c : Bool) (p : Tree) :
    depth (checksAt t a b c p) ≤ 810+8*p.height := by
  induction p with
  | x | y | z => exact of_decide_eq_true rfl
  | const v =>
    have := litDepth low a b c (.const v)
    simp only [checksAt,tick,Tree.height,depth]
    omega
  | neg p ih =>
    have := litDepth low a b c (.neg p)
    have hp := litDepth low a b c p
    simp only [checksAt,Tree.height,depth_and,depth]
    omega
  | bin op p q ih jh =>
    have := litDepth low a b c (.bin op p q)
    have hp := litDepth low a b c p
    have hq := litDepth low a b c q
    simp only [checksAt,Tree.height,depth_and,depth]
    omega

private theorem blockDepth {f : Bool → HF.Formula n} {k : Nat}
    (h : ∀ v, depth (f v) ≤ k) : depth (block f) ≤ k+3 := by
  have x := h true
  have y := h false
  rw [block,depth_and]
  omega

theorem tableDepth (low : Small t) (p : Tree) (h : p.height ≤ 4) :
    depth (table t p) ≤ 851 := by
  refine (blockDepth (k:=848) ?_)
  intro a
  refine (blockDepth (k:=845) ?_)
  intro b
  refine (blockDepth (k:=842) ?_)
  intro c
  exact (traceDepth low a b c p).trans (by omega)

end Row.Propositional
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowProp

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowSigns
section



/-! # Deduction of the signed root under the three signed variables -/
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
namespace Row.Propositional
open MatrixEval.RejectPath
open Children (D cap)
variable {t : Pattern → HF.Formula n}

private theorem tickI (Γ : List (HF.Formula n)) : D Γ tick 2 := by
  have h : Deriv (HF.Formula.bot :: Γ) .bot 0 0 := .hyp List.mem_cons_self
  exact h.impI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem room {p : HF.Formula n} (b : depth p ≤ 851) : price p ≤ cap := by
  unfold price cap
  omega

private theorem project {p q : HF.Formula n}
    (u : D Γ (andF p q) d) (b : depth (andF p q) ≤ 851) :
    D Γ p (d+24) ∧ D Γ q (d+24) ∧ depth q ≤ 851 :=
  ⟨u.left (room b),u.right (room b),by rw [depth_and] at b; omega⟩

private theorem pick {f : Bool → HF.Formula n} (v : Bool)
    (u : D Γ (block f) d) (h : depth (block f) ≤ 851) :
    D Γ (f v) (d+24) ∧ depth (f v) ≤ 851 := by
  have r := room h
  rw [block,depth_and] at h
  cases v
  · exact ⟨u.right r,by omega⟩
  · exact ⟨u.left r,by omega⟩

theorem readTable (a b c : Bool) {p : Tree} (low : Small t) (dep : p.height ≤ 4)
    (h : D Γ (table t p) d) : D Γ (checksAt t a b c p) (d+72) := by
  obtain ⟨u,u'⟩ := pick a h (tableDepth low p dep)
  obtain ⟨v,v'⟩ := pick b u u'
  exact (pick c v v').1

theorem signedRoot (a b c : Bool) (low : Small t)
    (x : D Γ (signed a (t .x)) 0) (y : D Γ (signed b (t .y)) 0)
    (z : D Γ (signed c (t .z)) 0) (p : Tree) (dep : p.height ≤ 4)
    (h : D Γ (checksAt t a b c p) d) : D Γ (lit t a b c p) (d+8+64*p.height) := by
  induction p generalizing d with
  | x => exact x.enlarge le_rfl (Nat.zero_le _)
  | y => exact y.enlarge le_rfl (Nat.zero_le _)
  | z => exact z.enlarge le_rfl (Nat.zero_le _)
  | const v =>
    rw [checksAt] at h
    exact (h.mp (tickI Γ)).enlarge (max_le le_rfl le_rfl) (by omega)
  | neg p ih =>
    have bound := traceDepth low a b c (.neg p)
    have small : depth (checksAt t a b c (.neg p)) ≤ 851 := bound.trans (by omega)
    rw [checksAt] at h small
    rw [Tree.height] at dep ⊢
    obtain ⟨u,v,_⟩ := project h small
    exact (u.mp (ih (by omega) v)).enlarge (max_le le_rfl le_rfl) (by omega)
  | bin op p q ih jh =>
    have bound := traceDepth low a b c (.bin op p q)
    have small : depth (checksAt t a b c (.bin op p q)) ≤ 851 := bound.trans (by omega)
    rw [checksAt] at h small
    rw [Tree.height] at dep ⊢
    obtain ⟨u,v,hv⟩ := project h small
    obtain ⟨l,r,_⟩ := project v hv
    exact ((u.mp (ih (by omega) l)).mp (jh (by omega) r)).enlarge
      (max_le (max_le le_rfl le_rfl) le_rfl) (by omega)

private theorem splitAt {p q : HF.Formula n} (hp : depth p ≤ 800) (hq : depth q ≤ 800)
    (b : ∀ v : Bool, D (signed v p :: Γ) q d) : D Γ q (d+20) := by
  have yes : D (p :: Γ) q d := b true
  have no : D (p.imp .bot :: Γ) q d := b false
  let Δ := q.imp .bot :: Γ
  have f := yes.weaken (Θ:=p :: Δ) (by
    intro u h
    rcases List.mem_cons.mp h with rfl|i
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ i))
  have bad : Deriv Δ (q.imp .bot) 0 0 := .hyp List.mem_cons_self
  have np := ((bad.weaken (Θ:=p :: Δ) (fun _ i => .tail _ i)).mp f).impI
  have out := (no.impI.weaken (Θ:=Δ) fun _ i => .tail _ i).mp np
  apply (bad.mp out).impI.classical.enlarge
  · simp only [price,depth,cap]
    omega
  · omega

theorem sound {k : Nat} (hk : k < 20) (low : Small t)
    (h : D Γ (table t (schema k)) d) :
    D Γ (t (Pattern.logical k)) (d+396) := by
  have hr := low (Pattern.logical k)
  obtain ⟨dep,truth⟩ := checked ⟨k,hk⟩
  change (schema k).height ≤ 4 at dep
  apply splitAt (d:=d+376) (low .x) hr
  intro a
  apply splitAt (d:=d+356) (low .y) hr
  intro b
  apply splitAt (d:=d+336) (low .z) hr
  intro c
  let Δ := signed c (t .z) :: signed b (t .y) :: signed a (t .x) :: Γ
  have h' := (readTable a b c low dep h).weaken (Θ:=Δ)
    (fun _ i => .tail _ (.tail _ (.tail _ i)))
  have u := signedRoot a b c low
    ((Deriv.hyp (Δ:=Δ) (.tail _ (.tail _ List.mem_cons_self))).enlarge (Nat.zero_le _) le_rfl)
    ((Deriv.hyp (Δ:=Δ) (.tail _ List.mem_cons_self)).enlarge (Nat.zero_le _) le_rfl)
    ((Deriv.hyp (Δ:=Δ) List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl) (schema k) dep h'
  have ht : (schema k).value a b c = true := truth a b c
  rw [lit,ht,schema_code hk] at u
  exact u.enlarge le_rfl (by omega)

end Row.Propositional
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowSigns

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTests
section




/-! # Closing the twenty propositional cases in the initial branch

The assigned slots are syntactic indices for formula codes. Each test
binds the twelve available witnesses, retaining the same universe,
decoder and assignment. The root slot is the original conclusion.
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
open private renameId from Hub.CodeSetBlock

namespace Children
variable {b e : Nat} {a σ : Fin n}

def up : (j : Nat) → Fin n → Fin (n+j)
  | 0, i => i
  | j+1, i => (up j i).succ

def bindSlots : (j : Nat) → HF.Formula (n+j) → HF.Formula n
  | 0, p => p
  | j+1, p => bindSlots j (ex p)

theorem Solves.bindSlotsAt (j : Nat) {p : HF.Formula (n+j)}
    (h : Solves (up j ∘ s) (up j a) (up j σ) p b d) (small : b+3*j ≤ 2000) :
    Solves s a σ (bindSlots j p) (b+3*j) (d+48*j) := by
  induction j generalizing b d with
  | zero => exact h
  | succ j ih =>
    have u : Solves (up j ∘ s) (up j a) (up j σ) (ex p) (b+3) (d+48) :=
      Solves.bind h (by omega)
    rw [bindSlots, show b + 3 * (j+1) = b+3+3*j by omega,
      show d + 48 * (j+1) = d+48+48*j by omega]
    exact ih u (by omega)

end Children

namespace Row
open MatrixEval.RejectPath
open Children (D Solves answer up bindSlots)
namespace Propositional

structure Layout where
  slot : Nat → Pattern → Fin 22
  root : ∀ k, k < 20 → slot k (Pattern.logical k) = up 12 (3 : Fin 10)

def atCode (w : Layout) (k : Nat) (p : Pattern) : HF.Formula 22 :=
  answer (up 12 ∘ placement) (w.slot k p) (up 12 (2 : Fin 10))

def test (w : Layout) (k : Nat) : HF.Formula 10 :=
  bindSlots 12 (table (atCode w k) (schema k))

theorem localTag (w : Layout) (k : Nat) (hk : k < 20) :
    Solves (up 12 ∘ placement) (up 12 (3 : Fin 10)) (up 12 (2 : Fin 10))
      (table (atCode w k) (schema k)) 851 396 := by
  have low : Small (atCode w k) := fun p => Children.answerDepth _ _ _
  refine ⟨tableDepth low _ (checked ⟨k,hk⟩).1,?_⟩
  intro Γ _ i
  have h : D Γ (table (atCode w k) (schema k)) 0 :=
    (Deriv.hyp i).enlarge (Nat.zero_le _) le_rfl
  have u := sound hk low h
  rw [atCode,w.root k hk] at u
  exact u

end Propositional

end Row
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTests

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeVerifierInputs
section











/-! # Assembling the three deductions from local proofs

All inputs refer to a single common ground theory. Two atomic induction
instances supply the equality laws used for substitution. The third
instance handles the verifier. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force (Pf T valid progressSite)
variable {Ω : List (HF.Formula 1)} {Ξ : List (HF.Formula 5)}
open Foundation.AtomicInduction

structure InductionInputs (Ω : List (HF.Formula 1)) : Prop where
  diagonal : Pf (Atoms.context Ω) (instanceFor reflexiveTest Atoms.site) (2^243)
  composition : Pf (Atoms.context Ω) (instanceFor transitiveTest Atoms.site) (2^243)
  verifier : Pf (atSite Ω) Foundation.nameInduction Foundation.D

theorem InductionInputs.equations (g : InductionInputs Ω)
    (o : Force.Preorder (Atoms.context Ω) Atoms.site) (e : Atoms.EqLaw Ω) :
    EquationInputs Ω :=
  ⟨reflexivity o e.expand g.diagonal 0 2, transitivity o e.expand g.composition 0 1 2 3⟩

/-- A site satisfying R is chosen once. Every one of the internal
deductions uses the name of the input checked at this very site. -/
def SiteConstruction (Ω : List (HF.Formula 1)) : Prop :=
  ∃ (Δ : List (HF.Formula 1)) (G : HF.Formula 1) (R : HF.Formula 6),
    Prepared.Stages Δ G ∧ GraphKit.depth R ≤ 2^252 ∧
    Pf (Line.acceptable :: Ω) (Prepared.chosen R) (2^253-2048) ∧
    (∀ u ∈ Δ, GraphKit.depth u ≤ 2^246) ∧
    Search.reflectF MatrixEval.reject ∈ Ω ∧
    Pf (Prepared.localAt Ω R) (Force.tr Prepared.location 0 Prepared.checkSlots
      (VonNeumannArithmetic.number (0 : Fin 1))) (2^252) ∧
    ∀ u ∈ Δ, Pf (Prepared.localAt Ω R)
      (Force.tr Prepared.location 0 Prepared.checkSlots u) Force.floorHeight

theorem SiteConstruction.initial (h : SiteConstruction Ω) (a : SiteInfo Ω)
    (decision : Force.DecisionInput Ω) :
    Pf (Line.acceptable :: Ω) Prepared.initial (2^253-1024) := by
  obtain ⟨_,_,_,stages,small,start,bound,negative,live,facts⟩ := h
  have screen := Prepared.screenAt a.order a.data (Force.DecisionInput.expand decision)
    small negative live
  exact stages.initial a.data small start bound screen facts

open Atoms.Equation in
structure GraphInputs (Ω : List (HF.Formula 1)) : Prop where
  instances : Instances Ω
  union : closedAtInput (PureZFCore.sentence .union) ∈ Ω
  filter : closedAtInput separation ∈ Ω

theorem GraphInputs.build (h : GraphInputs (inputTheory Ω)) :
    Atoms.Equation.Construction (inputTheory Ω) :=
  Atoms.Equation.Sets.build ⟨inputEquality Ω,inputPairing Ω,h.union,h.filter⟩ h.instances

theorem GraphInputs.site (h : GraphInputs (inputTheory Ω)) (o : Order.StepComposition (inputTheory Ω))
    (g : InductionInputs (inputTheory Ω))
    (law : closedAtInput Order.Change.law ∈ inputTheory Ω) : SiteInfo (inputTheory Ω) := by
  have p := inputPairing Ω
  have steps := Order.fromOrdinary law o
  have o := Force.order (Order.refl p) (Order.trans p (steps.rules (inputEquality Ω)))
  have e := Atoms.Equation.ofConstruction h.build
  exact verifiedSite steps h.build (g.equations o e)

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeVerifierInputs

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeChainInput
section




/-! # Three explicit closed instances for all the active-child inductions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation.Chain
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K T Site valid edge ap pad get carry carryValid carryEdge comp)
open Line.Ground (beforeF progressiveF inductionF)
open private Line.rename_and Line.rename_comp from Hub.ClassCost
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)

open AtomicInduction
open Force (progressSite progressSlots)
open Line.Ground (invariantF depth_induction)
variable {Ω : List (HF.Formula 1)} {r n m : Nat} {u : HF.Formula (r+1)}

def ordinaryInput (u : HF.Formula (r+1)) :=
  closedAtInput (close (inductionF (box (box u))))

def rowTest := onNames progressSite progressSlots (invariantF Line.acceptable)

def augment (Ω : List (HF.Formula 1)) :=
  ordinaryInput (atomic reflexiveTest Atoms.site) ::
  ordinaryInput (atomic transitiveTest Atoms.site) ::
  ordinaryInput rowTest :: Ω

theorem twice (a : depth u ≤ 2^250) : depth (box (box u)) ≤ 2^251 := by
  have s := boxDepth u
  have t := boxDepth (box u)
  omega

theorem atomicSize (A : Predicate) : depth (atomic A Atoms.site) ≤ 2^250 :=
  (A.small _ _).trans (by decide)

theorem rowSize : depth rowTest ≤ 2^250 := by
  apply Nat.le_trans _ (by decide : 2^249 ≤ 2^250)
  exact claimDepth _ _ _ _ invariantDepth

private theorem siteAt {p : HF.Formula 0} (h : closedAtInput p ∈ Ω) :
    Order.closed 12 p ∈ atSite Ω := by
  have a := List.mem_map_of_mem (f:=rename (fun _ : Fin 1 => Fin.last 11)) h
  rw [closedAtInput,Line.rename_comp,show (fun _ : Fin 1 => Fin.last 11) ∘
    (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 from funext (fun i => i.elim0)] at a
  exact .tail _ a

private theorem extendClosed {p : HF.Formula 0} {Γ : List (HF.Formula n)}
    (f : Fin n → Fin m) (h : Order.closed n p ∈ Γ) :
    Order.closed m p ∈ Γ.map (rename f) := by
  have a := List.mem_map_of_mem (f:=rename f) h
  rw [Order.closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) =
    Fin.elim0 from funext (fun i => i.elim0)] at a
  exact a

private theorem atomAt (A : Predicate) (e : Order.EqEnv (atSite Ω))
    (h : ordinaryInput (atomic A Atoms.site) ∈ Ω) :
    Pf (Atoms.context Ω) (instanceFor A Atoms.site) (2^243) := by
  apply atomicProof A (e.map (f:=Atoms.old) (fun _ i => List.mem_map_of_mem i))
  refine reopen ?_ (by decide) (extendClosed Atoms.old (siteAt h))
  rw [depth_induction]
  exact Nat.le_trans (Nat.add_le_add_right (twice (atomicSize A)) 5) (by decide)

private theorem rowAt {φ : HF.Formula 6} (sm : depth φ ≤ F)
    (e : Order.EqEnv (atSite Ω))
    (h : ordinaryInput (onNames progressSite progressSlots φ) ∈ Ω) :
    Pf (atSite Ω) (rule progressSite progressSlots φ) D := by
  have a : depth (onNames progressSite progressSlots φ) ≤ 2^250 :=
    (claimDepth _ _ _ _ sm).trans (by decide)
  apply nameProof e sm
  refine reopen ?_ (by decide) (extendClosed Fin.succ (siteAt h))
  rw [depth_induction]
  exact Nat.le_trans (Nat.add_le_add_right (twice a) 5) (by decide)

private theorem insert (b : Background Ω) (a : r ≤ 32) (sm : depth u ≤ 2^250) :
    Background (ordinaryInput u :: Ω) :=
  b.consClosed (ordinary _ a (twice sm)) le_rfl le_rfl

theorem augmentBackground (b : Background Ω) : Background (augment Ω) :=
  insert (insert (insert b (by decide) rowSize) (by decide) (atomicSize transitiveTest))
    (by decide) (atomicSize reflexiveTest)

theorem allInputs (Ω : List (HF.Formula 1)) : InductionInputs (inputTheory (augment Ω)) := by
  have e : Order.EqEnv (atSite (inputTheory (augment Ω))) :=
    ((inputEquality (augment Ω)).atBase 11).push _
  exact ⟨atomAt _ e (inputKept List.mem_cons_self),
    atomAt _ e (inputKept (.tail _ List.mem_cons_self)),
    rowAt invariantDepth e (inputKept (.tail _ (.tail _ List.mem_cons_self)))⟩

end Q5Bounds.Frontend.SetProof.Foundation.Chain
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeChainInput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLayout
section


/-! # A concrete assignment of slots for the twenty propositional tests

Positions zero through two are reserved for the three variables. List
the remaining proper formula occurrences in preorder. Taking the first
index of each pattern makes repeated reads use the same variable.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Propositional
open Q5Bounds.Q5.Lower.MatrixEval.RejectPath

private def nodes : Tree → List Pattern
  | .x | .y | .z => []
  | .const v => [(Tree.const v).code]
  | .neg p => (Tree.neg p).code :: nodes p
  | .bin op p q => (Tree.bin op p q).code :: (nodes p ++ nodes q)

def names (k : Nat) : List Pattern := .x :: .y :: .z :: (nodes (schema k)).tail

theorem names_size : ∀ k : Fin 20, (names k).length ≤ 8 := by decide +kernel

private def comparePatterns (left : Pattern) : ∀ right : Pattern, Decidable (left = right) := by
  induction left with
  | x | y | z | w =>
    intro right
    cases right <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)
  | lit i =>
    intro right
    cases right with
    | lit j =>
      if h : i = j then exact isTrue (congrArg Pattern.lit h)
      else exact isFalse (fun e => h (Pattern.lit.inj e))
    | _ => exact isFalse (by intro h; cases h)
  | node a b ih jh =>
    intro right
    cases right with
    | node c d =>
      cases ih c with
      | isFalse h => exact isFalse (fun e => h (Pattern.node.inj e).1)
      | isTrue h =>
        cases jh d with
        | isFalse g => exact isFalse (fun e => g (Pattern.node.inj e).2)
        | isTrue g => exact isTrue (congrArg₂ Pattern.node h g)
    | _ => exact isFalse (by intro h; cases h)

local instance : DecidableEq Pattern := comparePatterns

def Layout.canonical : Layout where
  slot k p := if p = Pattern.logical k then 15 else
    ⟨min 7 ((names k).idxOf p),by omega⟩
  root := by
    intro k _
    rw [if_pos rfl]
    rfl

theorem Layout.freshSlot {k : Nat} {p : Pattern} (h : p ≠ Pattern.logical k) :
    (canonical.slot k p).val < 8 := by
  simp only [canonical,if_neg h]
  omega

theorem Layout.recovers {k : Nat} {p : Pattern} (hk : k < 20)
    (hp : p ∈ names k) (h : p ≠ Pattern.logical k) :
    (names k)[(canonical.slot k p).val]? = some p := by
  have a : (names k).length ≤ 8 := names_size ⟨k,hk⟩
  have i := List.idxOf_lt_length_of_mem hp
  simp only [canonical,if_neg h,min_eq_right (by omega : (names k).idxOf p ≤ 7)]
  rw [List.getElem?_eq_getElem i,List.getElem_idxOf]

theorem Layout.distinct {k : Nat} {p q : Pattern} (hk : k < 20)
    (hp : p ∈ names k) (hq : q ∈ names k)
    (p' : p ≠ Pattern.logical k) (q' : q ≠ Pattern.logical k)
    (same : canonical.slot k p = canonical.slot k q) : p = q := by
  have x := recovers hk hp p'
  rw [same,recovers hk hq q'] at x
  exact (Option.some.inj x).symm

end Q5Bounds.Frontend.SetProof.Row.Propositional
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLayout

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeVerifierEnd
section




/-! # Discharging all four inductions from the same raw background -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Foundation.Chain
variable {Ω : List (HF.Formula 1)} {Ξ : List (HF.Formula 5)}

/-- The additional facts are Pairing, four equality laws, the two
induction instances for forced equality, the verifier induction,
and induction to compare the order histories. -/
def verifierTheory (Ω : List (HF.Formula 1)) :=
  inputTheory (augment (closedAtInput Order.Change.law :: Ω))

theorem Background.verifier (b : Background Ω) :
    Background (verifierTheory Ω) := by
  have c : Background (closedAtInput Order.Change.law :: Ω) :=
    b.consClosed (Foundation.ordinary Order.Change.condition (by decide)
      (Order.Change.conditionDepth.trans (by decide))) le_rfl le_rfl
  exact (augmentBackground c).input

def TermConversion : Prop :=
  ∀ {B : SortContext sig} (x : MatrixEval.Arg B), GroundMatrix.Translation.TermAgreement x

theorem TermConversion.calibration (a : TermConversion) : Calibration :=
  Calibration.ofMatrix (GroundMatrix.Translation.ofTerms a).rule

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeVerifierEnd

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTermFinish
section



/-! # The arithmetic term requirement reduces to two local numeral graph laws -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Root (Num zero succ plus times)
open MatrixEval (Arg)
open SetArithmetic (Slots two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open VonNeumannArithmetic (ex andF)
open Translation
open Line.Ground (old)
open Link.Accept.Rep (erank qrank)
open Q5Bounds.Frontend.Proof hiding budget
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Hub.CodeForcedFinish
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {s : Slots B [] n} {w : Fin n → Raw F} {σ : Sub B F}
variable {a b : Arg B} {x y u v : Raw F}

theorem atAdd (law : Binary .add) (l : At a) (r : At b) : At (MatrixEval.Limited.plus a b) := by
  intro F Γ d n s w σ m z room g
  rw [valueAdd]
  unfold graphAt at room ⊢
  rw [MatrixEval.Limited.plus,SetArithmetic.graph] at room ⊢
  exact binaryCompare law l r m z room g

theorem atMul (law : Binary .mul) (l : At a) (r : At b) : At (MatrixEval.Limited.times a b) := by
  intro F Γ d n s w σ m z room g
  rw [valueMul]
  unfold graphAt at room ⊢
  rw [MatrixEval.Limited.times,SetArithmetic.graph] at room ⊢
  exact binaryCompare law l r m z room g

theorem allTerms (add : Binary .add) (mul : Binary .mul) : (t : Arg B) → At t
  | .bvar i => var i
  | .fvar i => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil => atZero
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => atSucc (allTerms add mul a)
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) =>
    atAdd add (allTerms add mul a) (allTerms add mul b)
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) =>
    atMul mul (allTerms add mul a) (allTerms add mul b)
termination_by t => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

theorem convert (add : Binary .add) (mul : Binary .mul) : TermConversion := by
  intro B t
  exact At.term (allTerms add mul t)

theorem calibration (add : Binary .add) (mul : Binary .mul) : Calibration :=
  TermConversion.calibration (convert add mul)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTermFinish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTermTriples
section


/-! # Numeral triples suffice for represented outputs of binary graphs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Root (Num zero succ plus times)
open MatrixEval (Arg)
open SetArithmetic (Slots two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open VonNeumannArithmetic (ex andF)
open Translation
open Line.Ground (old)
open Link.Accept.Rep (erank qrank)
open Q5Bounds.Frontend.Proof hiding budget
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Hub.CodeForcedFinish
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {s : Slots B [] n} {w : Fin n → Raw F} {σ : Sub B F}
variable {a b : Arg B} {x y u v : Raw F}

open private Translation.native from Hub.CodeGroundReflection
open private LaverWA0.VonNeumannArithmetic.iterate from Q5Bounds.Theory.VonNeumannArithmetic
open VonNeumannArithmetic (number)
open Line.CheckChild (assume)
variable {op : Guards.Op}

abbrev graph3 (op : Guards.Op) (r t : Num F) (u : Raw F) :=
  Line.read (symbol op) (three (nu r) (nu t) u)

/-- Only numeral names appear on the left. The right side is native arithmetic. -/
def Triples (op : Guards.Op) : Prop :=
  ∀ {F : Ctx} {Γ : Assumptions F} {d : Nat} (r t c : Num F), Extension Γ d →
    G Γ (nu r) d → G Γ (nu t) d → G Γ (nu c) d →
    Compare Γ (graph3 op r t (nu c)) (.equal c (op.eval r t)) budget (d+2048)

theorem graphDepth (op : Guards.Op) : depth (symbol op) ≤ 200 := by
  cases op <;> decide +kernel

theorem graphRoom (op : Guards.Op) : 1024 + 4*depth (symbol op) ≤ budget := by
  have h := graphDepth op
  have l : 4096 ≤ budget := by decide
  omega

theorem resultGuard (op : Guards.Op) (h : Extension Γ d) (r t : Num F)
    (a : G Γ (nu r) d) (b : G Γ (nu t) d) : G Γ (nu (op.eval r t)) (d+2) := by
  obtain ⟨law⟩ := h.law
  have l := h.length
  have m : 768 ≤ budget := by decide
  cases op with
  | add => exact (((Guards.add law r t).mp a).mp b).enlarge (by omega) (by omega)
  | mul => exact (((Guards.mul law r t).mp a).mp b).enlarge (by omega) (by omega)

theorem triplesIn (law : Triples op) (h : Extension Γ d) (r t : Num F) (g : G Γ u d)
    (a : G Γ (nu r) d) (b : G Γ (nu t) d) :
    Deduction Γ ((nameEquality u (nu (op.eval r t))).imp (graph3 op r t u)) budget (d+4096) := by
  have gd := graphDepth op
  have y := resultGuard op h r t a b
  have z := law r t _ (h.raise (Nat.le_add_right _ 2))
    (a.enlarge le_rfl (by omega)) (b.enlarge le_rfl (by omega)) y
  have e : Deduction Γ (.equal (op.eval r t) (op.eval r t)) budget 0 :=
    ⟨.eqRefl _,Nat.zero_le _,le_rfl⟩
  have p := applyImp z.write e
  have mv := givenEquality (g.enlarge le_rfl (Nat.le_add_right _ 2)) y
  have l := transport (symbol op) ((h.raise (Nat.le_add_right _ 2)).weaken _)
    (threeMoves ((same h a).weaken _) ((same h b).weaken _) mv) (graphRoom op)
  exact (introAt (eqPrice _ _) l.left (applyImp l.write (p.weaken _))).enlarge le_rfl (by omega)

theorem triplesOut (law : Triples op) (h : Extension Γ d) (r t c : Num F)
    (a : G Γ (nu r) d) (b : G Γ (nu t) d) (v : Move Γ u (nu c) d)
    (p : Deduction Γ (graph3 op r t u) budget d) :
    E Γ u (nu (op.eval r t)) (d+3300) := by
  have gd := graphDepth op
  have y := resultGuard op h r t a b
  have m := transport (symbol op) (h.raise (Nat.le_add_right _ 2))
    (threeMoves (same h a) (same h b) (v.raise (by omega))) (graphRoom op)
  have z := law r t c h a b v.right
  have q := applyImp z.read (applyImp m.read p)
  let eq : Form F := .equal c (op.eval r t)
  have eqv := Translation.native c (op.eval r t) (Γ:=eq::Γ) .here
    ((h.weaken eq).equality.identity (v.right.weaken eq))
  have w := cut z.right (eqPrice _ _) q eqv
  have k := (h.raise (Nat.le_add_right _ 2)).equality.chain
    (v.left.enlarge le_rfl (by omega)) (v.right.enlarge le_rfl (by omega)) y
  exact (applyImp (applyImp k v.eq) w).enlarge le_rfl (by omega)

private theorem graphNumber {p : HF.Formula 3} {ρ : Fin 3 → Raw F}
    (room : 1024 + 4 * depth (andF (number 0) (andF (number 1) (andF (number 2) p))) ≤ budget)
    (h : Deduction Γ (Line.read (andF (number 0) (andF (number 1) (andF (number 2) p))) ρ) budget 0) :
    Deduction Γ (Positive.natural (ρ 2)) budget 24 := by
  have a := (Line.CheckChild.project (by omega) h).2
  rw [depth_and] at room
  have b := (Line.CheckChild.project (by omega) a).2
  rw [depth_and] at room
  have c := (Line.CheckChild.project (by omega) b).1
  have e : number (2 : Fin 3) = SetArithmetic.rename (fun _ => 2) (number (0 : Fin 1)) := rfl
  rw [e,Line.read_rename] at c
  exact c

theorem outputNumber (op : Guards.Op) (r t : Num F)
    (h : Deduction Γ (graph3 op r t u) budget 0) :
    Deduction Γ (Positive.natural u) budget 24 := by
  cases op with
  | add => exact graphNumber (p:=LaverWA0.VonNeumannArithmetic.iterate (.eq 0 1)
      (VonNeumannArithmetic.successor 1 2) 0 1 2) (ρ:=three (nu r) (nu t) u) (graphRoom .add) h
  | mul => exact graphNumber (p:=LaverWA0.VonNeumannArithmetic.iterate (VonNeumannArithmetic.empty 1)
      (VonNeumannArithmetic.plus 1 0 2) 0 1 2) (ρ:=three (nu r) (nu t) u) (graphRoom .mul) h

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTermTriples
