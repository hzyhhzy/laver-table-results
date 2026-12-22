import Hub.CodeRowUnaryLookupTag
import Hub.CodeRowUnaryLookupBase
import Hub.CodeRowLogicReflMatrix
import Hub.CodeRowDecoderWitness
import Hub.CodeRowLogicReflCode
import Hub.CodeRowLogicSpecial

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPush
section





/-! # Two extensions by a common bound value -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {R : HF.Formula (n+2)} {formula : Bool}
    {U D a b c i j r s x y u v L T w z N t l h : Fin n}

open Propositional (law)
open MP (sat satMap satDepth)
open Rejection.Term (tripleMap)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open MP.Witness.Reach (Base)
open DecoderLookup (entryDepth iffF iffDepth)
open Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_number
  from Hub.ClassCost
variable {Δ : List (HF.Formula m)} {P : HF.Formula n}
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' : Fin n}

structure Push (Γ : List (HF.Formula n)) (U T h s t s' t' : Fin n) : Prop where
  base : Base Γ
  ground : Ground Γ U
  paid : Order.closed n adjoinF ∈ Γ
  terms : Pf Γ (rename (two U T) Line.termsF) 8192
  us : Pf Γ (.mem s U) 8192
  ut : Pf Γ (.mem t U) 8192
  us' : Pf Γ (.mem s' U) 8192
  ut' : Pf Γ (.mem t' U) 8192
  head : Pf Γ (.mem h U) 0
  left : Pf Γ (ordered h s s') 0
  right : Pf Γ (ordered h t t') 0

theorem Push.map (v : Push Γ U T h s t s' t') (j : Force.extend f Γ Δ) :
    Push Δ (f U) (f T) (f h) (f s) (f t) (f s') (f t') := by
  have a := carry j v.terms
  rw [Line.rename_comp,SetArithmetic.two_map] at a
  have b := carry j v.left
  have c := carry j v.right
  rw [Order.renameOrdered] at b c
  exact ⟨v.base.map j, v.ground.map j, DecoderArithmetic.Values.closedMap j v.paid,
    a, carry j v.us, carry j v.ut, carry j v.us', carry j v.ut', carry j v.head, b, c⟩

open private pair from Hub.CodeRowUnaryLookupBase

theorem withTagZero (A : Base Γ) (ni : Pf Γ (number i) 512) (sm : depth P ≤ 2000)
    (go : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
       Force.extend f Γ Δ → ∀ a, Pf Δ (number a) 0 → Pf Δ (tagged 0 a (f i)) 0 →
       Pf Δ (rename f P) d) : Pf Γ P (d+10000) := by
  have o := (DecoderArithmetic.Values.zero A.facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  refine pad (takeBoth (Q:=P) (d:=d+7000) o (of_decide_eq_true rfl) sm ?_) (by omega)
  intro Δ j no eo
  have h := pair (A.map j) (pad no (by decide)) (MP.numMap j ni)
  refine pad (takeBoth (Q:=rename Fin.succ P) (d:=d+100) h
    (by rw [depth_ex,depth_and,MP.Tag.size,DecoderLookup.numberDepth]; decide)
    (by rwa [depth_rename]) ?_) (by omega)
  intro Ξ e na pa
  have u : Pf Ξ (numeralF (Fin.succ (0 : Fin (n+1))) 0) 0 := by
    rw [numeralF]
    exact carry e eo
  have tag := Rejection.Gate.taggedAt (k:=0) (t:=Fin.succ (0 : Fin (n+1))) (by decide) u pa
  let B := tagged 0 0 ((Fin.succ ∘ Fin.succ) i)
  have y := go (Force.comp j (Force.comp e (Force.addContext Ξ B))) 0
    (extra B na) (get List.mem_cons_self)
  rw [Line.rename_comp]
  exact pad (y.inlineProof tag) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPush

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushRead
section



/-! # Reading variable values through common stack extensions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {R : HF.Formula (n+2)} {formula : Bool}
    {U D a b c i j r s x y u v L T w z N t l h : Fin n}

open Propositional (law)
open MP (sat satMap satDepth)
open Rejection.Term (tripleMap)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open MP.Witness.Reach (Base)
open DecoderLookup (entryDepth iffF iffDepth)
open Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_number
  from Hub.ClassCost
variable {Δ : List (HF.Formula m)} {P : HF.Formula n}
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' : Fin n}

open Rejection.Term (SameLookup transferRaw)
variable {k : Nat}

theorem variableNumber (hk : k ≤ 1) (h : Pf Γ (tagged k c i) 0) :
    Pf Γ (number c) 2200 := by
  refine pad (MP.Tag.openTag (p:=number c) (e:=2100) (by omega) h
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ g j t _ q
  have u := MP.Witness.Reach.Grow.outputGuard (Γ:=pairF t (g i) (g c) :: Δ)
    (x:=t) (y:=g i) (z:=g c) (AddSeed.get List.mem_cons_self)
  exact pad ((u.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof q) (by decide)

theorem readAgree (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (us : Pf Γ (.mem s U) 8192) (ut : Pf Γ (.mem t U) 8192)
    (hk : k ≤ 1) (ta : Pf Γ (tagged k a i) 0) (tb : Pf Γ (tagged k b j) 0)
    (r : SameLookup Γ s t a b) : Pf Γ (equalAt T s t a b) (2^232) := by
  let A₁ := number a
  let A₂ := number b
  have e := Force.comp (Force.addContext Γ A₁) (Force.addContext (A₁ :: Γ) A₂)
  have t := transferRaw (Γ:=A₂::A₁::Γ) (U:=U) (T:=T) (σ:=s) (τ:=t) (a:=a) (b:=b) (i:=k) (j:=k) (u:=i) (v:=j) (A.map e) (G.map e) (extra A₂ (extra A₁ terms))
    (extra A₂ (extra A₁ us)) (extra A₂ (extra A₁ ut)) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (extra A₂ (extra A₁ ta)) (extra A₂ (extra A₁ tb)) hk hk
    (SameLookup.map r e)
  exact pad ((t.inlineProof (extra A₁ (variableNumber hk tb))).inlineProof (variableNumber hk ta))
    (by decide)

theorem Push.dropVal (C : Push Γ U T h s t s' t') (hk : k ≤ 1)
    (ta : Pf Γ (tagged k a i) 0) (tb : Pf Γ (tagged k b j) 0) (r : SameLookup Γ s' s a b) :
    Pf Γ (equalAt T s' s a b) (2^232) :=
  readAgree C.base C.ground C.terms C.us' C.us hk ta tb r

theorem Push.liftVal (C : Push Γ U T h s t s' t') (hk : k ≤ 1)
    (ta : Pf Γ (tagged k a i) 0) (tb : Pf Γ (tagged k b j) 0) (r : SameLookup Γ t' t a b) :
    Pf Γ (equalAt T t t' b a) (2^232) := by
  refine readAgree C.base C.ground C.terms C.ut C.ut' hk tb ta ?_
  intro m Δ f e x
  exact (r e x).symm

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushCut
section


/-! # A variable below the extended depth is zero or a shifted old variable -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {R : HF.Formula (n+2)} {formula : Bool}
    {U D a b c i j r s x y u v L T w z N t l h : Fin n}

open Propositional (law)
open MP (sat satMap satDepth)
open Rejection.Term (tripleMap)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open MP.Witness.Reach (Base)
open DecoderLookup (entryDepth iffF iffDepth)
open Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_number
  from Hub.ClassCost
variable {Δ : List (HF.Formula m)} {P : HF.Formula n}
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' : Fin n}

open private HistoryAgreement.member HistoryAgreement.casesOf
  from Hub.CodeRowLogicSpecialDiv
open DecoderArithmetic.Commutative (pred decompose casesF)
open Rejection.Trail.Native (casesAt)

theorem indexNumber (G : Ground Γ U) (nz : Pf Γ (number z) 512)
    (p : Pf Γ (successor z w) 0) (lt : Pf Γ (.mem i w) 0) :
    Pf Γ (number i) 11000 := by
  let N := number z
  let S := successor z w
  let W := number w
  have v := AddAdvance.isSuccNumber ((G.env.push N).push S)
    (x:=z) (a:=w) (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have q := ((v.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (extra N p)).inlineProof nz
  have h := (G.map (Force.addContext Γ W)).childNumber (i:=w) (get List.mem_cons_self)
    (extra W (pad lt (by decide)))
  exact pad (h.inlineProof q) (by decide)

theorem belowPred (G : Ground Γ U) (nz : Pf Γ (number z) 512)
    (p : Pf Γ (successor z w) 0) (lt : Pf Γ (.mem i w) 0)
    (st : Pf Γ (successor j i) 0) : Pf Γ (.mem j z) 10000 := by
  obtain ⟨_,g⟩ := G.site.testInputs
  have r := HistoryAgreement.goodCut G.site.eq G.site.region g nz
  have t := HistoryAgreement.member G.site.eq (pad st (by decide))
  have m := ap (HistoryAgreement.casesOf (pad p (by decide)) i).1 lt
  let L := HF.Formula.mem i z
  let R := HF.Formula.eq i z
  let O := orF L R
  have l := HistoryAgreement.descend (extra L (extra O r))
    (b:=i) (get (d:=0) List.mem_cons_self) (extra L (extra O (pad t (by decide))))
  have q := Order.AtRank.mem (k:=Strong.K) (by decide) ((G.site.eq.push O).push R)
    (Order.AtRank.refl (by decide) ((G.site.eq.push O).push R) j) (x:=j) (y:=i) (v:=z)
    (get (p:=R) (d:=0) List.mem_cons_self)
  have b := casesAt (P:=L) (R:=R) (Γ:=O::Γ) (Q:=.mem j z) (d:=9500)
    (get List.mem_cons_self) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (pad l (by decide)) (pad (ap q (extra R (extra O t))) (by decide))
  exact pad (b.inlineProof m) (by decide)

theorem belowCases (A : Base Γ) (G : Ground Γ U) (nz : Pf Γ (number z) 512)
    (p : Pf Γ (successor z w) 0) (lt : Pf Γ (.mem i w) 0)
    (small : depth P ≤ 2000)
    (zero : Pf (empty i :: Γ) P d)
    (step : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
       Pf Δ (number 0) 0 → Pf Δ (successor 0 i.succ) 0 → Pf Δ (.mem 0 z.succ) 0 →
       Pf Δ (rename Fin.succ P) d) :
    Pf Γ P (d+2^222) := by
  let N := number i
  have F := (A.map (Force.addContext Γ N)).facts
  have r := decompose (x:=i) F.data F.compare F.left F.addInd F.ind
    (AddSeed.get List.mem_cons_self)
  have cases := (r.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (indexNumber G nz p lt)
  let R := pred i
  have b : Pf (R::Γ) P (d+11000) := by
    refine pad (takeBoth (Q:=P) (d:=d+10000) (e:=0) (get List.mem_cons_self)
      (of_decide_eq_true rfl) small ?_) (by omega)
    intro Δ f nj st
    have e := Force.comp (Force.addContext Γ R) f
    let B := HF.Formula.mem 0 z.succ
    have lt' := belowPred (G.map e) (MP.numMap e nz) (w:=w.succ) (carry e p)
      (i:=i.succ) (carry e lt) st
    have u := step (Force.comp e (Force.addContext Δ B)) (extra B nj) (extra B st)
      (get List.mem_cons_self)
    exact pad (u.inlineProof lt') (by omega)
  let C := casesF i
  have left : Pf (empty i :: C :: Γ) P d := zero.weaken (by
    intro p m; rcases List.mem_cons.mp m with rfl | u
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ u))
  have right : Pf (R :: C :: Γ) P (d+11000) := b.weaken (by
    intro p m; rcases List.mem_cons.mp m with rfl | u
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ u))
  have c := casesAt (P:=empty i) (R:=R) (Γ:=C::Γ) (Q:=P) (d:=d+11000)
    (get List.mem_cons_self) (of_decide_eq_true rfl)
    (by unfold price Strong.K; omega) (pad left (by omega)) right
  exact pad (c.inlineProof cases) (by omega)
end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushCut

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignUse
section


/-! # Applying captured variable comparisons at the actual two codes -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {R : HF.Formula (n+2)} {formula : Bool}
    {U D a b c i j r s x y u v L T w z N t l h : Fin n}

open Propositional (law)
open MP (sat satMap satDepth)
open Rejection.Term (tripleMap)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open MP.Witness.Reach (Base)
open DecoderLookup (entryDepth iffF iffDepth)
open Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_number
  from Hub.ClassCost
variable {Δ : List (HF.Formula m)} {P : HF.Formula n}

variable {k k' : Nat}

private theorem taggedRename (f : Fin n → Fin m) (k : Nat) (a b : Fin n) :
    rename f (tagged k a b) = tagged k (f a) (f b) := by
  rw [tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
  rfl

theorem portUse (hk : k ≤ 28) (hl : k' ≤ 28) (p : Pf Γ (port k k' T s t i j) d)
    (ta : Pf Γ (tagged k a i) 0) (tb : Pf Γ (tagged k' b j) 0) :
    Pf Γ (equalAt T s t a b) (d+60) := by
  have sz := portDepth hk hl T s t i j
  have g := (p.allE a).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at g
  rw [port,depth] at sz
  have w := (g.allE b).enlarge (max_le le_rfl (fit (by
    rw [depth,depth_rename]
    rw [depth] at sz
    omega))) le_rfl
  rw [Line.rename_comp,rename,rename,equalMap] at w
  have eq : atSlot b ∘ Fin.cases 0 (Fin.succ ∘ atSlot a) =
      Fin.cases b (Fin.cases a id) := funext (Fin.cases rfl fun _ => rfl)
  rw [eq] at w
  rw [taggedRename,taggedRename] at w
  exact pad (ap (ap w ta) tb) (by omega)

theorem equalUse (p : Pf Γ (equalAt T s t a b) d) (v : Pf Γ (tripleF T a s x) e) :
    Pf Γ (tripleF T b t x) (max d e+6) := by
  have u := (p.allE x).enlarge (max_le le_rfl (fit (p:=equalAt T s t a b) (by rw [equalSize]; decide))) le_rfl
  rw [rename,tripleMap,tripleMap] at u
  exact pad (ap u v) (by omega)

theorem oldBoundUse (p : Pf Γ (oldBound T s t z) d) (v : Pf Γ (.mem i z) 0) :
    Pf Γ (port 0 0 T s t i i) (d+60) := by
  have u := (p.allE i).enlarge (max_le le_rfl (fit (p:=oldBound T s t z) (by have sz := matchSize z T z z s t; simp only [matchAt,depth_and] at sz; omega))) le_rfl
  rw [rename,rename,portMap] at u
  exact pad (ap u v) (by omega)

theorem oldHeadUse (p : Pf Γ (oldHead T s t z) d) (v : Pf Γ (empty i) 0) :
    Pf Γ (port 1 0 T s t i z) (d+60) := by
  have u := (p.allE i).enlarge (max_le le_rfl (fit (p:=oldHead T s t z) (by have sz := matchSize z T z z s t; simp only [matchAt,depth_and] at sz; omega))) le_rfl
  rw [rename,portMap] at u
  exact pad (ap u v) (by omega)

theorem oldFreeUse (p : Pf Γ (oldFree T s t N) d) (nj : Pf Γ (number j) 0)
    (step : Pf Γ (successor j i) 0) (lt : Pf Γ (.mem i N) 0) :
    Pf Γ (port 1 1 T s t i j) (d+60) := by
  have u := (p.allE j).enlarge (max_le le_rfl (fit (p:=oldFree T s t N) (by have sz := matchSize N T N N s t; simp only [matchAt,depth_and] at sz; omega))) le_rfl
  rw [rename,Line.rename_number,rename] at u
  have g := ap u nj
  have w := (g.allE i).enlarge (max_le le_rfl (fit (by
    rw [depth,depth_rename]
    have sp := portDepth (k:=1) (k':=1) (by decide) (by decide)
      T.succ.succ s.succ.succ t.succ.succ 0 1
    have st : depth (successor (1 : Fin (n+2)) 0) = 7 := rfl
    simp only [depth]
    omega))) le_rfl
  rw [Line.rename_comp,rename,rename,rename,portMap] at w
  exact pad (ap (ap w step) lt) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignUse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflPush
section






/-! # Extending the common free and bound slots by a new stack head -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {A B C L M s z b τ : Fin n} {insert form : Bool}
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Unary.Alignment (equalAt equalMap equalUse Push readAgree belowCases withTagZero)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {h w s' t' : Fin n}

theorem shiftSame (p : Pf Γ (same T s t a b) d)
    (l : Pf Γ (equalAt T s' s i a) e) (r : Pf Γ (equalAt T t' t j b) e) :
    Pf Γ (same T s' t' i j) (max d e+32) := by
  refine sameIntro (d:=max d e+20) ?_
  intro m Δ g ext u v pu pv
  have pl := carry ext l
  have pr := carry ext r
  have q := carry ext p
  rw [equalMap] at pl pr
  rw [sameMap] at q
  exact pad (sameUse q (equalUse pl pu) (equalUse pr pv)) (by omega)

theorem extendFree (C : Push Γ U T h s t s' t') (p : Pf Γ (free T s t) 72) :
    Pf Γ (free T s' t') (2^232+46) := by
  refine freeIntro (d:=2^232+32) ?_
  intro m Δ f e i a ni na tag
  have F := C.map e
  have q := carry e p
  rw [freeMap] at q
  have l : Term.SameLookup Δ (f s') (f s) a a := Vac.explicitTail F.base F.ground (pad F.left (by decide)) F.paid ni tag
  have r : Term.SameLookup Δ (f t') (f t) a a := Vac.explicitTail F.base F.ground (pad F.right (by decide)) F.paid ni tag
  have t := readAgree F.base F.ground F.terms F.ut' F.ut (by decide) tag tag r
  exact shiftSame (atFree q ni na tag) (F.dropVal (by decide) tag tag l) t

theorem extendPred (C : Push Γ U T h s t s' t') (p : Pf Γ (bound T s t z) 96)
    (ni : Pf Γ (number i) 0) (step : Pf Γ (successor i j) 0) (lt : Pf Γ (.mem i z) 0)
    (tag : Pf Γ (tagged 0 a j) 0) :
    Pf Γ (same T s' t' a a) (2^232+10032) := by
  refine withTagZero (P:=same T s' t' a a) (d:=2^232+32) C.base
    (pad ni (by decide)) ((sameSize ..).le.trans (by decide)) ?_
  intro m Δ f e c nc tc
  rw [sameMap]
  have F := C.map e
  have q := carry e p
  rw [boundMap] at q
  have ta := MP.Tag.mapTag e tag
  have n := MP.numMap e ni
  have u : Pf Δ (successor (f i) (f j)) 0 := carry e step
  have l : Term.SameLookup Δ (f s') (f s) (f a) c := Unary.Lookup.boundTail F.base F.ground (pad F.left (by decide)) F.paid n u ta tc
  have r : Term.SameLookup Δ (f t') (f t) (f a) c := Unary.Lookup.boundTail F.base F.ground (pad F.right (by decide)) F.paid n u ta tc
  have t := readAgree F.base F.ground F.terms F.ut' F.ut (by decide) ta tc r
  exact shiftSame (atBound q (carry e lt) nc tc) (F.dropVal (by decide) ta tc l) t

theorem extendHead (C : Push Γ U T h s t s' t')
    (zero : Pf Γ (empty i) 0) (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a i) 0) :
    Pf Γ (same T s' t' a a) (2^232+32) := by
  have rule : Head := by
    intro m Θ U T v t s a z A G paid terms live head stack na tag zero
    exact Unary.Lookup.top A G paid terms live head stack na tag zero
  refine sameIntro (d:=2^232+20) ?_
  intro m Δ g e u v pu pv
  have F := C.map e
  have t := MP.Tag.mapTag e tag
  have n := MP.numMap e na
  have o := carry e zero
  have l := headValue rule F.base F.ground F.paid F.terms F.us' F.head
    (pad F.left (by decide)) n t o pu
  have r := headValue rule F.base F.ground F.paid F.terms F.ut' F.head
    (pad F.right (by decide)) n t o pv
  exact pad (Order.AtRank.trans (by decide) F.base.eq l
    (Order.AtRank.symm (by decide) F.base.eq r)) (by decide)

theorem extendAt (C : Push Γ U T h s t s' t') (p : Pf Γ (bound T s t z) 96)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0) (lt : Pf Γ (.mem i w) 0)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a i) 0) :
    Pf Γ (same T s' t' a a) (2^232+10032+2^222) := by
  let E := empty i
  have ext := Force.addContext Γ E
  have j := extendHead (i:=i) (C.map ext) (get List.mem_cons_self) (extra E na) (extra E tag)
  refine belowCases (P:=same T s' t' a a) (d:=2^232+10032) C.base C.ground nz step lt
    ((sameSize ..).le.trans (by decide)) (pad j (by decide)) ?_
  intro Δ e ni st below
  have r := carry e p
  rw [boundMap] at r
  rw [sameMap]
  exact extendPred (C.map e) r ni st below (MP.Tag.mapTag e tag)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflPush

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflQuantBound
section


/-! # The bound-variable component under a binder

We split a code into zero or a successor by a separate arithmetic
derivation. Cutting its result into the semantic proof charges the
larger of their two heights, plus the cost of the cut.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {A B C L M s z b τ : Fin n} {insert form : Bool}
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Unary.Alignment (equalAt equalMap equalUse Push readAgree belowCases withTagZero)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {h w s' t' : Fin n}

open Unary.Alignment (takeBoth indexNumber belowPred)
open DecoderArithmetic.Commutative (pred decompose casesF)

private theorem earlierSlot (C : Push Γ U T h s t s' t') (p : Pf Γ (bound T s t z) 96)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0) (lt : Pf Γ (.mem i w) 0)
    (tag : Pf Γ (tagged 0 a i) 0) :
    Move Γ (pred i) (same T s' t' a a) (2^232+20134) := by
  intro small sq
  let R := pred i
  refine Recognize.close small sq ?_
  refine takeBoth (Q:=same T s' t' a a) (d:=2^232+20032) (e:=0)
    (get List.mem_cons_self) (small.trans (by decide)) sq ?_
  intro Δ f nj st
  have e := Force.comp (Force.addContext Γ R) f
  let B := HF.Formula.mem 0 z.succ
  have v := belowPred (C.ground.map e) (MP.numMap e nz) (w:=w.succ) (carry e step)
    (i:=i.succ) (carry e lt) st
  have j := Force.comp e (Force.addContext Δ B)
  have r := carry j p
  rw [boundMap] at r
  rw [sameMap]
  have u := extendPred (C.map j) r (extra B nj) (extra B st)
    (get List.mem_cons_self) (MP.Tag.mapTag j tag)
  exact u.inlineProof v

private theorem extendSlot (C : Push Γ U T h s t s' t') (p : Pf Γ (bound T s t z) 96)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0) (lt : Pf Γ (.mem i w) 0)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a i) 0) :
    Pf Γ (same T s' t' a a) (2^232+20200) := by
  let N := number i
  have F := (C.base.map (Force.addContext Γ N)).facts
  have r := decompose (x:=i) F.data F.compare F.left F.addInd F.ind
    (AddSeed.get List.mem_cons_self)
  have cases := (r.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (indexNumber C.ground nz step lt)
  have head : Move Γ (empty i) (same T s' t' a a) (2^232+34) := by
    intro a b
    let E := empty i
    exact Recognize.close a b (extendHead (i:=i) (C.map (Force.addContext Γ E))
      (get List.mem_cons_self) (extra E na) (extra E tag))
  have z := Move.split head (earlierSlot C p nz step lt tag) (of_decide_eq_true rfl)
    ((sameSize ..).le.trans (by decide))
  exact pad (ap z cases) (by decide)

theorem extendBound (C : Push Γ U T h s t s' t') (p : Pf Γ (bound T s t z) 96)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0) :
    Pf Γ (bound T s' t' w) (2^232+20214) := by
  let P := HF.Formula.mem 0 w.succ
  let Q := number (0 : Fin (n+2))
  let R := tagged 0 (0 : Fin (n+2)) 1
  let H := P :: Γ.map (rename Fin.succ)
  let K := Q :: H.map (rename Fin.succ)
  have e := Force.comp (Strong.bind Γ P) (Force.comp (Strong.bind H Q) (Force.addContext K R))
  have l : Pf (R::K) (.mem 1 w.succ.succ) 0 :=
    extra R (Strong.raise Q (get (Γ:=H) (p:=P) List.mem_cons_self))
  have r := carry e p
  rw [boundMap] at r
  have v : Pf (R::K) (successor z.succ.succ w.succ.succ) 0 := carry e step
  have u := extendSlot (C.map e) r (MP.numMap e nz) v l
    (get (p:=Q) (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have sz := tagSmall 0 (by decide) (0 : Fin (n+2)) 1
  apply u.impI.impI.allI.impI.allI.enlarge _ le_rfl
  simp only [price,P,Q,R,depth,max_le_iff,DecoderLookup.numberDepth,sameSize,Strong.K]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflQuantBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflProp
section




/-! # Logical closure of the substitution table at propositional gates

The two sides may be evaluated on different assignments. The row for
each immediate subformula gives an equivalence at these assignments,
and both parent laws are applied in that same context.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
open Propositional (combine signed)

theorem linkage (p₁ : depth p ≤ 400) (q₁ : depth q ≤ 400)
    (left : Pf Γ (law (sat U D a s) p) d) (right : Pf Γ (law (sat U D b t) q) d)
    (w : Bi Γ p q Strong.K e) :
    Pf Γ (law (sat U D a s) (sat U D b t)) (max d e+120) := by
  have a₁ := fit (p:=law (sat U D a s) p) (by simp only [law,depth_and,depth,satDepth];omega)
  have b₁ := fit (p:=law (sat U D b t) q) (by simp only [law,depth_and,depth,satDepth];omega)
  have pq := max_le (le_refl Strong.K) (fit (p:=p.imp q) (by rw [depth];omega))
  have forward := w.forward.enlarge pq le_rfl
  have backward := w.backward.enlarge pq le_rfl
  let A := sat U D a s
  let B := sat U D b t
  have lr := ap (extra A (right.right b₁)) (ap (extra A forward)
    (ap (extra A (left.left a₁)) (get (d:=0) List.mem_cons_self)))
  have rl := ap (extra B (left.right a₁)) (ap (extra B backward)
    (ap (extra B (right.left b₁)) (get (d:=0) List.mem_cons_self)))
  have l := Recognize.close ((satDepth ..).le.trans (by decide)) ((satDepth ..).le.trans (by decide)) lr
  have r := Recognize.close ((satDepth ..).le.trans (by decide)) ((satDepth ..).le.trans (by decide)) rl
  exact pad (l.andI r (fit (by simp only [depth_and,depth,satDepth];decide))) (by omega)

theorem below {s t : Fin m} (g₁ : Force.extend g Γ Δ) (w : Pf Δ (aligned insert (g U) (g T) (g x) (g z) s t) 0)
    (child : Pf Γ (row insert true U T D x z a b) d) :
    Bi Δ (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t) Strong.K (d+34) := by
  have c := carry g₁ child
  rw [rowMap] at c
  have u : Pf Δ (law (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t)) (d+10) :=
    pad (rowUse c w) (by omega)
  have h := fit (p:=law (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t))
    (by simp only [law,depth_and,depth,satDepth];decide)
  exact Bi.ofProofs (u.left h) (u.right h)

theorem paired {op : Nat} (hop : op ∈ [5,6,7,8]) {r s : HF.Formula n}
    (x : Bi Γ p q Strong.K d) (y : Bi Γ r s Strong.K d) :
    Bi Γ (combine op p r) (combine op q s) Strong.K (d+26) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hop
  rcases hop with rfl|rfl|rfl|rfl
  · exact (x.and y).pad (by omega)
  · exact (x.or y).pad (by omega)
  · exact (x.imp y).pad (by omega)
  · exact (x.iff y).pad (by omega)

variable {h w j' i' : Fin n}

theorem stepBinary {op : Nat} (hop : op ∈ [5,6,7,8]) (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (ni : Pf Γ (number i) 512) (nj : Pf Γ (number j) 512)
    (label : Pf Γ (numeralF h op) 0) (outer : Pf Γ (pairF h r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (nb : Pf Γ (number b) 512) (ni' : Pf Γ (number i') 512) (nj' : Pf Γ (number j') 512)
    (label' : Pf Γ (numeralF w op) 0) (outer' : Pf Γ (pairF w τ b) 0) (inner' : Pf Γ (pairF i' j' τ) 0)
    (child₁ : Pf Γ (row insert true U T D x z i i') d)
    (child₂ : Pf Γ (row insert true U T D x z j j') d) :
    Pf Γ (row insert true U T D x z a b) (max d (2^232)+2400) := by
  refine rowIntro (d:=max d (2^232)+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := unpack u
  have p := Gate.binaryShort (D:=g D) op hop (A.map e) (G.map e) (pad l (by decide))
    (MP.numMap e na) (MP.numMap e ni) (MP.numMap e nj)
    (mapLit e label) (mapPair e outer) (mapPair e inner)
  have q := Gate.binaryShort (D:=g D) op hop (A.map e) (G.map e) (pad r (by decide))
    (MP.numMap e nb) (MP.numMap e ni') (MP.numMap e nj')
    (mapLit e label') (mapPair e outer') (mapPair e inner')
  have k := paired hop (below e u child₁) (below e u child₂)
  exact pad (linkage ((Gate.satCombineSize ..).trans (by decide))
    ((Gate.satCombineSize ..).trans (by decide)) p q k) (by omega)

theorem stepNeg (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (nh : Pf Γ (number h) 512) (ni : Pf Γ (number i) 512)
    (label : Pf Γ (numeralF h 4) 0) (outer : Pf Γ (pairF h i a) 0)
    (nb : Pf Γ (number b) 512) (nw : Pf Γ (number w) 512) (nj : Pf Γ (number j) 512)
    (label' : Pf Γ (numeralF w 4) 0) (outer' : Pf Γ (pairF w j b) 0)
    (child : Pf Γ (row insert true U T D x z i j) d) :
    Pf Γ (row insert true U T D x z a b) (max d (2^232)+2400) := by
  refine rowIntro (d:=max d (2^232)+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := unpack u
  have p := Gate.negShort (D:=g D) (A.map e) (G.map e) (pad l (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e label) (mapPair e outer)
  have q := Gate.negShort (D:=g D) (A.map e) (G.map e) (pad r (by decide))
    (MP.numMap e nb) (MP.numMap e nw) (MP.numMap e nj) (mapLit e label') (mapPair e outer')
  exact pad (linkage (by rw [depth,satDepth,depth];decide)
    (by rw [depth,satDepth,depth];decide) p q (below e u child).not) (by omega)

private theorem constantTo {v : Bool}
    (l : Pf Γ (signed v (sat U D a s)) (2^232+2048))
    (r : Pf Γ (signed v (sat U D b t)) (2^232+2048)) :
    Pf Γ ((sat U D a s).imp (sat U D b t)) (2^232+2096) := by
  let P := sat U D a s
  let Q := sat U D b t
  cases v
  · have x : Pf (P::Γ) (P.imp .bot) (2^232+2048) := extra P l
    have o := ap x (get (d:=0) List.mem_cons_self)
    apply (extra (Q.imp .bot) o).impI.classical.impI.enlarge _ (by decide)
    simp only [Strong.K,price,P,Q,depth,satDepth]
    decide
  · have x : Pf (P::Γ) Q (2^232+2048) := extra P r
    exact pad (Recognize.close ((satDepth ..).le.trans (by decide))
      ((satDepth ..).le.trans (by decide)) x) (by decide)

theorem stepConstant (v : Bool) (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (nh : Pf Γ (number h) 512) (ni : Pf Γ (number i) 512)
    (label : Pf Γ (numeralF h (if v then 1 else 0)) 0) (outer : Pf Γ (pairF h i a) 0)
    (zero : Pf Γ (numeralF i 0) 0) :
    Pf Γ (row insert true U T D x z a a) (2^232+2400) := by
  refine rowIntro (d:=2^232+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := unpack u
  have p := Gate.constantShort (D:=g D) v (A.map e) (G.map e) (pad l (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e label) (mapPair e outer)
    (mapLit e zero)
  have q := Gate.constantShort (D:=g D) v (A.map e) (G.map e) (pad r (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e label) (mapPair e outer)
    (mapLit e zero)
  exact pad ((constantTo p q).andI (constantTo q p)
    (fit (by simp only [depth_and,depth,satDepth];decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflProp

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflAtomic
section




/-! # Inversion of the atomic syntax inside a satisfaction diagram

Membership encodes terms as a terminated list. Equality uses a direct
pair. Both comparisons are forced by the outer label and cancellation
of each successive pair in the corresponding parse.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
  from Hub.ClassCost
local notation "memAt" => Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
variable {op : Nat} {h w i' j' : Fin n}

structure Atomic (Γ : List (HF.Formula n)) (op : Nat) (a i j : Fin n) : Prop where
  parent : Pf Γ (number a) 512
  left : Pf Γ (number i) 512
  right : Pf Γ (number j) 512
  code : ∃ h r p, Pf Γ (numeralF h op) 0 ∧ Pf Γ (pairF h r a) 0 ∧ Pf Γ (pairF i p r) 0 ∧
    (if op = 2 then ∃ o, Pf Γ (numeralF o 0) 0 ∧ Pf Γ (pairF j o p) 0 else p = j)

theorem Atomic.map (H : Atomic Γ op a i j) (e : Force.extend g Γ Δ) :
    Atomic Δ op (g a) (g i) (g j) := by
  obtain ⟨h,r,p,ht,out,inn,e'⟩ := H.code
  refine ⟨MP.numMap e H.parent,MP.numMap e H.left,MP.numMap e H.right,g h,g r,g p,
    mapLit e ht,mapPair e out,mapPair e inn,?_⟩
  by_cases v : op = 2 <;> simp only [v,↓reduceIte] at e' ⊢
  · obtain ⟨o,s,t⟩ := e'
    exact ⟨g o,mapLit e s,mapPair e t⟩
  · exact congrArg g e'

theorem Atomic.label (H : Atomic Γ op a i j) (C : MP.Context Γ U) (hk : op ≤ 28) :
    Gate.Label Γ U a op := by
  obtain ⟨h,r,_,ht,out,_⟩ := H.code
  exact Gate.Label.ofPair C (pad ht (by decide)) (pad out (by decide)) hk

theorem Atomic.shape (H : Atomic Γ 3 a i j) (C : MP.Context Γ U) :
    Equal.Shape Γ U a i j := by
  obtain ⟨h,r,p,ht,out,inn,e⟩ := H.code
  have w : p = j := e
  exact ⟨C,h,r,ht,out,w ▸ inn⟩

theorem Atomic.address (H : Atomic Γ 2 a i j) :
    ∃ h r o w, Address Γ 2 a i j o h r w ∧ Pf Γ (numeralF o 0) 0 := by
  obtain ⟨h,r,p,ht,out,inn,e⟩ := H.code
  rw [if_pos rfl] at e
  obtain ⟨o,s,t⟩ := e
  exact ⟨h,r,o,p,⟨pad ht (by decide),pad out (by decide),pad inn (by decide),
    pad t (by decide)⟩,s⟩

private theorem Atomic.finish (H : Atomic Γ 2 a i j) (C : MP.Context Γ U)
    (p : Pf Γ (pairF y v w) 48) (q : Pf Γ (MP.Tag.binary 2 a x w) 48) :
    Pf Γ (andF (.eq x i) (.eq y j)) (2^226) := by
  let P := pairF y v w
  have ext := Force.addContext Γ P
  obtain ⟨h,r,o,u,known,_⟩ := H.address
  have u : Pf (P::Γ) (andF (.eq x i) (.eq y j)) (2^226-64) := by
    refine pad (openCode (e:=2^225+24) (p:=andF (.eq x i) (.eq y j))
      (by decide) (extra P q) (of_decide_eq_true rfl) ?_) (by decide)
    intro m Δ g e h' r' l t m'
    have found : Address Δ 2 (g a) (g x) (g y) (g v) h' r' (g w) :=
      ⟨l,t,m',mapPair e (get List.mem_cons_self)⟩
    have f := Force.comp ext e
    obtain ⟨fi,fj,_⟩ := found.equal (known.map f) (C.map f)
    rw [Line.rename_and,rename,rename]
    exact fi.andI fj (of_decide_eq_true rfl)
  exact pad (u.inlineProof p) (by decide)

theorem Atomic.memIdentify (H : Atomic Γ 2 a i j) (C : MP.Context Γ U) :
    Move Γ (memAt a x y) (andF (.eq x i) (.eq y j)) (2^226+2+54+54) := by
  unfold Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
  refine Move.eliminate (Move.eliminate ?_)
  intro sp sq
  let P := andF (numeralF 1 0) (andF (pairF y.succ.succ 1 0)
    (MP.Tag.binary 2 a.succ.succ x.succ.succ 0))
  let Θ := Γ.map (rename Fin.succ)
  have j' : Force.extend Fin.succ Γ Θ := fun _ h => List.mem_map_of_mem h
  have e := Force.comp j' (Strong.bind Θ P)
  obtain ⟨_,u,_,sm⟩ := MP.parts (get (Γ:=P::Θ.map (rename Fin.succ))
    (p:=P) (d:=0) List.mem_cons_self) sp
  obtain ⟨l,r,_⟩ := MP.parts u sm
  rw [Line.rename_comp,Line.rename_and,rename,rename] at sq ⊢
  exact Recognize.close sp sq ((H.map e).finish (C.map e) l r)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflAtomic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflMeaning
section


/-! # Recovering term outputs and their comparison from the atomic diagram -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
  from Hub.ClassCost
local notation "memAt" => Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
local notation "atomTest" => Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
open private Equal.branches Equal.row Equal.rowMap Equal.compare
  from Hub.CodeRowLogicReflMatrix
variable {op : Nat} {h w i' j' : Fin n}

def rel (op : Nat) (u v : Fin n) : HF.Formula n := if op = 2 then .mem u v else .eq u v

theorem relSize (op : Nat) (u v : Fin n) : depth (rel op u v) = 0 := by
  unfold rel
  split <;> rfl

theorem relMap (g : Fin n → Fin m) (op : Nat) :
    rename g (rel op u v) = rel op (g u) (g v) := by
  unfold rel
  split <;> rfl

def meaning (op : Nat) (T s i j : Fin n) :=
  ex (ex (andF (tripleF T.succ.succ i.succ.succ s.succ.succ 1)
    (andF (tripleF T.succ.succ j.succ.succ s.succ.succ 0) (rel op 1 0))))

theorem meaningSize (op : Nat) (T s i j : Fin n) : depth (meaning op T s i j) ≤ 100 := by
  simp only [meaning,depth_ex,depth_and,GuardRewrite.Lookup.tripleDepth,relSize]
  decide

theorem meaningMap (g : Fin n → Fin m) (op : Nat) :
    rename g (meaning op T s i j) = meaning op (g T) (g s) (g i) (g j) := by
  simp only [meaning,Line.rename_ex,Line.rename_and,tripleMap,relMap]
  rfl

theorem Atomic.recognize (A : Atomic Γ op a i j) (C : MP.Context Γ U)
    (hk : op = 2 ∨ op = 3)
    (h : Pf Γ (Equal.branches a x y u v) 96)
    (small : depth (Equal.branches a x y u v) ≤ 2000) :
    Pf Γ (.eq x i) (2^226+200) ∧ Pf Γ (.eq y j) (2^226+200) ∧
    Pf Γ (rel op u v) (2^226+200) := by
  rcases hk with rfl|rfl
  · unfold Equal.branches at h small
    rw [DecoderLookup.orDepth] at small
    let P := andF (memAt a x y) (.mem u v)
    let Q := andF (MP.Tag.binary 3 a x y) (.eq u v)
    have sm : depth P ≤ 2000 := by unfold P;omega
    have bad : Pf (Q::Γ) .bot (2^225) := by
      obtain ⟨f,_⟩ := MP.parts (get (p:=Q) (d:=0) (Γ:=Q::Γ) List.mem_cons_self) (by omega)
      rw [← MP.Tag.binaryEq a] at f
      have L := (A.label C (by decide)).map (Force.addContext Γ Q)
      exact L.binary (D:=a) (x:=x) (y:=y) 3 (by decide) (by decide) (pad f (by decide))
    have nq := Recognize.close (by unfold Q;omega) (of_decide_eq_true rfl) bad
    have left : Pf Γ P (2^225+40) := by
      have r := ap (extra (P.imp .bot) h) (get (p:=P.imp .bot) (d:=0) List.mem_cons_self)
      apply (ap (extra _ nq) r).impI.classical.enlarge _ (by decide)
      simp only [price,Strong.K,depth];omega
    obtain ⟨read,mem,s,_⟩ := MP.parts left sm
    have fields := ap (A.memIdentify C s (of_decide_eq_true rfl)) read
    exact ⟨pad (fields.left (of_decide_eq_true rfl)) (by decide),
      pad (fields.right (of_decide_eq_true rfl)) (by decide),pad mem (by decide)⟩
  · exact Equal.compare (A.shape C) h small

private theorem Atomic.capture (A : Atomic Γ op a i j) (C : MP.Context Γ U)
    (hk : op = 2 ∨ op = 3) :
    Move Γ (Equal.row T s a x y u v) (meaning op T s i j) (2^227+74) := by
  intro l r
  let P := Equal.row T s a x y u v
  have h : Pf (P :: Γ) P 0 := get List.mem_cons_self
  obtain ⟨_,w,_,r'⟩ := MP.parts h l
  obtain ⟨_,b,_,s'⟩ := MP.parts w r'
  obtain ⟨tr,c,_,w'⟩ := MP.parts b s'
  obtain ⟨right,br,_,sb⟩ := MP.parts c w'
  have e := Force.addContext Γ P
  have E := (C.map e).env
  obtain ⟨lx,ry,test⟩ := (A.map e).recognize (C.map e) hk br sb
  have left := Equal.moveRow E lx (pad (Order.AtRank.refl (by decide) E u) (by decide))
    (pad tr (by decide))
  have rr := Equal.moveRow E ry (pad (Order.AtRank.refl (by decide) E v) (by decide))
    (pad right (by decide))
  have out : Build (P :: Γ) (meaning op T s i j) Strong.K (2^227+72) := by
    unfold meaning
    apply Build.two u v
    rw [Line.rename_and,tripleMap,Line.rename_and,tripleMap,relMap]
    exact (done left).and ((done rr).and (done test))
  exact Recognize.close l r (out (fit (by omega)))

theorem Atomic.unfolded (A : Atomic Γ op a i j) (C : MP.Context Γ U)
    (hk : op = 2 ∨ op = 3) :
    Move Γ (rename (three s a T) atomTest)
      (meaning op T s i j) (2^227+74+54+54+54+54) := by
  change Move Γ (rename (three s a T) (ex (ex (ex (ex (Equal.row 6 4 5 3 2 1 0)))))) _ _
  simp only [Line.rename_ex,Equal.rowMap]
  refine Move.eliminate (Move.eliminate (Move.eliminate (Move.eliminate ?_)))
  simp only [meaningMap]
  have fresh {m} (H : List (HF.Formula m)) :
      Force.extend Fin.succ H (H.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have e := Force.comp (fresh Γ) (Force.comp (fresh _) (Force.comp (fresh _) (fresh _)))
  exact Atomic.capture (T:=T.succ.succ.succ.succ) (s:=s.succ.succ.succ.succ)
    (x:=3) (y:=2) (u:=1) (v:=0) (A.map e) (C.map e) hk

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflMeaning

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflPack
section


/-! # Constructing a diagram entry from a valuation of its two terms -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
  from Hub.ClassCost
local notation "memAt" => Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
local notation "atomTest" => Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
open private Equal.branches Equal.row Equal.rowMap Equal.compare
  from Hub.CodeRowLogicReflMatrix
variable {op : Nat} {h w i' j' : Fin n}

theorem Atomic.memTag (H : Atomic Γ 2 a i j) : Pf Γ (memAt a i j) 144 := by
  obtain ⟨h,r,p,tag,out,idx,t⟩ := H.code
  rw [if_pos rfl] at t
  obtain ⟨o,e,tail⟩ := t
  have w : Build Γ (MP.Tag.binary 2 a i p) Strong.K 72 := by
    apply Build.one (d:=60) r
    rw [Line.rename_and,Line.rename_pair,tagged,Line.rename_ex,
      Line.rename_and,Line.rename_num,Line.rename_pair]
    exact (done idx).and (done (Gate.taggedAt (by decide) tag out))
  have sm := MP.Tag.tagSize (k:=2) (by decide) a.succ 0
  have v : Pf Γ (MP.Tag.binary 2 a i p) 72 :=
    w (fit (by rw [MP.Tag.binary,depth_ex,depth_and,MP.Tag.size]; omega))
  have c : Build Γ (memAt a i j) Strong.K 144 := by
    apply Build.two (d:=120) o p
    rw [Line.rename_and,Line.rename_num,Line.rename_and,Line.rename_pair,
      Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt,Line.rename_ex,
      Line.rename_and,Line.rename_pair,tagged,Line.rename_ex,Line.rename_and,
      Line.rename_num,Line.rename_pair]
    exact (done e).and ((done tail).and (done v))
  apply c
  apply fit
  have o := MP.Tag.tagSize (k:=2) (by decide) a.succ.succ.succ 0
  have z := literalSizeAll (1 : Fin (n+2)) 0
  simp only [Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt,
    Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt,depth_ex,depth_and,MP.Tag.size]
  omega

theorem Atomic.construct (H : Atomic Γ op a i j)
    (hk : op = 2 ∨ op = 3) (ok : Pf Γ (rel op u v) 48) :
    Trail.Fits Γ (Equal.branches a i j u v) 224 := by
  unfold Equal.branches
  rcases hk with rfl|rfl
  · exact ((Trail.done H.memTag).and (Trail.done (a:=.mem u v) ok) |>.left _).pad (by decide)
  · obtain ⟨h,r,p,tag,out,inn,e⟩ := H.code
    have e' : p = j := e
    subst p
    exact ((Trail.done (Gate.eqBinary tag out inn)).and
      (Trail.done (a:=.eq u v) ok) |>.right _).pad (by decide)

def tuple (op : Nat) (T s i j u v : Fin n) :=
  andF (tripleF T i s u) (andF (tripleF T j s v) (rel op u v))

theorem Atomic.packed (H : Atomic Γ op a i j) (hk : op = 2 ∨ op = 3) :
    Move Γ (tuple op T s i j u v) (rename (three s a T) atomTest) 700 := by
  intro l r
  let P := tuple op T s i j u v
  have e := Force.addContext Γ P
  have h : Pf (P::Γ) P 0 := get List.mem_cons_self
  obtain ⟨lu,z,_,sm⟩ := MP.parts h l
  obtain ⟨rv,test,_⟩ := MP.parts z sm
  have t : Trail.Fits (P::Γ) (Equal.row T s a i j u v) (512+48) :=
    (Trail.done (extra P H.left)).and ((Trail.done (extra P H.right)).and
      ((Trail.done lu).and ((Trail.done rv).and ((H.map e).construct hk test))))
  have p : Build (P::Γ) (rename (three s a T) atomTest) Strong.K (512+48+48) := by
    change Build _ (rename (three s a T) (ex (ex (ex (ex (Equal.row 6 4 5 3 2 1 0)))))) _ _
    simp only [Line.rename_ex,Equal.rowMap]
    apply Build.two i j
    rw [Line.rename_ex,Line.rename_ex,Equal.rowMap]
    apply Build.two u v
    rw [Equal.rowMap]
    intro _
    apply t
    have w : depth (rename (Fin.cases v (Fin.cases u (Fin.cases j (Fin.cases i (three s a T)))))
        (Equal.row 6 4 5 3 2 1 0)) ≤ 2^245 := by
      rw [depth_rename] at r ⊢
      change depth (ex (ex (ex (ex (Equal.row 6 4 5 3 2 1 0))))) ≤ 2000 at r
      simp only [depth_ex] at r
      omega
    rw [Equal.rowMap] at w
    exact w
  exact pad (Recognize.close l r (p (fit (by omega)))) (by decide)

theorem Atomic.enter (H : Atomic Γ op a i j) (hk : op = 2 ∨ op = 3) :
    Move Γ (meaning op T s i j) (rename (three s a T) atomTest) (700+54+54) := by
  refine Move.eliminate (Move.eliminate ?_)
  have fresh {m} (B : List (HF.Formula m)) :
      Force.extend Fin.succ B (B.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have e := Force.comp (fresh Γ) (fresh _)
  rw [Line.rename_comp,Line.rename_comp,SetArithmetic.three_map]
  exact Atomic.packed (T:=T.succ.succ) (s:=s.succ.succ) (u:=1) (v:=0) (H.map e) hk

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflPack

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflLaw
section


/-! # Atomic satisfaction on a pair of assignments -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
  from Hub.ClassCost
local notation "memAt" => Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
local notation "atomTest" => Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
open private Equal.branches Equal.row Equal.rowMap Equal.compare
  from Hub.CodeRowLogicReflMatrix
variable {op : Nat} {h w i' j' : Fin n}

open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Unary.Alignment (equalAt equalMap equalUse)
open GuardRewrite (Bi)
variable {ρ : Fin 6 → Fin n}

theorem Atomic.lawOf (A : Base Γ) (G : Ground Γ (ρ 2)) (B : Children.Frame Γ ρ)
    (live : Pf Γ (.mem s (ρ 2)) 8192) (hk : op = 2 ∨ op = 3) (H : Atomic Γ op a i j) :
    Pf Γ (law (sat (ρ 2) (ρ 3) a s) (meaning op (ρ 4) s i j)) (2^232+8192) := by
  obtain ⟨_,_,_,tag,out,_⟩ := H.code
  have truth := Gate.atomShort (D:=ρ 3) A G live H.parent hk tag out
  have sm := fit (p:=law (sat (ρ 2) (ρ 3) a s) (entry (ρ 3) a s)) (by
    simp only [law,depth_and,depth,satDepth,DecoderLookup.entryDepth]
    decide)
  have sz : depth (rename (three s a (ρ 4)) atomTest) ≤ 2000 := by
    rw [depth_rename]
    decide +kernel
  have f := Equal.readDiagram B live H.parent
  have b := Quantified.readDiagram B live (pad H.parent (by decide))
  have h := meaningSize op (ρ 4) s i j
  have l := H.unfolded (Gate.baseContext A G) hk sz (h.trans (by decide))
  have r := H.enter hk (h.trans (by decide)) sz
  let P := sat (ρ 2) (ρ 3) a s
  let Q := meaning op (ρ 4) s i j
  have u := ap (extra P l) (ap (extra P f)
    (ap (extra P (truth.left sm)) (get (d:=0) List.mem_cons_self)))
  have v := ap (extra Q (truth.right sm)) (ap (extra Q b)
    (ap (extra Q r) (get (d:=0) List.mem_cons_self)))
  have u' := Recognize.close ((satDepth ..).le.trans (by decide)) (h.trans (by decide)) u
  have v' := Recognize.close (h.trans (by decide)) ((satDepth ..).le.trans (by decide)) v
  exact pad (u'.andI v' (fit (by simp only [depth_and,depth,satDepth];omega))) (by decide)

private theorem forwardAt (l : Pf Γ (equalAt T s t i i') d)
    (r : Pf Γ (equalAt T s t j j') d) :
    Move Γ (tuple op T s i j u v) (meaning op T t i' j') (d+160) := by
  intro f q
  let P := tuple op T s i j u v
  obtain ⟨left,g,_,sm⟩ := MP.parts (get (d:=0) (p:=P) (Γ:=P::Γ) List.mem_cons_self) f
  obtain ⟨right,test,_⟩ := MP.parts g sm
  have w : Build (P::Γ) (meaning op T t i' j') Strong.K
      (max (max d 24+6) (max (max d 48+6) 48+24)+24+24) := by
    apply Build.two u v
    rw [Line.rename_and,tripleMap,Line.rename_and,tripleMap,relMap]
    exact (done (equalUse (extra P l) left)).and
      ((done (equalUse (extra P r) right)).and (done test))
  exact pad (Recognize.close f q (w (fit (by omega)))) (by omega)

theorem transferMeaning (op : Nat) (l : Pf Γ (equalAt T s t i i') d)
    (r : Pf Γ (equalAt T s t j j') d) :
    Pf Γ ((meaning op T s i j).imp (meaning op T t i' j')) (d+268) := by
  have w : Move Γ (meaning op T s i j) (meaning op T t i' j') (d+160+54+54) := by
    refine Move.eliminate (Move.eliminate ?_)
    have fresh {m} (H : List (HF.Formula m)) :
        Force.extend Fin.succ H (H.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
    have e := Force.comp (fresh Γ) (fresh _)
    have L := carry e l
    have R := carry e r
    rw [equalMap] at L R
    rw [meaningMap,meaningMap]
    exact forwardAt (u:=1) (v:=0) L R
  exact w ((meaningSize ..).trans (by decide)) ((meaningSize ..).trans (by decide))

theorem Atomic.compare (A : Base Γ) (G : Ground Γ (ρ 2)) (B : Children.Frame Γ ρ)
    (ls : Pf Γ (.mem s (ρ 2)) 8192) (lt : Pf Γ (.mem t (ρ 2)) 8192)
    (hk : op = 2 ∨ op = 3) (left : Atomic Γ op a i j) (right : Atomic Γ op b i' j')
    (f : Pf Γ (equalAt (ρ 4) s t i i') d) (f' : Pf Γ (equalAt (ρ 4) t s i' i) d)
    (g : Pf Γ (equalAt (ρ 4) s t j j') d) (g' : Pf Γ (equalAt (ρ 4) t s j' j) d) :
    Pf Γ (law (sat (ρ 2) (ρ 3) a s) (sat (ρ 2) (ρ 3) b t)) (max d (2^232)+9000) := by
  have w := Bi.ofProofs (transferMeaning op f g) (transferMeaning op f' g')
  exact pad (linkage ((meaningSize ..).trans (by decide)) ((meaningSize ..).trans (by decide))
    (left.lawOf A G B ls hk) (right.lawOf A G B lt hk) w) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflLaw

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflAtom
section



/-! # The substitution theorem at membership and equality

Universal agreement of the two outputs, together with existence on
both sides, yields transport of each actual output in either direction.
The atomic comparison then applies to the two term positions separately.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Unary.Alignment (equalAt)
variable {ρ : Fin 6 → Fin n} {op : Nat} {i' j' : Fin n}

theorem reverseSame (A : Base Γ) (h : Pf Γ (same T s t a b) d) :
    Pf Γ (same T t s b a) (d+32) := by
  refine sameIntro (d:=d+20) ?_
  intro m Δ g e u v l r
  have p := carry e h
  rw [sameMap] at p
  exact pad (Order.AtRank.symm (by decide) (A.map e).eq (sameUse p r l)) (by omega)

private theorem moveValue (A : Base Γ) (k : Pf Γ (.eq v u) d) (h : Pf Γ (tripleF T b t v) 0) :
    Pf Γ (tripleF T b t u) (d+512) := by
  have w (i : Fin n) : Pf Γ (.eq i i) (d+5) :=
    pad (Order.AtRank.refl (by decide) A.eq i) (by omega)
  have f : Order.AtRank.Agree Strong.K Γ (Decoder.four T b t v) (Decoder.four T b t u) (d+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨w T,w T⟩
    · exact ⟨w b,w b⟩
    · exact ⟨w t,w t⟩
    · exact ⟨pad k (by omega),Order.AtRank.symm (by decide) A.eq k⟩
  have l := Order.AtRank.congr A.eq (tripleF 0 1 2 3) (of_decide_eq_true rfl) _ _ f (by omega)
  rw [tripleMap,tripleMap,GuardRewrite.Lookup.tripleDepth] at l
  exact pad (ap l h) (by omega)

theorem transferValue (A : Base Γ) (h : Pf Γ (same T s t a b) d)
    (v : Pf Γ (Term.total T b t) e) (src : Pf Γ (tripleF T a s u) 0) :
    Pf Γ (tripleF T b t u) (max d e+600) := by
  let P := tripleF T.succ b.succ t.succ 0
  let H := P :: Γ.map (rename Fin.succ)
  have r : Pf H P 0 := get List.mem_cons_self
  have ext := Strong.bind Γ P
  have q := carry ext h
  rw [sameMap] at q
  have l := Strong.raise P src
  rw [tripleMap] at l
  have z := Order.AtRank.symm (by decide) (A.map ext).eq (sameUse q l r)
  have out := moveValue (A.map ext) z r
  have w : Pf H (rename Fin.succ (tripleF T b t u)) (max d (max 0 0)+10+5+512) := by
    rw [tripleMap]; exact out
  exact pad (v.exE (q:=tripleF T b t u) (p:=P) w
    (by rw [price,depth_ex]; unfold P; rw [GuardRewrite.Lookup.tripleDepth];decide)
    (by rw [price,GuardRewrite.Lookup.tripleDepth]; decide)) (by omega)

private theorem projectSame (A : Base Γ) (h : Pf Γ (same T s t a b) d)
    (v : Pf Γ (Term.total T b t) e) :
    Pf Γ (equalAt T s t a b) (max d e+606) := by
  let P := tripleF T.succ a.succ s.succ 0
  have ext := Strong.bind Γ P
  have q := carry ext h
  have r := carry ext v
  rw [sameMap] at q
  rw [Term.totalMap] at r
  have out := transferValue (A.map ext) q r (u:=0) (get List.mem_cons_self)
  apply out.impI.allI.enlarge _ le_rfl
  simp only [P,price,depth,Strong.K,GuardRewrite.Lookup.tripleDepth]
  decide

theorem convert (A : Base Γ) (G : Ground Γ U) (paid : Order.closed n Term.law ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (ls : Pf Γ (.mem s U) 8192) (lt : Pf Γ (.mem t U) 8192)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512) (h : Pf Γ (same T s t a b) d) :
    Pf Γ (equalAt T s t a b) (max d (2^232)+4096) ∧
    Pf Γ (equalAt T t s b a) (max d (2^232)+4096) :=
  ⟨pad (projectSame A h (Term.totality A G paid terms lt nb)) (by omega),
    pad (projectSame A (reverseSame A h) (Term.totality A G paid terms ls na)) (by omega)⟩

theorem stepAtom (A : Base Γ) (G : Ground Γ (ρ 2)) (B : Children.Frame Γ ρ)
    (paid : Order.closed n Term.law ∈ Γ)
    (terms : Pf Γ (rename (two (ρ 2) (ρ 4)) Line.termsF) 8192)
    (hk : op = 2 ∨ op = 3) (left : Atomic Γ op a i j) (right : Atomic Γ op b i' j')
    (first : Pf Γ (row insert false (ρ 2) (ρ 4) (ρ 3) x z i i') d)
    (second : Pf Γ (row insert false (ρ 2) (ρ 4) (ρ 3) x z j j') d) :
    Pf Γ (row insert true (ρ 2) (ρ 4) (ρ 3) x z a b) (max d (2^232)+13500) := by
  refine rowIntro (d:=max d (2^232)+13490) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := unpack u
  have p := carry e first
  have q := carry e second
  rw [rowMap] at p q
  have P := DecoderArithmetic.Values.closedMap e paid
  have tm := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at tm
  have L := left.map e
  have R := right.map e
  have ls := pad l (show 24 ≤ 8192 by decide)
  have lt := pad r (show 48 ≤ 8192 by decide)
  obtain ⟨v,w⟩ := convert (A.map e) (G.map e) P tm ls lt L.left R.left (rowUse p u)
  obtain ⟨v',w'⟩ := convert (A.map e) (G.map e) P tm ls lt L.right R.right (rowUse q u)
  exact pad (Atomic.compare (A.map e) (G.map e) (B.map e)
    ls lt hk L R v w v' w') (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflAtom

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflQuantHole
section



/-! # Keeping the substituting term fixed across a new binder

The term's depth-zero comparison relates any two assignments which
agree on free variables. A stack and its one-element extension are
such a pair. Existence in the old stack then lets us move each output
of the new stack back to the old one. No such premise is needed for
a vacuous variable.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {A B C L M s z b τ : Fin n} {insert form : Bool}
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Unary.Alignment (equalAt equalMap equalUse Push readAgree belowCases withTagZero)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {h w s' t' : Fin n}

def Stationary (Γ : List (HF.Formula n)) (insert : Bool) (U T D x : Fin n) : Prop :=
  insert = true → ∃ o, Pf Γ (empty o) 0 ∧ Pf Γ (number x) 512 ∧
    Pf Γ (row false false U T D x o x x) 0

theorem Stationary.map (H : Stationary Γ insert U T D x) (e : Force.extend g Γ Δ) :
    Stationary Δ insert (g U) (g T) (g D) (g x) := by
  intro h
  obtain ⟨o,zero,nx,c⟩ := H h
  have r := carry e c
  rw [rowMap] at r
  exact ⟨g o,carry e zero,MP.numMap e nx,r⟩

theorem Stationary.drop (H : Stationary Γ true U T D x) (C : Push Γ U T h s t s' t')
    (paid : Order.closed n Term.law ∈ Γ) :
    Pf Γ (equalAt T t' t x x) (2^232+4096) := by
  obtain ⟨o,zero,nx,c⟩ := H rfl
  have fr : Pf Γ (free T t' t) (2^231+74) := by
    refine freeBy C.base C.ground C.terms C.ut' C.ut ?_
    intro m Δ f e i a ni ta
    have k := C.map e
    intro m' Θ g ext u
    exact Vac.explicitTail k.base k.ground (pad k.right (by decide)) k.paid ni ta ext u
  have u : Pf Γ (hole false T t' t o x) 2 :=
    (get (Γ:=.bot :: Γ) (p:=.bot) (d:=0) List.mem_cons_self).impI.enlarge
      (of_decide_eq_true rfl) le_rfl
  have q := zeroAlign zero C.ut' C.ut fr u
  have a := rowUse c q
  exact (convert C.base C.ground paid C.terms C.ut' C.ut nx nx a).1

theorem extendInserted (C : Push Γ U T h s t s' t')
    (p : Pf Γ (hole true T s t z x) 96)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0)
    (arg : Pf Γ (equalAt T t' t x x) (2^232+4096)) :
    Pf Γ (hole true T s' t' w x) (2^232+14136) := by
  refine withTagZero (P:=hole true T s' t' w x) (d:=2^232+4136) C.base
    nz ((holeSize ..).trans (by decide)) ?_
  intro m Δ f e c nc tc
  rw [holeMap]
  refine holeIntro (d:=2^232+4128) ?_
  intro k Θ g ext b _ tb
  have j := Force.comp e ext
  have F := C.map j
  have d := MP.Tag.mapTag ext tc
  have z' := carry j p
  have r := carry j arg
  rw [holeMap] at z'
  rw [equalMap] at r
  have next : Pf Θ (successor (g (f z)) (g (f w))) 0 := carry j step
  let Z := number (g (f z))
  have J := Force.addContext Θ Z
  have l : Term.SameLookup (Z::Θ) (g (f s')) (g (f s)) b (g c) :=
    Unary.Lookup.boundTail (F.base.map J) (F.ground.map J) (extra Z (pad F.left (by decide)))
      (.tail _ F.paid) (get List.mem_cons_self) (extra Z next) (extra Z tb) (extra Z d)
  have L := (F.map J).dropVal (by decide) (extra Z tb) (extra Z d) l
  have q : Pf Θ Z 512 := MP.numMap (f:=g ∘ f) j nz
  exact shiftSame (atHole z' (MP.numMap ext nc) d)
    (pad (L.inlineProof q) (by decide)) r

theorem extendHole (C : Push Γ U T h s t s' t') (paid : Order.closed n Term.law ∈ Γ)
    (H : Stationary Γ insert U T D x) (p : Pf Γ (hole insert T s t z x) 96)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0) :
    Pf Γ (hole insert T s' t' w x) (2^232+14136) := by
  cases insert
  · change Pf Γ (.imp .bot .bot) _ at p ⊢
    exact pad p (by decide)
  exact extendInserted C p nz step (H.drop C paid)

theorem extendAligned (C : Push Γ U T h s t s' t') (paid : Order.closed n Term.law ∈ Γ)
    (H : Stationary Γ insert U T D x) (p : Pf Γ (aligned insert U T x z s t) 0)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0) :
    Pf Γ (aligned insert U T x w s' t') (2^232+20310) := by
  obtain ⟨_,_,fr,bd,hd⟩ := unpack p
  have f := extendFree C fr
  have b := extendBound C bd nz step
  have r := extendHole C paid H hd nz step
  have out := (done C.us').and ((done C.ut').and ((done f).and ((done b).and (done r))))
  exact out (fit ((alignedSize ..).trans (by decide)))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflQuantHole

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftUnder
section





/-! # Comparing two formulae at a common bound value -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment.Lift
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get carry extra)
open MP (sat satMap satDepth)
open Propositional (law lawSize)
open HistoryAgreement.Graph (Ground within)
open Row.Rejection (onStacks onStacksSize onStacksMap liveStack vary)
open Rejection.Gate (atSomeStack atSomeStackSize atSomeStackMap)
open Rejection.Trail (Fits done)
open DecoderLookup (orderedDepth)
open MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open private Row.Rejection.chooseStack from Hub.CodeRowGateRejectKey
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {T N z x y U D a b s t h v w u : Fin n}

def Under (Γ : List (HF.Formula n)) (U D s t x y : Fin n) (d : Nat) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ h v w, Pf Δ (.mem h (f U)) 0 → Pf Δ (ordered h (f s) v) 0 →
      Pf Δ (ordered h (f t) w) 0 → Pf Δ (.mem v (f U)) 8192 → Pf Δ (.mem w (f U)) 8192 →
      Pf Δ (law (sat (f U) (f D) (f x) v) (sat (f U) (f D) (f y) w)) d

private theorem satLawSize (U D x y s t : Fin n) :
    depth (law (sat U D x s) (sat U D y t)) ≤ 814 :=
  lawSize (by rw [satDepth]; decide) (by rw [satDepth]; decide)

theorem Under.map (p : Under Γ U D s t x y d) (e : Force.extend f Γ Δ) :
    Under Δ (f U) (f D) (f s) (f t) (f x) (f y) d := fun k => p (Force.comp e k)

theorem Under.symm (p : Under Γ U D s t x y d) :
    Under Γ U D t s y x (d+48) := by
  intro m Δ f e h v w l r q mv mw
  have a := p e h w v l q r mw mv
  have k := fit ((satLawSize (f U) (f D) (f x) (f y) w v).trans (by decide))
  exact pad ((a.right k).andI (a.left k) (fit ((satLawSize ..).trans (by decide)))) (by omega)

theorem allE (p : Pf Γ (onStacks U D x s) 0)
    (member : Pf Γ (.mem h U) 0) (o : Pf Γ (ordered h s v) 0) :
    Pf Γ (sat U D x v) 6 := by
  have g := (p.allE h).enlarge (max_le le_rfl (fit ((onStacksSize ..).trans (by decide)))) le_rfl
  rw [rename,rename,rename,rename,Order.renameOrdered,satMap] at g
  have i := ((ap g member).allE v).enlarge (max_le le_rfl (fit (by
    simp only [depth,orderedDepth,satDepth]
    decide))) le_rfl
  rw [rename,Order.renameOrdered,satMap] at i
  exact ap i o

private theorem choose (G : Ground Γ U) (live : Pf Γ (.mem t U) 8192)
    (l : Pf Γ (.mem h U) 0) {Q : HF.Formula n} (sm : depth Q ≤ 500)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (ordered h.succ t.succ 0) 0 → Pf Δ (.mem 0 U.succ) 8192 →
      Pf Δ (rename Fin.succ Q) d) :
    Pf Γ Q (d+8400) := by
  have a := Row.Rejection.chooseStack G live l
  refine pad (takeBoth (d:=d) (Q:=Q) a (by
    simp only [depth_ex,depth_and,depth,orderedDepth]
    decide) (by omega) ?_) (by omega)
  intro Δ e l o
  exact go e o (pad l (by decide))

theorem allForward (G : Ground Γ U) (ls : Pf Γ (.mem s U) 8192)
    (lt : Pf Γ (.mem t U) 8192) (p : Under Γ U D s t x y d)
    (q : Pf Γ (onStacks U D x s) 0) : Pf Γ (onStacks U D y t) (d+18000) := by
  refine pad (vary (d:=d+8500) G lt ?_) (by omega)
  intro m Δ f e h w l o mw
  refine pad (choose (d:=d+25) (Q:=sat (f U) (f D) (f y) w) (G.map e)
    (carry e ls) l (by rw [satDepth]; decide) ?_) (by omega)
  intro Θ j r mv
  have i := Force.comp e j
  have b := carry j o
  rw [Order.renameOrdered] at b
  have g := p i h.succ 0 w.succ (carry j l) r b mv (carry j mw)
  have z := carry i q
  rw [onStacksMap] at z
  rw [satMap]
  have good := allE z (carry j l) r
  exact pad (ap (g.left (fit ((satLawSize ..).trans (by decide)))) good) (by omega)

theorem someIntro (l : Pf Γ (.mem h U) 0) (o : Pf Γ (ordered h t v) 0)
    (p : Pf Γ (sat U D y v) d) : Pf Γ (atSomeStack U D y t) (d+72) := by
  have r : Fits Γ (atSomeStack U D y t) (d+72) := by
    unfold atSomeStack
    apply Fits.some h
    rw [Line.rename_and,rename,Line.rename_ex,Line.rename_and,Order.renameOrdered,satMap]
    refine ((done l).and (e:=max 0 d + 24 + 12) ?_).pad (by omega)
    apply Fits.some v
    rw [Line.rename_and,Order.renameOrdered,satMap]
    exact (done o).and (done p)
  exact r ((atSomeStackSize ..).trans (by decide))

private theorem goSome (G : Ground Γ U) (ls : Pf Γ (.mem s U) 8192)
    (lt : Pf Γ (.mem t U) 8192) (p : Under Γ U D s t x y d)
    (l : Pf Γ (.mem h U) 0) (o : Pf Γ (ordered h s v) 0)
    (source : Pf Γ (sat U D x v) 0) : Pf Γ (atSomeStack U D y t) (d+18000) := by
  have lv := liveStack G ls l o
  let X := HF.Formula.mem v U
  have j := Force.addContext Γ X
  have z : Pf (X :: Γ) (atSomeStack U D y t) (d+8500) := by
    refine pad (choose (d:=d+25+72) (G.map j) (extra X lt) (extra X l)
      (atSomeStackSize ..) ?_) (by omega)
    intro Θ e k mw
    have r := carry (Force.comp j e) o
    rw [Order.renameOrdered] at r
    have w := carry (Force.comp j e) source
    rw [satMap] at w
    have m : Pf Θ (.mem v.succ U.succ) 8192 := carry e (get (p:=X) List.mem_cons_self)
    have law' := p (Force.comp j e) h.succ v.succ 0 (carry (Force.comp j e) l) r k m mw
    have out := ap (law'.left (fit ((satLawSize ..).trans (by decide)))) w
    rw [atSomeStackMap]
    exact someIntro (carry (Force.comp j e) l) k out
  exact pad (z.inlineProof lv) (by omega)

theorem someForward (G : Ground Γ U) (ls : Pf Γ (.mem s U) 8192)
    (lt : Pf Γ (.mem t U) 8192) (p : Under Γ U D s t x y d)
    (q : Pf Γ (atSomeStack U D x s) 0) : Pf Γ (atSomeStack U D y t) (d+18300) := by
  refine pad (takeBoth (Q:=atSomeStack U D y t) (d:=0+(d+18000)+100) q
    ((atSomeStackSize ..).trans (by decide))
    ((atSomeStackSize ..).trans (by decide)) ?_) (by omega)
  intro Δ j l o
  rw [atSomeStackMap]
  refine takeBoth (d:=d+18000) o (by
    simp only [depth_ex,depth_and,orderedDepth,satDepth]
    decide) ((atSomeStackSize ..).trans (by decide)) ?_
  intro Θ e order w
  have r := Force.comp j e
  rw [atSomeStackMap]
  exact goSome (h:=Fin.succ (0 : Fin (n+1))) (v:=0) (G.map r) (carry r ls) (carry r lt)
    (p.map r) (carry e l) order w

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment.Lift
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftUnder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftLift
section


/-! # Lifting agreement to universal and existential quantifiers -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment.Lift
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get carry extra)
open MP (sat satMap satDepth)
open Propositional (law lawSize)
open HistoryAgreement.Graph (Ground within)
open Row.Rejection (onStacks onStacksSize onStacksMap liveStack vary)
open Rejection.Gate (atSomeStack atSomeStackSize atSomeStackMap)
open Rejection.Trail (Fits done)
open DecoderLookup (orderedDepth)
open MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open private Row.Rejection.chooseStack from Hub.CodeRowGateRejectKey
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {T N z x y U D a b s t h v w u : Fin n}

private theorem stepHeight {a b i K : Nat} (le : a ≤ b) (se : b ≤ 20050)
    (fk : 30000 ≤ K) :
    max (2^232+2048+24) (max (i+a+2) (max (2^232+2048+24) 0 + 1) + 1) + 1 ≤
      max i (2^232) + K := by omega

private theorem endHeight (i w k : Nat) (h : w + 26 ≤ k) :
    max (i+w+2) (i+w+2) + 24 ≤ i+k := by omega

private theorem across {p q r l : HF.Formula n} (sp : depth p ≤ 500) (sq : depth q ≤ 500)
    (sr : depth r ≤ 500) (sl : depth l ≤ 500)
    (left : Pf Γ (law p r) (2^232+2048))
    (right : Pf Γ (law q l) (2^232+2048))
    (forward : Pf (r :: Γ) l (d+e))
    (backward : Pf (l :: Γ) r (d+48+e)) (se : e ≤ 20000) :
    Pf Γ (law p q) (max d (2^232)+100000) := by
  have ini := fit ((lawSize (p:=p) (q:=r) (by omega) (by omega)).trans (by decide))
  have fin := fit ((lawSize (p:=q) (q:=l) (by omega) (by omega)).trans (by decide))
  have size : depth (law p q) ≤ 814 := lawSize (by omega) (by omega)
  have z : depth (r.imp l) ≤ 1000 := by rw [depth]; omega
  have w : depth (l.imp r) ≤ 1000 := by rw [depth]; omega
  have fr := (done forward).imp (z.trans (by decide))
  have bk := (done backward).imp (w.trans (by decide))
  have a := ap (extra p (left.left ini)) (get (d:=0) List.mem_cons_self)
  have b := ap (extra q (right.left fin)) (get (d:=0) List.mem_cons_self)
  have first : Pf (p :: Γ) q (max d (2^232)+30000) :=
    pad (ap (extra p (right.right fin)) (ap (extra p fr) a)) (stepHeight (b:=e) le_rfl (by omega) (by decide))
  have second : Pf (q :: Γ) p (max d (2^232)+30000) :=
    pad (ap (extra q (left.right ini)) (ap (extra q bk) b)) (by
      rw [Nat.add_assoc d 48 e]
      exact stepHeight (b:=48+e) le_rfl (by omega) (by decide))
  exact pad ((done first).imp.and (done second).imp (size.trans (by decide))) (endHeight _ _ _ (by decide))

theorem allLaw (A : Base Γ) (G : Ground Γ U)
    (ls : Pf Γ (.mem s U) 8192) (lt : Pf Γ (.mem t U) 8192)
    (na : Pf Γ (number a) 512) (nv : Pf Γ (number v) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF v 9) 0) (outer : Pf Γ (pairF v x a) 0)
    (nb : Pf Γ (number b) 512) (nw : Pf Γ (number w) 512) (ny : Pf Γ (number y) 512)
    (label : Pf Γ (numeralF w 9) 0) (other : Pf Γ (pairF w y b) 0)
    (step : Under Γ U D s t x y d) :
    Pf Γ (law (sat U D a s) (sat U D b t)) (max d (2^232)+100000) := by
  have l := Rejection.Gate.universalShort (D:=D) A G ls na nv nx tag outer
  have r := Rejection.Gate.universalShort (D:=D) A G lt nb nw ny label other
  let X := onStacks U D x s
  let Y := onStacks U D y t
  have f := Force.addContext Γ X
  have g := Force.addContext Γ Y
  exact across (d:=d) (e:=18000) (by rw [satDepth]; decide) (by rw [satDepth]; decide)
    (onStacksSize ..) (onStacksSize ..) l r
    (allForward (G.map f) (extra X ls) (extra X lt) (step.map f) (get List.mem_cons_self))
    (allForward (G.map g) (extra Y lt) (extra Y ls) (Under.symm (step.map g)) (get List.mem_cons_self))
    (by decide)

theorem someLaw (A : Base Γ) (G : Ground Γ U)
    (ls : Pf Γ (.mem s U) 8192) (lt : Pf Γ (.mem t U) 8192)
    (na : Pf Γ (number a) 512) (nv : Pf Γ (number v) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF v 10) 0) (outer : Pf Γ (pairF v x a) 0)
    (nb : Pf Γ (number b) 512) (nw : Pf Γ (number w) 512) (ny : Pf Γ (number y) 512)
    (label : Pf Γ (numeralF w 10) 0) (other : Pf Γ (pairF w y b) 0)
    (step : Under Γ U D s t x y d) :
    Pf Γ (law (sat U D a s) (sat U D b t)) (max d (2^232)+100000) := by
  have l := Rejection.Gate.existentialShort (D:=D) A G ls na nv nx tag outer
  have r := Rejection.Gate.existentialShort (D:=D) A G lt nb nw ny label other
  let X := atSomeStack U D x s
  let Y := atSomeStack U D y t
  have f := Force.addContext Γ X
  have g := Force.addContext Γ Y
  exact across (d:=d) (e:=18300) (by rw [satDepth]; decide) (by rw [satDepth]; decide)
    (atSomeStackSize ..) (atSomeStackSize ..) l r
    (someForward (G.map f) (extra X ls) (extra X lt) (step.map f) (get List.mem_cons_self))
    (someForward (G.map g) (extra Y lt) (extra Y ls) (Under.symm (step.map g)) (get List.mem_cons_self))
    (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment.Lift
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftLift
