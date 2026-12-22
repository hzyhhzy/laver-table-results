import Hub.CodeJointLowCut
import Hub.CodeJointReverseRows
import Hub.CodeGroundFrame
import Hub.ForcingCrossStep
import Hub.CodeJointLocalRow
import Hub.CodeRowTheory
import Hub.CodeSearchAdjoinPatch
import Hub.CodePermutationStep
import Hub.CodePermutationIndex
import Hub.CodeGroundReflection
import Hub.CodeForceCongruence
import Hub.CodeRowLogicSpecialDiv
import Hub.CodeSetOrderPairs

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLiftGraph
section



/-! # Fresh graph entries and transport of a refinement

An active child has low rank by the first-coordinate lemma even
when its parent is unclean. The upper endpoint of a refinement
is used only through the edge and its graph entry. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF belowF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf Site get ap pad carry comp addContext carryValid T K)
open Decide
open Atoms.EqLogic (carryActive)
open Atoms.Equation (side openOne)
open Order.Compose (Goal Hit done)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b B M g G F H : Fin n}
    {l l' r r' u u' v v' s s' J : Fin n}

namespace Lift

theorem short {P Q : HF.Formula n} (i : Pf Γ P d) (sp : depth P ≤ 100)
    (sq : depth Q ≤ 100)
    (go : ∀ {Ξ : List (HF.Formula n)}, Force.extend id Γ Ξ → Pf Ξ P 0 → Pf Ξ Q e) :
    Pf Γ Q (max d e+3) := by
  apply (i.cut (go (addContext Γ P) (get List.mem_cons_self))).enlarge _ (by omega)
  simp only [price,depth,K]; omega

theorem cond (t : Laws Γ w M F H) (v : Pf Γ (Force.valid w p) 512) :
    Pf Γ (ex (entry F.succ p.succ 0)) (U+3) := by
  refine short (e:=U) ((Laws.here t).low v) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_
  intro Δ i e
  exact (t i).conditions.total (pad e (by decide))

attribute [local irreducible] Atoms.EqLogic.active

theorem child (t : Data Γ w B M F H g G)
    (k : Pf Γ (.mem x M) U) (a : Pf Γ (Atoms.EqLogic.active w l u x) 512) :
    Pf Γ (ex (entry H.succ u.succ 0)) (U+6) := by
  have m := short (e:=2^102) (Q:=.mem u M) k (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (fun i e => Activity.child (w:=w.map id) (q:=l) (A:=x) (t:=u) (t.setup.frame.map i)
      (pad e (by decide)) (carryActive i a))
  refine short (e:=U) m (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ i e
  exact (t.laws i).names.total (pad e (by decide))

theorem refineAt (t : Laws Γ w M F H) (h : Pf Γ (lower w l p) 24)
    (a : Pf Γ (entry F l l') 0) (b : Pf Γ (entry F q p) 0) :
    Pf Γ (lower w l' q) (U+30) := by
  have c := Laws.here t
  have vl := pad (e:=512) (firstValid h) (by decide)
  have k := c.valid (pad a (by decide)) vl
  have e : Pf Γ (Force.edge w l p) 512 :=
    pad (h.right (of_decide_eq_true rfl)) (by decide)
  have z := c.conditions.back (pad b (by decide))
  refine short (e:=U+27) z (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ i q'
  refine short (e:=U+24) (carryValid i k)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Ξ j l''
  have ij := comp i j
  have f := (t ij).edge (pad (carry ij a) (by decide)) (pad (carry j q') (by decide))
    (carryValid ij vl) (pad l'' (by decide)) (Force.carryEdge ij e)
  exact l''.andI f (of_decide_eq_true rfl)

end Lift
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLiftGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLiftTriple
section


/-! # Transport of the response triple

The condition and right child move forward. The left child was
introduced during the challenge, so its available entry points
back to the source. Reverse only that entry in the triple proof. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF belowF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf Site get ap pad carry comp addContext carryValid T K)
open Decide
open Atoms.EqLogic (carryActive)
open Atoms.Equation (side openOne)
open Order.Compose (Goal Hit done)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b B M g G F H : Fin n}
    {l l' r r' u u' v v' s s' J : Fin n}

namespace Lift

theorem triple (t : Data Γ w B M F H g G) (h : Pf Γ (tripleF g s u v) 24)
    (cp : Pf Γ (entry F s s') 0) (cx : Pf Γ (entry H u' u) 0)
    (cy : Pf Γ (entry H v v') 0) : Pf Γ (tripleF G s' u' v') (U+12) := by
  have k := Laws.here t.laws
  have a := (k.conditions.ends (pad cp (by decide))).2
  have b := (k.names.ends (pad cx (by decide))).1
  have c := (k.names.ends (pad cy (by decide))).2
  have d := k.names.back (pad cx (by decide))
  refine short (e:=U+9) d (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ i e
  refine short (e:=U+6) (carry i a) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ j z
  have ij := comp i j
  refine short (e:=U+3) (carry ij b) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Ξ l m
  have ijl := comp ij l
  refine short (e:=U) (carry ijl c) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Λ r n'
  have f := comp ijl r
  have setup := t.setup.map f
  refine pad (codes (p:=s') (x:=u') (y:=v') (X:=tripleF G s' u' v') setup.frame
    setup.pair setup.zero (pad (carry (comp l r) z) (by decide))
    (pad (carry r m) (by decide)) (pad n' (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Ω φ p k z inner outer low
  rw [Order.Compose.renTriple]
  have fp := comp f p
  exact push (carried t.img fp) (carry fp h) (pad (carry fp cp) (by decide))
    (pad (carry (comp (comp (comp j l) r) p) e) (by decide))
    (pad (carry fp cy) (by decide)) inner outer low

end Lift
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLiftTriple

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLiftBinders
section


/-! # Introducing and using the five binders of a side -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF belowF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf Site get ap pad carry comp addContext carryValid T K)
open Decide
open Atoms.EqLogic (carryActive)
open Atoms.Equation (side openOne)
open Order.Compose (Goal Hit done)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b B M g G F H : Fin n}
    {l l' r r' u u' v v' s s' J : Fin n}

namespace Lift

theorem join (i : Pf Γ (lower w s r) d) (j : Pf Γ (Atoms.EqLogic.active w s v y) e)
    (t : Pf Γ (tripleF g s u v) e) :
    Pf Γ (reply w g r u y) (max d (e+36)+36) := by
  have z : Goal Γ (reply w g r u y) (max d (e+36)+36) := by
    apply Goal.witness s
    change Goal Γ (andF (lower w s r) (ex (andF (Atoms.EqLogic.active (w.map Fin.succ) s.succ 0 y.succ)
      (tripleF g.succ s.succ u.succ 0)))) _
    apply (done i).leftRight
    apply Goal.witness v
    exact ((done j).leftRight (done t)).raise (by omega)
  exact z ((replySize ..).trans (by decide))

theorem ask (h : Pf Γ (side w g p x y) 600) (i : Pf Γ (lower w l p) 512)
    (j : Pf Γ (Atoms.EqLogic.active w l u x) 512) (k : Pf Γ (lower w r l) 512) :
    Pf Γ (reply w g r u y) 609 := by
  have a := Hit.mk h ((Atoms.Equation.sideDepth ..).trans (by decide))
  have b := (a.atSlot l).ap i
  have c := (b.atSlot u).ap j
  exact ((c.atSlot r).ap k).pf

theorem introduce
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ l u r, Pf Δ (lower (w.map f) l (f p)) 0 → Pf Δ (Atoms.EqLogic.active (w.map f) l u (f x)) 0 →
        Pf Δ (lower (w.map f) r l) 0 → Pf Δ (reply (w.map f) (f g) r u (f y)) d) :
    Pf Γ (side w g p x y) (d+18) := by
  let A := Atoms.Equation.first w p
  let C := Atoms.Equation.leftChild w x
  let D := Atoms.Equation.second w
  have i := Order.added A Γ
  have j := Order.added C (A :: Γ.map (rename Fin.succ))
  have k := Order.added D (C :: (A :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
  have h := go (comp i (comp j k)) 2 1 0 (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have z : Goal Γ (side w g p x y) (d+18) := by
    apply Goal.all
    apply Goal.imp
    apply Goal.all
    apply Goal.imp
    apply Goal.all
    apply Goal.imp
    exact done h
  exact z ((Atoms.Equation.sideDepth ..).trans (by decide))

end Lift
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLiftBinders

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLiftReply
section



/-! # Mapping the two existential witnesses

After the source response has been opened, map its condition by F
and its active child by H. Keep the very same target child in the
activity proof and the image triple. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF belowF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf Site get ap pad carry comp addContext carryValid T K)
open Decide
open Atoms.EqLogic (carryActive)
open Atoms.Equation (side openOne)
open Order.Compose (Goal Hit done)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b B M g G F H : Fin n}
    {l l' r r' u u' v v' s s' J : Fin n}

namespace Lift

private theorem answerAt (t : Data Γ w B M F H g G)
    (cy : Pf Γ (entry H y b) 0) (fr : Pf Γ (entry F r' r) 0)
    (cu : Pf Γ (entry H u' u) 0) (low : Pf Γ (lower w s r) 24)
    (act : Pf Γ (Atoms.EqLogic.active w s v y) 24) (h : Pf Γ (tripleF g s u v) 24)
    (fs : Pf Γ (entry F s s') 0) (hv : Pf Γ (entry H v v') 0) :
    Pf Γ (reply w G r' u' b) (U+87) := by
  have l := refineAt t.laws low fs fr
  have q := triple t h fs cu hv
  refine short (e:=U+84) l (of_decide_eq_true rfl) (replySize ..) ?_
  intro Δ i e
  have k := (t.laws i).active (pad (carry i fs) (by decide)) (pad (carry i hv) (by decide))
    (pad (carry i cy) (by decide)) (pad (carryValid i (firstValid low)) (by decide))
    (pad (firstValid e) (by decide)) (pad (carryActive i act) (by decide))
  exact join (s:=s') (v:=v') e (pad k (by decide)) (carry i q)

theorem answer (t : Data Γ w B M F H g G)
    (cy : Pf Γ (entry H y b) 0) (fr : Pf Γ (entry F r' r) 0)
    (cu : Pf Γ (entry H u' u) 0) (low : Pf Γ (lower w s r) 24)
    (act : Pf Γ (Atoms.EqLogic.active w s v y) 24) (h : Pf Γ (tripleF g s u v) 24) :
    Pf Γ (reply w G r' u' b) (U+183) := by
  have z := cond t.laws (pad (firstValid low) (by decide))
  have ly := ((Laws.here t.laws).names.ends (pad cy (by decide))).1
  have n := child t ly (pad act (by decide))
  refine openOne (q:=reply w G r' u' b) (e:=U+135) z
    (of_decide_eq_true rfl) ((replySize ..).trans (by decide)) ?_
  intro Δ i fs
  rw [renReply]
  have hv : Pf Δ (ex (entry H.succ.succ v.succ.succ 0)) (U+6) := carry i n
  refine openOne (q:=reply (w.map Fin.succ) G.succ r'.succ u'.succ b.succ) (e:=U+87) hv
    (of_decide_eq_true rfl) ((replySize ..).trans (by decide)) ?_
  intro Θ j av
  rw [renReply]
  have k := comp i j
  have ak := carryActive k act
  exact answerAt (s':=1) (v':=0) (s:=s.succ.succ) (v:=v.succ.succ)
    (y:=y.succ.succ) (u:=u.succ.succ) (r:=r.succ.succ) (t.map k) (carry k cy) (carry k fr) (carry k cu)
    (carry k low) ak (carry k h) (carry j fs) av

end Lift
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLiftReply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLiftSource
section


/-! # Opening a source response and returning a target response -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF belowF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf Site get ap pad carry comp addContext carryValid T K)
open Decide
open Atoms.EqLogic (carryActive)
open Atoms.Equation (side openOne)
open Order.Compose (Goal Hit done)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b B M g G F H : Fin n}
    {l l' r r' u u' v v' s s' J : Fin n}

namespace Lift

theorem source (t : Data Γ w B M F H g G)
    (cy : Pf Γ (entry H y b) 0) (fr : Pf Γ (entry F r' r) 0)
    (cu : Pf Γ (entry H u' u) 0) (h : Pf Γ (reply w g r u y) 609) :
    Pf Γ (reply w G r' u' b) (U+279) := by
  let P := andF (lower (w.map Fin.succ) 0 r.succ)
    (ex (andF (Atoms.EqLogic.active ((w.map Fin.succ).map Fin.succ) 1 0 y.succ.succ)
      (tripleF g.succ.succ 1 u.succ.succ 0)))
  let Q := andF (Atoms.EqLogic.active ((w.map Fin.succ).map Fin.succ) 1 0 y.succ.succ)
    (tripleF g.succ.succ 1 u.succ.succ 0)
  have i := Order.added P Γ
  have j := Order.added Q (P :: Γ.map (rename Fin.succ))
  have k := comp i j
  have z := Hit.mk h ((replySize ..).trans (by decide))
  have low := z.opened.left.pf
  have v := z.opened.right
  have a := answer (s:=1) (v:=0) (y:=y.succ.succ) (b:=b.succ.succ)
    (u:=u.succ.succ) (u':=u'.succ.succ) (r:=r.succ.succ) (r':=r'.succ.succ)
    (t.map k) (carry k cy) (carry k fr) (carry k cu)
    (carry j low) v.opened.left.pf v.opened.right.pf
  refine z.elim (p:=reply w G r' u' b) (e:=U+231) ?_ ((replySize ..).trans (by decide))
  rw [renReply]
  refine v.elim (p:=reply (w.map Fin.succ) G.succ r'.succ u'.succ b.succ) (e:=U+183) ?_
  rw [renReply]
  exact done a

attribute [local irreducible] Atoms.EqLogic.active

theorem matched (t : Data Γ w B M F H g G)
    (cp : Pf Γ (entry F p q) 0) (cx : Pf Γ (entry H x a) 0)
    (cy : Pf Γ (entry H y b) 0) (h : Pf Γ (side w g p x y) 600)
    (left : Pf Γ (lower w l' q) 0) (act : Pf Γ (Atoms.EqLogic.active w l' u' a) 0)
    (right : Pf Γ (lower w r' l') 0)
    (fl : Pf Γ (entry F l' l) 0) (cu : Pf Γ (entry H u' u) 0)
    (fr : Pf Γ (entry F r' r) 0) :
    Pf Γ (reply w G r' u' b) (U+291) := by
  have d := refineAt t.laws (pad left (by decide)) fl cp
  have inv := (Laws.here t.laws).conditions.back (pad fl (by decide))
  have e := short (e:=U+30) (Q:=lower w r l) inv (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (fun i f => refineAt (l:=r') (l':=r) (p:=l') (q:=l) (Laws.map t.laws i)
      (pad (carry i right) (by decide)) (carry i fr) f)
  have rev := (Laws.here t.laws).names.back (pad cx (by decide))
  refine short (e:=U+288) d (of_decide_eq_true rfl) (replySize ..) ?_
  intro Δ i left'
  refine short (e:=U+285) (carry i rev) (of_decide_eq_true rfl) (replySize ..) ?_
  intro Θ j ca
  have k := comp i j
  have m := (t.laws k).active (pad (carry k fl) (by decide)) (pad (carry k cu) (by decide))
    (pad ca (by decide)) (pad (carryValid k (firstValid left)) (by decide))
    (pad (carryValid j (firstValid left')) (by decide)) (pad (carryActive k act) (by decide))
  refine short (e:=U+282) m ((Atoms.EqLogic.activeDepth ..).trans (by decide)) (replySize ..) ?_
  intro Ξ z c
  have kz := comp k z
  refine short (e:=U+279) (carry kz e) (of_decide_eq_true rfl) (replySize ..) ?_
  intro Λ o last
  have f := comp kz o
  have old := ask (l:=l) (r:=r) (u:=u) (w:=w) (p:=p) (x:=x) (y:=y) (g:=g)
    (carry f h) (pad (carry (comp (comp j z) o) left') (by decide))
    (pad (carryActive o c) (by decide)) (pad last (by decide))
  exact source (y:=y) (u:=u) (r:=r) (t.map f) (carry f cy) (carry f fr) (carry f cu) old

end Lift
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLiftSource

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLift
section


/-! # Transport of one arbitrary side of a certificate

Choose preimages of the two refinements and of the active child using
totality on the level. The parent entry gives the bound required for
that child. In particular the proof does not assume the old triple
has live operands or a valid upper endpoint. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF belowF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf Site get ap pad carry comp addContext carryValid T K)
open Decide
open Atoms.EqLogic (carryActive)
open Atoms.Equation (side openOne)
open Order.Compose (Goal Hit done)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b B M g G F H : Fin n}
    {l l' r r' u u' v v' s s' J : Fin n}

namespace Lift

theorem challenges (t : Data Γ w B M F H g G)
    (cp : Pf Γ (entry F p q) 0) (cx : Pf Γ (entry H x a) 0)
    (cy : Pf Γ (entry H y b) 0) (h : Pf Γ (side w g p x y) 600)
    (left : Pf Γ (lower w l' q) 0) (act : Pf Γ (Atoms.EqLogic.active w l' u' a) 0)
    (right : Pf Γ (lower w r' l') 0) :
    Pf Γ (reply w G r' u' b) (U+435) := by
  have l := cond t.laws (pad (firstValid left) (by decide))
  have low := ((Laws.here t.laws).names.ends (pad cx (by decide))).2
  have u := child t low (pad act (by decide))
  have r := cond t.laws (pad (firstValid right) (by decide))
  refine openOne (q:=reply w G r' u' b) (e:=U+387) l
    (of_decide_eq_true rfl) ((replySize ..).trans (by decide)) ?_
  intro Δ i fl
  rw [renReply]
  have exU : Pf Δ (ex (entry H.succ.succ u'.succ.succ 0)) (U+6) := carry i u
  refine openOne (q:=reply (w.map Fin.succ) G.succ r'.succ u'.succ b.succ)
    (e:=U+339) exU (of_decide_eq_true rfl) ((replySize ..).trans (by decide)) ?_
  intro Θ j cu
  rw [renReply]
  have k := comp i j
  have exR : Pf Θ (ex (entry F.succ.succ.succ r'.succ.succ.succ 0)) (U+3) := carry k r
  refine openOne (q:=reply (w.map (Fin.succ ∘ Fin.succ)) G.succ.succ r'.succ.succ
    u'.succ.succ b.succ.succ) (e:=U+291) exR (of_decide_eq_true rfl)
    ((replySize ..).trans (by decide)) ?_
  intro Ξ z fr
  rw [renReply]
  have f := comp k z
  let up := Fin.succ ∘ Fin.succ ∘ (Fin.succ : Fin n → Fin (n+1))
  have ak := carryActive f act
  exact matched (p:=up p) (q:=up q) (x:=up x) (a:=up a) (y:=up y) (b:=up b)
    (l':=up l') (u':=up u') (r':=up r') (l:=2) (u:=1) (r:=0)
    (t.map f) (carry f cp) (carry f cx) (carry f cy) (carry f h)
    (carry f left) ak (carry f right) (carry (comp j z) fl) (carry z cu) fr

theorem sideAt (t : Data Γ w B M F H g G)
    (cp : Pf Γ (entry F p q) 0) (cx : Pf Γ (entry H x a) 0)
    (cy : Pf Γ (entry H y b) 0) (h : Pf Γ (side w g p x y) 600) :
    Pf Γ (side w G q a b) (U+453) := by
  apply introduce (d:=U+435)
  intro m Δ f i l u r d c e
  exact challenges (p:=f p) (x:=f x) (y:=f y) (q:=f q) (a:=f a)
    (t.map i) (carry i cp) (carry i cx) (carry i cy) (carry i h) d c e

end Lift

open Lift (short U)

theorem sideOfLaws (s : Setup Γ w B M) (h : Laws Γ w M F H) : Side Γ w M F H := by
  intro m Δ f i g G p x y q a b img cp cx cy old
  have t : Lift.Data Δ (w.map f) (f B) (f M) (f F) (f H) g G :=
    ⟨s.map i,Laws.map h i,img⟩
  have sm : depth (side (w.map f) G q a b) ≤ 100 :=
    (Atoms.Equation.sideDepth ..).trans (by decide)
  refine pad (short (e:=U+459) cp (of_decide_eq_true rfl) sm ?_) (by decide)
  intro Θ j fp
  refine short (e:=U+456) (carry j cx) (of_decide_eq_true rfl) sm ?_
  intro Ξ l hx
  have k := comp j l
  refine short (e:=U+453) (carry k cy) (of_decide_eq_true rfl) sm ?_
  intro Λ z hy
  have u := comp k z
  exact Lift.sideAt (p:=p) (x:=x) (y:=y) (t.map u)
    (carry (comp l z) fp) (carry z hx) hy (carry u old)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLift

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryDirect
section



/-! # Sufficiency of a pure four-witness deduction at each refinement -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b t u J B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}
variable {d e : Nat} {X P : HF.Formula n}

open private setupLaws from Hub.CodeSearchProject
variable {Ω : List (HF.Formula 1)}

def Direct (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin 12 → Fin m},
    Force.extend f (site (full (inputs Ω))) Δ →
    ∀ W κ U b M, FamilySite.Data Δ (progressSite.map f) W κ U b M →
    Order.Frame Δ b (f progressSite.carrier) (f progressSite.order) →
    Pf Δ (Head.cofinal b) 48 →
    ∀ c L q r, Head.Level Δ b M c L → LowTag.Cut Δ q c L r →
      Pf Δ (Force.valid (progressSite.map f) q) 512 →
      Pf Δ (Force.valid (progressSite.map f) r) 512 →
      Pf Δ (.mem r L) (2^108) → Pf Δ (edge (progressSite.map f) q r) (2^239) →
      Produce Δ (progressSite.map f) M L q r

theorem construction (s : Direct Ω) : Construction Ω := by
  intro m Δ f i W κ U b M a o co c L q r l cut v vr small qr τ _ low
  have lws := (setupLaws (withCollection (base (full (inputs Ω))))).map i
  have ns := (setupNumbers (checks (full (inputs Ω)))).map i
  have u : Setup Δ (progressSite.map f) b M :=
    ⟨a.high,lws.pair,NumberCases.obtainZero lws.nums.seed,
      DecoderArithmetic.Values.closedMap i (retained Ω),ns.data,ns.closed⟩
  intro n Λ l' z
  refine produceWith ?_ (s i W κ U b M a o co c L q r l cut v vr small qr) low z
  intro k Θ g j F H laws
  exact operate laws (sideOfLaws (u.map j) laws)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryDirect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGroundUse
section




/-! # Using the registered laws for graph construction and numerical induction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundRules
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth ambient)
open Force (Pf K)

variable {n k d : Nat} {Γ : List (HF.Formula n)} {rs : List Rule}
  {P : HF.Formula (k+2)} {σ : Fin k → Fin n} {M : Fin n}

def graph (P : HF.Formula (k+2)) (a : k ≤ 8) (s : depth P ≤ 990) : List Rule :=
  [Rule.separate P (by omega) (s.trans (by decide)),
   Rule.separate (Greatest.envelope P) (by omega) (by rw [Greatest.depEnvelope]; omega)]

theorem Ready.greatest (h : Ready Γ rs) {a : k ≤ 8} {s : depth P ≤ 990}
    (i : graph P a s ⊆ rs) (mon : Pf Γ (Greatest.monotone P σ M) d) :
    Pf Γ (Greatest.existsGreatest P σ M) (d+330) := by
  have t := h.restrict i
  exact Greatest.derive a s (t _ (.head _)) (t _ (.tail _ (.head _))) mon

theorem Ready.positive (h : Ready Γ rs) {a : k ≤ 8} {s : depth P ≤ 990}
    (i : graph P a s ⊆ rs) (pos : Greatest.check true 1 P = true)
    (σ : Fin k → Fin n) (M : Fin n) :
    Pf Γ (Greatest.existsGreatest P σ M) (8 * depth P + 426) :=
  h.greatest i (Greatest.monotonicity s pos σ M)

/-- Immediate use before the rank hierarchy has been constructed.
Only the old slot assignments and the old facts are inputs. -/
theorem positiveOpened {ρ} (b : Supply GraphCollect.opened ρ Γ K d)
    (a : k ≤ 8) (s : depth P ≤ 990) (pos : Greatest.check true 1 P = true)
    (σ : Fin k → Fin n) (M : Fin n) :
    Source.Deduction GraphCollect.opened (ambient (Greatest.existsGreatest P σ M) ρ)
      K (max (2^253+4704) d + (8 * depth P + 426)) :=
  (opened (graph P a s)).run b
    ((ready (graph P a s) Γ).positive (List.Subset.refl _) pos σ M)

/-- The five-slot numerical Separation formula is also a ground
registration. The slot for its bounding set comes from the domain. -/
theorem Ready.strong (h : Ready Γ rs) {Q : HF.Formula 5} {τ : Fin 4 → Fin n}
    {s : depth (Strong.before Q) ≤ 1000} {X y : Fin n}
    (i : Rule.separate (Strong.before Q) (by decide) s ∈ rs)
    (step : Strong.Progressive Γ Q τ d) (env : Order.EqEnv Γ)
    (w : Strong.Domain Γ X) (t : Strong.Pf Γ (number y) 512) :
    Strong.Pf Γ (Strong.test Q τ y) (d+16384) :=
  step.induct env w s (h _ i) t

end Q5Bounds.Frontend.SetProof.GroundRules
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGroundUse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGroundActions
section



/-! # Using both graph equations under one assignment -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundRules
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open SetArithmetic (rename)
open Force (K Pf get pad)
open Greatest.Permutation (Target operator small useGraph carryGraph)
open private Line.rename_comp from Hub.ClassCost

variable {n d : Nat} {Γ : List (HF.Formula n)} {rs : List Rule}
  {Q : HF.Formula n} {t : Target}

def pairRules (t : Target) := graph (operator t) (by decide) (small t)
def actions := pairRules .condition ++ pairRules .name

theorem Ready.usePair (h : Ready Γ rs) (i : pairRules t ⊆ rs)
    (cap : price Q + 64 ≤ K) (M T : Fin n)
    (body : Pf (Greatest.Permutation.graph t 0 M.succ T.succ :: Γ.map (rename Fin.succ))
      (rename Fin.succ Q) d) : Pf Γ Q (max 8346 d + 48) := by
  have a := h.restrict i
  exact useGraph cap (a _ (.head _)) (a _ (.tail _ (.head _))) body

/-- The name operator receives the *actual* first graph as its
parameter. The body can use both equations and both maximality laws. -/
theorem Ready.withGraphs (h : Ready Γ rs) (i : actions ⊆ rs)
    (cap : price Q + 64 ≤ K) (M S : Fin n)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ F H, Pf Δ (Greatest.Permutation.graph .condition F (f M) (f S)) 0 →
        Pf Δ (Greatest.Permutation.graph .name H (f M) F) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max 8346 d + 96) := by
  have a : pairRules .condition ⊆ rs := fun _ j => i (List.mem_append_left _ j)
  have b : pairRules .name ⊆ rs := fun _ j => i (List.mem_append_right _ j)
  apply pad (h.usePair (d:=max 8346 d + 48) a cap M S ?_) (by omega)
  let g := Greatest.Permutation.graph .condition 0 M.succ S.succ
  let Δ := g :: Γ.map (rename Fin.succ)
  have u := Order.added g Γ
  have room : price (rename Fin.succ Q) + 64 ≤ K := by
    rw [price,GraphKit.depth_rename]
    exact cap
  apply (h.map u).usePair b room M.succ 0
  let j := Greatest.Permutation.graph .name 0 M.succ.succ 1
  have v := Order.added j Δ
  have first : Pf Δ g 0 := get List.mem_cons_self
  rw [Line.rename_comp]
  exact body (Force.comp u v) 1 0 (carryGraph v first) (get List.mem_cons_self)

end Q5Bounds.Frontend.SetProof.GroundRules
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGroundActions

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointGraphClose
section




/-! # Closing the actual graph and condition witnesses at a refinement -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
open Order.Compose (Hit Goal done)
open private renameId from Hub.CodeSetBlock
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q t z b c L M F H S : Fin n}

private theorem de (x y z : Fin n) : depth (entry x y z) = 24 := rfl

def common (w : Site n) (q t : Fin n) : HF.Formula n :=
  ex (andF (Force.valid (w.map Fin.succ) 0) (andF (edge (w.map Fin.succ) 0 q.succ)
    (edge (w.map Fin.succ) 0 t.succ)))

private theorem closeFour (a : Pf Γ (jointFacts w M L p t F H q z) d) :
    Pf Γ (witnesses w M L p t) (d+48) := by
  let v := Prepared.shiftSlots n 4
  let u := jointFacts (w.map v) (v M) (v L) (v p) (v t) 3 2 1 0
  let σ : Fin (n+4) → Fin n := Fin.cases z (Fin.cases q (Fin.cases H (Fin.cases F id)))
  have sub : Pf Γ (rename σ u) d := a
  have fin := Prepared.closeBlock (r:=n) (m:=4) (f:=σ) (u:=u) sub
    ((Nat.le_add_right _ 64).trans (witnessesPrice w M L p t))
  rw [show σ ∘ v = id from funext (fun i => rfl), renameId] at fin
  exact fin

private theorem packet (cp : Pf Γ (entry F p q) 0)
    (vq : Pf Γ (Force.valid w q) 0)
    (eq : Pf Γ (fixes H L) 0) (act : Pf Γ (rules w M F H) 0)
    (s : Pf Γ (common w q t) (35*T)) :
    Pf Γ (witnesses w M L p t) (35*T+250) := by
  let A := andF (Force.valid (w.map Fin.succ) 0)
    (andF (edge (w.map Fin.succ) 0 q.succ) (edge (w.map Fin.succ) 0 t.succ))
  have i := Order.added A Γ
  have h : Hit (A :: Γ.map (rename Fin.succ)) A 0 :=
    ⟨get List.mem_cons_self,by simp only [A,Force.valid,edge,de,depth_and,depth]; decide⟩
  have a := done (carry i eq) |>.leftRight (done (carry i act))
  have z := (done h.left.pf).leftRight
    ((done h.right.left.pf).leftRight ((done h.right.right.pf).leftRight a))
  have k := (done (carry i cp)).leftRight ((done (carryValid i vq)).leftRight z)
  have v := closeFour (w:=w.map Fin.succ) (M:=M.succ) (L:=L.succ)
    (F:=F.succ) (H:=H.succ) (p:=p.succ) (q:=q.succ) (z:=0) (t:=t.succ)
    (k (factsSize (w.map Fin.succ) M.succ L.succ p.succ t.succ F.succ H.succ q.succ 0))
  have size : price (common w q t) + 64 ≤ K := by
    simp only [price,K,common,Force.valid,edge,de,depth_ex,depth_and,depth]; decide
  exact pad (s.exE (q:=witnesses w M L p t) v size (witnessesPrice ..)) (by decide)

/-- Compatibility is required only for the actual image of p. -/
def MeetImage (Γ : List (HF.Formula n)) (w : Site n) (F p t : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q, Pf Δ (entry (f F) (f p) q) 0 → Pf Δ (Force.valid (w.map f) q) 0 →
      Pf Δ (common (w.map f) q (f t)) (35*T)

private theorem ruleDepth (w : Site n) (M F H : Fin n) : depth (rules w M F H) ≤ 430 := by
  have h := factsSize w M M F F F H F F
  simp only [jointFacts,depth_and] at h
  omega

private theorem getImage (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (fixes H L) 0) (act : Pf Γ (rules w M F H) 0)
    (meet : MeetImage Γ w F p t) :
    Pf Γ (witnesses w M L p t) (35*T+301) := by
  have laws : Laws Γ w M F H := allRules (w:=w) (M:=M) (F:=F) (H:=H)
    ⟨pad act (by decide),ruleDepth ..⟩
  have found := Lift.cond laws vp
  let A := entry F.succ p.succ 0
  let Δ := A :: Γ.map (rename Fin.succ)
  have i := Order.added A Γ
  have cp : Pf Δ A 0 := get List.mem_cons_self
  have v := (laws i).valid (q:=0) (pad cp (by decide)) (carryValid i vp)
  have j := addContext Δ (Force.valid (w.map Fin.succ) 0)
  have e := comp i j
  have m := meet e 0 (Order.extra _ cp) (get List.mem_cons_self)
  have both := packet (w:=w.map Fin.succ) (M:=M.succ) (H:=H.succ) (L:=L.succ)
    (p:=p.succ) (t:=t.succ) (F:=F.succ) (q:=0) (Order.extra _ cp) (get List.mem_cons_self)
    (carry e eq) (carry e act) m
  have out : Pf Δ (witnesses (w.map Fin.succ) M.succ L.succ p.succ t.succ) (35*T+253) := by
    have cap := witnessesPrice (w.map Fin.succ) M.succ L.succ p.succ t.succ
    apply (v.cut both).enlarge _ (by decide)
    simp only [price,K,depth,Force.valid] at cap ⊢
    omega
  exact found.exE (q:=witnesses w M L p t) out (by rw [price,depth_ex,de]; decide)
    (witnessesPrice ..)

/-- Three local deductions about the actual graphs chosen in the
refinement. No existential choice of an image is required here. -/
structure GraphFacts (Γ : List (HF.Formula n)) (w : Site n)
    (M L p t F H : Fin n) : Prop where
  action : Pf Γ (rules w M F H) (35*T)
  low : Pf Γ (fixes H L) (35*T)
  meet : MeetImage Γ w F p t

theorem GraphFacts.finish (a : GraphFacts Γ w M L p t F H)
    (vp : Pf Γ (Force.valid w p) 512) :
    Pf Γ (witnesses w M L p t) (35*T+307) := by
  have i := comp (addContext Γ (rules w M F H)) (addContext _ (fixes H L))
  have join : MeetImage (fixes H L :: rules w M F H :: Γ) w F p t := by
    intro m Δ f j
    exact a.meet (comp i j)
  have h := getImage (w:=w) (L:=L) (M:=M) (F:=F) (H:=H) (t:=t) (p:=p)
    (Order.extra _ (Order.extra _ vp)) (get List.mem_cons_self)
    (get (.tail _ List.mem_cons_self)) join
  have act := ruleDepth w M F H
  have cap := witnessesPrice w M L p t
  apply (a.action.cut ((Order.extra _ a.low).cut h)).enlarge _ (by decide)
  simp only [price,K,fixes,depth,de] at cap ⊢
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointGraphClose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointGraphDomain
section








/-! # Domain bounds and universal introduction at the two graph equations -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
open Order.Compose (Hit Goal done)
open private renameId from Hub.CodeSetBlock
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q t z b c L M F H S : Fin n}

open Order.Compose (up memOfIn ordOfReg)
open Greatest.Permutation (Target graph readEntry reportSmall carryGraph)
open GraphKit.Orders (dep_relation)
open Greatest.Permutation.Reverse (symmetric reverseAt reverseUse)
variable {W κ U J D A : Fin n} {τ : Target}

theorem carrierMember (data : FamilySite.Data Γ w W κ U b M)
    (ord : Order.Frame Γ b w.carrier w.order)
    (v : HF.Formula.mem p w.carrier ∈ Γ) : Pf Γ (.mem p M) (2^102) := by
  let R := Order.record 0 b.succ p.succ p.succ
  have i := Order.added R Γ
  have z : Hit Γ (ex R) 160 :=
    ⟨ord.diagonal p v, (dep_relation b p p).trans (by decide)⟩
  have l := (data.map i).high
  have x := memOfIn (l.ground.uniformAt (ordOfReg l.reg)) l.lev z.opened.right.left.pf
  exact pad (z.elim (p:=.mem p M) (done x) (by rw [depth]; decide)) (by decide)

/-- All slots refer to one fixed graph, in each extended context. -/
def Keeps (Γ : List (HF.Formula n)) (J D : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x y, Pf Δ (entry (f J) x y) 0 → Pf Δ (.mem x (f D)) 0 → Pf Δ (.mem y (f D)) (34*T)

open Greatest.Permutation.Total (conclusion conclusionSmall atLevel renAt result)
theorem pairsOfLevel (high : CheckRank.Frame Γ b M) (v : Pf Γ (atLevel J b) (2^235))
    (E : Order.EqEnv Γ)
    (h : Pf Γ (graph τ J M A) 0) (back : Pf Γ (symmetric J) 0) : Goal Γ (pairsOn M J) (34*T+90) := by
  unfold pairsOn
  apply Goal.raise (d:=max (34*T+2+4) (34*T+48+2+4+4)+24) _ (by decide)
  apply Goal.leftRight
  · apply Goal.all
    apply Goal.imp
    have i := Order.added (.mem 0 M.succ) Γ
    have k := carry i v
    rw [renAt] at k
    exact done (pad (result (x:=0) (high.map i) k (get List.mem_cons_self)) (by decide))
  · apply Goal.all
    apply Goal.all
    apply Goal.imp
    let R := entry J.succ.succ 1 0
    let Δ := R :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
    have i := comp (Order.Compose.up Γ) (Order.added R _)
    have k : Pf Δ R 0 := get List.mem_cons_self
    have y := readEntry (E.map i) (carryGraph i h) (x:=1) (y:=0) (pad k (by decide))
    have rep := Hit.mk y ((reportSmall ..).trans (by decide))
    have u : Pf Δ (symmetric J.succ.succ) 0 := carry i back
    have l : Pf Δ (reverseAt J.succ.succ 1) 2 :=
      (u.allE 1).enlarge (of_decide_eq_true rfl) le_rfl
    have r := reverseUse l (y:=0) k
    exact ((done rep.left.pf).leftRight ((done rep.right.left.pf).leftRight
      (done r))).raise (by decide)

theorem Keeps.keeps (a : Keeps Γ J D)
    (sub : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x, HF.Formula.mem x (f D) ∈ Δ → Pf Δ (.mem x (f M)) (2^102)) :
    Goal Γ (preserves M J D) (34*T+50) := by
  unfold preserves
  apply Goal.raise (d:=max (2^102+2+4) (34*T+2+2+4+4)+24) _ (by decide)
  apply Goal.leftRight
  · apply Goal.all
    apply Goal.imp
    exact done (sub (Order.added (.mem 0 D.succ) Γ) 0 List.mem_cons_self)
  · apply Goal.all
    apply Goal.all
    apply Goal.imp
    apply Goal.imp
    let R := entry J.succ.succ 1 0
    have i := comp (Order.Compose.up Γ) (Order.added R _)
    have j := comp i (addContext _ (.mem 1 D.succ.succ))
    exact done (a j 1 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self))

structure GraphChecks (Γ : List (HF.Formula n)) (w : Site n) (p t F H : Fin n) : Prop where
  conditions : Keeps Γ F w.carrier
  names : Keeps Γ H w.names
  edges : Pf Γ (preservesOrder w F) (34*T)
  active : Pf Γ (preservesActive w F H) (34*T+482)
  meet : MeetImage Γ w F p t



theorem GraphChecks.facts (v : GraphChecks Γ w p t F H)
    (data : FamilySite.Data Γ w W κ U b M) (ord : Order.Frame Γ b w.carrier w.order)
    (a : Pf Γ (graph .condition F M S) 0) (h : Pf Γ (graph .name H M F) 0)
    (levels : Pf Γ (conclusion F H b) (2^234+102)) :
    Pf Γ (symmetric F) 0 → Pf Γ (symmetric H) 0 → Pf Γ (fixes H L) (35*T) → GraphFacts Γ w M L p t F H := by
  intro rf rh fixed
  refine ⟨?_, fixed, v.meet⟩
  have r := Hit.mk levels ((conclusionSmall ..).trans (by decide))
  have both := (pairsOfLevel data.high (pad r.left.pf (by decide)) data.high.ground.equality a rf).leftRight
    ((pairsOfLevel data.high (pad r.right.pf (by decide)) data.high.ground.equality h rh).leftRight
    ((Keeps.keeps (J:=F) (D:=w.carrier) (M:=M) v.conditions (fun i _ m => carrierMember (data.map i) (ord.map i) m)).leftRight
    ((Keeps.keeps (J:=H) (D:=w.names) (M:=M) v.names (fun i x m => pad (Live.toHigh (data.map i) (g:=x) (get m)) (by decide))).leftRight
    ((done v.edges).leftRight (done v.active)))))
  exact pad (both (ruleDepth w M F H)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointGraphDomain

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeOriented
section


/-! # Passing from oriented entries to the partial matching -/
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

open Switch (fromFalse)

structure Edges (Γ : List (HF.Formula n)) (S : Fin n) : Prop where
  forward : ∀ {τ i j k}, Pf Γ (tripleF S τ i j) 0 → Pf Γ (tripleF S τ i k) 0 →
    Pf Γ (.eq j k) (2^198)
  backward : ∀ {τ i j k}, Pf Γ (tripleF S τ j i) 0 → Pf Γ (tripleF S τ k i) 0 →
    Pf Γ (.eq j k) (2^198)
  apart : ∀ {τ i j k}, Pf Γ (tripleF S τ j i) 0 → Pf Γ (tripleF S τ i k) 0 →
    Pf Γ .bot (2^198)
  typed : ∀ {τ i j}, Pf Γ (tripleF S τ i j) 0 →
    Pf Γ (.mem i τ) (2^198) ∧ Pf Γ (.mem j τ) (2^198)

def Oriented (Γ : List (HF.Formula n)) (S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ → Edges Δ (f S)

theorem Oriented.map (a : Oriented Γ S) (h : Force.extend f Γ Δ) :
    Oriented Δ (f S) := fun r => a (comp h r)

theorem Oriented.push (a : Oriented Γ S) (X : HF.Formula n) :
    Oriented (X :: Γ) S := Oriented.map a (Force.addContext Γ X)

theorem Switch.casesIncident {r : Nat} (a : Pf Γ (incident S τ i j) d)
    (s : depth X ≤ 430) (l : Pf (tripleF S τ i j :: Γ) X e)
    (u : Pf (tripleF S τ j i :: Γ) X r) :
    Pf Γ X (max d (max e r)+20) :=
  casesOr (A:=tripleF S τ i j) (B:=tripleF S τ j i)
    (Hit.mk a (incSmall S τ i j)) s l u

private theorem direct (a : Oriented Γ S)
    (x : Pf Γ (tripleF S τ i j) 0) (y : Pf Γ (incident S τ i k) 0) :
    Pf Γ (.eq j k) (2^198+30) := by
  have u := a (Force.addContext Γ (tripleF S τ i k))
  have v := a (Force.addContext Γ (tripleF S τ k i))
  have l := u.forward (extra _ x) (get (u:=tripleF S τ i k) List.mem_cons_self)
  have r := v.apart (get (u:=tripleF S τ k i) List.mem_cons_self) (extra _ x)
  exact Switch.casesIncident y (of_decide_eq_true rfl) l
    (fromFalse r (of_decide_eq_true rfl))

private theorem inverse (a : Oriented Γ S)
    (x : Pf Γ (tripleF S τ j i) 0) (y : Pf Γ (incident S τ i k) 0) :
    Pf Γ (.eq j k) (2^198+30) := by
  have u := a (Force.addContext Γ (tripleF S τ i k))
  have v := a (Force.addContext Γ (tripleF S τ k i))
  have l := u.apart (extra _ x) (get (u:=tripleF S τ i k) List.mem_cons_self)
  have r := v.backward (extra _ x) (get (u:=tripleF S τ k i) List.mem_cons_self)
  exact Switch.casesIncident y (of_decide_eq_true rfl)
    (fromFalse l (of_decide_eq_true rfl)) r

theorem Oriented.single (a : Oriented Γ S)
    (x : Pf Γ (incident S τ i j) 0) (y : Pf Γ (incident S τ i k) 0) :
    Pf Γ (.eq j k) (2^199) :=
  pad (Switch.casesIncident x (of_decide_eq_true rfl)
    (direct (Oriented.push a _) (get List.mem_cons_self) (extra _ y))
    (inverse (Oriented.push a _) (get List.mem_cons_self) (extra _ y))) (by decide)

theorem Oriented.typed (a : Oriented Γ S)
    (x : Pf Γ (incident S τ i j) 0) : Pf Γ (.mem j τ) (2^199) := by
  have u := a (Force.addContext Γ (tripleF S τ i j))
  have v := a (Force.addContext Γ (tripleF S τ j i))
  exact pad (Switch.casesIncident x (of_decide_eq_true rfl)
    (u.typed (get (u:=tripleF S τ i j) List.mem_cons_self)).2
    (v.typed (get (u:=tripleF S τ j i) List.mem_cons_self)).1) (by decide)

theorem Oriented.swaps (a : Oriented Γ S) (E : Order.EqEnv Γ) : Swaps Γ S :=
  ⟨E,fun h => Oriented.single (Oriented.map a h),fun h => Oriented.typed (Oriented.map a h)⟩

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeOriented

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeTable
section


/-! # The oriented index table on the upper level

The witnesses for an offset are local to a single coordinate. No
choice of a simultaneous family of graphs occurs in the predicate. -/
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
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open GraphKit.Orders (coordinateF dep_coord)
open Q5Bounds.Choice.SetForcing.Term (hasF rowF)
namespace Table
variable {M b c q t z : Fin n}

def used (q t τ i : Fin n) :=
  ex (ex (orF (hasF q.succ.succ τ.succ.succ i.succ.succ 1 0)
    (hasF t.succ.succ τ.succ.succ i.succ.succ 1 0)))

def under (q t τ x : Fin n) :=
  ex (andF (.mem 0 τ.succ) (andF (used q.succ t.succ τ.succ 0)
    (orF (.mem x.succ 0) (.eq x.succ 0))))

def segment (q t τ β : Fin n) :=
  HF.Formula.all (iffF (.mem 0 β.succ)
    (andF (.mem 0 τ.succ) (under q.succ t.succ τ.succ 0)))

/-- A previous output v contributes its whole successor. -/
def earlier (G i x : Fin n) :=
  ex (ex (andF (.mem 1 i.succ.succ) (andF (entry G.succ.succ 1 0)
    (orF (.mem x.succ.succ 0) (.eq x.succ.succ 0)))))

def value (G β i j : Fin n) :=
  HF.Formula.all (iffF (.mem 0 j.succ)
    (orF (.mem 0 β.succ) (earlier G.succ i.succ 0)))

def initial (G i : Fin n) :=
  HF.Formula.all (.imp (.mem 0 i.succ) (ex (entry G.succ.succ 1 0)))

def admissible (G τ β : Fin n) :=
  HF.Formula.all (.all ((entry G.succ.succ 1 0).imp
    (andF (.mem 1 τ.succ.succ) (andF (.mem 0 τ.succ.succ)
      (andF (initial G.succ.succ 1) (value G.succ.succ β.succ.succ 1 0))))))

def offset (q t τ i j : Fin n) :=
  ex (ex (andF (segment q.succ.succ t.succ.succ τ.succ.succ 1)
    (andF (.mem i.succ.succ 1)
      (andF (admissible 0 τ.succ.succ 1) (entry 0 i.succ.succ j.succ.succ)))))

def arrow (b c q t τ i j : Fin n) :=
  andF (.mem τ b) (andF (N (.mem τ c)) (andF (coordinateF τ) (offset q t τ i j)))

def row (z b c q t τ i j v : Fin n) :=
  andF (VonNeumannArithmetic.ordered i j v)
    (andF (VonNeumannArithmetic.ordered τ v z) (arrow b c q t τ i j))

def test (z b c q t : Fin n) :=
  ex (ex (ex (ex (row (up4 z) (up4 b) (up4 c) (up4 q) (up4 t) 3 2 1 0))))

def predicate : HF.Formula 5 := test 0 1 2 3 4

def defines (S M b c q t : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 S.succ)
    (andF (.mem 0 M.succ) (test 0 b.succ c.succ q.succ t.succ)))

def law := PathSeparate.sepF predicate

theorem ordDepth (x y z : Fin n) : depth (VonNeumannArithmetic.ordered x y z) = 19 := rfl

theorem depHas (q τ i y a : Fin n) : depth (hasF q τ i y a) = 37 := by
  simp only [hasF,rowF,depth_ex,depth_and,ordDepth,depth]
  rfl
theorem depEntry (G i j : Fin n) : depth (entry G i j) = 24 := rfl

theorem depSegment (q t τ β : Fin n) : depth (segment q t τ β) = 61 := by
  simp only [segment,iffF,under,used,depth_ex,depth_and,Switch.orDepth,depHas,depth]
  rfl

theorem depGraph (G τ β : Fin n) : depth (admissible G τ β) = 53 := by
  simp only [admissible,initial,value,iffF,earlier,depth,depth_and,depth_ex,Switch.orDepth,depEntry]
  rfl

theorem depOffset (q t τ i j : Fin n) :
    depth (offset q t τ i j) ≤ 100 := by
  simp only [offset,depth_and,depth_ex,depSegment,depGraph,depEntry,depth]
  decide

theorem depArrow (b c q t τ i j : Fin n) :
    depth (arrow b c q t τ i j) ≤ 210 := by
  have x := dep_coord τ
  have y := depOffset q t τ i j
  simp only [arrow,depth_and,depth]
  omega

theorem depRow (z b c q t τ i j v : Fin n) :
    depth (row z b c q t τ i j v) ≤ 216 := by
  have x := depArrow b c q t τ i j
  have u : depth (VonNeumannArithmetic.ordered i j v) = 19 := rfl
  have w : depth (VonNeumannArithmetic.ordered τ v z) = 19 := rfl
  simp only [row,depth_and,u,w]
  omega

theorem depTest (z b c q t : Fin n) : depth (test z b c q t) ≤ 228 := by
  have x := depRow (up4 z) (up4 b) (up4 c) (up4 q) (up4 t) 3 2 1 0
  simp only [test,depth_ex]
  omega

theorem small : depth predicate ≤ 1000 := (depTest 0 (1 : Fin 5) 2 3 4).trans (by decide)

theorem insert {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (closedAtInput law :: Ω) :=
  h.consClosed (PathSeparate.sepAtSetup predicate (by decide) small) (by decide) (by decide)

theorem depDefines (S M b c q t : Fin n) :
    depth (defines S M b c q t) ≤ 236 := by
  have u := depTest 0 b.succ c.succ q.succ t.succ
  simp only [defines,iffF,depth_and,depth]
  omega

theorem renUsed (f : Fin n → Fin m) :
    rename f (used q t τ i) = used (f q) (f t) (f τ) (f i) := by
  simp only [used,Line.rename_ex]
  rfl

theorem renSeg (f : Fin n → Fin m) (β : Fin n) :
    rename f (segment q t τ β) = segment (f q) (f t) (f τ) (f β) := by
  simp only [segment,iffF,under,Line.rename_ex,Line.rename_and,rename,renUsed]
  rfl

theorem renAdm (f : Fin n → Fin m) (G β : Fin n) :
    rename f (admissible G τ β) = admissible (f G) (f τ) (f β) := by
  simp only [admissible,Line.rename_and,rename]
  rfl

theorem renOffset (f : Fin n → Fin m) :
    rename f (offset q t τ i j) = offset (f q) (f t) (f τ) (f i) (f j) := by
  simp only [offset,Line.rename_ex,Line.rename_and,renSeg,renAdm]
  rfl

theorem renArrow (f : Fin n → Fin m) :
    rename f (arrow b c q t τ i j) = arrow (f b) (f c) (f q) (f t) (f τ) (f i) (f j) := by
  simp only [arrow,Line.rename_and,coordinateF,Line.rename_comp,renOffset]
  rfl

theorem renRow (f : Fin n → Fin m) (v : Fin n) :
    rename f (row z b c q t τ i j v) =
      row (f z) (f b) (f c) (f q) (f t) (f τ) (f i) (f j) (f v) := by
  simp only [row,Line.rename_and,renArrow]
  rfl

theorem renTest (f : Fin n → Fin m) :
    rename f (test z b c q t) = test (f z) (f b) (f c) (f q) (f t) := by
  simp only [test,Line.rename_ex,renRow]
  rfl

theorem renDefines (f : Fin n → Fin m) :
    rename f (defines S M b c q t) =
      defines (f S) (f M) (f b) (f c) (f q) (f t) := by
  simp only [defines,iffF,Line.rename_and,rename,renTest]
  rfl

theorem schemaAt (M b c q t : Fin n) :
    rename (Fin.cases M (Fin.cases b (three c q t))) (PathSeparate.schema predicate) =
      ex (defines 0 M.succ b.succ c.succ q.succ t.succ) := by
  simp only [PathSeparate.schema,defines,iffF,Line.rename_ex,rename,
    Line.rename_and,Line.rename_comp]
  rw [predicate,renTest]
  rfl

attribute [local irreducible] predicate

theorem construct (h : Order.closed n law ∈ Γ) (M b c q t : Fin n) :
    Pf Γ (ex (defines 0 M.succ b.succ c.succ q.succ t.succ)) 10 := by
  unfold law at h
  have a := PathSeparate.reopen (n:=4) predicate (by decide) small M (Fin.cases b (three c q t)) h
  rw [schemaAt] at a
  exact a

theorem atCode (h : Pf Γ (defines S M b c q t) d) (z : Fin n) :
    Pf Γ (iffF (.mem z S) (andF (.mem z M) (test z b c q t))) (d+2) := by
  have r : price (defines S M b c q t) ≤ K :=
    Order.fits ((depDefines S M b c q t).trans (by decide))
  have x := (h.allE z).enlarge (max_le le_rfl r) le_rfl
  simp only [iffF,Line.rename_and,rename,renTest] at x
  exact x

end Table

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeTable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeRead
section





/-! # Reading the selected table at an actual oriented triple -/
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

open private Line.rename_comp from Hub.ClassCost
open Atoms.Equation (comparePairs openTriple)
namespace Table
variable {M b c q t z u v τ' i' j' : Fin n}

private def args (b c q t τ i j : Fin n) : Fin 7 → Fin n :=
  Fin.cases b (Fin.cases c (Fin.cases q (Fin.cases t (three τ i j))))

private theorem move (E : Order.EqEnv Γ)
    (e : Pf Γ (.eq τ' τ) 4096) (l : Pf Γ (.eq i' i) 4096) (r : Pf Γ (.eq j' j) 4096)
    (a : Pf Γ (arrow b c q t τ' i' j') 48) : Pf Γ (arrow b c q t τ i j) 8192 := by
  let x := args b c q t τ' i' j'
  let y := args b c q t τ i j
  let P := arrow (0 : Fin 7) 1 2 3 4 5 6
  have h : ∀ k, Pf Γ (.eq (x k) (y k)) 4096 :=
    Fin.cases (pad (E.refl b) (by decide)) (Fin.cases (pad (E.refl c) (by decide))
      (Fin.cases (pad (E.refl q) (by decide)) (Fin.cases (pad (E.refl t) (by decide))
        (Fin.cases e (Fin.cases l (Fin.cases r fun a => a.elim0))))))
  have s : depth P ≤ 210 := depArrow ..
  have u := E.substitute P (s.trans (by decide)) x y h
  unfold P at u s
  rw [renArrow,renArrow] at u
  exact pad (ap u a) (by omega)

private theorem recover (E : Order.EqEnv Γ)
    (h : Pf Γ (row z b c q t τ' i' j' v) 0)
    (inner : Pf Γ (VonNeumannArithmetic.ordered i j u) 48)
    (outer : Pf Γ (VonNeumannArithmetic.ordered τ u z) 48) :
    Pf Γ (arrow b c q t τ i j) 8192 := by
  have w := Hit.mk h ((depRow ..).trans (by decide))
  obtain ⟨a,b'⟩ := comparePairs E w.right.left.pf outer (E.refl z)
  obtain ⟨x,y⟩ := comparePairs E (pad w.left.pf (by decide)) inner (E.symm b')
  exact move E (pad a (by decide)) (pad x (by decide)) (pad y (by decide)) w.right.right.pf

private theorem found (h : Pf Γ (defines S M b c q t) 0)
    (m : Pf Γ (.mem z S) 48) : Pf Γ (test z b c q t) 73 := by
  have p := Hit.mk (atCode h z) (by
    have s := depTest z b c q t
    simp only [iffF,depth,depth_and]
    omega)
  exact (p.left.ap m).right.pf

theorem read (E : Order.EqEnv Γ) (h : Pf Γ (defines S M b c q t) 0)
    (r : Pf Γ (tripleF S τ i j) 0) : Pf Γ (arrow b c q t τ i j) 9000 := by
  refine pad (openTriple (a:=arrow b c q t τ i j) (d:=8387)
    (pad r (by decide)) ((depArrow ..).trans (by decide)) ?_) (by decide)
  intro m Δ f x u z inner outer mem
  have h' := carry x h
  rw [renDefines] at h'
  have w := found h' mem
  let P := row (up4 z) (up4 (f b)) (up4 (f c)) (up4 (f q)) (up4 (f t)) 3 2 1 0
  let Λ := P :: Δ.map (rename (Prepared.shiftSlots m 4))
  have y : Force.extend up4 Δ Λ := fun _ g => .tail _ (List.mem_map_of_mem g)
  have l : Pf Λ (VonNeumannArithmetic.ordered (up4 (f i)) (up4 (f j)) (up4 u)) 48 :=
    carry y inner
  have v : Pf Λ (VonNeumannArithmetic.ordered (up4 (f τ)) (up4 u) (up4 z)) 48 :=
    carry y outer
  have a : Pf Λ P 0 := get List.mem_cons_self
  have out := recover (E.map (comp x y)) a l v
  refine Prepared.openBlock (m:=4) (u:=P) (v:=rename f (arrow b c q t τ i j))
    (d:=73) (e:=8192) w ?_ ?_ ?_
  · rw [renArrow,renArrow]
    exact out
  · exact Order.room ((depTest z (f b) (f c) (f q) (f t)).trans (by decide))
  · rw [price,depth_rename]
    exact Order.room ((depArrow b c q t τ i j).trans (by decide))

/-! ## The two sides of an ordinal offset -/
variable {β G : Fin n}

def side (q t τ i : Fin n) := andF (.mem i τ) (under q t τ i)

def facts (q t τ i j : Fin n) :=
  andF (.mem i τ) (andF (.mem j τ)
    (andF (side q t τ i) ((side q t τ j).imp (.mem j j))))

def data (q t τ i j β G : Fin n) :=
  andF (segment q t τ β)
    (andF (.mem i β) (andF (admissible G τ β) (entry G i j)))

theorem depData (q t τ i j β G : Fin n) : depth (data q t τ i j β G) ≤ 100 := by
  simp only [data,depth_and,depSegment,depGraph,depth,depEntry]
  decide

theorem depSide (q t τ i : Fin n) : depth (side q t τ i) = 56 := by
  simp only [side,under,used,depth_ex,depth_and,Switch.orDepth,depHas,depth]
  rfl

theorem depFacts (q t τ i j : Fin n) : depth (facts q t τ i j) ≤ 100 := by
  simp only [facts,depth,depth_and,depSide]
  decide

private theorem openData (h : Pf Γ (data q t τ i j β G) 0) :
    Pf Γ (facts q t τ i j) 256 := by
  have a := Hit.mk h ((depData q t τ i j β G).trans (by decide))
  have seg := a.left
  have p := a.right
  have m := p.left
  have v := p.right
  have g := v.left
  have x := v.right
  have act := ((g.atSlot i).atSlot j).ap x.pf
  have w := act.right.right.right
  have atI : Hit Γ (iffF (.mem i β) (side q t τ i)) 26 := seg.atSlot i
  have atJ : Hit Γ (iffF (.mem j β) (side q t τ j)) 26 := seg.atSlot j
  have covered := atI.left.ap m.pf
  have atEnd : Hit Γ (iffF (.mem j j) (orF (.mem j β) (earlier G i j))) 151 :=
    w.atSlot j
  let A := side q t τ j
  have t₁ := ap (extra A atJ.right.pf) (get (d:=0) List.mem_cons_self)
  have t₂ := Switch.left (B:=earlier G i j) t₁ atEnd.right.assume.size
  have imp := (ap (extra A atEnd.right.pf) t₂).impI
  have final : Pf Γ (.imp A (.mem j j)) 180 := by
    apply imp.enlarge _ (by decide)
    have z := depSide q t τ j
    simp only [A,price,depth,K]
    omega
  have step := Order.Compose.done act.left.pf
  have stem := Order.Compose.done act.right.left.pf
  have hh := step.leftRight (stem.leftRight ((Order.Compose.done covered.pf).leftRight
    (Order.Compose.done final)))
  exact pad (hh ((depFacts ..).trans (by decide))) (by decide)

theorem sides (h : Pf Γ (offset q t τ i j) d) :
    Pf Γ (facts q t τ i j) (max d 352+3) := by
  let P := data q.succ.succ t.succ.succ τ.succ.succ i.succ.succ j.succ.succ 1 0
  refine Prepared.openBlock (m:=2) (u:=P) (v:=facts q t τ i j) (d:=d) (e:=256)
    h ?_ ?_ (Order.room ((depFacts q t τ i j).trans (by decide)))
  · have a : Pf (P :: Γ.map (rename (Prepared.shiftSlots n 2))) P 0 := get List.mem_cons_self
    exact openData a
  · exact Order.room ((depOffset q t τ i j).trans (by decide))

abbrev noSelf := GroundMatrix.Reflection.noSelf

theorem noSelfInput {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (closedAtInput noSelf :: Ω) :=
  h.consClosed GroundMatrix.Reflection.irreflexive (by decide) (by decide)

theorem noChain (irr : Order.closed n noSelf ∈ Γ)
    (a : Pf Γ (facts q t τ j i) 9500) (b : Pf Γ (facts q t τ i k) 9500) :
    Pf Γ .bot 9600 := by
  have l := (Hit.mk a ((depFacts q t τ j i).trans (by decide))).right.right.right
  have r := (Hit.mk b ((depFacts q t τ i k).trans (by decide))).right.right.left
  have h : Hit Γ (.all (N (.mem 0 0))) 0 := ⟨get irr,of_decide_eq_true rfl⟩
  exact pad (ap (h.atSlot i).pf (ap l.pf r.pf)) (by decide)

end Table

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMatch
section



/-! # The chosen table is a matching once offsets are single valued
and injective. Only the numerical offset relation enters that hypothesis.
Disjointness of its domain and range follows separately from the formula. -/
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

open GraphKit.Orders (coordinateF)
namespace Table
variable {M b c q t : Fin n}

structure AgreementAt (Γ : List (HF.Formula n)) (q t : Fin n) : Prop where
  single : ∀ {τ i j k}, Pf Γ (coordinateF τ) 9200 →
    Pf Γ (offset q t τ i j) 9200 → Pf Γ (offset q t τ i k) 9200 →
    Pf Γ (.eq j k) (2^198)
  injective : ∀ {τ i j k}, Pf Γ (coordinateF τ) 9200 →
    Pf Γ (offset q t τ j i) 9200 → Pf Γ (offset q t τ k i) 9200 →
    Pf Γ (.eq j k) (2^198)

def Agreement (Γ : List (HF.Formula n)) (q t : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    AgreementAt Δ (f q) (f t)

theorem Agreement.map (a : Agreement Γ q t) (h : Force.extend f Γ Δ) :
    Agreement Δ (f q) (f t) := fun r => a (comp h r)

theorem projections (E : Order.EqEnv Γ) (h : Pf Γ (defines S M b c q t) 0)
    (r : Pf Γ (tripleF S τ i j) 0) :
    Pf Γ (.mem τ b) 9200 ∧ Pf Γ (N (.mem τ c)) 9200 ∧
    Pf Γ (coordinateF τ) 9200 ∧ Pf Γ (offset q t τ i j) 9200 := by
  have a := Hit.mk (read E h r) ((depArrow b c q t τ i j).trans (by decide))
  exact ⟨pad a.left.pf (by decide),pad a.right.left.pf (by decide),
    pad a.right.right.left.pf (by decide),pad a.right.right.right.pf (by decide)⟩

theorem edges (E : Order.EqEnv Γ) (irr : Order.closed n noSelf ∈ Γ)
    (h : Pf Γ (defines S M b c q t) 0) (a : AgreementAt Γ q t) : Edges Γ S := by
  refine ⟨?_,?_,?_,?_⟩
  · intro τ i j k u v
    have x := (projections E h u).2.2
    exact a.single x.1 x.2 (projections E h v).2.2.2
  · intro τ i j k u v
    have x := (projections E h u).2.2
    exact a.injective x.1 x.2 (projections E h v).2.2.2
  · intro τ i j k u v
    have x := sides (projections E h u).2.2.2
    have y := sides (projections E h v).2.2.2
    exact pad (noChain irr (pad x (by decide)) (pad y (by decide))) (by decide)
  · intro τ i j u
    have z := Hit.mk (sides (projections E h u).2.2.2) ((depFacts ..).trans (by decide))
    exact ⟨pad z.left.pf (by decide),pad z.right.left.pf (by decide)⟩

theorem oriented (E : Order.EqEnv Γ) (irr : Order.closed n noSelf ∈ Γ)
    (h : Pf Γ (defines S M b c q t) 0) (a : Agreement Γ q t) : Oriented Γ S := by
  intro m Δ f x
  have r := carry x h
  rw [renDefines] at r
  exact edges (E.map x) (x _ irr) r (a x)

theorem swaps (E : Order.EqEnv Γ) (irr : Order.closed n noSelf ∈ Γ)
    (h : Pf Γ (defines S M b c q t) 0) (a : Agreement Γ q t) : Swaps Γ S :=
  Oriented.swaps (oriented E irr h a) E

end Table

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMatch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeAgree
section




/-! # Uniqueness of offsets over one segment -/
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
open GuardRewrite (Bi)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

namespace Table
variable {G H β a b c x : Fin n}

def equalAt (G H i : Fin n) : HF.Formula n :=
  .all (.all ((entry G.succ.succ i.succ.succ 1).imp
    ((entry H.succ.succ i.succ.succ 0).imp (.eq 1 0))))

def prior (G H i : Fin n) : HF.Formula n :=
  .all ((HF.Formula.mem 0 i.succ).imp (equalAt G.succ H.succ 0))

theorem equalUse (h : Hit Γ (equalAt G H i) d)
    (g : Pf Γ (entry G i j) 0) (r : Pf Γ (entry H i k) 0) :
    Pf Γ (.eq j k) (d+6) := by
  have p : Hit Γ ((entry G i j).imp ((entry H i k).imp (.eq j k))) (d+4) :=
    (h.atSlot j).atSlot k
  exact pad ((p.ap g).ap r).pf (by omega)

private theorem replaceOut (E : Order.EqEnv Γ) (e : Pf Γ (.eq b c) 100)
    (h : Pf Γ (entry G a b) 0) : Pf Γ (entry G a c) 12300 :=
  changeFirst E (entry (1 : Fin 3) 2 0) (of_decide_eq_true rfl) (two G a) e h

private theorem entryBi (E : Order.EqEnv Γ) (old : Hit Γ (equalAt G H a) 3)
    (g : Hit Γ (ex (entry G.succ a.succ 0)) 80)
    (h : Hit Γ (ex (entry H.succ a.succ 0)) 80) (b : Fin n) :
    Bi Γ (entry G a b) (entry H a b) K 12350 := by
  apply Bi.ofProofs
  · have t := (h.under (entry G a b)).pf
    refine Deriv.enlarge (Deriv.impI (openAt (Q:=entry H a b) t
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (e:=12300) ?_))
      (of_decide_eq_true rfl) le_rfl
    intro Δ f w
    have p : Pf Δ (entry G.succ a.succ b.succ) 0 :=
      carry f (get List.mem_cons_self)
    have u : Hit Δ (equalAt G.succ H.succ a.succ) 3 := (old.under _).map f
    have e := (E.push _).map f
    exact replaceOut e (pad (e.symm (equalUse u p w)) (by decide)) w
  · have t := (g.under (entry H a b)).pf
    refine Deriv.enlarge (Deriv.impI (openAt (Q:=entry G a b) t
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (e:=12300) ?_))
      (of_decide_eq_true rfl) le_rfl
    intro Δ f w
    have p : Pf Δ (entry H.succ a.succ b.succ) 0 :=
      carry f (get List.mem_cons_self)
    have u : Hit Δ (equalAt G.succ H.succ a.succ) 3 := (old.under _).map f
    exact replaceOut ((E.push _).map f) (pad (equalUse u w p) (by decide)) w

private theorem earlierBi (E : Order.EqEnv Γ) (old : Hit Γ (prior G H i) 0)
    (g : Hit Γ (initial G i) 77) (h : Hit Γ (initial H i) 77) (x : Fin n) :
    Bi Γ (earlier G i x) (earlier H i x) K 12429 := by
  let A := HF.Formula.mem (1 : Fin (n+2)) i.succ.succ
  let Δ := A :: GuardRewrite.lift (GuardRewrite.lift Γ)
  have u : Force.extend Fin.succ Γ (GuardRewrite.lift Γ) := fun _ w => List.mem_map_of_mem w
  have f : Force.extend (Fin.succ ∘ Fin.succ) Γ Δ :=
    comp u (Order.added A (GuardRewrite.lift Γ))
  have l : Pf Δ A 0 := get List.mem_cons_self
  have p : Hit Δ (A.imp (equalAt G.succ.succ H.succ.succ 1)) 2 :=
    (old.map f).atSlot 1
  have q : Hit Δ (A.imp (ex (entry G.succ.succ.succ 2 0))) 79 :=
    (g.map f).atSlot 1
  have r : Hit Δ (A.imp (ex (entry H.succ.succ.succ 2 0))) 79 :=
    (h.map f).atSlot 1
  have t := entryBi (E.map f) (p.ap l) (q.ap l) (r.ap l) 0
  have z := t.and (Bi.refl (orF (.mem x.succ.succ 0) (.eq x.succ.succ 0)))
  exact Bi.ex (Bi.ex (Bi.guardAnd z))

private theorem chain (x : Hit Γ (iffF A B) 79) {Y : HF.Formula n}
    (y : Hit Γ (iffF X Y) 79) (w : Bi Γ B Y K 12442) :
    Pf Γ (A.imp X) 12446 := by
  have a := x.size
  have b := y.size
  have t := (x.left.under A).ap (get (d:=0) List.mem_cons_self)
  have h := (w.push A).use t.pf (by
    simp only [iffF,depth_and,depth] at a b
    simp only [price,K,depth]; omega)
  apply ((y.right.under A).ap h).pf.impI.enlarge _ (by decide)
  simp only [iffF,depth_and,depth] at a b
  simp only [price,K,depth]; omega

private theorem memberBi (E : Order.EqEnv Γ) (old : Hit Γ (prior G H i) 0)
    (g : Hit Γ (initial G i) 77) (h : Hit Γ (initial H i) 77)
    (v : Hit Γ (value G β i j) 77) (w : Hit Γ (value H β i k) 77) (x : Fin n) :
    Pf Γ (iffF (.mem x j) (.mem x k)) 12470 := by
  have a : Hit Γ (iffF (.mem x j) (orF (.mem x β) (earlier G i x))) 79 := v.atSlot x
  have b : Hit Γ (iffF (.mem x k) (orF (.mem x β) (earlier H i x))) 79 := w.atSlot x
  have t := (Bi.refl (.mem x β)).or (earlierBi E old g h x)
  exact (chain a b t).andI (chain b a t.symm) (of_decide_eq_true rfl)

private theorem parts (g : Pf Γ (admissible G τ β) 0)
    (p : Pf Γ (entry G i j) 0) :
    Hit Γ (andF (initial G i) (value G β i j)) 53 := by
  have r := Hit.mk g ((depGraph ..).le.trans (by decide))
  have t : Hit Γ ((entry G i j).imp
    (andF (.mem i τ) (andF (.mem j τ) (andF (initial G i) (value G β i j))))) 4 :=
    (r.atSlot i).atSlot j
  exact (t.ap p).right.right

theorem fixedStep (E : Order.EqEnv Γ) (ext : Ext Γ)
    (g : Pf Γ (admissible G τ β) 0) (h : Pf Γ (admissible H τ β) 0)
    (old : Pf Γ (prior G H i) 0)
    (p : Pf Γ (entry G i j) 0) (q : Pf Γ (entry H i k) 0) :
    Pf Γ (.eq j k) 12500 := by
  have a := parts g p
  have b := parts h q
  have r : Force.extend Fin.succ Γ (GuardRewrite.lift Γ) := fun _ w => List.mem_map_of_mem w
  have o : Hit (GuardRewrite.lift Γ) (prior G.succ H.succ i.succ) 0 :=
    ⟨carry r old,of_decide_eq_true rfl⟩
  have m := memberBi (G:=G.succ) (H:=H.succ) (i:=i.succ)
    (j:=j.succ) (k:=k.succ) (β:=β.succ) E.fresh o
    (a.left.map r) (b.left.map r) (a.right.map r) (b.right.map r) 0
  have ax : Deriv Γ (.all (.all (.imp (.all (andF (.imp (.mem 0 2) (.mem 0 1))
    (.imp (.mem 0 1) (.mem 0 2)))) (.eq 1 0)))) 0 0 := .hyp ext
  exact (((ax.allE j).allE k).mp (Deriv.allI (Δ:=Γ) m)).enlarge
    (of_decide_eq_true rfl) (by decide)

end Table

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeAgree

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeAgreeFixed
section


/-! # Closing the offset comparison by ordinary induction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf get ap carry comp)
open SetArithmetic (two rename)
open GraphKit (depth)
open Order.Compose (Hit)
namespace Table
variable {n : Nat} {Γ : List (HF.Formula n)} {G H τ β i j k : Fin n}

open Line.Ground (inductionF progressiveF beforeF)

private theorem depEqual (G H i : Fin n) : depth (equalAt G H i) = 28 := rfl

private theorem depPrior (G H i : Fin n) : depth (prior G H i) = 30 := rfl

private theorem renEqual {m : Nat} (f : Fin n → Fin m) (G H i : Fin n) :
    rename f (equalAt G H i) = equalAt (f G) (f H) (f i) := rfl

private theorem renPrior {m : Nat} (f : Fin n → Fin m) (G H i : Fin n) :
    rename f (prior G H i) = prior (f G) (f H) (f i) := rfl

def equalTest : HF.Formula 3 := equalAt 1 2 0
def equalAx : HF.Formula 0 := Foundation.close (inductionF equalTest)

theorem insertEqual {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (closedAtInput equalAx :: Ω) :=
  h.consClosed (Foundation.ordinary equalTest (by decide)
    (by rw [equalTest,depEqual]; decide)) le_rfl le_rfl

theorem fixedGraph (E : Order.EqEnv Γ) (ext : Ext Γ) (law : Order.closed n equalAx ∈ Γ)
    (g : Pf Γ (admissible G τ β) 0) (h : Pf Γ (admissible H τ β) 0) :
    Pf Γ (.all (equalAt G.succ H.succ 0)) 12519 := by
  let A := prior G.succ H.succ 0
  let D := A :: GuardRewrite.lift Γ
  let B := entry H.succ.succ.succ 2 0
  let C := entry G.succ.succ.succ 2 1
  let Q := B :: C :: GuardRewrite.lift (GuardRewrite.lift D)
  have r := Order.added A Γ
  have l : Force.extend Fin.succ D (GuardRewrite.lift D) := fun _ w => List.mem_map_of_mem w
  have z : Force.extend Fin.succ (GuardRewrite.lift D) Q :=
    fun _ w => .tail _ (.tail _ (List.mem_map_of_mem w))
  have s := comp l z
  have f := comp r s
  have u : Pf Q (prior G.succ.succ.succ H.succ.succ.succ 2) 0 :=
    by
      have a := carry s (get (d:=0) (show A ∈ D from List.mem_cons_self))
      unfold A at a
      rw [renPrior] at a
      exact a
  have g' := carry f g
  have h' := carry f h
  rw [renAdm] at g' h'
  have t : Pf Q (.eq 1 0) 12500 := fixedStep (i:=2) (j:=1) (k:=0) (E.map f) (ext.map f)
    (G:=G.succ.succ.succ) (H:=H.succ.succ.succ) (τ:=τ.succ.succ.succ)
    (β:=β.succ.succ.succ) g' h' u
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have a : Pf D (equalAt G.succ H.succ 0) 12512 := by
    unfold Q B C GuardRewrite.lift at t
    apply t.impI.impI.allI.allI.enlarge _ le_rfl
    simp only [price,depth,depEntry,Force.K]; omega
  have progress : Pf Γ (.all (A.imp (equalAt G.succ H.succ 0))) 12518 := by
    unfold D GuardRewrite.lift at a
    apply a.impI.allI.enlarge _ le_rfl
    simp only [A,price,depth,depEqual,depPrior,Force.K]; omega
  have ax := Foundation.reopenAt (p:=inductionF equalTest) (two G H)
    (by rw [Line.Ground.depth_induction,equalTest,depEqual]; decide) law
  simp only [inductionF,progressiveF,beforeF,equalTest,rename,renEqual] at ax
  exact ap ax progress

theorem fixedAgreement (E : Order.EqEnv Γ) (ext : Ext Γ) (law : Order.closed n equalAx ∈ Γ)
    (g : Pf Γ (admissible G τ β) 0) (h : Pf Γ (admissible H τ β) 0)
    (p : Pf Γ (entry G i j) 0) (q : Pf Γ (entry H i k) 0) :
    Pf Γ (.eq j k) 12527 := by
  have w := Hit.mk (fixedGraph E ext law g h) (by rw [depth,depEqual]; decide)
  have a := w.atSlot i
  rw [renEqual] at a
  exact equalUse (G:=G) (H:=H) (i:=i) a p q

end Table

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeAgreeFixed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeSegments
section




/-! # Comparing entries whose segment witnesses were chosen separately -/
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

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

namespace Table
variable {G H β γ q t u v l : Fin n}

private theorem via (a : Hit Γ (iffF (.mem u β) X) 26)
    (b : Hit Γ (iffF (.mem u γ) X) 26) :
    Pf Γ (.imp (.mem u β) (.mem u γ)) 54 := by
  have h := (a.left.under (.mem u β)).ap (get (d:=0) List.mem_cons_self)
  exact ((b.right.under (.mem u β)).ap h.pf).pf.impI.enlarge
    (of_decide_eq_true rfl) le_rfl

theorem segmentEq (ext : Ext Γ) (a : Hit Γ (segment q t τ β) 24)
    (b : Hit Γ (segment q t τ γ) 24) :
    Pf Γ (.eq β γ) 100 := by
  have x : Hit (GuardRewrite.lift Γ)
      (iffF (.mem 0 β.succ) (side q.succ t.succ τ.succ 0)) 26 := a.fresh
  have y : Hit (GuardRewrite.lift Γ)
      (iffF (.mem 0 γ.succ) (side q.succ t.succ τ.succ 0)) 26 := b.fresh
  have z := (via x y).andI (via y x) (of_decide_eq_true rfl)
  have ax : Deriv Γ (.all (.all (.imp (.all (andF (.imp (.mem 0 2) (.mem 0 1))
    (.imp (.mem 0 1) (.mem 0 2)))) (.eq 1 0)))) 0 0 := .hyp ext
  exact (((ax.allE β).allE γ).mp (Deriv.allI (Δ:=Γ) z)).enlarge
    (of_decide_eq_true rfl) (by decide)

private theorem moveSegment (E : Order.EqEnv Γ) (a : Pf Γ (.eq γ β) 100)
    (h : Pf Γ (admissible H τ γ) 72) : Pf Γ (admissible H τ β) 1000 := by
  have eq : ∀ i, Pf Γ (.eq (three H τ γ i) (three H τ β i)) 100 :=
    Fin.cases (pad (E.refl H) (by decide)) (Fin.cases (pad (E.refl τ) (by decide))
      (Fin.cases a (fun i => i.elim0)))
  have p := E.substitute (admissible (0 : Fin 3) 1 2)
    ((depGraph ..).le.trans (by decide)) _ _ eq
  rw [depGraph,renAdm,renAdm] at p
  exact pad (ap p h) (by decide)

/-- The entries may be at any common key, including a predecessor
introduced by an application of initiality. -/
theorem compareEntries (E : Order.EqEnv Γ) (ext : Ext Γ) (law : Order.closed n equalAx ∈ Γ)
    (a : Hit Γ (segment q t τ β) 24) (b : Hit Γ (segment q t τ γ) 24)
    (g : Pf Γ (admissible G τ β) 72) (h : Pf Γ (admissible H τ γ) 72)
    (p : Pf Γ (entry G i j) 72) (r : Pf Γ (entry H i k) 72) :
    Pf Γ (.eq j k) 13527 := by
  let U := admissible G τ β
  let V := admissible H τ β
  let P := entry G i j
  let R := entry H i k
  let Δ := R :: P :: V :: U :: Γ
  have l : Ext Δ := .tail _ (.tail _ (.tail _ (.tail _ ext)))
  have z : Order.closed n equalAx ∈ Δ := .tail _ (.tail _ (.tail _ (.tail _ law)))
  have y : Pf Δ (.eq j k) 12527 := fixedAgreement (G:=G) (H:=H) (i:=i) (τ:=τ) (β:=β)
    ((((E.push U).push V).push P).push R) l z
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply y.supplyAll (e:=1000) le_rfl
  intro x w
  rcases List.mem_cons.mp w with rfl | w
  · exact pad r (by decide)
  rcases List.mem_cons.mp w with rfl | w
  · exact pad p (by decide)
  rcases List.mem_cons.mp w with rfl | w
  · exact moveSegment E (segmentEq ext b a) h
  rcases List.mem_cons.mp w with rfl | w
  · exact pad g (by decide)
  exact get w

end Table

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeSegments

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeSingle
section


/-! # Single-valuedness of offsets -/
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

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

namespace Table
variable {G H β γ q t u v l : Fin n}

open private Line.rename_and from Hub.ClassCost
open GraphKit.Orders (coordinateF)

theorem renData (f : Fin n → Fin m) :
    rename f (data q t τ i j β G) =
      data (f q) (f t) (f τ) (f i) (f j) (f β) (f G) := by
  simp only [data,Line.rename_and,renSeg,renAdm]
  rfl

theorem openOffset (a : Pf Γ (offset q t τ i j) 9200)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ β G, Hit Δ (data (f q) (f t) (f τ) (f i) (f j) β G) 0 →
      Pf Δ (.eq (f u) (f v)) d) : Pf Γ (.eq u v) (max 9200 d+96) := by
  let P := data q.succ.succ t.succ.succ τ.succ.succ i.succ.succ j.succ.succ 1 0
  refine openPair (A:=P) (Q:=.eq u v) a
    ((depData ..).trans (by decide)) (of_decide_eq_true rfl) ?_
  intro Δ f h
  exact go f 1 0 ⟨h,(depData ..).trans (by decide)⟩

theorem openOffsets (a : Pf Γ (offset q t τ i j) 9200) (b : Pf Γ (offset q t τ k l) 9200)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ β G γ H, Hit Δ (data (f q) (f t) (f τ) (f i) (f j) β G) 0 →
      Hit Δ (data (f q) (f t) (f τ) (f k) (f l) γ H) 0 →
      Pf Δ (.eq (f u) (f v)) d) : Pf Γ (.eq u v) (max 9200 d+192) := by
  refine pad (openOffset (u:=u) (v:=v) (d:=max 9200 d+96) a ?_) (by omega)
  intro m Δ f x β G p
  have w := carry x b
  rw [renOffset] at w
  refine openOffset (d:=d) w ?_
  intro s Λ g y γ H r
  have z := p.map y
  rw [renData] at z
  exact go (comp x y) (g β) (g G) γ H z r

theorem singleSmall (E : Order.EqEnv Γ) (ext : Ext Γ) (law : Order.closed n equalAx ∈ Γ)
    (a : Pf Γ (offset q t τ i j) 9200) (b : Pf Γ (offset q t τ i k) 9200) :
    Pf Γ (.eq j k) 13719 := by
  refine openOffsets (d:=13527) a b ?_
  intro m Δ f x β G γ H p r
  exact compareEntries (E.map x) (ext.map x) (x _ law)
    p.left r.left p.right.right.left.pf r.right.right.left.pf
    p.right.right.right.pf r.right.right.right.pf

/-- The first field of `AgreementAt`. The coordinate hypothesis is only
needed for the other direction of the matching. -/
theorem single (E : Order.EqEnv Γ) (ext : Ext Γ) (law : Order.closed n equalAx ∈ Γ)
    (_ : Pf Γ (coordinateF τ) 9200)
    (a : Pf Γ (offset q t τ i j) 9200) (b : Pf Γ (offset q t τ i k) 9200) :
    Pf Γ (.eq j k) (2^198) :=
  pad (singleSmall E ext law a b) (by decide)

end Table

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeSingle
