import YarnI3.Observation

/-! Pointwise evaluation of terms under nested bindings. This is the semantic justification of the equality formula in Section 15.2. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

namespace Env
variable {x x' y y' z z' : Raw u}

def Identical (v w : Env u A) := ∀ r, v.val r = w.val r

namespace Identical
theorem refl (v : Env u A) : v.Identical v := fun _ => rfl

theorem push {v w : Env u A} (p : v.Identical w) (f : Term A B) :
    (v.via f).Identical (w.via f) := fun r => congrArg (f.act r.W).fn (p r)

theorem read (h : x.Identical x') (k : y.Identical y') (m : z.Identical z') :
    x.R y z ↔ x'.R y' z' := by
  apply u.congr
  intro r
  change value (x.label r) true r.U (y.label r) (z.label r) ↔
    value (x'.label r) true r.U (y'.label r) (z'.label r)
  rw [show x.label r = x'.label r from h r,show y.label r = y'.label r from k r,
    show z.label r = z'.label r from m r]

theorem same (h : x.Identical x') (k : y.Identical y') : x.Same y ↔ x'.Same y' := by
  apply u.congr
  intro r
  exact iff_of_eq (congrArg₂ (fun a b : Label r.W => a.cell = b.cell)
    (show x.label r = x'.label r from h r) (show y.label r = y'.label r from k r))

theorem digits (h : x.Identical x') (k : y.Identical y') (p : Option Nat → Option Nat → Prop) :
    x.Digits y p ↔ x'.Digits y' p := by
  apply u.congr
  intro r
  rw [show x.label r = x'.label r from h r,show y.label r = y'.label r from k r]

theorem replace (h : x.Identical x') (k : y.Identical y') {p q p' q' : Raw u}
    (l : p.Identical p') (m : q.Identical q') :
    ((x.R p q ↔ y.R p q) ∧ (p.R x q ↔ p.R y q) ∧ (p.R q x ↔ p.R q y)) ↔
    ((x'.R p' q' ↔ y'.R p' q') ∧ (p'.R x' q' ↔ p'.R y' q') ∧ (p'.R q' x' ↔ p'.R q' y')) :=
  and_congr (iff_congr (h.read l m) (k.read l m))
    (and_congr (iff_congr (l.read h m) (l.read k m)) (iff_congr (l.read m h) (l.read m k)))

end Identical

variable (v : Env u A) (w : Env u B)

theorem first : ((v.pair w).via (Term.fst _ _)).Identical v :=
  fun r => congrArg Prod.fst (v.at_pair w r)
theorem last : ((v.pair w).via (Term.snd _ _)).Identical w :=
  fun r => congrArg Prod.snd (v.at_pair w r)

theorem previous (t : Term A C) :
    ((v.pair w).via (t.prev B)).Identical (v.via t) := (v.first w).push t

theorem observe (c : Covered P (obj H)) (x y : Term A (obj H)) :
    v.holds (Formula.observe x y) ↔ (v.via x).SameRead (v.via y) := by
  unfold Formula.observe
  dsimp only
  rw [v.all c]
  apply forall_congr'
  intro p
  rw [(v.pair p).all c]
  apply forall_congr'
  intro q
  rw [Env.replace]
  have f (t : Term A (obj H)) :
      (((v.pair p).pair q).via ((t.prev (obj H)).prev (obj H))).Identical (v.via t) :=
    fun r => (((v.pair p).previous q (t.prev _)) r).trans (v.previous p t r)
  have g : (((v.pair p).pair q).via ((Term.snd A (obj H)).prev (obj H))).Identical p :=
    fun r => ((v.pair p).previous q (Term.snd _ _) r).trans (v.last p r)
  exact (f x).replace (f y) g ((v.pair p).last q)

theorem equal (c : Covered P (obj H)) (x y : Term A (obj H)) :
    v.holds (Formula.equal x y) ↔ (v.via x).Equiv (v.via y) := by
  rw [Formula.equal,v.and,v.and,v.same,v.digits,v.observe c]
  exact Iff.rfl

end Env

end SortOf

end
end YarnI3
