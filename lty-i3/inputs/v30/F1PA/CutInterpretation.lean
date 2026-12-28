import F1PA.CutProfile
namespace F1PA.Labels
open F1PA.Sets Board
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 6200
variable {X Z M : Type} {x y z a b c d e u v p q t j : X}
variable {r : Z → Z → Prop} {D E U V F Y W : Z}

namespace Arena
variable {H : Arena X} {f : X → X}


/-- One interpretation of well-founded labels on the required cuts. -/
structure Interpretation (H : Arena X) (r : Z → Z → Prop) where
  good : X → Prop
  val : X → Z

namespace Interpretation
variable (K : Interpretation H r)
def names (c : X) (x : X) (a : Z) := H.below x c ∧ K.good x ∧ K.val x = a
def range (c : X) (o : Bool) (U : Z) :=
  ∀ a, r a U ↔ ∃ x, K.names c x a ∧ ordinalFilter r o (K.val x)
def represents (c : X) (U : Z) := K.range c false U
def boundary (c : X) (U : Z) := K.range c true U

structure Valid (c : X) (U : Z) : Prop where
  exact : K.represents c U
  trans : Trans r U
  well : ∀ x : H.Cut c, (H.part c).W x ↔ K.good x.val
  eq : ∀ x y : H.Cut c, K.good x.val → K.good y.val →
    (K.val x.val = K.val y.val ↔ (H.part c).Sim x y)
  mem : ∀ x y : H.Cut c, K.good x.val → K.good y.val →
    (r (K.val x.val) (K.val y.val) ↔ (H.part c).Member x y)

variable {K}
namespace Valid
variable (L : K.Valid c U)

theorem image (L : K.Valid c U) (p : H.below x c) (w : K.good x) : r (K.val x) U :=
  (L.exact _).mpr ⟨x,⟨p,w,rfl⟩,trivial⟩

theorem onto (L : K.Valid c U) (a : r D U) : ∃ x, K.names c x D := by
  obtain ⟨x,q,_⟩ := (L.exact _).mp a
  exact ⟨_,q⟩

def model (L : K.Valid c U) : Segment (H.part c) r U where
  val := fun x => K.val x.val
  inside := fun {x} w => L.image x.property ((L.well x).mp w)
  onto := by
    intro z h
    obtain ⟨x,b,g,t⟩ := L.onto h
    exact ⟨⟨_,b⟩,(L.well _).mpr g,t⟩
  trans := L.trans
  eq := fun {x y} a b => L.eq _ _ ((L.well _).mp a) ((L.well _).mp b)
  mem := fun {x y} a b => L.mem _ _ ((L.well _).mp a) ((L.well _).mp b)

theorem localize {o : Bool} (h : ∀ x, H.below x b → H.below x c)
    (j : K.range b o D) :
    L.model.atCut (fun x _ => H.below x.val b) o D := by
  intro y
  rw [j]
  constructor
  · rintro ⟨x,⟨a,w,g⟩,q⟩
    exact ⟨⟨x,h _ a⟩,(L.well _).mpr w,a,q,g⟩
  rintro ⟨x,w,a,q,g⟩
  exact ⟨_,⟨a,(L.well _).mp w,g⟩,q⟩

theorem send {o : Bool} (L' : K.Valid d V) (s : H.Shift f) (h : f c = d) (m : f a = b)
    (zf : LTF.HUGE.Standard.PureZF r)
    (i : ∀ x, H.below x a → H.below x c) (j : ∀ x, H.below x b → H.below x d)
    (u : r D U) (p : K.range a o D) (q : K.range b o E) :
    L.model.lifted L'.model (push s h) D E := by
  subst b
  have e := restrict (P:=fun x _ => H.below x a) (Q:=fun x _ => H.below x (f a)) s h
    (fun p _ => Mirror.extra p (.lit a))
  exact L.model.send_cut L'.model e zf u (L.localize i p) (L'.localize j q)

include L in
theorem preserved (L' : K.Valid d V) (s : H.Shift f) (h : f c = d) (t : H.below x c) :
    K.good x ↔ K.good (f x) := by
  let y : H.Cut c := ⟨x,t⟩
  exact (L.well y).symm.trans (((restriction s h).well y).trans (L'.well _))

end Valid
end Interpretation
end Arena
end
end F1PA.Labels
