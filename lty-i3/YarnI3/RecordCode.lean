import YarnI3.Replies

/-! Realization of the prescribed future slots of a record. Bit rules
are factored out to allow storage using the same readings at earlier
times, without a circular definition. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat} {P : Domain H}
  {F : Clause P} {x x' y y' z : Label W} {U V T : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L M Q : W.Local i}

structure Bits (F : Clause P) (W : Scene H) where
  set : ∀ {i : W.Ix}, Seed F i → Nat → Bool → Prop
  keep : ∀ {i} (a : Seed F i) {L : W.Local i} (g : L.go a.r < W.cap i),
    L.go a.r = a.r → set (a.lift L g) = set a
  send : ∀ {i j} (a : Seed F i) {D : W.Route i j} {u v b} (f : a.Fits u) (s : Slot D u v),
    set a u b → set (a.lift D (a.fits_slot f s)) v b

theorem Blueprint.raw (B : Blueprint W) (a : B.Src i u)
    (p : x.height < (B.build a).height) (q : y.height < (B.build a).height) :
    (B.build a).read b U x y ↔ (B.showAt a).read b U x y := by
  rw [B.height] at p q
  rw [Blueprint.build]
  exact pack_read p q _ _

namespace Bits
variable (B : Bits F W) (a : Seed F i)

def plan : Blueprint W where
  Src := fun i u => {a : Seed F i // a.Fits u}
  room := fun a => a.property.2
  valid := fun a => a.val.fits_cell a.property
  showAt := fun {_ u} a => ⟨a.val.c,0,B.set a.val u,a.val.reply⟩
  hop := fun {_ _ _ _ D} s a =>
    ⟨a.val.lift D (a.val.fits_slot a.property s),a.val.lift_fits a.property s _⟩
  id := by
    intro i u a
    exact Subtype.ext (a.val.lift_id (a.val.fits_slot a.property (Slot.refl a.property.2)))
  compose := by
    intro i j k u v w D E s t a
    let g := a.val.fits_slot a.property s
    let h := (a.val.lift D g).fits_slot (a.val.lift_fits a.property s g) t
    exact Subtype.ext (a.val.lift_comp g h (a.val.prod_live g h))
  fix := by
    intro i u v L s f a
    let g := a.val.fits_slot a.property s
    let g' := a.val.fits_slot a.property (Slot.extend s.inc s.room)
    have e := f _ a.property.1
    change Data.mk (a.val.lift L g).c 0 (B.set (a.val.lift L g) v) (a.val.lift L g).reply =
      Data.mk (a.val.lift (Route.refl i) g').c 0
        (B.set (a.val.lift (Route.refl i) g') v) (a.val.lift (Route.refl i) g').reply
    rw [a.val.lift_id,a.val.same_c g e,B.keep a.val g e,a.val.reply_fixed g e]

def draw (f : a.Fits u) := B.plan.build (i := i) (u := u) ⟨a,f⟩

@[simp] theorem cell (f : a.Fits u) : (B.draw a f).cell = a.c := B.plan.cell _
@[simp] theorem bit (f : a.Fits u) : (B.draw a f).bit = B.set a u := B.plan.bit _
@[simp] theorem height (f : a.Fits u) : (B.draw a f).height = W.grade i u a.c := B.plan.height _

theorem move_draw (f : a.Fits u) (s : Slot D u v) :
    move D u v (B.draw a f) =
      B.draw (a.lift D (a.fits_slot f s)) (a.lift_fits f s _) :=
  B.plan.action s (show B.plan.Src i u from ⟨a,f⟩)

theorem extend_draw (f : a.Fits u) (g : a.Fits v) (l : u ≤ v) :
    move (Route.refl i) u v (B.draw a f) = B.draw a g := by
  rw [B.move_draw a f (Slot.extend l g.2)]
  let s := Slot.extend l g.2
  have h : (⟨a.lift (Route.refl i) (a.fits_slot f s),a.lift_fits f s _⟩ : {a : Seed F i // a.Fits v}) = ⟨a,g⟩ :=
    Subtype.ext (a.lift_id (a.fits_slot f s))
  exact congrArg (B.plan.build (i := i) (u := v)) h

theorem value_draw (f : a.Fits (U 0)) :
    value (B.draw a f) b U x y ↔ a.reply b U x y := by
  by_cases g : a.eligible U x y
  · have h := a.permitted_below g.2.2
    apply B.plan.read (i := i) (u := U 0) ⟨a,f⟩ g.1 g.2.1
    change range (B.draw a f) x y
    rw [range,B.cell]
    exact h
  rw [a.reply_no g]
  unfold value
  split
  · by_cases h : x.height < (B.draw a f).height ∧ y.height < (B.draw a f).height
    · exact (B.plan.raw (i := i) (u := U 0) ⟨a,f⟩ h.1 h.2).trans (a.reply_no g)
    simp only [Label.read,h,↓reduceDIte]
  rfl

theorem restrict_draw (f : a.Fits u) (s : Slot L u (U 0)) (h : L.Fixes a.c.cut)
    (t : value (move L u (U 0) (B.draw a f)) b U x y) :
    value (move (Route.refl i) u (U 0) (B.draw a f)) b U x y := by
  have g : a.Fits (U 0) := ⟨Nat.lt_of_lt_of_le f.1 s.inc,s.room⟩
  rw [B.move_draw a f s,B.value_draw] at t
  rw [B.extend_draw a f g s.inc,B.value_draw]
  exact a.reply_back _ h t

theorem form (f : a.Fits u) : Form i u (B.draw a f) := by
  refine B.plan.form (i := i) (u := u) ⟨a,f⟩ (fun e => (a.pos e).elim)
    (fun e => (a.pos e).elim) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_
  · intro j v b D s t
    exact B.send a f s t
  intro L v s h U _ e b y z t
  subst v
  have c (D : W.Local i) (s : Slot D u (U 0)) :
      value (B.plan.build (B.plan.hop s (show B.plan.Src i u from ⟨a,f⟩))) b U y z =
      value (move D u (U 0) (B.draw a f)) b U y z :=
    congrArg (fun X => value X b U y z) (B.move_draw a f s).symm
  exact (c _ (Slot.extend s.inc s.room)).mpr (B.restrict_draw a f s h ((c _ s).mp t))
end Bits

end
end YarnI3.Label
