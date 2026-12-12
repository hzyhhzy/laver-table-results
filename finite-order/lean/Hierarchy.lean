import Signed
/-! A level of the hierarchy. Each membership literal reserves a prefix
    through the rank of the input guard, followed by one budget coordinate.
    Both signs have the same order of variance in both arguments. -/
set_option autoImplicit false
namespace LaverCPS
open InnerInduction

def unitMap (P : Dom) : Map P One :=
  ⟨fun _ _ => (), fun _ _ _ => rfl, fun _ _ => Nat.zero_le _⟩

structure Stage where
  P : Dom
  g : Ty P
  le : ∀ w, El P w → El P w → Prop
  refl : ∀ w x, le w x x
  act : ∀ w j x y, le w x y → le w ((P w).go j x) ((P w).go j y)
  below : ∀ w j x, le w ((P w).go j x) x

def numbers : Stage where
  P := N
  g := Ty.top N
  le _ := Eq
  refl _ _ := rfl
  act _ _ _ _ h := h
  below _ _ _ := rfl

structure Name (X : Stage) (w : Frame) where
  supp : Nat
  rd : w.s.M → Bool → El X.P w → SeqN → Prop

variable {X : Stage} {w : Frame}
def shift (j : w.s.M) (x : Name X w) : Name X w :=
  ⟨w.s.pt j x.supp, fun k => x.rd (w.s.mul k j)⟩

theorem Name.ext {x y : Name X w} (hc : x.supp = y.supp)
    (hr : ∀ j, x.rd j = y.rd j) : x = y := by
  cases x; cases y; congr; exact funext hr

@[simp] theorem shift_e (x : Name X w) : shift w.s.e x = x :=
  Name.ext (w.s.pt_e _) fun j => congrArg x.rd (w.s.mul_e j)

theorem shift_mul (j m : w.s.M) (x : Name X w) :
    shift (w.s.mul j m) x = shift j (shift m x) :=
  Name.ext (w.s.pt_mul _ _ _) fun i => congrArg x.rd (w.s.assoc i j m).symm

structure Valid (x : Name X w) : Prop where
  supported : ∀ j h, Fix w.s h ((shift j x).supp + 1) → shift h (shift j x) = shift j x
  up : ∀ j b a t v, Before t v (X.g.r+1) → t (X.g.r+1) ≤ v (X.g.r+1) →
    x.rd j b a t → x.rd j b a v
  mono : ∀ j b a a' t, X.le w a a' → x.rd j b a t → x.rd j b a' t
  push : ∀ j h b a t, x.rd j b a t →
    x.rd (w.s.mul h j) b ((X.P w).go h a) (onSeq h t)
  back : ∀ j h b a t, x.rd (w.s.mul h j) b a t → x.rd j b a t

abbrev Object (X : Stage) (w : Frame) := {x : Name X w // Valid x}

def move (j : w.s.M) (x : Object X w) : Object X w := by
  refine ⟨shift j x.val, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h hfix
    rw [←shift_mul k j x.val] at hfix ⊢
    exact x.property.supported _ _ hfix
  · exact fun k => x.property.up (w.s.mul k j)
  · exact fun k => x.property.mono (w.s.mul k j)
  · intro k h b a t hx
    change x.val.rd (w.s.mul (w.s.mul h k) j) b ((X.P w).go h a) (onSeq h t)
    rw [w.s.assoc]
    exact x.property.push _ _ _ _ _ hx
  · intro k h b a t hx
    change x.val.rd (w.s.mul (w.s.mul h k) j) b a t at hx
    rw [w.s.assoc] at hx
    exact x.property.back _ _ _ _ _ hx

def Below (x y : Object X w) :=
  ∀ j b a t, x.val.rd j b a t → y.val.rd j b a t

theorem move_below (j : w.s.M) (x : Object X w) : Below (move j x) x := by
  intro k b a t h
  change x.val.rd (w.s.mul k j) b a t at h
  rw [← w.s.square] at h
  exact x.property.back _ _ _ _ _ h

def Power (X : Stage) : Dom := fun w => {
  Obj := Object X w
  supp x := x.val.supp
  go := move
  unit x := Subtype.ext (shift_e x.val)
  comp j m x := Subtype.ext (shift_mul j m x.val)
  bound j x := Nat.le_refl _
  fix j c x h hxc := by
    apply Subtype.ext
    change shift j x.val = x.val
    have hs := x.property.supported w.s.e j
    rw [shift_e] at hs
    exact hs fun i hi => h i (Nat.lt_of_lt_of_le hi hxc) }

def lit (P : Dom) (X : Stage) (b : Bool) : Ty (P ⋄ Power X ⋄ X.P) where
  r := X.g.r+1
  ok := .inr (by omega)
  holds w p t := p.1.2.val.rd w.s.e b p.2 t
  reg w := by
    constructor
    · intro p t j h
      have a := p.1.2.property.push _ j _ _ _ h
      change p.1.2.val.rd (w.s.mul w.s.e j) b ((X.P w).go j p.2) (onSeq j t)
      rw [w.s.e_mul]; rw [w.s.mul_e] at a; exact a
    · exact fun p => p.1.2.property.up _ _ p.2

def literals (P : Dom) (X : Stage) : Signs (P ⋄ Power X ⋄ X.P) :=
  ⟨lit P X true,lit P X false⟩

def nextStage (X : Stage) : Stage where
  P := Power X
  g := ((literals One X).cert X.g).sub ((unitMap (Power X)).pair (ident (Power X)))
  le _ := Below
  refl _ _ _ _ _ _ h := h
  act w j _ _ h k := h (w.s.mul k j)
  below _ := move_below

theorem next_height (X : Stage) : (nextStage X).g.r = X.g.r + 5 := by
  change max (max X.g.r (max (X.g.r+1) (X.g.r+1))+2)
    (max X.g.r (max (X.g.r+1+2) (X.g.r+1+2))+2) = _
  omega

end LaverCPS
