import YarnI3.Oracle

/-! An arbitrary set of arithmetic pair codes gives an internal ordered-pair graph, without a definability restriction on the set of codes. -/
namespace YarnI3
open F1PA.Sets hiding pair
open scoped F1PA.Sets.World
open LTF.HUGE.Standard.Template
open LaverReflection (T Z N exZ joinZ andS atZ memZ)
open LTF.B.Fm (setAt)
open LTF.A.Model (Ops IsPA num S le lt pair Definable₂ pair_inj dp_ex dp_eq dt_pair dt_var)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

namespace Inner
variable {X : Type} (A : World X)
local infixr:40 " ⋏ " => joinZ andS

def fstCode {M : Type} [Ops M] (k x : M) := ∃ y, k = pair x y
def sndCode {M : Type} [Ops M] (k y : M) := ∃ x, k = pair x y

theorem fstCode_def : Definable₂ (fstCode (M := A.NatIn)) := by
  unfold Definable₂ fstCode
  exact dp_ex (dp_eq (dt_var 1) (dt_pair (dt_var 2) (dt_var 0)))

theorem sndCode_def : Definable₂ (sndCode (M := A.NatIn)) := by
  unfold Definable₂ sndCode
  exact dp_ex (dp_eq (dt_var 1) (dt_pair (dt_var 0) (dt_var 2)))

def decodeZ (t c g h : T) :=
  F1PA.Sets.Presentation.someNat fun i => F1PA.Sets.Presentation.someNat fun x =>
    LaverReflection.ordered t i x ⋏
    (F1PA.Sets.Presentation.someNat fun w => memZ w c ⋏ atZ g w i ⋏ atZ h w x)

theorem decode_view {t c g h i : T} {s : Nat → X} {p C G H : X}
    (a : Slot i s t p) (b : Slot i s c C) (u : Slot i s g G) (v : Slot i s h H) :
    View A.rel i s (decodeZ t c g h)
      (∃ i x : A.NatIn, OP A.rel p i.val x.val ∧ ∃ w : A.NatIn, A.rel w.val C ∧
        At A.rel G w.val i.val ∧ At A.rel H w.val x.val) := by
  apply A.presentation.existential
  intro i
  apply A.presentation.existential
  intro x
  apply View.both (view_OP a.wk.wk Slot.top.wk Slot.top)
  apply A.presentation.existential
  intro w
  apply View.both (View.mem Slot.top b.wk.wk.wk)
  exact View.both (view_At u.wk.wk.wk Slot.top Slot.top.wk.wk)
    (view_At v.wk.wk.wk Slot.top Slot.top.wk)

theorem of_codes (R : A.NatIn → A.NatIn → Prop) (C : X)
    (r : ∀ i j, A.rel (pair i j : A.NatIn).val C ↔ R i j) : Represented A R := by
  letI : IsPA A.NatIn := A.pa
  obtain ⟨G,g⟩ := A.presentation.binary _ (fstCode_def A)
  obtain ⟨H,h⟩ := A.presentation.binary _ (sndCode_def A)
  obtain ⟨B,full⟩ := pair_space A.U A.w
  obtain ⟨F,s⟩ := F1PA.Sets.cut A.U B
    (s := setAt (setAt (setAt (fun _ => B) 1 C) 2 G) 3 H) (i := N 4)
    (φ := decodeZ (N 0) (N 1) (N 2) (N 3))
    (fun p => decode_view A (p := p) (C := C) (G := G) (H := H)
      ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩)
  refine ⟨F,fun i j => ?_⟩
  rw [← r]
  constructor
  · rintro ⟨p,u,v⟩
    obtain ⟨_,a,b,k,w,t,c,d⟩ := (s p).mp u
    obtain ⟨y,e⟩ := (g w a).mp c
    obtain ⟨x,l⟩ := (h w b).mp d
    have f : a = i := Subtype.ext (k.inj v).1
    have m : b = j := Subtype.ext (k.inj v).2
    have z : y = b := (pair_inj (e.symm.trans l)).2
    rwa [e,z,f,m] at t
  intro t
  obtain ⟨p,u⟩ := ordered A.U i.val j.val
  exact ⟨p,(s p).mpr ⟨full _ _ _ i.property j.property u,i,j,u,pair i j,t,
    (g _ _).mpr ⟨_,rfl⟩,(h _ _).mpr ⟨_,rfl⟩⟩,u⟩

end Inner
end
end YarnI3
