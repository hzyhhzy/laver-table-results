import YarnBridge.UpNumbers

/-! Restrict arithmetic to a transitive rank containing omega, via totality inside and preservation up to the ambient world. -/
namespace YarnBridge
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
open LTF.CHOICE
open YarnI3 YarnI3.FiniteLift
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

open LTF.A.Model (Ops IsPA num S le lt le_refl add mul pow)
variable {M : Type} [Ops M] [IsPA M] {w D f : X} {j : X → Y}
namespace Preserve

variable (V : F1PA.Sets.Presentation r w M) (F : Frame r D) (hw : r w D) (P : PureZF (Rel r D))

theorem valInitial (h : Trans r D) :
    LTF.G.Initial (Rel r D) r (Subtype.val : InSet r D → X) :=
  ⟨fun _ _ => Subtype.ext,fun _ _ => Iff.rfl,fun x y m => ⟨⟨y,h _ x.property _ m⟩,rfl⟩⟩

def down : F1PA.Sets.Presentation (Rel r D) (⟨w,hw⟩ : InSet r D) M :=
  let a := fun i => (⟨V.bar i,F.trans _ hw _ (V.mem i)⟩ : InSet r D)
  let u := (⟨w,hw⟩ : InSet r D)
  let J := valInitial F.trans
  let W := Numeric.lower_omega F V.omega hw
  let m := fun i => show Rel r D (a i) u from V.mem i
  { bar := a
    U := P
    omega := W
    mem := m
    full := by
      intro x h
      obtain ⟨k,t⟩ := V.full x.val h
      exact ⟨k,Subtype.ext t⟩
    inj := fun h => V.inj (congrArg Subtype.val h)
    numeral := V.numeral
    zero := (F.empty _).mpr V.zero
    next := fun i => (F.succ _ _).mpr (V.next i)
    order := V.order
    plus := by
      intro x y z
      have f : ∀ t, Sum (Rel r D) (a x) (a y) t → t = a (add x y) :=
        fun t h => Subtype.ext ((V.plus x y _).mp (Arithmetic.sendPlus J h))
      obtain ⟨t,_,h⟩ := plus_total P W (m x) (m y)
      exact ⟨f _,fun e => ((f t h).trans e.symm) ▸ h⟩
    times := by
      intro x y z
      have f : ∀ t, Times (Rel r D) (a x) (a y) t → t = a (mul x y) :=
        fun t h => Subtype.ext ((V.times x y _).mp (Arithmetic.sendTimes J h))
      obtain ⟨t,_,h⟩ := times_total P W (m x) (m y)
      exact ⟨f _,fun e => ((f t h).trans e.symm) ▸ h⟩
    power := by
      intro x y z
      have f : ∀ t, Exponent (Rel r D) (a x) (a y) t → t = a (pow x y) :=
        fun t h => Subtype.ext ((V.power x y _).mp (Arithmetic.sendPower J h))
      obtain ⟨t,_,h⟩ := power_total P W (m x) (m y)
      exact ⟨f _,fun e => ((f t h).trans e.symm) ▸ h⟩ }

end Preserve

end
end YarnBridge
