import Almost.Reify

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Seed
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

variable {V : Seed O} {α : Type u}

namespace Obj
variable [LinearOrder α]

instance objLE : LE (V.Obj α) := ⟨fun a b => V.many fun x => a.atx x ≤ b.atx x⟩
instance objLT : LT (V.Obj α) := ⟨fun a b => V.many fun x => a.atx x < b.atx x⟩

theorem le_iff {a b : V.Obj α} :
    a ≤ b ↔ V.many fun x => a.atx x ≤ b.atx x := Iff.rfl
theorem lt_iff {a b : V.Obj α} :
    a < b ↔ V.many fun x => a.atx x < b.atx x := Iff.rfl

instance ord : LinearOrder (V.Obj α) where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl a := V.U.pure fun _ => le_rfl
  le_trans a b c h k := V.U.mono₂ (le_iff.mp h) (le_iff.mp k) fun _ p q => p.trans q
  le_antisymm a b h k := ext (V.U.mono₂ (le_iff.mp h) (le_iff.mp k) fun _ p q => le_antisymm p q)
  lt_iff_le_not_ge a b := by
    rw [lt_iff,le_iff,le_iff]
    constructor
    · intro h
      refine ⟨V.U.mono h fun _ k => k.le,?_⟩
      exact fun k => V.U.no (V.U.mono₂ h k fun _ p q => p.not_ge q)
    · rintro ⟨_,k⟩
      exact V.U.mono ((V.U.ultra _).resolve_left k) fun _ p => lt_of_not_ge p
  le_total a b := by
    rcases V.U.ultra (fun x => a.atx x ≤ b.atx x) with h|h
    · exact .inl h
    · exact .inr (V.U.mono h fun _ p => le_of_not_ge p)
  toDecidableLE := Classical.decRel _

instance wf [WellFoundedLT α] : WellFoundedLT (V.Obj α) := ⟨V.preserve_wf wellFounded_lt⟩

theorem j_mono (V : Seed O) : StrictMono (V.j (α:=α)) := by
  intro x y h
  exact lt_iff.mpr (V.U.mono₂ (V.j_spec x) (V.j_spec y) fun _ e f => e.trans_lt (h.trans_eq f.symm))

theorem j_le (V : Seed O) {x y : α} : V.j x ≤ V.j y ↔ x ≤ y := (j_mono V).le_iff_le
theorem j_lt (V : Seed O) {x y : α} : V.j x < V.j y ↔ x < y := (j_mono V).lt_iff_lt

theorem lt_j {a : V.Obj α} {b : α} : a < V.j b ↔ V.many (fun x => a.atx x < b) := by
  rw [lt_iff]
  exact ⟨fun h => V.U.mono₂ h (V.j_spec b) fun _ p q => p.trans_eq q,
    fun h => V.U.mono₂ h (V.j_spec b) fun _ p q => p.trans_eq q.symm⟩

theorem eq_j {a : V.Obj α} {b : α} : a = V.j b ↔ V.many (fun x => a.atx x = b) := by
  rw [eq_iff]
  exact ⟨fun h => V.U.mono₂ h (V.j_spec b) fun _ p q => p.trans q,
    fun h => V.U.mono₂ h (V.j_spec b) fun _ p q => p.trans q.symm⟩

instance top [OrderTop α] : OrderTop (V.Obj α) where
  top := V.j (⊤ : α)
  le_top a := le_iff.mpr (V.U.mono (V.j_spec (⊤ : α)) fun _ e => le_top.trans_eq e.symm)

instance bot [OrderBot α] : OrderBot (V.Obj α) where
  bot := V.j (⊥ : α)
  bot_le a := le_iff.mpr (V.U.mono (V.j_spec (⊥ : α)) fun _ e => e.trans_le bot_le)

end Obj

open Obj
/-- Continuity of the direct limit at s. A bounded representative has a
range of size less than s when restricted to its support. -/
theorem continuous (V : Seed O) {a : V.Ord} (h : a < V.j V.s) :
    ∃ d, d < V.s ∧ a < V.j d := by
  obtain ⟨r,hr,c⟩ := a.based
  let f := fun y : Set (Iio r) => a.atx (Subtype.val '' y)
  let g := fun y => if f y < V.s then f y else ⊥
  have gs : ∀ y, g y < V.s := by
    intro y
    unfold g
    split
    · assumption
    · exact V.pos
  obtain ⟨d,hd,e⟩ := V.big.bound (V.big.strong r hr) g gs
  refine ⟨d,hd,lt_j.mpr (V.U.mono (lt_j.mp h) ?_)⟩
  intro x hx
  let y := (Subtype.val : Iio r → O) ⁻¹' x
  have eq : f y = a.atx x := by
    have z : Subtype.val '' y = x ∩ Iio r := by
      ext i
      constructor
      · rintro ⟨i,h,rfl⟩; exact ⟨h,i.property⟩
      · rintro ⟨p,q⟩; exact ⟨⟨i,q⟩,p,rfl⟩
    unfold f
    rw [z,c]
  have k := e y
  unfold g at k
  rwa [eq,if_pos hx] at k

end ThreeHuge.Almost.Seed
