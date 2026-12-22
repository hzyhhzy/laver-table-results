import Almost.Seed

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Seed
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

variable {V : Seed O} {α β γ : Type u}

namespace Obj

def map (f : α → β) (a : V.Obj α) : V.Obj β := V.roll _ (a.based.comp f)

def zip (f : α → β → γ) (a : V.Obj α) (b : V.Obj β) : V.Obj γ :=
  V.roll _ (a.based.combine b.based f)

def app (p : V.Obj (α → β)) (a : V.Obj α) : V.Obj β :=
  zip (fun f x => f x) p a

theorem map_spec (f : α → β) (a : V.Obj α) :
    V.many (fun x => (map f a).atx x = f (a.atx x)) := V.mk_spec _ (a.based.comp f)

theorem zip_spec (f : α → β → γ) (a : V.Obj α) (b : V.Obj β) :
    V.many (fun x => (zip f a b).atx x = f (a.atx x) (b.atx x)) :=
  V.mk_spec _ (a.based.combine b.based f)

theorem app_spec (p : V.Obj (α → β)) (a : V.Obj α) :
    V.many (fun x => (p.app a).atx x = p.atx x (a.atx x)) :=
  zip_spec (fun (f : α → β) x => f x) p a

theorem map_j (V : Seed O) (f : α → β) (a : α) :
    map f (V.j a) = V.j (f a) :=
  ext (V.U.mono₃ (map_spec f (V.j a)) (V.j_spec a) (V.j_spec (f a))
    fun _ u v w => u.trans ((congrArg f v).trans w.symm))

theorem zip_j (V : Seed O) (f : α → β → γ) (a : α) (b : β) :
    zip f (V.j a) (V.j b) = V.j (f a b) := by
  refine ext (V.U.mono₃ (zip_spec f (V.j a) (V.j b)) (V.U.both (V.j_spec a) (V.j_spec b))
    (V.j_spec (f a b)) ?_)
  exact fun _ u v w => u.trans ((congrArg₂ f v.1 v.2).trans w.symm)
end Obj

open Obj

/-- Small families of prescribed values can be joined into a single internal
function. The diagonal intersection need only protect the one input for which
we are currently checking the value. -/
theorem code_small (V : Seed O) [Nonempty β] {D : Set (V.Obj α)}
    (small : #D < width V.s) (g : V.Obj α → V.Obj β) :
    ∃ F : V.Obj (α → β), ∀ a ∈ D, F.app a = g a := by
  obtain ⟨d,hd,eq⟩ := segment small
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  let a := fun i : Iio d => (e.symm i).val
  let b := fun i : Iio d => g (a i)
  let chooseMap := fun (z : Set O) (l : Iio d → α) (r : Iio d → β) (y : α) =>
    Classical.epsilon (fun t => ∃ i : Iio d, i.val ∈ z ∧ l i = y ∧ t = r i)
  let f := fun (x : Set O) => chooseMap (x ∩ Iio d) (fun i => (a i).atx x) (fun i => (b i).atx x)
  have da := V.big.init d hd
  have ha : Based V.s (fun x i => (a i).atx x) :=
    Based.family V.big da (fun i => (a i).based)
  have hb : Based V.s (fun x i => (b i).atx x) :=
    Based.family V.big da (fun i => (b i).based)
  have hf : Based V.s f :=
    ((Based.section_at hd).combine ha chooseMap).combine hb (fun p r => p r)
  refine ⟨V.roll f hf,?_⟩
  intro q hq
  let i := e ⟨q,hq⟩
  have iq : a i = q := congrArg Subtype.val (e.symm_apply_apply ⟨q,hq⟩)
  let test := fun (x : Set O) (z : O) =>
    ∀ h : z < d, (a ⟨z,h⟩).atx x = q.atx x → (⟨z,h⟩ : Iio d) = i
  have based : Based V.s test := ha.combine q.based
    (fun l y z => ∀ h : z < d, l ⟨z,h⟩ = y → (⟨z,h⟩ : Iio d) = i)
  have check : ∀ z, z < d → V.many (fun x => test x z) := by
    intro z hz
    by_cases same : (⟨z,hz⟩ : Iio d) = i
    · exact V.U.pure (fun _ _ _ => same)
    have ne : a ⟨z,hz⟩ ≠ q := fun u =>
      same (e.symm.injective (Subtype.ext (u.trans iq.symm)))
    exact V.U.mono (ne_iff.mp ne) fun _ h _ w => (h w).elim
  have rep : V.many (fun x => f x (q.atx x) = (g q).atx x) := by
    refine V.U.mono₂ (V.fine i.val (i.property.trans hd)) (V.diag d hd test based check) ?_
    intro x h k
    have ex : ∃ t, ∃ z : Iio d, z.val ∈ x ∩ Iio d ∧ (a z).atx x = q.atx x ∧ t = (b z).atx x :=
      ⟨_,i,⟨h,i.property⟩,by rw [iq],rfl⟩
    obtain ⟨z,hz,tz,w⟩ := Classical.epsilon_spec ex
    have zi : z = i := k z.val z.property hz.1 z.property tz
    change f x (q.atx x) = (b z).atx x at w
    rw [w,zi]
    exact congrArg (fun p => (g p).atx x) iq
  exact Obj.ext (V.U.mono₃ (app_spec (V.roll f hf) q) (V.mk_spec f hf) rep
    fun x t h w => t.trans ((congrFun h (q.atx x)).trans w))

theorem preserve_wf (V : Seed O) {r : α → α → Prop} (wf : WellFounded r) :
    WellFounded (fun a b : V.Obj α => V.many (fun x => r (a.atx x) (b.atx x))) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨?_⟩
  rintro ⟨f,hf⟩
  have hb : Based V.s (fun x n => r ((f (n+1)).atx x) ((f n).atx x)) :=
    by
      have e : #(ULift.{u} ℕ) ≤ ℵ₀ := mk_le_aleph0
      have g : Based V.s (fun x (n : ULift.{u} ℕ) =>
            r ((f (n.down+1)).atx x) ((f n.down).atx x)) :=
        Based.family V.big (e.trans_lt V.big.unct) fun n =>
          (f (n.down+1)).based.combine (f n.down).based r
      exact g.comp fun p n => p ⟨n⟩
  obtain ⟨x,hx⟩ := V.U.exists_mem (V.count _ hb hf)
  rw [wellFounded_iff_isEmpty_descending_chain] at wf
  exact wf.false ⟨fun n => (f n).atx x,hx⟩

end ThreeHuge.Almost.Seed
