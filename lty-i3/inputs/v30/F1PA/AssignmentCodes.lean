import F1PA.ReadFinish
/-! A coding criterion for the two induction predicates in §23.
Different codes may represent the same assignment or the same value.
All natural numbers serving as indices are from the ambient PA model. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence (Prov tag)
open F1PA.Internal (dt_tag2 dt_tag4)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M X : Type} [Ops M] {n : Nat} {k : Kind}
variable {V : Interpretation M X} {a b c x y z i j p q s : (Fin n → M) → M}


def SameValue (env : M → M → X) (t : M) :=
  ∃ a i b j, t = tag 0 [a,i,b,j] ∧ env a i = env b j
def NamedValue (V : Interpretation M X) (env : M → M → X) (t : M) :=
  ∃ a i m, t = tag 0 [a,i,m] ∧ env a i = V.name m

structure Codes (V : Interpretation M X) where
  env : M → M → X
  good : ∀ a, V.good (env a)
  full : ∀ s, V.good s → ∃ a, env a = s
  eqDef : Definable (SameValue env)
  nameDef : Definable (NamedValue V env)
  truthDef : Definable₂ (fun p a => V.holds p (env a))

theorem dp_change {P Q : (Fin n → M) → Prop} (u : DP P) (h : ∀ e, P e ↔ Q e) : DP Q :=
  (show P = Q from funext fun e => propext (h e)) ▸ u

theorem dt_natCode (h : DT i) : DT (fun e => ZCode.isNat (i e)) := by
  let f := fun e => ext (i e) (Fin.elim0 : Fin 0 → M)
  have t : ∀ j, DT (fun e => f e j) := by
    intro j
    have d : j = 0 := by omega
    subst j
    exact h
  obtain ⟨l,u⟩ := Cutoff.tuple f t
  refine ⟨l,fun ρ hr => ?_⟩
  obtain ⟨s,hs⟩ := u ρ hr
  let p := LaverReflection.natZ (LaverReflection.slot 0) (LaverReflection.inc (LaverReflection.slot 0)) 1
  refine ⟨p.sub s,fun e => ?_⟩
  rw [val_sub,show (fun j => val (join ρ e) (s j)) = f e from funext (hs e)]
  rfl

namespace Codes
variable (C : Codes V)

def Edit (a i b j c : M) := C.env c = put (C.env a) i (C.env b j)

theorem edit_iff (a i b j c : M) : C.Edit a i b j c ↔
    C.env c i = C.env b j ∧ ∀ z, ¬z = i → C.env c z = C.env a z := by
  constructor
  · intro h
    rw [show C.env c = _ from h,here]
    exact ⟨rfl,fun z n => away _ _ n⟩
  rintro ⟨h,t⟩
  apply funext
  intro u
  by_cases ui : u = i
  · subst u; rw [here,h]
  rw [away _ _ ui,t _ ui]

include C in
theorem inhabited : ∃ s, V.good s := ⟨_,C.good (num 0)⟩

theorem any (x : X) : ∃ a, C.env a (num 0) = x := by
  obtain ⟨a,t⟩ := C.full _ (V.update (C.good (num 0)) (num 0) x)
  exact ⟨a,by rw [t,here]⟩

theorem all_iff (p : M) : V.TrueAtAll p ↔ ∀ a, V.holds p (C.env a) := by
  refine ⟨fun h a => h _ (C.good _),?_⟩
  intro h s g
  obtain ⟨a,rfl⟩ := C.full s g
  exact h a

theorem ind_iff (p i : M) : V.Independent p i ↔
    ∀ a b c, C.Edit a i b (num 0) c → (V.holds p (C.env c) ↔ V.holds p (C.env a)) := by
  constructor
  · intro h a b c u
    rw [show C.env c = _ from u]
    exact h _ (C.good _) _
  intro h s g x
  obtain ⟨a,rfl⟩ := C.full _ g
  obtain ⟨b,rfl⟩ := C.any x
  obtain ⟨c,w⟩ := C.full _ (V.update g i (C.env b (num 0)))
  rw [← w]
  exact h a b c w

theorem subst_iff (p i j q : M) : V.Subst p i j q ↔
    ∀ a c, C.Edit a i a j c → (V.holds q (C.env a) ↔ V.holds p (C.env c)) := by
  constructor
  · intro h a c u
    rw [show C.env c = _ from u]
    exact h _ (C.good _)
  intro h s g
  obtain ⟨a,rfl⟩ := C.full _ g
  obtain ⟨c,w⟩ := C.full _ (V.update g i (C.env a j))
  rw [← w]
  exact h _ _ w

theorem names_iff (m i p : M) : V.Names m i p ↔
    lt i (num 2) ∧ ∀ a, C.env a i = V.name m → V.holds p (C.env a) := by
  refine ⟨fun h => ⟨h.1,fun a => h.2 _ (C.good _)⟩,fun h => ⟨h.1,?_⟩⟩
  intro s g
  obtain ⟨a,rfl⟩ := C.full _ g
  exact h.2 a

theorem hit_iff (h f : M) : V.Hit h f ↔
    ∃ a, (∀ i, lt i h → ∃ j b, C.env b j = C.env a i ∧ V.holds (ZCode.isNat j) (C.env b)) ∧
      V.holds f (C.env a) := by
  constructor
  · rintro ⟨s,g,t,u⟩
    obtain ⟨a,rfl⟩ := C.full _ g
    refine ⟨a,?_,u⟩
    intro i p
    obtain ⟨j,s,g,e,w⟩ := t _ p
    obtain ⟨b,rfl⟩ := C.full s g
    exact ⟨j,b,e,w⟩
  rintro ⟨a,t,u⟩
  refine ⟨_,C.good a,?_,u⟩
  intro i p
  obtain ⟨j,b,e,w⟩ := t _ p
  exact ⟨j,_,C.good b,e,w⟩

end Codes
end
end F1PA.Reading
