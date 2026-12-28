import YarnI3.PlainData
import YarnI3.Thresholds

/-! Replacement for a relation definable with finitely many fixed parameters. Compile the first two argument slots directly in the v30 language. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Absoluteness
open LTF.A.Model (Ops IsPA num S lt le)
variable {I : Type} {Γ : Scope I X} {u v t : I → X}
  {D : YarnI3.Presentation} {w d b c x y z f g h p q a : X}

def Binary (r : X → X → Prop) (P : X → X → Prop) :=
  ∀ {I : Type} {Γ : Scope I X} {u v : I → X}, Var Γ u → Var Γ v →
    Local r Γ (fun i => P (u i) (v i))

variable {P : X → X → Prop}

theorem Binary.image (e : Binary r P) (U : PureZF r)
    (E : ∀ x, r x d → ∃ y, P x y ∧ ∀ z, P x z → z = y) :
    ∃ b, ∀ y, r y b ↔ ∃ x, r x d ∧ P x y := by
  obtain ⟨L,F⟩ := e (Γ:=More (Root (id : X → X)) (id : X → X)) (Var.root id).wk (Var.top _)
  let s := fun n : Nat => L[n-2]?.getD d
  let t := fun e : X × X => setAt (setAt s 0 e.1) 1 e.2
  let m := N (L.length+2)
  have slots : Supplies m t (More (Root id) id) := by
    intro g v
    cases v with
    | this => exact ⟨N 1,fun _ => ⟨by change 1 < L.length + 2; omega,rfl⟩⟩
    | prev h =>
      change _ = id at h
      cases h
      exact ⟨N 0,fun _ => ⟨by change 0 < L.length + 2; omega,rfl⟩⟩
  have anchors : Provides m t L := by
    intro a h
    obtain ⟨i,g⟩ := List.mem_iff_get.mp h
    refine ⟨N (i.val+2),fun z => ?_⟩
    change i.val+2 < L.length+2 ∧ t z (i.val+2) = a
    exact ⟨Nat.add_lt_add_right i.isLt _,by simp [t,s,setAt,i.isLt,←g]⟩
  obtain ⟨φ,B⟩ := F _ _ slots anchors
  obtain ⟨p,c,_⟩ := B (d,d)
  have eq (x y : X) : Holds r (setAt (setAt s 0 x) 1 y) p ↔ P x y := (B (x,y)).atForm c
  obtain ⟨b,h⟩ := Plain.image U s p d (by simpa only [eq] using E)
  exact ⟨b,by simpa only [eq] using h⟩

theorem Binary.graph (e : Binary r P) (U : PureZF r)
    (E : ∀ x, r x d → ∃ y, P x y ∧ ∀ z, P x z → z = y) :
    ∃ g, Fn r g d ∧ ∀ x y, At r g x y ↔ r x d ∧ P x y := by
  let R := fun x p => ∃ y, P x y ∧ OP r p x y
  have a : Binary r R := by
    intro I Γ x p v t
    unfold R
    apply Local.ex
    exact (e v.wk (Var.top id)).both (Local.op t.wk v.wk (Var.top id))
  obtain ⟨g,j⟩ := a.image (d:=d) U (by
    intro x h
    obtain ⟨y,t,k⟩ := E x h
    obtain ⟨p,o⟩ := ordered U x y
    refine ⟨p,⟨y,t,o⟩,?_⟩
    rintro q ⟨z,u,f⟩
    rw [k z u] at f
    exact f.unique U o)
  have atg (x y) : At r g x y ↔ r x d ∧ P x y := by
    constructor
    · rintro ⟨p,m,l⟩
      obtain ⟨x',h,y',u,t⟩ := (j _).mp m
      obtain ⟨rfl,rfl⟩ := l.inj t
      exact ⟨h,u⟩
    rintro ⟨m,h⟩
    obtain ⟨p,o⟩ := ordered U x y
    exact ⟨p,(j _).mpr ⟨x,m,y,h,o⟩,o⟩
  refine ⟨g,⟨?_,?_⟩,atg⟩
  · intro p m
    obtain ⟨x,h,y,_,t⟩ := (j _).mp m
    exact ⟨x,h,y,t⟩
  intro x h
  obtain ⟨y,t,k⟩ := E _ h
  exact ⟨y,(atg _ _).mpr ⟨h,t⟩,fun z u => (k _ ((atg _ _).mp u).2).symm⟩

theorem loc_dom (D : YarnI3.Presentation) (h : Var Γ u) :
    Local r Γ (fun i => D.Dom r (u i)) := by
  obtain ⟨L,e⟩ := h.expose
  refine ⟨L,fun i s p q => ?_⟩
  obtain ⟨t,k⟩ := e i s p q
  exact ⟨D.domZ t,fun j => D.view_dom (k j)⟩

theorem loc_less (D : YarnI3.Presentation) : Binary r (D.Less r) := by
  intro I Γ x y a b
  obtain ⟨L,e⟩ := a.expose
  obtain ⟨K,f⟩ := b.expose
  refine ⟨L++K,fun i s p q => ?_⟩
  obtain ⟨t,k⟩ := e i s p q.left
  obtain ⟨u,j⟩ := f i s p q.right
  exact ⟨D.lessZ t u,fun z => D.view_less (k z) (j z)⟩

end Absoluteness

end
end YarnI3
