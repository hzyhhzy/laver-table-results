import YarnI3.Realize

/-! Every v30 local formula in the ordinary language translates to an auxiliary formula, using a finite list of parameter slots. Quantifiers bind actual labels modulo observational equivalence. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

open F1PA.Labels
variable {I J : Type} {Γ : Cut.Slots I (Obj u)}


namespace Ambient
variable (V : Ambient u)

def Expresses (Γ : Cut.Slots I (Obj u)) (p : I → Prop) :=
  ∃ l : List (I → Obj u), (∀ x ∈ l, Γ x) ∧
  ∀ {A : SortOf H} (r : Assignment u I A), r.names (fun _ => V.zero) →
    (∀ x ∈ l, r.names x) → r.says p

namespace Expresses
variable {V : Ambient u} {x y z : I → Obj u} {p q : I → Prop}

theorem binary {c : Prop → Prop → Prop}
    (f : ∀ {A : SortOf H} {r : Assignment u I A}, r.says p → r.says q →
      r.says (fun i => c (p i) (q i)))
    (a : V.Expresses Γ p) (b : V.Expresses Γ q) :
    V.Expresses Γ (fun i => c (p i) (q i)) := by
  obtain ⟨l,k,t⟩ := a
  obtain ⟨m,j,h⟩ := b
  refine ⟨l ++ m,fun x e => (List.mem_append.mp e).elim (k x) (j x),?_⟩
  exact fun r d g => f (t r d fun x e => g x (List.mem_append_left _ e))
    (h r d fun x e => g x (List.mem_append_right _ e))

theorem drop (l : List (I × Obj u → Obj u)) (h : ∀ x ∈ l, Cut.Up Γ x) :
    ∃ m : List (I → Obj u), (∀ x ∈ m, Γ x) ∧
      ∀ {A : SortOf H} (r : Assignment u I A), (∀ x ∈ m, r.names x) →
        ∀ x ∈ l, r.up.names x := by
  induction l with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons x l ih =>
    obtain ⟨m,k,t⟩ := ih (fun g p => h g (List.mem_cons_of_mem x p))
    cases h x List.mem_cons_self with
    | here =>
      refine ⟨m,k,fun r d x e => ?_⟩
      rcases List.mem_cons.mp e with rfl|p
      · exact r.here
      exact t r d x p
    | prev v =>
      refine ⟨_::m,by simp only [List.mem_cons,forall_eq_or_imp]; exact ⟨v,k⟩,?_⟩
      intro A r d x e
      rcases List.mem_cons.mp e with rfl|b
      · exact (d _ List.mem_cons_self).prev
      exact t r (fun y z => d y (List.mem_cons_of_mem _ z)) x b

theorem ex {p : I → Obj u → Prop}
    (a : V.Expresses (Cut.Up Γ) (fun k => p k.1 k.2)) :
    V.Expresses Γ (fun i => ∃ x, p i x) := by
  obtain ⟨l,k,t⟩ := a
  obtain ⟨m,g,d⟩ := drop l k
  refine ⟨m,g,?_⟩
  intro A r z e
  obtain ⟨f,h⟩ := t r.up z.prev (d r e)
  refine ⟨f.ex,fun i v b => (v.ex V.cover f).trans ?_⟩
  constructor
  · rintro ⟨x,w⟩
    exact ⟨x.point,(h (i,x.point) _ ⟨v,x,b,rfl,rfl⟩).mp w⟩
  rintro ⟨x,w⟩
  exact ⟨x.rep,(h (i,x) _ ⟨v,x.rep,b,x.point_rep,rfl⟩).mpr w⟩

theorem neg (a : V.Expresses Γ p) : V.Expresses Γ (fun i => ¬ p i) := by
  obtain ⟨l,k,t⟩ := a
  exact ⟨l,k,fun r z h => (t r z h).unary⟩

theorem all {p : I → Obj u → Prop}
    (a : V.Expresses (Cut.Up Γ) (fun k => p k.1 k.2)) :
    V.Expresses Γ (fun i => ∀ x, p i x) := by
  have h := (ex (p := fun i x => ¬ p i x) a.neg).neg
  simpa only [not_exists,Classical.not_not] using h

end Expresses

theorem translate {p : I → Unit → Prop} (h : Cut.Local V.space.bare Γ p) :
    V.Expresses Γ (fun i => p i ()) := by
  induction h with
  | eq x y => exact ⟨[_,_],by simp only [List.mem_cons,forall_eq_or_imp]; exact ⟨x,y,by simp⟩,
      fun _ _ k => (k _ List.mem_cons_self).id V.cover (k _ (by simp))⟩
  | mem x y => exact ⟨[_,_],by simp only [List.mem_cons,forall_eq_or_imp]; exact ⟨x,y,by simp⟩,
      fun _ z k => (k _ List.mem_cons_self).child (k _ (by simp)) z⟩
  | low x y => exact ⟨[_,_],by simp only [List.mem_cons,forall_eq_or_imp]; exact ⟨x,y,by simp⟩,
      fun _ _ k => (k _ List.mem_cons_self).low (k _ (by simp))⟩
  | tri x y z => exact ⟨[_,_,_],by simp only [List.mem_cons,forall_eq_or_imp]; exact ⟨x,y,z,by simp⟩,
      fun _ _ k => (k _ List.mem_cons_self).read (k _ (by simp)) (k _ (by simp))⟩
  | valid x =>
    refine ⟨[],by simp,?_⟩
    intro A r z _
    obtain ⟨f,_⟩ := z
    exact ⟨Formula.equal f f,fun _ v _ =>
      (v.equal V.cover f f).trans ⟨fun _ => trivial,fun _ => Env.Equiv.refl _⟩⟩
  | extra _ x y => exact ⟨[_,_],by simp only [List.mem_cons,forall_eq_or_imp]; exact ⟨x,y,by simp⟩,
      fun _ z k => (k _ List.mem_cons_self).child (k _ (by simp)) z⟩
  | neg _ k => exact k.neg
  | both _ _ a b => exact Expresses.binary (Assignment.says.binary Env.and) a b
  | either _ _ a b => exact Expresses.binary (Assignment.says.binary Env.or) a b
  | arr _ _ a b => exact Expresses.binary (c := fun a b => a → b) (Assignment.says.binary (c := fun a b => a → b) (b := Formula.imp) Env.imp) a b
  | iff _ _ a b => exact Expresses.binary (Assignment.says.binary Env.iff) a b
  | ex _ a => exact Expresses.ex a
  | all _ a => exact Expresses.all a

end Ambient

end SortOf

end
end YarnI3
