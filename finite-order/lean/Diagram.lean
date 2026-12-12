import Stages
/-! The limit of the finite diagrams. Accepting a formula is stable under
    changing the stage. Existence at any stage has a witness at some later one. -/
set_option autoImplicit false
namespace ZOmega.Henkin
open FiniteTypes (Lev V VN Ren Ctx wk lift plug keepArg)
open FiniteTypes.Lev
variable {i j l : Nat} {k : Lev}

def Yes (a : Form (CtxAt i)) :=
  ∃ j, ∃ e : i ≤ j, a.ren (emb e) ∈ Assertions j

theorem here {a : Form (CtxAt i)} (m : a ∈ Assertions i) : Yes a := by
  refine ⟨i,Nat.le_refl _,?_⟩
  rw [Form.ident _ _ (fun v => diag _ v)]
  exact m

theorem ren_joint (a : Form (CtxAt i)) (u : i ≤ j) (v : j ≤ l) :
    (a.ren (emb u)).ren (emb v) = a.ren (emb (Nat.le_trans u v)) :=
  Form.comp _ _ _ _ (fun x => joint u v x)

theorem advance {a : Form (CtxAt i)} (u : i ≤ j) (v : j ≤ l)
    (m : a.ren (emb u) ∈ Assertions j) :
    a.ren (emb (Nat.le_trans u v)) ∈ Assertions l := by
  rw [←ren_joint a u v]
  exact (chain _ _ v).keep _ m

theorem persists (a : Form (CtxAt i)) (u : i ≤ j) :
    Yes (a.ren (emb u)) ↔ Yes a := by
  constructor
  · rintro ⟨l,v,m⟩
    rw [ren_joint] at m
    exact ⟨_,_,m⟩
  · rintro ⟨l,v,m⟩
    refine ⟨j+l,by omega,?_⟩
    rw [ren_joint]
    exact advance v (by omega) m

theorem together (Γ : Hyps (CtxAt i)) (h : ∀ a, a ∈ Γ → Yes a) :
    ∃ j, ∃ e : i ≤ j, ∀ a, a ∈ Γ → a.ren (emb e) ∈ Assertions j := by
  induction Γ with
  | nil => exact ⟨i,Nat.le_refl _,fun _ m => nomatch m⟩
  | cons a Γ ih =>
    obtain ⟨j,p,t⟩ := h a List.mem_cons_self
    obtain ⟨l,q,u⟩ := ih fun _ m => h _ (List.mem_cons_of_mem _ m)
    refine ⟨j+l,by omega,?_⟩
    intro b m
    rcases List.mem_cons.mp m with rfl|r
    · exact advance p (by omega) t
    · exact advance q (by omega) (u _ r)

theorem coherent {Γ : Hyps (CtxAt i)} (h : ∀ a, a ∈ Γ → Yes a) : Cons Γ := by
  obtain ⟨j,e,u⟩ := together _ h
  intro d
  apply (seq j).ok
  refine .thin ?_ (d.reindex (emb e))
  intro a m
  obtain ⟨c,z,rfl⟩ := List.mem_map.mp m
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp z
  rw [←rename]
  exact inside (u b mb)

theorem agrees {Γ : Hyps (CtxAt i)} (h : ∀ a, a ∈ Γ → Yes a) :
    ¬Refute Γ := (coherent h).no

theorem add {a : Form (CtxAt i)} {Γ : Hyps (CtxAt i)} (ha : Yes a)
    (h : ∀ u, u ∈ Γ → Yes u) : ∀ u, u ∈ a::Γ → Yes u := by
  intro u m;rcases List.mem_cons.mp m with rfl|i
  · exact ha
  exact h u i

theorem noneYes : ∀ a, a ∈ ([] : Hyps (CtxAt i)) → Yes a := fun _ h => nomatch h
theorem inv (a : Form (CtxAt i)) : Yes a.neg ↔ ¬Yes a := by
  constructor
  · intro h k
    exact agrees (add k (add h noneYes)) (.clash a (by simp) (by simp))
  · intro h
    obtain ⟨j,e,p|⟨m,_⟩⟩ := done a
    · exact ⟨j,e,p⟩
    exact (h ⟨j,e,m⟩).elim

theorem pair (a b : Form (CtxAt i)) : Yes (a.conj b) ↔ Yes a ∧ Yes b := by
  constructor
  · intro z
    constructor
    · apply Classical.byContradiction
      intro h
      exact agrees (add z (add ((inv _).mpr h) noneYes))
        (.pair List.mem_cons_self (.clash a (by simp) (by simp)))
    · apply Classical.byContradiction
      intro h
      exact agrees (add z (add ((inv _).mpr h) noneYes))
        (.pair List.mem_cons_self (.clash b (by simp) (by simp)))
  · rintro ⟨h,u⟩
    apply Classical.byContradiction
    intro v
    exact agrees (add ((inv _).mpr v) (add h (add u noneYes)))
      (.branch List.mem_cons_self (.clash a (by simp) (by simp)) (.clash b (by simp) (by simp)))

theorem iffY (a b : Form (CtxAt i)) : Yes (a.iffF b) ↔ (Yes a ↔ Yes b) := by
  simp only [Form.iffF,Form.imp,pair,inv]
  exact ⟨fun h => ⟨fun l => Classical.byContradiction (fun v => h.1 ⟨l,v⟩),
    fun l => Classical.byContradiction (fun v => h.2 ⟨l,v⟩)⟩,
    fun h => ⟨fun z => z.2 (h.mp z.1),fun z => z.2 (h.mpr z.1)⟩⟩

noncomputable def inst (a : Form (k::CtxAt i)) (e : i ≤ j) (x : V (CtxAt j) k) :=
  (a.ren (lift k (emb e))).atV x

theorem inst_refl (a : Form (k::CtxAt i)) (x) :
    inst a (Nat.le_refl _) x = a.atV x := by
  unfold inst
  rw [Form.ident a]
  intro _ v; cases v with
  | z => rfl
  | s v => exact congrArg V.s (diag _ _)

theorem introduce (a : Form (k::CtxAt i)) (x : V (CtxAt i) k) (h : Yes (a.atV x)) :
    Yes (.ex k a) := by
  apply Classical.byContradiction
  intro f
  exact agrees (add ((inv _).mpr f) (add h noneYes))
    (.useAt x List.mem_cons_self (.clash (a.atV x) (by simp) List.mem_cons_self))

theorem existsY (a : Form (k::CtxAt i)) :
    Yes (.ex k a) ↔ ∃ j, ∃ e : i ≤ j, ∃ x, Yes (inst a e x) := by
  constructor
  · intro h
    obtain ⟨j,e,f|⟨_,⟨x,m⟩⟩⟩ := done (.ex k a)
    · exact ((inv (.ex k a)).mp ⟨j,e,f⟩ h).elim
    exact ⟨j,e,x,here m⟩
  · rintro ⟨j,e,x,u⟩
    exact (persists _ e).mp (introduce _ x u)

theorem forallY (a : Form (k::CtxAt i)) :
    Yes (.all k a) ↔ ∀ j (e : i ≤ j) x, Yes (inst a e x) := by
  rw [Form.all,inv,existsY]
  constructor
  · intro h j e x
    exact Classical.byContradiction fun z => h ⟨j,e,x,(inv _).mpr z⟩
  · rintro h ⟨j,e,x,v⟩
    exact (inv _).mp v (h j e x)

theorem every {a : Form (k::CtxAt i)} (h : Yes (.all k a)) (x : V (CtxAt i) k) :
    Yes (a.atV x) := by
  have w := (forallY a).mp h i (Nat.le_refl _) x
  rwa [inst_refl] at w

/-- Every finite numerical diagram has a realization on standard naturals. -/
theorem actual (l : List (Test (CtxAt i))) :
    ∃ e : VN (CtxAt i) → Nat, ∀ a, a ∈ l → (Yes (.ar a) ↔ a.val e) := by
  classical
  let f (a : Test (CtxAt i)) := if Yes (.ar a) then Form.ar a else (Form.ar a).neg
  have c : Cons (l.map f) := by
    apply coherent
    intro a h
    obtain ⟨b,m,rfl⟩ := List.mem_map.mp h
    unfold f;split
    · assumption
    · exact (inv _).mpr (by assumption)
  apply Classical.byContradiction
  intro no
  apply c
  refine .arithmetic ?_
  intro v p q
  apply no
  refine ⟨v,?_⟩
  intro a m
  have l := inside (List.mem_map.mpr ⟨a,m,rfl⟩ : f a ∈ _)
  unfold f at l
  split at l
  · exact iff_of_true (by assumption) (p a.val l)
  · exact iff_of_false (by assumption) (q a.val l)

end ZOmega.Henkin
