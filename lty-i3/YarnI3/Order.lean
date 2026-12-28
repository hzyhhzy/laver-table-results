import Std

/-!
Small well-orders, comparison by simulation of predecessors, and order embeddings.
All carriers are in Type. In particular the family of proofs used later is small.
-/
namespace YarnI3

structure Linear {X : Type} (r : X → X → Prop) : Prop where
  irrefl : ∀ x, ¬ r x x
  trans : ∀ {x y z}, r x y → r y z → r x z
  tri : ∀ x y, r x y ∨ x = y ∨ r y x

structure WO where
  α : Type
  rel : α → α → Prop
  lin : Linear rel
  wf : WellFounded rel

theorem least {X : Type} {r : X → X → Prop}
    (wf : WellFounded r) (P : X → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, r y x → ¬ P y := by
  classical
  obtain ⟨x, hx⟩ := h
  induction x using wf.induction with
  | h x ih =>
    by_cases e : ∃ y, r y x ∧ P y
    · obtain ⟨y, l, hy⟩ := e
      exact ih y l hy
    exact ⟨x, hx, fun y l hy => e ⟨y,l,hy⟩⟩

theorem wf_pull {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
    (wf : WellFounded s) (f : X → Y) (h : ∀ {x y}, r x y → s (f x) (f y)) :
    WellFounded r := by
  suffices ∀ y, ∀ x, f x = y → Acc r x from ⟨fun x => this _ x rfl⟩
  intro y
  induction y using wf.induction with
  | h y ih =>
    rintro x rfl
    exact .intro _ fun a g => ih _ (h g) a rfl

theorem no_infinite {X : Type} {r : X → X → Prop} (wf : WellFounded r)
    (f : Nat → X) (step : ∀ i, r (f (i+1)) (f i)) : False := by
  obtain ⟨x,⟨i,rfl⟩,low⟩ := least wf (fun x => ∃ i, f i = x) ⟨_,0,rfl⟩
  exact low _ (step i) ⟨_,rfl⟩

theorem wf_by_chains {X : Type} {r : X → X → Prop}
    (h : ∀ f : Nat → X, (∀ i, r (f (i+1)) (f i)) → False) : WellFounded r := by
  classical
  constructor
  intro x
  apply Classical.byContradiction
  intro bad
  let D := {y // ¬ Acc r y}
  have pred (a : D) : ∃ b : D, r b.val a.val := by
    apply Classical.byContradiction
    intro no
    exact a.property (.intro _ fun b l => Classical.byContradiction
      fun n => no ⟨⟨b,n⟩,l⟩)
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice pred
  let seq (i : Nat) : D := Nat.rec ⟨x,bad⟩ (fun _ a => g a) i
  exact h (fun i => (seq i).val) (fun i => hg (seq i))

namespace WO
variable {A B C : WO}

def cut (A : WO) (a : A.α) : WO where
  α := {x // A.rel x a}
  rel x y := A.rel x.val y.val
  lin := ⟨fun x => A.lin.irrefl x.val, A.lin.trans, fun x y =>
    (A.lin.tri x.val y.val).imp_right (Or.imp_left Subtype.ext)⟩
  wf := wf_pull A.wf Subtype.val (fun l => l)

structure Emb (A B : WO) where
  toFun : A.α → B.α
  mono : ∀ {x y}, A.rel x y → B.rel (toFun x) (toFun y)

theorem Emb.reflect (e : Emb A B) {x y} (l : B.rel (e.toFun x) (e.toFun y)) : A.rel x y := by
  rcases A.lin.tri x y with h | rfl | h
  · exact h
  · exact (B.lin.irrefl _ l).elim
  · exact (B.lin.irrefl _ (B.lin.trans l (e.mono h))).elim

theorem Emb.inj (e : Emb A B) {x y} (h : e.toFun x = e.toFun y) : x = y := by
  rcases A.lin.tri x y with l | eq | l
  · have k := e.mono l
    rw [h] at k
    exact (B.lin.irrefl _ k).elim
  · exact eq
  · have k := e.mono l
    rw [h] at k
    exact (B.lin.irrefl _ k).elim

def Emb.comp (g : Emb B C) (f : Emb A B) : Emb A C :=
  ⟨fun x => g.toFun (f.toFun x), fun l => g.mono (f.mono l)⟩

/-- The rank of a in A is at most the rank of b in B. -/
inductive Fits (A B : WO) : A.α → B.α → Prop where
  | mk {a b} (f : ∀ x, A.rel x a → B.α)
      (lower : ∀ x p, B.rel (f x p) b)
      (matchRank : ∀ x p, Fits A B x (f x p)) : Fits A B a b

namespace Fits
variable {a x : A.α} {b y : B.α} {c : C.α}

theorem step (h : ∀ x, A.rel x a → ∃ y, B.rel y b ∧ Fits A B x y) : Fits A B a b :=
  .mk (fun x p => Classical.choose (h x p)) (fun x p => (Classical.choose_spec (h x p)).1)
    (fun x p => (Classical.choose_spec (h x p)).2)

theorem down (f : Fits A B a b) (l : A.rel x a) :
    ∃ y, B.rel y b ∧ Fits A B x y := by
  cases f with | mk w lo h => exact ⟨_,lo x l,h x l⟩

theorem up (f : Fits A B a b) (l : B.rel b y) : Fits A B a y := by
  apply step
  intro u p
  obtain ⟨v,q,h⟩ := f.down p
  exact ⟨v,B.lin.trans q l,h⟩

theorem trans (f : Fits A B a b) (g : Fits B C b c) : Fits A C a c := by
  induction f generalizing c with
  | mk _ lo _ ih =>
    apply step
    intro u p
    obtain ⟨w,l,k⟩ := g.down (lo u p)
    exact ⟨w,l,ih u p k⟩

theorem of_emb (e : Emb A B) (a : A.α) : Fits A B a (e.toFun a) := by
  induction a using A.wf.induction with
  | h a ih => exact .step fun x l => ⟨_,e.mono l,ih x l⟩

theorem refl (a : A.α) : Fits A A a a :=
  of_emb (B := A) ⟨id,fun h => h⟩ a

theorem not_back (f : Fits A A a x) (l : A.rel x a) : False := by
  induction a using A.wf.induction generalizing x with
  | h a ih =>
    obtain ⟨y,k,t⟩ := f.down l
    exact ih x l t k

theorem compare (a : A.α) (b : B.α) (no : ¬ Fits A B a b) :
    ∃ x, A.rel x a ∧ Fits B A b x := by
  classical
  induction a using A.wf.induction generalizing b with
  | h a ih =>
    apply Classical.byContradiction
    intro n
    apply no
    apply step
    intro x l
    apply Classical.byContradiction
    intro q
    apply n
    refine ⟨x,l,.step fun y k => ?_⟩
    exact ih x l y (fun p => q ⟨y,k,p⟩)

theorem nested (f : Fits A B a b) (l : B.rel b y) (g : Fits B A y x) : A.rel a x := by
  obtain ⟨u,hu,p⟩ := g.down l
  rcases A.lin.tri a u with k | rfl | k
  · exact A.lin.trans k hu
  · exact hu
  exact ((f.trans p).not_back k).elim

end Fits

instance : LE WO := ⟨fun A B => Nonempty (Emb A B)⟩
instance : LT WO := ⟨fun A B => ∃ b : B.α, A ≤ B.cut b⟩

theorem le_refl (A : WO) : A ≤ A := ⟨⟨id,fun h => h⟩⟩
theorem le_trans (f : A ≤ B) (g : B ≤ C) : A ≤ C := by
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  exact ⟨g.comp f⟩

theorem le_iff : A ≤ B ↔ ∀ a, ∃ b, Fits A B a b := by
  constructor
  · rintro ⟨e⟩ a
    exact ⟨_, Fits.of_emb e a⟩
  intro h
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice (fun a => least B.wf (Fits A B a) (h a))
  refine ⟨⟨f, ?_⟩⟩
  intro a a' l
  obtain ⟨b,p,k⟩ := (hf a').1.down l
  rcases B.lin.tri (f a) b with m | e | m
  · exact B.lin.trans m p
  · exact e.symm ▸ p
  exact ((hf a).2 b m k).elim

theorem lt_iff : A < B ↔ ¬ B ≤ A := by
  classical
  constructor
  · rintro ⟨b,⟨e⟩⟩ ⟨g⟩
    let f : Emb B B := ⟨fun x => (e.toFun (g.toFun x)).val,fun p => e.mono (g.mono p)⟩
    exact (Fits.of_emb f b).not_back (e.toFun (g.toFun b)).property
  intro n
  rw [le_iff] at n
  obtain ⟨b,nb⟩ := Classical.not_forall.mp n
  refine ⟨b, le_iff.mpr fun a => ?_⟩
  obtain ⟨y,l,k⟩ := Fits.compare b a (fun f => nb ⟨_,f⟩)
  suffices ∀ a y, ∀ h : B.rel y b, Fits A B a y → Fits A (B.cut b) a ⟨y,h⟩ from
    ⟨_,this a y l k⟩
  intro u v m p
  induction p with
  | mk w lo _ ih =>
    apply Fits.step
    intro x s
    exact ⟨⟨w x s,B.lin.trans (lo x s) m⟩,lo x s,ih x s _⟩

theorem le_of_lt (p : A < B) : A ≤ B := by
  obtain ⟨b,f⟩ := p
  exact le_trans f ⟨⟨Subtype.val,fun h => h⟩⟩

theorem le_lt (h : A ≤ B) (k : B < C) : A < C := by
  obtain ⟨c,e⟩ := k
  exact ⟨c,le_trans h e⟩

theorem lt_le (h : A < B) (k : B ≤ C) : A < C :=
  lt_iff.mpr fun u => lt_iff.mp h (le_trans k u)

theorem cut_lt (A : WO) (a : A.α) : A.cut a < A := ⟨a,le_refl _⟩

end WO
end YarnI3
