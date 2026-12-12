import LocalEq

/-! A countable carrier at each level, quotiented by eventual equality. -/
set_option autoImplicit false
namespace ZOmega.Henkin
open FiniteTypes (Lev V VN Ren Ctx wk lift plug keepArg)
open FiniteTypes.Lev
variable {i j r : Nat} {k m : Lev}

structure Key (k : Lev) where
  s : Nat
  v : V (CtxAt s) k

namespace Key
def rel (x y : Key k) : Prop :=
  ∃ j, ∃ u : x.s ≤ j, ∃ v : y.s ≤ j, EqAt (emb u x.v) (emb v y.v)

theorem refl (x : Key k) : rel x x :=
  ⟨_,Nat.le_refl _,Nat.le_refl _,EqAt.refl _⟩

theorem symm {x y : Key k} : rel x y → rel y x :=
  fun ⟨j,p,q,h⟩ => ⟨j,q,p,h.symm⟩

theorem trans {x y z : Key k} (a : rel x y) (b : rel y z) : rel x z := by
  obtain ⟨i,p,q,a⟩ := a
  obtain ⟨j,r,s,b⟩ := b
  have h := (eqAt_up (Nat.le_add_right i j) _ _).mpr a
  have u := (eqAt_up (Nat.le_add_left j i) _ _).mpr b
  rw [joint,joint] at h u
  exact ⟨i+j,_,_,h.trans u⟩

def setoid (k : Lev) : Setoid (Key k) := ⟨rel,⟨refl,symm,trans⟩⟩
end Key

def Carrier (k : Lev) := Quotient (Key.setoid k)
def token (x : V (CtxAt i) k) : Carrier k := Quotient.mk _ ⟨i,x⟩

theorem tokenEq {x y : V (CtxAt i) k} :
    token x = token y ↔ EqAt x y := by
  constructor
  · intro h
    have he : Key.rel (k:=k) ⟨i,x⟩ ⟨i,y⟩ := Quotient.exact h
    obtain ⟨j,u,v,a⟩ := he
    exact (eqAt_up u x y).mp a
  · intro l
    apply Quotient.sound
    exact ⟨i,Nat.le_refl _,Nat.le_refl _,(eqAt_up _ x y).mpr l⟩

theorem token_up (h : i ≤ j) (x : V (CtxAt i) k) : token (emb h x) = token x := by
  apply Quotient.sound
  have v : EqAt (emb (Nat.le_refl j) (emb h x)) (emb h x) := by rw [diag];exact EqAt.refl _
  exact ⟨j,Nat.le_refl _,h,v⟩

theorem express (x : Carrier k) : ∃ i, ∃ v : V (CtxAt i) k, token v = x := by
  obtain ⟨⟨i,v⟩,rfl⟩ := Quotient.exists_rep x
  exact ⟨i,v,rfl⟩
theorem inhabited (k : Lev) : Nonempty (Carrier k) := by
  obtain ⟨i,⟨x⟩⟩ := inhabitedAt k
  exact ⟨token x⟩
theorem expressAfter (i : Nat) (x : Carrier k) : ∃ j, i ≤ j ∧ ∃ v : V (CtxAt j) k, token v = x := by
  obtain ⟨j,v,rfl⟩ := express x
  exact ⟨i+j,by omega,emb (Nat.le_add_left j i) v,token_up _ _⟩
theorem two (x : Carrier k) (y : Carrier m) :
    ∃ i, ∃ v : V (CtxAt i) k, ∃ w : V (CtxAt i) m, token v = x ∧ token w = y := by
  obtain ⟨i,v,rfl⟩ := express x
  obtain ⟨j,u,w,rfl⟩ := expressAfter i y
  exact ⟨j,_,w,token_up u v,rfl⟩

/-- Descend a coherent binary operation along the directed union. -/
theorem liftTwo {B : Sort _} (f : ∀ i, V (CtxAt i) k → V (CtxAt i) m → B)
    (congr : ∀ i (x y : V (CtxAt i) k) (a b : V (CtxAt i) m),
      EqAt x y → EqAt a b → f i x a = f i y b)
    (up : ∀ i j (h : i ≤ j) x a, f j (emb h x) (emb h a) = f i x a) :
    ∃ F : Carrier k → Carrier m → B, ∀ i x a, F (token x) (token a) = f i x a := by
  have ex (x : Carrier k) (a : Carrier m) :
      ∃ z : B, ∀ i (y : V (CtxAt i) k) (b : V (CtxAt i) m),
        token y = x → token b = a → z = f i y b := by
    obtain ⟨i,v,w,rfl,rfl⟩ := two x a
    refine ⟨f i v w,?_⟩
    intro j y b hy hb
    have l := Nat.le_add_right i j
    have r := Nat.le_add_left j i
    rw [←up i _ l,←up j _ r]
    apply congr
    · exact tokenEq.mp (by rw [token_up,token_up,hy])
    · exact tokenEq.mp (by rw [token_up,token_up,hb])
  exact ⟨fun x a => Classical.choose (ex x a),
    fun i x a => Classical.choose_spec (ex _ _) i x a rfl rfl⟩

theorem membership (k : Lev) :
    ∃ F : Carrier (pwr k) → Carrier k → Prop, ∀ i (x : V (CtxAt i) (pwr k))
        (a : V (CtxAt i) k), F (token x) (token a) = Yes (.mem x a) :=
  liftTwo (fun _ x a => Yes (.mem x a))
    (fun _ _ _ _ _ p q => propext (EqAt.membership p q))
    (fun _ _ h x a => propext (persists (.mem x a) h))

noncomputable def mem (k : Lev) := Classical.choose (membership k)

theorem mem_token (x : V (CtxAt i) (pwr k)) (a : V (CtxAt i) k) :
    mem k (token x) (token a) ↔ Yes (.mem x a) :=
  Iff.of_eq (Classical.choose_spec (membership k) i x a)

theorem ext {x y : Carrier (pwr k)} (h : ∀ a, mem k x a ↔ mem k y a) : x = y := by
  obtain ⟨i,u,v,rfl,rfl⟩ := two x y
  apply tokenEq.mpr
  apply (extensional ..).mpr
  intro j e a
  rw [←mem_token,←mem_token,token_up,token_up]
  exact h _
end ZOmega.Henkin
