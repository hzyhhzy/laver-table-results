import ZOps
/-! Relational translation of first-order arithmetical terms. -/
set_option autoImplicit false
namespace Zerm
open ZOmega
open FiniteTypes (VN Ctx)
namespace SF
variable {g : FiniteTypes.Ctx}
def termF : {α : Type} → (VN g → α) → α → Tm g → SF α
  | _,v,z,.v i => .eq (v i) z
  | _,_,z,.zero => zero z
  | _,v,z,.succ a => exN ((termF (some ∘ v) none a).conj (next none (some z)))
  | _,v,z,.bin o a b =>
    exN (exN ((termF (vars2 ∘ v) (some none) a).conj
      ((termF (vars2 ∘ v) none b).conj (operation o (some none) none (vars2 z)))))

def compareF {α : Type} (v : VN g → α) (a b : Tm g) (c : SF (Option (Option α))) :=
  exN (exN ((termF (vars2 ∘ v) (some none) a).conj ((termF (vars2 ∘ v) none b).conj c)))

def testF {α : Type} (v : VN g → α) : Test g → SF α
  | .eq a b => compareF v a b (.eq (some none) none)
  | .ne a b => compareF v a b (.neg (.eq (some none) none))
  | .lt a b => compareF v a b (.mem (some none) none)
end SF

namespace Deck
variable (A : Deck) {g : FiniteTypes.Ctx} {α : Type}

def Assigns (e : A.M.Env g) (v : VN g → α) (s : α → A.Set) :=
  ∀ i, s (v i) = A.nat (e i)

theorem exN_iff (p : SF (Option α)) (s : α → A.Set) :
    A.world.sat p.exN s ↔ ∃ i, A.world.sat p (bind s (A.nat i)) := by
  rw [A.world.sat_exN p s]
  constructor
  · rintro ⟨x,h,u⟩
    obtain ⟨i,rfl⟩ := (A.natural x).mp h
    exact ⟨i,u⟩
  rintro ⟨i,h⟩;exact ⟨_,A.nn i,h⟩

theorem term (t : Tm g) {e : A.M.Env g} {v : VN g → α} {s : α → A.Set}
    (d : A.Assigns e v s) (z : α) {m : A.M.Num} (f : s z = A.nat m) :
    A.world.sat (SF.termF v z t) s ↔ A.M.val e t = m := by
  induction t generalizing α m with
  | v i =>
    change s (v i) = s z ↔ e i = m
    rw [d,f]
    exact ⟨fun h => A.natInj h,congrArg _⟩
  | zero =>
    rw [SF.termF,A.world.sat_zero z s]
    change A.world.Zero (s z) ↔ A.M.zero = m
    rw [f]
    exact (A.zeroNat m).trans eq_comm
  | succ t ih =>
    rw [SF.termF,A.exN_iff]
    have u (i : A.M.Num) :
        A.world.sat ((SF.termF (some ∘ v) none t).conj (SF.next none (some z)))
          (bind s (A.nat i)) ↔ A.M.val e t = i ∧ A.M.suc i = m := by
      rw [World.sat,World.sat_next]
      refine and_congr (ih (s:=bind s (A.nat i)) (v:=some ∘ v) (fun k => d k) none rfl) ?_
      change A.world.Next (A.nat i) (s z) ↔ _
      rw [f]; exact A.nextNat ..
    exact (exists_congr u).trans (by simp only [Model.val,exists_eq_left'])
  | bin o a b l r =>
    rw [SF.termF,A.exN_iff]
    have h (i j : A.M.Num) :
        A.world.sat ((SF.termF (SF.vars2 ∘ v) (some none) a).conj
          ((SF.termF (SF.vars2 ∘ v) none b).conj
            (SF.operation o (some none) none (SF.vars2 z))))
          (bind (bind s (A.nat i)) (A.nat j)) ↔
        A.M.val e a = i ∧ A.M.val e b = j ∧ A.M.op o i j = m := by
      let u := bind (bind s (A.nat i)) (A.nat j)
      have c : A.Assigns e (SF.vars2 ∘ v) u := fun k => d k
      rw [World.sat,World.sat,World.sat_op]
      refine and_congr (l c (some none) (m:=i) rfl) (and_congr (r c none (m:=j) rfl) ?_)
      change A.world.Op o (A.nat i) (A.nat j) (s z) ↔ _
      rw [f];exact A.opNat ..
    constructor
    · rintro ⟨i,u⟩
      obtain ⟨j,t⟩ := (A.exN_iff ..).mp u
      obtain ⟨rfl,rfl,k⟩ := (h i j).mp t
      exact k
    exact fun k => ⟨_,(A.exN_iff ..).mpr ⟨_,(h ..).mpr ⟨rfl,rfl,k⟩⟩⟩

theorem compareF (a b : Tm g) {e : A.M.Env g} {v : VN g → α} {s : α → A.Set}
    (d : A.Assigns e v s) (c : SF (Option (Option α))) :
    A.world.sat (SF.compareF v a b c) s ↔
    A.world.sat c (bind (bind s (A.nat (A.M.val e a))) (A.nat (A.M.val e b))) := by
  have h (i j : A.M.Num) :
      A.world.sat ((SF.termF (SF.vars2 ∘ v) (some none) a).conj
        ((SF.termF (SF.vars2 ∘ v) none b).conj c))
        (bind (bind s (A.nat i)) (A.nat j)) ↔
      A.M.val e a = i ∧ A.M.val e b = j ∧
        A.world.sat c (bind (bind s (A.nat i)) (A.nat j)) := by
    let u := bind (bind s (A.nat i)) (A.nat j)
    have p : A.Assigns e (SF.vars2 ∘ v) u := fun k => d k
    exact and_congr (A.term a p _ (m:=i) rfl) (and_congr (A.term b p _ (m:=j) rfl) Iff.rfl)
  rw [SF.compareF,A.exN_iff]
  constructor
  · rintro ⟨i,u⟩
    obtain ⟨j,t⟩ := (A.exN_iff ..).mp u
    obtain ⟨rfl,rfl,k⟩ := (h i j).mp t
    exact k
  exact fun k => ⟨_,(A.exN_iff ..).mpr ⟨_,(h ..).mpr ⟨rfl,rfl,k⟩⟩⟩

theorem testF (t : Test g) {e : A.M.Env g} {v : VN g → α} {s : α → A.Set}
    (d : A.Assigns e v s) : A.world.sat (SF.testF v t) s ↔ A.M.test e t := by
  cases t with
  | eq a b =>
    rw [SF.testF,A.compareF _ _ d]
    exact ⟨fun h => A.natInj h,fun h => congrArg A.nat h⟩
  | ne a b =>
    rw [SF.testF,A.compareF _ _ d]
    exact not_congr (show A.nat (A.M.val e a) = A.nat (A.M.val e b) ↔ _ from
      ⟨fun h => A.natInj h,fun h => congrArg A.nat h⟩)
  | lt a b =>
    rw [SF.testF,A.compareF _ _ d]
    exact A.natLtIff _ _
end Deck
end Zerm
