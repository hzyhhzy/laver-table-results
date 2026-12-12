import Diagram

/-! Equalities at the individual finite stages, including substitutivity
    in both positions of membership at all types. -/
set_option autoImplicit false
namespace ZOmega.Henkin
open FiniteTypes (Lev V VN Ren Ctx wk lift plug keepArg)
open FiniteTypes.Lev
variable {i j r : Nat} {k : Lev}

def EqAt : {k : Lev} → V (CtxAt i) k → V (CtxAt i) k → Prop
  | n, x, y => Yes (eqF x y)
  | pwr _, x, y => Yes (same x y)

theorem eqAt_up (e : i ≤ j) (x y : V (CtxAt i) k) :
    EqAt (emb e x) (emb e y) ↔ EqAt x y := by
  cases k with
  | n => exact persists (eqF x y) e
  | pwr k => exact persists (same x y) e

theorem extensional (x y : V (CtxAt i) (pwr k)) :
    EqAt x y ↔ ∀ j (e : i ≤ j) (z : V (CtxAt j) k),
      (Yes (.mem (emb e x) z) ↔ Yes (.mem (emb e y) z)) := by
  change Yes (same x y) ↔ _
  rw [same,forallY]
  exact forall_congr' (fun j => forall_congr' (fun e => forall_congr' (fun z =>
    iffY (.mem (emb e x) z) (.mem (emb e y) z))))

def NumEq (t u : Tm (CtxAt i)) := Yes (.ar (.eq t u))

namespace NumEq
variable {t u v : Tm (CtxAt i)}
theorem up (e : i ≤ j) : NumEq (t.ren (emb e)) (u.ren (emb e)) ↔ NumEq t u :=
  persists (.ar (.eq t u)) e

theorem refl (t : Tm (CtxAt i)) : NumEq t t := by
  obtain ⟨e,h⟩ := actual (i:=i) [.eq t t]
  exact (h _ List.mem_cons_self).mpr rfl

theorem symm (h : NumEq t u) : NumEq u t := by
  obtain ⟨e,a⟩ := actual (i:=i) [.eq t u,.eq u t]
  have m : t.val e = u.val e := (a _ List.mem_cons_self).mp h
  exact (a (.eq u t) (by simp)).mpr m.symm

theorem trans (a : NumEq t u) (b : NumEq u v) : NumEq t v := by
  obtain ⟨e,h⟩ := actual (i:=i) [.eq t u,.eq u v,.eq t v]
  have l : t.val e = u.val e := (h _ List.mem_cons_self).mp a
  have m : u.val e = v.val e := (h (.eq u v) (by simp)).mp b
  exact (h (.eq t v) (by simp)).mpr (l.trans m)

theorem succ (h : NumEq t u) : NumEq t.succ u.succ := by
  obtain ⟨e,a⟩ := actual (i:=i) [.eq t u,.eq t.succ u.succ]
  have m : t.val e = u.val e := (a _ List.mem_cons_self).mp h
  exact (a (.eq t.succ u.succ) (by simp)).mpr (congrArg Nat.succ m)

theorem bin {t' u' : Tm (CtxAt i)} (o : Op) (a : NumEq t t') (b : NumEq u u') :
    NumEq (.bin o t u) (.bin o t' u') := by
  obtain ⟨e,h⟩ := actual (i:=i) [.eq t t',.eq u u',.eq (.bin o t u) (.bin o t' u')]
  have l : t.val e = t'.val e := (h _ List.mem_cons_self).mp a
  have m : u.val e = u'.val e := (h (.eq u u') (by simp)).mp b
  exact (h (.eq (.bin o t u) (.bin o t' u')) (by simp)).mpr (by simp only [Test.val,Tm.val,l,m])
end NumEq

namespace EqAt
variable {x y z : V (CtxAt i) k}
theorem refl (x : V (CtxAt i) k) : EqAt x x := by
  cases k with
  | n => exact NumEq.refl (.v x)
  | pwr k => exact (extensional ..).mpr fun _ _ _ => Iff.rfl
theorem symm (h : EqAt x y) : EqAt y x := by
  cases k with
  | n => exact NumEq.symm (t:=.v x) (u:=.v y) h
  | pwr k => exact (extensional ..).mpr fun _ e z => ((extensional ..).mp h _ e z).symm
theorem trans (a : EqAt x y) (b : EqAt y z) : EqAt x z := by
  cases k with
  | n => exact NumEq.trans (t:=.v x) (u:=.v y) (v:=.v z) a b
  | pwr k => exact (extensional ..).mpr fun _ e u =>
      ((extensional ..).mp a _ e u).trans ((extensional ..).mp b _ e u)
theorem applies (h : EqAt x y) (u : V (CtxAt i) (pwr k))
    (hx : Yes (.mem u x)) : Yes (.mem u y) := by
  apply Classical.byContradiction
  intro f
  cases k with
  | n =>
    apply agrees (add (show Yes (eqF x y) from h) (add hx (add ((inv _).mpr f) noneYes)))
    exact .replace (.mem (.s u) .z) x y (by simp) (List.mem_cons_of_mem _ List.mem_cons_self)
      (.clash (.mem u y) List.mem_cons_self (by simp))
  | pwr k =>
    exact agrees (add (show Yes (same x y) from h) (add hx (add ((inv _).mpr f) noneYes)))
      (.ext x y u (by simp) (by simp) (by simp))

theorem membership {u v : V (CtxAt i) (pwr k)} (a : EqAt u v) (b : EqAt x y) :
    Yes (.mem u x) ↔ Yes (.mem v y) := by
  have t := (extensional ..).mp a i (Nat.le_refl _) y
  rw [diag,diag] at t
  exact Iff.trans ⟨b.applies u,b.symm.applies u⟩ t
end EqAt

theorem inhabitedAt (k : Lev) : ∃ i, Nonempty (V (CtxAt i) k) := by
  let a : Form (k::CtxAt 0) := .ar (.eq .zero .zero)
  have y : Yes (.ex k a) := by
    apply Classical.byContradiction
    intro f
    apply agrees (add ((inv _).mpr f) noneYes)
    apply Refute.nonempty k
    exact .useAt (a:=.ar (.eq .zero .zero)) .z List.mem_cons_self
      (.arithmetic (.deny List.mem_cons_self (.refl _)))
  obtain ⟨j,_,x,_⟩ := (existsY a).mp y
  exact ⟨j,⟨x⟩⟩
end ZOmega.Henkin
