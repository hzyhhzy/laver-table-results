import ZPlus
/-! Elementary numerical identities for the remaining three operations. -/
set_option autoImplicit false
namespace Zerm.NumLaw
open ZOmega FiniteTypes.Lev
private abbrev C := [n,n,n,n]
private def x : Tm C := .v .z
private def y : Tm C := .v (.s .z)
private def q : Tm C := .v (.s (.s .z))
private def r : Tm C := .v (.s (.s (.s .z)))
private def env (M : Model) (a b c d : M.Num) : M.Env C :=
  M.push (M.push (M.push (M.push M.empty d) c) b) a

variable {M : Model}
private def subLaw := (Form.ar (.eq (.bin .sub x y) q)).iffF
  (.neg (.conj (.neg (.conj (.ar (.lt x y)) (.ar (.eq q .zero))))
    (.neg (.ar (.eq (.bin .add q y) x)))))

private theorem subLaw_iff (S : Model) (v : S.Env C) :
    S.sat subLaw v ↔
      (S.op .sub (v .z) (v (.s .z)) = v (.s (.s .z)) ↔
       S.lt (v .z) (v (.s .z)) ∧ v (.s (.s .z)) = S.zero ∨
       S.op .add (v (.s (.s .z))) (v (.s .z)) = v .z) := by
  rw [subLaw,Model.sat_iff]
  refine iff_congr Iff.rfl ?_
  exact (show ¬(¬_ ∧ ¬_) ↔ _ ∨ _ from
    ⟨fun h => Classical.byContradiction fun l => h ⟨fun k => l (.inl k),fun k => l (.inr k)⟩,
     fun h d => h.elim d.1 d.2⟩)

theorem subtract (p : M.TruePiOne) (a b c : M.Num) :
    M.op .sub a b = c ↔ M.lt a b ∧ c = M.zero ∨ M.op .add c b = a := by
  have h : Bounded subLaw := by
    unfold subLaw Form.iffF
    exact .conj (.imp (.ar _) (.neg (.conj (.neg (.conj (.ar _) (.ar _))) (.neg (.ar _)))))
      (.imp (.neg (.conj (.neg (.conj (.ar _) (.ar _))) (.neg (.ar _)))) (.ar _))
  apply (subLaw_iff M (env M a b c c)).mp
  refine p h ?_ _
  intro v
  apply (subLaw_iff ..).mpr
  let i : Nat := v .z
  let j : Nat := v (.s .z)
  let k : Nat := v (.s (.s .z))
  exact (show i - j = k ↔ i < j ∧ k = 0 ∨ k + j = i by omega).trans
    (or_congr (and_congr (Road.stdLt _ _).symm Iff.rfl) Iff.rfl)

theorem residSmall (p : M.TruePiOne) (a b : M.Num) (l : b ≠ M.zero) :
    M.lt (M.op .mod a b) b := by
  have h : Bounded ((Form.ar (.ne y .zero)).imp (.ar (.lt (.bin .mod x y) y))) :=
    .imp (.ar _) (.ar _)
  refine (M.sat_imp _ _ _).mp (p h ?_ (env M a b a b)) l
  intro v
  apply (standardModel.sat_imp ..).mpr
  intro e
  have k : (show Nat from v (.s .z)) ≠ 0 := e
  exact (Road.stdLt _ _).mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero k))

theorem divide (p : M.TruePiOne) (a b c d : M.Num)
    (l : M.lt d b) (e : M.op .add d (M.op .mul b c) = a) :
    M.op .div a b = c ∧ M.op .mod a b = d := by
  have h : Bounded (((Form.ar (.lt r y)).conj (.ar (.eq (.bin .add r (.bin .mul y q)) x))).imp
    (.conj (.ar (.eq (.bin .div x y) q)) (.ar (.eq (.bin .mod x y) r)))) :=
    .imp (.conj (.ar _) (.ar _)) (.conj (.ar _) (.ar _))
  refine (M.sat_imp _ _ _).mp (p h ?_ (env M a b c d)) ⟨l,e⟩
  intro v
  apply (standardModel.sat_imp ..).mpr
  let i : Nat := v .z
  let j : Nat := v (.s .z)
  let k : Nat := v (.s (.s .z))
  let t : Nat := v (.s (.s (.s .z)))
  rintro ⟨u,m⟩
  have f : t < j := (Road.stdLt t j).mp u
  have b : 0 < j := by omega
  have g : t + j*k = i := m
  change i / j = k ∧ i % j = t
  rw [←g,Nat.add_mul_div_left t k b,Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt f,Nat.mod_eq_of_lt f,Nat.zero_add]
  exact ⟨rfl,rfl⟩
end Zerm.NumLaw
