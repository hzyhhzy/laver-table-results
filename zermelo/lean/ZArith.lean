import ZTransfer
/-! Consequences of the numerical fragment, applicable also to standard arithmetic. -/
set_option autoImplicit false
namespace Zerm
open ZOmega FiniteTypes.Lev
open ZOmega.Tm
private abbrev T := Tm [n,n]
private def X : T := .v .z
private def Y : T := .v (.s .z)

def twoEnv (M : Model) (x y : M.Num) : M.Env [n,n] := M.push (M.push M.empty y) x

namespace NumLaw
variable {M : Model}

theorem eq2 (h : M.TruePiOne) (x y : M.Num) (a b : T)
    (u : ∀ e, standardModel.val e a = standardModel.val e b) :
    M.val (twoEnv M x y) a = M.val (twoEnv M x y) b :=
  h (.ar (.eq a b)) u (twoEnv M x y)

theorem arith (h : M.TruePiOne) : M.Arithmetic := by
  constructor
  · intro x
    exact h (.ar (.ne (succ X) zero)) (fun _ => Nat.succ_ne_zero _) (twoEnv M x x)
  · intro x y
    have a : Bounded ((Form.ar (.eq (succ X) (succ Y))).imp (.ar (.eq X Y))) :=
      .imp (.ar _) (.ar _)
    exact (M.sat_imp _ _ _).mp (h a (fun e =>
      (standardModel.sat_imp _ _ _).mpr fun g => Nat.succ.inj g) (twoEnv M x y))
  · intro x;exact eq2 h x x (bin .add X zero) X (fun _ => rfl)
  · intro x y;exact eq2 h x y (bin .add X (succ Y)) (succ (bin .add X Y)) (fun _ => rfl)
  · intro x;exact eq2 h x x (bin .mul X zero) zero (fun _ => rfl)
  · intro x y;exact eq2 h x y (bin .mul X (succ Y)) (bin .add (bin .mul X Y) X) (fun _ => rfl)
  · intro x;exact eq2 h x x (bin .pow X zero) (succ zero) (fun _ => rfl)
  · intro x y;exact eq2 h x y (bin .pow X (succ Y)) (bin .mul (bin .pow X Y) X) (fun _ => rfl)
  · intro x;exact eq2 h x x (bin .sub X zero) X (fun _ => rfl)
  · intro x;exact eq2 h x x (bin .sub zero X) zero (fun _ => Nat.zero_sub _)
  · intro x y;exact eq2 h x y (bin .sub (succ X) (succ Y)) (bin .sub X Y)
      (fun _ => Nat.succ_sub_succ_eq_sub ..)
  · intro x;exact eq2 h x x (bin .div X zero) zero (fun _ => Nat.div_zero _)
  · intro x;exact eq2 h x x (bin .mod X zero) X (fun _ => Nat.mod_zero _)
  · intro x y;exact eq2 h x y (bin .add (bin .mod X Y) (bin .mul Y (bin .div X Y))) X
      (fun _ => Nat.mod_add_div ..)
  · intro x y;exact eq2 h x y (bin .sub (bin .mod X (succ Y)) Y) zero
      (fun _ => Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))))

theorem notZero (h : M.TruePiOne) (x : M.Num) : ¬M.lt x M.zero :=
  fun l => l ((arith h).zSub x)

theorem split (h : M.TruePiOne) (x y : M.Num) :
    M.lt x (M.suc y) ↔ M.lt x y ∨ x = y := by
  let a : Form [n,n] := .ar (.lt X (succ Y))
  let b : Form [n,n] := .neg (.conj (.neg (.ar (.lt X Y))) (.ar (.ne X Y)))
  have e (S : Model) (v : S.Env [n,n]) :
      S.sat (a.iffF b) v ↔
        (S.lt (v .z) (S.suc (v (.s .z))) ↔ S.lt (v .z) (v (.s .z)) ∨ v .z = v (.s .z)) := by
    rw [Model.sat_iff]
    exact iff_congr Iff.rfl (show ¬(¬S.lt _ _ ∧ _ ≠ _) ↔ _ from
      ⟨fun p => Classical.byContradiction fun l =>
        p ⟨fun t => l (.inl t),fun t => l (.inr t)⟩,
       fun p v => Or.elim p v.1 v.2⟩)
  have u : Bounded a := .ar _
  have v : Bounded b := .neg (.conj (.neg (.ar _)) (.ar _))
  refine (e _ (twoEnv M x y)).mp (h (.conj (u.imp v) (v.imp u)) ?_ _)
  intro i
  apply (e _ _).mpr
  let r : Nat := i .z
  let s : Nat := i (.s .z)
  exact (Road.stdLt r (s+1)).trans ((show r < s+1 ↔ r < s ∨ r = s by omega).trans
    (or_congr (Road.stdLt r s).symm Iff.rfl))

theorem casesLt (h : M.TruePiOne) (x y : M.Num) :
    M.lt x y ∨ x = y ∨ M.lt y x := by
  let a : Form [n,n] := .imp (.neg (.ar (.lt X Y))) (.imp (.ar (.ne X Y)) (.ar (.lt Y X)))
  have u : Bounded a := .imp (.neg (.ar _)) (.imp (.ar _) (.ar _))
  have v (e : standardModel.Env [n,n]) : standardModel.sat a e := by
    let r : Nat := e .z
    let s : Nat := e (.s .z)
    refine (standardModel.sat_imp _ _ _).mpr (fun g =>
      (standardModel.sat_imp _ _ _).mpr (fun k => ?_))
    have f : ¬r < s := fun l => g ((Road.stdLt _ _).mpr l)
    have d : r ≠ s := k
    exact (Road.stdLt s r).mpr (by omega)
  by_cases c : M.lt x y
  · exact .inl c
  by_cases d : x = y
  · exact .inr (.inl d)
  exact .inr (.inr ((M.sat_imp _ _ _).mp ((M.sat_imp _ _ _).mp (h u v (twoEnv M x y)) c) d))

theorem ltSelf (h : M.TruePiOne) (x : M.Num) : ¬ M.lt x x :=
  h (.neg (.ar (.lt X X))) (fun v l =>
    Nat.lt_irrefl _ ((Road.stdLt (v .z) (v .z)).mp l)) (twoEnv M x x)

theorem trans (h : M.TruePiOne) {x y z : M.Num} (l : M.lt x y) (k : M.lt y z) :
    M.lt x z := by
  let i : Tm [n,n,n] := .v .z
  let j : Tm [n,n,n] := .v (.s .z)
  let t : Tm [n,n,n] := .v (.s (.s .z))
  let a := (Form.ar (.lt i j)).imp ((Form.ar (.lt j t)).imp (.ar (.lt i t)))
  have u : Bounded a := .imp (.ar _) (.imp (.ar _) (.ar _))
  have v (e : standardModel.Env [n,n,n]) : standardModel.sat a e := by
    refine (standardModel.sat_imp _ _ _).mpr fun g =>
      (standardModel.sat_imp _ _ _).mpr fun r => ?_
    exact (Road.stdLt (e .z) (e (.s (.s .z)))).mpr
      (Nat.lt_trans ((Road.stdLt _ (e (.s .z))).mp g) ((Road.stdLt _ _).mp r))
  exact (M.sat_imp _ _ _).mp ((M.sat_imp _ _ _).mp
    (h u v (M.push (twoEnv M y z) x)) l) k
end NumLaw
end Zerm
