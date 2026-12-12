import ZBasics
/-! Every definable binary relation on the bottom labels is a set of
    ordered pairs of internal natural numbers. -/
set_option autoImplicit false
namespace Zerm.Deck
open Ctx
variable {A : Deck}

theorem Ctx.df.evaluates {Γ : Ctx A} (o : ZOmega.Op) {x y z}
    (a : Γ.tm x) (b : Γ.tm y) (c : Γ.tm z) :
    Γ.df fun t => A.B.evaluates o (x t) (y t) (z t) := by
  unfold Board.evaluates
  apply df.ex
  exact (df.rel (.field .left) Γ.last (Γ.old a)).and
    ((df.rel (.field .right) Γ.last (Γ.old b)).and (df.rel (.field (.out o)) Γ.last (Γ.old c)))

theorem Ctx.df.form {Γ : Ctx A} {α : Type} (a : SF α)
    (G : α → A.Graph) (v : α → Γ.U → A.D) (ok : ∀ i, Γ.tm (v i)) :
    Γ.df fun t => A.world.sat a (fun i => make (G i) (v i t)) := by
  refine (A.readDef a (r:=fun i _ => (G i).r) (fun i => Γ.con _) ok).equiv ?_
  exact fun t => (A.readSat _ _ _ _ (fun _ => rfl)).symm

inductive Three where | fst | snd | thd
def three {α : Type} (x y z : α) : Three → α
  | .fst => x
  | .snd => y
  | .thd => z

theorem Ctx.df.triple {Γ : Ctx A} (a : SF Three)
    (F G H : A.Graph) {x y z} (p : Γ.tm x) (q : Γ.tm y) (r : Γ.tm z) :
    Γ.df fun t => A.world.sat a (three (make F (x t)) (make G (y t)) (make H (z t))) := by
  have u := df.form (Γ:=Γ) a (three F G H) (three x y z)
    (by intro i; cases i;exact p;exact q;exact r)
  apply u.equiv
  intro t
  have e : (fun i => make (three F G H i) (three x y z i t)) =
      three (make F (x t)) (make G (y t)) (make H (z t)) := by funext i;cases i <;> rfl
  rw [e]; rfl

theorem Ctx.df.ordered {Γ : Ctx A} (F G H : A.Graph) {x y z}
    (p : Γ.tm x) (q : Γ.tm y) (r : Γ.tm z) :
    Γ.df fun t => A.world.Pair (make F (x t)) (make G (y t)) (make H (z t)) :=
  (df.triple (.pair .fst .snd .thd) F G H p q r).equiv fun _ => A.world.sat_pair ..

theorem Ctx.df.has {Γ : Ctx A} (F G H : A.Graph) {x y z}
    (p : Γ.tm x) (q : Γ.tm y) (r : Γ.tm z) :
    Γ.df fun t => A.world.Has (make F (x t)) (make G (y t)) (make H (z t)) :=
  (df.triple (.has .fst .snd .thd) F G H p q r).equiv fun _ => A.world.sat_has ..

theorem relationSet {P : A.D → A.D → Prop} (d : A.Two P) :
    ∃ R : A.Set, ∀ i j, A.world.Has R (A.nat i) (A.nat j) ↔ P (A.nu i) (A.nu j) := by
  obtain ⟨s,h⟩ := A.isZ.power A.omegaSet
  obtain ⟨t,k⟩ := A.isZ.power s
  obtain ⟨H,z,rfl⟩ := express (A:=A) t
  let F := fun w : A.Set => ∃ x y, A.isN x ∧ A.isN y ∧ P x y ∧
    A.world.Pair (make A.ng x) (make A.ng y) w
  have p : A.One (fun x => F (make H x)) := by
    intro Γ u g
    unfold F
    apply df.ex
    apply df.ex
    let a := Γ.ext.old Γ.last
    let b := Γ.ext.last
    exact (A.oneN a).and ((A.oneN b).and ((d a b).and
      (df.ordered A.ng A.ng H a b (Γ.ext.old (Γ.old g)))))
  obtain ⟨R,r⟩ := separate H z F p
  refine ⟨R,?_⟩
  intro i j
  constructor
  · rintro ⟨w,l,v⟩
    obtain ⟨_,x,y,a,b,c,q⟩ := (r w).mp l
    obtain ⟨m,rfl⟩ := A.allBase _ a
    obtain ⟨n,rfl⟩ := A.allBase _ b
    obtain ⟨u,t⟩ := v.inj q
    have l := A.natInj (m:=i) (n:=m) u
    have g := A.natInj (m:=j) (n:=n) t
    subst m;subst n;exact c
  intro l
  obtain ⟨w,q⟩ := World.pair_ex A.isZ (A.nat i) (A.nat j)
  have u : A.world.mem w (make H z) := q.inPow
    ((A.omega_iff _).mpr ⟨_,rfl⟩) ((A.omega_iff _).mpr ⟨_,rfl⟩) h k
  exact ⟨w,(r _).mpr ⟨u,_,_,A.base i,A.base j,l,q⟩,q⟩

theorem graphOp (A : Deck) (o : ZOmega.Op) (a : A.M.Num) :
    ∃ R : A.Set, ∀ i j, A.world.Has R (A.nat i) (A.nat j) ↔ A.M.op o a i = j := by
  have d : A.Two (A.B.evaluates o (A.nu a)) :=
    fun {Γ _ _} x y => df.evaluates o (Γ.con (A.nu a)) x y
  obtain ⟨R,g⟩ := relationSet d
  exact ⟨R,fun i j => (g i j).trans (A.op ..)⟩

/-- Induction in the label structure can be applied to the assertion
    that another relation contains a given arithmetic graph. -/
theorem graphInd (A : Deck) (o : ZOmega.Op) (a : A.M.Num) (R : A.Set)
    (z : A.world.Has R (A.nat A.M.zero) (A.nat (A.M.op o a A.M.zero)))
    (s : ∀ i, A.world.Has R (A.nat i) (A.nat (A.M.op o a i)) →
      A.world.Has R (A.nat (A.M.suc i)) (A.nat (A.M.op o a (A.M.suc i)))) :
    ∀ i, A.world.Has R (A.nat i) (A.nat (A.M.op o a i)) := by
  obtain ⟨G,r,rfl⟩ := express R
  let P := fun x => ∃ y, A.isN y ∧ A.B.evaluates o (A.nu a) x y ∧
    A.world.Has (make G r) (make A.ng x) (make A.ng y)
  have p : A.One P := by
    intro Γ x h
    unfold P
    apply df.ex
    exact (A.oneN Γ.last).and ((df.evaluates o (Γ.ext.con _) (Γ.old h) Γ.last).and
      (df.has G A.ng A.ng (Γ.ext.con r) (Γ.old h) Γ.last))
  have e (i) : P (A.nu i) ↔ A.world.Has (make G r) (A.nat i) (A.nat (A.M.op o a i)) := by
    constructor
    · rintro ⟨y,b,k,h⟩
      obtain ⟨j,rfl⟩ := A.allBase _ b
      rw [(A.op ..).mp k]; exact h
    exact fun h => ⟨_,A.base _,(A.op ..).mpr rfl,h⟩
  exact fun i => (e _).mp (inductionN p ((e _).mpr z)
    (fun j h => (e _).mpr (s _ ((e _).mp h))) i)
end Zerm.Deck
