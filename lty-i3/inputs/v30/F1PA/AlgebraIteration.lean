import F1PA.MixedArithmetic

/-! An iteration of a coded binary operation. Its recursion certificates
are sets in the ZF model. The ambient external order on indices need not
be well-founded. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
variable {X M I J : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}

open LTF.A.Model (add mul lt_irrefl le_refl zero_le lt_succ lt_of_lt_of_le
 lt_of_le_of_lt le_of_lt lt_succ_self zero_lt_succ le_trans le_of_not_lt not_lt_of_le lt_trans)
variable [Ops M] {A : Presentation r w M}

def ProductAt (r : X → X → Prop) (code a b c : X) :=
  ∃ q, OP r q a b ∧ At r code q c

theorem Local.prodAt {d u v t : I → X} (hd : Var Γ d) (hu : Var Γ u)
    (hv : Var Γ v) (ht : Var Γ t) :
    Local r Γ (fun e => ProductAt r (d e) (u e) (v e) (t e)) := by
  unfold ProductAt
  apply Local.ex
  exact (Local.op (Var.top _) hu.wk hv.wk).both (Local.at_ hd.wk (Var.top _) ht.wk)

structure Algebra (r : X → X → Prop) where
  carrier : X
  one : X
  op : X → X → X
  code : X
  mem : r one carrier
  closed : ∀ {a b}, r a carrier → r b carrier → r (op a b) carrier
  read : ∀ {a b}, r a carrier → r b carrier → ∀ c, ProductAt r code a b c ↔ op a b = c
  unit : ∀ {x}, r x carrier → op one x = x
  absorb : ∀ {x}, r x carrier → op x one = one
  ld : ∀ {x y z}, r x carrier → r y carrier → r z carrier →
    op x (op y z) = op (op x y) (op x z)

def RawRun (r : X → X → Prop) (one code g m y : X) := RecGraph r (fun e => one = e)
  (fun a b => ProductAt r code a g b) m y

theorem Local.rawRun {O C G U V : I → X} (o : Var Γ O) (c : Var Γ C) (vg : Var Γ G) (vm : Var Γ U) (vy : Var Γ V) :
    Local r Γ (fun e => RawRun r (O e) (C e) (G e) (U e) (V e)) := by
  unfold RawRun RecGraph
  apply Local.ex; apply Local.ex; apply Local.ex
  apply Local.both (Local.succ vm.wk.wk.wk (Var.use (More.prev (More.prev More.this))))
  apply Local.both (Local.fn (Var.use (More.prev More.this)) (Var.use (More.prev (More.prev More.this))))
  apply Local.both (Local.empty (Var.top _))
  apply Local.both
  · apply Local.ex
    exact (Local.eq o.wk.wk.wk.wk (Var.top _)).both
      (Local.at_ (Var.use (More.prev (More.prev More.this))) (Var.use (More.prev More.this)) (Var.top _))
  apply Local.both (Local.at_ (Var.use (More.prev More.this)) vm.wk.wk.wk vy.wk.wk.wk)
  apply Local.all
  apply Local.imp (Local.mem (Var.top _) vm.wk.wk.wk.wk)
  apply Local.ex; apply Local.ex; apply Local.ex
  apply Local.both (Local.succ (Var.use (More.prev (More.prev (More.prev More.this))))
    (Var.use (More.prev (More.prev More.this))))
  apply Local.both (Local.at_ (Var.use (More.prev (More.prev (More.prev (More.prev (More.prev More.this))))))
    (Var.use (More.prev (More.prev (More.prev More.this)))) (Var.use (More.prev More.this)))
  apply Local.both (Local.at_ (Var.use (More.prev (More.prev (More.prev (More.prev (More.prev More.this))))))
    (Var.use (More.prev (More.prev More.this))) (Var.top _))
  exact Local.prodAt c.wk.wk.wk.wk.wk.wk.wk (Var.use (More.prev More.this)) vg.wk.wk.wk.wk.wk.wk.wk (Var.top _)

namespace Algebra
variable (D : Algebra r)
def Run (g m y : X) := RawRun r D.one D.code g m y

theorem run_def {G U V : I → X} (vg : Var Γ G) (vm : Var Γ U) (vy : Var Γ V) :
    Local r Γ (fun e => D.Run (G e) (U e) (V e)) :=
  Local.rawRun (.const _) (.const _) vg vm vy

variable (A) {g : X}

theorem run_total (hg : r g D.carrier) (n : M) :
    ∃ x, r x D.carrier ∧ D.Run g (A.bar n) x := by
  let P := fun n => ∃ x, r x D.carrier ∧ D.Run g (A.bar n) x
  have p : Local r (Root A.bar) P := by
    unfold P
    apply Local.ex
    exact (Local.mem (Var.top _) (.const _)).both (D.run_def (.const _) (Var.root _).wk (Var.top _))
  apply A.induct p _ _ n
  · exact ⟨_,D.mem,RecGraph.start A.U A.zero rfl⟩
  rintro i ⟨x,xm,h⟩
  exact ⟨_,D.closed xm hg,RecGraph.next A.U h (A.next _) ((D.read xm hg _).mpr rfl)⟩

theorem run_unique (hg : r g D.carrier) {n : M}
    (h : D.Run g (A.bar n) x) (q : D.Run g (A.bar n) y) : x = y := by
  refine RecGraph.uniqueIn A.U A.omega ((A.omega _).mp (A.mem n)) (space:=D.carrier)
    (B:=fun e => D.one = e) (F:=fun a b => ProductAt r D.code a g b)
    (fun a b u v => ⟨u.symm.trans v,u ▸ D.mem⟩) ?_ h q
  intro a b c ha u v
  have t := (D.read ha hg _).mp u
  exact ⟨t.symm.trans ((D.read ha hg _).mp v),t ▸ D.closed ha hg⟩

end Algebra
end
end F1PA.Sets

