import YarnI3.TraceRanks

/-! The paper asks for the orbit of the first diagonal point to reach or pass θ in finitely many steps. This implies v30's cut condition, also for a model with nonstandard natural numbers. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Traces
open LTF.A.Model (Ops IsPA num S lt le pow mul add le_refl lt_succ_self zero_le
  zero_lt_succ lt_trans lt_of_lt_of_le lt_of_le_of_lt le_trans le_of_lt lt_irrefl
  le_of_not_lt not_lt_of_le succ_le_of_lt pow_le_pow_two pow_lt_pow_two two_pow_pos
  lt_succ lt_trichotomy num_lt add_succ add_zero zero_add succ_add)
open F1PA.Machine (size Valid Look Power Multiple First Query Valuation)
open F1PA.Machine.Ray (K height act vk vpow)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
variable {M I : Type} [Ops M] [IsPA M] {Γ : Scope I X} {θ η V W w g f x y z h : X}
  {A : F1PA.Sets.Presentation r w M} {i j a b c d n m l : M}

def FiniteCrossing (r : X → X → Prop) (θ V R F : X) :=
  IdTrace r V R ∨ ∃ a t z, FirstDiagonal r θ R a ∧ NatSet r t ∧
    RecGraph r (fun u => a = u) (At r F) t z ∧ ¬ r z θ

def Allowed (r : X → X → Prop) (θ V η R : X) :=
  ∃ b F W, Limit r b ∧ Sub r θ b ∧ Sub r b η ∧ Level r b W ∧ Elem r F V W ∧
    MemTrace r V F R ∧ FiniteCrossing r θ V R F

variable {R F p o t : X}

theorem orbit_bounded (A : F1PA.Sets.Presentation r w M) (s : NatSet r t)
    (q : RecGraph r (fun u => x = u) (At r F) t z)
    (l : r x p) (closed : ∀ a b, r a p → At r F a b → r b p) : r z p := by
  obtain ⟨n,rfl⟩ := A.full _ ((A.omega _).mpr s)
  obtain ⟨d,f,o,_,fn,u,⟨_,rfl,init⟩,last,step⟩ := q
  have e := u.unique A.U A.zero
  subst o
  let P := fun i => le i n → ∀ y, At r f (A.bar i) y → r y p
  have defP : Local r (Root A.bar) P := by
    unfold P
    apply Local.imp (Local.leM A (Var.root _) (.const _))
    apply Local.all
    exact (Local.at_ (.const _) (Var.root _).wk (Var.top _)).imp
      (Local.mem (Var.top _) (.const _))
  suffices P n from this (le_refl _) _ last
  apply A.induct defP
  · intro _ y h
    exact fn.unique init h ▸ l
  intro i ih k y h
  have lt' := lt_of_lt_of_le (lt_succ_self _) k
  obtain ⟨j,a,b,sj,r1,r2,v⟩ := step _ ((A.order _ _).mpr lt')
  have m := sj.unique A.U (A.next i)
  subst j
  exact fn.unique r2 h ▸ closed a b (ih (le_of_lt lt') _ r1) v

theorem cuts (A : F1PA.Sets.Presentation r w M) (lim : Limit r θ) (lev : Level r θ V)
    (fn : Fn r F V) (mem : MemTrace r V F R) (c : FiniteCrossing r θ V R F) : Cuts r θ F := by
  intro x hx y f xy d hd xd
  have small := lev.contains A.U lim.1.1 _ hx
  have diag := (mem.at_value A.U fn small small f).mpr xy
  rcases c with k|⟨a,t,z,dg,s,orbit,out⟩
  · exact (irreflexive A.U _ ((k.at_ A.U small small).mp diag)).elim
  have sub : Sub r d θ := hd.elim (fun g => lim.1.1 _ g) (fun e => e ▸ fun _ v => v)
  have trans : Trans r d := hd.elim (fun g => lim.1.2.1 _ g) (fun e => e.symm ▸ lim.1.1)
  have ad : r a d := by
    rcases lim.1.2.2 a dg.1 x hx with h|h|h
    · exact trans _ xd _ h
    · exact h.symm ▸ xd
    exact (dg.2.2 _ h diag).elim
  apply Classical.byContradiction
  intro no
  apply out
  exact sub z (orbit_bounded A s orbit ad (fun a b ha fb => Classical.byContradiction
    fun n => no ⟨a,b,ha,fb,n⟩))

theorem allowed_target (A : F1PA.Sets.Presentation r w M) (lim : Limit r θ) (lev : Level r θ V)
    (h : Allowed r θ V η R) : ∃ b, TargetAt r θ V η R b := by
  obtain ⟨b,F,W,l,u,v,q,e,g,k⟩ := h
  exact ⟨b,F,W,l,u,v,q,e,g,cuts A lim lev e.1.1 g k⟩

end Traces

end
end YarnI3
