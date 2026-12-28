import F1PA.RankTransport
/-! All internal naturals, the language set and each of its formula
codes are fixed, also when their external complexity is nonstandard. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt le_refl lt_succ_self)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}
variable [Ops M]
variable {θ δ η U V W G H Y d q o s t : X}
variable {a' b' c' f' g' : X}
variable {B D F J K : X}
variable {α β γ δ' ρ σ τ φ χ ψ ζ ξ μ ν ι π : InSet r V}
variable {n m i S₁ S₂ T₁ T₂ P₁ P₂ N₁ N₂ : X}

namespace RankMap
variable (R : RankMap r F U V) [IsPA M] (A : Presentation r w M)
include R A

theorem fixes_index (i : M) : At r F (A.bar i) (A.bar i) := by
  have h : Local r (Root A.bar) (fun x => At r F (A.bar x) (A.bar x)) :=
    Local.at_ (.const _) (Var.root _) (Var.root _)
  apply A.induct h
  · obtain ⟨y,q⟩ := R.elem.1.1.get (R.src.zero_mem A.zero)
    have t := (R.empty A q).mp A.zero
    exact t.unique A.U A.zero ▸ q
  intro i ih
  obtain ⟨y,q⟩ := R.elem.1.1.get (R.src.succ_mem (R.elem.1.1.dom ih) (A.next i))
  have t := (R.succ A ih q).mp (A.next i)
  exact t.unique A.U (A.next i) ▸ q

theorem fixes_nat (m : NatSet r n) : At r F n n := by
  obtain ⟨i,rfl⟩ := A.full _ ((A.omega _).mpr m)
  exact R.fixes_index A i

theorem fixes_op (u : At r F x x) (v : At r F y y) (p : OP r a x y) : At r F a a := by
  obtain ⟨z,q⟩ := R.elem.1.1.get (R.src.op_mem (R.elem.1.1.dom u) (R.elem.1.1.dom v) p)
  have e := (R.op A q u v).mp p
  exact e.unique A.U p ▸ q

theorem fixes_node {i : Nat} (u : At r F x x) (v : At r F y y)
    (m : A.BinaryNode i a x y) : At r F a a := by
  obtain ⟨z,p,g⟩ := m
  exact R.fixes_op A (R.fixes_index A (num i)) (R.fixes_op A u v p) g

theorem fixes_formula (h : NatSet r n) (m : Lang r n l) : ∀ p, r p l → At r F p p := by
  have t (i : X) (q : r i n) := R.fixes_nat A ((A.omega _).mp ((nice A.U A.omega h).2.1 i q))
  refine m.induction A.U (P:=fun a => At r F a a)
    (Local.at_ (.const _) (Var.root id) (Var.root id)) ?_ ?_ ?_ ?_
  · intro i j p a b s
    rcases s with e|e
    · exact R.fixes_node A (t _ a) (t _ b) (A.parse0 e)
    exact R.fixes_node A (t _ a) (t _ b) (A.parse1 e)
  · intro i p _ a u
    exact R.fixes_op A (R.fixes_index A (num 2)) a (A.parse2 u)
  · intro i j p _ a _ b u
    exact R.fixes_node A a b (A.parse3 u)
  intro i j p a _ b u
  exact R.fixes_node A (t _ a) b (A.parse4 u)

theorem fixes_language (d : r D U) (g : Frame r D) (e : r W V) (k : Frame r W)
    (h : NatSet r n) (m : Lang r n l) : At r F l l := by
  have u := R.src.lang_mem d g h m
  have v := R.dst.lang_mem e k h m
  obtain ⟨b,z⟩ := R.elem.1.1.get u
  have t := (R.lang A (R.fixes_nat A h) z ⟨l,u,m⟩ ⟨l,v,m⟩).mp m
  have eq := ext A.U (a:=b) (b:=l) fun x => ⟨t.2 _ m.1 x,m.2 _ t.1 x⟩
  exact eq ▸ z

end RankMap
end
end F1PA.Sets
