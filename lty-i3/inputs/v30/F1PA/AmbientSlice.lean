import F1PA.AmbientTransfer
/-! Fixation is proved with the *set* F as the induction parameter. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.A.Model (Ops IsPA num S add le lt lt_succ_self lt_succ le_of_lt le_trans le_refl
  le_of_not_lt lt_of_lt_of_le lt_of_le_of_lt zero_le add_zero zero_add add_succ succ_add
  add_comm lt_trans add_le_add_left le_add_left le_add_right lt_irrefl not_lt_of_le
  zero_or_succ succ_inj)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : Scope I X} [Ops M]
variable {i n t m o d : M}


variable {θ δ η U V W G H Y s : X}
variable {B D E F J K L N : X}
open LTF.HUGE.Standard.Template
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
open LaverReflection (T Z allZ exZ eqZ atZ memZ)

namespace Ambient

structure Slice (R : Ambient r U V) (F D E : X) : Prop where
  base : Frame r D
  next : Frame r E
  sends : R.act D E
  graph : Fn r F D
  agrees : ∀ {x y}, At r F x y → R.act x y

theorem mem (R : Ambient r U V) (a : R.act x y) (b : R.act D E) (d : r x D) : r y E := by
  let s : Nat → InSet r U := fun i => if i = 0 then ⟨_,R.dom a⟩ else ⟨_,R.dom b⟩
  let t : Nat → InSet r V := fun i => if i = 0 then ⟨_,R.range a⟩ else ⟨_,R.range b⟩
  have h : ∀ i, R.act (s i).val (t i).val := by
    intro i
    unfold s t
    split
    · exact a
    exact b
  exact (R.standard s t h (.mem 0 1)).mp d


variable {R : Ambient r U V}
namespace Slice
variable (Sg : R.Slice F D E) (A : Presentation r w M)
include Sg A

theorem fixes_index (i : M) : At r F (A.bar i) (A.bar i) := by
  have h : Local r (Root A.bar) (fun x => At r F (A.bar x) (A.bar x)) :=
    Local.at_ (.const _) (Var.root _) (Var.root _)
  apply A.induct h
  · obtain ⟨y,q⟩ := Sg.graph.get (Sg.base.zero_mem A.zero)
    have t := (R.empty (Sg.agrees q)).mp A.zero
    exact t.unique A.U A.zero ▸ q
  intro i ih
  obtain ⟨y,q⟩ := Sg.graph.get (Sg.base.succ_mem (Sg.graph.dom ih) (A.next i))
  have t := (R.succ (Sg.agrees ih) (Sg.agrees q)).mp (A.next i)
  exact t.unique A.U (A.next i) ▸ q

theorem fixes_nat (m : NatSet r N) : At r F N N := by
  obtain ⟨i,rfl⟩ := A.full _ ((A.omega _).mpr m)
  exact Sg.fixes_index A i

theorem fixes_op (u : At r F x x) (v : At r F y y) (p : OP r a x y) : At r F a a := by
  obtain ⟨z,q⟩ := Sg.graph.get (Sg.base.op_mem (Sg.graph.dom u) (Sg.graph.dom v) p)
  have e := (R.op (Sg.agrees q) (Sg.agrees u) (Sg.agrees v)).mp p
  exact e.unique A.U p ▸ q

theorem fixes_node {i : Nat} (u : At r F x x) (v : At r F y y)
    (m : A.BinaryNode i a x y) : At r F a a := by
  obtain ⟨z,p,g⟩ := m
  exact Sg.fixes_op A (Sg.fixes_index A (num i)) (Sg.fixes_op A u v p) g

theorem fixes_formula (h : NatSet r N) (m : Lang r N l) : ∀ p, r p l → At r F p p := by
  have t (i : X) (q : r i N) := Sg.fixes_nat A ((A.omega _).mp ((nice A.U A.omega h).2.1 i q))
  refine m.induction A.U (P:=fun a => At r F a a)
    (Local.at_ (.const _) (Var.root id) (Var.root id)) ?_ ?_ ?_ ?_
  · intro i j p a b s
    rcases s with e|e
    · exact Sg.fixes_node A (t _ a) (t _ b) (A.parse0 e)
    exact Sg.fixes_node A (t _ a) (t _ b) (A.parse1 e)
  · intro i p _ a u
    exact Sg.fixes_op A (Sg.fixes_index A (num 2)) a (A.parse2 u)
  · intro i j p _ a _ b u
    exact Sg.fixes_node A a b (A.parse3 u)
  intro i j p a _ b u
  exact Sg.fixes_node A (t _ a) b (A.parse4 u)



theorem fixes_language (h : NatSet r N) (m : Lang r N l) : R.act l l := by
  have u := R.src.lang_mem (R.dom Sg.sends) Sg.base h m
  have v := R.dst.lang_mem (R.range Sg.sends) Sg.next h m
  obtain ⟨b,z⟩ := R.get u
  have t := (R.lang (Sg.agrees (Sg.fixes_nat A h)) z ⟨l,u,m⟩ ⟨l,v,m⟩).mp m
  exact t.unique A.U m ▸ z

end Slice
end Ambient

end
end F1PA.Sets

