import F1PA.StateCode

namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B (Fm holds_iffF holds_exF holds_andF)
open LTF.B.Fm (Holds setAt)
open LaverReflection (T Z N)
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {X : Type} {r : X → X → Prop} {x y z a b c d e f g h k i j l m n o p s t u v w : X}

/-- A simple bound for ordered pairs of elements of l. -/
theorem power_set (U : PureZF r) (l : X) : ∃ P, ∀ a, r a P ↔ Sub r a l := by
  have v : View r (N 0) (fun _ => l) LaverReflection.fixedZF[4]
      (∀ A, ∃ P, ∀ a, r a P ↔ Sub r a A) := by
    apply View.all
    intro A
    apply View.ex
    intro P
    apply View.all
    intro a
    exact (View.mem Slot.top Slot.top.wk).iff (view_Sub Slot.top Slot.top.wk.wk)
  exact fixedView U _ (List.getElem_mem _) v l

theorem Pair.sub (p : Pair r a x y) (hx : r x l) (hy : r y l) : Sub r a l := by
  intro z hz
  rcases (p z).mp hz with rfl|rfl
  · exact hx
  · exact hy

theorem pair_space (U : PureZF r) (l : X) :
    ∃ P, ∀ a x y, r x l → r y l → OP r a x y → r a P := by
  obtain ⟨P,hP⟩ := power_set U l
  obtain ⟨Q,hQ⟩ := power_set U P
  refine ⟨Q,?_⟩
  rintro a x y xl yl ⟨u,v,hu,hv,p⟩
  exact (hQ a).mpr (p.sub ((hP u).mpr (hu.sub xl xl)) ((hP v).mpr (hv.sub xl yl)))

theorem state_cut (U : PureZF r) (P w g d k m : X) :
    ∃ A, ∀ a, r a A ↔ r a P ∧ Node r a w g d k m := by
  apply cut U P (i := N 6)
    (s := setAt (setAt (setAt (setAt (fun _ => w) 2 g) 3 d) 4 k) 5 m)
    (φ := nodeZ (N 0) (N 1) (N 2) (N 3) (N 4) (N 5))
  intro a
  apply view_Node
  all_goals exact ⟨by decide,rfl⟩

/-- Build the set of pairs from the graph of gamma and the binary
relation of nontermination, cutting at the actual width on each fiber. -/
theorem state_graph (U : PureZF r) (C : Core r w l v j k p) (g d m : X) :
    ∃ A, ∀ i x, At r A i x ↔ r i w ∧ State r i x w g d k m := by
  obtain ⟨P,hP⟩ := pair_space U l
  obtain ⟨A,hA⟩ := state_cut U P w g d k m
  refine ⟨A,fun i x => ?_⟩
  constructor
  · rintro ⟨a,ha,op⟩
    obtain ⟨_,t,tw,y,q,s⟩ := (hA a).mp ha
    obtain ⟨rfl,rfl⟩ := op.inj q
    exact ⟨tw,s⟩
  · rintro ⟨iw,st⟩
    obtain ⟨b,kb,xb⟩ := st.2
    have tr := C.2.1.1.1
    have il := tr w C.2.2.1 i iw
    have bl := kb.mem C.2.2.2.2.2.1.1
    obtain ⟨a,op⟩ := ordered U i x
    exact ⟨a,(hA a).mpr ⟨hP a i x il (tr b bl x xb) op,i,iw,x,op,st⟩,op⟩

end
end F1PA.Sets

