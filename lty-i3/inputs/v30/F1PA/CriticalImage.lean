import F1PA.OrdinalOrder

/-! Critical points of trace products, including the saturated case. -/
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

variable {θ δ η U V W R T' G H Y d q o s t : X}

variable {a' b' c' f' g' : X}


theorem TraceSlice.at_ (h : TraceSlice r V R s) (m : r x V) (n : r y V) :
    At r s x y ↔ At r R x y :=
  Match.at_ (U:=V) (fun q o => (h q).trans (and_iff_left o)) m n

theorem Compose.window (Zf : PureZF r) (lim : Limit r θ) (L : Level r θ U)
    (t : MemTrace r U f R) (E : Elem r f U V) (p : Compose r θ U R T' Y)
    (hx : r x U) (hy : r y U) :
    ∃ s t', At r f s t' ∧
      (At r Y x x ↔ At r t' x x) ∧ (At r s y y ↔ At r T' y y) ∧
      (∀ z, At r s z z → At r T' z z) := by
  obtain ⟨a,B,h,d,m,n⟩ := L.both Zf lim hx hy
  obtain ⟨s,u⟩ := slice_exists Zf B T'
  obtain ⟨W,inc,sub,low⟩ := L.space Zf lim h d
  have su := low s fun z hz => inc _ ((u z).mp hz).2
  obtain ⟨b,k⟩ := E.1.1.get su
  obtain ⟨q,o⟩ := ordered Zf x x
  have recq : Rectangle r B q := ⟨_,_,m,m,o⟩
  refine ⟨_,_,k,?_,u.at_ n n,?_⟩
  · rw [← o.entry Zf Y,← o.entry Zf b,p.2 _ h _ d q recq _ u,
      t.at_value Zf E.1.1 su (sub _ (inc _ recq)) k]
  rintro z ⟨q,m,o⟩
  exact ⟨q,((u _).mp m).1,o⟩

namespace Presentation
variable [IsPA M] (A : Presentation r w M)

theorem quiet_test :
    A.Test 10 (fun V s => ∀ x, r x V → r x (s 1) → ¬ InGraph r V (s 0) x x) := by
  have g := A.graph10 (by decide : 0 < 6) (by decide : 2 < 6) (by decide : 2 < 6)
  apply (((Test.mem A (by decide : 2 < 10) (by decide : 1 < 10)).imp g.neg).all
    (by decide : 2 < 10)).change
  intro V s
  simp [setAt]

include A
theorem carry_quiet (t : Trans r v) (d : Trans r u) (E : Elem r f v u)
    (j : At r f a b) (p : At r f s q) (h : Quiet r a s) : Quiet r b q := by
  have z := A.quiet_test.transfer (s:=three s a a) (t:=three q b b) E
    (fun i _ => at_three p j j i)
  simp [three] at z
  intro x m e
  have xu := d _ (E.1.2 _ _ j) _ m
  exact z.mp (fun x hx k l => h _ k ((InGraph.exact t (E.1.1.dom p) hx hx).mp l))
    _ xu m ((InGraph.exact d (E.1.2 _ _ p) xu xu).mpr e)

theorem carry_diag (t : Trans r v) (d : Trans r u) (E : Elem r f v u)
    (j : At r f a b) (p : At r f s q) (h : At r s a a) : At r q b b := by
  have e := A.graph_test.transfer (s:=three s a a) (t:=three q b b) E
    (fun i _ => at_three p j j i)
  exact (InGraph.exact d (E.1.2 _ _ p) (E.1.2 _ _ j) (E.1.2 _ _ j)).mp
    (e.mp ((InGraph.exact t (E.1.1.dom p) (E.1.1.dom j) (E.1.1.dom j)).mpr h))

theorem critical_image (lim : Limit r θ) (L : Level r θ U) (d : Trans r V)
    (t : MemTrace r U f R) (E : Elem r f U V) (p : Compose r θ U R T' Y)
    (first : FirstDiagonal r θ T' a) (q : Mark r θ Y b) :
    ∀ x, r x θ → (At r R a x ↔ r x b) := by
  have tr := L.transitive lim.1.1
  have inc := L.contains A.U lim.1.1
  have au := inc _ first.1
  obtain ⟨c,j⟩ := E.1.1.get au
  have oc := A.carry_ordinal tr d E j (lim.1.lower first.1)
  have low (x : X) (hx : r x θ) (xc : r x c) : ¬ At r Y x x := by
    obtain ⟨s,z,m,h,_,w⟩ := p.window A.U lim L t E (inc _ hx) au
    have quiet : Quiet r a s := fun y v n => first.2.2 _ v (w y n)
    exact fun u => A.carry_quiet tr d E j m quiet _ xc (h.mp u)
  intro x hx
  rw [t.at_value A.U E.1.1 au (inc _ hx) j]
  by_cases ct : r c θ
  · obtain ⟨s,z,m,h,n,_⟩ := p.window A.U lim L t E (inc _ ct) au
    have moved := h.mpr (A.carry_diag tr d E j m (n.mpr first.2.1))
    have eq := q.unique lim.1 (.inl ⟨ct,moved,fun y e => low _ (lim.1.1 _ ct _ e) e⟩)
    rw [eq]
  have sub := lim.1.subset_of_not A.U oc ct
  have eq := q.unique lim.1 (.inr ⟨rfl,fun y e => low y e (sub _ e)⟩)
  exact iff_of_true (sub _ hx) (eq.symm ▸ hx)

end Presentation
end
end F1PA.Sets
