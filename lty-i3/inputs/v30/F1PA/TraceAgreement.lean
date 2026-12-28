import F1PA.RankFix
/-! Elementarity transfers agreement on a small square to agreement
on the image square, which contains the original one. -/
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

variable {B D C F K P₁ P₂ P₃ R₁ R₂ R₃ : X}

namespace Presentation
variable [IsPA M] (A : Presentation r w M)

theorem agree_test :
    A.Test 10 (fun V s => ∀ x, r x V → r x (s 0) → ∀ y, r y V → r y (s 0) →
      (InGraph r V (s 1) x y ↔ InGraph r V (s 2) x y)) := by
  have e := A.graph10 (by decide : 1 < 6) (by decide : 3 < 6) (by decide : 4 < 6)
  have f := A.graph10 (by decide : 2 < 6) (by decide : 3 < 6) (by decide : 4 < 6)
  have u := ((Test.mem A (by decide : 4 < 10) (by decide : 0 < 10)).imp
    (e.iff f)).all (by decide : 4 < 10)
  apply (((Test.mem A (by decide : 3 < 10) (by decide : 0 < 10)).imp u).all
    (by decide : 3 < 10)).change
  intro V s
  simp [setAt]

include A
theorem carry_match (T : Trans r v) (T' : Trans r u) (E : Elem r j v u)
    (ha : At r j a a') (hg : At r j g g') (hf : At r j f f') (p : Match r a g f) :
    Match r a' g' f' := by
  have h := A.agree_test.transfer (s:=three a g f) (t:=three a' g' f') E
    (fun i _ => at_three ha hg hf i)
  simp [three] at h
  apply match_of_at A.U
  intro x y hx hy
  have xu := T' _ (E.1.2 _ _ ha) _ hx
  have yu := T' _ (E.1.2 _ _ ha) _ hy
  have d := h.mp ?_ x xu hx y yu hy
  · rw [← InGraph.exact T' (E.1.2 _ _ hg) xu yu,
      ← InGraph.exact T' (E.1.2 _ _ hf) xu yu]
    exact d
  intro x xv xa y yv ya
  rw [InGraph.exact T (E.1.1.dom hg) xv yv,InGraph.exact T (E.1.1.dom hf) xv yv]
  exact p.at_ xa ya
end Presentation

structure ExtendsTrace (r : X → X → Prop) (U R F : X) : Prop where
  trace : MemTrace r U F R
  extension : ∃ V W, Sub r U V ∧ Sub r U W ∧ Trans r V ∧ Trans r W ∧ Elem r F V W

theorem TraceSlice.match_ (m : TraceSlice r B R s) : Match r B s R :=
  fun _ h => (m _).trans (and_iff_left h)

theorem TraceSlice.mem (Zf : PureZF r) (lim : Limit r θ) (L : Level r θ U)
    (p : r a θ) (h : Level r a B) (t : TraceSlice r B R s) : r s U := by
  obtain ⟨_,j,_,k⟩ := L.space Zf lim p h
  exact k s fun q h => j q ((t _).mp h).2

theorem Rectangle.mem (Zf : PureZF r) (lim : Limit r θ) (L : Level r θ U)
    (p : r a θ) (h : Level r a B) (t : Rectangle r B q) : r q U := by
  obtain ⟨_,j,k,_⟩ := L.space Zf lim p h
  exact k _ (j q t)

theorem MemTrace.clean (h : MemTrace r U f R) : Clean r U R := by
  intro q m
  obtain ⟨x,xu,y,yu,o,_⟩ := (h _).mp m
  exact ⟨x,y,xu,yu,o⟩

theorem Compose.image_square (Zf : PureZF r) (lim : Limit r θ) (L : Level r θ U)
    (p : r a θ) (h : Level r a B) (t : TraceSlice r B T' s)
    (m : Compose r θ U R T' Y) (e : ExtendsTrace r U R F) (f : At r F s z) :
    Match r B Y z := by
  obtain ⟨V,W,_,_,_,_,E⟩ := e.extension
  intro q b
  exact (m.2 _ p _ h q b _ t).trans
    (e.trace.at_value Zf E.1.1 (t.mem Zf lim L p h) (b.mem Zf lim L p h) f)

theorem Compose.local_value [IsPA M] (A : Presentation r w M)
    (lim : Limit r θ) (L : Level r θ U) (p : r a θ) (h : Level r a B)
    (m : Compose r θ U R T' Y) (e : ExtendsTrace r U R F)
    (u : Match r B T' x) (f : At r F x z) : Match r B Y z := by
  obtain ⟨V,W,lv,lw,tv,tw,E⟩ := e.extension
  obtain ⟨s,t⟩ := slice_exists A.U B T'
  obtain ⟨y,fy⟩ := E.1.1.get (lv _ (t.mem A.U lim L p h))
  obtain ⟨b,fb⟩ := E.1.1.get (lv _ (L.member A.U lim.1 p h))
  have sub := A.rank_image_over lim L tv lv lw E p h fb
  have eq := A.carry_match tv tw E fb fy f (show Match r B s x from
    fun q l => (t.match_ _ l).trans (u _ l))
  have h₁ := m.image_square A.U lim L p h t e fy
  exact fun q l => (h₁ q l).trans (eq.down sub _ l)

end
end F1PA.Sets
