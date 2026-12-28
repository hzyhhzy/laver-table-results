import F1PA.SetGraphs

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

/-- Compare two recursion graphs on the internal successor of m.
A first disagreement would have a strictly smaller disagreement. -/
theorem Sum.unique (U : PureZF r) (hw : Omega r w) (hm : NatSet r m)
    (h : Sum r x m a) (q : Sum r x m b) : a = b := by
  obtain ⟨d,f,o,hd,hf,ho,⟨_,rfl,hf₀⟩,ha,stepf⟩ := h
  obtain ⟨d',g,o',hd',hg,ho',⟨_,rfl,hg₀⟩,hb,stepg⟩ := q
  apply Classical.byContradiction
  intro ne
  obtain ⟨D,hD⟩ := cut_Diff U d f g
  have bad : r m D := (hD m).mpr ⟨hd.self,a,b,ha,hb,ne⟩
  obtain ⟨j,hj,minimal⟩ := foundation U bad
  obtain ⟨hjd,s,t,hfs,hgt,hst⟩ := (hD j).mp hj
  obtain ⟨tr,sub,_⟩ := nice U hw hm
  have jw : r j w := ((hd j).mp hjd).elim (sub j) fun eq => eq ▸ (hw m).mpr hm
  rcases (nice U hw ((hw j).mp jw)).2.2 with hj₀ | ⟨i,hij⟩
  · have eq := hj₀.unique U ho
    have eq' := hj₀.unique U ho'
    exact hst ((hf.unique hfs (eq.symm ▸ hf₀)).trans (hg.unique (eq'.symm ▸ hg₀) hgt))
  · have him : r i m := by
      rcases (hd j).mp hjd with jm | rfl
      · exact tr j jm i hij.self
      · exact hij.self
    obtain ⟨jf,u,v,sf,hfu,hfv,uv⟩ := stepf i him
    obtain ⟨jg,u',v',sg,hgu,hgv,uv'⟩ := stepg i him
    have equal : u = u' := by
      apply Classical.byContradiction
      intro neq
      exact minimal i hij.self ((hD i).mpr ⟨hd.sub i him,u,u',hfu,hgu,neq⟩)
    subst u'
    have sv := hf.unique hfs (show At r f j v from sf.unique U hij ▸ hfv)
    have tv := hg.unique hgt (show At r g j v' from sg.unique U hij ▸ hgv)
    exact hst (sv.trans ((uv.unique U uv').trans tv.symm))

theorem Bound.unique (U : PureZF r) (hw : Omega r w) (hm : NatSet r m)
    (hk : Fn r k w) (h : Bound r k i m a) (g : Bound r k i m b) : a = b := by
  obtain ⟨x,hs,hx⟩ := h
  obtain ⟨y,ht,hy⟩ := g
  exact hk.unique hx (ht.unique U hw hm hs ▸ hy)

theorem Bound.mem (hk : Maps r k w l) (h : Bound r k i m a) : r a l := by
  obtain ⟨x,_,hx⟩ := h
  exact hk.2 _ _ hx

/-- Every member of an ordinal b belongs to V_b. The induction is
implemented by Foundation on a definable set of counterexamples. -/
theorem Level.contains (U : PureZF r) (tr : Trans r b) (hv : Level r b v) : Sub r b v := by
  obtain ⟨d,f,hd,hf,hv,F⟩ := hv
  obtain ⟨D,hD⟩ := cut_BadRank U b f
  have sub : ∀ j, r j b → ∀ a, At r f j a → Sub r j a := by
    intro j hj a ha
    apply Classical.byContradiction
    intro no
    obtain ⟨i,hi,small⟩ := foundation U ((hD j).mpr ⟨hj,a,ha,no⟩)
    obtain ⟨ib,c,hc,bad⟩ := (hD i).mp hi
    apply bad
    intro y hy
    have yb := tr i ib y hy
    obtain ⟨z,hz⟩ := hf.get (hd.sub y yb)
    apply (F i c hc y).mpr
    refine ⟨y,hy,z,hz,?_⟩
    apply Classical.byContradiction
    exact fun no => small y hy ((hD y).mpr ⟨yb,z,hz,no⟩)
  intro x hx
  obtain ⟨a,ha⟩ := hf.get (hd.sub x hx)
  exact (F b v hv x).mpr ⟨x,hx,a,ha,sub x hx a ha⟩

end
end F1PA.Sets

