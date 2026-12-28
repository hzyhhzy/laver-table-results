import F1PA.SetCuts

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

theorem Empty.unique (U : PureZF r) (h : Empty r a) (g : Empty r b) : a = b :=
  ext U fun z => iff_of_false (h z) (g z)

theorem Succ.unique (U : PureZF r) (h : Succ r a b) (g : Succ r a c) : b = c :=
  ext U fun z => (h z).trans (g z).symm

theorem Succ.self (h : Succ r a b) : r a b := (h a).mpr (.inr rfl)
theorem Succ.sub (h : Succ r a b) : Sub r a b := fun z hz => (h z).mpr (.inl hz)

theorem succ (U : PureZF r) (a : X) : ∃ b, Succ r a b := by
  obtain ⟨p,hp⟩ := pair U a a
  obtain ⟨q,hq⟩ := pair U a p
  obtain ⟨b,hb⟩ := union U q
  refine ⟨b,fun x => (hb x).trans ?_⟩
  constructor
  · rintro ⟨y,hy,k⟩
    rcases (hq y).mp hy with rfl | rfl
    · exact .inl k
    · exact .inr (((hp x).mp k).elim id id)
  · rintro (h|rfl)
    · exact ⟨a,(hq a).mpr (.inl rfl),h⟩
    · exact ⟨p,(hq p).mpr (.inr rfl),(hp _).mpr (.inl rfl)⟩

theorem Pair.left (h : Pair r p a b) : r a p := (h a).mpr (.inl rfl)
theorem Pair.right (h : Pair r p a b) : r b p := (h b).mpr (.inr rfl)

theorem ordered (U : PureZF r) (a b : X) : ∃ p, OP r p a b := by
  obtain ⟨s,hs⟩ := pair U a a
  obtain ⟨t,ht⟩ := pair U a b
  obtain ⟨p,hp⟩ := pair U s t
  exact ⟨p,s,t,hs,ht,hp⟩

theorem OP.first (h : OP r p a b) (g : OP r p x y) : a = x := by
  obtain ⟨s,t,hs,ht,hp⟩ := h
  obtain ⟨u,v,hu,_,hq⟩ := g
  have k : r a u := by
    rcases (hp u).mp hq.left with e | e
    · exact e.symm ▸ hs.left
    · exact e.symm ▸ ht.left
  exact ((hu a).mp k).elim id id

theorem OP.second_or (h : OP r p a b) (g : OP r p x y) : b = x ∨ b = y := by
  obtain ⟨s,t,_,ht,hp⟩ := h
  obtain ⟨u,v,hu,hv,hq⟩ := g
  rcases (hq t).mp hp.right with e | e
  · exact .inl (((hu b).mp (e ▸ ht.right)).elim id id)
  · exact (hv b).mp (e ▸ ht.right)

theorem OP.inj (h : OP r p a b) (g : OP r p x y) : a = x ∧ b = y := by
  have ha := h.first g
  have hb := h.second_or g
  have hc := g.second_or h
  grind

theorem Fn.dom (h : Fn r f d) (q : At r f a b) : r a d := by
  obtain ⟨p,hp,op⟩ := q
  obtain ⟨x,hx,y,k⟩ := h.1 p hp
  exact (k.first op) ▸ hx

theorem Fn.get (h : Fn r f d) (ha : r a d) : ∃ b, At r f a b := by
  obtain ⟨b,hb,_⟩ := h.2 a ha
  exact ⟨b,hb⟩

theorem Fn.unique (h : Fn r f d) (p : At r f a b) (q : At r f a c) : b = c := by
  obtain ⟨_,_,w⟩ := h.2 a (h.dom p)
  exact (w _ p).symm.trans (w _ q)

theorem Omega.zero (U : PureZF r) (hw : Omega r w) (he : Empty r o) : r o w := by
  apply (hw o).mpr
  intro a ha
  obtain ⟨x,hx,e⟩ := ha.1
  exact (e.unique U he) ▸ hx

theorem NatSet.succ (U : PureZF r) (h : NatSet r a) (s : Succ r a b) : NatSet r b := by
  intro c hc
  obtain ⟨x,hx,q⟩ := hc.2 a (h c hc)
  exact (q.unique U s) ▸ hx

theorem Omega.next (U : PureZF r) (hw : Omega r w) (h : r a w) (s : Succ r a b) : r b w :=
  (hw b).mpr (((hw a).mp h).succ U s)

/-- Internal induction by a single separation instance on omega.
This applies to nonstandard naturals as well. -/
theorem nice (U : PureZF r) (hw : Omega r w) (h : NatSet r n) : Nice r n w := by
  obtain ⟨d,hd⟩ := cut_Nice U w w
  apply ((hd n).mp (h d ?_)).2
  constructor
  · obtain ⟨o,he⟩ := empty U w
    refine ⟨o,(hd o).mpr ⟨hw.zero U he,?_,?_,.inl he⟩,he⟩
    · exact fun x k => False.elim (he x k)
    · exact fun x k => False.elim (he x k)
  · intro i hi
    obtain ⟨hiw,ht,hs,_⟩ := (hd i).mp hi
    obtain ⟨j,hj⟩ := succ U i
    refine ⟨j,(hd j).mpr ⟨hw.next U hiw hj,?_,?_,.inr ⟨i,hj⟩⟩,hj⟩
    · intro x hx
      rcases (hj x).mp hx with hx | rfl
      · exact fun y hy => hj.sub y (ht x hx y hy)
      · exact hj.sub
    · intro x hx
      rcases (hj x).mp hx with hx | rfl
      · exact hs x hx
      · exact hiw

end
end F1PA.Sets

