import F1PA.SetRanks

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

/-- Realize a two-variable assignment by an actual graph in the model. -/
theorem assignment (U : PureZF r) (ne : o ≠ i) (hn : ∀ a, r a n ↔ a = o ∨ a = i)
    (hx : r x v) (hy : r y v) :
    ∃ a, Maps r a n v ∧ At r a o x ∧ At r a i y := by
  obtain ⟨p,hp⟩ := ordered U o x
  obtain ⟨q,hq⟩ := ordered U i y
  obtain ⟨a,ha⟩ := pair U p q
  have lx : At r a o x := ⟨p,ha.left,hp⟩
  have ly : At r a i y := ⟨q,ha.right,hq⟩
  have two : ∀ u z, At r a u z → (u = o ∧ z = x) ∨ (u = i ∧ z = y) := by
    rintro u z ⟨t,ht,op⟩
    rcases (ha t).mp ht with rfl | rfl
    · exact .inl (op.inj hp)
    · exact .inr (op.inj hq)
  refine ⟨a,⟨⟨?_,?_⟩,?_⟩,lx,ly⟩
  · intro t ht
    rcases (ha t).mp ht with rfl | rfl
    · exact ⟨o,(hn _).mpr (.inl rfl),x,hp⟩
    · exact ⟨i,(hn _).mpr (.inr rfl),y,hq⟩
  · intro u hu
    rcases (hn u).mp hu with rfl | rfl
    · refine ⟨x,lx,fun z hz => ?_⟩
      rcases two _ _ hz with k|k
      · exact k.2.symm
      · exact False.elim (ne k.1)
    · refine ⟨y,ly,fun z hz => ?_⟩
      rcases two _ _ hz with k|k
      · exact False.elim (ne k.1.symm)
      · exact k.2.symm
  · intro u z hz
    rcases two _ _ hz with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact hx
    · exact hy

theorem Transport.atImage (h : Transport r e n a b) (ha : Fn r a n)
    (he : Fn r e v) (hu : At r a i x) (hx : At r e x y) : At r b i y := by
  obtain ⟨x',y',h1,h2,h3⟩ := h i (ha.dom hu)
  have eq := ha.unique h1 hu
  subst x'
  exact he.unique h3 hx ▸ h2

/-- Apply the *coded* satisfaction clauses at the atomic formula
v₀ ∈ v₁. This avoids any external correctness assumption on the tables. -/
theorem Elem.preserves (U : PureZF r) (E : Elem r e v w)
    (hx : At r e x a) (hy : At r e y b) (hxy : r x y) : r a b := by
  obtain ⟨o,ho⟩ := empty U e
  obtain ⟨i,hi⟩ := succ U o
  obtain ⟨n,hn⟩ := succ U i
  have no : NatSet r o := by
    intro c hc
    obtain ⟨z,hz,he⟩ := hc.1
    exact he.unique U ho ▸ hz
  have nn := (no.succ U hi).succ U hn
  have ne : o ≠ i := fun h => ho _ (h.symm ▸ hi.self : r o o)
  have two : ∀ j, r j n ↔ j = o ∨ j = i := by
    intro j
    rw [hn j,hi j,or_iff_right (ho j)]
  have oi := hn.sub o hi.self
  have ii := hn.self
  obtain ⟨s,hs,sx,sy⟩ := assignment U ne two (E.1.1.dom hx) (E.1.1.dom hy)
  obtain ⟨t,ht⟩ := ordered U o i
  obtain ⟨p,hp⟩ := ordered U i t
  have atom : Node1 r p o i := ⟨t,ht,i,⟨o,ho,hi⟩,hp⟩
  obtain ⟨l,d,u,lang,src,dst,elementary⟩ := E.2 n nn
  have pl := lang.1.1 o i p ⟨oi,ii,.inr atom⟩
  obtain ⟨s',hs',tr,trans⟩ := elementary s hs
  have trueAt := ((src.2 s hs).2.1 o i p ⟨oi,ii,atom⟩).mpr ⟨x,y,sx,sy,hxy⟩
  obtain ⟨a',b',sa,sb,ab⟩ :=
    ((dst.2 s' hs').2.1 o i p ⟨oi,ii,atom⟩).mp ((trans p pl).mp trueAt)
  have ea := hs'.1.unique sa (tr.atImage hs.1 E.1.1 sx hx)
  have eb := hs'.1.unique sb (tr.atImage hs.1 E.1.1 sy hy)
  exact ea ▸ eb ▸ ab

end
end F1PA.Sets

