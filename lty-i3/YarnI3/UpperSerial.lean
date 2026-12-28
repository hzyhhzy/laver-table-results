import YarnI3.UpperFamily

/-! From a continuing family of weak steps with strict countdowns to a forbidden serial relation of width m. No selection of an infinite path is involved. -/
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

namespace Upper
open LTF.A.Model (Ops IsPA num S le lt zero_le lt_succ_self le_refl lt_of_le_of_lt
  lt_of_lt_of_le lt_trans le_trans le_of_lt lt_irrefl)
open F1PA.Machine (size)
variable {M : Type} [Ops M] [IsPA M] {w l v j k p g x y z : X}
  {A : F1PA.Sets.Presentation r w M} {i a b m n : M}

open LTF.A.Model (add zero_add succ_add le_add_right succ_inj)

variable (C : Core r w l v j k p) (T : Levels r w l k p) {P : M → M → M → Prop}

include C

theorem pad_drop (D : Detects A T) (L : ∀ b, Limit r (T.gamma A b))
    {e c d : M} {f : X} (h : TailStep i b e c d) (g : At r p (A.bar i) f) :
    ∃ z, At r f (pad A (T.gamma A b) e) z ∧ r (pad A (T.gamma A c) d) z := by
  obtain ⟨t,q,u⟩ := h
  obtain ⟨t',_,q',act⟩ := T.search C A D b g
  have eq := succ_inj (q'.unique q)
  subst t'
  refine ⟨_,pad_image A C.2.1 C.2.2.2.1 (C.element A g) (T.inside A b) act e,?_⟩
  rcases u with l|⟨rfl,l⟩
  · exact pad_sub A _ _ _ (pad_under A (L t) (T.grows A l) d)
  exact pad_lt A _ l

theorem continuing_serial (dp : LocalFamily A P) (h : Continuing P m) :
    ∃ F, Serial r (A.bar m) w k p F := by
  obtain ⟨T,D,L⟩ := marked C A
  obtain ⟨F,R⟩ := saved_set C dp T.graph m
  refine ⟨F,?_,?_⟩
  · obtain ⟨b,e,hb,entry⟩ := h.1
    obtain ⟨a,ma,ka⟩ := T.index_exists C A m
    have d : Bound r k (A.bar (num 0)) (A.bar m) (T.gamma A a) := by
      rw [bound_iff (A:=A),zero_add]; exact ka
    exact ⟨_,_,A.zero,(R _ _).mpr ⟨⟨b,e,_,entry,T.at_gamma A b,pad_spec A _ _⟩,
      _,d,pad_under A (L a) (T.grows A (lt_of_lt_of_le hb ma)) e⟩⟩
  intro o ho x hx
  obtain ⟨i,rfl⟩ := A.full o ho
  obtain ⟨⟨b,e,u,entry,q,s⟩,a,ka,xl⟩ := (R _ _).mp hx
  have eq := T.maps.1.unique q (T.at_gamma A b)
  subst u
  have eq' := (pad_iff A _ _ _).mp s
  subst x
  obtain ⟨c,d,entry',h'⟩ := h.2 _ _ _ entry
  obtain ⟨f,pf⟩ := C.powers.1.get (A.mem i)
  obtain ⟨z,fz,yz⟩ := pad_drop C T D L h' pf
  obtain ⟨a',ka'⟩ := C.orbit.1.1.get (A.mem (S (add i m)))
  have fa := C.shift A (le_add_right i m) pf ((bound_iff (A:=A) ..).mp ka) ka'
  have za := (C.element A pf).preserves A.U fz fa xl
  have tr := (C.2.1.1.lower (C.orbit.1.2 _ _ ka')).2.1 _ za
  have d' : Bound r k (A.bar (S i)) (A.bar m) a' := by
    rw [bound_iff (A:=A),succ_add]; exact ka'
  have ya := C.2.1.1.2.1 _ (C.orbit.1.2 _ _ ka') _ za _ yz
  exact ⟨_,_,f,a,z,A.next i,pf,ka,xl,fz,tr,(R _ _).mpr
    ⟨⟨c,d,_,entry',T.at_gamma A c,pad_spec A _ _⟩,_,d',ya⟩,yz⟩

omit C in
theorem no_continuing (dp : LocalFamily A P) (s : HasSeg r (A.bar m)) :
    ¬ Continuing P m := by
  obtain ⟨_,_,w',l,v,j,k,p,C,no⟩ := no_serial A.U _ s
  have eq : w' = w := ext A.U fun x => (C.1 x).trans (A.omega x).symm
  subst w'
  exact fun h => no (continuing_serial C dp h)

end Upper

end
end YarnI3
