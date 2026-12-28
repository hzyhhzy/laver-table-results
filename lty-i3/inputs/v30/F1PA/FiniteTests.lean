import F1PA.Assignments

/-! An interpretation of finitely many named variables using the
satisfaction tables postulated by elementary, on both sides of a map. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
variable {X M : Type} [Ops M] {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {n i h : Nat} {s t : Nat → X}
namespace Presentation
variable (A : Presentation r w M)
variable {P Q : X → (Nat → X) → Prop}

theorem z0 : Zero r (A.ixN 0) := A.zero
theorem z1 : F1 r (A.ixN 1) := ⟨_,A.z0,A.ixNext 0⟩
theorem z2 : F2 r (A.ixN 2) := ⟨_,A.z1,A.ixNext 1⟩
theorem z3 : F3 r (A.ixN 3) := ⟨_,A.z2,A.ixNext 2⟩
theorem z4 : F4 r (A.ixN 4) := ⟨_,A.z3,A.ixNext 3⟩

def Test (n : Nat) (P : X → (Nat → X) → Prop) :=
  ∃ p, ∀ l d v, Lang r (A.ixN n) l → Table r (A.ixN n) v l d →
    r p l ∧ ∀ a s, Maps r a (A.ixN n) v → A.Agrees n a s → (At r d p a ↔ P v s)

variable {A}
namespace Test
theorem change (a : A.Test n P) (d : ∀ v s, P v s ↔ Q v s) : A.Test n Q := by
  obtain ⟨p,q⟩ := a
  refine ⟨p,fun l D v L T => ⟨(q l D v L T).1,?_⟩⟩
  exact fun a s m g => ((q _ _ _ L T).2 _ _ m g).trans (d v s)

variable (A) [IsPA M]

theorem eq (a : i < n) (b : h < n) : A.Test n (fun _ s => s i = s h) := by
  obtain ⟨u,hu⟩ := ordered A.U (A.ixN i) (A.ixN h)
  obtain ⟨p,hp⟩ := ordered A.U (A.ixN 0) u
  have node : Node0 r p (A.ixN i) (A.ixN h) := ⟨_,hu,_,A.z0,hp⟩
  have l := A.index_lt a
  have m := A.index_lt b
  refine ⟨p,fun _ _ _ L T => ⟨L.1.1 _ _ _ ⟨l,m,.inl node⟩,?_⟩⟩
  intro f s F d
  apply ((T.2 f F).1 _ _ _ ⟨l,m,node⟩).trans
  constructor
  · rintro ⟨x,y,hx,hy,e⟩
    rw [F.1.unique (d i a) hx,F.1.unique (d h b) hy]
    exact e
  · exact fun e => ⟨_,_,d i a,d h b,e⟩

theorem mem (a : i < n) (b : h < n) : A.Test n (fun _ s => r (s i) (s h)) := by
  obtain ⟨u,hu⟩ := ordered A.U (A.ixN i) (A.ixN h)
  obtain ⟨p,hp⟩ := ordered A.U (A.ixN 1) u
  have node : Node1 r p (A.ixN i) (A.ixN h) := ⟨_,hu,_,A.z1,hp⟩
  have l := A.index_lt a
  have m := A.index_lt b
  refine ⟨p,fun _ _ _ L T => ⟨L.1.1 _ _ _ ⟨l,m,.inr node⟩,?_⟩⟩
  intro f s F d
  apply ((T.2 f F).2.1 _ _ _ ⟨l,m,node⟩).trans
  constructor
  · rintro ⟨x,y,hx,hy,e⟩
    rw [F.1.unique (d i a) hx,F.1.unique (d h b) hy]
    exact e
  · exact fun e => ⟨_,_,d i a,d h b,e⟩

variable {A}
omit [IsPA M] in
theorem neg (a : A.Test n P) : A.Test n (fun v s => ¬ P v s) := by
  obtain ⟨p,t⟩ := a
  obtain ⟨q,d⟩ := ordered A.U (A.ixN 2) p
  have g : Tag2 r q p := ⟨_,A.z2,d⟩
  refine ⟨q,?_⟩
  intro l u v L T
  obtain ⟨hp,F⟩ := t l u v L T
  refine ⟨L.1.2.1 _ _ ⟨hp,g⟩,?_⟩
  intro f s m h
  exact ((T.2 f m).2.2.1 _ _ ⟨hp,g⟩).trans (not_congr (F f s m h))

omit [IsPA M] in
theorem imp (a : A.Test n P) (b : A.Test n Q) : A.Test n (fun v s => P v s → Q v s) := by
  obtain ⟨p,t⟩ := a
  obtain ⟨q,d⟩ := b
  obtain ⟨u,e⟩ := ordered A.U p q
  obtain ⟨c,j⟩ := ordered A.U (A.ixN 3) u
  have g : Node3 r c p q := ⟨_,e,_,A.z3,j⟩
  refine ⟨c,?_⟩
  intro l u v L T
  obtain ⟨hp,F⟩ := t l u v L T
  obtain ⟨hq,G⟩ := d l u v L T
  refine ⟨L.1.2.2.1 _ _ _ ⟨hp,hq,g⟩,?_⟩
  intro f s m h
  exact ((T.2 f m).2.2.2.1 _ _ _ ⟨hp,hq,g⟩).trans (imp_congr (F f s m h) (G f s m h))

omit [IsPA M] in
theorem both (a : A.Test n P) (b : A.Test n Q) : A.Test n (fun v s => P v s ∧ Q v s) :=
  (a.imp b.neg).neg.change (by intros; grind)
omit [IsPA M] in
theorem either (a : A.Test n P) (b : A.Test n Q) : A.Test n (fun v s => P v s ∨ Q v s) :=
  (a.neg.imp b).change (by intros; grind)
omit [IsPA M] in
theorem iff (a : A.Test n P) (b : A.Test n Q) : A.Test n (fun v s => P v s ↔ Q v s) :=
  ((a.imp b).both (b.imp a)).change (fun _ _ => iff_def.symm)

theorem all (a : A.Test n P) (l : i < n) :
    A.Test n (fun v s => ∀ x, r x v → P v (setAt s i x)) := by
  obtain ⟨p,t⟩ := a
  obtain ⟨u,e⟩ := ordered A.U (A.ixN i) p
  obtain ⟨c,j⟩ := ordered A.U (A.ixN 4) u
  have g : Node4 r c (A.ixN i) p := ⟨_,e,_,A.z4,j⟩
  have hi := A.index_lt l
  refine ⟨c,?_⟩
  intro m u v L T
  obtain ⟨hp,F⟩ := t m u v L T
  refine ⟨L.1.2.2.2 _ _ _ ⟨hi,hp,g⟩,?_⟩
  intro f s d h
  apply ((T.2 f d).2.2.2.2 _ _ _ ⟨hi,hp,g⟩).trans
  constructor
  · intro D x hx
    obtain ⟨b,hb,k,a⟩ := A.vary d h l hx
    exact (F _ _ hb a).mp (D _ ⟨hb,k⟩)
  · rintro D b ⟨hb,k⟩
    obtain ⟨x,hx,f'⟩ := A.update h l hb k
    exact (F _ _ hb f').mpr (D x hx)

theorem ex (a : A.Test n P) (l : i < n) :
    A.Test n (fun v s => ∃ x, r x v ∧ P v (setAt s i x)) :=
  (a.neg.all l).neg.change (by intro v s; simp)

theorem transfer (a : A.Test n P) (d : Elem r e v u)
    (h : ∀ i, i < n → At r e (s i) (t i)) : P v s ↔ P u t := by
  obtain ⟨p,code⟩ := a
  obtain ⟨l,D,E,L,H,K,T⟩ := d.2 _ (A.ixNat n)
  obtain ⟨f,m,fs⟩ := A.realize (fun i l => d.1.1.dom (h i l))
  obtain ⟨g,q,trans,Q⟩ := T _ m
  have gt : A.Agrees n g t := fun i hi => trans.atImage m.1 d.1.1 (fs i hi) (h i hi)
  obtain ⟨pl,J⟩ := code _ _ _ L H
  exact (J _ _ m fs).symm.trans ((Q _ pl).trans ((code _ _ _ L K).2 _ _ q gt))
end Test
end Presentation
end
end F1PA.Sets
