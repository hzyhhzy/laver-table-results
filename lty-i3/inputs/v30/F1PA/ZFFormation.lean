import F1PA.ZFClosure

/-! Raising the name bound and replacing a variable by itself. Both are
proved by definable strong induction on arbitrary internal formula codes. -/
namespace F1PA.ZF
open LTF.A.Model
open LTF.A.Model.Sequence (Prov)
open LTF.B.FromTape.Source
noncomputable section
variable {M : Type} [Ops M] {k : Kind} {p q r a b h x y : M}

theorem defWF (k : Kind) (h : M) : Definable (fun p => Row k 0 [p,h]) :=
  app₁ (defProv k) (Internal.dt_tag2 0 (dt_var 0) (dt_const h))

theorem defSelf (k : Kind) (x : M) : Definable (fun p => Self k p x) :=
  app₁ (defProv k)
    (Internal.dt_tag4 2 (dt_var 0) (dt_const x) (dt_const x) (dt_var 0))

omit [Ops M] in
theorem same (x y : M) : Change x x y y := by
  by_cases e : y = x
  · exact .inl ⟨e,e⟩
  · exact .inr ⟨e,rfl⟩

variable [IsPA M]

theorem smallFirst (j : Nat) (a : M) (l : List M) : lt a (LTF.H.pack j (a::l)) :=
  lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)

theorem smallSecond (j : Nat) (a b : M) : lt b (LTF.H.pack j [a,b]) :=
  lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))

theorem bound (k : Kind) (x p : M) : Row k 1 [allS x p,x] :=
  absent_in (.inr (.inr (.inr ⟨x,p,rfl,.inl rfl⟩)))

theorem extend (d : Row k 0 [p,a]) (ab : le a b) (x : M) :
    Row k 0 [p,b] ∧ Self k p x := by
  let P := fun t => Row k 0 [t,a] → Row k 0 [t,b] ∧ Self k t x
  have dp : Definable P := dp_imp (defWF k a) (dp_and (defWF k b) (defSelf k x))
  suffices P p from this d
  apply strong_induction_on p dp
  intro t ih g
  rcases wf_out g with ⟨i,j,e,l,m⟩|⟨u,rfl,c⟩|⟨u,v,rfl,c,f⟩|⟨i,u,rfl,l,c⟩
  · refine ⟨wf_in (.inl ⟨i,j,e,lt_of_lt_of_le l ab,lt_of_lt_of_le m ab⟩),?_⟩
    refine self_in (.inr (.inl ⟨i,j,i,j,same _ _,same _ _,?_⟩))
    exact e.imp (fun z => ⟨z,z⟩) (fun z => ⟨z,z⟩)
  · obtain ⟨hc,sc⟩ := ih u (smallFirst 2 u []) c
    exact ⟨wf_in (.inr (.inl ⟨u,rfl,hc⟩)),
      self_in (.inr (.inr (.inl ⟨u,u,rfl,rfl,sc⟩)))⟩
  · obtain ⟨hc,sc⟩ := ih u (smallFirst 3 u [v]) c
    obtain ⟨hf,sf⟩ := ih v (smallSecond 3 u v) f
    exact ⟨wf_in (.inr (.inr (.inl ⟨u,v,rfl,hc,hf⟩))),
      self_in (.inr (.inr (.inr (.inl ⟨u,v,u,v,rfl,rfl,sc,sf⟩))))⟩
  · obtain ⟨hc,sc⟩ := ih u (smallSecond 4 i u) c
    refine ⟨wf_in (.inr (.inr (.inr ⟨i,u,rfl,lt_of_lt_of_le l ab,hc⟩))),?_⟩
    by_cases e : i = x
    · subst i; exact self_in (.inl ⟨bound k x u,rfl⟩)
    · exact self_in (.inr (.inr (.inr (.inr ⟨i,u,u,rfl,rfl,e,e,sc⟩))))

theorem Formed.self (d : Formed k p) (x : M) : Self k p x := by
  obtain ⟨b,t⟩ := d
  exact (extend t (le_refl b) x).2

theorem Formed.neg (d : Formed k p) : Formed k (negS p) := by
  obtain ⟨a,t⟩ := d
  exact ⟨a,wf_in (.inr (.inl ⟨p,rfl,t⟩))⟩

theorem Formed.imp (l : Formed k p) (r : Formed k q) : Formed k (impS p q) := by
  obtain ⟨a,d⟩ := l
  obtain ⟨b,e⟩ := r
  exact ⟨add a b,wf_in (.inr (.inr (.inl ⟨p,q,rfl,
    (extend d (le_add_right a b) a).1,(extend e (le_add_left a b) b).1⟩)))⟩

theorem Formed.all (d : Formed k p) (x : M) : Formed k (allS x p) := by
  obtain ⟨a,t⟩ := d
  have e := le_of_lt (lt_succ.mpr (le_add_right a x))
  exact ⟨S (add a x),wf_in (.inr (.inr (.inr
    ⟨x,p,rfl,lt_succ.mpr (le_add_left _ _),(extend t e x).1⟩)))⟩

theorem Formed.and (l : Formed k p) (r : Formed k q) : Formed k (andS p q) :=
  (l.imp r.neg).neg

theorem Formed.ex (d : Formed k p) (x : M) : Formed k (exS x p) := (d.neg.all x).neg

theorem of_neg (d : Formed k (negS p)) : Formed k p := by
  obtain ⟨a,t⟩ := d
  refine ⟨a,?_⟩
  have e := wf_out t
  simp [WF,IsAtom,equal,member,negS,impS,allS,LTF.H.pack,Internal.pair_eq,num_inj] at e; exact e

theorem of_imp (d : Formed k (impS p q)) : Formed k p ∧ Formed k q := by
  obtain ⟨a,t⟩ := d
  have e := wf_out t
  have g : Row k 0 [p,a] ∧ Row k 0 [q,a] := by
    simp [WF,IsAtom,equal,member,negS,impS,allS,LTF.H.pack,Internal.pair_eq,num_inj,and_assoc] at e; exact e
  exact ⟨⟨a,g.1⟩,⟨a,g.2⟩⟩

theorem of_all (d : Formed k (allS x p)) : Formed k p := by
  obtain ⟨a,t⟩ := d
  have e := wf_out t
  have g : lt x a ∧ Row k 0 [p,a] := by
    simp [WF,IsAtom,equal,member,negS,impS,allS,LTF.H.pack,Internal.pair_eq,num_inj,and_assoc] at e; exact e
  exact ⟨a,g.2⟩

theorem of_sentence {j : Kind} (d : Formed k (sentence j p)) : Formed k p :=
  (of_imp (of_neg (of_neg (of_all (of_neg d))))).1

end
end F1PA.ZF
