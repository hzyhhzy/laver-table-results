import F1PA.TermTransport
/-! All three binary rows use the same two temporary names. -/
namespace F1PA.Reading.Transport
open LTF.A.Model F1PA.Reading.Matrix
open LTF.A.Model.Sequence (Prov tag)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e f g h i j k l m n p q r s t u v w x y z : M}
variable {D : Diagram M} {A : Agenda M} {T : Trials M} {H : A.Feasible T}

namespace Chart
variable {C : Chart D} (R : C.Arithmetic H)


theorem bin_out {op : M → M → M} {code} {d : Nat}
    (law : C.Binary H op code)
    (kind : (d = 3 ∧ op = add) ∨ (d = 4 ∧ op = mul) ∨ (d = 5 ∧ op = pow))
    (k : le h z) (l : C.Out h u (S z) f H) (r : C.Out h v (S (S z)) g H) :
    C.Out h (node d u v) z (Tr.bin z f g (ZCode.op code z)) H := by
  have comb : ∀ s x y, Term u s x → Term v s y → Term (node d u v) s (op x y) := by
    intro s x y a b
    apply a.bin b
    rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr (.inl ⟨rfl,rfl⟩)
    exact .inr (.inr ⟨rfl,rfl⟩)
  constructor
  · intro s p
    obtain ⟨_,a⟩ := l.1 s p
    obtain ⟨_,b⟩ := r.1 s p
    exact ⟨_,comb _ _ _ a b⟩
  intro a j
  obtain ⟨x,nx,ex,vx⟩ := l.2 a j
  obtain ⟨y,ny,ey,vy⟩ := r.2 a j
  obtain ⟨m,nm,vm,p⟩ := law x y nx ny
  refine ⟨m,nm,?_,((vx.both vy).both vm).map ?_⟩
  · intro b i
    have e := fun X Y => init₂ i (i:=S z) (.inl (lt_of_le_of_lt k (lt_succ_self _))) X Y
    rw [Tr.bin,C.ex]
    constructor
    · rintro ⟨X,j⟩
      obtain ⟨Y,w⟩ := (C.ex ..).mp j
      obtain ⟨hx,t⟩ := (conj ..).mp w
      obtain ⟨hy,hz⟩ := (conj ..).mp t
      have d := (p _ z ((ex _ (e X Y)).mp hx) ((ey _ (e X Y)).mp hy)).mp hz
      rwa [before] at d
    intro w
    have X : D.same.r (Store.read (assign₂ b (S z) x y) (S z)) x := by
      rw [first]; exact D.same.refl _
    have Y : D.same.r (Store.read (assign₂ b (S z) x y) (S (S z))) y := by
      rw [second]; exact D.same.refl _
    refine ⟨x,(C.ex ..).mpr ⟨y,(conj ..).mpr ⟨(ex _ (e x y)).mpr X,
      (conj ..).mpr ⟨(ey _ (e x y)).mpr Y,(p _ z X Y).mpr ?_⟩⟩⟩⟩
    rwa [before]
  rintro w ⟨⟨s,t⟩,e⟩ a g
  rw [e]
  exact comb _ _ _ (s _ g) (t _ g)

include R in
theorem term (p : Tr.valRow (C.Rule H) r) : C.Rule H r := by
  obtain ⟨h,t,z,f,rfl,e,c⟩ := p
  refine .inl ⟨_,_,_,_,rfl,?_⟩
  have k := le_of_not_lt e
  rcases c with ⟨i,j,rfl,m,rfl⟩|⟨rfl,rfl⟩|⟨u,g,rfl,d,rfl⟩|⟨u,v,g,l,x,y,c⟩
  · exact variable_out m
  · exact zero_out R
  · exact succ_out R k (value_row d)
  have l := value_row x
  have r := value_row y
  rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact bin_out R.plus (.inl ⟨rfl,rfl⟩) k l r
  · exact bin_out R.times (.inr (.inl ⟨rfl,rfl⟩)) k l r
  exact bin_out R.power (.inr (.inr ⟨rfl,rfl⟩)) k l r

end Chart

end
end F1PA.Reading.Transport

