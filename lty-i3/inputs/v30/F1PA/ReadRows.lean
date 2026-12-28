import F1PA.ReadZF

namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence (Prov Read Seen Good)
open LTF.B.FromTape.Source
noncomputable section
set_option maxHeartbeats 1100000
variable {M X : Type} [Ops M] {p q a b c h i j x y z m : M} {k : Kind}

namespace Interpretation
open F1PA.ZF (Row step syntaxRow derive refs body)
variable (V : Interpretation M X)

/-- The arithmetic induction invariant uses six cases. The last case
only asserts truth of a single formula on admissible assignments. -/
def CheckRow (k : Kind) (r : M) :=
  (∃ p h, r = LTF.H.pack 0 [p,h] ∧ Row k 0 [p,h] ∧ V.Below p h) ∨
  (∃ p i, r = LTF.H.pack 1 [p,i] ∧ V.Independent p i) ∨
  (∃ p i j q, r = LTF.H.pack 2 [p,i,j,q] ∧ V.Subst p i j q) ∨
  (∃ p h q, r = LTF.H.pack 3 [p,h,q] ∧ (V.TrueAtAll p → V.TrueAtAll q)) ∨
  (∃ m i p, r = LTF.H.pack 4 [m,i,p] ∧ V.Names m i p) ∨
  (∃ p, r = LTF.H.pack 5 [p] ∧ V.TrueAtAll p)

variable [IsPA M]
set_option linter.unusedSectionVars false
local macro "unpack_row" : tactic =>
  `(tactic| (intro d; simpa [CheckRow,LTF.H.pack,Internal.pair_eq,num_inj,and_assoc] using d))

theorem row0 : V.CheckRow k (LTF.H.pack 0 [p,h]) → Row k 0 [p,h] ∧ V.Below p h := by unpack_row
theorem row1 : V.CheckRow k (LTF.H.pack 1 [p,i]) → V.Independent p i := by unpack_row
theorem row2 : V.CheckRow k (LTF.H.pack 2 [p,i,j,q]) → V.Subst p i j q := by unpack_row
theorem row3 : V.CheckRow k (LTF.H.pack 3 [p,h,q]) → (V.TrueAtAll p → V.TrueAtAll q) := by unpack_row
theorem row4 : V.CheckRow k (LTF.H.pack 4 [m,i,p]) → V.Names m i p := by unpack_row
theorem row5 : V.CheckRow k (LTF.H.pack 5 [p]) → V.TrueAtAll p := by unpack_row

theorem wf (d : WF (refs (V.CheckRow k)) p h) : Row k 0 [p,h] ∧ V.Below p h := by
  rcases d with ⟨x,y,r,u,v⟩ | ⟨a,rfl,t⟩ | ⟨a,b,rfl,t,s⟩ | ⟨x,a,rfl,l,t⟩
  · refine ⟨F1PA.ZF.wf_in (.inl ⟨x,y,r,u,v⟩),?_⟩
    intro i n
    exact V.atom_ind r (fun e => n (e ▸ u)) (fun e => n (e ▸ v))
  · obtain ⟨a1,a2⟩ := V.row0 t
    exact ⟨F1PA.ZF.wf_in (.inr (.inl ⟨_,rfl,a1⟩)),fun i n => V.neg_ind (a2 i n)⟩
  · obtain ⟨a1,a2⟩ := V.row0 t
    obtain ⟨b1,b2⟩ := V.row0 s
    exact ⟨F1PA.ZF.wf_in (.inr (.inr (.inl ⟨_,_,rfl,a1,b1⟩))),
      fun i n => V.imp_ind (a2 i n) (b2 i n)⟩
  · obtain ⟨a1,a2⟩ := V.row0 t
    exact ⟨F1PA.ZF.wf_in (.inr (.inr (.inr ⟨_,_,rfl,l,a1⟩))),
      fun i n => V.all_ind (.inr (a2 i n))⟩

theorem absent (d : Absent (refs (V.CheckRow k)) p i) : V.Independent p i := by
  rcases d with ⟨x,y,r,u,v⟩ | ⟨a,rfl,t⟩ | ⟨a,b,rfl,t,s⟩ | ⟨x,a,rfl,t⟩
  · exact V.atom_ind r u v
  · exact V.neg_ind (V.row1 t)
  · exact V.imp_ind (V.row1 t) (V.row1 s)
  · exact V.all_ind (t.imp id (fun g => V.row1 g))

theorem subst_rule (d : Replace (refs (V.CheckRow k)) p i j q) : V.Subst p i j q := by
  rcases d with ⟨g,rfl⟩ | ⟨u,v,w,z,a,b,c⟩ | ⟨a,b,rfl,rfl,t⟩ |
    ⟨a,b,c,d,rfl,rfl,t,s⟩ | ⟨x,a,b,rfl,rfl,e,f,t⟩
  · exact fun _ v => (V.row1 g _ v _).symm
  · intro s g
    rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [V.eqn g,V.eqn (V.update g _ _),change_var s a,change_var s b]
    · rw [V.elt g,V.elt (V.update g _ _),change_var s a,change_var s b]
  · intro s g
    rw [V.neg g,V.neg (V.update g _ _),V.row2 t _ g]
  · intro r g
    rw [V.imp g,V.imp (V.update g _ _),V.row2 t _ g,V.row2 s _ g]
  · exact V.all_sub e f (V.row2 t)

theorem names (d : Numeral (refs (V.CheckRow k)) m i p) : V.Names m i p := by
  obtain ⟨hi,t⟩ := d
  refine ⟨hi,?_⟩
  intro s g ni
  rcases t with ⟨rfl,rfl⟩|⟨a,j,b,rfl,ij,q,rfl⟩
  · apply (V.all g _ _).mpr
    intro u
    have gu := V.update g (num 2) u
    rw [V.neg gu,V.elt gu,here,away _ _ (diff hi),ni]
    exact V.zero _
  · obtain ⟨hj,nb⟩ := V.row4 q
    have ne : i ≠ j := by
      obtain ⟨u,hu,eu⟩ := lt_num_iff.mp hi
      obtain ⟨v,hv,ev⟩ := lt_num_iff.mp hj
      rw [eu,ev,← num_add,num_inj] at ij
      rw [eu,ev,Ne,num_inj]
      omega
    have gj := V.update g j (V.name a)
    refine (V.exists_ g _ _).mpr ⟨V.name a,(V.conj gj _ _).mpr
      ⟨nb _ gj (here ..),(V.all gj _ _).mpr ?_⟩⟩
    intro u
    have gu := V.update gj (num 2) u
    rw [V.equiv gu,V.elt gu,V.disj gu,V.elt gu,V.eqn gu,here,away _ _ (diff hi),
      away _ _ (diff hj),here,away _ _ ne,ni]
    exact V.succ _ _

theorem syntax_ok (d : syntaxRow (refs (V.CheckRow k)) a) : V.CheckRow k a := by
  rcases d with ⟨p,h,rfl,t⟩|⟨p,i,rfl,t⟩|⟨p,i,j,q,rfl,t⟩|⟨p,h,q,rfl,t⟩|⟨m,i,p,rfl,t⟩
  · exact .inl ⟨_,_,rfl,V.wf t⟩
  · exact .inr (.inl ⟨_,_,rfl,V.absent t⟩)
  · exact .inr (.inr (.inl ⟨_,_,_,_,rfl,V.subst_rule t⟩))
  · refine .inr (.inr (.inr (.inl ⟨p,h,q,rfl,?_⟩)))
    rcases t with ⟨_,rfl⟩|⟨j,b,_,s,rfl⟩
    · exact id
    · exact fun d => V.all_valid j (V.row3 s d)
  · exact .inr (.inr (.inr (.inr (.inl ⟨_,_,_,rfl,V.names t⟩))))

end Interpretation

end
end F1PA.Reading

