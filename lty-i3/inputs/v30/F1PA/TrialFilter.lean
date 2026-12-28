import F1PA.TrialReadback
/-! A property of realizations persists if it holds above a single
selected stage at some minimum height. This gives a proper filter,
even when the ambient model is nonstandard. -/
namespace F1PA.Reading.Transport
open LTF.A.Model F1PA.Reading.Matrix
open LTF.A.Model.Sequence (Prov tag)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e f g h i j k l m n p q r s t u v w x y z : M}
variable {D : Diagram M} {A : Agenda M} {T : Trials M} {H : A.Feasible T}


def Persists (H : A.Feasible T) (P : M → Prop) :=
  ∃ i c n, (A.process T H).Stage i c ∧ ∀ w, T.large w n → T.meets w c → P w

namespace Persists
variable {P Q : M → Prop}

theorem pure (p : ∀ w, P w) : Persists H P :=
  ⟨_,_,num 0,(A.process T H).initial_stage,fun w _ _ => p w⟩

theorem sat (p : Agenda.chosen H x) : Persists H (fun w => T.satisfies w x) := by
  obtain ⟨i,c,h,y⟩ := p
  exact ⟨i,c,num 0,h,fun _ _ m => m _ y⟩

theorem high (n : M) : Persists H (fun w => T.large w n) :=
  ⟨_,_,n,(A.process T H).initial_stage,fun _ j _ => j⟩

theorem get (e : Persists H P) : ∃ w, P w := by
  obtain ⟨i,c,n,h,v⟩ := e
  obtain ⟨w,l,t⟩ := (show T.viable c from (A.process T H).viable_at h) n
  exact ⟨w,v _ l t⟩

theorem map (e : Persists H P) (r : ∀ w, P w → Q w) : Persists H Q := by
  obtain ⟨i,c,n,h,v⟩ := e
  exact ⟨i,c,n,h,fun w l t => r w (v w l t)⟩

theorem both (e : Persists H P) (j : Persists H Q) : Persists H (fun w => P w ∧ Q w) := by
  obtain ⟨i,c,n,h,v⟩ := e
  obtain ⟨k,d,m,t,u⟩ := j
  obtain ⟨a,b,q,x,y⟩ := (A.process T H).joins h t
  exact ⟨a,b,add n m,q,fun w l o =>
    ⟨v w (T.smaller _ _ _ (le_add_right ..) l) (T.restrict o x),
     u w (T.smaller _ _ _ (le_add_left ..) l) (T.restrict o y)⟩⟩

end Persists

def Initial (h a b : M) := ∀ j, lt j h → Store.read b j = Store.read a j

omit [IsPA M] in
theorem Initial.refl (h a : M) : Initial h a a := fun _ _ => rfl
omit [IsPA M] in
theorem Initial.trans (e : Initial h a b) (p : Initial h b c) : Initial h a c :=
  fun _ l => (p _ l).trans (e _ l)
theorem Initial.set (e : Initial h a b) (i x : M) (k : le h i) :
    Initial h a (Store.write b i x) := by
  intro j t
  have w := lt_of_lt_of_le t k
  exact (Store.keep _ _ _ _ (by rintro rfl; exact lt_irrefl _ w)).trans (e _ t)

def Loaded (h s : M) := ∀ i, lt i h → ∃ x, Gets s i x

theorem Loaded.push (l : Loaded h s) (x : M) : Loaded (S h) (pair x s) := by
  intro i g
  rcases zero_or_succ i with rfl|⟨i,rfl⟩
  · exact ⟨x,gets_first ..⟩
  obtain ⟨v,p⟩ := l i (lt_of_lt_of_le (lt_succ_self _) (lt_succ.mp g))
  exact ⟨_,gets_next _ p⟩

def Defined (h p : M) := ∀ s, Loaded h s → Verdict p s (Holds p s)
def Total (h t : M) := ∀ s, Loaded h s → ∃ v, Term t s v

theorem verdict_self {P : Prop} (k : Verdict p s P) : Verdict p s (Holds p s) :=
  k.change k.exact.symm

end
end F1PA.Reading.Transport

