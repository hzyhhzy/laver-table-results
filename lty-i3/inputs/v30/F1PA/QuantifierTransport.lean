import F1PA.GuardTransport
/-! From named witnesses to actual bounded truth. For the other
polarity the refusal of the complementary query is required. -/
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


theorem total_quantifier (l : C.Out h u (S h) f H) (r : C.Correct (S h) v g H) :
    Defined h (node 11 u v) ∧ Defined h (node 12 u v) := by
  constructor <;> intro s t <;> obtain ⟨m,k⟩ := l.1 _ t
  · exact verdict_self (Verdict.all (two_def v s v s) k (fun i => r.1 _ (t.push i)))
  exact verdict_self (Verdict.ex (two_def v s v s) k (fun i => r.1 _ (t.push i)))

variable (U : C.Requests H)
include R U

theorem universal_matrix (l : C.Out h u (S h) f H) (r : C.Correct (S h) v g H)
    (d : Prov Tr.rules (tag 1 [S h,v,g])) :
    C.Correct h (node 11 u v)
      (ZCode.ex (S h) (ZCode.conj f (ZCode.all h (ZCode.imp (Tr.guardF h) g)))) H := by
  refine ⟨(total_quantifier l r).1,?_⟩
  intro a n
  obtain ⟨y,ny,o,e⟩ := l.2 a n
  have t := universal R o g
  by_cases j : ∀ x, C.numName x → D.edge x y → D.test g (bind a h y x)
  · obtain ⟨J⟩ := U h v g d a y n ny True
    have ok := J.uniform R ny (by
      intro x nx m
      apply (instantiate r n nx y).map
      exact fun w b s k => ⟨fun _ => trivial,fun _ => (b _ k).mpr (j _ nx m)⟩)
    apply (e.both ok).map
    rintro w ⟨q,z⟩ s k
    rw [(Verdict.all (two_def v s v s) (q s k) (fun i => r.1 _ (k.1.push i))).exact]
    exact ⟨fun _ => t.mpr j,fun _ i m => (z _ k _ m).mpr trivial⟩
  have c : ∃ x, C.numName x ∧ D.edge x y ∧ ¬D.test g (bind a h y x) := by
    apply Classical.byContradiction
    exact fun a => j fun x nx m => Classical.byContradiction fun b => a ⟨x,nx,m,b⟩
  obtain ⟨x,nx,m,b⟩ := c
  apply ((e.both (R.less _ _ nx ny)).both (instantiate r n nx y)).map
  rintro w ⟨⟨q,z⟩,p⟩ s k
  rw [(Verdict.all (two_def v s v s) (q s k) (fun i => r.1 _ (k.1.push i))).exact]
  exact ⟨fun h => (b ((p _ k).mp (h _ (z.mpr m)))).elim,fun h => (j (t.mp h)).elim⟩

theorem existential_matrix (l : C.Out h u (S h) f H) (r : C.Correct (S h) v g H)
    (d : Prov Tr.rules (tag 1 [S h,v,g])) :
    C.Correct h (node 12 u v)
      (ZCode.ex (S h) (ZCode.conj f (ZCode.ex h (ZCode.conj (Tr.guardF h) g)))) H := by
  refine ⟨(total_quantifier l r).2,?_⟩
  intro a n
  obtain ⟨y,ny,o,e⟩ := l.2 a n
  have t := existential R o g
  by_cases j : ∃ x, C.numName x ∧ D.edge x y ∧ D.test g (bind a h y x)
  · have l := t.mpr j
    obtain ⟨x,nx,m,b⟩ := j
    apply ((e.both (R.less _ _ nx ny)).both (instantiate r n nx y)).map
    rintro w ⟨⟨q,z⟩,p⟩ s k
    rw [(Verdict.ex (two_def v s v s) (q s k) (fun i => r.1 _ (k.1.push i))).exact]
    exact ⟨fun _ => l,fun _ => ⟨_,z.mpr m,(p _ k).mpr b⟩⟩
  obtain ⟨J⟩ := U h v g d a y n ny False
  have ok := J.uniform R ny (by
    intro x nx m
    apply (instantiate r n nx y).map
    exact fun w b s k => ⟨fun z => j ⟨x,nx,m,(b _ k).mp z⟩,False.elim⟩)
  apply (e.both ok).map
  rintro w ⟨q,z⟩ s k
  rw [(Verdict.ex (two_def v s v s) (q s k) (fun i => r.1 _ (k.1.push i))).exact]
  exact ⟨fun ⟨i,m,b⟩ => ((z _ k i m).mp b).elim,fun u => (j (t.mp u)).elim⟩

end Chart

end
end F1PA.Reading.Transport

