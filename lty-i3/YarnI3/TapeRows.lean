import YarnI3.TapeLogic

/-! Simultaneous invariant for numerical proof rows. Auxiliary syntactic rows give capture avoidance and scope bounds for the decoded tree. -/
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

namespace Hilbert
open LTF.B.ZFHelpers
open scoped LTF.HUGE.Finite
variable {a b c d : Fm} {x y i j : Nat}

open LTF.B.FromTape.Source
open LTF.HUGE.Rows (row justZF refs plain TheoremAt)
open LTF.A.Model.Sequence (Read Good Seen)
open Plain (parse_all parse_imp parse_member parse_equal parse_neg)
local notation "dec" => Plain.parse
variable {P : Nat → Prop} {n p q h u v : Nat}

def Record (n : Nat) : Prop :=
  match unNode n with
  | some (0,[p,h]) => span (dec p) ≤ h ∧ (dec p).code = p
  | some (1,[p,x]) => (dec p).free x = false
  | some (2,[p,x,y,q]) => (dec p).safe x y = true ∧ (dec p).sub x y = dec q
  | some (3,[p,_,q]) => Der (dec p) → Der (dec q)
  | some (5,[p]) => (dec p).code = p ∧ Der (dec p)
  | _ => True

theorem wf_record : Record (LTF.H.pack 0 [p,h]) ↔ span (dec p) ≤ h ∧ (dec p).code = p := by
  change Record (node 0 [p,h]) ↔ _
  rw [Record,unNode_node]
  exact Iff.rfl

theorem absent_record : Record (LTF.H.pack 1 [p,x]) ↔ (dec p).free x = false := by
  change Record (node 1 [p,x]) ↔ _
  rw [Record,unNode_node]
  exact Iff.rfl

theorem replace_record : Record (LTF.H.pack 2 [p,x,y,q]) ↔
    (dec p).safe x y = true ∧ (dec p).sub x y = dec q := by
  change Record (node 2 [p,x,y,q]) ↔ _
  rw [Record,unNode_node]
  exact Iff.rfl

theorem closed_record : Record (LTF.H.pack 3 [p,h,q]) ↔ (Der (dec p) → Der (dec q)) := by
  change Record (node 3 [p,h,q]) ↔ _
  rw [Record,unNode_node]
  exact Iff.rfl

theorem theorem_record : Record (LTF.H.pack 5 [p]) ↔ (dec p).code = p ∧ Der (dec p) := by
  change Record (node 5 [p]) ↔ _
  rw [Record,unNode_node]
  exact Iff.rfl

theorem wf_read (ih : ∀ i, P i → Record i) (w : WF (refs P) p h) :
    span (dec p) ≤ h ∧ (dec p).code = p := by
  rcases w with ⟨i,j,a,g,k⟩|⟨a,rfl,e⟩|⟨a,b,rfl,e,f⟩|⟨i,a,rfl,l,e⟩
  · change i < h at g
    change j < h at k
    rcases a with rfl|rfl <;> simp only [parse_equal,parse_member] <;>
      exact ⟨by simp only [span]; omega,rfl⟩
  · rw [parse_neg,span]
    obtain ⟨l,d⟩ := wf_record.mp (ih _ e)
    exact ⟨l,(congrArg negS d : negS (dec a).code = negS a)⟩
  · rw [parse_imp,span]
    obtain ⟨l,d⟩ := wf_record.mp (ih _ e)
    obtain ⟨k,j⟩ := wf_record.mp (ih _ f)
    exact ⟨Nat.max_le.mpr ⟨l,k⟩,congrArg₂ impS d j⟩
  rw [parse_all,span]
  obtain ⟨t,d⟩ := wf_record.mp (ih _ e)
  exact ⟨Nat.max_le.mpr ⟨l,t⟩,congrArg (allS i) d⟩

theorem absent_read (ih : ∀ i, P i → Record i) (w : Absent (refs P) p x) :
    (dec p).free x = false := by
  rcases w with ⟨i,j,a,g,k⟩|⟨a,rfl,e⟩|⟨a,b,rfl,e,f⟩|⟨i,a,rfl,e⟩
  · rcases a with rfl|rfl <;> simp [parse_equal,parse_member,free,Ne.symm g,Ne.symm k]
  · rw [parse_neg,free]
    exact absent_record.mp (ih _ e)
  · rw [parse_imp,free,absent_record.mp (ih _ e),absent_record.mp (ih _ f)]
    rfl
  rw [parse_all,free]
  rcases e with rfl|z
  · simp
  rw [absent_record.mp (ih _ z),Bool.and_false]

theorem change_read (e : Change x y i u) : (if i = x then y else i) = u := by
  rcases e with ⟨rfl,rfl⟩|⟨t,rfl⟩ <;> simp_all

theorem replace_read (ih : ∀ i, P i → Record i) (w : Replace (refs P) p x y q) :
    (dec p).safe x y = true ∧ (dec p).sub x y = dec q := by
  rcases w with ⟨t,rfl⟩|⟨i,j,u,v,e,f,h⟩|⟨a,b,rfl,rfl,m⟩|
    ⟨a,b,c,d,rfl,rfl,m,n⟩|⟨i,a,b,rfl,rfl,h,g,m⟩
  · have k := absent_record.mp (ih _ t)
    exact ⟨safe_not_free k y,sub_not_free k y⟩
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [parse_equal,parse_member,safe,sub,change_read e,change_read f]
  · obtain ⟨l,r⟩ := replace_record.mp (ih _ m)
    simp [parse_neg,safe,sub,l,r]
  · obtain ⟨l,r⟩ := replace_record.mp (ih _ m)
    obtain ⟨j,k⟩ := replace_record.mp (ih _ n)
    simp [parse_imp,safe,sub,l,r,j,k]
  obtain ⟨s,r⟩ := replace_record.mp (ih _ m)
  simp [parse_all,safe,sub,h,g,s,r]

theorem syntax_read (ih : ∀ i, P i → Record i)
    (w : F1PA.ZF.syntaxRow (refs P) n) : Record n := by
  rcases w with ⟨p,h,rfl,e⟩|⟨p,x,rfl,e⟩|⟨p,x,y,q,rfl,e⟩|⟨p,h,q,rfl,e⟩|⟨m,x,p,rfl,_⟩
  · exact wf_record.mpr (wf_read ih e)
  · exact absent_record.mpr (absent_read ih e)
  · exact replace_record.mpr (replace_read ih e)
  · apply closed_record.mpr
    intro a
    rcases e with ⟨_,rfl⟩|⟨i,b,_,g,rfl⟩
    · exact a
    rw [parse_all]
    exact (closed_record.mp (ih _ g) a).gen _
  change Record (node 4 [m,x,p])
  rw [Record,unNode_node]
  trivial

end Hilbert

end
end YarnI3
