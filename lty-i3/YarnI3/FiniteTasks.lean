import YarnI3.Names
import YarnI3.Growth

/-! Every finite list of witness requirements is simultaneously realizable,
even for requests sharing inputs. Solve a task of maximal height last. -/
namespace YarnI3
open YarnI3.Dyadic Scene
noncomputable section
set_option maxHeartbeats 2200000
variable {H : Periods} {P : Domain H}

namespace Task

def requirements (l : List (Task P)) := Constraint.all (l.map condition)

theorem spec {n} (o : Instance (Names P) n) (l : List (Task P)) :
    o.Has (requirements l) ↔ ∀ t ∈ l, o.Has t.condition := by
  rw [requirements,Constraint.all_spec]
  constructor
  · exact fun h t m => h _ (List.mem_map.mpr ⟨t,m,rfl⟩)
  intro h a m
  obtain ⟨t,k,rfl⟩ := List.mem_map.mp m
  exact h t k


variable (F : Scene H → Prop)

def demand (l : List (Task P)) := (Constraint.flag (Names P) F).both (requirements l)

theorem demand_spec {n} (o : Instance (Names P) n) (l : List (Task P)) :
    o.Has (demand F l) ↔ F o.W ∧ ∀ t ∈ l, o.Has t.condition := by
  rw [demand,o.both,spec]
  exact and_congr ⟨fun h => h.2,fun h => ⟨Nat.zero_le _,h⟩⟩ Iff.rfl

theorem put_last (t : Task P) (l : List (Task P))
    (low : ∀ u ∈ l, u.height ≤ t.height)
    (diff : ∀ u ∈ l, u ≠ t) (a : (demand F l).Large) :
    (demand F (t::l)).Large := by
  intro n
  have q := t.B.dense t.inputs _ a n
  obtain ⟨W,i,C,⟨x,y⟩,h,r,d,b,⟨g,w⟩,old,add⟩ := q
  change max (demand F l).rank t.B.result.rank ≤ W.h at r
  let before : Instance (Names P) n := ⟨W,i,C,x,h,d,b,g⟩
  let after : Instance (Names P) n := ⟨W,i,C,t.replace x y,h,d,b,t.valid g w⟩
  obtain ⟨ambient,had⟩ := (demand_spec F before l).mp ⟨by change (demand F l).rank ≤ W.h; omega,old⟩
  apply (Constraint.at_iff _).mpr
  refine ⟨after,(demand_spec F after _).mpr ⟨ambient,?_⟩⟩
  intro u m
  rcases List.mem_cons.mp m with rfl|m
  · refine ⟨show u.B.result.rank ≤ W.h by omega,?_⟩
    change (u.B.result.side W).holds i n C (u.replace x y ∘ u.args,u.replace x y ∘ u.out)
    have p : u.replace x y ∘ u.args = x ∘ u.args :=
      funext (u.stays x y (v := u) (Nat.le_refl _))
    have k : u.replace x y ∘ u.out = y := funext (u.replaced x y)
    rw [p,k]
    exact add
  have p : t.replace x y ∘ u.args = x ∘ u.args := funext (t.stays x y (low u m))
  have k : t.replace x y ∘ u.out = x ∘ u.out := funext (t.disjoint x y (diff u m))
  refine ⟨(had _ m).1,?_⟩
  change (u.B.result.side W).holds i n C (t.replace x y ∘ u.args,t.replace x y ∘ u.out)
  rw [p,k]
  exact (had _ m).2

theorem largest (l : List (Task P)) (h : l ≠ []) :
    ∃ t ∈ l, ∀ u ∈ l, u.height ≤ t.height := by
  induction l with
  | nil => exact (h rfl).elim
  | cons x l ih =>
    by_cases e : l = []
    · subst l
      exact ⟨x,by simp,by simp⟩
    obtain ⟨t,a,k⟩ := ih e
    rcases Nat.le_total x.height t.height with b|b
    · exact ⟨t,List.mem_cons_of_mem _ a,fun u m => (List.mem_cons.mp m).elim
        (fun r => r.symm ▸ b) (fun p => k u p)⟩
    exact ⟨x,List.mem_cons_self,fun u m => (List.mem_cons.mp m).elim
      (fun r => Nat.le_of_eq (congrArg height r)) (fun p => Nat.le_trans (k u p) b)⟩

theorem finite_flag (openFlag : (Constraint.flag (Names P) F).Large)
    (l : List (Task P)) : (demand F l).Large := by
  classical
  suffices ∀ n, ∀ z : List (Task P), z.length = n → (demand F z).Large from this _ l rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z len
    by_cases e : z = []
    · subst z
      intro k
      obtain ⟨o,q⟩ := (Constraint.at_iff _).mp (openFlag k)
      exact (Constraint.at_iff _).mpr ⟨o,(demand_spec F o []).mpr ⟨q.2,by simp⟩⟩
    obtain ⟨t,hit,top⟩ := largest z e
    let l' := z.filter (fun u => decide (u ≠ t))
    have sm : l'.length < n := by
      rw [← len]
      apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
      intro eq
      have g := (List.length_filter_eq_length_iff ..).mp eq t hit
      simp at g
    have low (u) (b : u ∈ l') := top u (List.mem_filter.mp b).1
    have diff (u) (b : u ∈ l') := of_decide_eq_true (List.mem_filter.mp b).2
    have h := put_last F t l' low diff (ih _ sm _ rfl)
    intro k
    obtain ⟨o,q⟩ := (Constraint.at_iff _).mp (h k)
    apply (Constraint.at_iff _).mpr
    obtain ⟨h₀,h₁⟩ := (demand_spec F o (t::l')).mp q
    refine ⟨o,(demand_spec F o z).mpr ⟨h₀,?_⟩⟩
    intro u m
    apply h₁ u
    by_cases v : u = t
    · exact List.mem_cons.mpr (.inl v)
    exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨m,decide_eq_true v⟩))

theorem finite (p : P.Populated) (wf : WellFounded (yarn H).lt)
    (s : Universal.Supply H) (l : List (Task P)) : (requirements l).Large := by
  have h := finite_flag (P := P) (fun _ => True) (Constraint.large_truth p.family wf s) l
  intro k
  obtain ⟨o,q⟩ := (Constraint.at_iff _).mp (h k)
  exact (Constraint.at_iff _).mpr ⟨o,((o.both _ _).mp q).2⟩

end Task
end
end YarnI3
