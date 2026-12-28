import YarnI3.Rapid

/-! Quantifiers and Booleans evaluated on the selected names. The
semantics of a command quantifies over every future slot. The reverse
implication uses an actual answer in the list of named witness tasks. -/
namespace YarnI3.Selection
open YarnI3.Dyadic Scene
noncomputable section
set_option maxHeartbeats 2300000
variable {H : Periods} {P : Domain H} {n m : Nat} (u : Selection P)
  (B : Request ((P.Vec n).prod (P.Vec m))) (v : Fin n → Name P)

def pairSees (y : Fin m → Name P) :=
  u.yes fun a => (B.test a.W).holds a.i a.U (a.values v,a.values y)

theorem answer : (∃ y, u.pairSees B v y) ∨ u.sees (Request.forbid B) v := by
  let D := Recipe.answer u.populated B
  have h := u.accepts D v
  let y : Fin m → Name P := Task.out ⟨D,v⟩
  have q : u.pairSees B v y ∨ u.sees (Request.forbid B) v :=
    u.iff_or.mp h
  exact q.imp_left fun g => ⟨_,g⟩

theorem forbid_iff : u.sees (Request.forbid B) v ↔ ¬ ∃ y, u.pairSees B v y := by
  constructor
  · rintro f ⟨y,t⟩
    obtain ⟨a,l,h,k⟩ := u.get (u.and (u.high (B.rank+1)) (u.and f t))
    have low := lower (a.o.block.1 0 (Nat.zero_le _)).column l
    exact Test.clash (B.test a.W) low (x := a.values v) (fun _ => a.valid _) h
      (y := a.values y) (fun _ => a.valid _) k
  exact (u.answer B v).resolve_left

variable (T : Request (P.Vec n))

theorem reject_iff : u.sees T.reject v ↔ ¬ u.sees T v := by
  constructor
  · intro t h
    obtain ⟨a,l,b,c⟩ := u.get (u.and (u.high (T.rank+1)) (u.and h t))
    exact (T.test a.W).conflict (lower (a.o.block.1 0 (Nat.zero_le _)).column l)
      (x := a.values v) (fun _ => a.valid _) b c
  intro no
  let Q := P.Vec 0
  have f := (u.forbid_iff (T.pull ((P.Vec n).first Q)) v).mpr (by rintro ⟨_,k⟩; exact no k)
  apply u.mono f
  intro a h j D V s
  exact h D V s (fun i => i.elim0) (fun i => i.elim0)

theorem both_iff (R : Request (P.Vec n)) :
    u.sees (T.both R) v ↔ u.sees T v ∧ u.sees R v := u.iff_and

theorem either_iff (R : Request (P.Vec n)) :
    u.sees (T.either R) v ↔ u.sees T v ∨ u.sees R v := u.iff_or

theorem exists_iff : u.sees (Request.forbid B).reject v ↔ ∃ y, u.pairSees B v y := by
  rw [u.reject_iff,u.forbid_iff,Classical.not_not]

theorem reindex (f : Fin m → Fin n) (R : Request (P.Vec m)) :
    u.sees (R.pull (P.reindex f)) v ↔ u.sees R (v ∘ f) := Iff.rfl

end
end YarnI3.Selection
