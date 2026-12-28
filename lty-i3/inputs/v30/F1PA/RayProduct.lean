import F1PA.RayContext
/-! Application of two row *numbers*, with the last number
representing the residue zero. No extensional identification. -/
namespace F1PA.Machine.Ray
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
variable {M : Type} [Ops M] {a b c d e f g h i j k l m o p q s t u v w x y z : M} {n : Nat}

open F1PA.Reading (dp_change)
variable [IsPA M]
open Classical

def star (d a b : M) : M :=
  if h : Valid d a ∧ Valid d b then
    Classical.choose (look_total h.1.1 h.1.2 h.2.1 h.2.2)
  else d

theorem lookup (va : Valid d a) (vb : Valid d b) : Look d a b (star d a b) := by
  rw [star,dite_eq_left ⟨va,vb⟩]
  exact (Classical.choose_spec (look_total va.1 va.2 vb.1 vb.2)).1

theorem legal (va : Valid d a) (vb : Valid d b) : Valid d (star d a b) :=
  (lookup va vb).bounds

theorem Graph.star {F G : Env M n → M} (d : M) (f : Graph F) (g : Graph G) :
    Graph (fun e => Ray.star d (F e) (G e)) := by
  apply Graph.op (R:=Ray.star d) f g
  intro k x y z a b c
  apply dp_change (P:=fun e => Look d (x e) (y e) (z e) ∨
    (¬(Valid d (x e) ∧ Valid d (y e))) ∧ d = z e)
  · exact dp_or (app₁ prov_def (dt_tag4 0 (dt_const _) a b c))
      (dp_and (dp_not (dp_and (dp_valid (dt_const _) a) (dp_valid (dt_const _) b)))
        (dp_eq (dt_const _) c))
  intro e
  constructor
  · rintro (h|⟨h,q⟩)
    · exact (lookup h.left h.right).unique h
    rw [Ray.star,dite_eq_right h,q]
  intro eq
  by_cases h : Valid d (x e) ∧ Valid d (y e)
  · exact .inl (eq ▸ lookup h.1 h.2)
  rw [Ray.star,dite_eq_right h] at eq
  exact .inr ⟨h,eq⟩

theorem one (h : Valid d a) (lt : lt a d) : star d a (num 1) = S a :=
  (lookup h (Valid.one h.pos)).unique (look_one h.1 lt)

theorem top (h : Valid d a) : star d d a = a :=
  (lookup (Valid.top h.pos) h).unique (look_top h)

theorem to_top (L : Last d) (h : Valid d a) : star d a d = d :=
  (lookup h (Valid.top h.pos)).unique (L _ h)

theorem grow (h : Valid d a) (k : Valid d b) (l : lt a d) : lt a (star d a b) :=
  (lookup h k).grow l

theorem recurrence (L : Last d) (va : Valid d a) (vb : Valid d b) :
    star d a (star d b (num 1)) = star d (star d a b) (star d a (num 1)) := by
  have nxt {a : M} (h : Valid d a) : Next d a (star d a (num 1)) := by
    rcases h.2 with l|l
    · exact .inl ⟨l,one h l⟩
    subst a
    exact .inr ⟨rfl,top (Valid.one h.1)⟩
  exact (lookup va (legal vb (Valid.one va.pos))).unique
    (cyclic L (nxt va) (nxt vb) (lookup va vb)
      (lookup (legal va vb) (legal va (Valid.one va.pos))))

theorem stepR (L : Last d) (va : Valid d a) (vb : Valid d b) (l : lt b d) :
    star d a (S b) = star d (star d a b) (star d a (num 1)) := by
  have h := recurrence L va vb
  rwa [one vb l] at h

def Dist (d a b c : M) := star d a (star d b c) = star d (star d a b) (star d a c)

theorem dp_dist {F G H : Env M n → M} (d : M) (u : Graph F) (v : Graph G) (w : Graph H) :
    DP (fun e => Dist d (F e) (G e) (H e)) :=
  (Graph.star d u (Graph.star d v w)).eq
    (Graph.star d (Graph.star d u v) (Graph.star d u w))

end
end F1PA.Machine.Ray

