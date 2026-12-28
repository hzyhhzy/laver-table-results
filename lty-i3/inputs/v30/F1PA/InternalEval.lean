import F1PA.Model

/-! Exact expansion of the challenge evaluator, in an arbitrary model of PA.
Only rule labels are standard naturals. All tape parameters are in M. -/
namespace F1PA.Internal
open LTF.A.Model
noncomputable section
variable {M : Type} [Ops M]

def z : M := node 1 (num 0) (num 0)
def suc (x : M) := node 2 x (num 0)
def bit (v : M) (p : Prop) := (v = num 0 ∨ v = num 1) ∧ (v = num 1 ↔ p)
abbrev Seen (M : Type) := Nat → List M → Prop

def dropAt (H : Seen M) (a i s : M) := (i = num 0 ∧ a = s) ∨
  ∃ x b j, a = pair x b ∧ i = S j ∧ H 0 [b,j,s]
def termAt (H : Seen M) (a t v : M) :=
  (∃ i, t = node 0 i (num 0) ∧ ∃ s, H 0 [a,i,pair v s]) ∨
  (t = z ∧ v = num 0) ∨
  (∃ x u, t = suc x ∧ H 1 [a,x,u] ∧ v = S u) ∨
  (∃ x y u w, H 1 [a,x,u] ∧ H 1 [a,y,w] ∧
    ((t = node 3 x y ∧ v = add u w) ∨ (t = node 4 x y ∧ v = mul u w) ∨
      (t = node 5 x y ∧ v = pow u w)))

def matrixAt (H : Seen M) (a p v : M) :=
  (p = node 10 (num 0) (num 0) ∧ v = num 0) ∨
  (∃ x y u w,
    (H 1 [a,x,u] ∧ H 1 [a,y,w] ∧
     ((p = node 6 x y ∧ bit v (u = w)) ∨ (p = node 7 x y ∧ bit v (lt u w)))) ∨
    (H 2 [a,x,u] ∧ H 2 [a,y,w] ∧
     ((p = node 8 x y ∧ bit v (u = num 1 → w = num 1)) ∨
      (p = node 9 x y ∧ bit v (u = num 1 ∧ w = num 1))))) ∨
  (∃ t q l, H 1 [a,t,l] ∧
    (∀ i, lt i l → H 2 [pair i a,q,num 1] ∨ H 2 [pair i a,q,num 0]) ∧
    ((p = node 11 t q ∧ bit v (∀ i, lt i l → H 2 [pair i a,q,num 1])) ∨
     (p = node 12 t q ∧ bit v (∃ i, lt i l ∧ H 2 [pair i a,q,num 1]))))

def finalAt (H : Seen M) (b a : M) :=
  ∃ k p s, b = pair k p ∧ H 0 [s,k,a] ∧ H 2 [s,p,num 1]

def rule (H : Seen M) (r : M) :=
  (∃ a i s, r = tag 0 [a,i,s] ∧ dropAt H a i s) ∨
  (∃ a t v, r = tag 1 [a,t,v] ∧ termAt H a t v) ∨
  (∃ a p v, r = tag 2 [a,p,v] ∧ matrixAt H a p v) ∨
  (∃ b a, r = tag 3 [b,a] ∧ finalAt H b a)

def past (B c i : M) : Seen M := fun k xs => ∃ j, lt j i ∧ Sequence.Read B c j (tag k xs)
def Good (B c l : M) :=
  ∀ i, lt i l → ∃ r, Sequence.Read B c i r ∧ rule (past B c i) r

def ctx (b a d B l c i r : M) : Env M 8 :=
  push (push (push (push (push (push (values b a) d) B) l) c) i) r

section
open LaverReflection
def prior : Prior := fun k xs => someLt (slot 6) fun j =>
    digit (slot 3) (slot 5) j (LaverReflection.tag k xs)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable (b a d B l c i r : M)

theorem step_ok : sat (ctx b a d B l c i r) (evalRule prior (slot 7) 8) ↔ rule (past B c i) r := by
  simp only [evalRule,dropRule,termEval,boundedEval,bitValue,lookup,prior,
    LaverReflection.node,zeroCode,succCode,row₂,row₃,two,three,four,someLt,someF,everyLt,each,
    iffF,arr,eqn,both,less,sat_iff,sat_and,sat_ex,sat_or,sat,LaverReflection.tag,
    List.foldr,cons,digit,N,inc,plus,power,times,val]
  exact Iff.rfl

theorem unpack : sat (values b a) Eval →
    ∃ B c l, Good B c l ∧ past B c l 3 [b,a] := by
  intro h
  have e : ∃ d B l c, d = pair B (pair l c) ∧ lt (num 1) B ∧ lt c (pow B l) ∧
      (∃ i, lt i l ∧ S i = l ∧ Sequence.Read B c i (Internal.tag 3 [b,a])) ∧
      ∀ i, lt i l → ∃ r, lt r B ∧ Sequence.Read B c i r ∧
        sat (ctx b a d B l c i r) (evalRule prior (slot 7) 8) := by
    simp only [Eval,LaverReflection.trace,tape,two,three,someLt,everyLt,someF,each,eqn,both,
      less,arr,sat_and,sat_ex,sat,LaverReflection.tag,List.foldr,cons,digit,N,inc,plus,power,times,val] at h
    exact h
  obtain ⟨_,B,l,c,_,_,_,⟨i,p,_,q⟩,t⟩ := e
  refine ⟨B,c,l,?_,i,p,q⟩
  intro j hj
  obtain ⟨r,_,w,u⟩ := t j hj
  exact ⟨r,w,(step_ok ..).mp u⟩
end
end
end F1PA.Internal
