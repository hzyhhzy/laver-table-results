import F1PA.MachineStep

namespace F1PA.Machine
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open LTF.Transfer.Tapes (Finitary Supported fixed atom witness either both close monotone)
noncomputable section
set_option maxHeartbeats 1600000
variable {M : Type} [Ops M] {d i b a c y t z j u v w f q l : M} {n : Nat}

open LaverReflection (F T each someF both eqn less arr no plus N inc power tag slot tape)
open Laver.Arith (PA Form)

def has (t : T) : F := fun n =>
  ((someF fun d => tape f1Rule d (slot 0)) 1).sub (fun _ => t n)
theorem e_has (e : Fin n → M) (t : T) :
    E e (has t) ↔ Prov step (V e t) := by
  unfold E has
  rw [sat_sub]
  exact eq_prov (fun _ => val e (t _)) (stable_slot (by decide : 0 < 1))

def test (i b z c : T) := has (tag 2 [i,b,z,c])
def stop (i b : T) := has (tag 4 [i,b])
def firstAt (i b z : T) :=
  both (both (less b (inc z)) (each fun t =>
    arr (less b (inc t)) (arr (less t z) (test i b t (power (N 2) t)))))
    (someF fun c => both (test i b z c) (less c (power (N 2) z)))

def transition : Form 0 := (each fun i => each fun b => each fun y =>
  arr (less (N 0) b) (arr (firstAt i b (plus y (N 2)))
    (LaverReflection.iffF (stop i b) (stop (inc i) y)))) 0

def deterministic : Form 0 := (each fun i => each fun b => each fun z => each fun c => each fun w =>
  arr (test i b z c) (arr (test i b z w) (eqn c w))) 0

/-- The exact first use of totality in §3.2, in the lookup convention
1,...,d where d represents the zero residue. -/
def nonzero : Form 0 := (each fun b => arr (less (N 0) b) (someF fun z => someF fun c =>
  both (less b (inc z)) (both
    (has (tag 0 [power (N 2) z,N 1,power (N 2) b,c])) (less c (power (N 2) z))))) 0

theorem e_iff (e : Fin n → M) (p q : F) :
    E e (LaverReflection.iffF p q) ↔ (E e p ↔ E e q) := sat_iff ..

local macro "read_program" : tactic =>
  `(tactic| simp (disch := decide) only [e_each,e_some,e_imp,e_iff,e_and,e_lt,e_eq,
    firstAt,test,stop,e_has,v_tag,List.map,v_power,v_top,v_old,v_num,v_inc,v_plus])

theorem transition_pa : PA transition := by
  apply completeness
  intro A _ _
  change E (Internal.empty (M:=A)) (each fun i => each fun b => each fun y =>
    arr (less (N 0) b) (arr (firstAt i b (plus y (N 2)))
      (LaverReflection.iffF (stop i b) (stop (inc i) y))))
  read_program
  intro i b y hb s
  have h : First i b (add y (num 2)) :=
    ⟨⟨lt_succ.mp s.1.1,fun _ l e => s.1.2 _ (lt_succ.mpr l) e⟩,s.2⟩
  exact run_step hb h

theorem deterministic_pa : PA deterministic := by
  apply completeness
  intro A _ _
  change E (Internal.empty (M:=A)) (each fun i => each fun b => each fun z => each fun c => each fun w =>
    arr (test i b z c) (arr (test i b z w) (eqn c w)))
  read_program
  exact fun _ _ _ _ _ h q => Query.unique h q

theorem nonzero_pa : PA (Tot.imp nonzero) := by
  apply completeness
  intro A _ _ t
  change E (Internal.empty (M:=A)) (each fun b => arr (less (N 0) b) (someF fun z => someF fun c =>
    both (less b (inc z)) (both
      (has (tag 0 [power (N 2) z,N 1,power (N 2) b,c])) (less c (power (N 2) z)))))
  read_program
  intro b p
  obtain ⟨z,c,l,q,h⟩ := unbounded t b p
  exact ⟨z,c,lt_succ.mpr l,q,h⟩

end
end F1PA.Machine

