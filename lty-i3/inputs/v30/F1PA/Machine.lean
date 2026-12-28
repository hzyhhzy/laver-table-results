import F1PA.SchemeLine

namespace F1PA.Machine
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open LTF.Transfer.Tapes (Finitary Supported fixed atom witness either both close monotone)
noncomputable section
set_option maxHeartbeats 1600000
variable {M : Type} [Ops M] {d i b a c y t z j u v w f q l : M} {n : Nat}

/-! The operational rules of F₁ in an arbitrary PA model. All operands,
table entries, state indices and tape positions belong to M. -/
def size (i : M) := pow (num 2) i
def checkLook (H : M → Prop) (d a b c : M) :=
  lt (num 0) a ∧ lt a (S d) ∧ lt (num 0) b ∧ lt b (S d) ∧
  lt (num 0) c ∧ lt c (S d) ∧
  ((a = d ∧ c = b) ∨ (lt a d ∧ ((b = num 1 ∧ c = S a) ∨
    (∃ y t, lt (num 0) y ∧ b = S y ∧ H (tag 0 [d,a,y,t]) ∧ H (tag 0 [d,t,S a,c])))))
def checkPower (H : M → Prop) (d i a : M) :=
  (i = num 0 ∧ a = num 1) ∨
  (∃ j t, i = S j ∧ H (tag 1 [d,j,t]) ∧ H (tag 0 [d,num 1,t,a]))
def checkQuery (H : M → Prop) (i b z c : M) :=
  lt b (S z) ∧ ∃ a, H (tag 1 [size z,i,a]) ∧ H (tag 0 [size z,a,size b,c])
def checkSkip (H : M → Prop) (i b z : M) :=
  z = b ∨ (∃ t, z = S t ∧ H (tag 3 [i,b,t]) ∧ H (tag 2 [i,b,t,size t]))
def checkStop (H : M → Prop) (i b : M) :=
  b = num 0 ∨ (lt (num 0) b ∧ ∃ z c y,
    H (tag 3 [i,b,z]) ∧ H (tag 2 [i,b,z,c]) ∧ lt c (size z) ∧
    z = add y (num 2) ∧ H (tag 4 [S i,y]))
def step (H : M → Prop) (r : M) :=
  (∃ d a b c, r = tag 0 [d,a,b,c] ∧ checkLook H d a b c) ∨
  (∃ d i a, r = tag 1 [d,i,a] ∧ checkPower H d i a) ∨
  (∃ i b z c, r = tag 2 [i,b,z,c] ∧ checkQuery H i b z c) ∨
  (∃ i b z, r = tag 3 [i,b,z] ∧ checkSkip H i b z) ∨
  (∃ i b, r = tag 4 [i,b] ∧ checkStop H i b)

theorem finite : Finitary (step (M:=M)) := by
  intro r
  unfold step checkLook checkPower checkQuery checkSkip checkStop
  repeat' first | apply fixed | apply atom | apply either | apply both | (apply witness; intro)

section
open LaverReflection (slot N someF tape row₄ row₃ row₂ two three four)
theorem stable_n (i : Nat) : Stable n (N i) := ⟨fun _ _ _ => rfl⟩
theorem stable_power {a b : LaverReflection.T} (ha : Stable n a) (hb : Stable n b) :
    Stable n (LaverReflection.power a b) := by
  constructor
  intro A o m le e x
  rw [v_power,v_power,ha.keep le,hb.keep le]

local macro "operand_ok" : tactic =>
  `(tactic| solve
    | repeat' first
      | exact Nat.lt_succ_self _
      | apply Nat.lt_succ_of_lt
      | apply stable_slot
      | apply stable_n
      | apply stable_power
      | apply stable_inc
      | apply st_more
      | exact st_nil
      | assumption)
theorem read_step (ρ : Fin n → M) (B l r i c : M) :
    E (stack ρ B l c i r)
      (f1Rule (prior (slot n) (slot (n+2)) (slot (n+3))) (slot (n+4))) ↔
    step (Seen B c i) r := by
  rw [f1Rule,e_or,e_or,e_or,e_or,step]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))
  all_goals
    simp (disch := operand_ok) only [stack,lookRule,powerRule,queryRule,skipRule,haltRule,
      row₄,row₃,row₂,two,three,four,List.map,v_tag,e_some,e_and,e_or,e_eq,e_lt,e_prior,
      v_top,v_old,v_inc,v_num,v_plus,v_power]
    exact Iff.rfl

theorem eq_prov (e : Fin n → M) {t : LaverReflection.T} (stable : Stable n t) :
    E e (someF fun d => tape f1Rule d t) ↔ Prov step (V e t) := by
  rw [e_tape e stable]
  simp only [read_step]
  constructor
  · rintro ⟨d,b,l,c,_,hb,hc,last,rows⟩
    exact ⟨b,l,c,⟨hb,hc,rows⟩,last⟩
  · rintro ⟨b,l,c,⟨hb,hc,rows⟩,last⟩
    exact ⟨pair b (pair l c),b,l,c,rfl,hb,hc,last,rows⟩

theorem prov_def : Definable (Prov (step (M:=M))) := by
  let P := (someF fun d => tape f1Rule d (slot 0)) 1
  have e : (fun ρ : Fin 1 → M => Prov step (ρ 0)) = (fun ρ => sat ρ P) :=
    funext fun ρ => propext (eq_prov ρ (stable_slot (by decide : 0 < 1))).symm
  unfold Definable; rw [e]
  exact Cutoff.dp_sat P (fun ρ : Fin 1 → M => ρ) (fun i => dt_var i)
end

def Look (d a b c : M) := Prov step (tag 0 [d,a,b,c])
def Power (d i a : M) := Prov step (tag 1 [d,i,a])
def Query (i b z c : M) := Prov step (tag 2 [i,b,z,c])
def Skip (i b z : M) := Prov step (tag 3 [i,b,z])
def Stops (i b : M) := Prov step (tag 4 [i,b])

theorem start (b : M) : sat (Internal.push Internal.empty b) Halt ↔ Stops (num 0) b := by
  exact eq_prov _ (t := LaverReflection.tag 4 [LaverReflection.N 0,LaverReflection.slot 0])
    (stable_tag 4 (st_more ⟨fun _ _ _ => rfl⟩ (st_more (stable_slot (by decide : 0 < 1)) st_nil)))

theorem total : sat (Internal.empty (M:=M)) Tot ↔ ∀ b : M, Stops (num 0) b :=
  forall_congr' start

variable [IsPA M]

/-- A trace is the least definable class of records closed under the
five rules. This proof also works for nonstandard tape lengths. -/
theorem trace_induction {Q : M → Prop} (defQ : Definable Q)
    (advance : ∀ r, step (fun v => Prov step v ∧ Q v) r → Q r)
    {r : M} (h : Prov step r) : Q r := by
  obtain ⟨B,l,c,g,i,hi,_,d⟩ := h
  let P := fun j => lt j l → ∀ t, Read B c j t → Prov step t ∧ Q t
  have dp : Definable P := by
    unfold Definable P
    apply dp_imp
    · exact dp_lt (dt_var 0) (dt_const l)
    apply dp_all
    exact dp_imp (app₂ (LTF.H.digit_def B c) (dt_var 1) (dt_var 0))
      (dp_and (app₁ prov_def (dt_var 0)) (app₁ defQ (dt_var 0)))
  suffices P i from (this hi _ d).2
  apply strong_induction_on i dp
  intro j ih hj t ht
  obtain ⟨u,hu,s⟩ := g.2.2 j hj
  rw [ht.unique hu]
  have pre : ∀ v, Seen B c j v → Prov step v ∧ Q v := by
    rintro v ⟨w,hw,rw'⟩
    exact ih w hw (lt_trans hw hj) v rw'
  exact ⟨LTF.Transfer.Tapes.close finite (monotone finite (fun _ v => (pre _ v).1) _ s),
    advance _ (monotone finite pre _ s)⟩

theorem unfold_record {r : M} (h : Prov step r) : step (Prov step) r := by
  obtain ⟨B,l,c,g,i,hi,_,d⟩ := h
  obtain ⟨u,hu,st⟩ := g.2.2 i hi
  rw [d.unique hu]
  refine monotone finite ?_ _ st
  rintro a ⟨j,hj,rj⟩
  let P := fun v => lt v l → ∀ t, Read B c v t → Prov step t
  have dp : Definable P := by
    unfold Definable P
    apply dp_imp
    · exact dp_lt (dt_var 0) (dt_const l)
    apply dp_all
    exact dp_imp (app₂ (LTF.H.digit_def B c) (dt_var 1) (dt_var 0))
      (app₁ prov_def (dt_var 0))
  suffices P j from this (lt_trans hj hi) _ rj
  apply strong_induction_on j dp
  intro v ih hv t ht
  obtain ⟨w,hw,sw⟩ := g.2.2 v hv
  rw [ht.unique hw]
  apply LTF.Transfer.Tapes.close finite
  refine monotone finite ?_ _ sw
  rintro z ⟨b,hb,rb⟩
  exact ih b hb (lt_trans hb hv) z rb

end
end F1PA.Machine

