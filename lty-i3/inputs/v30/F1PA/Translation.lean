import F1PA.SetCodes

/-! Characterization of the exact translation tape. Each instruction
reads at most two earlier rows. -/
namespace F1PA.Tr
open LTF.A.Model LTF.A.Model.Sequence
open LaverReflection (addZ mulZ powZ)
noncomputable section
variable {M : Type} [Ops M]

def bin (z g l rhs : M) :=
  ZCode.ex (S z) (ZCode.ex (S (S z)) (ZCode.conj g (ZCode.conj l rhs)))
def atom (h g l rhs : M) :=
  ZCode.ex h (ZCode.ex (S h) (ZCode.conj g (ZCode.conj l rhs)))
def guardF (h : M) := ZCode.conj (ZCode.guardNat h) (ZCode.mem h (S h))
def valRow (H : M → Prop) (r : M) :=
  ∃ h t z f, r = tag 0 [h,t,z,f] ∧ ¬ lt z h ∧
    ((∃ i j, t = node 0 i (num 0) ∧ S (add i j) = h ∧ f = ZCode.eq z j) ∨
     (t = Internal.z ∧ f = ZCode.empty z) ∨
     (∃ u g, t = Internal.suc u ∧ H (tag 0 [h,u,S z,g]) ∧
       f = ZCode.ex (S z) (ZCode.conj g (ZCode.succ z))) ∨
     (∃ u v g l,
       H (tag 0 [h,u,S z,g]) ∧ H (tag 0 [h,v,S (S z),l]) ∧
       ((t = node 3 u v ∧ f = bin z g l (ZCode.op addZ z)) ∨
        (t = node 4 u v ∧ f = bin z g l (ZCode.op mulZ z)) ∨
        (t = node 5 u v ∧ f = bin z g l (ZCode.op powZ z)))))

def matRow (H : M → Prop) (r : M) :=
  ∃ h p f, r = tag 1 [h,p,f] ∧
    ((p = node 10 (num 0) (num 0) ∧ f = ZCode.neg (ZCode.all h (ZCode.eq h h))) ∨
     (∃ u v g l,
       (H (tag 0 [h,u,h,g]) ∧ H (tag 0 [h,v,S h,l]) ∧
          ((p = node 6 u v ∧ f = atom h g l (ZCode.eq h (S h))) ∨
           (p = node 7 u v ∧ f = atom h g l (ZCode.mem h (S h))))) ∨
       (H (tag 1 [h,u,g]) ∧ H (tag 1 [h,v,l]) ∧
          ((p = node 8 u v ∧ f = ZCode.imp g l) ∨
           (p = node 9 u v ∧ f = ZCode.conj g l))) ∨
       (H (tag 0 [h,u,S h,g]) ∧ H (tag 1 [S h,v,l]) ∧
          ((p = node 11 u v ∧
            f = ZCode.ex (S h) (ZCode.conj g (ZCode.all h (ZCode.imp (guardF h) l)))) ∨
           (p = node 12 u v ∧
            f = ZCode.ex (S h) (ZCode.conj g (ZCode.ex h (ZCode.conj (guardF h) l))))))))

def blkRow (H : M → Prop) (r : M) :=
  ∃ h b f, r = tag 2 [h,b,f] ∧ ∃ k p, b = pair k p ∧
    ((k = num 0 ∧ H (tag 1 [h,p,f])) ∨ (∃ j g,
      k = S j ∧ H (tag 2 [S h,pair j p,g]) ∧ f = ZCode.ex h (ZCode.conj (ZCode.isNat h) g)))

def rules (H : M → Prop) (r : M) := valRow H r ∨ matRow H r ∨ blkRow H r

theorem mono : Monotone (rules (M := M)) := by
  intro P Q step r w
  rcases w with a|a|a
  · obtain ⟨h,t,z,f,hr,hz,c⟩ := a
    refine .inl ⟨h,t,z,f,hr,hz,?_⟩
    rcases c with v|e|⟨u,g,b,d,l⟩|⟨u,v,g,l,x,y,k⟩
    · exact .inl v
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl ⟨u,g,b,step _ d,l⟩))
    · exact .inr (.inr (.inr ⟨u,v,g,l,step _ x,step _ y,k⟩))
  · obtain ⟨h,p,f,hr,c⟩ := a
    refine .inr (.inl ⟨h,p,f,hr,?_⟩)
    rcases c with b|⟨u,v,g,l,k⟩
    · exact .inl b
    refine .inr ⟨u,v,g,l,?_⟩
    rcases k with ⟨x,y,k⟩|⟨x,y,k⟩|⟨x,y,k⟩
    · exact .inl ⟨step _ x,step _ y,k⟩
    · exact .inr (.inl ⟨step _ x,step _ y,k⟩)
    · exact .inr (.inr ⟨step _ x,step _ y,k⟩)
  · obtain ⟨h,b,f,hr,k,p,hb,t⟩ := a
    refine .inr (.inr ⟨h,b,f,hr,k,p,hb,?_⟩)
    rcases t with ⟨x,y⟩|⟨j,g,x,y,z⟩
    · exact .inl ⟨x,step _ y⟩
    · exact .inr ⟨j,g,x,step _ y,z⟩

section
open LaverReflection (translationRule valueRule matrixRule someF two three four row₂ row₃ row₄
  zeroCode succCode tape)
open ZCode (v_eq v_mem v_neg v_imp v_all v_and v_ex v_empty v_succ v_nat v_guard v_add v_mul v_pow)
open scoped LTF.A.Model.Sequence
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n : Nat}

theorem row (e : Fin n → M) (b l c i r : M) :
    E (stack e b l c i r)
      (translationRule (Sequence.prior (LaverReflection.slot n) (LaverReflection.slot (n+2))
        (LaverReflection.slot (n+3))) (LaverReflection.slot (n+4))) ↔
    rules (Seen b c i) r := by
  rw [translationRule,e_or,e_or,rules]
  refine or_congr ?_ (or_congr ?_ ?_)
  all_goals
    simp (disch := level_ok) only [stack,valueRule,matrixRule,row₃,row₄,two,three,four,
      zeroCode,succCode,List.map,v_tag,e_some,e_and,e_or,e_eq,e_lt,e_not,e_prior,
      v_top,v_old,v_node,v_inc,v_cons,v_num,v_plus,v_eq,v_mem,v_neg,v_imp,v_all,v_and,v_ex,
      v_empty,v_succ,v_nat,v_guard,v_add,v_mul,v_pow]
    exact Iff.rfl

def records (t : LaverReflection.T) := someF fun d => tape translationRule d t

theorem eq_prov (e : Fin n → M) {t : LaverReflection.T} (ht : Stable n t) :
    E e (records t) ↔ Prov rules (V e t) := by
  rw [records,e_tape e ht]
  simp only [row]
  constructor
  · rintro ⟨d,b,l,c,_,hb,hc,last,rows⟩
    exact ⟨b,l,c,⟨hb,hc,rows⟩,last⟩
  · rintro ⟨b,l,c,⟨hb,hc,rows⟩,last⟩
    exact ⟨pair b (pair l c),b,l,c,rfl,hb,hc,last,rows⟩

theorem prov_def : Definable (Prov (rules (M := M))) := by
  have h := Cutoff.dp_sat (records (LaverReflection.slot 0) 1)
    (fun e : Fin 1 → M => e) (fun i => dt_var i)
  have e : (fun ρ : Fin 1 → M => sat ρ (records (LaverReflection.slot 0) 1)) =
      (fun ρ => Prov rules (ρ 0)) :=
    funext fun ρ => propext (eq_prov ρ (stable_slot (by decide : 0 < 1)))
  unfold Definable; rw [← e]; exact h

theorem translate_iff (p q : M) :
    sat (Internal.values p q) Translation ↔ Prov rules (tag 2 [num 0,p,q]) := by
  have h : Stable 2 (LaverReflection.tag 2
      [LaverReflection.N 0,LaverReflection.slot 0,LaverReflection.slot 1]) := by
    apply stable_tag
    refine st_more ⟨fun _ _ _ => rfl⟩ (st_more (stable_slot (by decide))
      (st_more (stable_slot (by decide)) st_nil))
  exact eq_prov (Internal.values p q) h
end
end
end F1PA.Tr
