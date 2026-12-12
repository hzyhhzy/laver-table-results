import Limit

/-! Naming every numerical term in the countable model. -/
set_option autoImplicit false
namespace ZOmega.Henkin
open FiniteTypes (Lev V VN Ren Ctx wk lift plug keepArg)
open FiniteTypes.Lev
variable {i j l : Nat} {k : Lev}

theorem produces (a : Form (k::CtxAt i))
    (rule : ∀ Γ, Refute (a::more k Γ) → Refute Γ) : Yes (.ex k a) := by
  apply Classical.byContradiction
  intro f
  apply agrees (add ((inv _).mpr f) noneYes)
  apply rule
  apply Refute.useAt (a:=a.ren (keepArg k k)) .z (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [Form.pop]
  exact .clash a (by simp) (by simp)

theorem value_yes (t : Tm (CtxAt i)) : Yes (.ex n (value t)) :=
  produces _ (fun _ => Refute.eval t)
theorem concept (a : Form (k::CtxAt i)) : Yes (.ex (pwr k) (setDef a)) :=
  produces _ (fun _ => Refute.collect a)

theorem value_at (t : Tm (CtxAt i)) (h : i ≤ j) (x : VN (CtxAt j)) :
    inst (value t) h x = Form.ar (.eq (.v x) (t.ren (emb h))) := by
  change Form.ar (.eq (.v x)
    (((t.ren (wk n)).ren (lift n (emb h))).ren (plug x))) = _
  rw [Tm.comp _ _ _ (fun v => V.s (emb h v)) (by intros;rfl),
      Tm.comp _ _ _ (emb h) (by intros;rfl)]

def Names (t : Tm (CtxAt i)) (x : Carrier n) :=
  ∃ j, ∃ h : i ≤ j, ∃ v : VN (CtxAt j),
    token v = x ∧ NumEq (.v v) (t.ren (emb h))

theorem naming (t : Tm (CtxAt i)) : ∃ x, Names t x := by
  obtain ⟨j,h,v,f⟩ := (existsY _).mp (value_yes t)
  rw [value_at] at f
  exact ⟨token v,j,h,v,rfl,f⟩

noncomputable def val (t : Tm (CtxAt i)) : Carrier n := Classical.choose (naming t)
theorem named (t : Tm (CtxAt i)) : Names t (val t) := Classical.choose_spec (naming t)

theorem term_up (t : Tm (CtxAt i)) (h : i ≤ j) (u : j ≤ l) :
    (t.ren (emb h)).ren (emb u) = t.ren (emb (Nat.le_trans h u)) :=
  Tm.comp _ _ _ _ (fun x => joint h u x)

theorem Names.later {t : Tm (CtxAt i)} {v : VN (CtxAt j)}
    {h : i ≤ j} (a : NumEq (.v v) (t.ren (emb h))) (u : j ≤ l) :
    NumEq (.v (emb u v)) (t.ren (emb (Nat.le_trans h u))) := by
  rw [←term_up t h u]
  exact (NumEq.up u).mpr a

theorem Names.unique {t : Tm (CtxAt i)} {x y : Carrier n} (h : Names t x) (g : Names t y) :
    x = y := by
  obtain ⟨j,u,a,rfl,p⟩ := h
  obtain ⟨l,v,b,rfl,q⟩ := g
  have s := Nat.le_add_right j l
  have r := Nat.le_add_left l j
  rw [←token_up s a,←token_up r b]
  exact tokenEq.mpr ((Names.later p s).trans (Names.later q r).symm)

theorem val_up (t : Tm (CtxAt i)) (e : i ≤ j) : val (t.ren (emb e)) = val t := by
  obtain ⟨l,h,v,eq,a⟩ := named (t.ren (emb e))
  rw [term_up] at a
  exact Names.unique ⟨l,_,v,eq,a⟩ (named t)

theorem val_var (x : VN (CtxAt i)) : val (.v x) = token x := by
  apply (named _).unique
  exact ⟨i,Nat.le_refl _,x,rfl,by rw [Tm.ren,diag];exact NumEq.refl _⟩

theorem val_eq (t u : Tm (CtxAt i)) : val t = val u ↔ NumEq t u := by
  obtain ⟨j,p,a,ea,ha⟩ := named t
  obtain ⟨l,q,b,eb,hb⟩ := named u
  have s := Nat.le_add_right j l
  have r := Nat.le_add_left l j
  have ta := Names.later ha s
  have ub := Names.later hb r
  rw [←ea,←eb,←token_up s a,←token_up r b,tokenEq,←NumEq.up (Nat.le_trans p s)]
  change NumEq (.v (emb s a)) (.v (emb r b)) ↔ _
  exact ⟨fun h => ta.symm.trans (h.trans ub),fun h => ta.trans (h.trans ub.symm)⟩

noncomputable def zero : Carrier n := val (i:=0) .zero
theorem val_zero (i : Nat) : val (i:=i) .zero = zero :=
  val_up .zero (Nat.zero_le i)

theorem sucEx : ∃ S : Carrier n → Carrier n, ∀ i (x : VN (CtxAt i)),
    S (token x) = val (.succ (.v x)) := by
  obtain ⟨f,h⟩ := liftTwo (k:=n) (m:=n) (fun _ x _ => val (.succ (.v x)))
    (fun _ x y _ _ hx _ => (val_eq ..).mpr (NumEq.succ (t:=.v x) (u:=.v y) hx))
    (fun _ _ e x _ => val_up (.succ (.v x)) e)
  exact ⟨fun x => f x x,fun i x => h i x x⟩

noncomputable def suc := Classical.choose sucEx

theorem val_succ (t : Tm (CtxAt i)) : val t.succ = suc (val t) := by
  obtain ⟨j,h,v,e,q⟩ := named t
  rw [←e,show suc (token v) = _ from Classical.choose_spec sucEx j v,←val_up t.succ h]
  exact (val_eq ..).mpr q.symm.succ

theorem opEx (o : Op) : ∃ F : Carrier n → Carrier n → Carrier n,
    ∀ i (x y : VN (CtxAt i)), F (token x) (token y) = val (.bin o (.v x) (.v y)) :=
  liftTwo (fun _ x y => val (.bin o (.v x) (.v y)))
    (fun _ x y a b h e => (val_eq ..).mpr
      (NumEq.bin (t:=.v x) (t':=.v y) (u:=.v a) (u':=.v b) o h e))
    (fun _ _ e x y => val_up (.bin o (.v x) (.v y)) e)

noncomputable def op (o : Op) := Classical.choose (opEx o)

theorem val_bin (o : Op) (t u : Tm (CtxAt i)) : val (.bin o t u) = op o (val t) (val u) := by
  obtain ⟨j,p,a,ea,ha⟩ := named t
  obtain ⟨l,q,b,eb,hb⟩ := named u
  have s := Nat.le_add_right j l
  have r := Nat.le_add_left l j
  have ta := Names.later ha s
  have ub := Names.later hb r
  rw [←ea,←eb,←token_up s a,←token_up r b,
    show op o (token (emb s a)) (token (emb r b)) = _ from Classical.choose_spec (opEx o) _ _ _,
    ←val_up (.bin o t u) (Nat.le_trans p s)]
  exact (val_eq ..).mpr (NumEq.bin o ta.symm ub.symm)

theorem neq (t u : Tm (CtxAt i)) : Yes (.ar (.ne t u)) ↔ val t ≠ val u := by
  obtain ⟨e,h⟩ := actual (i:=i) [.ne t u,.eq t u]
  rw [h _ List.mem_cons_self,Ne,val_eq,NumEq,h (.eq t u) (by simp)]
  rfl

theorem less (t u : Tm (CtxAt i)) :
    Yes (.ar (.lt t u)) ↔ op .sub (val u) (val t) ≠ zero := by
  obtain ⟨e,h⟩ := actual (i:=i) [.lt t u,.eq (.bin .sub u t) .zero]
  rw [h _ List.mem_cons_self,←val_bin,←val_zero i,Ne,val_eq,NumEq,
    h (.eq (.bin .sub u t) .zero) (by simp)]
  change t.val e < u.val e ↔ ¬u.val e - t.val e = 0
  omega

end ZOmega.Henkin
