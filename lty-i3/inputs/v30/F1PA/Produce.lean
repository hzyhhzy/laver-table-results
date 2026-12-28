import F1PA.Translation

/-! Simultaneous generation of a legal arithmetic instance and its ZF
translation. Every bound of induction on a numeral belongs to M. -/
namespace F1PA.Tr
open Laver.Arith (Term Form Proof PA)
open LTF.A.Model
open LTF.A.Model.Sequence (tag Prov emit emitOne emitTwo)
open F1PA.Internal (Written number fillTerm fill filled named)
noncomputable section
variable {M : Type} [Ops M] {n h : Nat} {x u v a b t : M}

def Expr (a u : M) := ∀ z, ¬ lt z a → ∃ f, Prov rules (tag 0 [a,u,z,f])
def Formula (a p : M) := ∃ f, Prov rules (tag 1 [a,p,f])
def Numeral (u : M) := ∀ a, Expr a u

theorem numeral_def : Definable (Numeral (M := M)) := by
  unfold Definable Numeral Expr
  apply dp_all; apply dp_all; apply dp_imp
  · exact dp_not (dp_lt (dt_var 0) (dt_var 1))
  · apply dp_ex
    exact app₁ prov_def (Internal.dt_tag4 0 (dt_var 2) (dt_var 3) (dt_var 1) (dt_var 0))

variable [IsPA M]
theorem up (hz : ¬ lt b a) : ¬ lt (S b) a :=
  not_lt_of_le (le_trans (le_of_not_lt hz) (le_of_lt (lt_succ_self b)))

theorem zero : Numeral (Internal.z : M) := by
  intro h z hz
  refine ⟨ZCode.empty z,emit mono ?_⟩
  exact .inl ⟨_,_,_,_,rfl,hz,.inr (.inl ⟨rfl,rfl⟩)⟩

theorem succ (e : Numeral u) : Numeral (Internal.suc u) := by
  intro h z hz
  obtain ⟨g,d⟩ := e h _ (up hz)
  refine ⟨ZCode.ex (S z) (ZCode.conj g (ZCode.succ z)),emitOne mono d ?_⟩
  exact .inl ⟨_,_,_,_,rfl,hz,.inr (.inr (.inl ⟨u,g,rfl,rfl,rfl⟩))⟩

/-- The same representation can be used in the two different tapes. -/
theorem synchronized (x : M) : ∃ u, Written x u ∧ Numeral u := by
  apply induction_on (P := fun x => ∃ u, Written x u ∧ Numeral u) x
  · unfold Definable
    apply dp_ex
    exact dp_and (app₂ Internal.written_def (dt_var 1) (dt_var 0)) (app₁ numeral_def (dt_var 0))
  · exact ⟨_,Internal.written_zero,zero⟩
  · rintro _ ⟨u,h,t⟩; exact ⟨_,h.next,succ t⟩

theorem literal (k : Nat) : Numeral (number k : M) := by
  induction k with
  | zero => exact zero
  | succ _ ih => exact succ ih

theorem variable_slot (i : Nat) (hi : i < h) :
    Expr (num h : M) (node 0 (num i) (num 0)) := by
  intro z hz
  let j := h - (i+1)
  refine ⟨ZCode.eq z (num j),emit mono ?_⟩
  refine .inl ⟨_,_,_,_,rfl,hz,.inl ⟨_,_,rfl,?_,rfl⟩⟩
  rw [← num_add,← numeral,show i+j+1=h by unfold j; omega]

theorem binary_expr (du : Expr a u) (dv : Expr a v) {k : Nat}
    (hk : k = 3 ∨ k = 4 ∨ k = 5) : Expr a (node k u v) := by
  intro z hz
  obtain ⟨g,d⟩ := du _ (up hz)
  obtain ⟨l,e⟩ := dv _ (up (up hz))
  rcases hk with rfl|rfl|rfl
  · refine ⟨bin z g l (ZCode.op LaverReflection.addZ z),emitTwo mono d e ?_⟩
    exact .inl ⟨_,_,_,_,rfl,hz,.inr (.inr (.inr
      ⟨u,v,g,l,.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩))⟩
  · refine ⟨bin z g l (ZCode.op LaverReflection.mulZ z),emitTwo mono d e ?_⟩
    exact .inl ⟨_,_,_,_,rfl,hz,.inr (.inr (.inr
      ⟨u,v,g,l,.inl rfl,.inr rfl,.inr (.inl ⟨rfl,rfl⟩)⟩))⟩
  · refine ⟨bin z g l (ZCode.op LaverReflection.powZ z),emitTwo mono d e ?_⟩
    exact .inl ⟨_,_,_,_,rfl,hz,.inr (.inr (.inr
      ⟨u,v,g,l,.inl rfl,.inr rfl,.inr (.inr ⟨rfl,rfl⟩)⟩))⟩

theorem term (g : Numeral u) (t : Term n) (h : Nat) :
    Expr (num h) (fillTerm u h t) := by
  induction t with
  | var k =>
    rw [fillTerm]
    split
    · exact variable_slot _ ‹_›
    · exact g _
  | num k => exact literal k _
  | add t r l s => exact binary_expr l s (.inl rfl)
  | mul t r l s => exact binary_expr l s (.inr (.inl rfl))
  | pow t r l s => exact binary_expr l s (.inr (.inr rfl))

theorem atomic (du : Expr a u) (dv : Expr a v) {k : Nat}
    (hk : k = 6 ∨ k = 7) : Formula a (node k u v) := by
  obtain ⟨g,d⟩ := du a (lt_irrefl _)
  obtain ⟨l,e⟩ := dv (S a) (up (lt_irrefl _))
  rcases hk with rfl|rfl
  · refine ⟨atom a g l (ZCode.eq a (S a)),emitTwo mono d e ?_⟩
    exact .inr (.inl ⟨_,_,_,rfl,.inr ⟨u,v,g,l,.inl ⟨.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩⟩⟩)
  · refine ⟨atom a g l (ZCode.mem a (S a)),emitTwo mono d e ?_⟩
    exact .inr (.inl ⟨_,_,_,rfl,.inr ⟨u,v,g,l,.inl ⟨.inl rfl,.inr rfl,.inr ⟨rfl,rfl⟩⟩⟩⟩)

theorem prop (du : Formula a u) (dv : Formula a v) {k : Nat}
    (hk : k = 8 ∨ k = 9) : Formula a (node k u v) := by
  obtain ⟨g,d⟩ := du
  obtain ⟨l,e⟩ := dv
  rcases hk with rfl|rfl
  · refine ⟨ZCode.imp g l,emitTwo mono d e ?_⟩
    exact .inr (.inl ⟨_,_,_,rfl,.inr ⟨u,v,g,l,
      .inr (.inl ⟨.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩)⟩⟩)
  · refine ⟨ZCode.conj g l,emitTwo mono d e ?_⟩
    exact .inr (.inl ⟨_,_,_,rfl,.inr ⟨u,v,g,l,
      .inr (.inl ⟨.inl rfl,.inr rfl,.inr ⟨rfl,rfl⟩⟩)⟩⟩)

theorem bot (a : M) : Formula a (node 10 (num 0) (num 0)) :=
  ⟨ZCode.neg (ZCode.all a (ZCode.eq a a)),
    emit mono (.inr (.inl ⟨_,_,_,rfl,.inl ⟨rfl,rfl⟩⟩))⟩

theorem quant (du : Expr a u) (dv : Formula (S a) v) {k : Nat}
    (hk : k = 11 ∨ k = 12) : Formula a (node k u v) := by
  obtain ⟨g,d⟩ := du (S a) (up (lt_irrefl _))
  obtain ⟨l,e⟩ := dv
  rcases hk with rfl|rfl
  · refine ⟨ZCode.ex (S a) (ZCode.conj g (ZCode.all a (ZCode.imp (guardF a) l))),
      emitTwo mono d e ?_⟩
    exact .inr (.inl ⟨_,_,_,rfl,.inr ⟨u,v,g,l,
      .inr (.inr ⟨.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩)⟩⟩)
  · refine ⟨ZCode.ex (S a) (ZCode.conj g (ZCode.ex a (ZCode.conj (guardF a) l))),
      emitTwo mono d e ?_⟩
    exact .inr (.inl ⟨_,_,_,rfl,.inr ⟨u,v,g,l,
      .inr (.inr ⟨.inl rfl,.inr rfl,.inr ⟨rfl,rfl⟩⟩)⟩⟩)

theorem matrix (g : Numeral u) (p : Matrix n) (h : Nat) :
    Formula (num h) (fill u h p) := by
  induction p generalizing h with
  | eq t r => exact atomic (term g t h) (term g r h) (.inl rfl)
  | lt t r => exact atomic (term g t h) (term g r h) (.inr rfl)
  | both _ _ a b => exact prop (a h) (b h) (.inr rfl)
  | either _ _ a b => exact prop (prop (a h) (bot _) (.inl rfl)) (b h) (.inl rfl)
  | some t p a | every t p a =>
    have e := a (h+1)
    rw [numeral] at e
    first | exact quant (term g t h) e (.inr rfl) | exact quant (term g t h) e (.inl rfl)

theorem one_block (p : Matrix 2) (g : Numeral u) :
    ∃ q, sat (Internal.values (filled u p) q) Translation := by
  obtain ⟨f,d⟩ := matrix g p 1
  have a : Prov rules (tag 2 [num 1,pair (num 0) (fill u 1 p),f]) :=
    emitOne mono d (.inr (.inr ⟨_,_,_,rfl,_,_,rfl,.inl ⟨rfl,rfl⟩⟩))
  refine ⟨ZCode.ex (num 0) (ZCode.conj (ZCode.isNat (num 0)) f),(translate_iff ..).mpr ?_⟩
  refine emitOne mono a (.inr (.inr ⟨_,_,_,rfl,num 1,fill u 1 p,rfl,
      .inr ⟨num 0,f,numeral 0,?_,rfl⟩⟩))
  rw [← numeral]

theorem produce (p : Matrix 2) (x : M) :
    ∃ b q, sat (Internal.push (Internal.values (val Internal.empty (Matrix.quote1 p)) (named x)) b)
      Instance ∧ sat (Internal.values b q) Translation := by
  obtain ⟨u,w,n⟩ := synchronized x
  obtain ⟨q,g⟩ := one_block p n
  exact ⟨_,q,Internal.fill_instance p w,g⟩

end
end F1PA.Tr
