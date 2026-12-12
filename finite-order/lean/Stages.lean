import Reindex
import Enumeration

/-! Finite consistent stages and their extensions. The initial branch
    asserts the negation of the precise arithmetic Laver sentence. -/
set_option autoImplicit false
namespace ZOmega.Henkin
open FiniteTypes (Lev V VN Ren Ctx wk lift plug keepArg)
open FiniteTypes.Lev
variable {g h : Ctx} {k : Lev} {Γ Δ : Hyps g}

def Cons (Γ : Hyps g) := ¬ FiniteTypes.Refute (Γ.map compile)

theorem Cons.no (c : Cons Γ) : ¬ Refute Γ := fun d => c (includeProof d)
theorem Cons.cut (c : Cons Γ) (a : Form g) : Cons (a.neg::Γ) ∨ Cons (a::Γ) :=
  Classical.or_iff_not_imp_left.mpr fun u v =>
    c (.cut (compile a) v (Classical.byContradiction u))
theorem Cons.fresh (c : Cons Γ) {a : Form (k::g)} (ha : Form.ex k a ∈ Γ) :
    Cons (a::more k Γ) := by
  intro d
  rw [List.map_cons,compile_more] at d
  exact c (.fresh (a:=compile a) (inside ha) d)

structure Node where
  ctx : Ctx
  hyps : Hyps ctx
  ok : Cons hyps

def root : Node where
  ctx := []
  hyps := [LT.unbounded.neg]
  ok := FiniteTypes.FirstRow.not_derivable

def Witness (Γ : Hyps g) : Form g → Prop
  | .ex _ a => ∃ x, a.atV x ∈ Γ
  | _ => True
def Done (Γ : Hyps g) (a : Form g) :=
  a.neg ∈ Γ ∨ (a ∈ Γ ∧ Witness Γ a)

structure Link (A B : Node) where
  r : Ren A.ctx B.ctx
  keep : ∀ a, a ∈ A.hyps → a.ren r ∈ B.hyps

variable {A B C : Node}
def Link.id (A : Node) : Link A A where
  r x := x
  keep a m := by rw [Form.ident a _ (by intros;rfl)]; exact m

def Link.thenDo (u : Link A B) (v : Link B C) : Link A C where
  r x := v.r (u.r x)
  keep a m := by
    have h := v.keep _ (u.keep _ m)
    rw [Form.comp a _ _ (fun i => v.r (u.r i)) (by intros;rfl)] at h
    exact h

theorem Link.done (u : Link A B) {a : Form A.ctx} (d : Done A.hyps a) :
    Done B.hyps (a.ren u.r) := by
  rcases d with l|⟨p,w⟩
  · exact Or.inl (u.keep _ l)
  right
  refine ⟨u.keep _ p,?_⟩
  cases a with
  | ex i a =>
    obtain ⟨x,hx⟩ := w
    have h := u.keep _ hx
    rw [Form.vcomm] at h
    exact ⟨_,h⟩
  | ar | mem | neg | conj => trivial

theorem answer (A : Node) (a : Form A.ctx) :
    ∃ (B : Node) (u : Link A B), Done B.hyps (a.ren u.r) := by
  rcases A.ok.cut a with q|p
  · let B : Node := ⟨A.ctx,a.neg::A.hyps,q⟩
    let u : Link A B := ⟨fun x => x,fun f m => by
      rw [Form.ident f _ (by intros;rfl)];exact List.mem_cons_of_mem _ m⟩
    refine ⟨B,u,Or.inl ?_⟩
    rw [Form.ident _ _ (by intros;rfl)]
    exact List.mem_cons_self
  let B : Node := ⟨A.ctx,a::A.hyps,p⟩
  let u : Link A B := ⟨fun x => x,fun f m => by
    rw [Form.ident f _ (by intros;rfl)];exact List.mem_cons_of_mem _ m⟩
  cases a with
  | ex i b =>
    let C : Node := ⟨i::A.ctx,b::more i (Form.ex i b::A.hyps),p.fresh List.mem_cons_self⟩
    let v : Link A C := ⟨wk i,fun f m => List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨f,List.mem_cons_of_mem _ m,rfl⟩)⟩
    refine ⟨C,v,Or.inr ⟨List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨_,List.mem_cons_self,rfl⟩),?_⟩⟩
    change ∃ x, (b.ren (keepArg i i)).atV x ∈ _
    exact ⟨.z,by rw [Form.pop];exact List.mem_cons_self⟩
  | ar | mem | neg | conj =>
    refine ⟨B,u,Or.inr ⟨?_,by trivial⟩⟩
    rw [Form.ident _ _ (by intros;rfl)]
    exact List.mem_cons_self

theorem answerAll (A : Node) (F : Hyps A.ctx) :
    ∃ (B : Node) (u : Link A B), ∀ a, a ∈ F → Done B.hyps (a.ren u.r) := by
  induction F with
  | nil => exact ⟨A,Link.id A,fun _ i => nomatch i⟩
  | cons a l ih =>
    obtain ⟨B,u,j⟩ := ih
    obtain ⟨C,v,d⟩ := answer B (a.ren u.r)
    refine ⟨C,u.thenDo v,?_⟩
    intro b m
    rw [← Form.comp b u.r v.r (u.thenDo v).r (by intros;rfl)]
    rcases List.mem_cons.mp m with rfl|e
    · exact d
    exact v.done (j b e)

noncomputable def grow (i : Nat) (A : Node) :=
  Classical.choose (answerAll A (Enum.forms A.ctx i))
noncomputable def hop (i : Nat) (A : Node) : Link A (grow i A) :=
  Classical.choose (Classical.choose_spec (answerAll A (Enum.forms A.ctx i)))
theorem processed (i : Nat) (A : Node) (a : Form A.ctx) (m : a ∈ Enum.forms A.ctx i) :
    Done (grow i A).hyps (a.ren (hop i A).r) :=
  Classical.choose_spec (Classical.choose_spec (answerAll A (Enum.forms A.ctx i))) a m

noncomputable def seq : Nat → Node
  | 0 => root
  | i+1 => grow i (seq i)
noncomputable abbrev CtxAt (i : Nat) := (seq i).ctx
noncomputable abbrev Assertions (i : Nat) := (seq i).hyps

noncomputable def chain (i : Nat) : (j : Nat) → i ≤ j → Link (seq i) (seq j)
  | 0, h => by
    have eq : i = 0 := by omega
    exact eq ▸ Link.id (seq i)
  | j+1, h =>
    if l : i ≤ j then (chain i j l).thenDo (hop j (seq j)) else by
      have eq : i = j+1 := by omega
      exact eq ▸ Link.id (seq i)

variable {i j l : Nat}
noncomputable def emb (h : i ≤ j) : Ren (CtxAt i) (CtxAt j) := (chain i j h).r

theorem diag (h : i ≤ i) (x : V (CtxAt i) k) : emb h x = x := by
  cases i with
  | zero => simp only [emb,chain,Link.id]
  | succ i => simp only [emb,chain,dif_neg (Nat.not_succ_le_self i),Link.id]

theorem up (e : i ≤ j) (x : V (CtxAt i) k) :
    emb (Nat.le.step e) x = (hop j (seq j)).r (emb e x) := by
  simp only [emb,chain,dif_pos e,Link.thenDo]

theorem joint (a : i ≤ j) (b : j ≤ l) (x : V (CtxAt i) k) :
    emb b (emb a x) = emb (Nat.le_trans a b) x := by
  induction b with
  | refl => exact diag ..
  | step b ih => rw [up b,ih,up (Nat.le_trans a b)]

theorem done (a : Form (CtxAt i)) : ∃ j, ∃ e : i ≤ j, Done (Assertions j) (a.ren (emb e)) := by
  obtain ⟨d,f⟩ := Enum.covers a
  let j := i+d
  have e : i ≤ j := by unfold j;omega
  have h := processed j (seq j) _ (f (emb e) j (by unfold j;omega))
  rw [Form.comp a (emb e) (hop j (seq j)).r (emb (Nat.le.step e)) (fun _ => (up e _).symm)] at h
  exact ⟨j+1,_,h⟩
end ZOmega.Henkin
