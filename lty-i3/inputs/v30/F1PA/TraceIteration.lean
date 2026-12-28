import F1PA.TraceSquare
/-! The defining formula for a left-associated power uses only its height,
level and generator. No choice of a family of algebras is encoded. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
variable {X M I J : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}

open LTF.A.Model (add mul lt_irrefl le_refl zero_le lt_succ lt_of_lt_of_le
 lt_of_le_of_lt le_of_lt lt_succ_self zero_lt_succ le_trans le_of_not_lt not_lt_of_le lt_trans)
variable [Ops M] {A : Presentation r w M}

open Machine (Look Power Valid size Last)
open LTF.A.Model (num_lt le_antisymm zero_lt_one lt_iff_add succ_le_of_lt add_comm
  add_right_cancel add_left_cancel add_assoc add_zero add_succ zero_add le_add_left
  le_add_right lt_add_of_pos_right lt_add_of_pos_left lt_trichotomy lt_asymm)
variable {D : Algebra r} {m n i d : M}

variable {θ δ η U V W R T' G H Y q o s t : X}

def Walk (r : X → X → Prop) (θ U g m y : X) :=
  RecGraph r (IdTrace r U) (fun a b => Compose r θ U a g b) m y

theorem Local.walk {Θ B G N Y : I → X} (θ : Var Γ Θ) (u : Var Γ B)
    (vg : Var Γ G) (vm : Var Γ N) (vy : Var Γ Y) :
    Local r Γ (fun e => Walk r (Θ e) (B e) (G e) (N e) (Y e)) := by
  unfold Walk RecGraph
  apply Local.ex; apply Local.ex; apply Local.ex
  apply Local.both (Local.succ vm.wk.wk.wk (Var.use (More.prev (More.prev More.this))))
  apply Local.both (Local.fn (Var.use (More.prev More.this)) (Var.use (More.prev (More.prev More.this))))
  apply Local.both (Local.empty (Var.top _))
  apply Local.both
  · apply Local.ex
    exact (Local.idTrace u.wk.wk.wk.wk (Var.top _)).both
      (Local.at_ (Var.use (More.prev (More.prev More.this))) (Var.use (More.prev More.this)) (Var.top _))
  apply Local.both (Local.at_ (Var.use (More.prev More.this)) vm.wk.wk.wk vy.wk.wk.wk)
  apply Local.all
  apply Local.imp (Local.mem (Var.top _) vm.wk.wk.wk.wk)
  apply Local.ex; apply Local.ex; apply Local.ex
  apply Local.both (Local.succ (Var.use (More.prev (More.prev (More.prev More.this))))
    (Var.use (More.prev (More.prev More.this))))
  apply Local.both (Local.at_ (Var.use (More.prev (More.prev (More.prev (More.prev (More.prev More.this))))))
    (Var.use (More.prev (More.prev (More.prev More.this)))) (Var.use (More.prev More.this)))
  apply Local.both (Local.at_ (Var.use (More.prev (More.prev (More.prev (More.prev (More.prev More.this))))))
    (Var.use (More.prev (More.prev More.this))) (Var.top _))
  exact Local.compose θ.wk.wk.wk.wk.wk.wk.wk u.wk.wk.wk.wk.wk.wk.wk
    (Var.use (More.prev More.this)) vg.wk.wk.wk.wk.wk.wk.wk (Var.top _)

theorem Local.memTrace {B F R : I → X} (b : Var Γ B) (f : Var Γ F) (t : Var Γ R) :
    Local r Γ (fun e => MemTrace r (B e) (F e) (R e)) := by
  unfold MemTrace TraceEntry
  apply Local.all
  apply Local.iff (Local.mem (Var.top _) t.wk)
  apply Local.ex
  apply Local.both (Local.mem (Var.top _) b.wk.wk)
  apply Local.ex
  apply Local.both (Local.mem (Var.top _) b.wk.wk.wk)
  apply Local.both (Local.op (Var.use (More.prev (More.prev More.this)))
    (Var.use (More.prev More.this)) (Var.top _))
  apply Local.ex
  exact (Local.at_ f.wk.wk.wk.wk (Var.use (More.prev (More.prev More.this))) (Var.top _)).both
    (Local.mem (Var.use (More.prev More.this)) (Var.top _))

theorem Walk.unique (Zf : PureZF r) (hw : Omega r w) (hn : NatSet r t)
    (lim : Limit r θ) (h : Level r θ U) (p : Walk r θ U g t x) (q : Walk r θ U g t y) :
    x = y := by
  obtain ⟨E,he⟩ := pair_space Zf U
  obtain ⟨S,hs⟩ := power_set Zf E
  have code {a : X} (u : Clean r U a) : r a S := by
    apply (hs _).mpr
    intro z m
    obtain ⟨b,c,bv,cv,o⟩ := u z m
    exact he _ _ _ bv cv o
  refine RecGraph.uniqueIn Zf hw hn (space:=S)
    (B:=IdTrace r U) (F:=fun a b => Compose r θ U a g b) ?_ ?_ p q
  · intro x y u v
    refine ⟨u.unique Zf v,code ?_⟩
    intro z m
    obtain ⟨a,b,ha,hb,op,_⟩ := (u _).mp m
    exact ⟨_,_,ha,hb,op⟩
  exact fun _ _ _ _ a b => ⟨a.unique Zf lim h b,code a.1⟩

structure OnLevel (D : Algebra r) (θ U : X) : Prop where
  lim : Limit r θ
  rank : Level r θ U
  id : IdTrace r U D.one
  law : ∀ {x y}, r x D.carrier → r y D.carrier → Compose r θ U x y (D.op x y)

namespace PowerSequence
variable (L : PowerSequence A D g)

theorem walk (B : OnLevel D θ U) (a : M) : Walk r θ U g (A.bar a) (L.val a) := by
  let P := fun i => ∃ x, L.val i = x ∧ Walk r θ U g (A.bar i) x
  have dp : Local r (Root A.bar) P := by
    unfold P
    apply Local.ex
    exact (L.value (Var.root _).wk (Var.top _)).both
      (Local.walk (.const _) (.const _) (.const _) (Var.root _).wk (Var.top _))
  suffices P a by obtain ⟨_,rfl,y⟩ := this; exact y
  apply A.induct dp
  · exact ⟨_,L.zero,RecGraph.start A.U A.zero B.id⟩
  rintro i ⟨_,rfl,u⟩
  exact ⟨_,L.step i,RecGraph.next A.U u (A.next _) (B.law (L.valid i) L.seed)⟩

theorem walk_iff (B : OnLevel D θ U) (a : M) (x : X) :
    Walk r θ U g (A.bar a) x ↔ L.val a = x :=
  ⟨fun h => Walk.unique A.U A.omega ((A.omega _).mp (A.mem _))
    B.lim B.rank (L.walk B _) h,fun e => e ▸ L.walk B _⟩

theorem match_def {D' : Algebra r} {g' : X} (L' : PowerSequence A D' g')
    {a b : I → M} (u : Var Γ (fun e => A.bar (a e))) (v : Var Γ (fun e => A.bar (b e)))
    (W : X) : Local r Γ (fun e => Match r W (L.val (a e)) (L'.val (b e))) := by
  have x : Local r Γ (fun e => ∃ x y, L.val (a e) = x ∧ L'.val (b e) = y ∧ Match r W x y) := by
    apply Local.ex; apply Local.ex
    apply Local.both (L.value u.wk.wk (Var.use (More.prev More.this)))
    apply Local.both (L'.value v.wk.wk (Var.top _))
    exact Local.match_ (.const _) (Var.use (More.prev More.this)) (Var.top _)
  apply x.change
  intro i
  exact ⟨by rintro ⟨_,_,rfl,rfl,h⟩; exact h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

theorem restrict {D' : Algebra r} {g' : X} (L' : PowerSequence A D' g')
    (B : OnLevel D θ U) (B' : OnLevel D' η V) (sub : Sub r θ η)
    (inc : Sub r U V) (h : Match r U g g') (i : M) :
    Match r U (L.val i) (L'.val i) := by
  refine A.induct (P:=fun i => Match r U (L.val i) (L'.val i))
    (L.match_def L' (Var.root _) (Var.root _) _) ?_ ?_ i
  · rw [L.zero,L'.zero]
    apply match_of_at A.U
    intro x y a b
    exact (B.id.at_ A.U a b).trans (B'.id.at_ A.U (inc _ a) (inc _ b)).symm
  intro n ih
  rw [L.step,L'.step]
  exact (B.law (L.valid n) L.seed).restrict A.U B.lim B.rank (fun _ h => h) sub
    (B'.law (L'.valid n) L'.seed) ih h

theorem reset [IsPA M] (B : OnLevel D θ U) (lim : Limit r δ) (l : Level r δ W)
    (sub : Sub r δ θ) (h : Match r W (L.val m) D.one) (i : M) :
    Match r W (L.val (add m i)) (L.val i) := by
  let P := fun n => ∀ t, add m n = t → Match r W (L.val t) (L.val n)
  have dp : Local r (Root A.bar) P := by
    unfold P
    apply Local.forallM A
    apply Local.imp (Local.sumM A (Var.const _) (Var.root _).wk (Var.top _))
    exact L.match_def L (Var.top _) (Var.root _).wk _
  suffices P i from this _ rfl
  apply A.induct dp
  · rintro _ rfl; rw [add_zero,L.zero]; exact h
  rintro n ih t rfl
  rw [add_succ,L.step,L.step]
  exact (B.law (L.valid _) L.seed).restrict A.U lim l sub sub (B.law (L.valid _) L.seed)
    (ih _ rfl) (.refl _ _)

end PowerSequence
end
end F1PA.Sets
