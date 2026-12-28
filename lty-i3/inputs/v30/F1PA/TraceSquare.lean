import F1PA.LevelGeometry
/-! A pointwise form of the trace application identity. A single lower
rank containing the query suffices. The two factors may be traces living
on different higher ranks in the comparison theorem. -/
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

variable {θ δ η U V W R T' G H Y d q o s t : X}


def TraceSlice (r : X → X → Prop) (V R s : X) :=
  ∀ q, r q s ↔ r q R ∧ Rectangle r V q

def Match (r : X → X → Prop) (V R T' : X) :=
  ∀ q, Rectangle r V q → (r q R ↔ r q T')

def Clean (r : X → X → Prop) (V R : X) := ∀ q, r q R → Rectangle r V q

def IdTrace (r : X → X → Prop) (V R : X) :=
  ∀ q, r q R ↔ ∃ x y, r x V ∧ r y V ∧ OP r q x y ∧ r y x

def Compose (r : X → X → Prop) (θ U R T' Y : X) :=
  Clean r U Y ∧ ∀ a, r a θ → ∀ V, Level r a V → ∀ q, Rectangle r V q →
    ∀ s, TraceSlice r V T' s → (r q Y ↔ At r R s q)

theorem Local.rect {V q : I → X} (v : Var Γ V) (u : Var Γ q) :
    Local r Γ (fun e => Rectangle r (V e) (q e)) := by
  unfold Rectangle
  apply Local.ex; apply Local.ex
  apply Local.both (Local.mem (Var.use (More.prev More.this)) v.wk.wk)
  apply Local.both (Local.mem (Var.top _) v.wk.wk)
  exact Local.op u.wk.wk (Var.use (More.prev More.this)) (Var.top _)

theorem Local.slice {V R s : I → X} (v : Var Γ V) (u : Var Γ R) (t : Var Γ s) :
    Local r Γ (fun e => TraceSlice r (V e) (R e) (s e)) := by
  unfold TraceSlice
  apply Local.all
  exact (Local.mem (Var.top _) t.wk).iff
    ((Local.mem (Var.top _) u.wk).both (Local.rect v.wk (Var.top _)))

theorem Local.match_ {V R s : I → X} (v : Var Γ V) (u : Var Γ R) (t : Var Γ s) :
    Local r Γ (fun e => Match r (V e) (R e) (s e)) := by
  unfold Match
  apply Local.all
  exact (Local.rect v.wk (Var.top _)).imp
    ((Local.mem (Var.top _) u.wk).iff (Local.mem (Var.top _) t.wk))

theorem Local.idTrace {V R : I → X} (v : Var Γ V) (u : Var Γ R) :
    Local r Γ (fun e => IdTrace r (V e) (R e)) := by
  unfold IdTrace
  apply Local.all
  apply Local.iff (Local.mem (Var.top _) u.wk)
  apply Local.ex; apply Local.ex
  apply Local.both (Local.mem (Var.use (More.prev More.this)) v.wk.wk.wk)
  apply Local.both (Local.mem (Var.top _) v.wk.wk.wk)
  apply Local.both (Local.op (Var.use (More.prev (More.prev More.this)))
    (Var.use (More.prev More.this)) (Var.top _))
  exact Local.mem (Var.top _) (Var.use (More.prev More.this))

theorem Local.compose {θ U R S T : I → X} (a : Var Γ θ) (v : Var Γ U)
    (x : Var Γ R) (y : Var Γ S) (z : Var Γ T) :
    Local r Γ (fun e => Compose r (θ e) (U e) (R e) (S e) (T e)) := by
  unfold Compose Clean
  apply Local.both
  · apply Local.all
    exact (Local.mem (Var.top _) z.wk).imp (Local.rect v.wk (Var.top _))
  apply Local.all
  apply Local.imp (Local.mem (Var.top _) a.wk)
  apply Local.all
  apply Local.imp (Local.level (Var.use (More.prev More.this)) (Var.top _))
  apply Local.all
  apply Local.imp (Local.rect (Var.use (More.prev More.this)) (Var.top _))
  apply Local.all
  apply Local.imp (Local.slice (Var.use (More.prev (More.prev More.this))) y.wk.wk.wk.wk (Var.top _))
  exact (Local.mem (Var.use (More.prev More.this)) z.wk.wk.wk.wk).iff
    (Local.at_ x.wk.wk.wk.wk (Var.top _) (Var.use (More.prev More.this)))

theorem slice_exists (Zf : PureZF r) (V R : X) : ∃ s, TraceSlice r V R s :=
  Local.set Zf R (P:=Rectangle r V) (Local.rect (.const _) (Var.root id))

theorem Match.refl (U R : X) : Match r U R R := fun _ _ => Iff.rfl

theorem Match.at_ (h : Match r U R T') (a : r x U) (b : r y U) :
    At r R x y ↔ At r T' x y := by
  constructor
  · rintro ⟨q,p,o⟩; exact ⟨q,(h q ⟨x,y,a,b,o⟩).mp p,o⟩
  rintro ⟨q,p,o⟩; exact ⟨q,(h q ⟨x,y,a,b,o⟩).mpr p,o⟩

theorem Match.down (h : Match r U R T') (d : Sub r V U) : Match r V R T' := by
  rintro q ⟨x,y,a,b,o⟩
  exact h _ ⟨x,y,d _ a,d _ b,o⟩

theorem Match.slice (h : Match r V R T') (p : TraceSlice r V R s) : TraceSlice r V T' s := by
  intro q
  rw [p]
  exact ⟨fun u => ⟨(h _ u.2).mp u.1,u.2⟩,fun u => ⟨(h _ u.2).mpr u.1,u.2⟩⟩

theorem Match.eq (Zf : PureZF r) (h : Match r U R T') (a : Clean r U R) (b : Clean r U T') :
    R = T' :=
  ext Zf fun q => ⟨fun t => (h q (a _ t)).mp t,fun t => (h q (b _ t)).mpr t⟩

theorem IdTrace.unique (Zf : PureZF r) (a : IdTrace r U R) (b : IdTrace r U T') : R = T' :=
  ext Zf fun q => (a q).trans (b q).symm

theorem IdTrace.at_ (Zf : PureZF r) (a : IdTrace r U R) (hx : r x U) (hy : r y U) :
    At r R x y ↔ r y x := by
  constructor
  · rintro ⟨q,p,o⟩
    obtain ⟨u,v,_,_,t,h⟩ := (a _).mp p
    obtain ⟨rfl,rfl⟩ := o.inj t
    exact h
  intro h
  obtain ⟨q,o⟩ := ordered Zf x y
  exact ⟨q,(a _).mpr ⟨_,_,hx,hy,o,h⟩,o⟩

theorem match_of_at (Zf : PureZF r) (h : ∀ x y, r x U → r y U → (At r R x y ↔ At r T' x y)) :
    Match r U R T' := by
  rintro q ⟨x,y,a,b,o⟩
  constructor
  · intro p
    obtain ⟨t,u,v⟩ := (h _ _ a b).mp ⟨_,p,o⟩
    exact v.unique Zf o ▸ u
  intro p
  obtain ⟨t,u,v⟩ := (h _ _ a b).mpr ⟨_,p,o⟩
  exact v.unique Zf o ▸ u

theorem Compose.restrict (Zf : PureZF r) (lim : Limit r δ) (L : Level r δ W)
    (s : Sub r δ θ) (t : Sub r δ η)
    {R' G' Y' : X} (h : Compose r θ U R G Y) (k : Compose r η V R' G' Y')
    (h₁ : Match r W R R') (h₂ : Match r W G G') : Match r W Y Y' := by
  rintro q ⟨x,y,hx,hy,o⟩
  obtain ⟨a,B,ad,b,p,u⟩ := L.both Zf lim hx hy
  have recq : Rectangle r B q := ⟨x,y,p,u,o⟩
  obtain ⟨m,v⟩ := slice_exists Zf B G
  obtain ⟨E,inc,le',low⟩ := L.space Zf lim ad b
  have me : r m W := low m fun z hz => inc _ ((v z).mp hz).2
  have v' := (h₂.down (L.below Zf lim.1 ad b)).slice v
  exact (h.2 _ (s _ ad) _ b _ recq _ v).trans
    ((h₁.at_ me (le' _ (inc _ recq))).trans (k.2 _ (t _ ad) _ b _ recq _ v').symm)

theorem Compose.unique (Zf : PureZF r) (lim : Limit r θ) (L : Level r θ U)
    (h : Compose r θ U R G Y) (k : Compose r θ U R G H) : Y = H :=
  Match.eq Zf (h.restrict Zf lim L (fun _ h => h) (fun _ h => h) k
    (.refl _ _) (.refl _ _)) h.1 k.1

end
end F1PA.Sets
