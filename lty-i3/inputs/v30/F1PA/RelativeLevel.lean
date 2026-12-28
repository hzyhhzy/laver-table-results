import F1PA.RelativeRank
/-! Rank diagrams are absolute in any limit rank containing their parameters. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt le_refl lt_succ_self)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}
variable [Ops M]
variable {θ δ η U V W R G H Y d q o s t : X}
variable {a' b' c' f' g' : X}
variable {B D F J K : X}
variable {A : Presentation r w M}
variable {α β γ δ' ρ σ τ φ χ ψ ζ ξ μ ν ι π : InSet r V}

namespace Frame
variable (L : Frame r V)
include L

theorem tran (a : InSet r V) : Trans (Rel r V) a ↔ Trans r a.val := by
  constructor
  · intro h x k
    exact (L.subset ⟨x,L.trans _ a.property _ k⟩ a).mp (h _ k)
  exact fun h x k => (L.subset ..).mpr (h _ k)

theorem ordinal (a : InSet r V) : Ordinal (Rel r V) a ↔ Ordinal r a.val := by
  constructor
  · intro h
    refine ⟨(L.tran _).mp h.1,fun x m =>
      (L.tran ⟨x,L.trans _ a.property _ m⟩).mp (h.2.1 _ m),?_⟩
    intro x m y n
    rcases h.2.2 ⟨x,L.trans _ a.property _ m⟩ m ⟨y,L.trans _ a.property _ n⟩ n with q|q|q
    · exact .inl q
    · exact .inr (.inl (congrArg Subtype.val q))
    exact .inr (.inr q)
  intro h
  refine ⟨(L.tran _).mpr h.1,fun x m => (L.tran x).mpr (h.2.1 _ m),?_⟩
  intro x m y n
  exact (h.2.2 _ m _ n).imp_right (Or.imp_left Subtype.ext)

theorem lim (a : InSet r V) : Limit (Rel r V) a ↔ Limit r a.val := by
  constructor
  · intro h
    refine ⟨(L.ordinal _).mp h.1,fun m => h.2.1 ((L.empty _).mpr m),?_⟩
    intro x p
    obtain ⟨y,n,k⟩ := h.2.2 ⟨x,L.trans _ a.property _ p⟩ p
    exact ⟨_,n,k⟩
  intro h
  refine ⟨(L.ordinal _).mpr h.1,fun m => h.2.1 ((L.empty _).mp m),?_⟩
  intro x p
  obtain ⟨y,n,k⟩ := h.2.2 _ p
  exact ⟨⟨y,L.trans _ a.property _ n⟩,n,k⟩

theorem level_up (a b : InSet r V) (h : Level (Rel r V) a b) : Level r a.val b.val := by
  obtain ⟨d,f,ad,F,k,t⟩ := h
  refine ⟨_,_,(L.succ ..).mp ad,(L.fn ..).mp F,(L.graph ..).mp k,?_⟩
  intro i y iy x
  have g := iy.inside L.trans f.property
  let c : InSet r V := ⟨i,g.1⟩
  let e : InSet r V := ⟨y,g.2⟩
  have m := t c e ((L.graph ..).mpr iy)
  constructor
  · intro p
    obtain ⟨j,q,z,u,w⟩ := (m ⟨x,L.trans _ g.2 _ p⟩).mp p
    exact ⟨_,q,_,(L.graph ..).mp u,(L.subset ..).mp w⟩
  rintro ⟨j,q,z,u,w⟩
  have zv := u.value_mem L.trans f.property
  exact (m ⟨x,L.sub zv w⟩).mpr ⟨⟨j,L.trans _ g.1 _ q⟩,q,⟨z,zv⟩,
    (L.graph ..).mpr u,(L.subset ..).mpr w⟩

theorem level_down (a b : InSet r V) (h : Level r a.val b.val) : Level (Rel r V) a b := by
  obtain ⟨d,f,ad,F,k,t⟩ := h
  have dv := L.succ_mem a.property ad
  obtain ⟨u,ub⟩ := F1PA.Sets.succ L.zf b.val
  have fv : r f V := by
    apply L.graphs dv (L.succ_mem b.property ub)
    intro q qf
    obtain ⟨i,id',y,o⟩ := F.1 _ qf
    have m : At r f i y := ⟨_,qf,o⟩
    refine ⟨_,_,id',?_,o⟩
    rcases (ad _).mp id' with p|p
    · exact ub.sub _ ((t _ _ k y).mpr ⟨_,p,_,m,fun _ h => h⟩)
    subst i
    rw [F.unique m k]
    exact ub.self
  let e : InSet r V := ⟨f,fv⟩
  refine ⟨⟨_,dv⟩,e,(L.succ ..).mpr ad,(L.fn ..).mpr F,(L.graph ..).mpr k,?_⟩
  intro i y p x
  rw [show Rel r V x y = r x.val y.val from rfl,t _ _ ((L.graph ..).mp p)]
  constructor
  · rintro ⟨j,jm,z,h,s⟩
    exact ⟨⟨j,L.trans _ i.property _ jm⟩,jm,⟨z,h.value_mem L.trans fv⟩,
      (L.graph ..).mpr h,(L.subset ..).mpr s⟩
  rintro ⟨j,jm,z,h,s⟩
  exact ⟨_,jm,_,(L.graph ..).mp h,(L.subset ..).mp s⟩

theorem level (a b : InSet r V) : Level (Rel r V) a b ↔ Level r a.val b.val :=
  ⟨L.level_up _ _,L.level_down _ _⟩

end Frame

theorem Level.height_out (Zf : PureZF r) (o : Ordinal r θ) (L : Level r θ U) : ¬ r θ U := by
  obtain ⟨G,H⟩ := L.ladder
  have m : Local r (Root id) (fun i => ∃ Y, At r G i Y ∧ r i Y) := by
    apply Local.ex
    exact (Local.at_ (.const _) (Var.root id).wk (Var.top _)).both
      (Local.mem (Var.root id).wk (Var.top _))
  obtain ⟨D,defn⟩ := Local.set Zf θ m
  intro bad
  obtain ⟨i,h,Y,p,s⟩ := (H.levels _ _ H.root _).mp bad
  obtain ⟨a,ha,z⟩ := foundation Zf ((defn _).mpr ⟨h,Y,p,s _ h⟩)
  obtain ⟨at',B,b,u⟩ := (defn _).mp ha
  obtain ⟨j,k,W,t,q⟩ := (H.levels _ _ b _).mp u
  exact z _ k ((defn _).mpr ⟨o.1 _ at' _ k,W,t,q _ k⟩)

theorem Level.ord_height (Zf : PureZF r) (o : Ordinal r θ) (L : Level r θ U)
    (h : Ordinal r a) (m : r a U) : r a θ := by
  rcases h.compare Zf o with e|e|e
  · exact e
  · subst a
    exact (L.height_out Zf o m).elim
  exact (L.height_out Zf o (L.transitive o.1 _ m _ e)).elim

end
end F1PA.Sets
