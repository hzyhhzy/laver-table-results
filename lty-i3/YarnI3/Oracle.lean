import YarnI3.InternalGraph

/-! A set of linked certificates yields an actual descending function
in the object model. The oracle need not be arithmetically definable.
All uniqueness, totality and linking requirements range over internal
numbers, and membership in the oracle is supplied by a set parameter. -/
namespace YarnI3
open F1PA.Sets
open scoped F1PA.Sets.World
open LTF.HUGE.Standard.Template
open LaverReflection (T Z N exZ joinZ andS atZ)
open LTF.B.Fm (setAt)
open LTF.A.Model (Ops IsPA num S le lt Definable₂ pair_inj dp_ex dp_eq dt_pair dt_var)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

namespace Inner
variable {X : Type} (A : World X)
local infixr:40 " ⋏ " => joinZ andS

def compZ (t g h : T) :=
  F1PA.Sets.Presentation.someNat fun i => F1PA.Sets.Presentation.someNat fun x =>
    LaverReflection.ordered t i x ⋏
    (F1PA.Sets.Presentation.someNat fun w => atZ g i w ⋏ atZ h w x)

theorem comp_view {t g h i : T} {s : Nat → X} {p G H : X}
    (a : Slot i s t p) (u : Slot i s g G) (v : Slot i s h H) :
    View A.rel i s (compZ t g h)
      (∃ i x : A.NatIn, OP A.rel p i.val x.val ∧ ∃ w : A.NatIn,
        At A.rel G i.val w.val ∧ At A.rel H w.val x.val) := by
  apply A.presentation.existential
  intro i
  apply A.presentation.existential
  intro x
  apply View.both (view_OP a.wk.wk Slot.top.wk Slot.top)
  apply A.presentation.existential
  intro w
  exact View.both (view_At u.wk.wk.wk Slot.top.wk.wk Slot.top)
    (view_At v.wk.wk.wk Slot.top Slot.top.wk)

def Represented (R : A.NatIn → A.NatIn → Prop) :=
  ∃ G, ∀ i w : A.NatIn, At A.rel G i.val w.val ↔ R i w

theorem project {R : A.NatIn → A.NatIn → Prop} (rep : Represented A R)
    {proj : A.NatIn → A.NatIn → Prop} (d : Definable₂ proj)
    (f : A.NatIn → A.NatIn) (e : ∀ i x, (∃ w, R i w ∧ proj w x) ↔ x = f i) :
    ∃ F, Maps A.rel F A.w A.w ∧ ∀ i : A.NatIn, At A.rel F i.val (f i).val := by
  obtain ⟨G,g⟩ := rep
  obtain ⟨H,h⟩ := A.presentation.binary _ d
  obtain ⟨B,full⟩ := pair_space A.U A.w
  obtain ⟨F,s⟩ := F1PA.Sets.cut A.U B
    (s := setAt (setAt (fun _ => B) 1 G) 2 H) (i := N 3)
    (φ := compZ (N 0) (N 1) (N 2))
    (fun p => comp_view A (p := p) (G := G) (H := H)
      ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩)
  have entries (p : X) (a : A.rel p F) : ∃ i : A.NatIn, OP A.rel p i.val (f i).val := by
    obtain ⟨_,i,x,k,w,c,t⟩ := (s p).mp a
    have eq := (e i x).mp ⟨w,(g _ _).mp c,(h _ _).mp t⟩
    exact ⟨i,eq ▸ k⟩
  have hit (i : A.NatIn) : At A.rel F i.val (f i).val := by
    obtain ⟨w,a,b⟩ := (e i (f i)).mpr rfl
    obtain ⟨p,k⟩ := ordered A.U i.val (f i).val
    exact ⟨p,(s p).mpr ⟨full p _ _ i.property (f i).property k,i,f i,k,w,
      (g i w).mpr a,(h _ _).mpr b⟩,k⟩
  refine ⟨F,⟨⟨?_,?_⟩,?_⟩,hit⟩
  · intro p a
    obtain ⟨i,k⟩ := entries p a
    exact ⟨_,i.property,_,k⟩
  · intro x hx
    let i : A.NatIn := ⟨x,hx⟩
    refine ⟨_,hit i,?_⟩
    rintro y ⟨p,a,b⟩
    obtain ⟨j,k⟩ := entries p a
    obtain ⟨u,v⟩ := k.inj b
    have eq : j = i := Subtype.ext u
    rwa [eq] at v
  rintro x y ⟨p,a,b⟩
  obtain ⟨j,k⟩ := entries p a
  exact (k.inj b).2 ▸ (f j).property

end Inner

namespace Packet
variable {M : Type} [Ops M]

def Pack (x y b : M) := LTF.A.Model.pair x (LTF.A.Model.pair y b)
def Fields (w x y : M) := ∃ b, w = Pack x y b
def Head (w x : M) := ∃ y, Fields w x y

theorem head_def : Definable₂ (Head (M := M)) := by
  unfold Definable₂ Head Fields Pack
  exact dp_ex (dp_ex (dp_eq (dt_var 2) (dt_pair (dt_var 3) (dt_pair (dt_var 1) (dt_var 0)))))

theorem b_unique [IsPA M] {w x y u v : M} (a : Fields w x y) (b : Fields w u v) :
    x = u ∧ y = v := by
  obtain ⟨_,rfl⟩ := a
  obtain ⟨_,e⟩ := b
  exact ⟨(pair_inj e).1,(pair_inj (pair_inj e).2).1⟩

def Match (D : Presentation) (w : M) :=
  ∃ x y b, w = Pack x y b ∧
    D.domain.Test le (cons x Fin.elim0) (num 0) b ∧
    D.domain.Test le (cons y Fin.elim0) (num 0) b ∧
    D.compare.Test le (cons y (cons x Fin.elim0)) (num 0) b

def Link (w v : M) := ∃ x y z, Fields w x y ∧ Fields v y z

structure Good (D : Presentation) (R : M → M → Prop) : Prop where
  total : ∀ i, ∃ w, R i w
  single : ∀ i w v, R i w → R i v → w = v
  ok : ∀ i w, R i w → Match D w
  link : ∀ i w v, R i w → R (S i) v → Link w v

theorem Good.extract [IsPA M] {D : Presentation} {R : M → M → Prop} (a : Good D R) :
    ∃ f : M → M, (∀ i x, (∃ w, R i w ∧ Head w x) ↔ x = f i) ∧
      ∀ i, ∃ b, D.domain.Test le (cons (f i) Fin.elim0) (num 0) b ∧
        D.domain.Test le (cons (f (S i)) Fin.elim0) (num 0) b ∧
        D.compare.Test le (cons (f (S i)) (cons (f i) Fin.elim0)) (num 0) b := by
  have get (i : M) : ∃ x, ∃ w, R i w ∧ Head w x := by
    obtain ⟨w,p⟩ := a.total i
    obtain ⟨x,y,b,e,_⟩ := a.ok i w p
    exact ⟨x,w,p,y,b,e⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice get
  have first (i x) : (∃ w, R i w ∧ Head w x) ↔ x = f i := by
    constructor
    · rintro ⟨w,p,y,h⟩
      obtain ⟨v,k,z,l⟩ := hf i
      rw [a.single _ _ _ p k] at h
      exact (b_unique h l).1
    rintro rfl
    exact hf i
  refine ⟨f,first,?_⟩
  intro i
  obtain ⟨w,p⟩ := a.total i
  obtain ⟨x,y,b,e,d₁,d₂,d₃⟩ := a.ok i _ p
  have fx := (first i x).mp ⟨w,p,y,b,e⟩
  obtain ⟨v,q⟩ := a.total (S i)
  obtain ⟨u,r,z,h,g⟩ := a.link _ _ _ p q
  have fy : y = f (S i) :=
    (b_unique (x := x) (y := y) ⟨b,e⟩ h).2.trans ((first _ _).mp ⟨v,q,z,g⟩)
  subst x y
  exact ⟨b,d₁,d₂,d₃⟩

end Packet

namespace Inner
variable {X : Type} (A : World X) {D : Presentation}
  {R : A.NatIn → A.NatIn → Prop}

theorem values_nil : (fun j : Fin 0 => (Fin.elim0 j : A.NatIn).val) = (Fin.elim0 : Fin 0 → X) :=
  funext fun j => Fin.elim0 j

theorem checked_dom (x b : A.NatIn) (t : D.domain.Test le (cons x Fin.elim0) (num 0) b) :
    D.Dom A.rel x.val := by
  refine ⟨A.nat _,_,A.zero_ok,?_⟩
  have p := test_graph A D.domain t
  rw [values_cons,values_nil A] at p
  exact p

theorem checked_less (x y b : A.NatIn)
    (t : D.compare.Test le (cons x (cons y Fin.elim0)) (num 0) b) :
    D.Less A.rel x.val y.val := by
  refine ⟨_,A.zero_ok,?_⟩
  have p := test_graph A D.compare t
  rw [values_cons,values_cons,values_nil A] at p
  exact p

theorem descent (rep : Represented A R) (good : Packet.Good D R) :
    ∃ F, D.DescentIn A.rel A.w F := by
  letI : IsPA A.NatIn := A.pa
  obtain ⟨f,head,computations⟩ := good.extract
  obtain ⟨F,maps,hit⟩ := project A rep Packet.head_def f head
  refine ⟨F,maps,?_⟩
  intro x l
  let i : A.NatIn := ⟨x,l⟩
  obtain ⟨b,u,v,w⟩ := computations i
  exact ⟨_,_,_,next A i,hit i,hit (S i),checked_dom A _ _ u,checked_dom A _ _ v,
    checked_less A _ _ _ w⟩

theorem no_oracle {d : Nat} (checked : D.Proves d)
    (zf : LTF.B.Satisfies A.rel .zf) (ac : ChoiceIn A.rel) (i3 : I3 A.rel)
    (rep : Represented A R) (good : Packet.Good D R) : False := by
  obtain ⟨f,t⟩ := descent A rep good
  exact (D.proof_sound checked zf ac i3).2 ⟨A.w,f,A.W,t⟩

end Inner
end
end YarnI3
