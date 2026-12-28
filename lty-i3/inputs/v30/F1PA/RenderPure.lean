import F1PA.RenderMatrix

/-! The single pure proof used for all widths. The outer name x₀ is
copied into x₂ before x₀ is reused for the common bound. -/
namespace F1PA.Span
open LTF.A.Model
open Laver.Arith (Term Form Sub)
open F1PA.Internal (empty push values)
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
variable {M : Type} [Ops M] {n h : Nat}
open LaverReflection (T N inc exS andS impS negS allS equal member natZ
  addZ mulZ powZ finiteZ)
open LTF.HUGE.Standard.Template
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
open F1PA.Sets hiding empty
variable {X : Type} {r : X → X → Prop} {s : Nat → X}
variable {p q i j : T} {P Q : Prop}
variable {w : X} (A : Presentation r w M) {ρ : Fin n → M} {z : Nat}

theorem ex_intro {x : X} (d : Shows r (setAt s (ix i) x) p P) (h : P) :
    Shows r s (exS i p) True := by
  obtain ⟨B,c,k⟩ := d
  have v : Shows r s (exS i p) (∃ a, Holds r (setAt s (ix i) a) B) :=
    Shows.ex (i:=i) (fun a => ⟨B,c,Iff.rfl⟩)
  exact v.change (iff_true_intro ⟨x,k.mpr h⟩)

theorem rest_iff (m t : M) (e : s 2 = A.bar m) (a : s 0 = A.bar t) :
    Shows r s rest (∀ x, lt x m → Internal.bounded Positive.program (push empty x) t) := by
  have d : Fits A 1 s (values m t) := by
    intro j h
    have eq : j = 0 := Fin.ext (by change j.val = 0; omega)
    subst j; exact a
  refine (bounds A (h:=1) e (R:=fun x =>
    Internal.bounded Positive.program (push empty x) t) (fun x => ?_)).1
  exact (matrix_true A inner (d.next x) inner_ok).change (inside m t x)

theorem true_shift (s : Nat → X) (m t : M) (h : ∀ x, lt x m →
    Internal.bounded Positive.program (push empty x) t) :
    Shows r (setAt s 0 (A.bar m)) shifted True := by
  let v := setAt (setAt s 0 (A.bar m)) 2 (A.bar m)
  let u := setAt v 0 (A.bar t)
  have d : Shows r u nat0 (NatSet r (A.bar t)) :=
    view_NatSet (i:=inc (N 0)) (tx:=N 0) ⟨by decide,rfl⟩
  have h₀ : u 0 = A.bar t := rfl
  have h₂ : u 2 = A.bar m := rfl
  have body := d.both (rest_iff A m t h₂ h₀)
  have exT := ex_intro (i:=N 0) (s:=v) (x:=A.bar t) body ⟨(A.omega _).mp (A.mem _),h⟩
  have eq := Shows.eq (s:=v) (r:=r) (N 0) (N 2)
  exact ex_intro (i:=N 2) (x:=A.bar m) (eq.both exT) ⟨rfl,trivial⟩

variable [IsPA M]
include A in
theorem verify (D : Lemma24) (s : Nat → X) (m : X)
    (hs : HasSeg r m) : Shows r (setAt s 0 m) shifted True := by
  obtain ⟨n,rfl⟩ := A.full m ((A.omega _).mpr hs.1)
  have g (x : M) (e : lt x n) : sat (push empty x) Halt :=
    sound forget_bound _ (Sets.below A D hs x ((A.order _ _).mpr e))
  obtain ⟨t,p⟩ := common n g
  exact true_shift A s n t p

theorem derivation (D : Lemma24) : ZF.PureConsequence shifted := by
  obtain ⟨B,c⟩ := Built.upper
  refine ⟨.all 0 B,ixAll c,LTF.HUGE.Standard.completeness ?_⟩
  intro X r U s m
  obtain ⟨w,hw⟩ := omega_exists U m
  obtain ⟨T,ops,pa,⟨A⟩⟩ := arithmetic_exists X r U w hw
  have g : Shows r (setAt s 0 m) (extra .seg (N 0) (N 1)) (HasSeg r m) :=
    view_HasSeg (i:=N 1) (tm:=N 0) ⟨by decide,rfl⟩
  obtain ⟨F,k,q⟩ := g
  have raw : Built shifted :=
    Built.ex _ ((Built.eq _ _).both (Built.ex _ ((Built.nat (N 0)).both
      (Built.all _ ((Built.guarded 1).imp (Built.matrix 2 inner))))))
  obtain ⟨G,l⟩ := raw
  have a : Shows r (setAt s 0 m) shifted (Holds r (setAt s 0 m) G) := ⟨G,l,Iff.rfl⟩
  apply ((Shows.imp (P:=HasSeg r m) (p:=extra .seg (N 0) (N 1)) ⟨F,k,q⟩ a).atCode c).mpr
  intro hs
  exact ((verify A D s m hs).atCode l).mpr trivial

end
end F1PA.Span
