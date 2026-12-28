import F1PA.MapFormula
/-! Discharge two of the three rank rules in pure ZF models. -/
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

theorem Elem.small_transfer (Zf : PureZF r) (E : Elem r F U V)
    (L : Frame r U) (H : Frame r V) (low : Frame r D) (high : Frame r W)
    {a c P Y : X} (m : At r F d e) (n : At r F D W)
    (h : At r F a c) (q : At r F B P) (u : At r F J Y) (z : At r F s t) :
    SmallMap r d D a B J s ↔ SmallMap r e W c P Y t := by
  obtain ⟨w,hw⟩ := omega_exists Zf d
  obtain ⟨M,ops,pa,⟨A⟩⟩ := arithmetic_exists X r Zf w hw
  let fromU : Nat → InSet r U := sixVars ⟨_,E.1.1.dom m⟩ ⟨_,E.1.1.dom n⟩
    ⟨_,E.1.1.dom h⟩ ⟨_,E.1.1.dom q⟩ ⟨_,E.1.1.dom u⟩ ⟨_,E.1.1.dom z⟩
  let toV : Nat → InSet r V := sixVars ⟨_,E.1.2 _ _ m⟩ ⟨_,E.1.2 _ _ n⟩
    ⟨_,E.1.2 _ _ h⟩ ⟨_,E.1.2 _ _ q⟩ ⟨_,E.1.2 _ _ u⟩ ⟨_,E.1.2 _ _ z⟩
  have match' : ∀ i, At r F (fromU i).val (toV i).val := by
    intro i
    match i with
    | 0 => exact m
    | 1 => exact n
    | 2 => exact h
    | 3 => exact q
    | 4 => exact u
    | _+5 => exact z
  have x := A.carry_view E match'
    (small_view (r:=Rel r U) (fromU 0) (fromU 1) (fromU 2) (fromU 3) (fromU 4) (fromU 5))
    (small_view (r:=Rel r V) (toV 0) (toV 1) (toV 2) (toV 3) (toV 4) (toV 5))
  exact (L.small E.available _ _ _ _ _ _ low).symm.trans
    (x.trans (H.small E.available _ _ _ _ _ _ high))

theorem raise_law (Zf : PureZF r) : RaiseLaw r := by
  intro θ U η V F l L k R E d D b B J s h p Q _ _ _ _ m e W c C K t a v n w j z
  obtain ⟨o,u⟩ := omega_exists Zf θ
  obtain ⟨M,ops,pa,⟨A⟩⟩ := arithmetic_exists X r Zf o u
  have e' := A.carry_limit (L.transitive l.1.1) (R.transitive k.1.1) E a p
  have l' := (E.level_pair Zf ⟨Zf,_,l,L⟩ ⟨Zf,_,k,R⟩ a v).mp Q
  exact ((E.small_transfer Zf ⟨Zf,_,l,L⟩ ⟨Zf,_,k,R⟩ ⟨Zf,_,p,Q⟩ ⟨Zf,_,e',l'⟩
    a v n w j z).mp m).2.2

theorem Core.adjacent_small (C : Core r w l v j k p) [IsPA M] (A : Presentation r w M)
    {i : M} (h : At r k (A.bar i) θ) (q : At r k (A.bar (S i)) η)
    (L : Level r θ U) (H : Level r η V)
    (dt : r d θ) (ld : Limit r d) (B : Level r d D) (su : r s U) :
    SmallInside r θ U d D s ↔ SmallInside r η V d D s := by
  have t := C.limits A h
  have z := C.limits A q
  have sub := H.below A.U z.1 (C.increasing A (lt_succ_self _) h q) L
  let a : InSet r U := ⟨d,L.contains A.U t.1.1 _ dt⟩
  let b : InSet r U := ⟨D,L.member A.U t.1 dt B⟩
  let c : InSet r U := ⟨s,su⟩
  let inc : InSet r U → InSet r V := fun x => ⟨x.val,sub _ x.property⟩
  have avail := C.2.2.2.2.1.available
  have low : Frame r D := ⟨A.U,_,ld,B⟩
  have u := L.small_iff A.U t avail a b c low
  have v' := H.small_iff A.U z avail (inc a) (inc b) (inc c) low
  obtain ⟨φ,code,e⟩ := small_ex_view (r:=Rel r U) a b c
  have w' := C.adjacent_holds A h q L H (Presentation.three a b c) φ
  have eq : (fun n => inc (Presentation.three a b c n)) =
      Presentation.three (inc a) (inc b) (inc c) := by
    funext n
    unfold Presentation.three
    split <;> try rfl
    split <;> rfl
  have b' := (small_ex_view (r:=Rel r V) (inc a) (inc b) (inc c)).atForm code
  rw [← eq] at b'
  exact u.symm.trans (e.symm.trans (w'.trans (b'.trans v')))

theorem adjacent_law (Zf : PureZF r) : AdjacentLaw r := by
  intro w l v j k p C i θ U η V iw m n L H
  obtain ⟨M,ops,pa,⟨A⟩⟩ := arithmetic_exists X r Zf w C.1
  obtain ⟨i,rfl⟩ := A.full _ iw
  obtain ⟨a,b,x,y,u⟩ := C.next_orbit A i
  have e := C.orbit.1.1.unique x m
  subst a
  have e := C.2.2.2.2.1.1.1.unique u n
  subst b
  exact ⟨C.cofinal_limits A m,fun _ _ _ t z d s => (C.adjacent_small A m y L H t z d s).mpr⟩

end
end F1PA.Sets
