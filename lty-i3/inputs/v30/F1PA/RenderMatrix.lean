import F1PA.RenderTerm

/-! Truth of bounded matrices with temporary variables. -/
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

theorem relation {x y : X} {op : T → T → T} {D : X → X → Prop}
    (L : ∀ a b, Shows r (setAt (setAt s h a) (h+1) b) p (a = x))
    (R : ∀ a b, Shows r (setAt (setAt s h a) (h+1) b) q (b = y))
    (O : ∀ a b, Shows r (setAt (setAt s h a) (h+1) b) (op (N h) (inc (N h))) (D a b)) :
    Shows r s (atom h p q op) (D x y) := by
  have v : Shows r s (atom h p q op) (∃ a b, a = x ∧ b = y ∧ D a b) := by
    apply Shows.ex; intro a; apply Shows.ex; intro b
    exact (L a b).both ((R a b).both (O a b))
  exact v.change (by simp)

theorem guard_true (s : Nat → X) (x : X) (h : Nat) :
    Shows r (setAt s h x) (guard h) (NatSet r x ∧ r x (s (h+1))) := by
  have hs : Slot (inc (inc (N h))) (setAt s h x) (N h) x :=
    ⟨(by change h < h+2; omega),by rw [ixN]; simp [setAt]⟩
  apply Shows.both (view_NatSet hs)
  apply Shows.change (Shows.mem _ _)
  change r (setAt s h x h) (setAt s h x (h+1)) ↔ _
  simp [setAt]

theorem bounds {m : M} {R : M → Prop} (e : s (h+1) = A.bar m)
    (d : ∀ x, Shows r (setAt s h (A.bar x)) p (R x)) :
    Shows r s (tailAll h p) (∀ x, lt x m → R x) ∧
    Shows r s (tailSome h p) (∃ x, lt x m ∧ R x) := by
  obtain ⟨B,c,_⟩ := d (num 0)
  let L := fun a => Holds r (setAt s h a) B
  have b (x : X) : Shows r (setAt s h x) p (L x) := ⟨B,c,Iff.rfl⟩
  have g (x : X) : Shows r (setAt s h x) (guard h) (NatSet r x ∧ r x (A.bar m)) :=
    (guard_true s x h).change (by rw [e])
  have t (x : M) : NatSet r (A.bar x) := (A.omega _).mp (A.mem _)
  constructor
  · have v : Shows r s (tailAll h p) (∀ x, (NatSet r x ∧ r x (A.bar m)) → L x) :=
      Shows.all (i:=N h) (fun x => (g x).imp (b x))
    apply v.change
    constructor
    · exact fun f x l => ((d x).atCode c).mp (f _ ⟨t x,(A.order x m).mpr l⟩)
    · rintro f x ⟨a,l⟩
      obtain ⟨u,rfl⟩ := A.full x ((A.omega _).mpr a)
      exact ((d u).atCode c).mpr (f u ((A.order u m).mp l))
  · have v : Shows r s (tailSome h p) (∃ x, (NatSet r x ∧ r x (A.bar m)) ∧ L x) :=
      Shows.ex (i:=N h) (fun x => (g x).both (b x))
    apply v.change
    constructor
    · rintro ⟨x,⟨a,l⟩,f⟩
      obtain ⟨u,rfl⟩ := A.full x ((A.omega _).mpr a)
      exact ⟨u,(A.order u m).mp l,((d u).atCode c).mp f⟩
    · rintro ⟨x,l,f⟩
      exact ⟨_,⟨t x,(A.order x m).mpr l⟩,((d x).atCode c).mpr f⟩

theorem withTemp {a : X} {t : Nat}
    (d : ∀ x, Shows r (setAt s t x) p (x = a)) (e : Shows r (setAt s t a) q P) :
    Shows r s (exS (N t) (andS p q)) P := by
  obtain ⟨B,c,k⟩ := e
  have v : Shows r s (exS (N t) (andS p q)) (∃ x, x = a ∧ Holds r (setAt s t x) B) :=
    Shows.ex (i:=N t) (fun x => (d x).both ⟨B,c,Iff.rfl⟩)
  exact v.change (by simp [k])

theorem false_true (s : Nat → X) (h : Nat) : Shows r s (bot h) False := by
  have v : Shows r s (allS (N h) (equal (N h) (N h))) (∀ _ : X, True) := by
    apply Shows.all; intro x
    exact (Shows.eq _ _).change (by simp)
  exact v.neg.change (by simp)

theorem matrix_true (u : Matrix n) (d : Fits A h s ρ) (g : ok h u = true) :
    Shows r s (mat h u) (sat ρ u.form) := by
  induction u generalizing h s with
  | eq t u =>
    obtain ⟨g₁,g₂⟩ := Bool.and_eq_true _ _ |>.mp g
    rw [mat,Matrix.form,sat]
    apply Shows.change _ (show A.bar (val ρ t) = A.bar (val ρ u) ↔ val ρ t = val ρ u from
      ⟨A.inj,congrArg A.bar⟩)
    apply relation
    · intro a b
      apply Shows.change (term_true A t ((d.temp (Nat.le_refl h) a).temp (Nat.le_succ h) b)
        (Nat.le_refl h) g₁)
      simp [setAt]
    · intro a b
      apply Shows.change (term_true A u ((d.temp (Nat.le_refl h) a).temp (Nat.le_succ h) b)
        (Nat.le_succ h) g₂)
      simp [setAt]
    · intro a b
      apply Shows.change (Shows.eq _ _)
      change setAt (setAt s h a) (h+1) b h = setAt (setAt s h a) (h+1) b (h+1) ↔ _
      simp [setAt]
  | lt t u =>
    obtain ⟨g₁,g₂⟩ := Bool.and_eq_true _ _ |>.mp g
    rw [mat,Matrix.form,sat]
    apply Shows.change _ (A.order _ _)
    apply relation
    · intro a b
      apply Shows.change (term_true A t ((d.temp (Nat.le_refl h) a).temp (Nat.le_succ h) b)
        (Nat.le_refl h) g₁)
      simp [setAt]
    · intro a b
      apply Shows.change (term_true A u ((d.temp (Nat.le_refl h) a).temp (Nat.le_succ h) b)
        (Nat.le_succ h) g₂)
      simp [setAt]
    · intro a b
      apply Shows.change (Shows.mem _ _)
      change r (setAt (setAt s h a) (h+1) b h) (setAt (setAt s h a) (h+1) b (h+1)) ↔ _
      simp [setAt]
  | both _ _ l b =>
    obtain ⟨g₁,g₂⟩ := Bool.and_eq_true _ _ |>.mp g
    rw [Matrix.form,sat_and]; exact (l d g₁).both (b d g₂)
  | either _ _ l b =>
    obtain ⟨g₁,g₂⟩ := Bool.and_eq_true _ _ |>.mp g
    exact ((l d g₁).imp (false_true s h)).imp (b d g₂)
  | some t p ih =>
    obtain ⟨g₁,g₂⟩ := Bool.and_eq_true _ _ |>.mp g
    rw [mat,Matrix.form,sat_ex]
    let m := val ρ t
    have B : setAt s (h+1) (A.bar m) (h+1) = A.bar m := by simp [setAt,m]
    have f := bounds A B (R:=fun x => sat (push ρ x) p.form)
      (fun x => ih ((d.temp (Nat.le_succ h) (A.bar m)).next x) g₂)
    have v : (∃ x, lt x m ∧ sat (push ρ x) p.form) ↔
        ∃ x, sat (push ρ x) ((Form.lt (.var 0) t.lift).and p.form) := by
      apply exists_congr; intro x
      rw [sat_and,sat,Internal.val_push]; rfl
    apply Shows.change _ v
    apply withTemp (t:=h+1) _ f.2
    intro x
    apply Shows.change (term_true A t (d.temp (Nat.le_succ h) x) (Nat.le_succ h) g₁)
    simp [setAt,m]
  | every t p ih =>
    obtain ⟨g₁,g₂⟩ := Bool.and_eq_true _ _ |>.mp g
    rw [mat,Matrix.form,Internal.every_iff]
    let m := val ρ t
    have B : setAt s (h+1) (A.bar m) (h+1) = A.bar m := by simp [setAt,m]
    have f := bounds A B (R:=fun x => sat (push ρ x) p.form)
      (fun x => ih ((d.temp (Nat.le_succ h) (A.bar m)).next x) g₂)
    apply withTemp (t:=h+1) _ f.1
    intro x
    apply Shows.change (term_true A t (d.temp (Nat.le_succ h) x) (Nat.le_succ h) g₁)
    simp [setAt,m]

end
end F1PA.Span
