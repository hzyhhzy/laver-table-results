import YarnI3.Universal

/-! Every actual comparison is accompanied by a pure proof using the
specific two alternating numeral slots of the upstream tape reader. -/
namespace YarnI3.Universal
open F1PA.Sets
open LTF.B (Fm holds_andF holds_orF holds_iffF holds_exF)
open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers (andF iffF orF exF)
open LTF.A.Model (Ops num)
open LTF.HUGE.Finite
open LTF.HUGE.Rows (TheoremAt plain)
open LTF.B.FromTape.Source (impS)
open LTF.HUGE.Standard (completeness)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

def stepName (j i : Nat) : Fm :=
  .all 2 (iffF (.mem 2 i) (orF (.mem 2 j) (.eq 2 j)))

def nameFm : Nat → Nat → Fm
  | 0,i => .all 2 (.neg (.mem 2 i))
  | n+1,i => exF (1-i) (andF (nameFm n (1-i)) (stepName (1-i) i))

variable {M X : Type} {i j : Nat}

def Provable [Ops M] (r : M) :=
  LTF.A.Model.Sequence.Prov (LTF.HUGE.Rows.row plain) r

def Name [Ops M] (x i p : M) := Provable (LTF.H.pack 4 [x,i,p])

theorem name_provable (n i : Nat) (l : i < 2) : Name n i (nameFm n i).code := by
  induction n generalizing i with
  | zero =>
    apply LTF.Transfer.Tapes.close (LTF.HUGE.Rows.finite plain)
    exact .inl (.inr (.inr (.inr (.inr ⟨0,i,_,rfl,l,.inl ⟨rfl,rfl⟩⟩))))
  | succ n ih =>
    apply LTF.Transfer.Tapes.close (LTF.HUGE.Rows.finite plain)
    have e : i + (1-i) = 1 := by omega
    exact .inl (.inr (.inr (.inr (.inr ⟨n+1,i,_,rfl,l,.inr
      ⟨n,1-i,(nameFm n (1-i)).code,rfl,e,ih _ (by omega),rfl⟩⟩))))

theorem step_truth {r : X → X → Prop} (s : Nat → X) (g : i < 2) (k : j < 2) :
    Holds r s (stepName j i) ↔ Succ r (s j) (s i) := by
  have a : i ≠ 2 := Nat.ne_of_lt g
  have b : j ≠ 2 := Nat.ne_of_lt k
  simp [stepName,Holds,holds_iffF,holds_orF,setAt,a,b,Succ]

theorem name_truth (A : World X) (n : Nat) (s : Nat → X) (l : i < 2) :
    Holds A.rel s (nameFm n i) ↔ s i = numeral A n := by
  induction n generalizing i s with
  | zero =>
    have a := Nat.ne_of_lt l
    have e : Holds A.rel s (nameFm 0 i) ↔ F1PA.Sets.Empty A.rel (s i) := by
      simp [nameFm,Holds,setAt,a,F1PA.Sets.Empty]
    exact e.trans ⟨fun v => v.unique A.U (numeral_zero A),fun v => v.symm ▸ numeral_zero A⟩
  | succ n ih =>
    have a : 1-i < 2 := by omega
    have b : i ≠ 1-i := by omega
    rw [nameFm,holds_exF]
    simp only [holds_andF,ih _ a,step_truth _ l a,setAt,↓reduceIte,ite_eq_right b]
    constructor
    · rintro ⟨_,rfl,h⟩
      exact h.unique A.U (numeral_succ A n)
    exact fun e => ⟨_,rfl,e.symm ▸ numeral_succ A n⟩

def Confirm [Ops M] (q x y : M) :=
  ∃ a b, Name x (num 0) a ∧ Name y (num 1) b ∧
    TheoremAt plain (impS a (impS b q))

theorem confirm {D : Presentation} (x y : D.Elem) (p : D.lt y x) :
    Confirm (edge D).code x.val y.val := by
  refine ⟨_,_,name_provable x.val 0 (by decide),name_provable y.val 1 (by decide),?_⟩
  change LTF.HUGE.Standard.Proved
    (.imp (nameFm x.val 0) (.imp (nameFm y.val 1) (edge D)))
  apply completeness
  intro X r U s
  obtain ⟨w,h⟩ := omega_exists U (s 0)
  let A : World X := ⟨r,w,U,h⟩
  intro a b
  have u := (name_truth A x.val s (i := 0) (by decide)).mp a
  have v := (name_truth A y.val s (i := 1) (by decide)).mp b
  apply (edge_true D).mpr
  unfold Edge
  rw [u,v]
  exact ⟨(Presentation.dom_standard A D _).mpr x.property,
    (Presentation.dom_standard A D _).mpr y.property,
    (Presentation.less_standard A D _ _).mpr p⟩

end
end YarnI3.Universal
