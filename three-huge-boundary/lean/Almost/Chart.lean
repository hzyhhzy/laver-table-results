import Almost.Measure
import Almost.Regularity
import Almost.Seed

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Ordinal Standard
variable {κ μ ν τ : Cardinal.{u}} {U : Points τ → Ultra (Set (Points τ))} {s : O}

structure Chart (κ μ ν : Cardinal.{u}) {τ : Cardinal.{u}}
    (U : Points τ → Ultra (Set (Points τ))) (s : O) where
  v : AlmostThreeHugeMeasure κ μ ν τ U
  hs : pos s = τ.ord
  e : Points τ → O
  he : StrictMono e
  er : range e = Iio s
  ep : ∀ i, pos (e i) = pos i
  W : Ultra (Set (Points τ))
  level : ∀ d, ∀ P : Set (Points τ) → Prop, (W.many (fun x => P (x ∩ Iio d)) ↔ (U d).many P)

namespace Chart
variable (C : Chart κ μ ν U s)

def D (x : Set (Points τ)) := C.e '' x
def H := push C.W C.D
include C in
theorem big : Large s := large_of_inaccessible C.hs C.v.inaccessible
theorem below (i : Points τ) : C.e i < s :=
  show C.e i ∈ Iio s by rw [← C.er]; exact mem_range_self i

include C in
theorem find {d : O} (hd : d < s) : ∃ i, C.e i = d := by
  change d ∈ range C.e
  rw [C.er]
  exact hd

theorem cut (x : Set (Points τ)) (d : Points τ) :
    C.D x ∩ Iio (C.e d) = C.D (x ∩ Iio d) := by
  ext a
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,lt⟩
    exact ⟨i,⟨hi,C.he.lt_iff_lt.mp lt⟩,rfl⟩
  · rintro ⟨i,⟨hi,hlt⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,C.he hlt⟩

theorem atLevel (d : Points τ) (P : Set O → Prop) :
    (C.H.many (fun x => P (x ∩ Iio (C.e d))) ↔ (U d).many fun x => P (C.D x)) := by
  change C.W.many (fun x => P (C.D x ∩ Iio (C.e d))) ↔ _
  simp_rw [C.cut]
  exact C.level d (fun x => P (C.D x))

theorem atBased {P : Set O → Prop} (d : Points τ)
    (p : ∀ x : Set O, P (x ∩ Iio (C.e d)) = P x) :
    (C.H.many P ↔ (U d).many fun x => P (C.D x)) := by
  have a := C.atLevel d P
  rw [funext p] at a
  exact a

theorem fine (i : O) (hi : i < s) : C.H.many (fun x => i ∈ x) := by
  obtain ⟨j,rfl⟩ := C.find hi
  obtain ⟨a,ha,lt⟩ := C.big.next hi
  obtain ⟨d,rfl⟩ := C.find ha
  have h := C.v.fine d j (C.he.lt_iff_lt.mp lt)
  have q := (C.atLevel d (fun x => C.e j ∈ x)).mpr
    ((U d).mono h fun x hx => ⟨j,hx,rfl⟩)
  exact C.H.mono q fun _ b => b.1

theorem complete {α : Type u} (h : #α < κ) (P : Set O → α → Prop)
    (p : Based s P) (v : ∀ i, C.H.many fun x => P x i) :
    C.H.many (fun x => ∀ i, P x i) := by
  obtain ⟨d,hd,a⟩ := p
  obtain ⟨t,rfl⟩ := C.find hd
  refine (C.atBased (P:=fun x => ∀ i, P x i) t (fun x => by rw [a x])).mpr ?_
  exact C.v.complete t α h (fun i => {x | P (C.D x) i})
    (fun i => (C.atBased (P:=fun x => P x i) t (fun x => by rw [a x])).mp (v i))

theorem diag (d : O) (hd : d < s) (P : Set O → O → Prop)
    (p : Based s P) (v : ∀ i, i < d → C.H.many (fun x => P x i)) :
    C.H.many (fun x => ∀ i, i < d → i ∈ x → P x i) := by
  obtain ⟨a,ha,b⟩ := p
  obtain ⟨t,ht⟩ := C.find (max_lt hd ha)
  have dt : d ≤ C.e t := (le_max_left _ _).trans_eq ht.symm
  have w := Based.widen b ((le_max_right _ _).trans_eq ht.symm)
  have r : (U t).many (fun x => ∀ i ∈ x, C.e i < d → P (C.D x) (C.e i)) := by
    apply C.v.normal t (fun i => {x | C.e i < d → P (C.D x) (C.e i)})
    intro i _
    by_cases e : C.e i < d
    · have l := (C.atBased (P:=fun x => P x (C.e i)) t
        (fun x => by rw [w x])).mp (v _ e)
      exact (U t).mono l fun x hx _ => hx
    · exact (U t).pure fun _ h => (e h).elim
  have q := (C.atLevel t (fun x => ∀ i, i < d → i ∈ x → P x i)).mpr (by
    apply (U t).mono r
    rintro x hx _ h ⟨i,hi,rfl⟩
    exact hx i hi h)
  refine C.H.mono q fun x hx i hi mem => ?_
  rw [← w x]
  exact hx _ hi ⟨mem,hi.trans_le dt⟩

include C in
theorem spos : ⊥ < s := by
  obtain ⟨_,lt,_⟩ := point ((ord_lt_ord.mpr C.v.three).trans_eq C.hs.symm)
  exact bot_le.trans_lt lt

def seed : Seed O where
  s := s
  big := C.big
  pos := C.spos
  U := C.H
  fine := C.fine
  count P h v := by
    have e : #(ULift.{u} ℕ) ≤ ℵ₀ := mk_le_aleph0
    have a := C.complete (e.trans_lt C.v.uncountable)
      (fun x (i : ULift.{u} ℕ) => P x i.down)
      (h.comp (fun g (i : ULift.{u} ℕ) => g i.down)) (fun i => v i.down)
    exact C.H.mono a fun x hx i => hx ⟨i⟩
  diag := C.diag

end Chart
end ThreeHuge.Almost
