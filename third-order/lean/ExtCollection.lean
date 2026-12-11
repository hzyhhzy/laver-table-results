import Swap
set_option autoImplicit false
namespace Third
open Sort3
variable {g h : Ctx} {Γ : Hyps h} {y : V h f}

def spec (y : V h f) (a : Form (r::h)) :=
  Form.all r (.iffF (.has (.s y) .z) a)
def liftedSpec (y : V h f) (a : Form (r::h)) :=
  Form.all r (.iffF (belongs (.s y) .z) a)

theorem specUp {a : Form (r::h)} {k} (m : spec y a ∈ Γ) :
    spec (.s y) (a.ren (keepArg r k)) ∈ more k Γ :=
  more_mem k m

theorem atTop {a : Form (r::h)} {Δ : Hyps (r::h)} {u : V (r::h) f}
    (s : Open Δ) (m : spec u (a.ren (keepArg r r)) ∈ Δ) :
    Open (Form.iffF (.has u .z) a::Δ) := by
  have h : Open (Form.iffF (.has u .z) ((a.ren (keepArg r r)).atV .z)::Δ) :=
    s.every (u:=Form.iffF (.has (.s u) .z) (a.ren (keepArg r r))) m .z
  rw [again] at h
  exact h

theorem liftFam (a : Form (r::g)) (ρ : Ren g h) (s : Open Γ)
    (u : spec y ((tr a).ren (lift r ρ)) ∈ Γ)
    (v : (liftedSpec y ((tr a).ren (lift r ρ))).neg ∈ Γ) : False := by
  let B := (tr a).ren (lift r ρ)
  let x : V (r::h) r := .z
  let z : V (r::h) f := .s y
  let C := (belongs z x).iffF B
  have l : Open (C.neg :: more r Γ) := s.failAll (u:=C) v
  have m : spec z (B.ren (keepArg r r)) ∈ more r Γ := specUp u
  rcases l.failIff (a:=belongs z x) (b:=B) List.mem_cons_self with p|p
  · let Δ := belongs z x::B.neg::C.neg::more r Γ
    have i : spec z (B.ren (keepArg r r)) ∈ Δ := by simp [Δ,m]
    let H := (same (V.s (j:=r) x) .z).conj (.has (.s z) .z)
    have k := (p.fresh (u:=H) List.mem_cons_self).pair
      (a:=same (.s x) .z) (b:=.has (.s z) .z) List.mem_cons_self
    let L := B.ren (keepArg r r)
    let R := Form.has (V.s (j:=r) z) .z
    have m' : spec (V.s z) (L.ren (keepArg r r)) ∈ more r Δ := specUp i
    have t := atTop (a:=L) (u:=.s z) k
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m')))
    rcases t.split L with w|w
    · have nr : (B.up r).neg ∈ more r Δ := more_mem r (a:=B.neg) (by simp [Δ])
      let Θ := L::R.iffF L::same (.s x) .z::R::H::more r Δ
      have m₁ : L ∈ Θ := List.mem_cons_self
      have m₂ : (B.up r).neg ∈ Θ := by simp [Θ,nr]
      let α : Ren (r::g) (r::r::h) := fun v => keepArg r r (lift r ρ v)
      let β : Ren (r::g) (r::r::h) := fun v => V.s (lift r ρ v)
      unfold L B at m₁
      rw [Form.comp _ _ _ α (by intros;rfl)] at m₁
      unfold B at m₂
      rw [Form.liftUp] at m₂
      apply swap a w (ρ:=α) (σ:=β) _ m₁ m₂
      constructor
      · intro j;cases j;rfl
      · intro j;cases j;rfl
      · intro j;cases j with
        | z => exact Alias.sym (.atom (by simp [α,β,keepArg,lift,x]))
        | s => exact .refl _
    exact (w.agree (a:=R) (b:=L) (by simp [R])).1 (by simp [R]) List.mem_cons_self
  · have t := atTop (a:=B) (u:=z) p
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))
    rcases t.split (.has z .z) with w|w
    · exact direct w List.mem_cons_self (by simp [x])
    exact (w.agree (a:=.has z .z) (b:=B) (by simp)).2 (by simp) List.mem_cons_self

theorem liftCollection (a : Form (r::g)) {Γ : Hyps g} (s : Open Γ) :
    Open (tr (famDef a)::more f Γ) := by
  have w : Open (famDef (tr a)::more f Γ) := fun h => s (.collectF _ h)
  have eq : tr (famDef a) = liftedSpec .z ((tr a).ren (keepArg r f)) := by
    simp only [famDef,Form.all,Form.iffF,Form.imp,tr,tr_ren];rfl
  rw [eq]
  rcases w.split (liftedSpec .z ((tr a).ren (keepArg r f))) with l|l
  · exact l.sub (by intro b i; simp only [List.mem_cons] at *;grind only)
  exact (liftFam a (wk f) (y:=.z) l
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self).elim
end Third
