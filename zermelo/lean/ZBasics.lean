import ZSeparation
/-! Empty set, von Neumann successor, numbers, and ordered pairs in
    the language of membership and equality. No extra predicate symbols. -/
set_option autoImplicit false
namespace Zerm
namespace SF
variable {α : Type}

def zero (x : α) : SF α := all (neg (mem none (some x)))
def next (x y : α) : SF α :=
  all ((mem none (some y)).iffF ((mem none (some x)).disj (eq none (some x))))
def sub (x y : α) : SF α := all ((mem none (some x)).imp (mem none (some y)))
def ind (w : α) : SF α :=
  (ex ((zero none).conj (mem none (some w)))).conj
    (all ((mem none (some w)).imp
      (ex ((next (some none) none).conj (mem none (some (some w)))))))
def omega (w : α) : SF α :=
  (ind w).conj (all ((ind none).imp (sub (some w) none)))
def natural (x : α) : SF α := ex ((omega none).conj (mem (some x) none))

def double (x y a : α) : SF α :=
  all ((mem none (some a)).iffF ((eq none (some x)).disj (eq none (some y))))
def pair (x y p : α) : SF α :=
  ex (ex ((double (some (some x)) (some (some x)) (some none)).conj
    ((double (some (some x)) (some (some y)) none).conj
      (double (some none) none (some (some p))))))
def has (r x y : α) : SF α := ex ((mem none (some r)).conj (pair (some x) (some y) none))
end SF

namespace World
variable {α : Type} (W : World)

def Double (x y a : W.D) := ∀ t, W.mem t a ↔ t = x ∨ t = y
def Pair (x y p : W.D) := ∃ a b, W.Double x x a ∧ W.Double x y b ∧ W.Double a b p
def Has (r x y : W.D) := ∃ p, W.mem p r ∧ W.Pair x y p

theorem sat_zero (x : α) (e : α → W.D) :
    W.sat (SF.zero x) e ↔ W.Zero (e x) := W.sat_all ..
theorem sat_next (x y : α) (e : α → W.D) :
    W.sat (SF.next x y) e ↔ W.Next (e x) (e y) := by
  simp only [SF.next,sat_all,sat_iff,sat_disj,sat];rfl
theorem sat_sub (x y : α) (e : α → W.D) :
    W.sat (SF.sub x y) e ↔ W.Sub (e x) (e y) := by
  simp only [SF.sub,sat_all,sat_imp,sat];rfl
theorem sat_ind (w : α) (e : α → W.D) :
    W.sat (SF.ind w) e ↔ W.Ind (e w) := by
  simp only [SF.ind,sat_all,sat_imp,sat,sat_zero,sat_next];rfl
theorem sat_omega (w : α) (e : α → W.D) :
    W.sat (SF.omega w) e ↔ W.Omega (e w) := by
  simp only [SF.omega,sat,sat_ind,sat_all,sat_imp,sat_sub];rfl
theorem sat_natural (x : α) (e : α → W.D) :
    W.sat (SF.natural x) e ↔ W.Natural (e x) := by
  simp only [SF.natural,sat,sat_omega];rfl
theorem sat_double (x y z : α) (e : α → W.D) :
    W.sat (SF.double x y z) e ↔ W.Double (e x) (e y) (e z) := by
  simp only [SF.double,sat_all,sat_iff,sat_disj,sat];rfl
theorem sat_pair (x y p : α) (e : α → W.D) :
    W.sat (SF.pair x y p) e ↔ W.Pair (e x) (e y) (e p) := by
  simp only [SF.pair,sat,sat_double];rfl
theorem sat_has (r x y : α) (e : α → W.D) :
    W.sat (SF.has r x y) e ↔ W.Has (e r) (e x) (e y) := by
  simp only [SF.has,sat,sat_pair];rfl

variable {W} {x y u v p q : W.D}

theorem Double.inl (a : W.Double x y p) : W.mem x p := (a _).mpr (.inl rfl)
theorem Double.inr (a : W.Double x y p) : W.mem y p := (a _).mpr (.inr rfl)
theorem Double.one (a : W.Double x x p) (h : W.mem u p) : u = x :=
  ((a _).mp h).elim id id

theorem Pair.inLeft (a : W.Pair x y p) (h : W.mem u p) : W.mem x u := by
  obtain ⟨_,_,l,r,t⟩ := a
  rcases (t _).mp h with e|e
  · exact e.symm ▸ l.inl
  exact e.symm ▸ r.inl

theorem Pair.among (a : W.Pair x y p) (h : W.mem u p) (l : W.mem v u) :
    v = x ∨ v = y := by
  obtain ⟨_,_,e,f,t⟩ := a
  rcases (t _).mp h with g|g
  · exact .inl (e.one (g ▸ l))
  exact (f _).mp (g ▸ l)

theorem Pair.inj (a : W.Pair x y p) (b : W.Pair u v p) : x = u ∧ y = v := by
  have e : x = u := by
    obtain ⟨_,_,c,_,f⟩ := b
    exact c.one (a.inLeft f.inl)
  subst u
  have h : y = x ∨ y = v := by
    obtain ⟨_,_,_,c,f⟩ := a
    exact b.among f.inr c.inr
  have k : v = x ∨ v = y := by
    obtain ⟨_,_,_,c,f⟩ := b
    exact a.among f.inr c.inr
  exact ⟨rfl,h.elim (fun l => k.elim (fun m => l.trans m.symm) Eq.symm) id⟩

theorem pair_ex (h : W.Z) (x y : W.D) : ∃ p, W.Pair x y p := by
  obtain ⟨a,e⟩ := h.pair x x
  obtain ⟨b,f⟩ := h.pair x y
  obtain ⟨p,d⟩ := h.pair a b
  exact ⟨p,a,b,e,f,d⟩

theorem Pair.inPow (a : W.Pair x y p) {w s t : W.D}
    (e : W.mem x w) (f : W.mem y w)
    (h : ∀ z, W.mem z s ↔ W.Sub z w) (k : ∀ z, W.mem z t ↔ W.Sub z s) :
    W.mem p t := by
  apply (k _).mpr
  intro u r
  apply (h _).mpr
  intro v l
  exact (a.among r l).elim (fun j => j.symm ▸ e) (fun j => j.symm ▸ f)
end World
end Zerm
