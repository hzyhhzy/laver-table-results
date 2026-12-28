import YarnI3.Maximal

/-! A proper filter extends to an ultrafilter. This is used only in the
Lean metatheory. Its elements are sets of finite realizations. -/
namespace YarnI3
open Maximal
noncomputable section

structure Proper {I : Type} (F : (I → Prop) → Prop) : Prop where
  full : F (fun _ => True)
  mono : ∀ {p q}, F p → (∀ i, p i → q i) → F q
  and : ∀ {p q}, F p → F q → F (fun i => p i ∧ q i)
  nonempty : ∀ {p}, F p → ∃ i, p i

structure Ultra (I : Type) where
  yes : (I → Prop) → Prop
  prop : Proper yes
  neg : ∀ p, ¬ yes p → yes fun i => ¬ p i

namespace Proper
variable {I : Type} {F : (I → Prop) → Prop} (f : Proper F)

def close (F : (I → Prop) → Prop) (P : I → Prop) (q : I → Prop) :=
  ∃ p, F p ∧ ∀ i, p i → P i → q i

include f
theorem adjoin {P : I → Prop} (good : ¬ F (fun i => ¬ P i)) : Proper (close F P) where
  full := ⟨_,f.full,fun _ _ _ => trivial⟩
  mono := fun ⟨p,h,k⟩ l => ⟨p,h,fun i b c => l i (k i b c)⟩
  and := by
    rintro _ _ ⟨p,h,k⟩ ⟨q,w,t⟩
    exact ⟨_,f.and h w,fun i b c => ⟨k i b.1 c,t i b.2 c⟩⟩
  nonempty := by
    rintro Q ⟨p,h,k⟩
    apply Classical.byContradiction
    exact fun e => good (f.mono h (fun i b c => e ⟨i,k i b c⟩))

theorem extend : ∃ u : Ultra I, Sub F u.yes := by
  let hull := fun (x : (I → Prop) → Prop) p => F p ∨ x p
  let P := fun x => Proper (hull x)
  have closed (C) (t : Chain C) (h : ∀ x, C x → P x) : P (Union C) := by
    have witness (p) (q : hull (Union C) p) :
        F p ∨ ∃ x, C x ∧ hull x p :=
      q.imp_right (fun ⟨x,b,d⟩ => ⟨x,b,.inr d⟩)
    have back (x) (g : C x) : Sub (hull x) (hull (Union C)) :=
      fun _ a => a.imp_right fun b => ⟨x,g,b⟩
    refine ⟨.inl f.full,?_,?_,?_⟩
    · intro p q hp l
      rcases witness _ hp with w|⟨x,g,w⟩
      · exact .inl (f.mono w l)
      exact back x g q ((h x g).mono w l)
    · intro p q hp hq
      rcases witness _ hp with a|⟨x,b,a⟩ <;> rcases witness _ hq with c|⟨y,d,c⟩
      · exact .inl (f.and a c)
      · exact back y d _ ((h y d).and (.inl a) c)
      · exact back x b _ ((h x b).and a (.inl c))
      rcases t x y b d with l|l
      · exact back y d _ ((h y d).and (a.imp_right (l _)) c)
      exact back x b _ ((h x b).and a (c.imp_right (l _)))
    intro p hp
    rcases witness _ hp with a|⟨x,b,a⟩
    · exact f.nonempty a
    exact (h x b).nonempty a
  obtain ⟨x,h,m⟩ := maximal P closed
  have neg (p) (a : ¬ hull x p) : hull x (fun i => ¬ p i) := by
    apply Classical.byContradiction
    intro no
    have add := h.adjoin no
    have inc : Sub (hull x) (close (hull x) p) :=
      fun q g => ⟨q,g,fun _ k _ => k⟩
    have eq : hull (close (hull x) p) = close (hull x) p :=
      Sub.eq (fun q k => k.elim (fun g => inc q (.inl g)) id) (fun q k => .inr k)
    have w : P (close (hull x) p) := by unfold P; rw [eq]; exact add
    exact a (.inr (m _ (fun _ g => inc _ (.inr g)) w p ⟨_,h.full,fun _ _ t => t⟩))
  exact ⟨⟨_,h,neg⟩,fun _ g => .inl g⟩

end Proper

namespace Ultra
variable {I : Type} (u : Ultra I) {p q : I → Prop}

theorem always (a : ∀ i, p i) : u.yes p := u.prop.mono u.prop.full (fun i _ => a i)
theorem mono (h : u.yes p) (k : ∀ i, p i → q i) : u.yes q := u.prop.mono h k
theorem and (a : u.yes p) (b : u.yes q) : u.yes (fun i => p i ∧ q i) := u.prop.and a b
theorem get (a : u.yes p) : ∃ i, p i := u.prop.nonempty a
theorem iff_and : u.yes (fun i => p i ∧ q i) ↔ u.yes p ∧ u.yes q :=
  ⟨fun h => ⟨u.mono h (fun _ a => a.1),u.mono h (fun _ a => a.2)⟩,
    fun h => u.and h.1 h.2⟩
theorem iff_neg : u.yes (fun i => ¬ p i) ↔ ¬ u.yes p := by
  refine ⟨?_,u.neg p⟩
  intro a b
  obtain ⟨_,g,f⟩ := u.get (u.and a b)
  exact g f
theorem iff_or : u.yes (fun i => p i ∨ q i) ↔ u.yes p ∨ u.yes q := by
  refine ⟨fun h => Classical.or_iff_not_imp_left.mpr fun a =>
    u.mono (u.and h (u.neg _ a)) (fun _ t => t.1.resolve_left t.2),?_⟩
  exact fun h => h.elim (fun hp => u.mono hp (fun _ => Or.inl))
    (fun hq => u.mono hq (fun _ => Or.inr))
theorem congr (g : ∀ i, p i ↔ q i) : u.yes p ↔ u.yes q :=
  ⟨fun h => u.mono h fun i => (g i).mp,fun h => u.mono h fun i => (g i).mpr⟩
theorem local_congr (g : u.yes (fun i => p i ↔ q i)) : u.yes p ↔ u.yes q :=
  ⟨fun h => u.mono (u.and g h) fun _ t => t.1.mp t.2,
   fun h => u.mono (u.and g h) fun _ t => t.1.mpr t.2⟩

end Ultra
end
end YarnI3
