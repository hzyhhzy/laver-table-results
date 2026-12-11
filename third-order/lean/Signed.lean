import Forcing

set_option autoImplicit false
namespace LaverCPS
variable {P X : Dom} {A B D G L : Ty P}
theorem unSubK {w : Frame} {p : El P w} {t : SeqN} (a : Ty X) (f : Map P X)
    (h : (¬ₜ (a.sub f)).holds w p t) : (¬ₜ a).holds w (f.f w p) t := by
  intro j h1
  apply h j
  change a.holds w (f.f w ((P w).go j p)) _
  rw [f.act]; exact h1

namespace Sat

theorem withK (h : Sat G) (hn : ¬Sat (G ⊓ₜ A)) : Sat (G ⊓ₜ ¬ₜ A) :=
  (h.branch A).resolve_left hn

theorem takeK (h : Sat G) (f : ∀ w p t, G.holds w p t → (¬ₜ ¬ₜ A).holds w p t) :
    Sat (G ⊓ₜ A) :=
  (h.branch A).resolve_right fun k =>
    k.collision (B := ¬ₜ A) fun w p t v => ⟨v.2, f w p t v.1⟩

theorem takeB {E : Ty (P ⋄ X)} (h : Sat G)
    (f : ∀ w p t, G.holds w p t → (¬ₜ E.bind).holds w p t) : Sat (G.wk X ⊓ₜ E) :=
  (h.fresh E).resolve_right fun k =>
    k.collision (B := E.bind) fun w p t v => ⟨v.2, f w p t v.1⟩

theorem orK (h : Sat G)
    (f : ∀ w p t, G.holds w p t → (¬ₜ (¬ₜ A ⊓ₜ ¬ₜ B)).holds w p t) :
    Sat (G ⊓ₜ A) ∨ Sat (G ⊓ₜ B) := by
  rcases h.branch A with ha|ha
  · exact .inl ha
  rcases ha.branch B with hb|hb
  · exact .inr (hb.mp fun _ _ _ v => ⟨v.1.1,v.2⟩)
  exact False.elim (hb.collision (B := ¬ₜ A ⊓ₜ ¬ₜ B) fun w p t v =>
    ⟨⟨v.1.2,v.2⟩,f w p t v.1.1⟩)

theorem give {E : Ty (P ⋄ X)} (h : Sat G) (x : Map P X)
    (f : ∀ w p t, G.holds w p t → E.holds w (p,x.f w p) t) :
    Sat (G ⊓ₜ ¬ₜ E.bind) := by
  apply (h.branch E.bind).resolve_left
  intro a
  exact a.clash (E.r+2) fun w he p t _ hp v =>
    ⟨_,he,Ty.call v.2 (Nat.lt_of_le_of_lt (x.bound w p) hp) (f _ _ _ v.1)⟩

theorem callK {E : Ty (P ⋄ X)} (h : Sat G) (x : Map P X)
    (f : ∀ w p t, G.holds w p t → E.bind.holds w p t ∧ E.holds w (p,x.f w p) t) :
    False :=
  h.clash (E.r+2) fun w he p t _ hp v =>
    ⟨_,he,Ty.call (f w p t v).1 (Nat.lt_of_le_of_lt (x.bound w p) hp) (f _ _ _ v).2⟩
end Sat

structure Signs (P : Dom) where
  a : Ty P
  b : Ty P

namespace Signs
def flip (U : Signs P) : Signs P := ⟨U.b,U.a⟩
def sub (U : Signs X) (f : Map P X) : Signs P := ⟨U.a.sub f, U.b.sub f⟩
def meet (U V : Signs P) : Signs P := ⟨¬ₜ ¬ₜ (U.a ⊓ₜ V.a), ¬ₜ (¬ₜ U.b ⊓ₜ ¬ₜ V.b)⟩
def some (g : Ty X) (U : Signs (P ⋄ X)) : Signs P :=
  ⟨¬ₜ ((g.sub (snd P X) ⊓ₜ U.a).bind), (g.sub (snd P X) ⊓ₜ ¬ₜ U.b).bind⟩
def cert (U : Signs (P ⋄ X)) (g : Ty X) : Ty P :=
  (g.sub (snd P X) ⊓ₜ (U.a ⊓ₜ U.b)).bind ⊓ₜ
  (g.sub (snd P X) ⊓ₜ (¬ₜ U.a ⊓ₜ ¬ₜ U.b)).bind
def Good (L : Ty P) (U : Signs P) : Prop :=
  (¬Sat (L ⊓ₜ (U.a ⊓ₜ U.b))) ∧ (¬Sat (L ⊓ₜ (¬ₜ U.a ⊓ₜ ¬ₜ U.b)))

variable {U V : Signs P}
theorem Good.casesOnSat (h : Good L U) (s : Sat G)
    (f : ∀ w p t, G.holds w p t → L.holds w p t) :
    Sat (G ⊓ₜ U.a) ∨ Sat (G ⊓ₜ U.b) := by
  rcases s.branch U.a with a|a
  · exact .inl a
  rcases a.branch U.b with b|b
  · exact .inr (b.mp fun _ _ _ v => ⟨v.1.1,v.2⟩)
  exact (h.2 (b.mp fun w p t v => ⟨f w p t v.1.1, v.1.2,v.2⟩)).elim

theorem Good.flip (h : Good L U) : Good L U.flip :=
  ⟨fun s => h.1 (s.mp fun _ _ _ v => ⟨v.1,v.2.2,v.2.1⟩),
   fun s => h.2 (s.mp fun _ _ _ v => ⟨v.1,v.2.2,v.2.1⟩)⟩

theorem Good.meet (h : Good L U) (k : Good L V) : Good L (U.meet V) := by
  constructor
  · intro s
    have a := s.takeK (A := U.a ⊓ₜ V.a) fun _ _ _ v => v.2.1
    rcases a.orK (A := U.b) (B := V.b) (fun _ _ _ v => v.1.2.2) with b|b
    · exact h.1 (b.mp fun _ _ _ v => ⟨v.1.1.1,v.1.2.1,v.2⟩)
    · exact k.1 (b.mp fun _ _ _ v => ⟨v.1.1.1,v.1.2.2,v.2⟩)
  · intro s
    rcases h.casesOnSat s (fun _ _ _ v => v.1) with a|a
    · rcases k.casesOnSat a (fun _ _ _ v => v.1.1) with b|b
      · have d := b.takeK (A := ¬ₜ (U.a ⊓ₜ V.a)) fun _ _ _ v => v.1.1.2.1
        exact d.collision (B := U.a ⊓ₜ V.a) fun _ _ _ v => ⟨⟨v.1.1.2,v.1.2⟩,v.2⟩
      · have d := b.takeK (A := ¬ₜ U.b ⊓ₜ ¬ₜ V.b) fun _ _ _ v => v.1.1.2.2
        exact d.collision (B := V.b) fun _ _ _ v => ⟨v.1.2,v.2.2⟩
    · have d := a.takeK (A := ¬ₜ U.b ⊓ₜ ¬ₜ V.b) fun _ _ _ v => v.1.2.2
      exact d.collision (B := U.b) fun _ _ _ v => ⟨v.1.2,v.2.1⟩

theorem Good.some {U : Signs (P ⋄ X)} {g : Ty X}
    (h : Good (L.wk X ⊓ₜ g.sub (snd P X)) U) : Good L (U.some g) := by
  constructor
  · intro s
    have e := s.takeB (E := g.sub (snd P X) ⊓ₜ U.a) fun _ _ _ v => v.2.1
    rcases e.branch U.b with b|b
    · exact h.1 (b.mp fun _ _ _ v => ⟨⟨v.1.1.1,v.1.2.1⟩,v.1.2.2,v.2⟩)
    · exact b.clash ((U.some g).b.r) fun w he p t _ hp v =>
        ⟨_,he,Ty.call (E := g.sub (snd P X) ⊓ₜ ¬ₜ U.b)
          v.1.1.2.2 (avPair.mp hp).2 ⟨v.1.2.1,v.2⟩⟩
  · intro s
    have e := s.takeB (E := g.sub (snd P X) ⊓ₜ ¬ₜ U.b) fun _ _ _ v => v.2.2
    rcases e.branch U.a with a|a
    · have b := a.takeK (A := (g.sub (snd P X) ⊓ₜ U.a).bind.wk X) fun _ _ _ v => v.1.1.2.1
      exact b.clash ((U.some g).a.r) fun w he p t _ hp v =>
        ⟨_,Nat.le_trans (Nat.le_add_right _ 2) he,Ty.call (E := g.sub (snd P X) ⊓ₜ U.a)
          v.2 (avPair.mp hp).2 ⟨v.1.1.2.1,v.1.2⟩⟩
    · exact h.2 (a.mp fun _ _ _ v => ⟨⟨v.1.1.1,v.1.2.1⟩,v.2,v.1.2.2⟩)

theorem good_cert {U : Signs (P ⋄ X)} {g : Ty X} (x : Map P X)
    (f : ∀ w p t, L.holds w p t → (U.cert g).holds w p t ∧ g.holds w (x.f w p) t) :
    Good L (U.sub ((ident P).pair x)) := by
  constructor
  · intro h
    exact h.callK (E := g.sub (snd P X) ⊓ₜ (U.a ⊓ₜ U.b)) x fun w p t v =>
      ⟨(f w p t v.1).1.1,(f w p t v.1).2,v.2⟩
  · intro h
    exact h.callK (E := g.sub (snd P X) ⊓ₜ (¬ₜ U.a ⊓ₜ ¬ₜ U.b)) x fun w p t v =>
      ⟨(f w p t v.1).1.2,(f w p t v.1).2,unSubK U.a ((ident P).pair x) v.2.1,
        unSubK U.b ((ident P).pair x) v.2.2⟩
end Signs
end LaverCPS
