import Transport

set_option autoImplicit false
namespace LaverCPS
variable {P X Y : Dom} {A B : Signs (P ⋄ X)} {U V : Ty (P ⋄ X)} {J G : Ty P} {g : Ty X}

theorem Sat.block {H : Ty (P ⋄ X)} (s : Sat H)
    (f : ∀ w (p : El P w) (x : El X w) t, H.holds w (p,x) t →
      U.bind.holds w p t ∧ U.holds w (p,x) t) : False :=
  s.clash (U.r+2) fun w hw p t _ hp a =>
    ⟨_,hw,Ty.call (f w p.1 p.2 t a).1 (avPair.mp hp).2 (f _ _ _ _ a).2⟩

theorem Sat.convert {H : Ty (P ⋄ X)} (s : Sat H)
    (f : ∀ w (p : El P w) (x : El X w) t, H.holds w (p,x) t →
      (arrow g U V).holds w p t ∧ g.holds w x t ∧ U.holds w (p,x) t) : Sat (H ⊓ₜ V) :=
  (s.branch V).resolve_right fun r => r.block (U:=g.sub (snd P X) ⊓ₜ (U ⊓ₜ ¬ₜ V)) fun w p x t a =>
    ⟨(f w p x t a.1).1,(f w p x t a.1).2.1,(f w p x t a.1).2.2,a.2⟩

theorem Signs.Good.pull (h : Signs.Good V A) (e : Map Y (P ⋄ X)) :
    Signs.Good (V.sub e) (A.sub e) := by
  constructor
  · intro s
    exact h.1 (s.forget fun w p _ hp a =>
      ⟨e.f w p,Nat.lt_of_le_of_lt (e.bound w p) hp,a⟩)
  · intro s
    exact h.2 (s.forget fun w p _ hp a =>
      ⟨e.f w p,Nat.lt_of_le_of_lt (e.bound w p) hp,a.1,
        unSubK A.a e a.2.1,unSubK A.b e a.2.2⟩)

theorem guardCert (s : Sat G) (h : Signs.Good (guarded G g) A) :
    Sat (G ⊓ₜ A.cert g) := by
  have u := (s.fresh (g.sub (snd P X) ⊓ₜ (A.a ⊓ₜ A.b))).resolve_left
    fun l => h.1 (l.mp fun _ _ _ a => ⟨⟨a.1,a.2.1⟩,a.2.2⟩)
  have v := (u.fresh (g.sub (snd P X) ⊓ₜ (¬ₜ A.a ⊓ₜ ¬ₜ A.b))).resolve_left
    fun l => h.2 (l.mp fun _ _ _ a => ⟨⟨a.1.1,a.2.1⟩,a.2.2⟩)
  exact v.mp fun _ _ _ a => ⟨a.1.1,a.1.2,a.2⟩

def sameSigns (B A : Signs P) :=
  (B.meet A.flip).flip.meet (A.meet B.flip).flip

theorem converted (h : Signs.Good (guarded J g) A)
    (s : Sat (J ⊓ₜ equivS g A B)) :
    Sat (J ⊓ₜ B.cert g ⊓ₜ (g.sub (snd P X) ⊓ₜ ¬ₜ (sameSigns B A).a).bind) := by
  let H := J ⊓ₜ equivS g A B
  have ha : Signs.Good (guarded H g) A :=
    ⟨fun k => h.1 (k.mp fun _ _ _ v => ⟨⟨v.1.1.1,v.1.2⟩,v.2⟩),
     fun k => h.2 (k.mp fun _ _ _ v => ⟨⟨v.1.1.1,v.1.2⟩,v.2⟩)⟩
  have hb : Signs.Good (guarded H g) B := by
    constructor
    · intro k
      have u := k.convert (g:=g) (U:=B.a) (V:=A.a) fun _ _ _ _ a => ⟨a.1.1.2.1.2,a.1.2,a.2.1⟩
      have v := u.convert (g:=g) (U:=B.b) (V:=A.b) fun _ _ _ _ a => ⟨a.1.1.1.2.2.2,a.1.1.2,a.1.2.2⟩
      exact ha.1 (v.mp fun _ _ _ a => ⟨a.1.1.1,a.1.2,a.2⟩)
    · intro k
      rcases ha.casesOnSat k (fun _ _ _ a => a.1) with u|u
      · exact u.block (U:=g.sub (snd P X) ⊓ₜ (A.a ⊓ₜ ¬ₜ B.a)) fun _ _ _ _ a => ⟨a.1.1.1.2.1.1,a.1.1.2,a.2,a.1.2.1⟩
      · exact u.block (U:=g.sub (snd P X) ⊓ₜ (A.b ⊓ₜ ¬ₜ B.b)) fun _ _ _ _ a => ⟨a.1.1.1.2.2.1,a.1.1.2,a.2,a.1.2.2⟩
  have hh : Signs.Good (guarded H g) (sameSigns B A) :=
    (hb.meet ha.flip).flip.meet (ha.meet hb.flip).flip
  rcases (guardCert s hb).fresh (g.sub (snd P X) ⊓ₜ ¬ₜ (sameSigns B A).a) with k|k
  · rcases hh.casesOnSat k (fun _ _ _ a => ⟨a.1.1,a.2.1⟩) with u|u
    · exact (u.collision (B:=(sameSigns B A).a) fun _ _ _ a => ⟨a.2,a.1.2.2⟩).elim
    rcases u.orK (A:=(B.meet A.flip).a) (B:=(A.meet B.flip).a)
      (fun _ _ _ a => a.2) with l|l
    · have v := l.takeK (A:=B.a ⊓ₜ A.b) fun _ _ _ a => a.2
      have r := v.convert (g:=g) (U:=B.a) (V:=A.a) fun _ _ _ _ a => ⟨a.1.1.1.1.1.2.1.2,a.1.1.1.2.1,a.2.1⟩
      exact (ha.1 (r.mp fun _ _ _ a =>
        ⟨⟨a.1.1.1.1.1.1,a.1.1.1.1.2.1⟩,a.2,a.1.2.2⟩)).elim
    · have v := l.takeK (A:=A.a ⊓ₜ B.b) fun _ _ _ a => a.2
      have r := v.convert (g:=g) (U:=B.b) (V:=A.b) fun _ _ _ _ a => ⟨a.1.1.1.1.1.2.2.2,a.1.1.1.2.1,a.2.2⟩
      exact (ha.1 (r.mp fun _ _ _ a =>
        ⟨⟨a.1.1.1.1.1.1,a.1.1.1.1.2.1⟩,a.1.2.1,a.2⟩)).elim
  · exact k.mp fun _ _ _ a => ⟨⟨a.1.1.1,a.1.2⟩,a.2⟩

theorem comprehend {X : Stage} {A : Signs (P ⋄ X.P)}
    (s : Sat G) (h : Signs.Good (guarded G X.g) A) (inc : Increasing X A) :
    Sat (G.wk (Power X) ⊓ₜ (literals P X).cert X.g ⊓ₜ
      (X.g.sub (snd (P ⋄ Power X) X.P) ⊓ₜ ¬ₜ
        (sameSigns (literals P X) (A.sub (dropY P X.P (Power X)))).a).bind) :=
  converted (h.pull (dropY P X.P (Power X))) (Realisation.realise s h inc)

#print axioms comprehend
end LaverCPS
