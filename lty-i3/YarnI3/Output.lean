import YarnI3.Spend

/-! Name any requested output sort by a projection onto it. Density may be pulled back along an arbitrary input map. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace Domain.Map

def Onto (f : Map P Q) :=
  ∀ (W : Scene H) (i : W.Ix) u, u < W.cap i →
    ∀ y, (Q W).ok i u y → ∃ x, (P W).ok i u x ∧ (f W).fn x = y

theorem onto_first (p : Q.Populated) : Onto (P.first Q) := by
  intro W i u l y h
  obtain ⟨x,g⟩ := p W i u l
  exact ⟨(y,x),⟨h,g⟩,rfl⟩

theorem onto_second (p : P.Populated) : Onto (P.second Q) := by
  intro W i u l y h
  obtain ⟨x,g⟩ := p W i u l
  exact ⟨(x,y),⟨g,h⟩,rfl⟩

theorem onto_one (P : Domain H) : Onto (component (n := 1) P 0) :=
  fun _ _ _ _ y h => ⟨fun _ => y,fun _ => h,rfl⟩

theorem Onto.trans {f : Map S P} {g : Map P Q} (p : Onto f) (q : Onto g) : Onto (.comp g f) := by
  intro W i u l y h
  obtain ⟨x,a,e⟩ := q W i u l y h
  obtain ⟨z,b,k⟩ := p W i u l x a
  exact ⟨z,b,(congrArg (g W).fn k).trans e⟩

def combine (f : Map S P) (g : Map T Q) : Map (S.prod T) (P.prod Q) :=
  .pair (.comp f (S.first T)) (.comp g (S.second T))

end Domain.Map

namespace Marked
variable {B : Marked (P.prod Q)}

theorem Dense.adapt (b : Dense B) (f : Domain.Map S P) {g : Domain.Map T Q}
    (h : Domain.Map.Onto g) : Dense (B.pull (Domain.Map.combine f g)) := by
  intro Z z A a n
  obtain ⟨⟨W,i,C,⟨x,y⟩,u,d,m,⟨gx,gy⟩⟩,R,r,c,q⟩ := b (.comp f z) A a n
  obtain ⟨w,t,e⟩ := h W i (C 0 0) (inside (m.1 0 (Nat.zero_le _)).column (Nat.zero_le _)) y gy
  refine ⟨⟨W,i,C,(x,w),u,d,m,⟨gx,t⟩⟩,R,r,c,?_⟩
  change B.holds W i n C R ((f W).fn ((z W).fn x),(g W).fn w)
  rw [e]
  exact q

end Marked

namespace Coordinated
variable (u : Coordinated P)

def holds (v : Argument P Q) (A : Marked Q) :=
  u.yes (fun a => A.holds a.W a.i a.n a.C a.R (v.value a.toSample))

theorem produce (v : Argument P Q) {B : Marked (Q.prod S)} (b : Marked.Dense B)
    {g : Domain.Map P S} (h : Domain.Map.Onto g) :
    ∃ x : Name P, u.yes (fun a => B.holds a.W a.i a.n a.C a.R
      (v.value a.toSample,(g a.W).fn (a.read x))) := by
  obtain ⟨y,k⟩ := u.realize _ (b.adapt v.run ((Domain.Map.onto_one P).trans h)) v.names
  exact ⟨y 0,k⟩

theorem produce_if (v : Argument P Q) {B : Marked (Q.prod S)} {t : Request Q}
    {c : Nat} (b : B.Spend c t) {g : Domain.Map P S} (h : Domain.Map.Onto g)
    (p : S.Populated) (a : u.rapid.check v t) :
    ∃ x : Name P, u.yes (fun r => B.holds r.W r.i r.n r.C r.R
      (v.value r.toSample,(g r.W).fn (r.read x))) := by
  obtain ⟨x,k⟩ := u.produce v (b.conditional p) h
  refine ⟨x,u.mono (u.and k (show u.yes (fun r => (t.test r.W).holds r.i r.U
    (v.value r.toSample)) from a)) ?_⟩
  rintro r ⟨e,f⟩
  rcases e with z|⟨l,no⟩
  · exact z
  exact ((t.test r.W).conflict (lower (r.o.block.1 0 (Nat.zero_le _)).column l)
    (v.ok r.toSample) f no).elim

end Coordinated

end
end YarnI3
