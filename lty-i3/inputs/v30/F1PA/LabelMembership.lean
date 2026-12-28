import F1PA.LabelWell
/-! Extensional membership on representatives. The witnesses in the
definition are actual row members. Natural equality of ordinary labels
is never substituted for bisimilarity in membership. -/
namespace F1PA.Labels
open F1PA.Reading
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {X Y M : Type} {x y z a b c d u v s t p q w : X}

namespace Board
variable (B : Board X)

def Member (x y : X) := ∃ u, B.child u y ∧ B.Sim x u
def Subset (x y : X) := ∀ z, B.Member z x → B.Member z y

namespace Rich
variable {B} (H : B.Rich)
include H

theorem mem (p : B.child x y) : B.Member x y := ⟨x,p,H.refl _⟩

theorem congr (p : B.Sim x u) (q : B.Sim y v) (m : B.Member x y) : B.Member u v := by
  obtain ⟨a,e,w⟩ := m
  obtain ⟨b,f,t⟩ := (back_forth q).1 _ e
  exact ⟨_,f,H.trans (H.symm p) (H.trans w t)⟩

theorem respects (p : B.Sim x u) (q : B.Sim y v) : B.Member x y ↔ B.Member u v :=
  ⟨H.congr p q,H.congr (H.symm p) (H.symm q)⟩

theorem ext (h : ∀ z, B.Member z x ↔ B.Member z y) : B.Sim x y := by
  apply H.iff_matches.mpr
  refine ⟨fun a r => (h a).mp (H.mem r),?_⟩
  intro b r
  obtain ⟨a,p,k⟩ := (h b).mpr (H.mem r)
  exact ⟨a,p,H.symm k⟩

theorem mem_good (p : B.W y) (m : B.Member x y) : B.W x := by
  obtain ⟨_,v,s⟩ := m
  exact (H.invariant s).mpr (H.hereditary p v)

theorem simple_ext (p : B.W x) (q : B.W y)
    (h : ∀ z, B.W z → (B.Member z x ↔ B.Member z y)) : B.Sim x y :=
  H.ext fun _ => ⟨fun m => (h _ (H.mem_good p m)).mp m,fun m => (h _ (H.mem_good q m)).mpr m⟩

theorem empty (x : X) : ∃ t, B.W t ∧ ∀ y, ¬B.Member y t := by
  obtain ⟨t,r⟩ := H.nil x
  exact ⟨t,good (fun _ e => (r _ e).elim),fun _ ⟨_,e,_⟩ => r _ e⟩

theorem pairing (p : B.W x) (q : B.W y) :
    ∃ t, B.W t ∧ ∀ z, B.Member z t ↔ B.Sim z x ∨ B.Sim z y := by
  obtain ⟨t,m⟩ := H.pair x y
  refine ⟨t,good ?_,fun z => ⟨?_,?_⟩⟩
  · exact fun u g => ((m u).mp g).elim (fun e => e.symm ▸ p) (fun e => e.symm ▸ q)
  · rintro ⟨u,g,h⟩
    rcases (m _).mp g with rfl|rfl
    · exact Or.inl h
    exact Or.inr h
  rintro (g|g)
  · exact ⟨x,(m x).mpr (.inl rfl),g⟩
  exact ⟨y,(m y).mpr (.inr rfl),g⟩

theorem successor (p : B.W x) :
    ∃ t, B.W t ∧ ∀ z, B.Member z t ↔ B.Member z x ∨ B.Sim z x := by
  obtain ⟨t,m⟩ := H.insert x x
  refine ⟨t,good ?_,fun z => ⟨?_,?_⟩⟩
  · exact fun u g => ((m _).mp g).elim (fun e => e.symm ▸ p) (H.hereditary p)
  · rintro ⟨u,g,h⟩
    rcases (m _).mp g with rfl|r
    · exact Or.inr h
    exact Or.inl ⟨_,r,h⟩
  rintro (⟨u,g,h⟩|h)
  · exact ⟨u,(m u).mpr (.inr g),h⟩
  exact ⟨x,(m x).mpr (.inl rfl),h⟩

theorem unions (p : B.W x) :
    ∃ t, B.W t ∧ ∀ z, B.Member z t ↔ ∃ y, B.Member y x ∧ B.Member z y := by
  obtain ⟨t,m⟩ := H.union x
  refine ⟨t,good ?_,fun z => ⟨?_,?_⟩⟩
  · intro y e
    obtain ⟨_,h,f⟩ := (m _).mp e
    exact H.hereditary (H.hereditary p h) f
  · rintro ⟨u,e,h⟩
    obtain ⟨y,k,w⟩ := (m _).mp e
    exact ⟨_,H.mem k,_,w,h⟩
  rintro ⟨y,⟨b,l,g⟩,r⟩
  obtain ⟨u,h,k⟩ := H.congr (H.refl _) g r
  exact ⟨u,(m _).mpr ⟨b,l,h⟩,k⟩

theorem foundation (p : B.W x) (e : B.Member y x) :
    ∃ t, B.Member t x ∧ ∀ z, B.Member z t → ¬B.Member z x := by
  have m : B.unary (fun z => B.Member z x) := by
    unfold unary Member Sim Bisim Matches rel
    row_formula
  obtain ⟨t,h,k⟩ := H.minimal m (fun _ => H.mem_good p) e
  refine ⟨t,h,?_⟩
  rintro z ⟨a,f,g⟩ v
  exact k a f (H.congr g (H.refl _) v)

end Rich
end Board

end
end F1PA.Labels

