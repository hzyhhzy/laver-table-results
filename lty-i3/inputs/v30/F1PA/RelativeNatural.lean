import F1PA.AdjacentFormula
/-! Small arithmetic and products remain in the rank. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt le_refl lt_succ_self)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}
variable [Ops M]
variable {θ δ η U V W R G H Y d q o s t : X}
variable {a' b' c' f' g' : X}
variable {B D F J K : X}
variable {A : Presentation r w M}
variable {α β γ δ' ρ σ τ φ χ ψ ζ ξ μ ν ι π : InSet r V}

namespace Frame
variable (L : Frame r V)
include L

theorem inhabited : ∃ x, r x V := by
  obtain ⟨θ,l,m⟩ := L.ht
  apply Classical.byContradiction
  intro h
  exact l.2.1 fun x p => h ⟨x,m.contains L.zf l.1.1 x p⟩

theorem zero_mem (h : Zero r x) : r x V := by
  obtain ⟨_,m⟩ := L.inhabited
  exact L.sub m fun _ p => (h _ p).elim

theorem inductive_set : Ind r V := by
  obtain ⟨x,h⟩ := F1PA.Sets.empty L.zf V
  refine ⟨⟨x,L.zero_mem h,h⟩,?_⟩
  intro y m
  obtain ⟨z,k⟩ := F1PA.Sets.succ L.zf y
  exact ⟨z,L.succ_mem m k,k⟩

theorem nat_mem (h : NatSet r x) : r x V := h V L.inductive_set

theorem ind (a : InSet r V) : Ind (Rel r V) a ↔ Ind r a.val := by
  constructor
  · rintro ⟨⟨x,m,e⟩,p⟩
    refine ⟨⟨_,m,(L.empty x).mp e⟩,?_⟩
    intro y h
    obtain ⟨z,t,q⟩ := p ⟨y,L.trans _ a.property _ h⟩ h
    exact ⟨_,t,(L.succ ..).mp q⟩
  rintro ⟨⟨x,m,e⟩,p⟩
  refine ⟨⟨⟨x,L.trans _ a.property _ m⟩,m,(L.empty _).mpr e⟩,?_⟩
  intro y h
  obtain ⟨z,t,q⟩ := p _ h
  exact ⟨⟨z,L.trans _ a.property _ t⟩,t,(L.succ ..).mpr q⟩

theorem omega_mem (low : r D V) (B : Frame r D) (e : Omega r w) : r w V :=
  L.sub low (fun x m => B.nat_mem ((e x).mp m))

theorem nat (low : r D V) (B : Frame r D) (a : InSet r V) :
    NatSet (Rel r V) a ↔ NatSet r a.val := by
  obtain ⟨w,e⟩ := omega_exists L.zf V
  have iw : Ind r w := by
    obtain ⟨x,h⟩ := F1PA.Sets.empty L.zf V
    refine ⟨⟨x,e.zero L.zf h,h⟩,?_⟩
    intro y m
    obtain ⟨z,k⟩ := F1PA.Sets.succ L.zf y
    exact ⟨z,e.next L.zf m k,k⟩
  exact ⟨fun h => (e _).mp (h ⟨w,L.omega_mem low B e⟩ ((L.ind _).mpr iw)),
    fun h t u => h _ ((L.ind t).mp u)⟩

theorem map_bound (u : r a V) (t : r b V) :
    ∃ C, r C V ∧ ∀ f, Maps r f a b → r f C := by
  obtain ⟨θ,l,m⟩ := L.ht
  obtain ⟨c,D,ct,p,h,k⟩ := m.both L.zf l u t
  have T := p.transitive (l.1.2.1 _ ct)
  obtain ⟨i,il,ci⟩ := l.2.2 _ ct
  obtain ⟨j,jl,ij⟩ := l.2.2 _ il
  obtain ⟨z,zl,jz⟩ := l.2.2 _ jl
  obtain ⟨P,R⟩ := m.lower L.zf l.1 il
  obtain ⟨Q,S⟩ := m.lower L.zf l.1 jl
  obtain ⟨W,F⟩ := m.lower L.zf l.1 zl
  refine ⟨W,m.member L.zf l.1 zl F,fun f g => F.lift L.zf (l.1.lower zl) jz S ?_⟩
  intro y yf
  obtain ⟨a',i',b',o⟩ := g.1.1 _ yf
  have x := T _ h _ i'
  have w' := T _ k _ (g.2 _ _ ⟨_,yf,o⟩)
  obtain ⟨_,_,s,e,q⟩ := o
  exact S.lift L.zf (l.1.lower jl) ij R (q.sub
    (R.lift L.zf (l.1.lower il) ci p (s.sub x x))
    (R.lift L.zf (l.1.lower il) ci p (e.sub x w')))

end Frame
end
end F1PA.Sets
