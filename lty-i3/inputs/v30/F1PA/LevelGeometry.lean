import F1PA.AlgebraReturn

/-! Ranks at different heights agree even if they were obtained from
different internal hierarchies. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
variable {X M I J : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}

open LTF.A.Model (add mul lt_irrefl le_refl zero_le lt_succ lt_of_lt_of_le
 lt_of_le_of_lt le_of_lt lt_succ_self zero_lt_succ le_trans le_of_not_lt not_lt_of_le lt_trans)
variable [Ops M] {A : Presentation r w M}

variable {θ δ η U V W R T' G H Y d q o s t : X}

theorem Level.unique (Zf : PureZF r) (tr : Trans r θ) (a : Level r θ U)
    (b : Level r θ V) : U = V := by
  obtain ⟨d,f,sd,F,fu,h⟩ := a
  obtain ⟨e,g,se,G,gv,k⟩ := b
  apply Classical.byContradiction
  intro bad
  obtain ⟨C,H⟩ := cut_Diff Zf d f g
  obtain ⟨t,tc,first⟩ := foundation Zf ((H _).mpr ⟨sd.self,U,V,fu,gv,bad⟩)
  obtain ⟨td,u,v,pu,pv,ne⟩ := (H _).mp tc
  have small {i : X} (it : r i t) : r i θ := by
    rcases (sd _).mp td with p|rfl
    · exact tr _ p _ it
    exact it
  apply ne
  apply ext Zf
  intro x
  rw [h _ _ pu,k _ _ pv]
  constructor
  · rintro ⟨i,it,w,q,m⟩
    obtain ⟨z,p⟩ := G.get (se.sub _ (small it))
    have eq : w = z := Classical.byContradiction fun n =>
      first i it ((H _).mpr ⟨sd.sub _ (small it),w,z,q,p,n⟩)
    exact ⟨_,it,_,p,eq ▸ m⟩
  rintro ⟨i,it,w,q,m⟩
  obtain ⟨z,p⟩ := F.get (sd.sub _ (small it))
  have eq : z = w := Classical.byContradiction fun n =>
    first i it ((H _).mpr ⟨sd.sub _ (small it),z,w,p,q,n⟩)
  exact ⟨_,it,_,p,eq.symm ▸ m⟩

theorem Level.below (Zf : PureZF r) (ord : Ordinal r θ) (L : Level r θ U)
    (h : r δ θ) (D : Level r δ V) : Sub r V U := by
  obtain ⟨f,F⟩ := L.ladder
  obtain ⟨y,p⟩ := F.get h
  have eq := D.unique Zf (ord.2.1 _ h) (F.lower Zf ord h p)
  exact eq.symm ▸ F.subset ord.1 h p

theorem Level.lower (Zf : PureZF r) (ord : Ordinal r θ) (L : Level r θ U)
    (h : r δ θ) : ∃ V, Level r δ V := by
  obtain ⟨f,F⟩ := L.ladder
  obtain ⟨y,p⟩ := F.get h
  exact ⟨y,F.lower Zf ord h p⟩

theorem Level.lift (Zf : PureZF r) (ord : Ordinal r θ) (L : Level r θ U)
    (h : r δ θ) (D : Level r δ V) (hx : Sub r x V) : r x U := by
  obtain ⟨f,F⟩ := L.ladder
  obtain ⟨y,p⟩ := F.get h
  have eq := D.unique Zf (ord.2.1 _ h) (F.lower Zf ord h p)
  exact (F.levels _ _ F.root _).mpr ⟨_,h,_,p,eq ▸ hx⟩

theorem Ordinal.lower (o : Ordinal r θ) (h : r δ θ) : Ordinal r δ :=
  ⟨o.2.1 _ h,fun x p => o.2.1 _ (o.1 _ h x p),fun x p y q =>
    o.2.2 _ (o.1 _ h x p) _ (o.1 _ h y q)⟩

theorem Level.down (Zf : PureZF r) (lim : Limit r θ) (L : Level r θ U) (h : r x U) :
    ∃ a V, r a θ ∧ Level r a V ∧ r x V := by
  obtain ⟨f,F⟩ := L.ladder
  obtain ⟨i,it,u,p,s⟩ := (F.levels _ _ F.root _).mp h
  obtain ⟨a,at',ia⟩ := lim.2.2 _ it
  obtain ⟨v,q⟩ := F.get at'
  exact ⟨a,v,at',F.lower Zf lim.1 at' q,(F.levels _ _ q _).mpr ⟨i,ia,u,p,s⟩⟩

theorem Level.both (Zf : PureZF r) (lim : Limit r θ) (L : Level r θ U)
    (h : r x U) (k : r y U) : ∃ a V, r a θ ∧ Level r a V ∧ r x V ∧ r y V := by
  obtain ⟨a,u,at',A,hx⟩ := L.down Zf lim h
  obtain ⟨b,v,bt,B,hy⟩ := L.down Zf lim k
  rcases lim.1.2.2 _ at' _ bt with t|t|t
  · exact ⟨b,v,bt,B,B.below Zf (lim.1.lower bt) t A _ hx,hy⟩
  · subst a
    have e := A.unique Zf (lim.1.2.1 _ bt) B
    exact ⟨b,v,bt,B,e ▸ hx,hy⟩
  exact ⟨a,u,at',A,hx,A.below Zf (lim.1.lower at') t B _ hy⟩

def Rectangle (r : X → X → Prop) (V q : X) :=
  ∃ x y, r x V ∧ r y V ∧ OP r q x y

theorem Level.space (Zf : PureZF r) (lim : Limit r θ) (L : Level r θ U)
    (h : r δ θ) (D : Level r δ V) :
    ∃ W, (∀ q, Rectangle r V q → r q W) ∧ Sub r W U ∧ (∀ z, Sub r z W → r z U) := by
  obtain ⟨a,ah,da⟩ := lim.2.2 _ h
  obtain ⟨b,bh,ab⟩ := lim.2.2 _ ah
  obtain ⟨P,p⟩ := L.lower Zf lim.1 ah
  obtain ⟨Q,q⟩ := L.lower Zf lim.1 bh
  refine ⟨Q,?_,L.below Zf lim.1 bh q,fun z m => L.lift Zf lim.1 bh q m⟩
  rintro t ⟨x,y,hx,hy,a,b,u,v,pair⟩
  exact q.lift Zf (lim.1.lower bh) ab p (pair.sub
    (p.lift Zf (lim.1.lower ah) da D (u.sub hx hx))
    (p.lift Zf (lim.1.lower ah) da D (v.sub hx hy)))

theorem Pair.unique (Zf : PureZF r) (h : Pair r x a b) (k : Pair r y a b) : x = y :=
  ext Zf fun z => (h z).trans (k z).symm

theorem OP.unique (Zf : PureZF r) (h : OP r x a b) (k : OP r y a b) : x = y := by
  obtain ⟨u,v,p,q,l⟩ := h
  obtain ⟨m,n,s,t,w⟩ := k
  rw [p.unique Zf s,q.unique Zf t] at l
  exact l.unique Zf w

end
end F1PA.Sets
