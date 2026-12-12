import ZPower
/-! Pairing by copying one graph above the whole support of another. -/
set_option autoImplicit false
namespace Zerm.Deck
open Ctx
variable (A : Deck)
def Copy (d x u : A.D) :=
  A.low x d ∧ A.atLine u d ∧ ∀ t, A.P u t ↔ t = x
variable {A} {x y u d : A.D}

theorem twoCopy (d : A.D) : A.Two (A.Copy d) := by
  intro Γ x y a b
  unfold Copy
  refine (oneLow d a).and ((oneLine d b).and ?_)
  apply df.all
  exact (df.edge (Γ.old b) Γ.last).iff (df.eq Γ.last (Γ.old a))

theorem copyExists (l : A.low x d) : ∃ u, A.Copy d x u := by
  obtain ⟨u,p,t⟩ := rowAt (oneEq x) (A.notBase l) (by rintro _ rfl; exact l)
  exact ⟨u,l,p,t⟩
theorem Copy.inj (a : A.Copy d x u) (b : A.Copy d y u) : x = y :=
  (b.2.2 _).mp ((a.2.2 _).mpr rfl)

def Copied (H : A.Graph) (d u v : A.D) :=
  ∃ x y, A.Copy d x u ∧ A.Copy d y v ∧ A.E H.r x y
theorem twoCopied (H : A.Graph) (d : A.D) : A.Two (Copied H d) := by
  intro Γ u v a b
  unfold Copied
  apply df.ex
  apply df.ex
  exact (twoCopy d (Γ.ext.old Γ.last) (Γ.ext.old (Γ.old a))).and
    ((twoCopy d Γ.ext.last (Γ.ext.old (Γ.old b))).and
      (twoE H.r (Γ.ext.old Γ.last) Γ.ext.last))

theorem Copied.whereAt {H : A.Graph} {v} (h : Copied H d u v) :
    A.atLine u d ∧ A.atLine v d := by
  obtain ⟨_,_,p,q,_⟩ := h
  exact ⟨p.2.1,q.2.1⟩

theorem copiedMin (H : A.Graph) {P : A.D → Prop} (d : A.D) (p : A.One P)
    (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → ¬Copied H d y x := by
  let Q := fun x => ∃ u, P u ∧ A.Copy d x u
  have q : A.One Q := by
    intro Γ x b
    unfold Q
    apply df.ex
    exact (p Γ.last).and (twoCopy d (Γ.old b) Γ.last)
  by_cases a : ∃ x, Q x
  · have s : A.Small Q := (smallLow d).sub (by rintro x ⟨_,_,k⟩;exact k.1)
    obtain ⟨x,⟨u,c,k⟩,m⟩ := H.wf.min q s a
    refine ⟨u,c,?_⟩
    rintro y t ⟨z,x',v,f,r⟩
    exact m z ⟨y,t,v⟩ ((f.inj k) ▸ r)
  obtain ⟨x,u⟩ := h
  refine ⟨x,u,?_⟩
  rintro _ _ ⟨_,y,_,e,_⟩
  exact a ⟨y,x,u,e⟩

theorem merge (G H : A.Graph) (a : A.low G.r d) (b : A.low H.r d) :
    ∃ J : A.Graph, (∀ x, A.low x d → make G x = make J x) ∧
      (∀ y u, A.Copy d y u → make H y = make J u) := by
  let R := fun x y => A.E G.r x y ∨ Copied H d x y
  have t : A.Two R := fun {_ _ _} u v => (twoE G.r u v).or (twoCopied H d u v)
  have s := (smallLow G.r).or (smallLine d)
  have dis (u) (l : A.low u d) : ¬A.atLine u d :=
    fun p => A.irr d ((A.move p d).1.mp l)
  obtain ⟨J,e⟩ := graph t s s (by
    rintro x y (h|h)
    · exact ⟨.inl h.low.1,.inl h.low.2⟩
    · exact ⟨.inr h.whereAt.1,.inr h.whereAt.2⟩) (by
      intro F p _ h
      by_cases v : ∃ x, F x ∧ A.low x d
      · obtain ⟨x,⟨i,j⟩,m⟩ := G.wf.min (p.and (oneLow d))
          ((smallLow d).sub fun _ w => w.2) v
        refine ⟨x,i,?_⟩
        rintro y k (l|l)
        · exact m _ ⟨k,A.trans l.low.1 a⟩ l
        exact dis x j l.whereAt.2
      obtain ⟨x,i,j⟩ := copiedMin H d p h
      refine ⟨x,i,?_⟩
      rintro y k (l|l)
      · exact v ⟨x,i,A.trans l.low.2 a⟩
      exact j y k l)
  refine ⟨J,?_,?_⟩
  · intro x l
    apply (eq_iff ..).mpr
    have f : A.Two (fun y z => y = z ∧ A.low y d) :=
      fun {_ _ _} u v => (df.eq u v).and (oneLow d u)
    refine coind f ?_ ⟨rfl,l⟩
    rintro y _ ⟨rfl,k⟩
    constructor
    · exact fun z h => ⟨z,(e ..).mpr (.inl h),rfl,A.trans h.low.1 a⟩
    intro z h
    have q := ((e ..).mp h).resolve_right fun g => dis _ k g.whereAt.2
    exact ⟨z,q,rfl,A.trans q.low.1 a⟩
  intro y u c
  apply (eq_iff ..).mpr
  refine coind (twoCopy d) ?_ c
  intro z v t
  constructor
  · intro x h
    obtain ⟨w,j⟩ := copyExists (A.trans h.low.1 b)
    exact ⟨w,(e ..).mpr (.inr ⟨x,z,j,t,h⟩),j⟩
  intro w g
  obtain ⟨x,i,p,k,h⟩ := ((e ..).mp g).resolve_left (fun q => fresh a t.2.1 q.low.2)
  exact ⟨x,(k.inj t) ▸ h,p⟩

theorem pairing (X Y : A.Set) : ∃ Z, ∀ W, mem W Z ↔ W = X ∨ W = Y := by
  obtain ⟨G,x,rfl⟩ := express X
  obtain ⟨H,y,rfl⟩ := express Y
  obtain ⟨r,k,l⟩ := A.up G.r H.r
  obtain ⟨s,h,i⟩ := A.up x y
  obtain ⟨d,m,n⟩ := A.up r s
  obtain ⟨J,f,g⟩ := merge G H (A.trans k m) (A.trans l m)
  obtain ⟨u,v⟩ := copyExists (A.trans i n)
  rw [f x (A.trans h n),g y u v]
  obtain ⟨Z,t⟩ := gather J ((oneEq x).or (oneEq u)) ((smallEq x).or (smallEq u))
  refine ⟨Z,fun W => (t _).trans ?_⟩
  constructor
  · rintro ⟨z,rfl|rfl,rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  rintro (rfl|rfl)
  · exact ⟨x,.inl rfl,rfl⟩
  · exact ⟨u,.inr rfl,rfl⟩
end Zerm.Deck
