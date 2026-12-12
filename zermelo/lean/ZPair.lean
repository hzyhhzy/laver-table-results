import ZUnary
/-! Ordered pairs. The two direct children have distinct levels, the
    higher one naming the second coordinate as its only child. -/
set_option autoImplicit false
namespace Zerm.Deck
open Ctx
variable (A : Deck)

def Pair (x y p : A.D) := ∃ q, A.low x q ∧
  (∀ t, A.P p t ↔ t = x ∨ t = q) ∧ (∀ t, A.P q t ↔ t = y)
def E (r x y : A.D) := ∃ p, A.Pair x y p ∧ A.P r p

variable {A} {x y z p x' y' : A.D}

theorem asymm (h : A.low x y) (g : A.low y x) : False := A.irr x (A.trans h g)
theorem Pair.inj (a : A.Pair x y p) (b : A.Pair x' y' p) : x = x' ∧ y = y' := by
  obtain ⟨q,h,k,d⟩ := a
  obtain ⟨u,l,j,f⟩ := b
  have r : x = x' := by
    rcases (j x).mp ((k x).mpr (.inl rfl)) with e|e
    · exact e
    subst u
    rcases (j q).mp ((k q).mpr (.inr rfl)) with e|e
    · subst x';exact (asymm h l).elim
    subst q;exact (A.irr _ h).elim
  subst x'
  rcases (j q).mp ((k q).mpr (.inr rfl)) with e|e
  · subst q;exact (A.irr _ h).elim
  subst u
  exact ⟨rfl,(f y).mp ((d y).mpr rfl)⟩

theorem Pair.low (a : A.Pair x y p) : A.low x p ∧ A.low y p := by
  obtain ⟨q,_,h,u⟩ := a
  exact ⟨A.lower ((h x).mpr (.inl rfl)),
    A.trans (A.lower ((u y).mpr rfl)) (A.lower ((h q).mpr (.inr rfl)))⟩

theorem E.low (a : A.E z x y) : A.low x z ∧ A.low y z := by
  obtain ⟨_,p,q⟩ := a
  exact ⟨A.trans p.low.1 (A.lower q),A.trans p.low.2 (A.lower q)⟩

theorem makePair {d e : A.D} (h : A.low d e) (a : A.low x d) (b : A.low y d) :
    ∃ p, A.atLine p e ∧ A.Pair x y p := by
  obtain ⟨q,l,u⟩ := rowAt (P:=fun t => t=y) (oneEq y) (A.notBase b) (by rintro _ rfl;exact b)
  have t := (A.move l x).2.mpr a
  have m := (A.move l e).1.mpr h
  obtain ⟨p,i,v⟩ := rowAt (P:=fun t => t=x ∨ t=q) ((oneEq (A:=A) x).or (oneEq q)) (A.notBase h) (by
    rintro z (rfl|rfl)
    · exact A.trans a h
    · exact m)
  exact ⟨p,i,q,t,v,u⟩

namespace Ctx.df
variable {Γ : Ctx A} {x y p : Γ.U → A.D}

theorem pair (a : Γ.tm x) (b : Γ.tm y) (c : Γ.tm p) :
    Γ.df fun t => A.Pair (x t) (y t) (p t) := by
  unfold Pair
  apply df.ex
  refine (df.rel .earlier (Γ.old a) Γ.last).and (df.and ?_ ?_)
  · apply df.all
    exact (df.edge (Γ.ext.old (Γ.old c)) Γ.ext.last).iff
      ((df.eq Γ.ext.last (Γ.ext.old (Γ.old a))).or (df.eq Γ.ext.last (Γ.ext.old Γ.last)))
  · apply df.all
    exact (df.edge (Γ.ext.old Γ.last) Γ.ext.last).iff
      (df.eq Γ.ext.last (Γ.ext.old (Γ.old b)))

theorem e (c : Γ.tm p) (a : Γ.tm x) (b : Γ.tm y) :
    Γ.df fun t => A.E (p t) (x t) (y t) := by
  unfold E
  apply df.ex
  exact (df.pair (Γ.old a) (Γ.old b) Γ.last).and (df.edge (Γ.old c) Γ.last)
end Ctx.df

theorem twoE (r : A.D) : A.Two (A.E r) :=
  fun {Γ} {_ _} a b => df.e (Γ.con r) a b

theorem encodeAt {P : A.D → A.D → Prop} (f : A.Two P) {d : A.D}
    (l : ∀ x y, P x y → A.low x d ∧ A.low y d) :
    ∃ r, ∀ x y, A.E r x y ↔ P x y := by
  obtain ⟨e,h,_⟩ := A.up d d
  let Q := fun p => A.atLine p e ∧ ∃ x y, A.Pair x y p ∧ P x y
  have q : A.One Q := by
    intro Γ z a
    refine (oneLine (A:=A) e a).and ?_
    apply df.ex
    apply df.ex
    exact (df.pair (Γ.ext.old Γ.last) Γ.ext.last (Γ.ext.old (Γ.old a))).and
      (f (Γ.ext.old Γ.last) Γ.ext.last)
  obtain ⟨r,t⟩ := row q ((smallLine e).sub (fun _ k => k.1))
  refine ⟨r,fun x y => ⟨?_,?_⟩⟩
  · rintro ⟨p,i,j⟩
    obtain ⟨_,a,b,w,u⟩ := (t p).mp j
    obtain ⟨rfl,rfl⟩ := i.inj w
    exact u
  intro u
  obtain ⟨p,k,w⟩ := makePair h (l x y u).1 (l x y u).2
  exact ⟨p,w,(t p).mpr ⟨k,x,y,w,u⟩⟩

theorem encode {P : A.D → A.D → Prop} (f : A.Two P)
    {U V : A.D → Prop} (u : A.Small U) (v : A.Small V)
    (l : ∀ x y, P x y → U x ∧ V y) : ∃ r, ∀ x y, A.E r x y ↔ P x y := by
  obtain ⟨d,b⟩ := u.or v
  exact encodeAt f (d:=d) fun x y p => ⟨b _ (.inl (l x y p).1),b _ (.inr (l x y p).2)⟩

end Zerm.Deck
