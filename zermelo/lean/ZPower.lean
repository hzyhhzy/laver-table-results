import ZAttach
/-! Power set, union and foundation. -/
set_option autoImplicit false
namespace Zerm.Deck
open Ctx
variable {A : Deck}

theorem isMember (G : A.Graph) (Y : A.Set) : A.One (fun x => mem (make G x) Y) := by
  obtain ⟨H,a,rfl⟩ := express Y
  have f : A.One (fun x => A.In G.r H.r x a) :=
    fun {Γ _} u => twoIn G.r H.r u (Γ.con a)
  exact f.equiv fun _ => (mem_iff ..).symm

theorem predecessor (G : A.Graph) (x : A.D) : A.One fun z => A.E G.r z x :=
  fun {Γ _} u => twoE G.r u (Γ.con x)

theorem unionSet (X : A.Set) :
    ∃ Z, ∀ Y, mem Y Z ↔ ∃ W, mem W X ∧ mem Y W := by
  obtain ⟨G,a,rfl⟩ := express X
  let P := fun x => ∃ y, A.E G.r y a ∧ A.E G.r x y
  have p : A.One P := by
    intro Γ z b
    unfold P;apply df.ex
    exact (predecessor G a Γ.last).and (twoE G.r (Γ.old b) Γ.last)
  obtain ⟨Z,f⟩ := gather G p ((smallLow G.r).sub <| by
    rintro x ⟨_,_,h⟩; exact h.low.1)
  refine ⟨Z,fun Y => (f _).trans ?_⟩
  constructor
  · rintro ⟨x,⟨y,e,w⟩,rfl⟩
    exact ⟨make G y,child e,child w⟩
  rintro ⟨W,h,l⟩
  obtain ⟨y,e,rfl⟩ := (element ..).mp h
  obtain ⟨x,w,f⟩ := (element ..).mp l
  exact ⟨x,⟨y,e,w⟩,f⟩

theorem foundation (X : A.Set) (h : ∃ Y, mem Y X) :
    ∃ Y, mem Y X ∧ ∀ Z, mem Z Y → ¬mem Z X := by
  obtain ⟨G,x,rfl⟩ := express X
  let F := fun z => A.low z G.r ∧ mem (make G z) (make G x)
  have p : A.One F := (oneLow G.r).and (isMember G (make G x))
  obtain ⟨Y,m⟩ := h
  obtain ⟨y,u,rfl⟩ := (element ..).mp m
  obtain ⟨v,k,l⟩ := G.wf.min p ((smallLow G.r).sub fun _ q => q.1) ⟨y,u.low.1,m⟩
  refine ⟨make G v,k.2,?_⟩
  intro Z t b
  obtain ⟨z,e,rfl⟩ := (element ..).mp t
  exact l z ⟨e.low.1,b⟩ e

theorem memIrrefl (X : A.Set) : ¬mem X X := by
  obtain ⟨G,a,rfl⟩ := express X
  intro m
  have p : A.One (fun z => make G z = make G a) := by
    have f : A.One fun z => A.Bis G.r G.r z a :=
      fun {Γ _} u => twoBis G.r G.r u (Γ.con a)
    exact f.equiv fun _ => (eq_iff ..).symm
  have small := (oneLow G.r).and p
  obtain ⟨x,t,e⟩ := (element ..).mp m
  obtain ⟨y,u,l⟩ := G.wf.min small ((smallLow G.r).sub fun _ h => h.1) ⟨x,t.low.1,e.symm⟩
  have h : mem (make G a) (make G y) := u.2.symm ▸ m
  obtain ⟨z,v,i⟩ := (element ..).mp h
  exact l z ⟨v.low.1,i.symm⟩ v

def Subset (X Y : A.Set) := ∀ T, mem T X → mem T Y

theorem powerSet (X : A.Set) :
    ∃ Z, ∀ Y, mem Y Z ↔ Subset Y X := by
  obtain ⟨G,a,rfl⟩ := express X
  obtain ⟨d,b,_⟩ := A.up G.r G.r
  let D := fun u => A.atLine u d
  have base (u) (e : D u) : ¬ A.low u G.r := fresh b e
  let R := fun x y => A.E G.r x a ∧ D y ∧ A.P y x
  have f : A.Two R := fun {_ _ _} u v =>
    (predecessor G a u).and ((oneLine d v).and (df.edge v u))
  obtain ⟨H,k,g⟩ := attach G (oneLine d) (smallLine d) base f (smallLow G.r)
    (fun x y t => ⟨t.1.low.1,fun c => fresh b c t.1.low.1,t.2.1⟩)
  have contents (u) (e : D u) (T) :
      mem T (make H u) ↔ ∃ x, A.E G.r x a ∧ A.P u x ∧ T = make G x := by
    rw [element]
    constructor
    · rintro ⟨x,h,rfl⟩
      have l := ((k ..).mp h).resolve_left (fun q => base _ e q.low.2)
      exact ⟨x,l.1,l.2.2,g x (fun c => base _ c l.1.low.1)⟩
    rintro ⟨x,h,l,rfl⟩
    exact ⟨x,(k ..).mpr (.inr ⟨h,e,l⟩),(g x (fun c => base _ c h.low.1)).symm⟩
  obtain ⟨Z,l⟩ := gather H (oneLine d) (smallLine d)
  refine ⟨Z,fun Y => (l Y).trans ?_⟩
  constructor
  · rintro ⟨u,e,rfl⟩ T m
    obtain ⟨x,h,_,rfl⟩ := (contents _ e _).mp m
    exact child h
  intro sub
  obtain ⟨u,e,w⟩ := rowAt ((predecessor G a).and (isMember G Y)) (A.notBase b)
    (fun _ h => A.trans h.1.low.1 b)
  refine ⟨u,e,ext _ _ ?_⟩
  intro T
  rw [contents u e]
  constructor
  · intro h
    obtain ⟨x,k,rfl⟩ := (element ..).mp (sub T h)
    exact ⟨x,k,(w _).mpr ⟨k,h⟩,rfl⟩
  rintro ⟨x,_,t,rfl⟩
  exact ((w _).mp t).2
end Zerm.Deck
