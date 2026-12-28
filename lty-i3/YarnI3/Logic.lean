import YarnI3.Sorts

/-! Auxiliary formulas. The comparison in a binding acts by equality on the witness, while atomic readings are monotone in all three slots. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

namespace Formula
variable (V : Formula A)

def pull (f : Term B A) : Formula B where
  data := V.data.pull f.act
  mono := V.mono.pull f.mono
  good := fun p h => V.good (p.project f.act) (f.good p h)

def not : Formula A := ⟨V.data.flip,V.mono.flip,V.good.flip⟩
def and (U : Formula A) : Formula A := ⟨V.data.meet U.data,V.mono.meet U.mono,V.good.meet U.good⟩
def or (U : Formula A) := (V.not.and U.not).not
def imp (U : Formula A) := (V.and U.not).not
def iff (U : Formula A) := (V.imp U).and (U.imp V)

def ex (F : Formula (A.prod B)) : Formula A where
  data := Signs.bind B.guard F.data
  mono := by
    apply Comparison.increasing.bind
    have k {t : Request (A.dom.prod B.dom)} (h : (A.prod B).cmp.grows t) :
        (A.cmp.prod (Comparison.eq B.dom)).grows t := by
      intro W i U x y g a l
      have e : x.2 = y.2 := l.2
      have f : B.cmp.le i (U 0) x.2 y.2 := by rw [← e]; exact B.cmp.refl g.2
      exact h g a ⟨l.1,f⟩
    exact ⟨k F.mono.1,k F.mono.2⟩
  good := Signs.Complement.bind F.good

def all (F : Formula (A.prod B)) := (ex F.not).not
def read (H : Periods) : Formula (three H) :=
  ⟨signs H,read_increases,Label.complement⟩

def tri (a b c : Term A (obj H)) : Formula A :=
  (read H).pull (a.pair (b.pair c))

def clause (F : Formula (A.prod (pair H))) : Clause A.dom where
  active := A.guard
  signs := F.data
  monotone := by
    have k {t : Request (A.prod (pair H)).dom} (h : (A.prod (pair H)).cmp.grows t) :
        (along A.dom).grows t := by
      intro W i U x y g a l
      have e : x.1 = y.1 := l.1
      have f : A.cmp.le i (U 0) x.1 y.1 := by rw [← e]; exact A.cmp.refl g.1
      exact h g a ⟨f,l.2⟩
    exact ⟨k F.mono.1,k F.mono.2⟩
  complement := F.good

end Formula

structure Env (u : Coordinated P) (A : SortOf H) where
  arg : Argument P A.dom
  good : u.test arg A.guard

namespace Env
variable (v : Env u A)

abbrev val (r : Run P) := v.arg.atRun r

def via (f : Term A B) : Env u B :=
  ⟨v.arg.via f.act,f.good (u.rapid.profile v.arg) v.good⟩

def pair (w : Env u B) : Env u (A.prod B) where
  arg := v.arg.pair w.arg
  good := by
    apply u.mono (u.and v.good w.good)
    intro r h
    rw [Argument.pair_at]
    exact h

theorem at_pair (w : Env u B) (r : Run P) :
    (v.pair w).val r = (v.val r,w.val r) := v.arg.pair_at r w.arg

def holds (F : Formula A) := u.test v.arg F.data.pos

def Linked (e : NumArg P) (w : Env u A) := u.paired e v.arg w.arg

theorem mirror {w : Env u A} {e : NumArg P} (p : v.Linked e w) (F : Formula A) :
    v.holds F ↔ w.holds F := Coordinated.paired.test p F.data.pos

end Env

end SortOf

end
end YarnI3
