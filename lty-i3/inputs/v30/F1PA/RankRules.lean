import F1PA.AdmissibleMaps
/-! The three elementarity statements verified in Restriction.lean, stated without Laver
multiplication or a sequence of targets. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}

open LTF.A.Model (add mul lt_irrefl le_refl zero_le lt_succ lt_of_lt_of_le
 lt_of_le_of_lt le_of_lt lt_succ_self zero_lt_succ le_trans le_of_not_lt not_lt_of_le lt_trans)
variable [Ops M]

variable {θ δ η U V W R T' G H Y d q o s t : X}

variable {a' b' c' f' g' : X}

variable {B D F J K P₁ P₂ P₃ R₁ R₂ R₃ : X}

variable {Y₁ Y₂ Y₃ Y₄ Y₅ : X}

def RestrictionLaw (r : X → X → Prop) :=
  ∀ θ U η V F, Limit r θ → Level r θ U → Limit r η → Level r η V → Elem r F U V →
    ∀ d D e, r d θ → Limit r d → Level r d D → At r F d e →
      r e η ∧ ∃ W, Level r e W ∧ At r F D W ∧
        ∀ J, Restricted r F D J → Elem r J D W

def SmallMap (r : X → X → Prop) (d D b B J s : X) :=
  Limit r b ∧ Level r b B ∧ Elem r J D B ∧ Cuts r d J ∧ MemTrace r D J s

def SmallInside (r : X → X → Prop) (θ U d D s : X) :=
  ∃ b B J, r b θ ∧ r B U ∧ r J U ∧ SmallMap r d D b B J s

def RaiseLaw (r : X → X → Prop) :=
  ∀ θ U η V F, Limit r θ → Level r θ U → Limit r η → Level r η V → Elem r F U V →
    ∀ d D b B J s, r d θ → Limit r d → Level r d D → r b θ → r B U → r J U → r s U →
      SmallMap r d D b B J s →
      ∀ e W c C K t, At r F d e → At r F D W → At r F b c → At r F B C →
        At r F J K → At r F s t → Elem r K W C ∧ Cuts r e K ∧ MemTrace r W K t

def Adjacent (r : X → X → Prop) (θ U η V : X) :=
  (∀ a, r a θ → ∃ d, r a d ∧ r d θ ∧ Limit r d) ∧
  ∀ d D s, r d θ → Limit r d → Level r d D → r s U →
    SmallInside r η V d D s → SmallInside r θ U d D s

theorem Level.maps_mem (Zf : PureZF r) (lim : Limit r θ) (L : Level r θ U)
    (a : r D U) (b : r B U) (e : Maps r J D B) : r J U := by
  obtain ⟨i,W,h,p,m,n⟩ := L.both Zf lim a b
  have t := p.transitive (lim.1.2.1 _ h)
  obtain ⟨_,inc,_,low⟩ := L.space Zf lim h p
  apply low
  intro q qj
  obtain ⟨x,xd,y,o⟩ := e.1.1 _ qj
  exact inc _ ⟨_,_,t _ m _ xd,t _ n _ (e.2 _ _ ⟨_,qj,o⟩),o⟩

theorem MemTrace.slice (a : MemTrace r U F R) (m : Sub r D U) (p : TraceSlice r D R s)
    (F' : Restricted r F D J) (h : Fn r F U) : MemTrace r D J s :=
  (a.cut p m).same F' h (fun _ m => m)

namespace TargetAt
variable [IsPA M] (A : Presentation r w M)
include A

theorem small (res : RestrictionLaw r) (lt : Limit r θ) (L : Level r θ U)
    (hi : Limit r η) (H : Level r η V) (t : r θ η)
    (h : TargetAt r θ U η R b) (dθ : r d θ) (ld : Limit r d) (W : Level r d D)
    (p : TraceSlice r D R s) : SmallInside r η V d D s := by
  obtain ⟨F,B,lb,_,top,k,e,m,cut⟩ := h
  have du := L.below A.U lt.1 dθ W
  have tu := L.transitive lt.1.1
  have tb := k.transitive lb.1.1
  obtain ⟨c,v⟩ := e.1.1.get (L.contains A.U lt.1.1 _ dθ)
  obtain ⟨cb,C,cy,_,down⟩ := res _ _ _ _ _ lt L lb k e _ _ _ dθ ld W v
  obtain ⟨J,j⟩ := e.1.1.truncate A.U du
  have g := down J j
  have cη := top _ cb
  have cv := H.member A.U hi.1 cη cy
  have dv := H.member A.U hi.1 (hi.1.1 _ t _ dθ) W
  exact ⟨c,C,J,cη,cv,H.maps_mem A.U hi dv cv g.1,A.carry_limit tu tb e v ld,cy,g,
    cut.restrict A.U ld.1 W lt.1.1 dθ j e.1.1,m.slice du p j e.1.1⟩

end TargetAt

theorem Adjacent.high (h : Adjacent r θ U η V) (l : Limit r θ) (aθ : r a θ) (iθ : r x θ) :
    ∃ d, r a d ∧ r x d ∧ r d θ ∧ Limit r d := by
  rcases l.1.2.2 _ aθ _ iθ with e|e|e
  · obtain ⟨d,m,n,t⟩ := h.1 _ iθ
    exact ⟨d,t.1.1 _ m _ e,m,n,t⟩
  · subst x
    obtain ⟨d,m,n,t⟩ := h.1 _ aθ
    exact ⟨d,m,m,n,t⟩
  obtain ⟨d,m,n,t⟩ := h.1 _ aθ
  exact ⟨d,m,t.1.1 _ m _ e,n,t⟩

end
end F1PA.Sets
