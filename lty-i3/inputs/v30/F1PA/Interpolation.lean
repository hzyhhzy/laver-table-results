import F1PA.TraceAgreement

/-! The interpolation used here is local. The intermediate small map
only has to represent the second trace below d, and the outer map K
only has to commute with F on V_d. There are no equations involving
three factors in the hypotheses. -/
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
variable [Ops M]

variable {θ δ η U V W R T' G H Y d q o s t : X}

variable {a' b' c' f' g' : X}

variable {B D C F K P₁ P₂ P₃ R₁ R₂ R₃ : X}


def LocalSquare (r : X → X → Prop) (θ U F R Y a : X) :=
  ∃ d D J K, r a d ∧ r d θ ∧ Limit r d ∧ Level r d D ∧
    Fn r J D ∧ ReadsTrace r D R J ∧ ExtendsTrace r U Y K ∧
    ∀ x, r x D → ∃ c e z, r c U ∧ At r J x c ∧ At r F x e ∧ At r F c z ∧ At r K e z

structure Interpolants (r : X → X → Prop) (θ U g : X) where
  lim : Limit r θ
  level : Level r θ U
  space : X
  one : X
  base : r g space
  mem : r one space
  id : IdTrace r U one
  bound : X
  targets : X
  cover : ∀ R, r R space → ∃ b, r b bound ∧ At r targets R b
  lower : ∀ R, r R space → R ≠ one → ∀ b, r b bound → At r targets R b →
    ∃ F V, Trans r V ∧ Sub r U V ∧ Elem r F U V ∧ MemTrace r U F R ∧
      ∀ T, r T space → ∀ a, r a θ →
        ∃ Y c, r Y space ∧ r c b ∧ r c bound ∧ At r targets Y c ∧
          Compose r θ U R T Y ∧ LocalSquare r θ U F T Y a

namespace Interpolants
variable (Ω : Interpolants r θ U g)

include Ω in
theorem some_index : ∃ a, r a θ :=
  Classical.byContradiction fun n => Ω.lim.2.1 (fun x h => n ⟨x,h⟩)

theorem lift (p : r R Ω.space) (ne : R ≠ Ω.one) :
    ∃ F V, Trans r V ∧ Sub r U V ∧ Elem r F U V ∧ MemTrace r U F R := by
  obtain ⟨b,v,h⟩ := Ω.cover _ p
  obtain ⟨f,V,t,d,e,m,_⟩ := Ω.lower _ p ne _ v h
  exact ⟨f,V,t,d,e,m⟩

theorem clean (p : r R Ω.space) : Clean r U R := by
  by_cases n : R = Ω.one
  · subst R
    intro q m
    obtain ⟨x,y,u,v,o,_⟩ := (Ω.id _).mp m
    exact ⟨x,y,u,v,o⟩
  obtain ⟨_,_,_,_,_,h⟩ := Ω.lift p n
  exact h.clean

theorem left_id (Zf : PureZF r) (p : r R Ω.space) : Compose r θ U Ω.one R R := by
  refine ⟨Ω.clean p,?_⟩
  intro a h B e q recq s t
  rw [Ω.id.at_ Zf (t.mem Zf Ω.lim Ω.level h e) (recq.mem Zf Ω.lim Ω.level h e),t]
  exact (and_iff_left recq).symm

theorem total (Zf : PureZF r) (p : r R Ω.space) (q : r T' Ω.space) :
    ∃ Y, r Y Ω.space ∧ Compose r θ U R T' Y := by
  by_cases n : R = Ω.one
  · subst R; exact ⟨T',q,Ω.left_id Zf q⟩
  obtain ⟨b,v,h⟩ := Ω.cover _ p
  obtain ⟨_,_,_,_,_,_,low⟩ := Ω.lower _ p n _ v h
  obtain ⟨a,u⟩ := Ω.some_index
  obtain ⟨y,_,m,_,_,_,l,_⟩ := low _ q a u
  exact ⟨_,m,l⟩

variable [IsPA M] (A : Presentation r w M)
include A

theorem no_diag (p : r R Ω.space) (q : Quiet r θ R) : R = Ω.one := by
  apply Classical.byContradiction
  intro n
  obtain ⟨f,V,t,_,e,m⟩ := Ω.lift p n
  have h := A.trace_fixed Ω.lim Ω.level t e m Ω.lim.1 (fun _ h => h) Ω.level q Ω.id
  exact n (h.eq A.U (Ω.clean p) (Ω.clean Ω.mem))

theorem right_zero (p : r R Ω.space) (q : r Y Ω.space) (h : Compose r θ U R Ω.one Y) :
    Y = Ω.one := by
  by_cases n : R = Ω.one
  · subst R
    exact h.unique A.U Ω.lim Ω.level (Ω.left_id A.U Ω.mem)
  obtain ⟨f,V,t,uv,e,m⟩ := Ω.lift p n
  apply Ω.no_diag A q
  intro x hx test
  have xu := Ω.level.contains A.U Ω.lim.1.1 _ hx
  obtain ⟨a,B,hb,b,v⟩ := Ω.level.down A.U Ω.lim xu
  obtain ⟨s,d⟩ := slice_exists A.U B Ω.one
  obtain ⟨S,fs⟩ := e.1.1.get (d.mem A.U Ω.lim Ω.level hb b)
  obtain ⟨Z,fz⟩ := e.1.1.get (Ω.level.member A.U Ω.lim.1 hb b)
  have tu := Ω.level.transitive Ω.lim.1.1
  have sub := A.rank_image_over Ω.lim Ω.level tu (fun _ h => h) uv e hb b fz
  have quiet : Quiet r B s := by
    intro y u k
    have yu := Ω.level.below A.U Ω.lim.1 hb b _ u
    exact irreflexive A.U _ ((Ω.id.at_ A.U yu yu).mp ((d.at_ u u).mp k))
  have z := A.carry_quiet tu t e fz fs quiet
  have ext : ExtendsTrace r U R f := ⟨m,U,V,fun _ u => u,uv,tu,t,e⟩
  have match₀ := h.image_square A.U Ω.lim Ω.level hb b d ext fs
  exact z _ (sub _ v) ((match₀.at_ v v).mp test)

end Interpolants
end
end F1PA.Sets
