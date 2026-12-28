import F1PA.FixedSyntax
/-! Restriction to a smaller limit rank preserves the satisfaction of
every internally coded formula, using actual tables in the two ranks. -/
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
variable {θ δ η U V W G H Y d q o s t : X}
variable {a' b' c' f' g' : X}
variable {B D F J K : X}
variable {α β γ δ' ρ σ τ φ χ ψ ζ ξ μ ν ι π : InSet r V}
variable {n m i S₁ S₂ T₁ T₂ P₁ P₂ N₁ N₂ : X}

namespace RankMap
variable (R : RankMap r F U V) [IsPA M] (A : Presentation r w M)
include R A

theorem restrict_elem (g : Frame r D) (k : Frame r W)
    (m : At r F D W) (t : Restricted r F D J) : Elem r J D W := by
  have d := R.elem.1.1.dom m
  have w' := R.elem.1.2 _ _ m
  refine ⟨⟨t.1,fun x y q => R.elem.preserves A.U (t.2 x y q) m (t.1.dom q)⟩,?_⟩
  intro n h
  obtain ⟨l,lang⟩ := R.elem.available n h
  have fn := R.fixes_nat A h
  have fl := R.fixes_language A d g w' k h lang
  have nv := R.elem.1.1.dom fn
  have lv := R.elem.1.1.dom fl
  obtain ⟨a,u⟩ := R.src.satisfaction d h lang
  obtain ⟨b,fab⟩ := R.elem.1.1.get (R.src.table_mem lv nv d u)
  have v := (R.table A fn m fl fab).mp u
  refine ⟨_,_,_,lang,u,v,?_⟩
  intro x q
  obtain ⟨y,p⟩ := R.elem.1.1.get (R.src.maps_mem nv d q)
  refine ⟨_,(R.maps A p fn m).mp q,?_,fun i r' =>
    R.graph A fab (R.fixes_formula A h lang i r') p⟩
  intro i im
  obtain ⟨z,xz⟩ := q.1.get im
  have zd := q.2 _ _ xz
  obtain ⟨s,zs⟩ := t.1.get zd
  have fi := R.fixes_nat A ((A.omega _).mp ((nice A.U A.omega h).2.1 _ im))
  exact ⟨_,_,xz,(R.graph A p fi (t.2 _ _ zs)).mp xz,zs⟩

end RankMap

theorem restriction_law (Zf : PureZF r) : RestrictionLaw r := by
  intro θ U η V F low L high H E d D e dt ld B m
  obtain ⟨s,W,b,t⟩ := E.carry_level Zf low L high H dt B m
  obtain ⟨w,o⟩ := omega_exists Zf θ
  obtain ⟨M,ops,pa,⟨A⟩⟩ := arithmetic_exists X r Zf w o
  have h := A.carry_limit (L.transitive low.1.1) (H.transitive high.1.1) E m ld
  have R : RankMap r F U V := ⟨⟨Zf,_,low,L⟩,⟨Zf,_,high,H⟩,E⟩
  exact ⟨s,W,b,t,fun _ q => R.restrict_elem A ⟨Zf,_,ld,B⟩ ⟨Zf,_,h,b⟩ t q⟩

theorem rank_rules : RankRules :=
  ⟨fun _ _ => restriction_law,fun _ _ => raise_law,fun _ _ => adjacent_law⟩

end
end F1PA.Sets
