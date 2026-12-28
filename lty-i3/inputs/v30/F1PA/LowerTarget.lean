import F1PA.RankRules

/-! Interpolate at a height chosen after the query. Produce a smaller
target of the product from the image of the reflected small map. -/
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
namespace Admissible
variable [IsPA M] (A : Presentation r w M)
include A

theorem lower_target (res : RestrictionLaw r) (up : RaiseLaw r)
    (lim : Limit r θ) (L : Level r θ U)
    (hi : Limit r η) (H : Level r η V) (θη : r θ η)
    (ref : Adjacent r θ U η V)
    (m : Admissible r θ U η R b F B) (id' : IdTrace r U o) (ne : R ≠ o)
    (n : TargetAt r θ U η T' z) (aθ : r a θ) :
    ∃ Y c, TargetAt r θ U η Y c ∧ r c b ∧ Compose r θ U R T' Y ∧ LocalSquare r θ U F T' Y a := by
  obtain ⟨i,iθ,large⟩ := Admissible.cross A lim L m id' ne
  obtain ⟨d,ad,id,dθ,ld⟩ := ref.high lim aθ iθ
  obtain ⟨D,Dd⟩ := L.lower A.U lim.1 dθ
  obtain ⟨s,hs⟩ := slice_exists A.U D T'
  have su := hs.mem A.U lim L dθ Dd
  have small := TargetAt.small A res lim L hi H θη n dθ ld Dd hs
  obtain ⟨w₀,C,J,wθ,cu,ju,sm⟩ := ref.2 d D s dθ ld Dd su small
  have tu := L.transitive lim.1.1
  have tu' := L.contains A.U lim.1.1
  have uB := m.inc A.U lim.1 L
  have tB := m.trans
  obtain ⟨lb,_,top,bb,E,act,_⟩ := m
  obtain ⟨e,fe⟩ := E.1.1.get (tu' _ dθ)
  obtain ⟨w',fw⟩ := E.1.1.get (tu' _ wθ)
  obtain ⟨K,fk⟩ := E.1.1.get ju
  obtain ⟨t,ft⟩ := E.1.1.get su
  obtain ⟨_,W,We,fW,_⟩ := res _ _ _ _ _ lim L lb bb E _ _ _ dθ ld Dd fe
  obtain ⟨wb,C',cw,fC,_⟩ := res _ _ _ _ _ lim L lb bb E _ _ _ wθ sm.1 sm.2.1 fw
  have le' := A.carry_limit tu tB E fe ld
  have lw' := A.carry_limit tu tB E fw sm.1
  have big := large d dθ id e fe
  have uw := We.below A.U le'.1 big L
  obtain ⟨ek,ck,mt⟩ := up _ _ _ _ _ lim L lb bb E _ _ _ _ _ _ dθ ld Dd wθ cu ju su sm
    _ _ _ _ _ _ fe fW fw fC fk ft
  obtain ⟨c,kc⟩ := ek.1.1.get (We.contains A.U le'.1.1 _ big)
  obtain ⟨cw',M₀,mc,_,rest⟩ := res _ _ _ _ _ le' We lw' cw ek _ _ _ big lim L kc
  have cb := lb.1.1 _ wb _ cw'
  have tw := We.transitive le'.1.1
  have tc := cw.transitive lw'.1.1
  have lc := A.carry_limit tw tc ek kc lim
  have sub : Sub r θ c := by
    apply lim.1.subset_of_not A.U lc.1
    intro ct
    obtain ⟨P,q⟩ := down_cut A.U e K
    obtain ⟨i,n,h⟩ := foundation A.U ((q θ).mpr ⟨big,c,kc,ct⟩)
    obtain ⟨ie,y,u,yi⟩ := (q _).mp n
    have ye := le'.1.1 _ ie _ yi
    obtain ⟨z,p⟩ := ek.1.1.get (We.contains A.U le'.1.1 _ ye)
    exact h _ yi ((q _).mpr ⟨ye,z,p,ek.preserves A.U p u yi⟩)
  have uc := cw.below A.U lw'.1 (show r θ w' by
    rcases Ordinal.subset A.U lim.1.1 lc.1 sub with h|h
    · exact lw'.1.1 _ cw' _ h
    exact h.symm ▸ cw') L
  obtain ⟨k₀,hk⟩ := ek.1.1.truncate A.U uw
  obtain ⟨Y,q⟩ := trace_exists A.U U K
  have Yt : TargetAt r θ U η Y c :=
    ⟨k₀,M₀,lc,sub,fun _ h => top _ (lb.1.1 _ cb _ h),mc,rest k₀ hk,
      q.same hk ek.1.1 (fun _ h => h),ck.restrict A.U lim.1 L le'.1.1 big hk ek.1.1⟩
  have agree : Match r U Y t := by
    apply match_of_at A.U
    intro x y hx hy
    rw [q.read A.U,mt.read A.U]
    simp only [hx,hy,uw _ hx,uw _ hy,true_and]
  have app := A.wide_image lim L E tB uB act dθ Dd fW uw hs ft q.clean agree
  have ext : ExtendsTrace r U Y K := ⟨q,W,C',uw,uc,tw,tc,ek⟩
  refine ⟨Y,c,Yt,cb,app,d,D,J,K,ad,dθ,ld,Dd,sm.2.2.1.1.1,?_,ext,?_⟩
  · intro x hx y hy
    rw [← hs.at_ hx hy]
    exact sm.2.2.2.2.reads A.U x hx y hy
  intro x xd
  obtain ⟨u,p⟩ := sm.2.2.1.1.1.get xd
  have xu := L.below A.U lim.1 dθ Dd x xd
  have u' := tu _ cu _ (sm.2.2.1.1.2 _ _ p)
  obtain ⟨x',fx⟩ := E.1.1.get xu
  obtain ⟨y',fy⟩ := E.1.1.get u'
  exact ⟨u,x',y',u',p,fx,fy,A.carry_graph tu tB E fk fx fy p⟩

end Admissible
end
end F1PA.Sets
