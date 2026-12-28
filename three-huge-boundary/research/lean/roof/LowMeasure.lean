import LowStretch
import LowGaps

noncomputable section
open Cardinal Set
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ThreeHuge
universe u
variable {O : Type u} [LinearOrder O] [WellFoundedLT O]

namespace Tree
open Slice

variable [OrderTop O] [OrderBot O] {k l w m s t : O} {D : Set O}
    {ι : Type u} {U : Ultra ι} {d : ι → Set O} {r : Target}

structure WindowMeasure (U : Ultra ι) (d : ι → Set O) (k l w m s : O) (r : Target) : Prop where
  large : Large s
  kl : k < l
  lw : l < w
  wm : w < m
  ms : m < s
  endpt : Last s
  normal : Normal U (Iio s) d
  complete : ∀ i, i < k → ∀ P : Iio i → ι → Prop, (∀ j, U.many (P j)) →
    U.many (fun x => ∀ j, P j x)
  shape : U.many fun x => ∃ t, PartialShape (d x) k l w m t ∧ Reaches r (d x) k t

theorem WindowMeasure.gaps (v : WindowMeasure U d k l w m s r) :
    U.many fun x => ∃ b, b < k ∧ d x ∩ Iio k = Iio b := by
  have ks := v.kl.trans (v.lw.trans (v.wm.trans v.ms))
  have init : U.many fun x => ∀ i ∈ d x, i < k → ∀ j, j < i → j ∈ d x := by
    apply v.normal.diag
    intro i hi
    by_cases lt : i < k
    · have e := v.complete i lt (fun j x => j.val ∈ d x) (fun j =>
        v.normal.fine _ ((show j.val < i from j.property).trans (lt.trans ks)))
      exact U.mono e fun _ h _ j hj => h ⟨j,hj⟩
    exact U.pure fun _ h => (lt h).elim
  exact U.mono₃ v.shape (v.normal.fine _ ks) init (fun _ hs hk ht => Huge.gap hs.choose_spec.1.first v.kl hk ht)


structure CutData (a : Tree O) (r : Target) : Prop where
  room : LowRoom a
  enough : ∃ α β γ, bar a (a.act a.crit) = α ∧
     (match r with
     | .eight => bar a α = β ∧ a.act β = γ
     | .sixteen => a.act α = β ∧ bar a β = γ) ∧ a.act γ < ⊤

theorem WindowMeasure.produce (v : WindowMeasure U d k l w m s r) :
    ∃ a : Tree O, CutData a r := by
  have ws := v.wm.trans v.ms
  have f := U.both (v.normal.fine _ (v.kl.trans (v.lw.trans ws)))
    (U.both (v.normal.fine _ (v.lw.trans ws)) (U.both (v.normal.fine _ ws) (v.normal.fine _ v.ms)))
  have small := size_all v.large v.endpt
  obtain ⟨B,hB⟩ := tree_selection v.large v.endpt v.normal
  have sp : Sampling U (fun x => marked s (d x)) B :=
    ⟨marked_full v.endpt v.normal,hB⟩
  have cp := U.both (U.both sp.selected (sp.filled small)) (U.both sp.correct sp.sufficient)
  obtain ⟨x,⟨⟨t,h,reach⟩,⟨hk,hl,hw,hm⟩,b,hb,he⟩,⟨sel,full⟩,sup,tests⟩ :=
    U.together (U.both v.shape (U.both f v.gaps)) cp
  obtain ⟨p,hp,eq,pk,pl,pw,pm,pt,read⟩ :=
    partialStretch v.endpt (v.normal.sub x) h v.kl v.lw v.ms hk hl hw hm hb he
  rw [← eq] at sel full sup tests
  obtain ⟨a,ha,face,rich⟩ := (Conversion.jump hp sel full).rich_generator small sup tests
  rw [← face] at pk pl pw pm pt read
  change a.act a.crit = k at pk
  change a.act k = l at pl
  change a.act l = w at pw
  change a.act w = m at pm
  change a.act t = s at pt
  change ∀ i v, AtRank (d x) i v → a.act i = v at read
  have readBar : ∀ i v, UpTo (d x) i v → bar a i = v := by
    intro i v u
    apply SupAt.eq
    constructor
    · intro j hj
      obtain ⟨y,r,l⟩ := u.bound j hj
      exact (read _ _ r).trans_le l
    · intro z hz
      obtain ⟨j,hj,y,r,l⟩ := u.cofinal z hz
      exact ⟨j,hj,l.trans_eq (read _ _ r).symm⟩
  obtain ⟨α,β,γ,pα,g,hγ⟩ := reach
  refine ⟨a,⟨ha,rich,?_⟩,α,β,γ,?_,?_,(ha.mon hγ).trans_lt (pt.trans_lt v.endpt.lt)⟩
  · rw [pk,pl,pw,pm]; exact v.ms.trans v.endpt.lt
  · rw [pk]; exact readBar _ _ pα
  · cases r with
    | eight => exact ⟨readBar _ _ g.1,read _ _ g.2⟩
    | sixteen => exact ⟨read _ _ g.1,readBar _ _ g.2⟩

end Tree
end ThreeHuge
