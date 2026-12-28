import F1PA.OldRankCut
/-! Recover the exact V-segment from elementarity. A putative least
old set outside the computed level is a subset of the level. The
existential assertion that some V-stage covers its members therefore
has an old ordinal witness. No global rank function is needed. -/
namespace F1PA.Sets.OldRank
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B (Fm holds_iffF holds_exF holds_andF)
open LTF.B.Fm (Holds setAt)
open LaverReflection (T Z N)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
variable {X : Type} {r : X → X → Prop} {x y z a b c d e f g h k i j l m n o p s t u v w Y V : X}


variable (U : PureZF r) (T : Trans r Y) (W : Witness r Y)
include U T W

theorem Cut.identify (h : Cut r Y l) (L : Level r l v) : v = Y := by
  have lim := h.limit U T W
  have B := h.prior U T W
  have a : Sub r v Y := by
    intro x m
    obtain ⟨i,b,t,p,q⟩ := L.down U lim m
    obtain ⟨c,u,g⟩ := B i t
    exact T _ u _ (p.unique U (lim.1.2.1 _ t) g ▸ q)
  apply ext U
  intro x
  refine ⟨a x,?_⟩
  intro m
  apply Classical.byContradiction
  intro n
  obtain ⟨y,s,_,p⟩ := Ordinal.difference U Y v (fun k => n (k _ m))
  have z : Sub r y v := fun b t => p _ t (T _ s _ t)
  obtain ⟨i,t,o,b,g,q⟩ := W.bounds _ s ⟨l,lim.1,v,L,z⟩
  exact ‹¬r y v› (L.lift U lim.1 ((h _).mpr ⟨t,o⟩) g q)

theorem Cut.level (h : Cut r Y l) : Level r l Y := by
  obtain ⟨v,z⟩ := prior_level U (h.limit U T W).1 (h.prior U T W)
  exact h.identify U T W z ▸ z

theorem Witness.frame : Frame r Y := by
  obtain ⟨l,h⟩ := cut_exists U Y
  exact ⟨U,l,h.limit U T W,h.level U T W⟩

omit W in
theorem Elementary.frame (E : Elementary r Y) : Frame r Y :=
  Witness.frame U T (E.witness U)

omit T W in
theorem Cut.of_level (h : Ordinal r l) (L : Level r l Y) : Cut r Y l :=
  fun _ => ⟨fun m => ⟨L.contains U h.1 _ m,h.lower m⟩,
    fun ⟨m,o⟩ => L.ord_height U h o m⟩

omit W in
theorem Cut.strict (i : Cut r Y l) (j : Cut r V k) (b : Frame r V) (a : r Y V) : r l k := by
  obtain ⟨t,h,z⟩ := b.ht
  have e := j.unique U (Cut.of_level U h.1 z)
  subst k
  have d : r l V := b.sub a (fun x m => ((i _).mp m).1)
  apply z.ord_height U h.1 _ d
  refine ⟨?_,?_,?_⟩
  · intro x m y p
    obtain ⟨u,o⟩ := (i _).mp m
    exact (i _).mpr ⟨T _ u _ p,o.lower p⟩
  · exact fun _ m => ((i _).mp m).2.1
  exact fun _ m _ n => Ordinal.compare U ((i _).mp m).2 ((i _).mp n).2
end
end F1PA.Sets.OldRank
