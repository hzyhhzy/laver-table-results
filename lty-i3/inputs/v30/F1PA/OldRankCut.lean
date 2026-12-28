import F1PA.OldRankWitness
/-! The ordinal cut of a transitive submodel is a nonzero limit.
Induct on this cut using internal Foundation to produce all
earlier V-stages, and to bound the graph at the cut itself. -/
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


def Cut (r : X → X → Prop) (Y l : X) :=
  ∀ i, r i l ↔ r i Y ∧ Ordinal r i

theorem cut_exists (U : PureZF r) (Y : X) : ∃ l, Cut r Y l := by
  exact cut U Y (s:=fun _ => Y) (i:=N 1) (φ:=LaverReflection.ordinal (N 0))
    (fun _ => view_Ordinal ⟨by decide,rfl⟩)

theorem Cut.unique (U : PureZF r) (h : Cut r Y l) (k : Cut r Y m) : l = m :=
  ext U fun _ => (h _).trans (k _).symm

theorem successor_ord (o : Ordinal r x) (s : Succ r x y) : Ordinal r y := by
  refine ⟨?_,?_,?_⟩
  · intro a h b p
    rcases (s a).mp h with k|rfl
    · exact s.sub _ (o.1 _ k _ p)
    exact s.sub _ p
  · intro a h
    rcases (s a).mp h with k|rfl
    · exact o.2.1 _ k
    exact o.1
  intro a h b p
  rcases (s a).mp h with k|e <;> rcases (s b).mp p with u|f
  · exact o.2.2 _ k _ u
  · exact .inl (f.symm ▸ k)
  · exact .inr (.inr (e.symm ▸ u))
  exact .inr (.inl (e.trans f.symm))

variable (U : PureZF r) (T : Trans r Y) (W : Witness r Y)
include U T W

theorem Cut.limit (h : Cut r Y l) : Limit r l := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro a m b n
    obtain ⟨v,o⟩ := (h _).mp m
    exact (h b).mpr ⟨T _ v _ n,o.lower n⟩
  · exact fun _ m => ((h _).mp m).2.1
  · exact fun _ m _ n => Ordinal.compare U ((h _).mp m).2 ((h _).mp n).2
  · obtain ⟨x,m,e⟩ := W.zero
    have o : Ordinal r x := ⟨fun i n => (e i n).elim,
      fun i n => (e i n).elim,fun i n => (e i n).elim⟩
    exact fun q => q x ((h _).mpr ⟨m,o⟩)
  intro x m
  obtain ⟨v,o⟩ := (h _).mp m
  obtain ⟨y,k,s⟩ := W.successor x v
  exact ⟨y,(h _).mpr ⟨k,successor_ord o s⟩,s.self⟩

theorem Cut.prior (h : Cut r Y l) : Prior r Y l := by
  have O := (h.limit U T W).1
  have bad : Local r (Root id) (fun i => ¬∃ a, r a Y ∧ Level r i a) := by
    apply Local.neg
    apply Local.ex
    exact (Local.mem (Var.top id) (.const Y)).both (Local.level (Var.root id).wk (Var.top id))
  obtain ⟨d,c⟩ := bad.set U l
  intro i m
  apply Classical.byContradiction
  intro p
  obtain ⟨j,q,t⟩ := foundation U ((c i).mpr ⟨m,p⟩)
  obtain ⟨jl,n⟩ := (c j).mp q
  apply n
  apply W.level _ ((h _).mp jl).1
  apply prior_level U (O.lower jl) (Y:=Y)
  intro a v
  exact Classical.byContradiction fun k => t a v ((c a).mpr ⟨O.1 _ jl _ v,k⟩)

end
end F1PA.Sets.OldRank
