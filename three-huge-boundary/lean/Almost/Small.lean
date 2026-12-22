import Almost.Coordinates

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Tower
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Tree Seed Seed.Obj
variable {V : Seed O} (T : Tower V)

private theorem number (t : O) :
    ∃ d, ∃ f : Tree O → O, t < T.m → d < T.m ∧
      (∀ a ∈ X t, f a < d) ∧ (∀ a ∈ X t, ∀ b ∈ X t, f a = f b → a = b) := by
  by_cases h : t < T.m
  · obtain ⟨d,hd,e⟩ := segment (ordinary_small T.mid h)
    obtain ⟨f⟩ := Cardinal.eq.mp e
    let F := fun a => if e : a ∈ X t then (f ⟨a,e⟩).val else ⊥
    refine ⟨d,F,fun _ => ⟨hd,?_,?_⟩⟩
    · intro a ha
      simpa only [F,dif_pos ha,Set.mem_Iio] using (f ⟨a,ha⟩).property
    · intro a ha b hb w
      simp only [F,dif_pos ha,dif_pos hb] at w
      exact congrArg Subtype.val (f.injective (Subtype.ext w))
  · exact ⟨⊥,fun _ => ⊥,fun e => (h e).elim⟩

theorem small_low {i : O} (h : i < V.s) : #(low (T.bar i)) < width V.s := by
  choose d f ok using T.number
  let a := T.bar i
  let z := Obj.map d a
  let j := fun b : V.Raw => Obj.zip f a b
  have ht := lt_j.mp (T.lt_m h)
  have lt : z < V.j T.m :=
    lt_j.mpr (V.U.mono₂ (Obj.map_spec d a) ht fun _ r e => r.trans_lt (ok _ e).1)
  obtain ⟨y,hy,hz⟩ := T.through lt
  have sz : width z < width V.s := hz ▸ T.small_below hy
  have bound : ∀ b : low a, j b < z := by
    intro b
    refine lt_iff.mpr (V.U.mono₃ (Obj.zip_spec f a b.val) (Obj.map_spec d a)
      (V.U.both ht (((Val.var b.val).mem (Val.var a)).use b.property)) ?_)
    exact fun _ e k w => e.trans_lt (((ok _ w.1).2.1 _ w.2).trans_eq k.symm)
  let G : low a → Iio z := fun b => ⟨j b,bound b⟩
  have inj : Function.Injective G := by
    rintro ⟨b,hb⟩ ⟨c,hc⟩ e
    have same : j b = j c := congrArg Subtype.val e
    have val := ((Val.var b).mem (Val.var a)).use hb
    have val' := ((Val.var c).mem (Val.var a)).use hc
    have q : V.many (fun x => f (a.atx x) (b.atx x) = f (a.atx x) (c.atx x)) :=
      ((Val.zip f (Val.var a) (Val.var b)).eq (Val.zip f (Val.var a) (Val.var c))).use same
    exact Subtype.ext (Obj.ext (V.U.mono₃ ht (V.U.both val val') q
      fun _ t v k => (ok _ t).2.2 _ v.1 _ v.2 k))
  exact (Cardinal.mk_le_of_injective inj).trans_lt sz

include T in
theorem small_tree (z : O) : #(X z) ≤ #O := size_all V.big T.endpt z

end ThreeHuge.Almost.Tower
