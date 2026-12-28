import F1PA.RowOrbit

/-! Last-column law and persistence of saturation as the column doubles.
The proof never enumerates an external initial segment of the model. -/
namespace F1PA.Machine
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 1300000
variable {M : Type} [Ops M] {d i b a c y t z j u v w f q l : M} {n : Nat}
variable {m n' r s p o k : M}

variable [IsPA M]

theorem lift_last (pd : lt (num 0) d) (L : Last d) : Last (add d d) := by
  intro a va
  have pd' := lt_add_of_pos_right d pd
  have vd : Valid (add d d) d := ⟨pd,le_of_lt pd'⟩
  have top := Valid.top va.pos
  rcases va.2 with ad|eq
  · obtain ⟨x,h,_⟩ := look_total va.1 va.2 pd vd.2
    obtain ⟨y,q,_⟩ := look_total va.1 va.2 top.1 top.2
    rcases half_last pd L q (red_top pd) with e|e
    · subst y
      rcases half_last pd L h (red_small (Valid.top pd)) with e|e
      · subst x
        obtain ⟨t,pt,td,R⟩ := must_return pd ad h
        obtain ⟨s,ts⟩ := add_repr td
        have l : add (add d t) s = add d d := by rw [add_assoc,ts]
        have sd : le s d := ts ▸ le_add_left t s
        obtain ⟨z,g,zs⟩ := synchronized va.1 ad (.inr R) (Cell.zero _ _) s
          (.inr l) (by rw [zero_add]; exact le_trans sd vd.2)
        rw [l] at g
        rw [zero_add] at zs
        have zq := g.unique (.inr q)
        subst z
        have st : add s t = d := by rw [add_comm,ts]
        obtain ⟨r,b,c⟩ := synchronized va.1 ad zs (.inr h) t
          (by rw [st]; exact vd.2) (add_le_add_left td d)
        rw [st] at b
        have bad := (b.unique (.inr h)).symm.trans (c.unique (.inr R))
        exact (lt_irrefl _ (bad ▸ pd' : lt (add d d) (add d d))).elim
      · subst x
        exact (repeat_cell ad h (.inr h) (le_refl _)).positive va.pos
    · subst y; exact q
  · subst a; exact look_top top

theorem last (z : M) : Last (size z) := by
  have P : Definable (fun z : M => Last (size z)) :=
    app₁ last_def (dt_pow (dt_const _) (dt_var 0))
  apply induction_on (P:=fun z => Last (size z)) z P
  · rw [size,pow_zero]
    intro a h
    have e := le_antisymm h.2 (one_le h.1)
    subst a; exact look_top (Valid.top zero_lt_one)
  · intro i ih
    rw [size,two_pow_succ]
    exact lift_last (two_pow_pos _) ih

theorem double_zero (e : Look d a b d) (h : le (add b b) d) : Look d a (add b b) d := by
  rcases e.left.2 with u|u
  · exact (repeat_cell u e (.inr e) h).positive (lt_trans e.right.1 (lt_add_of_pos_right _ e.right.1))
  · subst a
    have g := e.unique (look_top e.right)
    subst b
    exact (not_lt_of_le h (lt_add_of_pos_right d e.right.1)).elim

theorem up_zero (h : Look (size z) a (size b) (size z)) (l : le b t) (u : le t z) :
    Look (size z) a (size t) (size z) := by
  obtain ⟨n,e⟩ := add_repr l
  subst t
  let P := fun n => le (add b n) z → Look (size z) a (size (add b n)) (size z)
  have defP : Definable P :=
    dp_imp (dp_le (dt_add (dt_const b) (dt_var 0)) (dt_const z))
      (app₁ prov_def (dt_tag4 0 (dt_const _) (dt_const a)
        (dt_pow (dt_const _) (dt_add (dt_const b) (dt_var 0))) (dt_const _)))
  suffices P n from this u
  apply induction_on n defP
  · unfold P; rw [add_zero]; exact fun _ => h
  · intro i ih p
    rw [add_succ] at p ⊢
    have m := ih (le_trans (le_of_lt (lt_succ_self _)) p)
    have d := pow_le_pow_two p
    rw [two_pow_succ] at d
    rw [size,size,two_pow_succ]
    exact double_zero m d

theorem query_top (i b : M) : Query i b b (size b) := by
  obtain ⟨a,h,p,l⟩ := power_total (size b) i (two_pow_pos _)
  exact Query.make ⟨lt_succ_self _,a,h,last b a ⟨p,lt_succ.mp l⟩⟩

theorem First.higher (h : First i b z) : lt b z := by
  rcases h.1.1 with h|e
  · exact h
  subst z
  obtain ⟨c,q,l⟩ := h.2
  have e := q.unique (query_top i b)
  subst c
  exact (lt_irrefl _ l).elim

theorem lower_hit (q : Query i b z c) (h : lt c (size z)) (l : le t b) :
    ∃ u, Query i t z u ∧ lt u (size z) := by
  obtain ⟨b₀,a,p,k⟩ := q.out
  have bz := lt_succ.mp b₀
  have tz := le_trans l bz
  have ka : Look (size z) a (size b) c := k
  obtain ⟨u,v,_⟩ := look_total ka.left.1 ka.left.2 (two_pow_pos t) (pow_le_pow_two tz)
  refine ⟨u,Query.make ⟨lt_succ.mpr tz,a,p,v⟩,?_⟩
  rcases v.bounds.2 with l'|e
  · exact l'
  subst u
  have eq := ka.unique (up_zero v l bz)
  subst c
  exact (lt_irrefl _ h).elim

end
end F1PA.Machine
