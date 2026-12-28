import F1PA.RayRegroup
/-! A nonsaturated position never sees the choice of a larger
table height. This applies in both directions for an edge witness. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U V W X Y : M → M}
variable {x y d c e w : M}

theorem res_height (q : Residue (size z) a b) (l : le c z) :
    le c (height a) ↔ le c (height b) := by
  obtain ⟨v,i,rfl⟩ := q
  have m : Multiple c (mul (size z) i) := by
    obtain ⟨j,f⟩ := Multiple.size_mul l
    rw [f]; exact ⟨_,mul_assoc ..⟩
  have k := lt_of_lt_of_le v.1 (le_add_left (mul (size z) i) b)
  rw [← divides k,← divides v.1]
  exact ⟨m.cancel,m.plus⟩

theorem res_height_eq (q : Residue (size z) a b) (l : lt (height b) z) :
    height a = height b := by
  apply le_antisymm
  · exact le_of_not_lt fun e => not_lt_of_le
      ((res_height q (succ_le_of_lt l)).mp (succ_le_of_lt e)) (lt_succ_self _)
  exact (res_height q (le_of_lt l)).mpr (le_refl _)

theorem res_height_le (q : Residue (size z) a b) (l : le (height a) z) :
    height a = height b :=
  le_antisymm ((res_height q l).mp (le_refl _))
    ((res_height q (bound q.1)).mpr (le_refl _))

theorem res_act (l : le z w) (v : Valid (size w) a) (p : Residue (size z) a b)
    (r : le x z) : Residue (size z)
    (star (size w) a (size x)) (star (size z) b (size x)) :=
  res_star l v (vpow (le_trans r l)) p (Residue.start (vpow r))

theorem relocate (v : Valid (size b) a) (q : le c (height a)) (u : le c z) :
    ∃ d, Valid (size z) d ∧ le c (height d) ∧
      ∀ x, lt x b → lt x z → lt (act b a x) b → lt (act b a x) z →
        act z d x = act b a x := by
  by_cases l : le z b
  · obtain ⟨d,r⟩ := Residue.exists_of_pos (two_pow_pos z) v.1
    exact ⟨d,r.1,(res_height r u).mp q,fun _ _ m _ g =>
      (res_height_le (res_act l v r (le_of_lt m)) (le_of_lt g)).symm⟩
  have g := le_of_not_lt (fun e => l (le_of_lt e))
  have r : Valid (size z) a := ⟨v.1,le_trans v.2 (pow_le_pow_two g)⟩
  exact ⟨a,r,q,fun _ m _ k _ => res_height_eq (res_act g r (Residue.start v) (le_of_lt m)) k⟩

theorem Edge.reheight (p : Edge b h U V) (g : lt (V h) z) : Edge z h U V := by
  have m := lt_of_le_of_lt (p.right.high (zero_le _)) g
  have n := lt_trans p.gap m
  refine ⟨⟨n,p.left.ordered⟩,⟨g,p.right.ordered⟩,p.gap,?_⟩
  intro i l
  obtain ⟨a,w,u,f,e⟩ := p.witness i l
  obtain ⟨d,v,x,y⟩ := relocate w u (le_of_lt (lt_of_le_of_lt (p.left.high (zero_le _)) n))
  refine ⟨d,v,x,?_,?_⟩
  · intro j t
    have r := le_trans t (le_of_lt l)
    have k := f _ t
    rw [y _ (p.left.inRange r) (lt_of_le_of_lt (p.left.high r) n)
      (by rw [k]; exact p.right.inRange r)
      (by rw [k]; exact lt_of_le_of_lt (p.right.high r) g),k]
  have r := le_of_lt l
  have s := le_trans e (p.right.high (succ_le_of_lt l))
  rw [y _ (p.right.inRange r) (lt_of_le_of_lt (p.right.high r) g)
    (lt_of_le_of_lt s p.right.room) (lt_of_le_of_lt s g)]
  exact e
end
end F1PA.Machine.Ray
