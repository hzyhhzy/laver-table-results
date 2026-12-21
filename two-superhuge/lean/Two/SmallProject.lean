import Two.Diagram

/-! Projection of an entire diagram, including the two simultaneous
readouts. All referenced ordinals must be below the new cap. -/
set_option autoImplicit false
namespace Q5Bounds.Q5.Lower.Two.Small
open Q5Bounds.FiniteTable
variable {F : BinaryFamily} {m c n s : Nat}

theorem downSig {a x : Nat} (cm : c ≤ m)
    (e : signature m a = x) (sm : x < c) : signature c a = x := by
  have eq (i) (lo : i ≤ c) : i ≤ signature c a ↔ i ≤ signature m a :=
    (le_signature _ _ _ lo).trans (le_signature _ _ _ (lo.trans cm)).symm
  have t := (eq x sm.le).mpr e.ge
  have u := (eq (x+1) sm).not.mpr (Nat.not_le.mpr (show signature m a < x+1 by omega))
  omega

theorem downAct {a x y : Nat} (cm : c ≤ m)
    (e : act F m a x = y) (sm : y < c) : act F c a x = y := by
  have eq (i) (lo : i ≤ c) : i ≤ act F c a x ↔ i ≤ act F m a x :=
    (le_act_iff _ _ _ _ _ lo).trans (le_act_iff _ _ _ _ _ (lo.trans cm)).symm
  have t := (eq y sm.le).mpr e.ge
  have u := (eq (y+1) sm).not.mpr (Nat.not_le.mpr (show act F m a x < y+1 by omega))
  omega

theorem downProd {a b x y : Nat} (cm : c ≤ m)
    (e : act F m ((F m).mul a b) x = y) (sm : y < c) :
    act F c ((F c).mul a b) x = y := by
  have same : congruent m c ((F m).mul a b) ((F c).mul a b) := by
    rw [congruent,Nat.min_eq_left cm,(F m).projection (F c) (Nat.pow_dvd_pow 2 cm),
      Nat.mod_eq_of_lt ((F c).mul_lt _ _)]
  have z := congruent_read F m (x:=x) same (e.trans_lt sm)
  exact downAct cm (z.symm.trans e) sm

theorem downWindow (cm : c ≤ m) (sn : s < n)
    (z : Nat → Nat) (v q w τ r Y G : Nat) (z0 : z n < c)
    (g : Grid F m n z)
    (whole : 0 < v ∧ v < q ∧ q < w ∧ w < τ ∧ τ < r ∧ r < z 0 ∧
      signature m Y = 0 ∧ act F m Y 0 = q ∧ act F m Y v = w ∧
      act F m Y q = τ ∧ act F m Y w = r ∧ signature m G = r ∧
      act F m G r = z 0 ∧ act F m Y r = z 0 ∧
      ∀ i, i < s → act F m ((F m).mul G Y) (z i) = act F m G (z i) ∧
        act F m ((F m).mul G G) (z i) = act F m G (z i) ∧ act F m G (z i) < z s) :
    Diagram F c n s := by
  obtain ⟨a,b,d,e,f,h,sy,y0,yv,yq,yw,sg,gr,yr,read⟩ := whole
  have cap (i) (le : i ≤ n) : z i < c := (g.mono le le_rfl).trans_lt z0
  have zr := cap 0 (Nat.zero_le _)
  refine ⟨z,v,q,w,τ,r,Y,G,⟨g.strict,z0,?_⟩,a,b,d,e,f,h,downSig cm sy (by omega),
    downAct cm y0 (by omega),downAct cm yv (by omega),downAct cm yq (by omega),
    downAct cm yw (by omega),downSig cm sg (by omega),
    downAct cm gr zr,downAct cm yr zr,?_⟩
  · intro i j k l ij jk kl ln
    obtain ⟨u,ui,uj,uk,ul⟩ := g.four ij jk kl ln
    exact ⟨u,downSig cm ui (cap _ (by omega)),downAct cm uj (cap _ (by omega)),
      downAct cm uk (cap _ (by omega)),downAct cm ul (cap _ ln)⟩
  · intro i lt
    obtain ⟨a1,a2,hg⟩ := read i lt
    have l := hg.trans (cap _ sn.le)
    have same := downAct (F:=F) (a:=G) (x:=z i) cm rfl l
    rw [same]
    exact ⟨downProd cm a1 l,downProd cm a2 l,hg⟩

end Q5Bounds.Q5.Lower.Two.Small
