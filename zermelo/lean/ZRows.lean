import ZLabels
/-! Arithmetic as the bottom labels. -/
set_option autoImplicit false
namespace Zerm.Road
noncomputable section
variable (R : Road)

def ni (x : R.Number) : Nat := R.addr (.num x.get)
def nu (x : R.Number) : R.Label := R.nick (R.ni x)
theorem niBase (x : R.Number) : R.Win (.rel .base (R.ni x) (R.ni x)) := R.bottom _
theorem niAt (x : R.Number) : Ev fun n => R.atD n (R.ni x) = R.cv n x :=
  R.value (.num x.get)
theorem niNum (x : R.Number) : R.num (R.ni x) = x :=
  ((R.numEq _ x.get).mpr (R.niAt x)).trans (R.backN x)
theorem nuNum {k : Nat} (h : R.Win (.rel .base k k)) : R.nu (R.num k) = R.nick k :=
  (Cls.eq R.obsEquiv ..).mpr (R.baseObs (R.niBase _) h (R.niNum _))
theorem nuBase (x : R.Number) : R.labels.rel .base (R.nu x) (R.nu x) :=
  (R.labels_rel ..).mp (R.niBase x)
theorem nuSurj (x : R.Label) (h : R.labels.rel .base x x) : ∃ y, R.nu y = x :=
  ⟨R.num x.get,(R.nuNum (k:=x.get) h).trans (R.nickGet _)⟩
theorem nuInj {x y : R.Number} (h : R.nu x = R.nu y) : x = y := by
  have e := ((Cls.eq R.obsEquiv (R.ni x) (R.ni y)).mp h).2.1
  exact (R.niNum x).symm.trans (((R.numEq ..).mpr ((R.rel .eqN _ _).mp e)).trans (R.niNum y))
theorem nuLt (x y : R.Number) : R.labels.rel .ltN (R.nu x) (R.nu y) ↔ R.M.lt x y := by
  refine (R.labels_rel .ltN (R.ni x) (R.ni y)).symm.trans ?_
  apply (((R.stable .ltN (R.ni x) (R.ni y)).both (R.ltAt x y)).both
    ((R.niAt x).both (R.niAt y))).elim
  intro n h
  refine h.1.1.trans (Iff.trans ?_ h.1.2.symm)
  change R.atD n (R.ni x) < R.atD n (R.ni y) ↔ _
  rw [h.2.1,h.2.2]

theorem refused {i m : Nat} {f : Val → Nat} (r : (R.stage m).Refuses i f)
    (hi : i < (R.stage m).n)
    (ok : ∀ x y, (∀ k, k < (R.stage m).n → x k = y k) → f x = f y)
    (x : R.Number) (hx : Ev (fun n => R.cv n x = f (R.atD n)))
    (d : R.labels.edge (R.nick i) (R.nu x)) : False := by
  have c := R.later ((R.labels_edge i (R.ni x)).mpr d)
  have v := R.later (R.niBase x)
  have e : Ev (fun n => m ≤ n) := ⟨m,fun _ t => t⟩
  apply (((e.both v).both c).both ((R.niAt x).both hx)).elim
  intro n p
  exact (r.later hi ok (R.goes p.1.1.1)).noEntry _ p.1.1.2 p.1.2 (p.2.1.trans p.2.2)

theorem rowInduction (z : R.Label) (h : R.labels.edge z (R.nu R.M.zero))
    (s : ∀ x, R.labels.edge z (R.nu x) → R.labels.edge z (R.nu (R.M.suc x))) (y) :
    R.labels.edge z (R.nu y) := by
  obtain ⟨i,rfl⟩ : ∃ i, R.nick i = z := ⟨_,R.nickGet z⟩
  obtain ⟨m,v⟩ := R.meets (.ind i (R.ni y))
  obtain ⟨hi,t⟩ := (show Room.InductiveCase i (R.ni y) _ from v)
  rcases t with q|q|q|⟨k,c,d,q⟩
  · exact (R.no (R.niBase y) ⟨m,q⟩).elim
  · exact (R.labels_edge i (R.ni y)).mp ⟨m,q⟩
  · exact (R.refused q hi (fun _ _ _ => rfl) R.M.zero R.zeroAt h).elim
  · have a : R.labels.edge (R.nick i) (R.nu (R.num k)) := by
      rw [R.nuNum ⟨m,c⟩];exact (R.labels_edge ..).mp ⟨m,d⟩
    have l : max k k + 1 ≤ (R.stage m).n := c.1
    exact (R.refused q hi (fun _ _ u => congrArg Nat.succ (u k (by omega)))
      (R.M.suc (R.num k)) (((R.sucAt _).both (R.numAt k)).lift fun _ e =>
        e.1.trans (congrArg Nat.succ e.2)) (s _ a)).elim
end
end Zerm.Road
