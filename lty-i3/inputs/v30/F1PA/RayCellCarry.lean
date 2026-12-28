import F1PA.RayCell
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U V W X Y : M → M}


theorem Column.lower (c : Column z h U) (l : le r h) : Column z r U :=
  ⟨c.inRange l,fun _ _ a b => c.ordered _ _ a (le_trans b l)⟩

theorem Cell.carry (p : Cell z r b (U (num 0)) X) (q : Column z h U)
    (v : Valid (size z) a) (f : ∀ i, le i (S r) → act z a (X i) = Y i)
    (g : act z a (U (num 0)) = t) (l : lt t z) : Cell z r b t Y := by
  have u : lt (Y (S r)) t := by
    rw [← f _ (le_refl _),← g]
    exact strict v p.below (le_of_lt (q.inRange (zero_le h))) (g.symm ▸ l)
  refine ⟨p.coordinates.image v f (lt_trans u l),?_,u⟩
  rw [← f _ (zero_le _)]
  exact lt_of_lt_of_le p.above (expansive v (le_of_lt (p.coordinates.inRange (zero_le _))))

theorem Qualified.carry (p : Qualified z h r X U) (v : Valid (size z) a)
    (f : ∀ i, le i (S r) → act z a (X i) = Y i)
    (g : ∀ i, le i h → act z a (U i) = V i)
    (l : lt (V h) z) : Qualified z h r Y V := by
  have z' := p.col.image v g l
  obtain ⟨b,w,t,j,k⟩ := p.action
  have r' := p.room
  have pr := succ_le_of_lt r'
  refine ⟨r',z',p.cell.carry p.col v f (g _ (zero_le _)) (z'.inRange (zero_le _)),
    _,legal v w,?_,?_,?_⟩
  · rw [crit_app v w,← f _ (lt_succ.mp (succ_lt_succ (zero_lt_succ _)))]
    exact monotone v t (bound w)
  · intro i m
    have h' := lt_succ.mp (succ_lt_succ (lt_succ.mpr m))
    rw [← f _ h',transport v w (le_of_lt (p.cell.coordinates.inRange h')),j _ m,
      g _ (le_trans m (le_of_lt r'))]
  rw [← g _ (le_of_lt r'),transport v w (le_of_lt (p.col.inRange (le_of_lt r'))),← g _ pr]
  exact monotone v k (le_of_lt (p.col.inRange pr))
end
end F1PA.Machine.Ray
