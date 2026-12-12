import ZRoom
/-! The only use of standard unboundedness in the negative model is to get
    a system of increasing actions. The diagonal argument supplies *one*
    persistent refusal to every numerical order with a long first row. -/
set_option autoImplicit false
namespace Zerm.Room
open LaverCPS LaverCPS.InnerInduction StableRows

def Bars (S : Room) := 0 < S.n ∧ ∀ w p t, S.G.holds w p t →
  ∀ m, w.e m < t 0 → Above (coord ((S.v 0).f w p)) m → w.C (t 2)

theorem Bars.later {S T : Room} (h : Bars S) (e : S ≼ᵣ T) : Bars T := by
  obtain ⟨l,f,u,b⟩ := e
  refine ⟨Nat.lt_of_lt_of_le h.1 l,?_⟩
  intro w p t g m hm
  rw [b 0 h.1]
  exact h.2 w _ _ (u w p t g) m hm

def witness {P : Dom} : Ty (P ⋄ N ⋄ N) :=
  pureT (fun _ v => Above v.1.2 v.2) (fun _ _ _ => Iff.rfl)

theorem blocked {s : System} (j : s.M) (h : 0 < s.pt j 0)
    (lb : ∀ x y m, 2^x ≤ y → Above y m → s.pt j x ≤ m) :
    ∃ S : Room, Bars S := by
  apply Classical.byContradiction
  intro k
  apply LaverCPS.impossible h
  intro P G a x
  have g := growPow a x
  rcases g.fresh witness with u|u
  · apply u.forget
    intro w p t hp v
    refine ⟨(p.1.1,p.2),avPair.mpr ⟨(avPair.mp (avPair.mp hp).1).1,(avPair.mp hp).2⟩,
      v.1.1,?_⟩
    exact lb _ _ _ v.1.2 v.2
  · let q := liftN (snd P N)
    let S : Room := ⟨_,_,u,1,fun _ => q,fun _ w p t _ => guardPt w _ t⟩
    exfalso
    apply k
    refine ⟨S,Nat.zero_lt_one,?_⟩
    intro w p t d m hm v
    exact Ty.call (E:=witness (P:=P)) (x:=m) (p:=p) d.2 hm v

theorem seed (u : ∀ x, ∃ m, Above x m) : ∃ S : Room, Bars S := by
  obtain ⟨j,h,v⟩ := StableRows.seed LaverConstruction.family u
  exact blocked _ h v

/-- Each open condition gives a concrete standard valuation. -/
def Trace (S : Room) (w : Frame) (p : El S.P w) (t : SeqN) :=
  S.G.holds w p t ∧ Av S.P w p t ∧ ¬ w.C (t 2) ∧ ¬ w.C (t 5)

theorem traceExists (S : Room) : ∃ w p t, Trace S w p t := by
  obtain ⟨w,hw,Y,p,hp,h,u⟩ := S.sat 5
  have bad (i : Nat) (l : i ≤ w.h) : ¬ w.C (Y.y 0 i) := fun c => u (w.up _ _ (Nat.le_trans
    (Nat.le_of_lt (Y.gap (i:=0) (j:=5) (by decide) (by decide) l))
    (Y.first (Nat.le_refl _))) c)
  exact ⟨w,p,_,h,hp,bad 2 (by omega),bad 5 hw⟩

noncomputable def fr (S : Room) := Classical.choose S.traceExists
noncomputable def value (S : Room) : El S.P S.fr := Classical.choose (Classical.choose_spec S.traceExists)
noncomputable def now (S : Room) : SeqN :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec S.traceExists))
theorem recorded (S : Room) : Trace S S.fr S.value S.now :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec S.traceExists))
noncomputable def label (S : Room) (i : Nat) : Obj S.fr := (S.v i).f _ S.value
noncomputable def digit (S : Room) (i : Nat) := coord (S.label i)

theorem Bars.noLong {S : Room} (b : Bars S) (i : Nat) :
    ¬ Above (S.digit 0) (S.digit i) := fun h =>
  S.recorded.2.2.1 (b.2 _ _ _ S.recorded.1 _ (Nat.lt_of_le_of_lt (num_le (S.label i))
    (Nat.lt_of_le_of_lt ((S.v i).bound ..) S.recorded.2.1)) h)
#print axioms seed
end Zerm.Room
