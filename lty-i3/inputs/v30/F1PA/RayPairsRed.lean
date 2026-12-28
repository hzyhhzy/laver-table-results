import F1PA.RayPairs
/-! The neighboring-table projection preserves composition, both
entries of a formal arrow, and the action on saved local rows. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 2600000
variable {M : Type} [Ops M] [IsPA M] {z a b x y c : M}

theorem valid_high (p : Red (size z) a x) : Valid (size (S z)) a := by
  refine ⟨red_lt p,?_⟩
  rw [show size (S z) = add (size z) (size z) from two_pow_succ _]
  rcases p.2 with e|e
  · rw [e]; exact le_trans p.1.2 (le_add_right _ _)
  rw [e]; exact add_le_add_left p.1.2 _

theorem red_star (p : Red (size z) a x) (q : Red (size z) b y) :
    Red (size z) (star (size (S z)) a b) (star (size z) x y) := by
  obtain ⟨u,r,m⟩ := project (lookup (valid_high p) (valid_high q)) p q
  exact m.unique (lookup p.1 q.1) ▸ r

theorem red_comp (p : Red (size z) a x) (q : Red (size z) b y) :
    Red (size z) (comp (size (S z)) a b) (comp (size z) x y) := by
  obtain ⟨u,r⟩ := red_half (cvalid (valid_high p) (valid_high q))
  have v := red_small (Valid.one (two_pow_pos z))
  have m := red_star r v
  rw [comp_one (valid_high p) (valid_high q)] at m
  have n := red_star p (red_star q v)
  have e : u = comp (size z) x y := by
    apply first_inj r.1 (cvalid p.1 q.1)
    rw [comp_one p.1 q.1]
    exact m.unique n
  rwa [← e]

theorem red_block (z i t : M) :
    Red (size z) (block (S z) i t) (block z i t) := by
  let P := fun t => Red (size z) (block (S z) i t) (block z i t)
  have dp : Definable P := (Graph.block (S z) i (var 0)).link (P:=Red (size z))
    (Graph.block z i (var 0)) (fun _ _ _ => dp_red _)
  apply induction_on t dp
  · unfold P; rw [b0,b0,show size (S z) = add (size z) (size z) from two_pow_succ _]
    exact red_top (two_pow_pos z)
  intro t ih
  unfold P; rw [bS,bS]
  exact red_comp (pow_red _ _) ih

namespace Pair

def Reduces (D : Pair (S z)) (d : Pair z) :=
  Red (size z) D.localRow d.localRow ∧ Red (size z) D.path d.path

variable {D E : Pair (S z)} {d e : Pair z}

theorem Reduces.unique (p : D.Reduces d) (q : D.Reduces e) : d = e :=
  ext (p.1.unique q.1) (p.2.unique q.2)

theorem Reduces.total (p : D.Reduces d) : Red (size z) D.total d.total :=
  red_comp p.1 p.2

theorem Reduces.alpha (p : D.Reduces d) (q : Red (size z) a x) :
    Red (size z) (D.alpha a) (d.alpha x) :=
  red_comp p.1 (red_star p.2 q)

theorem Reduces.applyRow (p : D.Reduces d) (q : Red (size z) a x) :
    Red (size z) (D.applyRow a) (d.applyRow x) :=
  red_star p.total q

theorem Reduces.join (p : E.Reduces e) (q : D.Reduces d) :
    (E.join D).Reduces (e.join d) := ⟨p.alpha q.1,red_comp p.2 q.2⟩

theorem Reduces.above (p : D.Reduces d) (l : le c z) (u : D.Above c) : d.Above c :=
  ⟨(transfer p.1 l).mp u.1,(transfer p.2 l).mp u.2⟩

theorem Reduces.stage {t u : M} (p : D.Reduces d) (r : D.path = block (S z) t u) :
    d.path = block z t u := by
  have q := p.2
  rw [r] at q
  exact q.unique (red_block z t u)

theorem lower_exists (D : Pair (S z)) : ∃ d, D.Reduces d := by
  obtain ⟨l,h⟩ := red_half D.vl
  obtain ⟨a,g⟩ := red_half D.vp
  exact ⟨⟨l,a,h.1,g.1⟩,h,g⟩

def lower (D : Pair (S z)) : Pair z := Classical.choose (lower_exists D)

theorem lower_spec (D : Pair (S z)) : D.Reduces D.lower :=
  Classical.choose_spec (lower_exists D)

theorem lower_join (E D : Pair (S z)) : (E.join D).lower = E.lower.join D.lower :=
  (lower_spec _).unique ((lower_spec E).join (lower_spec D))

theorem lower_alpha (D : Pair (S z)) (q : Red (size z) a x) :
    Red (size z) (D.alpha a) (D.lower.alpha x) := (lower_spec D).alpha q

end Pair
end
end F1PA.Machine.Ray
