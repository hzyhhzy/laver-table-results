import F1PA.RayPairsRed
import F1PA.ReduceAny
/-! Projection of formal pairs through arbitrarily many levels.
No iteration over external natural numbers is required. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 2600000
variable {M : Type} [Ops M] [IsPA M] {z t u a b x y c : M}

theorem res_top (l : le z t) : Residue (size z) (size t) (size z) :=
  Residue.mult (two_pow_pos _) (two_pow_pos _) (Multiple.size_mul l)

theorem res_star (l : le z t) (ha : Valid (size t) a) (hb : Valid (size t) b)
    (p : Residue (size z) a x) (q : Residue (size z) b y) :
    Residue (size z) (star (size t) a b) (star (size z) x y) := by
  obtain ⟨_,r,m⟩ := divisible_projection (two_pow_pos _) (last _) (res_top l)
    (lookup ha hb) _ _ p q
  exact m.unique (lookup p.1 q.1) ▸ r

theorem res_comp (l : le z t) (ha : Valid (size t) a) (hb : Valid (size t) b)
    (p : Residue (size z) a x) (q : Residue (size z) b y) :
    Residue (size z) (comp (size t) a b) (comp (size z) x y) := by
  obtain ⟨u,r⟩ := Residue.exists_of_pos (two_pow_pos z) (cvalid ha hb).1
  have v := Residue.start (Valid.one (two_pow_pos z))
  have w := Valid.one (two_pow_pos t)
  have m := res_star l (cvalid ha hb) w r v
  rw [comp_one ha hb] at m
  have n := res_star l ha (legal hb w) p (res_star l hb w q v)
  have e : u = comp (size z) x y := by
    apply first_inj r.1 (cvalid p.1 q.1)
    exact (m.unique n).trans (comp_one p.1 q.1).symm
  rwa [← e]

theorem res_K (l : le z t) (i : M) : Residue (size z) (K t i) (K z i) := by
  let P := fun i => Residue (size z) (K t i) (K z i)
  have dp : Definable P := (Graph.K t (var 0)).link (P:=Residue (size z))
    (Graph.K z (var 0)) (fun _ _ _ => app₂ (residue_def _))
  apply induction_on i dp
  · unfold P; rw [K0,K0]; exact Residue.start (Valid.one (two_pow_pos z))
  intro i ih
  unfold P; rw [KS,KS]
  exact res_star l (Valid.one (two_pow_pos _)) (vk _ _) (Residue.start (Valid.one (two_pow_pos _))) ih

theorem res_block (l : le z t) (i b : M) :
    Residue (size z) (block t i b) (block z i b) := by
  let P := fun x => Residue (size z) (block t i x) (block z i x)
  have dp : Definable P := (Graph.block t i (var 0)).link (P:=Residue (size z))
    (Graph.block z i (var 0)) (fun _ _ _ => app₂ (residue_def _))
  apply induction_on b dp
  · unfold P; rw [b0,b0]; exact res_top l
  intro x ih
  unfold P; rw [bS,bS]
  exact res_comp l (vk _ _) (vb _ _ _) (res_K l _) ih

theorem res_trans (l : le z t) (p : Residue (size t) a b) (q : Residue (size z) b c) :
    Residue (size z) a c := by
  obtain ⟨_,i,rfl⟩ := p
  obtain ⟨h,j,rfl⟩ := q
  obtain ⟨w,e⟩ := Multiple.size_mul l
  refine ⟨h,add (mul w i) j,?_⟩
  rw [e,mul_add,mul_assoc,add_assoc]

namespace Pair

def Projects (D : Pair t) (d : Pair z) :=
  Residue (size z) D.localRow d.localRow ∧ Residue (size z) D.path d.path

variable {D E : Pair t} {d e : Pair z}

theorem Projects.unique (p : D.Projects d) (q : D.Projects e) : d = e :=
  ext (p.1.unique q.1) (p.2.unique q.2)

theorem Projects.total (p : D.Projects d) (l : le z t) : Residue (size z) D.total d.total :=
  res_comp l D.vl D.vp p.1 p.2

theorem Projects.alpha (p : D.Projects d) (l : le z t) (v : Valid (size t) a)
    (q : Residue (size z) a x) : Residue (size z) (D.alpha a) (d.alpha x) :=
  res_comp l D.vl (legal D.vp v) p.1 (res_star l D.vp v p.2 q)

theorem Projects.applyRow (p : D.Projects d) (l : le z t) (v : Valid (size t) a)
    (q : Residue (size z) a x) : Residue (size z) (D.applyRow a) (d.applyRow x) :=
  res_star l D.vt v (p.total l) q

theorem Projects.join (p : E.Projects e) (q : D.Projects d) (l : le z t) :
    (E.join D).Projects (e.join d) :=
  ⟨p.alpha l D.vl q.1,res_comp l E.vp D.vp p.2 q.2⟩

theorem Projects.above (p : D.Projects d) (l : le c z) (v : D.Above c) : d.Above c := by
  have f : ∀ a b, Valid (size t) a → Residue (size z) a b → le c (height a) →
      le c (height b) := by
    intro a b h r e
    obtain ⟨k,i,w⟩ := r
    have n := (divides h.1).mpr e
    rw [w] at n
    have m : Multiple c (mul (size z) i) := by
      obtain ⟨j,q⟩ := Multiple.size_mul l
      rw [q]; exact ⟨_,mul_assoc _ _ _⟩
    exact (divides k.1).mp (m.cancel n)
  exact ⟨f _ _ D.vl p.1 v.1,f _ _ D.vp p.2 v.2⟩

theorem Projects.stage {i b : M} (p : D.Projects d) (l : le z t)
    (r : D.path = block t i b) : d.path = block z i b := by
  have q := p.2
  rw [r] at q
  exact q.unique (res_block l i b)

theorem proj_exists (z : M) (D : Pair t) : ∃ d : Pair z, D.Projects d := by
  obtain ⟨i,p⟩ := Residue.exists_of_pos (two_pow_pos z) D.vl.1
  obtain ⟨j,q⟩ := Residue.exists_of_pos (two_pow_pos z) D.vp.1
  exact ⟨⟨_,_,p.1,q.1⟩,p,q⟩

def proj (D : Pair t) (z : M) : Pair z := Classical.choose (proj_exists z D)

theorem projects (D : Pair t) (z : M) : D.Projects (D.proj z) :=
  Classical.choose_spec (proj_exists z D)

theorem proj_join (E D : Pair t) (l : le z t) :
    (E.join D).proj z = (E.proj z).join (D.proj z) :=
  (projects _ _).unique ((projects E _).join (projects D _) l)

theorem proj_self (D : Pair t) : D.proj t = D :=
  (projects _ _).unique ⟨Residue.start D.vl,Residue.start D.vp⟩

theorem proj_proj (D : Pair u) (l : le z t) : (D.proj t).proj z = D.proj z := by
  have p := D.projects t
  have q := (D.proj t).projects z
  exact ((D.projects z).unique ⟨res_trans l p.1 q.1,res_trans l p.2 q.2⟩).symm

variable (H : sat (Internal.empty (M:=M)) Tot)

theorem stage_above {h i j : M} (l : lt h i) (r : lt (critical H h) z)
    (p : d.path = block z i j) (q : le (S (critical H h)) (height d.localRow)) :
    d.Above (S (critical H h)) := by
  refine ⟨q,succ_le_of_lt ((fixed_iff d.vp r).mp ?_)⟩
  rw [p]; exact fixed_block H l r j

theorem stage_carry {h i j : M} {U : M → M} (l : lt h i)
    (p : d.path = block z i j) (q : le (S (critical H h)) (height d.localRow))
    (g : Edge z h (critical H) U) (n : le (critical H i) (U (num 0)))
    (v : le (critical H (add i j)) z) (m : lt (act z d.total (U h)) z) :
    Edge z h (critical H) (fun x => act z d.total (U x)) ∧
      le (critical H (add i j)) (act z d.total (U (num 0))) := by
  refine ⟨(stage_above H l g.left.room p q).carry g (lt_succ_self _) m,?_⟩
  have k := le_of_lt (g.right.inRange (zero_le h))
  unfold total
  rw [act_comp d.vl d.vp k]
  apply le_trans _ (expansive d.vl (act_bound d.vp k))
  have e := monotone d.vp n k
  rw [p,acts_block H (le_refl _) v] at e
  rwa [p]

end Pair
end
end F1PA.Machine.Ray
