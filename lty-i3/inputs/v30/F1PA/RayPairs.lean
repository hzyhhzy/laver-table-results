import F1PA.RayShort
/-! §5.3 formal arrows at a common table height. Equality retains both
row numbers. All four algebraic identities apply before imposing the
cutoff and the condition that the path be a stage block. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 2700000
variable {M : Type} [Ops M] {z a b c d t u v w i h : M}

structure Pair (z : M) where
  localRow : M
  path : M
  vl : Valid (size z) localRow
  vp : Valid (size z) path

namespace Pair
variable [IsPA M]

def raw (D : Pair z) : F1.Arrow (Row z) :=
  ⟨⟨D.localRow,D.vl⟩,⟨D.path,D.vp⟩⟩

omit [IsPA M] in
theorem ext {D E : Pair z} (l : D.localRow = E.localRow) (p : D.path = E.path) : D = E := by
  cases D; cases E; congr

omit [IsPA M] in
theorem raw_inj {D E : Pair z} (e : D.raw = E.raw) : D = E :=
  ext (congrArg (fun A => A.localRow.val) e) (congrArg (fun A => A.path.val) e)

def total (D : Pair z) := comp (size z) D.localRow D.path
def alpha (D : Pair z) (a : M) := comp (size z) D.localRow (star (size z) D.path a)
def applyRow (D : Pair z) (a : M) := star (size z) D.total a

theorem vt (D : Pair z) : Valid (size z) D.total := cvalid D.vl D.vp
theorem va (D : Pair z) (v : Valid (size z) a) : Valid (size z) (D.alpha a) :=
  cvalid D.vl (legal D.vp v)
theorem vr (D : Pair z) (v : Valid (size z) a) : Valid (size z) (D.applyRow a) :=
  legal D.vt v

def join (E D : Pair z) : Pair z :=
  ⟨E.alpha D.localRow,comp (size z) E.path D.path,E.va D.vl,cvalid E.vp D.vp⟩

def localOnly (p : Valid (size z) w) : Pair z :=
  ⟨w,size z,p,Valid.top (two_pow_pos _)⟩

theorem local_join (E D : Pair z) :
    (E.join D).localRow = comp (size z) E.localRow (star (size z) E.path D.localRow) := rfl

theorem factor (D : Pair z) (p : Valid (size z) a) :
    comp (size z) (D.alpha a) D.path = comp (size z) D.total a :=
  congrArg Subtype.val (F1.Arrow.factor D.raw ⟨_,p⟩)

theorem total_join (E D : Pair z) :
    (E.join D).total = comp (size z) E.total D.total :=
  congrArg Subtype.val (F1.Arrow.total_join E.raw D.raw)

theorem join_assoc (E D C : Pair z) : (E.join D).join C = E.join (D.join C) :=
  raw_inj (F1.Arrow.join_assoc E.raw D.raw C.raw)

theorem alpha_join (E D : Pair z) (p : Valid (size z) a) :
    (E.join D).alpha a = E.alpha (D.alpha a) :=
  congrArg Subtype.val (F1.Arrow.update_join E.raw D.raw ⟨_,p⟩)

theorem alpha_local (D : Pair z) (p : Valid (size z) w) (q : Valid (size z) a) :
    D.alpha (comp (size z) w a) = comp (size z) (D.applyRow w) (D.alpha a) :=
  congrArg Subtype.val (F1.Arrow.update_local D.raw ⟨_,p⟩ ⟨_,q⟩)

theorem same_pair (D : Pair z) (p : Valid (size z) w) :
    D.join (localOnly p) = (localOnly (D.vr p)).join D :=
  raw_inj (F1.Arrow.same_pair D.raw ⟨_,p⟩)

theorem recompute (D : Pair z) (p : Valid (size z) w) (q : Valid (size z) a) :
    (D.join (localOnly p)).alpha a = comp (size z) (D.applyRow w) (D.alpha a) :=
  congrArg Subtype.val (F1.Arrow.recompute D.raw ⟨_,p⟩ ⟨_,q⟩)

theorem join_path {E D : Pair z} (p : D.path = block z t u)
    (q : E.path = block z (add t u) v) : (E.join D).path = block z t (add u v) := by
  change comp (size z) E.path D.path = _
  rw [p,q,split]

/-- The parameter c is the first point allowed to move. -/
def Above (D : Pair z) (c : M) := le c (height D.localRow) ∧ le c (height D.path)

theorem comp_above (p : Valid (size z) a) (q : Valid (size z) b)
    (l : le c (height a)) (r : le c (height b)) :
    le c (height (comp (size z) a b)) := by
  apply le_of_not_lt
  intro e
  have m := lt_of_lt_of_le e l
  exact lt_irrefl _ ((comp_fixed p q (lt_of_lt_of_le m (bound p))).mpr
    ⟨m,lt_of_lt_of_le e r⟩)

theorem Above.total_cut {D : Pair z} (p : D.Above c) : le c (height D.total) :=
  comp_above D.vl D.vp p.1 p.2

theorem Above.join {E D : Pair z} (p : E.Above c) (q : D.Above c) : (E.join D).Above c :=
  ⟨comp_above E.vl (legal E.vp D.vl) p.1 (le_trans q.1 (above (lookup E.vp D.vl))),
   comp_above E.vp D.vp p.2 q.2⟩

theorem Above.carry {D : Pair z} (p : D.Above c) {U b₀ : M → M}
    (e : Edge z h b₀ U) (low : lt (b₀ h) c)
    (r : lt (act z D.total (U h)) z) :
    Edge z h b₀ (fun i => act z D.total (U i)) := by
  apply e.carry D.vt _ (fun _ _ => rfl) r
  exact fun i l => fixed D.vt (lt_of_lt_of_le (lt_of_le_of_lt (e.left.high l) low) p.total_cut)

end Pair
end
end F1PA.Machine.Ray
