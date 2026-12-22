import Almost.Sound

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Seed
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Tree Obj
variable {V : Seed O} {a b c : V.Raw} {i z : V.Ord}

theorem monotone_low (h : a ∈ low i) (e : i ≤ z) : a ∈ low z :=
  V.U.mono₂ (((Val.var a).mem (Val.var i)).use h) (le_iff.mp e)
    (fun _ p q => mem_mono p q)

theorem good_up (h : a ∈ low i) : a ∈ low ⊤ := monotone_low h le_top

theorem base_low (z : V.Ord) : V.base ∈ low z :=
  ((Val.base V).mem (Val.var z)).read (V.U.pure fun _ => unit_mem _)

theorem mul_low (ha : a ∈ low i) (hb : b ∈ low i) : mul a b ∈ low i :=
  (((Val.var a).op (Val.var b)).mem (Val.var i)).read
    (V.U.mono₂ (((Val.var a).mem (Val.var i)).use ha)
      (((Val.var b).mem (Val.var i)).use hb) (fun _ p q => Good.op_mem p q))

theorem left_base (a : V.Raw) : mul V.base a = a :=
  (((Val.base V).op (Val.var a)).eq (Val.var a)).read (V.U.pure fun _ => op_unit_left _)

theorem right_base (ha : a ∈ low i) : mul a V.base = V.base :=
  (((Val.var a).op (Val.base V)).eq (Val.base V)).read
    (V.U.mono (low_good ha) fun _ p => Good.op_unit p)

theorem clip_base (z : V.Ord) : clipAt z V.base = V.base :=
  (((Val.var z).cut (Val.base V)).eq (Val.base V)).read (V.U.pure fun _ => cut_unit _)

theorem clip_low (ha : a ∈ low i) (z : V.Ord) : clipAt z a ∈ low z :=
  (((Val.var z).cut (Val.var a)).mem (Val.var z)).read
    (V.U.mono (low_good ha) fun _ u => u.cut_mem _)

theorem clip_eq (h : a ∈ low z) : clipAt z a = a :=
  (((Val.var z).cut (Val.var a)).eq (Val.var a)).read
    (V.U.mono (((Val.var a).mem (Val.var z)).use h) fun _ u => cut_of_le u.1)

theorem clip_clip {u : V.Ord} (ha : a ∈ low i) (e : u ≤ z) :
    clipAt u (clipAt z a) = clipAt u a :=
  (((Val.var u).cut ((Val.var z).cut (Val.var a))).eq ((Val.var u).cut (Val.var a))).read
    (V.U.mono₂ (low_good ha) (le_iff.mp e)
      fun _ h k => (h.cut_comm _ _).trans (by rw [min_eq_left k]))

theorem clip_act (ha : a ∈ low i) (h : (label a).c < z) :
    (label (clipAt z a)).c = (label a).c :=
  (((Val.var z).cut (Val.var a)).face.crit.eq (Val.var a).face.crit).read
    (V.U.mono₂ (low_good ha) (((Val.var a).face.crit.lt (Val.var z)).use h)
      fun _ p q => p.cut_crit q)

theorem clip_mul {t : V.Ord} (ha : a ∈ low i) (hb : b ∈ low t) (z : V.Ord) :
    clipAt z (mul a b) = mul (clipAt z a) (clipAt z b) :=
  (((Val.var z).cut ((Val.var a).op (Val.var b))).eq
    (((Val.var z).cut (Val.var a)).op ((Val.var z).cut (Val.var b)))).read
    (V.U.mono₂ (low_good ha) (low_good hb) fun _ p q => p.projection q _)

theorem distributive {t u : V.Ord} (ha : a ∈ low i) (hb : b ∈ low t)
    (hc : c ∈ low u) : mul a (mul b c) = mul (mul a b) (mul a c) :=
  (((Val.var a).op ((Val.var b).op (Val.var c))).eq
    (((Val.var a).op (Val.var b)).op ((Val.var a).op (Val.var c)))).read
    (V.U.mono₃ (low_good ha) (low_good hb) (low_good hc)
      fun _ p q r => p.ld q r)

theorem op_reduce {t : V.Ord} (_ha : a ∈ low i) (_ne : a ≠ V.base)
    (hb : b ∈ low t) (e : (label a).d ≤ z) :
    mul a (clipAt z b) = mul a b := by
  refine (((Val.var a).op ((Val.var z).cut (Val.var b))).eq ((Val.var a).op (Val.var b))).read ?_
  exact V.U.mono₂ (low_good hb) (((Val.var a).face.dom.le (Val.var z)).use e)
    (fun x u k => by
      have t : (a.atx x).dom ≤ z.atx x := k
      change (a.atx x).op (cut (z.atx x) (b.atx x)) = _
      rw [Tree.op, u.cut_comm,min_eq_left t]
      rfl)

theorem before_base (V : Seed O) : (label V.base).c = ⊤ :=
  ((Val.base V).face.crit.eq (Val.top V)).read (V.U.pure fun _ => rfl)

def desc (b a : V.Raw) := a ≠ V.base ∧ ∃ c, b = mul a c

theorem desc_wf (V : Seed O) : WellFounded (desc (V:=V)) := by
  refine Subrelation.wf ?_ (V.preserve_wf (Tree.op_wf (O:=O)))
  intro a b h
  obtain ⟨n,c,rfl⟩ := h
  exact V.U.mono₂ (((Val.var b).eq (Val.base V)).neg.use n) (Obj.zip_spec Tree.op b c)
    fun x k e => ⟨k,c.atx x,e⟩

end ThreeHuge.Almost.Seed
