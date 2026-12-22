import Almost.Sheet
import Almost.Displays

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Seed
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Tree Obj
variable {V : Seed O}

theorem applied {α β γ : Type u} (p : α → β → γ) (a : V.Obj α) :
    (Obj.map p a).app = Obj.zip p a := by
  funext b
  exact Obj.ext (V.U.mono₃ (Obj.app_spec (Obj.map p a) b) (Obj.map_spec p a) (Obj.zip_spec p a b)
    fun x r s t => r.trans ((congrFun s (b.atx x)).trans t.symm))

theorem standard_sheet {t : V.Ord} {a : V.Raw} (h : a ∈ low t) (n : a ≠ V.base) :
    V.wide.Sheet t (label a) (mul a) (fun z => clipAt z a) := by
  let p := Obj.map Tree.face a
  let g := Obj.map Tree.op a
  let r := Obj.map (fun (a : Tree O) z => cut z a) a
  have b := V.U.both ((Val.var a).mem (Val.var t) |>.use h) (((Val.var a).eq (Val.base V)).neg.use n)
  have e := V.U.both (V.U.both (Obj.map_spec Tree.face a) (Obj.map_spec Tree.op a))
    (Obj.map_spec (fun (a : Tree O) z => cut z a) a)
  have q := (sheet_sat p t g r).read (V.U.mono₂ b e (fun x h e => by
    unfold p g r
    rw [e.1.1,e.1.2,e.2]
    exact Frame.plain_sheet.mpr (Tree.System.plain_sound h.1 h.2)))
  have eq : r.app = fun z => clipAt z a := by
    funext z
    exact Obj.ext (V.U.mono₃ (Obj.app_spec r z)
      (Obj.map_spec (fun (a : Tree O) z => cut z a) a) (Obj.zip_spec Tree.cut z a)
      fun x u v w => u.trans ((congrFun v (z.atx x)).trans w.symm))
  rw [eq,show g.app = mul a from applied Tree.op a] at q
  exact q

theorem internal_ext {a b : V.Raw} (ha : a ∈ low ⊤) (hb : b ∈ low ⊤)
    (na : a ≠ V.base) (nb : b ≠ V.base) (q : label a = label b)
    (h : ∀ k ∈ low (label a).d, mul a k = mul b k) : a = b := by
  have tr := (Sat.every (p:=fun (k : V.Obj (Tree O)) => ((k ∈ low (profile (Obj.map Tree.face a)).d) → ((mul a k) = (mul b k))))
      (a.based.combine b.based fun v_a v_b => fun (k : Tree O) => ((k ∈ X v_a.face.d) → ((Tree.op v_a k) = (Tree.op v_b k)))) (fun k =>
      (Sat.imp (Val.mem (Val.var k) (Val.dom (Val.face (Val.var a)))) (Val.eq (Val.op (Val.var a) (Val.var k)) (Val.op (Val.var b) (Val.var k))))))
  have r := V.U.both (low_good ha) (low_good hb)
  have n := V.U.both (((Val.var a).eq (Val.base V)).neg.use na)
    (((Val.var b).eq (Val.base V)).neg.use nb)
  have e := ((Val.var a).face.feq (Val.var b).face).use q
  refine Obj.ext (V.U.mono₃ r n (V.U.both e (tr.use h)) ?_)
  rintro x ⟨u,v⟩ ⟨an,bn⟩ ⟨eq,o⟩
  refine Good.ext u v an bn eq ?_
  intro k hk
  exact (op_small hk.1).symm.trans ((o _ hk).trans (op_small (hk.1.trans_eq (congrArg Face.d eq))))

theorem wide_sound (V : Seed O) (small : ∀ z : O, #(X z) ≤ #O) : V.wide.Sound := by
  have w := Frame.plain_sound small
  refine ⟨V.preserve_wf pred_wf,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t
    exact ((Val.base V).mem (Val.var t)).read (V.U.pure fun _ => unit_mem _)
  · change label (V.j E) = _
    rw [label_lit]
    refine face_ext (Obj.map_j V Face.d E.face) (Obj.map_j V Face.c E.face) ?_
    intro i
    exact Obj.ext (V.U.mono₂ (Obj.zip_spec Face.f (V.j (E : Tree O).face) i)
      (V.j_spec (E : Tree O).face) fun x h e => h.trans (congrArg (fun p : Face O => p.f (i.atx x)) e))
  · intro a
    exact (((Val.base V).op (Val.var a)).eq (Val.var a)).read (V.U.pure fun _ => op_unit_left _)
  · intro t
    exact (((Val.var t).cut (Val.base V)).eq (Val.base V)).read (V.U.pure fun _ => cut_unit _)
  · intro a y z h hy
    exact ((Val.var a).mem (Val.var z)).read (V.U.mono₂
      (((Val.var a).mem (Val.var y)).use h) (Obj.le_iff.mp hy)
      fun _ u v => mem_mono u v)
  · intro a b t ha hb
    exact (((Val.var a).op (Val.var b)).mem (Val.var t)).read
      (V.U.mono₂ (((Val.var a).mem (Val.var t)).use ha) (((Val.var b).mem (Val.var t)).use hb)
        fun _ p q => Good.op_mem p q)
  · intro a h z
    exact (((Val.var z).cut (Val.var a)).mem (Val.var z)).read
      (V.U.mono (low_good h) fun _ u => u.cut_mem _)
  · intro a z h
    exact (((Val.var z).cut (Val.var a)).eq (Val.var a)).read
      (V.U.mono (((Val.var a).mem (Val.var z)).use h) fun _ u => cut_of_le u.1)
  · exact fun _ _ h n => standard_sheet h n
  · exact fun _ ha _ hb na nb eq h => internal_ext ha hb na nb eq h
  · intro a b ha na hb
    exact ((Val.var b).pred (Val.var a)).read (V.U.mono₃ (low_good ha)
      (((Val.var a).eq (Val.base V)).neg.use na)
      (((Val.var b).mem (Val.var a).face.dom).use hb)
      fun _ h n v => w.lower_key ⟨le_top,h⟩ n v)
  · intro a b ha na hb
    exact (((Val.var a).op (Val.var b)).pred (Val.var a)).read (V.U.mono₃ (low_good ha)
      (((Val.var a).eq (Val.base V)).neg.use na)
      (((Val.var b).mem (Val.var a).face.dom).use hb)
      fun _ h n v => w.lower_app ⟨le_top,h⟩ n v)
  · intro a b ha na hb
    exact (((Val.var a).op ((Val.var a).face.dom.cut (Val.var b))).eq
      ((Val.var a).op (Val.var b))).read (V.U.mono₃ (low_good ha)
        (((Val.var a).eq (Val.base V)).neg.use na) (low_good hb)
        fun _ h n v => w.reduce ⟨le_top,h⟩ n ⟨le_top,v⟩)

theorem realize_internal (small : ∀ z : O, #(X z) ≤ #O)
    (p : V.Obj (Face O)) (t : V.Ord) (g : V.Obj (Tree O → Tree O)) (r : V.Obj (O → Tree O))
    (h : V.wide.Sheet t (profile p) g.app r.app) :
    ∃ a, V.wide.Displays t (profile p) g.app r.app a := by
  let Q := fun (x : Set O) (a : Tree O) =>
    (Frame.plain O).Displays (t.atx x) (p.atx x) (g.atx x) (r.atx x) a
  have u : Based V.s Q :=
    ((t.based.combine p.based Prod.mk).combine (g.based.combine r.based Prod.mk) Prod.mk).comp
      (fun ⟨⟨t,p⟩,⟨g,r⟩⟩ => (Frame.plain O).Displays t p g r)
  have b := (sheet_sat p t g r).use h
  obtain ⟨a,ha⟩ := V.witness u (V.U.mono b fun x k => Frame.plain_realize small _ _ _ _ k)
  exact ⟨a,(disp_sat p t g r a).read ha⟩

end ThreeHuge.Almost.Seed
