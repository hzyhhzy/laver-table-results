import Almost.Face

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Seed
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Tree Obj
variable {V : Seed O}

theorem disp_sat (p : V.Obj (Face O)) (t : V.Ord)
    (g : V.Obj (Tree O → Tree O)) (r : V.Obj (O → Tree O)) (a : V.Raw) :
    Sat V (V.wide.Displays t (profile p) g.app r.app a)
      (fun x => (Frame.plain O).Displays (t.atx x) (p.atx x) (g.atx x) (r.atx x) (a.atx x)) := by
  have u0 := (Val.mem (Val.var a) (Val.var t))
  have u1 := (Sat.neg (Val.eq (Val.var a) (Val.base V)))
  have u2 := (Val.feq (Val.face (Val.var a)) (Val.var p))
  have u3 := (Sat.every (p:=fun (b : V.Obj (Tree O)) => ((b ∈ low (profile p).d) → ((mul a b) = (g.app b))))
      (((p.based.combine a.based Prod.mk).combine g.based Prod.mk).comp fun ⟨⟨v_p,v_a⟩,v_g⟩ => fun (b : Tree O) => ((b ∈ X v_p.d) → ((Tree.op v_a b) = (v_g b)))) (fun b =>
      (Sat.imp (Val.mem (Val.var b) (Val.dom (Val.var p))) (Val.eq (Val.op (Val.var a) (Val.var b)) (Val.app (Val.var g) (Val.var b))))))
  have u4 := (Sat.every (p:=fun (z : V.Obj (O)) => ((z < t) → ((clipAt z a) = (r.app z))))
      (((t.based.combine a.based Prod.mk).combine r.based Prod.mk).comp fun ⟨⟨v_t,v_a⟩,v_r⟩ => fun (z : O) => ((z < v_t) → ((Tree.cut z v_a) = (v_r z)))) (fun z =>
      (Sat.imp (Val.lt (Val.var z) (Val.var t)) (Val.eq (Val.cut (Val.var z) (Val.var a)) (Val.app (Val.var r) (Val.var z))))))
  have tr := (u0.and (u1.and (u2.and (u3.and u4))))
  constructor
  · intro e
    refine V.U.mono (tr.use ⟨e.mem,e.ne,e.face,e.app,e.proj⟩) ?_
    rintro x ⟨a0,a1,a2,a3,a4⟩
    exact ⟨a0,a1,a2,a3,a4⟩
  · intro h
    have z := tr.read (V.U.mono h fun _ e => ⟨e.mem,e.ne,e.face,e.app,e.proj⟩)
    obtain ⟨a0,a1,a2,a3,a4⟩ := z
    exact ⟨a0,a1,a2,a3,a4⟩

end ThreeHuge.Almost.Seed
