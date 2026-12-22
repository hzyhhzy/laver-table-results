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

theorem sheet_sat (p : V.Obj (Face O)) (t : V.Ord)
    (g : V.Obj (Tree O → Tree O)) (r : V.Obj (O → Tree O)) :
    Sat V (V.wide.Sheet t (profile p) g.app r.app)
      (fun x => (Frame.plain O).Sheet (t.atx x) (p.atx x) (g.atx x) (r.atx x)) := by
  have u0 := (Val.fits (Val.var p) (Val.var t))
  have u1 := (Sat.every (p:=fun (b : V.Obj (Tree O)) => ((b ∈ low (profile p).d) → ((g.app b) ∈ low t)))
      (((p.based.combine g.based Prod.mk).combine t.based Prod.mk).comp fun ⟨⟨v_p,v_g⟩,v_t⟩ => fun (b : Tree O) => ((b ∈ X v_p.d) → ((v_g b) ∈ X v_t))) (fun b =>
      (Sat.imp (Val.mem (Val.var b) (Val.dom (Val.var p))) (Val.mem (Val.app (Val.var g) (Val.var b)) (Val.var t)))))
  have u2 := (Sat.every (p:=fun (z : V.Obj (O)) => ((z < t) → ((r.app z) ∈ low z)))
      (t.based.combine r.based fun v_t v_r => fun (z : O) => ((z < v_t) → ((v_r z) ∈ X z))) (fun z =>
      (Sat.imp (Val.lt (Val.var z) (Val.var t)) (Val.mem (Val.app (Val.var r) (Val.var z)) (Val.var z)))))
  have u3 := (Sat.imp (Val.eq (Val.crit (Val.var p)) (Val.dom (Val.var p))) (Sat.every (p:=fun (b : V.Obj (Tree O)) => ((b ∈ low (profile p).d) → ((g.app b) = b)))
      (p.based.combine g.based fun v_p v_g => fun (b : Tree O) => ((b ∈ X v_p.d) → ((v_g b) = b))) (fun b =>
      (Sat.imp (Val.mem (Val.var b) (Val.dom (Val.var p))) (Val.eq (Val.app (Val.var g) (Val.var b)) (Val.var b))))))
  have u4 := (Val.eq (Val.app (Val.var g) (Val.base V)) (Val.base V))
  have u5 := (Sat.every (p:=fun (b : V.Obj (Tree O)) => ((b ∈ low (profile p).d) → (∀ c : V.Obj (Tree O), ((c ∈ low (profile p).d) → ((g.app (mul b c)) = (mul (g.app b) (g.app c)))))))
      (p.based.combine g.based fun v_p v_g => fun (b : Tree O) => ((b ∈ X v_p.d) → (∀ c : Tree O, ((c ∈ X v_p.d) → ((v_g (Tree.op b c)) = (Tree.op (v_g b) (v_g c))))))) (fun b =>
      (Sat.imp (Val.mem (Val.var b) (Val.dom (Val.var p))) (Sat.every (p:=fun (c : V.Obj (Tree O)) => ((c ∈ low (profile p).d) → ((g.app (mul b c)) = (mul (g.app b) (g.app c)))))
      (((p.based.combine g.based Prod.mk).combine b.based Prod.mk).comp fun ⟨⟨v_p,v_g⟩,v_b⟩ => fun (c : Tree O) => ((c ∈ X v_p.d) → ((v_g (Tree.op v_b c)) = (Tree.op (v_g v_b) (v_g c))))) (fun c =>
      (Sat.imp (Val.mem (Val.var c) (Val.dom (Val.var p))) (Val.eq (Val.app (Val.var g) (Val.op (Val.var b) (Val.var c))) (Val.op (Val.app (Val.var g) (Val.var b)) (Val.app (Val.var g) (Val.var c))))))))))
  have u6 := (Sat.every (p:=fun (b : V.Obj (Tree O)) => ((b ∈ low (profile p).d) → ((profile (Obj.map Tree.face (g.app b))).c = ((profile p).f (profile (Obj.map Tree.face b)).c))))
      (p.based.combine g.based fun v_p v_g => fun (b : Tree O) => ((b ∈ X v_p.d) → ((v_g b).face.c = (v_p.f b.face.c)))) (fun b =>
      (Sat.imp (Val.mem (Val.var b) (Val.dom (Val.var p))) (Val.eq (Val.crit (Val.face (Val.app (Val.var g) (Val.var b)))) (Val.act (Val.var p) (Val.crit (Val.face (Val.var b))))))))
  have u7 := (Sat.every (p:=fun (b : V.Obj (Tree O)) => ((b ∈ low (profile p).d) → (∀ i : V.Obj (O), ((i < (profile p).d) → (((profile (Obj.map Tree.face (g.app b))).f ((profile p).f i)) = ((profile p).f ((profile (Obj.map Tree.face b)).f i)))))))
      (p.based.combine g.based fun v_p v_g => fun (b : Tree O) => ((b ∈ X v_p.d) → (∀ i : O, ((i < v_p.d) → (((v_g b).face.f (v_p.f i)) = (v_p.f (b.face.f i))))))) (fun b =>
      (Sat.imp (Val.mem (Val.var b) (Val.dom (Val.var p))) (Sat.every (p:=fun (i : V.Obj (O)) => ((i < (profile p).d) → (((profile (Obj.map Tree.face (g.app b))).f ((profile p).f i)) = ((profile p).f ((profile (Obj.map Tree.face b)).f i)))))
      (((p.based.combine g.based Prod.mk).combine b.based Prod.mk).comp fun ⟨⟨v_p,v_g⟩,v_b⟩ => fun (i : O) => ((i < v_p.d) → (((v_g v_b).face.f (v_p.f i)) = (v_p.f (v_b.face.f i))))) (fun i =>
      (Sat.imp (Val.lt (Val.var i) (Val.dom (Val.var p))) (Val.eq (Val.act (Val.face (Val.app (Val.var g) (Val.var b))) (Val.act (Val.var p) (Val.var i))) (Val.act (Val.var p) (Val.act (Val.face (Val.var b)) (Val.var i))))))))))
  have u8 := (Sat.every (p:=fun (z : V.Obj (O)) => ((z < t) → (V.wide.Window (profile p) z (r.app z) (label (r.app z)))))
      (((t.based.combine p.based Prod.mk).combine r.based Prod.mk).comp fun ⟨⟨v_t,v_p⟩,v_r⟩ => fun (z : O) => ((z < v_t) → (View v_p z (v_r z)))) (fun z =>
      (Sat.imp (Val.lt (Val.var z) (Val.var t)) (Val.win (Val.var p) (Val.var z) (Val.app (Val.var r) (Val.var z))))))
  have u9 := (Sat.every (p:=fun (z : V.Obj (O)) => ((z < t) → (∀ y : V.Obj (O), ((y < z) → ((clipAt y (r.app z)) = (r.app y))))))
      (t.based.combine r.based fun v_t v_r => fun (z : O) => ((z < v_t) → (∀ y : O, ((y < z) → ((Tree.cut y (v_r z)) = (v_r y)))))) (fun z =>
      (Sat.imp (Val.lt (Val.var z) (Val.var t)) (Sat.every (p:=fun (y : V.Obj (O)) => ((y < z) → ((clipAt y (r.app z)) = (r.app y))))
      (z.based.combine r.based fun v_z v_r => fun (y : O) => ((y < v_z) → ((Tree.cut y (v_r v_z)) = (v_r y)))) (fun y =>
      (Sat.imp (Val.lt (Val.var y) (Val.var z)) (Val.eq (Val.cut (Val.var y) (Val.app (Val.var r) (Val.var z))) (Val.app (Val.var r) (Val.var y)))))))))
  have u10 := (Sat.every (p:=fun (z : V.Obj (O)) => ((z < t) → (∀ b : V.Obj (Tree O), ((b ∈ low (profile p).d) → ((clipAt z (g.app b)) = (mul (r.app z) (clipAt z b)))))))
      ((((t.based.combine p.based Prod.mk).combine g.based Prod.mk).combine r.based Prod.mk).comp fun ⟨⟨⟨v_t,v_p⟩,v_g⟩,v_r⟩ => fun (z : O) => ((z < v_t) → (∀ b : Tree O, ((b ∈ X v_p.d) → ((Tree.cut z (v_g b)) = (Tree.op (v_r z) (Tree.cut z b))))))) (fun z =>
      (Sat.imp (Val.lt (Val.var z) (Val.var t)) (Sat.every (p:=fun (b : V.Obj (Tree O)) => ((b ∈ low (profile p).d) → ((clipAt z (g.app b)) = (mul (r.app z) (clipAt z b)))))
      ((((p.based.combine z.based Prod.mk).combine g.based Prod.mk).combine r.based Prod.mk).comp fun ⟨⟨⟨v_p,v_z⟩,v_g⟩,v_r⟩ => fun (b : Tree O) => ((b ∈ X v_p.d) → ((Tree.cut v_z (v_g b)) = (Tree.op (v_r v_z) (Tree.cut v_z b))))) (fun b =>
      (Sat.imp (Val.mem (Val.var b) (Val.dom (Val.var p))) (Val.eq (Val.cut (Val.var z) (Val.app (Val.var g) (Val.var b))) (Val.op (Val.app (Val.var r) (Val.var z)) (Val.cut (Val.var z) (Val.var b))))))))))
  have tr := (u0.and (u1.and (u2.and (u3.and (u4.and (u5.and (u6.and (u7.and (u8.and (u9.and u10))))))))))
  constructor
  · intro e
    refine V.U.mono (tr.use ⟨e.fits,e.child,e.cuts,e.rigid,e.unit,e.hom,e.crit,e.action,e.view,e.coh,e.proj⟩) ?_
    rintro x ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩
    exact Frame.plain_sheet.mpr ⟨⟨a0,a3,a4,a5,a6,a7,a8,a9,a10⟩,a1,a2⟩
  · intro h
    have z := tr.read (V.U.mono h fun _ e => ⟨e.fits,e.child,e.cuts,e.rigid,e.unit,e.hom,e.crit,e.action,(Frame.plain_sheet.mp e).laws.view,e.coh,e.proj⟩)
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ := z
    exact ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩

end ThreeHuge.Almost.Seed
