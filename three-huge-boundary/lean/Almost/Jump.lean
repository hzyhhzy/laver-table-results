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

structure Jump (p : Face V.Ord) (g : V.Raw → V.Raw) : Prop where
  ok : p.Fits ⊤
  good : ∀ b ∈ low p.d, V.many (fun x => Good ((g b).atx x))
  unit : g V.base = V.base
  hom : ∀ b ∈ low p.d, ∀ c ∈ low p.d, g (mul b c) = mul (g b) (g c)
  crit : ∀ b ∈ low p.d, (label (g b)).c = p.f (label b).c
  act : ∀ b ∈ low p.d, ∀ i, i < p.d → (label (g b)).f (p.f i) = p.f ((label b).f i)
  proj : ∀ b ∈ low p.d, ∀ i, i ≤ p.d → clipAt (p.f i) (g b) = g (clipAt i b)
  fixes : ∀ b ∈ low p.c, g b = b

theorem jump_sat (p : V.Obj (Face O)) (g : V.Obj (Tree O → Tree O)) :
    Sat V (Jump (profile p) g.app) (fun x => Lift (p.atx x) (g.atx x)) := by
  have u0 := (Val.fits (Val.var p) (Val.top V))
  have u1 := (Sat.every (p:=fun (b : V.Obj (Tree O)) => ((b ∈ low (profile p).d) → (V.many (fun w => Good ((g.app b).atx w)))))
      (p.based.combine g.based fun v_p v_g => fun (b : Tree O) => ((b ∈ X v_p.d) → (Good (v_g b)))) (fun b =>
      (Sat.imp (Val.mem (Val.var b) (Val.dom (Val.var p))) (Val.good (Val.app (Val.var g) (Val.var b))))))
  have u2 := (Val.eq (Val.app (Val.var g) (Val.base V)) (Val.base V))
  have u3 := (Sat.every (p:=fun (b : V.Obj (Tree O)) => ((b ∈ low (profile p).d) → (∀ c : V.Obj (Tree O), ((c ∈ low (profile p).d) → ((g.app (mul b c)) = (mul (g.app b) (g.app c)))))))
      (p.based.combine g.based fun v_p v_g => fun (b : Tree O) => ((b ∈ X v_p.d) → (∀ c : Tree O, ((c ∈ X v_p.d) → ((v_g (Tree.op b c)) = (Tree.op (v_g b) (v_g c))))))) (fun b =>
      (Sat.imp (Val.mem (Val.var b) (Val.dom (Val.var p))) (Sat.every (p:=fun (c : V.Obj (Tree O)) => ((c ∈ low (profile p).d) → ((g.app (mul b c)) = (mul (g.app b) (g.app c)))))
      (((p.based.combine g.based Prod.mk).combine b.based Prod.mk).comp fun ⟨⟨v_p,v_g⟩,v_b⟩ => fun (c : Tree O) => ((c ∈ X v_p.d) → ((v_g (Tree.op v_b c)) = (Tree.op (v_g v_b) (v_g c))))) (fun c =>
      (Sat.imp (Val.mem (Val.var c) (Val.dom (Val.var p))) (Val.eq (Val.app (Val.var g) (Val.op (Val.var b) (Val.var c))) (Val.op (Val.app (Val.var g) (Val.var b)) (Val.app (Val.var g) (Val.var c))))))))))
  have u4 := (Sat.every (p:=fun (b : V.Obj (Tree O)) => ((b ∈ low (profile p).d) → ((profile (Obj.map Tree.face (g.app b))).c = ((profile p).f (profile (Obj.map Tree.face b)).c))))
      (p.based.combine g.based fun v_p v_g => fun (b : Tree O) => ((b ∈ X v_p.d) → ((v_g b).face.c = (v_p.f b.face.c)))) (fun b =>
      (Sat.imp (Val.mem (Val.var b) (Val.dom (Val.var p))) (Val.eq (Val.crit (Val.face (Val.app (Val.var g) (Val.var b)))) (Val.act (Val.var p) (Val.crit (Val.face (Val.var b))))))))
  have u5 := (Sat.every (p:=fun (b : V.Obj (Tree O)) => ((b ∈ low (profile p).d) → (∀ i : V.Obj (O), ((i < (profile p).d) → (((profile (Obj.map Tree.face (g.app b))).f ((profile p).f i)) = ((profile p).f ((profile (Obj.map Tree.face b)).f i)))))))
      (p.based.combine g.based fun v_p v_g => fun (b : Tree O) => ((b ∈ X v_p.d) → (∀ i : O, ((i < v_p.d) → (((v_g b).face.f (v_p.f i)) = (v_p.f (b.face.f i))))))) (fun b =>
      (Sat.imp (Val.mem (Val.var b) (Val.dom (Val.var p))) (Sat.every (p:=fun (i : V.Obj (O)) => ((i < (profile p).d) → (((profile (Obj.map Tree.face (g.app b))).f ((profile p).f i)) = ((profile p).f ((profile (Obj.map Tree.face b)).f i)))))
      (((p.based.combine g.based Prod.mk).combine b.based Prod.mk).comp fun ⟨⟨v_p,v_g⟩,v_b⟩ => fun (i : O) => ((i < v_p.d) → (((v_g v_b).face.f (v_p.f i)) = (v_p.f (v_b.face.f i))))) (fun i =>
      (Sat.imp (Val.lt (Val.var i) (Val.dom (Val.var p))) (Val.eq (Val.act (Val.face (Val.app (Val.var g) (Val.var b))) (Val.act (Val.var p) (Val.var i))) (Val.act (Val.var p) (Val.act (Val.face (Val.var b)) (Val.var i))))))))))
  have u6 := (Sat.every (p:=fun (b : V.Obj (Tree O)) => ((b ∈ low (profile p).d) → (∀ i : V.Obj (O), ((i ≤ (profile p).d) → ((clipAt ((profile p).f i) (g.app b)) = (g.app (clipAt i b)))))))
      (p.based.combine g.based fun v_p v_g => fun (b : Tree O) => ((b ∈ X v_p.d) → (∀ i : O, ((i ≤ v_p.d) → ((Tree.cut (v_p.f i) (v_g b)) = (v_g (Tree.cut i b))))))) (fun b =>
      (Sat.imp (Val.mem (Val.var b) (Val.dom (Val.var p))) (Sat.every (p:=fun (i : V.Obj (O)) => ((i ≤ (profile p).d) → ((clipAt ((profile p).f i) (g.app b)) = (g.app (clipAt i b)))))
      (((p.based.combine g.based Prod.mk).combine b.based Prod.mk).comp fun ⟨⟨v_p,v_g⟩,v_b⟩ => fun (i : O) => ((i ≤ v_p.d) → ((Tree.cut (v_p.f i) (v_g v_b)) = (v_g (Tree.cut i v_b))))) (fun i =>
      (Sat.imp (Val.le (Val.var i) (Val.dom (Val.var p))) (Val.eq (Val.cut (Val.act (Val.var p) (Val.var i)) (Val.app (Val.var g) (Val.var b))) (Val.app (Val.var g) (Val.cut (Val.var i) (Val.var b))))))))))
  have u7 := (Sat.every (p:=fun (b : V.Obj (Tree O)) => ((b ∈ low (profile p).c) → ((g.app b) = b)))
      (p.based.combine g.based fun v_p v_g => fun (b : Tree O) => ((b ∈ X v_p.c) → ((v_g b) = b))) (fun b =>
      (Sat.imp (Val.mem (Val.var b) (Val.crit (Val.var p))) (Val.eq (Val.app (Val.var g) (Val.var b)) (Val.var b)))))
  have tr := (u0.and (u1.and (u2.and (u3.and (u4.and (u5.and (u6.and u7)))))))
  constructor
  · intro e
    refine V.U.mono (tr.use ⟨e.ok,e.good,e.unit,e.hom,e.crit,e.act,e.proj,e.fixes⟩) ?_
    rintro x ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩
    exact ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩
  · intro h
    have z := tr.read (V.U.mono h fun _ e => ⟨e.ok,e.good,e.unit,e.hom,e.crit,e.act,e.proj,e.fixes⟩)
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ := z
    exact ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩

end ThreeHuge.Almost.Seed
