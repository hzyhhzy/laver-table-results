import Almost.Jump

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Seed
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Tree Obj
variable {V : Seed O}

theorem make_row (small : ∀ z : O, #(X z) ≤ #O)
    {p : Face O} {t : O} {g : Tree O → Tree O} (u : Tree.Lift p g) (h : p.Fits t)
    (m : ∀ b ∈ X p.d, g b ∈ X t) :
    ∃ a ∈ X t, a ≠ E ∧ a.face = p ∧ ∀ b ∈ X p.d, a.op b = g b := by
  obtain ⟨a,v⟩ := u.root small t
  have c := h.cd.trans_lt h.dt
  have e : u.ok.edge t = p.d := le_antisymm (u.ok.edge_dom t)
    (le_of_not_gt fun l => (u.ok.edge_spec t).not_gt (h.into _ l))
  have f : u.ok.trim t = p := by
    refine face_ext e rfl ?_
    intro i
    change clip t (p.f i) = p.f i
    rcases lt_or_ge i p.d with l|l
    · exact clip_lt (h.into _ l)
    · rw [h.stop _ l,clip_ge le_top]
  refine ⟨a,v.mem,v.on c,(v.face c).trans f,?_⟩
  intro b hb
  have r := v.row b hb
  rwa [cut_of_le (hb.1.trans h.dt.le),cut_of_le (m _ hb).1] at r

theorem internal_row (small : ∀ z : O, #(X z) ≤ #O)
    {p : V.Obj (Face O)} {t : V.Ord} {g : V.Obj (Tree O → Tree O)}
    (h : V.many (fun x => Tree.Lift (p.atx x) (g.atx x)))
    (hp : (profile p).Fits t) (e : ∀ b ∈ low (profile p).d, g.app b ∈ low t) :
    ∃ a ∈ low t, a ≠ V.base ∧ label a = profile p ∧
      ∀ b ∈ low (profile p).d, mul a b = g.app b := by
  have l := ((Val.var p).fits (Val.var t)).use hp
  have r := (Sat.every (p:=fun (b : V.Obj (Tree O)) => ((b ∈ low (profile p).d) → ((g.app b) ∈ low t)))
      (((p.based.combine g.based Prod.mk).combine t.based Prod.mk).comp fun ⟨⟨v_p,v_g⟩,v_t⟩ => fun (b : Tree O) => ((b ∈ X v_p.d) → ((v_g b) ∈ X v_t))) (fun b =>
      (Sat.imp (Val.mem (Val.var b) (Val.dom (Val.var p))) (Val.mem (Val.app (Val.var g) (Val.var b)) (Val.var t)))))
  have u := (Sat.some (p:=fun (a : V.Obj (Tree O)) => ((a ∈ low t) ∧ ((¬ (a = V.base)) ∧ ((profile (Obj.map Tree.face a) = profile p) ∧ (∀ b : V.Obj (Tree O), ((b ∈ low (profile p).d) → ((mul a b) = (g.app b))))))))
      (((t.based.combine p.based Prod.mk).combine g.based Prod.mk).comp fun ⟨⟨v_t,v_p⟩,v_g⟩ => fun (a : Tree O) => ((a ∈ X v_t) ∧ ((¬ (a = Tree.E)) ∧ ((a.face = v_p) ∧ (∀ b : Tree O, ((b ∈ X v_p.d) → ((Tree.op a b) = (v_g b)))))))) (fun a =>
      (Sat.and (Val.mem (Val.var a) (Val.var t)) (Sat.and (Sat.neg (Val.eq (Val.var a) (Val.base V))) (Sat.and (Val.feq (Val.face (Val.var a)) (Val.var p)) (Sat.every (p:=fun (b : V.Obj (Tree O)) => ((b ∈ low (profile p).d) → ((mul a b) = (g.app b))))
      (((p.based.combine a.based Prod.mk).combine g.based Prod.mk).comp fun ⟨⟨v_p,v_a⟩,v_g⟩ => fun (b : Tree O) => ((b ∈ X v_p.d) → ((Tree.op v_a b) = (v_g b)))) (fun b =>
      (Sat.imp (Val.mem (Val.var b) (Val.dom (Val.var p))) (Val.eq (Val.op (Val.var a) (Val.var b)) (Val.app (Val.var g) (Val.var b)))))))))))
  exact u.read (V.U.mono₃ h l (r.use e) fun _ a b c => make_row small a b c)

end ThreeHuge.Almost.Seed
