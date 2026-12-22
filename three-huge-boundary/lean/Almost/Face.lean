import Almost.Native

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Seed
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Tree Obj

variable {V : Seed O}

namespace Val
variable {a : V.Raw} {u : Set O → Tree O} {z : V.Ord} {i : Set O → O}
  {p q : V.Obj (Face O)} {f g : Set O → Face O}

theorem good (h : Val a u) :
    Sat V (V.many fun x => Good (a.atx x)) (fun x => Good (u x)) :=
  h.atom Tree.Good

theorem feq (h : Val p f) (k : Val q g) :
    Sat V (profile p = profile q) (fun x => f x = g x) :=
  (profile_inj V).eq_iff.trans (h.eq k)

theorem fit0 (p : V.Obj (Face O)) (t : V.Ord) :
    Sat V ((profile p).Fits t) (fun x => (p.atx x).Fits (t.atx x)) := by
  have u0 := (Val.le (Val.crit (Val.var p)) (Val.dom (Val.var p)))
  have u1 := (Val.lt (Val.dom (Val.var p)) (Val.var t))
  have u2 := (Sat.every (p:=fun (i : V.Obj (O)) => ((i < (profile p).d) → (((profile p).f i) < t)))
      (p.based.combine t.based fun v_p v_t => fun (i : O) => ((i < v_p.d) → ((v_p.f i) < v_t))) (fun i =>
      (Sat.imp (Val.lt (Val.var i) (Val.dom (Val.var p))) (Val.lt (Val.act (Val.var p) (Val.var i)) (Val.var t)))))
  have u3 := (Sat.every (p:=fun (i : V.Obj (O)) => (((profile p).d ≤ i) → (((profile p).f i) = (⊤ : V.Ord))))
      (p.based.comp fun v_p => fun (i : O) => ((v_p.d ≤ i) → ((v_p.f i) = (⊤ : O)))) (fun i =>
      (Sat.imp (Val.le (Val.dom (Val.var p)) (Val.var i)) (Val.eq (Val.act (Val.var p) (Val.var i)) (Val.top V)))))
  have u4 := (Sat.every (p:=fun (i : V.Obj (O)) => ((i < (profile p).c) → (((profile p).f i) = i)))
      (p.based.comp fun v_p => fun (i : O) => ((i < v_p.c) → ((v_p.f i) = i))) (fun i =>
      (Sat.imp (Val.lt (Val.var i) (Val.crit (Val.var p))) (Val.eq (Val.act (Val.var p) (Val.var i)) (Val.var i)))))
  have u5 := (Sat.every (p:=fun (i : V.Obj (O)) => (∀ j : V.Obj (O), ((i < j) → ((j < (profile p).d) → (((profile p).f i) < ((profile p).f j))))))
      (p.based.comp fun v_p => fun (i : O) => (∀ j : O, ((i < j) → ((j < v_p.d) → ((v_p.f i) < (v_p.f j)))))) (fun i =>
      (Sat.every (p:=fun (j : V.Obj (O)) => ((i < j) → ((j < (profile p).d) → (((profile p).f i) < ((profile p).f j)))))
      (i.based.combine p.based fun v_i v_p => fun (j : O) => ((v_i < j) → ((j < v_p.d) → ((v_p.f v_i) < (v_p.f j))))) (fun j =>
      (Sat.imp (Val.lt (Val.var i) (Val.var j)) (Sat.imp (Val.lt (Val.var j) (Val.dom (Val.var p))) (Val.lt (Val.act (Val.var p) (Val.var i)) (Val.act (Val.var p) (Val.var j)))))))))
  have u6 := (Sat.every (p:=fun (z : V.Obj (O)) => (((profile p).c < z) → ((z ≤ (profile p).d) → (∃ i : V.Obj (O), ((i < z) ∧ (z ≤ ((profile p).f i)))))))
      (p.based.comp fun v_p => fun (z : O) => ((v_p.c < z) → ((z ≤ v_p.d) → (∃ i : O, ((i < z) ∧ (z ≤ (v_p.f i))))))) (fun z =>
      (Sat.imp (Val.lt (Val.crit (Val.var p)) (Val.var z)) (Sat.imp (Val.le (Val.var z) (Val.dom (Val.var p))) (Sat.some (p:=fun (i : V.Obj (O)) => ((i < z) ∧ (z ≤ ((profile p).f i))))
      (z.based.combine p.based fun v_z v_p => fun (i : O) => ((i < v_z) ∧ (v_z ≤ (v_p.f i)))) (fun i =>
      (Sat.and (Val.lt (Val.var i) (Val.var z)) (Val.le (Val.var z) (Val.act (Val.var p) (Val.var i))))))))))
  have tr := (u0.and (u1.and (u2.and (u3.and (u4.and (u5.and u6))))))
  constructor
  · intro e
    refine V.U.mono (tr.use ⟨e.cd,e.dt,e.into,e.stop,e.fixed,e.mono,e.crosses⟩) ?_
    rintro x ⟨a0,a1,a2,a3,a4,a5,a6⟩
    exact ⟨a0,a1,a2,a3,a4,a5,a6⟩
  · intro h
    have z := tr.read (V.U.mono h fun _ e => ⟨e.cd,e.dt,e.into,e.stop,e.fixed,e.mono,e.crosses⟩)
    obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := z
    exact ⟨a0,a1,a2,a3,a4,a5,a6⟩

theorem fits (h : Val p f) (e : Val z i) :
    Sat V ((profile p).Fits z) (fun x => (f x).Fits (i x)) :=
  (fit0 p z).iff.trans (h.rel Face.Fits e)

theorem win0 (p : V.Obj (Face O)) (z : V.Ord) (a : V.Raw) :
    Sat V (V.wide.Window (profile p) z a (label a))
      (fun x => View (p.atx x) (z.atx x) (a.atx x)) := by
  have u0 := (Sat.imp (Val.le (Val.var z) (Val.crit (Val.var p))) (Val.eq (Val.var a) (Val.base V)))
  have u1 := (Sat.imp (Val.lt (Val.crit (Val.var p)) (Val.var z)) (Sat.neg (Val.eq (Val.var a) (Val.base V))))
  have u2 := (Sat.imp (Val.lt (Val.crit (Val.var p)) (Val.var z)) (Val.eq (Val.crit (Val.face (Val.var a))) (Val.crit (Val.var p))))
  have u3 := (Sat.imp (Val.lt (Val.crit (Val.var p)) (Val.var z)) (Sat.every (p:=fun (i : V.Obj (O)) => ((i < (profile (Obj.map Tree.face a)).d) ↔ ((i < (profile p).d) ∧ (((profile p).f i) < z))))
      (((a.based.combine p.based Prod.mk).combine z.based Prod.mk).comp fun ⟨⟨v_a,v_p⟩,v_z⟩ => fun (i : O) => ((i < v_a.face.d) ↔ ((i < v_p.d) ∧ ((v_p.f i) < v_z)))) (fun i =>
      (Sat.bi (Val.lt (Val.var i) (Val.dom (Val.face (Val.var a)))) (Sat.and (Val.lt (Val.var i) (Val.dom (Val.var p))) (Val.lt (Val.act (Val.var p) (Val.var i)) (Val.var z)))))))
  have u4 := (Sat.imp (Val.lt (Val.crit (Val.var p)) (Val.var z)) (Sat.every (p:=fun (i : V.Obj (O)) => ((i < (profile (Obj.map Tree.face a)).d) → (((profile (Obj.map Tree.face a)).f i) = ((profile p).f i))))
      (a.based.combine p.based fun v_a v_p => fun (i : O) => ((i < v_a.face.d) → ((v_a.face.f i) = (v_p.f i)))) (fun i =>
      (Sat.imp (Val.lt (Val.var i) (Val.dom (Val.face (Val.var a)))) (Val.eq (Val.act (Val.face (Val.var a)) (Val.var i)) (Val.act (Val.var p) (Val.var i)))))))
  have tr := (u0.and (u1.and (u2.and (u3.and u4))))
  constructor
  · intro e
    refine V.U.mono (tr.use ⟨e.off,e.on,e.crit,e.dom,e.act⟩) ?_
    rintro x ⟨a0,a1,a2,a3,a4⟩
    exact ⟨a0,a1,a2,a3,a4⟩
  · intro h
    have z := tr.read (V.U.mono h fun _ e => ⟨e.off,e.on,e.crit,e.dom,e.act⟩)
    obtain ⟨a0,a1,a2,a3,a4⟩ := z
    exact ⟨a0,a1,a2,a3,a4⟩

theorem win (h : Val p f) (e : Val z i) (v : Val a u) :
    Sat V (V.wide.Window (profile p) z a (label a))
      (fun x => View (f x) (i x) (u x)) := by
  refine (win0 p z a).iff.trans ?_
  have b := V.U.both (V.U.both h e) v
  constructor
  · exact fun l => V.U.mono₂ b l fun _ j k => j.1.1 ▸ j.1.2 ▸ j.2 ▸ k
  · exact fun l => V.U.mono₂ b l fun _ j k => j.1.1.symm ▸ j.1.2.symm ▸ j.2.symm ▸ k

end Val
end ThreeHuge.Almost.Seed
