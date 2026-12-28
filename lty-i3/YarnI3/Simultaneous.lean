import YarnI3.Translation

/-! Finite tuples of literals and their images. A slot may occur several times. No choice of a representative is required by the formula being translated. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

open F1PA.Labels
variable {I J : Type} {Γ : Cut.Slots I (Obj u)}


namespace Ambient
variable (V : Ambient u)

theorem pack (l : List (Obj u)) :
    ∃ (A : SortOf H) (v w : Env u A), v.Linked V.e w ∧
      ∀ x ∈ l, ∃ f : Term A (obj H), (v.via f).point = x ∧ (w.via f).point = V.h x := by
  induction l with
  | nil =>
    exact ⟨one H,Env.unit _,Env.unit _,u.always (fun _ => rfl),by simp⟩
  | cons x l ih =>
    obtain ⟨A,v,w,k,t⟩ := ih
    let y := Obj.image V.cover V.e x.rep
    have p : x.rep.Linked V.e y := Obj.image_link _ _ _
    refine ⟨A.prod (obj H),v.pair x.rep,w.pair y,Coordinated.paired.pair k p,?_⟩
    intro z h
    rcases List.mem_cons.mp h with rfl|a
    · refine ⟨Term.snd _ _,(Env.eq_point.mpr (v.last _).equiv).trans z.point_rep,?_⟩
      exact Env.eq_point.mpr (w.last _).equiv
    obtain ⟨f,q,r⟩ := t z a
    exact ⟨f.prev _,(Env.eq_point.mpr (v.previous _ f).equiv).trans q,
      (Env.eq_point.mpr (w.previous _ f).equiv).trans r⟩

theorem mirror {p : I → Unit → Prop} (l : Cut.Local V.space.bare Γ p)
    (i j : I) (e : ∀ x, Γ x → V.space.h (x i) = x j) :
    p i () ↔ p j () := by
  obtain ⟨xs,g,a⟩ := V.translate l
  obtain ⟨A,v,w,h,t⟩ := V.pack (V.zero :: xs.map (fun x => x i))
  let r : Assignment u I A := fun k d => (k = i ∧ d = v) ∨ (k = j ∧ d = w)
  have name (f : I → Obj u) (b : f i ∈ V.zero :: xs.map (fun x => x i))
      (d : V.h (f i) = f j) : r.names f := by
    obtain ⟨q,m,n⟩ := t _ b
    refine ⟨q,?_⟩
    rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact m
    exact n.trans d
  have z := name (fun _ => V.zero) List.mem_cons_self V.map_zero
  obtain ⟨f,b⟩ := a r z (fun x k => name x
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,k,rfl⟩)) (e x (g x k)))
  exact (b i v (.inl ⟨rfl,rfl⟩)).symm.trans
    ((v.mirror h f).trans (b j w (.inr ⟨rfl,rfl⟩)))

theorem two_params {p : Obj u × Obj u → Unit → Prop}
    (l : Cut.Local V.space.bare Cut.Pair p) :
    ∃ (A : SortOf H) (v : Env u A) (f : Formula (A.prod (pair H))),
      ∀ x y : Raw u, (v.pair (x.pair y)).holds f ↔ p (x.point,y.point) () := by
  obtain ⟨xs,g,a⟩ := V.translate l
  let base := (V.zero,V.zero)
  obtain ⟨A,v,_,_,t⟩ := V.pack (V.zero :: xs.map (fun x => x base))
  let r : Assignment u (Obj u × Obj u) (A.prod (pair H)) :=
    fun k w => ∃ x y : Raw u, k = (x.point,y.point) ∧ w = v.pair (x.pair y)
  have lit (x : Obj u) (b : x ∈ V.zero :: xs.map (fun z => z base)) :
      r.names (fun _ => x) := by
    obtain ⟨q,e,_⟩ := t _ b
    refine ⟨q.prev _,?_⟩
    rintro _ _ ⟨y,z,rfl,rfl⟩
    exact (Env.eq_point.mpr (v.previous _ q).equiv).trans e
  have vars : ∀ x ∈ xs, r.names x := by
    intro x h
    have z := List.mem_cons_of_mem V.zero (List.mem_map.mpr
      (show ∃ f ∈ xs, f base = x base from ⟨x,h,rfl⟩))
    cases g x h with
    | fst =>
      refine ⟨(Term.fst _ _).comp (Term.snd _ _),?_⟩
      rintro _ _ ⟨x,y,rfl,rfl⟩
      have k := (v.last (x.pair y)).push (Term.fst _ _)
      exact Env.eq_point.mpr (k.equiv.trans (x.first y).equiv)
    | snd =>
      refine ⟨(Term.snd _ _).comp (Term.snd _ _),?_⟩
      rintro _ _ ⟨x,y,rfl,rfl⟩
      have k := (v.last (x.pair y)).push (Term.snd _ _)
      exact Env.eq_point.mpr (k.equiv.trans (x.last y).equiv)
    | lit y => exact lit y z
  obtain ⟨f,k⟩ := a r (lit V.zero List.mem_cons_self) vars
  exact ⟨A,v,f,fun x y => k _ _ ⟨x,y,rfl,rfl⟩⟩

end Ambient

end SortOf

end
end YarnI3
