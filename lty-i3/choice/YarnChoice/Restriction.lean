import YarnChoice.CleanNames

/-! Trace of an upper generic filter on a smaller literal prefix. -/
namespace YarnChoice
open LTF.G LTF.CHOICE LTF.CHOICE.Lift LTF.CHOICE.Lift.Iteration
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
variable {X : Type} {r : X → X → Prop} {S : Base r}

def Literal {P Q : Poset r} (π : Projection P.order Q.order) :=
  ∀ p : P.Cond, ∃ q : Q.Cond, q.val = p.val ∧
    ∀ u, Q.order.le u q ↔ P.order.le (π.down u) p

theorem literal_prefix {P L : Poset r} {D : Policy P} {A : Parameters X} {levels f t s : X}
    {B : Segment D A levels f t L} {N : Network P}
    (F : B.Frame N s) (limits : ∀ θ, r θ D.direct → Limit r θ)
    {a b : Sites r D.tail} (ab : r a.val b.val) :
    Literal (F.between limits ab) := by
  intro p
  let q : (F.side b).Cond := ⟨p.val,F.padHigher limits ab p⟩
  have small : Stock.Trim r a.val q.val p.val := (F.rest a).self a.property p
  have eq : (F.between limits ab).down q = p :=
    Subtype.ext ((F.trimBetween limits ab q).unique B.sets small)
  refine ⟨q,rfl,fun u => ⟨fun h => eq ▸ (F.between limits ab).mono h,?_⟩⟩
  intro h
  let H := F.starter limits
  have order := F.prefixOrder b (H.pad b u) (H.pad b q)
  rw [H.cutPad,H.cutPad] at order
  have low := F.prefixOrder a (H.pad b u) (H.pad b q)
  change F.toFamily.cut a (H.pad b q) = p at eq
  rw [eq] at low
  have prior := low.mp h
  apply order.mpr
  refine ⟨prior.1,?_⟩
  intro i _ G C hp n w
  by_cases k : r i.val a.val
  · exact prior.2 i k C hp n w
  exact (k ((((F.rest a).self a.property p).read.mp w).1)).elim

variable {P Q R : Poset r} {π : Projection P.order Q.order} {σ : Projection Q.order R.order}
  {a b c : X} {G : P.Cond → Prop} {H : Q.Cond → Prop}

theorem Triple.literal (T : Triple S P Q R π σ a b c) : Literal π := by
  cases T with
  | segment F limits _ ab _ _ _ => exact literal_prefix F limits ab

open LTF.CHOICE.Collapse.Valuation

theorem Literal.filter (l : Literal π) (B : Base r) (E : Q.Context H)
    (pr : π.project H = G) {U : E.Universe} (g : FilterSet Q H E.mem (E.check B) U) :
    ∃ F, FilterSet P G E.mem (E.check B) F ∧
      ∀ z, E.mem z F ↔ E.mem z (E.check B P.base) ∧ E.mem z U := by
  subst G
  obtain ⟨F,t⟩ := (E.base B).sep (fun z => E.mem z U) (.mem .root (.param U)) (E.check B P.base)
  refine ⟨F,?_,t⟩
  intro z
  apply (t z).trans
  constructor
  · rintro ⟨mz,m⟩
    obtain ⟨x,mx,rfl⟩ := (E.checkTrace B _ _).mp mz
    let p : P.Cond := ⟨x,mx⟩
    obtain ⟨q,a,b⟩ := l p
    have hq : H q := (g.old (E.initial B) q).mp (by rw [a]; exact m)
    exact ⟨p,⟨q,hq,(b q).mp (Q.order.refl _)⟩,rfl⟩
  rintro ⟨p,⟨u,hu,k⟩,rfl⟩
  obtain ⟨q,a,b⟩ := l p
  exact ⟨((E.initial B).edge _ _).mp p.property,
    (g _).mpr ⟨q,E.gen.up ((b u).mpr k) hu,congrArg (E.check B) a⟩⟩

end
end YarnChoice
