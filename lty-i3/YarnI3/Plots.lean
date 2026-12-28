import YarnI3.BandExit

/-! The equality matrix and two simultaneous uses. One table indicates the low cuts and the other records the actual maps on the first few high cuts. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 270000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace ArrayRows
open SortOf

@[irreducible] def graphTest (H : Periods) : Formula ((one H).prod (SortOf.pair H)) :=
  let v := Term.snd (one H) (SortOf.pair H)
  Formula.equal ((Term.fst _ _).comp v) ((Term.snd _ _).comp v)

def graph (H : Periods) := (graphTest H).clause

structure Matrix (H : Periods) where
  extra : Nat
  F : Clause (Domain.nil H)
  active : ∀ (W : Scene H) (i : W.Ix) U, (F.active.test W).holds i U ()

def equalityAt (H : Periods) (n : Nat) : Matrix H := ⟨n,graph H,fun _ _ _ => trivial⟩

variable {G : Matrix H}

def cost (G : Matrix H) := G.F.length+5

def early (G : Matrix H) (i : W.Ix) (a : Nat) := reserve i (G.extra+6+a)

structure Plot (G : Matrix H) (i : W.Ix) where
  U : Col
  block : Block W i (cost G) (early G i)
  ready : (book i).Ready (cost G) (early G i)
  link : Ray.Edge (W.cap i) W.h (early G i (cost G)) U
  high : G.F.length ≤ W.h
  wide : G.F.length ≤ W.d i

def src (G : Matrix H) (D : W.Route i j) (b : Bool) : Cell := if b then upper D (G.extra+2) else .bottom
def dst (G : Matrix H) (D : W.Route i j) (b : Bool) (q : Nat) : Cell := if b then upper D (G.extra+4) else lower D q

namespace Plot
variable (A : Plot G i) {b : Bool}

include A in
theorem six : 6 ≤ W.h := Nat.le_trans
  (Nat.le_of_lt (Nat.lt_trans G.F.six G.F.tall)) A.high

theorem before (g : D.go (A.U 0) < W.cap j) (p : m ≤ cost G) :
    D.go (early G i m W.h) < W.cap j :=
  D.take g (Nat.le_of_lt (Nat.lt_of_le_of_lt
    (A.block.below p (Nat.le_refl _)) A.link.gap))

theorem space (g : D.go (A.U 0) < W.cap j) : Room D (G.extra+6) :=
  by
  have r := A.before (m := 0) g (Nat.zero_le _)
  unfold early at r
  rw [Nat.add_zero] at r
  exact ⟨A.six,r⟩

theorem align (g : D.go (A.U 0) < W.cap j) (l : q ≤ W.d j) :
    Aligned ((book i).row D q) (cost G) (fun a => D.go ∘ early G i a) :=
  fun _ e => A.ready.align e (A.before g e) l

theorem facts (g : D.go (A.U 0) < W.cap j) (l : q ≤ W.d j) (b : Bool) :
    Cell.ok W (D.go (early G i 0 0)) (src G D b) ∧ Cell.ok W (D.go (early G i 0 0)) (dst G D b q) ∧
      Cell.free j (D.go ∘ early G i 0) (dst G D b q) ∧
      Clause.permitted ((book i).row D q) (src G D b) (dst G D b q) := by
  unfold early
  rw [Nat.add_zero]
  have z := A.space g
  cases b with
  | false =>
    have a := z.lower_at (by omega) l
    exact ⟨trivial,a.1,a.2,trivial,trivial⟩
  | true =>
    have a := z.upper_at (show G.extra+4 < G.extra+6 by omega)
    refine ⟨(z.upper_at (show G.extra+2 < G.extra+6 by omega)).1,a.1,a.2,
      z.above (by omega : G.extra+2 < G.extra+4) (by omega),?_⟩
    change ((upper D (G.extra+2)).map _).below (upper D (G.extra+4))
    rw [z.advance l (by omega : G.extra+2+1 < G.extra+6)]
    exact z.above (by omega) (by omega)

end Plot
end ArrayRows

end
end YarnI3
