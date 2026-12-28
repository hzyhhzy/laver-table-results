import YarnI3.Ordinary

/-! For every numerical argument there is a bottom object with precisely that value. Its ordinary equivalence class is unique. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

namespace Env

theorem witness (v : Env u A) (c : Covered P B) (t : Request (A.dom.prod B.dom))
    (h : u.yes (fun r => ∃ y, (B.dom r.W).ok r.i (r.U 0) y ∧
      (B.guard.test r.W).holds r.i r.U y ∧ (t.test r.W).holds r.i r.U (v.val r,y))) :
    ∃ y : Env u B, u.test (v.arg.pair y.arg) t := by
  obtain ⟨g,p⟩ := c
  let L := (B.guard.pull (A.dom.second B.dom)).both t
  have k : ¬ u.test v.arg (Request.forbid L) := by
    intro e
    obtain ⟨a,l,z,y,b,f,n⟩ := u.get (u.and (u.high (L.rank+1)) (u.and e h))
    exact Test.clash (L.test a.W) (Scene.lower (a.o.block.1 0 (Nat.zero_le _)).column l)
      (v.arg.valid a) z (y := y) b ⟨f,n⟩
  obtain ⟨w,m⟩ := u.witness_from v.arg L p k
  have s : u.test w B.guard := by
    apply u.mono m
    intro r q
    rw [Argument.pair_at] at q
    exact q.1
  exact ⟨⟨w,s⟩,u.mono m (fun _ q => q.2)⟩

def unit (u : Coordinated P) : Env u (one H) :=
  ⟨⟨0,Fin.elim0,fun _ => ⟨fun _ => (),fun _ => trivial,fun _ _ => rfl⟩⟩,u.always fun _ => trivial⟩

def numeral (v : NumArg P) : Env u (number H) := ⟨v,u.always fun _ => trivial⟩

def bottom (x : Raw u) (v : NumArg P) :=
  u.yes (fun r => Atom.digit (x.label r) = some (v.atRun r))

theorem named (c : Covered P (obj H)) (v : NumArg P) :
    ∃ x : Raw u, x.bottom v := by
  let a := numeral (u := u) v
  let T := (Atom.numbered H).yes.pull
    (Domain.Map.pair ((number H).dom.second (obj H).dom) ((number H).dom.first (obj H).dom))
  have k : u.yes (fun r => ∃ y, ((obj H).dom r.W).ok r.i (r.U 0) y ∧
      ((obj H).guard.test r.W).holds r.i r.U y ∧ (T.test r.W).holds r.i r.U (a.val r,y)) := by
    apply u.always
    intro r
    let d : Digit r.i (r.U 0) := ⟨v.atRun r,(Block.slot r.o.block (Nat.zero_le _)).source,v.valid r⟩
    refine ⟨beta d,base_ok d,bottom_full (base_ok d) (base_cell d),?_⟩
    change Atom.digit (beta d) = some d.val
    simp [Atom.digit]
  obtain ⟨w,h⟩ := a.witness c T k
  refine ⟨w,u.mono h ?_⟩
  intro r t
  rw [Argument.pair_at] at t
  exact t

theorem bottom_iff (x : Label W) (n : Nat) :
    Atom.digit x = some n ↔ x.cell = Cell.bottom ∧ x.num = n := by
  unfold Atom.digit
  cases x.cell <;> simp

theorem unique (c : Covered P (obj H)) {x y : Raw u} {v : NumArg P}
    (h : x.bottom v) (k : y.bottom v) : x.Equiv y := by
  apply Precedes.equiv c
  apply u.mono (u.and (u.long 1) (u.and h k))
  rintro a ⟨l,p,q⟩
  obtain ⟨d,m⟩ := (bottom_iff _ _).mp p
  obtain ⟨d',m'⟩ := (bottom_iff _ _).mp q
  have e : Pre a.i (a.U 0) (x.label a) (y.label a) := by
    refine ⟨d.trans d'.symm,fun _ => m.trans m'.symm,?_⟩
    intro j D w s U z i b t r u
    have f : (move D (a.U 0) w (x.label a)).cell = .bottom :=
      ((x.valid a).place s).trans (congrArg (Cell.map D) d)
    have g : (move D (a.U 0) w (y.label a)).cell = .bottom :=
      ((y.valid a).place s).trans (congrArg (Cell.map D) d')
    exact (base_value g).mpr ((base_value f).mp u)
  exact e.extend (x.valid a) (y.valid a) (Block.slot a.o.block l)

end Env

end SortOf

end
end YarnI3
