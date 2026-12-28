import YarnI3.Regions

/-! Sets of old classes in a fixed working model. Their strict growth is witnessed by membership, with an actual representative at the smaller cutoff. -/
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
namespace Pilot
variable {V : Ambient u} (K : Pilot V)

def Inside (n : Nat) (d : Obj u) (x : K.N n) :=
  ∃ a : K.L n, (K.Bn n).W a ∧ a.val.Lower d ∧ (K.row n).val a = x

structure Room (n : Nat) (d : Obj u) : Prop where
  pos : V.zero.Lower d
  lt : d.Lower (K.step n)

variable {d e : Obj u}

theorem recorded (p : K.Room n d) :
    ∃ t : K.L n, V.Region (K.step n) d t.val ∧ (K.Bn n).W t := by
  obtain ⟨a,g⟩ := V.region_exists (K.step n) p.pos
  exact ⟨⟨a,g.below p.lt⟩,g,g.well p.lt⟩

def mark (p : K.Room n d) := (K.recorded p).choose
def slice (p : K.Room n d) : K.N n := (K.row n).val (K.mark p)

theorem marked (p : K.Room n d) :
    V.Region (K.step n) d (K.mark p).val ∧ (K.Bn n).W (K.mark p) :=
  (K.recorded p).choose_spec

theorem sliced (p : K.Room n d) (x : K.N n) : K.rel n x (K.slice p) ↔ K.Inside n d x :=
  (K.marked p).1.element p.lt (K.row n) x

theorem identifies (p : K.Room n d) {a : K.L n} (s : V.Region (K.step n) d a.val) :
    (K.row n).val a = K.slice p :=
  (K.row n).collapse.ext (K.full n) _ _ fun x =>
    (s.element p.lt (K.row n) x).trans (K.sliced p x).symm

theorem ordered (p : K.Room n d) (q : K.Room n e) (l : d.Lower e) :
    K.rel n (K.slice p) (K.slice q) :=
  (K.sliced q _).mpr ⟨K.mark p,(K.marked p).2,
    (Obj.same_lower (K.marked p).1.1 e.same_rfl).mpr l,rfl⟩

theorem transitive (p : K.Room n d) {x y : K.N n}
    (h : K.rel n x y) (t : K.rel n y (K.slice p)) : K.rel n x (K.slice p) := by
  obtain ⟨a,g,l,rfl⟩ := (K.sliced p _).mp t
  obtain ⟨b,k,rfl⟩ := (K.row n).represent x
  obtain ⟨z,r,s⟩ := ((K.row n).in_set k g).mp h
  have v := (K.full n).hereditary g r
  exact (K.sliced p _).mpr ⟨z,v,Obj.closed r l,((K.row n).same k v).mpr s |>.symm⟩

end Pilot

end SortOf

end
end YarnI3
