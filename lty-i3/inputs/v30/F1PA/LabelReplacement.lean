import F1PA.LabelInclusion
/-! Infinity and replacement by reflection from the next label
segment. Only a binary code on the square of the old labels is needed
for the collection of outputs. -/
namespace F1PA.Labels
open F1PA.Reading
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {X Y M : Type} {x y z a b c d u v s t p q w : X}

namespace Board
variable {B : Board X} {C : Board Y} {f : X → Y}
variable {P : X → X → Prop} {Q : Y → Y → Prop}

theorem Elementary.proper (E : B.Elementary C f P Q) : B.Proper P ↔ C.Proper Q := by
  apply E
  unfold Proper W Bad Sim Bisim Matches rel
  mirror_formula

/-- Coding is required on one row at a time. The matrix need not be
represented by an ordinary externally finite expression. -/
def Square (B : Board X) (P : X → X → Prop) :=
  ∀ s, ∃ t, ∀ x y, B.child x s → B.child y s → (B.read t x y ↔ P x y)

def HasCut (B : Board X) (P : X → Prop) (x : X) :=
  ∃ t, B.W t ∧ ∀ u, B.Member u t ↔ B.Member u x ∧ P u

theorem Rich.separate (h : B.Rich) (k : B.Square P) (p : B.W x)
    (e : ∀ u v, B.W u → B.Sim u v → (P u u ↔ P v v)) :
    B.HasCut (fun u => P u u) x := by
  obtain ⟨c,d⟩ := k x
  obtain ⟨t,r⟩ := h.cut x (fun u => B.read c u u) (by unfold unary; row_formula)
  refine ⟨t,good (fun u a => h.hereditary p ((r _).mp a).1),fun u => ⟨?_,?_⟩⟩
  · rintro ⟨a,f,g⟩
    obtain ⟨z,b⟩ := (r _).mp f
    exact ⟨⟨_,z,g⟩,(e _ _ (h.hereditary p z) (h.symm g)).mp ((d _ _ z z).mp b)⟩
  rintro ⟨⟨a,z,g⟩,m⟩
  exact ⟨a,(r _).mpr ⟨z,(d _ _ z z).mpr
    ((e _ _ (h.hereditary p z) (h.symm g)).mpr m)⟩,g⟩

namespace Inclusion
variable (I : Inclusion B C f)
include I

theorem infinity (x : X) : B.HasInfinity := by
  apply I.elem.infinity.mpr
  obtain ⟨t,w,d⟩ := I.universe_set
  obtain ⟨o,z,nil⟩ := I.small.empty x
  refine ⟨t,w,⟨f o,(d _).mpr ⟨_,z,I.big.refl _⟩,?_⟩,?_⟩
  · intro u h
    obtain ⟨a,r,_,_⟩ := I.representative z h
    exact nil a (I.small.mem r)
  intro u m
  obtain ⟨a,p,e⟩ := (d u).mp m
  obtain ⟨b,q,s⟩ := I.small.successor p
  refine ⟨f b,(d _).mpr ⟨b,q,I.big.refl _⟩,?_⟩
  have g : ∀ z, C.Member z (f b) ↔ C.Member z (f a) ∨ C.Sim z (f a) := by
    apply (I.elem _ _ ?_).mp s
    unfold Member Sim Bisim Matches rel
    mirror_formula
  intro y
  rw [g,I.big.respects (I.big.refl _) e]
  exact or_congr Iff.rfl ⟨fun v => I.big.trans v (I.big.symm e),fun v => I.big.trans v e⟩

/-- Outputs in the new segment are old up to bisimulation. The input
need not be a literal image. -/
theorem range_old (E : B.Elementary C f P Q) (R : B.Proper P) (p : B.W x)
    (h : B.Functional P x) {u v : Y} (a : C.Member u (f x)) (b : C.W v) (q : Q u v) :
    ∃ c d, B.W c ∧ B.W d ∧ C.Member (f c) (f x) ∧ Q (f c) (f d) ∧ C.Sim v (f d) := by
  obtain ⟨c,g,t,j⟩ := I.representative p a
  obtain ⟨d,z,r,_⟩ := h c (I.small.mem g)
  have l := (I.elem.mem ..).mp (I.small.mem g)
  have o := (E.extra ..).mp r
  have m := ((E.proper.mp R) _ _ _ _ (I.big.mem_good (I.elem.well x |>.mp p) a)
    b j (I.big.refl v)).mp q
  obtain ⟨y,_,_,unique⟩ := (E.functional x).mp h _ l
  exact ⟨c,d,t,z,l,o,I.big.trans (unique _ b m)
    (I.big.symm (unique _ ((E.well _).mp z) o))⟩

theorem replacement (E : B.Elementary C f P Q) (R : B.Proper P)
    (code : C.Square Q) (p : B.W x) (h : B.Functional P x) : B.HasImage P x := by
  apply (E.image x).mpr
  obtain ⟨s,w,d⟩ := I.universe_row
  obtain ⟨c,k⟩ := code s
  let F := fun v => ∃ u, C.child u s ∧ C.Member u (f x) ∧ C.read c u v
  have df : C.unary F := by
    unfold unary F Member Sim Bisim Matches rel
    row_formula
  obtain ⟨t,r⟩ := I.big.cut s F df
  refine ⟨t,good (fun u a => I.big.hereditary w ((r _).mp a).1),fun z l => ⟨?_,?_⟩⟩
  · rintro ⟨y,j,e⟩
    obtain ⟨b,u,a,m,n⟩ := (r _).mp j
    have yv := I.big.hereditary w b
    exact ⟨u,m,((E.proper.mp R) _ _ _ _ (I.big.hereditary w a) yv (I.big.refl _)
      (I.big.symm e)).mp ((k _ _ a b).mp n)⟩
  rintro ⟨u,m,n⟩
  obtain ⟨i,j,a,b,l',r',e⟩ := I.range_old E R p h m l n
  have hi := (d _).mpr ⟨i,a,rfl⟩
  have hj := (d _).mpr ⟨j,b,rfl⟩
  exact ⟨f j,(r _).mpr ⟨hj,f i,hi,l',(k _ _ hi hj).mpr r'⟩,e⟩

end Inclusion
end Board

end
end F1PA.Labels

