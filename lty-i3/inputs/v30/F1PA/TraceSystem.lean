import F1PA.TraceProduct

/-! A sufficient intermediate condition for the reverse direction is a system of generated
local algebras. Only agreement of the truncated diagonals is used between
cutoffs. The least diagonal points are recovered and compared here. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
variable {X M : Type} [Ops M] {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {n i h : Nat} {s t : Nat → X}
open LTF.A.Model (num_lt num_inj zero_le le_of_not_lt not_lt_of_le lt_succ lt_succ_self
  lt_of_le_of_lt le_refl lt_irrefl lt_of_lt_of_le le_of_lt le_trans lt_trans)
open LaverReflection (T Z N exZ allZ inSet onSet joinZ andS impS notZ memZ eqZ atZ succZ)
local infixr:40 " ∧ₛ " => joinZ andS
local infixr:30 " →ₛ " => joinZ impS

open LTF.A.Model (two_pow_pos pow_lt_pow_two pow_le_pow_two lt_trichotomy zero_lt_succ)
open Machine (size Valid Power Look)
open LTF.B (Fm)
open LTF.B.Fm (Holds)
open LaverReflection (powZ iffS)
variable {d q R W θ U : X}

structure TraceSystem (A : Presentation r w M) (l v j k p : X) where
  pool : X
  good : TraceBlock A l v j k p → Prop
  records : ∀ n u, At r pool n u ↔ ∃ B, good B ∧ A.bar B.n = n ∧ B.key = u
  generate : ∀ (h : M) (a θ U R : X), lt (num 0) h → At r k (A.bar (num 0)) a →
    At r k (A.bar h) θ → Generator r l v j a θ U R →
      ∃ B, good B ∧ B.h = h ∧ B.U = U ∧ B.row (num 1) = R
  projection : ∀ B D, good B → good D → le B.h D.h →
    ∀ i, lt (num 0) i → lt i (size B.n) → lt i (size D.n) →
      ∀ x, r x B.θ → (At r (B.row i) x x ↔ At r (D.row i) x x)

def GeneratedAlgebras : Prop :=
  ∀ (X : Type) (r : X → X → Prop) (w l v j k p : X), Core r w l v j k p →
    ∀ (M : Type) [Ops M] [IsPA M] (A : Presentation r w M),
    Nonempty (TraceSystem A l v j k p)

namespace TraceSystem
variable {A : Presentation r w M} (F : TraceSystem A l v j k p) [IsPA M]
  (C : Core r w l v j k p)
include C

omit [IsPA M] in
theorem cp_same {B D : TraceBlock A l v j k p} (g : F.good B) (t : F.good D)
    (d : le B.h D.h) {i : M} (pos : lt (num 0) i) (b : lt i (size B.n)) (u : lt i (size D.n)) :
    B.cp i = D.cp i := by
  have ord := C.2.1.1
  have bl := C.orbit.1.2 _ _ B.height
  have dl := C.orbit.1.2 _ _ D.height
  have bx := B.diagonal i pos b
  have dx := D.diagonal i pos u
  have tr := ord.2.1 _ bl
  have agree := F.projection _ _ g t d i pos b u
  rcases ord.2.2 _ (ord.1 _ bl _ bx.1) _ (ord.1 _ dl _ dx.1) with q|q|q
  · exact (dx.2.2 _ q ((agree _ bx.1).mp bx.2.1)).elim
  · exact q
  exact (bx.2.2 _ q ((agree _ (tr _ bx.1 _ q)).mpr dx.2.1)).elim

include F
theorem family : Nonempty (TraceFamily A k p) := by
  obtain ⟨φ,ρ,s⟩ := selected_def r F.pool (A.bar (num 2))
  let make := fun (B : TraceBlock A l v j k p) (g : X)
    (H : PowerGraph r g (A.bar B.n) B.key (A.bar (num 2))) =>
      (⟨B.h,B.n,B.θ,g,B.toMember C H⟩ : SectionData A k p)
  let allowed := fun d => ∃ B, F.good B ∧ ∃ g H, make B g H = d
  refine ⟨⟨allowed,φ,ρ,?_,?_,?_⟩⟩
  · intro g
    rw [s]
    constructor
    · rintro ⟨n,u,q,G⟩
      obtain ⟨B,w,rfl,rfl⟩ := (F.records ..).mp q
      exact ⟨make B g G,⟨B,w,g,G,rfl⟩,rfl⟩
    · rintro ⟨d,⟨B,w,g',G,rfl⟩,rfl⟩
      exact ⟨_,_,(F.records ..).mpr ⟨B,w,rfl,rfl⟩,G⟩
  · intro h ph
    obtain ⟨a,b,U,R,q,t,G⟩ := C.generators A ph
    obtain ⟨B,w,k,_,_⟩ := F.generate _ _ _ _ _ ph q t G
    obtain ⟨g,H⟩ := B.extract C
    exact ⟨make B g H,⟨B,w,_,H,rfl⟩,k⟩
  · rintro d e ⟨B,w,g,G,rfl⟩ ⟨D,t,f,H,rfl⟩ l i p b u
    exact F.cp_same C w t l p b u

end TraceSystem

theorem member_traces_of_algebras (H : GeneratedAlgebras) : MemberTraces := by
  intro X r w l v j k p C M _ _ A
  obtain ⟨F⟩ := H X r w l v j k p C M A
  exact F.family C

end
end F1PA.Sets

namespace F1PA

theorem upper_of_algebras (G : Sets.GeneratedAlgebras) : Laver.Arith.PA ((RF .seg).imp Tot) :=
  upper_from_traces (Sets.member_traces_of_algebras G)

theorem from_algebras (C : Reading.Construction .cone) (G : Sets.GeneratedAlgebras) : Target :=
  from_traces C (Sets.member_traces_of_algebras G)

end F1PA

