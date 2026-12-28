import YarnI3.Theory
import F1PA.Restriction

/-! Recover the limit-ordinal property of every unsaturated critical mark from the certified trace algebras. This refinement lets us count down through intervals between strict drops. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Upper
open LTF.A.Model (Ops IsPA num S le lt zero_le lt_succ_self le_refl lt_of_le_of_lt
  lt_of_lt_of_le lt_trans le_trans le_of_lt lt_irrefl)
open F1PA.Machine (size)
variable {M : Type} [Ops M] [IsPA M] {w l v j k p g x y z : X}
  {A : F1PA.Sets.Presentation r w M} {i a b m n : M}

theorem lifts : TraceLifts :=
  lifts_of_interpolation (interpolation_of_ranks rank_rules)

variable (C : Core r w l v j k p)
include C

omit [IsPA M] in
theorem mark_limit {B : TraceBlock A l v j k p} (e : Certified B)
    (q : lt (num 0) i) (u : lt i (size B.n)) : Limit r (B.cp i) := by
  obtain ⟨a,ka,G⟩ := B.seed
  obtain ⟨_,D,F,m,_⟩ := Certified.lift C lifts e.1 ka B.height G
  let L := PowerSequence.build A D m
  obtain ⟨_,g,h,_,D',O,P,row,_⟩ := e
  have matchRow : Match r B.U (P.val i) (L.val i) := by
    apply P.restrict L O F.toOnLevel (fun _ t => t) (fun _ t => t)
    rw [h.unique A.U G.trace]
    exact fun _ _ => Iff.rfl
  have diag := B.diagonal _ q u
  rw [row] at diag
  have tr := C.2.1.1.2.1 _ (C.orbit.1.2 _ _ B.height)
  have test (x : X) (hx : r x B.θ) :=
    matchRow.at_ (O.rank.contains A.U tr _ hx) (O.rank.contains A.U tr _ hx)
  exact F.critical (L.valid i)
    ⟨diag.1,(test _ diag.1).mp diag.2.1,
      fun _ e h' => diag.2.2 _ e ((test _ (tr _ diag.1 _ e)).mpr h')⟩

theorem family_limits (A : F1PA.Sets.Presentation r w M) :
    ∃ F : TraceFamily A k p, ∀ g, (F.sections C).accepts g →
      ∀ a x, At r g a x → Limit r x := by
  obtain ⟨pool,recall⟩ := key_pool A C
  obtain ⟨φ,ρ,s⟩ := selected_def r pool (A.bar (num 2))
  let make := fun (B : TraceBlock A l v j k p) (g : X)
    (H : PowerGraph r g (A.bar B.n) B.key (A.bar (num 2))) =>
      (⟨B.h,B.n,B.θ,g,B.toMember C H⟩ : SectionData A k p)
  let allowed := fun d => ∃ B, Certified B ∧ ∃ g H, make B g H = d
  have defn (g : X) : Holds r (setAt ρ 0 g) φ ↔ ∃ d, allowed d ∧ d.g = g := by
    rw [s]
    constructor
    · rintro ⟨n,u,q,G⟩
      obtain ⟨B,w,rfl,rfl⟩ := Certified.recover C lifts ((recall ..).mp q)
      exact ⟨make B g G,⟨B,w,g,G,rfl⟩,rfl⟩
    rintro ⟨d,⟨B,w,g',G,rfl⟩,rfl⟩
    exact ⟨_,_,(recall ..).mpr w.indexed,G⟩
  refine ⟨⟨allowed,φ,ρ,defn,?_,?_⟩,?_⟩
  · intro h ph
    obtain ⟨a,b,U,R,q,t,G⟩ := C.generators A ph
    obtain ⟨B,w,k,_,_⟩ := Certified.generate C lifts ph q t G
    obtain ⟨g,H⟩ := B.extract C
    exact ⟨make B g H,⟨B,w,_,H,rfl⟩,k⟩
  · rintro d e ⟨B,w,g,G,rfl⟩ ⟨D,t,f,H,rfl⟩ s i p b u
    have e := Certified.diagonal C w t s i
    have bx := B.diagonal i p b
    have dx := D.diagonal i p u
    have o := C.2.1.1
    have bl := C.orbit.1.2 _ _ B.height
    have dl := C.orbit.1.2 _ _ D.height
    rcases o.2.2 _ (o.1 _ bl _ bx.1) _ (o.1 _ dl _ dx.1) with q|q|q
    · exact (dx.2.2 _ q ((e _ bx.1).mp bx.2.1)).elim
    · exact q
    exact (bx.2.2 _ q ((e _ (o.2.1 _ bl _ bx.1 _ q)).mpr dx.2.1)).elim
  intro g hg a x q
  obtain ⟨d,⟨B,w,g',G,rfl⟩,rfl⟩ := (defn g).mp hg
  obtain ⟨b,rfl,bn,rfl⟩ := (B.toMember C G).to_index q
  exact mark_limit C w (LTF.A.Model.two_pow_pos b) (LTF.A.Model.pow_lt_pow_two bn)

end Upper

end
end YarnI3
