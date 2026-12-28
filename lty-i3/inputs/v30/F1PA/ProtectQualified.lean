import F1PA.ProtectFilter
/-! The two-step passage from E, L₀, D₂ to full qualification.
Both signed tests use the same length of synchronized tail. -/
namespace F1PA.Protect
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {M W X Y : Type} [Ops M]
variable {k n m g d h t : M} {x y z u : W}
variable {P Q R T U V : W → Prop}

open Path
variable {F : Path M W}

variable {e : Bool}


namespace Archive
variable [IsPA M] (A : Archive F)
variable {G : Path M X} {J : Binding F G} {B : Signs G g}
variable (C : Comparison B true) (K : Comparison B false)

theorem no_first (t : Double F P Q (A.D true)) (s : F.Stable Q) :
    F.Clash (S (num 0)) (both A.E Q) (A.bit true) := by
  intro x r a b
  have d : F.room x (add (S (num 0)) (num 0)) := by rwa [add_zero]
  obtain ⟨y,m,_⟩ := F.next d
  have k := (A.k_test true).compress s (t.second.clash (n:=num 0)) m a.2
  exact A.exclude (A.e_live (F.future m) a.1) (A.bit_live true (F.future m) b) k

theorem finish (t : Double F P Q (A.D true)) (s : F.Stable Q) :
    F.After (S (S (num 0))) (both (both A.E Q) (A.D false)) A.full := by
  intro x y r u
  have k := A.k_bit.compress (both_stable A.e_live s) (A.no_first t s) r u.1
  exact ⟨⟨k,A.store r ⟨u.1.1,u.2⟩⟩,A.e_live (F.future r) u.1.1⟩

omit [IsPA M] in
theorem ban {R T : X → Prop} (j : G.Clash n R T)
    (a : F.Block (J.pack (both R T)) Q) : F.After (S n) A.E Q := by
  apply a.compress A.e_live
  rintro _ r _ ⟨x,rfl,p⟩
  exact j _ (J.length r) p.1 p.2

theorem start
    (t : Double F (J.pack (both C.reads K.reads)) Q (A.D true))
    (u : Double F (J.pack (both C.refusal K.refusal)) (A.D false) (A.forbid false)) :
    F.After (S (jointTime g)) A.E (both (both A.E Q) (A.D false)) := by
  intro x y m h
  exact ⟨⟨A.e_live (F.future m) h,A.ban (C.joint K) t.first m h⟩,
    A.ban (C.refusals K) u.first m h⟩

/-- A precise cut giving a qualified suffix plus any requested
remaining length n. Only low input qualifications are needed in G. -/
theorem qualified
    (t : Double F (J.pack (both C.reads K.reads)) Q (A.D true))
    (u : Double F (J.pack (both C.refusal K.refusal)) (A.D false) (A.forbid false))
    (s : F.Stable Q)
    (r : F.room x (add (S (jointTime g)) (add (S (S (num 0))) n))) (h : A.E x) :
    ∃ y, F.step (add (S (jointTime g)) (S (S (num 0)))) x y ∧ F.room y n ∧ A.full y := by
  obtain ⟨z,m,b⟩ := F.next r
  obtain ⟨y,k,f⟩ := F.next b
  exact ⟨y,F.join m k,f,A.finish t s k (A.start C K t u m h)⟩

end Archive
end
end F1PA.Protect
