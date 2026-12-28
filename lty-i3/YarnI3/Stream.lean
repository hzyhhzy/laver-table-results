import YarnI3.PacketTest

/-! The selected descending stream satisfies the complete internal
verification condition, simultaneously at all arithmetic indices. -/
namespace YarnI3.Arithmetic
open YarnI3.Dyadic Universal PlainTest LTF.A.Model LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 14000
variable {H : Periods} {P : Domain H} (A : Arithmetic P)

theorem packetFor (Q : LTF.B.Fm) (x : A.X) :
    Matches Q x ↔ A.u.yes (fun a => Matches Q (A.atN x a)) := by
  have t := (Env.nil A).extend (A.refl x)
  exact (test_iff Q (ext x Fin.elim0)).symm.trans
    ((t.transfer (testFor Q 1)).trans (A.u.congr fun a =>
      test_iff Q (ext (A.atN x a) Fin.elim0)))

theorem packet (x : A.X) :
    Match x ↔ A.u.yes (fun a => Match (A.atN x a)) := A.packetFor head x

theorem same (x y : A.X) :
    Same x y ↔ A.u.yes (fun a => Same (A.atN x a) (A.atN y a)) := by
  have t := ((Env.nil A).extend (A.refl x)).extend (A.refl y)
  exact (common_iff (ext y (ext x Fin.elim0))).symm.trans
    ((t.transfer (common 2)).trans (A.u.congr fun a =>
      common_iff (ext (A.atN y a) (ext (A.atN x a) Fin.elim0))))

theorem follows (x y : A.X) :
    Link x y ↔ A.u.yes (fun a => Link (A.atN x a) (A.atN y a)) := by
  have t := ((Env.nil A).extend (A.refl x)).extend (A.refl y)
  exact (consecutive_iff (ext y (ext x Fin.elim0))).symm.trans
    ((t.transfer (consecutive 2)).trans (A.u.congr fun a =>
      consecutive_iff (ext (A.atN y a) (ext (A.atN x a) Fin.elim0))))

def stream (i w : A.X) : Prop :=
  A.Real w (fun a => a.W.sys.cert (A.atN i a))

theorem stream_iff (i w : A.X) :
    A.stream i w ↔ A.u.yes (fun a => a.W.sys.G a.i (A.atN i a) (A.atN w a)) :=
  A.u.congr fun a => ⟨fun h => ⟨A.D.limit a _,A.D.limit a _,h⟩,fun h => h.2.2⟩

theorem stream_checks {Q : LTF.B.Fm} (ok : A.u.yes (fun a => a.W.sys.For Q)) :
    Universal.Checks Q A.stream where
  total := by
    intro i
    obtain ⟨w,h⟩ := A.D.certificates A.u (A.rep i)
    exact ⟨A.point w,(A.point_real w).along h⟩
  single := fun _ _ _ h k => Real.unique h k
  ok := by
    intro i w h
    exact (A.packetFor Q _).mpr (A.u.mono (A.u.and ok ((A.stream_iff _ _).mp h)) fun a t =>
      a.W.sys.correct t.1 a.i.isLt t.2)
  same := by
    intro i j w v h k
    exact (A.same _ _).mpr (A.u.mono (A.u.and ok (A.u.and ((A.stream_iff _ _).mp h)
      ((A.stream_iff _ _).mp k))) fun a t => a.W.sys.common t.1 t.2.1 t.2.2)
  link := by
    intro i w v h k
    have nx : A.Real (S i) (fun a => A.atN i a + 1) := (A.refl i).add (A.numeral 1)
    apply (A.follows _ _).mpr
    apply A.u.mono (A.u.and ok (A.u.and ((A.stream_iff _ _).mp h)
      (A.u.and ((A.stream_iff _ _).mp k) nx)))
    rintro a ⟨t,g,q,e⟩
    rw [e] at q
    exact a.W.sys.linked t g q

theorem stream_good (ok : A.u.Verified) : Universal.Good A.stream := A.stream_checks ok

theorem stream_read (ok : A.u.Verified) :
    ∃ q, ∃ f : A.X → A.X, LTF.HUGE.Rows.TheoremAt LTF.HUGE.Rows.plain (denyCode q) ∧
      (∀ i x, (∃ w, A.stream i w ∧ Packet.Head w x) ↔ x = f i) ∧
      ∀ i, Confirm q (f i) (f (S i)) :=
  (A.stream_good ok).extract

end
end YarnI3.Arithmetic
