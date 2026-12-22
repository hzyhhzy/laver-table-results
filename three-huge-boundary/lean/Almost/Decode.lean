import Almost.Restore
import Almost.Bounded

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Tree Seed Seed.Obj

namespace Frame
variable {S : Frame O}

theorem Sheet.rebind (v : S.Sound) {t : O} {p : Face O}
    {g f : S.A → S.A} {r h : O → S.A} (u : S.Sheet t p g r)
    (a : ∀ b ∈ S.V p.d, f b = g b) (b : ∀ z, z < t → h z = r z) :
    S.Sheet t p f h := by
  refine ⟨u.fits,?_,?_,?_,(a _ (v.mem _)).trans u.unit,?_,?_,?_,?_,?_,?_⟩
  · intro x hx; rw [a x hx]; exact u.child x hx
  · intro z hz; rw [b _ hz]; exact u.cuts z hz
  · intro e x hx; rw [a x hx]; exact u.rigid e x hx
  · intro x hx y hy
    rw [a _ (v.op hx hy),a x hx,a y hy]; exact u.hom x hx y hy
  · intro x hx; rw [a x hx]; exact u.crit x hx
  · intro x hx; rw [a x hx]; exact u.action x hx
  · intro z hz; rw [b _ hz]; exact u.view z hz
  · intro z hz y hy; rw [b z hz,b y (hy.trans hz)]; exact u.coh z hz y hy
  · intro z hz x hx; rw [b z hz,a x hx]; exact u.proj z hz x hx

end Frame

namespace Tower
variable {V : Seed O} (T : Tower V)

theorem realize_small (t : O) (ht : t < V.s) : T.slice.Realize t := by
  intro p g r h
  have hd := h.fits.dt
  obtain ⟨f,ef⟩ := V.code_small (T.small_low (hd.trans ht)) (show V.Raw → V.Raw from g)
  obtain ⟨w,ew⟩ := V.code_small (D:=Iio (T.bar t)) (T.small_below ht)
    (fun i => (show V.Raw from r (T.unbar i)))
  obtain ⟨q,e⟩ := T.internal_face h.fits ht.le
  have ef' : ∀ a ∈ T.slice.V p.d, f.app a = g a :=
    fun a ha => ef a ((T.slice_at (hd.trans_le le_top)).mp ha)
  have ew' : ∀ z, z < t → w.app (T.bar z) = r z := by
    intro z hz
    exact (ew _ (T.mono hz)).trans (congrArg (fun i => (show V.Raw from r i)) (T.back z))
  have hh : T.slice.Sheet t p f.app (fun i => w.app (T.bar i)) :=
    h.rebind T.slice_ok ef' ew'
  have ready := T.restore ht (T.lift_sync h.fits) (T.lift_fit h.fits) hh
  rw [← e] at ready
  obtain ⟨a,v⟩ := realize_internal T.small_tree q (T.stage t) f w ready
  have s := T.live_sync (t:=t) (a:=a) v.mem
  have eq : T.slice.read a = p := by
    have l : label a = T.liftFace p := v.face.trans e
    exact (congrArg T.readFace l).trans (T.lift_sync h.fits).read
  refine ⟨a,v.mem,v.ne,eq,?_,?_⟩
  · intro b hb
    have l : b ∈ low (profile q).d := by
      rw [e]
      exact (T.slice_at (hd.trans_le le_top)).mp hb
    exact (v.app _ l).trans (ef' _ hb)
  · exact fun z hz => (v.proj _ (T.stages.mpr hz)).trans (ew' z hz)

theorem comparison : Frame.Total T.slice (Frame.plain O) ⊤ :=
  Frame.compare_top V.big T.endpt T.slice_ok T.realize_small

def decode (a : V.Raw) : Tree O :=
  if h : a ∈ T.slice.V ⊤ then (T.comparison a h).choose else E

theorem link {a : V.Raw} {t : O} (h : a ∈ T.slice.V t) :
    Frame.Link T.slice (Frame.plain O) a (T.decode a) := by
  have e := T.slice_top h
  have eq : T.decode a = (T.comparison a e).choose := dif_pos e
  exact (congrArg (fun b : Tree O => Frame.Link T.slice (Frame.plain O) a b) eq).mpr
    (T.comparison a e).choose_spec.2

theorem decode_mem {a : V.Raw} {t : O} (h : a ∈ T.slice.V t) : T.decode a ∈ X t :=
  (Frame.Link.mem T.slice_ok (Frame.plain_sound T.small_tree) (T.link h) t).mp h

theorem decode_unit : T.decode V.base = E := (T.link (T.slice_ok.mem ⊤)).step.unit.mp rfl

theorem decode_op {a b : V.Raw} {t : O} (h : a ∈ T.slice.V t) (k : b ∈ T.slice.V t) :
    T.decode (mul a b) = (T.decode a).op (T.decode b) := by
  have v := T.slice_ok
  have w := Frame.plain_sound T.small_tree
  exact Frame.Link.unique v w (T.link (v.op h k)) (Frame.Link.product v w (T.link h) (T.link k))

theorem decode_cut {a : V.Raw} {t : O} (h : a ∈ T.slice.V t) (i : O) :
    T.decode (clipAt (T.bar i) a) = cut i (T.decode a) := by
  exact Frame.Link.unique T.slice_ok (Frame.plain_sound T.small_tree)
    (T.link (T.slice_proj (T.slice_top h) i)) ((T.link h).step.cut _)

theorem decode_face {a : V.Raw} {t : O} (h : a ∈ T.slice.V t) :
    T.Sync (T.decode a).face (label a) := by
  have e : T.slice.read a = (T.decode a).face := (T.link h).step.face
  rw [← e]
  exact T.live_sync h

end Tower
end ThreeHuge.Almost
