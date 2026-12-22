import ThreeHuge.Size

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

/-!
The abstract interface needed for collapse. The labels of the trees are
unchanged. We may thin the set of trees and reindex its ordinal coordinates.
-/
structure System (O : Type u) where
  keep : Set (Tree O)
  index : O → O
  read : Tree O → Face O

namespace System
variable {S T : System O} {a b : Tree O} {t h y z : O}

def V (S : System O) (t : O) := S.keep ∩ X (S.index t)
def res (S : System O) (t : O) (a : Tree O) := cut (S.index t) a

structure Window (p : Face O) (z : O) (a : Tree O) (q : Face O) : Prop where
  off : z ≤ p.c → a = E
  on : p.c < z → a ≠ E
  crit : p.c < z → q.c = p.c
  dom : p.c < z → ∀ i, i < q.d ↔ i < p.d ∧ p.f i < z
  act : p.c < z → ∀ i, i < q.d → q.f i = p.f i

structure Sheet (S : System O) (t : O) (p : Face O) (g : Tree O → Tree O)
    (r : O → Tree O) : Prop where
  fits : p.Fits t
  child : ∀ b ∈ S.V p.d, g b ∈ S.V t
  cuts : ∀ z, z < t → r z ∈ S.V z
  rigid : p.c = p.d → ∀ b ∈ S.V p.d, g b = b
  unit : g E = E
  hom : ∀ b ∈ S.V p.d, ∀ c ∈ S.V p.d, g (b.op c) = (g b).op (g c)
  crit : ∀ b ∈ S.V p.d, (S.read (g b)).c = p.f (S.read b).c
  action : ∀ b ∈ S.V p.d, ∀ i, i < p.d →
    (S.read (g b)).f (p.f i) = p.f ((S.read b).f i)
  view : ∀ z, z < t → Window p z (r z) (S.read (r z))
  coh : ∀ z, z < t → ∀ y, y < z → S.res y (r z) = r y
  proj : ∀ z, z < t → ∀ b ∈ S.V p.d, S.res z (g b) = (r z).op (S.res z b)

structure Displays (S : System O) (t : O) (p : Face O) (g : Tree O → Tree O)
    (r : O → Tree O) (a : Tree O) : Prop where
  mem : a ∈ S.V t
  ne : a ≠ E
  face : S.read a = p
  app : ∀ b ∈ S.V p.d, a.op b = g b
  proj : ∀ z, z < t → S.res z a = r z

structure Full (S : System O) (h : O) : Prop where
  mono : ∀ i j, i ≤ j → j ≤ h → S.index i ≤ S.index j
  has : E ∈ S.keep
  unit : S.read E = Face.one
  dom : ∀ a ∈ S.V h, a ≠ E → S.index (S.read a).d = a.dom
  closed : ∀ a ∈ S.V h, ∀ b ∈ S.V h, a.op b ∈ S.keep
  cut : ∀ a ∈ S.V h, ∀ z, z ≤ h → S.res z a ∈ S.keep
  sound : ∀ t, t ≤ h → ∀ a ∈ S.V t, a ≠ E →
    S.Sheet t (S.read a) a.op (fun z => S.res z a)
  realize : ∀ t, t ≤ h → ∀ p g r, S.Sheet t p g r → ∃ a, S.Displays t p g r a
  ext : ∀ a ∈ S.V h, ∀ b ∈ S.V h, a ≠ E → b ≠ E → S.read a = S.read b →
    (∀ k ∈ S.V (S.read a).d, a.op k = b.op k) → a = b

theorem Full.mem (v : S.Full h) (t : O) : E ∈ S.V t := ⟨v.has,unit_mem _⟩

theorem Full.up (v : S.Full h) (ha : a ∈ S.V y) (hy : y ≤ z) (hz : z ≤ h) : a ∈ S.V z :=
  ⟨ha.1,mem_mono ha.2 (v.mono y z hy hz)⟩

theorem Full.up_top (v : S.Full h) (ha : a ∈ S.V y) (hy : y ≤ h) : a ∈ S.V h :=
  v.up ha hy le_rfl

theorem Full.op (v : S.Full h) (ha : a ∈ S.V z) (hb : b ∈ S.V z) (hz : z ≤ h) :
    a.op b ∈ S.V z := ⟨v.closed _ (v.up_top ha hz) _ (v.up_top hb hz),Good.op_mem ha.2 hb.2⟩

theorem Full.proj (v : S.Full h) (ha : a ∈ S.V h) (hz : z ≤ h) :
    S.res z a ∈ S.V z := ⟨v.cut a ha z hz,Good.cut_mem ha.2.2 _⟩

theorem res_eq (ha : a ∈ S.V z) : S.res z a = a := cut_of_le ha.2.1

theorem Full.from_res (v : S.Full h) (ha : a ∈ S.V h) (hz : z ≤ h) (e : S.res z a = a) :
    a ∈ S.V z := e ▸ v.proj ha hz

theorem Full.dt (v : S.Full h) (ha : a ∈ S.V t) (ht : t ≤ h) (hn : a ≠ E) :
    (S.read a).d < t := (v.sound _ ht a ha hn).fits.dt

theorem Full.key (v : S.Full h) (ha : a ∈ S.V h) (hn : a ≠ E)
    (hb : b ∈ S.V (S.read a).d) : b ∈ X a.dom := by
  rw [← v.dom a ha hn]
  exact hb.2

theorem Full.lower_key (v : S.Full h) (ha : a ∈ S.V h) (hn : a ≠ E)
    (hb : b ∈ S.V (S.read a).d) : Pred b a :=
  .inl ((v.key ha hn hb).1.trans_lt (Good.scope ha.2.2 hn))

theorem Full.lower_app (v : S.Full h) (ha : a ∈ S.V h) (hn : a ≠ E)
    (hb : b ∈ S.V (S.read a).d) : Pred (a.op b) a := by
  have he := v.key ha hn hb
  rw [op_small he.1]
  rcases (Good.tab_mem ha.2.2 hn he).1.eq_or_lt with e|e
  · exact .inr ⟨e,hn,b,rfl⟩
  · exact .inl e

theorem Full.reduce (v : S.Full h) (ha : a ∈ S.V h) (hn : a ≠ E) (hb : b ∈ S.V h) :
    a.op (S.res (S.read a).d b) = a.op b := by
  rw [res,v.dom _ ha hn,op_small (Good.cut_mem hb.2.2 _).1]
  rfl

def plain (O : Type u) [LinearOrder O] [OrderTop O] : System O := ⟨Set.univ,id,Tree.face⟩

theorem plain_mem {a : Tree O} {z : O} : a ∈ (plain O).V z ↔ a ∈ X z :=
  ⟨fun h => h.2,fun h => ⟨Set.mem_univ _,h⟩⟩

theorem plain_sheet {p : Face O} {g : Tree O → Tree O} {r : O → Tree O} :
    (plain O).Sheet t p g r ↔ Recipe t p g r := by
  constructor
  · intro v
    refine ⟨⟨v.fits,fun e b hb => v.rigid e b (plain_mem.mpr hb),v.unit,
      fun b hb c hc => v.hom b (plain_mem.mpr hb) c (plain_mem.mpr hc),
      fun b hb => v.crit b (plain_mem.mpr hb),fun b hb => v.action b (plain_mem.mpr hb),
      ?_,v.coh,fun z hz b hb => v.proj z hz b (plain_mem.mpr hb)⟩,
      fun b hb => (v.child b (plain_mem.mpr hb)).2,fun z hz => (v.cuts z hz).2⟩
    intro z hz
    have e := v.view z hz
    exact ⟨e.off,e.on,e.crit,e.dom,e.act⟩
  · intro v
    have h := v.laws
    refine ⟨h.fits,fun b hb => plain_mem.mpr (v.child b hb.2),
      fun z hz => plain_mem.mpr (v.cuts z hz),fun e b hb => h.rigid e b hb.2,h.unit,
      fun b hb c hc => h.hom b hb.2 c hc.2,
      fun b hb => h.crit b hb.2,fun b hb => h.action b hb.2,?_,h.coh,
      fun z hz b hb => h.proj z hz b hb.2⟩
    intro z hz
    have e := h.view z hz
    exact ⟨e.off,e.on,e.crit,e.dom,e.act⟩

theorem plain_sound (ha : a ∈ X t) (hn : a ≠ E) :
    Recipe t a.face a.op (fun z => cut z a) := by
  have hg := Good.check ha.2 hn
  have hp := hg.fits
  refine ⟨⟨⟨hp.cd,hp.dt.trans_le ha.1,fun i hi => (hp.into i hi).trans_le ha.1,
     hp.stop,hp.fixed,hp.mono,hp.crosses⟩, ?_, Good.op_unit ha.2,?_,?_,?_,
     fun z _ => Good.view ha.2 z,?_,?_⟩,?_,fun z _ => Good.cut_mem ha.2 z⟩
  · intro e b hb
    rw [op_small hb.1]; exact hg.rules.rigid e b hb
  · exact fun _ hb _ hc => Good.ld ha.2 hb.2 hc.2
  · exact fun _ hb => Good.op_crit ha.2 hb.2
  · exact fun _ hb i _ => Good.op_act ha.2 hb.2 i
  · intro z _ i hi
    exact (Good.cut_comm ha.2 i z).trans (by rw [min_eq_left hi.le])
  · exact fun z _ _ hb => Good.projection ha.2 hb.2 z
  · exact fun _ hb => Good.op_mem ha (mem_mono hb (hp.dt.le.trans ha.1))

theorem plain_full (small : ∀ z : O, #(X z) ≤ #O) (h : O) : (plain O).Full h := by
  refine ⟨fun _ _ e _ => e,Set.mem_univ _,rfl,fun _ _ _ => rfl,
    fun _ _ _ _ => Set.mem_univ _,fun _ _ _ _ => Set.mem_univ _,
    fun _ _ _ ha hn => plain_sheet.mpr (plain_sound ha.2 hn),?_,?_⟩
  · intro t _ p g r hv
    obtain ⟨a,ha,⟨ne,hf,ht⟩,hr⟩ := (plain_sheet.mp hv).realize (small p.d)
    refine ⟨a,plain_mem.mpr ha,ne,hf,?_,hr⟩
    intro b hb
    have he : a.dom = p.d := congrArg Face.d hf
    exact (op_small (hb.2.1.trans_eq he.symm)).trans (ht b hb.2)
  · intro a ha b hb hn hm eq h
    change a.face = b.face at eq
    refine Good.ext ha.2.2 hb.2.2 hn hm eq ?_
    intro k hk
    have hd : a.dom = b.dom := congrArg Face.d eq
    exact (op_small hk.1).symm.trans ((h k (plain_mem.mpr hk)).trans
      (op_small (hk.1.trans_eq hd)))

end System
end ThreeHuge.Tree
