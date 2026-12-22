import ThreeHuge.System

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

/-!
An abstract row system.  The domains of the input keys are strictly smaller
than the level.  At the very last two cuts we need soundness in both models
but realization only in the ground model.
-/
structure Frame (O : Type u) where
  A : Type u
  e : A
  op : A → A → A
  V : O → Set A
  read : A → Face O
  res : O → A → A
  pred : A → A → Prop

namespace Frame
variable {S T : Frame O} {h t z : O}

structure Window (S : Frame O) (p : Face O) (z : O) (a : S.A) (q : Face O) : Prop where
  off : z ≤ p.c → a = S.e
  on : p.c < z → a ≠ S.e
  crit : p.c < z → q.c = p.c
  dom : p.c < z → ∀ i, i < q.d ↔ i < p.d ∧ p.f i < z
  act : p.c < z → ∀ i, i < q.d → q.f i = p.f i

structure Sheet (S : Frame O) (t : O) (p : Face O) (g : S.A → S.A)
    (r : O → S.A) : Prop where
  fits : p.Fits t
  child : ∀ b ∈ S.V p.d, g b ∈ S.V t
  cuts : ∀ z, z < t → r z ∈ S.V z
  rigid : p.c = p.d → ∀ b ∈ S.V p.d, g b = b
  unit : g S.e = S.e
  hom : ∀ b ∈ S.V p.d, ∀ c ∈ S.V p.d, g (S.op b c) = S.op (g b) (g c)
  crit : ∀ b ∈ S.V p.d, (S.read (g b)).c = p.f (S.read b).c
  action : ∀ b ∈ S.V p.d, ∀ i, i < p.d →
    (S.read (g b)).f (p.f i) = p.f ((S.read b).f i)
  view : ∀ z, z < t → S.Window p z (r z) (S.read (r z))
  coh : ∀ z, z < t → ∀ y, y < z → S.res y (r z) = r y
  proj : ∀ z, z < t → ∀ b ∈ S.V p.d, S.res z (g b) = S.op (r z) (S.res z b)

structure Displays (S : Frame O) (t : O) (p : Face O) (g : S.A → S.A)
    (r : O → S.A) (a : S.A) : Prop where
  mem : a ∈ S.V t
  ne : a ≠ S.e
  face : S.read a = p
  app : ∀ b ∈ S.V p.d, S.op a b = g b
  proj : ∀ z, z < t → S.res z a = r z

def Realize (S : Frame O) (t : O) : Prop :=
  ∀ p g r, S.Sheet t p g r → ∃ a, S.Displays t p g r a

structure Sound (S : Frame O) : Prop where
  wf : WellFounded S.pred
  mem : ∀ t, S.e ∈ S.V t
  unit : S.read S.e = Face.one
  left : ∀ a, S.op S.e a = a
  clear : ∀ t, S.res t S.e = S.e
  up : ∀ {a y z}, a ∈ S.V y → y ≤ z → a ∈ S.V z
  op : ∀ {a b t}, a ∈ S.V t → b ∈ S.V t → S.op a b ∈ S.V t
  proj : ∀ {a}, a ∈ S.V ⊤ → ∀ z, S.res z a ∈ S.V z
  res_eq : ∀ {a z}, a ∈ S.V z → S.res z a = a
  sound : ∀ t, ∀ a ∈ S.V t, a ≠ S.e →
    S.Sheet t (S.read a) (S.op a) (fun z => S.res z a)
  ext : ∀ a ∈ S.V ⊤, ∀ b ∈ S.V ⊤, a ≠ S.e → b ≠ S.e → S.read a = S.read b →
    (∀ k ∈ S.V (S.read a).d, S.op a k = S.op b k) → a = b
  lower_key : ∀ {a b}, a ∈ S.V ⊤ → a ≠ S.e → b ∈ S.V (S.read a).d → S.pred b a
  lower_app : ∀ {a b}, a ∈ S.V ⊤ → a ≠ S.e → b ∈ S.V (S.read a).d → S.pred (S.op a b) a
  reduce : ∀ {a b}, a ∈ S.V ⊤ → a ≠ S.e → b ∈ S.V ⊤ → S.op a (S.res (S.read a).d b) = S.op a b

theorem Sound.up_top (v : S.Sound) {a : S.A} (ha : a ∈ S.V t) : a ∈ S.V ⊤ :=
  v.up ha le_top

theorem Sound.from_res (v : S.Sound) {a : S.A} (ha : a ∈ S.V ⊤)
    (e : S.res z a = a) : a ∈ S.V z := e ▸ v.proj ha z

open Tree
def plain (O : Type u) [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O] : Frame O :=
  ⟨Tree O,E,Tree.op,X,Tree.face,Tree.cut,Tree.Pred⟩

theorem plain_sheet {p : Face O} {g : Tree O → Tree O} {r : O → Tree O} :
    (plain O).Sheet t p g r ↔ Recipe t p g r := by
  constructor
  · intro v
    refine ⟨⟨v.fits,v.rigid,v.unit,v.hom,v.crit,v.action,?_,v.coh,v.proj⟩,v.child,v.cuts⟩
    intro z h
    have q := v.view z h
    exact ⟨q.off,q.on,q.crit,q.dom,q.act⟩
  · intro v
    have q := v.laws
    refine ⟨q.fits,v.child,v.cuts,q.rigid,q.unit,q.hom,q.crit,q.action,?_,q.coh,q.proj⟩
    intro z h
    have w := q.view z h
    exact ⟨w.off,w.on,w.crit,w.dom,w.act⟩

theorem plain_realize (small : ∀ z : O, #(X z) ≤ #O) (t : O) : (plain O).Realize t := by
  intro p g r v
  obtain ⟨a,ha,⟨ne,hf,ht⟩,hr⟩ := (plain_sheet.mp v).realize (small p.d)
  refine ⟨a,ha,ne,hf,?_,hr⟩
  intro b hb
  have he : a.dom = p.d := congrArg Face.d hf
  exact (op_small (hb.1.trans_eq he.symm)).trans (ht b hb)

theorem plain_sound (small : ∀ z : O, #(X z) ≤ #O) : (plain O).Sound := by
  have v := System.plain_full small ⊤
  refine ⟨pred_wf,unit_mem,rfl,op_unit_left,cut_unit,
      fun h k => mem_mono h k,fun a b => Good.op_mem a b,
      fun h z => Good.cut_mem h.2 z,fun h => cut_of_le h.1,
      fun _ _ h n => plain_sheet.mpr (System.plain_sound h n),?_,?_,?_,?_⟩
  · intro a ha b hb hn hm eq h
    exact v.ext _ (System.plain_mem.mpr ha) _ (System.plain_mem.mpr hb) hn hm eq
      fun k hk => h k hk.2
  · intro a b h n e
    exact v.lower_key (System.plain_mem.mpr h) n (System.plain_mem.mpr e)
  · intro a b h n e
    exact v.lower_app (System.plain_mem.mpr h) n (System.plain_mem.mpr e)
  · intro a b h n e
    exact v.reduce (System.plain_mem.mpr h) n (System.plain_mem.mpr e)

end Frame
end ThreeHuge.Almost
