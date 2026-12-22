import Almost.Logic
import Almost.Frame
import ThreeHuge.Root

noncomputable section
open Cardinal Set
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Almost.Seed
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

open Tree Obj

variable {V : Seed O}

def low (z : V.Ord) : Set V.Raw := {a | V.many (fun x => a.atx x ∈ X (z.atx x))}
def base (V : Seed O) : V.Raw := V.j E
def mul (a b : V.Raw) : V.Raw := zip Tree.op a b
def clipAt (z : V.Ord) (a : V.Raw) : V.Raw := zip Tree.cut z a
def profile (p : V.Obj (Face O)) : Face V.Ord :=
  ⟨map Face.d p, map Face.c p, fun i => zip Face.f p i⟩
def label (a : V.Raw) : Face V.Ord := profile (map Tree.face a)
def prior (b a : V.Raw) : Prop := V.many (fun x => Tree.Pred (b.atx x) (a.atx x))

def wide (V : Seed O) : Frame V.Ord :=
  ⟨V.Raw,V.base,mul,low,label,clipAt,prior⟩

namespace Val
variable {a b : V.Raw} {d : V.Ord} {p : V.Obj (Face O)}
    {u v : Set O → Tree O} {i : Set O → O} {q : Set O → Face O}

theorem base (V : Seed O) : Val V.base (fun _ => Tree.E) := const V _
theorem top (V : Seed O) : Val (⊤ : V.Ord) (fun _ => ⊤) := const V _

theorem mem (h : Val a u) (e : Val d i) :
    Sat V (a ∈ low d) (fun x => u x ∈ X (i x)) := rel (fun a i => a ∈ X i) h e

theorem pred (h : Val a u) (k : Val b v) :
    Sat V (prior a b) (fun x => Tree.Pred (u x) (v x)) := rel Tree.Pred h k

theorem op (h : Val a u) (k : Val b v) :
    Val (mul a b) (fun x => (u x).op (v x)) := zip Tree.op h k

theorem cut (h : Val d i) (k : Val b v) :
    Val (clipAt d b) (fun x => Tree.cut (i x) (v x)) := zip Tree.cut h k

theorem face (h : Val a u) :
    Val (Obj.map Tree.face a) (fun x => (u x).face) := map Tree.face h

theorem dom (h : Val p q) :
    Val (profile p).d (fun x => (q x).d) := map Face.d h

theorem crit (h : Val p q) :
    Val (profile p).c (fun x => (q x).c) := map Face.c h

theorem act (h : Val p q) (k : Val d i) :
    Val ((profile p).f d) (fun x => (q x).f (i x)) := zip Face.f h k

end Val

theorem profile_inj (V : Seed O) : Function.Injective (profile (V:=V)) := by
  intro p q e
  have d := ((Val.var p).dom.eq (Val.var q).dom).use (congrArg Face.d e)
  have c := ((Val.var p).crit.eq (Val.var q).crit).use (congrArg Face.c e)
  have f : V.many (fun x => ∀ i, (p.atx x).f i = (q.atx x).f i) :=
    V.all (p.based.combine q.based fun p q i => p.f i = q.f i)
      fun i => (((Val.var p).act (Val.var i)).eq ((Val.var q).act (Val.var i))).use
        (congrFun (congrArg Face.f e) i)
  exact Obj.ext (V.U.mono₃ d c f fun _ h k l => Tree.face_ext h k l)

theorem profile_eq {p q : V.Obj (Face O)} :
    Sat V (profile p = profile q) (fun x => p.atx x = q.atx x) :=
  (profile_inj V).eq_iff.trans Obj.eq_iff

theorem profile_j (V : Seed O) (p : Face O) (i : O) :
    (profile (V.j p)).f (V.j i) = V.j (p.f i) := Obj.zip_j V Face.f p i

theorem low_good {a : V.Raw} {z : V.Ord} (h : a ∈ low z) :
    V.many (fun x => Good (a.atx x)) :=
  V.U.mono (show V.many (fun x => a.atx x ∈ X (z.atx x)) from h) fun _ u => u.2

theorem good_low {a : V.Raw} (h : V.many (fun x => Good (a.atx x))) :
    a ∈ low (⊤ : V.Ord) :=
  ((Val.var a).mem (Val.top V)).read (V.U.mono h fun _ u => ⟨le_top,u⟩)

theorem clip_lit (V : Seed O) (z : O) (a : Tree O) :
    clipAt (V.j z) (V.j a) = V.j (cut z a) := zip_j V Tree.cut z a

theorem label_lit (V : Seed O) (a : Tree O) :
    label (V.j a) = profile (V.j a.face) := congrArg profile (map_j V Tree.face a)

theorem mul_lit (V : Seed O) (a b : Tree O) :
    mul (V.j a) (V.j b) = V.j (a.op b) := zip_j V Tree.op a b

theorem low_lit (V : Seed O) {a : Tree O} {z : O} :
    V.j a ∈ low (V.j z) ↔ a ∈ X z :=
  ((Val.const V a).mem (Val.const V z)).iff.trans ⟨V.U.const,fun h => V.U.pure fun _ => h⟩

end ThreeHuge.Almost.Seed
