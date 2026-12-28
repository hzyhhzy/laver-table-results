import YarnI3.InductionRule

/-! Substitution of named tuples into an arbitrary parameter space. -/
namespace YarnI3
open YarnI3.Dyadic Scene
noncomputable section
set_option maxHeartbeats 2100000
variable {H : Periods} {P Q R T : Domain H} {m n : Nat}

namespace Domain.Map

def identity (Q : Domain H) : Map Q Q := fun _ => ⟨id,fun g => g,fun _ _ => rfl⟩

def comp (f : Map Q R) (g : Map T Q) : Map T R :=
  fun W => ⟨fun x => (f W).fn ((g W).fn x),fun h => (f W).valid ((g W).valid h),
    fun h s => (congrArg (f W).fn ((g W).commute h s)).trans
      ((f W).commute ((g W).valid h) s)⟩

def pair (f : Map T Q) (g : Map T R) : Map T (Q.prod R) :=
  fun W => ⟨fun x => ((f W).fn x,(g W).fn x),fun h => ⟨(f W).valid h,(g W).valid h⟩,
    fun h s => Prod.ext ((f W).commute h s) ((g W).commute h s)⟩

def along (f : Map Q R) (T : Domain H) : Map (T.prod Q) (T.prod R) :=
  pair (T.first Q) (comp f (T.second Q))

def component (P : Domain H) (i : Fin n) : Map (P.Vec n) P :=
  fun _ => ⟨fun x => x i,fun g => g i,fun _ _ => rfl⟩

def vec (f : Fin n → Map T Q) : Map T (Q.Vec n) :=
  fun W => ⟨fun x j => (f j W).fn x,fun h j => (f j W).valid h,
    fun h s => funext fun j => (f j W).commute h s⟩

end Domain.Map

structure Argument (P Q : Domain H) where
  arity : Nat
  names : Fin arity → Name P
  run : Domain.Map (P.Vec arity) Q

namespace Argument
variable (v : Argument P Q)

abbrev value (a : Sample P) := (v.run a.W).fn (a.values v.names)

theorem ok (a : Sample P) : (Q a.W).ok a.i (a.U 0) (v.value a) :=
  (v.run a.W).valid (fun _ => a.valid _)

def tuple (v : Fin n → Name P) : Argument P (P.Vec n) :=
  ⟨n,v,.identity _⟩

def single (x : Name P) : Argument P P :=
  ⟨1,fun _ => x,.component P 0⟩

def via (f : Domain.Map Q R) : Argument P R :=
  ⟨v.arity,v.names,.comp f v.run⟩

def left (m : Nat) (j : Fin n) : Fin (n+m) := ⟨j.val,by omega⟩
def right (n : Nat) (j : Fin m) : Fin (n+m) := ⟨n+j.val,by omega⟩

def together (x : Fin n → Name P) (y : Fin m → Name P) (i : Fin (n+m)) :=
  if h : i.val < n then x ⟨i.val,h⟩ else y ⟨i.val-n,by omega⟩

theorem left_eq (x : Fin n → Name P) (y : Fin m → Name P) :
    together x y ∘ left m = x := by
  funext j
  simp [Function.comp,together,left,j.isLt]

theorem right_eq (x : Fin n → Name P) (y : Fin m → Name P) :
    together x y ∘ right n = y := by
  funext j
  simp [Function.comp,together,right]
  omega

def pair (w : Argument P R) : Argument P (Q.prod R) :=
  ⟨v.arity+w.arity,together v.names w.names,
    .pair (.comp v.run (P.reindex (left w.arity))) (.comp w.run (P.reindex (right v.arity)))⟩

theorem pair_value (w : Argument P R) (a : Sample P) :
    (v.pair w).value a = (v.value a,w.value a) := by
  change ((v.run a.W).fn (a.values (together v.names w.names ∘ left w.arity)),
    (w.run a.W).fn (a.values (together v.names w.names ∘ right v.arity))) = _
  rw [left_eq,right_eq]

end Argument

namespace Selection
variable (u : Selection P) (v : Argument P Q)

def check (B : Request Q) :=
  u.yes fun a => (B.test a.W).holds a.i a.U (v.value a)

theorem check_reject (B : Request Q) : u.check v B.reject ↔ ¬ u.check v B := by
  refine Iff.trans ?_ (u.reject_iff v.names (B.pull v.run))
  apply u.congr
  intro a
  have g : (P.Vec v.arity a.W).ok a.i (a.U 0) (a.values v.names) := fun _ => a.valid _
  constructor
  · intro p j D V t y
    exact p D V t (by rw [← (v.run a.W).commute g t.slot]; exact y)
  intro p j D V t y
  apply p D V t
  change (B.test a.W).holds j V ((v.run a.W).fn
    ((P.Vec v.arity a.W).move D (a.U 0) (V 0) (a.values v.names)))
  rwa [(v.run a.W).commute g t.slot]

theorem check_forbid (B : Request (Q.prod (P.Vec m))) :
    u.check v (Request.forbid B) ↔ ¬ ∃ w : Fin m → Name P,
      u.yes (fun a => (B.test a.W).holds a.i a.U (v.value a,a.values w)) := by
  refine Iff.trans ?_ (u.forbid_iff (B.pull (Domain.sideBy v.run _)) v.names)
  apply u.congr
  intro a
  have g : (P.Vec v.arity a.W).ok a.i (a.U 0) (a.values v.names) := fun _ => a.valid _
  constructor
  · intro p j D V t y b h
    apply p D V t y b
    rw [← (v.run a.W).commute g t.slot]
    exact h
  intro p j D V t y b h
  apply p D V t y b
  change (B.test a.W).holds j V ((v.run a.W).fn
    ((P.Vec v.arity a.W).move D (a.U 0) (V 0) (a.values v.names)),y)
  rwa [(v.run a.W).commute g t.slot]

end Selection
end
end YarnI3
