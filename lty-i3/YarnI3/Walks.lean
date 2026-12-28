import YarnI3.LabelLogic

/-! Section 12.1. Seven low-admissible pairs. The starting comparison
only requires valid inputs and is separate from the six internal links. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat}
  {x x' y y' z z' : Label W} {U V : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L : W.Local i}

abbrev Duo (W : Scene H) := Label W × Label W
abbrev Road (W : Scene H) := Fin 7 → Duo W
abbrev roads (H : Periods) := (Pair H).Vec 7
abbrev cmp (i : W.Ix) (u : Nat) (a b : Duo W) := (order₂ H).le i u a b
def adjacent (i : W.Ix) (u : Nat) (a b : Duo W) := cmp i u a b ∨ cmp i u b a
def links (i : W.Ix) (u : Nat) (X : Road W) :=
  ∀ k : Fin 6, adjacent i u (X k.castSucc) (X k.succ)
def walks (i : W.Ix) (U : Col) (X : Road W) := (∀ k, Ready i U (X k)) ∧ links i (U 0) X
def From (i : W.Ix) (U : Col) (a : Duo W) (X : Road W) :=
  cmp i (U 0) a (X 0) ∧ walks i U X
abbrev carry (D : W.Route i j) (u v : Nat) (X : Road W) : Road W := fun k => push D u v (X k)

variable {a d f : Duo W} {X : Road W}

theorem Ready.ok (r : Ready i U a) : (Pair H W).ok i (U 0) a := ⟨r.1,r.2.1⟩

theorem cmp.refl (i : W.Ix) (u : Nat) (a : Duo W) : cmp i u a a :=
  ⟨Pre.refl _,Pre.refl _⟩

theorem cmp.trans (p : cmp i u a d) (q : cmp i u d f) : cmp i u a f :=
  ⟨p.1.trans q.1,p.2.trans q.2⟩

theorem cmp.extend (p : cmp i u a d) (ga : (Pair H W).ok i u a) (gd : (Pair H W).ok i u d)
    (s : Slot D u v) : cmp j v (push D u v a) (push D u v d) :=
  (order₂ H).extend ga gd s p

theorem adjacent.extend (p : adjacent i u a d) (ga : (Pair H W).ok i u a)
    (gd : (Pair H W).ok i u d) (s : Slot D u v) :
    adjacent j v (push D u v a) (push D u v d) :=
  p.imp (fun h => cmp.extend h ga gd s) (fun h => cmp.extend h gd ga s)

theorem walks.slot (p : walks i U X) (s : Slot D (U 0) v) :
    links j v (carry D (U 0) v X) :=
  fun k => (p.2 k).extend (p.1 _).ok (p.1 _).ok s

theorem walks.send (p : walks i U X) (s : Step D 1 U V) :
    walks j V (carry D (U 0) (V 0) X) :=
  ⟨fun _ => (p.1 _).send s,p.slot s.slot⟩

theorem walks.pass (p : walks i U X) (e : Ray.Edge (W.cap i) W.h U V) :
    walks i V (carry (Route.refl i) (U 0) (V 0) X) :=
  ⟨fun _ => (p.1 _).pass e,p.slot (Slot.extend (Nat.le_of_lt (Nat.lt_of_le_of_lt
    (Scene.below e.left (Nat.zero_le _)) e.gap)) (inside e.right (Nat.zero_le _)))⟩

def walking (H : Periods) : Request (roads H) := ⟨1,fun _ => {
  holds := fun i U X => walks i U X
  transfer := fun _ s h => walks.send h s }⟩

theorem seven {a b c d e f g : Duo W}
    (ha : Ready i U a) (hb : Ready i U b) (hc : Ready i U c) (hd : Ready i U d)
    (he : Ready i U e) (hf : Ready i U f) (hg : Ready i U g)
    (p : cmp i (U 0) a b) (q : cmp i (U 0) c b) (r : cmp i (U 0) c d)
    (s : cmp i (U 0) e d) (t : cmp i (U 0) e f) (z : cmp i (U 0) g f) :
    ∃ X, From i U a X ∧ X 6 = g := by
  let X : Road W := fun j => match j.val with
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
    | 4 => e
    | 5 => f
    | _ => g
  refine ⟨X,⟨cmp.refl _ _ _,?_,?_⟩,rfl⟩
  · rintro ⟨n,l⟩
    cases n; exact ha
    rename_i n
    cases n; exact hb
    rename_i n
    cases n; exact hc
    rename_i n
    cases n; exact hd
    rename_i n
    cases n; exact he
    rename_i n
    cases n; exact hf
    exact hg
  rintro ⟨n,l⟩
  cases n; exact .inl p
  rename_i n
  cases n; exact .inr q
  rename_i n
  cases n; exact .inl r
  rename_i n
  cases n; exact .inr s
  rename_i n
  cases n; exact .inl t
  rename_i n
  cases n; exact .inr z
  omega

end
end YarnI3.Label
