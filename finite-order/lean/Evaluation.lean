import SyntaxO
import Comprehension

set_option autoImplicit false
namespace LaverCPS
open InnerInduction
variable {P : Dom}

def pureT (a : ∀ w, El P w → Prop)
    (inv : ∀ w j p, a w ((P w).go j p) ↔ a w p) : Ty P :=
  ⟨0,.inl rfl, fun w p _ => a w p, fun w =>
    ⟨fun p _ j => (inv w j p).mpr, fun _ _ _ _ _ h => h⟩⟩

end LaverCPS

namespace FiniteTypes
open Lev LaverCPS

def layer : Lev → Stage
  | n => numbers
  | pwr i => nextStage (layer i)

def D (i : Lev) : Dom := (layer i).P
def guardT (i : Lev) : Ty (D i) := (layer i).g

def E : Ctx → Dom
  | [] => One
  | k::g => E g ⋄ D k

def legal : (g : Ctx) → Ty (E g)
  | [] => Ty.top One
  | k::g => (legal g).wk (D k) ⊓ₜ (guardT k).sub (snd (E g) (D k))

variable {g h : Ctx} {k : Lev}
def get : {g : Ctx} → {k : Lev} → V g k → Map (E g) (D k)
  | _::g, k, .z => snd (E g) (D k)
  | l::g, _, .s v => (get v).comp (fst (E g) (D l))

theorem get_legal (x : V g k) {w : Frame} {p : El (E g) w} {t : SeqN}
    (a : (legal g).holds w p t) : (guardT k).holds w ((get x).f w p) t := by
  induction x with
  | z => exact a.2
  | s _ ih => exact ih a.1

def nums (w : Frame) (p : El (E g) w) (v : VN g) : Nat := (get v).f w p

theorem num_act (w : Frame) (p : El (E g) w) (j) :
    nums (g := g) w ((E g w).go j p) = nums (g := g) w p :=
  funext fun v => (get v).act w j p

def read : {g : Ctx} → Form g → Signs (E g)
  | g, .ar a => ⟨pureT (P := E g) (fun w p => a (nums (g := g) w p))
      (fun w j p => by rw [num_act]),
    pureT (P := E g) (fun w p => ¬a (nums (g := g) w p)) (fun w j p => by rw [num_act])⟩
  | _, @Form.mem _ k y x => (literals One (layer k)).sub
      (((unitMap _).pair (get y)).pair (get x))
  | _, .neg a => (read a).flip
  | _, .conj a b => (read a).meet (read b)
  | _, .ex i a => (read a).some (guardT i)

theorem read_ren (a : Form g) (ρ : Ren g h) (e : Map (E h) (E g))
    (eq : ∀ {i} (x : V g i) w p, (get (ρ x)).f w p = (get x).f w (e.f w p)) :
    read (a.ren ρ) = (read a).sub e := by
  induction a generalizing h with
  | ar a =>
    simp only [Form.ren,read]
    congr 1 <;> refine Ty.extensional rfl ?_ <;> intro w p t <;>
      simp only [pureT, Ty.sub,nums,eq] <;> rfl
  | mem x i =>
    simp only [Form.ren,read,Signs.sub]
    congr 1 <;> refine Ty.extensional rfl ?_ <;> intro w p t <;>
      simp only [Ty.sub,Map.pair,eq] <;> rfl
  | neg a ih =>
    simp only [Form.ren,read,ih ρ e eq]; rfl
  | conj a b ia ib =>
    simp only [Form.ren,read,ia ρ e eq,ib ρ e eq,Signs.sub_meet]
  | @ex g i a ih =>
    simp only [Form.ren,read]
    rw [ih (lift i ρ) (e.lift (D i))]
    · exact (Signs.sub_some (read a) (guardT i) e).symm
    intro j x w p
    cases x with
    | z => rfl
    | s y => exact eq y w p.1

theorem up_read (a : Form g) (k : Lev) :
    read (a.up k) = (read a).sub (fst (E g) (D k)) :=
  read_ren _ _ _ (fun _ _ _ => rfl)

theorem plug_read (a : Form (k::g)) (v : V g k) :
    read (a.atV v) = (read a).sub ((ident (E g)).pair (get v)) := by
  apply read_ren a (plug v)
  intro _ x _ _
  cases x <;> rfl

def skip (g : Ctx) (k i : Lev) : Map (E (k::i::g)) (E (k::g)) :=
  ((fst (E g) (D i)).lift (D k))
theorem keep_read (a : Form (k::g)) (i : Lev) :
    read (a.ren (keepArg k i)) = (read a).sub (skip g k i) := by
  apply read_ren
  intro _ x _ _
  cases x <;> rfl
end FiniteTypes

namespace FiniteTypes
open LaverCPS Lev

theorem read_good {g : Ctx} (a : Form g) : Signs.Good (legal g) (read a) := by
  induction a with
  | ar a =>
    constructor
    · intro h
      obtain ⟨w,_,Y,p,_,hc,_⟩ := h 0
      exact hc.2.2 hc.2.1
    · intro h
      apply h.clash 2
      intro w hw p t _ _ v
      by_cases b : a (nums w p)
      · exact ⟨_,hw, Ty.close (A := (read (.ar a)).a) v.2.1 b⟩
      · exact ⟨_,hw, Ty.close (A := (read (.ar a)).b) v.2.2 b⟩
  | @mem g i y x =>
    let U := literals LaverCPS.One (layer i)
    let B := LaverCPS.One ⋄ Power (layer i)
    let f : Map (E g) (B ⋄ D i) := ((unitMap (E g)).pair (get y)).pair (get x)
    let cut := (guardT i).sub (snd B (D i)) ⊓ₜ (U.a ⊓ₜ U.b)
    let cases := (guardT i).sub (snd B (D i)) ⊓ₜ (¬ₜ U.a ⊓ₜ ¬ₜ U.b)
    constructor
    · intro h
      apply h.clash (cut.r+2)
      intro w he p t _ hp v
      have hk : cut.bind.holds w ((),(get y).f w p) t := (get_legal y v.1).1
      exact ⟨_,he,Ty.call (E:=cut) (x:=(get x).f w p) hk
        (Nat.lt_of_le_of_lt ((get x).bound w p) hp) ⟨get_legal x v.1,v.2⟩⟩
    · intro h
      apply h.clash (cases.r+2)
      intro w he p t _ hp v
      have hk : cases.bind.holds w ((),(get y).f w p) t := (get_legal y v.1).2
      exact ⟨_,he,Ty.call (E:=cases) (x:=(get x).f w p) hk
        (Nat.lt_of_le_of_lt ((get x).bound w p) hp)
        ⟨get_legal x v.1,unSubK U.a f v.2.1,unSubK U.b f v.2.2⟩⟩
  | neg _ ih => exact ih.flip
  | conj _ _ ha hb => exact ha.meet hb
  | ex _ _ ih => exact ih.some

end FiniteTypes

namespace FiniteTypes
open Lev LaverCPS
variable {g : Ctx} {w : Frame}

def RelAt (w : Frame) (i : Lev) : El (D i) w → El (D i) w → Prop := (layer i).le w

def Related (g : Ctx) (w : Frame) (p q : El (E g) w) :=
  ∀ i (x : V g i), RelAt w i ((get x).f w p) ((get x).f w q)

theorem reflAt (i : Lev) (x : El (D i) w) : RelAt w i x x := (layer i).refl _ _

theorem rel_go {p q : El (E g) w} (h : Related g w p q) (j : w.s.M) :
    Related g w ((E g w).go j p) ((E g w).go j q) := by
  intro i v
  rw [Map.act, Map.act]
  exact (layer i).act w j _ _ (h i v)

theorem rel_ext {p q : El (E g) w} {k} {x y : El (D k) w}
    (hp : Related g w p q) (hx : RelAt w k x y) :
    Related (k::g) w (p,x) (q,y) := by
  intro i a
  cases a with
  | z => exact hx
  | s a => exact hp i a

def Pos {g : Ctx} (A : Ty (E g)) :=
  ∀ w p q t, Related g w p q → A.holds w p t → A.holds w q t

theorem read_pos (a : Form g) : Pos (g := g) (read a).a ∧ Pos (g := g) (read a).b := by
  induction a with
  | @ar g a =>
    have eq {w} {p q} (h : Related g w p q) : nums (g:=g) w p = nums (g:=g) w q :=
      funext fun x => h n x
    constructor <;> intro w p q t h <;>
      simp only [read,pureT,eq h,imp_self]
  | @mem g i y x =>
    have step (w : Frame) (p q : El (E g) w) (t : SeqN) (h : Related g w p q) (b : Bool) :
        ((get y).f w p).val.rd w.s.e b ((get x).f w p) t →
        ((get y).f w q).val.rd w.s.e b ((get x).f w q) t := by
      intro v
      have hy : Below (X:=layer i) (w:=w) ((get y).f w p) ((get y).f w q) := h (pwr i) y
      exact hy w.s.e b _ t (((get y).f w p).property.mono _ _ _ _ _ (h i x) v)
    exact ⟨fun w p q t h => step w p q t h true,fun w p q t h => step w p q t h false⟩
  | neg a ih => exact ⟨ih.2,ih.1⟩
  | conj a b ia ib =>
    constructor
    · intro w p q t h hv j k
      apply hv j
      intro l pair
      have h' := rel_go (rel_go h j) l
      exact k l ⟨ia.1 _ _ _ _ h' pair.1,ib.1 _ _ _ _ h' pair.2⟩
    · intro w p q t h hv j k
      exact hv j ⟨fun l u => k.1 l (ia.2 _ _ _ _ (rel_go (rel_go h j) l) u),
                    fun l u => k.2 l (ib.2 _ _ _ _ (rel_go (rel_go h j) l) u)⟩
  | ex i a ih =>
    constructor
    · intro w p q t h hv j k
      apply hv j
      intro l x hx v
      exact k l x hx ⟨v.1,ih.1 _ _ _ _ (rel_ext (rel_go (rel_go h j) l) (reflAt i x)) v.2⟩
    · intro w p q t h hv j x hx v
      apply hv j x hx
      exact ⟨v.1,fun l b => v.2 l (ih.2 _ _ _ _
        (rel_go (rel_ext (rel_go h j) (reflAt i x)) l) b)⟩
end FiniteTypes
