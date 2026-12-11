import Syntax3
import Signed

set_option autoImplicit false
namespace LaverCPS
open InnerInduction
variable {P X Y : Dom}

theorem Ty.extensional {a b : Ty P} (hr : a.r = b.r)
    (he : ∀ w p t, a.holds w p t ↔ b.holds w p t) : a = b := by
  have eq : a.holds = b.holds := funext fun w => funext fun p => funext fun t => propext (he w p t)
  cases a; cases b
  simp only at hr eq
  cases hr; cases eq; rfl

theorem Ty.sub_neg (a : Ty X) (f : Map P X) : (¬ₜ a).sub f = ¬ₜ (a.sub f) := by
  refine Ty.extensional rfl ?_
  intro w p t
  simp only [Ty.sub,Ty.neg,RejectAt,Map.act]

def Map.lift (f : Map P X) (Y : Dom) : Map (P ⋄ Y) (X ⋄ Y) :=
  (f.comp (fst P Y)).pair (snd P Y)

theorem Ty.sub_bind (a : Ty (X ⋄ Y)) (f : Map P X) :
    a.bind.sub f = (a.sub (f.lift Y)).bind := by
  refine Ty.extensional rfl ?_
  intro w p t
  simp only [Ty.sub,Ty.bind,Map.lift,Map.pair,Map.comp,fst,snd,Map.act]

theorem Signs.sub_meet (a b : Signs X) (f : Map P X) :
    (a.meet b).sub f = (a.sub f).meet (b.sub f) := by
  simp only [Signs.meet, Signs.sub, Ty.sub_neg]
  have eq (a b : Ty X) : (a ⊓ₜ b).sub f = a.sub f ⊓ₜ b.sub f := rfl
  rw [eq,eq,Ty.sub_neg,Ty.sub_neg]

theorem Signs.sub_some (a : Signs (X ⋄ Y)) (g : Ty Y) (f : Map P X) :
    (a.some g).sub f = (a.sub (f.lift Y)).some g := by
  simp only [Signs.some,Signs.sub,Ty.sub_neg,Ty.sub_bind]
  have eq (a b : Ty (X ⋄ Y)) : (a ⊓ₜ b).sub (f.lift Y) =
      a.sub (f.lift Y) ⊓ₜ b.sub (f.lift Y) := rfl
  rw [eq,eq,Ty.sub_neg]
  rfl

def pureT (a : ∀ w, El P w → Prop)
    (inv : ∀ w j p, a w ((P w).go j p) ↔ a w p) : Ty P :=
  ⟨0,.inl rfl, fun w p _ => a w p, fun w =>
    ⟨fun p _ j => (inv w j p).mpr, fun _ _ _ _ _ h => h⟩⟩

def setLit (P : Dom) (b : Bool) : Ty (P ⋄ S ⋄ N) where
  r := 0
  ok := .inl rfl
  holds w p t := p.1.2.val.rd w.s.e b p.2 (t 0)
  reg w := by
    constructor
    · intro p t j h
      have a := p.1.2.property.push _ j _ _ _ h
      change p.1.2.val.rd (w.s.mul w.s.e j) b p.2 (w.s.pt j (t 0))
      rw [w.s.e_mul]; rw [w.s.mul_e] at a; exact a
    · exact fun p _ _ _ h a => p.1.2.property.up _ _ _ _ _ a h

def famLit (P : Dom) (b : Bool) : Ty (P ⋄ F ⋄ S) where
  r := 0
  ok := .inl rfl
  holds w p t := p.1.2.val.rd w.s.e b p.2 (t 0)
  reg w := by
    constructor
    · intro p t j h
      have a := p.1.2.property.push _ j _ _ _ h
      change p.1.2.val.rd (w.s.mul w.s.e j) b (move j p.2) (w.s.pt j (t 0))
      rw [w.s.e_mul]; rw [w.s.mul_e] at a; exact a
    · exact fun p _ _ _ h a => p.1.2.property.up _ _ _ _ _ a h

def setPair (P : Dom) : Signs (P ⋄ S ⋄ N) := ⟨setLit P true,setLit P false⟩
def famPair (P : Dom) : Signs (P ⋄ F ⋄ S) := ⟨famLit P true,famLit P false⟩
def unitMap (P : Dom) : Map P One :=
  ⟨fun _ _ => (),fun _ _ _ => rfl,fun _ _ => Nat.zero_le _⟩
def numG : Ty N := Ty.top N
def setG : Ty S := ((setPair One).cert numG).sub ((unitMap S).pair (ident S))
def famG : Ty F := ((famPair One).cert setG).sub ((unitMap F).pair (ident F))

end LaverCPS

namespace Third
open Sort3 LaverCPS

def D : Sort3 → Dom
  | n => N
  | r => S
  | f => F

def guardT : (k : Sort3) → Ty (D k)
  | n => numG
  | r => setG
  | f => famG

def E : Ctx → Dom
  | [] => One
  | k::g => E g ⋄ D k

def legal : (g : Ctx) → Ty (E g)
  | [] => Ty.top One
  | k::g => (legal g).wk (D k) ⊓ₜ (guardT k).sub (snd (E g) (D k))

variable {g h : Ctx} {k : Sort3}
def get : {g : Ctx} → {k : Sort3} → V g k → Map (E g) (D k)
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
  | _, .mem x i => (setPair One).sub (((unitMap _).pair (get x)).pair (get i))
  | _, .has y x => (famPair One).sub (((unitMap _).pair (get y)).pair (get x))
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
  | has y x =>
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

theorem up_read (a : Form g) (k : Sort3) :
    read (a.up k) = (read a).sub (fst (E g) (D k)) :=
  read_ren _ _ _ (fun _ _ _ => rfl)

theorem plug_read (a : Form (k::g)) (v : V g k) :
    read (a.atV v) = (read a).sub ((ident (E g)).pair (get v)) := by
  apply read_ren a (plug v)
  intro _ x _ _
  cases x <;> rfl

def skip (g : Ctx) (k i : Sort3) : Map (E (k::i::g)) (E (k::g)) :=
  ((fst (E g) (D i)).lift (D k))
theorem keep_read (a : Form (k::g)) (i : Sort3) :
    read (a.ren (keepArg k i)) = (read a).sub (skip g k i) := by
  apply read_ren
  intro _ x _ _
  cases x <;> rfl
end Third

namespace Third
open LaverCPS Sort3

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
  | @mem g x i =>
    constructor
    · intro h
      exact h.callK (E := numG.sub (snd (E g) N) ⊓ₜ
        ((setPair LaverCPS.One).a.sub (((unitMap (E g)).pair (get x)).lift N) ⊓ₜ
         (setPair LaverCPS.One).b.sub (((unitMap (E g)).pair (get x)).lift N))) (get i)
        fun _ _ _ v => by
          have a := (get_legal x v.1).1
          refine ⟨?_, trivial,v.2⟩
          intro j y hy hh
          have l := a j y hy
          apply l
          change True ∧ _ at hh
          change True ∧ _
          simp only [Ty.both,Ty.sub,Map.lift,Map.pair,Map.comp,fst,snd,Map.act,
            setPair,setLit,unitMap] at hh
          exact hh
    · intro h
      apply h.clash 4
      intro w he p t _ hp v
      have b := (get_legal x v.1).2
      have hi := Nat.lt_of_le_of_lt ((get i).bound w p) hp
      let y := (get i).f w p
      have hk := b w.s.e y
      simp only [System.pt_e, eqOn, Space.unit] at hk
      refine ⟨4,he,hk hi ⟨trivial,?_,?_⟩⟩
      · intro j ht; apply v.2.1 j
        simp only [read, Signs.sub,Ty.sub,Map.pair,Map.act]
        exact ht
      · intro j ht; apply v.2.2 j
        simp only [read, Signs.sub,Ty.sub,Map.pair,Map.act]
        exact ht
  | @has g y x =>
    constructor
    · intro h
      apply h.clash 6
      intro w he p t _ hp v
      have hk := (get_legal y v.1).1 w.s.e ((get x).f w p)
      simp only [System.pt_e, eqOn, Space.unit] at hk
      exact ⟨6,he,hk (Nat.lt_of_le_of_lt ((get x).bound w p) hp) ⟨get_legal x v.1,v.2⟩⟩
    · intro h
      apply h.clash 6
      intro w he p t _ hp v
      have hk := (get_legal y v.1).2 w.s.e ((get x).f w p)
      simp only [System.pt_e, eqOn, Space.unit] at hk
      refine ⟨6,he,hk (Nat.lt_of_le_of_lt ((get x).bound w p) hp) ⟨get_legal x v.1,?_,?_⟩⟩
      · intro j ht; apply v.2.1 j
        simp only [read, Signs.sub,Ty.sub,Map.pair,Map.act]; exact ht
      · intro j ht; apply v.2.2 j
        simp only [read, Signs.sub,Ty.sub,Map.pair,Map.act]; exact ht
  | neg _ ih => exact ih.flip
  | conj _ _ ha hb => exact ha.meet hb
  | ex _ _ ih => exact ih.some

end Third

namespace Third
open Sort3 LaverCPS
variable {g : Ctx} {w : Frame}

def RelAt (w : Frame) : (i : Sort3) → El (D i) w → El (D i) w → Prop
  | n => Eq
  | r => Below
  | f => Eq

def Related (g : Ctx) (w : Frame) (p q : El (E g) w) :=
  ∀ i (x : V g i), RelAt w i ((get x).f w p) ((get x).f w q)

theorem reflAt (i : Sort3) (x : El (D i) w) : RelAt w i x x := by
  cases i
  · rfl
  · exact fun _ _ _ _ h => h
  · rfl

theorem rel_go {p q : El (E g) w} (h : Related g w p q) (j : w.s.M) :
    Related g w ((E g w).go j p) ((E g w).go j q) := by
  intro i v
  rw [Map.act, Map.act]
  cases i
  · exact h n v
  · exact below_move _ _ _ (h r v)
  · exact congrArg (famMove j) (h f v)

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
  | mem x i =>
    constructor <;> intro w p q t h ht <;>
      simp only [read,Signs.sub,Ty.sub,setPair,setLit,Map.pair] at ht ⊢ <;>
      rw [← show (get i).f w p = (get i).f w q from h n i] <;>
      exact h r x _ _ _ _ ht
  | has y x =>
    constructor <;> intro w p q t h ht <;>
      simp only [read,Signs.sub,Ty.sub,famPair,famLit,Map.pair] at ht ⊢ <;>
      rw [← show (get y).f w p = (get y).f w q from h f y] <;>
      exact ((get y).f w p).property.mono _ _ _ _ _ (h r x) ht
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
end Third
