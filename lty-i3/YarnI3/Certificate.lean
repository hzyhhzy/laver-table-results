import YarnI3.Primitive
import F1PA.Packets
import LTF.HUGE.Natural

/-!
Bounded certificates for a primitive recursive descent step.
A single bound covers every nested evaluation. The graph of a loop
is a concrete finite set of pairs in the PA coding used by F1Segments.
In particular, testing a certificate does not invoke PR.eval.
-/
namespace YarnI3
open LTF.HUGE.Finite
open LTF.A.Model (mark pair pair_inj fst_lt_pair snd_lt_pair)

theorem mark_lt {b i y : Nat} (k : mark b i y) : y < b :=
  Nat.lt_trans (snd_lt_pair i y) (F1PA.Reading.Packet.below k)

theorem graph_code (f : Nat → Nat) (k : Nat) :
    ∃ b : Nat, ∀ i y, mark b i y ↔ i ≤ k ∧ y = f i := by
  induction k with
  | zero =>
    obtain ⟨b,h⟩ := F1PA.Reading.Packet.singleton (pair 0 (f 0))
    refine ⟨b,fun i y => ?_⟩
    rw [mark,h]
    constructor
    · intro v
      obtain ⟨rfl,rfl⟩ := pair_inj v
      exact ⟨Nat.le_refl _,rfl⟩
    rintro ⟨l,rfl⟩
    rw [show i = 0 by omega]
  | succ k ih =>
    obtain ⟨b,h⟩ := ih
    obtain ⟨q,u⟩ := F1PA.Reading.Packet.singleton (pair (k+1) (f (k+1)))
    obtain ⟨g,t⟩ := F1PA.Reading.Packet.union b q
    refine ⟨g,fun i y => ?_⟩
    rw [mark,t,u]
    constructor
    · rintro (v|v)
      · obtain ⟨l,rfl⟩ := (h _ _).mp v
        exact ⟨Nat.le.step l,rfl⟩
      obtain ⟨rfl,rfl⟩ := pair_inj v
      exact ⟨Nat.le_refl _,rfl⟩
    rintro ⟨l,rfl⟩
    rcases Nat.eq_or_lt_of_le l with rfl|l
    · exact Or.inr rfl
    exact Or.inl ((h _ _).mpr ⟨Nat.le_of_lt_succ l,rfl⟩)

theorem simultaneous {P : Nat → Nat → Prop}
    (all : ∀ i, ∃ b, P i b) (inc : ∀ i {x y}, x ≤ y → P i x → P i y) (k : Nat) :
    ∃ b, ∀ i, i < k → P i b := by
  induction k with
  | zero => exact ⟨0,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ k ih =>
    obtain ⟨m,u⟩ := ih
    obtain ⟨n,v⟩ := all k
    refine ⟨max m n,fun i l => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|l
    · exact inc _ (Nat.le_max_right _ _) v
    exact inc _ (Nat.le_max_left _ _) (u _ l)

namespace PR
variable {n : Nat}

def Test {M : Type} [LTF.A.Model.Ops M] (Le : M → M → Prop) :
    {n : Nat} → PR n → (Fin n → M) → M → M → Prop
  | _, .zero, _, y, _ => y = LTF.A.Model.num 0
  | _, .arg i, x, y, _ => y = x i
  | _, .succ p, x, y, b => ∃ z, Le z b ∧ y = LTF.A.Model.S z ∧ p.Test Le x z b
  | _, .loop p q r, x, y, b =>
    ∃ k, Le k b ∧ ∃ z, Le z b ∧ ∃ g, Le g b ∧ p.Test Le x k b ∧ q.Test Le x z b ∧
      mark g (LTF.A.Model.num 0) z ∧
      (∀ i, Le i k → ∃ u, LTF.A.Model.lt u g ∧ mark g i u) ∧
      (∀ i, Le i k → ∀ u v, LTF.A.Model.lt u g → LTF.A.Model.lt v g →
        mark g i u → mark g i v → u = v) ∧
      (∀ i, LTF.A.Model.lt i k → ∀ u, LTF.A.Model.lt u g → mark g i u →
        ∃ v, LTF.A.Model.lt v g ∧ mark g (LTF.A.Model.S i) v ∧ r.Test Le (cons i (cons u x)) v b) ∧
      (∀ v, LTF.A.Model.lt v g → mark g k v → y = v)

abbrev Checks (p : PR n) := p.Test (M := Nat) (· ≤ ·)

theorem Checks.raise {p : PR n} {x z b B} (a : p.Checks x z b) (l : b ≤ B) :
    p.Checks x z B := by
  induction p generalizing z with
  | zero | arg => exact a
  | succ p ih =>
    obtain ⟨u,v,w,s⟩ := a
    exact ⟨u,Nat.le_trans v l,w,ih s⟩
  | loop p q r hp hq hr =>
    obtain ⟨k,hk,z,hz,g,hg,u,v,ini,all,uniq,step,last⟩ := a
    refine ⟨k,Nat.le_trans hk l,z,Nat.le_trans hz l,g,Nat.le_trans hg l,hp u,hq v,ini,all,uniq,?_,last⟩
    intro i li a m e
    obtain ⟨j,w,f,d⟩ := step i li a m e
    exact ⟨j,w,f,hr d⟩

theorem Checks.correct {p : PR n} {x y b} (a : p.Checks x y b) : y = p.eval x := by
  induction p generalizing y with
  | zero | arg => exact a
  | succ p ih =>
    obtain ⟨z,_,rfl,h⟩ := a
    rw [eval,ih h]
    rfl
  | loop p q r hp hq hr =>
    obtain ⟨k,_,z,_,g,_,u,v,ini,_,_,step,last⟩ := a
    let f : Nat → Nat := Nat.rec (motive := fun _ => Nat) z
      (fun i w => r.eval (cons i (cons w x)))
    have run i (l : i ≤ k) : mark g i (f i) := by
      induction i with
      | zero => exact ini
      | succ i ih =>
        have e := ih (by omega)
        obtain ⟨j,_,m,t⟩ := step i l _ (mark_lt e) e
        rw [hr t] at m
        exact m
    have m := run k (Nat.le_refl _)
    rw [last _ (mark_lt m) m,eval,← hp u,← hq v]

theorem has_check (p : PR n) (x : Fin n → Nat) : ∃ b, p.Checks x (p.eval x) b := by
  induction p with
  | zero | arg => exact ⟨0,rfl⟩
  | succ p ih =>
    obtain ⟨b,h⟩ := ih x
    exact ⟨max b (p.eval x),p.eval x,Nat.le_max_right _ _,rfl,h.raise (Nat.le_max_left _ _)⟩
  | loop p q r hp hq hr =>
    let k := p.eval x
    let z := q.eval x
    let f : Nat → Nat := Nat.rec (motive := fun _ => Nat) z
      (fun i w => r.eval (cons i (cons w x)))
    obtain ⟨a,u⟩ := hp x
    obtain ⟨b,v⟩ := hq x
    obtain ⟨g,e⟩ := graph_code f k
    obtain ⟨d,s⟩ := simultaneous (P := fun i b =>
      r.Checks (cons i (cons (f i) x)) (f (i+1)) b)
      (fun i => hr (cons i (cons (f i) x))) (fun _ {_ _} l h => h.raise l) k
    let B := a + b + k + z + g + d
    refine ⟨B,k,by omega,z,by omega,g,by omega,u.raise (by omega),v.raise (by omega),
      (e _ _).mpr ⟨Nat.zero_le _,rfl⟩,?_,?_,?_,?_⟩
    · intro i l
      have t := (e i (f i)).mpr ⟨l,rfl⟩
      exact ⟨_,mark_lt t,t⟩
    · intro i _ j z _ _ a b
      exact ((e _ _).mp a).2.trans ((e _ _).mp b).2.symm
    · intro i l w _ m
      obtain ⟨_,rfl⟩ := (e _ _).mp m
      have p := (e (i+1) _).mpr ⟨l,rfl⟩
      exact ⟨_,mark_lt p,p,(s i l).raise (by omega)⟩
    intro j _ m
    exact ((e _ _).mp m).2.symm

end PR

namespace Presentation
variable (D : Presentation)
noncomputable section

def pack (x y b : Nat) := pair x (pair y b)

theorem pack_lt (x y b) : x < pack x y b ∧ y < pack x y b ∧ b < pack x y b :=
  ⟨fst_lt_pair x (pair y b),Nat.lt_trans (fst_lt_pair y b) (snd_lt_pair x (pair y b)),
   Nat.lt_trans (snd_lt_pair y b) (snd_lt_pair x (pair y b))⟩

def Fields (w x y : Nat) :=
  x < w ∧ y < w ∧ ∃ b, b < w ∧ w = pack x y b

def Match (w : Nat) :=
  ∃ x, x < w ∧ ∃ y, y < w ∧ ∃ b, b < w ∧ w = pack x y b ∧
    D.domain.Checks (cons x Fin.elim0) 0 b ∧
    D.domain.Checks (cons y Fin.elim0) 0 b ∧
    D.compare.Checks (cons y (cons x Fin.elim0)) 0 b

def Link (w v : Nat) :=
  ∃ x, x < w ∧ ∃ y, y < w ∧ ∃ z, z < v ∧ Fields w x y ∧ Fields v y z

theorem fields_pack (x y b) : Fields (pack x y b) x y :=
  let p := pack_lt x y b
  ⟨p.1,p.2.1,b,p.2.2,rfl⟩

theorem fields_unique {w x y u v} (h : Fields w x y) (g : Fields w u v) : x = u ∧ y = v := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  obtain ⟨_,_,_,_,e⟩ := g
  exact ⟨(pair_inj e).1,(pair_inj (pair_inj e).2).1⟩

theorem link_iff {w v x y z t} (a : Fields w x y) (b : Fields v z t) :
    Link w v ↔ y = z := by
  constructor
  · rintro ⟨_,_,_,_,_,_,h,k⟩
    exact (fields_unique a h).2.trans (fields_unique k b).1
  rintro rfl
  exact ⟨_,a.1,_,a.2.1,_,b.2.1,a,b⟩

theorem match_correct {w x y} (p : D.Match w) (h : Fields w x y) :
    D.member x ∧ D.member y ∧ D.before y x := by
  obtain ⟨u,l,v,k,b,m,e,a,c,d⟩ := p
  obtain ⟨rfl,rfl⟩ := fields_unique h ⟨l,k,b,m,e⟩
  exact ⟨a.correct.symm,c.correct.symm,d.correct.symm⟩

def bound {n} (p : PR n) (x : Fin n → Nat) : Nat := Classical.choose (p.has_check x)

def cutoff (x y : Nat) :=
  bound D.domain (cons x Fin.elim0) + bound D.domain (cons y Fin.elim0) +
    bound D.compare (cons y (cons x Fin.elim0))

def need (_ : Nat) (x y : D.Elem) := pack x.val y.val (D.cutoff x.val y.val)

theorem need_ok (i : Nat) (x y : D.Elem) :
    Fields (D.need i x y) x.val y.val ∧ (D.Match (D.need i x y) ↔ D.lt y x) := by
  have z : Fields (D.need i x y) x.val y.val := fields_pack ..
  refine ⟨z,fun a => (D.match_correct a z).2.2,fun a => ?_⟩
  let b := D.cutoff x.val y.val
  have h {n} (p : PR n) (v : Fin n → Nat) (e : p.eval v = 0) (l : bound p v ≤ b) :
      p.Checks v 0 b := by
    rw [← e]
    exact (Classical.choose_spec (p.has_check v)).raise l
  exact ⟨_,z.1,_,z.2.1,b,(pack_lt _ _ _).2.2,rfl,
    h _ _ x.property (by unfold b cutoff; omega),
    h _ _ y.property (by unfold b cutoff; omega),
    h _ _ a (by unfold b cutoff; omega)⟩

theorem need_link (i : Nat) (x y z : D.Elem) :
    Link (D.need i x y) (D.need (i+1) y z) :=
  (link_iff (D.need_ok i x y).1 (D.need_ok (i+1) y z).1).mpr rfl

end
end Presentation
end YarnI3
