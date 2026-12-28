import F1PA.TermReading
import LTF.A.Coherent
import LTF.A.Table
/-! A two-sided invariant for arbitrary coded bounded matrices. Closed
tables give existence at a common cutoff. Accurate tables witness the
converse even when acceptance used a different, smaller cutoff. -/
namespace F1PA.Reading.Matrix
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.A.Model.Sequence (Prov tag)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u v w p r s B : M}

def Marked (c a B : M) (P : Prop) :=
  lt c B ∧ lt a B ∧ ∀ s u, Closed B s u → Value s u c a P

def Verdict (c a : M) (P : Prop) := Large (fun B => Marked c a B P) ∧
  ∀ B s u, lt c B → lt a B → Accurate B B s u → mark s c a → (mark u c a ↔ P)

namespace Verdict
variable {P Q : Prop} [IsPA M]

theorem exact (d : Verdict c a P) : Holds c a ↔ P := by
  constructor
  · rintro ⟨B,e,h,k⟩
    obtain ⟨s,u,x,y,t⟩ := has_table B
    obtain ⟨v,w⟩ := k s x u y t.closed
    exact (d.2 B s u e h t v).mp w
  intro r
  obtain ⟨l,k⟩ := d.1
  obtain ⟨e,h,g⟩ := k _ (lt_succ_self l)
  exact ⟨_,e,h,fun s _ u _ t => ⟨(g _ _ t).1,(g _ _ t).2.mpr r⟩⟩

omit [IsPA M] in
theorem change (d : Verdict c a P) (e : P ↔ Q) : Verdict c a Q := propext e ▸ d

theorem bottom (a : M) : Verdict (node 10 (num 0) (num 0)) a False := by
  constructor
  · apply ((Large.bound (node 10 (num 0) (num 0))).both (Large.bound a)).map
    rintro B ⟨d,h⟩
    exact ⟨d,h,fun _ _ t => (t _ h).1 d⟩
  intro B s u b h t _
  exact (t _ _ b b h).2.trans entry_bot

theorem eq (h : Term x a v) (g : Term y a w) : Verdict (node 6 x y) a (v = w) := by
  constructor
  · apply (((h.both g).both (Large.bound (node 6 x y))).both (Large.bound a)).map
    rintro B ⟨⟨⟨p,q⟩,d⟩,e⟩
    exact ⟨d,e,fun _ _ t => ((t _ e).2 _ p.1 _ q.1).1 v w p q |>.1 d⟩
  intro B s u b e t m
  obtain ⟨r,l⟩ := t _ _ b b e
  obtain ⟨i,j,p,q,_⟩ := entry_eq.mp (r.mp m)
  rw [h.unique p,g.unique q]
  exact (((t.closed _ e).2 _ p.1 _ q.1).1 i j p q).1 b |>.2

theorem less (h : Term x a v) (g : Term y a w) : Verdict (node 7 x y) a (lt v w) := by
  constructor
  · apply (((h.both g).both (Large.bound (node 7 x y))).both (Large.bound a)).map
    rintro B ⟨⟨⟨p,q⟩,d⟩,e⟩
    exact ⟨d,e,fun _ _ t => ((t _ e).2 _ p.1 _ q.1).1 v w p q |>.2 d⟩
  intro B s u b e t m
  obtain ⟨r,_⟩ := t _ _ b b e
  obtain ⟨i,j,p,q,_⟩ := entry_lt.mp (r.mp m)
  rw [h.unique p,g.unique q]
  exact (((t.closed _ e).2 _ p.1 _ q.1).1 i j p q).2 b |>.2

theorem impl (h : Verdict x a P) (g : Verdict y a Q) :
    Verdict (node 8 x y) a (P → Q) := by
  constructor
  · apply ((h.1.both g.1).both (Large.bound (node 8 x y))).map
    rintro B ⟨⟨⟨v,z,p⟩,w,_,q⟩,d⟩
    refine ⟨d,z,fun s u t => ?_⟩
    have l := p s u t
    have r := q s u t
    have k := (((t _ z).2 _ v _ w).2.1 l.1 r.1).1 d
    exact ⟨k.1,k.2.trans (imp_congr l.2 r.2)⟩
  intro B s u d z t m
  obtain ⟨r,_⟩ := t _ _ d d z
  obtain ⟨l,k,_⟩ := entry_imp.mp (r.mp m)
  have v := lt_trans (node_left ..) d
  have w := lt_trans (node_right ..) d
  exact ((((t.closed _ z).2 _ v _ w).2.1 l k).1 d).2.trans
    (imp_congr (h.2 _ _ _ v z t l) (g.2 _ _ _ w z t k))

theorem conj (h : Verdict x a P) (g : Verdict y a Q) :
    Verdict (node 9 x y) a (P ∧ Q) := by
  constructor
  · apply ((h.1.both g.1).both (Large.bound (node 9 x y))).map
    rintro B ⟨⟨⟨v,z,p⟩,w,_,q⟩,d⟩
    refine ⟨d,z,fun s u t => ?_⟩
    have l := p s u t
    have r := q s u t
    have k := (((t _ z).2 _ v _ w).2.1 l.1 r.1).2 d
    exact ⟨k.1,k.2.trans (and_congr l.2 r.2)⟩
  intro B s u d z t m
  obtain ⟨r,_⟩ := t _ _ d d z
  obtain ⟨l,k,_⟩ := entry_conj.mp (r.mp m)
  have v := lt_trans (node_left ..) d
  have w := lt_trans (node_right ..) d
  exact ((((t.closed _ z).2 _ v _ w).2.1 l k).2 d).2.trans
    (and_congr (h.2 _ _ _ v z t l) (g.2 _ _ _ w z t k))

end Verdict

end
end F1PA.Reading.Matrix

