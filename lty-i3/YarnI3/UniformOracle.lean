import YarnI3.UniversalPacket

/-! A single internally represented stream would contradict its own
proofs. A common tag is enforced directly for every pair of records,
so no external induction on an arbitrary nonstandard index is needed. -/
namespace YarnI3.Universal
open F1PA.Sets
open scoped F1PA.Sets.World
open F1PA.Reading
open LTF.A.Model (Ops IsPA num S pair)
open LTF.HUGE.Rows (plain TheoremAt)
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 9000
variable {M X : Type} [Ops M]

def Same (w v : M) := ∃ q x y a b, Fields w q x y ∧ Fields v q a b

structure Checks (P : LTF.B.Fm) (R : M → M → Prop) : Prop where
  total : ∀ i, ∃ w, R i w
  single : ∀ i w v, R i w → R i v → w = v
  ok : ∀ i w, R i w → Matches P w
  same : ∀ i j w v, R i w → R j v → Same w v
  link : ∀ i w v, R i w → R (S i) v → Link w v

abbrev Good (R : M → M → Prop) := Checks head R

theorem Fields.toHead {w q x y : M} (h : Fields w q x y) : Packet.Head w x := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨q,pair y b,rfl⟩

theorem Checks.extract [IsPA M] {P : LTF.B.Fm} {R : M → M → Prop} (g : Checks P R) :
    ∃ q, ∃ f : M → M, TheoremAt plain (denyFrom P q) ∧
      (∀ i x, (∃ w, R i w ∧ Packet.Head w x) ↔ x = f i) ∧
      ∀ i, Confirm q (f i) (f (S i)) := by
  obtain ⟨v,hv⟩ := g.total (num 0)
  obtain ⟨q,x,y,b,e,h⟩ := g.ok _ _ hv
  have fv : Fields v q x y := ⟨_,e⟩
  have avail (i : M) : ∃ x, ∃ w, R i w ∧ Packet.Head w x := by
    obtain ⟨w,a⟩ := g.total i
    obtain ⟨q,x,y,b,k,_⟩ := g.ok _ _ a
    exact ⟨x,w,a,Fields.toHead (q := q) (y := y) ⟨_,k⟩⟩
  let f := fun i => Classical.choose (avail i)
  have spec (i) : ∃ w, R i w ∧ Packet.Head w (f i) := Classical.choose_spec (avail i)
  have first (i x) : (∃ w, R i w ∧ Packet.Head w x) ↔ x = f i := by
    constructor
    · rintro ⟨w,p,a,u⟩
      obtain ⟨t,r,b,v⟩ := spec i
      rw [g.single _ _ _ p r] at u
      exact (Packet.b_unique u v).1
    rintro rfl
    exact spec i
  refine ⟨q,f,h.read.1,first,?_⟩
  intro i
  obtain ⟨w,a⟩ := g.total i
  obtain ⟨r,m,n,c,eq,t⟩ := g.ok _ _ a
  have fw : Fields w r m n := ⟨_,eq⟩
  obtain ⟨_,_,_,_,_,sv,sw⟩ := g.same _ _ _ _ hv a
  have er := (unique_fields fv sv).1.trans (unique_fields sw fw).1
  obtain ⟨u,d⟩ := g.total (S i)
  obtain ⟨_,_,_,_,lw,lu⟩ := g.link _ _ _ a d
  have ex := (first i m).mp ⟨w,a,fw.toHead⟩
  have ey := (unique_fields fw lw).2.2.trans ((first _ _).mp ⟨u,d,lu.toHead⟩)
  rw [er,← ex,← ey]
  exact t.read.2

/-- The relation in the interpreted structure must actually be the
given membership relation, with the same copies of all its naturals. -/
structure Reader (A : World X) where
  V : Interpretation A.NatIn X
  mem : V.mem = A.rel
  name : ∀ i, V.name i = i.val
  start : ∃ s, V.good s
  zf : V.ZFData .seg
  ind : TapeInduction V

variable (A : World X)

theorem impossible (reader : Reader A) (ac : ChoiceIn A.rel) (large : I3 A.rel)
    {R : A.NatIn → A.NatIn → Prop} (rep : Inner.Represented A R) (g : Good R) : False := by
  letI : IsPA A.NatIn := A.pa
  obtain ⟨q,f,denyQ,e,t⟩ := g.extract
  obtain ⟨F,maps,hit⟩ := Inner.project A rep Packet.head_def f e
  obtain ⟨s,gs⟩ := reader.start
  let V := reader.V
  let a := put (put s (num 2) A.w) (num 3) F
  have ga : V.good a := V.update (V.update gs _ _) _ _
  have h : Head V.mem (restrict a) := by
    rw [show V.mem = A.rel from reader.mem]
    simp only [a,restrict_put]
    exact ⟨ac,large,A.W,maps⟩
  apply denial V ga (theorem_sound V reader.zf reader.ind denyQ) h
  intro i j x y u guardH
  have gi := V.update ga (num 4) i
  have gj := V.update gi (num 5) j
  have gx := V.update gj (num 0) x
  have gy := V.update gx (num 1) y
  rw [show V.mem = A.rel from reader.mem] at guardH
  simp only [u,a,restrict_put] at guardH
  have hg : A.rel i A.w ∧ Succ A.rel i j ∧ At A.rel F i x ∧ At A.rel F j y := guardH
  let k : A.NatIn := ⟨i,hg.1⟩
  have eqj : j = (S k).val := hg.2.1.unique A.U (Inner.next A k)
  have eqx : x = (f k).val := maps.1.unique hg.2.2.1 (hit k)
  have eqy : y = (f (S k)).val := maps.1.unique hg.2.2.2 (eqj.symm ▸ hit (S k))
  apply confirm_sound V reader.zf reader.ind (t k) gy
  · rw [away _ _ (show (num 0 : A.NatIn) ≠ num 1 by simp [LTF.A.Model.num_inj]),here]
    exact eqx.trans (reader.name _).symm
  rw [here]
  exact eqy.trans (reader.name _).symm

end
end YarnI3.Universal
