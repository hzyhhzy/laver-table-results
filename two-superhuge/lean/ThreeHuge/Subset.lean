import ThreeHuge.Jump
import ThreeHuge.Stretch

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

/-!
Relativize the root tests to a selection of coordinates and trees. No
closure under arbitrary sequences is assumed of a set of selected objects.
-/
open Set

def pieces (P : Set (Tree O)) (t : O) := P ∩ X t

structure Selected (I : Set O) (P : Set (Tree O)) : Prop where
  good : ∀ a ∈ P, Good a
  one : E ∈ P
  top : ⊤ ∈ I
  dom : ∀ a ∈ P, a.dom ∈ I
  crit : ∀ a ∈ P, a.crit ∈ I
  act : ∀ a ∈ P, ∀ i ∈ I, a.act i ∈ I
  op : ∀ a ∈ P, ∀ b ∈ P, a.op b ∈ P
  cut : ∀ a ∈ P, ∀ z ∈ I, cut z a ∈ P
  cross : ∀ a ∈ P, ∀ z ∈ I, a.crit < z → z ≤ a.dom → ∃ i ∈ I, i < z ∧ z ≤ a.act i
  separate : ∀ a ∈ P, ∀ b ∈ P, a ≠ E → b ≠ E → a.dom = b.dom → a.crit = b.crit →
    (∀ i ∈ I, a.act i = b.act i) → (∀ x ∈ pieces P a.dom, a.op x = b.op x) → a = b

/-- Candidate data restricted to the selected objects. -/
structure Local (I : Set O) (P : Set (Tree O)) (t : O) (p : Face O)
    (g : Tree O → Tree O) (r : O → Tree O) : Prop where
  height : t ∈ I
  dom : p.d ∈ I
  critIn : p.c ∈ I
  maps : ∀ i ∈ I, p.f i ∈ I
  cd : p.c ≤ p.d
  dt : p.d < t
  into : ∀ i ∈ I, i < p.d → p.f i < t
  stop : ∀ i ∈ I, p.d ≤ i → p.f i = ⊤
  fixed : ∀ i ∈ I, i < p.c → p.f i = i
  mono : ∀ i ∈ I, ∀ j ∈ I, i < j → j < p.d → p.f i < p.f j
  crosses : ∀ z ∈ I, p.c < z → z ≤ p.d → ∃ i ∈ I, i < z ∧ z ≤ p.f i
  child : ∀ b ∈ pieces P p.d, g b ∈ pieces P t
  cuts : ∀ z ∈ I, z < t → r z ∈ pieces P z
  rigid : p.c = p.d → ∀ b ∈ pieces P p.d, g b = b
  unit : g E = E
  hom : ∀ b ∈ pieces P p.d, ∀ c ∈ pieces P p.d, g (b.op c) = (g b).op (g c)
  crit : ∀ b ∈ pieces P p.d, (g b).crit = p.f b.crit
  action : ∀ b ∈ pieces P p.d, ∀ i ∈ I, i < p.d → (g b).act (p.f i) = p.f (b.act i)
  off : ∀ z ∈ I, z < t → z ≤ p.c → r z = E
  on : ∀ z ∈ I, z < t → p.c < z → r z ≠ E
  cutCrit : ∀ z ∈ I, z < t → p.c < z → (r z).crit = p.c
  cutDom : ∀ z ∈ I, z < t → p.c < z → ∀ i ∈ I, i < (r z).dom ↔ i < p.d ∧ p.f i < z
  cutAct : ∀ z ∈ I, z < t → p.c < z → ∀ i ∈ I, i < (r z).dom → (r z).act i = p.f i
  coh : ∀ z ∈ I, z < t → ∀ y ∈ I, y < z → cut y (r z) = r y
  proj : ∀ z ∈ I, z < t → ∀ b ∈ pieces P p.d, cut z (g b) = (r z).op (cut z b)

/-- The empirical data of an actual root on this selection. -/
structure Seen (I : Set O) (P : Set (Tree O)) (t : O) (p : Face O)
    (g : Tree O → Tree O) (r : O → Tree O) (a : Tree O) : Prop where
  mem : a ∈ pieces P t
  ne : a ≠ E
  dom : a.dom = p.d
  crit : a.crit = p.c
  act : ∀ i ∈ I, a.act i = p.f i
  app : ∀ b ∈ pieces P p.d, a.op b = g b
  proj : ∀ z ∈ I, z < t → cut z a = r z

def Filled (I : Set O) (P : Set (Tree O)) : Prop :=
  ∀ t p g r, Local I P t p g r → ∃ a, Seen I P t p g r a

variable {I : Set O} {P : Set (Tree O)} {a b : Tree O} {p : Face O}
  {t : O} {g : Tree O → Tree O} {r : O → Tree O}

theorem Selected.merge (v : Selected I P)
    (ha : a ∈ pieces P t) (hb : b ∈ pieces P t) : a.op b ∈ pieces P t :=
  ⟨v.op _ ha.1 _ hb.1,Good.op_mem ha.2 hb.2⟩

theorem Selected.raw (v : Selected I P) (ht : t ∈ I) (ha : a ∈ pieces P t) (ne : a ≠ E) :
    Local I P t a.face a.op (fun z => Tree.cut z a) := by
  have e := System.plain_sound ha.2 ne
  have u := e.laws
  have w := u.fits
  refine ⟨ht,v.dom _ ha.1,v.crit _ ha.1,v.act _ ha.1,w.cd,w.dt,
    fun i _ => w.into i,fun i _ => w.stop i,fun i _ => w.fixed i,
    fun i _ j _ => w.mono i j, v.cross _ ha.1,
    fun b hb => ⟨v.op _ ha.1 _ hb.1,e.child b hb.2⟩,
    fun z hz l => ⟨v.cut _ ha.1 _ hz,e.cuts z l⟩,fun h b hb => u.rigid h b hb.2,
    u.unit,fun b hb c hc => u.hom b hb.2 c hc.2, fun b hb => u.crit b hb.2,
    fun b hb i _ => u.action b hb.2 i, fun z _ l => (u.view z l).off,
    fun z _ l => (u.view z l).on,fun z _ l => (u.view z l).crit,
    fun z _ l l' i _ => (u.view z l).dom l' i,fun z _ l l' i _ => (u.view z l).act l' i,
    fun z _ l y _ => u.coh z l y,fun z _ l b hb => u.proj z l b hb.2⟩

theorem Local.congr {d c : O} {f f' : O → O} {g' : Tree O → Tree O} {r' : O → Tree O}
    (q : Local I P t ⟨d,c,f⟩ g r) (v : Selected I P)
    (hf : ∀ i ∈ I, f i = f' i) (hg : ∀ b ∈ pieces P d, g b = g' b)
    (hr : ∀ z ∈ I, z < t → r z = r' z) :
    Local I P t ⟨d,c,f'⟩ g' r' := by
  refine ⟨q.height,q.dom,q.critIn,?_,q.cd,q.dt,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi; change f' i ∈ I; rw [← hf i hi]; exact q.maps _ hi
  · intro i hi h; exact (hf i hi).symm.trans_lt (q.into _ hi h)
  · intro i hi h; exact (hf i hi).symm.trans (q.stop _ hi h)
  · intro i hi h; exact (hf i hi).symm.trans (q.fixed _ hi h)
  · intro i hi j hj h l
    exact (hf i hi).symm.trans_lt ((q.mono _ hi _ hj h l).trans_eq (hf j hj))
  · intro z hz h l
    obtain ⟨i,hi,e,m⟩ := q.crosses _ hz h l
    exact ⟨i,hi,e,m.trans_eq (hf i hi)⟩
  · intro b hb; rw [← hg b hb]; exact q.child _ hb
  · intro z hz h; rw [← hr z hz h]; exact q.cuts _ hz h
  · intro e b hb; rw [← hg b hb]; exact q.rigid e _ hb
  · rw [← hg E ⟨v.one,unit_mem _⟩]; exact q.unit
  · intro b hb a ha
    rw [← hg _ (v.merge hb ha),← hg _ hb,← hg _ ha]
    exact q.hom _ hb _ ha
  · intro b hb
    rw [← hg _ hb]
    exact (q.crit b hb).trans (hf _ (v.crit _ hb.1))
  · intro b hb i hi e
    change (g' b).act (f' i) = f' (b.act i)
    rw [← hg _ hb,← hf i hi,← hf _ (v.act _ hb.1 _ hi)]
    exact q.action _ hb _ hi e
  · intro z hz h; rw [← hr _ hz h]; exact q.off _ hz h
  · intro z hz h; rw [← hr _ hz h]; exact q.on _ hz h
  · intro z hz h; rw [← hr _ hz h]; exact q.cutCrit _ hz h
  · intro z hz h e i hi
    change i < (r' z).dom ↔ i < d ∧ f' i < z
    rw [← hr _ hz h,← hf _ hi]; exact q.cutDom _ hz h e i hi
  · intro z hz h e i hi
    rw [← hr _ hz h]
    exact fun l => (q.cutAct z hz h e i hi l).trans (hf i hi)
  · intro z hz h y hy e
    rw [← hr _ hz h,← hr _ hy (e.trans h)]
    exact q.coh _ hz h _ hy e
  · intro z hz h b hb
    rw [← hr _ hz h,← hg _ hb]; exact q.proj _ hz h _ hb

end ThreeHuge.Tree
