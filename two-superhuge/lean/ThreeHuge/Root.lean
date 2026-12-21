import ThreeHuge.Trim

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

/-- A lift of the indicated ordinal map on the smaller algebra. -/
structure Lift (p : Face O) (g : Tree O → Tree O) : Prop where
  ok : p.Fits ⊤
  good : ∀ b ∈ X p.d, Good (g b)
  unit : g E = E
  hom : ∀ b ∈ X p.d, ∀ c ∈ X p.d, g (b.op c) = (g b).op (g c)
  crit : ∀ b ∈ X p.d, (g b).crit = p.f b.crit
  act : ∀ b ∈ X p.d, ∀ i, i < p.d → (g b).act (p.f i) = p.f (b.act i)
  proj : ∀ b ∈ X p.d, ∀ i, i ≤ p.d → cut (p.f i) (g b) = g (cut i b)
  fixes : ∀ b ∈ X p.c, g b = b

namespace Lift
variable {p : Face O} {g : Tree O → Tree O} (u : Lift p g)
  {a b : Tree O} {z t : O}

/-- At a smaller cut the row is specified on *all* inputs of the original
domain, even though its implementation will only query an initial part. -/
structure Root (u : Lift p g) (t : O) (a : Tree O) : Prop where
  mem : a ∈ X t
  off : t ≤ p.c → a = E
  on : p.c < t → a ≠ E
  face : p.c < t → a.face = u.ok.trim t
  row : ∀ b ∈ X p.d, a.op (cut t b) = cut t (g b)

theorem Root.unique {u : Lift p g} (v : u.Root t a) (w : u.Root t b) : a = b := by
  rcases le_or_gt t p.c with ht|ht
  · exact (v.off ht).trans (w.off ht).symm
  have eq := (v.face ht).trans (w.face ht).symm
  have hd : a.dom ≤ p.d := (congrArg Face.d (v.face ht)).trans_le (u.ok.edge_dom t)
  refine Good.ext v.mem.2 w.mem.2 (v.on ht) (w.on ht) eq ?_
  intro x hx
  have h' := mem_mono hx hd
  have he := (v.row x h').trans (w.row x h').symm
  have l : x.level ≤ t := hx.1.trans ((Good.scope v.mem.2 (v.on ht)).le.trans v.mem.1)
  rw [cut_of_le l,op_small hx.1,op_small (hx.1.trans_eq (congrArg Face.d eq))] at he
  exact he

theorem Root.window {u : Lift p g} (v : u.Root z a) (hz : z ≤ t) :
    View (u.ok.trim t) z a := by
  refine ⟨v.off,v.on,fun hl => by have e := congrArg Face.c (v.face hl); exact e,?_,?_⟩
  · intro hl i
    have hd : a.dom = u.ok.edge z := congrArg Face.d (v.face hl)
    change i < a.dom ↔ i < u.ok.edge t ∧ clip t (p.f i) < z
    rw [hd,u.ok.edge_lt,u.ok.edge_lt]
    constructor
    · intro e; rw [clip_lt (e.trans_le hz)]; exact ⟨e.trans_le hz,e⟩
    · rintro ⟨e,f⟩; rwa [clip_lt e] at f
  · intro hl i hi
    have e := u.ok.edge_lt.mp (hi.trans_eq (congrArg Face.d (v.face hl)))
    change a.face.f i = clip t (p.f i)
    rw [v.face hl]
    exact (clip_lt e).trans (clip_lt (e.trans_le hz)).symm

theorem Root.restrict {u : Lift p g} (v : u.Root t a) (hz : z ≤ t) :
    u.Root z (cut z a) := by
  have h := Good.view v.mem.2 z
  have hoff (hl : z ≤ p.c) : cut z a = E := by
    rcases le_or_gt t p.c with he|he
    · rw [v.off he,cut_unit]
    · exact h.off (hl.trans_eq (congrArg Face.c (v.face he)).symm)
  have hlt (hl : p.c < z) : a.crit < z :=
    (congrArg Face.c (v.face (hl.trans_le hz))).trans_lt hl
  refine ⟨Good.cut_mem v.mem.2 z,hoff,fun hl => h.on (hlt hl),?_,?_⟩
  · intro hl
    have hg := Good.trunc v.mem.2 z
    have hdom : (cut z a).dom = u.ok.edge z := by
      have test (i : O) : i < (cut z a).dom ↔ i < u.ok.edge z := by
        rw [h.dom (hlt hl) i,u.ok.edge_lt,v.face (hl.trans_le hz)]
        change (i < u.ok.edge t ∧ clip t (p.f i) < z) ↔ _
        rw [u.ok.edge_lt]
        constructor
        · rintro ⟨e,l⟩; rwa [clip_lt e] at l
        · intro e; rw [clip_lt (e.trans_le hz)]; exact ⟨e.trans_le hz,e⟩
      exact le_antisymm (le_of_not_gt fun e => (lt_irrefl _) ((test _).mp e))
        (le_of_not_gt fun e => (lt_irrefl _) ((test _).mpr e))
    have hc := (h.crit (hlt hl)).trans (congrArg Face.c (v.face (hl.trans_le hz)))
    refine face_ext hdom hc ?_
    intro i
    rcases lt_or_ge i (cut z a).dom with hi|hi
    · have e := u.ok.edge_lt.mp (hi.trans_eq hdom)
      have he := h.act (hlt hl) i hi
      rw [v.face (hl.trans_le hz)] at he
      exact he.trans ((clip_lt (e.trans_le hz)).trans (clip_lt e).symm)
    exact (hg.stop hi).trans ((u.ok.trim_fits hl).stop i (hi.trans' hdom.ge)).symm
  · intro b hb
    have e := congrArg (cut z) (v.row b hb)
    rw [Good.projection v.mem.2 (Good.trunc hb.2 t),Good.cut_comm hb.2,
      Good.cut_comm (u.good b hb),min_eq_left hz] at e
    exact e

theorem below (u : Lift p g) (ht : t ≤ p.c) : u.Root t E := by
  refine ⟨unit_mem _,fun _ => rfl,fun h => (ht.not_gt h).elim,fun h => (ht.not_gt h).elim,?_⟩
  intro b hb
  rw [op_unit_left]
  have e := u.proj b hb t (ht.trans u.ok.cd)
  rw [u.fixes _ (mem_mono (Good.cut_mem hb.2 t) ht)] at e
  have e' := congrArg (cut t) e
  rw [Good.cut_comm (u.good b hb),min_eq_left (u.ok.id_le t),
    Good.cut_comm hb.2,min_self] at e'
  exact e'.symm

theorem recipe (u : Lift p g) (ht : p.c < t) (r : O → Tree O)
    (hr : ∀ z, z < t → u.Root z (r z)) :
    Recipe t (u.ok.trim t) (fun b => cut t (g b)) r := by
  have m : ∀ b ∈ X (u.ok.trim t).d, b ∈ X p.d := fun _ hb => mem_mono hb (u.ok.edge_dom _)
  refine ⟨⟨u.ok.trim_fits ht,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,fun z hz => (hr z hz).mem⟩
  · intro eq b hb
    rw [u.fixes b (mem_mono hb eq.ge),cut_of_le (hb.1.trans (u.ok.edge_below ht).le)]
  · rw [u.unit,cut_unit]
  · intro b hb c hc
    rw [u.hom b (m _ hb) c (m _ hc),Good.projection (u.good _ (m _ hb)) (u.good _ (m _ hc))]
  · intro b hb
    change (cut t (g b)).crit = clip t (p.f b.crit)
    rw [Good.crit_clip (u.good _ (m _ hb)),u.crit b (m _ hb)]
  · intro b hb i hi
    have l := u.ok.edge_lt.mp hi
    change (cut t (g b)).act (clip t (p.f i)) = clip t (p.f (b.act i))
    rw [clip_lt l, Good.act_clip (u.good _ (m _ hb)) l, u.act b (m _ hb) i
      (hi.trans_le (u.ok.edge_dom _))]
  · exact fun z hz => (hr z hz).window hz.le
  · intro z hz y hy
    exact ((hr z hz).restrict hy.le).unique (hr y (hy.trans hz))
  · intro z hz b hb
    rw [Good.cut_comm (u.good _ (m _ hb)),min_eq_left hz.le]
    exact ((hr z hz).row b (m b hb)).symm
  · exact fun b hb => Good.cut_mem (u.good _ (m _ hb)) _

theorem root (u : Lift p g) (small : ∀ z : O, #(X z) ≤ #O) (t : O) :
    ∃ a, u.Root t a := by
  induction t using (show WellFounded ((· < ·) : O → O → Prop) from wellFounded_lt).induction with
  | h t ih =>
    rcases le_or_gt t p.c with ht|ht
    · exact ⟨E,u.below ht⟩
    have pr : ∀ z, ∃ a, z < t → u.Root z a := by
      intro z
      by_cases hz : z < t
      · obtain ⟨a,ha⟩ := ih z hz
        exact ⟨a,fun _ => ha⟩
      · exact ⟨E,fun e => (hz e).elim⟩
    choose r hr using pr
    obtain ⟨a,ha,⟨ne,hf,htab⟩,_⟩ := (u.recipe ht r hr).realize (small _)
    refine ⟨a,ha,fun e => (ht.not_ge e).elim,fun _ => ne,fun _ => hf,?_⟩
    intro b hb
    have hd : a.dom = u.ok.edge t := congrArg Face.d hf
    have e := u.proj b hb _ (u.ok.edge_dom t)
    have h' := congrArg (cut t) e
    rw [Good.cut_comm (u.good b hb), min_eq_left (u.ok.edge_spec t)] at h'
    rw [op,Good.cut_comm hb.2,hd,min_eq_left (u.ok.edge_below ht).le]
    exact (htab _ (Good.cut_mem hb.2 (u.ok.edge t))).trans h'.symm

theorem generator (u : Lift p g) (small : ∀ z : O, #(X z) ≤ #O) :
    ∃ a, Good a ∧ a ≠ E ∧ a.face = p := by
  obtain ⟨a,v⟩ := u.root small ⊤
  have h := u.ok.cd.trans_lt u.ok.dt
  exact ⟨a,v.mem.2,v.on h,(v.face h).trans u.ok.trim_top⟩

end Lift
end ThreeHuge.Tree
