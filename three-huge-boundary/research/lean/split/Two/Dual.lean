import Q5Bounds.Q5.Lower.Relay

/-!
Use a public comparison row which agrees with G*J through the
visible zone only. The return row is independent of G*G.
-/
namespace Q5Bounds.Q5.Lower
open FiniteTable LaverWA0 MoveLive
open ScopeSupportFibres (Position move)
open MoveGraphRadiusKey (Key key)
open MoveEntryOwner (Obj Value Within rename obj Tuple)
open MoveEntryPort (Rows)
open MoveReserve (through through_mono through_gap_iff square rebase)
open MovePullFunding (Base)
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveLive.Source (space atForm)

variable {A : BinaryFamily} {m V J G : Nat} {s t : Base m V}
    {j : Fin (V+1)} {r D D' : Position m}

private theorem unmove {p x : Position m}
    (small : move A m J x < move A m J p) : x < p :=
  lt_of_not_ge fun h => (not_lt_of_ge (through_mono A [J] h)) small

/-- Support can be read back through a single renaming even at a capped
boundary. The captured parameters in a marked object descend separately. -/
theorem unrename {i : Kind} {x : Value m i}
    (bound : Within (move A m J r) (rename A [J] x)) : Within r x := by
  induction x generalizing r with
  | number => trivial
  | graph k => exact unmove (A:=A) (J:=J) bound
  | raw u =>
    intro q hq
    apply unmove (A:=A) (J:=J)
    apply bound
    change ScopeSupportFibres.support (ScopeSupportFibres.rename (through A [J]) u) = _
    rw [ScopeSupportFibres.support_rename]
    exact Option.map_eq_some_iff.mpr ⟨q,hq,rfl⟩
  | marked q d σ ih =>
    exact ⟨fun a => unmove (A:=A) (J:=J) (bound.1 a), fun k => ih k (bound.2 k)⟩
  | classOf d σ ih => exact fun k => ih k (bound k)

theorem rebase_product (A : BinaryFamily) (m : Nat) (fs : List Nat) (a b : Nat) :
    rebase A m fs ((A m).mul a b) = (A m).mul (rebase A m fs a) (rebase A m fs b) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change (A m).mul f (rebase A m fs _) = _
    rw [ih,(A m).mul_distrib]
    rfl

structure Dual (A : BinaryFamily) (s : Base m V) (j : Fin (V+1))
    (r D : Position m) (J G : Nat) : Prop where
  compare : ∃ W, Relay A s j r W G ∧
     congruent m (act A m ((A m).mul G J) r.val) ((A m).mul G J) W
  back : ∃ U, Relay A s j D G U
  cover : D ≤ move A m J r
  jump : D ≤ move A m G r

theorem Dual.keep {fs : List Nat} (h : Dual A s j r D J G)
    (rows : Rows A fs s t j.val) :
    Dual A t j (through A fs r) (through A fs D) (rebase A m fs J) (rebase A m fs G) := by
  obtain ⟨W,L,e⟩ := h.compare
  obtain ⟨U,M⟩ := h.back
  refine ⟨⟨_, L.keep rows, ?_⟩, ⟨_,M.keep rows⟩,?_,?_⟩
  · rw [←rebase_product]
    change congruent m (move A m (rebase A m fs ((A m).mul G J)) (through A fs r)).val _ _
    rw [square]
    clear rows
    induction fs with
    | nil => exact e
    | cons a fs ih => exact congruent_transport A m ih a
  · rw [square]
    exact through_mono A fs h.cover
  · rw [square]
    exact through_mono A fs h.jump

theorem Dual.shorten (h : Dual A s j r D J G) (le : D' ≤ D) :
    Dual A s j r D' J G :=
  by
    obtain ⟨U,M⟩ := h.back
    exact ⟨h.compare,⟨U,le.trans M.low,Nat.le_trans le M.fixes,M.margin⟩,
      le.trans h.cover,le.trans h.jump⟩

theorem Dual.fixes (h : Dual A s j r D J G) : r.val ≤ signature m G :=
  h.compare.choose_spec.1.fixes

open private LaverWA0.MoveLive.valueHigher from Q5Bounds.Compiler.Operands
open private Q5Bounds.Q5.Lower.transfer from Q5Bounds.Q5.Lower.Relay

/-- A visible output below D forces its input below r. -/
theorem Dual.align (h : Dual A s j r D J G) (pos : 0 < j) {W : Nat} (L : Relay A s j r W G)
    (same : congruent m (act A m ((A m).mul G J) r.val) ((A m).mul G J) W)
    {x y : Obj m}
    (edge : Edge A (key D J) x y) :
    rename A [W] x = rename A [G] y := by
  have room : D.val < m := Nat.lt_of_le_of_lt
    (h.back.choose_spec.low.trans ((s.rows 0).trans s.bounded)) s.inside
  obtain ⟨image,low⟩ := edge.redeem room (a:=J) rfl
  rw [image] at low ⊢
  have src : Within r x := unrename (J:=J) (A:=A) (LaverWA0.MoveLive.valueHigher low h.cover)
  have eq := MoveLiveNest.rename_rebase A [G] J x
  rw [src.fix G L.fixes] at eq
  let B := (A m).mul G J
  let k := move A m B r
  have live : k.val < m := by
    have bound := congruent_action_ge A m (x:=r.val) same le_rfl
    have right := through_mono A [W] L.low
    have strong : (move A m W (s.coords 0)).val < m := by
      obtain ⟨b,hb,hc⟩ := L.margin
      have j0 : 0 < j := pos
      exact Nat.lt_trans ((hc 0 j0).1.trans_lt (hc 0 j0).2)
          (Nat.lt_trans hb (Nat.lt_of_le_of_lt ((s.rows j).trans s.bounded) s.inside))
    exact Nat.lt_of_le_of_lt (Nat.le_trans bound right) strong
  have keys : key k B = key k W := by
    unfold key
    congr 1
    apply Fin.ext
    change congruent m k.val B W at same
    simpa only [congruent,Nat.min_eq_left live.le] using same
  exact (sameValue keys x (src.keep (A:=A) [B] live)).symm.trans eq

variable {F : Ctx} {σ τ : Tuple m F}

theorem Dual.matchTuple (h : Dual tables s j r D J G) (pos : 0 < j) {W : Nat}
    (L : Relay tables s j r W G)
    (same : congruent m (act tables m ((tables m).mul G J) r.val) ((tables m).mul G J) W)
    (args : Follows (key D J) σ τ) :
    Eq (α := Tuple m F) ((space m F).act [W] σ) ((space m F).act [G] τ) := by
  funext k i
  change rename tables [W] (σ i) = rename tables [G] (τ i)
  cases k with
  | raw => exact h.align pos L same (args.edge i)
  | cls => exact (args.closed i).elim
  | num => rw [args.same]; cases τ i; rfl

variable {Q : Obj m → Obj m → Prop} {E : Evidence m V} {v k : Cell} {vs : List Cell}

theorem Dual.forward (h : Dual tables s j r D J G) (p : Form F)
    (wide : formulaRank p + 1 < j.val) (args : Follows (key D J) σ τ)
    (stable : Keeps tables E) (value : E s ((atForm m p).run σ) v)
    (kont : E s (.kont ((atForm m p).run τ)) k) :
    Checked tables Q E s (.declare (.call 0 [1])) (k :: v :: vs) := by
  obtain ⟨W,L,same⟩ := h.compare
  have pos : 0 < j := Fin.lt_def.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) wide)
  obtain ⟨_,drop,rows⟩ := L.enter
  exact Q5Bounds.Q5.Lower.transfer p wide stable drop rows (h.matchTuple pos L same args) value kont

theorem Dual.backward (h : Dual tables s j r D J G) (p : Form F)
    (wide : formulaRank p + 1 < j.val) (args : Follows (key D J) σ τ)
    (stable : Keeps tables E) (value : E s ((atForm m p).run τ) v)
    (kont : E s (.kont ((atForm m p).run σ)) k) :
    Checked tables Q E s (.declare (.call 0 [1])) (k :: v :: vs) := by
  obtain ⟨W,L,same⟩ := h.compare
  have pos : 0 < j := Fin.lt_def.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) wide)
  obtain ⟨_,drop,rows⟩ := L.enter
  exact Q5Bounds.Q5.Lower.transfer p wide stable drop (fun i hi => (rows i hi).symm)
    (h.matchTuple pos L same args).symm value kont

#print axioms Dual.align
#print axioms Dual.forward
#print axioms Dual.backward

end Q5Bounds.Q5.Lower
