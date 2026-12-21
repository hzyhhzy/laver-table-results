import ThreeHuge.Tree

noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]

/-!
At a nonempty root, the *inputs* to its branch table are tested at a
strictly smaller cut. Outputs at the same cut are structural children.
This is why the negative occurrence of validity in the input test is safe.
-/
def Pred (b a : Tree O) : Prop :=
  b.level < a.level ∨ (b.level = a.level ∧ Child b a)

theorem pred_wf : WellFounded (Pred (O:=O)) := by
  suffices aux : ∀ t, ∀ a : Tree O, a.level = t → Acc Pred a from
    ⟨fun a => aux _ a rfl⟩
  intro t
  induction t using (show WellFounded ((· < ·) : O → O → Prop) from wellFounded_lt).induction with
  | h t low =>
    intro a
    induction a using (child_wf (O:=O)).induction with
    | h a sub =>
      intro ht
      constructor
      intro b h
      rcases h with h|⟨h,hc⟩
      · exact low _ (h.trans_eq ht) b rfl
      · exact sub b hc (h.trans ht)

def Slice (P : Tree O → Prop) (z : O) : Set (Tree O) := {b | b.level ≤ z ∧ P b}

structure View (p : Face O) (z : O) (v : Tree O) : Prop where
  off : z ≤ p.c → v = E
  on : p.c < z → v ≠ E
  crit : p.c < z → v.crit = p.c
  dom : p.c < z → ∀ i, i < v.dom ↔ i < p.d ∧ p.f i < z
  act : p.c < z → ∀ i, i < v.dom → v.act i = p.f i

/-- Local tests. All occurrences of validity are isolated in the membership
conditions; the equational tests only use the data of lower or child trees. -/
structure Laws (t : O) (p : Face O) (D : Set (Tree O))
    (g : Tree O → Tree O) (r : O → Tree O) : Prop where
  fits : p.Fits t
  rigid : p.c = p.d → ∀ b ∈ D, g b = b
  unit : g E = E
  hom : ∀ b ∈ D, ∀ c ∈ D, g (b.op c) = (g b).op (g c)
  crit : ∀ b ∈ D, (g b).crit = p.f b.crit
  action : ∀ b ∈ D, ∀ i, i < p.d → (g b).act (p.f i) = p.f (b.act i)
  view : ∀ z, z < t → View p z (r z)
  coh : ∀ z, z < t → ∀ y, y < z → cut y (r z) = r y
  proj : ∀ z, z < t → ∀ b ∈ D, cut z (g b) = (r z).op (cut z b)

/-- An existing tree with exactly the proposed action. -/
def SameRow (p : Face O) (D : Set (Tree O)) (g : Tree O → Tree O) (a : Tree O) : Prop :=
  a ≠ E ∧ a.face = p ∧ ∀ b ∈ D, a.tab b = g b

structure Check (P : Tree O → Prop) (a : Tree O) : Prop where
  ne : a ≠ E
  fits : a.face.Fits a.level
  small : #(Slice P a.dom) ≤ #O
  canonical : a = pack a.level a.face (Slice P a.dom) a.tab (fun z => cut z a)
  rules : Laws a.level a.face (Slice P a.dom) a.tab (fun z => cut z a)
  child : ∀ b ∈ Slice P a.dom, a.tab b ∈ Slice P a.level
  cuts : ∀ z, z < a.level → cut z a ∈ Slice P z
  first : ∀ b, b.level < a.level → P b → ¬SameRow a.face (Slice P a.dom) a.tab b

private theorem low_slice {a : Tree O} {P Q : Tree O → Prop}
    (h : ∀ b, Pred b a → (P b ↔ Q b)) (d : O) (hd : d < a.level) :
    Slice P d = Slice Q d := by
  ext b
  change (b.level ≤ d ∧ P b) ↔ (b.level ≤ d ∧ Q b)
  exact and_congr_right fun hb => h b (.inl (hb.trans_lt hd))

private theorem check_mono {a : Tree O} {P Q : Tree O → Prop}
    (h : ∀ b, Pred b a → (P b ↔ Q b)) (v : Check P a) : Check Q a := by
  have e : Slice Q a.dom = Slice P a.dom := (low_slice h a.dom v.fits.dt).symm
  refine ⟨v.ne,v.fits,by rw [e]; exact v.small,by rw [e]; exact v.canonical,
    by rw [e]; exact v.rules,?_,?_,?_⟩
  · rw [e]
    intro b hb
    have hv := v.child b hb
    refine ⟨hv.1,(h _ ?_).mp hv.2⟩
    rcases hv.1.eq_or_lt with he|hl
    · exact .inr ⟨he,v.ne,b,rfl⟩
    · exact .inl hl
  · intro z hz
    rw [← low_slice h z hz]
    exact v.cuts z hz
  · rw [e]
    intro b hb hq
    exact v.first b hb ((h b (.inl hb)).mpr hq)

def Good : Tree O → Prop :=
  pred_wf.fix fun a rec => a = E ∨ Check (fun b => ∃ h : Pred b a, rec b h) a

theorem good_iff (a : Tree O) : Good a ↔ a = E ∨ Check Good a := by
  have he : Good a = (a = E ∨ Check (fun b => ∃ _ : Pred b a, Good b) a) :=
    pred_wf.fix_eq (fun a rec => a = E ∨ Check (fun b => ∃ h : Pred b a, rec b h) a) a
  rw [he]
  exact or_congr Iff.rfl
    ⟨check_mono (fun b h => ⟨fun e => e.choose_spec,fun g => ⟨h,g⟩⟩),
     check_mono (fun b h => ⟨fun g => ⟨h,g⟩,fun e => e.choose_spec⟩)⟩

def X (z : O) := Slice (Good (O:=O)) z

theorem unit_good : Good (E : Tree O) := (good_iff _).mpr (.inl rfl)
theorem unit_mem (z : O) : E ∈ X z := ⟨bot_le,unit_good⟩
theorem Good.check {a : Tree O} (h : Good a) (ha : a ≠ E) : Check Good a :=
  ((good_iff _).mp h).resolve_left ha

theorem mem_mono {a : Tree O} {z t : O} (h : a ∈ X z) (hz : z ≤ t) : a ∈ X t :=
  ⟨h.1.trans hz,h.2⟩

end ThreeHuge.Tree
