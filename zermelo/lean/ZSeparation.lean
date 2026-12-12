import ZLang
/-! Translation of all pure set formulas, with unbounded quantification
    over every internally well-founded pointed graph. -/
set_option autoImplicit false
namespace Zerm.Deck
open Ctx
variable (A : Deck) {α : Type}

noncomputable def world : World := ⟨A.Set,mem⟩
def readF : {α : Type} → SF α → (α → A.D) → (α → A.D) → Prop
  | _,.eq i j,r,x => A.Bis (r i) (r j) (x i) (x j)
  | _,.mem i j,r,x => A.In (r i) (r j) (x i) (x j)
  | _,.neg a,r,x => ¬ readF a r x
  | _,.conj a b,r,x => readF a r x ∧ readF b r x
  | _,.ex a,r,x => ∃ s, A.Well s ∧ ∃ y, readF a (bind r s) (bind x y)

theorem readDef (a : SF α) {Γ : Ctx A} {r x : α → Γ.U → A.D}
    (u : ∀ i, Γ.tm (r i)) (v : ∀ i, Γ.tm (x i)) :
    Γ.df (fun t => A.readF a (fun i => r i t) (fun i => x i t)) := by
  induction a generalizing Γ with
  | eq i j => exact df.bis (u i) (u j) (v i) (v j)
  | mem i j => exact df.inside (u i) (u j) (v i) (v j)
  | neg _ ih => exact (ih u v).neg
  | conj _ _ l h => exact (l u v).and (h u v)
  | @ex α a ih =>
    simp only [readF]
    apply df.ex
    refine (df.well Γ.last).and ?_
    apply df.ex
    let R := fun i (t : Γ.ext.ext.U) => bind (fun k => r k t.1.1) t.1.2 i
    let X := fun i (t : Γ.ext.ext.U) => bind (fun k => x k t.1.1) t.2 i
    apply ih (r:=R) (x:=X)
    · rintro (_|i)
      · exact Γ.ext.old Γ.last
      exact Γ.ext.old (Γ.old (u i))
    rintro (_|i)
    · exact Γ.ext.last
    exact Γ.ext.old (Γ.old (v i))

theorem readSat (a : SF α) (e : α → A.Set) (G : α → A.Graph) (x : α → A.D)
    (h : ∀ i, e i = make (G i) (x i)) :
    A.world.sat a e ↔ A.readF a (fun i => (G i).r) x := by
  induction a with
  | eq i j =>
    change e i = e j ↔ _
    rw [h,h]; exact eq_iff ..
  | mem i j =>
    change mem (e i) (e j) ↔ _
    rw [h,h]; exact mem_iff ..
  | neg _ ih => exact not_congr (ih e G x h)
  | conj _ _ l r => exact and_congr (l e G x h) (r e G x h)
  | ex a ih =>
    have v (H : A.Graph) (y : A.D) :
        A.world.sat a (bind e (make H y)) ↔
        A.readF a (bind (fun i => (G i).r) H.r) (bind x y) := by
      have d := ih (bind e (make H y)) (bind G H) (bind x y)
        (by rintro (_|i); rfl; exact h i)
      rw [show (fun i => (bind G H i).r) = bind (fun i => (G i).r) H.r by
        funext i;cases i <;> rfl] at d
      exact d
    constructor
    · rintro ⟨X,k⟩
      obtain ⟨H,y,rfl⟩ := express (A:=A) X
      exact ⟨_,H.wf,_,(v H y).mp k⟩
    rintro ⟨s,g,y,k⟩
    exact ⟨_,(v ⟨s,g⟩ y).mpr k⟩

theorem sepOne (a : SF (Option α)) (e : α → A.Set) (G : A.Graph) :
    A.One fun x => A.world.sat a (bind e (make G x)) := by
  let H := bind (fun i => (e i).get.graph) G
  let V := fun x => bind (fun i => (e i).get.v) x
  intro Γ z u
  let r := fun i (_ : Γ.U) => (H i).r
  let p := fun i t => V (z t) i
  have q : ∀ i, Γ.tm (p i) := by
    rintro (_|i)
    · exact u
    exact Γ.con _
  apply (A.readDef a (Γ:=Γ) (r:=r) (fun _ => Γ.con _) q).equiv
  intro t
  exact (A.readSat a (bind e (make G (z t))) H (V (z t)) (by
    rintro (_|i)
    · rfl
    exact (e i).back.symm)).symm

theorem isZ : A.world.Z where
  ext := ext
  empty := ⟨_,A.natZero⟩
  pair := pairing
  union := unionSet
  power := powerSet
  infinity := ⟨_,A.omegaInd⟩
  foundation := foundation
  separation := by
    intro α a e X
    obtain ⟨G,x,rfl⟩ := express (A:=A) X
    exact separate G x _ (A.sepOne a e G)

theorem omega : A.world.Omega A.omegaSet := ⟨A.omegaInd,A.omegaLeast⟩

theorem natural (X : A.Set) : A.world.Natural X ↔ ∃ i, X = A.nat i := by
  constructor
  · rintro ⟨w,g,h⟩
    exact (A.omega_iff X).mp (g.2 _ A.omega.1 X h)
  exact fun v => ⟨_,A.omega,(A.omega_iff _).mpr v⟩
end Zerm.Deck

theorem Zerm.zermeloWithNumbers : ∃ A : Zerm.Deck, A.world.Z ∧
    A.world.Omega A.omegaSet ∧ A.M.TruePiOne ∧ A.M.BinaryTables ∧ A.M.CommonPeriod ∧
    ¬A.M.sat ZOmega.LT.unbounded A.M.empty := by
  obtain ⟨A⟩ := deckExists
  exact ⟨A,A.isZ,A.omega,A.pi,ZOmega.LT.binary A.pi,ZOmega.LT.shared A.pi A.barred,A.barred⟩
#print axioms Zerm.zermeloWithNumbers
