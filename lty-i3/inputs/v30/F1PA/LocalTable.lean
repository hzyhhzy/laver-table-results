import F1PA.RankBounds

/-! Explicit sufficient local data. No collection of sections, global
gamma function, or orbit enumeration is assumed. The predicate recognizing
a section is given by a fixed first-order formula with parameters. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
variable {X M : Type} [Ops M] {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {n i h : Nat} {s t : Nat → X}
open LTF.A.Model (num_lt num_inj zero_le le_of_not_lt not_lt_of_le lt_succ lt_succ_self
  lt_of_le_of_lt le_refl lt_irrefl lt_of_lt_of_le le_of_lt le_trans lt_trans)
open LaverReflection (T Z N exZ allZ inSet onSet joinZ andS impS notZ memZ eqZ atZ succZ)
local infixr:40 " ∧ₛ " => joinZ andS
local infixr:30 " →ₛ " => joinZ impS

open LTF.B (Fm)
open LTF.B.Fm (Holds)
open LTF.A.Model (add le_add_left le_add_right zero_lt_succ)
structure Slice (A : Presentation r w M) (l k : X) (n : M) (g : X) : Prop where
  map : Maps r g (A.bar n) l
  first : ∀ o x, Empty r o → At r g o x → At r k o x
  ordered : ∀ {a b x y}, At r g a x → At r g b y → r a b → r x y

/-- The finite computation at height N, whenever the resulting ordinal
is below the cutoff. Only the N-th table and i < h are tested. -/
def LocalValue (A : Presentation r w M) (p : X) (h N : M) (θ g : X) :=
  ∀ i b f x y, lt i h → At r p (A.bar i) f → At r g (A.bar b) x →
    At r f x y → r y θ →
      ∃ t c, lt t N ∧ At r g (A.bar t) y ∧ Machine.Query i b N c ∧
        Machine.Multiple t c ∧ ¬ Machine.Multiple (S t) c

structure Sections (A : Presentation r w M) (l k p : X) where
  formula : Fm
  params : Nat → X
  localGraph : ∀ g, Holds r (setAt params 0 g) formula → ∃ n, Slice A l k n g
  compatible : ∀ g f, Holds r (setAt params 0 g) formula → Holds r (setAt params 0 f) formula →
    ∀ a x y, At r g a x → At r f a y → x = y
  realize : ∀ h, lt (num 0) h → ∃ N θ g, le h N ∧ At r k (A.bar h) θ ∧
    Holds r (setAt params 0 g) formula ∧ Slice A l k N g ∧ LocalValue A p h N θ g

def LocalTables : Prop :=
  ∀ (X : Type) (r : X → X → Prop) (w l v j k p : X), Core r w l v j k p →
    ∀ (M : Type) [Ops M] [IsPA M] (A : Presentation r w M),
    Nonempty (Sections A l k p)

namespace Sections
variable {A : Presentation r w M} (D : Sections A l k p)
def accepts (g : X) := Holds r (setAt D.params 0 g) D.formula
def Merged (G : X) := ∀ q, r q G ↔ ∃ g, D.accepts g ∧ r q g

theorem merge (wl : r w l) (tr : Trans r l) : ∃ G, D.Merged G := by
  obtain ⟨B,hB⟩ := pair_space A.U l
  obtain ⟨P,hP⟩ := power_set A.U B
  obtain ⟨F,hF⟩ := cut A.U P (i:=N 1) (s:=D.params)
    (φ:=fun _ => N D.formula.code) (P:=D.accepts) (fun x => ⟨D.formula,rfl,Iff.rfl⟩)
  have ok (g : X) (hg : D.accepts g) : r g P := by
    obtain ⟨n,S⟩ := D.localGraph g hg
    apply (hP g).mpr
    intro q qg
    obtain ⟨x,xn,y,xy⟩ := S.map.1.1 q qg
    have xw := (nice A.U A.omega ((A.omega _).mp (A.mem n))).2.1 x xn
    exact hB q x y (tr _ wl _ xw) (S.map.2 _ _ ⟨q,qg,xy⟩) xy
  obtain ⟨G,hG⟩ := union A.U F
  refine ⟨G,fun q => (hG q).trans ?_⟩
  apply exists_congr; intro g
  rw [hF]
  exact and_congr ⟨And.right,fun h => ⟨ok g h,h⟩⟩ Iff.rfl

variable {D}
theorem Merged.at_iff {G : X} (H : D.Merged G) (a x : X) :
    At r G a x ↔ ∃ g, D.accepts g ∧ At r g a x := by
  constructor
  · rintro ⟨q,hq,op⟩
    obtain ⟨g,hg,qg⟩ := (H q).mp hq
    exact ⟨g,hg,q,qg,op⟩
  · rintro ⟨g,hg,q,qg,op⟩
    exact ⟨q,(H q).mpr ⟨g,hg,qg⟩,op⟩

theorem Merged.unique {G : X} (H : D.Merged G) (u : At r G a x) (d : At r G a y) : x = y := by
  obtain ⟨g,hg,q⟩ := (H.at_iff ..).mp u
  obtain ⟨f,hf,t⟩ := (H.at_iff ..).mp d
  exact D.compatible _ _ hg hf _ _ _ q t

theorem Merged.first {G : X} (H : D.Merged G) (o x : X) (e : Empty r o)
    (u : At r G o x) : At r k o x := by
  obtain ⟨g,hg,q⟩ := (H.at_iff ..).mp u
  obtain ⟨_,sl⟩ := D.localGraph g hg
  exact sl.first _ _ e q

variable [IsPA M]

theorem Merged.maps {G : X} (H : D.Merged G) : Maps r G w l := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro q hq
    obtain ⟨g,hg,qg⟩ := (H q).mp hq
    obtain ⟨n,sl⟩ := D.localGraph g hg
    obtain ⟨x,xn,y,xy⟩ := sl.map.1.1 q qg
    exact ⟨x,(nice A.U A.omega ((A.omega _).mp (A.mem n))).2.1 _ xn,y,xy⟩
  · intro a aw
    obtain ⟨i,rfl⟩ := A.full _ aw
    obtain ⟨N,_,g,d,_,hg,sl,_⟩ := D.realize (S i) (zero_lt_succ _)
    obtain ⟨x,q⟩ := sl.map.1.get ((A.order _ _).mpr (lt_of_lt_of_le (lt_succ_self i) d))
    have u := (H.at_iff ..).mpr ⟨_,hg,q⟩
    exact ⟨x,u,fun _ t => H.unique u t⟩
  · intro a x u
    obtain ⟨g,hg,q⟩ := (H.at_iff ..).mp u
    obtain ⟨_,sl⟩ := D.localGraph g hg
    exact sl.map.2 _ _ q

omit [IsPA M] in
theorem Merged.strict {G : X} (H : D.Merged G) (d : At r G a x) (t : At r G b y)
    (e : r a b) : r x y := by
  obtain ⟨g,hg,q⟩ := (H.at_iff ..).mp t
  obtain ⟨n,sl⟩ := D.localGraph g hg
  have tr := (nice A.U A.omega ((A.omega _).mp (A.mem n))).1
  obtain ⟨x',d'⟩ := sl.map.1.get (tr b (sl.map.1.dom q) a e)
  rw [H.unique d ((H.at_iff ..).mpr ⟨g,hg,d'⟩)]
  exact sl.ordered d' q e

end Sections
end
end F1PA.Sets
