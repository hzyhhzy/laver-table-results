import F1PA.FiniteCompiler
import LTF.B.Sound

/-! Interface for adapting the ordinary finite Henkin construction.
In the pure rule the two omitted alternatives are literally False.
The only axioms admitted are Logical and ZF. -/
namespace LTF.HUGE.Rows
open LTF.A.Model
open LTF.A.Model.Sequence (Prov)
open LTF.Transfer.Tapes
open LTF.B.FromTape.Source
variable {M : Type} [Ops M]

structure SchemeData (M : Type) where
  point : M

def plain : SchemeData M := ⟨num 0⟩
abbrev refs (P : M → Prop) := F1PA.ZF.refs P
def justZF (P : M → Prop) (q : M) :=
  (∃ h, refs P 0 [q,h]) ∧ (Logical (refs P) q ∨ ZF (refs P) q ∨ False ∨
    (∃ p, refs P 5 [p] ∧ refs P 5 [impS p q]) ∨
    (∃ x p, refs P 5 [p] ∧ q = allS x p))

def row (_ : SchemeData M) (P : M → Prop) (r : M) :=
  F1PA.ZF.syntaxRow (refs P) r ∨ (∃ q, r = H.pack 5 [q] ∧ justZF P q) ∨ False

theorem finite (I : SchemeData M) : Finitary (row I) := by
  intro r
  unfold row justZF F1PA.ZF.syntaxRow Logical ZF WF Absent Replace Closure Numeral refs F1PA.ZF.refs
  repeat' first | apply fixed | apply atom | apply either | apply both | (apply witness; intro)

def Formed (I : SchemeData M) (p : M) := ∃ h, Prov (row I) (H.pack 0 [p,h])
def TheoremAt (I : SchemeData M) (p : M) := Prov (row I) (H.pack 5 [p])
variable [IsPA M] {I : SchemeData M} {p q : M}

theorem mp (hf : Formed I q) (lhs : TheoremAt I p) (imp : TheoremAt I (impS p q)) :
    TheoremAt I q :=
  close (finite I) (.inr (.inl ⟨q,rfl,hf,.inr (.inr (.inr (.inl ⟨p,lhs,imp⟩)))⟩))

theorem left_lt (k : Nat) (x y : M) : lt x (H.pack k [x,y]) := F1PA.ZF.smallFirst k x [y]
theorem right_lt (k : Nat) (x y : M) : lt y (H.pack k [x,y]) := F1PA.ZF.smallSecond k x y
theorem child_lt (x : M) : lt x (H.pack 2 [x]) := F1PA.ZF.smallFirst 2 x []

theorem into_scheme {k : F1PA.Kind} (h : TheoremAt plain p) : F1PA.ZF.TheoremOf k p := by
  apply replaceRows (F1PA.ZF.defProv k) (monotone (finite plain)) _ h
  intro r hr
  apply F1PA.ZF.append_row
  rcases hr with a|⟨q,b,c,d⟩|f
  · exact .inl a
  · refine .inr ⟨q,b,c,?_⟩
    rcases d with e|e|f|e
    · exact .inl e
    · exact .inr (.inl e)
    · contradiction
    · exact .inr (.inr (.inr e))
  · contradiction

end LTF.HUGE.Rows
