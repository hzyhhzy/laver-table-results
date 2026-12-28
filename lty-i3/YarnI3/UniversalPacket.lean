import YarnI3.ReadFormula
import YarnI3.Oracle
import YarnI3.Comparison

/-! Each certificate carries an explicit upper bound for all four tapes.
The same test works for every proof and every presentation. The tag q
is an open formula, not an index into a Lean collection of well-orders. -/
namespace YarnI3.Universal
open LTF.A.Model
open LTF.HUGE.Finite
open LTF.A.Model.Sequence (Good Read)
open LTF.HUGE.Rows (TheoremAt plain row)
open LTF.B.FromTape.Source (impS)
noncomputable section
variable {M : Type} [Ops M]

def ProofAt (b r : M) :=
  ∃ B, lt B b ∧ ∃ l, lt l b ∧ ∃ c, lt c b ∧ Good (row plain) B l c ∧
    ∃ i, lt i l ∧ S i = l ∧ Read B c i r

theorem ProofAt.forget {b r : M} (d : ProofAt b r) : Provable r := by
  obtain ⟨B,_,l,_,c,_,g,t⟩ := d
  exact ⟨B,l,c,g,t⟩

theorem proof_bound {r : Nat} (p : Provable r) :
    ∃ n, ∀ b, n ≤ b → ProofAt b r := by
  obtain ⟨B,l,c,g,t⟩ := p
  refine ⟨B+l+c+1,fun b h => ⟨B,?_,l,?_,c,?_,g,t⟩⟩ <;> change _ < b <;> omega

def AcceptFor (P : LTF.B.Fm) (q x y b : M) :=
  ∃ a, lt a b ∧ ∃ d, lt d b ∧
    ProofAt b (LTF.H.pack 5 [denyFrom P q]) ∧
    ProofAt b (LTF.H.pack 4 [x,num 0,a]) ∧ ProofAt b (LTF.H.pack 4 [y,num 1,d]) ∧
    ProofAt b (LTF.H.pack 5 [impS a (impS d q)])

variable {P : LTF.B.Fm}

theorem AcceptFor.read {q x y b : M} (h : AcceptFor P q x y b) :
    TheoremAt plain (denyFrom P q) ∧ Confirm q x y := by
  obtain ⟨a,_,d,_,p,l,r,t⟩ := h
  exact ⟨p.forget,a,d,l.forget,r.forget,t.forget⟩

theorem accepts {q x y : Nat} (p : TheoremAt plain (denyFrom P q))
    (g : Confirm q x y) (k : Nat) : ∃ b, k ≤ b ∧ AcceptFor P q x y b := by
  obtain ⟨a,d,l,r,t⟩ := g
  obtain ⟨n,hn⟩ := proof_bound p
  obtain ⟨m,hm⟩ := proof_bound l
  obtain ⟨u,hu⟩ := proof_bound r
  obtain ⟨v,hv⟩ := proof_bound t
  let b := k + n + m + u + v + a + d + 1
  have e : a < b ∧ d < b := by unfold b; omega
  exact ⟨b,by unfold b; omega,a,e.1,d,e.2,hn _ (by unfold b; omega),
    hm _ (by unfold b; omega),hu _ (by unfold b; omega),hv _ (by unfold b; omega)⟩

def pack (q x y b : M) := pair x (pair q (pair y b))
def Fields (w q x y : M) := ∃ b, w = pack q x y b
def Matches (P : LTF.B.Fm) (w : M) := ∃ q x y b, w = pack q x y b ∧ AcceptFor P q x y b
abbrev Match (w : M) := Matches head w
def Link (w v : M) := ∃ q x y z, Fields w q x y ∧ Fields v q y z

theorem unique_fields [IsPA M] {w q x y r u v : M}
    (a : Fields w q x y) (b : Fields w r u v) : q = r ∧ x = u ∧ y = v := by
  obtain ⟨_,rfl⟩ := a
  obtain ⟨_,e⟩ := b
  have k := pair_inj e
  have m := pair_inj k.2
  exact ⟨m.1,k.1,(pair_inj m.2).1⟩

/-- An auxiliary certificate needs only the derived denial on the plain
tape. The index family defining PTO continues to use the original checker. -/
structure BoundProofFor (P : LTF.B.Fm) where
  D : Presentation
  valid : TheoremAt plain (denyFrom P (edge D).code)

abbrev BoundProof := BoundProofFor head

def certified (p : Checked) : BoundProof := ⟨p.D,deny p.valid⟩

variable (p : BoundProofFor P)

def tag := (edge p.D).code

theorem threshold (i : Nat) (x y : p.D.Elem) :
    ∃ b, p.D.need i x y ≤ b ∧ (p.D.lt y x → AcceptFor P (tag p) x.val y.val b) := by
  by_cases t : p.D.lt y x
  · obtain ⟨b,h,g⟩ := accepts p.valid (confirm x y t) (p.D.need i x y)
    exact ⟨b,h,fun _ => g⟩
  exact ⟨_,Nat.le_refl _,fun a => (t a).elim⟩

def reserve (i : Nat) (x y : p.D.Elem) := Classical.choose (threshold p i x y)
def need (i : Nat) (x y : p.D.Elem) := pack (tag p) x.val y.val (reserve p i x y)

theorem need_large (i : Nat) (x y : p.D.Elem) : p.D.need i x y ≤ need p i x y := by
  have a : reserve p i x y < pair y.val (reserve p i x y) := snd_lt_pair y.val (reserve p i x y)
  have b := (Presentation.pack_lt x.val (tag p) (pair y.val (reserve p i x y))).2.2
  exact Nat.le_trans (Classical.choose_spec (threshold p i x y)).1
    (Nat.le_of_lt (Nat.lt_trans a b))

theorem need_ok (i : Nat) (x y : p.D.Elem) (l : p.D.lt y x) :
    Matches P (need p i x y) :=
  ⟨_,_,_,_,rfl,(Classical.choose_spec (threshold p i x y)).2 l⟩

theorem need_link (i : Nat) (x y z : p.D.Elem) :
    Link (need p i x y) (need p (i+1) y z) :=
  ⟨_,_,_,_,⟨_,rfl⟩,⟨_,rfl⟩⟩

end
end YarnI3.Universal
