import F1PA.ProtectLook
/-! Local conjugation and the refusal prefix. The local row Q
is never applied to the whole T column in this direction. -/
namespace F1PA.Protect
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {M W X Y : Type} [Ops M]
variable {k n m g d h t : M} {x y z u : W}


open F1PA.Reading F1PA.Reading.Rays

structure Push (R : Rays M) where
  apply : R.Row → R.Row → R.Row
  row : ∀ a b i, R.row (apply a b) (R.row a i) = R.row a (R.row b i)
  fixed : ∀ a b i, R.fixes b i → R.fixes (apply a b) (R.row a i)
  weak : ∀ q {i j}, le i j → le (R.row q i) (R.row q j)

namespace Push
variable {R : Rays M} (P : Push R) {U V : M → M} {H : M}
include P

/-- Formula (1) persists even on an initial segment,
with independently selected position witnesses. -/
theorem edge [IsPA M] (q : R.Row) (e : R.Edge H U V) (limit : lt (R.row q (V H)) R.cap) :
    R.Edge H (R.row q ∘ U) (R.row q ∘ V) := by
  have c := P.weak q (e.rising _ _ (zero_le _) (le_refl _))
  refine ⟨fun i j a b => P.weak q (e.rising i j a b),limit,
    R.strict_row q _ _ e.apart (lt_of_le_of_lt c limit),
    fun i lo => P.weak q (e.front _ lo),?_⟩
  intro a r
  obtain ⟨d,f,k,l⟩ := e.lift a r
  refine ⟨P.apply q d,P.fixed _ _ _ f,?_,?_⟩
  · intro i w
    simp only [Function.comp_apply,P.row,k i w]
  simp only [Function.comp_apply,P.row]
  exact P.weak _ l

end Push

namespace Look
variable (L : Look M)

def A (w q : L.rays.Row) := L.rays.row q ∘ L.rays.row w ∘ L.O
def C (w q : L.rays.Row) := L.rays.row q ∘ L.rays.row w ∘ L.PO

structure Prefix (P : Push L.rays) (w q : L.rays.Row) : Prop where
  arrived : ∀ j, le j L.b → L.rays.row (P.apply q w) (L.T j) = L.A w q j
  image : L.rays.Edge L.b (L.A w q) (L.C w q)
  early : lt (L.C w q L.b) (L.T (S L.b))

variable [IsPA M] (P : Push L.rays)
theorem prefix_move (e : L.rays.Edge L.b L.O L.PO) (w : {w // L.valid w}) :
    ∃ q, L.rays.fixes q (L.O (num 0)) ∧
      (∀ i, le i L.b → L.rays.row q (L.O i) = L.T i) ∧
      L.rays.survives (L.asDir q) (L.T (S (num 1))) ∧ L.Prefix P w.val q := by
  obtain ⟨q,f,h,r,k⟩ := L.backward w
  have v := lt_trans w.property.2.2 (L.edge.inside L.two_le)
  have b := lt_trans k (L.edge.inside (succ_le_of_lt L.above))
  have u := P.edge q (P.edge _ e v) b
  refine ⟨q,f,h,r,?_,u,k⟩
  intro j l
  rw [←h _ l,P.row]
  rfl

end Look
end
end F1PA.Protect
