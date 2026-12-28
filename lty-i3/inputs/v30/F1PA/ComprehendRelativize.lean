import F1PA.ComprehendAgreement
namespace F1PA.Labels
open F1PA.Reading
open LTF.A.Model
open Board
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X Y Z M I J : Type} {n : Nat}
namespace Cut

variable {A : Space X} {E : Block A Z} {Γ : Slots I X} {u v x y z a b c d : X}
variable [Ops M] {K : Chain A M}


abbrev Seg (A : Space X) (c : X) := {x // A.below x c}
def Space.board (A : Space X) (c : X) : Board (Seg A c) :=
  ⟨fun x y => A.child x.val y.val, fun t x y => A.read t.val x.val y.val⟩

def Chain.inc {i : M} (h : lt i K.last) : Seg A (K.y i) → Seg A (K.y (S i)) :=
  fun x => ⟨x.val,K.grow _ h _ x.property⟩

def Block.rel (E : Block A Z) (c : X) (p : Z) : Seg A c → Seg A c → Prop :=
  fun x y => E.test c p x.val y.val

def unbox (s : Vars (Seg A c) n) : Vars X n := fun i => (s i).val
theorem unbox_bind (s : Vars (Seg A c) n) (x : Seg A c) :
    unbox (bind s x) = bind (unbox s) x.val := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

variable {f : Seg A c → Seg A d}
theorem terms (g : ∀ x, (f x).val = x.val)
    {a : Vars (Seg A c) n → Seg A c} {b : Vars (Seg A d) n → Seg A d} (h : Parallel f a b) :
    ∃ T : Term (Seg A c) X n, At T ∧
      (∀ s, T Subtype.val (unbox s) = (a s).val) ∧
      (∀ s, T Subtype.val (unbox s) = (b s).val) := by
  cases h with
  | pos i => exact ⟨_,.var i,fun _ => rfl,fun _ => rfl⟩
  | lit x => exact ⟨_,.lit x,fun _ => rfl,fun _ => (g _).symm⟩

theorem universal {F : Vars (Seg A c) n → Seg A c → Prop} {G : Vars X (n+1) → Prop}
    (e : ∀ s, F (base s) (s 0) ↔ G (unbox s)) (s : Vars (Seg A c) n) :
    (∀ x, F s x) ↔ ∀ x, A.below x c → G (bind (unbox s) x) := by
  have a (x : Seg A c) : F s x ↔ G (bind (unbox s) x.val) := by
    rw [← unbox_bind]
    exact e (bind s x)
  exact ⟨fun h x b => (a ⟨x,b⟩).mp (h _),fun h x => (a _).mpr (h _ x.property)⟩

theorem somevar {F : Vars (Seg A c) n → Seg A c → Prop} {G : Vars X (n+1) → Prop}
    (e : ∀ s, F (base s) (s 0) ↔ G (unbox s)) (s : Vars (Seg A c) n) :
    (∃ x, F s x) ↔ ∃ x, A.below x c ∧ G (bind (unbox s) x) := by
  have a (x : Seg A c) : F s x ↔ G (bind (unbox s) x.val) := by
    rw [← unbox_bind]
    exact e (bind s x)
  exact ⟨fun ⟨x,h⟩ => ⟨x.val,x.property,(a x).mp h⟩,
    fun ⟨x,b,h⟩ => ⟨⟨x,b⟩,(a ⟨x,b⟩).mpr h⟩⟩

theorem relativize (g : ∀ x, (f x).val = x.val)
    {P : Vars (Seg A c) n → Prop} {Q : Vars (Seg A d) n → Prop} {p : Z}
    (h : (A.board c).Mirror (A.board d) f (E.rel c p) (E.rel d p) P Q) :
    ∃ T : Formula (Seg A c) X Z n, Test E T ∧
      (∀ s, P s ↔ T Subtype.val (unbox s) c p) ∧
      (∀ s, Q s ↔ T Subtype.val (unbox s) d p) := by
  induction h with
  | id a b =>
    obtain ⟨_,a,a₁,a₂⟩ := terms g a
    obtain ⟨_,b,b₁,b₂⟩ := terms g b
    refine ⟨_,.eq a b,?_,?_⟩
    · intro s
      rw [a₁,b₁]
      exact Subtype.ext_iff
    · intro s
      rw [a₂,b₂]
      exact Subtype.ext_iff
  | mem a b =>
    obtain ⟨_,a,a₁,a₂⟩ := terms g a
    obtain ⟨_,b,b₁,b₂⟩ := terms g b
    refine ⟨_,.mem a b,?_,?_⟩
    · intro s
      rw [a₁,b₁]
      rfl
    · intro s
      rw [a₂,b₂]
      rfl
  | tri a b r =>
    obtain ⟨_,a,a₁,a₂⟩ := terms g a
    obtain ⟨_,b,b₁,b₂⟩ := terms g b
    obtain ⟨_,r,r₁,r₂⟩ := terms g r
    refine ⟨_,.tri a b r,?_,?_⟩
    · intro s
      rw [a₁,b₁,r₁]
      rfl
    · intro s
      rw [a₂,b₂,r₂]
      rfl
  | extra a b =>
    obtain ⟨_,a,a₁,a₂⟩ := terms g a
    obtain ⟨_,b,b₁,b₂⟩ := terms g b
    refine ⟨_,.atom a b,?_,?_⟩
    · intro s
      rw [a₁,b₁]
      rfl
    · intro s
      rw [a₂,b₂]
      rfl
  | neg _ u =>
    obtain ⟨_,a,r,s⟩ := u
    exact ⟨_,.neg a,fun i => not_congr (r i),fun i => not_congr (s i)⟩
  | both _ _ u v =>
    obtain ⟨_,a,r,s⟩ := u
    obtain ⟨_,b,t,w⟩ := v
    exact ⟨_,.both a b,fun i => and_congr (r i) (t i),fun i => and_congr (s i) (w i)⟩
  | either _ _ u v =>
    obtain ⟨_,a,r,s⟩ := u
    obtain ⟨_,b,t,w⟩ := v
    exact ⟨_,.either a b,fun i => or_congr (r i) (t i),fun i => or_congr (s i) (w i)⟩
  | iff _ _ u v =>
    obtain ⟨_,a,r,s⟩ := u
    obtain ⟨_,b,t,w⟩ := v
    exact ⟨_,.iff a b,fun i => iff_congr (r i) (t i),fun i => iff_congr (s i) (w i)⟩
  | arr _ _ u v =>
    obtain ⟨_,a,r,s⟩ := u
    obtain ⟨_,b,t,w⟩ := v
    exact ⟨_,.arr a b,fun i => imp_congr (r i) (t i),fun i => imp_congr (s i) (w i)⟩
  | @ex n a b _ u =>
    obtain ⟨T,k,r,s⟩ := u
    exact ⟨_,.ex k,somevar (F:=a) (G:=fun i => T Subtype.val i _ _) r,
      somevar (F:=b) (G:=fun i => T Subtype.val i _ _) s⟩
  | @all n a b _ u =>
    obtain ⟨T,k,r,s⟩ := u
    exact ⟨_,.all k,universal (F:=a) (G:=fun i => T Subtype.val i _ _) r,
      universal (F:=b) (G:=fun i => T Subtype.val i _ _) s⟩

end Cut
end
end F1PA.Labels
