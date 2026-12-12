import ZInduction
/-! A single countable family of tasks. No effectiveness or bound on
    the sizes of the external finite lists is required. -/
set_option autoImplicit false
namespace Zerm
open FiniteTypes (Lev VN Ctx)
open ZOmega (Op)

structure Book (α : Type) where
  page : Nat → List α
  full : ∀ a, ∃ n, ∀ i, n ≤ i → a ∈ page i

namespace Book
variable {α β γ : Type}
def nat : Book Nat :=
  ⟨List.range,fun n => ⟨n+1,fun _ h => List.mem_range.mpr h⟩⟩
def levels : Book Lev := ⟨ZOmega.Enum.levels,ZOmega.Enum.reaches⟩
def ops : Book Op :=
  ⟨fun _ => ZOmega.Enum.ops,by intro a;refine ⟨0,?_⟩;intro i h;cases a <;> simp [ZOmega.Enum.ops]⟩

def both (a : Book α) (b : Book β) : Book (α × β) where
  page i := (a.page i).flatMap fun x => (b.page i).map (x,·)
  full := by
    rintro ⟨x,y⟩
    obtain ⟨l,k⟩ := a.full x
    obtain ⟨s,t⟩ := b.full y
    exact ⟨max l s,fun i h => List.mem_flatMap.mpr
      ⟨x,k i (by omega),List.mem_map.mpr ⟨y,t i (by omega),rfl⟩⟩⟩

def dep (a : Book α) {β : α → Type} (b : ∀ x, Book (β x)) : Book (Sigma β) where
  page i := (a.page i).flatMap fun x => ((b x).page i).map (Sigma.mk x)
  full := by
    rintro ⟨x,y⟩
    obtain ⟨l,k⟩ := a.full x
    obtain ⟨s,t⟩ := (b x).full y
    exact ⟨max l s,fun i h => List.mem_flatMap.mpr
      ⟨x,k i (by omega),List.mem_map.mpr ⟨y,t i (by omega),rfl⟩⟩⟩

def via (a : Book α) (f : α → β) (h : ∀ y, ∃ x, f x = y) : Book β where
  page i := (a.page i).map f
  full y := by
    obtain ⟨x,rfl⟩ := h y
    obtain ⟨n,t⟩ := a.full x
    exact ⟨n,fun i h => List.mem_map.mpr ⟨x,t i h,rfl⟩⟩

def orB (a : Book α) (b : Book β) : Book (Sum α β) where
  page i := (a.page i).map Sum.inl ++ (b.page i).map Sum.inr
  full := by
    intro x
    cases x with
    | inl y =>
      obtain ⟨n,t⟩ := a.full y
      exact ⟨n,fun i h => List.mem_append_left _ (List.mem_map.mpr ⟨y,t i h,rfl⟩)⟩
    | inr y =>
      obtain ⟨n,t⟩ := b.full y
      exact ⟨n,fun i h => List.mem_append_right _ (List.mem_map.mpr ⟨y,t i h,rfl⟩)⟩

def lists (a : Book α) : Nat → List (List α)
  | 0 => [[]]
  | i+1 => [] :: (a.page i).flatMap (fun x => (lists a i).map (x::·))

def list (a : Book α) : Book (List α) where
  page := a.lists
  full x := by
    induction x with
    | nil =>
      refine ⟨0,?_⟩
      intro i _; cases i <;> exact List.mem_cons_self
    | cons x l ih =>
      obtain ⟨n,t⟩ := a.full x
      obtain ⟨m,u⟩ := ih
      refine ⟨max n m+1,?_⟩
      rintro (_|i) h
      · omega
      · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨x,t i (by omega),List.mem_map.mpr ⟨l,u i (by omega),rfl⟩⟩)

def assign : (g : Ctx) → Book (VN g → Nat)
  | [] =>
    ⟨fun _ => [fun i => nomatch i], by
      intro x
      refine ⟨0,?_⟩
      intro _ _
      rw [List.mem_singleton]
      funext i; cases i⟩
  | .n::g =>
    (nat.both (assign g)).via (fun a => FiniteTypes.assign a.2 a.1)
      (fun f => ⟨(f .z,fun i => f (.s i)),by funext i;cases i <;> rfl⟩)
  | .pwr k::g => (assign g).via (fun f => fun | .s i => f i)
      (fun f => ⟨fun i => f (.s i),by funext i; cases i;rfl⟩)

def forms (g : Ctx) : Book (ZOmega.Form g) where
  page := ZOmega.Enum.forms g
  full a := by
    obtain ⟨n,h⟩ := ZOmega.Enum.covers a
    refine ⟨n,?_⟩
    intro i hi
    have k := h (h:=g) (fun v => v) i hi
    rwa [ZOmega.Form.ident _ _ (by intros;rfl)] at k

def calcB : Book Calc :=
  (((nat.orB nat).orB ((ops.both (nat.both nat)).orB nat)).orB
    (levels.list.dep (fun g => (forms (.n::g)).both ((assign g).both nat)))).via
      (fun
       | .inl (.inl (.inl i)) => .num i
       | .inl (.inl (.inr i)) => .succ i
       | .inl (.inr (.inl (op,i,j))) => .bin op i j
       | .inl (.inr (.inr _)) => .zero
       | .inr ⟨_,a,ρ,i⟩ => .find a ρ i)
      (by
        intro a;cases a with
        | zero => exact ⟨.inl (.inr (.inr 0)),rfl⟩
        | num i => exact ⟨.inl (.inl (.inl i)),rfl⟩
        | succ i => exact ⟨.inl (.inl (.inr i)),rfl⟩
        | bin op i j => exact ⟨.inl (.inr (.inl (op,i,j))),rfl⟩
        | find a ρ i => exact ⟨.inr ⟨_,a,ρ,i⟩,rfl⟩)

def atoms (n : Nat) : List Syn :=
  (List.range n).flatMap fun i => (List.range n).flatMap fun j =>
    [.rel .line i j,.rel .earlier i j,.rel .base i j,.rel .eqN i j,.rel .ltN i j,.edge i j,
     .rel (.field .left) i j,.rel (.field .right) i j,
     .rel (.field (.out .add)) i j,.rel (.field (.out .sub)) i j,
     .rel (.field (.out .mul)) i j,.rel (.field (.out .pow)) i j,
     .rel (.field (.out .div)) i j,.rel (.field (.out .mod)) i j]
def syns : Nat → List Syn
  | 0 => atoms 0
  | n+1 =>
    let s := syns n
    atoms (n+1) ++ (s.map Syn.flip ++ (s.map Syn.some ++
      s.flatMap (fun a => s.map (Syn.both a))))

theorem synAtom {n : Nat} {a} (h : a ∈ atoms n) : a ∈ syns n := by
  cases n
  · exact h
  · exact List.mem_append_left _ h

def syn : Book Syn where
  page := syns
  full a := by
    induction a with
    | rel r i j =>
      refine ⟨max i j+1,?_⟩
      intro n h
      apply synAtom
      refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
        List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩⟩
      cases r with
      | field f =>
        cases f with
        | out o => cases o <;> simp
        | _ => simp
      | _ => simp
    | edge i j =>
      refine ⟨max i j+1,?_⟩
      intro n h
      exact synAtom (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
        List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),by simp⟩⟩)
    | flip a ih =>
      obtain ⟨n,f⟩ := ih
      refine ⟨n+1,?_⟩
      rintro (_|i) h
      · omega
      · exact List.mem_append_right _ (List.mem_append_left _
          (List.mem_map.mpr ⟨a,f i (by omega),rfl⟩))
    | some a ih =>
      obtain ⟨n,f⟩ := ih
      refine ⟨n+1,?_⟩
      rintro (_|i) h
      · omega
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
          (List.mem_map.mpr ⟨a,f i (by omega),rfl⟩)))
    | both a b il ir =>
      obtain ⟨m,f⟩ := il
      obtain ⟨n,g⟩ := ir
      refine ⟨max m n+1,?_⟩
      rintro (_|i) h
      · omega
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨a,f i (by omega),List.mem_map.mpr ⟨b,g i (by omega),rfl⟩⟩)))
end Book
end Zerm
