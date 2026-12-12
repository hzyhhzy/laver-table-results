import Language

/-! Finite lists covering every formula eventually, even if the ambient
    list of variables grows at an arbitrary speed. -/
set_option autoImplicit false
namespace ZOmega
open FiniteTypes (Lev V VN Ren Ctx wk lift plug keepArg)
open FiniteTypes.Lev
variable {g h l : Ctx} {k : Lev}

theorem Tm.ident (t : Tm g) (ρ : Ren g g) (e : ∀ {i} (v : V g i), ρ v = v) :
    t.ren ρ = t := by
  induction t <;> simp_all only [ren]

theorem Tm.comp (t : Tm g) (ρ : Ren g h) (σ : Ren h l) (τ : Ren g l)
    (e : ∀ {i} (v : V g i), σ (ρ v) = τ v) : (t.ren ρ).ren σ = t.ren τ := by
  induction t <;> simp_all only [ren]

theorem Form.ident (a : Form g) (ρ : Ren g g) (e : ∀ {i} (v : V g i), ρ v = v) :
    a.ren ρ = a := by
  induction a with
  | ar t => cases t <;> simp only [ren,Test.ren,Tm.ident _ ρ e]
  | mem => simp only [ren,e]
  | neg _ ih => rw [ren,ih ρ e]
  | conj _ _ h k => rw [ren,h ρ e,k ρ e]
  | ex k _ ih =>
    rw [ren,ih (lift k ρ)]
    intro i v; cases v with
    | z => rfl
    | s w => exact congrArg V.s (e w)

theorem Form.comp (a : Form g) (ρ : Ren g h) (σ : Ren h l) (τ : Ren g l)
    (e : ∀ {i} (v : V g i), σ (ρ v) = τ v) :
    (a.ren ρ).ren σ = a.ren τ := by
  induction a generalizing h l with
  | ar t => cases t <;> simp only [ren,Test.ren,Tm.comp _ ρ σ τ e]
  | mem => simp only [ren,e]
  | neg _ ih => rw [ren,ren,ih ρ σ τ e,ren]
  | conj _ _ m n => rw [ren,ren,m ρ σ τ e,n ρ σ τ e,ren]
  | ex k _ ih =>
    rw [ren,ren,ren,ih (lift k ρ) (lift k σ) (lift k τ)]
    intro i v; cases v with
    | z => rfl
    | s w => exact congrArg V.s (e w)

theorem Form.vcomm (a : Form (k::g)) (x : V g k) (ρ : Ren g h) :
    (a.atV x).ren ρ = (a.ren (lift k ρ)).atV (ρ x) := by
  let τ : Ren (k::g) h := fun v => ρ (plug x v)
  rw [atV,atV,comp _ _ _ τ (by intros; rfl),comp _ _ _ τ]
  intro i v; cases v <;> rfl

theorem Form.pop (a : Form (k::g)) : (a.ren (keepArg k k)).atV .z = a := by
  rw [atV,comp _ _ _ (fun v => v),ident _ _ (by intros;rfl)]
  intro i v; cases v <;> rfl

namespace Enum
def levels : Nat → List Lev
  | 0 => [n]
  | r+1 => n::(levels r).map pwr

theorem reaches (k : Lev) : ∃ b : Nat, ∀ i, b ≤ i → k ∈ levels i := by
  induction k with
  | n =>
    refine ⟨0,fun i _ => ?_⟩
    cases i <;> simp [levels]
  | pwr k ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+1,?_⟩
    intro i hi
    cases i with
    | zero => omega
    | succ i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hb i (by omega),rfl⟩)

def vars : (g : Ctx) → (k : Lev) → List (V g k)
  | [], _ => []
  | u::g, k =>
    let old := (vars g k).map (fun v => V.s (j:=u) v)
    if h : u = k then (show V (u::g) k from h ▸ V.z)::old else old

theorem occurs (x : V g k) : x ∈ vars g k := by
  induction x with
  | z => simp [vars]
  | s v ih =>
    simp only [vars]
    split
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact List.mem_map.mpr ⟨_,ih,rfl⟩

def ops := [Op.add,.sub,.mul,.pow,.div,.mod]
def terms (g : Ctx) : Nat → List (Tm g)
  | 0 => Tm.zero :: (vars g n).map Tm.v
  | i+1 =>
    let s := terms g i
    Tm.zero :: ((vars g n).map Tm.v ++ (s.map Tm.succ ++
      ops.flatMap (fun o => s.flatMap fun x => s.map (Tm.bin o x))))

theorem term (x : Tm g) :
    ∃ b : Nat, ∀ {h : Ctx} (ρ : Ren g h) (i), b ≤ i → x.ren ρ ∈ terms h i := by
  induction x with
  | zero =>
    refine ⟨0,?_⟩; intro h ρ i _; cases i <;> simp [Tm.ren,terms]
  | v x =>
    refine ⟨0,?_⟩; intro h ρ i _
    cases i with
    | zero => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,occurs (ρ x),rfl⟩)
    | succ i => exact List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨_,occurs (ρ x),rfl⟩))
  | succ x ih =>
    obtain ⟨b,u⟩ := ih
    refine ⟨b+1,?_⟩; intro h ρ i hi
    cases i with
    | zero => omega
    | succ i =>
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨_,u ρ i (by omega),rfl⟩)))
  | bin o x y left right =>
    obtain ⟨b,u⟩ := left
    obtain ⟨c,v⟩ := right
    refine ⟨max b c+1,?_⟩; intro h ρ i hi
    cases i with
    | zero => omega
    | succ i =>
      have m : o ∈ ops := by cases o <;> simp [ops]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨o,m,List.mem_flatMap.mpr
          ⟨_,u ρ i (by omega),List.mem_map.mpr ⟨_,v ρ i (by omega),rfl⟩⟩⟩)))

def atoms (g : Ctx) (i : Nat) : List (Form g) :=
  let s := terms g i
  (s.flatMap fun x => s.flatMap fun y =>
    [Form.ar (.eq x y),.ar (.lt x y),.ar (.ne x y)]) ++
  (levels i).flatMap (fun k => (vars g (pwr k)).flatMap fun y => (vars g k).map (Form.mem y))

def forms (g : Ctx) : Nat → Hyps g
  | 0 => atoms g 0
  | i+1 =>
    let s := forms g i
    atoms g (i+1) ++ (s.map Form.neg ++
      ((s.flatMap fun a => s.map (Form.conj a)) ++
        (levels i).flatMap (fun k => (forms (k::g) i).map (Form.ex k))))

theorem atomic {a : Form g} {i : Nat} (m : a ∈ atoms g i) : a ∈ forms g i := by
  cases i with
  | zero => exact m
  | succ i => exact List.mem_append_left _ m

theorem covers (a : Form g) :
    ∃ b : Nat, ∀ {h : Ctx} (ρ : Ren g h) (i), b ≤ i → a.ren ρ ∈ forms h i := by
  induction a with
  | ar t =>
    cases t with
    | eq x y | lt x y | ne x y =>
      obtain ⟨b,u⟩ := term x
      obtain ⟨c,v⟩ := term y
      refine ⟨max b c,?_⟩; intro h ρ i hi
      exact atomic (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨_,u ρ i (by omega),List.mem_flatMap.mpr ⟨_,v ρ i (by omega),
          by simp [Form.ren,Test.ren]⟩⟩))
  | @mem _ k y x =>
    obtain ⟨b,u⟩ := reaches k
    refine ⟨b,?_⟩; intro h ρ i hi
    exact atomic (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_,u _ hi,List.mem_flatMap.mpr ⟨_,occurs (ρ y),List.mem_map.mpr ⟨_,occurs (ρ x),rfl⟩⟩⟩))
  | neg x ih =>
    obtain ⟨b,u⟩ := ih
    refine ⟨b+1,?_⟩; intro h ρ i hi
    cases i with
    | zero => omega
    | succ i =>
      exact List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨_,u ρ i (by omega),rfl⟩))
  | conj x y left right =>
    obtain ⟨b,u⟩ := left
    obtain ⟨c,v⟩ := right
    refine ⟨max b c+1,?_⟩; intro h ρ i hi
    cases i with
    | zero => omega
    | succ i =>
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨_,u ρ i (by omega),List.mem_map.mpr ⟨_,v ρ i (by omega),rfl⟩⟩)))
  | ex k x ih =>
    obtain ⟨b,u⟩ := reaches k
    obtain ⟨c,v⟩ := ih
    refine ⟨max b c+1,?_⟩; intro h ρ i hi
    cases i with
    | zero => omega
    | succ i =>
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr
          ⟨_,u i (by omega),List.mem_map.mpr ⟨_,v (lift k ρ) i (by omega),rfl⟩⟩)))

end Enum
end ZOmega
