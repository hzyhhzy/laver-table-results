import Unprovable

/-! The extended tableau is closed under changing the free variables.
    We will use this to read a countable Henkin diagram in a chain of
    increasing finite contexts. -/
set_option autoImplicit false
namespace FiniteTypes
open Lev
variable {g h l : Ctx} {i k : Lev} {Γ : Hyps g}

def Cap.ren (ρ : Ren g h) : Cap g → Cap h
  | .zero => .zero
  | .var x => .var (ρ x)
  | .more a => .more (ren ρ a)
  | .exp a => .exp (ren ρ a)
  | .join a b => .join (ren ρ a) (ren ρ b)

theorem Cap.natural (ρ : Ren g h) (b : Cap g) (v : VN h → Nat) :
    (b.ren ρ).val v = b.val (fun x => v (ρ x)) := by
  induction b <;> simp_all only [Cap.ren,Cap.val]

theorem Total.ren {b : Cap g} {a : Numeric (n::g)} (e : Total b a) (ρ : Ren g h) :
    Total (b.ren ρ) (fun v => a (fun x => v (lift n ρ x))) := by
  intro v
  obtain ⟨x,l,m⟩ := e (fun i => v (ρ i))
  refine ⟨x,by rw [Cap.natural];exact l,?_⟩
  have eq : (fun i => assign v x (lift n ρ i)) = assign (fun i => v (ρ i)) x := by
    funext i; cases i <;> rfl
  exact (congrArg a eq).mpr m

theorem Form.comm (a : Form g) (ρ : Ren g h) (k : Lev) :
    (a.up k).ren (lift k ρ) = (a.ren ρ).up k := by
  rw [Form.liftUp,Form.up,Form.comp _ _ _ (fun v => V.s (ρ v)) (by intros; rfl)]

theorem Form.vcomm (a : Form (k::g)) (x : V g k) (ρ : Ren g h) :
    (a.atV x).ren ρ = (a.ren (lift k ρ)).atV (ρ x) := by
  let τ : Ren (k::g) h := fun v => ρ (plug x v)
  rw [atV,atV,comp _ _ _ τ (by intros; rfl),comp _ _ _ τ]
  intro i v; cases v <;> rfl

theorem Form.keep_comm (a : Form (k::g)) (ρ : Ren g h) (i : Lev) :
    (a.ren (keepArg k i)).ren (lift k (lift i ρ)) =
      (a.ren (lift k ρ)).ren (keepArg k i) := by
  let τ : Ren (k::g) (k::i::h) := fun x => keepArg k i (lift k ρ x)
  rw [comp _ _ _ τ,comp _ _ _ τ (by intros; rfl)]
  intro j v;cases v <;> rfl

theorem map_more (Γ : Hyps g) (k) (ρ : Ren g h) :
    (more k Γ).map (Form.ren (lift k ρ)) = more k (Γ.map (Form.ren ρ)) := by
  simp only [more,List.map_map,Function.comp_def,Form.comm]

theorem in_ren {a : Form g} (ρ : Ren g h) (m : a ∈ Γ) :
    a.ren ρ ∈ Γ.map (Form.ren ρ) := List.mem_map.mpr ⟨_,m,rfl⟩

theorem Refute.reindex (d : Refute Γ) (ρ : Ren g h) :
    Refute (Γ.map (Form.ren ρ)) := by
  induction d generalizing h with
  | clash a i j => exact .clash (a.ren ρ) (in_ren ρ i) (in_ren ρ j)
  | cut a _ _ l r => exact .cut (a.ren ρ) (l ρ) (r ρ)
  | thin e _ u =>
    refine .thin ?_ (u ρ)
    intro a i
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp i
    exact in_ren ρ (e b h)
  | @dn _ _ a i _ u => exact .dn (a:=a.ren ρ) (in_ren ρ i) (u ρ)
  | @pair _ _ a b i _ u => exact .pair (a:=a.ren ρ) (b:=b.ren ρ) (in_ren ρ i) (u ρ)
  | @branch _ _ a b i _ _ u v =>
    exact .branch (a:=a.ren ρ) (b:=b.ren ρ) (in_ren ρ i) (u ρ) (v ρ)
  | @fresh _ k _ a i _ u =>
    have l := u (lift k ρ)
    rw [List.map_cons,map_more] at l
    exact .fresh (a:=a.ren (lift k ρ)) (in_ren ρ i) l
  | @useAt _ k _ a x i _ u =>
    have l := u ρ
    rw [List.map_cons,Form.ren,Form.vcomm] at l
    exact .useAt (a:=a.ren (lift k ρ)) (ρ x) (in_ren ρ i) l
  | nonempty k _ u =>
    have l := u (lift k ρ)
    rw [map_more] at l
    exact .nonempty k l
  | arithmetic u =>
    exact .arithmetic fun v p q => u (fun i => v (ρ i))
      (fun a i => p (fun w => a (fun x => w (ρ x))) (in_ren ρ i))
      (fun a i => q (fun w => a (fun x => w (ρ x))) (in_ren ρ i))
  | number b a t _ d =>
    have l := d (lift n ρ)
    rw [List.map_cons,map_more] at l
    exact .number _ _ (t.ren ρ) l
  | replace a x y i j _ u =>
    have l := u ρ
    have hj := in_ren ρ j
    rw [List.map_cons,Form.vcomm] at l
    rw [Form.vcomm] at hj
    exact .replace (a.ren (lift n ρ)) (ρ x) (ρ y) (in_ren ρ i) hj l
  | zero _ u =>
    have l := u (lift n ρ)
    rw [List.map_cons,map_more] at l;exact .zero l
  | succ x _ u =>
    have l := u (lift n ρ)
    rw [List.map_cons,map_more] at l;exact .succ (ρ x) l
  | pred x _ u =>
    have l := u (lift n ρ)
    rw [List.map_cons,map_more] at l;exact .pred (ρ x) l
  | induction a x i _ _ u v =>
    have hi := in_ren ρ i
    rw [Form.ren,Form.vcomm] at hi
    have l := u (lift n ρ)
    have r := v (lift n (lift n ρ))
    rw [List.map_cons,List.map_cons,map_more] at l
    rw [List.map_cons,List.map_cons,List.map_cons,map_more,map_more,Form.comm] at r
    simp only [Form.ren,Form.keep_comm] at r
    exact .induction (a.ren (lift n ρ)) (ρ x) hi l r
  | @collect _ k _ a _ u =>
    have l := u (lift (pwr k) ρ)
    rw [List.map_cons,map_more] at l
    simp only [setDef,Form.all,Form.iffF,Form.imp,Form.ren,Form.keep_comm] at l
    exact .collect (a.ren (lift k ρ)) l
  | ext x y u m p q =>
    exact .ext (ρ x) (ρ y) (ρ u) (in_ren ρ m) (in_ren ρ p) (in_ren ρ q)

end FiniteTypes
