import Model
import NamesOfTerms

/-! Truth in the term model is membership in the complete diagram.
    Every finite tuple of parameters can be represented at a common stage. -/
set_option autoImplicit false
namespace ZOmega.Henkin
open FiniteTypes (Lev V VN Ren Ctx wk lift plug keepArg)
open FiniteTypes.Lev
variable {g h : Ctx} {i j : Nat} {k : Lev}

noncomputable def M : Model := ⟨Carrier,zero,suc,op,mem⟩
noncomputable def env (i : Nat) : M.Env (CtxAt i) := fun v => token v
noncomputable def quoteAt (ρ : Ren g (CtxAt i)) : M.Env g := fun v => token (ρ v)

theorem represent (e : M.Env g) :
    ∃ i, ∃ ρ : Ren g (CtxAt i), @quoteAt g i ρ = @e := by
  induction g with
  | nil =>
    let σ : Ren [] (CtxAt 0) := fun v => nomatch v
    refine ⟨0,σ,?_⟩
    funext k v; cases v
  | cons k g ih =>
    obtain ⟨i,ρ,u⟩ := ih (fun v => e (.s v))
    obtain ⟨j,l,y,hy⟩ := expressAfter i (e (i:=k) .z)
    let σ : Ren (k::g) (CtxAt j) := fun v => match v with
      | .z => y
      | .s v => emb l (ρ v)
    refine ⟨j,σ,?_⟩
    funext m v; cases v with
    | z => exact hy
    | s v =>
      have h := congrArg (fun f : M.Env g => f v) u
      exact (token_up l (ρ v)).trans h

theorem evalAt (a : Tm g) (ρ : Ren g (CtxAt i)) :
    M.val (quoteAt ρ) a = val (a.ren ρ) := by
  induction a with
  | v v => exact (val_var _).symm
  | zero => exact (val_zero _).symm
  | succ a ih => rw [Model.val,Tm.ren,ih,val_succ];rfl
  | bin o a b u v => rw [Model.val,Tm.ren,u,v,val_bin];rfl

theorem atomAt (a : Test g) (ρ : Ren g (CtxAt i)) :
    M.test (quoteAt ρ) a ↔ Yes (.ar (a.ren ρ)) := by
  cases a with
  | eq x y => rw [Model.test,evalAt,evalAt];exact val_eq _ _
  | ne x y => rw [Model.test,evalAt,evalAt];exact (neq _ _).symm
  | lt x y => rw [Model.test,evalAt,evalAt];exact (less _ _).symm

noncomputable def bindAt (ρ : Ren g (CtxAt i)) (u : i ≤ j) (x : V (CtxAt j) k) :
    Ren (k::g) (CtxAt j) :=
  fun v => plug x (lift k (emb u) (lift k ρ v))

theorem bind_form (a : Form (k::g)) (ρ : Ren g (CtxAt i)) (u : i ≤ j) (x : V (CtxAt j) k) :
    inst (a.ren (lift k ρ)) u x = a.ren (bindAt ρ u x) := by
  unfold inst Form.atV
  let τ : Ren (k::g) (k::CtxAt j) := fun v => lift k (emb u) (lift k ρ v)
  rw [Form.comp a _ _ τ (by intros;rfl),Form.comp _ _ _ (bindAt ρ u x) (by intros;rfl)]

theorem bind_env (ρ : Ren g (CtxAt i)) (u : i ≤ j) (x : V (CtxAt j) k) :
    @quoteAt (k::g) j (bindAt ρ u x) = @Model.push g k M (quoteAt ρ) (token x) := by
  funext l v;cases v with
  | z => rfl
  | s v => exact token_up u (ρ v)

theorem truth (a : Form g) (ρ : Ren g (CtxAt i)) :
    M.sat a (quoteAt ρ) ↔ Yes (a.ren ρ) := by
  induction a generalizing i with
  | ar a => exact atomAt a ρ
  | mem y x => exact mem_token _ _
  | neg a ih => rw [Model.sat,Form.ren,inv,ih]
  | conj a b u v => rw [Model.sat,Form.ren,pair,u,v]
  | @ex g k a ih =>
    rw [Model.sat,Form.ren,existsY]
    constructor
    · rintro ⟨y,s⟩
      obtain ⟨j,u,x,rfl⟩ := expressAfter i y
      refine ⟨j,u,x,?_⟩
      rw [bind_form,←ih,bind_env]
      exact s
    · rintro ⟨j,u,x,s⟩
      rw [bind_form,←ih,bind_env] at s
      exact ⟨token x,s⟩

theorem truthAt (a : Form (CtxAt i)) : M.sat a (env i) ↔ Yes a := by
  have h := truth a (fun v => v)
  rw [Form.ident a _ (by intros;rfl)] at h
  exact h

theorem allSets (a : Form (k::g)) (e : M.Env g) :
    ∃ Y : M.D (pwr k), ∀ x, M.mem k Y x ↔ M.sat a (M.push e x) := by
  obtain ⟨i,ρ,he⟩ := represent e
  rw [←he]
  have z := (truthAt _).mpr (concept (a.ren (lift k ρ)))
  obtain ⟨y,u⟩ := z
  refine ⟨y,fun x => ?_⟩
  have h := (M.sat_def _ _ _).mp u x
  rw [Model.sat_ren] at h
  have eq : (fun {l} (v : V (k::g) l) => M.push (env i) x (lift k ρ v)) =
      @Model.push g k M (quoteAt ρ) x := by funext _ v;cases v <;> rfl
  rwa [eq] at h

end ZOmega.Henkin
