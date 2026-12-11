import Comprehension
set_option autoImplicit false
namespace LaverCPS
open InnerInduction
variable {P : Dom} {G : Ty P}

def Ty.atZero (A : Ty (P ⋄ N)) : Ty P :=
  ⟨A.r,A.ok,fun w p t => A.holds w (p,(0:Nat)) t, fun w =>
    ⟨fun p t j => (A.reg w).cov (p,(0:Nat)) t j, fun p => (A.reg w).more (p,(0:Nat))⟩⟩
def Ty.next (A : Ty (P ⋄ N)) : Ty (P ⋄ N) :=
  ⟨A.r,A.ok,fun w p t => A.holds w (p.1,Nat.succ p.2) t, fun w =>
    ⟨fun p t j => (A.reg w).cov (p.1,Nat.succ p.2) t j, fun p => (A.reg w).more (p.1,Nat.succ p.2)⟩⟩

def atNum (A : Ty (P ⋄ N)) (x : Map P N) := A.sub ((ident P).pair x)

/-- A failure of an arbitrary instance of induction yields a local failure.
    Its cost depends only on the predicate, not on the number being tested. -/
theorem Sat.shortInd (s : Sat G) (A : Ty (P ⋄ N)) (x : Map P N)
    (f : ∀ w p t, G.holds w p t → (¬ₜ A).holds w (p,x.f w p) t) :
    Sat (G ⊓ₜ ¬ₜ A.atZero) ∨ Sat (G.wk N ⊓ₜ (A ⊓ₜ ¬ₜ A.next)) := by
  rcases s.branch A.atZero with h|h
  · right
    rcases h.fresh (A ⊓ₜ ¬ₜ A.next) with k|k
    · exact k.mp fun _ _ _ a => ⟨a.1.1,a.2⟩
    exfalso
    apply k.clash (A.r+5)
    intro w hw p t ht hp a
    have hx : w.e (x.f w p) < t 0 := Nat.lt_of_le_of_lt (x.bound w p) hp
    obtain ⟨Y,eq,hY,last⟩ := w.small _ ht _ hx A.r (by omega)
    let B : Nat → Predicate (P w) := fun i q u => A.holds w (q,i) u
    have reg (i) : Regular (P w) A.r (B i) :=
      ⟨fun q v j => (A.reg w).cov (q,i) v j,fun q => (A.reg w).more (q,i)⟩
    have step : Step (P w) w.C w.e A.r B p t := by
      intro j i hi ai ki
      have c := a.2 j i hi ⟨ai,ki⟩
      change w.C (w.s.pt j (t (max A.r (A.r+2)+2))) at c
      rwa [Nat.max_eq_right (by omega : A.r ≤ A.r+2)] at c
    refine ⟨w.h,Nat.le_refl _,w.up _ _ last (inner_chain w.up reg A.ok w.inc p _ Y hY ?_ ?_ ?_ ?_ ?_)⟩
    · rw [eq]; exact hp
    · rw [eq]; exact hx
    · rw [eq]; exact a.1.2
    · rw [eq]; exact step
    · rw [eq]; exact f _ _ _ a.1.1
  · exact .inl h

theorem Sat.freshNumber (s : Sat G) (v : ∀ w, El P w → Nat)
    (low : ∀ w p t, w.useCol t → Av P w p t → w.e (v w p) ≤ t w.h)
    {H : Ty (P ⋄ N)}
    (ok : ∀ w p t, G.holds w p t → H.holds w (p,v w p) t) : Sat H := by
  apply s.moveOn 1 G.r
  intro w hw Z p hp g
  have e := Z.step 0 1 (by decide) (by decide)
  exact ⟨(p,v w p),avPair.mpr ⟨hp.pass e,Nat.lt_of_le_of_lt (low _ _ _ (Z.good _ (by decide)) hp)
    ((w.hop _ _ e).1 _ (Nat.le_refl _))⟩,ok _ _ _ (Ty.pass hw e hp g)⟩

theorem Sat.addZero (s : Sat G) {H : Ty (P ⋄ N)}
    (ok : ∀ w p t, G.holds w p t → H.holds w (p,(0:Nat)) t) : Sat H :=
  s.freshNumber (fun _ _ => 0) (fun w _ t ht _ =>
    Nat.le_trans (Nat.le_of_lt (w.zero t ht)) (Frame.weak ht (Nat.zero_le _) (Nat.le_refl _))) ok

theorem Sat.addOne (s : Sat G) (x : Map P N) {H : Ty (P ⋄ N)}
    (ok : ∀ w p t, G.holds w p t → H.holds w (p,Nat.succ (x.f w p)) t) : Sat H :=
  s.freshNumber (fun w p => Nat.succ (x.f w p)) (fun w p _ ht hp =>
    w.succ _ _ ht (Nat.lt_of_le_of_lt (x.bound w p) hp)) ok
end LaverCPS
