import F1PA.ProtectCompare
/-! Storage in §10.2. The column data can vary across worlds.
All equalities of tests are on truncated prefixes. -/
namespace F1PA.Protect
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {M W X Y : Type} [Ops M]
variable {k n m g d h t : M} {x y z u : W}
variable {P Q R T U V : W → Prop}

open Path
variable {F : Path M W}

variable {e : Bool}

open F1PA.Reading.Rays

structure Vault (M : Type) [Ops M] where
  cap : M
  threshold : M
  cell : M → M
  row : M → Prop
  act : M → M → M
  fixes : M → M → Prop
  push : M → M → M
  push_row : ∀ {a b}, row a → row b → row (push a b)
  push_fixes : ∀ {a b j}, row a → row b → fixes b j → fixes (push a b) (act a j)
  apply_push : ∀ {a b j}, row a → row b → act (push a b) (act a j) = act a (act b j)
  weak : ∀ {a i j}, row a → le i j → le (act a i) (act a j)
  strict : ∀ {a i j}, row a → lt i j → lt (act a j) cap → lt (act a i) (act a j)
  test : Bool → (M → M) → Prop
  moved : M → Bool → (M → M) → Prop
  covariant : ∀ {a e T}, row a → lt threshold (T (num 0)) → lt (T (num 5)) cap →
    lt (act a (T (num 5))) cap → test e (prefixAt (num 5) T) →
    moved a e (prefixAt (num 5) (act a ∘ T))
  replace : ∀ {a e T}, row a → fixes a (cell (num 0)) →
    lt threshold (T (num 0)) → lt (T (num 5)) cap →
    lt (act a (T (num 5))) cap → moved a e (prefixAt (num 5) (act a ∘ T)) →
    test e (prefixAt (num 5) (act a ∘ T))

namespace Vault
variable (V : Vault M) (T : M → M)

def E := ∃ q, V.row q ∧ V.fixes q (V.cell (num 0)) ∧
  (∀ j, le j (num 5) → V.act q (V.cell j) = T j) ∧ le (V.act q (T (num 5))) (T (num 6))

def stored (e : Bool) (u : M) :=
  ∃ w, V.row w ∧ V.fixes w (V.cell (num 0)) ∧
    lt V.threshold (V.act w (V.cell (num 0))) ∧ lt (V.act w (V.cell (num 5))) u ∧
    V.test e (prefixAt (num 5) (V.act w ∘ V.cell))

def D (e : Bool) := V.test e (prefixAt (num 5) T)

/-- A consequence of K D, retaining just the local actions which
fix the parameters at the first slot. -/
def localRefusal (e : Bool) := ∀ i, V.row i → V.fixes i (T (num 0)) →
  lt (V.act i (T (num 5))) V.cap → ¬V.D (V.act i ∘ T) e

variable {V T} [IsPA M]

theorem save (q : V.E T) (a : lt V.threshold (T (num 0)))
    (b : lt (T (num 5)) t) (d : V.D T e) : V.stored e t := by
  obtain ⟨r,h,f,k,_⟩ := q
  refine ⟨r,h,f,?_,?_,?_⟩
  · rwa [k _ (zero_le _)]
  · rwa [k _ (le_refl _)]
  rwa [prefix_eq (f:=V.act r ∘ V.cell) (g:=T) k]

theorem survives (q : V.E T) (b : le (T (num 0)) (T (num 5)))
    (c : lt (T (num 6)) V.cap) (z : lt (T (num 0)) V.cap)
    (s : V.stored e (T (num 0))) : ¬V.localRefusal T e := by
  obtain ⟨a,h,f,k,l⟩ := q
  obtain ⟨w,r,j,m,n,d⟩ := s
  have room := lt_of_le_of_lt (le_trans (V.weak h b) l) c
  have bound := lt_trans (V.strict h n room) room
  have t := V.covariant (T:=V.act w ∘ V.cell) h m (lt_trans n z) bound d
  have v := V.replace (T:=V.act w ∘ V.cell) h f m (lt_trans n z) bound t
  have send : ∀ i, le i (num 5) →
      V.act (V.push a w) (T i) = V.act a (V.act w (V.cell i)) := by
    intro i low
    rw [←k _ low,V.apply_push h r]
  have fixed := V.push_fixes h r j
  rw [k _ (zero_le _)] at fixed
  intro denial
  apply denial _ (V.push_row h r) fixed
  · rwa [send _ (le_refl _)]
  unfold D
  rwa [prefix_eq (f:=V.act (V.push a w) ∘ T) (g:=V.act a ∘ V.act w ∘ V.cell) send]

end Vault
end
end F1PA.Protect
