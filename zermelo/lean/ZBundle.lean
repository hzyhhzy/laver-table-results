import ZRaw
/-! Assemble a bounded-support label from an entire family of readings.
    The argument of a raw reading is an actual smaller-rank code.
    Its validity check is part of the definition. -/
set_option autoImplicit false
namespace Zerm
open LaverCPS LaverCPS.InnerInduction
variable {w : Frame}

structure Bundle (w : Frame) where
  c : Cell
  s : Nat
  nonempty : c ≠ []
  cap : Cap c s
  base : w.e 0 ≤ s
  rd : Func w (Obj w)
  fix : ∀ j h, Fix w.s h (w.s.pt j s+1) →
    ∀ k, rd (w.s.mul k (w.s.mul h j)) = rd (w.s.mul k j)
  up : ∀ j b y t u, Before t u 3 → t 3 ≤ u 3 → rd j b y t → rd j b y u
  mono : ∀ j b y z, LEq y z → ∀ t, rd j b y t → rd j b z t
  push : ∀ j h b y t, rd j b y t → rd (w.s.mul h j) b (send h y) (onSeq h t)
  back : ∀ j h, Stops h (shift j c) → ∀ b y t, rd (w.s.mul h j) b y t → rd j b y t

namespace Bundle
variable (B : Bundle w)
def raw : Raw w where
  n := B.c.length
  cell := B.c
  num := 0
  supp := B.s
  rd j b a t := ∃ y : Obj w, Raw.enc y.val B.c.length a ∧ B.rd j b y t

theorem supp (j : w.s.M) : (B.raw.go j).supp = w.s.pt j B.s := by
  simp [raw,Raw.go, B.nonempty]

theorem capAct (j : w.s.M) : Cap (shift j B.c) (w.s.pt j B.s) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := shifted j ha
  exact ptMono j (B.cap _ hb)

theorem lock (j h : w.s.M) (f : Fix w.s h ((B.raw.go j).supp+1)) :
    (B.raw.go j).go h = B.raw.go j := by
  rw [B.supp] at f
  have e : shift h (shift j B.c) = shift j B.c := by
    apply shift_fixed
    intro a ha i hi
    exact f _ (Nat.lt_of_lt_of_le hi (Nat.succ_le_succ (B.capAct j a ha)))
  have r : w.s.pt h (w.s.pt j B.s) = w.s.pt j B.s := f _ (Nat.lt_succ_self _)
  have v : ∀ k, B.raw.rd (w.s.mul (w.s.mul k h) j) = B.raw.rd (w.s.mul k j) := by
    intro k
    rw [w.s.assoc]
    simp only [raw, B.fix _ _ f]
  have ne : (shift j B.c).isEmpty = false := by
    have a := B.nonempty
    cases hc : B.c <;> simp_all
  simp only [Raw.go, show B.raw.cell = B.c from rfl, show B.raw.supp = B.s from rfl,
    e,v,ne,show B.c.isEmpty = false by simp [B.nonempty],Bool.false_eq_true,if_false,r]

theorem inRead {j : w.s.M} {b y t} (e : Under (cell y) (shift j B.c)) :
    (B.raw.go j).read b y.val t ↔ B.rd j b y t := by
  change Under y.val.cell (B.raw.go j).cell at e
  simp only [Raw.read,e, true_and, not_true_eq_false, false_and, or_false]
  change (∃ a, Raw.enc y.val B.c.length a ∧ ∃ z : Obj w,
    Raw.enc z.val B.c.length a ∧ B.rd (w.s.mul w.s.e j) b z t) ↔ _
  rw [w.s.e_mul]
  constructor
  · rintro ⟨a,u,z,v,p⟩
    exact (Subtype.ext (Raw.enc_unique v u) : z = y) ▸ p
  · intro h
    have l := e.1
    change y.val.cell.length < (shift j B.c).length at l
    rw [shift_len] at l
    obtain ⟨a,v⟩ := Raw.enc_exists y.val B.c.length (by rwa [y.property.laws.rank])
    exact ⟨a,v,y,v,h⟩

theorem valid : B.raw.Valid := by
  rw [Raw.valid_iff]
  intro j
  refine ⟨by simp [raw],?_,?_,?_,B.lock j,?_,?_,?_,?_,?_⟩
  · intro h
    have : B.c = [] := shift_inj j h
    exact (B.nonempty this).elim
  · rw [B.supp]; exact B.capAct j
  · rw [B.supp]; exact Nat.le_trans B.base (ptInfl j _)
  · intro b y t e a
    obtain ⟨d,v,z,r,hz⟩ := (a.resolve_right (fun z => z.1 e)).2
    have ey : y = z.val := Raw.enc_unique v r
    subst y
    have l := e.1
    change z.val.cell.length < (shift j B.c).length at l
    rw [shift_len] at l
    exact ⟨by rw [z.property.laws.rank];exact l,z.property⟩
  · intro b y h t u f l d
    let Y : Obj w := ⟨y,h.2⟩
    by_cases e : Under y.cell (shift j B.c)
    · exact (B.inRead (y:=Y) e).mpr (B.up _ _ _ _ _ f l ((B.inRead (y:=Y) e).mp d))
    · exact .inr ⟨e,(d.resolve_left (fun a => e a.1)).2⟩
  · intro b y z hy hz l t d
    let Y : Obj w := ⟨y,hy.2⟩
    let Z : Obj w := ⟨z,hz.2⟩
    by_cases e : Under y.cell (shift j B.c)
    · have e' : Under z.cell (shift j B.c) := l.1 ▸ e
      exact (B.inRead (y:=Z) e').mpr (B.mono _ _ Y Z l _ ((B.inRead (y:=Y) e).mp d))
    · exact .inr ⟨l.1 ▸ e,(d.resolve_left (fun a => e a.1)).2⟩
  · intro k b y h t d
    rw [←Raw.go_mul]
    let Y : Obj w := ⟨y,h.2⟩
    by_cases e : Under y.cell (shift j B.c)
    · have u := e.act k
      rw [←shift_comp] at u
      exact (B.inRead (y:=send k Y) u).mpr (B.push _ _ _ _ _ ((B.inRead (y:=Y) e).mp d))
    · refine .inr ⟨?_,(d.resolve_left (fun a => e a.1)).2⟩
      change ¬ Under (shift k y.cell) (shift (w.s.mul k j) B.c)
      rw [shift_comp]
      exact fun a => e (under_reflect k a)
  · intro k st b y h t d
    rw [←Raw.go_mul] at d
    let Y : Obj w := ⟨y,h.2⟩
    have a : Under y.cell (shift (w.s.mul k j) B.c) ↔ Under y.cell (shift j B.c) := by
      rw [shift_comp]; exact st.keep
    by_cases e : Under y.cell (shift j B.c)
    · exact (B.inRead (y:=Y) e).mpr
        (B.back _ _ st _ _ _ ((B.inRead (y:=Y) (a.mpr e)).mp d))
    · exact .inr ⟨e,(d.resolve_left (fun v => e (a.mp v.1))).2⟩

def obj : Obj w := ⟨B.raw,B.valid⟩
theorem obj_cell : cell B.obj = B.c := rfl
theorem obj_size : size B.obj = B.s := rfl
theorem read {j : w.s.M} {b y t} (e : Under (cell y) (shift j B.c)) :
    Read (send j B.obj) b y t ↔ B.rd j b y t := B.inRead e

def blank (c : Cell) (s : Nat) (he : c ≠ []) (hc : Cap c s) (hs : w.e 0 ≤ s) :
    Bundle w where
  c := c
  s := s
  nonempty := he
  cap := hc
  base := hs
  rd := fun _ b _ _ => b = false
  fix _ _ _ _ := rfl
  up _ _ _ _ _ _ _ h := h
  mono _ _ _ _ _ _ h := h
  push _ _ _ _ _ h := h
  back _ _ _ _ _ _ h := h
end Bundle
end Zerm
