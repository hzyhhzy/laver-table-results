import YarnI3.UpperSearch

/-! Finite words in arbitrary PA models. Their code is also a bound on every digit and on every search certificate. Zero is reserved for the end marker. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Bounded
open LTF.A.Model (Ops IsPA num S le lt zero_le lt_succ_self le_refl lt_of_le_of_lt
  lt_of_lt_of_le lt_trans le_trans le_of_lt lt_irrefl add mul pow DP DT Definable Definable₂
  dt_var dt_const dt_add dt_mul dt_pow dp_eq dp_lt dp_and dp_or dp_imp dp_all dp_ex dp_not)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
variable {M : Type} [Ops M] [IsPA M] {n k : Nat}

open LTF.A.Model (numeral add_zero add_succ mul_zero mul_succ pow_zero pow_succ zero_or_succ
  succ_ne_zero succ_inj not_lt_zero lt_succ)
variable {E : Engine M} {x : Fin n → M} {a b c i j : M} {p q g : PR n}

open F1PA (Matrix)
open LTF.A.Model (sat val sat_ex sat_and val_lift)
open LTF.A.Model.Cutoff (dp_sat)
open Laver.Arith (Term Form)
open F1PA.Internal (every_iff either_iff)

open LTF.A.Model (pair pair_inj pow_lt_pow_two)
open LTF.A.Model.Cutoff (Large)
open LTF.A.Model.Sequence (tag Read)
open F1PA.Machine (First size skipped)
local infixr:38 " ⋏ " => Matrix.both
local infixr:36 " ⋎ " => Matrix.either
local infixr:34 " ⟹ " => implies
local infix:50 " ≐ " => Matrix.eq
local infix:50 " ≺ₙ " => Matrix.lt
local postfix:max " ↑ₜ" => Laver.Arith.Term.lift

namespace KB
open LTF.A.Model (lt_trichotomy le_of_not_lt not_lt_of_le le_add_left le_add_right
  fst_lt_pair snd_lt_pair pair_pos lt_asymm zero_lt_succ)
variable {u v w t z l B h e d : M}

def pack (l B c : M) := pair l (pair B c)
def Fits (u l B c : M) :=
  lt l u ∧ lt B u ∧ lt c u ∧ u = pack l B c

def SlotAt (l B c i v : M) :=
  (lt i l ∧ Read B c i v) ∨ (¬lt i l ∧ v = num 0)

def Digit (u i v : M) :=
  ∃ l, lt l u ∧ ∃ B, lt B u ∧ ∃ c, lt c u ∧ u = pack l B c ∧ SlotAt l B c i v

theorem fits (l B c : M) : Fits (pack l B c) l B c :=
  ⟨fst_lt_pair ..,lt_trans (fst_lt_pair ..) (snd_lt_pair ..),
    lt_trans (snd_lt_pair ..) (snd_lt_pair ..),rfl⟩

theorem fits_of_eq (q : u = pack l B c) : Fits u l B c := q.symm ▸ fits l B c

theorem pack_inj {l' B' c' : M} (q : pack l B c = pack l' B' c') :
    l = l' ∧ B = B' ∧ c = c' := ⟨(pair_inj q).1,pair_inj (pair_inj q).2⟩

theorem at_pack (q : u = pack l B c) : Digit u i v ↔ SlotAt l B c i v := by
  constructor
  · rintro ⟨a,_,b,_,d,_,r,s⟩
    obtain ⟨rfl,rfl,rfl⟩ := pack_inj (r.symm.trans q)
    exact s
  intro s
  obtain ⟨hl,hB,hc,_⟩ := fits_of_eq q
  exact ⟨l,hl,B,hB,c,hc,q,s⟩

theorem Digit.unique (a : Digit u i v) (b : Digit u i w) : v = w := by
  obtain ⟨l,_,B,_,c,_,e,q⟩ := a
  rcases q with ⟨t,v⟩|⟨t,rfl⟩ <;> rcases (at_pack e).mp b with ⟨s,w⟩|⟨s,rfl⟩
  · exact v.unique w
  · contradiction
  · contradiction
  rfl

theorem Digit.bound (q : Digit u i v) : lt v u := by
  obtain ⟨l,_,B,b,c,_,e,q⟩ := q
  rcases q with ⟨_,r⟩|⟨_,rfl⟩
  · exact lt_trans r.1 b
  exact lt_of_le_of_lt (zero_le _) b

theorem Digit.after (q : Digit u i v) (s : le u i) : v = num 0 := by
  obtain ⟨l,h,_,_,_,_,_,a⟩ := q
  exact (a.resolve_left fun t => not_lt_of_le s (lt_trans t.1 h)).2

theorem nonzero_pair (a b : M) : pair a b ≠ num 0 :=
  fun e => lt_irrefl _ (e ▸ pair_pos a b : lt (num 0) (num 0 : M))

def readZ (B c i v : Term n) : Matrix n :=
  v ≺ₙ B ⋏ .some (succT c) (.some (.pow B↑ₜ i↑ₜ)
    (c↑ₜ↑ₜ ≐ .add (.var 0) (.mul (.pow B↑ₜ↑ₜ i↑ₜ↑ₜ) (.add v↑ₜ↑ₜ (.mul B↑ₜ↑ₜ (.var 1))))))

def slotZ (l B c i v : Term n) : Matrix n :=
  (i ≺ₙ l ⋏ readZ B c i v) ⋎ (negate (i ≺ₙ l) ⋏ v ≐ .num 0)

def packT (l B c : Term n) := pairT l (pairT B c)

def digitZ (u i v : Term n) : Matrix n :=
  .some u (.some u↑ₜ (.some u↑ₜ↑ₜ (u↑ₜ↑ₜ↑ₜ ≐ packT (.var 2) (.var 1) (.var 0) ⋏
    slotZ (.var 2) (.var 1) (.var 0) i↑ₜ↑ₜ↑ₜ v↑ₜ↑ₜ↑ₜ)))

omit [IsPA M] in
theorem ok_read (x : Fin n → M) (B c i v : Term n) :
    ok x (readZ B c i v) ↔ Read (val x B) (val x c) (val x i) (val x v) := by
  simp only [readZ,ok_both,ok_some,ok_lt,ok_eq,val,old]
  exact Iff.rfl

theorem ok_slot (x : Fin n → M) (l B c i v : Term n) :
    ok x (slotZ l B c i v) ↔ SlotAt (val x l) (val x B) (val x c) (val x i) (val x v) := by
  simp only [slotZ,ok_both,ok_either,ok_negate,ok_lt,ok_eq,ok_read]
  exact Iff.rfl

theorem ok_digit (x : Fin n → M) (u i v : Term n) :
    ok x (digitZ u i v) ↔ Digit (val x u) (val x i) (val x v) := by
  simp only [digitZ,ok_some,ok_both,ok_eq,ok_slot,old]
  exact Iff.rfl

end KB

end Bounded

end
end YarnI3
