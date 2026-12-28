import YarnI3.Trial

/-! Arrows between selected tables. The source and target are fixed
in the type. Equality remembers the exact target local row number.
Intermediate caps are allowed to move in either direction. -/
namespace YarnI3.Dyadic
open F1PA F1PA.Machine F1PA.Machine.Ray LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

structure Stage where
  t : Nat
  cap : Nat

structure Reach (H : Periods) (a b : Stage) : Prop where
  later : a.t ≤ b.t
  absorbs : b.cap ≤ (yarn H).push a.t b.t a.cap

structure Dir (H : Periods) (a b : Stage) extends Reach H a b where
  row : Nat
  valid : Valid (size b.cap) row

variable {H : Periods} {a b d e : Stage}

theorem Reach.refl (H : Periods) (a : Stage) : Reach H a a :=
  ⟨Nat.le_refl _,Nat.le_of_eq ((yarn H).push_refl _ _).symm⟩

theorem Reach.trans (u : Reach H a b) (v : Reach H b d) : Reach H a d := by
  refine ⟨Nat.le_trans u.later v.later,?_⟩
  rw [← Tower.push_comp _ u.later v.later]
  exact Nat.le_trans v.absorbs ((yarn H).push_mono _ _ u.absorbs)

def Trail (z : Nat) (a b : Stage) := Ray.block z a.t (b.t-a.t)

theorem trail_valid (z : Nat) (a b : Stage) : Valid (size z) (Trail z a b) := vb ..

theorem trail_refl (z : Nat) (a : Stage) : Trail z a a = size z := by
  rw [Trail,Nat.sub_self]
  exact b0 _ _

theorem trail_trans (z : Nat) (p : a.t ≤ b.t) (q : b.t ≤ d.t) :
    Trail z a d = comp (size z) (Trail z b d) (Trail z a b) := by
  have k : Ray.block z a.t ((b.t-a.t)+(d.t-b.t)) =
      comp (size z) (Ray.block z (a.t+(b.t-a.t)) (d.t-b.t))
        (Ray.block z a.t (b.t-a.t)) := Ray.split ..
  rw [Nat.add_sub_of_le p,show b.t-a.t+(d.t-b.t)=d.t-a.t by omega] at k
  exact k

namespace Dir
variable (D : Dir H a b) (E : Dir H b d) (F : Dir H d e)

theorem ext {D E : Dir H a b} (p : D.row = E.row) : D = E := by
  cases D; cases E; congr

def raw : Ray.Pair b.cap := ⟨D.row,Trail b.cap a b,D.valid,trail_valid ..⟩

def localAt (H : Periods) (a : Stage) (v : Nat) (ok : Valid (size a.cap) v) : Dir H a a :=
  ⟨Reach.refl H a,v,ok⟩

def pure (r : Reach H a b) : Dir H a b :=
  ⟨r,size b.cap,Valid.top (LTF.A.Model.two_pow_pos _)⟩

def identity (H : Periods) (a : Stage) : Dir H a a := pure (Reach.refl H a)

def alpha (x : Nat) (v : Valid (size a.cap) x) := D.raw.alpha (recode b.cap v)
def applyRow (x : Nat) (v : Valid (size a.cap) x) := D.raw.applyRow (recode b.cap v)

theorem alpha_valid {x : Nat} (v : Valid (size a.cap) x) :
    Valid (size b.cap) (D.alpha x v) := D.raw.va (recode_spec b.cap v).1

theorem applied_valid {x : Nat} (v : Valid (size a.cap) x) :
    Valid (size b.cap) (D.applyRow x v) := D.raw.vr (recode_spec b.cap v).1

def thenDir : Dir H a d :=
  ⟨D.toReach.trans E.toReach, E.alpha D.row D.valid, E.alpha_valid D.valid⟩

def go (x : Nat) := act b.cap D.raw.total x

theorem sink (u : Total) : act b.cap D.raw.path a.cap = b.cap := by
  change act b.cap (Trail b.cap a b) a.cap = _
  rw [Trail,block_clipped H u D.later,Nat.min_eq_left D.absorbs]

theorem go_factor (x : Nat) : D.go x = act b.cap D.row (act b.cap (Trail b.cap a b) x) :=
  full_comp D.valid (trail_valid ..) x

theorem go_eq (u : Total) (x : Nat) : D.go x = act b.cap D.row ((yarn H).push a.t b.t x) := by
  rw [go_factor,Trail,block_clipped H u D.later]
  rcases Nat.lt_or_ge b.cap ((yarn H).push a.t b.t x) with p|p
  · rw [Nat.min_eq_left (Nat.le_of_lt p),act_above D.valid p,act_sat D.valid]
  rw [Nat.min_eq_right p]

theorem go_pure (u : Total) (r : Reach H a b) (x : Nat) :
    (pure r).go x = min b.cap ((yarn H).push a.t b.t x) := by
  change act b.cap (comp (size b.cap) (size b.cap) (Trail b.cap a b)) x = _
  rw [unitL (trail_valid ..),Trail,block_clipped H u r.later]

theorem go_identity (x : Nat) (l : x ≤ a.cap) : (identity H a).go x = x := by
  change act a.cap (comp (size a.cap) (size a.cap) (Trail a.cap a a)) x = _
  rw [unitL (trail_valid ..),trail_refl,act,top (vpow (pa_le.mpr l)),height_size]

theorem go_local {q : Nat} (v : Valid (size a.cap) q) (x : Nat) :
    (localAt H a q v).go x = act a.cap q x := by
  change act a.cap (comp (size a.cap) q (Trail a.cap a a)) x = _
  rw [trail_refl,unitR v]

theorem go_strict {x y} (l : x < y) (m : D.go y < b.cap) : D.go x < D.go y :=
  full_strict D.raw.vt l m

theorem go_mono {x y} (l : x ≤ y) : D.go x ≤ D.go y :=
  pa_le.mp (full_mono D.raw.vt (pa_le.mpr l))

theorem go_limit (x) : D.go x ≤ b.cap := pa_le.mp (full_cap D.raw.vt x)

theorem go_low (u : Total) {x} (l : D.go x < b.cap) :
    (yarn H).push a.t b.t x < b.cap := by
  rw [D.go_eq u] at l
  exact below_of_act D.valid l

theorem go_source (u : Total) {x} (l : D.go x < b.cap) : x < a.cap :=
  ((yarn H).push_lt_iff _ _).mp (Nat.lt_of_lt_of_le (D.go_low u l) D.absorbs)

theorem go_apply {q} (v : Valid (size a.cap) q) {x : Nat} (live : act a.cap q x < a.cap) :
    act b.cap (D.applyRow q v) (D.go x) = D.go (act a.cap q x) := by
  unfold applyRow Ray.Pair.applyRow go
  rw [full_transport D.raw.vt (recode_spec b.cap v).1]
  exact recode_act v (below_of_act v live) live D.raw.vt

theorem lift_valid {w x z : Nat} (v : Valid (size z) x) (p : z ≤ w) :
    Valid (size w) x :=
  ⟨v.1,LTF.A.Model.le_trans v.2 (LTF.A.Model.pow_le_pow_two (pa_le.mpr p))⟩

def lift {w : Nat} (l : b.cap ≤ w) : Ray.Pair w :=
  ⟨D.row,Trail w a b,lift_valid D.valid l,trail_valid ..⟩

theorem lift_proj {w : Nat} (l : b.cap ≤ w) : (D.lift l).proj b.cap = D.raw := by
  apply ((D.lift l).projects _).unique
  exact ⟨Residue.start D.valid,res_block (pa_le.mpr l) _ _⟩

theorem lift_local {w z} (l : b.cap ≤ w) :
    ((D.lift l).proj z).localRow = recode z D.valid :=
  ((D.lift l).projects z).1.unique (recode_spec z D.valid)

theorem lift_then {w : Nat} (g : b.cap ≤ w) (l : d.cap ≤ w) :
    (D.thenDir E).lift l = Ray.Pair.thenAt (pa_le.mpr l) (E.lift l) (D.lift g) := by
  apply Ray.Pair.ext
  · change E.raw.alpha (recode d.cap D.valid) =
      (((E.lift l).join (D.lift g)).proj d.cap).localRow
    rw [Ray.Pair.proj_join _ _ (pa_le.mpr l),E.lift_proj l,Ray.Pair.local_join,D.lift_local g]
    rfl
  exact trail_trans w D.later E.later

/-- Exact associativity includes the local rows recorded by successive slots. -/
theorem assoc (u : Total) :
    (D.thenDir E).thenDir F = D.thenDir (E.thenDir F) := by
  let w := b.cap+d.cap+e.cap
  have p : b.cap ≤ w := by omega
  have q : d.cap ≤ w := by omega
  have r : e.cap ≤ w := by omega
  have s : Ray.Pair.Absorbs d.cap e.cap (F.lift r) := by
    rw [Ray.Pair.Absorbs,F.lift_proj r]
    exact F.sink u
  apply ext
  change (((D.thenDir E).thenDir F).lift r).localRow =
    ((D.thenDir (E.thenDir F)).lift r).localRow
  rw [lift_then _ _ q r,lift_then _ _ p q,lift_then _ _ p r,lift_then _ _ q r,
      Ray.Pair.thenAt_assoc _ _ s]

theorem identity_left (u : Total) : (identity H a).thenDir D = D := by
  apply ext
  change D.raw.alpha (recode b.cap (identity H a).valid) = D.row
  by_cases p : a.cap ≤ b.cap
  · have v : Valid (size b.cap) (size a.cap) := vpow (pa_le.mpr p)
    have r : recode b.cap (identity H a).valid = size a.cap :=
      (recode_spec b.cap (identity H a).valid).unique (Residue.start v)
    rw [Ray.Pair.alpha,r]
    have h := (sat_iff (lookup D.raw.vp v).bounds)
    exact congrArg (comp (size b.cap) D.row) (h.mp (D.sink u)) |>.trans (unitR D.valid)
  have l : b.cap ≤ a.cap := Nat.le_of_not_ge p
  have r : recode b.cap (identity H a).valid = size b.cap :=
    (recode_spec b.cap (identity H a).valid).unique (res_top (pa_le.mpr l))
  rw [Ray.Pair.alpha,r,to_top (last _) D.raw.vp,unitR D.raw.vl]
  rfl

theorem identity_right : D.thenDir (identity H b) = D := by
  apply ext
  have r : recode b.cap D.valid = D.row := (recode_spec b.cap D.valid).unique (Residue.start D.valid)
  change comp (size b.cap) (size b.cap) (star (size b.cap) (Trail b.cap b b) (recode b.cap D.valid)) = _
  rw [r,trail_refl,top D.valid,unitL D.valid]

theorem go_then (u : Total) {x} (l : D.go x < b.cap) :
    (D.thenDir E).go x = E.go (D.go x) := by
  let y := (yarn H).push a.t b.t x
  have k : y < b.cap := D.go_low u l
  have live : act b.cap D.row y < b.cap := by rwa [go_eq _ u] at l
  have path : act d.cap E.raw.path y = min d.cap ((yarn H).push b.t d.t y) :=
    block_clipped H u E.later d.cap y
  have q : act d.cap E.raw.path y =
      act d.cap (Trail d.cap a d) x := by
    rw [path,Trail,block_clipped H u (Nat.le_trans D.later E.later)]
    rw [← (yarn H).push_comp D.later E.later]
  rw [go_factor,← q,D.go_eq u]
  change act d.cap (E.raw.alpha (recode d.cap D.valid)) (act d.cap E.raw.path y) =
    act d.cap E.raw.total (act b.cap D.row y)
  rw [← full_comp (E.raw.va (recode_spec d.cap D.valid).1) E.raw.vp,E.raw.factor (recode_spec d.cap D.valid).1,
    full_comp E.raw.vt (recode_spec d.cap D.valid).1]
  exact recode_act D.valid k live E.raw.vt

theorem alpha_comp {x} (v : Valid (size a.cap) x) (u : Total) :
    (D.thenDir E).alpha x v = E.alpha (D.alpha x v) (D.alpha_valid v) :=
  congrArg Dir.row ((localAt H a x v).assoc D E u).symm

theorem after_local {x} (v : Valid (size a.cap) x) :
    (localAt H a x v).thenDir D = D.thenDir (localAt H b (D.applyRow x v) (D.applied_valid v)) := by
  apply ext
  change D.alpha x v = comp (size b.cap) (D.applyRow x v)
    (star (size b.cap) (Trail b.cap b b) (recode b.cap D.valid))
  have r : recode b.cap D.valid = D.row := (recode_spec b.cap D.valid).unique (Residue.start D.valid)
  rw [r,trail_refl,top D.valid]
  have k : D.alpha x v = comp (size b.cap) (D.applyRow x v) (star (size b.cap) (size b.cap) D.row) :=
    congrArg Ray.Pair.localRow (D.raw.same_pair (recode_spec _ v).1)
  rwa [top D.valid] at k

end Dir

namespace Trial
variable {D : Presentation} {h s b₀ : Nat} (A : Trial H D h s b₀)

def atStage (i : Nat) : Stage := ⟨A.u.stage i,A.u.cap i⟩

theorem reach {i k} (p : i ≤ k) (q : k ≤ A.L) : Reach H (A.atStage i) (A.atStage k) :=
  ⟨A.run.stage_mono p q,A.run.bound p q⟩

end Trial
end
end YarnI3.Dyadic
