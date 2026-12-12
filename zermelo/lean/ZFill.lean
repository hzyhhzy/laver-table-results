import ZRoom

/-! Comprehension and directedness are dense among open conditions. -/
set_option autoImplicit false
namespace Zerm.Room
open LaverCPS LaverCPS.InnerInduction
variable {S T : Room} {a : Syn} {i j k : Nat}

def Dense (F : Room → Prop) := ∀ S, ∃ T, S ≼ᵣ T ∧ F T
def Decisions (a : Syn) (S : Room) :=
  (S.Says a ∧ match a with
    | .both u v => S.Says u ∧ S.Says v
    | .some u => ∃ i, S.Says (u.rename (plug i))
    | _ => True) ∨
  (S.Says a.flip ∧ match a with
    | .both u v => S.Says u.flip ∨ S.Says v.flip
    | _ => True)

theorem decideDense (a : Syn) : Dense (Decisions a) := by
  intro S
  obtain ⟨T,h,c|c⟩ := S.decideAt a
  · cases a with
    | both u v =>
      obtain ⟨U,k,b⟩ := pairYes c
      exact ⟨U,h.trans k,.inl ⟨c.up k,b⟩⟩
    | some u =>
      obtain ⟨U,k,b⟩ := someYes c
      exact ⟨U,h.trans k,.inl ⟨c.up k,T.n,b⟩⟩
    | _ => exact ⟨T,h,.inl ⟨c,trivial⟩⟩
  · cases a with
    | both u v =>
      obtain ⟨U,k,b⟩ := pairNo c
      exact ⟨U,h.trans k,.inr ⟨c.up k,b⟩⟩
    | _ => exact ⟨T,h,.inr ⟨c,trivial⟩⟩

theorem widthPair (h : i < S.n) (l : j < S.n) (r : Rel) :
    (Syn.rel r i j).width ≤ S.n := by
  simp only [Syn.width];omega

def Filled (i : Nat) (a : Syn) (S : Room) :=
  S.Says (.rel .base i i) ∨
  ∃ j, S.Says (.rel .line j i) ∧
    ∀ T, S ≼ᵣ T → ∀ k, T.Says (.rel .earlier k j) →
      ¬(T.Says (.edge j k) ∧ T.Says (a.rename (plug k)).flip) ∧
      ¬(T.Says (Syn.edge j k).flip ∧ T.Says (a.rename (plug k)))

theorem filled (S : Room) (hi : i < S.n) (l : a.width ≤ S.n+1)
    (ne : ∀ w p t, S.G.holds w p t → cell ((S.v i).f w p) ≠ []) :
    ∃ T, S ≼ᵣ T ∧ Filled i a T := by
  let A := evalS a (expand S.v)
  have ag : Signs.Good (guarded S.G guardTy) A := eval_good (expand S.v) S.ok.expandA a
  have s := Zerm.comprehend S.sat ag (formula_varies a S.v) (S.v i)
    (fun w p t u => ⟨ne _ _ _ u,(S.ok i w p t u).1⟩)
  let D : Extra S := ⟨_,_,s,fst S.P Lab,fun _ _ _ u => u.1.1.1,snd S.P Lab,
    fun _ _ _ u => u.2⟩
  refine ⟨D.room,D.extendsR,.inr ⟨S.n,⟨widthPair (Nat.lt_succ_self _)
    (Nat.lt_succ_of_lt hi) _,?_⟩,?_⟩⟩
  · intro w p t d
    change cell ((D.room.v S.n).f w p) = cell ((D.room.v i).f w p)
    rw [D.new,D.old _ hi]
    exact d.1.1.2
  intro T h k e
  obtain ⟨_,f,hf,vars⟩ := h
  let r : Map T.P (S.P ⋄ Lab) := f
  let y := T.v k
  have z (w : Frame) (p : El T.P w) : (T.v S.n).f w p = (r.f w p).2 := by
    rw [vars S.n (Nat.lt_succ_self _),D.new];rfl
  have ent (w p t) (v : T.G.holds w p t) : (agreement A).holds w (r.f w p) t :=
    (hf w p t v).1.2
  have lowY (w p t) (v : T.G.holds w p t) :
      (scope low).holds w ((r.f w p).2,y.f w p) t := by
    have a' : Under (cell (y.f w p)) (cell ((T.v S.n).f w p)) := e.2 w p t v
    rw [z] at a'
    exact ⟨a',(T.ok k _ _ _ v).2⟩
  have eq : evalS (a.rename (plug k)) T.v = A.sub (pairIn r y) := by
    apply eval_ren
    rintro (_|m) hm w p
    · rfl
    change (T.v m).f w p = _
    have ml : m < S.n := by omega
    rw [vars m (Nat.lt_succ_of_lt ml),D.old m ml]
    rfl
  have good := ag.pull (pairIn r y)
  have gv (w p t) (v : T.G.holds w p t) :
      ((guarded S.G guardTy).sub (pairIn r y)).holds w p t :=
    ⟨(hf w p t v).1.1.1,T.ok k w p t v⟩
  constructor
  · rintro ⟨yes,no⟩
    have v := fromEntry (a:=A.a) (b:=true) T.sat r y (by
      intro w p t u
      have a' : Read ((T.v S.n).f w p) true (y.f w p) t := yes.2 w p t u
      rw [z] at a'
      exact ⟨(ent w p t u).1,lowY w p t u,a'⟩)
    apply good.1
    apply v.mp
    intro w p t d
    have ng := no.2 w p t d.1
    rw [evalS,eq] at ng
    exact ⟨gv _ _ _ d.1,d.2,ng⟩
  · rintro ⟨no,yes⟩
    have v := fromEntry (a:=A.b) (b:=false) T.sat r y (by
      intro w p t u
      have a' : Read ((T.v S.n).f w p) false (y.f w p) t := no.2 w p t u
      rw [z] at a'
      exact ⟨(ent w p t u).2,lowY w p t u,a'⟩)
    apply good.1
    apply v.mp
    intro w p t d
    have ps := yes.2 w p t d.1
    rw [eq] at ps
    exact ⟨gv _ _ _ d.1,ps,d.2⟩

theorem fillDense (i : Nat) (a : Syn) : Dense (Filled i a) := by
  intro S
  obtain ⟨R,h,l⟩ := widen S a.width
  obtain ⟨T,e,c|c⟩ := decideAt R (.rel .base i i)
  · exact ⟨T,h.trans e,.inl c⟩
  have hi : max i i + 1 ≤ T.n := c.1
  have l' := e.1
  obtain ⟨V,d,f⟩ := filled (i:=i) (a:=a) T (by omega) (by omega)
    (fun w p t u => c.2 w p t u)
  exact ⟨V,(h.trans e).trans d,f⟩

def AboveBoth (i j : Nat) (S : Room) :=
  ∃ k, S.Says (.rel .earlier i k) ∧ S.Says (.rel .earlier j k)

def upper (S : Room) (i j : Nat) : Ty (S.P ⋄ Lab) :=
  nominal (fun w v => Under (cell ((S.v i).f w v.1)) (cell v.2) ∧
                        Under (cell ((S.v j).f w v.1)) (cell v.2))
    (by
      intro w k x h
      change Under (cell ((S.v i).f w ((S.P w).go k x.1))) _ ∧
        Under (cell ((S.v j).f w ((S.P w).go k x.1))) _
      rw [Map.act,Map.act]
      exact ⟨h.1.act k,h.2.act k⟩)

def ready : Ty Lab where
  r := 7
  ok := .inr (by decide)
  holds w x t := Out w x t ∧ Full w x t
  reg w := ((exclusion low ⊓ₜ decision low).reg w)

theorem blankReady {w : Frame} {c : Cell} {u : Nat} {t : SeqN}
    (ne : c ≠ []) (hc : Cap c u) (hu : w.e 0 ≤ u) (lt : t 5 ≤ t 7) :
    ready.holds w (Bundle.blank c u ne hc hu).obj t := by
  let B : Bundle w := Bundle.blank c u ne hc hu
  constructor
  · intro j y _ d
    have e := (B.read (b:=true) (j:=j) (y:=y) (t:=onSeq j t) d.1.1).mp d.2.1
    exact False.elim (Bool.noConfusion (show true = false from e))
  · intro j y _ d
    have p : Read (send j B.obj) false y (onSeq j t) :=
      (B.read (b:=false) (j:=j) (y:=y) d.1.1).mpr rfl
    have q := d.2.2
    have h : w.C (w.s.pt j (t 5)) :=
      Ty.close (A:=atom false) (p:=(send j B.obj,y)) (t:=onSeq j t) q p
    exact w.up _ _ (ptMono j lt) h

theorem joinDense (i j : Nat) : Dense (AboveBoth i j) := by
  intro S
  obtain ⟨T,h,hl⟩ := widen S (max i j+1)
  let X := snd T.P Lab
  let F := T.G.wk Lab ⊓ₜ upper T i j ⊓ₜ (active ⊓ₜ ready).sub X
  have s : Sat F := by
    apply T.sat.moveOn 1 (10+T.G.r)
    intro w hw Y p hp d
    have e := Y.step 0 1 (by decide) (by decide)
    obtain ⟨c,k,l,a⟩ := Zerm.join (T.ok i _ _ _ d).1 (T.ok j _ _ _ d).1 e
      (Y.good 0 (by decide)) (by omega)
    have u : c ≠ [] := by intro hc;have := k.1;rw [hc] at this;simp at this
    have z0 := w.zero _ (Y.good 1 (by decide))
    have z : w.e 0 ≤ Y.y 1 0 - 1 := by omega
    have v : Cap c (Y.y 1 0 - 1) := fun b hb => Nat.le_sub_one_of_lt (a b hb).1
    let B := Bundle.blank c _ u v z
    exact ⟨(p,B.obj),avPair.mpr ⟨hp.pass e,show Y.y 1 0 - 1 < Y.y 1 0 by omega⟩,
      ⟨Ty.pass (A:=T.G) (by omega) e hp d,k,l⟩,a,blankReady _ _ _ (Frame.weak
        (Y.good 1 (by decide)) (by decide) (by omega))⟩
  have q := acquire s X (fun _ _ _ d => ⟨d.2.1,d.2.2⟩)
  let D : Extra T := ⟨_,_,q,fst T.P Lab,fun _ _ _ u => u.1.1.1,X,fun _ _ _ u => u.2⟩
  have m : i < T.n := by omega
  have n : j < T.n := by omega
  refine ⟨D.room,h.trans D.extendsR,T.n,⟨widthPair (Nat.lt_succ_of_lt m)
    (Nat.lt_succ_self T.n) _,?_⟩,⟨widthPair (Nat.lt_succ_of_lt n) (Nat.lt_succ_self T.n) _,?_⟩⟩
  · intro w p t a
    change Under (cell ((D.room.v i).f w p)) (cell ((D.room.v T.n).f w p))
    rw [D.old i m,D.new];exact a.1.1.2.1
  · intro w p t a
    change Under (cell ((D.room.v j).f w p)) (cell ((D.room.v T.n).f w p))
    rw [D.old j n,D.new];exact a.1.1.2.2
end Zerm.Room
