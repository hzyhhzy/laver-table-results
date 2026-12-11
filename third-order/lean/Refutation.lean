import CappedWitness
set_option autoImplicit false
namespace Third
open Sort3 LaverCPS
variable {g : Ctx} {Γ : Hyps g} {k : Sort3} {w : Frame} {p : El (E g) w} {t : SeqN}

def ctx : Hyps g → Ty (E g)
  | [] => legal g
  | a::Γ => ctx Γ ⊓ₜ (read a).a

theorem ctx_ok (h : (ctx Γ).holds w p t) : (legal g).holds w p t := by
  induction Γ with
  | nil => exact h
  | cons _ _ ih => exact ih h.1

theorem mem {a : Form g} (i : a ∈ Γ) (h : (ctx Γ).holds w p t) :
    (read a).a.holds w p t := by
  induction Γ with
  | nil => cases i
  | cons b Γ ih =>
    rcases List.mem_cons.mp i with rfl|m
    · exact h.2
    exact ih m h.1

theorem mkCtx (h : (legal g).holds w p t)
    (m : ∀ a, a ∈ Γ → (read a).a.holds w p t) : (ctx Γ).holds w p t := by
  induction Γ with
  | nil => exact h
  | cons a Γ ih =>
    exact ⟨ih fun b i => m b (List.mem_cons_of_mem _ i),m a List.mem_cons_self⟩

theorem grow {x : El (D k) w} (h : (ctx Γ).holds w p t) (hx : (guardT k).holds w x t) :
    (ctx (more k Γ)).holds w (p,x) t := by
  refine mkCtx ⟨ctx_ok h,hx⟩ ?_
  intro b i
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp i
  rw [up_read]; exact mem ha h

theorem ctxGood (a : Form (k::g)) (Γ : Hyps g) :
    Signs.Good (guarded (ctx Γ) (guardT k)) (read a) :=
  ⟨fun s => (read_good a).1 (s.mp fun _ _ _ v => ⟨⟨ctx_ok v.1.1,v.1.2⟩,v.2⟩),
   fun s => (read_good a).2 (s.mp fun _ _ _ v => ⟨⟨ctx_ok v.1.1,v.1.2⟩,v.2⟩)⟩

theorem setCollect (a : Form (n::g)) (s : Sat (ctx Γ)) :
    Sat (ctx (setDef a::more r Γ)) := by
  have u := comprehend (P:=E g) (X:=N) (Y:=S) s (ctxGood a Γ) (createsSet (read a))
  apply u.mp
  intro w p t h
  refine ⟨grow (k:=r) h.1.1 h.1.2,?_⟩
  simp only [setDef,Form.all,Form.iffF,Form.imp,read,keep_read]
  exact h.2

theorem famCollect (a : Form (r::g)) (s : Sat (ctx Γ)) :
    Sat (ctx (famDef a::more f Γ)) := by
  have inc (w) : Increasing (E g w) (body w (read a)) := by
    intro b p x y o h
    have rel := rel_ext (g:=g) (w:=w) (p:=p) (q:=p) (k:=r) (x:=x) (y:=y)
      (fun i v => reflAt i _) h
    cases b
    · exact (read_pos a).2 _ _ _ _ rel
    · exact (read_pos a).1 _ _ _ _ rel
  have u := comprehend (P:=E g) (X:=S) (Y:=F) s (ctxGood a Γ) (createsFam (read a) inc)
  apply u.mp
  intro w p t h
  refine ⟨grow (k:=f) h.1.1 h.1.2,?_⟩
  simp only [famDef,Form.all,Form.iffF,Form.imp,read,keep_read]
  exact h.2

theorem useName (a : Form (k::g)) (x : V g k)
    (i : (Form.ex k a).neg ∈ Γ) (s : Sat (ctx Γ)) :
    Sat (ctx ((a.atV x).neg::Γ)) := by
  rcases s.branch (read (a.atV x)).b with h|h
  · exact h
  rw [plug_read] at h
  exact (h.callK (E:= (guardT k).sub (snd (E g) (D k)) ⊓ₜ ¬ₜ (read a).b) (get x)
    fun _ _ _ v => ⟨mem i v.1,get_legal x (ctx_ok v.1),
      unSubK _ ((ident (E g)).pair (get x)) v.2⟩).elim

theorem inductCtx (a : Form (n::g)) (x : VN g)
    (i : (a.atV x).neg ∈ Γ) (s : Sat (ctx Γ)) :
    Sat (ctx (zeroF .z::a.neg::more n Γ)) ∨
    Sat (ctx (succF (.s .z) .z::a.up n::(a.ren (keepArg n n)).neg::more n (more n Γ))) := by
  have k := s.withK (A:=(read (a.atV x)).a)
    (fun h => (read_good (a.atV x)).1 (h.mp fun _ _ _ v => ⟨ctx_ok v.1,v.2,mem i v.1⟩))
  rw [plug_read] at k
  rcases k.shortInd (read a).a (get x) (fun _ _ _ v =>
    unSubK _ ((ident (E g)).pair (get x)) v.2) with l|l
  · left
    have u : Sat (ctx (more n Γ) ⊓ₜ (read (zeroF .z)).a ⊓ₜ ¬ₜ (read a).a) :=
      l.addZero fun _ _ _ v => ⟨⟨grow v.1.1 trivial,rfl⟩,v.2⟩
    rcases (read_good a).casesOnSat u (fun _ _ _ v => ctx_ok v.1.1) with h|h
    · exact (h.collision (B:=(read a).a) fun _ _ _ v => ⟨v.2,v.1.2⟩).elim
    exact h.mp fun _ _ _ v => ⟨⟨v.1.1.1,v.2⟩,v.1.1.2⟩
  right
  let b := a.ren (keepArg n n)
  have u : Sat (ctx (more n (more n Γ)) ⊓ₜ (read (succF (.s .z) .z)).a ⊓ₜ
      (read (a.up n)).a ⊓ₜ ¬ₜ (read b).a) := by
    unfold b
    rw [up_read,keep_read]
    exact l.addOne (snd (E g) N) fun _ _ _ v =>
      ⟨⟨⟨grow (k:=n) (grow (k:=n) v.1.1 trivial) trivial,rfl⟩,v.2.1⟩,v.2.2⟩
  rcases (read_good b).casesOnSat u (fun _ _ _ v => ctx_ok v.1.1.1) with h|h
  · exact (h.collision (B:=(read b).a) fun _ _ _ v => ⟨v.2,v.1.2⟩).elim
  exact h.mp fun _ _ _ v => ⟨⟨⟨v.1.1.1.1,v.2⟩,v.1.1.2⟩,v.1.1.1.2⟩

theorem avoids (h : Close Γ) : ¬ Sat (ctx Γ) := by
  induction h with
  | clash a p q =>
    exact fun s => (read_good a).1 (s.mp fun _ _ _ v => ⟨ctx_ok v,mem p v,mem q v⟩)
  | cut a _ _ u v =>
    exact fun s => ((read_good a).casesOnSat s (fun _ _ _ h => ctx_ok h)).elim u v
  | thin i _ d => exact fun s => d (s.mp fun _ _ _ v => mkCtx (ctx_ok v)
      (fun a j => mem (i a j) v))
  | @dn _ _ a i _ d => exact fun s => d (s.mp fun _ _ _ v => ⟨v,mem (a:=a.neg.neg) i v⟩)
  | @pair g Γ a b i _ d =>
    intro s
    have u := s.takeK (A:=(read a).a ⊓ₜ (read b).a) fun _ _ _ v => mem i v
    exact d (u.mp fun _ _ _ v => ⟨⟨v.1,v.2.2⟩,v.2.1⟩)
  | @branch g Γ a b i _ _ u v =>
    exact fun s => (s.orK (A:=(read a).b) (B:=(read b).b) (fun _ _ _ l => mem i l)).elim u v
  | @fresh g k Γ a i _ d =>
    intro s
    have l := s.takeB (E:=(guardT k).sub (snd (E g) (D k)) ⊓ₜ (read a).a)
      fun _ _ _ v => mem i v
    exact d (l.mp fun _ _ _ v => ⟨grow v.1 v.2.1,v.2.2⟩)
  | useAt x i _ d => exact fun s => d (useName _ x i s)
  | @nonempty g Γ k _ d =>
    intro s
    cases k with
    | n => exact d (s.addZero fun _ _ _ v => grow v trivial)
    | r => exact d ((setCollect (.ar fun _ => True) s).left)
    | f => exact d ((famCollect (.ar fun _ => True) s).left)
  | arithmetic d =>
    intro s
    obtain ⟨w,_,_,p,_,a,_⟩ := s 0
    exact d (nums w p) (fun _ i => mem i a) (fun _ i => mem i a)
  | number b a h _ d => exact fun s => d ((witness s b a h).mp
      fun _ _ _ v => ⟨grow v.1 trivial,v.2⟩)
  | replace a x y i j _ d =>
    intro s
    apply d
    apply s.mp
    intro w p t v
    refine ⟨v,?_⟩
    have l := mem j v
    have e : (get x).f w p = (get y).f w p := mem i v
    rw [plug_read] at l ⊢
    simp only [Signs.sub,Ty.sub,Map.pair,e] at l ⊢
    exact l
  | zero _ d => exact fun s => d (s.addZero fun _ _ _ v => ⟨grow v trivial,rfl⟩)
  | succ x _ d => exact fun s => d (s.addOne (get x) fun _ _ _ v => ⟨grow v trivial,rfl⟩)
  | pred x _ d =>
    intro s
    apply d
    apply s.freshNumber (fun w p => Nat.pred ((get x).f w p))
    · intro w p t ht hp
      have hx := Nat.lt_of_le_of_lt ((get x).bound w p) hp
      have le (m : Nat) : w.e m.pred ≤ w.e m := by
        cases m with
        | zero => exact Nat.le_refl _
        | succ m => exact w.inc m
      exact Nat.le_trans (le _) (Nat.le_trans (Nat.le_of_lt hx)
        (Frame.weak ht (Nat.zero_le _) (Nat.le_refl _)))
    · exact fun _ _ _ v => ⟨grow v trivial,rfl⟩
  | induction a x i _ _ d e => exact fun s => (inductCtx a x i s).elim d e
  | collect a _ d => exact fun s => d (setCollect a s)
  | collectF a _ d => exact fun s => d (famCollect a s)

def Proves (a : Form []) := Close [a.neg]

theorem force {a : Form []} (h : Proves a) {P : Dom} {G : Ty P} (s : Sat G) :
    Sat (G ⊓ₜ (read a).a.sub (unitMap P)) := by
  have ok : Signs.Good ((legal []).sub (unitMap P)) ((read a).sub (unitMap P)) := by
    constructor
    · intro u
      exact (read_good a).1 (u.forget fun _ _ _ hp v =>
        ⟨(),Nat.lt_of_le_of_lt (Nat.zero_le _) hp,v⟩)
    · intro u
      exact (read_good a).2 (u.forget fun _ _ _ hp v =>
        ⟨(),Nat.lt_of_le_of_lt (Nat.zero_le _) hp,v.1,unSubK _ (unitMap P) v.2.1,
          unSubK _ (unitMap P) v.2.2⟩)
  exact (ok.casesOnSat s (fun _ _ _ _ => trivial)).resolve_right fun u =>
    avoids h (u.forget fun _ _ _ hp v =>
      ⟨(),Nat.lt_of_le_of_lt (Nat.zero_le _) hp,trivial,v.2⟩)
end Third
