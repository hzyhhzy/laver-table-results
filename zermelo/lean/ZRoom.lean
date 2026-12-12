import ZSyntax
import FiniteSystem
/-! Open finite diagrams with a fixed initial segment of indices. -/
set_option autoImplicit false
namespace Zerm
open LaverCPS LaverCPS.InnerInduction

structure Room where
  P : Dom
  G : Ty P
  sat : Sat G
  n : Nat
  v : Assign P
  ok : Adequate G v

namespace Room
variable {S T U : Room}

def Ext (S T : Room) : Prop :=
  S.n ≤ T.n ∧ ∃ f : Map T.P S.P,
    (∀ w p t, T.G.holds w p t → S.G.holds w (f.f w p) t) ∧
    ∀ i, i < S.n → ∀ w p, (T.v i).f w p = (S.v i).f w (f.f w p)
infix:50 " ≼ᵣ " => Zerm.Room.Ext

theorem same (S : Room) : S ≼ᵣ S :=
  ⟨Nat.le_refl _,ident _,fun _ _ _ h => h,fun _ _ _ _ => rfl⟩
theorem Ext.trans (h : S ≼ᵣ T) (k : T ≼ᵣ U) : S ≼ᵣ U := by
  obtain ⟨l,f,hf,a⟩ := h
  obtain ⟨m,g,hg,b⟩ := k
  exact ⟨Nat.le_trans l m,f.comp g,fun w p t v => hf w _ _ (hg w p t v),
    fun i hi w p => (b i (Nat.lt_of_lt_of_le hi l) _ _).trans (a i hi _ _)⟩

def refineBy (S : Room) {H : Ty S.P} (s : Sat H)
    (h : ∀ w p t, H.holds w p t → S.G.holds w p t) : Room :=
  ⟨S.P,H,s,S.n,S.v,fun i w p t v => S.ok i w p t (h w p t v)⟩
theorem refines (S : Room) {H : Ty S.P} (s : Sat H) (h) :
    S ≼ᵣ S.refineBy s h := ⟨Nat.le_refl _,ident _,h,fun _ _ _ _ => rfl⟩

structure Extra (S : Room) where
  Q : Dom
  H : Ty Q
  sat : Sat H
  f : Map Q S.P
  prev : ∀ w p t, H.holds w p t → S.G.holds w (f.f w p) t
  z : Map Q Lab
  ok : ∀ w p t, H.holds w p t → guardTy.holds w (z.f w p) t

namespace Extra
variable (D : Extra S)

def insert : Assign D.Q := fun i =>
  if i < S.n then (S.v i).comp D.f else D.z

def room : Room where
  P := D.Q
  G := D.H
  sat := D.sat
  n := S.n+1
  v := D.insert
  ok := by
    intro i w p t h
    unfold insert
    split
    · exact S.ok _ _ _ _ (D.prev w p t h)
    · exact D.ok _ _ _ h

theorem old (i) (l : i < S.n) : D.room.v i = (S.v i).comp D.f :=
  if_pos l
theorem new : D.room.v S.n = D.z := if_neg (Nat.lt_irrefl _)
theorem extendsR : S ≼ᵣ D.room :=
  ⟨Nat.le_succ _,D.f,D.prev,fun i h w p => by rw [D.old i h];rfl⟩
end Extra

def numerical {P : Dom} (f : Map P Lab) : Map P N where
  f w p := coord (f.f w p)
  act w j p := by rw [f.act];rfl
  bound w p := Nat.le_trans (num_le _) (f.bound ..)
def liftN {P : Dom} (f : Map P N) : Map P Lab where
  f w p := point w (f.f w p)
  act w j p := by rw [f.act];rfl
  bound w p := f.bound w p

def more (S : Room) : Extra S :=
  ⟨S.P,S.G,S.sat,ident _,fun _ _ _ h => h,S.v 0,S.ok 0⟩

theorem widen (S : Room) (n : Nat) : ∃ T, S ≼ᵣ T ∧ n ≤ T.n := by
  induction n with
  | zero => exact ⟨S,same S,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨T,h,e⟩ := ih
    exact ⟨T.more.room,h.trans T.more.extendsR,Nat.succ_le_succ e⟩

def Says (S : Room) (a : Syn) : Prop :=
  a.width ≤ S.n ∧ ∀ w p t, S.G.holds w p t → (evalS a S.v).a.holds w p t

theorem Says.up {a : Syn} (h : S.Says a) (e : S ≼ᵣ T) : T.Says a := by
  obtain ⟨l,f,hf,eq⟩ := e
  refine ⟨Nat.le_trans h.1 l,?_⟩
  rw [eval_sub a S.v T.v f (fun i hi => eq i (Nat.lt_of_lt_of_le hi h.1))]
  exact fun w p t d => h.2 w _ _ (hf w p t d)

theorem impossible {a : Syn} (h : S.Says a) (k : S.Says a.flip) : False :=
  (eval_good S.v S.ok a).1 (S.sat.mp fun _ _ _ v => ⟨v,h.2 _ _ _ v,k.2 _ _ _ v⟩)

theorem decideAt (S : Room) (a : Syn) :
    ∃ T, S ≼ᵣ T ∧ (T.Says a ∨ T.Says a.flip) := by
  obtain ⟨T,h,f⟩ := widen S a.width
  rcases (eval_good T.v T.ok a).casesOnSat T.sat (fun _ _ _ l => l) with b|b
  · exact ⟨_,h.trans (T.refines b (fun _ _ _ l => l.1)),
      .inl ⟨f,fun _ _ _ l => l.2⟩⟩
  · exact ⟨_,h.trans (T.refines b (fun _ _ _ l => l.1)),
      .inr ⟨f,fun _ _ _ l => l.2⟩⟩

theorem pairYes {a b : Syn} (h : S.Says (a.both b)) :
    ∃ T, S ≼ᵣ T ∧ T.Says a ∧ T.Says b := by
  have l : max a.width b.width ≤ S.n := h.1
  have s := S.sat.takeK (A:=(evalS a S.v).a ⊓ₜ (evalS b S.v).a) (fun w p t d => h.2 w p t d)
  exact ⟨_,S.refines s (fun _ _ _ z => z.1),
    ⟨Nat.le_trans (Nat.le_max_left ..) l,fun _ _ _ z => z.2.1⟩,
    ⟨Nat.le_trans (Nat.le_max_right ..) l,fun _ _ _ z => z.2.2⟩⟩
theorem pairNo {a b : Syn} (h : S.Says (a.both b).flip) :
    ∃ T, S ≼ᵣ T ∧ (T.Says a.flip ∨ T.Says b.flip) := by
  have l : max a.width b.width ≤ S.n := h.1
  rcases S.sat.orK (A:=(evalS a S.v).b) (B:=(evalS b S.v).b) (fun w p t d => h.2 w p t d)
    with s|s
  · exact ⟨_,S.refines s (fun _ _ _ z => z.1),
      .inl ⟨Nat.le_trans (Nat.le_max_left ..) l,fun _ _ _ z => z.2⟩⟩
  · exact ⟨_,S.refines s (fun _ _ _ z => z.1),
      .inr ⟨Nat.le_trans (Nat.le_max_right ..) l,fun _ _ _ z => z.2⟩⟩

theorem stepsWidth (a : Syn) (ρ : Nat → Nat) (n : Nat)
    (h : ∀ i, i < a.width → ρ i < n) : (a.rename ρ).width ≤ n := by
  induction a generalizing n ρ with
  | rel r i j | edge i j =>
    simp only [Syn.width] at h
    have u := h i (by omega)
    have v := h j (by omega)
    simp only [Syn.rename,Syn.width];omega
  | flip _ ih => exact ih ρ n h
  | both a b l r =>
    simp only [Syn.width] at h
    exact Nat.max_le.mpr ⟨l _ _ (fun i f => h i (by omega)),r _ _ (fun i f => h i (by omega))⟩
  | some a ih =>
    simp only [Syn.width] at h
    have u : (a.rename (raise ρ)).width ≤ n+1 := by
      apply ih
      rintro (_|i) f
      · exact Nat.succ_pos _
      · exact Nat.succ_lt_succ (h i (by omega))
    simp only [Syn.width,Syn.rename];omega

theorem someYes {a : Syn} (h : S.Says a.some) :
    ∃ T, S ≼ᵣ T ∧ T.Says (a.rename (plug S.n)) := by
  let R := (evalS a (expand S.v)).a
  let K := guardTy.sub (snd S.P Lab) ⊓ₜ R
  have s := S.sat.takeB (E:=K) (fun w p t d => h.2 w p t d)
  let D : Extra S := ⟨_,_,s,fst S.P Lab,fun _ _ _ u => u.1,snd S.P Lab,
    fun _ _ _ u => u.2.1⟩
  have l : a.width-1 ≤ S.n := h.1
  refine ⟨D.room,D.extendsR,stepsWidth _ _ _ ?_,?_⟩
  · rintro (_|i) hi
    · exact Nat.lt_succ_self _
    · change i < S.n+1;omega
  · rw [eval_ren a (plug S.n) (expand S.v) D.room.v (ident (S.P ⋄ Lab))]
    · exact fun w p t u => u.2.2
    · rintro (_|i) hi w p
      · change (D.room.v S.n).f w p = _
        rw [D.new];rfl
      · change (D.room.v i).f w p = _
        rw [D.old i (by omega)];rfl

theorem someNo {a : Syn} (h : S.Says a.some.flip) (i : Nat)
    (k : S.Says (a.rename (plug i))) : False := by
  let f := (ident S.P).pair (S.v i)
  have e := eval_ren a (plug i) (expand S.v) S.v f (by
    rintro (_|j) _ _ _ <;> rfl)
  let R := evalS a (expand S.v)
  have g := eval_good (expand S.v) S.ok.expandA a
  have c : Sat (S.G ⊓ₜ ¬ₜ R.b.sub f) := by
    apply (S.sat.branch _).resolve_left
    intro o
    apply g.1
    apply o.forget (fun w p t hp u => ?_)
    have b := k.2 w p t u.1
    rw [e] at b
    exact ⟨f.f w p,Nat.lt_of_le_of_lt (f.bound ..) hp,⟨u.1,S.ok i _ _ _ u.1⟩,b,u.2⟩
  exact c.callK (E:=guardTy.sub (snd S.P Lab) ⊓ₜ ¬ₜ R.b) (S.v i)
    fun w p t d => ⟨h.2 _ _ _ d.1,S.ok i _ _ _ d.1,unSubK R.b f d.2⟩
end Room
end Zerm
