import ZCalc
/-! Numerical induction is needed only on a single row. Comprehension
    on the bottom cell then implies all the required induction schemes. -/
set_option autoImplicit false
namespace Zerm.Room
open LaverCPS LaverCPS.InnerInduction
variable {S T : Room} {i j : Nat}

def Row (S : Room) (i : Nat) : Ty (S.P ⋄ N) :=
  (atom true).sub (((S.v i).comp (fst _ N)).pair (liftN (snd S.P N)))

def Refuses (S : Room) (i : Nat) (f : Val → Nat) :=
  ∀ w p t, S.G.holds w p t → Deny ((S.v i).f w p) true (point w (f (S.sample w p))) t
def InductiveCase (i j : Nat) (S : Room) :=
  i < S.n ∧ (S.Says (Syn.rel .base j j).flip ∨ S.Says (.edge i j) ∨
    S.Refuses i (fun _ => 0) ∨
    ∃ k, S.Says (.rel .base k k) ∧ S.Says (.edge i k) ∧ S.Refuses i (fun v => v k+1))

theorem deriveInd (S : Room) (i j : Nat) (hi : i < S.n) (hj : S.Says (.rel .base j j)) :
    ∃ T, S ≼ᵣ T ∧ InductiveCase i j T := by
  let A := S.Row i
  let X := numerical (S.v j)
  let f := (ident S.P).pair X
  rcases S.sat.branch (A.sub f) with k|k
  · let T := S.refineBy k (fun _ _ _ d => d.1)
    have l : j < S.n := by
      have : max j j + 1 ≤ S.n := hj.1
      omega
    refine ⟨T,S.refines k _,hi,.inr (.inl ⟨widthPair hi l .base,?_⟩)⟩
    intro w p t u
    change Read ((S.v i).f w p) true ((S.v j).f w p) t
    rw [point_of_empty ((S.v j).f w p) (hj.2 w p t u.1)]
    exact u.2
  rcases k.shortInd A X (fun _ _ _ d => unSubK A f d.2) with v|v
  · let T := S.refineBy v (fun _ _ _ d => d.1.1)
    refine ⟨T,S.refines v _,hi,.inr (.inr (.inl ?_))⟩
    intro w p t d m a
    apply d.2 m
    change Read ((S.v i).f w ((S.P w).go m p)) true (point w 0) (onSeq m t)
    erw [Map.act]
    exact a
  · let D : Extra S := ⟨_,_,v,fst S.P N,fun _ _ _ d => d.1.1,liftN (snd _ N),
      fun _ _ _ _ => guardPt _ _ _⟩
    have il := Nat.lt_succ_of_lt hi
    refine ⟨D.room,D.extendsR,il,.inr (.inr (.inr ⟨S.n,
      ⟨widthPair (Nat.lt_succ_self _) (Nat.lt_succ_self _) _,?_⟩,
      ⟨widthPair il (Nat.lt_succ_self _) .base,?_⟩,?_⟩))⟩
    · intro w p t r
      change cell ((D.room.v S.n).f w p) = []
      rw [D.new];rfl
    · intro w p t r
      change Read ((D.room.v i).f w p) true ((D.room.v S.n).f w p) t
      rw [D.old _ hi,D.new];exact r.2.1
    · intro w p t r
      simp only [sample]
      rw [D.old _ hi,D.new]
      intro m a
      apply r.2.2 m
      change Read ((S.v i).f w ((S.P w).go m p.1)) true (point w (Nat.succ p.2)) (onSeq m t)
      erw [Map.act]
      exact a

theorem indDense (i j : Nat) : Dense (InductiveCase i j) := by
  intro S
  obtain ⟨T,h,l⟩ := widen S (i+1)
  obtain ⟨U,e,r|r⟩ := T.decideAt (.rel .base j j)
  · obtain ⟨R,v,g⟩ := U.deriveInd i j (Nat.le_trans l e.1) r
    exact ⟨R,(h.trans e).trans v,g⟩
  exact ⟨U,h.trans e,Nat.le_trans l e.1,.inl r⟩

theorem Refuses.later {f : Val → Nat} (h : Refuses S i f)
    (hi : i < S.n) (ok : ∀ x y, (∀ k, k < S.n → x k = y k) → f x = f y)
    (e : S ≼ᵣ T) : Refuses T i f := by
  obtain ⟨l,m,gm,a⟩ := e
  intro w p t g
  rw [a i hi,ok (T.sample w p) (S.sample w (m.f w p)) (by
    intro k hk;unfold sample;rw [a k hk])]
  exact h w _ _ (gm w p t g)

theorem Refuses.noEntry {f : Val → Nat} (h : Refuses S i f) (k : Nat)
    (c : S.Says (.rel .base k k)) (d : S.Says (.edge i k)) (e : S.digit k = f S.digit) :
    False := by
  have g := S.recorded.1
  have r : Read (S.label i) true (S.label k) S.now := d.2 _ _ _ g
  have a : cell (S.label k) = [] := c.2 _ _ _ g
  have p : S.label k = point S.fr (f S.digit) := (point_of_empty _ a).trans (congrArg _ e)
  rw [p] at r
  exact S.recorded.2.2.2 (Ty.close (A:=atom true) (p:=(S.label i,point _ (f S.digit)))
    (t:=S.now) (h _ _ _ g) r)
end Zerm.Room
