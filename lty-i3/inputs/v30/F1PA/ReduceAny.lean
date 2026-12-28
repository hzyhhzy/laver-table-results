import F1PA.BinaryPA

/-! Projection modulo a divisor of a completely arbitrary positive table
size. Only the target table is required to satisfy the last-column law. -/
namespace F1PA.Machine
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 1300000
variable {M : Type} [Ops M] {d i b a c y t z j u v w f q l : M} {n : Nat}
variable {m n' r s p o k : M}


def Residue (b a r : M) := Valid b r ∧ ∃ u, a = add (mul b u) r

theorem residue_def (b : M) : Definable₂ (Residue b) := by
  unfold Definable₂ Residue
  apply dp_and (dp_valid (dt_const b) (dt_var 1))
  apply dp_ex
  exact dp_eq (dt_var 1) (dt_add (dt_mul (dt_const b) (dt_var 0)) (dt_var 2))

variable [IsPA M]
theorem Residue.start (h : Valid b a) : Residue b a a :=
  ⟨h,num 0,by rw [mul_zero,zero_add]⟩

theorem Residue.mult (pb : lt (num 0) b) (pd : lt (num 0) d)
    (q : ∃ t, d = mul b t) : Residue b d b := by
  obtain ⟨x,rfl⟩ := q
  rcases zero_or_succ x with e|⟨i,e⟩
  · rw [e,mul_zero] at pd; exact (lt_irrefl _ pd).elim
  rw [e,mul_succ]; exact ⟨Valid.top pb,i,rfl⟩

theorem Residue.next (h : Residue b a i) : ∃ u, Residue b (S a) u ∧ Next b i u := by
  obtain ⟨⟨p,l|l⟩,y,rfl⟩ := h
  · exact ⟨_,⟨Valid.succ l,_,(add_succ _ _).symm⟩,.inl ⟨l,rfl⟩⟩
  · subst i
    exact ⟨_,⟨Valid.one p,S y,by rw [mul_succ,numeral 0,add_succ,add_zero]⟩,.inr ⟨rfl,rfl⟩⟩

theorem Residue.exists_of_pos (pb : lt (num 0) b) (pa : lt (num 0) a) : ∃ r, Residue b a r := by
  let P := fun a => lt (num 0) a → ∃ r, Residue b a r
  have D : Definable P := by
    unfold Definable P
    apply dp_imp (dp_lt (dt_const _) (dt_var 0)); apply dp_ex
    exact app₂ (residue_def b) (dt_var 1) (dt_var 0)
  suffices P a from this pa
  apply induction_on a D
  · exact fun e => (lt_irrefl _ e).elim
  intro x ih _
  rcases zero_le x with p|p
  · obtain ⟨_,g⟩ := ih p; obtain ⟨u,q,_⟩ := g.next; exact ⟨_,q⟩
  · rw [←p,←numeral]; exact ⟨_,Residue.start (Valid.one pb)⟩

theorem separate_blocks (h : lt u v) (iB : le i b) (pj : lt (num 0) j) :
    lt (add (mul b u) i) (add (mul b v) j) := by
  have H := mul_le_mul_left (succ_le_of_lt h) b
  rw [mul_succ] at H
  exact lt_of_le_of_lt (le_trans (add_le_add_left iB _) H) (lt_add_of_pos_right _ pj)

theorem Residue.unique (h : Residue b a i) (q : Residue b a j) : i = j := by
  obtain ⟨vi,u,rfl⟩ := h
  obtain ⟨vj,v,e⟩ := q
  rcases lt_trichotomy u v with l|l|l
  · have d := separate_blocks l vi.2 vj.1
    rw [e] at d; exact (lt_irrefl _ d).elim
  · subst v; exact add_left_cancel e
  have d := separate_blocks l vj.2 vi.1
  rw [e] at d; exact (lt_irrefl _ d).elim

def Quo (d a b c : M) := ∀ u v, Residue d a u → Residue d b v → ∃ w, Residue d c w ∧ Look d u v w
def DivRow (d m x : M) :=
  ∀ a b c, x = tag 0 [m,a,b,c] → Quo d a b c

omit [IsPA M] in
theorem quo_def (d m : M) : Definable (DivRow d m) := by
  unfold Definable DivRow Quo
  apply dp_all; apply dp_all; apply dp_all; apply dp_imp
  · exact dp_eq (dt_var 3) (dt_tag4 0 (dt_const _) (dt_var 2) (dt_var 1) (dt_var 0))
  apply dp_all; apply dp_all
  apply dp_imp (app₂ (residue_def d) (dt_var 4) (dt_var 1))
  apply dp_imp (app₂ (residue_def d) (dt_var 3) (dt_var 0))
  apply dp_ex
  exact dp_and (app₂ (residue_def d) (dt_var 3) (dt_var 0))
    (app₁ prov_def (dt_tag4 0 (dt_const _) (dt_var 2) (dt_var 1) (dt_var 0)))


theorem divisible_projection (pd : lt (num 0) d) (L : Last d) (r : Residue d m d) (q : Look m a b c) :
    Quo d a b c := by
  suffices DivRow d m (tag 0 [m,a,b,c]) from this _ _ _ rfl
  apply trace_induction (quo_def d m) _ q
  intro x recd a b c e u v au bv
  subst x
  have h : checkLook (fun t => Prov step t ∧ DivRow d m t) m a b c := by
    simpa [step,tag,Internal.pair_eq,num_inj,and_assoc] using recd
  rcases h.2.2.2.2.2.2 with ⟨e,f⟩|⟨ad,s⟩
  · subst a; subst c
    rw [au.unique r]
    exact ⟨v,bv,look_top bv.1⟩
  obtain ⟨w,aw,next⟩ := au.next
  rcases s with ⟨e,f⟩|⟨y,t,py,eq,h₁,h₂⟩
  · subst b; subst c
    rw [bv.unique (Residue.start (Valid.one pd))]
    exact ⟨_,aw,first_col au.1.1 next⟩
  subst b
  obtain ⟨i,yi⟩ := Residue.exists_of_pos pd py
  obtain ⟨j,bj,e⟩ := yi.next
  obtain ⟨r,tr,g⟩ := h₁.2 _ _ _ rfl u i au yi
  obtain ⟨s,cs,k⟩ := h₂.2 _ _ _ rfl r w tr aw
  rw [bv.unique bj]
  exact ⟨_,cs,cyclic L next e g k⟩

end
end F1PA.Machine

