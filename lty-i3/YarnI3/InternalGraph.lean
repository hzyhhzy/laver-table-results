import YarnI3.Certificate
import YarnI3.Standard
import F1PA.OmegaPA

/-! Soundness of a bounded computation inside nonstandard set models.
Every graph below is a set obtained by separation in the object model.
The recursion count need not be a standard numeral. -/
namespace YarnI3
open F1PA.Sets
open scoped F1PA.Sets.World
open LTF.A.Model (Definable₂ S num mark le lt IsPA dp_and dp_lt dp_mark dt_const dt_var)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

namespace Inner
variable {X : Type} (A : World X)

theorem binary_map (d : X) (sub : Sub A.rel d A.w) (P : A.NatIn → A.NatIn → Prop)
    (defP : Definable₂ P) (low : ∀ i x, P i x → A.rel i.val d)
    (total : ∀ i : A.NatIn, A.rel i.val d → ∃ x, P i x ∧ ∀ y, P i y → x = y) :
    ∃ f, Maps A.rel f d A.w ∧ ∀ i x : A.NatIn, At A.rel f i.val x.val ↔ P i x := by
  obtain ⟨l,h⟩ := defP
  have cov : LTF.A.Model.Cover l l.get := by
    intro x hx
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hx
    exact ⟨j,hj⟩
  obtain ⟨p,v⟩ := h l.get cov
  obtain ⟨B,full⟩ := pair_space A.U A.w
  obtain ⟨f,hf⟩ := F1PA.Sets.cut A.U B (A.presentation.fresh_pair l.get P p v)
  have unpack {x y : X} (q : At A.rel f x y) :
      ∃ i j : A.NatIn, i.val = x ∧ j.val = y ∧ P i j := by
    obtain ⟨z,hz,k⟩ := q
    obtain ⟨_,i,j,u,w⟩ := (hf z).mp hz
    exact ⟨i,j,(u.inj k).1,(u.inj k).2,w⟩
  have hit (i x : A.NatIn) (q : P i x) : At A.rel f i.val x.val := by
    obtain ⟨z,k⟩ := ordered A.U i.val x.val
    exact ⟨z,(hf z).mpr ⟨full z _ _ i.property x.property k,i,x,k,q⟩,k⟩
  refine ⟨f,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro z m
    obtain ⟨_,i,j,k,q⟩ := (hf z).mp m
    exact ⟨_,low _ _ q,_,k⟩
  · intro a ha
    let i : A.NatIn := ⟨a,sub a ha⟩
    obtain ⟨x,hx,u⟩ := total i ha
    refine ⟨x.val,hit i x hx,fun y g => ?_⟩
    obtain ⟨j,k,ij,ky,v⟩ := unpack g
    have e : j = i := Subtype.ext ij
    subst j
    exact (congrArg Subtype.val (u _ v)).trans ky
  · intro x y h
    obtain ⟨_,j,_,rfl,_⟩ := unpack h
    exact j.property
  intro i x
  refine ⟨fun p => ?_,hit i x⟩
  obtain ⟨j,k,u,v,q⟩ := unpack p
  have e : j = i := Subtype.ext u
  have m : k = x := Subtype.ext v
  rwa [e,m] at q

theorem next (x : A.NatIn) : Succ A.rel x.val (S x).val := A.presentation.next x

theorem loop_map (g k : A.NatIn)
    (all : ∀ i, le i k → ∃ u, lt u g ∧ mark g i u)
    (uniq : ∀ i, le i k → ∀ u v, lt u g → lt v g → mark g i u → mark g i v → u = v) :
    ∃ f, Maps A.rel f (S k).val A.w ∧
      ∀ i u : A.NatIn, At A.rel f i.val u.val ↔ lt i (S k) ∧ lt u g ∧ mark g i u := by
  letI : IsPA A.NatIn := A.pa
  apply binary_map A (S k).val (nice A.U A.W (A.nat (S k))).2.1
    (fun i u => lt i (S k) ∧ lt u g ∧ mark g i u)
  · exact dp_and (dp_lt (dt_var 0) (dt_const _))
      (dp_and (dp_lt (dt_var 1) (dt_const _)) (dp_mark (dt_const g) (dt_var 0) (dt_var 1)))
  · exact fun _ _ q => q.1
  intro i l
  have u : le i k := LTF.A.Model.lt_succ.mp l
  obtain ⟨x,p,q⟩ := all i u
  exact ⟨x,⟨l,p,q⟩,fun y r => uniq i u x y p r.2.1 q r.2.2⟩

theorem values_cons {n} (x : Fin n → A.NatIn) (a : A.NatIn) :
    (fun j => (cons a x j).val) = cons a.val (fun j => (x j).val) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem test_graph {n} (p : PR n) {x : Fin n → A.NatIn} {y b : A.NatIn}
    (ok : p.Test le x y b) : p.Graph A.rel (fun i => (x i).val) y.val := by
  letI : IsPA A.NatIn := A.pa
  induction p generalizing y with
  | zero => change y = num 0 at ok; subst y; exact A.zero_ok
  | arg i => change y = x i at ok; exact (congrArg Subtype.val ok).symm
  | succ p ih =>
    obtain ⟨z,_,rfl,h⟩ := ok
    exact ⟨_,ih h,next A z⟩
  | loop p q r hp hq hr =>
    obtain ⟨k,_,z,_,g,_,u,v,ini,all,uniq,step,last⟩ := ok
    obtain ⟨f,hf,atf⟩ := loop_map A g k all uniq
    have bound {i w} (h : mark g i w) : lt w g :=
      LTF.A.Model.lt_trans (LTF.A.Model.snd_lt_pair ..) (F1PA.Reading.Packet.below h)
    have ini' := (atf (num 0) z).mpr ⟨LTF.A.Model.zero_lt_succ _,bound ini,ini⟩
    obtain ⟨a,small,m⟩ := all k (LTF.A.Model.le_refl _)
    have hit : At A.rel f k.val y.val := by
      rw [last a small m]
      exact (atf _ _).mpr ⟨LTF.A.Model.lt_succ_self _,small,m⟩
    refine ⟨_,hp u,_,f,A.zero.val,next A k,hf.1,A.zero_ok,⟨_,hq v,ini'⟩,hit,?_⟩
    intro t l
    let i : A.NatIn := ⟨t,(nice A.U A.W (A.nat k)).2.1 _ l⟩
    have li : lt i k := l
    obtain ⟨x,rx,hx⟩ := all i (LTF.A.Model.le_of_lt li)
    obtain ⟨w,rw',hw,eval⟩ := step i li x rx hx
    have result := hr eval
    rw [values_cons,values_cons] at result
    exact ⟨_,_,_,next A i,
      (atf i x).mpr ⟨LTF.A.Model.lt_trans li (LTF.A.Model.lt_succ_self _),rx,hx⟩,
      (atf (S i) w).mpr ⟨LTF.A.Model.succ_lt_succ li,rw',hw⟩,result⟩

end Inner
end
end YarnI3
