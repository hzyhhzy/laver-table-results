import F1PA.RankCover
/-! Fixing ordinal indices below a bound fixes the corresponding rank.
The least possible failure is selected by an actual separation in ZF. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
variable {X M I J : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}

open LTF.A.Model (add mul lt_irrefl le_refl zero_le lt_succ lt_of_lt_of_le
 lt_of_le_of_lt le_of_lt lt_succ_self zero_lt_succ le_trans le_of_not_lt not_lt_of_le lt_trans)
variable [Ops M] {A : Presentation r w M}

variable {θ δ η U V W R T' G H Y d q o s t : X}

variable {a' b' c' f' g' : X}

theorem Ladder.initial_graph (Zf : PureZF r) (lim : Limit r θ) (L : Level r θ U)
    (d : Ladder r θ U G) (at' : r a θ) (p : At r G a b) :
    ∃ H, r H U ∧ Restricted r G a H ∧ RankCover r U a b H := by
  obtain ⟨z,sz,F⟩ := d.graph
  obtain ⟨H,h⟩ := F.truncate Zf (show Sub r a z from
    fun i m => sz.sub i (lim.1.1 _ at' _ m))
  have B := d.lower Zf lim.1 at' p
  have o := lim.1.lower at'
  obtain ⟨W,u,_,t⟩ := L.space Zf lim at' B
  refine ⟨H,t H ?_,h,?_⟩
  · intro q qh
    obtain ⟨i,ia,y,g⟩ := h.1.1 _ qh
    have iy := h.2 _ _ ⟨_,qh,g⟩
    have by' : r y b := (d.levels _ _ p y).mpr ⟨i,ia,y,iy,fun _ s => s⟩
    exact u _ ⟨i,y,B.contains Zf o.1 _ ia,by',g⟩
  intro x xb
  obtain ⟨i,ia,y,g,m⟩ := (d.levels _ _ p x).mp xb
  refine ⟨i,ia,fun v _ iv => ?_⟩
  rw [F.unique (h.2 _ _ iv) g]
  exact m

namespace Presentation
variable [IsPA M] (A : Presentation r w M)
include A

theorem fixed_subsets (lim : Limit r θ) (L : Level r θ U) (T : Trans r V)
    (E : Elem r f U V) (d : Ladder r θ U G) (at' : r a θ) (h : At r G a b)
    (fix : At r f a a) (fixi : ∀ i, r i a → At r f i i)
    (ih : ∀ i, r i a → ∀ c, At r G i c → ∀ z, Sub r z c → At r f z z)
    (sub : Sub r x b) : At r f x x := by
  have B := d.lower A.U lim.1 at' h
  have bu := L.member A.U lim.1 at' B
  have xu := L.lift A.U lim.1 at' B sub
  have tr := L.transitive lim.1.1
  obtain ⟨H,m,rH,q⟩ := d.initial_graph A.U lim L at' h
  obtain ⟨H',jH⟩ := E.1.1.get m
  obtain ⟨b',jb⟩ := E.1.1.get bu
  obtain ⟨y,jy⟩ := E.1.1.get xu
  have cov := A.carry_cover tr T E fix jb jH q
  have small : Sub r b' b := by
    intro z u
    obtain ⟨i,ia,v⟩ := cov z u
    obtain ⟨P,p⟩ := rH.1.get ia
    have ip := rH.2 _ _ p
    have fp := ih i ia P ip P (fun _ h => h)
    have g := A.carry_graph tr T E jH (fixi i ia) fp p
    exact (d.levels _ _ h _).mpr ⟨i,ia,P,ip,v _ (E.1.2 _ _ fp) g⟩
  have eq (z : X) (zb : r z b) : r z x ↔ r z y := by
    obtain ⟨i,ia,c,k,t⟩ := (d.levels _ _ h z).mp zb
    exact A.carry_mem E (ih _ ia _ k _ t) jy
  have m := A.carry_sub T E jy jb sub
  have same := ext A.U (a:=x) (b:=y) fun z =>
    ⟨fun h => (eq z (sub _ h)).mp h,fun h => (eq z (small _ (m _ h))).mpr h⟩
  subst y
  exact jy

theorem fixed_rank (lim : Limit r θ) (L : Level r θ U) (T : Trans r V)
    (E : Elem r f U V) (o : Ordinal r δ) (s : Sub r δ θ) (W' : Level r δ W)
    (fix : ∀ i, r i δ → At r f i i) : ∀ x, r x W → At r f x x := by
  obtain ⟨G,d⟩ := L.ladder
  let bad := fun i => ∃ b, At r G i b ∧ ∃ x, Sub r x b ∧ ¬At r f x x
  have defb : Local r (Root id) bad := by
    unfold bad
    apply Local.ex
    apply Local.both (Local.at_ (.const _) (Var.root id).wk (Var.top _))
    apply Local.ex
    exact (Local.sub (Var.top _) (Var.use (More.prev More.this))).both
      (Local.at_ (.const _) (Var.top _) (Var.top _)).neg
  obtain ⟨C,H⟩ := Local.set A.U δ defb
  intro x xw
  apply Classical.byContradiction
  intro n
  obtain ⟨k,u⟩ := W'.ladder
  obtain ⟨i,m,b,p,t⟩ := (u.levels _ _ u.root x).mp xw
  obtain ⟨b',j⟩ := d.get (s _ m)
  have eq := (u.lower A.U o m p).unique A.U (o.2.1 _ m) (d.lower A.U lim.1 (s _ m) j)
  subst b'
  obtain ⟨a,h,low⟩ := foundation A.U ((H _).mpr ⟨m,b,j,x,t,n⟩)
  obtain ⟨ad,B,q,z,w,no⟩ := (H _).mp h
  apply no
  refine A.fixed_subsets lim L T E d (s _ ad) q (fix _ ad)
    (fun i ia => fix i (o.1 _ ad _ ia)) ?_ w
  intro i ia c g y yc
  exact Classical.byContradiction fun k =>
    low _ ia ((H _).mpr ⟨o.1 _ ad _ ia,c,g,y,yc,k⟩)

theorem trace_fixed (lim : Limit r θ) (L : Level r θ U) (T : Trans r V)
    (E : Elem r f U V) (t : MemTrace r U f R) (o : Ordinal r δ) (s : Sub r δ θ)
    (W' : Level r δ W) (q : Quiet r δ R) (one : IdTrace r U Y) : Match r W R Y := by
  have fix := A.fixed_ordinal o (fun _ h => L.contains A.U lim.1.1 _ (s _ h))
    (L.transitive lim.1.1) T E t q
  have all := A.fixed_rank lim L T E o s W' fix
  apply match_of_at A.U
  intro x y xw yw
  have hx := all _ xw
  have xu := E.1.1.dom hx
  have yu := E.1.1.dom (all _ yw)
  exact (t.at_value A.U E.1.1 xu yu hx).trans (one.at_ A.U xu yu).symm

end Presentation
end
end F1PA.Sets
