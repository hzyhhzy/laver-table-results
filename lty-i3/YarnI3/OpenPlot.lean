import YarnI3.FirstPlot

/-! The two chosen tables occur in one ultrafilter together with all arithmetic requirements and any finite number of later requests. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace ArrayRows
variable {G : Matrix H} {b : Bool} {U V : Col}

namespace Plot
open Concrete

def indexOf (b : Bool) : Nat := if b then 1 else 0

def tables (H : Periods) :
    Domain.Map (Originals (names H)) ((Table.space H).family Bool) := fun _ =>
  ⟨fun x b => (x (indexOf b)).2.2,fun h b => (h (indexOf b)).2.2,fun _ _ => rfl⟩

theorem table_onto (H : Periods) : Domain.Map.Onto (tables H) := by
  intro W i v l T p
  obtain ⟨x,g,_,_⟩ := inhabited_at l
  let y : (Originals (names H) W).α :=
    fun n => (((0 : Nat),Cell.bottom),(x,T (decide (n = 1))))
  refine ⟨y,fun _ => ⟨⟨Nat.zero_le _,trivial⟩,g,p _⟩,?_⟩
  funext b
  cases b <;> rfl

def start (G : Matrix H) := (demand G).pull (tables H)

def conditioned (G : Matrix H) (P : Universal.Condition H) :=
  (start G).both (.plain (Constraint.flag _ (fun W => P W.sys)))

theorem open_start (G : Matrix H) (wf : WellFounded (yarn H).lt)
    {P : Universal.Condition H} (s : Universal.Abundant P) :
    (conditioned G P).Open := by
  intro f n
  let v := n+G.F.length
  let h := v+6
  let m := 2*(G.extra+6)+2*(cost G+1+n)
  have high : 2 ≤ h := Nat.le_add_left _ _ |> Nat.le_trans (by decide : 2 ≤ 6)
  have clock : time h 0 ≤ time h v := by
    rw [time,time]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))) _
  obtain ⟨U,fast,ok⟩ := s f h v m high
  have a := total_of_wf H wf
  let W : Scene H := ⟨h,time h v,_,U,a,high,clock⟩
  have l := U.A.long a high rfl (Nat.le_refl _)
  let i : W.Ix := ⟨0,Nat.lt_trans (Nat.zero_lt_succ _) l⟩
  have b : Block W i m (powerColumn H h v) := by
    apply powers a U.A.run.first
    change c H (U.A.u.stage 0 + width h m) ≤ U.A.u.cap 0
    rw [U.A.run.init,U.A.run.first]
    exact Nat.le_refl _
  have e : W.d i = v := by
    change digit h (U.A.u.stage 0) = v
    rw [U.A.run.first,digit_at]
  have d : (W.stage i).t = time W.h v := U.A.run.first
  obtain ⟨g,r⟩ := initial_block (G:=G) (n := cost G+1+n) d b
  have f₁ : n ≤ v := Nat.le_add_right ..
  have f₂ : G.F.length ≤ v := Nat.le_add_left ..
  have f₃ : v ≤ W.h := Nat.le_add_right v 6
  obtain ⟨C,T,k,t,w,z⟩ := initial G n i g r (Nat.le_trans f₂ f₃) (e.symm ▸ f₂)
  obtain ⟨x,hx,eq⟩ := table_onto H W i (C 0 0)
    (inside (k.1 0 (Nat.zero_le _)).column (Nat.zero_le _)) T w
  refine ⟨⟨W,i,C,x,Nat.le_trans f₁ f₃,e.symm ▸ f₁,k,hx⟩,book i,t,⟨?_,Nat.zero_le _,ok⟩,Nat.zero_le _,fast⟩
  change Nonempty (Landing G i n C (book i) ((tables H W).fn x))
  rwa [eq]

abbrev chosen (r : Run (names H)) :=
  (tables H r.W).fn (r.read ∘ Name.initial)

def Meets (G : Matrix H) (u : Coordinated (names H)) :=
  u.yes (fun r => Nonempty (Landing G r.i r.n r.C r.R (chosen r)))

theorem select (G : Matrix H) (wf : WellFounded (yarn H).lt)
    {P : Universal.Condition H} (s : Universal.Abundant P) :
    ∃ u : Coordinated (names H), Meets G u ∧ u.yes (fun r => P r.W.sys) := by
  obtain ⟨u,h⟩ := Coordinated.create (populated H) (open_start G wf s)
  exact ⟨u,u.mono h (fun _ k => k.1),u.mono h (fun _ k => k.2.2)⟩

theorem exist (G : Matrix H) (wf : WellFounded (yarn H).lt) (s : Universal.Rich H) :
    ∃ u : Coordinated (names H), Meets G u ∧ u.rapid.Verified :=
  select G wf s.batches

end Plot

end ArrayRows

end
end YarnI3
