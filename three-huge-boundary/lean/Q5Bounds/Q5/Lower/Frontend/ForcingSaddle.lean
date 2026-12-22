import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSite



/-! The five hidden cuts in the graph matrix. Keep them local.
Their existence is part of the finite graph, not a new ground axiom. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open SetArithmetic (rename)
open GraphKit
open GraphKit.Orders (regularF)
open Force (Pf K get carry comp pad)
open Q5Bounds.Frontend.SetProof.Order
open private Given Given.mk Given.size Given.left Given.right Given.pf Given.split
  from Hub.CodeEquationForward
open private matrixDepth from Hub.ForcingPinnedTest
open private Line.rename_comp Line.rename_ex from Hub.ClassCost
variable {n m u h d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {j : Fin 8 → Fin n} {f : Fin n → Fin m} {l z y t w : Fin n}

def stageAt (l : Fin n) : HF.Formula n := rename (fun _ => l) dcStage

structure Saddle (Γ : List (HF.Formula n)) (j : Fin 8 → Fin n) (l z y t w : Fin n) : Prop where
  ls : Pf Γ (stageAt l) 192
  zs : Pf Γ (stageAt z) 192
  ys : Pf Γ (stageAt y) 192
  ts : Pf Γ (stageAt t) 192
  ws : Pf Γ (stageAt w) 192
  kz : Pf Γ (.mem (j 1) z) 192
  zl : Pf Γ (.mem z l) 192
  ly : Pf Γ (.mem l y) 192
  yt : Pf Γ (.mem y t) 192
  tw : Pf Γ (.mem t w) 192
  wr : Pf Γ (.mem w (j 3)) 192
  tu : Pf Γ (.mem t (j 2)) 192
  low : Pf Γ (entry (j 0) (j 1) l) 192
  via : Pf Γ (entry (j 0) l t) 192
  high : Pf Γ (entry (j 0) t (j 3)) 192
  center : Pf Γ (entry (j 0) z y) 192
  outer : Pf Γ (entry (j 0) y w) 192

theorem moveStage (i : Force.extend f Γ Δ) (t : Pf Γ (stageAt l) d) :
    Pf Δ (stageAt (f l)) d := by
  have r := carry i t
  rw [stageAt,Line.rename_comp] at r
  exact r

theorem Saddle.map (b : Saddle Γ j l z y t w) (i : Force.extend f Γ Δ) :
    Saddle Δ (f ∘ j) (f l) (f z) (f y) (f t) (f w) :=
  ⟨moveStage i b.ls,moveStage i b.zs,moveStage i b.ys,moveStage i b.ts,moveStage i b.ws,
    carry i b.kz,carry i b.zl,carry i b.ly,carry i b.yt,carry i b.tw,carry i b.wr,
    carry i b.tu,carry i b.low,carry i b.via,carry i b.high,carry i b.center,carry i b.outer⟩

theorem stageRegular (t : Pf Γ (stageAt l) 192) : Pf Γ (regularF l) 512 := by
  let g : Fin 1 → Fin n := fun _ => l
  have a : Given Γ (rename g dcStage) 192 := Given.mk t
    ((depth_rename ..).le.trans (Critical.stageDepth.trans (by decide)))
  have b := Given.left (Given.split a)
  exact pad (Given.pf (Given.left (Given.split (Given.right (Given.split b))))) (by decide)

private theorem oneBinder {P : HF.Formula (u+1)} {σ : Fin u → Fin n}
    (x : Given Γ (rename σ (ex P)) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a, Given Δ (rename (Fin.cases a (f ∘ σ)) P) 0 → Pf Δ .bot h) :
    Pf Γ .bot (max d h + 48) := by
  rw [Line.rename_ex] at x
  let R := rename (Fin.cases 0 (Fin.succ ∘ σ)) P
  have ext : Force.extend Fin.succ Γ (R :: Γ.map (rename Fin.succ)) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  have sz : depth (ex R) ≤ 710 := Given.size x
  have s : depth R ≤ 710 := by rw [depth_ex] at sz; omega
  have b := go ext 0 (Given.mk (get List.mem_cons_self) s)
  exact (Given.pf x).exE (q:=.bot) b (by change price (ex R) + 64 ≤ K; rw [price]; unfold K; omega) (of_decide_eq_true rfl)

private theorem openRaw {σ : Fin 13 → Fin n}
    (b : Given Γ (rename σ Premise.bridgeBody) 0) :
    Saddle Γ (fun i => σ i.succ.succ.succ.succ.succ) (σ 4) (σ 3) (σ 2) (σ 1) (σ 0) := by
  have c := Given.left (Given.split b)
  have a := Given.right (Given.split b)
  have p := Given.left (Given.split a)
  have k := Given.right (Given.split a)
  have reg {i : Fin 13} {d : Nat} (t : Given Γ (rename σ (Premise.atIndex dcStage i)) d)
      (sz : d ≤ 192) : Pf Γ (stageAt (σ i)) 192 := by
    rw [Premise.atIndex,Line.rename_comp] at t
    exact pad (Given.pf t) sz
  have c₁ := Given.left (Given.split c)
  have c₂ := Given.right (Given.split c)
  have c₃ := Given.right (Given.split c₂)
  have p₁ := Given.left (Given.split p)
  have p₂ := Given.right (Given.split p)
  have p₃ := Given.left (Given.split p₂)
  have p₄ := Given.right (Given.split p₂)
  have p₅ := Given.right (Given.split p₄)
  have k₁ := Given.left (Given.split k)
  have k₂ := Given.right (Given.split k₁)
  have k₃ := Given.right (Given.split k)
  exact ⟨reg (Given.left (Given.split c₁)) (by decide),
    reg (Given.right (Given.split c₁)) (by decide),
    reg (Given.left (Given.split c₂)) (by decide),
    reg (Given.left (Given.split c₃)) (by decide),
    reg (Given.right (Given.split c₃)) (by decide),
    pad (Given.pf (Given.left (Given.split p₁))) (by decide),
    pad (Given.pf (Given.right (Given.split p₁))) (by decide),
    pad (Given.pf (Given.left (Given.split p₃))) (by decide),
    pad (Given.pf (Given.right (Given.split p₃))) (by decide),
    pad (Given.pf (Given.left (Given.split p₄))) (by decide),
    pad (Given.pf (Given.left (Given.split p₅))) (by decide),
    pad (Given.pf (Given.right (Given.split p₅))) (by decide),
    pad (Given.pf (Given.left (Given.split k₁))) (by decide),
    pad (Given.pf (Given.left (Given.split k₂))) (by decide),
    pad (Given.pf (Given.right (Given.split k₂))) (by decide),
    pad (Given.pf (Given.left (Given.split k₃))) (by decide),
    pad (Given.pf (Given.right (Given.split k₃))) (by decide)⟩

theorem withSaddle (x : Pf Γ (rename j matrix) 24)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ l z y t w, Saddle Δ (f ∘ j) l z y t w → Pf Δ .bot d) :
    Pf Γ .bot (d+1024) := by
  have a := Given.mk x ((depth_rename ..).le.trans (matrixDepth.trans (by decide)))
  have b := Given.right (Given.split a)
  have c := Given.right (Given.split b)
  have r := Given.left (Given.split c)
  have s := Given.right (Given.split (Given.left (Given.split r)))
  apply pad (oneBinder (h:=d+192) s ?_) (by omega)
  intro m Δ f i l q
  apply pad (oneBinder (h:=d+144) q ?_) (by omega)
  intro k Θ g o z t
  apply pad (oneBinder (h:=d+96) t ?_) (by omega)
  intro a Λ v w y p
  apply pad (oneBinder (h:=d+48) p ?_) (by omega)
  intro a₁ Λ₁ v₁ w₁ x p₁
  apply pad (oneBinder (h:=d) p₁ ?_) (by omega)
  intro a₂ Λ₂ v₂ w₂ h p₂
  exact go (comp i (comp o (comp w (comp w₁ w₂)))) (v₂ (v₁ (v (g l))))
    (v₂ (v₁ (v z))) (v₂ (v₁ y)) (v₂ x) h (openRaw p₂)

theorem withExpandedSaddle {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)}
    (i : Force.extend α (HeadSite.expanded Ω) Γ)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ l z y t w, Saddle Δ (f ∘ α ∘ HeadSite.graphSlots) l z y t w → Pf Δ .bot d) :
    Pf Γ .bot (d+1024) := by
  have t := carry i (HeadSite.full Ω)
  rw [Line.rename_comp] at t
  exact withSaddle t go

end Q5Bounds.Frontend.SetProof.Prepared.Bearing
end
