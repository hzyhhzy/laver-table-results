import YarnI3.Landing

/-! Construct the early block, the link and the tail directly from a single block of power columns. All early sources remain below each of the tail columns. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace ArrayRows
variable {G : Matrix H} {b : Bool} {U V : Col}

theorem initial_block {v} (e : (W.stage i).t = time W.h v)
    (h : Block W i (2*(G.extra+6)+2*n) (powerColumn H W.h v)) :
    Block W i n (early G i) ∧ (book i).Ready n (early G i) := by
  have k : early G i = fun a => powerColumn H W.h v (2*(G.extra+6)+2*a) := by
    funext a
    rw [early,reserve,translated,e,show 2*(G.extra+6+a) = 2*(G.extra+6)+2*a by omega]
  rw [k]
  have g : Block W i n (fun a => powerColumn H W.h v (2*(G.extra+6)+2*a)) :=
    ⟨fun a l => h.1 _ (by omega),fun a b p q => h.2 _ _ (by omega) (by omega)⟩
  exact ⟨g,ready e g⟩

theorem fixed_book (i : W.Ix) : book i = (book i).push (Route.refl i) := by
  unfold Roster.push book
  congr 1
  funext j D q
  rw [Route.id_first]

theorem initial (G : Matrix H) (n : Nat) (i : W.Ix)
    (g : Block W i (cost G+1+n) (early G i))
    (r : (book i).Ready (cost G+1+n) (early G i))
    (high : G.F.length ≤ W.h) (wide : G.F.length ≤ W.d i) :
    ∃ (C : Nat → Col) (T : Bool → Table W), Block W i n C ∧
      (book i).Ready n C ∧ (∀ b, Table.valid i (C 0 0) (T b)) ∧
      Nonempty (Landing G i n C (book i) T) := by
  let a := cost G + 1
  let C := fun m => early G i (a+m)
  have h : cost G ≤ cost G+1+n := by omega
  have la : a ≤ cost G+1+n := Nat.le_add_right _ _
  have z : a+n ≤ cost G+1+n := Nat.le_refl _
  have w : (book i).Ready (cost G) (early G i) := by
    have t := r.tail g (show 0+cost G ≤ cost G+1+n by omega)
    simp only [Nat.zero_add] at t
    exact t
  let A : Plot G i := ⟨C 0,g.truncate h,w,g.2 _ a (by unfold a; omega) la,high,wide⟩
  have s := inside (g.1 a la).column (Nat.zero_le _)
  refine ⟨C,A.album,Block.interval g z,r.tail g z,fun _ => ⟨_,rfl⟩,
    ⟨⟨i,A,.refl i,fixed_book i,Slot.refl s,?_,fun b => (A.seen_self b).symm,?_⟩⟩⟩
  · intro m l
    have b := g.2 (cost G) (a+m) (by unfold a; omega) (by omega)
    exact replace_edge b (fun _ t => (Route.same _ (inside b.left t)).symm) (fun _ _ => rfl)
  intro b j
  exact A.available b

end ArrayRows

end
end YarnI3
