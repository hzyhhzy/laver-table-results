import Hub.ForcingGraphOrdinalGap
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphDoubleRaw

/-! The axis law is a closed theorem of two instances of set induction
    together with extensionality and equality. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (N Pf get ap pad)
open SetArithmetic (rename)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (done)
open Order.Compose.Joint.Simple (Inputs inputs laws)
open private Stored.grow from Hub.ForcingGraphEntrySet

variable {n : Nat} {Γ : List (HF.Formula n)}

private theorem axesAt (k : Inputs Γ) (x y r : Fin n) :
    Pf Γ (ordLink x y r) (2^111) := by
  let p := ordinalFormula x
  let q := ordinalFormula y
  let t := HF.Formula.mem x r
  let l := N (HF.Formula.mem x y)
  let h := N (HF.Formula.mem y x)
  let Δ := h :: l :: t :: q :: p :: Γ
  have u := k.map (Force.addContext _ p)
  have v := u.map (Force.addContext _ q)
  have w := v.map (Force.addContext _ t)
  have a := w.map (Force.addContext _ l)
  have b : Inputs Δ := a.map (Force.addContext _ h)
  have ox : Pf Δ (ordinalFormula x) 512 := pad
    (get (d:=0) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by decide)
  have oy : Pf Δ (ordinalFormula y) 512 := pad
    (get (d:=0) (.tail _ (.tail _ (.tail _ (.head _))))) (by decide)
  have xr : Pf Δ (.mem x r) 0 := get (.tail _ (.tail _ (.head _)))
  have e := ap (ap (b.compare ox oy) (get (d:=0) (.tail _ (.head _)))) (get (d:=0) (.head _))
  have m := ap (b.equality.mem e (b.equality.refl r)) xr
  exact pad ((done m).imp.imp.imp.imp.imp (of_decide_eq_true rfl)) (by decide)

private theorem axesShift (k : Inputs Γ) : Inputs (Γ.map (rename Fin.succ)) :=
  k.map (f:=Fin.succ) fun _ i => List.mem_map_of_mem i

theorem axes (k : Inputs Γ) : Pf Γ (axis n) (2^111+12) := by
  have w := axesAt (axesShift (axesShift (axesShift k))) 2 1 0
  exact (done w).all.all.all (of_decide_eq_true rfl)

namespace Early.Index

theorem axisPaid : Stored.D scope (Stored.axisLaw frame) ceiling := by
  let f : Fin 0 → RawUnion.Idx frame := Fin.elim0
  have a : Stored.S scope f (Stored.theory 0) (2^253+4652) :=
    Stored.init eqLaws (by decide) _ (fun i => i.elim0)
  have b := withOrdinals le_rfl a
  have c := (axes (inputs (Stored.env 0))).transport le_rfl b
  rw [Line.read_ambient,Stored.readAxis] at c
  exact Stored.grow c

#print axioms axisPaid

end Early.Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
