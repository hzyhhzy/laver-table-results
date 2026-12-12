import ZStore
set_option autoImplicit false
namespace Zerm
open LaverCPS LaverCPS.InnerInduction

variable {P : Dom} {G : Ty P}

def edgeSides : Signs (Lab ⋄ Lab) := ⟨atom true,atom false⟩

theorem noDual (s : Sat G) (X Y : Map P Lab)
    (f : ∀ w p t, G.holds w p t →
      guardTy.holds w (X.f w p) t ∧ low.holds w (Y.f w p) t ∧
      Read (X.f w p) true (Y.f w p) t ∧ Read (X.f w p) false (Y.f w p) t) : False := by
  obtain ⟨w,hw,Z,p,hp,a,nc⟩ := s 10
  let x : Obj w := X.f w p
  let y : Obj w := Y.f w p
  have hx : size x < Z.y 0 0 := Nat.lt_of_le_of_lt (X.bound _ _) hp
  have hy : size y < Z.y 0 0 := Nat.lt_of_le_of_lt (Y.bound _ _) hp
  obtain ⟨⟨ga,g⟩,b,v,r⟩ := f w p _ a
  by_cases e : Under (cell y) (cell x)
  · have k : cell x ≠ [] := by
      intro d;have := e.1;rw [d] at this;simp at this
    have l : Z.y 0 5 ≤ Z.y 0 7 := Nat.le_of_lt
      (w.asc _ (Z.good 0 (by decide)) 5 7 (by decide) (by omega))
    have d := literalD1 hy e b v r l
    have h := Z.step 0 10 (by decide) (by decide)
    have z := put k ga h (by omega) d
    have u := Ty.pass (A:=¬ₜ save low true) (p:=x) (show 2 ≤ w.h by omega) h hx
      ((low_eq x _).mp g).1
    have c := Ty.close (A:=save low true) u z
    exact nc (w.up _ _ (Nat.le_of_lt (w.asc _ (Z.good 10 (by decide)) 2 w.h
      (by omega) (Nat.le_refl _))) c)
  · cases (outRead e).mp v

theorem noRefusals (s : Sat G) (X Y : Map P Lab)
    (f : ∀ w p t, G.holds w p t →
      guardTy.holds w (X.f w p) t ∧ low.holds w (Y.f w p) t ∧
      Deny (X.f w p) true (Y.f w p) t ∧ Deny (X.f w p) false (Y.f w p) t) : False := by
  apply s.clash 10
  intro w hw p t ht hp a
  let x : Obj w := X.f w p
  let y : Obj w := Y.f w p
  have hx : size x < t 0 := Nat.lt_of_le_of_lt (X.bound _ _) hp
  have hy : size y < t 0 := Nat.lt_of_le_of_lt (Y.bound _ _) hp
  obtain ⟨⟨ga,g⟩,b,v,r⟩ := f w p t a
  by_cases e : Under (cell y) (cell x)
  · have k : cell x ≠ [] := by
      intro d;have := e.1;rw [d] at this;simp at this
    have l : t 7 ≤ t 9 := Nat.le_of_lt (w.asc _ ht 7 9 (by decide) (by omega))
    exact ⟨10,hw,get k ga hx ((low_eq x _).mp g).2 (literalKD2 hy e b v r l)⟩
  · exact ⟨5,by omega,Ty.close (A:=atom false) r ((outRead e).mpr rfl)⟩

theorem edgeGood (X Y : Map P Lab)
    (g : ∀ w p t, G.holds w p t →
      guardTy.holds w (X.f w p) t ∧ low.holds w (Y.f w p) t) :
    Signs.Good G (edgeSides.sub (X.pair Y)) := by
  constructor
  · intro s
    exact noDual s X Y (fun w p t a => ⟨(g w p t a.1).1,(g w p t a.1).2,a.2⟩)
  · intro s
    exact noRefusals s X Y (fun w p t a => ⟨(g w p t a.1).1,(g w p t a.1).2,
      unSubK _ _ a.2.1,unSubK _ _ a.2.2⟩)

theorem acquire (s : Sat G) (X : Map P Lab)
    (f : ∀ w p t, G.holds w p t → Active w (cell (X.f w p)) t ∧
      Out w (X.f w p) t ∧ Full w (X.f w p) t) :
    Sat (G ⊓ₜ guardTy.sub X) := by
  have k : Sat (G ⊓ₜ ¬ₜ (save low true).sub X) := by
    apply s.withK
    intro v
    apply v.clash 10
    intro w hw p t ht hp z
    obtain ⟨a,d,_⟩ := f w p t z.1
    let x : Obj w := X.f w p
    have hx : size x < t 0 := Nat.lt_of_le_of_lt (X.bound _ _) hp
    have r : Saved w low true x (t 0) := z.2
    have ne : cell x ≠ [] := by
      intro e
      rcases r with h|⟨A,l,e',_⟩
      · cases h.2
      rw [e] at e';cases e'
    refine ⟨10,hw,get ne a hx r ?_⟩
    intro j q
    change (¬ₜ exclusion low).holds w (send j x) (onSeq j t) at q
    have c := Ty.close (A:=exclusion low) (p:=send j x) (t:=onSeq j t) q
      (((exclusion low).reg w).cov _ _ j d)
    exact w.up _ _ (ptMono j (Nat.le_of_lt (w.asc _ ht 7 9 (by decide) (by omega)))) c
  apply k.moveOn 1 (G.r+10)
  intro w hw Z p hp z
  let x : Obj w := X.f w p
  have hx : Av Lab w x (Z.y 0) := Nat.lt_of_le_of_lt (X.bound _ _) hp
  have e := Z.step 0 1 (by decide) (by decide)
  obtain ⟨a,_,d⟩ := f w p _ z.1
  have u := unSubK (save low true) X z.2
  refine ⟨p,hp.pass e,Ty.pass (by omega) e hp z.1,
    a.pass e (by omega),(low_eq x _).mpr ⟨?_,?_⟩⟩
  · exact Ty.pass (A:=¬ₜ save low true) (show 2 ≤ w.h by omega) e hx u
  · by_cases ne : cell x = []
    · exact .inl ⟨ne,rfl⟩
    exact put (b:=false) ne a e (by omega) d

#print axioms acquire
#print axioms edgeGood
end Zerm
