import ZConvert

/-! Produce the complete qualification for a freshly stored row.
    No use of the qualification of that row occurs in the conversion step. -/
set_option autoImplicit false
namespace Zerm
open LaverCPS LaverCPS.InnerInduction

variable {Q P : Dom} {H : Ty Q} {G : Ty P} {U : Map P Lab}
  {A : Signs (P ⋄ Lab)} {a : Ty (P ⋄ Lab)} {b : Bool}

def pairIn (f : Map Q (P ⋄ Lab)) (y : Map Q Lab) := ((fst P Lab).comp f).pair y

theorem fromEntry (s : Sat H) (f : Map Q (P ⋄ Lab)) (y : Map Q Lab)
    (h : ∀ w p t, H.holds w p t → (links P a b).holds w (f.f w p) t ∧
      (scope low).holds w ((f.f w p).2,y.f w p) t ∧
      Read (f.f w p).2 b (y.f w p) t) :
    Sat (H ⊓ₜ a.sub (pairIn f y)) := by
  apply (s.branch _).resolve_right
  intro k
  let V := boundIn P ⊓ₜ (letter P b ⊓ₜ ¬ₜ a.sub (dropY P Lab Lab))
  apply k.clash (V.r+2)
  intro w hw p t _ hp d
  obtain ⟨q,g,r⟩ := h w p t d.1
  have z := unSubK _ (pairIn f y) d.2
  refine ⟨_,hw,Ty.call (E:=V) (x:=y.f w p) (p:=f.f w p) q.2
    (Nat.lt_of_le_of_lt (y.bound _ _) hp) ⟨g,r,?_⟩⟩
  rw [←Ty.sub_neg]
  exact z

theorem toEntry (s : Sat H) (f : Map Q (P ⋄ Lab)) (y : Map Q Lab)
    (h : ∀ w p t, H.holds w p t → (links P a b).holds w (f.f w p) t ∧
      (scope low).holds w ((f.f w p).2,y.f w p) t ∧
      a.holds w ((f.f w p).1,y.f w p) t ∧ Deny (f.f w p).2 b (y.f w p) t) : False := by
  let V := boundIn P ⊓ₜ (a.sub (dropY P Lab Lab) ⊓ₜ ¬ₜ letter P b)
  apply s.clash (V.r+2)
  intro w hw p t _ hp d
  obtain ⟨q,g,r,z⟩ := h w p t d
  refine ⟨_,hw,Ty.call (E:=V) (x:=y.f w p) (p:=f.f w p) q.1
    (Nat.lt_of_le_of_lt (y.bound _ _) hp) ⟨g,r,?_⟩⟩
  rw [letter,←Ty.sub_neg]
  exact z

theorem agreementGood
    (elig : ∀ w p t, G.holds w p t → Active w (cell (U.f w p)) t)
    (good : Signs.Good (guarded G guardTy) A) :
    Signs.Good ((birth G U A).wk Lab ⊓ₜ boundIn P)
      (edgeSides.sub ((snd P Lab).lift Lab)) := by
  let f := fst (P ⋄ Lab) Lab
  let y := snd (P ⋄ Lab) Lab
  let V := (birth G U A).wk Lab ⊓ₜ boundIn P
  have a : Signs.Good V (A.sub (pairIn f y)) := by
    have k := good.pull (pairIn f y)
    have ok : ∀ w p t, V.holds w p t → ((guarded G guardTy).sub (pairIn f y)).holds w p t := by
      intro w p t d
      have eq : cell p.1.2 = cell (U.f w p.1.1) := d.1.1.2
      have act : Active w (cell p.1.2) t := eq.symm ▸ elig w _ t d.1.1.1
      exact ⟨d.1.1.1,act.lower d.2.1,d.2.2⟩
    exact ⟨fun h => k.1 (h.mp fun w p t v => ⟨ok _ _ _ v.1,v.2⟩),
      fun h => k.2 (h.mp fun w p t v => ⟨ok _ _ _ v.1,v.2⟩)⟩
  constructor
  · intro s
    have u := fromEntry (a:=A.a) (b:=true) s f y
      fun _ _ _ d => ⟨d.1.1.2.1,d.1.2,d.2.1⟩
    have v := fromEntry (a:=A.b) (b:=false) u f y
      fun _ _ _ d => ⟨d.1.1.1.2.2,d.1.1.2,d.1.2.2⟩
    exact a.1 (v.mp fun _ _ _ d => ⟨d.1.1.1,d.1.2,d.2⟩)
  · intro s
    rcases a.casesOnSat s (fun _ _ _ d => d.1) with pos|neg
    · exact toEntry (a:=A.a) (b:=true) pos f y fun _ _ _ d =>
        ⟨d.1.1.1.2.1,d.1.1.2,d.2,unSubK (atom true) ((snd P Lab).lift Lab) d.1.2.1⟩
    · exact toEntry (a:=A.b) (b:=false) neg f y fun _ _ _ d =>
        ⟨d.1.1.1.2.2,d.1.1.2,d.2,unSubK (atom false) ((snd P Lab).lift Lab) d.1.2.2⟩

theorem comprehend (s : Sat G) (good : Signs.Good (guarded G guardTy) A)
    (inc : Varies A) (U : Map P Lab)
    (elig : ∀ w p t, G.holds w p t → cell (U.f w p) ≠ [] ∧ Active w (cell (U.f w p)) t) :
    Sat (birth G U A ⊓ₜ guardTy.sub (snd P Lab)) := by
  have h := realise s good inc U elig
  have g := agreementGood (U:=U) (fun w p t d => (elig w p t d).2) good
  have q := (h.fresh (boundIn P ⊓ₜ (letter P true ⊓ₜ letter P false))).resolve_left
    fun v => g.1 (v.mp fun _ _ _ d => ⟨⟨d.1,d.2.1⟩,d.2.2⟩)
  have r := (q.fresh (boundIn P ⊓ₜ (¬ₜ letter P true ⊓ₜ ¬ₜ letter P false))).resolve_left
    fun v => g.2 (v.mp fun _ _ _ d => ⟨⟨d.1.1,d.2.1⟩,d.2.2⟩)
  let V := snd P Lab
  have k := acquire r V (by
    intro w p t d
    have e : cell p.2 = cell (U.f w p.1) := d.1.1.1.2
    refine ⟨?_,d.1.2,d.2⟩
    exact e.symm ▸ (elig w _ _ d.1.1.1.1).2)
  exact k.mp fun _ _ _ d => ⟨d.1.1.1,d.2⟩
#print axioms comprehend
end Zerm
