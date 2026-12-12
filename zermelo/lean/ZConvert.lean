import ZRead
import Comprehension

/-! Issue a new label at a prescribed positive cell. Both directions are
    stored as commands before using any notion of legality of that new label. -/
set_option autoImplicit false
namespace Zerm
open LaverCPS LaverCPS.InnerInduction
variable {P : Dom} {G : Ty P} {A : Signs (P ⋄ Lab)}

def boundIn (P : Dom) : Ty (P ⋄ Lab ⋄ Lab) :=
  (scope low).sub ((snd P Lab).lift Lab)
def letter (P : Dom) (b : Bool) : Ty (P ⋄ Lab ⋄ Lab) :=
  (atom b).sub ((snd P Lab).lift Lab)

def links (P : Dom) (a : Ty (P ⋄ Lab)) (b : Bool) : Ty (P ⋄ Lab) :=
  (boundIn P ⊓ₜ (a.sub (dropY P Lab Lab) ⊓ₜ ¬ₜ letter P b)).bind ⊓ₜ
  (boundIn P ⊓ₜ (letter P b ⊓ₜ ¬ₜ a.sub (dropY P Lab Lab))).bind

def nominal {X : Dom} (B : ∀ w, El X w → Prop)
    (h : ∀ w j x, B w x → B w ((X w).go j x)) : Ty X where
  r := 0
  ok := .inl rfl
  holds w x _ := B w x
  reg w := ⟨fun x _ j => h w j x,fun _ _ _ _ _ k => k⟩

def copies (U : Map P Lab) : Ty (P ⋄ Lab) :=
  nominal (fun w v => cell v.2 = cell (U.f w v.1)) (by
    intro w j x h
    change cell (send j x.2) = cell (U.f w ((P w).go j x.1))
    rw [U.act,cell_send,h];rfl)

def agreement (A : Signs (P ⋄ Lab)) := links P A.a true ⊓ₜ links P A.b false
def birth (G : Ty P) (U : Map P Lab) (A : Signs (P ⋄ Lab)) :=
  G.wk Lab ⊓ₜ copies U ⊓ₜ agreement A

def depth (G : Ty P) (A : Signs (P ⋄ Lab)) :=
  G.r + A.a.r + A.b.r + 13

theorem realise (s : Sat G) (good : Signs.Good (guarded G guardTy) A)
    (inc : Varies A) (U : Map P Lab)
    (elig : ∀ w p t, G.holds w p t → cell (U.f w p) ≠ [] ∧ Active w (cell (U.f w p)) t) :
    Sat (birth G U A) := by
  obtain ⟨n,pay⟩ := Compare.both good inc
  let d := depth G A
  apply s.moveOn (n+3) (d+n+10)
  intro w hw Z p hp g
  have dn : n ≤ w.h := by omega
  have hd : d+1 ≤ w.h := by omega
  have dg : G.r ≤ d := by unfold d depth;omega
  have dx : 10 ≤ d := by unfold d depth;omega
  let o := slice w (Z.y 0) (Z.good 0 (by omega)) d (by omega)
  let c := cell (U.f w p)
  obtain ⟨ne,gv⟩ := elig w p _ g
  have cp : ∀ a ∈ c, a.hi < o.lo := fun a h => (gv a h).1
  have cc : Cap c o.hi := fun a h => Nat.le_trans (Nat.le_of_lt (cp a h)) (o.le_hi _)
  have hz : w.e 0 ≤ o.hi :=
    Nat.le_trans (Nat.le_of_lt (w.zero (Z.y 0) (Z.good _ (by omega)))) (o.le_hi ⟨0,by omega⟩)
  let B : Bundle w := name inc n p o c hp ne cc hz
  let z := B.obj
  have ht := Z.step 0 1 (by omega) (by omega)
  have hv := Z.step 1 (n+2) (by omega) (by omega)
  have hs := Z.step 1 (n+3) (by omega) (by omega)
  have gap := Z.gap (i:=n+2) (j:=n+3) (by omega) (by omega) (Nat.le_refl _)
  have ha : Av (P ⋄ Lab) w (p,z) (Z.y 1) :=
    avPair.mpr ⟨hp.pass ht,Z.gap (i:=0) (j:=1) (r:=d) (by omega) (by omega) (by omega)⟩
  have gt := Ty.pass (A:=G) (by omega) ht hp g
  have conv (b : Bool) : (links P (A.side b) b).holds w (p,z) (Z.y (n+3)) := by
    have da : (A.side b).r + 2 ≤ d := by unfold d depth Signs.side;split <;> omega
    have dirs (j : w.s.M) :=
      (w.hop _ _ (w.edgeMap j _ _ ht)).2 (d+1) (by omega) hd
    have hpj (j : w.s.M) : (P w).supp ((P w).go j p) < (mv j o).lo :=
      Nat.lt_of_le_of_lt ((P w).bound ..) (w.s.strict j hp)
    have cpj (j : w.s.M) : ∀ a ∈ shift j c, a.hi < (mv j o).lo := by
      intro a h
      obtain ⟨u,hu,rfl⟩ := shifted j h
      exact w.s.strict j (cp u hu)
    constructor
    · apply lateBind (u:=Z.y (n+2) w.h)
        (by change max 2 (max (A.side b).r 5)+2 ≤ _;omega) hs ha gap
      intro j x hx a
      obtain ⟨q,hq,he,_⟩ := dirs j
      have cv := w.edgeMap j _ _ hv
      obtain ⟨h,hf,hb,hl⟩ := (w.hop _ _ cv).2 3 (by omega) (by omega)
      let S := (Z.lift j).part 1 n (by omega)
      have lt : S.y n w.h < onSeq j (Z.y (n+2)) 0 :=
        w.s.strict j (Z.gap (i:=1+n) (j:=n+2) (by omega) (by omega) (Nat.le_refl _))
      have hj : Av (P ⋄ Lab) w (((P ⋄ Lab) w).go j (p,z)) (onSeq j (Z.y 1)) :=
        Nat.lt_of_le_of_lt (((P ⋄ Lab) w).bound ..) (w.s.strict j ha)
      have hk := Ty.pass (A:=¬ₜ letter P b) (show 5 ≤ w.h by omega)
        cv (avPair.mpr ⟨hj,hx⟩) a.2.2
      apply w.up _ _ (ptMono j (Frame.weak (Z.good (n+2) (by omega))
        (by show 5 ≤ w.h;omega) (Nat.le_refl _)))
      apply Ty.close (A:=letter P b) hk
      apply (B.read (j:=j) (b:=b) (y:=x) a.1.1).mpr
      exact write (A:=A) (b:=b) (hpj j) (cpj j) hq (fun i => he i.val i.isLt)
        h hf hb (hl 0 (by omega)) S rfl lt hx a.2.1
    · apply lateBind (u:=Z.y (n+2) w.h)
        (by change max 2 (max 3 ((A.side b).r+2))+2 ≤ _;omega) hs ha gap
      intro j x hx a
      obtain ⟨q,hq,he,hl⟩ := dirs j
      have e : Under (cell x) (shift j c) := a.1.1
      have r := (B.read (j:=j) (b:=b) (y:=x) (t:=onSeq j (Z.y 1)) e).mp a.2.1
      have gc : Active w (shift j c) (onSeq j (Z.y 1)) :=
        (gv.pass ht (by omega)).cov j
      have ans := readAligned inc (pay b) dn (hpj j) (cpj j) hq
        (t:=onSeq j (Z.y 1)) (fun i => he i.val i.isLt) dg dx da
        ((G.reg w).cov _ _ j gt) hx e ⟨gc.lower e,a.1.2⟩ r
        (unSubK _ (dropY P Lab Lab) a.2.2)
      exact w.up _ _ (Nat.le_trans (hl 3 (by omega))
        (ptMono j (Nat.le_trans (Nat.le_of_lt ((w.hop _ _ hv).1 _ hd))
          (Z.first (by omega : n+2 ≤ n+3))))) ans
  exact ⟨(p,z),ha.pass hs,⟨Ty.pass (A:=G) (by omega)
    (Z.step 0 (n+3) (by omega) (by omega)) hp g,rfl⟩,conv true,conv false⟩
#print axioms realise
end Zerm
