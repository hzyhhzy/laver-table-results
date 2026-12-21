import Hub.CodeSiteTagRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetChild
section


/-! # Reading an earlier line at an arbitrary formula and assignment

The ambient slots are retained from the active row. Only the
line, formula and assignment need be supplied by the decoder. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Children
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction CodeInduction.Line
open Source.Forcing Source.Forcing.Arithmetic.Test
open Line.Ground (invariantF beforeF lineF rotate premise)
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open private Line.rename_comp from Hub.ClassCost
variable {n d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}

abbrev cap := 4*2^246
abbrev D (Γ : List (HF.Formula n)) (p : HF.Formula n) (d : Nat) := Deriv Γ p cap d

def screen (s : Fin 6 → Fin n) := rename (fun _ => s 1) Line.acceptable
def book (s : Fin 6 → Fin n) := rename (Atomic.five (s 1) (s 2) (s 3) (s 4) (s 5)) bookF
def active (s : Fin 6 → Fin n) (y a σ : Fin n) :=
  rename (Decoder.four (s 3) y a σ) replay.line
def answer (s : Fin 6 → Fin n) (a σ : Fin n) :=
  rename (Decoder.four (s 2) (s 3) a σ) satF

structure Frame (Γ : List (HF.Formula n)) (s : Fin 6 → Fin n) : Prop where
  prev : D Γ (rename s (beforeF (invariantF Line.acceptable))) 0
  checked : D Γ (screen s) 0
  valid : D Γ (book s) 0

private def atChild (s : Fin 6 → Fin n) (y : Fin n) : Fin 6 → Fin n :=
  Fin.cases y (s ∘ Fin.succ)

private theorem costs {u : HF.Formula 8} (small : depth u ≤ 2^245+970) :
    price (beforeF (.all (.all u))) ≤ cap ∧
    price (.all (.all u)) ≤ cap ∧ price (.all u) ≤ cap := by
  simp only [price,beforeF,depth,depth_rename,cap]
  omega

private theorem atMember {u : HF.Formula 6} (y : Fin n)
    (f : D Γ (rename s (beforeF u)) 0) (room : price (beforeF u) ≤ cap)
    (link : D Γ (.mem y (s 0)) d) :
    D Γ (rename (atChild s y) u) (max 2 d + 1) := by
  have h := f.specialise y room
  have e : Fin.cases y s ∘ (Fin.cases 0 (fun i => i.succ.succ) : Fin 6 → Fin 7)
      = atChild s y := funext (Fin.cases rfl fun _ => rfl)
  rw [rename,rename,Line.rename_comp,e] at h
  exact (h.mp link).enlarge (max_le le_rfl le_rfl) le_rfl

def pack (s : Fin 6 → Fin n) (y a σ : Fin n) : Fin 8 → Fin n :=
  Fin.cases σ (Fin.cases a (atChild s y)) ∘ rotate

private theorem line (f : Frame Γ s) (y a σ : Fin n) (link : D Γ (.mem y (s 0)) d) :
    D Γ (rename (pack s y a σ) (.imp (premise Line.acceptable) Line.Ground.response))
      (max 2 d + 5) := by
  have r := costs (Line.Ground.depth_line Line.acceptable_depth245)
  have h := atMember y f.prev r.1 link
  have x := (h.specialise a r.2.1).specialise σ r.2.2
  rw [lineF,Line.rename_comp] at x
  exact x

open private Line.rename_and from Hub.ClassCost

private theorem packEq (s : Fin 6 → Fin n) (y a σ : Fin n) :
    rename (pack s y a σ) (premise Line.acceptable) =
      andF (screen s) (andF (book s) (active s y a σ)) := by
  simp only [premise, Line.rename_and, Line.rename_comp, Atomic.mapFive, Decoder.four_map]
  rfl

private theorem prices {u v : HF.Formula 8} {α β γ : HF.Formula n}
    {t : Fin 8 → Fin n} (b : depth (rename rotate (.imp u v)) ≤ 2^245+970)
    (eq : rename t u = andF α (andF β γ)) :
    price (andF α (andF β γ)) ≤ cap ∧ price (andF β γ) ≤ cap := by
  have k := congrArg depth eq
  simp only [depth_rename,depth] at b
  rw [depth_rename,depth_and] at k
  unfold price cap
  rw [depth_and]
  omega

theorem Frame.child (f : Frame Γ s) (y a σ : Fin n)
    (link : D Γ (.mem y (s 0)) d) (test : D Γ (active s y a σ) d) :
    D Γ (answer s a σ) (d+49) := by
  obtain ⟨price₁,price₂⟩ := prices (Line.Ground.depth_line Line.acceptable_depth245)
    (packEq s y a σ)
  have g := line f y a σ link
  rw [rename,packEq,Line.Ground.response,Line.rename_comp,Decoder.four_map] at g
  exact (g.mp (f.checked.andI (f.valid.andI test price₂) price₁)).enlarge
    (max_le le_rfl le_rfl) (by omega)

end Q5Bounds.Frontend.SetProof.Children
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetChild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetLookup
section



/-! # Retaining the earlier-line rule under arbitrary new slots -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Children
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction CodeInduction.Line
open Source.Forcing Source.Forcing.Arithmetic.Test
open Line.Ground (invariantF beforeF lineF rotate premise)
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open private Line.rename_comp from Hub.ClassCost
variable {n d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}

variable {m : Nat} {Δ : List (HF.Formula m)} {Ξ : List (HF.Formula 5)}

def slots : Fin 6 → Fin 8 := Fin.succ ∘ Fin.succ

theorem rowFrame (Ξ : List (HF.Formula 5)) : Frame (Row.context Ξ) slots := by
  have use (u : HF.Formula 8) (h : u ∈ Row.context Ξ) : D (Row.context Ξ) u 0 :=
    (Deriv.hyp h).enlarge (Nat.zero_le _) le_rfl
  refine ⟨use Row.earlier (.tail _ (.tail _ (.tail _ List.mem_cons_self))), ?_, ?_⟩
  · have a := use Row.acceptable (.tail _ (.tail _ List.mem_cons_self))
    rw [Row.acceptable,Line.rename_comp] at a
    exact a
  · have a := use Row.book (.tail _ List.mem_cons_self)
    rw [Row.book,Line.rename_comp,Atomic.mapFive] at a
    exact a

private theorem carry {ι : Fin n → Fin m} (inc : Force.extend ι Γ Δ)
    {p : HF.Formula n} (a : D Γ p 0) : D Δ (rename ι p) 0 := by
  apply (a.subst ι).weaken
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  exact inc u hu

theorem Frame.map {ι : Fin n → Fin m} (f : Frame Γ s) (inc : Force.extend ι Γ Δ) :
    Frame Δ (ι ∘ s) := by
  have a := carry inc f.prev
  have b := carry inc f.checked
  have c := carry inc f.valid
  rw [Line.rename_comp] at a
  rw [screen,Line.rename_comp] at b
  rw [book,Line.rename_comp,Atomic.mapFive] at c
  exact ⟨a,b,c⟩

/-- Both uses of the induction hypothesis share the same assignment. The
implication clause of the decoder is used only on the second line. -/
theorem Frame.application (f : Frame Γ s) {l r a b c σ : Fin n}
    (hl : D Γ (.mem l (s 0)) d) (hr : D Γ (.mem r (s 0)) d)
    (left : D Γ (active s l a σ) d) (right : D Γ (active s r b σ) d)
    (clause : D Γ ((answer s b σ).imp ((answer s a σ).imp (answer s c σ))) d) :
    D Γ (answer s c σ) (d+51) :=
  ((clause.mp (f.child r b σ hr right)).mp (f.child l a σ hl left)).enlarge
    (max_le (max_le le_rfl le_rfl) le_rfl) (by omega)

/-- Substitution may change both the formula and the assignment. -/
theorem Frame.substitution (f : Frame Γ s) {l a b σ τ : Fin n}
    (hl : D Γ (.mem l (s 0)) d) (test : D Γ (active s l a τ) d)
    (agreement : D Γ ((answer s a τ).imp (answer s b σ)) d) :
    D Γ (answer s b σ) (d+50) :=
  (agreement.mp (f.child l a τ hl test)).enlarge (max_le le_rfl le_rfl) (by omega)

end Q5Bounds.Frontend.SetProof.Children
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetLookup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetUniversal
section


/-! # Generalisation in the set verifier

Keep the earlier proof line fixed while opening two fresh variables
for an element of the universe and the extended assignment. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Children
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open CodeInduction
open GraphKit (depth depth_rename)
open private Line.rename_comp from Hub.ClassCost

variable {n d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}

def lift (i : Fin n) : Fin (n+2) := i.succ.succ

def member (s : Fin 6 → Fin n) : HF.Formula (n+1) := .mem 0 (s 2).succ

def more (σ : Fin n) : HF.Formula (n+2) := ordered 1 (lift σ) 0

def under (Γ : List (HF.Formula n)) (s : Fin 6 → Fin n) (σ : Fin n) :=
  more σ :: (member s :: Γ.map (rename Fin.succ)).map (rename Fin.succ)

def allAt (s : Fin 6 → Fin n) (b σ : Fin n) : HF.Formula n :=
  .all (.imp (member s) (.all (.imp (more σ) (answer (lift ∘ s) (lift b) 0))))

private theorem closeGuards {p : HF.Formula (n+1)} {q u : HF.Formula (n+2)}
    (h : D (q :: (p :: Γ.map (rename Fin.succ)).map (rename Fin.succ)) u d)
    (hp : depth p ≤ 800) (hq : depth q ≤ 800) (hu : depth u ≤ 800) :
    D Γ (.all (p.imp (.all (q.imp u)))) (d+12) := by
  apply h.impI.allI.impI.allI.enlarge _ le_rfl
  simp only [price,depth,cap]
  omega

theorem Frame.generalisation (f : Frame Γ s) {l b a σ : Fin n}
    (link : D Γ (.mem l (s 0)) d)
    (test : D (under Γ s σ) (active (lift ∘ s) (lift l) (lift b) 0) d)
    (clause : D Γ ((allAt s b σ).imp (answer s a σ)) d) :
    D Γ (answer s a σ) (d+62) := by
  have inc : Force.extend lift Γ (under Γ s σ) := by
    intro z hz
    rw [show rename lift z = rename Fin.succ (rename Fin.succ z) from (Line.rename_comp ..).symm]
    exact .tail _ (List.mem_map_of_mem (.tail _ (List.mem_map_of_mem hz)))
  have earlier : D (under Γ s σ) (.mem (lift l) (lift (s 0))) d := by
    apply (link.subst lift).weaken
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact inc v hv
  have child := (f.map inc).child (lift l) (lift b) 0 earlier test
  have u : D Γ (allAt s b σ) (d+61) := by
    have small : depth (answer (lift ∘ s) (lift b) 0) ≤ 800 := by
      rw [answer,depth_rename]
      exact Line.satDepth
    exact closeGuards (p:=member s) (q:=more σ) child (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) small
  exact (clause.mp u).enlarge (max_le le_rfl le_rfl) (by omega)

end Q5Bounds.Frontend.SetProof.Children
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetUniversal
