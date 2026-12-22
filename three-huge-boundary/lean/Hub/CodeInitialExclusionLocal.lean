import Q5Bounds.Q5.Lower.Frontend.CodeInitialReflect
import Hub.ForcingGraphIndexNewLevel
import Hub.CodeInitialRawSection
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosedInput
import Hub.ForcingHierarchyDCWitness
import Q5Bounds.Q5.Lower.Frontend.CodeInitialOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionLocal
section





/-! # Localizing a purported first failure of dependent choice

Move the existential, reflect at the image of the first rank, and
move the *bounded* existential back. The parameter and the bounding
set follow the two known edges of the same graph.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit
open SetArithmetic (rename two three)
open Force (Pf get ap pad carry)
open Measure.Pinned (registered binary)
open Source.Forcing.Realize.Critical
open Hierarchy.FirstHead (bad)
open private Initial.reflectExists Initial.unbounded
  from Q5Bounds.Q5.Lower.Frontend.CodeInitialReflect
open private Stored.grow from Hub.ForcingGraphEntrySet
open private activate from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosedInput
variable {n : Nat} {Γ : List (HF.Formula n)} {E W R L Y κ l : Fin n}

open private Source.Forcing.Realize.Critical.sets
  from Q5Bounds.Q5.Lower.Frontend.GenericZFDCDepth

private theorem bound (B C : HF.Formula 2) (Q : HF.Formula 3) (P : HF.Formula 9)
    (b : depth B ≤ 430) (c : depth C ≤ 430) (q : depth Q ≤ 430) (h : depth P ≤ 450) :
    depth (ex <| ex <|
      andF (rename (two 0 3) B) <| andF (rename (two 1 3) C) <|
      ex <| ex <| ex <| ex <| ex <|
      andF (.mem 3 7) <| andF (.mem 4 7) <| andF (.mem 2 8) <| andF (.mem 0 5) <|
      andF (rename (three 1 2 2) Q) P : HF.Formula 2) ≤ 510 := by
  simp only [depth,depth_and,depth_ex,depth_rename]
  omega

theorem short : depth container ≤ 510 := by
  have s : depth Source.Forcing.Realize.Critical.failure ≤ 91 := by
    simp only [Source.Forcing.Realize.Critical.failure,depth,depth_and,depth_ex,depth_rename]
    decide +kernel
  obtain ⟨c,b⟩ := Source.Forcing.Realize.Critical.sets
  exact bound _ _ _ _ c b Checks.small
    ((forceDepth Source.Forcing.Realize.Critical.failure (0 : Fin 9) 5 6 (three 3 4 1)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 s) 86))

attribute [local irreducible] container

def testsAt (E : Fin n) : List (HF.Formula n) :=
  [registered E (.move (ex container)), registered E (.reflect container),
    registered E (.move (boundedBy container))]

private theorem test {t : Test} (i : t ∈ witnessTests container) : t ∈ standard requests :=
  inLift (.tail _ (List.mem_append_left _ i))

theorem paid : Stored.S scope seven (testsAt 0) (2^253+2^243) := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  have s := short
  rw [Line.read_ambient]
  simp only [testsAt,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (moveAt (ex container) (by decide)
      (by rw [depth_ex]; omega) (test (.head _))))
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (Stored.grow (reflectVia (P:=container)
      (s.trans (by decide)) (test (.tail _ (.head _))))))
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (moveAt (boundedBy container) (by decide)
      (by simp only [boundedBy,depth_ex,depth_and,depth,depth_rename]; omega)
      (test (.tail _ (.tail _ (.head _))))))

theorem localize (c : Initial.Core Γ E W R L Y κ l)
    (inc : ∀ p ∈ testsAt E, p ∈ Γ) (src : Pf Γ (bad κ) 0) :
    Pf Γ (ex (andF (.mem 0 W.succ) (binary container 0 κ.succ))) 2100 := by
  change Pf Γ (Premise.atIndex (ex container) κ) 0 at src
  rw [Initial.unbounded] at src
  exact Initial.reflectExists short c.firstMove c.part.stairs c.domain c.part.back
    (get (inc _ (.head _))) (get (inc _ (.tail _ (.head _))))
    (get (inc _ (.tail _ (.tail _ (.head _))))) src

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionLocal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionOpen
section



/-! # Opening the eight witnesses of a localized failure

The two order tables are chosen by the container. The later contradiction
therefore has to work with arbitrary tables satisfying the displayed
descriptions. Both names have the very same low bounding set.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit
open SetArithmetic (rename two three)
open Force (Pf get ap pad carry comp)
open Measure.Pinned (binary)
open Source.Forcing.Realize.Critical (container)
open Hierarchy.FirstHead (bad forced renameForced matrix witness witnessDepth matrixDepth)
open Prepared (telescope shiftSlots telescopeDepth openBlock)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {n m r d e : Nat} {Γ : List (HF.Formula n)}
  {E W R L Y κ l : Fin n}

structure LocalFailure (Γ : List (HF.Formula n)) (W κ p t η r x C D T : Fin n) : Prop where
  low : Pf Γ (.mem T W) 24
  carrier : Pf Γ (rename (two C κ) (Orders.setF Orders.carrierF)) 24
  order : Pf Γ (rename (two D κ) (Orders.setF Orders.edgeF)) 48
  rule : Pf Γ (.mem r T) 24
  range : Pf Γ (.mem x T) 48
  shorter : Pf Γ (.mem η κ) 72
  valid : Pf Γ (.mem p C) 96
  check : Pf Γ (rename (three t η η) Checks.formula) 120
  failure : Pf Γ (forced p C D r x t) 120

def Contradiction (Γ : List (HF.Formula n)) (W κ : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p t η r x C D T, LocalFailure Δ (f W) (f κ) p t η r x C D T → Pf Δ .bot d

private def slots (f : Fin r → Fin n) : (m : Nat) → Fin (r+m) → Fin (n+m)
  | 0 => f
  | m+1 => Fin.cases 0 (Fin.succ ∘ slots f m)

private theorem renamed (f : Fin r → Fin n) (m : Nat) (P : HF.Formula (r+m)) :
    rename f (telescope r m P) = telescope n m (rename (slots f m) P) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [telescope,ih,Line.rename_ex,telescope,slots]; rfl

private theorem unpack (m : Nat) (f : Fin r → Fin n) (P : HF.Formula (r+m))
    (size : depth (telescope r m P) ≤ 620) (h : Pf Γ (rename f (telescope r m P)) e)
    (body : ∀ {Δ : List (HF.Formula (n+m))}, Force.extend (shiftSlots n m) Γ Δ →
      Pf Δ (rename (slots f m) P) 0 → Pf Δ .bot d) : Pf Γ .bot (max e (d+m*48)+3) := by
  rw [renamed] at h
  exact openBlock (v:=.bot) h
    (body (fun _ i => .tail _ (List.mem_map_of_mem i)) (get List.mem_cons_self))
    (fitsGap (by rw [telescopeDepth,depth_rename]; rw [telescopeDepth] at size; omega))
    (of_decide_eq_true rfl)

private structure Row (Γ : List (HF.Formula n)) (P : HF.Formula n) (d : Nat) : Prop where
  pf : Pf Γ P d
  size : depth P ≤ 700

private theorem Row.split {P Q : HF.Formula n} (p : Row Γ (andF P Q) d) :
    Pf Γ P (d+24) ∧ Row Γ Q (d+24) := by
  have h := p.size
  have b := capGap (h.trans (by decide))
  rw [depth_and] at h
  exact ⟨p.pf.left b, p.pf.right b, by omega⟩

private theorem unpackMatrix {C D T : Fin n}
    (h : Pf Γ (rename (Fin.cases C (Fin.cases D (two T κ))) (telescope 4 5 matrix)) 48)
    (low : Pf Γ (.mem T W) 24)
    (carrier : Pf Γ (rename (two C κ) (Orders.setF Orders.carrierF)) 24)
    (order : Pf Γ (rename (two D κ) (Orders.setF Orders.edgeF)) 48)
    (body : Contradiction Γ W κ d) : Pf Γ .bot (d+243) := by
  refine pad (unpack (d:=d) 5 _ matrix (matrixDepth.trans (by decide)) h ?_) (by omega)
  intro Δ j rest
  have data : Row Δ _ 0 := ⟨rest,by
    have b := matrixDepth
    rw [telescopeDepth] at b
    rw [depth_rename]
    omega⟩
  rw [matrix,Line.rename_and,Line.rename_and,Line.rename_and,Line.rename_and,
    Line.rename_and,Line.rename_comp,SetArithmetic.three_map,renameForced] at data
  obtain ⟨hr,g⟩ := data.split
  obtain ⟨hx,g⟩ := g.split
  obtain ⟨hi,g⟩ := g.split
  obtain ⟨hp,g⟩ := g.split
  obtain ⟨ht,g⟩ := g.split
  have c := carry j carrier
  have r := carry j order
  rw [Line.rename_comp,SetArithmetic.two_map] at c r
  exact body j 0 1 2 3 4 (shiftSlots n 5 C) (shiftSlots n 5 D) (shiftSlots n 5 T)
    ⟨carry j low,c,r,hr,hx,hi,hp,ht,g.pf⟩

private theorem unpackTables {T : Fin n} (low : Pf Γ (.mem T W) 24)
    (h : Pf Γ (binary container T κ) 24)
    (body : Contradiction Γ W κ d) : Pf Γ .bot (d+342) := by
  change Pf Γ (rename (two T κ) (telescope 2 2 witness)) 24 at h
  refine pad (unpack (d:=d+243) 2 _ witness (short.trans (by decide)) h ?_) (by omega)
  intro Δ j fields
  have t : Row Δ _ 0 := ⟨fields,by rw [depth_rename]; exact witnessDepth.trans (by decide)⟩
  rw [witness,Line.rename_and,Line.rename_and,Line.rename_comp,Line.rename_comp,
    SetArithmetic.two_map,SetArithmetic.two_map] at t
  obtain ⟨c,next⟩ := t.split
  obtain ⟨ord,rest⟩ := next.split
  have e : slots (two T κ) 2 =
      Fin.cases 0 (Fin.cases 1 (two (shiftSlots n 2 T) (shiftSlots n 2 κ))) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  rw [e] at rest
  refine unpackMatrix (T:=shiftSlots n 2 T) (W:=shiftSlots n 2 W)
    (κ:=shiftSlots n 2 κ) (C:=0) (D:=1) rest.pf (carry j low) c ord ?_
  exact fun i => body (comp j i)

theorem eliminate (c : Initial.Core Γ E W R L Y κ l)
    (inc : ∀ p ∈ testsAt E, p ∈ Γ) (body : Contradiction Γ W κ d) :
    Pf Γ ((bad κ).imp .bot) (max 2100 (d+342)+50) := by
  let X := bad κ
  let H := andF (.mem 0 W.succ) (binary container 0 κ.succ)
  let Δ := H :: (X :: Γ).map (rename Fin.succ)
  let a := Force.addContext Γ X
  have h := localize (c.map a) (fun _ j => .tail _ (inc _ j)) (get List.mem_cons_self)
  have sm : depth H ≤ 600 := by
    have b := short
    simp only [H,depth_and,depth,binary,depth_rename]
    omega
  have k : Pf Δ H 0 := get List.mem_cons_self
  have j := comp a (Order.added H (X :: Γ))
  have b := capGap (sm.trans (by decide))
  have r := unpackTables (T:=0) (W:=W.succ) (κ:=κ.succ)
    (k.left b) (k.right b) (d:=d) (fun i => body (comp j i))
  have no := h.exE (q:=.bot) r (fitsGap (by
    change depth (ex H) ≤ _
    rw [depth_ex]; omega)) (of_decide_eq_true rfl)
  apply no.impI.enlarge (max_le le_rfl (capGap ?_)) le_rfl
  have z : depth X ≤ 623 := Hierarchy.FirstHead.badDepth κ
  rw [depth,depth]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusion
section



/-! # Exclusion in the seven-name graph context

Only the contradiction with one concrete, bounded failure is needed.
The local argument receives the graph at the actual witness assignment,
the first order law, and any additional paid inputs under that assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit
open GraphKit.Premise (atIndex)
open Force (Pf K pad carry comp)
open Measure.Pinned (registered)
open Hierarchy.FirstHead (bad)
open Source.Forcing.Realize.Critical (container)
open private renameId from Hub.CodeSetBlock

private theorem costs {n} (E : Fin n) (P : HF.Formula 2) (s : depth P ≤ 510)
    (p : HF.Formula n) (hp : p ∈ [registered E (.move (ex P)),registered E (.reflect P),
      registered E (.move (boundedBy P))]) : price p ≤ K := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  all_goals
    apply capGap
    rw [registered,depth_rename]
    apply (Clause.depth_law _).trans
    simp only [Clause.complexity,Clause.arity,boundedBy,depth_and,depth_ex,depth,depth_rename]
    omega

theorem priceTests {n} (E : Fin n) (p : HF.Formula n) (hp : p ∈ testsAt E) : price p ≤ K :=
  costs E container short p hp

open private Line.rename_comp from Hub.ClassCost

/-- Paid inputs that depend only on the graph name. Replacing the
other six names with the local representatives preserves such inputs. -/
def Stable (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {m} (f g : Fin 7 → Fin m), f 0 = g 0 → Φ.map (rename f) = Φ.map (rename g)

theorem Stable.append {Φ Ψ : List (HF.Formula 7)} (a : Stable Φ) (b : Stable Ψ) :
    Stable (Φ ++ Ψ) := by
  intro m f g h
  rw [List.map_append,List.map_append,a f g h,b f g h]

theorem closedSame {m} (f g : Fin 7 → Fin m) (s : HF.Formula 0) :
    rename f (Order.closed 7 s) = rename g (Order.closed 7 s) := by
  have eq : f ∘ (Fin.elim0 : Fin 0 → Fin 7) = g ∘ Fin.elim0 := funext fun i => i.elim0
  rw [Order.closed,Line.rename_comp,Line.rename_comp,eq]

theorem Stable.closedMap {α : Type} (rs : List α) (sentence : α → HF.Formula 0) :
    Stable (rs.map (fun r => Order.closed 7 (sentence r))) := by
  intro m f g _
  rw [List.map_map,List.map_map]
  exact congrArg (fun a => List.map a rs) (funext fun r => closedSame f g (sentence r))

theorem Stable.consClosed {Φ : List (HF.Formula 7)} (s : HF.Formula 0)
    (a : Stable Φ) : Stable (Order.closed 7 s :: Φ) := by
  intro m f g h
  rw [List.map_cons,List.map_cons,closedSame f g,a f g h]

theorem Stable.change {Φ : List (HF.Formula 7)} {m} {f g : Fin 7 → Fin m}
    {Ω : List (HF.Formula m)} (s : Stable Φ) (e : f 0 = g 0) (i : Force.extend f Φ Ω) :
    Force.extend g Φ Ω := by
  intro p h
  have z : rename g p ∈ Φ.map (rename g) := List.mem_map_of_mem h
  rw [← s f g e] at z
  obtain ⟨p',h',t⟩ := List.mem_map.mp z
  exact t ▸ i p' h'

theorem testsMap {n m} (f : Fin n → Fin m) (E : Fin n) :
    (testsAt E).map (rename f) = testsAt (f E) := by
  simp only [testsAt,List.map_cons,List.map_nil,registered,Line.rename_comp]
  rfl

def Challenge (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {f : Fin 7 → Fin n}, Force.extend f Φ Γ →
    Initial.Context Γ (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) →
    Pf Γ (atIndex Orders.both (f 5)) (2^241) →
    ∀ p t η r x C D T, LocalFailure Γ (f 1) (f 5) p t η r x C D T → Pf Γ .bot (2^251)

private theorem denyDepth {u : HF.Formula 7} (s : depth u ≤ 623) :
    depth (u.imp .bot) ≤ 750 := by
  rw [depth,depth]
  omega

private theorem denyAt {m d : Nat} {Ω : List (HF.Formula m)}
    (f : Fin 7 → Fin m) (p : HF.Formula 1)
    (h : Pf Ω ((atIndex p (f 5)).imp .bot) d) :
    Pf Ω (rename f ((atIndex p 5).imp .bot)) d := by
  change Pf Ω ((rename f (atIndex p 5)).imp .bot) d
  rw [renIndex]
  exact h

theorem pure {Θ Φ : List (HF.Formula 7)}
    (high : High Θ) (stable : Stable Φ) (body : Challenge Φ) :
    Pf (testsAt 0 ++ Φ ++ Θ) ((bad 5).imp .bot) (2^252) := by
  let Ξ := testsAt 0 ++ Φ ++ Θ
  have j : Force.extend id Θ Ξ := by
    intro p hp
    rw [renameId]
    exact List.mem_append_right _ hp
  have i : Force.extend id Φ Ξ := by
    intro p hp
    rw [renameId]
    exact List.mem_append_left _ (List.mem_append_right _ hp)
  have inc : ∀ p ∈ testsAt (0 : Fin 7), p ∈ Ξ :=
    fun _ h => List.mem_append_left _ (List.mem_append_left _ h)
  have short := denyDepth (Hierarchy.FirstHead.badDepth (5 : Fin 7))
  apply pad (high j (d:=max 2100 (2^251+342)+50) short ?_) (by decide)
  intro m Ω f h Y l c o
  have use : ∀ p ∈ testsAt (f 0), p ∈ Ω := by
    intro p hp
    rw [← testsMap f] at hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact h q (inc q hq)
  let r : Fin 7 → Fin m := Fin.cases (f 0) (Fin.cases Y
    (Fin.cases (f 2) (Fin.cases (f 3) (SetArithmetic.three Y (f 5) l))))
  have more : Force.extend r Φ Ω := stable.change (f:=f) rfl (comp i h)
  apply denyAt f (ex container)
  refine eliminate (d:=2^251) c.toCore use ?_
  intro n Γ g t
  have ord := carry t o
  rw [renIndex] at ord
  exact body (comp more t) (c.map t) ord

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusion

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionDomain
section


/-! # Domain membership for the two objects of a local failure

Along the edge W → R, downward closure gives an image of the low
bounding set T. Apply the same closure law at that edge out of T,
then use the domain law to put either member of T in R. No separate
transitivity certificate or registration is needed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit
open Force (Pf ap pad carry)
open Measure.Pinned (image)
variable {n d e : Nat} {Γ : List (HF.Formula n)}
  {E W R L Y κ l p t η r x C D T u v : Fin n}

theorem childImage (c : Initial.Context Γ E W R L Y κ l)
    (h : Pf Γ (entry E u v) 0) (a : Pf Γ (.mem x u) d) :
    Pf Γ (image E x) (max 7 d + 1) := by
  have b := c.down
  rw [Premise.atIndex,Premise.downward] at b
  have i := b.specialise u (of_decide_eq_true rfl)
  have j := i.specialise v (of_decide_eq_true rfl)
  have z : Pf Γ ((entry E u v).imp (.all (.imp (.mem 0 u.succ) (image E.succ 0)))) 4 := j
  have q : Pf Γ ((HF.Formula.mem x u).imp (image E x)) 7 :=
    ((ap z h).allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap q a

theorem memberDomain (c : Initial.Context Γ E W R L Y κ l)
    (low : Pf Γ (.mem T W) d) (a : Pf Γ (.mem x T) e) :
    Pf Γ (.mem x R) (max (max 7 d + 1) (max 7 e + 2) + 48) := by
  obtain ⟨_,_,_,_,_,wt,_⟩ := c.part.stairs
  refine openImage (childImage c wt low) (of_decide_eq_true rfl) ?_
  intro m Δ f h v edge
  have b := c.map h
  have hit := childImage b edge (x:=f x) (carry h a)
  have q : Pf Δ ((image (f E) (f x)).imp (.mem (f x) (f R))) 2 :=
    (b.part.back.allE (f x)).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap q hit) (by omega)

theorem inDomain (c : Initial.Context Γ E W R L Y κ l)
    (z : LocalFailure Γ W κ p t η r x C D T) :
    Pf Γ (.mem r R) (2^238) ∧ Pf Γ (.mem x R) (2^238) :=
  ⟨pad (memberDomain c z.low z.rule) (by decide),pad (memberDomain c z.low z.range) (by decide)⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionDomain
