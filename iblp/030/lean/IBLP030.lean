import Std

/-!
# iBLP I[0][3][0] is well-ordered

Lean 4.33.1, standard library only.  All main declarations are in IBLP.WF030.
Run    lean -j1 -M4096 IBLP030.lean

主定理 iblp030 与 iblp030_strict 分别给出以 I[0][3][0] 截止的闭初段和开初段的良基性。
leastStandard030 给出非空子集最小元，finiteTermination030 允许任意下标流。
起始规则见 Raw，来源和比较键见 Origin、InitialSegment、Convention。
最后一节包含主定理类型和公理检查。

证明顺序
* Goal 定义不预设可复制性的单步关系。Sound 同时记录合法性与所有子树的证书。
* World 到 DefenseReflect 用普通归纳树构造位置、两类闭包、坍塌和反射。
* Board 到 Winning 把试验谓词 Gamma 解释为真实表上的安全性与可回应性。
* Single 到 Grow 处理接入、未补全复制、冻结的星号记录与原生行族。
* Stair 到 RootStep 处理整座阶梯，并按裸复制次数构造六行根的所有后继。
* Root 到 Conclusion 得到良序、任意下标终止、字典序和从 Limit 出发的初段。
-/
set_option autoImplicit false

/-! ## Raw -/
/-! Natural-number version of the NER DEN2 operations on the good branch.
    Rows are stored in increasing order, with marked addresses listed
    separately. For a pattern with a missing image, the runner need not
    agree with NER's fallback convention. Legal paths below explicitly
    require that the copy images exist. -/
namespace IBLP

structure Line where
  period : Nat
  pts : List Nat
  marks : List Nat := []
  deriving Repr, DecidableEq, Inhabited

abbrev Diagram := List Line

namespace Line
def atN (r : Line) (i : Nat) := r.pts[i]?.getD 0
def count (r : Line) := r.pts.length - r.period
def minPt (r : Line) := r.atN 0
def pivot (r : Line) := r.atN (r.count-1)
def center (r : Line) := r.atN r.count
def father (r : Line) := r.atN (r.pts.length-2)
def key (r : Line) := (r.pts.drop r.period).reverse ++ r.pts.take 1
def ap (C : Line) (N x : Nat) :=
  if x < C.minPt then x
  else if C.pivot ≤ x then x+(N-C.pivot)
  else C.atN (C.pts.idxOf x + C.period)
def paired (r : Line) (x : Nat) := r.atN (r.pts.idxOf x - r.period)
def afterPaired (r : Line) (x : Nat) := r.atN (r.pts.idxOf x - r.period + 1)
end Line

def keys (D : Diagram) := D.map Line.key
def line (D : Diagram) (i : Nat) := D[i-1]?.getD default
def active (D : Diagram) := D.getLast?.getD default

/-- As in seqFrom, stop before the threshold. On strictly leftward
    paths the address itself suffices for an upper bound on the fuel. -/
def chase (D : Diagram) (stop : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, x =>
    if x ≤ stop then []
    else x :: chase D stop fuel (line D x).pivot

def trace (D : Diagram) (r : Line) (b : Nat) := chase D (r.paired b) b b

def survives (D : Diagram) (C r : Line) (b : Nat) : Bool :=
  match (trace D r b).find? (fun x => decide (x < C.pivot)) with
  | none => true
  | some v =>
    decide (v < C.minPt) ||
      (decide (C.ap D.length (r.afterPaired b) ≤ C.minPt) && C.marks.contains (C.ap D.length v))

def transfer (D : Diagram) (C r : Line) : Line :=
  ⟨r.period,r.pts.map (C.ap D.length),(r.marks.filter (survives D C r)).map (C.ap D.length)⟩

/-- On every uncompleted copy, in the intermediate range every referenced
    point has to belong to the control row's source list. -/
def Ready (D : Diagram) : Prop :=
  let C := active D
  0 < C.pivot ∧ C.pivot < D.length ∧
    ∀ r ∈ D.drop (C.pivot-1), ∀ x ∈ r.pts, C.minPt ≤ x → x < C.pivot → x ∈ C.pts.take C.count

def copy (D : Diagram) : Diagram :=
  D.dropLast ++ (D.drop ((active D).pivot-1)).map (transfer D (active D))

def copies (D : Diagram) : Nat → Diagram
  | 0 => D
  | n+1 => copy (copies D n)

/-- Records indexed by the actual row of each family base. -/
abbrev Book := List (List Nat)
def record (D : Diagram) (book : Book) (r : Line) (b : Nat) :=
  let t := (trace D r b).getLast?.getD 0
  book[t-1]?.getD []

def ordered (xs : List Nat) := xs.mergeSort

/-- compTo freezes the old stars. Empty records add nothing. -/
def markCompletion (D : Diagram) (book : Book) (r : Line) : Line :=
  if r.marks.isEmpty then r else
  let recs := fun b => record D book r b
  let left := r.marks.flatMap recs
  let right := r.marks.flatMap (fun b => List.range' (b+1) (recs b).length)
  ⟨r.period+left.length,ordered (r.pts++left++right),ordered (r.marks++right)⟩

/-- Strict internal q-path, in descending order before reversal. -/
def inside (D : Diagram) (stop : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, x =>
    let y := (line D x).father
    if y ≤ stop then [] else y :: inside D stop fuel y

def gap (D : Diagram) (r : Line) :=
  if r.period=1 ∨ 2*r.period<r.pts.length then []
  else (inside D r.pivot r.center r.center).reverse

/-- compFrom with increasing points. The row is short, unless it is
    both the last member and a copy of a middle row. -/
def member (N : Nat) (r : Line) (T : List Nat) (i : Nat) : Line :=
  let short := decide (r.pts.length < 2*r.period)
  let last := decide (i=T.length)
  let base := if short && !last then (r.pts.take r.count ++ r.pts.drop r.period) else r.pts
  let per := if short || last then r.period else r.period+1
  ⟨per+i,ordered (base ++ T.take (i+1) ++ List.range' (N+1) i),
    r.marks ++ List.range' N i⟩

def family (N : Nat) (r : Line) (T : List Nat) : Diagram :=
  if T.isEmpty then [r] else (List.range (T.length+1)).map (member N r T)

def raiseAfter (N amount : Nat) (r : Line) : Line :=
  let f := fun v => if N<v then v+amount else v
  ⟨r.period,r.pts.map f,r.marks.map f⟩

/-- Scan only the original rows. The newly added members are skipped. -/
def scan : Nat → Diagram → Book → Diagram → Diagram
  | 0, D, _, _ => D
  | _+1, D, _, [] => D
  | fuel+1, D, book, r::tail =>
    let s := markCompletion D book r
    let N := D.length+1
    let T := gap D s
    let pack := family N s T
    let rest := if T.isEmpty then tail else tail.map (raiseAfter N T.length)
    scan fuel (D++pack) (book++(T::List.replicate T.length [])) rest

def expand (D : Diagram) (n : Nat) : Diagram :=
  let src := (copies D n).dropLast.drop (D.length-1)
  scan src.length D.dropLast (List.replicate (D.length-1) []) src

/-- op seq, rather than the default FS indices. -/
def op (D : Diagram) (n : Nat) : Diagram :=
  if n=0 ∨ (active D).pivot=0 then D.dropLast
  else if n=1 then (expand D 1).take D.length else expand D (n-1)

def Allowed (D : Diagram) (n : Nat) : Prop :=
  n=0 ∨ (active D).pivot=0 ∨ ∀ m, m<max 1 (n-1) → Ready (copies D m)

inductive Path : Diagram → Diagram → Prop where
  | here (D : Diagram) : Path D D
  | next {D E : Diagram} (prev : Path D E) (n : Nat) (ok : Allowed E n) : Path D (op E n)

def base : Diagram := [⟨1,[0,1],[]⟩,⟨1,[0,1,2],[]⟩,⟨2,[0,1,2,3],[]⟩]
def four : Diagram := base ++ [⟨1,[2,3,4],[]⟩]
def I0 : Diagram := base ++ [⟨2,[0,1,2,3,4],[3]⟩]
def B : Diagram := four ++ [⟨2,[2,3,4,5],[]⟩]
def D : Diagram := B ++ [⟨1,[4,5,6],[]⟩]

theorem I02 : op I0 2 = B := by decide
theorem I030 : op (op I0 3) 0 = D := by decide
theorem takeB : op D 0 = B := by decide

variable {X Y Z : Diagram}

theorem Path.trans (a : Path X Y) (b : Path Y Z) : Path X Z := by
  induction b with
  | here => exact a
  | next _ n ok ih => exact .next ih n ok

theorem Path.single (X : Diagram) (n : Nat) (ok : Allowed X n) : Path X (op X n) :=
  .next (.here X) n ok

theorem Path.belowB : Path D B := takeB ▸ Path.single D 0 (.inl rfl)

theorem zero (X : Diagram) : op X 0 = X.dropLast := by simp [op]

theorem Path.append (X tail : Diagram) : Path (X++tail) X := by
  suffices h : ∀ t : Diagram, Path (X++t.reverse) X by
    simpa using h tail.reverse
  intro t
  induction t with
  | nil => simpa using Path.here X
  | cons l a ih =>
    rw [List.reverse_cons]
    have p := Path.single (X++(a.reverse++[l])) 0 (.inl rfl)
    rw [zero,← List.append_assoc,List.dropLast_concat] at p
    simpa only [List.append_assoc] using p.trans ih

theorem Path.ofPrefix (h : X <+: Y) : Path Y X := by
  obtain ⟨t,rfl⟩ := h
  exact Path.append _ _

end IBLP

/-! ## First -/
/-! A full first-row calculation on all multi-copy operations. Only the
    order, period and endpoint of each row of the *input* are required.
    The star transfer and the rest of the output need no hypotheses. -/
namespace IBLP

structure Shape (r : Line) (N : Nat) : Prop where
  inc : r.pts.Pairwise (·<·)
  last : r.pts.getLast? = some N
  pos : 0 < r.period
  len : r.period < r.pts.length
  kind : r.period=1 ∨ r.count=r.period ∨ r.count+1=r.period

def Rows (X : Diagram) := ∀ j, 1 ≤ j → j ≤ X.length → Shape (line X j) j

variable {X : Diagram} {r C : Line} {N P j k a b d : Nat}

theorem Line.idx (r : Line) (le : j<r.pts.length) : r.atN j = r.pts[j] := by
  rw [Line.atN,List.getElem?_eq_getElem le];rfl

theorem Line.idxMem (r : Line) (le : j<r.pts.length) : r.atN j ∈ r.pts := by
  rw [r.idx le]
  exact List.getElem_mem le

theorem Line.indexValue (h : a ∈ r.pts) : r.atN (r.pts.idxOf a) = a := by
  rw [r.idx (List.idxOf_lt_length_of_mem h),List.getElem_idxOf]

namespace Shape

theorem longer (h : Shape r N) : 2≤r.pts.length := by have := h.pos; have := h.len;omega

theorem final (h : Shape r N) : r.atN (r.pts.length-1) = N := by
  rw [Line.atN,←List.getLast?_eq_getElem?,h.last];rfl

theorem strictly (h : Shape r N) (lt : j<k) (hi : k<r.pts.length) :
    r.atN j < r.atN k := by
  rw [r.idx (show j<r.pts.length by omega),r.idx hi]
  exact List.pairwise_iff_getElem.mp h.inc j k _ _ lt

theorem beforeEnd (h : Shape r N) (lt : j<r.pts.length-1) : r.atN j<N := by
  have v := h.strictly lt (by omega)
  rw [h.final] at v
  exact v

theorem left (h : Shape r N) : r.father < N := h.beforeEnd (by have := h.longer;omega)

theorem bounded (h : Shape r N) (hx : a ∈ r.pts) : a≤N := by
  have hi := List.idxOf_lt_length_of_mem hx
  by_cases eq : r.pts.idxOf a=r.pts.length-1
  · have v := Line.indexValue hx; rw [eq,h.final] at v;omega
  have v := h.beforeEnd (j:=r.pts.idxOf a) (by omega)
  rw [Line.indexValue hx] at v;omega

theorem posCount (h : Shape r N) : 0<r.count := by
  unfold Line.count;have := h.len;omega

theorem within (h : Shape r N) : r.count<r.pts.length := by
  unfold Line.count;have := h.pos;have := h.len;omega

theorem orderIdx (h : Shape r N) (ma : a ∈ r.pts) (mb : b ∈ r.pts) (lt : a<b) :
    r.pts.idxOf a < r.pts.idxOf b := by
  by_cases eq : r.pts.idxOf a = r.pts.idxOf b
  · have v := Line.indexValue ma
    rw [eq,Line.indexValue mb] at v
    omega
  by_cases e : r.pts.idxOf b < r.pts.idxOf a
  · have u := h.strictly e (List.idxOf_lt_length_of_mem ma)
    rw [Line.indexValue ma,Line.indexValue mb] at u
    omega
  omega

theorem oldLoc (h : Shape C N) (ma : a ∈ C.pts) (lt : a<C.pivot) :
    C.pts.idxOf a < C.count-1 := by
  have x := h.posCount
  have y := h.within
  by_cases eq : C.pts.idxOf a=C.count-1
  · have v := Line.indexValue ma
    rw [eq] at v
    change C.pivot = _ at v
    omega
  by_cases e : C.count-1<C.pts.idxOf a
  · have v := h.strictly e (List.idxOf_lt_length_of_mem ma)
    rw [Line.indexValue ma] at v
    change C.pivot < _ at v
    omega
  omega

theorem mapLow (h : Shape C N) (ma : a ∈ C.pts) (low : C.minPt≤a) (lt : a<C.pivot) :
    C.ap N a=C.atN (C.pts.idxOf a+C.period) ∧
    C.minPt<C.ap N a ∧ C.ap N a<N ∧ C.ap N a∈C.pts.drop C.period := by
  have room := h.oldLoc ma lt
  have hi : C.pts.idxOf a+C.period < C.pts.length-1 := by
    unfold Line.count at room;omega
  rw [Line.ap,if_neg (by omega),if_neg (by omega)]
  refine ⟨rfl,h.strictly (by have := h.pos;omega) (by omega),h.beforeEnd hi,?_⟩
  apply List.mem_drop_iff_getElem.mpr
  refine ⟨C.pts.idxOf a,by omega,?_⟩
  exact (C.idx (j:=C.period+C.pts.idxOf a) (by omega)).symm.trans
    (congrArg C.atN (Nat.add_comm _ _))

def Present (C : Line) (v : Nat) := v<C.minPt ∨ v=C.pivot ∨ (v<C.pivot ∧ v∈C.pts)

theorem mapped (h : Shape C N) (le : C.pivot ≤ N) (ma : Present C a)
    (lt : a<C.pivot) :
    C.ap N a < N ∧ (C.ap N a<C.minPt ∨ C.ap N a ∈ C.pts.drop C.period) := by
  by_cases e : a<C.minPt
  · rw [Line.ap,if_pos e]
    exact ⟨by omega,.inl e⟩
  have mem := ((ma.resolve_left e).resolve_left (by omega)).2
  have v := (h.mapLow mem (by omega) lt).2
  exact ⟨v.2.1,.inr v.2.2⟩

theorem minimum (h : Shape C N) : C.minPt≤C.pivot := by
  unfold Line.minPt Line.pivot
  by_cases e : C.count-1=0
  · rw [e]; exact Nat.le_refl _
  exact Nat.le_of_lt (h.strictly (by omega) (by have := h.within;omega))

theorem apTop (h : Shape C N) (le : C.pivot ≤ N) : C.ap N C.pivot = N := by
  rw [Line.ap,if_neg (Nat.not_lt_of_le h.minimum),if_pos (Nat.le_refl _),Nat.add_sub_of_le le]

theorem increasing (h : Shape C N) (le : C.pivot ≤ N) (ma : Present C a) (mb : Present C b)
    (lt : a<b) (ub : b≤C.pivot) : C.ap N a < C.ap N b := by
  by_cases top : b=C.pivot
  · rw [top,h.apTop le];exact (h.mapped le ma (by omega)).1
  by_cases early : b<C.minPt
  · rw [Line.ap,if_pos (by omega),Line.ap,if_pos early];exact lt
  have bm := ((mb.resolve_left early).resolve_left top).2
  have e := h.mapLow bm (by omega) (by omega)
  by_cases lo : a<C.minPt
  · rw [Line.ap,if_pos lo];exact Nat.lt_trans lo e.2.1
  have am := ((ma.resolve_left lo).resolve_left (by omega)).2
  have d := h.mapLow am (by omega) (by omega)
  rw [d.1,e.1]
  have ij := h.orderIdx am bm lt
  have idx := h.oldLoc bm (by omega)
  unfold Line.count at idx
  exact h.strictly (by omega) (by omega)

end Shape

theorem Shape.parts (h : Shape r N) : ∃ old,
    r.key=N::(old++[r.minPt]) ∧ r.pts.drop r.period=old.reverse++[N] ∧
    old.Pairwise (·>·) ∧ (∀ a ∈ old, r.minPt<a) ∧
    (∀ x ∈ old++[r.minPt], x<N ∧ x∈r.pts) := by
  have e : (r.pts.drop r.period).getLast?=some N := by
    rw [List.getLast?_drop,if_neg (Nat.not_le_of_lt h.len),h.last]
  let z := (r.pts.drop r.period).dropLast
  have back : r.pts.drop r.period=z ++ [N] := by
    have nz : r.pts.drop r.period≠[] := by rintro eq;rw [eq] at e;contradiction
    have nn : (r.pts.drop r.period).getLast nz=N :=
      Option.some.inj ((List.getLast?_eq_some_getLast nz).symm.trans e)
    exact (congrArg (fun x => z++[x]) nn).symm ▸ (List.dropLast_concat_getLast nz).symm
  have one : r.pts.take 1=[r.minPt] := by
    have ne := h.longer
    unfold Line.minPt Line.atN
    cases e : r.pts with
    | nil => rw [e] at ne;contradiction
    | cons => rfl
  have ord : (z++[N]).Pairwise (·<·) := back ▸ h.inc.drop
  have zlt : ∀ x ∈ z, x<N := fun x g => ord.rel_of_mem_append g (by simp)
  have rest : ∀ x ∈ z, r.minPt<x ∧ x∈r.pts := by
    intro x g
    have mx : x∈r.pts.drop r.period := by rw [back];simp [g]
    have mn : r.minPt ∈ r.pts.take r.period := by
      apply List.mem_take_iff_getElem.mpr
      refine ⟨0,by have := h.pos;have := h.len;omega,?_⟩
      exact (r.idx (by have := h.longer;omega)).symm
    exact ⟨h.inc.rel_of_mem_take_of_mem_drop mn mx,List.mem_of_mem_drop mx⟩
  refine ⟨z.reverse,by simp [Line.key,one,back],by rw [List.reverse_reverse];exact back,?_,?_,?_⟩
  · exact List.pairwise_reverse.mpr (List.pairwise_append.mp ord).1
  · intro x g; exact (rest x (List.mem_reverse.mp g)).1
  intro x g
  simp only [List.mem_append,List.mem_reverse,List.mem_singleton] at g
  rcases g with g|rfl
  · exact ⟨zlt x g,(rest x g).2⟩
  exact ⟨h.beforeEnd (j:=0) (by have := h.longer;omega),
    r.idxMem (j:=0) (by have := h.longer;omega)⟩

theorem transferShape (X : Diagram) (c : Shape C X.length) (p : Shape r C.pivot)
    (le : C.pivot ≤ X.length) (pr : ∀ v ∈ r.pts, Shape.Present C v) :
    Shape (transfer X C r) X.length := by
  constructor
  · apply List.pairwise_map.mpr
    apply p.inc.imp_of_mem
    intro v w a b lt
    exact c.increasing le (pr v a) (pr w b) lt (p.bounded b)
  · change (r.pts.map (C.ap X.length)).getLast?=_
    rw [List.getLast?_map,p.last,Option.map_some,c.apTop le]
  · exact p.pos
  · change r.period < (r.pts.map (C.ap X.length)).length
    rw [List.length_map];exact p.len
  · simpa [transfer,Line.count] using p.kind

/-- A decreasing list, all of whose entries belong to a decreasing high list
    or are below its minimum, splits at that minimum. -/
theorem partitionKeys (s t : List Nat) (hs : s.Pairwise (·>·)) (ht : t.Pairwise (·>·))
    (hi : ∀ v ∈ s, a<v) (sub : ∀ v ∈ t, v<a ∨ v ∈ s) :
    ∃ p q, t=p++q ∧ List.Sublist p s ∧ ∀ v ∈ q, v<a := by
  induction s generalizing t with
  | nil => exact ⟨[],t,rfl,.slnil,fun v e => (sub v e).resolve_right (by simp)⟩
  | cons b s ih =>
    have big := hi b (by simp)
    have hi' : ∀ v ∈ s, a<v := fun v e => hi v (List.mem_cons_of_mem _ e)
    obtain ⟨sb,ss⟩ := List.pairwise_cons.mp hs
    have next : ∀ v ∈ t, v≠b → v<a ∨ v∈s := by
      intro v h e
      simpa [e] using sub v h
    by_cases miss : b∉t
    · obtain ⟨p,q,e,u,r⟩ := ih _ ss ht hi' (fun v h => next v h (by rintro rfl; contradiction))
      exact ⟨p,q,e,.cons b u,r⟩
    cases t with
    | nil => simp at miss
    | cons x t =>
      have here : b∈x::t := Classical.byContradiction miss
      obtain ⟨sx,st⟩ := List.pairwise_cons.mp ht
      have eq : x=b := by
        by_cases e : x=b
        · exact e
        have lt : b<x := sx b ((List.mem_cons.mp here).resolve_left (Ne.symm e))
        rcases next x (by simp) e with l|v
        · omega
        have l : x<b := sb x v
        omega
      subst x
      have sm : ∀ v ∈ t, v<a ∨ v∈s := fun v e =>
        next v (List.mem_cons_of_mem _ e) (Nat.ne_of_lt (sx v e))
      obtain ⟨p,q,rfl,u,r⟩ := ih _ ss st hi' sm
      exact ⟨b::p,q,rfl,.cons_cons b u,r⟩

theorem Rows.take (h : Rows X) (k : Nat) : Rows (X.take k) := by
  intro j lo hi
  rw [List.length_take] at hi
  unfold line
  rw [List.getElem?_take,if_pos (by omega)]
  exact h _ lo (by omega)

theorem Rows.dropLast (h : Rows X) : Rows X.dropLast := by
  rw [List.dropLast_eq_take]
  exact h.take _

theorem insideBounds (h : Rows X) (hi : j≤X.length) (m stop : Nat)
    (e : b ∈ inside X stop m j) : stop<b ∧ b<j := by
  induction m generalizing j with
  | zero => simp [inside] at e
  | succ m ih =>
    rw [inside] at e
    split at e
    · contradiction
    rename_i lo
    have positive : 1≤j := by
      by_cases hz : j=0
      · subst j
        by_cases ok : X.length=0
        · rw [List.eq_nil_of_length_eq_zero ok] at lo
          exact False.elim (lo (Nat.zero_le _))
        have bad := (h 1 (by decide) (by omega)).left
        change (line X 0).father < 1 at bad
        omega
      omega
    have lt := (h j positive hi).left
    rcases List.mem_cons.mp e with e|e
    · omega
    have a := ih (Nat.le_trans (Nat.le_of_lt lt) hi) e
    omega

theorem gapBounds (h : Rows X) (s : Shape r (X.length+1)) (e : b ∈ gap X r) :
    1<r.period ∧ r.pivot<b ∧ b<r.center := by
  unfold gap at e
  split at e
  · contradiction
  rename_i no
  have large : 1<r.period := by have := s.pos;omega
  have top := s.beforeEnd (j:=r.count) (by unfold Line.count;have := s.len;omega)
  exact ⟨large,insideBounds h (j:=r.center) (Nat.le_of_lt_succ top) _ _ (List.mem_reverse.mp e)⟩

theorem sortedSelf {l : List Nat} (s : l.Pairwise (·<·)) : ordered l=l := by
  apply List.mergeSort_of_pairwise
  exact s.imp (fun lt => decide_eq_true (Nat.le_of_lt lt))

theorem orderedUnique {l t : List Nat} (p : List.Perm l t) (s : t.Pairwise (·<·)) :
    ordered l = t := by
  let rel := fun a b : Nat => decide (a≤b)
  apply List.Perm.eq_of_pairwise (le:=fun a b => rel a b = true)
  · intro a b _ _ h h'
    exact Nat.le_antisymm (of_decide_eq_true h) (of_decide_eq_true h')
  · exact List.pairwise_mergeSort (le:=rel) (by simp [rel]; omega) (by simp [rel]; omega) _
  · exact s.imp (fun lt => decide_eq_true (Nat.le_of_lt lt))
  exact (List.mergeSort_perm l _).trans p

theorem Shape.pivotBounds (s : Shape r N) (lo : r.pivot<b) (hi : b<r.center)
    (le : r.count ≤ r.period) :
    ((r.pts.take r.count) ++ b::(r.pts.drop r.period)).Pairwise (·<·) := by
  have L : ∀ x ∈ r.pts.take r.count, x<b := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_take_iff_getElem.mp hx
    have v : r.atN j ≤ r.pivot := by
      by_cases eq : j=r.count-1
      · subst j;exact Nat.le_refl _
      exact Nat.le_of_lt (s.strictly (by omega) (by have := s.within;omega))
    have ij : j<r.pts.length := by omega
    rw [r.idx ij] at v
    omega
  have R : ∀ x ∈ r.pts.drop r.period, b<x := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_drop_iff_getElem.mp hx
    have v : r.center≤r.atN (r.period+j) := by
      by_cases eq : r.count=r.period+j
      · unfold Line.center;rw [eq]; exact Nat.le_refl _
      exact Nat.le_of_lt (s.strictly (by omega) (by omega))
    have ij : r.period+j<r.pts.length := by omega
    rw [r.idx ij] at v
    omega
  rw [List.pairwise_append,List.pairwise_cons]
  refine ⟨s.inc.take,⟨R,s.inc.drop⟩,?_⟩
  intro x mx y my
  rcases List.mem_cons.mp my with e|a
  · exact e.symm ▸ L x mx
  exact Nat.lt_trans (L x mx) (R y a)

theorem memberBase (s : Shape r N) (large : 1<r.period)
    (lo : r.pivot<b) (hi : b<r.center) (t : List Nat) :
    (member N r (b::t) 0).key=r.key := by
  have h := s.kind.resolve_left (by omega)
  have le : r.count≤r.period := by omega
  have pts := s.pivotBounds lo hi le
  let L := r.pts.take r.count
  let R := r.pts.drop r.period
  have len : L.length=r.count := by
    rw [show L=r.pts.take r.count by rfl,List.length_take,Nat.min_eq_left (Nat.le_of_lt s.within)]
  have place : ordered (L++R++[b]) = L++(b::R) := by
    apply orderedUnique _ pts
    rw [List.append_assoc]
    exact List.Perm.append_left L (List.perm_append_comm (l₁:=R) (l₂:=[b]))
  have key : (Line.mk (r.count+1) (L++(b::R)) []).key=r.key := by
    unfold Line.key
    have lt := s.posCount
    have cut : (L++(b::R)).drop (r.count+1) = R := by
      rw [←len,List.drop_length_add_append]
      rfl
    have first : (L++(b::R)).take 1 = r.pts.take 1 := by
      rw [List.take_append_of_le_length (by omega)]
      exact (List.take_take).trans (by rw [Nat.min_eq_left lt])
    change ((L++(b::R)).drop (r.count+1)).reverse ++ (L++(b::R)).take 1 = _
    rw [cut,first]
  have no : decide (0=(b::t).length) = false := by simp
  by_cases short : r.pts.length < 2*r.period
  · have e : r.period=r.count+1 := by
      unfold Line.count at h ⊢;have := s.len;omega
    simp only [member,no,decide_eq_true short,Bool.not_false,Bool.and_true,
      Bool.or_false,if_true,Nat.add_zero,List.take_succ_cons,List.take_zero,
      List.range'_zero,List.append_nil]
    change (Line.mk r.period (ordered (L++R++[b])) r.marks).key = _
    rw [place,e]
    exact key
  have e : r.period=r.count := by unfold Line.count at h ⊢;omega
  have src : r.pts=L++R := by
    unfold L R
    rw [←e,List.take_append_drop]
  simp only [member,no,decide_eq_false short,Bool.false_and,Bool.or_false,
    Nat.add_zero,List.take_succ_cons,List.take_zero,List.range'_zero,List.append_nil]
  change (Line.mk (r.period+1) (ordered (r.pts++[b])) r.marks).key = _
  have a : ordered (r.pts++[b]) = L++(b::R) := by rw [src]; exact place
  rw [a,e]
  exact key

theorem emptyRecords (X : Diagram) (n : Nat) (r : Line) (x : Nat) :
    record X (List.replicate n []) r x=[] := by
  simp only [record,List.getElem?_replicate]
  split <;> rfl

theorem blank (h : Shape r N) (X : Diagram) (n : Nat) :
    let s := markCompletion X (List.replicate n []) r
    s.pts=r.pts ∧ s.period=r.period ∧ s.key=r.key ∧ Shape s N := by
  have left : r.marks.flatMap (record X (List.replicate n []) r)=[] :=
    List.flatMap_eq_nil_iff.mpr (fun _ _ => emptyRecords _ _ _ _)
  have right : r.marks.flatMap (fun b => List.range' (b+1)
      (record X (List.replicate n []) r b).length)=[] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro b _
    rw [emptyRecords]
    rfl
  unfold markCompletion
  dsimp only
  split
  · exact ⟨rfl,rfl,rfl,h⟩
  rw [left,right]
  simp only [List.length_nil,Nat.add_zero,List.append_nil,sortedSelf h.inc]
  exact ⟨True.intro,True.intro,rfl,h.inc,h.last,h.pos,h.len,h.kind⟩

theorem initialPack (h : Rows X) (n : Nat) (sh : Shape r (X.length+1)) :
    let s := markCompletion X (List.replicate n []) r
    ∃ v tail, family (X.length+1) s (gap X s) = v::tail ∧ v.key=r.key := by
  dsimp only
  let s := markCompletion X (List.replicate n []) r
  obtain ⟨_,_,k,ok⟩ := blank sh X n
  change ∃ v tail, family _ s (gap X s) = v::tail ∧ _
  cases e : gap X s with
  | nil => exact ⟨s,[],rfl,k⟩
  | cons b t =>
    have low : b∈gap X s := by rw [e]; simp
    obtain ⟨large,lo,hi⟩ := gapBounds h ok low
    unfold family
    rw [if_neg (by simp),List.range_eq_range',List.range',List.map_cons]
    exact ⟨_,_,rfl,(memberBase ok large lo hi t).trans k⟩

theorem scanPrior (X : Diagram) (w : Book) (v : Diagram) (m : Nat) :
    X <+: scan m X w v := by
  induction m generalizing X w v with
  | zero => exact ⟨[],List.append_nil _⟩
  | succ m ih =>
    cases v with
    | nil => exact ⟨[],List.append_nil _⟩
    | cons r t =>
      rw [scan]
      exact List.IsPrefix.trans ⟨_,rfl⟩ (ih _ _ _)

theorem firstComputed (h : Rows X) (n : Nat) (sh : Shape r (X.length+1)) (v : Diagram) :
    ∃ y tail, scan (r::v).length X (List.replicate n []) (r::v) = X++(y::tail) ∧ y.key=r.key := by
  obtain ⟨y,t,e,k⟩ := initialPack h n sh
  rw [List.length_cons,scan,e]
  obtain ⟨later,eq⟩ := scanPrior (X++(y::t))
    ((List.replicate n [])++(gap X (markCompletion X (List.replicate n []) r)::
      List.replicate (gap X (markCompletion X (List.replicate n []) r)).length []))
    (if (gap X (markCompletion X (List.replicate n []) r)).isEmpty then v else
      v.map (raiseAfter (X.length+1) (gap X (markCompletion X (List.replicate n []) r)).length)) v.length
  exact ⟨y,t++later,eq.symm.trans (List.append_assoc _ _ _),k⟩

def rootLine (X : Diagram) := line X (active X).pivot
def replacement (X : Diagram) := transfer X (active X) (rootLine X)

theorem Ready.data (h : Ready X) : ∃ v t, X.drop ((active X).pivot-1)=rootLine X :: v :: t := by
  have lt := h.2.1
  have pos := h.1
  have hi : (active X).pivot-1 < X.length := by omega
  have lo : X.drop ((active X).pivot-1+1) ≠ [] := by
    rw [Ne,List.drop_eq_nil_iff];omega
  rw [List.drop_eq_getElem_cons hi]
  unfold rootLine line
  rw [List.getElem?_eq_getElem hi]
  cases e : X.drop ((active X).pivot-1+1) with
  | nil => contradiction
  | cons => exact ⟨_,_,rfl⟩

theorem Ready.visible (h : Ready X) (rows : Rows X) :
    ∀ v ∈ (rootLine X).pts, Shape.Present (active X) v := by
  obtain ⟨u,t,e⟩ := h.data
  intro v mv
  have ok := h.2.2 (rootLine X) (by rw [e];simp) v mv
  have bound := (rows _ h.1 (Nat.le_of_lt h.2.1)).bounded mv
  by_cases a : v<(active X).minPt
  · exact .inl a
  by_cases d : v=(active X).pivot
  · exact .inr (.inl d)
  have lt : v<(active X).pivot := by omega
  exact .inr (.inr ⟨lt,List.mem_of_mem_take (ok (by omega) lt)⟩)

theorem Ready.start (h : Ready X) : ∃ t, (copy X).dropLast=X.dropLast++(replacement X::t) := by
  obtain ⟨u,t,e⟩ := h.data
  rw [copy,e,List.map_cons,List.map_cons,List.dropLast_append_cons,List.dropLast_cons_cons]
  exact ⟨_,rfl⟩

theorem Ready.front (_h : Ready X) (pos : 0<k) (ok : ∀ i, i<k → Ready (copies X i)) :
    ∃ t, (copies X k).dropLast=X.dropLast++(replacement X::t) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [copies]
    obtain ⟨rest,e⟩ := (ok k (by omega)).start
    rw [e]
    cases k with
    | zero => exact ⟨_,rfl⟩
    | succ k =>
      obtain ⟨t,p⟩ := ih (by omega) (fun i l => ok i (by omega))
      rw [p,List.append_assoc]
      exact ⟨_,rfl⟩

theorem activeLine (X : Diagram) : line X X.length = active X := by
  rw [line,active,List.getLast?_eq_getElem?]

theorem Ready.shaped (h : Ready X) (rows : Rows X) : Shape (replacement X) X.length := by
  have pos := h.1
  have lt := h.2.1
  have c := rows X.length (by omega) (Nat.le_refl _)
  rw [activeLine] at c
  exact transferShape X c (rows _ h.1 (by omega)) (by omega) (h.visible rows)

theorem Ready.expression (h : Ready X) (rows : Rows X)
    (pos : 0<k) (ok : ∀ i, i<k → Ready (copies X i)) :
    ∃ y tail, expand X k=X.dropLast++(y::tail) ∧ y.key=(replacement X).key := by
  obtain ⟨t,e⟩ := h.front pos ok
  have le : X.dropLast.length+1=X.length := by
    rw [List.length_dropLast]
    have := h.2.1;omega
  have sh := h.shaped rows
  rw [←le] at sh
  have a := firstComputed rows.dropLast (X.length-1) sh t
  unfold expand
  have d : List.drop (X.length-1) (X.dropLast++replacement X::t)=replacement X::t :=
    by rw [←List.length_dropLast,List.drop_left]
  simp only [e,d]
  exact a

theorem opFront (rows : Rows X) (n : Nat) (ok : Allowed X n)
    (hi : 0<n) (pos : 0<(active X).pivot) :
    Ready X ∧ ∃ y tail, op X n=X.dropLast++(y::tail) ∧ y.key=(replacement X).key := by
  have go := (ok.resolve_left (by omega)).resolve_left (by omega)
  have h : Ready X := go 0 (by omega)
  obtain ⟨y,t,e,g⟩ := h.expression rows (by omega) go
  refine ⟨h,?_⟩
  rw [op,if_neg (by omega)]
  split
  · rename_i one
    subst n
    rw [show max 1 (1-1:Nat) = 1 by decide] at e
    rw [e]
    have len : X.dropLast.length+1=X.length := by
      rw [List.length_dropLast];have := h.2.1;omega
    refine ⟨y,[],?_,g⟩
    conv => lhs; arg 1; rw [←len]
    rw [List.take_length_add_append]
    rfl
  rw [Nat.max_eq_right (by omega)] at e
  exact ⟨y,t,e,g⟩

/-- The new row key retains a subsequence above the control minimum
    and all its remaining entries are strictly lower. This is proved
    for any input with ordered legal rows on an allowed operation. -/
theorem frontKeys (rows : Rows X) (n : Nat) (ok : Allowed X n)
    (hi : 0<n) (pos : 0<(active X).pivot) :
    ∃ y tail old kept low,
      X=X.dropLast++[active X] ∧ op X n=X.dropLast++(y::tail) ∧
      (active X).key=X.length::(old++[(active X).minPt]) ∧
      y.key=X.length::(kept++low) ∧
      List.Sublist kept old ∧ old.Pairwise (·>·) ∧
      (∀ t ∈ old, (active X).minPt<t) ∧ (∀ t ∈ low, t<(active X).minPt) := by
  obtain ⟨h,y,t,e,new⟩ := opFront rows n ok hi pos
  have lt := h.2.1
  have ne : X≠[] := by intro g;rw [g,List.length_nil] at lt;omega
  have c := rows X.length (by omega) (Nat.le_refl _)
  rw [activeLine] at c
  obtain ⟨o,ctrl,im,desc,high,_⟩ := c.parts
  let R := replacement X
  obtain ⟨z,k,_,s,high₂,all⟩ := (h.shaped rows).parts
  have sorted : (z++[R.minPt]).Pairwise (·>·) := by
    rw [List.pairwise_append]
    exact ⟨s,by simp,fun a ma b mb => by rw [List.mem_singleton.mp mb];exact high₂ a ma⟩
  have good : ∀ v ∈ z++[R.minPt], v<(active X).minPt ∨ v ∈ o := by
    intro v mv
    obtain ⟨small,mem⟩ := all v mv
    change v ∈ (rootLine X).pts.map ((active X).ap X.length) at mem
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
    have vp := h.visible rows _ ma
    have ax : a < (active X).pivot := by
      have le := (rows _ pos (Nat.le_of_lt lt)).bounded ma
      by_cases eq : a=(active X).pivot
      · rw [eq,c.apTop (by omega)] at small
        omega
      omega
    rcases (c.mapped (by omega) vp ax).2 with low|m
    · exact .inl low
    rw [im,List.mem_append,List.mem_reverse,List.mem_singleton] at m
    exact .inr (m.resolve_right (Nat.ne_of_lt small))
  obtain ⟨kept,low,cut,sub,rest⟩ := partitionKeys o _ desc sorted high good
  refine ⟨y,t,o,kept,low,?_,e,ctrl,?_,sub,desc,high,rest⟩
  · unfold active
    rw [List.getLast?_eq_some_getLast ne]
    exact (List.dropLast_concat_getLast ne).symm
  rw [new,k]
  exact congrArg (List.cons X.length) cut

end IBLP

/-! ## Prepared -/
/-! Point domains on the uncompleted copies and exact behavior of
    a same-width operation when the new center is already adjacent. -/
namespace IBLP

variable {X Y : Diagram} {C r s : Line} {N P i j a b : Nat}

theorem lineInitial (h : X <+: Y) (hi : i≤X.length) (lo : 0<i) :
    line Y i = line X i := by
  obtain ⟨t,rfl⟩ := h
  rw [line,line,List.getElem?_append_left (by omega)]

theorem Shape.pivotLt (h : Shape r N) : r.pivot<N := by
  apply h.beforeEnd;have := h.within;have := h.longer;omega

theorem Shape.minMem (h : Shape C N) : C.minPt∈C.pts :=
  C.idxMem (by have := h.longer;omega)

def CanSend (C : Line) (a : Nat) : Prop :=
  C.minPt≤a → a<C.pivot → a∈C.pts.take C.count

theorem Shape.domain (h : Shape C N) (m : a∈C.pts) : CanSend C a := by
  intro _ lt
  have v := h.oldLoc m lt
  have le := List.idxOf_lt_length_of_mem m
  exact List.mem_take_iff_getElem.mpr ⟨C.pts.idxOf a,by omega,List.getElem_idxOf le⟩

theorem CanSend.mid (d : CanSend C a) (hi : a≤C.pivot) : Shape.Present C a := by
  by_cases e : a<C.minPt
  · exact .inl e
  by_cases eq : a=C.pivot
  · exact .inr (.inl eq)
  exact .inr (.inr ⟨by omega,List.mem_of_mem_take (d (by omega) (by omega))⟩)

theorem Shape.apAbove (h : Shape C N) (hi : C.pivot≤a) :
    C.ap N a = a+(N-C.pivot) := by
  rw [Line.ap,if_neg (by have := h.minimum;omega),if_pos hi]

theorem Shape.apStrict (h : Shape C N) (da : CanSend C a) (db : CanSend C b) (lt : a<b) :
    C.ap N a < C.ap N b := by
  have le := h.pivotLt
  by_cases hat : b≤C.pivot
  · exact h.increasing (by omega) (da.mid (by omega)) (db.mid hat) lt hat
  rw [h.apAbove (a:=b) (by omega)]
  by_cases ha : C.pivot≤a
  · rw [h.apAbove ha];omega
  have := (h.mapped (by omega) (da.mid (by omega)) (by omega)).1
  omega

theorem transferPeriod (X : Diagram) (C r : Line) : (transfer X C r).period = r.period := rfl

theorem transferCount (X : Diagram) (C r : Line) : (transfer X C r).count = r.count := by
  simp [transfer,Line.count]

theorem transferAt (X : Diagram) (C r : Line) (le : i<r.pts.length) :
    (transfer X C r).atN i = C.ap X.length (r.atN i) := by
  simp [Line.atN,transfer,List.getElem?_eq_getElem le]

theorem workShape (h : Shape C X.length) :
    Shape (transfer X C C) (X.length+(X.length-C.pivot)) := by
  constructor
  · apply List.pairwise_map.mpr
    apply h.inc.imp_of_mem
    intro a b ma mb lt
    exact h.apStrict (h.domain ma) (h.domain mb) lt
  · change (C.pts.map (C.ap X.length)).getLast?=_
    rw [List.getLast?_map,h.last,Option.map_some,h.apAbove (Nat.le_of_lt h.pivotLt)]
  · exact h.pos
  · simpa [transfer] using h.len
  · rw [transferCount];exact h.kind

theorem Ready.size (h : Ready X) : (copy X).length=X.length+(X.length-(active X).pivot) := by
  rw [copy,List.length_append,List.length_dropLast,List.length_map,List.length_drop]
  have := h.1;have := h.2.1;omega

theorem Ready.control (h : Ready X) : active (copy X) = transfer X (active X) (active X) := by
  have lt := h.2.1
  have ne : X≠[] := by intro e; rw [e,List.length_nil] at lt;omega
  have eq : (X.drop ((active X).pivot-1)).getLast?=X.getLast? := by
    rw [List.getLast?_drop,if_neg (by omega)]
  rw [copy,active]
  rw [List.getLast?_append,List.getLast?_map,eq,List.getLast?_eq_some_getLast ne]
  simp [active,List.getLast?_eq_some_getLast ne]

theorem Ready.nextPivot (h : Ready X) (s : Shape (active X) X.length) :
    (active (copy X)).pivot=X.length := by
  rw [h.control,Line.pivot,transferCount,transferAt _ _ _ (by have := s.within;omega)]
  exact s.apTop (Nat.le_of_lt h.2.1)

theorem Ready.output (h : Ready X) (s : Shape (active X) X.length) :
    Ready (copy X) ∧ Shape (active (copy X)) (copy X).length := by
  let C := active X
  have lt := h.2.1
  refine ⟨?_,by rw [h.control,h.size];exact workShape s⟩
  dsimp only [Ready]
  rw [h.nextPivot s]
  refine ⟨by omega,by rw [h.size];omega,?_⟩
  intro t mem v mv lo hi
  rw [copy,← List.length_dropLast,List.drop_left] at mem
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mem
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mv
  rw [h.control,Line.minPt,transferAt _ _ _ (by have := s.longer;omega)] at lo
  have can : CanSend C x := h.2.2 r mr x mx
  have low : C.minPt ≤ x := Nat.le_of_not_gt (fun e =>
    Nat.not_le_of_gt (s.apStrict can (s.domain s.minMem) e) lo)
  have high : x<C.pivot := by
    by_cases v : C.pivot≤x
    · rw [s.apAbove v] at hi
      unfold C at *;omega
    omega
  rw [h.control,transferCount]
  change _ ∈ (C.pts.map (C.ap X.length)).take C.count
  rw [← List.map_take]
  exact List.mem_map_of_mem (can low high)

theorem Ready.every (h : Ready X) (s : Shape (active X) X.length) (i : Nat) :
    Ready (copies X i) ∧ Shape (active (copies X i)) (copies X i).length := by
  induction i with
  | zero => exact ⟨h,s⟩
  | succ i ih => exact ih.1.output ih.2

theorem Ready.permit (h : Ready X) (rows : Rows X) (n : Nat) : Allowed X n := by
  have s := rows X.length (by have := h.2.1;omega) (Nat.le_refl _)
  rw [activeLine] at s
  exact .inr (.inr (fun i _ => (h.every s i).1))

/-- A row independent of the choice of star list. -/
structure Same (r s : Line) : Prop where
  pts : r.pts=s.pts
  per : r.period=s.period

theorem Same.gap (h : Same r s) (X : Diagram) : IBLP.gap X r=IBLP.gap X s := by
  simp only [IBLP.gap,Line.pivot,Line.center,Line.count,Line.atN,h.pts,h.per]

theorem noGap (h : (line X r.center).father ≤ r.pivot) : gap X r=[] := by
  unfold gap
  split
  · rfl
  cases e : r.center with
  | zero => rfl
  | succ n =>
    rw [inside,if_pos (by rw [←e];exact h)]
    rfl

theorem Ready.hop (h : Ready X) (rows : Rows X)
    (adj : gap X.dropLast (replacement X)=[]) :
    ∃ y, op X 1 = X.dropLast++[y] ∧ Same y (replacement X) := by
  obtain ⟨t,e⟩ := h.start
  have le : X.dropLast.length+1=X.length := by
    rw [List.length_dropLast];have := h.2.1;omega
  let book : Book := List.replicate (X.length-1) []
  let y := markCompletion X.dropLast book (replacement X)
  have same : Same y (replacement X) := by
    have pairs := blank (h.shaped rows) X.dropLast (X.length-1)
    exact ⟨pairs.1,pairs.2.1⟩
  have none := (same.gap X.dropLast).trans adj
  have d : (X.dropLast++replacement X::t).drop (X.length-1)=replacement X::t :=
    by rw [←List.length_dropLast,List.drop_left]
  have out : X.dropLast++[y] <+: expand X 1 := by
    rw [expand,show copies X 1=copy X by rfl,e,d,List.length_cons,scan]
    change _ <+: scan _ (_++family _ y (gap _ y)) _ _
    rw [none]
    exact scanPrior _ _ _ _
  obtain ⟨more,g⟩ := out
  refine ⟨y,?_,same⟩
  rw [op,if_neg (by have := h.1;omega),if_pos rfl,←g]
  have eq : (X.dropLast++[y]).length=X.length := by simp only [List.length_append];exact le
  rw [←eq,List.take_left]

end IBLP

/-! ## Stream -/
/-! Compatibility of all finite native scans, proved directly on Raw.
    The infinite row function is only a convenience: every used prefix
    is taken from a specified finite positive operation. -/
namespace IBLP
variable {X Y : Diagram} {n k i v : Nat}

theorem scanExtends (X : Diagram) (w : Book) (U V : Diagram) :
    scan U.length X w U <+: scan (U++V).length X w (U++V) := by
  suffices aux : ∀ m, ∀ U V : Diagram, U.length=m → ∀ X w,
      scan U.length X w U <+: scan (U++V).length X w (U++V) from
    aux _ U V rfl X w
  intro m
  induction m with
  | zero =>
    intro U V e X w
    rw [List.eq_nil_of_length_eq_zero e,List.nil_append,List.length_nil,scan]
    exact scanPrior _ _ _ _
  | succ m ih =>
    intro U V e X w
    cases U with
    | nil => contradiction
    | cons r t =>
      have len : t.length=m := Nat.succ.inj e
      rw [List.cons_append,List.length_cons,List.length_cons,scan,scan]
      split
      · exact ih t V len _ _
      rw [List.map_append]
      have step (f : Line → Line) (X : Diagram) (w : Book) :
          scan t.length X w (t.map f) <+: scan (t++V).length X w (t.map f++V.map f) := by
        simpa only [List.length_append,List.length_map] using
          ih (t.map f) (V.map f) (by simp [len]) X w
      exact step _ _ _

theorem familySize (n : Nat) (r : Line) (t : List Nat) : 1≤(family n r t).length := by
  unfold family
  split
  · exact Nat.le_refl _
  rw [List.length_map,List.length_range];omega

theorem scanSize (X : Diagram) (w : Book) (U : Diagram) :
    X.length + U.length ≤ (scan U.length X w U).length := by
  generalize e : U.length=m
  induction m generalizing X w U with
  | zero => simp [scan]
  | succ m ih =>
    cases U with
    | nil => contradiction
    | cons r t =>
      have len : t.length=m := Nat.succ.inj e
      rw [scan]
      let T := gap X (markCompletion X w r)
      let V := if T.isEmpty then t else t.map (raiseAfter (X.length+1) T.length)
      have count : V.length=m := by unfold V;split <;> simp [len]
      let p := family (X.length+1) (markCompletion X w r) T
      have low : 1≤p.length := familySize _ _ _
      exact Nat.le_trans (show X.length+(m+1)≤(X++p).length+m by rw [List.length_append];omega)
        (ih (X++p) (w++T::List.replicate T.length []) V count)

theorem Ready.longer (h : Ready X) (s : Shape (active X) X.length) (i : Nat) :
    X.length+i ≤ (copies X i).length := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have r := (h.every s i).1
    rw [copies,r.size]
    have := r.2.1
    omega

theorem Ready.sizeExpand (h : Ready X) (s : Shape (active X) X.length) (i : Nat) :
    X.length-1+i ≤ (expand X i).length := by
  have e := h.longer s i
  have z := scanSize X.dropLast (List.replicate (X.length-1) [])
    ((copies X i).dropLast.drop (X.length-1))
  unfold expand
  apply Nat.le_trans _ z
  rw [List.length_drop,List.length_dropLast,List.length_dropLast]
  have := h.2.1;omega

theorem Ready.more (h : Ready X) (s : Shape (active X) X.length) (le : i≤n) :
    expand X i <+: expand X n := by
  induction le with
  | refl => exact ⟨[],List.append_nil _⟩
  | @step m _ ih =>
    apply ih.trans
    obtain ⟨t,eq⟩ := (h.every s m).1.start
    let V := replacement (copies X m)::t
    have long := h.longer s m
    have d : (copies X (m+1)).dropLast.drop (X.length-1)=
        (copies X m).dropLast.drop (X.length-1) ++ V := by
      rw [copies,eq,List.drop_append_of_le_length (by rw [List.length_dropLast];omega)]
    unfold expand
    rw [d]
    exact scanExtends _ _ _ _

theorem Ready.opExpand (h : Ready X) (n : Nat) :
    op X (n+2) = expand X (n+1) := by
  rw [op,if_neg (by have := h.1;omega),if_neg (by omega)]
  rfl

def stream (X : Diagram) (v : Nat) := line (expand X (v+1)) v

theorem Ready.row (h : Ready X) (s : Shape (active X) X.length)
    (pos : 0<v) (le : v≤(expand X n).length) : stream X v = line (expand X n) v := by
  unfold stream
  by_cases bound : n≤v+1
  · exact lineInitial (h.more s bound) le pos
  exact (lineInitial (h.more s (show v+1≤n by omega))
    (Nat.le_trans (by omega) (h.sizeExpand s (v+1))) pos).symm

theorem oldRow (X : Diagram) (pos : 0<v) (le : v<X.length) :
    stream X v=line X v := by
  have pref : X.dropLast <+: expand X (v+1) := scanPrior _ _ _ _
  have l : v≤X.dropLast.length := by rw [List.length_dropLast];omega
  exact (lineInitial pref l pos).trans (lineInitial (List.dropLast_prefix X) l pos).symm

end IBLP

/-! ## Row indices -/
namespace IBLP
abbrev View := Nat → Line
variable {X : Diagram} {C : Line} {n i : Nat}

theorem Rows.top (h : Rows X) (ne : 0<X.length) : Shape (active X) X.length := by
  rw [←activeLine]
  exact h _ ne (Nat.le_refl _)

theorem lineApp (X Y : Diagram) (e : X.length=n) (t : Nat) :
    line (X++Y) (n+1+t) = Y[t]?.getD default := by
  rw [line,List.getElem?_append_right (by omega),show n+1+t-1-X.length=t by omega]

theorem Layout.applyIndex (h : Shape C n) (lt : i<C.count) :
    C.ap n (C.atN i) = C.atN (C.period+i) := by
  have len := h.within
  have le := h.pivotLt
  have v : C.pts.length=C.period+C.count := by unfold Line.count;have := h.len;omega
  by_cases e : i=C.count-1
  · subst i
    rw [show C.period+(C.count-1)=C.pts.length-1 by omega,h.final]
    exact h.apTop (by omega)
  have idx : C.pts.idxOf (C.atN i)=i := by
    rw [C.idx (by omega)]
    exact List.Nodup.idxOf_getElem (h.inc.imp (fun e => Nat.ne_of_lt e)) i _
  have low : C.minPt ≤ C.atN i := by
    unfold Line.minPt
    by_cases i0 : i=0
    · rw [i0];exact Nat.le_refl _
    exact Nat.le_of_lt (h.strictly (by omega) (by omega))
  have high : C.atN i < C.pivot := h.strictly (by omega) (by omega)
  rw [(h.mapLow (C.idxMem (by omega)) low high).1,idx,Nat.add_comm]

end IBLP

namespace IBLP

variable {φ f g F G : Nat → Nat} {x y z n i j k r s v t w a b m u : Nat}

inductive Pads (φ : Nat → Nat) : List Nat → List Nat → List Nat → List Nat → Prop where
  | nil : Pads φ [] [] [] []
  | cons {a b : Nat} (inside : List Nat) {l r l' r' : List Nat}
      (tail : Pads φ l r l' r') :
      Pads φ (a::l) (b::r) (φ a::(inside++l')) (List.range' (φ b) (inside.length+1) ++ r')

namespace Pads

theorem append {p q l r p' q' l' r' : List Nat} (u : Pads φ p q p' q')
    (v : Pads φ l r l' r') :
    Pads φ (p++l) (q++r) (p'++l') (q'++r') := by
  induction u with
  | nil => exact v
  | cons gap _ ih =>
    rw [List.cons_append,List.cons_append,List.cons_append,List.append_assoc,List.append_assoc]
    exact .cons _ ih

theorem plain {l r : List Nat} (e : l.length=r.length) : Pads φ l r (l.map φ) (r.map φ) := by
  induction l generalizing r with
  | nil =>
    simp at e
    rw [List.eq_nil_of_length_eq_zero e.symm]
    exact .nil
  | cons a t ih =>
    cases r with
    | nil => contradiction
    | cons b u =>
      exact .cons [] (ih (by simp at e;exact e))

theorem one (φ : Nat → Nat) (a b : Nat) (extra : List Nat) :
    Pads φ [a] [b] (φ a::extra) (List.range' (φ b) (extra.length+1)) := by
  simpa only [List.append_nil] using (Pads.cons (φ:=φ) (a:=a) (b:=b) extra .nil)

end Pads

end IBLP

/-! ## Strand -/
/-! A certificate for one diagram. No comparison between a diagram and
    its copies occurs here. A strand records a nonempty exact chase
    down the pivots. The endpoint t is the last row *before* x. -/
namespace IBLP

inductive Strand (R : View) (x t : Nat) : Nat → Prop where
  | last : x<t → (R t).pivot=x → Strand R x t t
  | step {u v : Nat} : u<v → (R v).pivot=u → Strand R x t u → Strand R x t v

def Interior (r : Line) (b : Nat) : Prop :=
  ∃ i, 0<i ∧ i+1<r.count ∧ r.atN (r.period+i)=b

def Aligned (R : View) (r : Line) (b : Nat) :=
  ∃ t, Strand R (r.paired b) t b ∧ (R t).center=r.afterPaired b ∧ 1<(R t).period

variable {X Y : Diagram} {R S : View} {r C : Line} {b c x y v t u m n i j : Nat}

theorem Shape.sum (s : Shape r n) : r.pts.length=r.period+r.count := by
  unfold Line.count;have := s.len;omega

theorem Shape.indexAt (s : Shape r n) (hi : i<r.pts.length) :
    r.pts.idxOf (r.atN i)=i := by
  rw [r.idx hi]
  exact List.Nodup.idxOf_getElem (s.inc.imp (fun e => Nat.ne_of_lt e)) i _

theorem Shape.pairedAt (s : Shape r n) (hi : i<r.count) :
    r.paired (r.atN (r.period+i)) = r.atN i := by
  rw [Line.paired,s.indexAt (by have := s.sum;omega),Nat.add_sub_cancel_left]

theorem Shape.nextAt (s : Shape r n) (hi : i<r.count) :
    r.afterPaired (r.atN (r.period+i)) = r.atN (i+1) := by
  rw [Line.afterPaired,s.indexAt (by have := s.sum;omega),Nat.add_sub_cancel_left]

theorem Shape.mono (s : Shape r n) (le : i≤j) (hi : j<r.pts.length) : r.atN i≤r.atN j := by
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · exact Nat.le_refl _
  exact Nat.le_of_lt (s.strictly lt hi)

theorem Interior.data (h : Interior r b) (s : Shape r n) :
    b∈r.pts ∧ b<n ∧ r.paired b∈r.pts ∧ r.afterPaired b∈r.pts ∧
    r.paired b<r.afterPaired b ∧ r.afterPaired b≤r.pivot ∧
    r.atN r.period<b ∧ 3≤r.count := by
  obtain ⟨i,lo,hi,rfl⟩ := h
  have len := s.sum
  have m := s.pos
  rw [s.pairedAt (by omega),s.nextAt (by omega)]
  refine ⟨r.idxMem (by omega),s.beforeEnd (by omega),r.idxMem (by omega),
    r.idxMem (by omega),s.strictly (by omega) (by omega),s.mono (by omega) (by omega),
    s.strictly (by omega) (by omega),by omega⟩

namespace Strand

theorem ends (h : Strand R x t b) : x<t ∧ t≤b ∧ (R t).pivot=x := by
  induction h with
  | last l e => exact ⟨l,Nat.le_refl _,e⟩
  | step l e h ih => exact ⟨ih.1,by omega,ih.2.2⟩

theorem map (h : Strand R x t b) (f : Nat → Nat)
    (edge : ∀ v, x<v → v≤b → x≤(R v).pivot → (R v).pivot<v →
      f (R v).pivot < f v ∧ (S (f v)).pivot=f (R v).pivot) :
    Strand S (f x) (f t) (f b) := by
  induction h with
  | last l e =>
    have a := edge t l (Nat.le_refl _) (by omega) (by omega)
    rw [e] at a
    exact .last a.1 a.2
  | @step u v l e h ih =>
    have z := h.ends
    have a := edge v (by omega) (Nat.le_refl _) (by omega) (by omega)
    rw [e] at a
    exact .step a.1 a.2 (ih (fun k g h₁ h₂ => edge k g (by omega) h₂))

theorem move (h : Strand R x t b) (p : ∀ v, x<v → v≤b → S v=R v) : Strand S x t b :=
  h.map id (fun v l g _ lt => by
    simp only [id_eq,p v l g]
    exact ⟨lt,trivial⟩)

theorem join (h : Strand R x t b) (k : Strand R b u v) : Strand R x t v := by
  induction k with
  | last lt e => exact .step lt e h
  | step lt e _ ih => exact .step lt e ih

theorem chaseLast (h : Strand (line X) x t b) (hi : b≤m) :
    (chase X x m b).getLast?=some t := by
  induction h generalizing m with
  | last l e =>
    cases m with
    | zero => omega
    | succ m =>
      rw [chase,if_neg (by omega),e]
      cases m <;> simp [chase]
  | @step u v l e h ih =>
    have z := h.ends
    cases m with
    | zero => omega
    | succ m =>
      rw [chase,if_neg (by omega),e,List.getLast?_cons,ih (by omega)]
      rfl

end Strand

end IBLP

/-! ## Uncut -/
/-! The raw copy chain, including each temporary last row.
    'send X i' denotes the address before any scan. -/
namespace IBLP

def shiftPt (X : Diagram) := (active X).ap X.length
def send (X : Diagram) : Nat → Nat → Nat
  | 0 => id
  | i+1 => shiftPt (copies X i) ∘ send X i

structure Frame (X : Diagram) : Prop where
  ready : Ready X
  rows : Rows X

variable {X Y : Diagram} {C r s : Line} {v w u n m i j k x y b : Nat}

namespace Frame
theorem pos (h : Frame X) : 0<(active X).pivot := h.ready.1
theorem room (h : Frame X) : (active X).pivot<X.length := h.ready.2.1
theorem ctrl (h : Frame X) : Shape (active X) X.length :=
  h.rows.top (Nat.lt_of_le_of_lt (Nat.zero_le _) h.room)

theorem dom (h : Frame X) (lo : (active X).pivot≤v) (hi : v≤X.length)
    (a : w∈(line X v).pts) : CanSend (active X) w := by
  apply h.ready.2.2 _ _ w a
  have := h.pos
  apply List.mem_drop_iff_getElem.mpr
  refine ⟨v-(active X).pivot,by omega,?_⟩
  rw [line,List.getElem?_eq_getElem (by omega),Option.getD_some]
  congr 1
  omega

theorem strip (h : Frame X) (lo : (active X).pivot≤v) :
    shiftPt X v = v+(X.length-(active X).pivot) := h.ctrl.apAbove lo

theorem here (h : Frame X) (lo : (active X).pivot≤v) (hi : v≤X.length) :
    line (copy X) (shiftPt X v)=transfer X (active X) (line X v) := by
  have := h.pos
  rw [h.strip lo,copy,line,List.getElem?_append_right (by rw [List.length_dropLast];omega),
      List.length_dropLast,List.getElem?_map,List.getElem?_drop,
      show (active X).pivot-1+(v+(X.length-(active X).pivot)-1-(X.length-1))=v-1 by omega,
      line,List.getElem?_eq_getElem (by omega)]
  rfl

theorem order (h : Frame X) (xok : CanSend (active X) x) (yok : CanSend (active X) y)
    (lt : x<y) : shiftPt X x<shiftPt X y := h.ctrl.apStrict xok yok lt

theorem stays (h : Frame X) (ok : CanSend (active X) x) :
    CanSend (active (copy X)) (shiftPt X x) := by
  intro a b
  rw [h.ready.nextPivot h.ctrl] at b
  have m : shiftPt X (active X).minPt = (active (copy X)).minPt := by
    rw [h.ready.control,Line.minPt,Line.minPt,transferAt _ _ _ (by have := h.ctrl.longer;omega)]
    rfl
  have lo : (active X).minPt≤x := by
    apply Nat.le_of_not_gt
    intro e
    have := h.order ok (h.ctrl.domain h.ctrl.minMem) e;omega
  have hi : x<(active X).pivot := by
    by_cases le : (active X).pivot≤x
    · rw [h.strip le] at b;omega
    omega
  rw [h.ready.control,transferCount]
  change _ ∈ ((active X).pts.map (shiftPt X)).take _
  rw [←List.map_take]
  exact List.mem_map_of_mem (ok lo hi)

theorem transferred (h : Frame X) (lo : (active X).pivot≤v) (hi : v≤X.length) :
    Shape (transfer X (active X) (line X v)) (shiftPt X v) := by
  have sh := h.rows v (Nat.lt_of_lt_of_le h.pos lo) hi
  refine ⟨List.pairwise_map.mpr ?_,?_,sh.pos,?_,by rw [transferCount];exact sh.kind⟩
  · apply sh.inc.imp_of_mem
    exact fun m l lt => h.order (h.dom lo hi m) (h.dom lo hi l) lt
  · change ((line X v).pts.map (shiftPt X)).getLast?=_
    rw [List.getLast?_map,sh.last];rfl
  change (line X v).period < ((line X v).pts.map (shiftPt X)).length
  rw [List.length_map];exact sh.len

theorem next (h : Frame X) : Frame (copy X) := by
  refine ⟨(h.ready.output h.ctrl).1,?_⟩
  intro v lo hi
  by_cases lt : v<X.length
  · rw [lineInitial (X:=X.dropLast) (by exact ⟨_,rfl⟩)
        (by rw [List.length_dropLast];omega) lo]
    exact h.rows.dropLast v lo (by rw [List.length_dropLast];omega)
  rw [h.ready.size] at hi
  have := h.room
  let w := (active X).pivot + (v-X.length)
  have a : (active X).pivot≤w := by unfold w;omega
  have b : w≤X.length := by unfold w;omega
  have eq : shiftPt X w=v := by rw [h.strip a];unfold w;omega
  rw [←eq,h.here a b]
  exact h.transferred a b

theorem each (h : Frame X) (i : Nat) : Frame (copies X i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih.next

theorem can (h : Frame X) (ok : CanSend (active X) v) (i : Nat) :
    CanSend (active (copies X i)) (send X i v) := by
  induction i with
  | zero => exact ok
  | succ i ih => exact (h.each i).stays ih

theorem strict (h : Frame X) (xok : CanSend (active X) x) (yok : CanSend (active X) y)
    (lt : x<y) (i : Nat) : send X i x<send X i y := by
  induction i with
  | zero => exact lt
  | succ i ih => exact (h.each i).order (h.can xok i) (h.can yok i) ih

theorem atCtrl (h : Frame X) (hi : k<(active X).pts.length) (i : Nat) :
    (active (copies X i)).atN k=send X i ((active X).atN k) := by
  have e (i : Nat) : (active (copies X i)).pts.length=(active X).pts.length := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [copies,(h.each i).ready.control]
      simp only [transfer,List.length_map,ih]
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [copies,(h.each i).ready.control,transferAt _ _ _ (by rw [e];exact hi),ih]
    rfl

theorem ctrlSize (h : Frame X) (i : Nat) :
    (active (copies X i)).period=(active X).period ∧
    (active (copies X i)).count=(active X).count := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [copies,(h.each i).ready.control,transferPeriod,transferCount]
    exact ih

theorem middle (h : Frame X) (_lo : (active X).minPt≤v) (hi : v<(active X).pivot)
    (mv : v∈(active X).pts) (i : Nat) :
    send X (i+1) v=send X i (shiftPt X v) := by
  let j := (active X).pts.idxOf v
  have jm : j<(active X).pts.length := List.idxOf_lt_length_of_mem mv
  have small : j<(active X).count := by
    have g : j<(active X).count-1 := h.ctrl.oldLoc mv hi;omega
  have ini : (active X).atN j=v := Line.indexValue mv
  have done : shiftPt X v=(active X).atN ((active X).period+j) := by
    rw [←Layout.applyIndex h.ctrl small,ini];rfl
  have q := h.atCtrl jm i
  rw [ini] at q
  rw [send,Function.comp_apply,shiftPt,←q,Layout.applyIndex (h.each i).ctrl
      (by rw [(h.ctrlSize i).2];exact small),done,(h.ctrlSize i).1,h.atCtrl (by have := h.ctrl.sum;omega)]

theorem steady (h : Frame X) (lo : v<(active X).minPt) (i : Nat) : send X i v=v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have a : CanSend (active X) v := by intro u;omega
    have b := h.strict a (h.ctrl.domain h.ctrl.minMem) lo i
    rw [send,Function.comp_apply,shiftPt,Line.ap,if_pos (by
      rw [Line.minPt,h.atCtrl (by have := h.ctrl.longer;omega)];exact b),ih]

theorem width (h : Frame X) (i : Nat) :
    (copies X i).length-(active (copies X i)).pivot=X.length-(active X).pivot := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [copies,(h.each i).ready.nextPivot (h.each i).ctrl,(h.each i).ready.size,
        Nat.add_sub_cancel_left,ih]

theorem high (h : Frame X) (lo : (active X).pivot≤v) (i : Nat) :
    send X i v=(active (copies X i)).pivot+(v-(active X).pivot) := by
  induction i with
  | zero => change v=(active X).pivot+(v-(active X).pivot);omega
  | succ i ih =>
    rw [send,Function.comp_apply,(h.each i).strip (by omega),ih,copies,
        (h.each i).ready.nextPivot (h.each i).ctrl]
    have := (h.each i).room;omega

theorem new (h : Frame X) (lo : (active X).pivot≤v) (i : Nat) :
    send X (i+1) v=(copies X i).length+(v-(active X).pivot) := by
  rw [h.high lo,copies,(h.each i).ready.nextPivot (h.each i).ctrl]

theorem bounds (h : Frame X) (lo : (active X).pivot≤v) (hi : v≤X.length) (i : Nat) :
    (active (copies X i)).pivot ≤ send X i v ∧ send X i v ≤ (copies X i).length := by
  rw [h.high lo]
  have := (h.each i).room;have := h.width i;omega

theorem through (h : Frame X) (lo : (active X).pivot≤v) (hi : v<X.length) (i : Nat) :
    send X i v < (copies X i).length := by
  rw [h.high lo]
  have := (h.each i).room;have := h.width i;omega

theorem row (h : Frame X) (lo : (active X).pivot≤v) (hi : v≤X.length) (i : Nat) :
    line (copies X (i+1)) (send X (i+1) v)=
      transfer (copies X i) (active (copies X i)) (line (copies X i) (send X i v)) :=
  (h.each i).here (h.bounds lo hi i).1 (h.bounds lo hi i).2

theorem data (h : Frame X) (lo : (active X).pivot≤v) (hi : v≤X.length) (i : Nat) :
    (line (copies X i) (send X i v)).pts=(line X v).pts.map (send X i) ∧
    (line (copies X i) (send X i v)).period=(line X v).period ∧
    (line (copies X i) (send X i v)).count=(line X v).count := by
  induction i with
  | zero => simp [send,copies]
  | succ i ih =>
    rw [h.row lo hi,transferPeriod,transferCount]
    refine ⟨?_,ih.2⟩
    change ((line (copies X i) (send X i v)).pts.map (shiftPt (copies X i)))=_
    rw [ih.1,List.map_map];rfl

theorem images (h : Frame X) (lo : (active X).pivot≤v) (hi : v≤X.length) (i : Nat)
    (l : k<(line X v).pts.length) :
    (line (copies X i) (send X i v)).atN k=send X i ((line X v).atN k) := by
  rw [Line.atN,(h.data lo hi i).1,List.getElem?_map,List.getElem?_eq_getElem l,
      (line X v).idx l];rfl

theorem barePivot (h : Frame X) (lo : (active X).pivot≤v) (hi : v≤X.length) (i : Nat) :
    (line (copies X i) (send X i v)).pivot=send X i (line X v).pivot := by
  have := (h.rows v (Nat.lt_of_lt_of_le h.pos lo) hi).within
  rw [Line.pivot,(h.data lo hi i).2.2,h.images lo hi i (by omega)];rfl

theorem stepBack (h : Frame X) (ok : CanSend (active X) v)
    (lt : shiftPt X v≤(active X).minPt) : v<(active X).minPt := by
  by_cases e : v<(active X).minPt
  · exact e
  have low := h.ctrl.minimum
  have bound := h.room
  by_cases w : (active X).pivot≤v
  · rw [h.strip w] at lt;omega
  have u := List.mem_of_mem_take (ok (by omega) (by omega))
  exact False.elim (Nat.not_lt_of_ge lt (h.ctrl.mapLow u (by omega) (by omega)).2.1)

end Frame
end IBLP

/-! ## Filtering -/
/-! Exact pivot chases under the three branches of NER's star filter.
    A surviving low-bottom star always comes back to its original bottom,
    even when the filter grafts a control-row strand onto the chase. -/
namespace IBLP

variable {X Y : Diagram} {R S : View} {r C : Line} {b c x y v t u m n i j : Nat}

theorem Strand.lift (h : Strand R x t b) (f : Nat → Nat)
    (edge : ∀ v, t≤v → v≤b →
      f (R v).pivot < f v ∧ (S (f v)).pivot=f (R v).pivot) :
    Strand S (f x) (f t) (f b) := by
  induction h with
  | last l e =>
    have a := edge t (Nat.le_refl _) (Nat.le_refl _)
    rw [e] at a
    exact .last a.1 a.2
  | @step u v l e h ih =>
    have z := h.ends
    have a := edge v (by omega) (Nat.le_refl _)
    rw [e] at a
    exact .step a.1 a.2 (ih (fun k g k₁ => edge k g (by omega)))

def firstLow (X : Diagram) (x m b : Nat) :=
  (chase X x m b).find? (fun v => decide (v < (active X).pivot))

theorem Strand.noneLow (h : Strand (line X) x t b) (hi : b≤m)
    (lo : (active X).pivot≤t) : firstLow X x m b=none := by
  induction h generalizing m with
  | last l e =>
    cases m with
    | zero => omega
    | succ m =>
      rw [firstLow,chase,if_neg (by omega),e]
      cases m <;> simp [chase,Nat.not_lt_of_ge lo]
  | @step u v l e h ih =>
    have z := h.ends
    cases m with
    | zero => omega
    | succ m =>
      rw [firstLow,chase,if_neg (by omega),e,List.find?_cons,decide_eq_false (show ¬ v<(active X).pivot by omega)]
      exact ih (by omega)

theorem Frame.edgeMap (h : Frame X) (lo : (active X).pivot≤v) (hi : v≤X.length) :
    shiftPt X (line X v).pivot < shiftPt X v ∧
      (line (copy X) (shiftPt X v)).pivot=shiftPt X (line X v).pivot := by
  have s := h.rows v (Nat.lt_of_lt_of_le h.pos lo) hi
  have e : (line (copy X) (shiftPt X v)).pivot=shiftPt X (line X v).pivot := by
    rw [h.here lo hi,Line.pivot,transferCount,transferAt _ _ _ (by have := s.within;omega)]
    rfl
  refine ⟨?_,e⟩
  rw [←e,h.here lo hi]
  exact (h.transferred lo hi).pivotLt

theorem Frame.kept (_h : Frame X) (lo : 0<v) (hi : v<X.length) :
    line (copy X) v=line X v := by
  have b : v≤X.dropLast.length := by rw [List.length_dropLast];omega
  exact (lineInitial (Y:=copy X) ⟨_,rfl⟩ b lo).trans (lineInitial (List.dropLast_prefix X) b lo).symm

theorem Frame.graft (h : Frame X)
    (ar : ∀ b ∈ (active X).marks, ∃ u, Strand (line X) ((active X).paired b) u b)
    (lo : (active X).minPt≤v) (hi : v<(active X).pivot) (dom : CanSend (active X) v)
    (mark : shiftPt X v ∈ (active X).marks) :
    ∃ u, Strand (line (copy X)) v u (shiftPt X v) := by
  obtain ⟨u,w⟩ := ar _ mark
  have mem := List.mem_of_mem_take (dom lo hi)
  obtain ⟨eq,_,small,_⟩ := h.ctrl.mapLow mem lo hi
  have e : (active X).paired (shiftPt X v)=v := by
    rw [shiftPt,eq,Nat.add_comm ((active X).pts.idxOf v) (active X).period,
        h.ctrl.pairedAt (by have := h.ctrl.oldLoc mem hi;omega),Line.indexValue mem]
  rw [e] at w
  refine ⟨u,w.move ?_⟩
  change shiftPt X v<X.length at small
  exact fun k l g => h.kept (by omega) (by omega)

theorem Frame.lowBottom (h : Frame X)
    (ar : ∀ b ∈ (active X).marks, ∃ u, Strand (line X) ((active X).paired b) u b)
    (w : Strand (line X) x t b) (small : t<(active X).pivot) (hi : b<X.length)
    (ok : CanSend (active X) b) (fuel : b≤m)
    (pass : ∀ v, firstLow X x m b=some v → v<(active X).minPt ∨
        x<(active X).minPt ∧ shiftPt X v∈(active X).marks) :
    Strand (line (copy X)) (shiftPt X x) t (shiftPt X b) := by
  induction b using Nat.strongRecOn generalizing m with
  | ind b ih =>
    have bounds := w.ends
    cases m with
    | zero => omega
    | succ m =>
      have e : firstLow X x (m+1) b=
          if b<(active X).pivot then some b else firstLow X x m (line X b).pivot := by
        rw [firstLow,chase,if_neg (by omega),List.find?_cons]
        by_cases hlt : b<(active X).pivot <;> simp [firstLow,hlt]
      by_cases lt : b<(active X).pivot
      · have p := pass b (by rw [e,if_pos lt])
        have old : Strand (line (copy X)) x t b := w.move (fun _ l u => h.kept (by omega) (by omega))
        have fix : shiftPt X x=x := by rw [shiftPt,Line.ap,if_pos (by omega)]
        rw [fix]
        by_cases early : b<(active X).minPt
        · rw [shiftPt,Line.ap,if_pos early];exact old
        obtain ⟨u,g⟩ := h.graft ar (by omega) lt ok (p.resolve_left early).2
        exact old.join g
      have high : (active X).pivot≤b := by omega
      obtain ⟨a,d⟩ := h.edgeMap high (by omega)
      have dom : CanSend (active X) (line X b).pivot := by
        apply h.dom high (by omega)
        exact (line X b).idxMem (by have := (h.rows b (by omega) (by omega)).within;omega)
      apply Strand.step a d
      cases w with
      | last => omega
      | @step u _ l q s =>
        rw [q] at dom ⊢
        exact @ih u l m s (by omega) dom (by omega) (fun v p => pass v (by rw [e,if_neg lt,q,p]))

theorem Frame.filterPass (h : Frame X) (hi : v≤X.length) (lo : (active X).pivot≤v)
    (w : Interior (line X v) b) (g : survives X (active X) (line X v) b=true) :
    ∀ z, firstLow X ((line X v).paired b) b b=some z → z<(active X).minPt ∨
      (line X v).paired b<(active X).minPt ∧ shiftPt X z∈(active X).marks := by
  intro z f
  unfold survives at g
  unfold firstLow at f
  rw [trace,f] at g
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at g
  rcases g with e|⟨test,marked⟩
  · exact .inl e
  obtain ⟨_,_,_,ok,lt,_⟩ := w.data (h.rows v (Nat.lt_of_lt_of_le h.pos lo) hi)
  exact .inr ⟨Nat.lt_trans lt (h.stepBack (h.dom lo hi ok) test),marked⟩

theorem Strand.survives (w : Strand (line X) (r.paired b) t b) (hi : (active X).pivot≤t) :
    IBLP.survives X (active X) r b=true := by
  have g := w.noneLow (Nat.le_refl b) hi
  unfold firstLow at g
  rw [IBLP.survives,trace,g]

end IBLP

/-! ## Ink -/
/-! Invariant just for bare copies. Each star points either to a row
    strictly before the ORIGINAL scan or to a correctly paired central
    edge of the CURRENT copy block. -/
namespace IBLP

structure Mapped (f : Nat → Nat) (r s : Line) : Prop where
  pts : s.pts=r.pts.map f
  per : s.period=r.period

variable {X Y : Diagram} {r s : Line} {b c x y v t u m n i j : Nat} {f g : Nat → Nat}

namespace Mapped

theorem len (h : Mapped f r s) : s.pts.length=r.pts.length := by rw [h.pts,List.length_map]
theorem count (h : Mapped f r s) : s.count=r.count := by simp [Line.count,h.len,h.per]

theorem val (h : Mapped f r s) (l : i<r.pts.length) :
    s.atN i=f (r.atN i) := by
  rw [Line.atN,h.pts,List.getElem?_map,List.getElem?_eq_getElem l,r.idx l];rfl

theorem pivot (h : Mapped f r s) (sh : Shape r v) : s.pivot=f r.pivot := by
  rw [Line.pivot,h.count,h.val (by have := sh.within;omega)];rfl

theorem center (h : Mapped f r s) (sh : Shape r v) : s.center=f r.center := by
  rw [Line.center,h.count,h.val sh.within];rfl

theorem father (h : Mapped f r s) (sh : Shape r v) : s.father=f r.father := by
  rw [Line.father,h.len,h.val (by have := sh.longer;omega)];rfl

theorem star (h : Mapped f r s) (sh : Shape r v) (out : Shape s u) (w : Interior r b) :
    Interior s (f b) ∧ s.paired (f b)=f (r.paired b) ∧
      s.afterPaired (f b)=f (r.afterPaired b) := by
  obtain ⟨k,lo,hi,rfl⟩ := w
  have l := sh.sum
  have e : f (r.atN (r.period+k))=s.atN (s.period+k) := by
    rw [h.per,h.val (by omega)]
  refine ⟨⟨k,lo,by rw [h.count];omega,e.symm⟩,?_⟩
  rw [e,sh.pairedAt (by omega),sh.nextAt (by omega),out.pairedAt (by rw [h.count];omega),
      out.nextAt (by rw [h.count];omega),h.val (by omega),h.val (by omega)]
  exact ⟨rfl,rfl⟩

theorem comp {q : Line} (p : Mapped f r s) (h : Mapped g s q) : Mapped (g ∘ f) r q :=
  ⟨by rw [h.pts,p.pts,List.map_map],h.per.trans p.per⟩

end Mapped

theorem Frame.mapped (h : Frame X) (lo : (active X).pivot≤v) (hi : v≤X.length) (i : Nat) :
    Mapped (send X i) (line X v) (line (copies X i) (send X i v)) :=
  ⟨(h.data lo hi i).1,(h.data lo hi i).2.1⟩

theorem Frame.single (h : Frame X) (lo : (active X).pivot≤v) (hi : v≤X.length) :
    Mapped (shiftPt X) (line X v) (line (copy X) (shiftPt X v)) := by
  rw [h.here lo hi];exact ⟨rfl,rfl⟩

structure Ink (X : Diagram) (m v : Nat) : Prop where
  distinct : (line X v).marks.Nodup
  window : ∀ b ∈ (line X v).marks, Interior (line X v) b
  target : ∀ b ∈ (line X v).marks, ∃ t, Strand (line X) ((line X v).paired b) t b ∧
    ((t<(active X).pivot ∧ t<m) ∨
     ((active X).pivot≤t ∧ (line X t).center=(line X v).afterPaired b ∧ 1<(line X t).period))

structure Bare (X : Diagram) (m : Nat) : Prop extends Frame X where
  ink : ∀ v, (active X).pivot≤v → v≤X.length → Ink X m v

namespace Bare

theorem ctrlTrace (h : Bare X m) :
    ∀ b ∈ (active X).marks, ∃ t, Strand (line X) ((active X).paired b) t b := by
  have w := (h.ink X.length (Nat.le_of_lt h.room) (Nat.le_refl _)).target
  rw [activeLine] at w
  intro b g
  obtain ⟨t,l,_⟩ := w b g
  exact ⟨t,l⟩

theorem strictMarks (h : Bare X m) (lo : (active X).pivot≤v) (hi : v≤X.length) :
    ((transfer X (active X) (line X v)).marks).Nodup := by
  have r := h.ink v lo hi
  have sh := h.rows v (Nat.lt_of_lt_of_le h.pos lo) hi
  apply List.pairwise_map.mpr
  apply (r.distinct.filter _).imp_of_mem
  intro a b am bm ne
  have c := h.dom lo hi ((r.window _ (List.mem_filter.mp am).1).data sh).1
  have d := h.dom lo hi ((r.window _ (List.mem_filter.mp bm).1).data sh).1
  rcases Nat.lt_or_gt_of_ne ne with e|e
  · exact Nat.ne_of_lt (h.order c d e)
  exact Nat.ne_of_gt (h.order d c e)

theorem mark (h : Bare X m) (lo : (active X).pivot≤v) (hi : v≤X.length) :
    Ink (copy X) m (shiftPt X v) := by
  have r := h.ink v lo hi
  have sh := h.rows v (Nat.lt_of_lt_of_le h.pos lo) hi
  have f := h.single lo hi
  have h' : Shape (line (copy X) (shiftPt X v)) (shiftPt X v) := by
    rw [h.here lo hi];exact h.transferred lo hi
  constructor
  · rw [h.here lo hi];exact h.strictMarks lo hi
  · intro c mc
    rw [h.here lo hi] at mc
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mc
    exact (f.star sh h' (r.window _ (List.mem_filter.mp mb).1)).1
  intro c mc
  rw [h.here lo hi] at mc
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mc
  obtain ⟨g,surv⟩ := List.mem_filter.mp mb
  have w := r.window b g
  obtain ⟨_,paired,next⟩ := f.star sh h' w
  have low : b<X.length := Nat.lt_of_lt_of_le (w.data sh).2.1 hi
  obtain ⟨t,path,case⟩ := r.target b g
  have le := path.ends.2.1
  change ∃ t, Strand _ ((line (copy X) (shiftPt X v)).paired (shiftPt X b)) t (shiftPt X b) ∧ _
  rw [paired,h.ready.nextPivot h.ctrl]
  rcases case with ⟨a,d⟩|⟨a,e,p⟩
  · exact ⟨t,h.lowBottom h.ctrlTrace path a low (h.dom lo hi (w.data sh).1)
             (Nat.le_refl _) (h.filterPass hi lo w surv),.inl ⟨by omega,d⟩⟩
  refine ⟨shiftPt X t,path.lift _ (fun z zl zh => h.edgeMap (by omega) (by omega)),
    .inr ⟨by rw [h.strip a];omega,?_,?_⟩⟩
  · have sm := h.rows t (Nat.lt_of_lt_of_le h.pos a) (by omega)
    rw [(h.single a (by omega)).center sm,e]
    exact next.symm
  rw [(h.single a (by omega)).per];exact p

theorem advance (h : Bare X m) : Bare (copy X) m := by
  refine ⟨h.next,?_⟩
  intro v lo hi
  rw [h.ready.nextPivot h.ctrl] at lo
  rw [h.ready.size] at hi
  have := h.room
  let u := (active X).pivot+(v-X.length)
  have l : (active X).pivot≤u := by unfold u;omega
  have b : u≤X.length := by unfold u;omega
  have e : shiftPt X u=v := by rw [h.strip l];unfold u;omega
  rw [←e]
  exact h.mark l b

theorem all (h : Bare X m) (i : Nat) : Bare (copies X i) m := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih.advance

end Bare
end IBLP

/-! ## Editor -/
/-! Splitting the finite NER scan at an arbitrary raw address.
    The editor carries the actual output, book and accumulated address
    changes. The cursor is indexed by the number of raw rows scanned. -/
namespace IBLP

def bareRow (X : Diagram) (v : Nat) := line (copies X (v+1)) v

def pushLine (f : Nat → Nat) (r : Line) : Line :=
  ⟨r.period,r.pts.map f,r.marks.map f⟩

def offsetPt (N amount v : Nat) := if N<v then v+amount else v

structure Editor where
  out : Diagram
  book : Book
  addr : Nat → Nat

namespace Editor
def start (X : Diagram) : Editor :=
  ⟨X.dropLast,List.replicate (X.length-1) [],id⟩

def prep (a : Editor) (r : Line) := markCompletion a.out a.book (pushLine a.addr r)
def fill (a : Editor) (r : Line) := gap a.out (a.prep r)
def item (a : Editor) (r : Line) := family (a.out.length+1) (a.prep r) (a.fill r)

def add (a : Editor) (r : Line) : Editor :=
  let T := a.fill r
  ⟨a.out++a.item r,a.book++(T::List.replicate T.length []),
    offsetPt (a.out.length+1) T.length ∘ a.addr⟩

theorem size (a : Editor) (r : Line) :
    (a.item r).length=(a.fill r).length+1 := by
  unfold item family
  split
  · rename_i e
    rw [List.isEmpty_iff.mp e];rfl
  rw [List.length_map,List.length_range]

theorem addLength (a : Editor) (r : Line) :
    (a.add r).out.length=a.out.length+((a.fill r).length+1) := by
  change (a.out++a.item r).length=_
  rw [List.length_append,a.size]

theorem next (a : Editor) (r : Line) (tail : Diagram) :
    scan (tail.length+1) a.out a.book ((r::tail).map (pushLine a.addr))=
    scan tail.length (a.add r).out (a.add r).book (tail.map (pushLine (a.add r).addr)) := by
  rw [List.map_cons,scan]
  change scan _ (a.add r).out (a.add r).book
    (if (a.fill r).isEmpty then tail.map (pushLine a.addr) else
       (tail.map (pushLine a.addr)).map (raiseAfter (a.out.length+1) (a.fill r).length))=_
  congr 1
  split
  · rename_i e
    have eq : (a.add r).addr=a.addr := by
      funext v
      simp [add,List.isEmpty_iff.mp e,offsetPt]
    rw [eq]
  rw [List.map_map]
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_apply,pushLine,raiseAfter,List.map_map,add];rfl

end Editor

def cursor (X : Diagram) : Nat → Editor
  | 0 => Editor.start X
  | k+1 => (cursor X k).add (bareRow X (X.length+k))

variable {X : Diagram} {k i j v u w n m : Nat}

theorem cursor.bookLength (X : Diagram) (k : Nat) :
    (cursor X k).book.length=(cursor X k).out.length := by
  induction k with
  | zero => simp [cursor,Editor.start]
  | succ k ih =>
    rw [cursor,Editor.addLength]
    simp [Editor.add,ih]

theorem cursor.run (X : Diagram) (k m : Nat) :
    scan m (cursor X k).out (cursor X k).book
      (((List.range' (X.length+k) m).map (bareRow X)).map (pushLine (cursor X k).addr)) =
    (cursor X (k+m)).out := by
  induction m generalizing k with
  | zero => rw [scan,Nat.add_zero]
  | succ m ih =>
    rw [List.range'_succ,List.map_cons]
    have h := (cursor X k).next (bareRow X (X.length+k))
      ((List.range' (X.length+k+1) m).map (bareRow X))
    rw [List.length_map,List.length_range'] at h
    rw [h,←cursor,show X.length+k+1=X.length+(k+1) by omega,ih,show k+1+m=k+(m+1) by omega]

theorem Frame.earlier (h : Frame X) (lo : 0<v) (hi : v<(copies X i).length)
    (le : i≤j) : line (copies X j) v=line (copies X i) v := by
  induction le with
  | refl => rfl
  | @step j l ih =>
    have e : (copies X i).length≤(copies X j).length := by
      clear ih
      induction l with
      | refl => exact Nat.le_refl _
      | @step j _ ih =>
        rw [copies,(h.each j).ready.size];omega
    rw [copies,(h.each j).kept lo (by omega),ih]

theorem Frame.bare (h : Frame X) (lo : 0<v) (hi : v<(copies X i).length) :
    bareRow X v=line (copies X i) v := by
  unfold bareRow
  by_cases e : i≤v+1
  · exact h.earlier lo hi e
  exact (h.earlier lo (Nat.lt_of_lt_of_le (by omega)
    (h.ready.longer h.ctrl (v+1))) (by omega)).symm

theorem Frame.raw (h : Frame X) (i : Nat) :
    (copies X i).dropLast.drop (X.length-1)=
      (List.range' X.length ((copies X i).length-X.length)).map (bareRow X) := by
  have l := h.room
  have big := h.ready.longer h.ctrl i
  apply List.ext_getElem
  · rw [List.length_drop,List.length_dropLast,List.length_map,List.length_range'];omega
  intro j hj hj'
  rw [List.length_drop,List.length_dropLast] at hj
  rw [List.getElem_drop,List.getElem_dropLast,List.getElem_map,List.getElem_range',Nat.one_mul,
      h.bare (i:=i) (by omega) (by omega),line,List.getElem?_eq_getElem (by omega),Option.getD_some]
  congr 1;omega

theorem Frame.read (h : Frame X) (i : Nat) :
    expand X i=(cursor X ((copies X i).length-X.length)).out := by
  have a := cursor.run X 0 ((copies X i).length-X.length)
  have done : pushLine id=id := by funext r; simp [pushLine]
  rw [expand,h.raw,List.length_map,List.length_range']
  simpa only [cursor,Editor.start,done,List.map_id_fun,id_eq,Nat.add_zero,Nat.zero_add] using a

theorem cursor.prior (X : Diagram) (le : i≤j) :
    (cursor X i).out <+: (cursor X j).out ∧ (cursor X i).book <+: (cursor X j).book := by
  induction le with
  | refl => exact ⟨⟨[],List.append_nil _⟩,⟨[],List.append_nil _⟩⟩
  | step _ ih =>
    rw [cursor]
    exact ⟨ih.1.trans ⟨_,rfl⟩,ih.2.trans ⟨_,rfl⟩⟩

theorem cursor.front (ne : 0<X.length) (k : Nat) (le : X.length+k≤v) :
    (cursor X k).addr v=(cursor X k).out.length+1+(v-(X.length+k)) := by
  induction k with
  | zero => simp only [cursor,Editor.start,List.length_dropLast,id_eq];omega
  | succ k ih =>
    rw [cursor,Editor.addLength]
    change offsetPt _ _ ((cursor X k).addr v)=_
    rw [ih (by omega),offsetPt,if_pos (by omega)]
    omega

theorem cursor.rising (X : Diagram) (k : Nat) (lt : v<w) :
    (cursor X k).addr v<(cursor X k).addr w := by
  induction k with
  | zero => exact lt
  | succ k ih =>
    rw [cursor]
    simp only [Editor.add,Function.comp_apply,offsetPt]
    split <;> split <;> omega

theorem cursor.remains (ne : 0<X.length) (le : i≤j) (sm : v≤X.length+i) :
    (cursor X j).addr v=(cursor X i).addr v := by
  induction le with
  | refl => rfl
  | @step j l ih =>
    have hi : (cursor X j).addr v≤(cursor X j).out.length+1 := by
      have eq := cursor.front ne j (Nat.le_refl _)
      rw [Nat.sub_self,Nat.add_zero] at eq
      rcases Nat.eq_or_lt_of_le (Nat.le_trans sm (Nat.add_le_add_left l X.length)) with t|t
      · rw [t,eq];exact Nat.le_refl _
      have := cursor.rising X j t;omega
    rw [cursor]
    change offsetPt _ _ ((cursor X j).addr v)=_
    rw [offsetPt,if_neg (by omega),ih]

theorem Frame.finished (h : Frame X) (i : Nat) :
    (cursor X i).out <+: expand X i := by
  rw [h.read]
  exact (cursor.prior X (by have := h.ready.longer h.ctrl i;omega)).1

theorem Frame.streamAt (h : Frame X) (lo : 0<v) (hi : v≤(cursor X i).out.length) :
    stream X v=line (cursor X i).out v := by
  rw [h.ready.row h.ctrl lo (Nat.le_trans hi (h.finished i).length_le)]
  exact lineInitial (h.finished i) hi lo

end IBLP

/-! ## Pin -/
/-! Permanent positions of the family bases. All positions, including
    low and intermediate positions, are computed by the very same scan. -/
namespace IBLP

def stage (X : Diagram) (v : Nat) := cursor X (v-X.length)
def pin (X : Diagram) (v : Nat) := (stage X v).addr v
def shifted (X : Diagram) (v : Nat) := pushLine (pin X) (bareRow X v)
def enhanced (X : Diagram) (v : Nat) :=
  markCompletion (stage X v).out (stage X v).book (shifted X v)
def ins (X : Diagram) (v : Nat) := gap (stage X v).out (enhanced X v)
def packet (X : Diagram) (v : Nat) := family (pin X v) (enhanced X v) (ins X v)
def site (X : Diagram) : Nat → Nat → Nat
  | 0 => id
  | i+1 => pin X ∘ send X (i+1)

variable {X : Diagram} {k i j v u w n m : Nat}

theorem pinFixed (h : v≤X.length) : pin X v=v := by
  rw [pin,stage,Nat.sub_eq_zero_of_le h];rfl

namespace Frame

theorem ne (h : Frame X) : 0<X.length := by have := h.room;omega

theorem finalAddr (h : Frame X) (e : v≤X.length+i) : (cursor X i).addr v=pin X v :=
  cursor.remains h.ne (show v-X.length≤i by omega) (by omega)

theorem rising (h : Frame X) (e : u<v) : pin X u<pin X v := by
  rw [←h.finalAddr (i:=v) (v:=u) (by omega),←h.finalAddr (i:=v) (v:=v) (by omega)]
  exact cursor.rising X v e

theorem positive (h : Frame X) (e : 0<v) : 0<pin X v := by
  rw [←pinFixed (X:=X) (Nat.zero_le _)]
  exact h.rising e

theorem before (h : Frame X) (le : X.length≤v) :
    (stage X v).out.length+1=pin X v := by
  rw [pin,stage,cursor.front h.ne _ (by omega),Nat.add_sub_of_le le,Nat.sub_self,Nat.add_zero]

theorem proper (h : Frame X) (le : X.length≤v) (lt : u<v) :
    pin X u≤(stage X v).out.length := by have := h.rising lt;have := h.before le;omega

theorem bareShape (h : Frame X) (pos : 0<v) : Shape (bareRow X v) v :=
  (h.each (v+1)).rows v pos (Nat.le_trans (by omega) (h.ready.longer h.ctrl (v+1)))

theorem streamHere (h : Frame X) (lo : 0<u) (hi : u≤(stage X v).out.length) :
    stream X u=line (stage X v).out u := h.streamAt lo hi

theorem siteEq (_h : Frame X) (i : Nat) (lt : v≤X.length) :
    site X i v=pin X (send X i v) := by
  cases i with
  | zero => exact (pinFixed lt).symm
  | succ i => rfl

theorem startSite (h : Frame X) : site X 1 (active X).pivot=X.length := by
  rw [h.siteEq 1 (Nat.le_of_lt h.room),h.new (Nat.le_refl _),Nat.sub_self,Nat.add_zero]
  exact pinFixed (Nat.le_refl _)

theorem siteOld (h : Frame X) (lo : v<(active X).minPt) (i : Nat) :
    site X i v=v := by
  have := h.room;have := h.ctrl.minimum
  rw [h.siteEq _ (by omega),h.steady lo,pinFixed (by omega)]

theorem siteMid (h : Frame X) (lo : (active X).minPt≤v) (hi : v<(active X).pivot)
    (mv : v∈(active X).pts) (i : Nat) :
    site X (i+1) v=site X i (shiftPt X v) := by
  have kg : shiftPt X v<X.length := (h.ctrl.mapLow mv lo hi).2.2.1
  rw [h.siteEq _ (Nat.le_of_lt (Nat.lt_trans hi h.room)),h.middle lo hi mv,h.siteEq _ (Nat.le_of_lt kg)]

theorem siteOrder (h : Frame X) (lo : (active X).pivot≤u) (lt : u<v) (i : Nat) :
    site X (i+1) u<site X (i+1) v := by
  apply h.rising
  rw [h.new lo,h.new (v:=v) (by omega)];omega

theorem highSite (h : Frame X) (lo : (active X).pivot≤v) (i : Nat) :
    X.length≤send X (i+1) v := by
  rw [h.new lo]
  have := h.ready.longer h.ctrl i;omega

theorem topSite (h : Frame X) (i : Nat) :
    (expand X i).length+1=pin X (copies X i).length := by
  rw [h.read]
  exact h.before (by have := h.ready.longer h.ctrl i;omega)

theorem siteBound (h : Frame X) (lo : (active X).pivot≤v) (hi : v<X.length) (i : Nat) :
    site X (i+1) v≤(expand X (i+1)).length := by
  rw [h.siteEq _ (Nat.le_of_lt hi)]
  have := h.rising (h.through lo hi (i+1))
  have := h.topSite (i+1);omega

theorem rawMap (h : Frame X) (lo : (active X).pivot≤v) (hi : v<X.length) (i : Nat) :
    Mapped (send X i) (line X v) (bareRow X (send X i v)) := by
  rw [h.bare (Nat.lt_of_lt_of_le (h.each i).pos (h.bounds lo (Nat.le_of_lt hi) i).1) (h.through lo hi i)]
  exact h.mapped lo (Nat.le_of_lt hi) i

theorem raised (h : Frame X) (lo : (active X).pivot≤v) (hi : v<X.length) (i : Nat) :
    Mapped (site X (i+1)) (line X v) (shifted X (send X (i+1) v)) :=
  (h.rawMap lo hi (i+1)).comp (g:=pin X) ⟨rfl,rfl⟩

theorem raisedShape (h : Frame X) (lo : 0<v) : Shape (shifted X v) (pin X v) := by
  have s := h.bareShape lo
  have f : Mapped (pin X) (bareRow X v) (shifted X v) := ⟨rfl,rfl⟩
  constructor
  · rw [f.pts]
    exact List.pairwise_map.mpr (s.inc.imp (fun e => h.rising e))
  · rw [f.pts,List.getLast?_map,s.last];rfl
  · exact s.pos
  · rw [f.len,f.per];exact s.len
  rw [f.count,f.per];exact s.kind

theorem cover (h : Frame X) (lo : X.length≤v) :
    ∃ i w, (active X).pivot≤w ∧ w<X.length ∧ send X (i+1) w=v := by
  suffices ∀ j, v<(copies X j).length →
      ∃ i w, (active X).pivot≤w ∧ w<X.length ∧ send X (i+1) w=v from
    this (v+1) (by have := h.ready.longer h.ctrl (v+1);omega)
  intro j
  induction j with
  | zero => rw [copies];omega
  | succ i ih =>
    intro hi
    by_cases early : v<(copies X i).length
    · exact ih early
    rw [copies,(h.each i).ready.size,h.width] at hi
    have a := h.room
    let w := (active X).pivot+(v-(copies X i).length)
    have l : (active X).pivot≤w := Nat.le_add_right _ _
    refine ⟨i,w,l,by unfold w;omega,?_⟩
    rw [h.new l];unfold w;omega

end Frame

structure RawStars (X : Diagram) (v : Nat) : Prop where
  distinct : (bareRow X v).marks.Nodup
  window : ∀ b ∈ (bareRow X v).marks, Interior (bareRow X v) b
  target : ∀ b ∈ (bareRow X v).marks, ∃ t, Strand (bareRow X) ((bareRow X v).paired b) t b ∧
    (t<X.length ∨
     (X.length≤t ∧ (bareRow X t).center=(bareRow X v).afterPaired b ∧ 1<(bareRow X t).period))

theorem Bare.rawStars (h : Bare X X.length) (lo : X.length≤v) : RawStars X v := by
  obtain ⟨i,w,l,g,rfl⟩ := h.cover lo
  have pos := h.ne
  have le := h.through l g (i+1)
  have old := (h.all (i+1)).ink _ (h.bounds l (Nat.le_of_lt g) (i+1)).1 (Nat.le_of_lt le)
  have e := h.bare (by omega : 0<send X (i+1) w) le
  refine ⟨by rw [e];exact old.distinct,by rw [e];exact old.window,?_⟩
  intro b mb
  rw [e] at mb ⊢
  obtain ⟨t,walk,p⟩ := old.target b mb
  have gg := walk.ends
  have small := ((old.window _ mb).data ((h.each (i+1)).rows _ (by omega) (by omega))).2.1
  refine ⟨t,walk.move (fun z zl zh => h.bare (by omega) (by omega)),?_⟩
  rcases p with a|⟨a,b,c⟩
  · exact .inl a.2
  rw [copies,(h.each i).ready.nextPivot (h.each i).ctrl] at a
  rw [h.bare (i:=i+1) (by omega) (by omega)]
  exact .inr ⟨by have := h.ready.longer h.ctrl i;omega,b,c⟩

end IBLP

/-! ## Journal -/
/-! Row addresses, family entries and book lookups for the literal scan. -/
namespace IBLP

variable {X : Diagram} {k i j v u w n m : Nat}

theorem stageNext (lo : X.length≤v) :
    stage X (v+1)=(stage X v).add (bareRow X v) := by
  rw [stage,show v+1-X.length=v-X.length+1 by omega,cursor,Nat.add_sub_of_le lo];rfl

theorem stagePrior (X : Diagram) (le : u≤v) :
    (stage X u).out <+: (stage X v).out ∧ (stage X u).book <+: (stage X v).book :=
  cursor.prior X (Nat.sub_le_sub_right le _)

theorem stageBook (X : Diagram) (v : Nat) : (stage X v).book.length=(stage X v).out.length :=
  cursor.bookLength X _

theorem readsPrior {U V : Book} (h : U <+: V) (hi : i<U.length) :
    V[i]?=U[i]? := by
  obtain ⟨q,rfl⟩ := h
  rw [List.getElem?_append_left hi]

namespace Frame

theorem prepEq (h : Frame X) (lo : X.length≤v) (stars : RawStars X v) :
    (stage X v).prep (bareRow X v)=enhanced X v := by
  have sh := h.bareShape (Nat.lt_of_lt_of_le h.ne lo)
  have a : ∀ w ∈ (bareRow X v).pts, (stage X v).addr w=pin X w := by
    intro w g
    have := sh.bounded g
    exact h.finalAddr (by omega)
  have b : ∀ w ∈ (bareRow X v).marks, (stage X v).addr w=pin X w :=
    fun w g => a _ ((stars.window _ g).data sh).1
  simp only [Editor.prep,enhanced,shifted,pushLine,List.map_congr_left a,List.map_congr_left b]

theorem fillEq (h : Frame X) (lo : X.length≤v) (stars : RawStars X v) :
    (stage X v).fill (bareRow X v)=ins X v := by
  rw [Editor.fill,h.prepEq lo stars];rfl

theorem itemEq (h : Frame X) (lo : X.length≤v) (stars : RawStars X v) :
    (stage X v).item (bareRow X v)=packet X v := by
  rw [Editor.item,h.prepEq lo stars,h.fillEq lo stars,h.before lo];rfl

theorem nextRows (h : Frame X) (lo : X.length≤v) (stars : RawStars X v) :
    (stage X (v+1)).out=(stage X v).out++packet X v := by
  rw [stageNext lo,←h.itemEq lo stars];rfl

theorem successor (h : Frame X) (lo : X.length≤v) (stars : RawStars X v) :
    pin X (v+1)=pin X v+(ins X v).length+1 := by
  rw [←h.before (Nat.le_succ_of_le lo),stageNext lo,Editor.addLength,h.fillEq lo stars,
      ←h.before lo];omega

theorem itemLen (h : Frame X) (lo : X.length≤v) (stars : RawStars X v) :
    (packet X v).length=(ins X v).length+1 := by
  rw [←h.itemEq lo stars,Editor.size,h.fillEq lo stars]

theorem readRow (h : Frame X) (lo : X.length≤v) (stars : RawStars X v) (le : i≤(ins X v).length) :
    stream X (pin X v+i)=(packet X v)[i]?.getD default := by
  have a := h.before lo
  have b := h.before (v:=v+1) (Nat.le_succ_of_le lo)
  have c := h.successor lo stars
  rw [h.streamHere (v:=v+1) (by omega) (by omega),h.nextRows lo stars,←a]
  exact lineApp _ _ rfl _

theorem oneBook (h : Frame X) (lo : X.length≤u) (stars : RawStars X u) (lt : u<v) :
    (stage X v).book[pin X u-1]?=some (ins X u) := by
  have a := h.before lo
  have b := h.before (v:=u+1) (Nat.le_succ_of_le lo)
  have c := h.successor lo stars
  rw [readsPrior (stagePrior X (u:=u+1) lt).2 (by rw [stageBook];omega),stageNext lo]
  change ((stage X u).book++((stage X u).fill _ :: _))[_]?=_
  rw [h.fillEq lo stars,List.getElem?_append_right (by rw [stageBook];omega),stageBook,
      show pin X u-1-(stage X u).out.length=0 by omega];rfl

theorem oldBook (_h : Frame X) (lo : 0<u) (hi : u<X.length) (v : Nat) :
    (stage X v).book[pin X u-1]?=some [] := by
  have e : List.replicate (X.length-1) ([] : List Nat) <+: (stage X v).book :=
    (cursor.prior X (Nat.zero_le (v-X.length))).2
  rw [pinFixed (Nat.le_of_lt hi),readsPrior e (by rw [List.length_replicate];omega),
      List.getElem?_eq_getElem (by rw [List.length_replicate];omega),List.getElem_replicate]

theorem oldPivot (h : Frame X) (lo : 0<u) (hi : u<X.length) :
    (stream X (pin X u)).pivot=pin X (bareRow X u).pivot := by
  have z : bareRow X u=line X u := h.bare (i:=0) lo hi
  rw [z,pinFixed (Nat.le_of_lt hi),oldRow _ lo hi,
      pinFixed (Nat.le_trans (Nat.le_of_lt (h.rows _ lo (by omega)).pivotLt) (Nat.le_of_lt hi))]

end Frame

def reads (X : Diagram) (v b : Nat) :=
  record (stage X v).out (stage X v).book (shifted X v) b

theorem Bare.lookup (h : Bare X X.length) (lo : X.length≤v)
    (earlier : ∀ t, X.length≤t → t<v → (stream X (pin X t)).pivot=pin X (bareRow X t).pivot)
    (mb : u∈(bareRow X v).marks) :
    reads X v (pin X u)=[] ∨ ∃ t, X.length≤t ∧ t<v ∧
      (shifted X t).pivot=(shifted X v).paired (pin X u) ∧
      (shifted X t).center=(shifted X v).afterPaired (pin X u) ∧
      1<(shifted X t).period ∧ reads X v (pin X u)=ins X t := by
  have r := h.rawStars lo
  have pos := Nat.lt_of_lt_of_le h.ne lo
  have s := h.bareShape pos
  have w := r.window u mb
  have e := (w.data s).2.1
  obtain ⟨t,path,choices⟩ := r.target u mb
  have b := path.ends
  have map (v : Nat) : Mapped (pin X) (bareRow X v) (shifted X v) := ⟨rfl,rfl⟩
  obtain ⟨_,a,c⟩ := (map _).star s (h.raisedShape pos) w
  have lifted : Strand (line (stage X v).out) ((shifted X v).paired (pin X u)) (pin X t) (pin X u) := by
    rw [a]
    apply path.lift
    intro z zl zh
    have ps : 0<z := by omega
    refine ⟨h.rising (h.bareShape ps).pivotLt,?_⟩
    rw [←h.streamHere (h.positive ps) (h.proper lo (by omega))]
    rcases Nat.lt_or_ge z X.length with f|f
    · exact h.oldPivot ps f
    exact earlier _ f (by omega)
  have x : reads X v (pin X u)=(stage X v).book[pin X t-1]?.getD [] := by
    rw [reads,record,trace,lifted.chaseLast (Nat.le_refl _),Option.getD_some]
  rcases choices with g|⟨l,y,large⟩
  · left;rw [x,h.oldBook (by omega) g];rfl
  have st := h.bareShape (v:=t) (by omega)
  right
  refine ⟨t,l,by omega,?_,?_,large,?_⟩
  · rw [(map t).pivot st,b.2.2,a]
  · rw [(map t).center st,y,c]
  rw [x,h.oneBook l (h.rawStars l) (by omega)];rfl

end IBLP

/-! ## Bands -/
/-! The frozen list of stars yields pairs of lists of the same length.
    A band consists of the original points and the insertions after each.
    These lemmas are independent of the copy and the scan. -/
namespace IBLP

abbrev Slots := Nat → List Nat

def band (A : Nat → Nat) (g : Slots) (n : Nat) :=
  (List.range n).flatMap (fun i => A i :: g i)
def followers (A : Nat → Nat) (g : Slots) : Slots := fun i => List.range' (A i+1) (g i).length

variable {A F : Nat → Nat} {g f : Slots} {i j n m v x y : Nat} {l l' p q : List Nat}

theorem bandSucc (A : Nat → Nat) (g : Slots) (n : Nat) :
    band A g (n+1)=band A g n ++ A n :: g n := by simp [band,List.range_succ]

theorem bandMem : x∈band A g n ↔ ∃ i, i<n ∧ (x=A i ∨ x∈g i) := by
  simp [band]

theorem bandLength (A : Nat → Nat) (g : Slots) (n : Nat) : n≤(band A g n).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bandSucc,List.length_append,List.length_cons];omega

theorem bandPaired (A F : Nat → Nat) (g : Slots) (n : Nat) :
    Pads id ((List.range n).map A) ((List.range n).map F)
      (band A g n) (band F (followers F g) n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_append,bandSucc,bandSucc]
    exact ih.append (Pads.one id (A n) (F n) (g n))

theorem bandEqual (A F : Nat → Nat) (g : Slots) (n : Nat) :
    (band A g n).length=(band F (followers F g) n).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bandSucc,bandSucc,List.length_append,List.length_append,ih]
    simp [followers]

structure Bands (A : Nat → Nat) (g : Slots) (n : Nat) : Prop where
  inc : ∀ i j, i<j → j<n → A i<A j
  slots : ∀ i, i<n → (g i).Pairwise (·<·)
  strict : ∀ i, i<n → ∀ x∈g i, A i<x ∧ i+1<n ∧ x<A (i+1)

namespace Bands

theorem small (h : Bands A g n) (lt : i<j) (hi : j<n)
    (a : x=A i ∨ x∈g i) : x<A j := by
  rcases a with rfl|a
  · exact h.inc _ _ lt hi
  have b := h.strict _ (by omega) _ a
  rcases Nat.eq_or_lt_of_le lt with e|e
  · rw [←e];exact b.2.2
  exact Nat.lt_trans b.2.2 (h.inc _ _ e hi)

theorem sorted (h : Bands A g n) : (band A g n).Pairwise (·<·) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i mi
    have l := List.mem_range.mp mi
    exact List.pairwise_cons.mpr ⟨fun x a => (h.strict i l x a).1,h.slots _ l⟩
  apply List.pairwise_lt_range.imp_of_mem
  intro i j _ mj lt x ax y ay
  have l := List.mem_range.mp mj
  have v := h.small lt l (List.mem_cons.mp ax)
  rcases List.mem_cons.mp ay with rfl|a
  · exact v
  exact Nat.lt_trans v (h.strict _ l _ a).1

theorem member (h : Bands A g n) (a : x∈band A g n) : A 0≤x ∧ x≤A (n-1) := by
  obtain ⟨i,le,u⟩ := bandMem.mp a
  constructor
  · have l : A 0≤A i := by
      rcases Nat.eq_or_lt_of_le (Nat.zero_le i) with e|lt
      · rw [e];exact Nat.le_refl _
      exact Nat.le_of_lt (h.inc _ _ lt le)
    rcases u with eq|g
    · omega
    exact Nat.le_trans l (Nat.le_of_lt (h.strict i le x g).1)
  by_cases e : i=n-1
  · rcases u with eq|g
    · rw [←e,eq];exact Nat.le_refl _
    have := h.strict i le x g;omega
  exact Nat.le_of_lt (h.small (by omega) (by omega) u)

theorem lastEmpty (h : Bands A g n) (pos : 0<n) : g (n-1)=[] := by
  apply Classical.byContradiction
  intro e
  obtain ⟨x,mx⟩ := List.exists_mem_of_ne_nil _ e
  have := h.strict (n-1) (by omega) x mx;omega

theorem endEq (h : Bands A g n) (pos : 0<n) :
    band A g n=band A g (n-1)++[A (n-1)] := by
  have e := bandSucc A g (n-1)
  rw [Nat.sub_add_cancel pos,h.lastEmpty pos] at e
  exact e

theorem final (h : Bands A g n) (pos : 0<n) : (band A g n).getLast?=some (A (n-1)) := by
  rw [h.endEq pos];simp

theorem start (h : Bands A g n) (pos : 0<n) : (band A g n)[0]?=some (A 0) := by
  have e : A 0∈band A g n := bandMem.mpr ⟨0,pos,.inl rfl⟩
  generalize eq : band A g n=l at e ⊢
  cases l with
  | nil => contradiction
  | cons a l =>
    have s := h.sorted
    rw [eq] at s
    have lo := (h.member (x:=a) (by rw [eq];simp)).1
    rcases List.mem_cons.mp e with e|m
    · subst a;rfl
    have := (List.pairwise_cons.mp s).1 _ m;omega

end Bands
end IBLP

/-! ## Tapes -/
/-! Generic calculations on the two portions of a complex row.
    'stub' is the single unpaired center of a short row, or empty. -/
namespace IBLP

namespace Line
def dst (r : Line) (i : Nat) := r.atN (r.period+i)
def lefts (r : Line) := r.pts.take r.count
def rights (r : Line) := r.pts.drop r.period
def stub (r : Line) := if r.count=r.period then [] else [r.center]
end Line

variable {r s : Line} {x y i j n v t : Nat} {f : Slots} {A : Nat → Nat}
         {a b c l : List Nat}

theorem Shape.leftEq (h : Shape r n) : r.lefts=(List.range r.count).map r.atN := by
  have := h.within
  unfold Line.lefts
  apply List.ext_getElem
  · simp [Nat.min_eq_left (show r.count≤r.pts.length by omega)]
  intro i hi he
  rw [List.length_map,List.length_range] at he
  rw [List.getElem_take,List.getElem_map,List.getElem_range,r.idx (by omega)]

theorem Shape.rightEq (_h : Shape r n) : r.rights=(List.range r.count).map r.dst := by
  unfold Line.rights
  apply List.ext_getElem
  · simp [Line.count]
  intro i hi he
  rw [List.length_drop] at hi
  rw [List.getElem_drop,List.getElem_map,List.getElem_range,Line.dst,r.idx (by omega)]

theorem Shape.dstEnd (s : Shape r n) : r.dst (r.count-1)=n := by
  rw [Line.dst,show r.period+(r.count-1)=r.pts.length-1 by
    have := s.sum;have := s.posCount;omega,s.final]

theorem Shape.dstFather (s : Shape r n) (large : 2≤r.count) :
    r.dst (r.count-2)=r.father := by
  rw [Line.dst,show r.period+(r.count-2)=r.pts.length-2 by have := s.sum;omega];rfl

theorem Shape.dstMem (s : Shape r n) (h : i<r.count) : r.dst i∈r.pts :=
  r.idxMem (by have := s.sum;omega)

theorem Shape.dstStrict (s : Shape r n) (h : i<j) (hi : j<r.count) : r.dst i<r.dst j :=
  s.strictly (Nat.add_lt_add_left h _) (by have := s.sum;omega)

theorem Shape.dstOld (s : Shape r n) (hi : i+1<r.count) : r.dst i<n :=
  s.beforeEnd (by have := s.sum;omega)

theorem Shape.pivotCenter (s : Shape r n) : r.pivot<r.center :=
  s.strictly (by have := s.posCount;omega) s.within

theorem Shape.splitPoints (s : Shape r n) (large : 1<r.period) :
    r.pts=r.lefts++r.stub++r.rights := by
  have k := s.kind
  unfold Line.lefts Line.stub Line.rights
  split
  · rename_i eq
    rw [eq,List.append_nil,List.take_append_drop]
  rename_i no
  have e : r.period=r.count+1 := by omega
  rw [e,Line.center,r.idx s.within,←List.take_succ_eq_append_getElem s.within,
    List.take_append_drop]

theorem splitAtList (v : a.length=i) :
    (a++b)[i]?=b[0]? := by subst i;rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]

theorem splitFinal (a : List Nat) (x i : Nat) (e : a.length=i) :
    (a++[x])[i]?=some x := by rw [splitAtList e];rfl

theorem getLastHead (h : a.getLast?=some x) :
    ∃ l, a=l++[x] := by
  have ne : a≠[] := by rintro rfl;contradiction
  rw [List.getLast?_eq_some_getLast ne] at h
  refine ⟨a.dropLast,?_⟩
  rw [←Option.some.inj h,List.dropLast_concat_getLast ne]

theorem fullLength (h : a.getLast?=some x) : 0<a.length := by
  obtain ⟨l,rfl⟩ := getLastHead h;simp

theorem Shape.leftLen (s : Shape r n) : r.lefts.length=r.count := by simp [s.leftEq]

theorem Shape.rightLen (s : Shape r n) : r.rights.length=r.count := by simp [s.rightEq]

theorem Shape.leftLast (s : Shape r n) : r.lefts.getLast?=some r.pivot := by
  rw [List.getLast?_eq_getElem?,s.leftLen,Line.lefts,List.getElem?_take,if_pos (by have := s.posCount;omega),
      List.getElem?_eq_getElem (by have := s.within;omega),Line.pivot,r.idx (by have := s.within;omega)]

theorem Shape.rightLast (s : Shape r n) : r.rights.getLast?=some n := by
  rw [Line.rights,List.getLast?_drop,if_neg (Nat.not_le_of_gt s.len),s.last]

theorem Shape.rightHead (s : Shape r n) : r.rights[0]?=some (r.dst 0) := by
  rw [Line.rights,List.getElem?_drop,List.getElem?_eq_getElem (by have := s.len;omega),
      Line.dst,r.idx (by have := s.len;omega)]

theorem Shape.partsOf (s : Shape r n) (large : 1<r.period) (u : x∈r.stub) :
    x=r.center ∧ r.count+1=r.period := by
  have k := s.kind
  unfold Line.stub at u
  split at u
  · contradiction
  exact ⟨List.mem_singleton.mp u,by omega⟩

theorem Shape.rightKey (s : Shape r n) (large : 1<r.period) :
    r.pivot<r.dst 0 ∧ r.center≤r.dst 0 := by
  have := s.kind
  have e : r.center≤r.dst 0 := s.mono (by omega) (by have := s.len;omega)
  exact ⟨Nat.lt_of_lt_of_le s.pivotCenter e,e⟩

theorem Shape.stubLen (s : Shape r n) (large : 1<r.period) :
    r.count + r.stub.length = r.period := by
  have := s.kind
  unfold Line.stub
  split <;> simp only [List.length_nil,List.length_cons] <;> omega

end IBLP

/-! ## Frozen -/
/-! The numerical effect of compTo. Its input stars are read once.
    We allow an arbitrary table of records. -/
namespace IBLP

def rightRec (f : Slots) (b : Nat) := List.range' (b+1) (f b).length
def unionPts (r : Line) (f : Slots) :=
  r.pts++r.marks.flatMap f++r.marks.flatMap (rightRec f)
def slots (r : Line) (f : Slots) (i : Nat) :=
  if r.dst i∈r.marks then f (r.dst i) else []

structure Frozen (r s : Line) (f : Slots) : Prop where
  pts : s.pts.Perm (unionPts r f)
  per : s.period=r.period+(r.marks.flatMap f).length
  sorted : ∀ l, (unionPts r f).Perm l → l.Pairwise (·<·) → s.pts=l

variable {X : Diagram} {r s : Line} {x y i j n v t : Nat} {f : Slots} {A : Nat → Nat}
         {a b c l : List Nat} {book : Book}

theorem freeze (s : Shape r n) (X : Diagram) (book : Book) :
    Frozen r (markCompletion X book r) (record X book r) := by
  unfold markCompletion
  split
  · rename_i e
    have m := List.isEmpty_iff.mp e
    constructor
    · simp [unionPts,m]
    · simp [m]
    intro l p k
    simp only [unionPts,m,List.flatMap_nil,List.append_nil] at p
    exact (sortedSelf s.inc).symm.trans (orderedUnique p k)
  exact ⟨List.mergeSort_perm _ _,rfl,fun _ p l => orderedUnique p l⟩

theorem rightLength (f : Slots) (l : List Nat) :
    (l.flatMap (rightRec f)).length=(l.flatMap f).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,ih,rightRec,
      List.length_range']

theorem Frozen.count (d : Frozen r s f) (h : Shape r n) :
    s.count=r.count+(r.marks.flatMap f).length := by
  have a := d.pts.length_eq
  rw [unionPts,List.length_append,List.length_append,rightLength] at a
  rw [Line.count,d.per];have := h.sum;omega

theorem Frozen.shape (d : Frozen r s f) (h : Shape r n) (large : 1<r.period)
    (l : s.pts.Pairwise (·<·)) (last : s.pts.getLast?=some n) : Shape s n := by
  have a := d.pts.length_eq
  rw [unionPts,List.length_append,List.length_append,rightLength] at a
  have b := d.per
  have c := d.count h
  have := h.kind;have := h.posCount;have := h.sum
  exact ⟨l,last,by omega,by omega,by omega⟩

theorem Frozen.stub (d : Frozen r s f) (h : Shape r n) (c : r.center=s.center) :
    s.stub=r.stub := by
  simp [Line.stub,d.count h,d.per,c]

theorem Frozen.separate (d : Frozen r s f) (nd : s.pts.Nodup)
    (mb : y∈r.marks) (mx : x∈r.pts) : ¬x∈rightRec f y := by
  have z := d.pts.nodup nd
  rw [unionPts,List.nodup_iff_pairwise_ne,List.pairwise_append] at z
  intro e
  exact z.2.2 x (List.mem_append_left _ mx) x (List.mem_flatMap.mpr ⟨y,mb,e⟩) rfl

theorem Frozen.rightBands (d : Frozen r s f) (h : Shape r n) (nd : s.pts.Nodup)
    (window : ∀ b∈r.marks, Interior r b) :
    Bands r.dst (followers r.dst (slots r f)) r.count := by
  refine ⟨fun _ _ l a => h.dstStrict l a,fun _ _ => List.pairwise_lt_range' 1,?_⟩
  intro i hi x mx
  rw [followers,slots] at mx
  split at mx
  · rename_i m
    obtain ⟨k,_,lt,e⟩ := window _ m
    have eq : k=i := by
      rcases Nat.lt_trichotomy k i with a|a|a
      · exact False.elim (Nat.ne_of_lt (h.dstStrict a hi) e)
      · exact a
      exact False.elim (Nat.ne_of_gt (h.dstStrict a (by omega)) e)
    subst k
    have no := d.separate nd m (h.dstMem lt)
    rw [rightRec,List.mem_range'_1] at no
    rw [List.mem_range'_1] at mx
    have a := h.dstStrict (j:=i+1) (Nat.lt_succ_self i) lt
    unfold Line.dst at no mx a ⊢
    exact ⟨by omega,lt,by omega⟩
  simp at mx

theorem slotsEmpty (h : Shape r n) (window : ∀ b∈r.marks, Interior r b) :
    slots r f 0=[] := by
  unfold slots
  split
  · rename_i m
    have l := ((window _ m).data h).2.2.2.2.2.2.1
    rw [Line.dst,Nat.add_zero] at l;omega
  rfl

theorem slotsMem (h : Shape r n) (window : ∀ b∈r.marks, Interior r b) :
    x∈band r.atN (slots r f) r.count ↔ x∈r.lefts++r.marks.flatMap f := by
  rw [bandMem,h.leftEq,List.mem_append,List.mem_map,List.mem_flatMap]
  constructor
  · rintro ⟨i,hi,e|a⟩
    · exact .inl ⟨i,List.mem_range.mpr hi,e.symm⟩
    rw [slots] at a
    split at a
    · rename_i m;exact .inr ⟨_,m,a⟩
    contradiction
  rintro (⟨i,hi,rfl⟩|⟨b,m,g⟩)
  · exact ⟨i,List.mem_range.mp hi,.inl rfl⟩
  obtain ⟨i,_,hi,rfl⟩ := window _ m
  refine ⟨i,by omega,.inr ?_⟩
  change r.dst i ∈ r.marks at m
  rw [slots,if_pos m];exact g

theorem followMem (h : Shape r n) (window : ∀ b∈r.marks, Interior r b) :
    x∈band r.dst (followers r.dst (slots r f)) r.count ↔
      x∈r.rights++r.marks.flatMap (rightRec f) := by
  rw [bandMem,h.rightEq,List.mem_append,List.mem_map,List.mem_flatMap]
  constructor
  · rintro ⟨i,hi,e|a⟩
    · exact .inl ⟨i,List.mem_range.mpr hi,e.symm⟩
    rw [followers,slots] at a
    split at a
    · rename_i m;exact .inr ⟨_,m,a⟩
    simp at a
  rintro (⟨i,hi,rfl⟩|⟨b,m,g⟩)
  · exact ⟨i,List.mem_range.mp hi,.inl rfl⟩
  obtain ⟨i,_,hi,rfl⟩ := window _ m
  refine ⟨i,by omega,.inr ?_⟩
  change r.dst i ∈ r.marks at m
  rw [followers,slots,if_pos m];exact g

def lhsBand (r : Line) (f : Slots) := band r.atN (slots r f) r.count
def rhsBand (r : Line) (f : Slots) := band r.dst (followers r.dst (slots r f)) r.count

theorem joinBands (h : Shape r n) (large : 1<r.period)
    (a : Bands r.atN (slots r f) r.count)
    (b : Bands r.dst (followers r.dst (slots r f)) r.count) :
    (lhsBand r f++r.stub++rhsBand r f).Pairwise (·<·) := by
  have L : ∀ x∈lhsBand r f, x≤r.pivot := fun _ mem => (a.member mem).2
  have R : ∀ y∈rhsBand r f, r.dst 0≤y := fun _ mem => (b.member mem).1
  have M : r.stub.Pairwise (·<·) := by unfold Line.stub;split <;> simp
  rw [List.pairwise_append,List.pairwise_append]
  refine ⟨⟨a.sorted,M,?_⟩,b.sorted,?_⟩
  · intro x mx y my
    rw [(h.partsOf large my).1]
    exact Nat.lt_of_le_of_lt (L _ mx) h.pivotCenter
  intro x mx y my
  apply Nat.lt_of_lt_of_le _ (R y my)
  rcases List.mem_append.mp mx with e|e
  · exact Nat.lt_of_le_of_lt (L _ e) (h.rightKey large).1
  obtain ⟨rfl,p⟩ := h.partsOf large e
  exact h.strictly (by omega) (by have := h.len;omega)

theorem Frozen.formula (d : Frozen r s f) (h : Shape r n) (large : 1<r.period)
    (window : ∀ b∈r.marks, Interior r b) (nd : s.pts.Nodup)
    (a : Bands r.atN (slots r f) r.count) :
    s.pts=lhsBand r f++r.stub++rhsBand r f := by
  have b := d.rightBands h nd window
  have sorted := joinBands h large a b
  apply d.sorted _ _ sorted
  rw [List.perm_ext_iff_of_nodup (d.pts.nodup nd) (sorted.imp (fun p => Nat.ne_of_lt p))]
  intro x
  unfold unionPts lhsBand rhsBand
  rw [h.splitPoints large]
  simp only [List.mem_append,slotsMem h window,followMem h window]
  grind only

end IBLP

/-! ## AlignedBands -/
/-! Coordinates of an enhanced row, before native completion. -/
namespace IBLP
variable {r s : Line} {x y i j n v t : Nat} {f g : Slots} {A : Nat → Nat}
         {a b c l : List Nat}

theorem Shape.rightAt (h : Shape r n) (hi : i<r.count) : r.rights[i]?=some (r.dst i) := by
  rw [h.rightEq,List.getElem?_map,List.getElem?_range hi];rfl

theorem Shape.leftAt (h : Shape r n) (hi : i<r.count) : r.lefts[i]?=some (r.atN i) := by
  rw [h.leftEq,List.getElem?_map,List.getElem?_range hi];rfl

theorem Shape.rightNear (h : Shape r n) (v : 2≤r.count) :
    r.rights[r.rights.length-2]?=some r.father := by
  rw [h.rightLen,h.rightAt (by omega),h.dstFather v]

theorem Shape.beforeLast (h : Shape r n) (e : r.rights=l++[x,y]) : r.father=x := by
  have a := h.rightLen
  rw [e,List.length_append] at a
  have b : 2≤r.count := by simp at a;omega
  have z := h.rightNear b
  rw [e,List.length_append,show l.length+[x,y].length-2=l.length by simp,splitAtList rfl] at z
  exact (Option.some.inj z).symm

theorem bandHead₂ (s : 2≤n) (no : g 0=[]) : (band A g n)[1]?=some (A 1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le s
  simp only [band,List.range_add,List.flatMap_append]
  change ((A 0::g 0)++((A 1::g 1)++[])++_)[1]?=_
  rw [no];rfl

structure AlignedBands (r s : Line) (g : Slots) (n : Nat) : Prop where
  old : Shape r n
  large : 1<r.period
  size : 2≤r.count
  sh : Shape s n
  largeOut : 1<s.period
  count : r.count≤s.count
  same : (s.count=s.period ↔ r.count=r.period)
  left : s.lefts=band r.atN g r.count
  right : s.rights=band r.dst (followers r.dst g) r.count
  source : Bands r.atN g r.count
  image : Bands r.dst (followers r.dst g) r.count
  initial : g 0=[]
  fringe : s.stub=r.stub

theorem Frozen.bands (d : Frozen r s f) (h : Shape r n) (large : 1<r.period) (sz : 2≤r.count)
    (window : ∀ b∈r.marks, Interior r b) (nd : s.pts.Nodup)
    (a : Bands r.atN (slots r f) r.count) :
    AlignedBands r s (slots r f) n := by
  have b := d.rightBands h nd window
  have e := d.formula h large window nd a
  have last : s.pts.getLast?=some n := by
    rw [e,List.getLast?_append,rhsBand,b.final h.posCount,h.dstEnd];rfl
  have out := d.shape h large (e.symm ▸ joinBands h large a b) last
  have count := d.count h
  have per := d.per
  have eq : (lhsBand r f).length=(rhsBand r f).length := bandEqual _ _ _ _
  have len := out.sum
  have stub := h.stubLen large
  rw [e,List.length_append,List.length_append] at len
  have l : (lhsBand r f).length=s.count := by omega
  have k : (lhsBand r f++r.stub).length=s.period := by rw [List.length_append];omega
  have left : s.lefts=lhsBand r f := by
    rw [Line.lefts,e,List.append_assoc,←l,List.take_left]
  have right : s.rights=rhsBand r f := by
    rw [Line.rights,e,←k,List.drop_left]
  refine ⟨h,large,sz,out,by omega,by omega,by omega,left,right,a,b,slotsEmpty h window,?_⟩
  have c : s.center=r.center := by
    rw [Line.center,Line.atN,e,List.append_assoc,splitAtList l]
    by_cases q : r.count=r.period
    · rw [Line.stub,if_pos q,List.nil_append,rhsBand,b.start h.posCount]
      simp [Line.dst,Line.center,q]
    rw [Line.stub,if_neg q];rfl
  exact d.stub h c.symm

namespace AlignedBands

theorem pivot (h : AlignedBands r s g n) : s.pivot=r.pivot := by
  have e := h.sh.leftLast
  rw [h.left,h.source.final h.old.posCount] at e
  exact (Option.some.inj e).symm

theorem minPt (h : AlignedBands r s g n) : s.minPt=r.minPt := by
  have e := h.sh.leftAt h.sh.posCount
  rw [h.left,h.source.start h.old.posCount] at e
  exact (Option.some.inj e).symm

theorem head (h : AlignedBands r s g n) : s.dst 0=r.dst 0 := by
  have e := h.sh.rightHead
  rw [h.right,h.image.start h.old.posCount] at e
  exact (Option.some.inj e).symm

theorem second (h : AlignedBands r s g n) : s.dst 1=r.dst 1 := by
  have n := h.count;have := h.size
  have e := h.sh.rightAt (i:=1) (by omega)
  rw [h.right,bandHead₂ h.size (by rw [followers,h.initial];rfl)] at e
  exact (Option.some.inj e).symm

theorem center (h : AlignedBands r s g n) : s.center=r.center := by
  by_cases eq : r.count=r.period
  · have a := h.head
    simpa only [Line.dst,Line.center,h.same.mpr eq,eq,Nat.add_zero] using a
  have a := h.fringe
  rw [Line.stub,if_neg (mt h.same.mp eq),Line.stub,if_neg eq] at a
  exact List.singleton_inj.mp a

theorem pad (h : AlignedBands r s g n) :
    Pads id r.lefts r.rights s.lefts s.rights := by
  rw [h.left,h.right,h.old.leftEq,h.old.rightEq]
  exact bandPaired _ _ _ _

def beforePivot (r : Line) := r.atN (r.count-2)
def width (r : Line) (g : Slots) := (g (r.count-2)).length

theorem tail (h : AlignedBands r s g n) :
    s.lefts=band r.atN g (r.count-2)++
      (beforePivot r :: g (r.count-2))++[r.pivot] ∧
    s.rights=band r.dst (followers r.dst g) (r.count-2)++
      List.range' r.father (width r g+1)++[n] := by
  have z := h.size
  rw [h.left,h.right,h.source.endEq h.old.posCount,h.image.endEq h.old.posCount,
      show r.count-1=r.count-2+1 by omega,bandSucc,bandSucc]
  have a := h.old.dstEnd
  rw [show r.count-1=r.count-2+1 by omega] at a
  rw [a,followers,h.old.dstFather z,Line.pivot,show r.count-1=r.count-2+1 by omega]
  exact ⟨rfl,rfl⟩

theorem parent (h : AlignedBands r s g n) : s.father=r.father+width r g := by
  apply h.sh.beforeLast (l:=band r.dst (followers r.dst g) (r.count-2)++
      List.range' r.father (width r g)) (y:=n)
  rw [h.tail.2,List.range'_1_concat,List.append_assoc,List.append_assoc];simp

theorem tailMem (h : AlignedBands r s g n) (hi : i≤width r g) :
    r.father+i∈s.rights := by
  rw [h.tail.2]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_range'_1.mpr (by omega)))

theorem oldMem (h : AlignedBands r s g n) : r.pts ⊆ s.pts := by
  have sBig := h.largeOut
  rw [h.old.splitPoints h.large,h.sh.splitPoints sBig,h.left,h.right,h.fringe,
      h.old.leftEq,h.old.rightEq]
  intro x mx
  simp only [List.mem_append,List.mem_map,List.mem_range,bandMem] at *
  grind only

end AlignedBands
end IBLP

/-! ## Native -/
/-! Reconstruction of the literal compFrom family, including the case
    when it has no interior members. -/
namespace IBLP

def native (n : Nat) (r : Line) (T : List Nat) (i : Nat) :=
  (family n r T)[i]?.getD default

def follows (n i : Nat) := List.range' (n+1) i

variable {X : Diagram} {r z : Line} {n x k i j t v : Nat} {T u w a b c : List Nat}

theorem nativeEmpty (r : Line) (n : Nat) : native n r [] 0=r := rfl

theorem nativeAt (e : T≠[]) (hi : i≤T.length) :
    native n r T i=member n r T i := by
  rw [native,family,if_neg (by simpa using e),List.getElem?_map,List.getElem?_range (by omega)];rfl

theorem nativeTopNodup (a : (native n r T T.length).pts.Nodup) : r.pts.Nodup := by
  by_cases e : T=[]
  · subst T;exact a
  rw [nativeAt e (Nat.le_refl _),member] at a
  simp only [decide_true,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false] at a
  have b := (List.mergeSort_perm _ _).nodup a
  rw [List.nodup_iff_pairwise_ne,List.pairwise_append] at b
  exact (List.pairwise_append.mp b.1).1

theorem insideSorted (h : Rows X) (hi : v≤X.length) (x m : Nat) :
    (inside X x m v).Pairwise (·>·) := by
  induction m generalizing v with
  | zero => simp [inside]
  | succ m ih =>
    rw [inside]
    split
    · simp
    rename_i g
    have pos : 0<v := by
      by_cases z : v=0
      · subst v
        by_cases a : X=[]
        · subst X;exact False.elim (g (Nat.zero_le _))
        have le : 1≤X.length := by cases X <;> simp_all
        have low := (h 1 (Nat.le_refl _) le).left
        change (line X 0).father<1 at low
        omega
      omega
    have le := Nat.le_trans (Nat.le_of_lt (h _ pos hi).left) hi
    exact List.pairwise_cons.mpr ⟨fun z mr => (insideBounds h le _ _ mr).2,ih le⟩

structure InGap (r : Line) (T : List Nat) : Prop where
  sorted : T.Pairwise (·<·)
  bounds : ∀ x∈T, r.pivot<x ∧ x<r.center

theorem inGap (h : Rows X) (s : Shape r (X.length+1)) : InGap r (gap X r) := by
  refine ⟨?_,fun _ m => (gapBounds h s m).2⟩
  unfold gap
  split
  · simp
  rename_i bad
  have top := s.beforeEnd (j:=r.count) (by have := s.pos;have := s.sum;omega)
  exact List.pairwise_reverse.mpr (insideSorted h (Nat.le_of_lt_succ top) _ _)

theorem InGap.take (h : InGap r T) (i : Nat) : InGap r (T.take i) :=
  ⟨h.sorted.take,fun _ m => h.bounds _ (List.mem_of_mem_take m)⟩

theorem Shape.leftLe (s : Shape r n) (e : x∈r.lefts) : x≤r.pivot := by
  rw [s.leftEq] at e
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp e
  have := List.mem_range.mp hi
  exact s.mono (by omega) (by have := s.within;omega)

theorem Shape.rightGe (s : Shape r n) (e : x∈r.rights) : r.dst 0≤x := by
  rw [s.rightEq] at e
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp e
  have := List.mem_range.mp hi
  exact s.mono (by omega) (by have := s.sum;omega)

theorem appendCommuted (a b c : List Nat) : (a++b++c).Perm (a++c++b) := by
  rw [List.append_assoc,List.append_assoc]
  exact List.perm_append_comm.append_left a

theorem InGap.arrange (g : InGap r T) (s : Shape r n) (z : 1<r.period)
    (p : (r.lefts++a++r.rights).Pairwise (·<·)) (e : ∀ x∈a, x=r.center)
    (i : Nat) :
    ordered (r.lefts++a++r.rights++T++follows n i) =
      r.lefts++T++a++r.rights++follows n i := by
  apply orderedUnique
  · apply List.Perm.append_right
    rw [List.append_assoc r.lefts a,List.append_assoc (r.lefts++T)]
    exact appendCommuted _ _ _
  have b := s.beforeEnd (j:=r.count) (by have := s.sum;omega)
  change r.center<n at b
  have l : ∀ x∈r.lefts, x≤r.pivot := fun _ t => s.leftLe t
  have h := (s.rightKey z).2
  have k : ∀ x∈r.rights, r.dst 0≤x := fun _ t => s.rightGe t
  have p' : (a++r.rights).Pairwise (·<·) := by
    rw [List.append_assoc] at p
    exact (List.pairwise_append.mp p).2.1
  rw [List.pairwise_append]
  refine ⟨?_,List.pairwise_lt_range' 1,?_⟩
  · rw [List.append_assoc (r.lefts++T),List.pairwise_append,List.pairwise_append]
    refine ⟨⟨s.inc.take,g.sorted,fun x mx y my =>
      Nat.lt_of_le_of_lt (l _ mx) (g.bounds y my).1⟩,p',?_⟩
    intro x mx y my
    have low : x<r.center := by
      rcases List.mem_append.mp mx with m|m
      · exact Nat.lt_of_le_of_lt (l _ m) s.pivotCenter
      exact (g.bounds _ m).2
    rcases List.mem_append.mp my with m|m
    · rw [e _ m];exact low
    exact Nat.lt_of_lt_of_le low (Nat.le_trans h (k _ m))
  intro x mx y my
  have big := List.mem_range'_1.mp my
  simp only [List.mem_append] at mx
  rcases mx with ((m|m)|m)|m
  · have := l _ m;have := s.pivotLt;omega
  · have := g.bounds _ m;omega
  · have := e _ m;omega
  have := s.bounded (List.mem_of_mem_drop m)
  omega

def betweenPts (r : Line) (T : List Nat) (i : Nat) :=
  if h : i<T.length then [T[i]] else r.stub

theorem InGap.top (g : InGap r T) (s : Shape r n) (big : 1<r.period) :
    (native n r T T.length).period=r.period+T.length ∧
    (native n r T T.length).pts=r.lefts++T++r.stub++r.rights++follows n T.length := by
  by_cases e : T=[]
  · subst T
    exact ⟨rfl,by simpa [follows,nativeEmpty] using s.splitPoints big⟩
  have a := g.arrange s big (a:=r.stub) (by rw [←s.splitPoints big];exact s.inc)
    (fun _ m => (s.partsOf big m).1) T.length
  rw [nativeAt e (Nat.le_refl _),member]
  simp only [decide_true,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false,Bool.or_true,
    if_true,List.take_of_length_le (show T.length≤T.length+1 by omega)]
  rw [←s.splitPoints big] at a
  exact ⟨trivial,a⟩

theorem InGap.less (g : InGap r T) (s : Shape r n) (big : 1<r.period) (hi : i<T.length) :
    (native n r T i).period=r.count+i+1 ∧
    (native n r T i).pts=r.lefts++T.take i++[T[i]]++r.rights++follows n i := by
  have p : (r.lefts++[]++r.rights).Pairwise (·<·) := by
    have e := s.inc
    generalize hg : r.pts=q at e
    rw [s.splitPoints big] at hg
    subst q
    rw [List.append_nil,List.pairwise_append]
    rw [List.pairwise_append,List.pairwise_append] at e
    exact ⟨e.1.1,e.2.1,fun x mx => e.2.2 x (List.mem_append_left _ mx)⟩
  have a := (g.take (i+1)).arrange s big p (by simp) i
  simp only [List.append_nil,List.take_succ_eq_append_getElem hi,←List.append_assoc] at a
  rw [nativeAt (by intro h;rw [h] at hi;contradiction) (Nat.le_of_lt hi),member]
  have u := s.kind
  have v := s.sum
  by_cases lt : r.pts.length<2*r.period
  · simp only [decide_eq_true lt,decide_eq_false (Nat.ne_of_lt hi),Bool.not_false,Bool.and_true,
      Bool.or_false,if_true,List.take_succ_eq_append_getElem hi,←List.append_assoc]
    exact ⟨by omega,a⟩
  have eq : r.pts=r.lefts++r.rights := by
    simpa only [Line.stub,if_pos (show r.count=r.period by omega),List.append_nil] using s.splitPoints big
  simp only [decide_eq_false lt,decide_eq_false (Nat.ne_of_lt hi),Bool.false_and,Bool.or_false,
    Bool.false_eq_true,if_false,List.take_succ_eq_append_getElem hi,←List.append_assoc]
  rw [←eq] at a
  exact ⟨by omega,a⟩

theorem InGap.parts (g : InGap r T) (s : Shape r n) (big : 1<r.period) (hi : i≤T.length) :
    (native n r T i).period=r.count+i+(betweenPts r T i).length ∧
    (native n r T i).pts=r.lefts++T.take i++betweenPts r T i++r.rights++follows n i := by
  rcases Nat.eq_or_lt_of_le hi with rfl|lt
  · rw [betweenPts,dif_neg (by omega),List.take_length]
    exact ⟨by rw [(g.top s big).1];have := s.stubLen big;omega,(g.top s big).2⟩
  rw [betweenPts,dif_pos lt]
  exact g.less s big lt

end IBLP

/-! ## Members -/
/-! Endpoints and coordinates of the native family. -/
namespace IBLP

variable {X : Diagram} {r z : Line} {n x k i j t v : Nat} {T u w a b c : List Nat}

structure FamilyData (r : Line) (n : Nat) (T : List Nat) : Prop where
  sh : Shape r n
  large : 1<r.period
  size : 2≤r.count
  gap : InGap r T
  rows : ∀ i, i≤T.length → Shape (native n r T i) (n+i)

namespace FamilyData

theorem parts (h : FamilyData r n T) (le : i≤T.length) :
    (native n r T i).period=r.count+i+(betweenPts r T i).length ∧
    (native n r T i).pts=r.lefts++T.take i++betweenPts r T i++r.rights++follows n i :=
  h.gap.parts h.sh h.large le

theorem count (h : FamilyData r n T) (le : i≤T.length) :
    (native n r T i).count=r.count+i := by
  obtain ⟨per,eq⟩ := h.parts le
  rw [Line.count,eq,per]
  simp only [List.length_append,h.sh.leftLen,List.length_take,Nat.min_eq_left le,h.sh.rightLen,
    follows,List.length_range'];omega

theorem lefts (h : FamilyData r n T) (le : i≤T.length) :
    (native n r T i).lefts=r.lefts++T.take i := by
  have m : (r.lefts++T.take i).length=r.count+i := by
    simp only [List.length_append,h.sh.leftLen,List.length_take,Nat.min_eq_left le]
  rw [Line.lefts,(h.parts le).2,h.count le,←m,List.append_assoc (r.lefts++T.take i),
    List.append_assoc (r.lefts++T.take i),List.take_left]

theorem rights (h : FamilyData r n T) (le : i≤T.length) :
    (native n r T i).rights=r.rights++follows n i := by
  have m : (r.lefts++T.take i++betweenPts r T i).length=(native n r T i).period := by
    simp only [List.length_append,h.sh.leftLen,List.length_take,Nat.min_eq_left le,(h.parts le).1]
  rw [Line.rights,(h.parts le).2,←m,List.append_assoc (r.lefts++T.take i++_),List.drop_left]

theorem short (h : FamilyData r n T) (le : i≤T.length) (e : r.count+1=r.period) :
    (native n r T i).count+1=(native n r T i).period := by
  rw [h.count le,(h.parts le).1]
  unfold betweenPts
  split
  · rfl
  rw [Line.stub,if_neg (by omega)];rfl

theorem mid (h : FamilyData r n T) (e : r.count=r.period) :
    (native n r T T.length).count=(native n r T T.length).period := by
  rw [h.count (Nat.le_refl _),(h.gap.top h.sh h.large).1,e]

theorem pivot (h : FamilyData r n T) : (native n r T 0).pivot=r.pivot := by
  have a := (h.rows 0 (Nat.zero_le _)).leftLast
  rw [h.lefts (Nat.zero_le _),List.take_zero,List.append_nil,h.sh.leftLast] at a
  exact (Option.some.inj a).symm

theorem father (h : FamilyData r n T) : (native n r T 0).father=r.father := by
  have a := (h.rows 0 (Nat.zero_le _)).rightNear (by rw [h.count (Nat.zero_le _)];exact h.size)
  rw [h.rights (Nat.zero_le _),follows,List.range'_zero,List.append_nil,h.sh.rightNear h.size] at a
  exact (Option.some.inj a).symm

theorem parent (h : FamilyData r n T) (le : i+1≤T.length) :
    (native n r T (i+1)).father=n+i := by
  apply (h.rows _ le).beforeLast (l:=r.rights.dropLast++List.range' n i) (y:=n+i+1)
  have eq : r.rights=r.rights.dropLast++[n] := by
    obtain ⟨l,e⟩ := getLastHead h.sh.rightLast
    rw [e,List.dropLast_concat]
  rw [h.rights le,follows]
  conv => lhs; arg 1; rw [eq]
  rw [List.append_assoc,show [n]++List.range' (n+1) (i+1)=List.range' n (i+1+1) by rfl,
      List.range'_1_concat,List.range'_1_concat,List.append_assoc,List.append_assoc]
  simp [Nat.add_assoc]

theorem leftPoint (h : FamilyData r n T) (le : i≤T.length) (hi : j<r.count) :
    (native n r T i).atN j=r.atN j := by
  have a := (h.rows _ le).leftAt (i:=j) (by rw [h.count le];omega)
  rw [h.lefts le,List.getElem?_append_left (by rw [h.sh.leftLen];omega),h.sh.leftAt hi] at a
  exact (Option.some.inj a).symm

theorem rightPoint (h : FamilyData r n T) (le : i≤T.length) (hi : j<r.count) :
    (native n r T i).dst j=r.dst j := by
  have a := (h.rows _ le).rightAt (i:=j) (by rw [h.count le];omega)
  rw [h.rights le,List.getElem?_append_left (by rw [h.sh.rightLen];omega),h.sh.rightAt hi] at a
  exact (Option.some.inj a).symm

theorem topCenter (h : FamilyData r n T) :
    (native n r T T.length).center=r.center := by
  have l : (r.lefts++T).length=r.count+T.length := by rw [List.length_append,h.sh.leftLen]
  rw [Line.center,Line.atN,h.count (Nat.le_refl _),(h.gap.top h.sh h.large).2,
      List.append_assoc (r.lefts++T),List.append_assoc (r.lefts++T),splitAtList l]
  by_cases q : r.count=r.period
  · rw [Line.stub,if_pos q,List.nil_append,List.getElem?_append_left
        (by rw [h.sh.rightLen];exact h.sh.posCount),h.sh.rightHead]
    simp [Line.dst,Line.center,q]
  rw [Line.stub,if_neg q];rfl

theorem bottomPoints (h : FamilyData r n T) : r.lefts++r.rights ⊆ (native n r T 0).pts := by
  intro x mx
  rw [(h.parts (Nat.zero_le _)).2]
  simp only [List.mem_append] at *
  grind only

end FamilyData
end IBLP

/-! ## Goal -/
/-!
# The target
All relations here are on the list operation in the original six-row notation.
The edge uses every index and has NO admissibility premise.  A successful
certificate must separately ensure that every copy in that operation has
the required images.  The empty diagram has no children.
-/
namespace IBLP.WF030

def Child (Y X : Diagram) : Prop := X ≠ [] ∧ ∃ n : Nat, Y = op X n

structure Checked (X : Diagram) (r : Line) : Prop where
  distinct : r.marks.Nodup
  window : ∀ b ∈ r.marks, Interior r b
  exact : ∀ b ∈ r.marks, Aligned (line X) r b

def Indexed (X : Diagram) :=
  ∀ v, 0<v → v≤X.length → Checked X (line X v)

inductive Sound : Diagram → Prop where
  | check {X : Diagram} (rows : Rows X) (indexed : Indexed X) (allowed : ∀ n, Allowed X n)
      (sub : X ≠ [] → ∀ n, Sound (op X n)) : Sound X

variable {X Y Z : Diagram}

theorem Sound.rows (s : Sound X) : Rows X := by cases s; assumption
theorem Sound.indexed (s : Sound X) : Indexed X := by cases s; assumption
theorem Sound.always (s : Sound X) : ∀ n, Allowed X n := by cases s; assumption

theorem Sound.next (s : Sound X) (n : Nat) : Sound (op X n) := by
  by_cases e : X = []
  · subst X
    have q : op [] n = [] := by rw [op, if_pos (.inr rfl)]; rfl
    rwa [q]
  cases s with | check _ _ _ sub => exact sub e n

theorem Sound.ofPath (s : Sound X) (p : Path X Y) : Sound Y := by
  induction p with
  | here => exact s
  | next _ n _ ih => exact ih.next n

theorem Sound.prefix (s : Sound X) (p : Y <+: X) : Sound Y :=
  s.ofPath (Path.ofPrefix p)

theorem Sound.acc (s : Sound X) : Acc Child X := by
  induction s with
  | check _ _ _ _ ih =>
    constructor
    rintro _ ⟨ne,n,rfl⟩
    exact ih ne n

theorem Sound.nil : Sound [] := by
  refine .check ?_ (fun _ lo hi => (Nat.not_lt_of_ge hi lo).elim) (fun _ => .inr (.inl rfl)) (fun e => (e rfl).elim)
  intro i lo le
  simp only [List.length_nil] at le
  omega

theorem Sound.ofFull (rows : Rows X) (idx : Indexed X) (trunk : Sound X.dropLast)
    (copyOK : 0 < (active X).pivot → ∀ n, Allowed X n)
    (full : 0 < (active X).pivot → ∀ m, 0 < m → Sound (expand X m)) :
    Sound X := by
  by_cases h : (active X).pivot = 0
  · refine .check rows idx (fun _ => .inr (.inl h)) ?_
    intro _ n
    rw [op, if_pos (.inr h)]
    exact trunk
  have pos := Nat.pos_of_ne_zero h
  refine .check rows idx (copyOK pos) ?_
  intro _ n
  rw [op]
  split
  · exact trunk
  split
  · exact (full pos 1 (by decide)).prefix (List.take_prefix _ _)
  exact full pos _ (by omega)

/-- Each actual descent from a sound diagram remains in the public path domain. -/
theorem Sound.pathOfChild (s : Sound X) (h : Child Y X) : Path X Y := by
  obtain ⟨_,n,rfl⟩ := h
  exact .single _ _ (s.always n)

theorem Sound.noBranch (s : Sound X) (chain : Nat → Diagram)
    (first : chain 0 = X) (steps : ∀ i, Child (chain (i+1)) (chain i)) : False := by
  have ac := s.acc
  clear s
  induction ac generalizing chain with
  | intro x _ ih =>
    have h : Child (chain 1) x := first ▸ steps 0
    exact ih _ h (fun n => chain (n+1)) rfl (fun i => steps (i+1))

/-- Strict transitive closure of the nonzero child relation. -/
abbrev Descent : Diagram → Diagram → Prop := Relation.TransGen Child

def Domain (root : Diagram) := {X // Path root X}

def Earlier (root : Diagram) (x y : Domain root) := Descent x.val y.val

theorem Sound.wf (s : Sound X) : WellFounded (Earlier X) := by
  have aux : ∀ Y, Acc Descent Y → ∀ p : Path X Y, Acc (Earlier X) ⟨Y,p⟩ := by
    intro Y h
    induction h with
    | intro y _ ih =>
      intro p
      constructor
      rintro ⟨z,hz⟩ e
      exact ih _ e hz
  refine ⟨?_⟩
  rintro ⟨y,h⟩
  exact aux y (s.ofPath h).acc.transGen h

theorem opRoot : op (op I0 3) 0 = D := I030

def Goal := Sound D

theorem properties (s : Goal) :
    Acc Child D ∧ WellFounded (Earlier D) ∧
    ∀ X : Diagram, Path D X → Rows X ∧ ∀ i, Allowed X i :=
  ⟨s.acc,s.wf,fun _ p => ⟨(s.ofPath p).rows,(s.ofPath p).always⟩⟩

end IBLP.WF030

/-! ## World -/
/-!
# An order of positions with two levels of branching

No ordinals or large cardinals are assumed.  A small node has an
enumerated list of predecessors, together with relations drawn on that
list.  A large node admits every small relation supported below it.
Both kinds of trees are ordinary inductive types.
-/
namespace IBLP.WF030

inductive Slot where
  | ask (n : Nat) (args : List Slot)
  | down (x i : Slot)
  | mark (x i : Slot)
  | atPt (x i : Slot)

inductive Low where
  | mk (tag : Slot) (kids : Slot → Option Low) (ink : Slot → Slot → Slot → Prop)

inductive Wide where
  | little (s : Low)
  | mid
  | ask (n : Nat) (args : List Wide)
  | down (x i : Wide)
  | atPt (x : Wide) (i : Slot)
  | draw (xs : Slot → Wide) (ink : Slot → Slot → Prop)

inductive High where
  | mk (kids : Wide → Option High)

inductive Pos where
  | lo (s : Low)
  | k
  | hi (h : High)
  | top

abbrev Graph := Pos → Pos → Prop

inductive Atom where
  | pt (x : Pos)
  | graph (g : Graph)

namespace Pos
variable {a b c x y : Pos}

def lowStep (t : Low) : Low → Prop
  | .mk _ children _ => ∃ i, children i = some t

def highStep (t : High) : High → Prop
  | .mk children => ∃ i, children i = some t

theorem lowWF : WellFounded lowStep := by
  constructor
  intro s
  refine Low.rec (motive_1 := Acc lowStep)
    (motive_2 := fun u => ∀ z, u = some z → Acc lowStep z) ?_ ?_ ?_ s
  · intro t children ink ih
    constructor
    rintro z ⟨i,e⟩
    exact ih i z e
  · intro z e; cases e
  · intro _ a z e; cases e; exact a

theorem highWF : WellFounded highStep := by
  constructor
  intro s
  refine High.rec (motive_1 := Acc highStep)
    (motive_2 := fun u => ∀ z, u = some z → Acc highStep z) ?_ ?_ ?_ s
  · intro children ih
    constructor
    rintro z ⟨i,e⟩
    exact ih i z e
  · intro z e; cases e
  · intro _ a z e; cases e; exact a

def lt : Pos → Pos → Prop
  | .lo s, .lo t => Relation.TransGen lowStep s t
  | .hi s, .hi t => Relation.TransGen highStep s t
  | .lo _, .k | .lo _, .hi _ | .lo _, .top | .k, .hi _ | .k, .top | .hi _, .top => True
  | _, _ => False

instance : LT Pos := ⟨lt⟩

theorem trans (h : x < y) (e : y < b) : x < b := by
  cases x <;> cases y <;> cases b <;> change lt _ _ at * <;> simp only [lt] at * <;>
    first | contradiction | trivial | exact Relation.TransGen.trans h e

theorem wf : WellFounded (fun a b : Pos => a < b) := by
  have low : ∀ s, Acc (fun a b : Pos => a<b) (.lo s) := by
    intro s
    induction (lowWF.apply s).transGen with
    | intro t _ ih =>
      constructor
      intro y e
      cases y with
      | lo z => exact ih z e
      | _ => contradiction
  have base : Acc (fun a b : Pos => a<b) k := by
    constructor
    intro y e
    cases y with
    | lo z => exact low z
    | _ => contradiction
  have big : ∀ s, Acc (fun a b : Pos => a<b) (.hi s) := by
    intro s
    induction (highWF.apply s).transGen with
    | intro t _ ih =>
      constructor
      intro y e
      cases y with
      | lo z => exact low z
      | k => exact base
      | hi z => exact ih z e
      | top => contradiction
  constructor
  intro x
  cases x with
  | lo s => exact low s
  | k => exact base
  | hi s => exact big s
  | top =>
    constructor
    intro y e
    cases y with
    | lo z => exact low z
    | k => exact base
    | hi z => exact big z
    | top => contradiction

theorem irrefl (a : Pos) : ¬ a < a := by
  induction a using wf.induction with
  | h a ih => exact fun h => ih a h h

theorem asymm (h : x < y) : ¬ y < x := fun e => irrefl x (trans h e)
theorem ne (h : x < y) : x ≠ y := by rintro rfl; exact irrefl _ h
theorem not_top (a : Pos) : ¬ top < a := by cases a <;> intro h <;> contradiction
theorem k_top : k < top := trivial
theorem lo_k (s : Low) : lo s < k := trivial
theorem k_hi (h : High) : k < hi h := trivial
theorem hi_top (h : High) : hi h < top := trivial
theorem low_cases (h : x < k) : ∃ s, x = lo s := by
  cases x with
  | lo s => exact ⟨s,rfl⟩
  | _ => contradiction

theorem hi_cases (x : Pos) : x < k ∨ x = k ∨ k < x := by
  cases x with
  | lo s => exact .inl (lo_k s)
  | k => exact .inr (.inl rfl)
  | hi h => exact .inr (.inr (k_hi h))
  | top => exact .inr (.inr k_top)

def range (v : Slot → Pos) (x : Pos) := ∃ i, v i = x
def draw (v : Slot → Pos) (r : Slot → Slot → Prop) : Graph :=
  fun x y => ∃ i j, r i j ∧ v i = x ∧ v j = y

def Tiny (g : Graph) := ∃ v : Slot → Pos,
  ∀ {x y}, g x y → range v x ∧ range v y

def Supports (b : Pos) (g : Graph) := ∀ {x y}, g x y → x < b ∧ y < b

def val (v : Slot → Option Low) (i : Slot) : Pos :=
  match v i with
  | some s => lo s
  | none => top

def paint (v : Slot → Option Low) (r : Slot → Slot → Prop) : Graph :=
  draw (val v) (fun i j => r i j ∧ (v i).isSome ∧ (v j).isSome)

def inkAt : Low → Slot → Graph
  | .mk _ v r, i => paint v (r i)

def Has (b : Pos) (g : Graph) : Prop :=
  (∃ s i, (lo s = b ∨ lo s < b) ∧ inkAt s i = g) ∨
  (¬ b < k) ∧ Tiny g ∧ Supports b g

theorem val_below (tag : Slot) (v : Slot → Option Low) (r : Slot → Slot → Slot → Prop)
    (i : Slot) (h : (v i).isSome) : val v i < lo (.mk tag v r) := by
  obtain ⟨z,e⟩ := Option.isSome_iff_exists.mp h
  unfold val
  rw [e]
  exact Relation.TransGen.single (show lowStep z (.mk tag v r) from ⟨i,e⟩)

theorem inkFacts (s : Low) (i : Slot) :
    Tiny (inkAt s i) ∧ Supports (lo s) (inkAt s i) := by
  cases s with
  | mk tag v r =>
    constructor
    · refine ⟨val v,?_⟩
      rintro x y ⟨i,j,_,rfl,rfl⟩
      exact ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
    · rintro x y ⟨i,j,⟨_,hi,hj⟩,rfl,rfl⟩
      exact ⟨val_below _ _ _ _ hi,val_below _ _ _ _ hj⟩

variable {g : Graph}

theorem Supports.up (s : Supports a g) (e : a < b) : Supports b g :=
  fun h => ⟨trans (s h).1 e, trans (s h).2 e⟩

theorem Has.up (h : Has a g) (e : a < b) : Has b g := by
  rcases h with ⟨s,i,p,rfl⟩ | ⟨ab,t,s⟩
  · refine .inl ⟨s,i,.inr ?_,rfl⟩
    rcases p with rfl | p
    · exact e
    · exact trans p e
  · exact .inr ⟨fun h => ab (trans e h),t,s.up e⟩

theorem Has.facts (h : Has b g) : Tiny g ∧ Supports b g := by
  rcases h with ⟨s,i,p,rfl⟩ | ⟨_,t,u⟩
  · rcases p with rfl | p
    · exact inkFacts s i
    · exact ⟨(inkFacts s i).1, Supports.up (inkFacts s i).2 p⟩
  · exact ⟨t,u⟩

def Inside (b : Pos) : Atom → Prop
  | .pt p => p < b
  | .graph h => Has b h

theorem Inside.up {t : Atom} (h : Inside a t) (e : a < b) : Inside b t := by
  cases t with
  | pt p => exact trans h e
  | graph g => exact Has.up h e
end Pos
end IBLP.WF030

/-! ## Hull -/
/-! Closing under an arbitrary countably indexed family of finite requests.
    The two constructions use free terms, so there is no assumption of a
    model, a generic filter, a cardinal arithmetic identity or reflection. -/
namespace IBLP.WF030
open Pos

abbrev Request := Nat → List Atom → Atom
def Named {U : Type} (v : U → Atom) (a : Atom) := ∃ i, v i = a
def Names (D : Atom → Prop) (l : List Atom) := ∀ a ∈ l, D a

structure Hull (op : Request) (D : Atom → Prop) : Prop where
  cap : D (.pt top)
  base : D (.pt k)
  blank : D (.graph (fun _ _ => False))
  ask : ∀ {n l}, Names D l → D (op n l)
  down : ∀ {s t}, D (.pt (.lo t)) → lowStep s t → D (.pt (.lo s))
  ink : ∀ {s}, D (.pt (.lo s)) → ∀ i, D (.graph (inkAt s i))
  edge : ∀ {g x y}, D (.graph g) → Tiny g → g x y → D (.pt x) ∧ D (.pt y)

variable {op : Request} {D : Atom → Prop}

theorem Hull.low (h : Hull op D) {x y : Pos} (hy : D (.pt y))
    (lo : y < k) (e : x < y) : D (.pt x) := by
  obtain ⟨s,rfl⟩ := low_cases (trans e lo)
  obtain ⟨t,rfl⟩ := low_cases lo
  change Relation.TransGen lowStep s t at e
  clear lo
  induction e with
  | single e => exact h.down hy e
  | tail _ e ih => exact ih (h.down hy e)

theorem Hull.allLow (h : Hull op D) {b : Pos} (hb : D (.pt b)) (lo : b < k)
    {a : Atom} (e : Inside b a) : D a := by
  cases a with
  | pt x => exact h.low hb lo e
  | graph g =>
    rcases e with ⟨s,i,u,rfl⟩ | ⟨z,_⟩
    · apply h.ink _ i
      rcases u with rfl|lt
      · exact hb
      · exact h.low hb lo lt
    · exact (z lo).elim

private theorem namedList {U : Type} {f : U → Atom} {l : List Atom}
    (h : Names (Named f) l) : ∃ p : List U, p.map f = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨s,rfl⟩ := h x (by simp)
    obtain ⟨p,rfl⟩ := ih (fun a u => h a (List.mem_cons_of_mem _ u))
    exact ⟨s::p,rfl⟩

namespace Narrow
noncomputable def endpoints (g : Graph) : Slot → Pos := by
  classical
  exact if h : Tiny g then Classical.choose h else fun _ => top

def lower : Atom → Slot → Atom
  | .pt (.lo (.mk _ kids _)), i => .pt (val kids i)
  | _, _ => .pt top

def lineOf : Atom → Slot → Atom
  | .pt (.lo t), i => .graph (inkAt t i)
  | _, _ => .graph (fun _ _ => False)

noncomputable def token : Atom → Slot → Atom
  | .graph g, i => .pt (endpoints g i)
  | _, _ => .pt k

noncomputable def eval (op : Request) : Slot → Atom
  | .ask n args => op n (args.map (fun a => eval op a))
  | .down x i => lower (eval op x) i
  | .mark x i => lineOf (eval op x) i
  | .atPt x i => token (eval op x) i

/-- Use a wrapper supplying the three distinguished constants. -/
def includeBase (op : Request) : Request
  | 0, _ => .pt top
  | 1, _ => .pt k
  | 2, _ => .graph (fun _ _ => False)
  | n+3, xs => op n xs

noncomputable abbrev name (op : Request) := eval (includeBase op)
noncomputable abbrev part (op : Request) := Named (name op)

theorem closed (op : Request) : Hull op (part op) := by
  constructor
  · exact ⟨.ask 0 [],by rw [name,eval];rfl⟩
  · exact ⟨.ask 1 [],by rw [name,eval];rfl⟩
  · exact ⟨.ask 2 [],by rw [name,eval];rfl⟩
  · intro n l h
    obtain ⟨p,rfl⟩ := namedList h
    exact ⟨.ask (n+3) p,by rw [name,eval];rfl⟩
  · rintro s t ⟨p,u⟩ e
    cases t with
    | mk tag kids ink =>
      obtain ⟨i,hi⟩ := e
      refine ⟨.down p i,?_⟩
      change name op p = _ at u
      rw [name,eval,← name,u,lower,val,hi]
  · rintro s ⟨p,u⟩ i
    exact ⟨.mark p i,by rw [name,eval,← name,u]; rfl⟩
  · rintro g x y ⟨p,v⟩ sm e
    have hh : range (endpoints g) x ∧ range (endpoints g) y := by
      rw [endpoints,dif_pos sm]
      exact Classical.choose_spec sm e
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := hh
    exact ⟨⟨.atPt p i,by rw [name,eval,← name,v];rfl⟩,
      ⟨.atPt p j,by rw [name,eval,← name,v];rfl⟩⟩
end Narrow

namespace Broad

def lower : Atom → Wide → Atom
  | .pt (.hi (.mk kids)), i =>
    match kids i with
    | none => .pt top
    | some t => .pt (.hi t)
  | _, _ => .pt top

def asPoint : Atom → Pos
  | .pt x => x
  | .graph _ => top

mutual
  noncomputable def eval (op : Request) : Wide → Atom
    | .little x => .pt (.lo x)
    | .mid => .pt k
    | .ask n args => op n (values op args)
    | .down x i => lower (eval op x) i
    | .atPt x i => Narrow.token (eval op x) i
    | .draw xs f => .graph (draw (fun i => asPoint (eval op (xs i))) f)
  noncomputable def values (op : Request) : List Wide → List Atom
    | [] => []
    | a::l => eval op a :: values op l
end

theorem valuesEq (op : Request) (l : List Wide) : values op l = l.map (eval op) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [values, ih];rfl

noncomputable abbrev name (op : Request) := eval (Narrow.includeBase op)
noncomputable abbrev part (op : Request) := Named (name op)

theorem cap (op : Request) : part op (.pt top) :=
  ⟨.ask 0 [],by rw [name,eval];rfl⟩

theorem request (op : Request) {n : Nat} {l} (h : Names (part op) l) :
    part op (op n l) := by
  obtain ⟨p,rfl⟩ := namedList h
  exact ⟨.ask (n+3) p,by rw [name,eval,valuesEq];rfl⟩

theorem down {x y} (u : part op (.pt y)) (a : y < top) (e : x < y) :
    part op (.pt x) := by
  cases x with
  | lo s => exact ⟨.little s,by rw [name,eval]⟩
  | k => exact ⟨.mid,by rw [name,eval]⟩
  | top => exact (not_top _ e).elim
  | hi s =>
    cases y with
    | top => exact (irrefl _ a).elim
    | lo | k => contradiction
    | hi t =>
      clear a
      change Relation.TransGen highStep s t at e
      have prev : ∀ {z w}, part op (.pt (.hi w)) → highStep z w → part op (.pt (.hi z)) := by
        rintro z ⟨children⟩ ⟨p,h⟩ ⟨i,g⟩
        exact ⟨.down p i,by rw [name,eval,← name,h,lower,g]⟩
      induction e with
      | single e => exact prev u e
      | tail _ e ih => exact ih (prev u e)

theorem contains {g : Graph} (sm : Tiny g)
    (all : ∀ {x y}, g x y → part op (.pt x) ∧ part op (.pt y)) :
    part op (.graph g) := by
  classical
  obtain ⟨v,hv⟩ := sm
  have pick : ∀ i, ∃ u, part op (.pt (v i)) → name op u = .pt (v i) := by
    intro i
    by_cases e : part op (.pt (v i))
    · obtain ⟨u,h⟩ := e
      exact ⟨u,fun _ => h⟩
    · exact ⟨.mid,fun h => (e h).elim⟩
  let a := fun i => Classical.choose (pick i)
  let f := fun i j => g (v i) (v j)
  refine ⟨.draw a f,?_⟩
  rw [name,eval]
  apply congrArg Atom.graph
  funext x y
  apply propext
  have valEq : ∀ i, part op (.pt (v i)) → asPoint (eval (Narrow.includeBase op) (a i)) = v i :=
    fun i e => congrArg asPoint (Classical.choose_spec (pick i) e)
  constructor
  · rintro ⟨i,j,r,ax,ay⟩
    replace ax := (valEq i (all r).1).symm.trans ax
    replace ay := (valEq j (all r).2).symm.trans ay
    rw [← ax,← ay]
    exact r
  · intro e
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := hv e
    exact ⟨i,j,e,valEq _ (all e).1,valEq _ (all e).2⟩

end Broad
end IBLP.WF030

namespace IBLP.WF030.Broad
open Pos
variable {op : Request}

theorem closed (op : Request) : Hull op (part op) := by
  constructor
  · exact cap _
  · exact ⟨.mid,by rw [name,eval]⟩
  · exact ⟨.ask 2 [],by rw [name,eval];rfl⟩
  · exact fun h => request _ h
  · exact fun {s _} _ _ => ⟨.little s,by rw [name,eval]⟩
  · intro t _ i
    apply contains (inkFacts t i).1
    intro a b r
    have h := (inkFacts t i).2 r
    have n : part op (.pt (lo t)) := ⟨.little t,by rw [name,eval]⟩
    have l := trans (lo_k t) k_top
    exact ⟨down n l h.1,down n l h.2⟩
  · rintro g x y ⟨p,v⟩ sm e
    have hh : range (Narrow.endpoints g) x ∧ range (Narrow.endpoints g) y := by
      rw [Narrow.endpoints,dif_pos sm]
      exact Classical.choose_spec sm e
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := hh
    exact ⟨⟨.atPt p i,by rw [name,eval,← name,v];rfl⟩,
      ⟨.atPt p j,by rw [name,eval,← name,v];rfl⟩⟩

def getHigh : Atom → Option High
  | .pt (.hi h) => some h
  | _ => none

noncomputable def kids (op : Request) := fun i => getHigh (name op i)
noncomputable def bound (op : Request) := hi (.mk (kids op))

theorem k_lt (op : Request) : k < bound op := k_hi _
theorem lt_top (op : Request) : bound op < top := hi_top _

theorem bound_iff {x : Pos} : x < bound op ↔ part op (.pt x) ∧ x < top := by
  cases x with
  | top => exact ⟨fun h => (not_top _ h).elim, fun h => (irrefl _ h.2).elim⟩
  | k => exact ⟨fun _ => ⟨(closed op).base,k_top⟩,fun _ => k_lt op⟩
  | lo s =>
    exact ⟨fun _ => ⟨⟨.little s,by rw [name,eval]⟩,trans (lo_k s) k_top⟩,
      fun _ => trans (lo_k s) (k_lt op)⟩
  | hi s =>
    constructor
    · intro h
      refine ⟨?_,hi_top s⟩
      change Relation.TransGen highStep s (.mk (kids op)) at h
      have direct : ∀ {z}, highStep z (.mk (kids op)) → part op (.pt (.hi z)) := by
        rintro z ⟨i,e⟩
        refine ⟨i,?_⟩
        change getHigh (name op i) = some z at e
        generalize name op i = m at e ⊢
        cases m with
        | graph => contradiction
        | pt p => cases p <;> first | contradiction | cases e; rfl
      cases h with
      | single e => exact direct e
      | tail prev e => exact down (direct e) (hi_top _) prev
    · rintro ⟨⟨i,h⟩,_⟩
      refine Relation.TransGen.single (show highStep s (.mk (kids op)) from ⟨i,?_⟩)
      rw [kids,h];rfl

theorem inside_iff {a : Atom} : Inside (bound op) a ↔ part op a ∧ Inside top a := by
  cases a with
  | pt x => exact bound_iff
  | graph g =>
    constructor
    · intro e
      have f := Has.facts e
      refine ⟨contains f.1 ?_,Has.up e (lt_top op)⟩
      intro x y p
      exact ⟨(bound_iff.mp (f.2 p).1).1,(bound_iff.mp (f.2 p).2).1⟩
    · rintro ⟨h,w⟩
      have f := Has.facts w
      apply Or.inr
      refine ⟨asymm (k_lt op),f.1,?_⟩
      intro x y p
      obtain ⟨a,b⟩ := (closed op).edge h f.1 p
      exact ⟨bound_iff.mpr ⟨a,(f.2 p).1⟩,bound_iff.mpr ⟨b,(f.2 p).2⟩⟩

end IBLP.WF030.Broad

/-! ## Collapse -/
/-! Collapse a narrow hull to the small trees. All point as well as
    graph parameters below a low point of the hull are fixed. -/
namespace IBLP.WF030
open Pos

def image (f : Pos → Pos) (g : Graph) : Graph :=
  fun a b => ∃ x y, g x y ∧ f x = a ∧ f y = b

def move (f : Pos → Pos) : Atom → Atom
  | .pt p => .pt (f p)
  | .graph g => .graph (image f g)

theorem imageId {f : Pos → Pos} {g : Graph}
    (fix : ∀ x y, g x y → f x = x ∧ f y = y) : image f g = g := by
  funext a b
  apply propext
  constructor
  · rintro ⟨x,y,p,rfl,rfl⟩
    rw [(fix x y p).1,(fix x y p).2]
    exact p
  · exact fun p => ⟨a,b,p,fix a b p⟩

theorem imageComp (f h : Pos → Pos) (g : Graph) :
    image f (image h g) = image (f ∘ h) g := by
  funext a b
  apply propext
  constructor
  · rintro ⟨_,_,⟨x,y,p,rfl,rfl⟩,l,r⟩
    exact ⟨x,y,p,l,r⟩
  · rintro ⟨x,y,p,l,r⟩
    exact ⟨_,_,⟨x,y,p,rfl,rfl⟩,l,r⟩

namespace Narrow
noncomputable section
open Classical
variable (op : Request)
def value (i : Slot) := Broad.asPoint (name op i)
def rel (i : Slot) : Graph := match name op i with
  | .pt _ => fun _ _ => False
  | .graph g => g

def idx (a : Atom) : Slot := if h : part op a then choose h else .ask 0 []

theorem idxOk {a : Atom} (h : part op a) : name op (idx op a) = a := by
  rw [idx,dif_pos h]
  exact choose_spec h

theorem member (i : Slot) : part op (.pt (value op i)) := by
  unfold value
  cases e : name op i with
  | graph => exact (closed op).cap
  | pt => exact ⟨i,e⟩

theorem graphMember (i : Slot) : part op (.graph (rel op i)) := by
  rw [rel]
  cases e : name op i with
  | graph => exact ⟨i,e⟩
  | pt => exact (closed op).blank

theorem atIndex {x : Pos} (h : part op (.pt x)) : value op (idx op (.pt x)) = x := by
  rw [value,idxOk op h];rfl

theorem relIndex {g : Graph} (h : part op (.graph g)) : rel op (idx op (.graph g)) = g := by
  rw [rel,idxOk op h]

def colors (x : Pos) (n i j : Slot) :=
  Has x (rel op n) ∧ rel op n (value op i) (value op j)

def root : (x : Pos) → ((y : Pos) → y < x → Low) → Low
  | .lo s, _ => s
  | x, rec => .mk (idx op (.pt x))
      (fun i => if h : value op i < x then some (rec _ h) else none) (colors op x)

def pack : Pos → Low := wf.fix (C := fun _ => Low) (root op)
def pi (x : Pos) := lo (pack op x)
def slots (x : Pos) (i : Slot) :=
  if _h : value op i < x then some (pack op (value op i)) else none

theorem lowEq (s : Low) : pack op (lo s) = s := by
  rw [pack,WellFounded.fix_eq];rfl

theorem packEq {x : Pos} (h : ¬ x < k) :
    pack op x = .mk (idx op (.pt x)) (slots op x) (colors op x) := by
  conv => lhs; rw [pack,WellFounded.fix_eq]
  cases x with
  | lo s => exact (h (lo_k s)).elim
  | _ => rfl

theorem small (x : Pos) : pi op x < k := lo_k _
theorem fixed {x : Pos} (h : x < k) : pi op x = x := by
  obtain ⟨s,rfl⟩ := low_cases h
  rw [pi,lowEq]

variable {op}
theorem slotEq {x : Pos} {i : Slot} {s : Low} :
    slots op x i = some s ↔ value op i < x ∧ pack op (value op i) = s := by
  unfold slots
  split <;> simp_all

theorem lt {x y : Pos} (hx : part op (.pt x)) (e : x < y) : pi op x < pi op y := by
  by_cases h : y < k
  · rw [fixed op h,fixed op (trans e h)]
    exact e
  rw [pi,pi,packEq op h]
  apply Relation.TransGen.single
  refine ⟨idx op (.pt x),slotEq.mpr ?_⟩
  rw [atIndex op hx]
  exact ⟨e,rfl⟩

theorem pointBelow {y : Pos} (hy : part op (.pt y)) {x : Pos} :
    x < pi op y → ∃ u, part op (.pt u) ∧ u < y ∧ pi op u = x := by
  induction y using wf.induction generalizing x with
  | h y ih =>
    intro e
    by_cases lo : y < k
    · rw [fixed op lo] at e
      exact ⟨x,(closed op).low hy lo e,e,fixed op (trans e lo)⟩
    obtain ⟨s,rfl⟩ := low_cases (trans e (small op _))
    have fromStep : ∀ {t}, lowStep t (pack op y) →
        ∃ u, part op (.pt u) ∧ u < y ∧ pi op u = .lo t := by
      intro t step
      rw [packEq op lo] at step
      obtain ⟨i,d⟩ := step
      obtain ⟨less,rfl⟩ := slotEq.mp d
      exact ⟨_,member op i,less,rfl⟩
    change Relation.TransGen lowStep s (pack op y) at e
    cases e with
    | single a => exact fromStep a
    | tail p a =>
      obtain ⟨u,m,uy,kp⟩ := fromStep a
      obtain ⟨v,n,vu,vp⟩ := ih u uy m (x:=Pos.lo s) (by rw [kp]; exact p)
      exact ⟨v,n,trans vu uy,vp⟩

theorem inj {x y : Pos} (hx : part op (.pt x)) (hy : part op (.pt y))
    (eq : pi op x = pi op y) : x = y := by
  by_cases a : x < k
  · by_cases b : y < k
    · rwa [fixed op a,fixed op b] at eq
    have l : x < y := by
      rcases hi_cases y with e|rfl|e
      · contradiction
      · exact a
      · exact trans a e
    exact (ne (lt hx l) eq).elim
  by_cases b : y < k
  · have l : y < x := by
      rcases hi_cases x with e|rfl|e
      · contradiction
      · exact b
      · exact trans b e
    exact (ne (lt hy l) eq.symm).elim
  have tag := Pos.lo.inj eq
  rw [packEq op a,packEq op b] at tag
  have same := (Low.mk.inj tag).1
  exact Atom.pt.inj ((idxOk op hx).symm.trans ((congrArg (name op) same).trans (idxOk op hy)))

theorem ltIff {x y : Pos} (hx : part op (.pt x)) (hy : part op (.pt y)) :
    pi op x < pi op y ↔ x < y := by
  constructor
  · intro h
    obtain ⟨u,hu,e,i⟩ := pointBelow hy h
    rwa [inj hu hx i] at e
  exact lt hx

end
end Narrow
end IBLP.WF030

namespace IBLP.WF030.Narrow
open Pos
noncomputable section
variable {op : Request} {a b x y : Pos} {g : Graph}

theorem imageFixed (op : Request) (b0 : b < k) (w : Has b g) :
    image (pi op) g = g := by
  apply imageId
  intro x y h
  have p := w.facts.2 h
  exact ⟨fixed op (trans p.1 b0), fixed op (trans p.2 b0)⟩

def kept (op : Request) (b : Pos) (i : Slot) : Graph := fun x y =>
    Has b (rel op i) ∧ rel op i x y

theorem keptInfo (op : Request) (b : Pos) (h : ¬ b < k) (i : Slot) :
    part op (.graph (kept op b i)) ∧ Has b (kept op b i) := by
  by_cases e : Has b (rel op i)
  · have w : kept op b i = rel op i := by
      funext x y; exact propext ⟨And.right,fun z => ⟨e,z⟩⟩
    rw [w]
    exact ⟨graphMember op _,e⟩
  have w : kept op b i = (fun _ _ => False) := by
    funext x y; exact propext ⟨fun p => e p.1,False.elim⟩
  rw [w]
  exact ⟨(closed op).blank,.inr ⟨h,⟨fun _ => top,fun z => z.elim⟩,fun z => z.elim⟩⟩

theorem inkEq (op : Request) (h : ¬ b < k) (n : Slot) :
    inkAt (pack op b) n = image (pi op) (kept op b n) := by
  rw [packEq op h]
  funext x y
  apply propext
  have eq : ∀ {i : Slot}, value op i < b → val (slots op b) i = pi op (value op i) := by
    intro i e
    rw [val,slots,dif_pos e];rfl
  have yes : ∀ {i : Slot}, value op i < b → (slots op b i).isSome := by
    intro i e; rw [slots,dif_pos e];rfl
  constructor
  · rintro ⟨i,j,⟨r,_,_⟩,rfl,rfl⟩
    have p := r.1.facts.2 r.2
    exact ⟨_,_,r,(eq p.1).symm,(eq p.2).symm⟩
  · rintro ⟨a,c,⟨allow,p⟩,rfl,rfl⟩
    have supports := allow.facts.2 p
    obtain ⟨v,w⟩ := (closed op).edge (graphMember op n) allow.facts.1 p
    let i := idx op (.pt a)
    let j := idx op (.pt c)
    have l : value op i = a := atIndex op v
    have r : value op j = c := atIndex op w
    have i0 : value op i < b := l.symm ▸ supports.1
    have j0 : value op j < b := r.symm ▸ supports.2
    refine ⟨i,j,⟨⟨allow,?_⟩,yes i0,yes j0⟩,eq i0 |>.trans (congrArg _ l),
      eq j0 |>.trans (congrArg _ r)⟩
    rw [l,r]
    exact p

theorem imageHas (_hb : part op (.pt b)) (hg : part op (.graph g)) (h : Has b g) :
    Has (pi op b) (image (pi op) g) := by
  by_cases z : b < k
  · rw [imageFixed op z h, fixed op z]; exact h
  apply Or.inl
  refine ⟨pack op b,idx op (.graph g),.inl rfl,?_⟩
  rw [inkEq op z]
  apply congrArg (image (pi op))
  funext x y
  rw [kept,relIndex op hg]
  exact propext ⟨And.right,fun a => ⟨h,a⟩⟩

theorem graphBelow (hb : part op (.pt b)) (h : Has (pi op b) g) :
    ∃ f, part op (.graph f) ∧ Has b f ∧ image (pi op) f = g := by
  by_cases z : b < k
  · rw [fixed op z] at h
    exact ⟨g,(closed op).allLow hb z h,h,imageFixed op z h⟩
  rcases h with ⟨s,i,atS,rfl⟩ | ⟨e,_⟩
  · obtain ⟨a,ha,e,eq⟩ : ∃ a, part op (.pt a) ∧ (a = b ∨ a < b) ∧ pi op a = lo s := by
      rcases atS with eq|lt
      · exact ⟨b,hb,.inl rfl,eq.symm⟩
      · obtain ⟨a,ha,lt,eq⟩ := pointBelow hb lt
        exact ⟨a,ha,.inr lt,eq⟩
    have up : ∀ {f}, Has a f → Has b f := by
      intro f w
      rcases e with rfl|lt
      · exact w
      · exact w.up lt
    rw [← Pos.lo.inj eq]
    by_cases a0 : a < k
    · have p : Has a (inkAt (pack op a) i) := .inl ⟨_,_,.inl (fixed op a0),rfl⟩
      exact ⟨_,(closed op).allLow ha a0 p,up p,imageFixed op a0 p⟩
    obtain ⟨w,p⟩ := keptInfo op _ a0 i
    exact ⟨_,w,up p,(inkEq op a0 i).symm⟩
  · exact (e (small op _)).elim

theorem inside (hb : part op (.pt b)) (t : Atom) :
    Inside (pi op b) t ↔ ∃ u, part op u ∧ Inside b u ∧ move (pi op) u = t := by
  constructor
  · intro h
    cases t with
    | pt x =>
      obtain ⟨u,hu,p,rfl⟩ := pointBelow hb h
      exact ⟨.pt u,hu,p,rfl⟩
    | graph g =>
      obtain ⟨f,hf,p,rfl⟩ := graphBelow hb h
      exact ⟨.graph f,hf,p,rfl⟩
  · rintro ⟨u,hu,p,rfl⟩
    cases u with
    | pt x => exact lt hu p
    | graph f => exact imageHas hb hu p
end
end IBLP.WF030.Narrow

/-! ## Slice -/
/-! Exact restriction of positions and of graph parameters. The larger
    hull is closed downwards everywhere below top. The smaller hull is
    closed downwards below k and then has a nontrivial inverse collapse. -/
namespace IBLP.WF030
open Pos

structure Slice (op : Request) where
  D : Atom → Prop
  closed : Hull op D
  cut : Pos → Pos
  inj : ∀ {x y}, D (.pt x) → D (.pt y) → cut x = cut y → x = y
  order : ∀ {x y}, D (.pt x) → D (.pt y) → (cut x < cut y ↔ x < y)
  exactAt : ∀ {x}, D (.pt x) → ∀ t,
    Inside (cut x) t ↔ ∃ u, D u ∧ Inside x u ∧ move cut u = t

namespace Slice
noncomputable section
open Classical
variable {op : Request}

def narrow (op : Request) : Slice op where
  D := Narrow.part op
  closed := Narrow.closed op
  cut := Narrow.pi op
  inj := Narrow.inj
  order := Narrow.ltIff
  exactAt := Narrow.inside

def cap (op : Request) (x : Pos) := if x = top then Broad.bound op else x

theorem cap_fixed (op : Request) {x : Pos} (h : x < top) : cap op x = x :=
  if_neg (ne h)

theorem capInside {x : Pos} {a : Atom} (h : Inside x a) : move (cap op) a = a := by
  have s : ∀ z : Pos, z < x → z < top := by
    intro z l
    cases z with
    | lo s => exact trans (lo_k s) k_top
    | k => exact k_top
    | hi t => exact hi_top t
    | top => exact (not_top _ l).elim
  cases a with
  | pt y => exact congrArg Atom.pt (cap_fixed op (s _ h))
  | graph g =>
    apply congrArg Atom.graph
    apply imageId
    intro x y e
    have u := (Has.facts h).2 e
    exact ⟨cap_fixed op (s _ u.1),cap_fixed op (s _ u.2)⟩

theorem eitherTop (x : Pos) : x = top ∨ x < top := by
  cases x with
  | lo s => exact .inr (trans (lo_k s) k_top)
  | k => exact .inr k_top
  | hi s => exact .inr (hi_top s)
  | top => exact .inl rfl

def broad (op : Request) : Slice op where
  D := Broad.part op
  closed := Broad.closed op
  cut := cap op
  inj := by
    intro x y a b e
    rcases eitherTop x with rfl|xi <;> rcases eitherTop y with rfl|yi
    · rfl
    · rw [cap_fixed op yi,cap,if_pos rfl] at e
      exact (ne (Broad.bound_iff.mpr ⟨b,yi⟩) e.symm).elim
    · rw [cap_fixed op xi,cap,if_pos rfl] at e
      exact (ne (Broad.bound_iff.mpr ⟨a,xi⟩) e).elim
    · rwa [cap_fixed op xi,cap_fixed op yi] at e
  order := by
    intro x y a b
    rcases eitherTop x with rfl|xi <;> rcases eitherTop y with rfl|yi
    · simp [irrefl]
    · rw [cap_fixed op yi,cap,if_pos rfl]
      exact iff_of_false (asymm (Broad.bound_iff.mpr ⟨b,yi⟩)) (not_top _)
    · rw [cap_fixed op xi,cap,if_pos rfl]
      exact iff_of_true (Broad.bound_iff.mpr ⟨a,xi⟩) xi
    · rw [cap_fixed op xi,cap_fixed op yi]
  exactAt := by
    intro x hx t
    constructor
    · intro e
      suffices Broad.part op t ∧ Inside x t from
        ⟨_,this.1,this.2,capInside this.2⟩
      rcases eitherTop x with rfl|xi
      · rw [cap,if_pos rfl] at e
        exact Broad.inside_iff.mp e
      rw [cap_fixed op xi] at e
      exact ⟨(Broad.inside_iff.mp (Inside.up e (Broad.bound_iff.mpr ⟨hx,xi⟩))).1,e⟩
    · rintro ⟨u,hu,e,rfl⟩
      rw [capInside e]
      rcases eitherTop x with rfl|xi
      · rw [cap,if_pos rfl]; exact Broad.inside_iff.mpr ⟨hu,e⟩
      rwa [cap_fixed op xi]

variable (L : Slice op) {x y a b : Pos} {g : Graph}

def Good : Atom → Prop
  | .pt _ => True
  | .graph h => Tiny h

theorem goodOf {t : Atom} (p : Inside a t) : Good t := by
  cases t with
  | pt => trivial
  | graph => exact (Has.facts p).1

def back (x : Pos) :=
  if h : ∃ y, L.D (.pt y) ∧ L.cut y = x then choose h else x

theorem left (h : L.D (.pt x)) : L.back (L.cut x) = x := by
  have e : ∃ y, L.D (.pt y) ∧ L.cut y = L.cut x := ⟨x,h,rfl⟩
  rw [back,dif_pos e]
  exact L.inj (choose_spec e).1 h (choose_spec e).2

theorem undo {t : Atom} (h : L.D t) (ok : Good t) :
    move L.back (move L.cut t) = t := by
  cases t with
  | pt x => exact congrArg Atom.pt (L.left h)
  | graph g =>
    change Atom.graph (image _ (image _ g)) = _
    rw [imageComp]
    apply congrArg Atom.graph
    apply imageId
    intro x y r
    obtain ⟨a,b⟩ := L.closed.edge h ok r
    exact ⟨L.left a,L.left b⟩

theorem unpoint (hb : L.D (.pt b)) (h : a < L.cut b) :
    L.D (.pt (L.back a)) ∧ L.back a < b ∧ L.cut (L.back a) = a := by
  obtain ⟨u,hu,p,eq⟩ := (L.exactAt hb (.pt a)).mp h
  cases u with
  | graph => contradiction
  | pt x =>
    have e := Atom.pt.inj eq
    change L.cut x = a at e
    rw [←e,L.left hu]
    exact ⟨hu,p,rfl⟩

theorem ungraph (hb : L.D (.pt b)) (h : Has (L.cut b) g) :
    L.D (.graph (image L.back g)) ∧ Has b (image L.back g) ∧
    image L.cut (image L.back g) = g := by
  obtain ⟨u,hu,p,eq⟩ := (L.exactAt hb (.graph g)).mp h
  have rev := L.undo hu (goodOf p)
  rw [eq] at rev
  rw [←rev] at hu p eq
  exact ⟨hu,p,Atom.graph.inj eq⟩

theorem cutHas (hb : L.D (.pt b)) (hg : L.D (.graph g)) (h : Has b g) :
    Has (L.cut b) (image L.cut g) :=
  (L.exactAt hb _).mpr ⟨.graph g,hg,h,rfl⟩

theorem hasIff (hb : L.D (.pt b)) (hg : L.D (.graph g)) (g0 : Tiny g) :
    Has (L.cut b) (image L.cut g) ↔ Has b g := by
  constructor
  · intro w
    have e := (L.ungraph hb w).2.1
    rwa [Atom.graph.inj (L.undo hg g0)] at e
  · exact L.cutHas hb hg

theorem edgeIff (hg : L.D (.graph g)) (sm : Tiny g) (hx : L.D (.pt x)) (hy : L.D (.pt y)) :
    image L.cut g (L.cut x) (L.cut y) ↔ g x y := by
  constructor
  · rintro ⟨a,b,e,p,q⟩
    obtain ⟨na,nb⟩ := L.closed.edge hg sm e
    rwa [L.inj na hx p,L.inj nb hy q] at e
  exact fun p => ⟨_,_,p,rfl,rfl⟩

end
end Slice
end IBLP.WF030

/-! ## Names -/
/-! A finite self-delimiting code over the two sorts of parameters.
    It lets us ask for all atoms of ONE witness, for each finite query. -/
namespace IBLP.WF030

abbrev DomainOfNames := Atom → Prop

class Packet (α : Type) where
  bytes : α → List Atom
  uniq : ∀ {a b : α} {l r : List Atom}, bytes a ++ l = bytes b ++ r → a = b ∧ l = r

open Packet
variable {α β : Type} {D : DomainOfNames}

def Known [Packet α] (D : DomainOfNames) (a : α) := Names D (bytes a)

theorem Names.app {l r : List Atom} : Names D (l ++ r) ↔ Names D l ∧ Names D r := by
  unfold Names
  simp [List.mem_append, or_imp, forall_and]

theorem Names.cons {a : Atom} {l : List Atom} : Names D (a::l) ↔ D a ∧ Names D l := by
  unfold Names
  simp

theorem Names.nil : Names D [] := by simp [Names]

namespace Packet
@[instance_reducible] def via [Packet β] (f : α → β) (inj : ∀ {a b}, f a = f b → a = b) : Packet α where
  bytes a := bytes (f a)
  uniq := by
    intro x y l r e
    obtain ⟨u,v⟩ := Packet.uniq e
    exact ⟨inj u,v⟩

instance : Packet Atom where
  bytes a := [a]
  uniq := by simp
instance : Packet Pos := via Atom.pt (fun e => Atom.pt.inj e)
instance : Packet Graph := via Atom.graph (fun e => Atom.graph.inj e)

def z : Atom := .pt .top
def s : Atom := .pt .k
def unary : Nat → List Atom
  | 0 => [z]
  | n+1 => s :: unary n

instance : Packet Nat where
  bytes := unary
  uniq := by
    intro a b l r h
    induction a generalizing b with
    | zero => cases b <;> simp [unary,s,z] at h ⊢; exact h
    | succ a ih =>
      cases b with
      | zero => simp [unary,s,z] at h
      | succ b =>
        simp only [unary,List.cons_append,List.cons.injEq] at h
        obtain ⟨u,v⟩ := ih h.2
        exact ⟨congrArg Nat.succ u,v⟩

instance : Packet Bool := via (fun b => if b then (1:Nat) else 0)
  (by intro a b e; cases a <;> cases b <;> first | rfl | contradiction)

instance [Packet α] [Packet β] : Packet (α × β) where
  bytes a := bytes a.1 ++ bytes a.2
  uniq := by
    rintro ⟨a,x⟩ ⟨b,y⟩ l r e
    simp only [List.append_assoc] at e
    obtain ⟨rfl,t⟩ := Packet.uniq e
    obtain ⟨rfl,h⟩ := Packet.uniq t
    exact ⟨rfl,h⟩

def word [Packet α] : List α → List Atom
  | [] => [z]
  | a::l => s :: (bytes a ++ word l)

instance [Packet α] : Packet (List α) where
  bytes := word
  uniq := by
    intro a b l r h
    induction a generalizing b with
    | nil => cases b <;> simp [word,s,z] at h ⊢; exact h
    | cons a x ih =>
      cases b with
      | nil => simp [word,s,z] at h
      | cons b y =>
        simp only [word,List.cons_append,List.cons.injEq,List.append_assoc] at h
        obtain ⟨rfl,t⟩ := Packet.uniq h.2
        obtain ⟨rfl,e⟩ := ih t
        exact ⟨rfl,e⟩

instance [Packet α] : Packet (Option α) := via Option.toList
  (by intro a b e; cases a <;> cases b <;> simp_all)

instance : Packet Line := via (fun l => (l.period,l.pts,l.marks))
  (by intro a b h; cases a; cases b; simp_all)

end Packet

@[simp] theorem knownPos (x : Pos) : Known D x ↔ D (.pt x) := by
  change Names D [.pt x] ↔ _
  rw [Names.cons]; exact and_iff_left Names.nil

@[simp] theorem knownGraph (g : Graph) : Known D g ↔ D (.graph g) := by
  change Names D [.graph g] ↔ _
  rw [Names.cons]; exact and_iff_left Names.nil

@[simp] theorem knownPair [Packet α] [Packet β] (a : α) (b : β) :
    Known D (a,b) ↔ Known D a ∧ Known D b := Names.app

structure Base (D : DomainOfNames) : Prop where
  z : D Packet.z
  s : D Packet.s

theorem Hull.finite {f} (h : Hull f D) : Base D := ⟨h.cap,h.base⟩

namespace Base
variable (d : Base D)
include d

theorem num (n : Nat) : Known D n := by
  change Names D (unary n)
  induction n with
  | zero => exact Names.cons.mpr ⟨d.z,Names.nil⟩
  | succ n ih => exact Names.cons.mpr ⟨d.s,ih⟩

theorem flag (b : Bool) : Known D b := d.num (if b then 1 else 0)

theorem list [Packet α] (l : List α) : Known D l ↔ ∀ a ∈ l, Known D a := by
  change Names D (word l) ↔ _
  induction l with
  | nil => exact iff_of_true (Names.cons.mpr ⟨d.z,Names.nil⟩) (by simp)
  | cons a l ih => rw [word,Names.cons,Names.app,ih];simp [d.s,Known]

theorem opt [Packet α] (u : Option α) : Known D u ↔ ∀ a, u = some a → Known D a := by
  change Known D u.toList ↔ _
  rw [d.list]; cases u <;> simp

theorem row (r : Line) : Known D r := by
  change Known D (r.period,r.pts,r.marks)
  exact knownPair _ _ |>.mpr ⟨d.num _,(knownPair _ _).mpr ⟨(d.list _).mpr
    (fun _ _ => d.num _),(d.list _).mpr (fun _ _ => d.num _)⟩⟩

theorem table (t : Diagram) : Known D t := (d.list _).mpr (fun _ _ => d.row _)
end Base

def Answers (D : DomainOfNames) (f : Request) :=
  ∀ n l, Names D l → D (f n l)

def Provided (P : DomainOfNames → Prop) :=
  ∃ f, ∀ D, Answers D f → P D

namespace Provided
variable {P Q : DomainOfNames → Prop}

theorem and (p : Provided P) (q : Provided Q) : Provided (fun D => P D ∧ Q D) := by
  obtain ⟨f,h⟩ := p
  obtain ⟨g,l⟩ := q
  refine ⟨fun n v => if n%2=0 then f (n/2) v else g (n/2) v,?_⟩
  intro D s
  constructor
  · apply h D
    intro n w e
    have r := s (2*n) w e
    simpa only [show 2*n%2=0 by omega,if_true,show 2*n/2=n by omega] using r
  · apply l D
    intro n w e
    have r := s (2*n+1) w e
    simpa only [if_neg (show ¬ (2*n+1)%2=0 by omega),show (2*n+1)/2=n by omega] using r

theorem weaken (p : Provided P) (h : ∀ D, P D → Q D) : Provided Q := by
  obtain ⟨f,k⟩ := p
  exact ⟨f,fun D a => h D (k D a)⟩

theorem seed (l : List Atom) : Provided (fun D => Names D l) := by
  refine ⟨fun n _ => l[n]?.getD z,?_⟩
  intro D s a h
  obtain ⟨i,k,e⟩ := List.getElem_of_mem h
  have r := s i [] Names.nil
  simpa only [List.getElem?_eq_getElem k,Option.getD_some,e] using r

def Gets [Packet α] [Packet β] (R : α → β → Prop) (D : DomainOfNames) :=
  ∀ a, Known D a → ∀ b, R a b → ∃ c, R a c ∧ Known D c

open Classical in
theorem get [Packet α] [Packet β] (R : α → β → Prop) : Provided (Gets R) := by
  let ok := fun (l : List Atom) (b : β) => ∃ a, bytes a=l ∧ R a b
  let pick := fun l => if e : ∃ b, ok l b then bytes (choose e) else []
  refine ⟨fun n l => (pick l)[n]?.getD z,?_⟩
  intro D ans a ha b h
  have e : ∃ t, ok (bytes a) t := ⟨b,a,rfl,h⟩
  obtain ⟨a',same,w⟩ := choose_spec e
  have eq : a'=a := (Packet.uniq (l:=[]) (r:=[]) (by simpa using same)).1
  subst a'
  refine ⟨choose e,w,?_⟩
  intro x hx
  obtain ⟨i,l,t⟩ := List.getElem_of_mem hx
  have u := ans i _ ha
  change D ((pick (bytes a))[i]?.getD z) at u
  rw [show pick (bytes a) = bytes (choose e) from dif_pos e] at u
  simpa only [List.getElem?_eq_getElem l,Option.getD_some,t] using u

theorem both (p : Provided P) (l : List Atom) :
    ∃ f, P (Narrow.part f) ∧ Names (Narrow.part f) l ∧
         P (Broad.part f) ∧ Names (Broad.part f) l := by
  obtain ⟨f,h⟩ := p.and (seed l)
  obtain ⟨u,v⟩ := h _ (fun _ _ => (Narrow.closed f).ask)
  exact ⟨f,u,v,h _ (fun _ _ => (Broad.closed f).ask)⟩
end Provided
end IBLP.WF030

/-! ## Ranks -/
namespace IBLP.WF030

abbrev Rank := Pos × Nat
def prior (a b : Rank) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

theorem rankWF : WellFounded prior := by
  constructor
  rintro ⟨x,i⟩
  induction x using Pos.wf.induction generalizing i with
  | h x ih =>
    induction i using Nat.strongRecOn with
    | ind i earlier =>
      constructor
      rintro ⟨a,j⟩ e
      change a < x ∨ a = x ∧ j < i at e
      rcases e with l|⟨rfl,l⟩
      · exact ih a l j
      · exact earlier j l

def along (f : Pos → Pos) (a : Rank) : Rank := (f a.1,a.2)

theorem knownRank {D : DomainOfNames} (h : Base D) {a : Rank} :
    Known D a ↔ D (.pt a.1) := by
  cases a
  simp [h.num]

namespace Slice
variable {op : Request} (L : Slice op)
theorem rankIff {a b : Rank} (ha : Known L.D a) (hb : Known L.D b) :
    prior (along L.cut a) (along L.cut b) ↔ prior a b := by
  have p := (knownRank L.closed.finite).mp ha
  have q := (knownRank L.closed.finite).mp hb
  have e : L.cut a.1 = L.cut b.1 ↔ a.1 = b.1 := ⟨L.inj p q,congrArg _⟩
  unfold prior
  simp only [along,L.order p q,e]

theorem parent {c b : Rank} (hb : Known L.D b) (e : prior c (along L.cut b)) :
    ∃ a, Known L.D a ∧ prior a b ∧ along L.cut a = c := by
  obtain ⟨x,i⟩ := c
  have q := (knownRank L.closed.finite).mp hb
  have back : ∃ z, L.D (.pt z) ∧ L.cut z = x := by
    rcases e with l|⟨eq,_⟩
    · have u := L.unpoint q (a:=x) l
      exact ⟨_,u.1,u.2.2⟩
    · exact ⟨_,q,eq.symm⟩
  obtain ⟨z,hz,rfl⟩ := back
  have g : Known L.D (z,i) := (knownRank L.closed.finite).mpr hz
  exact ⟨_,g,(L.rankIff g hb).mp e,rfl⟩
end Slice
end IBLP.WF030

/-! ## Arrow -/
/-! The arrows used along a chain of starred heads. Relations are
    extensional; a restriction retains precisely the earlier inputs. -/
namespace IBLP.WF030
open Pos
namespace Pos
instance : LE Pos := ⟨fun a b => a = b ∨ a < b⟩
variable {a b c : Pos}

theorem leRefl (x : Pos) : x ≤ x := Or.inl rfl
theorem leOfLt (p : a < b) : a ≤ b := Or.inr p
theorem ltLe (u : a < b) (v : b ≤ c) : a < c := by
  rcases v with rfl|v
  · exact u
  · exact trans u v
theorem leLt (u : a ≤ b) (v : b < c) : a < c := by
  rcases u with rfl|u
  · exact v
  · exact trans u v
theorem leTrans (u : a ≤ b) (v : b ≤ c) : a ≤ c := by
  rcases u with rfl|u
  · exact v
  · exact leOfLt (ltLe u v)

theorem Has.mono {g : Graph} (p : Has a g) (v : a ≤ b) : Has b g := by
  rcases v with rfl|v
  · exact p
  · exact p.up v

end Pos

def restrict (a : Pos) (g : Graph) : Graph := fun x y => x < a ∧ g x y
def thenG (g h : Graph) : Graph := fun x y => ∃ z, g x z ∧ h z y
def graphOf (a : Pos) (f : Pos → Pos) : Graph := fun x y => x < a ∧ f x = y

structure Functional (a : Pos) (g : Graph) : Prop where
  domain : ∀ {x y}, g x y → x < a
  total : ∀ {x}, x < a → ∃ y, g x y
  right : ∀ {x y z}, g x y → g x z → y = z
  strict : ∀ {x y u v}, g x u → g y v → x < y → u < v

/-- The source is the position of E(w), the target that of w or its
    pending bound. The left pair s,t comes from their immediate parents. -/
structure Arrow (a b s t : Pos) (g : Graph) : Prop extends Functional a g where
  has : Has b g
  entry : g s t
  initial : ∀ {x y}, g x y → s ≤ x → Has y (restrict x g)

variable {a b c x y z u v w s t : Pos} {g h : Graph}

theorem restrictTwice (p : x ≤ a) (g : Graph) : restrict x (restrict a g) = restrict x g := by
  funext z w
  exact propext ⟨fun q => ⟨q.1,q.2.2⟩,fun q => ⟨q.1,ltLe q.1 p,q.2⟩⟩

theorem Functional.restrictSelf (h : Functional a g) : restrict a g = g := by
  funext x y
  exact propext ⟨And.right,fun e => ⟨h.domain e,e⟩⟩

theorem Functional.initial (e : Functional a g) (l : x < a) :
    Functional x (restrict x g) where
  domain r := r.1
  total := by
    intro u u0
    obtain ⟨v,r⟩ := e.total (trans u0 l)
    exact ⟨v,u0,r⟩
  right r q := e.right r.2 q.2
  strict r q := e.strict r.2 q.2

theorem Arrow.lt (e : Arrow a b s t g) (p : g x y) : y < b := (e.has.facts.2 p).2

theorem Arrow.up (e : Arrow a b s t g) (l : b ≤ c) : Arrow a c s t g :=
  { e with has := e.has.mono l }

theorem Arrow.piece (e : Arrow a b s t g) (p : g x y) (sx : s < x) :
    Arrow x y s t (restrict x g) where
  toFunctional := e.toFunctional.initial (e.domain p)
  has := e.initial p (leOfLt sx)
  entry := ⟨sx,e.entry⟩
  initial := by
    intro a' b' q r
    rw [restrictTwice (leOfLt q.1)]
    exact e.initial q.2 r

theorem Arrow.between (e : Arrow a b s t g) (p : g x y) (r : s ≤ x)
    (q : g u v) (l : x < u) : Arrow u v x y (restrict u g) where
  toFunctional := e.toFunctional.initial (e.domain q)
  has := e.initial q (leOfLt (leLt r l))
  entry := ⟨l,p⟩
  initial := by
    intro a' b' m j
    rw [restrictTwice (leOfLt m.1)]
    exact e.initial m.2 (leTrans r j)

theorem Arrow.later (e : Arrow a b s t g) (p : g x y) (r : s ≤ x) :
    Arrow a b x y g :=
  { e with entry := p, initial := fun h m => e.initial h (leTrans r m) }

theorem thenAssoc (f g h : Graph) : thenG (thenG f g) h = thenG f (thenG g h) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨_,⟨z,p,q⟩,r⟩
    exact ⟨_,p,_,q,r⟩
  · rintro ⟨_,p,_,q,r⟩
    exact ⟨_,⟨_,p,q⟩,r⟩

theorem thenRestrict (g h : Graph) (x : Pos) :
    thenG (restrict x g) h = restrict x (thenG g h) := by
  funext a b
  apply propext
  constructor
  · rintro ⟨c,⟨l,p⟩,q⟩
    exact ⟨l,c,p,q⟩
  · rintro ⟨l,c,p,q⟩
    exact ⟨c,⟨l,p⟩,q⟩

theorem thenInitial (h : Graph) (r : ∀ {a b}, g a b → b < x) :
    thenG g (restrict x h) = thenG g h := by
  funext a b
  apply propext
  constructor
  · rintro ⟨c,p,_,q⟩
    exact ⟨c,p,q⟩
  · rintro ⟨c,p,q⟩
    exact ⟨c,p,r p,q⟩

theorem thenBoth (h : Graph) (e : Functional a g) (r : g x y) :
    thenG (restrict x g) (restrict y h) = restrict x (thenG g h) :=
  (thenInitial h (fun q => e.strict q.2 r q.1)).trans (thenRestrict _ _ _)

theorem graphInitial (p : x ≤ a) (f : Pos → Pos) :
    restrict x (graphOf a f) = graphOf x f := restrictTwice p (fun v w => f v = w)

theorem graphFunctional {f : Pos → Pos} (m : ∀ {x y}, x < y → y < a → f x < f y) :
    Functional a (graphOf a f) where
  domain r := r.1
  total h := ⟨_,h,rfl⟩
  right p q := p.2.symm.trans q.2
  strict := by rintro x y _ _ ⟨_,rfl⟩ ⟨l,rfl⟩ e; exact m e l

theorem imageThen (f : Pos → Pos) {a : Pos} (bound : ∀ {x y}, g x y → y < a)
    (fixed : ∀ {x y}, g x y → f x = x) :
    thenG g (graphOf a f) = image f g := by
  funext x y
  apply propext
  constructor
  · rintro ⟨v,p,_,rfl⟩
    exact ⟨_,_,p,fixed p,rfl⟩
  · rintro ⟨u,v,p,rfl,rfl⟩
    rw [fixed p]
    exact ⟨v,p,bound p,rfl⟩

end IBLP.WF030

/-! ## MapSlice -/
/-! Preservation and reflection for a labelled arrow.  Totality is the
    universal condition for which it is essential to pick counterexamples. -/
namespace IBLP.WF030
open Pos

def Ends (D : DomainOfNames) (g : Graph) : Prop :=
  ∀ ⦃x y⦄, g x y → D (.pt x) ∧ D (.pt y)

def gap (a : Pos × Graph) (x : Pos) : Prop := x < a.1 ∧ ¬ ∃ y, a.2 x y
def subquery (a : Pos × Graph) (g : Graph) : Prop := restrict a.1 a.2 = g
def Checks (D : DomainOfNames) := Provided.Gets gap D ∧ Provided.Gets subquery D
theorem checks : Provided Checks := (Provided.get gap).and (Provided.get subquery)

namespace Slice
variable {op : Request} (L : Slice op)
variable {g h : Graph} {a b x y u v s t : Pos}

theorem orderLe (ha : L.D (.pt a)) (hb : L.D (.pt b)) :
    L.cut a ≤ L.cut b ↔ a ≤ b :=
  or_congr ⟨L.inj ha hb,congrArg _⟩ (L.order ha hb)

theorem ends (hg : L.D (.graph g)) (sm : Tiny g) : Ends L.D g :=
  fun _ _ e => L.closed.edge hg sm e

theorem endsId (hg : Ends L.D g) : image L.back (image L.cut g) = g := by
  rw [imageComp]; exact imageId (fun _ _ p => ⟨L.left (hg p).1,L.left (hg p).2⟩)

theorem imageIff (hg : Ends L.D g) (hh : Ends L.D h) :
    image L.cut g = image L.cut h ↔ g = h := by
  constructor
  · intro e
    exact (L.endsId hg).symm.trans ((congrArg (image L.back) e).trans (L.endsId hh))
  · exact congrArg _

theorem imageRestrict (hg : Ends L.D g) (hx : L.D (.pt x)) :
    image L.cut (restrict x g) = restrict (L.cut x) (image L.cut g) := by
  funext y z
  apply propext
  constructor
  · rintro ⟨a,b,⟨p,e⟩,rfl,rfl⟩
    exact ⟨(L.order (hg e).1 hx).mpr p,_,_,e,rfl,rfl⟩
  · rintro ⟨p,a,b,e,rfl,rfl⟩
    exact ⟨_,_,⟨(L.order (hg e).1 hx).mp p,e⟩,rfl,rfl⟩

theorem imagePair (hg : Ends L.D g) (hh : Ends L.D h) :
    image L.cut (thenG g h) = thenG (image L.cut g) (image L.cut h) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨a,b,⟨z,p,q⟩,rfl,rfl⟩
    exact ⟨_,⟨_,_,p,rfl,rfl⟩,_,_,q,rfl,rfl⟩
  · rintro ⟨z,⟨a,b,p,rfl,rfl⟩,c,d,q,e,rfl⟩
    cases L.inj (hh q).1 (hg p).2 e
    exact ⟨_,_,⟨_,p,q⟩,rfl,rfl⟩

theorem funcIff (hs : Checks L.D) (ha : L.D (.pt a)) (kg : L.D (.graph g)) (sm : Tiny g) :
    Functional (L.cut a) (image L.cut g) ↔ Functional a g := by
  have hg := L.ends kg sm
  constructor
  · intro v
    constructor
    · intro x y r
      exact (L.order (hg r).1 ha).mp (v.domain ⟨_,_,r,rfl,rfl⟩)
    · intro x l
      apply Classical.byContradiction
      intro miss
      obtain ⟨z,⟨hz,m⟩,kz⟩ := hs.1 (a,g) (by simp [ha,kg]) x ⟨l,miss⟩
      have name := (knownPos _).mp kz
      obtain ⟨_,w,t,r,p,_⟩ := v.total ((L.order name ha).mpr hz)
      cases L.inj (hg r).1 name p
      exact m ⟨_,r⟩
    · intro x y z p q
      exact L.inj (hg p).2 (hg q).2 (v.right ⟨_,_,p,rfl,rfl⟩ ⟨_,_,q,rfl,rfl⟩)
    · intro x y u w p q l
      exact (L.order (hg p).2 (hg q).2).mp (v.strict ⟨_,_,p,rfl,rfl⟩ ⟨_,_,q,rfl,rfl⟩
        ((L.order (hg p).1 (hg q).1).mpr l))
  · intro v
    constructor
    · rintro _ _ ⟨x,y,r,rfl,rfl⟩
      exact (L.order (hg r).1 ha).mpr (v.domain r)
    · intro x l
      obtain ⟨_,p,eq⟩ := L.unpoint ha l
      obtain ⟨y,r⟩ := v.total p
      exact ⟨_,_,_,r,eq,rfl⟩
    · rintro _ _ _ ⟨x,y,p,rfl,rfl⟩ ⟨a,b,q,e,rfl⟩
      cases L.inj (hg q).1 (hg p).1 e
      exact congrArg _ (v.right p q)
    · rintro _ _ _ _ ⟨x,y,p,rfl,rfl⟩ ⟨a,b,q,rfl,rfl⟩ l
      exact (L.order (hg p).2 (hg q).2).mpr (v.strict p q ((L.order (hg p).1 (hg q).1).mp l))

theorem initialIff (hs : Checks L.D) (hx : L.D (.pt x)) (hy : L.D (.pt y))
    (kg : L.D (.graph g)) (sm : Tiny g) :
    Has (L.cut y) (restrict (L.cut x) (image L.cut g)) ↔ Has y (restrict x g) := by
  rw [←L.imageRestrict (L.ends kg sm) hx]
  obtain ⟨h,eq,kh⟩ := hs.2 (x,g) (by simp [hx,kg]) (restrict x g) rfl
  change restrict x g = h at eq
  subst h
  apply L.hasIff hy ((knownGraph _).mp kh)
  obtain ⟨v,hv⟩ := sm
  exact ⟨v,fun p => hv p.2⟩

theorem arrowIff (hs : Checks L.D) (ha : L.D (.pt a)) (hb : L.D (.pt b))
    (ks : L.D (.pt s)) (kt : L.D (.pt t)) (kg : L.D (.graph g)) (sm : Tiny g) :
    Arrow (L.cut a) (L.cut b) (L.cut s) (L.cut t) (image L.cut g) ↔ Arrow a b s t g := by
  have hg := L.ends kg sm
  constructor
  · intro r
    refine ⟨(L.funcIff hs ha kg sm).mp r.toFunctional,(L.hasIff hb kg sm).mp r.has,
      (L.edgeIff kg sm ks kt).mp r.entry,?_⟩
    intro x y p l
    obtain ⟨hx,hy⟩ := hg p
    exact (L.initialIff hs hx hy kg sm).mp
      (r.initial ⟨_,_,p,rfl,rfl⟩ ((L.orderLe ks hx).mpr l))
  · intro r
    refine ⟨(L.funcIff hs ha kg sm).mpr r.toFunctional,(L.hasIff hb kg sm).mpr r.has,
      (L.edgeIff kg sm ks kt).mpr r.entry,?_⟩
    rintro _ _ ⟨x,y,p,rfl,rfl⟩ l
    obtain ⟨hx,hy⟩ := hg p
    exact (L.initialIff hs hx hy kg sm).mpr
      (r.initial p ((L.orderLe ks hx).mp l))

end Slice

theorem Ends.comp {D} {g h : Graph} (a : Ends D g) (b : Ends D h) : Ends D (thenG g h) := by
  rintro _ _ ⟨_,p,q⟩
  exact ⟨(a p).1,(b q).2⟩

theorem Ends.part {D} {g : Graph} (a : Ends D g) (x : Pos) : Ends D (restrict x g) :=
  fun _ _ p => a p.2

end IBLP.WF030

/-! ## Across -/
/-! The two specializations of a slice.  The inverse of the small
    collapse provides *one* function with all required restrictions. -/
namespace IBLP.WF030
open Pos
noncomputable section
namespace Slice
variable {op : Request} (L : Slice op) {a b x y : Pos} {g : Graph}

theorem backOrder (hb : L.D (.pt b)) (lt : y < L.cut b) (p : x < y) :
    L.back x < L.back y := by
  obtain ⟨h,_,e⟩ := L.unpoint hb (trans p lt)
  obtain ⟨k,_,d⟩ := L.unpoint hb lt
  rwa [←L.order h k,e,d]

theorem backId (hb : L.D (.pt b)) (p : x < L.cut b)
    (f : ∀ a, a < b → L.cut a = a) : L.back x = x :=
  let z := L.unpoint hb p
  (f _ z.2.1).symm.trans z.2.2

theorem cutFix {t : Atom} (hb : L.D (.pt b)) (ht : L.D t) (p : Inside b t)
    (f : ∀ a, a < b → L.cut a = a) :
    Inside (L.cut b) t ∧ move L.cut t = t := by
  have e : move L.cut t = t := by
    cases t with
    | pt y => exact congrArg Atom.pt (f _ p)
    | graph h => exact congrArg Atom.graph (imageId (fun _ _ r =>
        ⟨f _ ((Has.facts p).2 r).1,f _ ((Has.facts p).2 r).2⟩))
  exact ⟨(L.exactAt hb _).mpr ⟨_,ht,p,e⟩,e⟩

def Flat (b : Pos) := L.D (.pt b) ∧ L.cut b < b ∧ ∀ a, a < b → L.cut a = a

theorem highFlat (op : Request) : (broad op).Flat top :=
  ⟨(Broad.closed op).cap,by change cap op top < _; rw [cap,if_pos rfl]; exact Broad.lt_top op,fun _ => cap_fixed op⟩

theorem lowFlat (op : Request) : (narrow op).Flat k :=
  ⟨(Narrow.closed op).base,Narrow.small _ _,fun _ => Narrow.fixed op⟩

theorem flatPt (f : L.Flat b) (p : x < L.cut b) :
    L.D (.pt x) ∧ L.cut x = x ∧ L.back x = x := by
  have e := L.backId f.1 p f.2.2
  have q := L.unpoint f.1 p
  rw [e] at q
  exact ⟨q.1,q.2.2,e⟩

theorem flatGraph (f : L.Flat b) (p : Has (L.cut b) g) :
    L.D (.graph g) ∧ image L.cut g = g ∧ image L.back g = g := by
  have e := imageId (g:=g) (f:=L.back) (fun _ _ r =>
    ⟨(L.flatPt f (p.facts.2 r).1).2.2,(L.flatPt f (p.facts.2 r).2).2.2⟩)
  have q := L.ungraph f.1 p
  rw [e] at q
  exact ⟨q.1,q.2.2,e⟩

end Slice

namespace Across
variable (f : Request)
abbrev L := Slice.narrow f
abbrev δ := (L f).cut k
abbrev θ := (L f).cut top
abbrev j := (L f).back
variable {x y z : Pos} {g : Graph}

theorem gap : δ f < θ f := ((L f).order (L f).closed.base (L f).closed.cap).mpr k_top
theorem below : θ f < k := Narrow.small _ _
theorem rise : j f (δ f) = k := (L f).left (L f).closed.base
theorem fix (p : x < δ f) : j f x = x := ((L f).flatPt (Slice.lowFlat _) p).2.2

theorem inside (p : x < θ f) :
    (L f).D (.pt (j f x)) ∧ j f x < top ∧ (L f).cut (j f x) = x :=
  (L f).unpoint (L f).closed.cap p

theorem inc (p : x < y) (q : y < θ f) : j f x < j f y :=
  (L f).backOrder (L f).closed.cap q p

theorem high (p : δ f ≤ x) (q : x < θ f) : k ≤ j f x := by
  rcases p with rfl|p
  · exact .inl (rise f).symm
  · have u := inc f p q
    rw [rise] at u
    exact leOfLt u

theorem more (p : δ f ≤ x) (q : x < θ f) : x < j f x :=
  ltLe (trans q (below f)) (high f p q)

def double : Slot → Pos
  | .down a _ => Narrow.value f a
  | s => Narrow.pi f (Narrow.value f (match s with | .mark a _ => a | _ => s))

theorem small (p : x ≤ θ f) : Tiny (graphOf x (j f)) := by
  refine ⟨double f,?_⟩
  rintro u _ ⟨h,rfl⟩
  have info := inside f (ltLe h p)
  let i := Narrow.idx f (.pt (j f u))
  have v : Narrow.value f i = j f u := Narrow.atIndex f info.1
  refine ⟨⟨.mark i i,?_⟩,⟨.down i i,v⟩⟩
  exact (congrArg (Narrow.pi f) v).trans info.2.2

theorem code (p : δ f ≤ x) (q : x < θ f) : Has (j f x) (graphOf x (j f)) := by
  refine Or.inr ⟨fun h => irrefl _ (leLt (high f p q) h),small f (leOfLt q),?_⟩
  rintro _ _ ⟨h,rfl⟩
  exact ⟨trans h (more f p q),inc f h q⟩

theorem arrow (p : δ f ≤ x) (q : x < y) (r : y < θ f) :
    Arrow y (j f y) x (j f x) (graphOf y (j f)) where
  toFunctional := graphFunctional (fun h l => inc f h (trans l r))
  has := code f (leOfLt (leLt p q)) r
  entry := ⟨q,rfl⟩
  initial := by
    rintro u _ ⟨h,rfl⟩ l
    rw [graphInitial (leOfLt h)]
    exact code f (leTrans p l) (trans h r)

theorem graph (p : x < θ f) (h : Has x g) :
    (L f).D (.graph (image (j f) g)) ∧ Has (j f x) (image (j f) g) ∧
    image (L f).cut (image (j f) g) = g := by
  have info := inside f p
  have e : Has ((L f).cut (j f x)) g := by rw [info.2.2]; exact h
  exact (L f).ungraph info.1 e
end Across
end
end IBLP.WF030

/-! ## Defense -/
/-! # Safety under extension tests with a choice of reply

The bound is used only to call the predicate on an earlier supplier.
A failure is a well-founded tree. Each internal vertex specifies one
permitted query, and *every* possible reply must fail at a child.
All recursion is on positive inductive types or on rankWF.
-/
namespace IBLP.WF030

structure Game where
  State : Type
  coding : Packet State
  Key : Type
  numbering : Packet Key
  finite : ∀ {D}, Base D → ∀ v : Key, Known D v
  within : Rank → State → Prop
  safe : State → Prop
  query : State → Rank → State → Key → Prop
  reply : State → Rank → State → Key → State → Prop
  earlier : ∀ {b s a u k}, within b s → query s a u k → within a u → prior a b
  stays : ∀ {b s a u k t}, within b s → query s a u k → within a u →
          reply s a u k t → within b t

attribute [instance] Game.coding Game.numbering

namespace Game
variable (G : Game)

inductive Tree (G : Game) where
  | leaf
  | ask (a : Rank) (u : G.State) (k : G.Key) (child : G.State → Tree G)

abbrev Rule (G : Game) (b : Rank) := (a : Rank) → prior a b → G.State → Prop

def fails (b : Rank) (rec : G.Rule b) : G.Tree → G.State → Prop
  | .leaf, s => ¬ G.safe s
  | .ask a u k child, s =>
    (∃ e : prior a b, G.query s a u k ∧ rec a e u) ∧
      ∀ t, G.reply s a u k t → fails b rec (child t) t

def clause (b : Rank) (rec : G.Rule b) (s : G.State) :=
  G.within b s ∧ ∀ d, ¬ G.fails b rec d s

noncomputable def Win : Rank → G.State → Prop :=
  rankWF.fix (C := fun _ => G.State → Prop) G.clause

def bad (b : Rank) (d : G.Tree) (s : G.State) :=
  G.fails b (fun a _ => G.Win a) d s

theorem win_iff (b : Rank) (s : G.State) :
    G.Win b s ↔ G.within b s ∧ ∀ d, ¬ G.bad b d s := by
  change rankWF.fix (C := fun _ => G.State → Prop) G.clause b s ↔ _
  rw [WellFounded.fix_eq]
  exact Iff.rfl

theorem bad_nil {b : Rank} {s : G.State} :
    G.bad b .leaf s ↔ ¬ G.safe s := by rw [bad,fails]

theorem bad_step {b a : Rank} {s u : G.State} {k : G.Key} {f : G.State → G.Tree} :
    G.bad b (.ask a u k f) s ↔
       (∃ _e : prior a b, G.query s a u k ∧ G.Win a u) ∧
       ∀ t, G.reply s a u k t → G.bad b (f t) t := by rw [bad,fails];rfl

def Move (s : G.State) (a : Rank) (u : G.State) (k : G.Key) :=
  G.query s a u k ∧ G.Win a u

variable {G} {a b c : Rank} {s u t : G.State} {k : G.Key}

theorem Win.room (h : G.Win b s) : G.within b s := ((G.win_iff _ _).mp h).1
theorem Win.good (h : G.Win b s) : G.safe s := by
  apply Classical.byContradiction
  exact fun p => ((G.win_iff _ _).mp h).2 .leaf ((G.bad_nil).mpr p)

theorem Move.before (p : G.Move s a u k) (w : G.within b s) : prior a b :=
  G.earlier w p.1 p.2.room

theorem Move.after (p : G.Move s a u k) (w : G.within b s)
    (r : G.reply s a u k t) : G.within b t := G.stays w p.1 p.2.room r

/-- A single reply suffices even if there are infinitely many different
    future challenges. Otherwise the counterexamples form a failure tree. -/
theorem Win.answer (h : G.Win b s) (p : G.Move s a u k) :
    ∃ t, G.reply s a u k t ∧ G.Win b t := by
  classical
  apply Classical.byContradiction
  intro no
  have F : ∀ t, ∃ d, G.reply s a u k t → G.bad b d t := by
    intro t
    by_cases ht : G.reply s a u k t
    · apply Classical.byContradiction
      intro l
      exact no ⟨t,ht,(G.win_iff _ _).mpr ⟨p.after h.room ht,fun d w => l ⟨d,fun _ => w⟩⟩⟩
    exact ⟨.leaf,fun e => (ht e).elim⟩
  apply ((G.win_iff _ _).mp h).2 (.ask a u k (fun t => Classical.choose (F t)))
  exact (G.bad_step).mpr ⟨⟨p.before h.room,p⟩,fun t => Classical.choose_spec (F t)⟩

/-- The invariant may include states which already win. -/
theorem establish (P : G.State → Prop) (good : ∀ s, P s → G.safe s)
    (defend : ∀ s, P s → ∀ a u k, G.Move s a u k →
       ∃ t, G.reply s a u k t ∧ (P t ∨ G.Win b t)) (w : G.within b s) (h : P s) :
    G.Win b s := by
  refine (G.win_iff _ _).mpr ⟨w,?_⟩
  intro d
  induction d generalizing s with
  | leaf => exact fun p => (G.bad_nil.mp p) (good _ h)
  | ask a u k _ ih =>
    intro e
    obtain ⟨⟨_,q,v⟩,all⟩ := G.bad_step.mp e
    have p : G.Move s a u k := ⟨q,v⟩
    obtain ⟨t,r,d|g⟩ := defend s h a u k p
    · exact ih t (p.after w r) d (all t r)
    · exact ((G.win_iff _ _).mp g).2 _ (all t r)

theorem Win.rebound (p : G.Win b s) (w : G.within c s) : G.Win c s :=
  establish (G.Win b) (fun _ v => v.good) (by
    intro s h a u k m
    obtain ⟨t,r,z⟩ := h.answer m
    exact ⟨t,r,.inl z⟩) w p

theorem Win.project {R : G.State → G.State → Prop} (p : G.Win b s) (w : G.within c t)
    (h : R s t) (same : ∀ {s t}, R s t → G.safe s → G.safe t)
    (back : ∀ {s t a u k}, R s t → G.Win b s → G.Move t a u k →
      ∃ s' t', G.Win b s' ∧ G.reply t a u k t' ∧ R s' t') :
    G.Win c t := by
  refine establish (fun t => ∃ s, G.Win b s ∧ R s t) ?_ ?_ w ⟨_,p,h⟩
  · rintro _ ⟨_,z,l⟩
    exact same l z.good
  · rintro t ⟨s,z,l⟩ a u k m
    obtain ⟨x,y,q,e,r⟩ := back l z m
    exact ⟨y,e,.inl ⟨x,q,r⟩⟩

end Game
end IBLP.WF030

/-! ## DefenseReflect -/
/-! Reflection for branching tests. Only finite histories are named.
    Neither all branches of an attack tree nor all answering strategies
    are assumed to be present in the hull. -/
namespace IBLP.WF030.Game
variable (G : Game)
open Classical
noncomputable section
def pick (b : Rank) (s : G.State) : G.Tree :=
  if h : ∃ d, G.bad b d s then choose h else .leaf

def seek (d : G.Tree) (t : G.State) : G.Tree :=
  match d with
  | .leaf => .leaf
  | .ask _ _ _ f => f t

def view (q : Rank × G.State × List G.State) :=
  q.2.2.foldl G.seek (G.pick q.1 q.2.1)

def problem (q : Rank × G.State × List G.State) (p : Rank × G.State) :=
  ∃ k f, G.view q = .ask p.1 p.2 k f

def solution (p : Rank × G.State × Rank × G.State × G.Key) (t : G.State) :=
  G.reply p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 t ∧ G.Win p.1 t

def Closed (D : DomainOfNames) :=
  Provided.Gets G.problem D ∧ Provided.Gets G.solution D

theorem closed : Provided G.Closed :=
  (Provided.get G.problem).and (Provided.get G.solution)

variable {G} {op : Request}

/-- The four logical tests on three named states, stripped of recursion. -/
structure Map (G : Game) (L : Slice op) where
  down : G.State → G.State
  lower : ∀ {b s}, Known L.D b → Known L.D s → G.within b s →
      G.within (along L.cut b) (down s)
  raise : ∀ {b t}, Known L.D b → G.within (along L.cut b) t →
      ∃ s, Known L.D s ∧ G.within b s ∧ down s = t
  safe : ∀ {b s}, Known L.D b → Known L.D s → G.within b s →
      (G.safe s ↔ G.safe (down s))
  test : ∀ {b s a u k}, Known L.D b → Known L.D s → G.within b s →
      Known L.D a → Known L.D u → G.within a u →
      (G.query s a u k ↔ G.query (down s) (along L.cut a) (down u) k)
  ans : ∀ {b s a u k t}, Known L.D b → Known L.D s → G.within b s →
      Known L.D a → Known L.D u → G.within a u →
      Known L.D t → G.within b t →
      (G.reply s a u k t ↔ G.reply (down s) (along L.cut a) (down u) k (down t))

namespace Map
variable {L : Slice op} (M : G.Map L) {b : Rank} {s t : G.State}

def IH (M : G.Map L) (b : Rank) :=
  ∀ a, prior a b → Known L.D a → ∀ u, Known L.D u → G.within a u →
    (G.Win a u ↔ G.Win (along L.cut a) (M.down u))

theorem toSmall (closed : G.Closed L.D) (hb : Known L.D b) (ih : M.IH b)
    (ks : Known L.D s) (p : G.Win b s) : G.Win (along L.cut b) (M.down s) := by
  let P := fun t => ∃ s, Known L.D s ∧ G.Win b s ∧ M.down s = t
  refine establish P ?_ ?_ (M.lower hb ks p.room) ⟨_,ks,p,rfl⟩
  · rintro _ ⟨w,n,g,rfl⟩
    exact (M.safe hb n g.room).mp g.good
  · rintro _ ⟨w,n,g,rfl⟩ c v k m
    obtain ⟨a,na,lt,rfl⟩ := L.parent hb (m.before (M.lower hb n g.room))
    obtain ⟨u,nu,z,rfl⟩ := M.raise na m.2.room
    have mv : G.Move w a u k :=
      ⟨(M.test hb n g.room na nu z).mpr m.1,(ih a lt na u nu z).mpr m.2⟩
    obtain ⟨t,r,h⟩ := g.answer mv
    have ke : Known L.D (b,w,a,u,k) :=
      (knownPair _ _).mpr ⟨hb,(knownPair _ _).mpr ⟨n,(knownPair _ _).mpr
        ⟨na,(knownPair _ _).mpr ⟨nu,G.finite L.closed.finite _⟩⟩⟩⟩
    obtain ⟨t',⟨r',h'⟩,kt'⟩ := closed.2 _ ke t ⟨r,h⟩
    exact ⟨_,(M.ans hb n g.room na nu z kt' h'.room).mp r',.inl ⟨_,kt',h',rfl⟩⟩

theorem fromSmall (closed : G.Closed L.D) (hb : Known L.D b) (ih : M.IH b)
    (ks : Known L.D s) (bs : G.within b s) (p : G.Win (along L.cut b) (M.down s)) :
    G.Win b s := by
  refine (G.win_iff _ _).mpr ⟨bs,?_⟩
  intro d e
  have start : G.bad b (G.pick b s) s := by
    have pos : ∃ d, G.bad b d s := ⟨_,e⟩
    rw [pick,dif_pos pos]; exact choose_spec pos
  suffices h : ∀ d, ∀ l : List G.State, Known L.D l → G.view (b,s,l) = d →
      ∀ w, Known L.D w → G.within b w → G.Win (along L.cut b) (M.down w) → ¬ G.bad b d w by
    exact h _ [] ((L.closed.finite.list _).mpr (by simp)) rfl s ks bs p start
  intro d
  induction d with
  | leaf =>
    intro l kl eq w kw bw g fail
    exact (G.bad_nil.mp fail) ((M.safe hb kw bw).mpr g.good)
  | ask a u k f next =>
    intro l kl eq w kw bw g fail
    obtain ⟨⟨lt,q,h⟩,every⟩ := G.bad_step.mp fail
    have ke : Known L.D (b,s,l) :=
      (knownPair _ _).mpr ⟨hb,(knownPair _ _).mpr ⟨ks,kl⟩⟩
    obtain ⟨⟨a',u'⟩,⟨k',f',found⟩,nn⟩ := closed.1 _ ke (a,u) ⟨k,f,eq⟩
    rw [eq] at found
    injection found with aE uE kE fE
    change a = a' at aE
    change u = u' at uE
    subst a' u'
    obtain ⟨na,nu⟩ := (knownPair _ _).mp nn
    have m : G.Move (M.down w) (along L.cut a) (M.down u) k :=
      ⟨(M.test hb kw bw na nu h.room).mp q,(ih a lt na u nu h.room).mp h⟩
    obtain ⟨t,r,v⟩ := g.answer m
    obtain ⟨x,nx,bx,rfl⟩ := M.raise hb v.room
    have step := (M.ans hb kw bw na nu h.room nx bx).mpr r
    have know : Known L.D (l++[x]) := by
      rw [L.closed.finite.list]
      intro y hy
      rcases List.mem_append.mp hy with p|p
      · exact (L.closed.finite.list _).mp kl y p
      · rw [List.mem_singleton.mp p]; exact nx
    have found : G.view (b,s,l++[x])=f x := by
      change (l++[x]).foldl G.seek (G.pick b s)=_
      rw [List.foldl_append]
      change G.seek (G.view (b,s,l)) x=_
      rw [eq];rfl
    exact next x _ know found x nx bx v (every x step)

theorem win (closed : G.Closed L.D) :
    ∀ b, Known L.D b → ∀ s, Known L.D s → G.within b s →
       (G.Win b s ↔ G.Win (along L.cut b) (M.down s)) := by
  intro b
  induction b using rankWF.induction with
  | h b ih =>
    intro hb s ks bs
    exact ⟨M.toSmall closed hb ih ks, M.fromSmall closed hb ih ks bs⟩

end Map

/-- Extra finite constraints on the simultaneous reflection of a state. -/
structure Spec (G : Game) where
  Arg : Type
  coding : Packet Arg
  push : (Pos → Pos) → Arg → Arg
  want : Rank → Arg → G.State → Prop

attribute [instance] Spec.coding

def Spec.search (F : Spec G) (p : Rank × F.Arg) (s : G.State) :=
  G.Win p.1 s ∧ F.want p.1 p.2 s

structure Model (F : Spec G) (L : Slice op) extends G.Map L where
  ok : G.Closed L.D
  select : Provided.Gets F.search L.D
  keep : ∀ {b p s}, Known L.D b → Known L.D p → Known L.D s → G.within b s →
    F.want b p s → F.want (along L.cut b) (F.push L.cut p) (down s)

variable {L : Slice op} {F : Spec G}

theorem Model.reflect (M : Model F L) {b : Rank} (hb : Known L.D b)
    {p : F.Arg} (hp : Known L.D p) {s : G.State}
    (g : G.Win b s) (w : F.want b p s) :
    ∃ t, G.Win (along L.cut b) t ∧ F.want (along L.cut b) (F.push L.cut p) t := by
  obtain ⟨u,⟨gu,r⟩,k⟩ := M.select (b,p) ((knownPair _ _).mpr ⟨hb,hp⟩) s ⟨g,w⟩
  exact ⟨_,(M.win M.ok b hb u k gu.room).mp gu, M.keep hb hp k gu.room r⟩

theorem supply (F : Spec G) {P : DomainOfNames → Prop} (ready : Provided P)
    (make : ∀ {f : Request} (A : Slice f),
      P A.D → G.Closed A.D → Provided.Gets F.search A.D → Model F A) (seed : List Atom) :
    ∃ f, Nonempty (Model F (.narrow f)) ∧ Names (Narrow.part f) seed ∧
         Nonempty (Model F (.broad f)) ∧ Names (Broad.part f) seed := by
  obtain ⟨f,⟨p,h,w⟩,n,⟨p',h',w'⟩,n'⟩ :=
    (ready.and (G.closed.and (Provided.get F.search))).both seed
  exact ⟨f,⟨make _ p h w⟩,n,⟨make _ p' h' w'⟩,n'⟩

end
end IBLP.WF030.Game

/-! ## Board -/
/-! # Marked routes

A node records the exit, including the optional outgoing hot edge.
The same representation handles an edge with a real child and the
pending edge at the end of a route. Data off the route use the value
at zero. Thus functions of the address commute with every relabelling.
-/
namespace IBLP.WF030
open Pos
noncomputable section
open Classical

instance : Packet Prop := Packet.via (fun p => decide p)
  (by intro a b h; exact propext (by simpa using congrArg (· = true) h))

theorem Base.truth {D} (d : Base D) (p : Prop) : Known D p := d.flag (decide p)

/-- Restrict an arbitrary function to a finite sample, including address zero. -/
def sample {α : Type} (N : Nat) (f : Nat → α) :=
  (List.range (N+1)).map f

theorem sample_eq {α : Type} {N} {f g : Nat → α}
    (e : sample N f = sample N g) {x : Nat} (h : x ≤ N) : f x = g x := by
  have k := congrArg (fun l : List α => l[x]?) e
  simpa [sample,List.getElem?_map,List.getElem?_range,show x < N+1 by omega] using k

theorem Base.finiteSample {α : Type} [Packet α] {D} (d : Base D) (N) (v : Nat → α) :
    Known D (sample N v) ↔ ∀ i, i ≤ N → Known D (v i) := by
  simp [sample,d.list,List.mem_map,Nat.lt_succ_iff]

structure Node where
  pos : Pos
  slot : Nat
  start : Prop
  out : Option (Nat × Graph) := none

def zeroG : Graph := fun _ _ => False

@[simp] theorem imageZero (f : Pos → Pos) : image f zeroG = zeroG := by
  funext a b; apply propext; simp [image,zeroG]

theorem tinyZero : Tiny zeroG := ⟨fun _ => k,fun h => False.elim h⟩

namespace Node
variable (n : Node)

def hot := n.out ≠ none
def rho := (n.out.getD (0,zeroG)).1
def J := (n.out.getD (0,zeroG)).2
def rank : Rank := (n.pos,n.slot)
def push (f : Pos → Pos) : Node :=
  { n with pos := f n.pos, out := n.out.map (fun t => (t.1,image f t.2)) }

theorem out_eq (h : n.hot) : n.out = some (n.rho,n.J) := by
  unfold hot at h
  unfold rho J
  cases h' : n.out <;> simp_all

theorem cold (h : ¬n.hot) : n.out = none := Classical.byContradiction h
theorem coldG (h : ¬n.hot) : n.J = zeroG := by rw [J,n.cold h];rfl

instance : Packet Node := Packet.via (fun n => (n.pos,n.slot,n.start,n.out))
  (by intro a b e; cases a; cases b; simp_all)

theorem known {D} (d : Base D) :
    Known D n ↔ D (.pt n.pos) ∧ (n.hot → D (.graph n.J)) := by
  change Known D (n.pos,n.slot,n.start,n.out) ↔ _
  simp only [knownPair,knownPos,d.num,d.truth,d.opt,true_and]
  by_cases e : n.hot
  · rw [n.out_eq e];simp [d.num,e]
  · rw [n.cold e];simp [e]

variable (f : Pos → Pos)
@[simp] theorem push_pos : (n.push f).pos = f n.pos := rfl
@[simp] theorem push_slot : (n.push f).slot = n.slot := rfl
@[simp] theorem push_start : (n.push f).start = n.start := rfl
@[simp] theorem push_hot : (n.push f).hot ↔ n.hot := by simp [push,hot]
@[simp] theorem push_rank : (n.push f).rank = along f n.rank := rfl
@[simp] theorem push_rho : (n.push f).rho = n.rho := by
  unfold push rho;cases n.out <;> rfl
@[simp] theorem push_J : (n.push f).J = image f n.J := by
  unfold push J;cases n.out <;> simp

theorem ext {m : Node} (p : n.pos=m.pos) (s : n.slot=m.slot)
    (o : n.start ↔ m.start) (h : n.hot ↔ m.hot)
    (r : n.hot → n.rho=m.rho) (j : n.hot → n.J=m.J) : n=m := by
  have w : n.out=m.out := by
    by_cases e : n.hot
    · rw [n.out_eq e,m.out_eq (h.mp e),r e,j e]
    · rw [n.cold e,m.cold (mt h.mpr e)]
  have := propext o
  cases n;cases m;congr
end Node

structure Board where
  raw : Diagram
  tip : Nat
  on : Nat → Prop
  node : Nat → Node
  bounded : ∀ {i}, on i → i ≤ raw.length
  off : ∀ {i}, ¬on i → node i = node 0

namespace Board
variable (s : Board)

abbrev pos (i) := (s.node i).pos
abbrev slot (i) := (s.node i).slot
abbrev start (i) := (s.node i).start
abbrev rank (i) := (s.node i).rank
abbrev hot (i) := (s.node i).hot
abbrev rho (i) := (s.node i).rho
abbrev J (i) := (s.node i).J
abbrev p (i) := (line s.raw i).pivot
abbrev q (i) := (line s.raw i).father
abbrev e (i) := (line s.raw i).center
def earlier (x y : Nat) := s.on x ∧ s.on y ∧ x<y
def edge (x y : Nat) := s.earlier x y ∧ s.q y=x

def push (f : Pos → Pos) : Board :=
  { s with node := fun i => (s.node i).push f, off := by intro i h;rw [s.off h] }

def describe := (s.raw,s.tip,sample s.raw.length s.on,sample s.raw.length s.node)

theorem ext {t : Board} (r : s.raw=t.raw) (h : s.tip=t.tip)
    (a : ∀ i, s.on i ↔ t.on i) (n : ∀ i, s.on i → s.node i = t.node i)
    (base : s.node 0=t.node 0) : s=t := by
  have e : s.on = t.on := funext (fun i => propext (a i))
  have b : s.node=t.node := by
    funext i
    by_cases p : s.on i
    · exact n i p
    · rw [s.off p,t.off (mt (a i).mpr p),base]
  cases s;cases t;congr

instance : Packet Board := Packet.via describe (by
  intro s t h
  simp only [describe,Prod.mk.injEq] at h
  obtain ⟨r,e,a,n⟩ := h
  rw [←r] at a n
  apply s.ext r e
  · intro i
    by_cases l : i≤s.raw.length
    · exact iff_of_eq (sample_eq a l)
    · exact iff_of_false (fun h => l (s.bounded h)) (fun h => l (r.symm ▸ t.bounded h))
  · exact fun i p => sample_eq n (s.bounded p)
  exact sample_eq n (Nat.zero_le _))

theorem known {D} (d : Base D) :
    Known D s ↔ ∀ i, D (.pt (s.pos i)) ∧ (s.hot i → D (.graph (s.J i))) := by
  change Known D s.describe ↔ _
  simp only [describe,knownPair,d.table,d.num,d.finiteSample,d.truth,true_and,
    implies_true,Node.known _ d]
  constructor
  · intro k i
    by_cases l : i≤s.raw.length
    · exact k i l
    · unfold pos hot J
      rw [s.off (fun h => l (s.bounded h))]
      exact k 0 (Nat.zero_le _)
  exact fun k i _ => k i

/-- Only finite parameters enter the bound check. -/
structure InsideB (b : Rank) (s : Board) : Prop where
  lt : ∀ i, prior (s.rank i) b
  graph : ∀ {i}, s.hot i → Has b.1 (s.J i)

variable (f : Pos → Pos)
@[simp] theorem push_raw : (s.push f).raw=s.raw := rfl
@[simp] theorem push_tip : (s.push f).tip=s.tip := rfl
@[simp] theorem push_on (i) : (s.push f).on i = s.on i := rfl
@[simp] theorem push_pos (i) : (s.push f).pos i=f (s.pos i) := rfl
@[simp] theorem push_slot (i) : (s.push f).slot i=s.slot i := rfl
@[simp] theorem push_start (i) : (s.push f).start i=s.start i := rfl
@[simp] theorem push_hot (i) : (s.push f).hot i ↔ s.hot i := Node.push_hot _ _
@[simp] theorem push_rho (i) : (s.push f).rho i=s.rho i := Node.push_rho _ _
@[simp] theorem push_J (i) : (s.push f).J i=image f (s.J i) := Node.push_J _ _
@[simp] theorem push_rank (i) : (s.push f).rank i=along f (s.rank i) := rfl

end Board
end
end IBLP.WF030

/-! ## BoardSlice -/
/-! Names, bounds and inverse transport for a whole marked route. -/
namespace IBLP.WF030
open Pos
noncomputable section

namespace Board
variable {s t : Board} {a b c : Rank} {op : Request} {L : Slice op} {i j : Nat}
theorem InsideB.le (h : InsideB b s) (i) : s.pos i ≤ b.1 := by
  rcases h.lt i with p|⟨e,_⟩
  · exact leOfLt p
  · exact Or.inl e

theorem InsideB.up (h : InsideB a s) (p : prior a b) : InsideB b s := by
  rcases p with l|⟨e,k⟩
  · exact ⟨fun i => .inl (leLt (h.le i) l),fun g => (h.graph g).up l⟩
  · refine ⟨fun i => ?_,fun g => (h.graph g).mono (Or.inl e)⟩
    rcases h.lt i with l|⟨u,v⟩
    · exact .inl (ltLe l (Or.inl e))
    · exact .inr ⟨u.trans e,Nat.lt_trans v k⟩

theorem InsideB.tiny (h : InsideB b s) (i) : Tiny (s.J i) := by
  by_cases p : s.hot i
  · exact (h.graph p).facts.1
  unfold J
  rw [(s.node i).coldG p];exact tinyZero

structure Listed (L : Slice op) (s : Board) : Prop where
  here : Known L.D s
  sm : ∀ i, Tiny (s.J i)

theorem InsideB.listed (h : InsideB b s) (k : Known L.D s) : Listed L s :=
  ⟨k,h.tiny⟩

namespace Listed
variable (k : Listed L s)
include k
theorem pt (i) : L.D (.pt (s.pos i)) := (((s.known L.closed.finite).mp k.here) i).1

theorem tag (i) : Known L.D (s.rank i) := (knownRank L.closed.finite).mpr (k.pt i)

theorem rel (i) : L.D (.graph (s.J i)) := by
  by_cases p : s.hot i
  · exact (((s.known L.closed.finite).mp k.here) i).2 p
  unfold J
  rw [(s.node i).coldG p]; exact L.closed.blank

theorem ends (i) : Ends L.D (s.J i) := L.ends (k.rel i) (k.sm i)

theorem undo : (s.push L.cut).push L.back = s := by
  have eq : ∀ i, ((s.push L.cut).push L.back).node i = s.node i := by
    intro i
    apply Node.ext
    · exact L.left (k.pt i)
    · rfl
    · rfl
    · change ((s.push L.cut).push L.back).hot i ↔ s.hot i
      simp
    · intro
      change ((s.push L.cut).push L.back).rho i=s.rho i
      simp
    · intro
      change ((s.push L.cut).push L.back).J i=s.J i
      rw [push_J,push_J,L.endsId (k.ends i)]
  exact Board.ext _ rfl rfl (fun _ => Iff.rfl) (fun _ _ => eq _) (eq _)

theorem smaller (kb : Known L.D b) (v : InsideB b s) :
    InsideB (along L.cut b) (s.push L.cut) := by
  constructor
  · exact fun i => (L.rankIff (k.tag i) kb).mpr (v.lt i)
  · intro i h
    rw [push_hot] at h
    rw [push_J]
    exact L.cutHas ((knownRank L.closed.finite).mp kb) (k.rel i) (v.graph h)

theorem inside (kb : Known L.D b) :
    InsideB (along L.cut b) (s.push L.cut) ↔ InsideB b s := by
  refine ⟨fun v => ⟨fun i => (L.rankIff (k.tag i) kb).mp (v.lt i),?_⟩,k.smaller kb⟩
  intro i h
  have w := v.graph ((push_hot _ _ _).mpr h)
  rw [push_J] at w
  exact (L.hasIff ((knownRank L.closed.finite).mp kb) (k.rel i) (k.sm i)).mp w

end Listed

theorem pull (L : Slice op) (kb : Known L.D b) (v : InsideB (along L.cut b) t) :
    Known L.D (t.push L.back) ∧ InsideB b (t.push L.back) ∧
    (t.push L.back).push L.cut=t := by
  have name := (knownRank L.closed.finite).mp kb
  have loc : ∀ i, L.D (.pt (L.back (t.pos i))) ∧
      L.cut (L.back (t.pos i))=t.pos i ∧ prior ((t.push L.back).rank i) b := by
    intro i
    obtain ⟨a,ka,lt,e⟩ := L.parent kb (v.lt i)
    have u := (knownRank L.closed.finite).mp ka
    have ex : L.cut a.1 = t.pos i := congrArg Prod.fst e
    have ey : a.2=t.slot i := congrArg Prod.snd e
    rw [←ex,L.left u]
    refine ⟨u,rfl,?_⟩
    rw [push_rank]
    change prior (L.back (t.pos i),t.slot i) b
    rw [←ex,L.left u,←ey]
    exact lt
  have rel := fun (i) (h : t.hot i) => L.ungraph name (v.graph h)
  refine ⟨((t.push L.back).known L.closed.finite).mpr ?_,⟨fun i => (loc i).2.2,?_⟩,?_⟩
  · intro i
    constructor
    · exact (loc i).1
    · intro h;rw [push_hot] at h;rw [push_J];exact (rel i h).1
  · intro i h;rw [push_hot] at h;rw [push_J];exact (rel i h).2.1
  · have eq : ∀ i, ((t.push L.back).push L.cut).node i = t.node i := by
      intro i
      apply Node.ext
      · exact (loc i).2.1
      · rfl
      · rfl
      · change ((t.push L.back).push L.cut).hot i ↔ t.hot i; simp
      · intro;change ((t.push L.back).push L.cut).rho i=t.rho i; simp
      · intro h
        change ((t.push L.back).push L.cut).hot i at h
        simp at h
        change ((t.push L.back).push L.cut).J i=t.J i
        rw [push_J,push_J]
        exact (rel i h).2.2
    exact Board.ext _ rfl rfl (fun _ => Iff.rfl) (fun _ _ => eq _) (eq _)
end Board
end
end IBLP.WF030

/-! ## Route -/
/-! # The visible chain and the two descents along a starred edge

A Ray is a nonempty composite starting at the old central right point
y. The parameter r bounds from below all pivot destinations seen on the
way. A closed chain has r=y. This parameter also lets us talk about part
of a longer closed chain without claiming the part is closed.
-/
namespace IBLP.WF030
open Pos

variable {a b c : Rank}

theorem priorTrans (p : prior a b) (q : prior b c) : prior a c := by
  rcases p with p|⟨p,r⟩ <;> rcases q with q|⟨q,s⟩
  · exact .inl (trans p q)
  · exact .inl (ltLe p (.inl q))
  · exact .inl (leLt (.inl p) q)
  · exact .inr ⟨p.trans q,Nat.lt_trans r s⟩

theorem priorLe (p : prior a b) : a.1 ≤ b.1 :=
  p.elim leOfLt (fun t => .inl t.1)

theorem priorZero (p : prior a b) (h : b.2=0) : a.1 < b.1 :=
  p.resolve_right (by intro e; have := e.2;omega)

theorem priorIrrefl (r : Rank) : ¬ prior r r := by
  rintro (p|⟨_,p⟩)
  · exact irrefl _ p
  · omega

structure Pass (a s t : Pos) (g : Graph) : Prop extends Functional a g where
  entry : g s t
  initial : ∀ {x y}, g x y → s ≤ x → Has y (restrict x g)

theorem Arrow.pass {a b s t : Pos} {g : Graph} (r : Arrow a b s t g) :
    Pass a s t g := ⟨r.toFunctional,r.entry,r.initial⟩
theorem Pass.atBound {a b s t : Pos} {g : Graph} (r : Pass a s t g)
    (p : Has b g) : Arrow a b s t g := ⟨r.toFunctional,p,r.entry,r.initial⟩

namespace Board
variable {s t : Board} {x y z u v r m i j b : Nat} {g h : Graph}

inductive Ray (s : Board) (r y : Nat) : Nat → Graph → Prop where
  | one {b : Nat} (on : s.on b) (active : s.hot b) (low : r ≤ s.rho b) (start : s.e b=y) :
      Ray s r y b (s.J b)
  | more {b : Nat} {g : Graph} (on : s.on b) (active : s.hot b) (low : r ≤ s.rho b)
      (pre : Ray s r y (s.p b) g) : Ray s r y b (thenG g (s.J b))

def closed (s : Board) (y b : Nat) := ∃ g, s.Ray y y b g

/-- Consecutive marks either start a new station or advance by one slot. -/
def Follows (u v : Node) :=
  (u.pos < v.pos ∧ v.slot = 0) ∨ (u.pos=v.pos ∧ v.slot = u.slot+1)

structure Stem (s : Board) : Prop where
  root : s.on 0
  top : s.on s.tip
  max : ∀ {i}, s.on i → i≤s.tip
  parent : ∀ {i}, s.on i → 0<i → s.edge (s.q i) i
  tight : ∀ {i j x}, s.edge i j → s.on x → x < j → x ≤ i
  first : s.slot 0=0
  follow : ∀ {i j}, s.edge i j → Follows (s.node i) (s.node j)
  begins : ∀ {i}, s.on i → s.start i → s.slot i=0

/-- Local information stored at an outgoing hot edge. -/
structure Hot (s : Board) (b : Nat) : Prop where
  fromSource : s.edge (s.p b) (s.e b)
  opens : ∃ i, s.on i ∧ s.e b < i ∧ i ≤ b ∧ s.start i
  boundary : s.slot (s.e b)=0
  cont : ¬s.start b
  stack : s.closed (s.rho b) b
  pass : Pass (s.pos (s.e b)) (s.pos (s.p b)) (s.pos b) (s.J b)

structure Route (s : Board) : Prop extends Stem s where
  link : ∀ {i}, s.on i → s.hot i → Hot s i
  next : ∀ {i j}, s.edge i j → s.hot i →
    s.p j=s.rho i ∧ s.slot j=0 ∧ Has (s.pos j) (s.J i)

/-- All old addresses needed below a possible cut lie on this route.
    The universal quantifier over v includes rows off the marked path. -/
def Covers (s : Board) := ∀ ⦃i v x : Nat⦄, s.on i → 0 < v → i ≤ v → v ≤ s.raw.length →
    x ∈ (line s.raw v).pts → x < i → s.on x

structure Proper (s : Board) : Prop extends Route s where
  covers : s.Covers
  sound : Sound s.raw

theorem edge.left (e : s.edge i j) : s.on i := e.1.1
theorem edge.right (e : s.edge i j) : s.on j := e.1.2.1
theorem edge.lt (e : s.edge i j) : i < j := e.1.2.2
theorem edge.qeq (e : s.edge i j) : s.q j=i := e.2

theorem Ray.on (p : s.Ray r y b g) : s.on b := by cases p <;> assumption
theorem Ray.active (p : s.Ray r y b g) : s.hot b := by cases p <;> assumption
theorem Ray.low (p : s.Ray r y b g) : r ≤ s.rho b := by cases p <;> assumption

theorem Ray.relax (p : s.Ray r y b g) (l : m ≤ r) : s.Ray m y b g := by
  induction p with
  | one n k e a => exact .one n k (Nat.le_trans l e) a
  | more n k e _ ih => exact .more n k (Nat.le_trans l e) ih

theorem Ray.join (p : s.Ray r x (s.q y) g) (q : s.Ray r y b h) (wt : Route s) :
    s.Ray r x b (thenG g h) := by
  induction q with
  | @one b n k e st =>
    have eq := (wt.link n k).fromSource.qeq
    rw [st] at eq
    rw [eq] at p
    exact .more n k e p
  | more n k e _ ih => rw [←thenAssoc];exact .more n k e ih

theorem Hot.eLt (a : Hot s b) : s.e b < b := by
  obtain ⟨_,_,p,l,_⟩ := a.opens;omega
theorem Hot.pLt (a : Hot s b) : s.p b < b :=
  Nat.lt_trans a.fromSource.lt a.eLt

namespace Stem
variable (w : Stem s)
include w

theorem immediate (hi : s.on i) (hj : s.on j) (l : i<j)
    (t : ∀ x, s.on x → x < j → x ≤ i) : s.edge i j := by
  have a := w.parent hj (by omega)
  exact ⟨⟨hi,hj,l⟩,Nat.le_antisymm (t _ a.left a.lt) (w.tight a hi l)⟩

theorem rankEdge (e : s.edge i j) : prior (s.rank i) (s.rank j) := by
  rcases w.follow e with h|⟨h,l⟩
  · exact .inl h.1
  · exact .inr ⟨h,show (s.node i).slot < (s.node j).slot by omega⟩

theorem rankLt (hi : s.on i) (hj : s.on j) (l : i<j) : prior (s.rank i) (s.rank j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have e := w.parent hj (by omega)
    have r := w.tight e hi l
    rcases Nat.eq_or_lt_of_le r with r|r
    · exact w.rankEdge ⟨⟨hi,hj,l⟩,r.symm⟩
    · exact priorTrans (ih _ e.lt e.left r) (w.rankEdge e)

theorem mono (hi : s.on i) (hj : s.on j) (l : i≤j) : s.pos i ≤ s.pos j := by
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · exact leRefl _
  · exact priorLe (w.rankLt hi hj l)

theorem posLt (hi : s.on i) (hj : s.on j) (l : i<j) (e : s.slot j=0) :
    s.pos i < s.pos j := priorZero (w.rankLt hi hj l) e

theorem prev (hj : s.on j) (nz : s.slot j≠0) :
    s.edge (s.q j) j ∧ s.pos (s.q j)=s.pos j ∧ s.slot j=s.slot (s.q j)+1 := by
  have h : 0<j := Nat.pos_of_ne_zero (by rintro rfl;exact nz w.first)
  have e := w.parent hj h
  exact ⟨e,(w.follow e).resolve_left (fun a => nz a.2)⟩

theorem before (hi : s.on i) (hj : s.on j) (l : i<j) :
    ∃ k, s.edge i k ∧ k≤j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have e := w.parent hj (by omega)
    rcases Nat.eq_or_lt_of_le (w.tight e hi l) with eq|lt
    · exact ⟨j,⟨⟨hi,hj,l⟩,eq.symm⟩,Nat.le_refl _⟩
    · obtain ⟨k,p,q⟩ := ih _ e.lt e.left lt
      exact ⟨k,p,Nat.le_trans q (Nat.le_of_lt e.lt)⟩

theorem unique (h : s.edge i j) (l : s.edge i m) : j=m := by
  by_cases a : j<m
  · exact False.elim (Nat.not_le_of_lt h.lt (w.tight l h.right a))
  by_cases b : m<j
  · exact False.elim (Nat.not_le_of_lt l.lt (w.tight h l.right b))
  omega

theorem between (h : s.edge i j) (k : s.on m) (l : i<m) : j≤m := by
  exact Nat.le_of_not_gt (fun p => Nat.not_le_of_lt l (w.tight h k p))

end Stem
end Board
end IBLP.WF030

/-! ## Rays -/
/-! Factorisation of a nonempty chain. The numerical inequalities let
    us cut one ray at a member of another one without guessing an
    iterated pivot. -/
namespace IBLP.WF030
open Pos

theorem Functional.comp {a b : Pos} {g h : Graph} (p : Functional a g)
    (q : Functional b h) (bound : ∀ {x y}, g x y → y<b) : Functional a (thenG g h) where
  domain := by rintro _ _ ⟨_,e,_⟩;exact p.domain e
  total := by
    intro x l
    obtain ⟨y,j⟩ := p.total l
    obtain ⟨z,k⟩ := q.total (bound j)
    exact ⟨z,y,j,k⟩
  right := by
    rintro x y z ⟨_,e,f⟩ ⟨_,i,j⟩
    cases p.right e i; exact q.right f j
  strict := by
    rintro x y z w ⟨_,e,f⟩ ⟨_,i,j⟩ l
    exact q.strict f j (p.strict e i l)

namespace Board
variable {s t : Board} {x y z b u v i j r m : Nat} {g h : Graph}

namespace Ray
variable (w : Route s)
include w

theorem info (p : s.Ray r y b g) :
    s.on y ∧ 0<y ∧ s.slot y=0 ∧ y≤s.e b ∧ y<b := by
  induction p with
  | @one b n k _ e =>
    have l := w.link n k
    subst y
    exact ⟨l.fromSource.right,Nat.lt_of_le_of_lt (Nat.zero_le _) l.fromSource.lt,
      l.boundary,Nat.le_refl _,l.eLt⟩
  | @more b g n k _ _ ih =>
    have l := w.link n k
    have lt := Nat.lt_trans ih.2.2.2.2 l.fromSource.lt
    exact ⟨ih.1,ih.2.1,ih.2.2.1,Nat.le_of_lt lt,Nat.lt_trans lt l.eLt⟩

theorem src (p : s.Ray r y b g) : s.on y := (p.info w).1
theorem slot (p : s.Ray r y b g) : s.slot y=0 := (p.info w).2.2.1
theorem before (p : s.Ray r y b g) : y ≤ s.e b := (p.info w).2.2.2.1
theorem lt (p : s.Ray r y b g) : y < b := (p.info w).2.2.2.2
theorem pos (p : s.Ray r y b g) : 0 < y := (p.info w).2.1
theorem incoming (p : s.Ray r y b g) : s.edge (s.q y) y :=
  w.parent (p.src w) (p.pos w)

theorem step_cases (p : s.Ray r y b g) :
    (s.e b=y ∧ g=s.J b) ∨
      (y<s.p b ∧ ∃ f, s.Ray r y (s.p b) f ∧ g=thenG f (s.J b)) := by
  cases p with
  | one n k l e => exact .inl ⟨e,rfl⟩
  | more n k l t => exact .inr ⟨t.lt w,_,t,rfl⟩

theorem atSource (p : s.Ray r y b g) (e : s.e b=y) : g=s.J b := by
  rcases p.step_cases w with a|⟨l,_⟩
  · exact a.2
  · have := (w.link p.on p.active).fromSource.lt;omega

theorem unique (p : s.Ray r y b g) (q : s.Ray m y b h) : g=h := by
  induction p generalizing h with
  | one _ _ _ e => exact (q.atSource w e).symm
  | @more b g n k _ t ih =>
    rcases q.step_cases w with ⟨e,_⟩|⟨_,f,r,rfl⟩
    · have := (w.link n k).fromSource.lt; have := t.lt w; omega
    · rw [ih r]

theorem bound (p : s.Ray r y b g) (e : s.edge b j) :
    ∀ {x z}, g x z → z<s.pos j := by
  intro x z h
  cases p with
  | one _ k _ _ => exact ((w.next e k).2.2.facts.2 h).2
  | more _ k _ _ =>
    obtain ⟨_,_,t⟩ := h
    exact ((w.next e k).2.2.facts.2 t).2

theorem func (p : s.Ray r y b g) : Functional (s.pos y) g := by
  induction p with
  | one n k _ e => rw [←e]; exact (w.link n k).pass.toFunctional
  | more n k _ t ih =>
    have a := w.link n k
    exact ih.comp a.pass.toFunctional (t.bound w a.fromSource)

theorem entry (p : s.Ray r y b g) : g (s.pos (s.q y)) (s.pos b) := by
  induction p with
  | one n k _ e =>
    have l := w.link n k
    rw [←e,l.fromSource.qeq]; exact l.pass.entry
  | more n k _ _ ih => exact ⟨_,ih,(w.link n k).pass.entry⟩

/-- A higher starting point is on the way from a lower one. -/
theorem split (p : s.Ray r y b g) (q : s.Ray m x b h) (l : y<x) :
    ∃ f, s.Ray r y (s.q x) f ∧ g = thenG f h := by
  induction p generalizing h with
  | one n k _ e => have := q.before w;omega
  | @more b g n k _ t ih =>
    rcases q.step_cases w with ⟨e,rfl⟩|⟨_,f,u,rfl⟩
    · rw [←e,(w.link n k).fromSource.qeq]
      exact ⟨_,t,rfl⟩
    · obtain ⟨r,p,eq⟩ := ih u
      exact ⟨_,p,by rw [eq,thenAssoc]⟩

theorem tighten (p : s.Ray r y b g) (q : s.Ray m x b h) (l : y≤x) :
    s.Ray r x b h := by
  induction p generalizing h with
  | one n k a e =>
    have eq : y=x := Nat.le_antisymm l (by have := q.before w;omega)
    have eq' := q.atSource w (e.trans eq)
    rw [eq']; exact .one n k a (e.trans eq)
  | more n k a _ ih =>
    rcases q.step_cases w with ⟨e,rfl⟩|⟨_,f,t,rfl⟩
    · exact .one n k a e
    · exact .more n k a (ih t)

end Ray

theorem Hot.dest (u : Hot s b) (w : Route s) :
    s.on (s.rho b) ∧ 0<s.rho b ∧ s.slot (s.rho b)=0 ∧
      s.rho b ≤ s.e b ∧ s.rho b < b := by
  obtain ⟨_,p⟩ := u.stack
  exact p.info w

theorem Hot.extra (u : Hot s b) (w : Route s) (l : s.rho b < s.e b) :
    s.closed (s.rho b) (s.p b) := by
  obtain ⟨_,p⟩ := u.stack
  rcases p.step_cases w with ⟨e,_⟩|⟨_,f,r,_⟩
  · omega
  · exact ⟨f,r⟩

theorem Hot.aperture (u : Hot s b) (w : Stem s) (n : s.on b) :
    s.pos (s.e b) < s.pos b ∧ s.pos (s.p b) < s.pos (s.e b) := by
  obtain ⟨i,hi,l,t,z⟩ := u.opens
  exact ⟨ltLe (w.posLt u.fromSource.right hi l (w.begins hi z)) (w.mono hi n t),
    w.posLt u.fromSource.left u.fromSource.right u.fromSource.lt u.boundary⟩

theorem closed.down (p : s.closed y b) (w : Route s) :
    y=s.rho b ∨ s.closed y (s.q (s.rho b)) := by
  obtain ⟨g,t⟩ := p
  rcases Nat.eq_or_lt_of_le t.low with e|l
  · exact .inl e
  obtain ⟨_,r⟩ := (w.link t.on t.active).stack
  obtain ⟨_,a,_⟩ := t.split w r l
  exact .inr ⟨_,a⟩

theorem closed.precedes (p : s.closed y (s.q x)) (q : s.closed x b) (w : Route s)
    (h : y≤x) : s.closed y b := by
  obtain ⟨_,p⟩ := p
  obtain ⟨_,q⟩ := q
  exact ⟨_,p.join (q.relax h) w⟩

end Board
end IBLP.WF030

/-! ## RouteSlice -/
/-! Preservation and reflection of the typed route, including arbitrary
    nonempty composite equalities along the route. -/
namespace IBLP.WF030.Board
open Pos
noncomputable section
variable {op : Request} {L : Slice op} {s t : Board} {x y z i j b r u v : Nat}
variable {a c : Rank} {g h : Graph}

namespace Ray
variable (k : Listed L s)
include k

theorem ends (p : s.Ray r y b g) : Ends L.D g := by
  induction p with
  | one => exact k.ends _
  | more _ _ _ _ ih => exact Ends.comp ih (k.ends _)

theorem push (p : s.Ray r y b g) :
    (s.push L.cut).Ray r y b (image L.cut g) := by
  induction p with
  | @one b n w l e =>
    rw [←push_J s L.cut b]
    exact .one n ((push_hot _ _ _).mpr w) (by rw [push_rho];exact l) e
  | @more b g n w l f ih =>
    rw [L.imagePair (f.ends k) (k.ends _),←push_J s L.cut b]
    exact .more n ((push_hot _ _ _).mpr w) (by rw [push_rho];exact l) ih

theorem pull (p : (s.push L.cut).Ray r y b g) :
    ∃ h, s.Ray r y b h ∧ image L.cut h = g := by
  induction p with
  | @one b n w l e =>
    rw [push_hot] at w
    rw [push_rho] at l
    exact ⟨_,.one n w l e,(push_J _ _ _).symm⟩
  | @more b g n w l f ih =>
    obtain ⟨q,a,rfl⟩ := ih
    rw [push_hot] at w
    rw [push_rho] at l
    exact ⟨_,.more n w l a,by rw [push_J,L.imagePair (a.ends k) (k.ends b)]⟩

end Ray

namespace Listed
variable (k : Listed L s)
include k

theorem ray (e : Ends L.D g) :
    (s.push L.cut).Ray r y b (image L.cut g) ↔ s.Ray r y b g := by
  refine ⟨fun t => ?_,fun w => w.push k⟩
  obtain ⟨h,m,q⟩ := Ray.pull k t
  rwa [←(L.imageIff (m.ends k) e).mp q]

theorem stack : (s.push L.cut).closed y b ↔ s.closed y b := by
  constructor
  · rintro ⟨g,p⟩
    obtain ⟨h,m,_⟩ := Ray.pull k p
    exact ⟨_,m⟩
  · rintro ⟨g,p⟩;exact ⟨_,p.push k⟩

theorem follows :
    Follows ((s.push L.cut).node i) ((s.push L.cut).node j) ↔
    Follows (s.node i) (s.node j) := by
  have e : L.cut (s.pos i)=L.cut (s.pos j) ↔ s.pos i=s.pos j :=
    ⟨L.inj (k.pt i) (k.pt j),congrArg _⟩
  exact or_congr (and_congr_left' (L.order (k.pt i) (k.pt j))) (and_congr_left' e)

theorem stem : Stem (s.push L.cut) ↔ Stem s := by
  constructor
  · intro z
    exact ⟨z.root,z.top,z.max,z.parent,z.tight,z.first,fun e => k.follows.mp (z.follow e),
        z.begins⟩
  · intro z
    exact ⟨z.root,z.top,z.max,z.parent,z.tight,z.first,fun e => k.follows.mpr (z.follow e),
        z.begins⟩

theorem pass (hs : Checks L.D) (ka : Known L.D a) (room : InsideB a s) (e : s.hot b) :
    Pass ((s.push L.cut).pos (s.e b)) ((s.push L.cut).pos (s.p b))
      ((s.push L.cut).pos b) ((s.push L.cut).J b) ↔
    Pass (s.pos (s.e b)) (s.pos (s.p b)) (s.pos b) (s.J b) := by
  have iff := L.arrowIff hs (k.pt (s.e b)) ((knownRank L.closed.finite).mp ka)
    (k.pt (s.p b)) (k.pt b) (k.rel b) (k.sm b)
  rw [push_J,push_pos,push_pos,push_pos]
  exact ⟨fun p => (iff.mp (p.atBound (L.cutHas ((knownRank L.closed.finite).mp ka)
      (k.rel b) (room.graph e)))).pass,
    fun p => (iff.mpr (p.atBound (room.graph e))).pass⟩

theorem link (hs : Checks L.D) (ka : Known L.D a) (room : InsideB a s) (e : s.hot b) :
    Hot (s.push L.cut) b ↔ Hot s b := by
  constructor
  · intro t
    have p := t.stack
    rw [push_rho] at p
    exact ⟨t.fromSource,t.opens,t.boundary,t.cont,k.stack.mp p,
      (k.pass hs ka room e).mp t.pass⟩
  · intro t
    refine ⟨t.fromSource,t.opens,t.boundary,t.cont,?_,(k.pass hs ka room e).mpr t.pass⟩
    rw [push_rho]; exact k.stack.mpr t.stack

theorem route (hs : Checks L.D) (ka : Known L.D a) (room : InsideB a s) :
    Route (s.push L.cut) ↔ Route s := by
  constructor
  · intro z
    refine ⟨k.stem.mp z.toStem,fun n p => (k.link hs ka room p).mp
      (z.link n ((push_hot _ _ _).mpr p)),?_⟩
    intro i j e p
    obtain ⟨eq,n,h⟩ := z.next e ((push_hot _ _ _).mpr p)
    rw [push_rho] at eq
    rw [push_J] at h
    exact ⟨eq,n,(L.hasIff (k.pt j) (k.rel i) (k.sm i)).mp h⟩
  · intro z
    refine ⟨k.stem.mpr z.toStem,fun n p => (k.link hs ka room ((push_hot _ _ _).mp p)).mpr
      (z.link n ((push_hot _ _ _).mp p)),?_⟩
    intro i j e p
    obtain ⟨eq,n,h⟩ := z.next e ((push_hot _ _ _).mp p)
    rw [push_rho,push_J]
    exact ⟨eq,n,L.cutHas (k.pt j) (k.rel i) h⟩

theorem proper (hs : Checks L.D) (ka : Known L.D a) (room : InsideB a s) :
    Proper (s.push L.cut) ↔ Proper s :=
  ⟨fun t => ⟨(k.route hs ka room).mp t.toRoute,t.covers,t.sound⟩,
   fun t => ⟨(k.route hs ka room).mpr t.toRoute,t.covers,t.sound⟩⟩

end Listed
end
end IBLP.WF030.Board

/-! ## RequestSpec -/
/-! A finite request which fixes all named positions and simultaneously
    all named composites. Intermediate functions in those composites do
    not have to be named. -/
namespace IBLP.WF030
open Pos
noncomputable section
open Classical
namespace Board

structure SameForm (s t : Board) : Prop where
  raw : t.raw=s.raw
  tip : t.tip=s.tip
  on : ∀ i, t.on i ↔ s.on i
  slot : ∀ i, t.slot i=s.slot i
  start : ∀ i, t.start i ↔ s.start i
  hot : ∀ i, t.hot i ↔ s.hot i
  rho : ∀ i, t.rho i=s.rho i

variable {s t v : Board} {op : Request} {L : Slice op}

theorem SameForm.refl (s) : SameForm s s :=
  ⟨rfl,rfl,fun _ => Iff.rfl,fun _ => rfl,fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ => rfl⟩

theorem SameForm.symm (r : SameForm s t) : SameForm t s :=
  ⟨r.raw.symm,r.tip.symm,fun i => (r.on i).symm,fun i => (r.slot i).symm,
    fun i => (r.start i).symm,fun i => (r.hot i).symm,fun i => (r.rho i).symm⟩

theorem SameForm.trans (r : SameForm s t) (u : SameForm t v) : SameForm s v :=
  ⟨u.raw.trans r.raw,u.tip.trans r.tip,fun i => (u.on i).trans (r.on i),
    fun i => (u.slot i).trans (r.slot i),fun i => (u.start i).trans (r.start i),
    fun i => (u.hot i).trans (r.hot i),fun i => (u.rho i).trans (r.rho i)⟩

theorem SameForm.mapped (s : Board) (f : Pos → Pos) : SameForm s (s.push f) :=
  ⟨rfl,rfl,fun _ => Iff.rfl,fun _ => rfl,fun _ => Iff.rfl,push_hot _ _,push_rho _ _⟩

theorem SameForm.edge (p : SameForm s t) {x y} : t.edge x y ↔ s.edge x y := by
  simp only [Board.edge,earlier,p.on,q,p.raw]

/-- Reflection need not fix intermediate graphs of a named composite. -/
structure Mirrors (L : Slice op) (s t : Board) : Prop extends SameForm s t where
  pt : ∀ {i}, s.on i → L.D (.pt (s.pos i)) → t.pos i = L.cut (s.pos i)
  ray : ∀ {r y b g}, s.Ray r y b g → L.D (.graph g) → t.Ray r y b (image L.cut g)

theorem Listed.mirrors (h : Listed L s) : Mirrors L s (s.push L.cut) :=
  ⟨.mapped _ _,fun _ _ => rfl,fun r _ => r.push h⟩

structure Need where
  form : Board
  pts : List (Nat × Pos)
  links : List (Nat × Nat × Nat × Graph)

namespace Need
instance : Packet Need := Packet.via (fun p => (p.form,p.pts,p.links))
  (by intro a b e;cases a;cases b;simp_all)

def push (f : Pos → Pos) (r : Need) : Need :=
  ⟨r.form,r.pts.map (fun (i,x) => (i,f x)),
    r.links.map (fun (l,u,b,g) => (l,u,b,image f g))⟩

structure Matches (r : Need) (s : Board) : Prop where
  similar : SameForm r.form s
  fix : ∀ i x, (i,x) ∈ r.pts → s.pos i=x
  path : ∀ l u b g, (l,u,b,g) ∈ r.links → s.Ray l u b g

theorem Matches.push {r : Need} (w : Matches r s) (h : Listed L s) :
    Matches (r.push L.cut) (s.push L.cut) := by
  refine ⟨w.similar.trans (.mapped _ _),?_,?_⟩
  · intro i x e
    obtain ⟨⟨i',y⟩,m,p⟩ := List.mem_map.mp e
    cases p
    exact congrArg _ (w.fix _ _ m)
  · intro l u b g e
    obtain ⟨⟨l',u',b',g'⟩,m,p⟩ := List.mem_map.mp e
    cases p
    exact (w.path _ _ _ _ m).push h

def mask (s : Board) : Board :=
  { s with node := fun i => ⟨k,s.slot i,s.start i, (s.node i).out.map (fun p => (p.1,zeroG))⟩,
           off := by intro i h;unfold slot start;rw [s.off h] }

theorem maskForm (s : Board) : SameForm s (mask s) := by
  refine ⟨rfl,rfl,fun _ => Iff.rfl,fun _ => rfl,fun _ => Iff.rfl,?_,?_⟩
  · intro i; simp [mask,Board.hot,Node.hot]
  · intro i; unfold mask Board.rho Node.rho; dsimp; cases (s.node i).out <;> rfl

theorem maskKnown (L : Slice op) (s : Board) : Known L.D (mask s) := by
  rw [Board.known _ L.closed.finite]
  intro i
  refine ⟨L.closed.base,fun _ => ?_⟩
  unfold mask Board.J Node.J; dsimp;cases (s.node i).out <;> exact L.closed.blank

def indices (N : Nat) : List (Nat × Nat × Nat) :=
  (List.range (N+1)).flatMap (fun r => (List.range (N+1)).flatMap
    (fun y => (List.range (N+1)).map (fun b => (r,y,b))))

theorem member {r y b N : Nat} (p : r≤N) (q : y≤N) (h : b≤N) :
    (r,y,b) ∈ indices N := by
  simp [indices,Nat.lt_succ_iff]
  exact ⟨r,p,y,q,b,h,rfl,rfl,rfl⟩

theorem bind {α β : Type} (R : α → β → Prop) (l : List α) :
    ∃ v : List (α × β), (∀ a b, (a,b) ∈ v → R a b) ∧
      ∀ a ∈ l, ∀ b, R a b → ∃ c, (a,c) ∈ v := by
  let pick := fun a => if p : ∃ b, R a b then [(a,choose p)] else []
  refine ⟨l.flatMap pick,?_,?_⟩
  · intro a b h
    obtain ⟨x,_,m⟩ := List.mem_flatMap.mp h
    unfold pick at m
    split at m
    · next e => cases List.mem_singleton.mp m;exact choose_spec e
    · contradiction
  · intro a h b e
    have p : ∃ b, R a b := ⟨b,e⟩
    exact ⟨choose p,List.mem_flatMap.mpr ⟨a,h,by simp [pick,p]⟩⟩

theorem full (L : Slice op) (w : Route s) :
    ∃ p : Need, Known L.D p ∧ p.Matches s ∧
      ∀ t, (p.push L.cut).Matches t → Mirrors L s t := by
  let R := fun (t : Nat × Nat × Nat) g =>
    s.Ray t.1 t.2.1 t.2.2 g ∧ L.D (.graph g)
  obtain ⟨l,good,all⟩ := bind R (indices s.raw.length)
  let links := l.map (fun ((r,y,b),g) => (r,y,b,g))
  have exactLink : ∀ r y b g, (r,y,b,g)∈links ↔ ((r,y,b),g)∈l := by
    intro r y b g
    simp [links,Prod.exists]
    constructor
    · rintro ⟨_,_,_,_,m,rfl,rfl,rfl,rfl⟩;exact m
    · exact fun h => ⟨_,_,_,_,h,rfl,rfl,rfl,rfl⟩
  let visible := (List.range (s.raw.length+1)).filter (fun i => decide (L.D (.pt (s.pos i))))
  let pts := visible.map (fun i => (i,s.pos i))
  let p : Need := ⟨mask s,pts,links⟩
  have ok : ∀ i x, (i,x) ∈ pts → s.pos i=x ∧ L.D (.pt x) := by
    intro i x h
    obtain ⟨j,m,e⟩ := List.mem_map.mp h
    cases e
    exact ⟨rfl,of_decide_eq_true (List.mem_filter.mp m).2⟩
  refine ⟨p,?_,⟨(maskForm s).symm,fun _ _ e => (ok _ _ e).1,
     fun _ _ _ _ e => (good _ _ ((exactLink _ _ _ _).mp e)).1⟩,?_⟩
  · change Known L.D (mask s,pts,links)
    have A := L.closed.finite
    rw [knownPair,knownPair,A.list,A.list]
    refine ⟨maskKnown _ _,?_,?_⟩
    · rintro ⟨i,x⟩ m
      simp [A.num,(ok _ _ m).2]
    · rintro ⟨r,y,b,g⟩ m
      simp [A.num,(good _ _ ((exactLink _ _ _ _).mp m)).2]
  · intro t m
    refine ⟨(maskForm s).trans m.similar,?_,?_⟩
    · intro i hi n
      apply m.fix
      have h : i ∈ visible := by simp [visible,Nat.lt_succ_iff,s.bounded hi,n]
      exact List.mem_map.mpr ⟨_,List.mem_map_of_mem (f:=fun i => (i,s.pos i)) h,rfl⟩
    · intro r y b g e n
      apply m.path
      have lt := e.lt w
      have lo := e.low
      have endpt := (w.link e.on e.active).dest w
      have lim := s.bounded e.on
      obtain ⟨h,q⟩ := all (r,y,b) (member (by omega) (by omega) lim) g ⟨e,n⟩
      have eq := e.unique w (good _ _ q).1
      change g=h at eq
      subst h
      exact List.mem_map.mpr ⟨_,(exactLink _ _ _ _).mpr q,rfl⟩

end Need
end Board
end
end IBLP.WF030

/-! ## Live -/
/-! The only global shape information we carry is checked one row
    at a time. In particular no universal certificate for descendants
    of B or D is assumed. -/
namespace IBLP.WF030

structure Complete (X : Diagram) : Prop where
  sound : Sound X
  indexed : Indexed X

variable {X Y : Diagram} {r : Line} {a b i j t : Nat}

theorem Checked.noMarks (h : r.marks=[]) : Checked X r :=
  ⟨by simp [h],by simp [h],by simp [h]⟩

theorem Checked.move (h : Checked X r) (shape : Shape r i)
    (same : ∀ j, 0<j → j<i → line Y j=line X j) : Checked Y r := by
  refine ⟨h.distinct,h.window,?_⟩
  intro b m
  obtain ⟨t,p,u,v⟩ := h.exact b m
  have l := ((h.window b m).data shape).2.1
  have e := p.ends
  refine ⟨t,p.move (fun _ l' k => same _ (by omega) (by omega)),?_⟩
  rw [same t (by omega) (by omega)]
  exact ⟨u,v⟩

theorem Indexed.push (h : Indexed X) (rows : Rows X) (p : Checked (X++[r]) r) :
    Indexed (X++[r]) := by
  intro v pos hi
  simp only [List.length_append,List.length_singleton] at hi
  by_cases le : v ≤ X.length
  · rw [lineInitial (List.prefix_append _ _) le pos]
    exact (h _ pos le).move (rows v pos le) (fun _ lo l =>
      lineInitial (List.prefix_append _ _) (by omega) lo)
  rw [show v=X.length+1 by omega,lineApp _ _ rfl 0]
  exact p

theorem rowsPush (h : Rows X) (p : Shape r (X.length+1)) : Rows (X++[r]) := by
  intro v pos hi
  simp only [List.length_append,List.length_singleton] at hi
  by_cases le : v ≤ X.length
  · rw [lineInitial (List.prefix_append _ _) le pos]
    exact h v pos le
  rw [show v=X.length+1 by omega,lineApp _ _ rfl 0]
  exact p

theorem Complete.bare (p : Complete X) (h : Ready X) : Bare X X.length := by
  refine ⟨⟨h,p.sound.rows⟩,?_⟩
  intro v lo hi
  have r := p.indexed v (Nat.lt_of_lt_of_le h.1 lo) hi
  refine ⟨r.distinct,r.window,?_⟩
  intro b m
  obtain ⟨t,u,f⟩ := r.exact _ m
  refine ⟨t,u,?_⟩
  rcases Nat.lt_or_ge t (active X).pivot with e|e
  · exact .inl ⟨e,Nat.lt_trans e h.2.1⟩
  · exact .inr ⟨e,f⟩

structure Board.Live (s : Board) : Prop extends s.Proper where
  indexed : Indexed s.raw

namespace Board
variable {s : Board}
theorem Live.complete (h : s.Live) : Complete s.raw := ⟨h.sound,h.indexed⟩
theorem Live.rows (h : s.Live) : Rows s.raw := h.sound.rows

theorem Listed.live {op : Request} {L : Slice op} {r : Rank}
    (k : Listed L s) (hs : Checks L.D) (kr : Known L.D r) (room : InsideB r s) :
    Live (s.push L.cut) ↔ Live s :=
  ⟨fun t => ⟨(k.proper hs kr room).mp t.toProper,t.indexed⟩,
   fun t => ⟨(k.proper hs kr room).mpr t.toProper,t.indexed⟩⟩

theorem periodLong {v} (sh : Shape r v) (e : r.center < v) : 1 < r.period := by
  have := sh.pos
  by_cases p : r.period=1
  · have eq : r.center=v := by rw [Line.center,Line.count,p,sh.final]
    omega
  omega

theorem Ray.bottom {g} (w : Route s) (p : s.Ray i a b g) :
    ∃ t, Strand (line s.raw) (s.q a) t b ∧ s.e t=a ∧ s.on t ∧ s.hot t := by
  induction p with
  | one n k _ st =>
    have l := w.link n k
    subst a
    rw [l.fromSource.qeq]
    exact ⟨_,.last l.pLt rfl,rfl,n,k⟩
  | more n k _ _ ih =>
    obtain ⟨_,m,e,o,h⟩ := ih
    exact ⟨_,.step (w.link n k).pLt rfl m,e,o,h⟩

theorem Ray.align {g} (w : Live s) (p : s.Ray i a b g) (z : s.edge j a)
    (x : r.paired b=j) (y : r.afterPaired b=a) : Aligned (line s.raw) r b := by
  obtain ⟨t,m,e,o,h⟩ := p.bottom w.toRoute
  rw [z.qeq] at m
  unfold Aligned
  rw [x,y]
  have g := (w.link o h).eLt
  exact ⟨_,m,e,periodLong (w.rows t (by omega) (s.bounded o)) g⟩

end Board
end IBLP.WF030

/-! ## Block -/
/-! # A literal block of a multi-copy operation

The integer m is the number of *preceding* blocks. No repeated one-copy
rewrite is substituted for the uncompleted copies and the frozen scan.
-/
namespace IBLP.WF030

def inner (X : Diagram) (x y : Nat) := (inside X x y y).reverse

def pathAt (x : Nat) (l : List Nat) (y : Nat) (i : Nat) :=
  (x::l)[i]?.getD y

variable {x y i j v u : Nat} {l : List Nat}

@[simp] theorem pathZero : pathAt x l y 0=x := rfl
@[simp] theorem pathEnd : pathAt x l y (l.length+1)=y := by
  simp [pathAt]
theorem pathSucc (h : i<l.length) : pathAt x l y (i+1)=l[i] := by
  simp [pathAt,h]

structure Block where
  X : Diagram
  m : Nat

namespace Block

instance : Packet Block := Packet.via (fun b => (b.X,b.m))
  (by intro a b e;cases a;cases b;simp_all)
theorem known {D} (d : Base D) (b : Block) : Known D b :=
  (knownPair b.X b.m).mpr ⟨d.table _,d.num _⟩

variable (k : Block)
abbrev C := active k.X
abbrev P := k.C.pivot
abbrev A := k.C.minPt
abbrev row (v : Nat) := line k.X v
abbrev atRaw := send k.X (k.m+1)
abbrev φ := site k.X (k.m+1)
abbrev prev := site k.X k.m
abbrev Q := expand k.X k.m
abbrev front (i : Nat) := (stage k.X (k.atRaw i)).out
abbrev done (n : Nat) := k.front (n+1)
abbrev basic (i : Nat) := shifted k.X (k.atRaw i)
abbrev full (i : Nat) := enhanced k.X (k.atRaw i)
abbrev pad (i : Nat) := ins k.X (k.atRaw i)
abbrev group (i : Nat) := packet k.X (k.atRaw i)
abbrev atNew (i : Nat) := stream k.X i

def PriorPivots (endAt : Nat) :=
  ∀ u, k.X.length ≤ u → u < endAt →
    (k.atNew (pin k.X u)).pivot=pin k.X (bareRow k.X u).pivot

structure SetUp (k : Block) : Prop extends Bare k.X k.X.length where
  pivots : k.PriorPivots (copies k.X k.m).length

/-- The low frontier of the block must map all nodes of the given path
    below the cut. Each point on the path has that address in X. -/
structure Fits (k : Block) (s : Board) : Prop extends SetUp k where
  sub : s.raw <+: k.X.dropLast
  cut : s.on k.P
  domain : ∀ i, s.on i → CanSend k.C i

def side (i : Nat) := pathAt (k.φ (k.row i).pivot) (k.pad i) (k.φ (k.row i).center)

/-- Information about a finished family used by later rows. -/
structure Hit (k : Block) (i : Nat) : Prop where
  padded : ∀ Y, k.front i <+: Y → Rows Y →
    k.pad i = if (k.row i).period=1 then []
      else inner Y (k.φ (k.row i).pivot) (k.φ (k.row i).center)
  piv : ∀ j, j≤(k.pad i).length → (k.atNew (k.φ i+j)).pivot=k.side i j
  cen : ∀ j, j≤(k.pad i).length → (k.atNew (k.φ i+j)).center=k.side i (j+1)

def Hits (n : Nat) := ∀ i, k.P≤i → i≤n → k.Hit i

variable {k} {s : Board}

namespace SetUp
variable (a : k.SetUp)
include a

theorem old (i : Nat) (p : i < k.A) : k.φ i=i := a.siteOld p _

theorem middle (l : k.A≤i) (h : i<k.P) (m : i ∈ k.C.pts) :
    k.φ i=k.prev (shiftPt k.X i) := a.siteMid l h m _

theorem strict (p : CanSend k.C i) (q : CanSend k.C j) (l : i<j) :
    k.φ i < k.φ j := a.rising (a.toFrame.strict p q l _)

theorem high (l : k.P ≤ v) : k.X.length ≤ k.atRaw v := a.highSite l _

theorem start : k.atRaw k.P=(copies k.X k.m).length := by
  rw [atRaw,a.new (Nat.le_refl _),Nat.sub_self,Nat.add_zero]

theorem frontLength (l : k.P≤v) : (k.front v).length+1 = k.φ v := a.before (a.high l)

theorem next (l : k.P≤v) : k.atRaw (v+1) = k.atRaw v+1 := by
  rw [atRaw,a.new l,a.new (v:=v+1) (Nat.le_trans l (Nat.le_succ _))]
  unfold P C at *;omega

theorem terminal : k.atRaw k.X.length=(copies k.X (k.m+1)).length := by
  rw [atRaw,a.new (v:=k.X.length) (Nat.le_of_lt a.room),copies,
     (a.each k.m).ready.size,a.width]

theorem before : k.front k.P=k.Q := by
  rw [front,a.start,Q,a.read];rfl

theorem finish : k.done (k.X.length-1)=expand k.X (k.m+1) := by
  rw [done,Nat.sub_add_cancel a.ne,front,a.terminal,a.read];rfl

theorem prior (l : k.P ≤ i) (h : i ≤ j) : k.front i <+: k.front j := by
  apply (stagePrior _ _).1
  rw [atRaw,a.new l,a.new (Nat.le_trans l h)]
  omega

theorem split (l : k.P≤i) : k.done i=k.front i++k.group i := by
  rw [done,front,a.next l]
  exact a.nextRows (a.high l) (a.rawStars (a.high l))

theorem step (l : k.P≤i) : k.φ (i+1)=k.φ i+(k.pad i).length+1 := by
  change pin k.X (k.atRaw (i+1))=_
  rw [a.next l]
  exact a.successor (a.high l) (a.rawStars (a.high l))

theorem packetLength (l : k.P≤i) : (k.group i).length=(k.pad i).length+1 :=
  a.itemLen (a.high l) (a.rawStars (a.high l))

theorem point (l : k.P≤i) (h : j≤(k.pad i).length) :
    k.atNew (k.φ i+j)=native (k.φ i) (k.full i) (k.pad i) j :=
  a.readRow (a.high l) (a.rawStars (a.high l)) h

theorem lookup (l : k.P≤i) (h : j≤(k.pad i).length) (b : i≤v) :
    line (k.done v) (k.φ i+j)=k.atNew (k.φ i+j) := by
  have p := a.frontLength l
  have q := a.frontLength (Nat.le_trans l (show i≤v+1 by omega))
  have r := a.step l
  have e := Nat.le_trans (show k.φ (i+1)≤k.φ (v+1) from
    (Nat.eq_or_lt_of_le b).elim (fun h => h ▸ Nat.le_refl _)
      (fun h => Nat.le_of_lt (a.siteOrder (Nat.le_succ_of_le l) (Nat.succ_lt_succ h) _)))
    (Nat.le_refl _)
  exact (a.streamHere (v:=k.atRaw (v+1)) (by omega) (by change _ ≤ (k.front _).length;omega)).symm

theorem mapped (l : k.P ≤ v) (h : v < k.X.length) :
    Mapped k.φ (k.row v) (k.basic v) := a.raised l h _

theorem raisedShape (l : k.P ≤ v) : Shape (k.basic v) (k.φ v) :=
  a.toFrame.raisedShape (Nat.lt_of_lt_of_le a.ne (a.high l))

end SetUp

namespace Fits
variable (e : k.Fits s)
include e

theorem strict (p : s.on i) (q : s.on j) (l : i<j) :
    k.φ i < k.φ j := e.toSetUp.strict (e.domain i p) (e.domain j q) l

theorem length : s.raw.length<k.X.length := by
  have h := e.sub.length_le
  rw [List.length_dropLast] at h
  have := e.ne;omega

theorem oldLine (p : 0<i) (l : i ≤ s.raw.length) : k.row i=line s.raw i :=
  lineInitial (e.sub.trans (List.dropLast_prefix _)) l p

theorem before (p : s.on i) (l : i<k.P) : k.φ i≤k.Q.length := by
  have q := e.strict p e.cut l
  have z := e.frontLength (Nat.le_refl _)
  rw [e.toSetUp.before] at z;omega

end Fits

theorem Hits.small {n m} (h : k.Hits n) (l : m≤n) : k.Hits m :=
  fun i p q => h i p (Nat.le_trans q l)

theorem Hits.extend {n} (h : k.Hits n) (u : k.Hit (n+1)) : k.Hits (n+1) := by
  intro i p l
  rcases Nat.eq_or_lt_of_le l with rfl|e
  · exact u
  · exact h i p (Nat.le_of_lt_succ e)

theorem Hits.pre {n} (h : k.Hits n) (a : k.SetUp) (l : k.P ≤ n+1) (cap : n<k.X.length) :
    k.PriorPivots (k.atRaw (n+1)) := by
  intro u p b
  by_cases low : u < (copies k.X k.m).length
  · exact a.pivots _ p low
  let v := k.P+(u-(copies k.X k.m).length)
  have v0 : k.P≤v := Nat.le_add_right _ _
  have eq : k.atRaw v=u := by
    rw [atRaw,a.new v0]
    unfold v P C at *;omega
  have nv : v≤n := by
    rw [←eq,atRaw,a.new v0,a.new l] at b
    unfold P C at *;omega
  rw [←eq,(a.rawMap v0 (by omega : v<k.X.length) (k.m+1)).pivot
     (a.rows v (Nat.lt_of_lt_of_le a.pos v0) (by omega))]
  exact (h v v0 nv).piv 0 (Nat.zero_le _)

end Block
end IBLP.WF030

/-! ## Chases -/
/-! The first low address met in a pivot chase. The lifted test is on
    the bare copy numbers, before the first family is completed. -/
namespace IBLP.WF030

inductive Meet (X : Diagram) (z : Nat) : Nat → Prop where
  | base (h : z<(active X).pivot) : Meet X z z
  | hop {u v : Nat} (lo : (active X).pivot ≤ v) (sm : u<v)
      (eq : (line X v).pivot=u) (p : Meet X z u) : Meet X z v

variable {X : Diagram} {b v z t m x y u i j : Nat} {r : Line}

namespace Meet
theorem ends (p : Meet X z b) : z≤b ∧ z<(active X).pivot := by
  induction p with
  | base h => exact ⟨Nat.le_refl _,h⟩
  | hop _ s _ _ ih => exact ⟨Nat.le_trans ih.1 (Nat.le_of_lt s),ih.2⟩

theorem first (p : Meet X z b) (l : x<z) (hi : b≤m) :
    firstLow X x m b=some z := by
  induction p generalizing m with
  | base h =>
    cases m with
    | zero => omega
    | succ m => simp [firstLow,chase,Nat.not_le_of_lt l,h]
  | @hop u v h s e p ih =>
    have b := p.ends.1
    cases m with
    | zero => omega
    | succ m =>
      rw [firstLow,chase,if_neg (by omega),List.find?_cons,
        decide_eq_false (show ¬v<(active X).pivot by omega),e]
      exact ih (by omega)

theorem fromLow (p : Strand (line X) x t b) (low : t<(active X).pivot) :
    ∃ z, Meet X z b ∧ Strand (line X) x t z := by
  induction p with
  | last h e => exact ⟨_,.base low,.last h e⟩
  | @step u v l e q ih =>
    rcases Nat.lt_or_ge v (active X).pivot with h|h
    · exact ⟨_,.base h,.step l e q⟩
    obtain ⟨z,a,w⟩ := ih
    exact ⟨z,.hop h l e a,w⟩

theorem can (p : Meet X z b) (a : Frame X) (d : CanSend (active X) b) (hi : b≤X.length) :
    CanSend (active X) z := by
  induction p with
  | base => exact d
  | @hop u v l h e q ih =>
    apply ih _ (by omega)
    rw [←e]
    have sh := a.rows v (Nat.lt_of_lt_of_le a.pos l) hi
    exact a.dom l hi ((line X v).idxMem (by have := sh.within;omega))

theorem mapped (p : Meet X z b) (a : Frame X) (d : CanSend (active X) b) (hi : b≤X.length)
    (i : Nat) : Meet (copies X i) (send X i z) (send X i b) := by
  induction p with
  | base lo =>
    apply Meet.base
    have e := a.strict d (a.ctrl.domain ((active X).idxMem (by have := a.ctrl.within;omega))) lo i
    have e' : send X i (active X).pivot=(active (copies X i)).pivot := by
      rw [a.high (Nat.le_refl _),Nat.sub_self,Nat.add_zero]
    change _ < send X i (active X).pivot at e
    rwa [e'] at e
  | @hop u v l h e q ih =>
    have sh := a.rows v (Nat.lt_of_lt_of_le a.pos l) hi
    have d' : CanSend (active X) u := by
      rw [←e]
      exact a.dom l hi ((line X v).idxMem (by have := sh.within;omega))
    exact .hop (a.bounds l hi i).1 (a.strict d' d h i)
      ((a.barePivot l hi i).trans (congrArg _ e)) (ih d' (by omega))

end Meet

def GoodStar (X : Diagram) (z : Nat) :=
  shiftPt X z ∈ (active X).marks ∧
  ∃ t, (active X).pivot ≤ t ∧ Strand (line X) z t (shiftPt X z)

namespace BareStar
variable (h : Bare X X.length) (lo : (active X).pivot ≤ v) (hi : v ≤ X.length)
    (mb : b∈(line X v).marks)
include h lo hi mb

theorem details (i : Nat) :
    Interior (line (copies X i) (send X i v)) (send X i b) ∧
    (line (copies X i) (send X i v)).paired (send X i b)=send X i ((line X v).paired b) ∧
    (line (copies X i) (send X i v)).afterPaired (send X i b)=send X i ((line X v).afterPaired b) :=
  (h.mapped lo hi i).star (h.rows v (Nat.lt_of_lt_of_le h.pos lo) hi)
    ((h.each i).rows _ (Nat.lt_of_lt_of_le (h.each i).pos (h.bounds lo hi i).1)
      (h.bounds lo hi i).2) ((h.ink _ lo hi).window _ mb)

theorem liftHigh (path : Strand (line X) ((line X v).paired b) t b)
    (g : (active X).pivot≤t) (i : Nat) :
    Strand (line (copies X i)) ((line (copies X i) (send X i v)).paired (send X i b))
      (send X i t) (send X i b) := by
  rw [(details h lo hi mb i).2.1]
  have small := (((h.ink _ lo hi).window _ mb).data (h.rows v
    (Nat.lt_of_lt_of_le h.pos lo) hi)).2.1
  apply path.lift
  intro z l u
  have le : (active X).pivot≤z := by omega
  have e := h.barePivot le (by omega) i
  refine ⟨?_,e⟩
  rw [←e]
  have a := h.bounds le (by omega) i
  exact ((h.each i).rows _ (Nat.lt_of_lt_of_le (h.each i).pos a.1) a.2).pivotLt

theorem high (path : Strand (line X) ((line X v).paired b) t b)
    (g : (active X).pivot≤t) (i : Nat) :
    send X i b ∈ (line (copies X i) (send X i v)).marks := by
  induction i with
  | zero => exact mb
  | succ i ih =>
    rw [h.row lo hi i]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨ih,
      (liftHigh h lo hi mb path g i).survives (h.bounds g
        (by have := path.ends; have := (((h.ink _ lo hi).window _ mb).data
          (h.rows v (Nat.lt_of_lt_of_le h.pos lo) hi)).2.1;omega) i).1⟩)

end BareStar

theorem GoodStar.stays (r : GoodStar X z) (h : Bare X X.length)
    (l : (active X).minPt≤z) (t : z<(active X).pivot)
    (d : CanSend (active X) z) (i : Nat) :
    send X (i+1) z ∈ (active (copies X i)).marks := by
  obtain ⟨m,u,g,p⟩ := r
  have w := List.mem_of_mem_take (d l t)
  rw [h.middle l t w]
  have sh := h.ctrl
  have e : (active X).paired (shiftPt X z)=z := by
    obtain ⟨eq,_,_,_⟩ := sh.mapLow w l t
    rw [shiftPt,eq,Nat.add_comm ((active X).pts.idxOf z) (active X).period,
        sh.pairedAt (by have := sh.oldLoc w t;omega),Line.indexValue w]
  have mn : shiftPt X z ∈ (line X X.length).marks := by rwa [activeLine]
  have eq : send X i X.length=(copies X i).length := by
    rw [h.high (Nat.le_of_lt h.room),←h.width i]
    have := (h.each i).room;omega
  have kept := BareStar.high h (Nat.le_of_lt h.room) (Nat.le_refl _) mn
    (by rw [activeLine,e];exact p) g i
  rwa [eq,activeLine] at kept

namespace BareStar
variable (h : Bare X X.length) (lo : (active X).pivot ≤ v) (hi : v ≤ X.length)
    (mb : b∈(line X v).marks)
include h lo hi mb

theorem low (p : Meet X z b) (lt : (line X v).paired b<z)
    (kept : z<(active X).minPt ∨
      ((line X v).afterPaired b<(active X).minPt ∧ GoodStar X z)) (i : Nat) :
    send X i b ∈ (line (copies X i) (send X i v)).marks := by
  have sh := h.rows v (Nat.lt_of_lt_of_le h.pos lo) hi
  have a := ((h.ink _ lo hi).window _ mb).data sh
  have d := h.dom lo hi a.1
  have dz := p.can h.toFrame d (by omega)
  induction i with
  | zero => exact mb
  | succ i ih =>
    have f := (p.mapped h.toFrame d (by omega) i).first
      (h.strict (h.dom lo hi a.2.2.1) dz lt i) (Nat.le_refl _)
    have info := details h lo hi mb i
    rw [←info.2.1] at f
    have test : survives (copies X i) (active (copies X i))
       (line (copies X i) (send X i v)) (send X i b)=true := by
      unfold firstLow at f
      unfold survives trace
      rw [f]
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem]
      by_cases small : z<(active X).minPt
      · left
        rw [Line.minPt,h.atCtrl (by have := h.ctrl.longer;omega)]
        exact h.strict dz (h.ctrl.domain h.ctrl.minMem) small i
      obtain ⟨y,g⟩ := kept.resolve_left small
      right
      rw [info.2.2]
      refine ⟨?_,g.stays h (by omega) p.ends.2 dz i⟩
      change send X (i+1) ((line X v).afterPaired b)≤_
      rw [Line.minPt,h.atCtrl (by have := h.ctrl.longer;omega)]
      rw [h.steady y (i+1)]
      have lt' := h.strict (h.dom lo hi a.2.2.2.1) (h.ctrl.domain h.ctrl.minMem) y i
      rw [h.steady y i] at lt'
      exact Nat.le_of_lt lt'
    rw [h.row lo hi i]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨ih,test⟩)

end BareStar
end IBLP.WF030

/-! ## StarRecord -/
/-! Matching a surviving star to its exact frozen record. A low star
    may take additional intermediate steps during the uncompleted copies,
    but can read only the blank record of its original bottom. -/
namespace IBLP.WF030

variable {X : Diagram} {b v z t m x y u i j : Nat} {r : Line}

theorem shiftInj (h : Frame X) (d : CanSend (active X) x) (e : CanSend (active X) y)
    (p : shiftPt X x=shiftPt X y) : x=y := by
  rcases Nat.lt_trichotomy x y with l|l|l
  · exact False.elim (Nat.ne_of_lt (h.order d e l) p)
  · exact l
  · exact False.elim (Nat.ne_of_lt (h.order e d l) p.symm)

namespace BareStar
variable (h : Bare X X.length) (lo : (active X).pivot ≤ v) (hi : v ≤ X.length)
include h lo hi

theorem origin (i : Nat) (m : b∈(line (copies X i) (send X i v)).marks) :
    ∃ z, z∈(line X v).marks ∧ send X i z=b := by
  induction i generalizing b with
  | zero => exact ⟨b,m,rfl⟩
  | succ i ih =>
    rw [h.row lo hi i] at m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    obtain ⟨u,p,rfl⟩ := ih (List.mem_filter.mp mz).1
    exact ⟨u,p,rfl⟩

theorem prev (i : Nat) (d : CanSend (active X) b)
    (m : send X (i+1) b ∈ (line (copies X (i+1)) (send X (i+1) v)).marks) :
    send X i b ∈ (line (copies X i) (send X i v)).marks ∧
    survives (copies X i) (active (copies X i)) (line (copies X i) (send X i v))
      (send X i b)=true := by
  rw [h.row lo hi i] at m
  obtain ⟨z,u,e⟩ := List.mem_map.mp m
  have l := h.bounds lo hi i
  have w := List.mem_filter.mp u
  have src := ((h.all i).ink _ l.1 l.2).window _ w.1
  have dom := (h.each i).dom l.1 l.2 (src.data ((h.each i).rows _
    (Nat.lt_of_lt_of_le (h.each i).pos l.1) l.2)).1
  rw [shiftInj (h.each i) dom (h.can d i) e] at w
  exact w

variable (mb : b∈(line X v).marks)
include mb

theorem lowPath (p : Strand (line X) ((line X v).paired b) t b)
    (low : t<(active X).pivot)
    (i : Nat) (m : send X i b ∈ (line (copies X i) (send X i v)).marks) :
    Strand (line (copies X i)) ((line (copies X i) (send X i v)).paired (send X i b))
      t (send X i b) := by
  have sh := h.rows v (Nat.lt_of_lt_of_le h.pos lo) hi
  have a := ((h.ink _ lo hi).window _ mb).data sh
  have d := h.dom lo hi a.1
  induction i with
  | zero => exact p
  | succ i ih =>
    have w := prev h lo hi i d m
    have edge := ih w.1
    have bound := h.bounds lo hi i
    have test := (h.each i).filterPass bound.2 bound.1 (details h lo hi mb i).1 w.2
    have L : t < (active (copies X i)).pivot := by
      have eq := h.high (v:=(active X).pivot) (Nat.le_refl _) i
      cases i with
      | zero => exact low
      | succ i =>
        rw [copies,(h.each i).ready.nextPivot (h.each i).ctrl]
        have := h.ready.longer h.ctrl i
        have := h.room;omega
    have R : send X i b<(copies X i).length := by
      have := h.strict d (by intro _ l;omega) a.2.1 i
      have := bound.2;omega
    have final := (h.each i).lowBottom (h.all i).ctrlTrace edge L R (h.can d i)
      (Nat.le_refl _) test
    rw [(details h lo hi mb i).2.1] at final
    rw [(details h lo hi mb (i+1)).2.1]
    exact final

theorem lowY (p : Strand (line X) ((line X v).paired b) t b)
    (low : t<(active X).pivot) (y : (line X v).afterPaired b < t)
    (i : Nat) (m : send X (i+1) b ∈ (line (copies X (i+1)) (send X (i+1) v)).marks) :
    (line X v).afterPaired b<(active X).minPt := by
  have sh := h.rows v (Nat.lt_of_lt_of_le h.pos lo) hi
  have a := ((h.ink _ lo hi).window _ mb).data sh
  have d := h.dom lo hi a.1
  induction i with
  | succ i ih => exact ih (prev h lo hi _ d m).1
  | zero =>
    have pass : survives X (active X) (line X v) b=true := (prev h lo hi 0 d m).2
    obtain ⟨z,w,q⟩ := Meet.fromLow p low
    have e := q.ends
    have f := w.first (x:=(line X v).paired b) (by omega) (Nat.le_refl _)
    unfold firstLow at f
    unfold survives trace at pass
    rw [f] at pass
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at pass
    rcases pass with u|⟨u,_⟩
    · omega
    exact h.stepBack (h.dom lo hi a.2.2.2.1) u

end BareStar

namespace Block
variable {k : Block}

def kept (k : Block) (v b : Nat) := k.atRaw b ∈ (bareRow k.X (k.atRaw v)).marks
def recAt (k : Block) (v b : Nat) := reads k.X (k.atRaw v) (k.φ b)

namespace SetUp
variable (a : k.SetUp) (lo : k.P ≤ v) (hi : v < k.X.length)
include a lo hi

theorem kept_iff :
    k.kept v b ↔ k.atRaw b ∈ (line (copies k.X (k.m+1)) (k.atRaw v)).marks := by
  rw [kept,a.bare (Nat.lt_of_lt_of_le a.ne (a.high lo)) (a.through lo hi (k.m+1))]

theorem source (mb : x ∈ (k.basic v).marks) :
    ∃ b, b ∈ (k.row v).marks ∧ k.kept v b ∧ k.φ b=x := by
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp mb
  change c ∈ (bareRow k.X (k.atRaw v)).marks at h
  rw [a.bare (Nat.lt_of_lt_of_le a.ne (a.high lo)) (a.through lo hi (k.m+1))] at h
  obtain ⟨b,m,rfl⟩ := BareStar.origin a.toBare lo (Nat.le_of_lt hi) _ h
  exact ⟨_,m,(a.kept_iff lo hi).mpr h,rfl⟩

theorem highKept (mb : b ∈ (k.row v).marks)
    (p : Strand (line k.X) ((k.row v).paired b) t b) (l : k.P≤t) :
    k.kept v b :=
  (a.kept_iff lo hi).mpr (BareStar.high a.toBare lo (Nat.le_of_lt hi) mb p l _)

theorem lowKept (mb : b ∈ (k.row v).marks)
    (p : Meet k.X z b) (l : (k.row v).paired b<z)
    (g : z<k.A ∨ ((k.row v).afterPaired b<k.A ∧ GoodStar k.X z)) : k.kept v b :=
  (a.kept_iff lo hi).mpr (BareStar.low a.toBare lo (Nat.le_of_lt hi) mb p l g _)

omit a lo hi in
theorem basicMark (mb : k.kept v b) : k.φ b ∈ (k.basic v).marks :=
  List.mem_map_of_mem mb

theorem probe (prior : k.PriorPivots (k.atRaw v))
    (mb : b ∈ (k.row v).marks) (m : k.kept v b)
    (p : Strand (line k.X) ((k.row v).paired b) t b) :
    Strand (line (k.front v)) ((k.basic v).paired (k.φ b))
      (if k.P≤t then k.φ t else t) (k.φ b) ∧
    k.recAt v b = if k.P≤t then k.pad t else [] := by
  have sh := a.rows _ (Nat.lt_of_lt_of_le a.pos lo) (Nat.le_of_lt hi)
  have w := (a.ink _ lo (Nat.le_of_lt hi)).window _ mb
  have e := w.data sh
  have ok := (a.kept_iff lo hi).mp m
  have l := Nat.le_of_lt hi
  have lt : k.atRaw b<k.atRaw v := a.toFrame.strict (a.dom lo l e.1)
    (by intro _ hh;exact (Nat.not_lt_of_ge lo hh).elim) e.2.1 _
  have bound : k.atRaw v < (copies k.X (k.m+1)).length := a.through lo hi (k.m+1)
  let t' := if k.P≤t then k.atRaw t else t
  have raw : Strand (bareRow k.X) ((bareRow k.X (k.atRaw v)).paired (k.atRaw b)) t' (k.atRaw b) := by
    rw [a.bare (Nat.lt_of_lt_of_le a.ne (a.high lo)) bound]
    have raw' : Strand (line (copies k.X (k.m+1)))
        ((line (copies k.X (k.m+1)) (k.atRaw v)).paired (k.atRaw b)) t' (k.atRaw b) := by
      unfold t'
      split
      · next j => exact BareStar.liftHigh a.toBare lo l mb p j _
      · next j => exact BareStar.lowPath a.toBare lo l mb p (Nat.lt_of_not_ge j) _ ok
    exact raw'.move (fun j h z => a.bare (by omega) (by omega))
  have lift : Strand (line (k.front v)) ((k.basic v).paired (k.φ b))
      (pin k.X t') (k.φ b) := by
    rw [((a.mapped lo hi).star sh (a.raisedShape lo) w).2.1]
    have m := (a.rawMap lo hi (k.m+1)).star sh
      (a.bareShape (Nat.lt_of_lt_of_le a.ne (a.high lo))) w
    rw [m.2.1] at raw
    apply raw.lift (pin k.X)
    intro z zl zh
    have ps : 0<z := by have := raw.ends;omega
    refine ⟨a.rising (a.bareShape ps).pivotLt,?_⟩
    rw [←a.streamHere (a.positive ps) (a.proper (a.high lo) (by omega))]
    rcases Nat.lt_or_ge z k.X.length with low|high
    · exact a.oldPivot ps low
    exact prior _ high (by omega)
  have read : k.recAt v b=(stage k.X (k.atRaw v)).book[pin k.X t'-1]?.getD [] := by
    rw [recAt,reads,record,trace,lift.chaseLast (Nat.le_refl _),Option.getD_some]
  have ends := raw.ends
  by_cases caseT : k.P≤t
  · simp only [t',if_pos caseT] at *
    exact ⟨lift,by rw [read,a.oneBook (a.high caseT) (a.rawStars (a.high caseT)) (by omega)];rfl⟩
  have old : t<k.X.length := by have := p.ends;omega
  simp only [t',if_neg caseT] at *
  rw [pinFixed (Nat.le_of_lt old)] at lift
  exact ⟨lift,by rw [read,a.oldBook (by omega) old];rfl⟩

end SetUp
end Block
end IBLP.WF030

/-! ## Gate -/
/-! The numerical part of a query. Its only use of the labels concerns
    the ancestors through the cut. This is crucial when a query on a
    larger prefix is used on a smaller one. -/
namespace IBLP.WF030.Block
open Board

structure Gate (k : Block) (s : Board) : Prop extends Fits k s where
  first : s.on k.A
  closed : ∀ i, s.on i → k.A < i → i ≤ k.P → ¬s.start i
  marked : ∀ i, s.on i → k.A ≤ i → i < k.P → s.hot i → GoodStar k.X i

variable {s d : Board} {k : Block} {x y v t i j z b r m : Nat} {g : Graph}

namespace Gate
variable (a : k.Gate s)
include a

theorem le : k.A≤k.P := a.ctrl.minimum
theorem cutGt : 0<k.P := a.pos
theorem cap : k.P≤s.raw.length := s.bounded a.cut

theorem hotBelow (w : Route s) (n : s.on i) (h : s.hot i) (l : i<k.P) :
    s.e i < k.A ∧ s.rho i < k.A := by
  have t := w.link n h
  obtain ⟨u,p,l',m',o⟩ := t.opens
  have m := (t.dest w).2.2.2.1
  have c : u≤k.A := Nat.le_of_not_gt (fun e => a.closed _ p e (by omega) o)
  omega

theorem rootFixed (p : s.start k.P) : k.A=k.P :=
  Nat.le_antisymm a.le (Nat.le_of_not_gt (fun e => a.closed _ a.cut e (Nat.le_refl _) p))

theorem lowRay (w : Route s) (h : s.Ray y y b g) (l : b<k.P) : y<k.A :=
  Nat.lt_of_le_of_lt h.low (a.hotBelow w h.on h.active l).2

theorem star (w : Route s) (h : s.Ray y y b g) :
    (∃ t, k.P≤t ∧ Strand (line k.X) (s.q y) t b) ∨
    (∃ z, Meet k.X z b ∧ s.q y < z ∧ y<k.A ∧ (z<k.A ∨ GoodStar k.X z)) := by
  induction h with
  | @one b n p l e =>
    have m := w.link n p
    rw [←e,m.fromSource.qeq]
    rcases Nat.lt_or_ge b k.P with low|high
    · have cut := (a.hotBelow w n p low).1
      refine .inr ⟨b,.base low,m.pLt,cut,?_⟩
      exact (Nat.lt_or_ge b k.A).imp id (fun h => a.marked _ n h low p)
    · exact .inl ⟨b,high,.last m.pLt (by
        exact congrArg Line.pivot (a.oldLine (Nat.lt_of_le_of_lt (Nat.zero_le _) m.pLt) (s.bounded n)))⟩
  | @more b g n p l t ih =>
    have m := w.link n p
    rcases Nat.lt_or_ge b k.P with low|high
    · have cut := Nat.lt_of_le_of_lt l (a.hotBelow w n p low).2
      have lt := Nat.lt_trans (t.incoming w).lt (Nat.lt_trans (t.lt w) m.pLt)
      refine .inr ⟨b,.base low,lt,cut,?_⟩
      exact (Nat.lt_or_ge b k.A).imp id (fun h => a.marked _ n h low p)
    have eq : (line k.X b).pivot=s.p b := by
      exact congrArg Line.pivot (a.oldLine (Nat.lt_of_le_of_lt (Nat.zero_le _) m.pLt) (s.bounded n))
    rcases ih with ⟨_,lo,st⟩|⟨z,e,u,v,d⟩
    · exact .inl ⟨_,lo,.step m.pLt eq st⟩
    · exact .inr ⟨z,.hop high m.pLt eq e,u,v,d⟩

theorem retain (w : Route s) (lo : k.P≤v) (hi : v≤s.raw.length)
    (mb : b∈(k.row v).marks) (p : (k.row v).paired b=s.q y)
    (q : (k.row v).afterPaired b=y) (h : s.Ray y y b g) :
    k.kept v b := by
  have upper := Nat.lt_of_le_of_lt hi a.length
  rcases a.star w h with ⟨_,l,u⟩|⟨z,e,l,r,d⟩
  · exact a.highKept lo upper mb (p.symm ▸ u) l
  · refine a.lowKept lo upper mb e (p.symm ▸ l) ?_
    rw [q]; exact d.imp id (fun t => ⟨r,t⟩)

theorem clone (sub : d.raw <+: k.X.dropLast)
    (on : ∀ i, i≤k.P → (d.on i ↔ s.on i))
    (domain : ∀ i, d.on i → CanSend k.C i)
    (starts : ∀ i, i≤k.P → d.on i → d.start i → s.start i)
    (heat : ∀ i, i<k.P → d.on i → d.hot i → s.hot i) : k.Gate d where
  toSetUp := a.toSetUp
  sub := sub
  cut := (on _ (Nat.le_refl _)).mpr a.cut
  domain := domain
  first := (on _ a.le).mpr a.first
  closed := fun i n e l p => a.closed i ((on i l).mp n) e l (starts i l n p)
  marked := fun i n e l p =>
    a.marked i ((on i (Nat.le_of_lt l)).mp n) e l (heat i l n p)

theorem iso (p : SameForm s d) : k.Gate d :=
  a.clone (by rw [p.raw];exact a.sub) (fun i _ => p.on i)
    (fun i n => a.domain i ((p.on i).mp n)) (fun i _ _ => (p.start i).mp)
    (fun i _ _ => (p.hot i).mp)

end Gate

theorem gateIff (p : SameForm s d) : Gate k d ↔ Gate k s :=
  ⟨fun e => e.iso p.symm,fun e => e.iso p⟩

end IBLP.WF030.Block

/-! ## Arc -/
/-! Numerical intervals along the visible route. Their internal points
    are exactly those enumerated by Raw.inside, in reverse order. -/
namespace IBLP.WF030
open Pos

variable {x y z b i j m n : Nat} {l r : List Nat}

theorem pathCons (x y z i : Nat) (l : List Nat) :
    pathAt x (y::l) z (i+1)=pathAt y l z i := rfl

theorem pathLeft (h : i≤l.length) :
    pathAt x (l++y::r) z i = pathAt x l y i := by
  unfold pathAt
  rw [←List.cons_append,List.getElem?_append_left (by simp;omega),List.getElem?_eq_getElem (by simp;omega)]
  rfl

theorem pathRight (x z y i) (l r) :
    pathAt x (l++y::r) z (l.length+1+i) = pathAt y r z i := by
  unfold pathAt
  rw [←List.cons_append,List.getElem?_append_right (by simp),List.length_cons,
    Nat.add_sub_cancel_left]

theorem pathFirst (x y) (l : List Nat) : pathAt x l y 1=l.head?.getD y := by cases l <;> rfl

theorem pathMem (h : i≤l.length) : pathAt x l y i ∈ x::l := by
  rw [pathAt,List.getElem?_eq_getElem (by simp;omega),Option.getD_some]
  exact List.getElem_mem _

namespace Board
variable {s t : Board}

inductive Arc (s : Board) (x : Nat) : List Nat → Nat → Prop where
  | single {y : Nat} : s.edge x y → s.Arc x [] y
  | snoc {y z : Nat} {l : List Nat} : s.Arc x l y → s.edge y z → s.Arc x (l++[y]) z

namespace Arc

theorem left (p : s.Arc x l y) : s.on x := by
  induction p with
  | single e => exact e.left
  | snoc _ _ h => exact h

theorem right (p : s.Arc x l y) : s.on y := by
  cases p with
  | single e => exact e.right
  | snoc _ e => exact e.right

theorem sorted (p : s.Arc x l y) : (x::l++[y]).Pairwise (·<·) := by
  induction p with
  | single e => simp [e.lt]
  | @snoc y z l u e ih =>
    rw [←List.cons_append,List.pairwise_append]
    rw [List.pairwise_append] at ih
    refine ⟨List.pairwise_append.mpr ih,by simp,?_⟩
    intro a h b k
    rw [List.mem_singleton.mp k]
    rcases List.mem_append.mp h with m|m
    · exact Nat.lt_trans (ih.2.2 a m y (List.mem_singleton_self _)) e.lt
    · rw [List.mem_singleton.mp m];exact e.lt

theorem lt (p : s.Arc x l y) : x<y :=
  (List.pairwise_append.mp p.sorted).2.2 _ List.mem_cons_self _ (List.mem_singleton_self _)

theorem inRange (p : s.Arc x l y) (h : z∈l) : s.on z ∧ x<z ∧ z<y := by
  induction p with
  | single => contradiction
  | snoc p e ih =>
    rcases List.mem_append.mp h with m|m
    · obtain ⟨n,u,v⟩ := ih m
      exact ⟨n,u,Nat.lt_trans v e.lt⟩
    · rw [List.mem_singleton.mp m]
      exact ⟨e.left,p.lt,e.lt⟩

theorem step (p : s.Arc x l y) (h : i≤l.length) :
    s.edge (pathAt x l y i) (pathAt x l y (i+1)) := by
  induction p generalizing i with
  | single e => rw [show i=0 by simpa using h];exact e
  | @snoc v w l p e ih =>
    rw [List.length_append,List.length_singleton] at h
    rcases Nat.eq_or_lt_of_le h with rfl|a
    · rw [show l.length+1=l.length+1+0 by rfl,pathRight,pathRight]; exact e
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with rfl|q
      · rw [pathLeft (Nat.le_refl _),show l.length+1=l.length+1+0 by rfl,pathRight]
        have tr := ih (Nat.le_refl _)
        rwa [pathEnd] at tr
      rw [pathLeft (Nat.le_of_lt q),pathLeft (Nat.succ_le_of_lt q)]
      exact ih (Nat.le_of_lt q)

theorem head (p : s.Arc x l y) : s.edge x (pathAt x l y 1) := p.step (Nat.zero_le _)

theorem firstLe (p : s.Arc x l y) : pathAt x l y 1≤y := by
  cases l with
  | nil => exact Nat.le_refl _
  | cons b l => exact Nat.le_of_lt (p.inRange List.mem_cons_self).2.2

theorem atOn (p : s.Arc x l y) (h : i≤l.length+1) : s.on (pathAt x l y i) := by
  rcases Nat.eq_or_lt_of_le h with rfl|l
  · rw [pathEnd]; exact p.right
  exact (p.step (Nat.le_of_lt_succ l)).left

theorem strict (p : s.Arc x l y) (h : i<j) (k : j≤l.length+1) :
    pathAt x l y i<pathAt x l y j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have t := (p.step (i:=j) (by omega)).lt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|a
    · exact t
    · exact Nat.lt_trans (ih a (by omega)) t

theorem atLt (p : s.Arc x l y) (h : i≤l.length) : pathAt x l y i<y := by
  have a := p.strict (i:=i) (j:=l.length+1) (by omega) (Nat.le_refl _)
  rwa [pathEnd] at a

theorem insideEq (p : s.Arc x l y) (h : y ≤ n) :
    inside s.raw x n y=l.reverse := by
  induction p generalizing n with
  | single e =>
    cases n with
    | zero => have := e.lt;omega
    | succ n =>
      rw [inside,if_pos (Nat.le_of_eq e.qeq)]
      rfl
  | snoc p e ih =>
    cases n with
    | zero => have := e.lt;omega
    | succ n =>
      rw [inside]
      have a := e.qeq
      unfold q at a
      rw [a,if_neg (Nat.not_le_of_lt p.lt),ih (by have := e.lt;omega),List.reverse_append]
      rfl

theorem calcInner (p : s.Arc x l y) : inner s.raw x y=l := by
  rw [inner,p.insideEq (Nat.le_refl _),List.reverse_reverse]

theorem unique (p : s.Arc x l y) (h : s.Arc x r y) : l=r :=
  p.calcInner.symm.trans h.calcInner

theorem app (a : s.Arc x l y) (b : s.Arc y r z) : s.Arc x (l++y::r) z := by
  induction b with
  | single e => exact .snoc a e
  | snoc _ e ih => simpa using Arc.snoc ih e

theorem cons (a : s.edge x b) (p : s.Arc b l y) : s.Arc x (b::l) y :=
  (Arc.single a).app p

theorem uncons (p : s.Arc x (b::l) y) : s.edge x b ∧ s.Arc b l y := by
  have step : ∀ j, j≤l.length → s.edge (pathAt b l y j) (pathAt b l y (j+1)) :=
    fun j h => p.step (i:=j+1) (by simp;omega)
  suffices u : ∀ n, n ≤ l.length → s.Arc b (l.take n) (pathAt b l y (n+1)) by
    have z := u _ (Nat.le_refl _)
    rw [List.take_length,pathEnd] at z
    exact ⟨p.head,z⟩
  intro n
  induction n with
  | zero => intro;exact .single (step 0 (Nat.zero_le _))
  | succ n ih =>
    intro r
    have z := Arc.snoc (ih (by omega)) (step _ r)
    rw [pathSucc (show n<l.length by omega)] at z
    rwa [List.take_succ_eq_append_getElem (show n<l.length by omega)]

theorem build (x : Nat) (l : List Nat) (y : Nat) (step : ∀ j, j≤l.length →
    s.edge (pathAt x l y j) (pathAt x l y (j+1))) : s.Arc x l y := by
  induction l generalizing x with
  | nil => exact .single (step 0 (Nat.zero_le _))
  | cons a l ih =>
    exact cons (step 0 (Nat.zero_le _)) (ih _ (fun j h => step (j+1) (by simp;omega)))

theorem visit (p : s.Arc x l y) {t : Board}
    (f : ∀ {i j}, s.edge i j → x≤i → j≤y → t.edge i j) : t.Arc x l y := by
  apply build
  intro i hi
  apply f (p.step hi)
  · cases i with
    | zero => exact Nat.le_refl _
    | succ i => exact Nat.le_of_lt (p.strict (i:=0) (by omega) (by omega))
  · rcases Nat.eq_or_lt_of_le hi with rfl|e
    · rw [pathEnd]; exact Nat.le_refl _
    · exact Nat.le_of_lt (p.atLt e)

end Arc

theorem Stem.arc (w : Stem s) (a : s.on x) (n : s.on y) (l : x<y) :
    s.Arc x (inner s.raw x y) y := by
  suffices e : ∃ l, s.Arc x l y by
    obtain ⟨l,p⟩ := e
    rw [p.calcInner];exact p
  induction y using Nat.strongRecOn with
  | ind y ih =>
    have e := w.parent n (by omega)
    rcases Nat.eq_or_lt_of_le (w.tight e a l) with t|t
    · exact ⟨_,.single ⟨⟨a,n,l⟩,t.symm⟩⟩
    obtain ⟨_,p⟩ := ih _ e.lt e.left t
    exact ⟨_,.snoc p e⟩

end Board
end IBLP.WF030

/-! ## Track -/
/-! # The boundary to supply and the receipt for one real block

All four diagrams are read at their actual addresses. A test on a
larger suffix is allowed to use the very same key (X,m) at a shorter
prefix. A receipt remembers numerical information for off-route rows,
but their labelling is entirely unnecessary.
-/
namespace IBLP.WF030.Block
open Pos Board
noncomputable section
open Classical

structure Icon (s t : Board) (i j : Nat) : Prop where
  on : t.on j
  pos : t.pos j=s.pos i
  slot : t.slot j=s.slot i
  start : t.start j ↔ s.start i

def shut (t : Board) (x y : Nat) :=
  ∀ z, t.on z → x < z → z ≤ y → ¬ t.start z

def mid (k : Block) (s t : Board) (y : Nat) :=
  inner t.raw (k.φ (s.q y)) (k.φ y)
def part (k : Block) (s t : Board) (y : Nat) :=
  pathAt (k.φ (s.q y)) (k.mid s t y) (k.φ y)
def width (k : Block) (s t : Board) (i : Nat) :=
  if s.hot i then (k.mid s t (s.rho i)).length else 0

structure Leg (k : Block) (s t : Board) (j : Nat) : Prop where
  first : s.slot j=0 → t.slot (k.part s t j 1)=0
  cont : ¬s.start j → shut t (k.φ (s.q j)) (k.φ j)
  fixed : j<k.P → j≤k.A → k.part s t j 1=j

/-- The low ray constraint is on the first child, hence it is
    evaluated at the *head*, irrespective of any added points. -/
def Rejoin (k : Block) (s t : Board) (i : Nat) :=
  t.Ray (s.rho i) (s.e i) (k.φ i) (s.J i)

structure LowSide (k : Block) (s t : Board) : Prop where
  point : ∀ i, s.on i → i<k.P → Icon s t i (k.φ i)
  leg : ∀ j, s.on j → 0<j → j<k.P → k.Leg s t j
  relay : ∀ i, s.on i → i<k.P → s.hot i → k.Rejoin s t i

structure Supply (k : Block) (s u : Board) : Prop extends LowSide k s u where
  raw : u.raw=k.Q
  endAt : u.tip=k.φ (s.q k.P)
  pending : u.hot u.tip ↔ s.hot (s.q k.P)
  dest : u.hot u.tip → u.rho u.tip=s.rho (s.q k.P)

structure Ask (s : Board) (r : Rank) (u : Board) (k : Block) : Prop where
  gate : k.Gate s
  rank : r=s.rank k.P
  supply : k.Supply s u

/-- The image of a hot exit. Only width i of the extra family members
    are visited. If the new destination follows a fixed address, this
    can be zero even when the family itself has several members. -/
structure RunHot (k : Block) (s t : Board) (i : Nat) : Prop where
  wide : k.width s t i=0 ∨ k.width s t i=(k.pad i).length
  on : ∀ j, j≤k.width s t i → t.on (k.φ i+j)
  new : ∀ j, 0<j → j≤k.width s t i →
    ¬t.start (k.φ i+j) ∧ t.slot (k.φ i+j)=t.slot (k.side i j) ∧
    s.J i (t.pos (k.side i j)) (t.pos (k.φ i+j))
  active : ∀ j, j≤k.width s t i →
    (t.hot (k.φ i+j) ↔ t.slot (k.side i (j+1))=0)
  head : ∀ j, j≤k.width s t i → t.hot (k.φ i+j) →
    t.rho (k.φ i+j)=(if j<k.width s t i then k.side i (j+1) else k.φ (s.rho i)) ∧
    t.J (k.φ i+j)=restrict (t.pos (k.side i (j+1))) (s.J i)

structure Track (k : Block) (s t : Board) : Prop extends LowSide k s t where
  raw : t.raw=k.done s.raw.length
  hits : k.Hits s.raw.length
  high : ∀ i, s.on i → k.P≤i → Icon s t i (k.φ i)
  move : ∀ j, s.on j → k.P≤j → k.Leg s t j
  root : t.q (k.φ k.P) = k.φ (s.q k.P)
  pass : ∀ i, s.on i → k.P≤i → s.hot i → k.RunHot s t i
  idle : ∀ i, s.on i → k.P≤i → ¬s.hot i → ¬t.hot (k.φ i)
  attachTo : ∀ i j, s.edge i j → k.P≤i → t.q (k.φ j) = k.φ i + k.width s t i
  tip : t.tip=k.φ s.tip+k.width s t s.tip

structure Reply (s : Board) (k : Block) (t : Board) : Prop extends Track k s t where
  src : s.Live
  out : t.Live
  gate : k.Gate s

variable {s t u : Board} {k : Block} {b : Rank} {x y i j : Nat}

theorem Icon.rank (h : Icon s t i j) : t.rank j=s.rank i :=
  Prod.ext h.pos h.slot

theorem shut.sub (h : shut t i j) (l : i≤x) (e : y≤j) : shut t x y :=
  fun z n a b => h z n (by omega) (by omega)

theorem shut.join (g : shut t x i) (h : shut t i y) : shut t x y := by
  intro z n l e
  rcases Nat.lt_or_ge i z with p|p
  · exact h _ n p e
  · exact g _ n l p

theorem widthCold (h : ¬s.hot i) : k.width s t i=0 := if_neg h
theorem widthHot (h : s.hot i) : k.width s t i=(k.mid s t (s.rho i)).length := if_pos h

theorem Track.icon (p : k.Track s t) (n : s.on i) : Icon s t i (k.φ i) :=
  (Nat.lt_or_ge i k.P).elim (p.point i n) (p.high i n)

theorem Track.legAll (p : k.Track s t) (n : s.on j) (h : 0<j) : k.Leg s t j :=
  (Nat.lt_or_ge j k.P).elim (p.leg j n h) (p.move j n)

theorem RunHot.le (p : k.RunHot s t i) : k.width s t i ≤ (k.pad i).length := by
  rcases p.wide with u|u <;> omega

theorem Reply.last (p : Reply s k t) : k.P≤s.tip := p.src.max p.gate.cut

theorem Reply.arc (p : Reply s k t) (n : s.on j) (h : 0<j) :
    t.Arc (k.φ (s.q j)) (k.mid s t j) (k.φ j) :=
  let a := p.src.parent n h
  p.out.arc (p.icon a.left).on (p.icon n).on (p.gate.toFits.strict a.left n a.lt)

theorem Reply.short (p : Reply s k t) (n : s.on j) (h : 0<j) (m : s.slot j≠0) :
    k.mid s t j=[] := by
  have sub := p.arc n h
  obtain ⟨e,l,w⟩ := p.src.prev n m
  have a := p.icon n
  have b := p.icon e.left
  have first := sub.head
  have endpt := sub.firstLe
  have lt := p.out.rankEdge first
  have eq : t.pos (k.φ (s.q j))=t.pos (k.φ j) := b.pos.trans (l.trans a.pos.symm)
  have eq' : t.slot (k.φ j)=t.slot (k.φ (s.q j))+1 := by rw [a.slot,b.slot,w]
  rcases Nat.eq_or_lt_of_le endpt with f|f
  · rw [f] at first
    exact sub.unique (.single first)
  have gt := p.out.rankLt first.right sub.right f
  change t.pos _ < t.pos _ ∨ t.pos _ = t.pos _ ∧ t.slot _ < t.slot _ at lt gt
  rw [←eq,eq'] at gt
  rcases lt with l|⟨l,a⟩ <;> rcases gt with r|⟨r,b⟩
  · exact (asymm l r).elim
  · rw [r] at l; exact (irrefl _ l).elim
  · rw [←l] at r; exact (irrefl _ r).elim
  · omega

end
end IBLP.WF030.Block

/-! ## Bound -/
/-! The bound of the supplier is smaller. The bound of the result is
    unchanged, even for a route which finishes at the family base while
    the table contains the entire rest of the family. -/
namespace IBLP.WF030
open Board Pos

namespace Board
variable {s : Board} {a b : Rank} {i : Nat}

theorem Route.bound (w : Route s) (h : prior (s.rank s.tip) b)
    (p : s.hot s.tip → Has b.1 (s.J s.tip)) : InsideB b s := by
  have rank : ∀ i, s.on i → prior (s.rank i) b := by
    intro i n
    rcases Nat.eq_or_lt_of_le (w.max n) with e|l
    · rwa [e]
    exact priorTrans (w.rankLt n w.top l) h
  have ink : ∀ i, s.on i → s.hot i → Has b.1 (s.J i) := by
    intro i n z
    rcases Nat.eq_or_lt_of_le (w.max n) with e|l
    · subst i;exact p z
    obtain ⟨j,r,_⟩ := w.before n w.top l
    exact (w.next r z).2.2.mono (priorLe (rank j r.right))
  constructor
  · intro i
    by_cases z : s.on i
    · exact rank _ z
    unfold Board.rank
    rw [s.off z];exact rank _ w.root
  · intro i
    by_cases z : s.on i
    · exact ink _ z
    unfold Board.hot Board.J
    rw [s.off z];exact ink _ w.root

theorem Route.boundCold (w : Route s) (h : prior (s.rank s.tip) b) (p : ¬ s.hot s.tip) :
    InsideB b s := w.bound h (fun e => (p e).elim)

theorem Route.cut (w : Route s) (n : s.on i) (p : s.hot i) (u : InsideB b s) :
    Arrow (s.pos (s.e i)) b.1 (s.pos (s.p i)) (s.pos i) (s.J i) :=
  (w.link n p).pass.atBound (u.graph p)

end Board

namespace Block
variable {s u t : Board} {k : Block} {a b : Rank} {x y i j v n : Nat}

theorem Ask.earlier (h : Ask s a u k) (l : s.InsideB b) : prior a b :=
  h.rank.symm ▸ l.lt k.P

theorem Hit.along (h : k.Hit i) (p : k.Fits s) (d : k.P≤i)
    (b : i ≤ s.raw.length) (row : Rows t.raw)
    (ext : k.front i <+: t.raw) (e : s.edge (s.p i) (s.e i)) (lt : s.e i < i) :
    k.pad i=k.mid s t (s.e i) := by
  have pos := Nat.lt_of_lt_of_le p.pos d
  have sh := p.rows i pos (Nat.le_trans b (Nat.le_of_lt p.length))
  change Shape (k.row i) i at sh
  rw [p.oldLine pos b] at sh
  rw [h.padded _ ext row,p.oldLine pos b,if_neg (Nat.ne_of_gt (periodLong sh lt)),
    mid,e.qeq]

namespace Reply
variable (p : Reply s k t)
include p
theorem plate (hi : k.P≤i) (l : i≤s.raw.length) : k.front i <+: t.raw := by
  rw [p.raw]
  exact p.gate.prior hi (Nat.le_succ_of_le l)

theorem hotPad (n : s.on i) (h : k.P≤i) (a : s.hot i) :
    k.pad i=k.mid s t (s.e i) :=
  let g := p.src.link n a
  (p.hits i h (s.bounded n)).along p.gate.toFits h (s.bounded n)
    p.out.rows (p.plate h (s.bounded n)) g.fromSource g.eLt

theorem toSide (n : s.on i) (h : k.P≤i) (a : s.hot i) :
    k.side i=k.part s t (s.e i) := by
  rw [side,p.gate.oldLine (Nat.lt_of_lt_of_le p.gate.pos h) (s.bounded n),p.hotPad n h a,
     part,(p.src.link n a).fromSource.qeq]

theorem hotArc (n : s.on i) (h : k.P≤i) (a : s.hot i) :
    t.Arc (k.φ (s.p i)) (k.pad i) (k.φ (s.e i)) := by
  have u := (p.src.link n a).fromSource
  have v := p.arc u.right (Nat.lt_of_le_of_lt (Nat.zero_le _) u.lt)
  rw [u.qeq] at v
  rw [p.hotPad n h a]; exact v

theorem copyRoot : t.edge (k.φ (s.q k.P)) (k.φ k.P) := by
  have e := p.src.parent p.gate.cut p.gate.pos
  exact ⟨⟨(p.icon e.left).on,(p.icon e.right).on,
    p.gate.toFits.strict e.left e.right e.lt⟩,p.root⟩

theorem rootShort : k.mid s t k.P=[] :=
  (p.arc p.gate.cut p.gate.pos).unique (.single p.copyRoot)

theorem atNew (lo : k.P ≤ i) (h : i≤s.raw.length) (le : j≤(k.pad i).length) :
    line t.raw (k.φ i+j) = k.atNew (k.φ i+j) := by
  rw [p.raw]; exact p.gate.lookup lo le h

theorem piv (lo : k.P ≤ i) (h : i≤s.raw.length) (le : j≤(k.pad i).length) :
    t.p (k.φ i+j)=k.side i j := by
  rw [Board.p,p.atNew lo h le];exact (p.hits i lo h).piv j le

theorem pivot (lo : k.P ≤ i) (h : i≤s.raw.length) :
    t.p (k.φ i)=k.φ (s.p i) := by
  have e := p.piv lo h (Nat.zero_le _)
  rw [side,pathZero,p.gate.oldLine (Nat.lt_of_lt_of_le p.gate.pos lo) h] at e
  exact e

theorem center (lo : k.P ≤ i) (h : i≤s.raw.length) (le : j≤(k.pad i).length) :
    t.e (k.φ i+j)=k.side i (j+1) := by
  rw [Board.e,p.atNew lo h le];exact (p.hits i lo h).cen j le

theorem endpoint (n : s.on i) (h : k.P≤i) (a : s.hot i) (r : s.InsideB b) :
    Has b.1 (restrict (t.pos (k.side i (k.width s t i + 1))) (s.J i)) := by
  have u := p.src.link n a
  have d := p.hotArc n h a
  let f := p.src.toRoute.cut n a r
  rw [p.toSide n h a,part,←p.hotPad n h a,u.fromSource.qeq]
  rcases Nat.eq_or_lt_of_le (p.pass i n h a).le with e|l
  · rw [e,pathEnd,(p.icon u.fromSource.right).pos,f.restrictSelf]
    exact f.has
  have t1 := d.step (i:=k.width s t i) (Nat.le_of_lt l)
  have j := d.atLt (Nat.succ_le_of_lt l)
  have small := p.out.posLt t1.right d.right j (by
    rw [(p.icon u.fromSource.right).slot];exact u.boundary)
  rw [(p.icon u.fromSource.right).pos] at small
  have m := p.out.mono d.left t1.right (Nat.le_of_lt
    (d.strict (i:=0) (j:=k.width s t i+1) (by omega) (by omega)))
  rw [(p.icon u.fromSource.left).pos] at m
  obtain ⟨_,y⟩ := f.total small
  exact (f.initial y m).up (f.lt y)

theorem stays (r : s.InsideB b) : t.InsideB b := by
  have a := p.icon p.src.top
  by_cases h : s.hot s.tip
  · have u := p.pass _ p.src.top p.last h
    apply p.out.toRoute.bound
    · rw [p.tip]
      by_cases z : k.width s t s.tip=0
      · rw [z,Nat.add_zero,a.rank];exact r.lt _
      · exact .inl ((r.graph h).facts.2
          (u.new _ (Nat.pos_of_ne_zero z) (Nat.le_refl _)).2.2).2
    · rw [p.tip]
      intro ht
      rw [(u.head _ (Nat.le_refl _) ht).2]
      exact p.endpoint p.src.top p.last h r
  · have u := p.tip
    rw [widthCold h,Nat.add_zero] at u
    apply p.out.toRoute.boundCold
    · rw [u,a.rank];exact r.lt _
    · rw [u]; exact p.idle _ p.src.top p.last h

end Reply
end Block
end IBLP.WF030

/-! ## BlockSlice -/
/-! All raw tests respect both kinds of slice.  The only graph operations
    are composition along a ray and restriction at a named point. -/
namespace IBLP.WF030
open Board Pos
namespace Block
noncomputable section
variable {op : Request} {L : Slice op} {s t u : Board} {k : Block}
variable {a b : Rank} {i j : Nat} {f : Pos → Pos}

@[simp] theorem mid_map (k : Block) (s t : Board) (f : Pos → Pos) (i) :
    k.mid (s.push f) (t.push f) i=k.mid s t i := rfl
@[simp] theorem part_map (k : Block) (s t : Board) (f : Pos → Pos) (i) :
    k.part (s.push f) (t.push f) i=k.part s t i := rfl
@[simp] theorem width_map (k : Block) (s t : Board) (f : Pos → Pos) (i) :
    k.width (s.push f) (t.push f) i=k.width s t i := by
  by_cases h : s.hot i
  · rw [widthHot ((push_hot _ _ _).mpr h),widthHot h,push_rho];rfl
  · rw [widthCold (mt (push_hot _ _ _).mp h),widthCold h]

theorem iconIff (p : Listed L s) (q : Listed L t) :
    Icon (s.push L.cut) (t.push L.cut) i j ↔ Icon s t i j := by
  constructor
  · intro x
    exact ⟨x.on,L.inj (q.pt _) (p.pt _) x.pos,x.slot,x.start⟩
  · intro x
    exact ⟨x.on,congrArg _ x.pos,x.slot,x.start⟩

theorem legIff : k.Leg (s.push f) (t.push f) j ↔ k.Leg s t j :=
  ⟨fun h => ⟨h.first,h.cont,h.fixed⟩,fun h => ⟨h.first,h.cont,h.fixed⟩⟩

theorem rejoinIff (p : Listed L s) (q : Listed L t) :
    k.Rejoin (s.push L.cut) (t.push L.cut) i ↔ k.Rejoin s t i := by
  unfold Rejoin
  rw [push_rho,push_J]
  exact q.ray (p.ends _)

theorem lowIff (p : Listed L s) (q : Listed L t) :
    k.LowSide (s.push L.cut) (t.push L.cut) ↔ k.LowSide s t := by
  constructor
  · intro h
    exact ⟨fun _ n l => (iconIff p q).mp (h.point _ n l),fun _ n l e => (legIff (f:=L.cut)).mp (h.leg _ n l e),
      fun _ n l r => (rejoinIff p q).mp (h.relay _ n l ((push_hot _ _ _).mpr r))⟩
  · intro h
    exact ⟨fun _ n l => (iconIff p q).mpr (h.point _ n l),fun _ n l e => legIff.mpr (h.leg _ n l e),
      fun _ n l r => (rejoinIff p q).mpr (h.relay _ n l ((push_hot _ _ _).mp r))⟩

theorem supplyIff (p : Listed L s) (q : Listed L u) :
    k.Supply (s.push L.cut) (u.push L.cut) ↔ k.Supply s u := by
  constructor
  · intro h
    have a := h.pending
    have b := h.dest
    simp only [push_tip,push_hot,push_rho] at a b
    exact ⟨(lowIff p q).mp h.toLowSide,h.raw,h.endAt,a,b⟩
  · intro h
    refine ⟨(lowIff p q).mpr h.toLowSide,h.raw,h.endAt,?_,?_⟩ <;>
      simp only [push_tip,push_hot,push_rho]
    · exact h.pending
    · exact h.dest

theorem askIff (p : Listed L s) (q : Listed L u) (ka : Known L.D a) :
    Ask (s.push L.cut) (along L.cut a) (u.push L.cut) k ↔ Ask s a u k := by
  constructor
  · intro h
    have eq : a=s.rank k.P := Prod.ext
      (L.inj ((knownRank L.closed.finite).mp ka) (p.pt k.P) (congrArg Prod.fst h.rank))
      (by have hs := congrArg Prod.snd h.rank; exact hs)
    exact ⟨(gateIff (.mapped _ _)).mp h.gate,eq,(supplyIff p q).mp h.supply⟩
  · intro h
    exact ⟨(gateIff (.mapped _ _)).mpr h.gate,congrArg _ h.rank,(supplyIff p q).mpr h.supply⟩

theorem hotIff (p : Listed L s) (q : Listed L t) :
    k.RunHot (s.push L.cut) (t.push L.cut) i ↔ k.RunHot s t i := by
  have E (j : Nat) : image L.cut (t.J (k.φ i+j)) =
        restrict (L.cut (t.pos (k.side i (j+1)))) (image L.cut (s.J i)) ↔
        t.J (k.φ i+j)=restrict (t.pos (k.side i (j+1))) (s.J i) := by
    rw [←L.imageRestrict (p.ends i) (q.pt _)]
    exact L.imageIff (q.ends _) ((p.ends _).part _)
  have V (j : Nat) : image L.cut (s.J i) (L.cut (t.pos (k.side i j)))
        (L.cut (t.pos (k.φ i+j))) ↔ s.J i (t.pos (k.side i j)) (t.pos (k.φ i+j)) :=
    L.edgeIff (p.rel i) (p.sm i) (q.pt _) (q.pt _)
  constructor
  · intro z
    have e := z.wide
    have n := z.on
    have w := z.new
    have a := z.active
    have h := z.head
    simp only [width_map,push_hot,push_slot,push_start,push_on,push_rho,push_pos,push_J,E,V]
      at e n w a h
    exact ⟨e,n,w,a,h⟩
  · intro z
    constructor <;>
      simp only [width_map,push_hot,push_slot,push_start,push_on,push_rho,push_pos,push_J,E,V]
    · exact z.wide
    · exact z.on
    · exact z.new
    · exact z.active
    · exact z.head

theorem trackIff (p : Listed L s) (q : Listed L t) :
    k.Track (s.push L.cut) (t.push L.cut) ↔ k.Track s t := by
  constructor
  · intro d
    have u := d.attachTo
    have v := d.tip
    simp only [width_map,push_tip] at u v
    refine ⟨(lowIff p q).mp d.toLowSide,d.raw,d.hits,fun _ n l =>
      (iconIff p q).mp (d.high _ n l),fun _ n l => (legIff (f:=L.cut)).mp (d.move _ n l),d.root,?_,?_,u,v⟩
    · exact fun _ n l h => (hotIff p q).mp (d.pass _ n l ((push_hot _ _ _).mpr h))
    · exact fun _ n l h e => d.idle _ n l (mt (push_hot _ _ _).mp h) ((push_hot _ _ _).mpr e)
  · intro d
    refine ⟨(lowIff p q).mpr d.toLowSide,d.raw,d.hits,fun _ n l =>
      (iconIff p q).mpr (d.high _ n l),fun _ n l => legIff.mpr (d.move _ n l),d.root,?_,?_,?_,?_⟩
    · exact fun _ n l h => (hotIff p q).mpr (d.pass _ n l ((push_hot _ _ _).mp h))
    · exact fun _ n l h e => d.idle _ n l (mt (push_hot _ _ _).mpr h) ((push_hot _ _ _).mp e)
    · simp only [width_map];exact d.attachTo
    · simp only [width_map,push_tip];exact d.tip

theorem replyIff (p : Listed L s) (q : Listed L t) (w : Checks L.D) (kb : Known L.D b)
    (src : InsideB b s) (dst : InsideB b t) :
    Reply (s.push L.cut) k (t.push L.cut) ↔ Reply s k t := by
  constructor
  · intro d
    exact ⟨(trackIff p q).mp d.toTrack,(p.live w kb src).mp d.src,
      (q.live w kb dst).mp d.out,(gateIff (.mapped _ _)).mp d.gate⟩
  · intro d
    exact ⟨(trackIff p q).mpr d.toTrack,(p.live w kb src).mpr d.src,
      (q.live w kb dst).mpr d.out,(gateIff (.mapped _ _)).mpr d.gate⟩

end
end Block
end IBLP.WF030

/-! ## Winning -/
/-! The actual predicate used for the root construction. -/
namespace IBLP.WF030
open Board Pos
noncomputable section

def trials : Game where
  State := Board
  coding := inferInstance
  Key := Block
  numbering := inferInstance
  finite := Block.known
  within := InsideB
  safe := Live
  query := Block.Ask
  reply := fun s _ _ k t => Block.Reply s k t
  earlier := fun h p _ => p.earlier h
  stays := fun h _ _ p => p.stays h

def demands : Game.Spec trials where
  Arg := Need
  coding := inferInstance
  push := Need.push
  want := fun _ => Need.Matches

variable {op : Request} {L : Slice op}

def interpretation (L : Slice op) (h : Checks L.D)
    (ok : trials.Closed L.D) (sel : Provided.Gets demands.search L.D) :
    Game.Model demands L where
  down s := Board.push s L.cut
  lower := by
    intro b s kb ks w
    exact (InsideB.listed (L:=L) w ks).smaller kb w
  raise := by
    intro b t kb w
    exact ⟨_,Board.pull L kb w⟩
  safe := by
    intro b s kb ks w
    exact ((InsideB.listed (L:=L) w ks).live h kb w).symm
  test := by
    intro b s a u k kb ks w ka ku r
    exact (Block.askIff (k:=k) (InsideB.listed (L:=L) w ks)
      (InsideB.listed (L:=L) r ku) ka).symm
  ans := by
    intro b s a u k t kb ks w ka ku r kt z
    exact (Block.replyIff (k:=k) (InsideB.listed (L:=L) w ks)
      (InsideB.listed (L:=L) z kt) h kb w z).symm
  ok := ok
  select := sel
  keep := by
    intro b p s _ _ ks w m
    exact Need.Matches.push (L:=L) m (InsideB.listed w ks)

def Gamma (b : Rank) (s : Board) := trials.Win b s

variable {b a c : Rank} {s t u v : Board} {k : Block}

namespace Gamma

theorem room (g : Gamma b s) : InsideB b s := Game.Win.room g
theorem live (g : Gamma b s) : Live s := Game.Win.good g
theorem complete (g : Gamma b s) : Complete s.raw := g.live.complete
theorem sound (g : Gamma b s) : Sound s.raw := g.live.sound
theorem bound (g : Gamma b s) (h : InsideB a s) : Gamma a s :=
  Game.Win.rebound g h

theorem reply (g : Gamma b s) (h : Block.Ask s a u k) (p : Gamma a u) :
    ∃ t, Block.Reply s k t ∧ Gamma b t :=
  by
    have m : trials.Move s a u k := ⟨h,p⟩
    exact Game.Win.answer g m

theorem intro (P : Board → Prop) (good : ∀ s, P s → Live s)
    (back : ∀ s, P s → ∀ a u k, Block.Ask s a u k → Gamma a u →
      ∃ t, Block.Reply s k t ∧ (P t ∨ Gamma b t))
    (w : InsideB b s) (h : P s) : Gamma b s :=
  Game.establish (G:=trials) (b:=b) P good
    (fun s p a u k m => back s p a u k m.1 m.2) w h

theorem lift {R : Board → Board → Prop} (g : Gamma b s) (w : InsideB c t) (r : R s t)
    (good : ∀ {s t}, R s t → Live s → Live t)
    (back : ∀ {s t a u k}, R s t → Gamma b s → Block.Ask t a u k → Gamma a u →
       ∃ x y, Gamma b x ∧ Block.Reply t k y ∧ R x y) :
    Gamma c t :=
  Game.Win.project (R:=R) g w r good
    (fun rel h m => back rel h m.1 m.2)

end Gamma

/-- One slice is adequate for all ranks and all requests at once. -/
structure Adequate (L : Slice op) : Prop where
  select : ∀ {b : Rank} {s : Board}, L.D (.pt b.1) → Gamma b s →
      ∃ t, Gamma (along L.cut b) t ∧ Mirrors L s t
  keep : ∀ {b : Rank} {s : Board}, L.D (.pt b.1) → Known L.D s → Gamma b s →
      Gamma (along L.cut b) (s.push L.cut)

theorem adequate (L : Slice op) (h : Checks L.D) (ok : trials.Closed L.D)
    (sel : Provided.Gets demands.search L.D) : Adequate L := by
  let M := interpretation L h ok sel
  constructor
  · intro b s kb g
    obtain ⟨p,kp,r,f⟩ := Need.full L g.live.toRoute
    obtain ⟨t,w,m⟩ := M.reflect (b:=b) ((knownRank L.closed.finite).mpr kb)
      (p:=p) (s:=s) kp g r
    exact ⟨t,w,f t m⟩
  · intro b s kb ks g
    exact (M.win M.ok b ((knownRank L.closed.finite).mpr kb) s ks g.room).mp g

theorem obtainSlices (seed : List Atom) :
    ∃ op, Adequate (.narrow op) ∧ Names (Narrow.part op) seed ∧
          Adequate (.broad op) ∧ Names (Broad.part op) seed := by
  obtain ⟨f,⟨a,c,d⟩,n,⟨z,y,x⟩,m⟩ :=
    (checks.and (trials.closed.and (Provided.get demands.search))).both seed
  exact ⟨f,adequate _ a c d,n,adequate _ z y x,m⟩

theorem horizontal (g : Gamma b s) (top : b.1=Pos.k ∨ b.1=Pos.top) :
    ∃ f, ∃ L : Slice f, Adequate L ∧ L.Flat b.1 ∧ Known L.D s ∧
    Gamma (along L.cut b) (s.push L.cut) := by
  obtain ⟨f,small,sn,large,ln⟩ := obtainSlices (Packet.bytes s)
  have h : ∃ L : Slice f, Adequate L ∧ L.Flat b.1 ∧ Known L.D s := by
    rcases top with p|p
    · exact ⟨_,small,by rw [p];exact Slice.lowFlat f,sn⟩
    · exact ⟨_,large,by rw [p];exact Slice.highFlat f,ln⟩
  obtain ⟨A,x,y,z⟩ := h
  exact ⟨f,A,x,y,z,x.keep y.1 z g⟩

theorem vertical (g : Gamma (.top,1) s) :
    ∃ f, Adequate (.narrow f) ∧ Known (Narrow.part f) s ∧
      Gamma (Across.θ f,1) (s.push (Across.L f).cut) := by
  obtain ⟨f,h,n,_⟩ := obtainSlices (Packet.bytes s)
  exact ⟨f,h,n,h.keep (b:=(.top,1)) (s:=s) (Narrow.closed f).cap n g⟩

end
end IBLP.WF030

/-! ## Stretch -/
/-! Widths and visited family members under one reply. -/
namespace IBLP.WF030
open Board Pos

theorem pathRange {b y n j : Nat} (l : j≤n) :
    pathAt b (List.range' (b+1) n) y j=b+j := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [pathSucc (by simp;omega),List.getElem_range']
    omega

theorem Board.Arc.range {s : Board} {b y n : Nat}
    (e : s.edge (b+n) y) (w : Stem s) (on : ∀ j, j≤n → s.on (b+j)) :
    s.Arc b (List.range' (b+1) n) y := by
  apply Arc.build
  intro i h
  rw [List.length_range'] at h
  rw [pathRange h]
  rcases Nat.eq_or_lt_of_le h with rfl|l
  · have := pathEnd (x:=b) (l:=List.range' (b+1) i) (y:=y)
    rw [List.length_range'] at this
    rwa [this]
  · rw [pathRange l]
    exact w.immediate (on i h) (on _ l) (by omega) (fun _ _ p => by omega)

namespace Block
variable {k : Block} {s t : Board} {x y v i j z b : Nat} {g : Graph}

theorem SetUp.disjoint (a : k.SetUp) (h : k.P ≤ i) (l : i < j) :
    k.φ i+(k.pad i).length < k.φ j := by
  rcases Nat.eq_or_lt_of_le (show i+1≤j from l) with rfl|e
  · rw [a.step h];exact Nat.lt_succ_self _
  have q := a.siteOrder (Nat.le_succ_of_le h) e k.m
  change k.φ (i+1)<k.φ j at q
  rw [a.step h] at q;omega

namespace Reply
variable (p : Reply s k t)
include p

theorem mono (n : s.on i) (m : s.on j) (l : i≤j) : k.φ i ≤ k.φ j :=
  (Nat.eq_or_lt_of_le l).elim (fun e => e ▸ Nat.le_refl _) (fun a =>
    Nat.le_of_lt (p.gate.toFits.strict n m a))

theorem arcAlong (e : s.edge x y) : t.Arc (k.φ x) (k.mid s t y) (k.φ y) := by
  have a := p.arc e.right (Nat.lt_of_le_of_lt (Nat.zero_le _) e.lt)
  rwa [e.qeq] at a

theorem distance (n : s.on i) (l : k.P≤i) :
    k.width s t i ≤ (k.pad i).length := by
  by_cases m : s.hot i
  · exact (p.pass i n l m).le
  rw [widthCold m];omega

theorem present (n : s.on i) (l : k.P≤i) (d : j≤k.width s t i) :
    t.on (k.φ i+j) := by
  by_cases m : s.hot i
  · exact (p.pass i n l m).on _ d
  rw [widthCold m] at d
  rw [show j=0 by omega];exact (p.icon n).on

theorem stretch (e : s.edge x y) (h : k.P≤x) :
    k.mid s t y=List.range' (k.φ x+1) (k.width s t x) := by
  have l := p.distance e.left h
  have u := p.gate.disjoint h e.lt
  exact (p.arcAlong e).unique (.range
    ⟨⟨p.present e.left h (Nat.le_refl _),(p.icon e.right).on,by omega⟩,
       p.attachTo x y e h⟩ p.out.toStem (fun _ => p.present e.left h))

theorem midLen (e : s.edge x y) (h : k.P≤x) :
    (k.mid s t y).length=k.width s t x := by rw [p.stretch e h,List.length_range']

theorem partEq (e : s.edge x y) (h : k.P≤x) (l : j≤k.width s t x) :
    k.part s t y j=k.φ x+j := by
  rw [part,p.stretch e h,e.qeq,pathRange l]

omit p in
theorem partEnd (y) : k.part s t y ((k.mid s t y).length+1) = k.φ y := pathEnd

theorem narrow (n : s.on y) (h : 0<y) (l : y<k.A) : k.mid s t y=[] := by
  have lt := p.gate.le
  have v := p.leg y n h (by omega)
  have u := p.arc n h
  have e := v.fixed (by omega) (by omega)
  have a := u.head
  change t.edge (k.φ _) (k.part s t y 1) at a
  rw [e] at a
  exact u.unique (.single (by rw [p.gate.old y l];exact a))

theorem partFirst (n : s.on y) (h : 0<y) (l : y<k.A) : k.part s t y 1=y := by
  have := p.gate.le
  exact (p.leg y n h (by omega)).fixed (by omega) (by omega)

theorem narrowWidth (n : s.on i) (z : s.hot i) (l : s.rho i<k.A) :
    k.width s t i=0 := by
  have a := (p.src.link n z).dest p.src.toRoute
  rw [widthHot z,p.narrow a.1 a.2.1 l];rfl

/-- Equal widths by induction on the actual destination (rho),
    not just on the next centre (E). -/
theorem rayWidth (r : s.Ray y y b g) (l : k.A≤y) :
    k.P≤b ∧ k.width s t b=(k.mid s t y).length := by
  induction b using Nat.strongRecOn generalizing g with
  | ind b ih =>
    have d : k.P ≤ b := Nat.le_of_not_gt
      (fun u => Nat.not_lt_of_ge l (p.gate.lowRay p.src.toRoute r u))
    refine ⟨d,?_⟩
    rw [widthHot r.active]
    rcases Nat.eq_or_lt_of_le r.low with e|e
    · rw [e]
    obtain ⟨_,v⟩ := (p.src.link r.on r.active).stack
    obtain ⟨m,pre,_⟩ := r.split p.src.toRoute v e
    have adj := v.incoming p.src.toRoute
    have u := ih _ (Nat.lt_trans adj.lt (v.lt p.src.toRoute)) pre
    rw [p.midLen adj u.1,u.2]

theorem rayPad (r : s.Ray y y b g) (l : k.A≤y) :
    (k.pad b).length=(k.mid s t y).length := by
  have d := p.rayWidth r l
  rw [p.hotPad r.on d.1 r.active]
  rcases r.step_cases p.src.toRoute with ⟨e,_⟩|⟨_,f,t',_⟩
  · rw [e]
  · have n := p.rayWidth t' l
    rw [p.midLen (p.src.link r.on r.active).fromSource n.1,n.2]

theorem wideWidth (n : s.on i) (z : s.hot i) (l : k.A≤s.rho i) :
    k.P≤i ∧ k.width s t i=(k.pad i).length := by
  obtain ⟨_,r⟩ := (p.src.link n z).stack
  exact ⟨(p.rayWidth r l).1,(p.rayWidth r l).2.trans (p.rayPad r l).symm⟩

theorem firstHot (n : s.on i) (d : k.P≤i) (z : s.hot i) : t.hot (k.φ i) := by
  have h := p.src.link n z
  apply ((p.pass i n d z).active 0 (Nat.zero_le _)).mpr
  rw [p.toSide n d z]
  exact (p.legAll h.fromSource.right (Nat.lt_of_le_of_lt
    (Nat.zero_le _) h.fromSource.lt)).first h.boundary

theorem lastHot (n : s.on i) (d : k.P≤i) (z : s.hot i) :
    t.hot (k.φ i+k.width s t i) := by
  have u := p.pass i n d z
  rcases u.wide with v|v
  · rw [v];exact p.firstHot n d z
  apply (u.active _ (Nat.le_refl _)).mpr
  have h := p.src.link n z
  rw [v,p.toSide n d z,p.hotPad n d z,part,pathEnd,
    (p.icon h.fromSource.right).slot,h.boundary]

theorem tipHot : t.hot t.tip ↔ s.hot s.tip := by
  rw [p.tip]
  constructor
  · intro h
    apply Classical.byContradiction
    intro c
    rw [widthCold c] at h
    exact p.idle _ p.src.top p.last c h
  · exact p.lastHot p.src.top p.last

theorem tipRho (z : s.hot s.tip) : t.rho t.tip = k.φ (s.rho s.tip) := by
  rw [p.tip,((p.pass _ p.src.top p.last z).head _ (Nat.le_refl _)
    (p.lastHot p.src.top p.last z)).1,if_neg (Nat.lt_irrefl _)]

end Reply
end Block
end IBLP.WF030

/-! ## Carry -/
/-! # Moving composite equalities

For y before A we need the entire old composite at the first child.
For y at or after A use all columns of a uniform rectangle, restricting
the composite to the new boundary of each column.
-/
namespace IBLP.WF030.Block.Reply
open Board Pos

variable {k : Block} {s t : Board} {y x b j : Nat} {g h : Graph}
variable (p : Reply s k t)
include p

theorem firstRay (n : s.on b) (a : s.hot b) (l : k.P≤b)
    (on : s.on y) (u : y≤s.rho b) (sm : y<k.A) :
    t.Ray (k.φ y) (k.part s t (s.e b) 1) (k.φ b)
      (restrict (t.pos (k.part s t (s.e b) 1)) (s.J b)) := by
  have d := p.src.link n a
  have e := d.dest p.src.toRoute
  have w := p.pass b n l a
  have v := p.firstHot n l a
  have head := w.head 0 (Nat.zero_le _) v
  rw [←p.toSide n l a,←head.2]
  apply Ray.one (p.icon n).on v
  · change k.φ y ≤ t.rho (k.φ b+0)
    rw [head.1]
    split
    · next h =>
      have hh : y≤s.e b := Nat.le_trans u e.2.2.2.1
      · have r : y < s.e b := by
          rcases Nat.eq_or_lt_of_le hh with f|f
          · have n0 : s.rho b<k.A := by omega
            rw [p.narrowWidth n a n0] at h;omega
          exact f
        have lt := p.src.tight d.fromSource on r
        have f := (p.hotArc n l a).head.lt
        unfold side
        rw [p.gate.oldLine (Nat.lt_of_lt_of_le p.gate.pos l) (s.bounded n)]
        exact Nat.le_trans (p.mono on d.fromSource.left lt) (Nat.le_of_lt f)
    · exact p.mono on e.1 u
  · exact p.center l (s.bounded n) (Nat.zero_le _)

theorem fixedRay (r : s.Ray y y b g) (l : y<k.A) :
    t.Ray y y (k.φ b) g := by
  induction r with
  | @one b n a u z =>
    rcases Nat.lt_or_ge b k.P with lo|hi
    · have d := p.relay b n lo a
      unfold Rejoin at d
      rw [z] at d
      exact d.relax u
    · have k0 := p.src.link n a
      have ny : s.on y := z ▸ k0.fromSource.right
      have y0 : 0<y := z ▸ Nat.lt_of_le_of_lt (Nat.zero_le _) k0.fromSource.lt
      have d := p.firstRay n a hi ny u l
      have e := (p.icon ny).pos
      rw [p.gate.old y l] at e
      rw [z,p.partFirst ny y0 l,e,p.gate.old y l,←z,k0.pass.restrictSelf,z] at d
      exact d
  | @more b g n a u r ih =>
    have d := p.src.link n a
    rcases Nat.lt_or_ge b k.P with lo|hi
    · have q := p.gate.hotBelow p.src.toRoute n a lo
      have f := p.relay b n lo a
      have m : t.q (s.e b)=k.φ (s.p b) := by
        have e := d.fromSource
        have a := p.arc e.right (Nat.lt_of_le_of_lt (Nat.zero_le _) e.lt)
        have h := a.head
        change t.edge (k.φ (s.q (s.e b))) (k.part s t (s.e b) 1) at h
        rw [p.partFirst e.right (Nat.lt_of_le_of_lt (Nat.zero_le _) e.lt) q.1,e.qeq] at h
        exact h.qeq
      rw [←m] at ih
      exact ih.join (Ray.relax f u) p.out.toRoute
    · have f := p.firstRay n a hi (r.src p.src.toRoute) u l
      rw [p.gate.old y l] at f
      have e := (p.arcAlong d.fromSource).head
      change t.edge (k.φ (s.p b)) (k.part s t (s.e b) 1) at e
      have j := ih
      rw [←e.qeq] at j
      have v := j.join f p.out.toRoute
      rw [thenInitial _ (ih.bound p.out.toRoute e)] at v
      exact v

theorem rayPosition (r : s.Ray y y b g) (l : k.A≤y)
    (j0 : 0<j) (h : j≤(k.mid s t y).length) :
    t.slot (k.φ b+j)=t.slot (k.part s t y j) ∧
      g (t.pos (k.part s t y j)) (t.pos (k.φ b+j)) := by
  induction r with
  | @one b n a low e =>
    have d := p.rayWidth (.one n a low e) l
    have v := ((p.pass b n d.1 a).new j j0 (by rw [d.2];exact h)).2
    rwa [p.toSide n d.1 a,e] at v
  | @more b g n a low r ih =>
    have d := p.rayWidth (.more n a low r) l
    have v := ((p.pass b n d.1 a).new j j0 (by rw [d.2];exact h)).2
    have q := p.rayWidth r l
    rw [p.toSide n d.1 a,p.partEq (p.src.link n a).fromSource q.1
        (q.2.symm ▸ h)] at v
    exact ⟨v.1.trans ih.1,_,ih.2,v.2⟩

theorem rayMark (r : s.Ray y y b g) (l : k.A≤y) (h : j≤(k.mid s t y).length) :
    t.slot (k.side b (j+1))=t.slot (k.part s t y (j+1)) := by
  have d := p.rayWidth r l
  have w := p.src.link r.on r.active
  rw [p.toSide r.on d.1 r.active]
  rcases r.step_cases p.src.toRoute with ⟨e,_⟩|⟨_,f,t',_⟩
  · rw [e]
  rcases Nat.eq_or_lt_of_le h with e|e
  · have m := p.rayPad r l
    rw [p.hotPad r.on d.1 r.active] at m
    rw [←m] at e
    rw [e,part,pathEnd,m,part,pathEnd,(p.icon w.fromSource.right).slot,
      (p.icon (r.src p.src.toRoute)).slot,w.boundary,r.slot p.src.toRoute]
  have q := p.rayWidth t' l
  rw [p.partEq w.fromSource q.1 (by rw [q.2];exact e)]
  exact (p.rayPosition t' l (by omega) e).1

theorem rayOn (r : s.Ray y y b g) (l : k.A≤y) (h : j≤(k.mid s t y).length) :
    t.on (k.φ b+j) :=
  let d := p.rayWidth r l
  (p.pass b r.on d.1 r.active).on j (by rw [d.2];exact h)

theorem rayPair (r : s.Ray y y b g) (l : k.A≤y) (h : j≤(k.mid s t y).length)
    (slot : t.slot (k.part s t y (j+1))=0) :
    t.hot (k.φ b+j) ∧ t.J (k.φ b+j)=restrict (t.pos (k.side b (j+1))) (s.J b) ∧
    k.part s t y (j+1)≤t.rho (k.φ b+j) := by
  have d := p.rayWidth r l
  have w := p.pass b r.on d.1 r.active
  have le : j≤k.width s t b := by rw [d.2];exact h
  have z := (w.active j le).mpr ((p.rayMark r l h).trans slot)
  obtain ⟨e,f⟩ := w.head j le z
  refine ⟨z,f,?_⟩
  rw [e,d.2]
  split
  · next lt =>
    rw [p.toSide r.on d.1 r.active]
    rcases r.step_cases p.src.toRoute with ⟨q,_⟩|⟨_,_,u,_⟩
    · rw [q];exact Nat.le_refl _
    have q := p.rayWidth u l
    rw [p.partEq (p.src.link r.on r.active).fromSource q.1 (by rw [q.2];exact lt)]
    have sm := (p.arc (r.src p.src.toRoute) (r.pos p.src.toRoute)).atLt lt
    have lt' := p.gate.toFits.strict (r.src p.src.toRoute) u.on (u.lt p.src.toRoute)
    exact Nat.le_trans (Nat.le_of_lt sm) (Nat.le_trans (Nat.le_of_lt lt') (Nat.le_add_right _ _))
  · next n =>
    rw [show j=(k.mid s t y).length by omega,part,pathEnd]
    exact p.mono (r.src p.src.toRoute) ((p.src.link r.on r.active).dest p.src.toRoute).1 r.low

end IBLP.WF030.Block.Reply

namespace IBLP.WF030.Block.Reply
open Board Pos
variable {k : Block} {s t : Board} {x y b j : Nat} {g : Graph}
variable (p : Reply s k t)
include p

theorem carryRay (r : s.Ray y y b g) (l : k.A≤y)
    (h : j≤(k.mid s t y).length) (slot : t.slot (k.part s t y (j+1))=0) :
    t.Ray (k.part s t y (j+1)) (k.part s t y (j+1)) (k.φ b+j)
      (restrict (t.pos (k.part s t y (j+1))) g) := by
  induction r with
  | @one b n a u z =>
    have r := Ray.one n a u z
    have d := p.rayWidth r l
    obtain ⟨active,e,low⟩ := p.rayPair r l h slot
    have eq := p.center d.1 (s.bounded n) (Nat.le_trans h (Nat.le_of_eq (p.rayPad r l).symm))
    have w := Ray.one (p.rayOn r l h) active low eq
    rw [e,p.toSide n d.1 a,z] at w
    exact w
  | @more b g n a u pre ih =>
    have r := Ray.more n a u pre
    have d := p.rayWidth r l
    have q := p.rayWidth pre l
    have adj := (p.src.link n a).fromSource
    have w := p.rayPad r l
    obtain ⟨active,e,low⟩ := p.rayPair r l h slot
    have eq := p.piv d.1 (s.bounded n) (Nat.le_trans h (Nat.le_of_eq w.symm))
    rw [p.toSide n d.1 a,p.partEq adj q.1 (by rw [q.2];exact h)] at eq
    rw [←eq] at ih
    have z := Ray.more (p.rayOn r l h) active low ih
    rw [e,p.toSide n d.1 a] at z
    rcases Nat.eq_or_lt_of_le h with f|f
    · have z' := w
      rw [p.hotPad n d.1 a] at z'
      rw [f,partEnd y,←z',partEnd (s.e b),(p.icon adj.right).pos,
        (p.src.link n a).pass.restrictSelf,z',
        (p.icon (pre.src p.src.toRoute)).pos,(pre.func p.src.toRoute).restrictSelf] at z
      rw [f,part,pathEnd,(p.icon (pre.src p.src.toRoute)).pos,(r.func p.src.toRoute).restrictSelf]
      exact z
    · have v := (p.rayPosition pre l (by omega) f).2
      rw [p.partEq adj q.1 (by rw [q.2];exact f),
         thenBoth _ (pre.func p.src.toRoute) v] at z
      exact z

theorem carryLast (r : s.Ray y y b g) (l : k.A≤y) :
    t.Ray (k.φ y) (k.φ y) (k.φ b+(k.mid s t y).length) g := by
  have slot : t.slot (k.part s t y ((k.mid s t y).length+1))=0 := by
    rw [part,pathEnd,(p.icon (r.src p.src.toRoute)).slot,r.slot p.src.toRoute]
  have w := p.carryRay r l (Nat.le_refl _) slot
  rw [part,pathEnd,(p.icon (r.src p.src.toRoute)).pos,(r.func p.src.toRoute).restrictSelf] at w
  exact w

theorem atFirst (r : s.Ray y y b g) :
    t.Ray (k.part s t y 1) (k.part s t y 1) (k.φ b)
       (restrict (t.pos (k.part s t y 1)) g) := by
  have n := r.src p.src.toRoute
  have pos := r.pos p.src.toRoute
  rcases Nat.lt_or_ge y k.A with l|l
  · have q := (p.icon n).pos
    rw [p.gate.old y l] at q
    rw [p.partFirst n pos l,q,(r.func p.src.toRoute).restrictSelf]
    exact p.fixedRay r l
  exact p.carryRay r l (Nat.zero_le _) ((p.legAll n pos).first (r.slot p.src.toRoute))

end IBLP.WF030.Block.Reply

/-! ## Common -/
/-! Common initial route. A table may be extended while its marked
    prefix is kept, or the marking may be truncated on the same table. -/
namespace IBLP.WF030.Board
open Pos
variable {s t u : Board} {i j x y z a b l r m n : Nat} {g : Graph}

/-- At n itself the label may be changed. -/
structure Common (s t : Board) (n : Nat) : Prop where
  raw : ∀ i, 0<i → i≤n → line t.raw i=line s.raw i
  on : ∀ i, i≤n → (t.on i ↔ s.on i)
  old : ∀ i, s.on i → i<n → t.node i=s.node i

namespace Common
variable (h : Common s t n)
include h

theorem symm : Common t s n :=
  ⟨fun i l e => (h.raw i l e).symm,fun i e => (h.on i e).symm,
    fun i a l => (h.old i ((h.on _ (Nat.le_of_lt l)).mp a) l).symm⟩

theorem sub (m' : m≤n) : Common s t m :=
  ⟨fun i l e => h.raw i l (Nat.le_trans e m'),fun i e => h.on i (Nat.le_trans e m'),
    fun i a l => h.old i a (Nat.lt_of_lt_of_le l m')⟩

theorem trans (k : Common t u n) : Common s u n :=
  ⟨fun i l e => (k.raw i l e).trans (h.raw i l e),
    fun i e => (k.on i e).trans (h.on i e),
    fun i a l => (k.old i ((h.on i (Nat.le_of_lt l)).mpr a) l).trans (h.old i a l)⟩

theorem node (a : s.on i) (l : i<n) : t.node i=s.node i := h.old i a l
theorem pos (a : s.on i) (l : i<n) : t.pos i=s.pos i := congrArg Node.pos (h.old _ a l)
theorem slot (a : s.on i) (l : i<n) : t.slot i=s.slot i := congrArg Node.slot (h.old _ a l)
theorem start (a : s.on i) (l : i<n) : t.start i ↔ s.start i :=
  iff_of_eq (congrArg Node.start (h.old _ a l))
theorem J (a : s.on i) (l : i<n) : t.J i=s.J i := congrArg Node.J (h.old _ a l)
theorem hot (a : s.on i) (l : i<n) : t.hot i ↔ s.hot i :=
  iff_of_eq (congrArg Node.hot (h.old _ a l))
theorem rho (a : s.on i) (l : i<n) : t.rho i=s.rho i := congrArg Node.rho (h.old _ a l)
theorem rank (a : s.on i) (l : i<n) : t.rank i=s.rank i := congrArg Node.rank (h.old _ a l)
theorem q (p : 0<i) (l : i≤n) : t.q i=s.q i := congrArg Line.father (h.raw _ p l)
theorem p (p : 0<i) (l : i≤n) : t.p i=s.p i := congrArg Line.pivot (h.raw _ p l)
theorem e (p : 0<i) (l : i≤n) : t.e i=s.e i := congrArg Line.center (h.raw _ p l)

theorem edge (a : s.edge i j) (l : j≤n) : t.edge i j := by
  have m := a.lt
  exact ⟨⟨(h.on _ (by omega)).mpr a.left,(h.on _ l).mpr a.right,m⟩,
    (h.q (by omega) l).trans a.qeq⟩

theorem arc {l : List Nat} (p : s.Arc i l j) (u : j≤n) : t.Arc i l j :=
  p.visit (fun e _ le => h.edge e (Nat.le_trans le u))

theorem relay (w : Route s) (d : s.Ray r y b g) (l : b<n) : t.Ray r y b g := by
  induction d with
  | @one b a v r' e =>
    have z := w.link a v
    have p := z.pLt
    rw [←h.J a l]
    exact .one ((h.on _ (by omega)).mpr a) ((h.hot a l).mpr v)
      (by rw [h.rho a l];exact r') ((h.e (by omega) (by omega)).trans e)
  | @more b g a v r' _ ih =>
    have z := w.link a v
    have p := z.pLt
    rw [←h.J a l]
    exact .more ((h.on _ (by omega)).mpr a) ((h.hot a l).mpr v)
      (by rw [h.rho a l];exact r') (by rw [h.p (by omega) (by omega)];exact ih (by omega))

theorem relayEnd (w : Route s) (d : s.Ray r y n g) (ht : t.hot n)
    (lo : r≤t.rho n) (eq : t.J n=s.J n) : t.Ray r y n g := by
  have n0 := d.on
  have l := (w.link n0 d.active).pLt
  have n' := (h.on _ (Nat.le_refl _)).mpr n0
  rcases d.step_cases w with ⟨e,rfl⟩|⟨_,f,g,rfl⟩
  · rw [←eq];exact .one n' ht lo ((h.e (by omega) (Nat.le_refl _)).trans e)
  rw [←eq]
  exact .more n' ht lo (by rw [h.p (by omega) (Nat.le_refl _)];exact h.relay w g l)

theorem link (w : Route s) (a : s.on i) (z : s.hot i) (l : i<n) : Hot t i := by
  have f := w.link a z
  have p := f.pLt
  have e := f.eLt
  have u := h.p (show 0<i by omega) (Nat.le_of_lt l)
  have v := h.e (show 0<i by omega) (Nat.le_of_lt l)
  have s' := f.fromSource
  constructor
  · rw [u,v];exact h.edge s' (by omega)
  · obtain ⟨b,g,k,m,q⟩ := f.opens
    exact ⟨b,(h.on b (by omega)).mpr g,by rw [v];exact k,m,(h.start g (by omega)).mpr q⟩
  · rw [v,h.slot s'.right (by omega)];exact f.boundary
  · exact mt (h.start a l).mp f.cont
  · rw [h.rho a l]
    obtain ⟨_,r⟩ := f.stack
    exact ⟨_,h.relay w r l⟩
  · rw [v,u,h.pos s'.right (by omega),h.pos s'.left (by omega),h.pos a l,h.J a l]
    exact f.pass
end Common

noncomputable section
open Classical
/-- A finite route with a specified default node at zero. -/
def make (X : Diagram) (endAt : Nat) (on : Nat → Prop) (f : Nat → Node)
    (le : ∀ {i}, on i → i≤X.length) : Board where
  raw := X
  tip := endAt
  on := on
  node i := if on i then f i else f 0
  bounded := le
  off := by
    intro i h
    rw [if_neg h]
    split <;> rfl

def trim (s : Board) (i : Nat) (n : Node) :=
  make s.raw i (fun j => s.on j ∧ j≤i) (fun j => if j=i then n else s.node j)
    (fun h => s.bounded h.1)

variable {v : Node}

theorem trimCommon (s : Board) (i : Nat) (v : Node) : Common s (s.trim i v) i where
  raw _ _ _ := rfl
  on _ l := ⟨And.left,fun m => ⟨m,l⟩⟩
  old := by
    intro j m e
    simp [trim,make,m,Nat.le_of_lt e,Nat.ne_of_lt e]

theorem trimLast (v : Node) (m : s.on i) : (s.trim i v).node i=v := by
  simp [trim,make,m]
end

end IBLP.WF030.Board

/-! ## Prune -/
/-! Truncating a route, lowering the destination of a pending edge,
    and the two terminal promotions use the same simulation relation. -/
namespace IBLP.WF030.Board
open Pos

inductive Change (u v : Node) : Prop where
  | same (pos : v.pos=u.pos) (slot : v.slot=u.slot) (start : v.start ↔ u.start)
  | blue (old : u.slot≠0) (up : u.pos<v.pos) (first : v.slot=0) (cold : ¬v.hot)
  | red (old : u.slot=0) (up : u.pos≤v.pos) (first : v.slot=0)
      (openAt : v.start) (cold : ¬v.hot)

structure Tail (s : Board) (i : Nat) (v : Node) : Prop where
  change : Change (s.node i) v
  hot : v.hot → s.hot i ∧ v.J=s.J i ∧ s.closed v.rho i

structure Prune (s t : Board) : Prop where
  raw : t.raw=s.raw
  common : Common s t t.tip
  endAt : s.on t.tip
  bounds : ∀ {i}, t.on i → i≤t.tip
  tail : Tail s t.tip (t.node t.tip)

variable {s t : Board} {i j n : Nat} {u v : Node}

theorem Change.le (c : Change u v) : u.pos≤v.pos := by
  cases c with
  | same e => exact .inl e.symm
  | blue _ e => exact .inr e
  | red _ e => exact e

theorem Change.first (c : Change u v) (e : u.slot=0) : v.slot=0 := by
  cases c <;> first | assumption | omega

theorem Change.follow (c : Change u v) (w : Node) (h : Follows w u) : Follows w v := by
  cases c with
  | same a b => unfold Follows;rw [a,b];exact h
  | blue _ e l =>
    have le : w.pos ≤ u.pos := h.elim (fun e => .inr e.1) (fun e => .inl e.1)
    exact .inl ⟨leLt le e,l⟩
  | red z e l =>
    have lt : w.pos<u.pos := (h.resolve_right (by rintro ⟨_,m⟩;omega)).1
    exact .inl ⟨ltLe lt e,l⟩

theorem Change.keep (c : Change u v) (p : u.start → u.slot=0) (h : u.start) :
    v.start := by
  cases c with
  | same _ _ k => exact k.mpr h
  | blue l => exact (l (p h)).elim
  | red => assumption

theorem Change.hot (c : Change u v) (p : v.hot) :
    v.pos=u.pos ∧ v.slot=u.slot ∧ (v.start ↔ u.start) := by
  cases c with
  | same => exact ⟨by assumption,by assumption,by assumption⟩
  | blue _ _ _ h => exact (h p).elim
  | red _ _ _ _ h => exact (h p).elim

theorem Tail.trim (h : Tail s i v) (n : s.on i) : Prune s (s.trim i v) := by
  refine ⟨rfl,trimCommon _ _ _,n,fun a => a.2,?_⟩
  change Tail s i ((s.trim i v).node i)
  rwa [trimLast _ n]

theorem Tail.cold (s : Board) (i : Nat) : Tail s i { s.node i with out := none } :=
  ⟨.same rfl rfl Iff.rfl, fun w => (w rfl).elim⟩

theorem Tail.pending (z : s.hot i) (p : s.closed j i) :
    Tail s i { s.node i with out := some (j,s.J i) } :=
  ⟨.same rfl rfl Iff.rfl,fun _ => ⟨z,rfl,p⟩⟩

theorem Tail.refl (n : s.on i) (w : Route s) : Tail s i (s.node i) :=
  ⟨.same rfl rfl Iff.rfl,fun h => ⟨h,rfl,(w.link n h).stack⟩⟩

namespace Prune
variable (p : Prune s t)
include p

theorem last : t.on t.tip := (p.common.on _ (Nat.le_refl _)).mpr p.endAt
theorem sub (a : t.on i) : s.on i := (p.common.on _ (p.bounds a)).mp a
theorem inside (a : s.on i) (l : i≤t.tip) : t.on i := (p.common.on _ l).mpr a

theorem step (a : t.edge i j) : s.edge i j :=
  p.common.symm.edge a (p.bounds a.right)

theorem choice (n : t.on i) : Change (s.node i) (t.node i) := by
  rcases Nat.eq_or_lt_of_le (p.bounds n) with rfl|l
  · exact p.tail.change
  rw [p.common.old i (p.sub n) l]
  exact .same rfl rfl Iff.rfl

theorem stem (w : Stem s) : Stem t := by
  have root := p.inside w.root (Nat.zero_le _)
  refine ⟨root,p.last,p.bounds,?_,?_,(p.choice root).first w.first,?_,?_⟩
  · intro i n h
    rw [p.common.q h (p.bounds n)]
    exact p.common.edge (w.parent (p.sub n) h) (p.bounds n)
  · intro i j x e n l
    exact w.tight (p.step e) (p.sub n) l
  · intro i j e
    have l := Nat.lt_of_lt_of_le e.lt (p.bounds e.right)
    rw [p.common.old _ (p.sub e.left) l]
    exact (p.choice e.right).follow _ (w.follow (p.step e))
  · intro i n h
    cases p.choice n with
    | same _ slot e => exact slot.trans (w.begins (p.sub n) (e.mp h))
    | blue _ _ z | red _ _ z => exact z

theorem hotLast (w : Route s) (a : t.hot t.tip) : Hot t t.tip := by
  obtain ⟨h,eq,_,c⟩ := p.tail.hot a
  have f := w.link p.endAt h
  have l := f.pLt
  have e := f.eLt
  have m := p.common
  have r := m.p (show 0<t.tip by omega) (Nat.le_refl _)
  have z := m.e (show 0<t.tip by omega) (Nat.le_refl _)
  obtain ⟨pos,_,start⟩ := p.tail.change.hot a
  have u := f.fromSource
  constructor
  · rw [r,z]; exact m.edge u (by omega)
  · obtain ⟨i,o,x,y,q⟩ := f.opens
    have t' := p.inside o y
    exact ⟨i,t',by rw [z];exact x,y,(p.choice t').keep (w.begins o) q⟩
  · rw [z,m.slot u.right e]; exact f.boundary
  · exact mt start.mp f.cont
  · exact ⟨_,m.relayEnd w c a (Nat.le_refl _) eq⟩
  · change t.J t.tip=s.J t.tip at eq
    change t.pos t.tip=s.pos t.tip at pos
    rw [z,r,m.pos u.left l,m.pos u.right e,pos,eq]
    exact f.pass

theorem route (w : Route s) : Route t := by
  refine ⟨p.stem w.toStem,?_,?_⟩
  · intro i n z
    rcases Nat.eq_or_lt_of_le (p.bounds n) with rfl|l
    · exact p.hotLast w z
    exact p.common.link w (p.sub n) ((p.common.hot (p.sub n) l).mp z) l
  · intro i j e z
    have a := p.sub e.left
    have l := Nat.lt_of_lt_of_le e.lt (p.bounds e.right)
    have h := w.next (p.step e) ((p.common.hot a l).mp z)
    rw [p.common.p (Nat.lt_of_le_of_lt (Nat.zero_le _) e.lt) (p.bounds e.right),
      p.common.rho a l,p.common.J a l]
    exact ⟨h.1,(p.choice e.right).first h.2.1,h.2.2.mono (p.choice e.right).le⟩

theorem live (w : Live s) : Live t := by
  refine ⟨⟨p.route w.toRoute,?_,by rw [p.raw];exact w.sound⟩,by rw [p.raw];exact w.indexed⟩
  rw [Covers,p.raw]
  intro i v x n lo l h m a
  exact p.inside (w.covers (p.sub n) lo l h m a)
    (Nat.le_trans (Nat.le_of_lt a) (p.bounds n))

end Prune
end IBLP.WF030.Board

/-! ## PruneQuery -/
/-! A query admissible after a projection can be asked on the larger
    route. At a promoted terminal, the supplier is put back under the
    earlier bound using its last rank and the exact pending graph. -/
namespace IBLP.WF030.Board.Prune
open Pos Block

variable {s t u : Board} {k : Block} {a : Rank} {i j : Nat}
variable (p : Prune s t)
include p

theorem gate (w : Route s) (v : Gate k t) : Gate k s := by
  have z := p.bounds v.cut
  apply v.clone (by rw [←p.raw];exact v.sub)
  · intro i l; exact (p.common.on i (by omega)).symm
  · intro i n
    by_cases l : i≤t.tip
    · exact v.domain _ (p.inside n l)
    · exact fun _ a => (Nat.not_lt_of_ge (Nat.le_trans z (by omega)) a).elim
  · intro i l n h
    exact (p.choice (p.inside n (by omega))).keep (w.begins n) h
  · intro i l n h
    exact (p.common.hot n (by omega)).mpr h

theorem low (g : Gate k t) (q : LowSide k t u) : LowSide k s u := by
  have z := p.bounds g.cut
  constructor
  · intro i n l
    have r := q.point i (p.inside n (by omega)) l
    exact ⟨r.on,r.pos.trans (p.common.pos n (by omega)),
      r.slot.trans (p.common.slot n (by omega)),r.start.trans (p.common.start n (by omega))⟩
  · intro i n l b
    have r := q.leg i (p.inside n (by omega)) l b
    have eq : k.part t u i=k.part s u i := by simp only [part,mid,Board.q,p.raw]
    constructor
    · intro a
      rw [←eq]
      exact r.first ((p.common.slot n (by omega)).trans a)
    · intro a
      have v := r.cont (mt (p.common.start n (by omega)).mp a)
      rw [p.common.q l (by omega)] at v
      exact v
    · rw [←eq];exact r.fixed
  · intro i n l h
    have r := q.relay i (p.inside n (by omega)) l ((p.common.hot n (by omega)).mpr h)
    unfold Rejoin at r
    rw [p.common.rho n (by omega),p.common.J n (by omega),Board.e,p.raw] at r
    exact r

theorem supply (w : Route s) (g : Gate k t) (q : Supply k t u) : Supply k s u := by
  have z := p.bounds g.cut
  have c := p.sub g.cut
  have l := w.parent c g.pos
  have e := p.common.q g.pos z
  have b := Nat.lt_of_lt_of_le l.lt z
  refine ⟨p.low g q.toLowSide,q.raw,q.endAt.trans (congrArg _ e),?_,?_⟩
  · rw [q.pending,e,p.common.hot l.left b]
  · intro n
    rw [q.dest n,e,p.common.rho l.left b]

theorem rebind (w : Live s) (g : Gate k t) (q : Supply k t u)
    (v : Gamma (t.rank k.P) u) : Gamma (s.rank k.P) u := by
  have h := p.gate w.toRoute g
  have a := p.supply w.toRoute g q
  have e := w.parent h.cut h.pos
  have r := a.point _ e.left e.lt
  apply v.bound
  apply v.live.toRoute.bound
  · rw [a.endAt,r.rank];exact w.rankEdge e
  intro active
  have hot := a.pending.mp active
  have n := w.next e hot
  cases p.choice g.cut with
  | same pos slot flag =>
    have eq : (t.rank k.P).1=(s.rank k.P).1 := pos
    exact (v.room.graph active).mono (Or.inl eq)
  | blue old _ _ _ => exact (old n.2.1).elim
  | red old up first o _ =>
    have fix := g.rootFixed o
    have t0 := w.link e.left hot
    have l := t0.pLt
    have eq : k.φ (s.q k.P)=s.q k.P := h.old _ (by have := e.lt;omega)
    have rel := a.relay _ e.left e.lt hot
    have fit : s.raw <+: u.raw := by
      rw [a.raw,←h.toSetUp.before]
      exact h.sub.trans (by
        have x := (stagePrior k.X (h.high (Nat.le_refl _))).1
        unfold stage at x
        rw [Nat.sub_self] at x
        exact x)
    have z : u.e (k.φ (s.q k.P))=s.e (s.q k.P) := by
      rw [eq]
      exact congrArg Line.center (lineInitial fit (s.bounded e.left) (by omega))
    have same := (Ray.atSource v.live.toRoute rel z).symm
    rw [a.endAt,same]
    exact n.2.2

theorem ask (w : Live s) (h : Ask t a u k) (g : Gamma a u) :
    Ask s (s.rank k.P) u k ∧ Gamma (s.rank k.P) u := by
  rw [h.rank] at g
  exact ⟨⟨p.gate w.toRoute h.gate,rfl,p.supply w.toRoute h.gate h.supply⟩,
    p.rebind w h.gate h.supply g⟩

end IBLP.WF030.Board.Prune

/-! ## Fields -/
/-! Transferring the part of a receipt strictly before an address. The
    statement works for both projection and extension of a route. -/
namespace IBLP.WF030
open Board Pos

structure Agrees (s t : Board) (n : Nat) : Prop where
  common : ∀ i, i<n → Common s t i
  node : ∀ i, s.on i → i<n → t.node i=s.node i

variable {s t u v : Board} {k : Block} {i j n b : Nat}

namespace Agrees
variable (h : Agrees s t n)
include h
theorem sub (m : i≤n) : Agrees s t i :=
  ⟨fun _ e => h.common _ (by omega),fun _ a e => h.node _ a (by omega)⟩
theorem on (a : i<n) : t.on i ↔ s.on i := (h.common _ a).on i (Nat.le_refl _)
theorem symm : Agrees t s n :=
  ⟨fun _ e => (h.common _ e).symm,
    fun _ a l => (h.node _ ((h.on l).mp a) l).symm⟩
theorem commonAt (l : i<n) : Common s t i := h.common i l

theorem pos (a : s.on i) (l : i<n) : t.pos i=s.pos i := congrArg Node.pos (h.node _ a l)
theorem slot (a : s.on i) (l : i<n) : t.slot i=s.slot i := congrArg Node.slot (h.node _ a l)
theorem start (a : s.on i) (l : i<n) : t.start i ↔ s.start i :=
  iff_of_eq (congrArg Node.start (h.node _ a l))
theorem J (a : s.on i) (l : i<n) : t.J i=s.J i := congrArg Node.J (h.node _ a l)
theorem hot (a : s.on i) (l : i<n) : t.hot i ↔ s.hot i :=
  iff_of_eq (congrArg Node.hot (h.node _ a l))
theorem rho (a : s.on i) (l : i<n) : t.rho i=s.rho i := congrArg Node.rho (h.node _ a l)
theorem p (z : 0<i) (l : i<n) : t.p i=s.p i := (h.common _ l).p z (Nat.le_refl _)
theorem q (z : 0<i) (l : i<n) : t.q i=s.q i := (h.common _ l).q z (Nat.le_refl _)
theorem e (z : 0<i) (l : i<n) : t.e i=s.e i := (h.common _ l).e z (Nat.le_refl _)
theorem ray {r y g} (w : Route s) (p : s.Ray r y i g) (l : i<n) : t.Ray r y i g := by
  apply (h.common i l).relayEnd w p
  · exact (h.hot p.on l).mpr p.active
  · rw [h.rho p.on l];exact p.low
  · exact h.J p.on l

theorem shut (l : j<n) (z : Block.shut s i j) : Block.shut t i j := by
  intro x a b c p
  have l' := Nat.lt_of_le_of_lt c l
  have m := (h.on l').mp a
  exact z x m b c ((h.start m l').mp p)
end Agrees

theorem Board.Common.agrees (h : Common s t n) : Agrees s t n :=
  ⟨fun _ l => h.sub (Nat.le_of_lt l),h.old⟩

namespace Block

structure Field (k : Block) (s t : Board) (i : Nat) : Prop where
  icon : Icon s t i (k.φ i)
  leg : 0<i → k.Leg s t i
  small : i<k.P → s.hot i → k.Rejoin s t i
  root : i=k.P → t.q (k.φ i)=k.φ (s.q i)
  high : k.P<i → t.q (k.φ i)=k.φ (s.q i)+k.width s t (s.q i)
  pass : k.P≤i → s.hot i → k.RunHot s t i
  idle : k.P≤i → ¬s.hot i → ¬t.hot (k.φ i)

theorem Reply.field (a : Reply s k t) (m : s.on i) : k.Field s t i := by
  refine ⟨a.icon m,a.legAll m,a.relay i m,fun h => h.symm ▸ a.root,?_,
    a.pass i m,a.idle i m⟩
  intro b
  have e := a.src.parent m (Nat.lt_of_le_of_lt (Nat.zero_le _) b)
  exact a.attachTo _ _ e (a.src.tight e a.gate.cut b)

theorem Track.assemble (_w : Live s) (g : k.Gate s) (z : t.raw=k.done s.raw.length)
    (h : k.Hits s.raw.length) (endAt : t.tip=k.φ s.tip+k.width s t s.tip)
    (field : ∀ i, s.on i → k.Field s t i) : k.Track s t where
  point i n _ := (field i n).icon
  leg i n l _ := (field i n).leg l
  relay i n := (field i n).small
  raw := z
  hits := h
  high i n _ := (field i n).icon
  move i n e := (field i n).leg (Nat.lt_of_lt_of_le g.pos e)
  root := (field _ g.cut).root rfl
  pass i n := (field i n).pass
  idle i n := (field i n).idle
  attachTo i j e m := by
    have u := (field j e.right).high (Nat.lt_of_le_of_lt m e.lt)
    rwa [e.qeq] at u
  tip := endAt

structure Continues (k : Block) (s t u v : Board) (n : Nat) : Prop where
  old : k.Reply s t
  p : k.P≤n
  left : Agrees s u n
  right : Agrees t v (k.φ n)

namespace Continues
variable (a : k.Continues s t u v n)
include a

theorem below (m : s.on i) (l : i<n) : k.φ i<k.φ n :=
  a.old.gate.toSetUp.strict (a.old.gate.domain i m) (fun _ q =>
    (Nat.not_lt_of_ge a.p q).elim) l

theorem early (h : k.P≤i) (l : i<n) (q : j≤(k.pad i).length) : k.φ i+j < k.φ n :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left q _) (a.old.gate.disjoint h l)

theorem mid (m : s.on i) (p : 0<i) (l : i<n) : k.mid u v i=k.mid s t i := by
  have z := a.old.arc m p
  have e := (a.right.common _ (a.below m l)).arc z (Nat.le_refl _)
  unfold Block.mid
  rw [a.left.q p l]
  exact e.calcInner

theorem width (m : s.on i) (l : i<n) : k.width u v i=k.width s t i := by
  by_cases h : s.hot i
  · have e := ((a.old.src.link m h).dest a.old.src.toRoute)
    rw [widthHot h,widthHot ((a.left.hot m l).mpr h),a.left.rho m l,
      a.mid e.1 e.2.1 (Nat.lt_trans e.2.2.2.2 l)]
  · rw [widthCold h,widthCold (mt (a.left.hot m l).mp h)]

theorem side (m : s.on i) (h : k.P≤i) (z : s.hot i) (l : i<n)
    (p : j≤(k.pad i).length+1) :
    t.on (k.side i j) ∧ k.side i j<k.φ n := by
  have f := a.old.hotArc m h z
  have u := a.old.src.link m z
  rw [Block.side,a.old.gate.oldLine (Nat.lt_of_lt_of_le a.old.gate.pos h) (s.bounded m)]
  refine ⟨f.atOn p,?_⟩
  have b := a.below u.fromSource.right (Nat.lt_trans u.eLt l)
  rcases Nat.eq_or_lt_of_le p with rfl|p
  · rw [pathEnd];exact b
  · exact Nat.lt_trans (f.atLt (Nat.le_of_lt_succ p)) b

theorem run (m : s.on i) (h : k.P≤i) (z : s.hot i) (l : i<n) :
    k.RunHot u v i := by
  have d := a.old.pass i m h z
  have eq := a.width m l
  have B := fun j (le : j≤k.width s t i) => a.early h l (Nat.le_trans le d.le)
  constructor
  · rw [eq];exact d.wide
  · rw [eq]
    exact fun j le => (a.right.on (B j le)).mpr (d.on j le)
  · rw [eq]
    intro j nz le
    obtain ⟨o,e⟩ := a.side m h z l (j:=j) (by have := d.le;omega)
    rw [a.right.start (d.on j le) (B _ le),a.right.slot (d.on j le) (B _ le),
      a.right.slot o e,a.left.J m l,a.right.pos o e,a.right.pos (d.on j le) (B _ le)]
    exact d.new _ nz le
  · rw [eq]
    intro j le
    obtain ⟨o,e⟩ := a.side m h z l (j:=j+1) (by have := d.le;omega)
    rw [a.right.hot (d.on j le) (B _ le),a.right.slot o e]
    exact d.active j le
  · rw [eq]
    intro j le
    obtain ⟨o,e⟩ := a.side m h z l (j:=j+1) (by have := d.le;omega)
    have y := d.on j le
    rw [a.right.hot y (B _ le),a.right.rho y (B _ le),a.left.rho m l,a.right.J y (B _ le),
      a.right.pos o e,a.left.J m l]
    exact d.head j le

theorem field (mu : u.on i) (l : i<n) : k.Field u v i := by
  have m := (a.left.on l).mp mu
  have z := a.below m l
  have f := a.old.field m
  have e := f.icon.on
  have pos (r : k.P≤i) := Nat.lt_of_lt_of_le
    (Nat.zero_lt_succ (k.front i).length) (Nat.le_of_eq (a.old.gate.frontLength r))
  constructor
  · exact ⟨(a.right.on z).mpr e,by rw [a.right.pos e z,a.left.pos m l,f.icon.pos],
      by rw [a.right.slot e z,a.left.slot m l,f.icon.slot],
      by rw [a.right.start e z,a.left.start m l,f.icon.start]⟩
  · intro p
    have q := f.leg p
    have pe : k.part u v i=k.part s t i := by rw [part,a.mid m p l,a.left.q p l];rfl
    have x := (a.old.arc m p).head
    have lt := Nat.lt_of_le_of_lt (a.old.arc m p).firstLe z
    have u' : t.on (k.part s t i 1) := x.right
    change k.part s t i 1<k.φ n at lt
    constructor
    · rw [pe,a.left.slot m l,a.right.slot u' lt];exact q.first
    · rw [a.left.start m l,a.left.q p l]
      exact fun r => a.right.shut z (q.cont r)
    · rw [pe];exact q.fixed
  · intro r h
    have c := (a.left.hot m l).mp h
    have r' := f.small r c
    have i0 := Nat.lt_of_le_of_lt (Nat.zero_le _) (a.old.src.link m c).pLt
    rw [Rejoin,a.left.rho m l,a.left.e i0 l,a.left.J m l]
    exact a.right.ray a.old.out.toRoute r' z
  · intro r
    subst i
    rw [a.right.q (pos (Nat.le_refl _)) z,a.left.q a.old.gate.pos l];exact a.old.root
  · intro r
    have ip := Nat.lt_of_le_of_lt (Nat.zero_le _) r
    have v := a.old.src.parent m ip
    rw [a.right.q (pos (Nat.le_of_lt r)) z,a.left.q ip l,a.width v.left (Nat.lt_trans v.lt l)]
    exact f.high r
  · exact fun h t => a.run m h ((a.left.hot m l).mp t) l
  · rw [a.left.hot m l,a.right.hot e z]; exact f.idle

end Continues
end Block
end IBLP.WF030

/-! ## PruneBack -/
/-! Restricting a receipt to the same table with a shorter marking. -/
namespace IBLP.WF030.Board.Prune
open Block Pos
noncomputable section
open Classical

variable {s t u v : Board} {k : Block} {i j n : Nat}
variable (d : Prune s u) (p : Reply s k t) (gate : Gate k u)
include d p gate

theorem front (r : Prune t v) (l : k.φ u.tip≤v.tip) :
    k.Continues s t u v u.tip :=
  ⟨p,d.bounds gate.cut,d.common.agrees,r.common.agrees.sub l⟩

theorem lastLeg (r : Prune t v) (l : k.φ u.tip≤v.tip)
    (m : Icon u v u.tip (k.φ u.tip)) : k.Leg u v u.tip := by
  have hi := d.bounds gate.cut
  have z := Nat.lt_of_lt_of_le gate.pos hi
  have flag := d.tail.change
  have eq : k.part u v u.tip=k.part s t u.tip := by
    simp only [part,mid,q,r.raw,d.raw]
  have a := p.arc d.endAt z
  have e := p.legAll d.endAt z
  have pos := p.icon d.endAt
  constructor
  · intro zero
    rw [eq]
    rcases Nat.eq_or_lt_of_le a.firstLe with last|before
    · change k.part s t u.tip 1=k.φ u.tip at last
      rw [last,m.slot,zero]
    · change k.part s t u.tip 1<k.φ u.tip at before
      have prev := r.common.slot a.head.right (Nat.lt_of_lt_of_le before l)
      have old : s.slot u.tip=0 := by
        apply Classical.byContradiction
        intro h
        rw [part,p.short d.endAt z h] at before
        exact Nat.lt_irrefl _ before
      exact prev.trans (e.first old)
  · intro h
    have o := mt (flag.keep (p.src.begins d.endAt)) h
    unfold q
    rw [d.raw]
    intro j nj hj lj
    rcases Nat.eq_or_lt_of_le lj with rfl|lt
    · exact mt m.start.mp h
    have n := r.sub nj
    exact mt (r.common.start n (Nat.lt_of_lt_of_le lt l)).mp (e.cont o j n hj lj)
  · exact fun l => (Nat.not_lt_of_ge hi l).elim

theorem collect (r : Prune t v) (endAt : v.tip=k.φ u.tip+k.width u v u.tip)
    (m : Icon u v u.tip (k.φ u.tip))
    (h : u.hot u.tip → k.RunHot u v u.tip) (cold : ¬u.hot u.tip → ¬v.hot (k.φ u.tip)) :
    Reply u k v := by
  have l : k.φ u.tip≤v.tip := by omega
  have f := d.front p gate r l
  have z := d.live p.src
  refine ⟨Track.assemble z gate (by rw [r.raw,p.raw,d.raw]) (by rw [d.raw];exact p.hits) endAt ?_,
    z,r.live p.out,gate⟩
  intro i n
  rcases Nat.eq_or_lt_of_le (d.bounds n) with rfl|lt
  · have old := p.field d.endAt
    have eq : v.q (k.φ u.tip)=t.q (k.φ u.tip) := by rw [q,r.raw]
    have prev : u.q u.tip=s.q u.tip := by rw [q,d.raw]
    have pos := Nat.lt_of_lt_of_le gate.pos f.p
    have edge := p.src.parent d.endAt pos
    refine ⟨m,fun _ => d.lastLeg p gate r l m,fun lt => (Nat.not_lt_of_ge f.p lt).elim,
      ?_,?_,fun _ => h,fun _ => cold⟩
    · rw [eq,prev];exact old.root
    · rw [eq,prev,f.width edge.left edge.lt];exact old.high
  · exact f.field n lt

theorem cool (h : ¬u.hot u.tip) :
    ∃ v, Reply u k v ∧ Prune t v := by
  let w := { u.node u.tip with out := none }
  let v := t.trim (k.φ u.tip) w
  have n := p.icon d.endAt
  have ch : Change (t.node (k.φ u.tip)) w := by
    cases d.tail.change with
    | same e f g =>
      exact .same (e.trans n.pos.symm) (f.trans n.slot.symm) (g.trans n.start.symm)
    | blue old up z _ =>
      exact .blue (by change t.slot _≠0;rw [n.slot];exact old)
        (by change t.pos _<u.pos _;rw [n.pos];exact up) z (fun m => m rfl)
    | red old up z o _ =>
      exact .red (by change t.slot _=0;rw [n.slot];exact old)
        (by change t.pos _≤u.pos _;rw [n.pos];exact up) z o (fun m => m rfl)
  have tail : Tail t (k.φ u.tip) w := ⟨ch,fun m => (m rfl).elim⟩
  have a : Prune t v := tail.trim n.on
  have e : v.node (k.φ u.tip)=w := trimLast _ n.on
  refine ⟨v,d.collect p gate a (by rw [widthCold h];rfl) ?_ (fun z => (h z).elim) ?_,a⟩
  · exact ⟨a.last,by unfold pos;rw [e],by unfold slot;rw [e],by unfold start;rw [e]⟩
  · intro _
    unfold hot
    rw [e]; exact fun h => h rfl

omit gate in
/-- A lower destination either goes through the same full width or
    departs from the family base. In both cases its new value is a
    valid closed destination, not only a numerically smaller one. -/
theorem newDest (h : u.hot u.tip) :
    let y := u.rho u.tip
    let w := k.width u t u.tip
    t.closed (k.φ y) (k.φ u.tip+w) ∧
      (w=0 ∨ w=k.width s t u.tip) := by
  dsimp only
  obtain ⟨hot,_,g,r⟩ := d.tail.hot h
  change s.Ray (u.rho u.tip) (u.rho u.tip) u.tip g at r
  rw [widthHot h,show k.mid u t (u.rho u.tip)=k.mid s t (u.rho u.tip) by rw [mid,mid,q,d.raw]]
  rcases Nat.lt_or_ge (u.rho u.tip) k.A with l|l
  · rw [p.narrow (r.src p.src.toRoute) (r.pos p.src.toRoute) l,
       p.gate.old _ l,List.length_nil,Nat.add_zero]
    exact ⟨⟨_,p.fixedRay r l⟩,.inl rfl⟩
  exact ⟨⟨_,p.carryLast r l⟩,.inr (p.rayWidth r l).2.symm⟩

end
end IBLP.WF030.Board.Prune

namespace IBLP.WF030
open Board Block Pos
noncomputable section
namespace Board.Prune
variable {s t u v : Board} {k : Block}
variable (d : Prune s u) (p : Reply s k t) (gate : Gate k u)
include d p gate

theorem warm (h : u.hot u.tip) :
    ∃ v, Reply u k v ∧ Prune t v := by
  let i := u.tip
  let y := u.rho i
  let w := k.width u t i
  let n := k.φ i+w
  have cut : k.P≤i := d.bounds gate.cut
  have old := d.tail.hot h
  have c := d.tail.change.hot h
  have orig := p.pass i d.endAt cut old.1
  have dest := d.newDest p h
  obtain ⟨g,r⟩ := dest.1
  change t.Ray (k.φ y) (k.φ y) n g at r
  have len : w=0 ∨ w=k.width s t i := dest.2
  have le : w≤k.width s t i := len.elim (fun e => e.symm ▸ Nat.zero_le _) Nat.le_of_eq
  have small := Nat.le_trans le orig.le
  let new := { t.node n with out := some (k.φ y,t.J n) }
  let v := t.trim n new
  have a : Prune t v := (Tail.pending r.active ⟨_,r⟩).trim r.on
  have eq : v.node n=new := trimLast _ r.on
  have width : k.width u v i=w := by
    change Block.width k u v i = Block.width k u t i
    rw [widthHot h,widthHot h,mid,mid,a.raw]
  have keep (j) (l : j≤w) :
      v.pos (k.φ i+j)=t.pos (k.φ i+j) ∧ v.slot (k.φ i+j)=t.slot (k.φ i+j) ∧
      (v.start (k.φ i+j) ↔ t.start (k.φ i+j)) ∧ (v.hot (k.φ i+j) ↔ t.hot (k.φ i+j)) ∧
      v.J (k.φ i+j)=t.J (k.φ i+j) := by
    rcases Nat.eq_or_lt_of_le l with e|e
    · rw [e]
      change v.pos n=t.pos n ∧ v.slot n=t.slot n ∧ (v.start n ↔ t.start n) ∧
        (v.hot n ↔ t.hot n) ∧ v.J n=t.J n
      unfold pos slot start hot J
      rw [eq]
      exact ⟨rfl,rfl,Iff.rfl,iff_of_true (fun p => by contradiction) r.active,rfl⟩
    · have m := orig.on j (Nat.le_trans l le)
      have lt : k.φ i+j<v.tip := show k.φ i+j<n by unfold n;omega
      exact ⟨a.common.pos m lt,a.common.slot m lt,a.common.start m lt,a.common.hot m lt,
        a.common.J m lt⟩
  have before (j) (l : j≤w+1) :
      v.pos (k.side i j)=t.pos (k.side i j) ∧ v.slot (k.side i j)=t.slot (k.side i j) := by
    have sa := p.src.link d.endAt old.1
    have u0 := p.gate.toFits.strict sa.fromSource.right d.endAt sa.eLt
    have l' := p.hotArc d.endAt cut old.1
    have bound : j≤(k.pad i).length+1 := by omega
    have side : t.on (k.side i j) ∧ k.side i j<k.φ i := by
      rw [Block.side,p.gate.oldLine (Nat.lt_of_lt_of_le gate.pos cut) (s.bounded d.endAt)]
      refine ⟨l'.atOn bound,?_⟩
      rcases Nat.eq_or_lt_of_le bound with rfl|g
      · rw [pathEnd];exact u0
      · exact Nat.lt_trans (l'.atLt (Nat.le_of_lt_succ g)) u0
    have lt : k.side i j < v.tip := Nat.lt_of_lt_of_le side.2 (Nat.le_add_right _ _)
    exact ⟨a.common.pos side.1 lt,a.common.slot side.1 lt⟩
  have fresh := p.icon d.endAt
  refine ⟨v,d.collect p gate a (by rw [width];rfl) ?_ (fun _ => ?_) (fun no => (no h).elim),a⟩
  · have k0 := keep 0 (Nat.zero_le _)
    exact ⟨a.inside fresh.on (Nat.le_add_right _ _),
      k0.1.trans (fresh.pos.trans c.1.symm),
      k0.2.1.trans (fresh.slot.trans c.2.1.symm),
      k0.2.2.1.trans (fresh.start.trans c.2.2.symm)⟩
  · change k.RunHot u v i
    constructor
    · rw [width]
      exact len.elim Or.inl (fun e => e.symm ▸ orig.wide)
    · rw [width]
      intro j l
      exact a.inside (orig.on _ (Nat.le_trans l le)) (Nat.add_le_add_left l _)
    · rw [width]
      intro j nz l
      obtain ⟨a1,a2,a3,_⟩ := keep j l
      obtain ⟨b1,b2⟩ := before j (by omega)
      have eq : u.J i=s.J i := old.2.1
      rw [a1,a2,a3,b1,b2,eq]
      exact orig.new j nz (Nat.le_trans l le)
    · rw [width]
      intro j l
      rw [(keep j l).2.2.2.1,(before (j+1) (by omega)).2]
      exact orig.active j (Nat.le_trans l le)
    · rw [width]
      intro j l active
      have kj := keep j l
      have oldActive := kj.2.2.2.1.mp active
      have ll := Nat.le_trans l le
      have eq' : u.J i=s.J i := old.2.1
      rw [kj.2.2.2.2,(before (j+1) (by omega)).1,eq']
      refine ⟨?_,(orig.head j ll oldActive).2⟩
      rcases Nat.eq_or_lt_of_le l with e|e
      · rw [e,if_neg (Nat.lt_irrefl _)]
        change (v.node n).rho=_
        rw [eq]
        rfl
      · have lt : k.φ i+j<v.tip := Nat.add_lt_add_left e _
        rw [a.common.rho (orig.on j ll) lt,(orig.head j ll oldActive).1,
          if_pos e,if_pos (Nat.lt_of_lt_of_le e le)]

theorem back : ∃ v, Reply u k v ∧ Prune t v := by
  by_cases h : u.hot u.tip
  · exact d.warm p gate h
  exact d.cool p gate h

end Board.Prune

theorem Gamma.prune {s t : Board} {a b : Rank} (g : Gamma b s) (p : Prune s t)
    (w : InsideB a t) : Gamma a t := by
  refine g.lift w p (fun q => q.live) ?_
  intro s t a u k r h ask gu
  obtain ⟨e,q⟩ := r.ask h.live ask gu
  obtain ⟨x,d,z⟩ := h.reply e q
  obtain ⟨y,v,f⟩ := r.back d ask.gate
  exact ⟨x,y,z,v,f⟩

end
end IBLP.WF030

/-! ## Single -/
/-! # How one usable row is eliminated

A supplying state is found separately for every block. In particular
the inductive proof uses the same initial winning prefix on each query.
-/
namespace IBLP.WF030
open Board Pos

variable {s t u : Board} {r : Line} {b : Rank} {k : Block} {n i j : Nat}

@[simp] theorem lastLine (X : Diagram) (r : Line) : active (X++[r])=r := by
  simp [active]

theorem lastIn (X : Diagram) (r : Line) : line (X++[r]) (X.length+1)=r :=
  lineApp _ _ rfl 0

structure Usual (s : Board) (r : Line) : Prop where
  shape : Shape r (s.raw.length+1)
  ink : Checked s.raw r
  pivot : s.on r.pivot
  first : s.on r.minPt
  domain : ∀ i, s.on i → CanSend r i
  shut : Block.shut s r.minPt r.pivot
  marked : ∀ i, s.on i → r.minPt≤i → i<r.pivot → s.hot i →
    GoodStar (s.raw++[r]) i

abbrev block (s : Board) (r : Line) (m : Nat) : Block := ⟨s.raw++[r],m⟩

@[simp] theorem block_C (s : Board) (r : Line) (m : Nat) : (block s r m).C=r :=
  lastLine _ _
@[simp] theorem block_A (s : Board) (r : Line) (m : Nat) : (block s r m).A=r.minPt := by
  rw [Block.A,block_C]
@[simp] theorem block_P (s : Board) (r : Line) (m : Nat) : (block s r m).P=r.pivot := by
  rw [Block.P,block_C]
@[simp] theorem block_X (s : Board) (r : Line) (m : Nat) : (block s r m).X=s.raw++[r] := rfl

namespace Usual
variable (a : Usual s r) (w : Live s)
include a w

theorem rows : Rows (s.raw++[r]) := rowsPush w.rows a.shape
theorem indexed : Indexed (s.raw++[r]) := by
  apply Indexed.push w.indexed w.rows
  exact a.ink.move a.shape (fun _ lo l =>
    lineInitial (List.prefix_append _ _) (by omega) lo)

theorem ready (p : 0<r.pivot) : Ready (s.raw++[r]) := by
  let X := s.raw++[r]
  have e : X.length=s.raw.length+1 := by simp [X]
  have y := a.shape.pivotLt
  unfold Ready
  rw [lastLine,List.length_append,List.length_singleton]
  refine ⟨p,y,?_⟩
  intro f mf x mx lo hi
  obtain ⟨i,b,h⟩ := List.mem_drop_iff_getElem.mp mf
  let v := r.pivot-1+i+1
  have l : r.pivot ≤ v := by unfold v;omega
  have m : v ≤ X.length := by unfold v;change _ < X.length at b;omega
  have eq : line X v=f := by
    rw [line,List.getElem?_eq_getElem (by omega),Option.getD_some]
    exact h
  by_cases z : v≤s.raw.length
  · have vx : line s.raw v=f := (lineInitial (X:=s.raw) (Y:=X)
      (List.prefix_append _ _) z (by omega)).symm.trans eq
    rw [←vx] at mx
    exact a.domain _ (w.covers a.pivot (by omega) l z mx hi) lo hi
  · have u : v=s.raw.length+1 := by omega
    rw [u,lastIn] at eq
    rw [←eq] at mx
    exact a.shape.domain mx lo hi

theorem bare (p : 0<r.pivot) : Bare (s.raw++[r]) (s.raw++[r]).length := by
  have h := a.ready w p
  have f := a.indexed w
  refine ⟨⟨h,a.rows w⟩,?_⟩
  intro v l o
  have d := f v (Nat.lt_of_lt_of_le h.1 l) o
  refine ⟨d.distinct,d.window,?_⟩
  intro x m
  obtain ⟨t,u,g⟩ := d.exact _ m
  refine ⟨t,u,?_⟩
  rcases Nat.lt_or_ge t (active (s.raw++[r])).pivot with low|high
  · exact .inl ⟨low,Nat.lt_trans low h.2.1⟩
  exact .inr ⟨high,g⟩

theorem gate {m} (p : 0<r.pivot)
    (z : (block s r m).PriorPivots (copies (s.raw++[r]) m).length) :
    (block s r m).Gate s := by
  refine ⟨⟨⟨a.bare w p,z⟩,?_,?_,?_⟩,?_,?_,?_⟩
  · simp
  · rw [block_P];exact a.pivot
  · rw [block_C];exact a.domain
  · rw [block_A];exact a.first
  · rw [block_A,block_P];exact a.shut
  · simp only [block_A,block_P];exact a.marked

end Usual

inductive Previous (s : Board) (r : Line) : Nat → Board → Prop where
  | zero : Previous s r 0 s
  | step {m : Nat} {t : Board} : Block.Reply s (block s r m) t → Previous s r (m+1) t

namespace Previous
variable (p : Previous s r n t)
include p

theorem raw : t.raw=(block s r n).Q := by
  cases p with
  | zero =>
    change s.raw=expand (s.raw++[r]) 0
    simp [expand,copies,scan]
  | @step m t d =>
    have u := d.gate.finish
    simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel] at u
    exact d.raw.trans u

theorem gate (h : Usual s r) (w : Live s) (z : 0<r.pivot) : (block s r n).Gate s := by
  apply h.gate w z
  cases p with
  | zero => exact fun _ l u => (Nat.not_lt_of_ge l u).elim
  | @step m t d =>
    have cap : s.raw.length < (block s r m).X.length := by simp
    have u := d.hits.pre d.gate.toSetUp (Nat.le_succ_of_le d.gate.cap) cap
    have eq := d.gate.terminal
    rw [show s.raw.length+1=(block s r m).X.length by simp,eq] at u
    exact u

theorem point (m : s.on i) : Block.Icon s t i ((block s r n).prev i) := by
  cases p with
  | zero => exact ⟨m,rfl,rfl,Iff.rfl⟩
  | step h => exact h.icon m

end Previous

def Feeds (s : Board) (r : Line) (b : Rank) :=
  ∀ m t, Previous s r m t → Gamma b t → (block s r m).Gate s →
    ∃ u, Gamma (s.rank r.pivot) u ∧ (block s r m).Supply s u

theorem Usual.single (a : Usual s r) (g : Gamma b s)
    (feeds : 0<r.pivot → Feeds s r b) : Complete (s.raw++[r]) := by
  have w := g.live
  have sh := a.rows w
  refine ⟨Sound.ofFull sh (a.indexed w) (by rw [List.dropLast_concat];exact g.sound)
    (fun p => Ready.permit (a.ready w (by rwa [lastLine] at p)) sh) ?_,a.indexed w⟩
  rw [lastLine]
  intro p m _
  suffices reach : ∀ n, ∃ t, Previous s r n t ∧ Gamma b t by
    obtain ⟨t,u,h⟩ := reach m
    have z := h.sound
    rwa [u.raw] at z
  intro n
  induction n with
  | zero => exact ⟨s,.zero,g⟩
  | succ n ih =>
    obtain ⟨t,prev,winner⟩ := ih
    have q := prev.gate a w p
    obtain ⟨u,h,v⟩ := feeds p n t prev winner q
    have ask : Block.Ask s (s.rank r.pivot) u (block s r n) :=
      ⟨q,by rw [block_P],v⟩
    obtain ⟨x,d,e⟩ := g.reply ask h
    exact ⟨x,.step d,e⟩

end IBLP.WF030

/-! ## Prior -/
/-! The images of old edges and low addresses before the current block.
    Label information at old and intermediate heads is kept separate. -/
namespace IBLP.WF030
open Board Block Pos

variable {s t u : Board} {r : Line} {b : Rank} {k : Block} {n i j x y z : Nat}

theorem Block.shut.single (w : Stem s) (e : s.edge i j) (h : ¬s.start j) : shut s i j := by
  intro v m low high
  rw [Nat.le_antisymm high (w.between e m low)]
  exact h

theorem Block.Reply.shut (p : Reply s k t) (a : s.on x) (d : s.on y)
    (l : x≤y) (c : Block.shut s x y) : Block.shut t (k.φ x) (k.φ y) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    rcases Nat.eq_or_lt_of_le l with rfl|l
    · exact fun _ _ z q => (Nat.not_le_of_lt z q).elim
    have e := p.src.parent d (by omega)
    have q := ih _ e.lt e.left (p.src.tight e a l)
      (c.sub (Nat.le_refl _) (Nat.le_of_lt e.lt))
    exact q.join ((p.legAll d (by omega)).cont (c _ d l (Nat.le_refl _)))

theorem Board.Stem.firstOf (w : Stem s) (a : s.on x) (b : s.on y) (l : x<y)
    (z : s.edge x i) : pathAt x (inner s.raw x y) y 1=i :=
  w.unique (w.arc a b l).head z

theorem Board.SameForm.cont (p : SameForm s t) (h : shut s x y) : shut t x y :=
  fun v n a b => mt (p.start v).mp (h v ((p.on v).mp n) a b)

theorem Board.SameForm.leg (p : SameForm s t) (h : k.Leg u s y) : k.Leg u t y := by
  have e : k.part u t y=k.part u s y := by rw [part,mid,p.raw];rfl
  exact ⟨by rw [e,p.slot];exact h.first,fun z => p.cont (h.cont z),by rw [e];exact h.fixed⟩

theorem Board.SameForm.ray {g : Graph} (p : SameForm s t) (w : s.Ray i x y g) :
    ∃ h, t.Ray i x y h := by
  induction w with
  | one a b l z =>
    exact ⟨_,.one ((p.on _).mpr a) ((p.hot _).mpr b) (by rw [p.rho];exact l)
       (by rw [Board.e,p.raw];exact z)⟩
  | more a b l _ ih =>
    obtain ⟨h,u⟩ := ih
    exact ⟨_,.more ((p.on _).mpr a) ((p.hot _).mpr b) (by rw [p.rho];exact l)
       (by rw [Board.p,p.raw];exact u)⟩

theorem Board.SameForm.keepClosed (p : SameForm s t) (w : s.closed x y) :
    t.closed x y := by obtain ⟨_,q⟩ := w;exact p.ray q

namespace Previous
variable (d : Previous s r n t)
include d

theorem fixed (l : i<r.minPt) : (block s r n).prev i=i := by
  cases d with
  | zero => rfl
  | step h => exact h.gate.old _ (by rw [block_A];exact l)

theorem low (m : s.on i) (l : i<r.minPt) : Icon s t i i := by
  have a := d.point m
  rwa [d.fixed l] at a

theorem strict (m : s.on i) (w : s.on j) (l : i<j) :
    (block s r n).prev i < (block s r n).prev j := by
  cases d with
  | zero => exact l
  | step h => exact h.gate.toFits.strict m w l

theorem early (m : s.on i) (l : i<r.pivot) (h : s.hot i) (_w : Route s) :
    t.Ray (s.rho i) (s.e i) ((block s r n).prev i) (s.J i) := by
  cases d with
  | zero => exact .one m h (Nat.le_refl _) rfl
  | step u => exact u.relay i m (by rw [block_P];exact l) h

theorem segment (m : s.on i) (a : s.on j) (l : i≤j) (h : shut s i j) :
    shut t ((block s r n).prev i) ((block s r n).prev j) := by
  cases d with
  | zero => exact h
  | step u => exact u.shut m a l h

theorem first (w : Route s) (v : Route t) (h : s.on j) (p : 0<j) (l : j<r.pivot)
    (e : j≤r.minPt) : t.edge (s.q j) j ∧ (s.slot j=0 → t.slot j=0) := by
  cases d with
  | zero => exact ⟨w.parent h p,id⟩
  | step u =>
    have f := u.leg _ h p (by rw [block_P];exact l)
    have z := f.fixed (by rw [block_P];exact l) (by rw [block_A];exact e)
    have first := (u.arc h p).head
    change t.edge (_ ) (Block.part _ s t j 1) at first
    have le := (w.parent h p).lt
    rw [z,u.gate.old _ (by rw [block_A];omega)] at first
    exact ⟨first,fun r => z ▸ f.first r⟩

theorem pivotEdge (w : s.on r.pivot) (z : 0<r.pivot) (src : Route s) :
    t.edge ((block s r n).prev (s.q r.pivot)) ((block s r n).prev r.pivot) := by
  cases d with
  | zero => exact src.parent w z
  | step u =>
    have f := u.copyRoot
    rw [block_P] at f
    exact f

theorem tip (h : s.hot s.tip → s.rho s.tip=r.pivot) :
    t.tip=(block s r n).prev s.tip := by
  cases d with
  | zero => rfl
  | step u =>
    rw [u.tip]
    by_cases z : s.hot s.tip
    · rw [widthHot z,h z,←block_P s r _,u.rootShort,List.length_nil,Nat.add_zero]
    rw [widthCold z];rfl

theorem replaced {g : Graph} (h : s.Ray y y i g) (l : y<r.minPt) :
    t.Ray y y ((block s r n).prev i) g := by
  cases d with
  | zero => exact h
  | step u => exact u.fixedRay h (by rw [block_A];exact l)

end Previous
end IBLP.WF030

/-! ## Boundary -/
/-! Getting the exact boundary from a reflected or longer route. -/
namespace IBLP.WF030
open Board Block Pos
noncomputable section
variable {s t u : Board} {a b : Rank} {k : Block} {i j : Nat} {v : Node}

theorem Gamma.trimmed (g : Gamma b s) (m : s.on i) (p : Tail s i v)
    (l : prior v.rank a) (h : v.hot → Has a.1 v.J) : Gamma a (s.trim i v) := by
  have q := p.trim m
  apply g.prune q
  apply (q.route g.live.toRoute).bound
  · change prior ((s.trim i v).node i).rank a
    rwa [trimLast _ m]
  · change ((s.trim i v).node i).hot → Has a.1 ((s.trim i v).node i).J
    rwa [trimLast _ m]

def promote (s : Board) (y : Pos) (o : Prop) := s.trim s.tip ⟨y,0,o,none⟩

theorem Gamma.blue (g : Gamma b s) {y : Pos} {o : Prop} (old : s.slot s.tip≠0)
    (up : s.pos s.tip<y) : Gamma (y,1) (promote s y o) :=
  g.trimmed g.live.top ⟨.blue old up rfl (fun z => z rfl),fun z => (z rfl).elim⟩
    (.inr ⟨rfl,Nat.zero_lt_succ _⟩) (fun z => (z rfl).elim)

theorem Gamma.red (g : Gamma b s) {y : Pos} (old : s.slot s.tip=0)
    (up : s.pos s.tip≤y) : Gamma (y,1) (promote s y True) :=
  g.trimmed g.live.top ⟨.red old up rfl trivial (fun z => z rfl),fun z => (z rfl).elim⟩
    (.inr ⟨rfl,Nat.zero_lt_succ _⟩) (fun z => (z rfl).elim)

theorem Gamma.cold (g : Gamma b s) (l : prior (s.rank s.tip) a) :
    Gamma a (s.trim s.tip {s.node s.tip with out := none}) :=
  g.trimmed g.live.top (Tail.cold _ _) l (fun z => (z rfl).elim)

namespace Block
theorem Fits.beforeCut (h : k.Fits s) (w : Route s) (m : s.on i) (p : i<k.P) :
    k.φ i ≤ k.φ (s.q k.P) := by
  have e := w.parent h.cut h.pos
  rcases Nat.eq_or_lt_of_le (w.tight e m p) with r|r
  · rw [r];exact Nat.le_refl _
  exact Nat.le_of_lt (h.strict m e.left r)

theorem LowSide.supply (p : k.LowSide s t) (h : k.Gate s) (w : Route s)
    (g : Gamma b t) (raw : t.raw=k.Q)
    (cl : s.hot (s.q k.P) → t.closed (s.rho (s.q k.P)) (k.φ (s.q k.P)))
    (bd : s.hot (s.q k.P) → Has (s.pos k.P) (t.J (k.φ (s.q k.P)))) :
    ∃ u, Gamma (s.rank k.P) u ∧ k.Supply s u := by
  let x := s.q k.P
  let y := k.φ x
  have e : s.edge x k.P := w.parent h.cut h.pos
  have ic := p.point _ e.left e.lt
  have on : t.on y := ic.on
  have rank : prior (t.rank y) (s.rank k.P) := by
    unfold y; rw [ic.rank];exact w.rankEdge e
  have node : ∃ v : Node, Tail t y v ∧ v.pos=t.pos y ∧ v.slot=t.slot y ∧
      (v.start ↔ t.start y) ∧ (v.hot ↔ s.hot x) ∧
      (v.hot → v.rho=s.rho x ∧ v.J=t.J y ∧ Has (s.pos k.P) v.J) := by
    by_cases z : s.hot x
    · have d := p.relay _ e.left e.lt z
      exact ⟨_,Tail.pending d.active (cl z),rfl,rfl,Iff.rfl,
        iff_of_true (by intro h;cases h) z,fun _ => ⟨rfl,rfl,bd z⟩⟩
    · exact ⟨_,Tail.cold _ _,rfl,rfl,Iff.rfl,iff_of_false (fun a => a rfl) z,
        fun a => (a rfl).elim⟩
  obtain ⟨v,q,a,c,d,f,o⟩ := node
  let u := t.trim y v
  have common : Common t u y := trimCommon _ _ _
  have last : u.node y=v := trimLast _ on
  have gt : Gamma (s.rank k.P) u :=
    g.trimmed on q (by rw [show v.rank=t.rank y from Prod.ext a c];exact rank)
      (fun z => (o z).2.2)
  have coord : ∀ {i}, t.on i → i≤y → Icon t u i i := by
    intro i m l
    have n := (common.on _ l).mpr m
    rcases Nat.eq_or_lt_of_le l with rfl|l
    · refine ⟨n,?_,?_,?_⟩
      · unfold Board.pos;rw [last];exact a
      · unfold Board.slot;rw [last];exact c
      · unfold Board.start;rw [last];exact d
    exact ⟨n,common.pos m l,common.slot m l,common.start m l⟩
  have hot : u.hot y ↔ s.hot x := by unfold Board.hot;rw [last];exact f
  have hotInfo : u.hot y → u.rho y=s.rho x ∧ u.J y=t.J y := by
    unfold Board.hot Board.rho Board.J;rw [last]
    exact fun z => ⟨(o z).1,(o z).2.1⟩
  refine ⟨u,gt,⟨⟨?_,?_,?_⟩,raw,rfl,hot,fun z => (hotInfo z).1⟩⟩
  · intro i m l
    have z := p.point _ m l
    have l' := coord z.on (h.beforeCut w m l)
    exact ⟨l'.on,l'.pos.trans z.pos,l'.slot.trans z.slot,l'.start.trans z.start⟩
  · intro j m lo hi
    have z := p.leg _ m lo hi
    have l : k.φ j ≤ y := h.beforeCut w m hi
    have w' := w.parent m lo
    have edge := (g.live.arc (p.point _ w'.left (Nat.lt_trans w'.lt hi)).on
      (p.point _ m hi).on (h.toFits.strict w'.left m w'.lt))
    have first : t.on (k.part s t j 1) := edge.head.right
    refine ⟨fun f => (coord first (Nat.le_trans edge.firstLe l)).slot.trans (z.first f),?_,z.fixed⟩
    intro q i n a b
    have l' := Nat.le_trans b l
    have y' := (common.on _ l').mp n
    exact mt (coord y' l').start.mp (z.cont q i y' a b)
  · intro i m l z
    have r := p.relay _ m l z
    rcases Nat.eq_or_lt_of_le (w.tight e m l) with rfl|b
    · have h := hot.mpr z
      exact common.relayEnd g.live.toRoute r h (Nat.le_of_eq (hotInfo h).1.symm) (hotInfo h).2
    exact common.relay g.live.toRoute r (h.toFits.strict m e.left b)
end Block

end
end IBLP.WF030

/-! ## ReflectSide -/
/-! Reflect all the required values of a boundary simultaneously. -/
namespace IBLP.WF030
open Board Pos Block
variable {op : Request} {L : Slice op} {a x b y : Pos} {s t u : Board} {k : Block}
  {i j v : Nat} {g : Graph}

structure Ferry (L : Slice op) (a x b : Pos) : Prop where
  moves : Adequate L
  named : L.D (.pt b)
  cut : L.cut b=x
  gap : x<b
  fixed : ∀ z, z<a → L.back z=z

namespace Ferry
variable (f : Ferry L a x b)
include f

theorem top : L.back x=b := by rw [←f.cut,L.left f.named]

theorem pt (h : y≤x) : L.D (.pt (L.back y)) ∧ L.cut (L.back y)=y := by
  rcases h with e|e
  · rw [e,f.top];exact ⟨f.named,f.cut⟩
  have q := L.unpoint f.named (f.cut.symm ▸ e : y<L.cut b)
  exact ⟨q.1,q.2.2⟩

theorem graph (p : Has x g) : L.D (.graph (image L.back g)) ∧
    image L.cut (image L.back g)=g := by
  rw [←f.cut] at p
  have q := L.ungraph f.named p
  exact ⟨q.1,q.2.2⟩

theorem icon (q : Mirrors L t u) (m : t.on j) (h : t.pos j=L.back (s.pos i))
    (l : s.pos i≤x) (e : t.slot j=s.slot i) (z : t.start j ↔ s.start i) :
    Icon s u i j := by
  obtain ⟨n,w⟩ := f.pt l
  refine ⟨(q.on _).mpr m,?_,(q.slot _).trans e,(q.start _).trans z⟩
  rw [q.pt m (by rwa [h]),h,w]

theorem relay (q : Mirrors L t u) {r w} (p : t.Ray r w j (image L.back g)) (h : Has x g) :
    u.Ray r w j g := by
  have d := f.graph h
  have z := q.ray p d.1
  rwa [d.2] at z

end Ferry

theorem Across.ferry (f : Request) (h : Adequate (Across.L f))
    (l : Across.δ f≤x) (e : x<Across.θ f) :
    Ferry (Across.L f) (Across.δ f) x (Across.j f x) :=
  ⟨h,(Across.inside f e).1,(Across.inside f e).2.2,Across.more f l e,fun _ => Across.fix f⟩

theorem Slice.Flat.ferry (h : L.Flat b) (w : Adequate L) (l : a≤L.cut b) :
    Ferry L a (L.cut b) b :=
  ⟨w,h.1,rfl,h.2.1,fun _ e => (L.flatPt h (ltLe e l)).2.2⟩

structure ImageSide (L : Slice op) (k : Block) (s t : Board) : Prop where
  raw : t.raw=k.Q
  point : ∀ i, s.on i → i<k.P →
    t.on (k.φ i) ∧ t.pos (k.φ i)=L.back (s.pos i) ∧
    t.slot (k.φ i)=s.slot i ∧ (t.start (k.φ i) ↔ s.start i)
  leg : ∀ i, s.on i → 0<i → i<k.P → k.Leg s t i
  relay : ∀ i, s.on i → i<k.P → s.hot i →
    t.Ray (s.rho i) (s.e i) (k.φ i) (image L.back (s.J i))
  closed : s.hot (s.q k.P) → t.closed (s.rho (s.q k.P)) (k.φ (s.q k.P))

theorem ImageSide.supply (p : ImageSide L k s t) (h : k.Gate s) (w : Route s)
    (f : Ferry L a (s.pos k.P) b) (g : Gamma (b,s.slot k.P) t) :
    ∃ u, Gamma (s.rank k.P) u ∧ k.Supply s u := by
  obtain ⟨v,hv,q⟩ := f.moves.select f.named g
  change Gamma (L.cut b,s.slot k.P) v at hv
  rw [f.cut] at hv
  have z : k.LowSide s v := by
    refine ⟨?_,fun i m lo hi => q.toSameForm.leg (p.leg i m lo hi),?_⟩
    · intro i m l
      obtain ⟨n,d,e,o⟩ := p.point _ m l
      exact f.icon q n d (w.mono m h.cut (Nat.le_of_lt l)) e o
    · intro i m l z
      obtain ⟨j,e,le⟩ := w.before m h.cut l
      exact f.relay q (p.relay _ m l z) ((w.next e z).2.2.mono (w.mono e.right h.cut le))
  apply z.supply h w hv (q.raw.trans p.raw) (fun z => q.toSameForm.keepClosed (p.closed z))
  intro hot
  have e := w.parent h.cut h.pos
  exact hv.room.graph (z.relay _ e.left e.lt hot).active
end IBLP.WF030

/-! ## Duet -/
/-! Usability conditions for an unsealed short row or a final middle row.
    Pairing is only required on the visible initial side. -/
namespace IBLP.WF030
open Board Block Pos
variable {op : Request} {L : Slice op} {b : Pos} {s t : Board} {r : Line}
  {i j m n y : Nat} {g : Graph}

abbrev mate (s : Board) (r : Line) := r.ap (s.raw.length+1)
theorem mate_eq (s : Board) (r : Line) : shiftPt (s.raw++[r])=mate s r := by
  simp [shiftPt,mate]

structure Duet (L : Slice op) (b : Pos) (s : Board) (r : Line) : Prop where
  shape : Shape r (s.raw.length+1)
  ink : Checked s.raw r
  pivot : s.on r.pivot
  first : s.on r.minPt
  lt : r.minPt<r.pivot
  zero : s.slot r.minPt=0
  domain : ∀ i, s.on i → CanSend r i
  shutL : shut s r.minPt r.pivot
  far : r.minPt≤mate s r r.minPt
  shutR : shut s (mate s r r.minPt) s.tip
  bridge : ¬s.start r.minPt → shut s r.minPt (mate s r r.minPt)
  endAt : mate s r (s.q r.pivot)=s.tip
  dest : s.hot s.tip → s.rho s.tip=r.pivot
  ferry : Ferry L (s.pos r.minPt) (s.pos r.pivot) b
  pair : ∀ i, s.on i → r.minPt≤i → i<r.pivot →
    s.on (mate s r i) ∧ s.pos (mate s r i)=L.back (s.pos i) ∧
    s.slot (mate s r i)=s.slot i ∧ (s.start (mate s r i) ↔ s.start i)
  red : ∀ i j, s.edge i j → r.minPt≤i → j≤r.pivot → s.slot j=0 →
    mate s r i ∈ r.marks ∧ s.Ray j j (mate s r i) (graphOf (s.pos j) L.back)

namespace Duet
variable (d : Duet L b s r)
include d

theorem pos : 0<r.pivot := Nat.lt_of_le_of_lt (Nat.zero_le _) d.lt

theorem usual (w : Route s) : Usual s r := by
  refine ⟨d.shape,d.ink,d.pivot,d.first,d.domain,d.shutL,?_⟩
  intro i n lo hi z
  obtain ⟨j,e,l⟩ := w.before n d.pivot hi
  obtain ⟨mark,u⟩ := d.red _ _ e lo l (w.next e z).2.1
  obtain ⟨v,a,c,p,h⟩ := u.bottom w
  rw [e.qeq] at a
  have q := e.lt
  obtain ⟨x,f,m,k,o⟩ := (w.link p h).opens
  have high : r.pivot≤v :=
    Nat.le_of_not_gt (fun t => d.shutL x f (by omega) (by omega) o)
  rw [GoodStar,mate_eq,lastLine]
  exact ⟨mark,v,high,a.move (fun _ l q =>
    lineInitial (List.prefix_append _ _) (Nat.le_trans q (s.bounded u.on)) (by omega))⟩

theorem strict (a : s.on i) (c : s.on j) (l : i<j) : mate s r i < mate s r j :=
  d.shape.apStrict (d.domain _ a) (d.domain _ c) l

theorem site (h : (block s r n).Gate s) (a : s.on i) (lo : r.minPt≤i) (hi : i<r.pivot) :
    (block s r n).φ i=(block s r n).prev (mate s r i) := by
  have m := List.mem_of_mem_take (d.domain i a lo hi)
  rw [h.middle (i:=i) (by rw [block_A];exact lo) (by rw [block_P];exact hi)
      (by rw [block_C];exact m),block_X,mate_eq]

theorem point (w : Route s) (v : Previous s r n t) (h : (block s r n).Gate s)
    (a : s.on i) (l : i<r.pivot) :
    t.on ((block s r n).φ i) ∧ t.pos ((block s r n).φ i)=L.back (s.pos i) ∧
    t.slot ((block s r n).φ i)=s.slot i ∧ (t.start ((block s r n).φ i) ↔ s.start i) := by
  rcases Nat.lt_or_ge i r.minPt with low|high
  · have z := v.low a low
    rw [h.old i (by rw [block_A];exact low),d.ferry.fixed _ (w.posLt a d.first low d.zero)]
    exact ⟨z.on,z.pos,z.slot,z.start⟩
  rw [d.site h a high l]
  obtain ⟨m,e,u,o⟩ := d.pair _ a high l
  have q := v.point m
  exact ⟨q.on,q.pos.trans e,q.slot.trans u,q.start.trans o⟩

theorem legLeft (w : Route s) (z : Route t) (v : Previous s r n t)
    (h : (block s r n).Gate s) (a : s.on i) (lo : 0<i) (l : i≤r.minPt) :
    (block s r n).Leg s t i := by
  have e := w.parent a lo
  have q := e.lt
  have p := d.lt
  have pair := d.point w v h a (by omega)
  obtain ⟨first,f⟩ := v.first w z a lo (by omega) l
  have left := h.old (s.q i) (by rw [block_A];omega)
  have right : s.q i < (block s r n).φ i := by
    rw [←left]
    exact h.toFits.strict e.left a q
  have fix : (block s r n).part s t i 1=i := by
    rw [part,mid,left]
    exact z.firstOf first.left pair.1 right first
  refine ⟨by rw [fix];exact f,?_,fun _ _ => fix⟩
  intro o
  rw [left]
  have e0 := v.fixed (i:=s.q i) (by omega)
  have u := v.segment e.left a (Nat.le_of_lt q) (Block.shut.single w.toStem e o)
  rw [e0] at u
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · have pair' := d.pair _ d.first (Nat.le_refl _) p
    have c := v.segment d.first pair'.1 d.far (d.bridge o)
    rw [d.site h d.first (Nat.le_refl _) p]
    exact u.join c
  rw [v.fixed l] at u
  rw [h.old _ (by rw [block_A];exact l)]
  exact u

end Duet
end IBLP.WF030

/-! ## DuetRelay -/
/-! A partial ray need not be closed. Split it at the first new child
    of the old head, then compose with the low ray of the prior test. -/
namespace IBLP.WF030
open Board Block Pos
variable {op : Request} {L : Slice op} {b : Pos} {s t : Board} {r : Line}
  {i j m n y z : Nat} {g : Graph} {f : Pos → Pos}

theorem Previous.rayHead (v : Previous s r n t) (w : Route s) (e : s.edge i j)
    (p : s.Ray j j z (graphOf (s.pos j) f)) :
    ∃ y, t.edge ((block s r n).prev i) y ∧
      t.Ray y y ((block s r n).prev z) (graphOf (t.pos y) f) := by
  cases v with
  | zero => exact ⟨j,e,p⟩
  | @step m t u =>
    have rr := u.atFirst p
    have a := u.arc e.right (p.pos w)
    have l := u.out.mono a.head.right a.right a.firstLe
    rw [(u.icon e.right).pos] at l
    change t.pos ((block s r m).part s t j 1) ≤ s.pos j at l
    rw [graphInitial l] at rr
    refine ⟨_,?_,rr⟩
    change t.edge ((block s r m).φ i) _
    have h := a.head
    change t.edge (_ ) ((block s r m).part s t j 1) at h
    rwa [e.qeq] at h

namespace Duet
variable (d : Duet L b s r) (w : Route s) (u : Route t) (v : Previous s r n t)
    (h : (block s r n).Gate s)
include d w u v h

theorem legRight (m : s.on j) (l : r.minPt<j) (q : j<r.pivot) :
    (block s r n).Leg s t j := by
  have e := w.parent m (by omega)
  have a := w.tight e d.first l
  have z := e.lt
  have s1 := d.site h e.left a (by omega)
  have s2 := d.site h m (by omega) q
  have n1 := (d.pair _ e.left a (by omega)).1
  have n2 := (d.pair _ m (Nat.le_of_lt l) q).1
  have lt := d.strict e.left m z
  refine ⟨?_,?_,fun _ k => (Nat.not_le_of_lt l (by rwa [block_A] at k)).elim⟩
  · intro slot
    have p := (d.red _ _ e a (Nat.le_of_lt q) slot).2
    obtain ⟨y,g,f⟩ := v.rayHead w e p
    have r := u.arc (v.point n1).on (v.point n2).on (v.strict n1 n2 lt)
    rw [part,mid,s1,s2]
    exact (u.next r.head f.active).2.1
  · intro _
    rw [s1,s2]
    apply v.segment n1 n2 (Nat.le_of_lt lt)
    apply d.shutR.sub _ (w.max n2)
    rcases Nat.eq_or_lt_of_le a with e|e
    · rw [e]; exact Nat.le_refl _
    exact Nat.le_of_lt (d.strict d.first (w.parent m (by omega)).left e)

theorem relay (m : s.on i) (l : i<r.pivot) (hot : s.hot i) :
    t.Ray (s.rho i) (s.e i) ((block s r n).φ i) (image L.back (s.J i)) := by
  obtain ⟨j,e,le⟩ := w.before m d.pivot l
  have z := w.next e hot
  have low := v.early m l hot w
  have l' : i<(block s r n).P := by rw [block_P];exact l
  rcases Nat.lt_or_ge i r.minPt with small|big
  · have lt := w.between e d.first small
    have bound := z.2.2.mono (w.mono e.right d.first lt)
    have eq : image L.back (s.J i)=s.J i :=
      imageId (fun _ _ r => ⟨d.ferry.fixed _ (bound.facts.2 r).1,
        d.ferry.fixed _ (bound.facts.2 r).2⟩)
    rw [eq,h.old _ (by rw [block_A];exact small)]
    rw [v.fixed small] at low
    exact low
  rw [d.site h m big l]
  obtain ⟨y,b,a⟩ := v.rayHead w e (d.red _ _ e big le z.2.1).2
  have edge := w.link m hot
  have el := (h.hotBelow w m hot l').1
  rw [block_A] at el
  have dest : s.rho i ≤ y := by
    have b1 := (u.link low.on low.active).dest u
    have b2 := low.low
    have b3 := b.lt
    omega
  have fix : ∀ {x y}, s.J i x y → L.back x=x :=
    fun r => d.ferry.fixed _ (trans (edge.pass.domain r)
      (w.posLt edge.fromSource.right d.first el d.zero))
  rw [←imageThen L.back (low.bound u b) fix]
  rw [←b.qeq] at low
  exact low.join (a.relax dest) u

omit u in
theorem closed (hot : s.hot (s.q r.pivot)) :
    t.closed (s.rho (s.q r.pivot)) ((block s r n).φ (s.q r.pivot)) := by
  have e := w.parent d.pivot d.pos
  have lo := w.tight e d.first d.lt
  have l := e.lt
  have p := (d.red _ _ e lo (Nat.le_refl _) (w.next e hot).2.1).2
  have low := (h.hotBelow w e.left hot (by rw [block_P];exact l)).2
  rw [block_A] at low
  have less := d.lt
  obtain ⟨g,a⟩ := (w.link e.left hot).stack
  rw [d.site h e.left lo l]
  exact ⟨_,v.replaced (a.join (p.relax (by omega)) w) low⟩

theorem side : ImageSide L (block s r n) s t := by
  refine ⟨v.raw,?_,?_,?_,?_⟩
  · rw [block_P];exact fun _ a z => d.point w v h a z
  · rw [block_P]
    intro i m p z
    rcases Nat.lt_or_ge r.minPt i with lt|le
    · exact d.legRight w u v h m lt z
    exact d.legLeft w u v h m p le
  · rw [block_P];exact fun _ a z => d.relay w u v h a z
  · rw [block_P];exact d.closed w v h

omit u v h in
theorem feeds : Feeds s r (b,s.slot r.pivot) := by
  intro n t v g h
  have f : Ferry L (s.pos r.minPt) (s.pos (block s r n).P) b := by
    rw [block_P];exact d.ferry
  have g' : Gamma (b,s.slot (block s r n).P) t := by rw [block_P];exact g
  have z := (d.side w g.live.toRoute v h).supply h w f g'
  rwa [block_P] at z

omit w u v h in
theorem single (g : Gamma (b,s.slot r.pivot) s) : Complete (s.raw++[r]) :=
  (d.usual g.live.toRoute).single g (fun _ => d.feeds g.live.toRoute)

end Duet
end IBLP.WF030

/-! ## FirstRows -/
/-! The two-point case, including a hot cut. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t : Board} {r : Line} {b : Rank} {n i j : Nat} {k : Block}

theorem Previous.oldLeg (p : Previous s r n t) (h : (block s r n).Gate s)
    (w : Route s) (v : Route t) (m : s.on j) (lo : 0<j) (l : j<r.minPt) :
    (block s r n).Leg s t j := by
  have y := (w.parent m lo).lt
  have b := h.le
  rw [block_A,block_P] at b
  have e := (p.first w v m lo (by omega) (Nat.le_of_lt l)).1
  have u := p.low m l
  have a := h.old _ (by rw [block_A];exact l)
  have c := h.old (s.q j) (by rw [block_A];omega)
  have x : (block s r n).part s t j 1=j := by
    rw [part,mid,c,a];exact v.firstOf e.left e.right y e
  refine ⟨fun z => by rw [x,u.slot,z],?_,fun _ _ => x⟩
  intro z
  rw [c,a]
  exact shut.single v.toStem e (mt u.start.mp z)

theorem Previous.fullLow (p : Previous s r n t) (h : (block s r n).Gate s)
    (w : Route s) (v : Route t) (eq : r.minPt=r.pivot) :
    (block s r n).LowSide s t := by
  constructor
  · rw [block_P,←eq]
    intro i m l
    rw [h.old _ (by rw [block_A];exact l)]
    exact p.low m l
  · rw [block_P,←eq]
    exact fun _ => p.oldLeg h w v
  · rw [block_P,←eq]
    intro i m l z
    rw [Rejoin,h.old _ (by rw [block_A];exact l)]
    have r := p.early m (by omega) z w
    rwa [p.fixed l] at r

theorem feedsEqual (w : Route s) (eq : r.minPt=r.pivot) : Feeds s r b := by
  intro n t p g h
  have u := h.cut
  have l := h.cutGt
  rw [block_P] at u l
  have e := w.parent u l
  have a := p.fullLow h w g.live.toRoute eq
  rw [← block_P s r n]
  apply a.supply h w g p.raw
  · rw [block_P]
    intro z
    have less := e.lt
    have c := h.hotBelow w e.left z (by rw [block_P];exact less)
    rw [block_A] at c
    obtain ⟨_,u⟩ := (w.link e.left z).stack
    have f := p.replaced u c.2
    rw [p.fixed (by omega)] at f
    rw [h.old _ (by rw [block_A];omega)]
    exact ⟨_,f⟩
  · rw [block_P]
    intro z
    have less := e.lt
    have f := p.pivotEdge u l w
    rw [p.fixed (by omega)] at f
    have d := a.relay _ e.left (by rw [block_P];exact less) z
    rw [Rejoin,h.old _ (by rw [block_A];omega)] at d
    rw [h.old _ (by rw [block_A];omega),←(p.point u).pos]
    exact (g.live.next f d.active).2.2

abbrev two (p v : Nat) : Line := ⟨1,[p,v],[]⟩
abbrev three (a p v : Nat) : Line := ⟨1,[a,p,v],[]⟩

theorem two.usual (w : Route s) : Usual s (two s.tip (s.raw.length+1)) := by
  have a := s.bounded w.top
  refine ⟨⟨?_,rfl,Nat.zero_lt_succ _,by simp,.inl rfl⟩,.noMarks rfl,
    w.top,w.top,?_,?_,?_⟩
  · simp;omega
  · exact fun i _ l u => False.elim (Nat.not_le_of_lt u l)
  · exact fun i _ l u => False.elim (Nat.not_le_of_lt l u)
  · exact fun i _ l u => False.elim (Nat.not_le_of_lt u l)

theorem two.single (g : Gamma b s) : Complete (s.raw++[two s.tip (s.raw.length+1)]) :=
  (two.usual g.live.toRoute).single g (fun _ => feedsEqual g.live.toRoute rfl)

end IBLP.WF030

/-! ## LongRow -/
/-! A three-point row. The old last blue mark is promoted after
    horizontal reflection. This works for both choices of opening flag. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t u : Board} {r : Line} {a j i n : Nat} {b : Pos} {o : Prop}

namespace Board
theorem promoteCommon (s : Board) (b : Pos) (o : Prop) : Common s (promote s b o) s.tip :=
  trimCommon _ _ _
theorem promoteLast (w : Stem s) (b : Pos) (o : Prop) :
    (promote s b o).node s.tip=⟨b,0,o,none⟩ := trimLast _ w.top
end Board

theorem three.usual (w : Route s) (e : s.edge a s.tip) (blue : s.slot s.tip=1) :
    Usual s (three a s.tip (s.raw.length+1)) := by
  have l := e.lt
  have h := s.bounded w.top
  refine ⟨⟨?_,rfl,Nat.zero_lt_succ _,by simp,.inl rfl⟩,.noMarks rfl,
    w.top,e.left,?_,?_,?_⟩
  · simp;omega
  · intro i m lo hi
    have z := Nat.le_antisymm (w.tight e m hi) (show a≤i from lo)
    rw [z];exact List.mem_cons_self
  · exact shut.single w.toStem e (fun z => Nat.one_ne_zero (blue.symm.trans (w.begins w.top z)))
  · intro i m lo hi z
    have q := Nat.le_antisymm (w.tight e m hi) (show a≤i from lo)
    rw [q] at z
    exact False.elim (Nat.one_ne_zero (blue.symm.trans (w.next e z).2.1))

theorem three.mateEq (l : a<i) (j : Nat) : (three a i j).ap j a=i := by
  simp [Line.ap,Line.minPt,Line.pivot,Line.count,Line.atN,Nat.not_le_of_lt l]

structure ThreeWay (s : Board) (r : Line) (b : Pos) : Prop where
  edge : s.edge r.minPt r.pivot
  tip : s.tip=r.pivot
  pos : s.pos r.pivot=b
  slot : s.slot r.pivot=1
  cold : ¬s.hot s.tip
  pair : mate s r r.minPt=r.pivot

namespace ThreeWay
variable {op : Request} {L : Slice op}
variable (d : ThreeWay s r b) (w : Route s)
include d w

theorem slots : s.pos r.minPt=b ∧ s.slot r.minPt=0 := by
  obtain ⟨_,q,e⟩ := w.prev d.edge.right (by rw [d.slot];decide)
  rw [d.edge.qeq,d.pos] at q
  rw [d.edge.qeq,d.slot] at e
  exact ⟨q,by omega⟩

theorem innerCold : ¬ s.hot r.minPt := by
  intro z
  have l := (w.next d.edge z).2.1
  rw [d.slot] at l;contradiction

omit w in
theorem endAt (h : (block s r n).Gate s) (v : Previous s r n t) :
    t.tip=(block s r n).φ r.minPt := by
  have y := d.edge.lt
  have m := List.mem_of_mem_take (h.domain _ d.edge.left (by simp)
    (by rw [block_C];exact y))
  rw [h.middle (i:=r.minPt) (by simp) (by rw [block_P];exact y) m,
    block_X,mate_eq,d.pair,v.tip (fun z => (d.cold z).elim),d.tip]

theorem low (v : Previous s r n t)
    (named : Listed L s) (flat : L.Flat b) (q : Mirrors L t u)
    (m : s.on i) (l : i<r.minPt) :
    Icon s u i i ∧ (s.hot i → u.Ray (s.rho i) (s.e i) i (s.J i)) := by
  have z := v.low m l
  have lt := w.posLt m d.edge.left l (d.slots w).2
  rw [(d.slots w).1] at lt
  refine ⟨⟨(q.on _).mpr z.on,?_,(q.slot _).trans z.slot,(q.start _).trans z.start⟩,?_⟩
  · rw [q.pt z.on (by rw [z.pos];exact named.pt _),z.pos,flat.2.2 _ lt]
  intro hot
  obtain ⟨j,e,le⟩ := w.before m d.edge.left l
  have bound := (w.next e hot).2.2.mono (w.mono e.right d.edge.left le)
  rw [(d.slots w).1] at bound
  have eq : image L.cut (s.J i)=s.J i :=
    imageId (fun _ _ r => ⟨flat.2.2 _ (bound.facts.2 r).1,flat.2.2 _ (bound.facts.2 r).2⟩)
  have p := v.early m (Nat.lt_trans l d.edge.lt) hot w
  rw [v.fixed l] at p
  have r := q.ray p (named.rel _)
  rwa [eq] at r

omit w in
theorem ends (v : Previous s r n t) (flat : L.Flat b) (q : Mirrors L t u) :
    u.pos u.tip=L.cut b ∧ u.slot u.tip=1 := by
  have e := v.point d.edge.right
  rw [q.tip,v.tip (fun z => (d.cold z).elim),d.tip,
    q.pt e.on (by rw [e.pos,d.pos];exact flat.1),e.pos,d.pos,q.slot,e.slot,d.slot]
  exact ⟨rfl,rfl⟩

end ThreeWay
end IBLP.WF030

/-! ## LongSupply -/
/-! Verification of the promoted route in the three-point case. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t u : Board} {r : Line} {a j i n : Nat} {b : Pos} {o : Prop}
  {op : Request} {L : Slice op}

namespace ThreeWay
variable (d : ThreeWay s r b) (w : Route s)
  (h : (block s r n).Gate s) (v : Previous s r n t) (named : Listed L s)
  (flat : L.Flat b) (q : Mirrors L t u) (gt : Route t)
  (gu : Gamma (L.cut b,2) u)
include d w h v named flat q gt gu

theorem supply : ∃ y, Gamma (s.rank r.pivot) y ∧ (block s r n).Supply s y := by
  let k := block s r n
  have ea : k.A=r.minPt := block_A _ _ _
  have ep : k.P=r.pivot := block_P _ _ _
  have l := d.edge.lt
  have endAt : u.tip=k.φ r.minPt := q.tip.trans (d.endAt h v)
  have ht : r.minPt < u.tip := by
    have z := v.strict d.edge.left d.edge.right l
    rw [q.tip,v.tip (fun z => (d.cold z).elim),d.tip]
    have a : r.minPt ≤ (block s r n).prev r.minPt := by
      rcases Nat.eq_zero_or_pos r.minPt with e|e
      · rw [e];exact Nat.zero_le _
      obtain ⟨f,_⟩ := v.first w gt d.edge.left e l (Nat.le_refl _)
      have p := w.parent d.edge.left e
      have y := v.strict p.left d.edge.left p.lt
      rw [v.fixed p.lt] at y
      exact gt.between f (v.point d.edge.left).on y
    exact Nat.lt_of_le_of_lt a z
  have ends := d.ends v flat q
  let y := promote u b (s.start r.minPt)
  have gy : Gamma (b,1) y :=
    gu.blue (by rw [ends.2];decide) (by rw [ends.1];exact flat.2.1)
  have cm : Common u y u.tip := promoteCommon _ _ _
  have last : y.node u.tip=⟨b,0,s.start r.minPt,none⟩ := promoteLast gu.live.toStem _ _
  have rank : s.rank r.pivot=(b,1) := Prod.ext d.pos d.slot
  have pts : ∀ i, s.on i → i<r.pivot → Icon s y i (k.φ i) := by
    intro i m p
    rcases Nat.eq_or_lt_of_le (w.tight d.edge m p) with rfl|z
    · rw [←endAt]
      refine ⟨gy.live.top,?_,?_,?_⟩
      · unfold Board.pos;rw [last];exact (d.slots w).1.symm
      · unfold Board.slot;rw [last];exact (d.slots w).2.symm
      · unfold Board.start;rw [last]
    have e := (d.low w v named flat q m z).1
    have l' := Nat.lt_trans z ht
    rw [h.old _ (by rw [block_A];exact z)]
    exact ⟨(cm.on i (by omega)).mpr e.on,(cm.pos e.on l').trans e.pos,
      (cm.slot e.on l').trans e.slot,(cm.start e.on l').trans e.start⟩
  have stop : ¬y.hot y.tip := by
    change ¬(y.node u.tip).hot
    rw [last];exact fun h => h rfl
  rw [rank]
  change ∃ z, Gamma (b,1) z ∧ k.Supply s z
  refine ⟨y,gy,⟨⟨by rw [ep];exact pts,?_,?_⟩,q.raw.trans v.raw,?_,?_,fun z => (stop z).elim⟩⟩
  · rw [ep]
    intro j m lo hi
    have small := w.tight d.edge m hi
    have e := w.parent m lo
    have lt := e.lt
    obtain ⟨f,z⟩ := v.first w gt m lo hi small
    have ful := q.toSameForm.edge.mpr f
    have edge := cm.edge ful (by omega)
    have x : k.φ (s.q j)=s.q j := h.old _ (by rw [block_A];omega)
    have fix : k.part s y j 1=j := by
      rw [part,mid,x]
      exact gy.live.firstOf edge.left (pts _ m hi).on (by
        have e' := h.toFits.strict e.left m lt
        rw [show k.φ (s.q j)=s.q j from x] at e'
        exact e') edge
    refine ⟨fun s' => ?_,?_,fun _ _ => fix⟩
    · rw [fix,cm.slot ful.right (by omega),q.slot,z s']
    intro no
    rw [x]
    have z := v.segment e.left m (Nat.le_of_lt lt) (shut.single w.toStem e no)
    rw [v.fixed (by omega)] at z
    rcases Nat.eq_or_lt_of_le small with e'|e'
    · subst j
      have end' := v.segment d.edge.left d.edge.right (Nat.le_of_lt l)
        (shut.single w.toStem d.edge (fun z => by
          have p := w.begins d.edge.right z;rw [d.slot] at p;contradiction))
      have p := q.toSameForm.cont (z.join end')
      have eq : u.tip=(block s r n).prev r.pivot :=
        q.tip.trans ((v.tip (fun z => (d.cold z).elim)).trans (congrArg _ d.tip))
      rw [←eq] at p
      rw [←endAt]
      intro i m a c
      rcases Nat.eq_or_lt_of_le c with e|e
      · subst i;unfold Board.start;rw [last];exact no
      have mu := (cm.on _ c).mp m
      exact mt (cm.start mu e).mp (p i mu a c)
    · rw [v.fixed e'] at z
      rw [h.old _ (by rw [block_A];exact e')]
      intro i m a c
      have mu := (cm.on _ (by omega)).mp m
      exact mt (cm.start mu (by omega)).mp (q.toSameForm.cont z i mu a c)
  · rw [ep]
    intro i m p z
    have a := w.tight d.edge m p
    have l' : i<r.minPt := Nat.lt_of_le_of_ne a (by rintro rfl;exact d.innerCold w z)
    rw [Rejoin,h.old _ (by rw [block_A];exact l')]
    exact cm.relay gu.live.toRoute ((d.low w v named flat q m l').2 z) (by omega)
  · rw [ep,d.edge.qeq]
    exact endAt
  · rw [ep,d.edge.qeq];exact iff_of_false stop (d.innerCold w)

omit h v named flat q gt gu w in
theorem single (g : Gamma (b,2) s) (usual : Usual s r) (big : b=.k ∨ b=.top) :
    Complete (s.raw++[r]) := by
  obtain ⟨f,L,moves,flat,named,_⟩ := horizontal g big
  apply usual.single g
  intro _ n t v gu h
  obtain ⟨u,q,e⟩ := moves.select flat.1 gu
  exact d.supply g.live.toRoute h v (g.room.listed named) flat e gu.live.toRoute q
end ThreeWay

theorem three.single (g : Gamma (b,2) s) (e : s.edge a s.tip) (slot : s.slot s.tip=1)
    (pos : s.pos s.tip=b) (c : ¬s.hot s.tip) (big : b=.k ∨ b=.top) :
    Complete (s.raw++[three a s.tip (s.raw.length+1)]) :=
  ThreeWay.single ⟨e,rfl,pos,slot,c,three.mateEq e.lt _⟩ g
    (three.usual g.live.toRoute e slot) big
end IBLP.WF030

/-! ## Attach -/
/-! Mark the first row of a nonempty extension, while retaining the
    full suffix in the numerical diagram. -/
namespace IBLP.WF030
open Board Block Pos
noncomputable section
open Classical
variable {s t u : Board} {r : Line} {tail : Diagram} {v : Node} {x y i j : Nat}

namespace Board
abbrev nxt (s : Board) := s.raw.length+1

def append (s : Board) (r : Line) (tail : Diagram) (v : Node) :=
  make (s.raw++r::tail) s.nxt (fun i => s.on i ∨ i=s.nxt)
    (fun i => if i=s.nxt then v else s.node i)
    (by
      intro i h
      simp only [List.length_append,List.length_cons]
      rcases h with h|rfl
      · exact Nat.le_trans (s.bounded h) (Nat.le_add_right _ _)
      unfold nxt;omega)

abbrev add (s : Board) (r : Line) (v : Node) := s.append r [] v

theorem below (p : s.on i) : i<s.nxt := Nat.lt_succ_of_le (s.bounded p)
@[simp] theorem append_raw (s r tail v) :
    (append s r tail v).raw=s.raw++r::tail := rfl
@[simp] theorem append_tip (s r tail v) : (append s r tail v).tip=s.nxt := rfl
theorem append_on (s r tail v i) :
    (append s r tail v).on i ↔ s.on i ∨ i=s.nxt := Iff.rfl
@[simp] theorem append_node (s r tail v) : (append s r tail v).node s.nxt=v := by
  simp [append,make]

theorem append_agrees (s r tail v) : Agrees s (append s r tail v) s.nxt := by
  have d : ∀ i, s.on i → i<s.nxt → (append s r tail v).node i=s.node i := by
    intro i m l;simp [append,make,m,Nat.ne_of_lt l]
  refine ⟨?_,d⟩
  intro i e
  refine ⟨fun j l h => lineInitial (List.prefix_append _ _) (Nat.le_of_lt_succ
    (Nat.lt_of_le_of_lt h e)) l,?_,fun _ n l => d _ n (Nat.lt_trans l e)⟩
  intro j l
  rw [append_on,or_iff_left (Nat.ne_of_lt (Nat.lt_of_le_of_lt l e))]

theorem append_line (s r tail v) : line (append s r tail v).raw s.nxt=r := by
  exact lineApp _ _ rfl 0

end Board

structure Tack (s t : Board) : Prop where
  sub : s.raw <+: t.raw
  earlier : Agrees s t s.nxt
  tip : t.tip=s.nxt
  on : ∀ i, t.on i → s.on i ∨ i=s.nxt
  edge : t.edge s.tip s.nxt

theorem tack (w : Stem s) (parent : r.father=s.tip) : Tack s (s.append r tail v) :=
  ⟨List.prefix_append _ _,append_agrees _ _ _ _,rfl,fun _ m => m,
    ⟨⟨.inl w.top,.inr rfl,below w.top⟩,by rw [Board.q,append_line];exact parent⟩⟩

namespace Tack
variable (p : Tack s t)
include p

theorem inOld (n : s.on i) : t.on i := (p.earlier.on (below n)).mpr n
theorem node (n : s.on i) : t.node i=s.node i := p.earlier.node _ n (below n)
theorem keep (e : s.edge i j) : t.edge i j :=
  (p.earlier.common _ (below e.right)).edge e (Nat.le_refl _)

theorem stem (w : Stem s) (f : Follows (s.node s.tip) (t.node s.nxt))
    (o : t.start s.nxt → t.slot s.nxt=0) : Stem t := by
  have max : ∀ {i}, t.on i → i≤s.nxt := by
    intro i m
    exact (p.on i m).elim (fun h => Nat.le_of_lt (below h)) Nat.le_of_eq
  have split : ∀ {i j}, t.edge i j → s.edge i j ∨ (i=s.tip ∧ j=s.nxt) := by
    intro i j e
    rcases p.on j e.right with h|rfl
    · exact .inl ((p.earlier.common _ (below h)).symm.edge e (Nat.le_refl _))
    · exact .inr ⟨e.qeq.symm.trans p.edge.qeq,rfl⟩
  refine ⟨p.inOld w.root,by rw [p.tip];exact p.edge.right,
    fun {i} n => by rw [p.tip];exact max n,?_,?_,?_,?_,?_⟩
  · intro i n l
    rcases p.on i n with m|rfl
    · rw [p.earlier.q l (below m)];exact p.keep (w.parent m l)
    · rw [p.edge.qeq];exact p.edge
  · intro i j x e m l
    have h := max e.right
    have a := (p.earlier.on (Nat.lt_of_lt_of_le l h)).mp m
    rcases split e with old|⟨rfl,_⟩
    · exact w.tight old a l
    exact w.max a
  · rw [p.earlier.slot w.root (below w.root)];exact w.first
  · intro i j e
    rcases split e with old|⟨rfl,rfl⟩
    · rw [p.node old.left,p.node old.right];exact w.follow old
    rw [p.node w.top];exact f
  · intro i m
    rcases p.on i m with h|rfl
    · unfold Board.start Board.slot;rw [p.node h];exact w.begins h
    exact o

theorem route (w : Route s) (f : Follows (s.node s.tip) (t.node s.nxt))
    (o : t.start s.nxt → t.slot s.nxt=0)
    (prev : s.hot s.tip →
       t.p s.nxt=s.rho s.tip ∧ t.slot s.nxt=0 ∧ Has (t.pos s.nxt) (s.J s.tip))
    (now : t.hot s.nxt → Hot t s.nxt) : Route t := by
  refine ⟨p.stem w.toStem f o,?_,?_⟩
  · intro i n z
    rcases p.on i n with h|rfl
    · have d := p.earlier
      have a := (w.link h ((d.hot h (below h)).mp z))
      have u := a.pLt
      have e := a.eLt
      have x := d.p (show 0<i by omega) (below h)
      have y := d.e (show 0<i by omega) (below h)
      have b := below h
      have c := a.fromSource
      constructor
      · rw [x,y];exact p.keep c
      · obtain ⟨j,m,l,g,q⟩ := a.opens
        exact ⟨j,p.inOld m,by rw [y];exact l,g,(d.start m (below m)).mpr q⟩
      · rw [y,d.slot c.right (below c.right)];exact a.boundary
      · exact mt (d.start h b).mp a.cont
      · rw [d.rho h b]
        obtain ⟨_,r⟩ := a.stack
        exact ⟨_,d.ray w r b⟩
      · rw [x,y,d.pos c.left (below c.left),d.pos c.right (below c.right),d.pos h b,d.J h b]
        exact a.pass
    exact now z
  · intro i j e z
    rcases p.on j e.right with h|rfl
    · have d := p.earlier
      have a := (d.common _ (below h)).symm.edge e (Nat.le_refl _)
      have l := below a.left
      rw [d.p (Nat.lt_of_le_of_lt (Nat.zero_le _) e.lt) (below h),d.rho a.left l,
        d.slot h (below h),d.pos h (below h),d.J a.left l]
      exact w.next a ((d.hot a.left l).mp z)
    have eq := e.qeq.symm.trans p.edge.qeq
    subst i
    have l := below w.top
    rw [p.earlier.rho w.top l,p.earlier.J w.top l]
    exact prev ((p.earlier.hot w.top l).mp z)

theorem covers (w : Live s) (refs : ∀ i, s.nxt≤i → i≤t.raw.length →
    ∀ x∈(line t.raw i).pts, x<s.nxt → s.on x) : Covers t := by
  intro i j x m lo bound hi a l
  rcases Nat.lt_or_ge j s.nxt with small|big
  · have n := (p.earlier.on (Nat.lt_of_le_of_lt bound small)).mp m
    rw [p.earlier.commonAt small |>.raw j lo (Nat.le_refl _)] at a
    exact p.inOld (w.covers n lo bound (Nat.le_of_lt_succ small) a l)
  · have u : i≤s.nxt :=
      (p.on i m).elim (fun h => Nat.le_of_lt (below h)) Nat.le_of_eq
    exact p.inOld (refs _ big hi _ a (by omega))

end Tack
end
end IBLP.WF030

/-! ## Receive -/
/-! Restricting a query to the prefix. When the new row is itself the
    cut, the supplied state takes the place of the earlier reply. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t u v : Board} {k : Block} {a b : Rank} {i j : Nat}

namespace Tack
variable (p : Tack s t) (w : Route s) (q : Ask t a u k)
include p q

theorem gate (l : k.P<s.nxt) : k.Gate s := by
  apply q.gate.clone (p.sub.trans q.gate.sub)
  · intro i m; exact (p.earlier.on (Nat.lt_of_le_of_lt m l)).symm
  · exact fun _ n => q.gate.domain _ (p.inOld n)
  · exact fun _ _ n => (p.earlier.start n (below n)).mpr
  · exact fun _ _ n => (p.earlier.hot n (below n)).mpr

include w in
theorem low : k.LowSide s u := by
  have d := p.earlier
  constructor
  · intro i n l
    have z := q.supply.point i (p.inOld n) l
    exact ⟨z.on,z.pos.trans (d.pos n (below n)),z.slot.trans (d.slot n (below n)),
      z.start.trans (d.start n (below n))⟩
  · intro i n l b
    have z := q.supply.leg i (p.inOld n) l b
    have eq : k.part t u i=k.part s u i := by rw [part,mid,d.q l (below n)];rfl
    constructor
    · intro a
      rw [←eq];exact z.first ((d.slot n (below n)).trans a)
    · intro a
      have v := z.cont (mt (d.start n (below n)).mp a)
      rwa [d.q l (below n)] at v
    · rw [←eq];exact z.fixed
  · intro i n l h
    have z := q.supply.relay i (p.inOld n) l ((d.hot n (below n)).mpr h)
    have ep := Nat.lt_of_le_of_lt (Nat.zero_le _) (w.link n h).pLt
    rw [Rejoin,d.rho n (below n),d.J n (below n),d.e ep (below n)] at z
    exact z

include w in
theorem query (l : k.P<s.nxt) : Ask s a u k := by
  have h := p.gate q l
  have e := w.parent h.cut h.pos
  have d := p.earlier
  refine ⟨h,q.rank.trans (congrArg Node.rank (d.node _ h.cut l)),
    ⟨p.low w q,q.supply.raw,q.supply.endAt.trans (congrArg _ (d.q h.pos l)),?_,?_⟩⟩
  · rw [q.supply.pending,d.q h.pos l,d.hot e.left (below e.left)]
  · intro m
    rw [q.supply.dest m,d.q h.pos l,d.rho e.left (below e.left)]

end Tack

namespace Block

structure Receipt (s : Board) (k : Block) (t : Board) : Prop extends SetUp k where
  src : Live s
  out : Live t
  sub : s.raw <+: k.X.dropLast
  domain : ∀ i, s.on i → CanSend k.C i
  cap : k.P ≤ s.nxt
  hotBelow : ∀ {i}, s.on i → s.hot i → i<k.P → s.e i<k.A ∧ s.rho i<k.A
  old : k.P<s.nxt → Reply s k t
  root : k.P=s.nxt → LowSide k s t ∧ t.raw=k.Q ∧ t.tip=k.φ s.tip ∧
    (t.hot t.tip ↔ s.hot s.tip) ∧ (t.hot t.tip → t.rho t.tip=s.rho s.tip)

theorem Ask.receive (q : Ask t a u k) (gu : Gamma a u) (p : Tack s t)
    (w : Live t) (g : Gamma (t.rank s.nxt) s) :
    ∃ v, Gamma (t.rank s.nxt) v ∧ k.Receipt s v := by
  have l := w.max q.gate.cut
  rw [p.tip] at l
  have small : ∀ {i}, s.on i → s.hot i → i<k.P → s.e i<k.A ∧ s.rho i<k.A := by
    intro i m z h
    have d := q.gate.hotBelow w.toRoute (p.inOld m) ((p.earlier.hot m (below m)).mpr z) h
    have lt := (g.live.link m z).pLt
    rwa [p.earlier.e (by omega) (below m),p.earlier.rho m (below m)] at d
  have dom := fun i (m : s.on i) => q.gate.domain i (p.inOld m)
  rcases Nat.eq_or_lt_of_le l with eq|lt
  · have e : t.q k.P=s.tip := by rw [eq,p.edge.qeq]
    rw [q.rank,eq] at gu
    refine ⟨u,gu,⟨q.gate.toSetUp,g.live,gu.live,p.sub.trans q.gate.sub,dom,l,small,
       fun z => (Nat.ne_of_lt z eq).elim,fun _ => ⟨p.low g.live.toRoute q,q.supply.raw,
         q.supply.endAt.trans (congrArg _ e),?_,?_⟩⟩⟩
    · rw [q.supply.pending,e,p.earlier.hot g.live.top (below g.live.top)]
    · intro z
      rw [q.supply.dest z,e,p.earlier.rho g.live.top (below g.live.top)]
  obtain ⟨v,h,r⟩ := g.reply (p.query g.live.toRoute q lt) gu
  exact ⟨v,r,⟨q.gate.toSetUp,g.live,r.live,p.sub.trans q.gate.sub,dom,l,small,fun _ => h,
    fun e => (Nat.ne_of_lt lt e).elim⟩⟩

end Block
end IBLP.WF030

/-! ## Receipt -/
/-! Geometry shared by the root and non-root cases of a reply. -/
namespace IBLP.WF030.Block.Receipt
open Board Pos
variable {s t : Board} {k : Block} {i j x y : Nat} {g : Graph}
variable (p : Receipt s k t)
include p

theorem raw : t.raw=k.front s.nxt := by
  rcases Nat.eq_or_lt_of_le p.cap with e|e
  · rw [←e,p.before];exact (p.root e).2.1
  · exact (p.old e).raw

theorem endLine : t.nxt=k.φ s.nxt := by
  rw [nxt,p.raw,p.frontLength p.cap]

theorem hits : k.Hits s.raw.length := by
  rcases Nat.eq_or_lt_of_le p.cap with e|e
  · intro i a b
    unfold nxt at e
    omega
  exact (p.old e).hits

theorem prior : k.PriorPivots (k.atRaw s.nxt) := by
  have l := p.sub.length_le
  have z := p.ne
  rw [List.length_dropLast] at l
  exact p.hits.pre p.toSetUp p.cap (by omega)

theorem strict (m : s.on i) (n : s.on j) (l : i<j) : k.φ i<k.φ j :=
  p.toSetUp.strict (p.domain i m) (p.domain j n) l

theorem lt (m : s.on i) : k.φ i < k.φ s.nxt :=
  p.toSetUp.strict (p.domain _ m)
    (fun _ q => (Nat.not_lt_of_ge p.cap q).elim) (below m)

theorem small : k.LowSide s t := by
  rcases Nat.eq_or_lt_of_le p.cap with e|e
  · exact (p.root e).1
  exact (p.old e).toLowSide

theorem icon (m : s.on i) : Icon s t i (k.φ i) := by
  rcases Nat.eq_or_lt_of_le p.cap with e|e
  · exact (p.root e).1.point _ m (e.symm ▸ below m)
  exact (p.old e).icon m

theorem move (m : s.on i) (l : 0<i) : k.Leg s t i := by
  rcases Nat.eq_or_lt_of_le p.cap with e|e
  · exact (p.root e).1.leg _ m l (e.symm ▸ below m)
  exact (p.old e).legAll m l

theorem arc (m : s.on i) (l : 0<i) :
    t.Arc (k.φ (s.q i)) (k.mid s t i) (k.φ i) :=
  let e := p.src.parent m l
  p.out.arc (p.icon e.left).on (p.icon m).on (p.strict e.left m e.lt)

theorem path (e : s.edge i j) : t.Arc (k.φ i) (k.mid s t j) (k.φ j) := by
  have r := p.arc e.right (Nat.lt_of_le_of_lt (Nat.zero_le _) e.lt)
  rwa [e.qeq] at r

theorem short (e : s.edge i j) (blue : s.slot j≠0) : k.mid s t j=[] := by
  have sub := p.path e
  have a := p.icon e.right
  have b := p.icon e.left
  obtain ⟨_,u,v⟩ := p.src.prev e.right blue
  rw [e.qeq] at u v
  have h := sub.head
  have l := sub.firstLe
  rcases Nat.eq_or_lt_of_le l with f|f
  · rw [f] at h
    exact sub.unique (.single h)
  have lt := p.out.rankEdge h
  have gt := p.out.rankLt h.right sub.right f
  have eq : t.pos (k.φ i)=t.pos (k.φ j) := b.pos.trans (u.trans a.pos.symm)
  have eq' : t.slot (k.φ j)=t.slot (k.φ i)+1 := by rw [a.slot,b.slot,v]
  change t.pos _ < t.pos _ ∨ t.pos _ = t.pos _ ∧ t.slot _ < t.slot _ at lt gt
  rw [←eq,eq'] at gt
  rcases lt with l|⟨l,a⟩ <;> rcases gt with r|⟨r,b⟩
  · exact (asymm l r).elim
  · rw [r] at l;exact (irrefl _ l).elim
  · rw [←l] at r;exact (irrefl _ r).elim
  · omega

theorem narrow (m : s.on i) (l : 0<i) (a : i<k.A) : k.mid s t i=[] := by
  have b : k.A ≤ k.P := p.ctrl.minimum
  have f := (p.move m l).fixed (by omega) (by omega)
  have u := p.arc m l
  have e := u.head
  change t.edge (k.φ _) (k.part s t i 1) at e
  rw [f] at e
  exact u.unique (.single (by rw [p.toSetUp.old i a];exact e))

theorem edge (e : s.edge i j) (a : k.mid s t j=[]) : t.edge (k.φ i) (k.φ j) := by
  have m := (p.path e).head
  rw [a] at m
  exact m

theorem shut (a : s.on x) (d : s.on y) (l : x≤y) (c : Block.shut s x y) :
    Block.shut t (k.φ x) (k.φ y) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    rcases Nat.eq_or_lt_of_le l with rfl|l
    · exact fun _ _ z q => (Nat.not_le_of_lt z q).elim
    have e := p.src.parent d (by omega)
    have q := ih _ e.lt e.left (p.src.tight e a l)
      (c.sub (Nat.le_refl _) (Nat.le_of_lt e.lt))
    exact q.join ((p.move d (by omega)).cont (c _ d l (Nat.le_refl _)))

theorem fixedRay (r : s.Ray y y i g) (l : y<k.A) : t.Ray y y (k.φ i) g := by
  rcases Nat.eq_or_lt_of_le p.cap with root|e
  · have side := (p.root root).1
    induction r with
    | @one b m h a c =>
      have z := side.relay b m (root.symm ▸ below m) h
      unfold Rejoin at z
      rw [c] at z
      exact z.relax a
    | @more b f m h a q ih =>
      have d := p.src.link m h
      have low : b<k.P := root.symm ▸ below m
      have z := side.relay _ m low h
      have u := (p.hotBelow m h low).1
      have e := p.edge d.fromSource
        (p.narrow d.fromSource.right (Nat.lt_of_le_of_lt (Nat.zero_le _) d.fromSource.lt) u)
      rw [p.toSetUp.old _ u] at e
      rw [←e.qeq] at ih
      exact ih.join (Ray.relax z a) p.out.toRoute
  exact (p.old e).fixedRay r l

theorem high (r : s.Ray y y i g) (l : k.A≤y) : k.P<s.nxt := by
  have m := below r.on
  apply Nat.lt_of_not_ge
  intro h
  have u := r.low
  have z := (p.hotBelow r.on r.active (by omega)).2
  omega
end IBLP.WF030.Block.Receipt

/-! ## ReceiptBack -/
/-! What can be read at the last mark and under subsequent extensions. -/
namespace IBLP.WF030.Block.Receipt
open Board Pos
variable {s t u v : Board} {k : Block} {i j : Nat} {g : Graph}
variable (p : Receipt s k t)
include p

theorem tipHot : t.hot t.tip ↔ s.hot s.tip := by
  rcases Nat.eq_or_lt_of_le p.cap with e|e
  · exact (p.root e).2.2.2.1
  exact (p.old e).tipHot

theorem tipRho (h : s.hot s.tip) : t.rho t.tip=k.φ (s.rho s.tip) := by
  rcases Nat.eq_or_lt_of_le p.cap with e|e
  · have z := (p.hotBelow p.src.top h (e.symm ▸ below p.src.top)).2
    rw [p.toSetUp.old _ z];exact (p.root e).2.2.2.2 (p.tipHot.mpr h)
  exact (p.old e).tipRho h

theorem tip : t.tip=k.φ s.tip+k.width s t s.tip := by
  rcases Nat.eq_or_lt_of_le p.cap with e|e
  · rw [(p.root e).2.2.1]
    by_cases h : s.hot s.tip
    · have a := (p.src.link p.src.top h).dest p.src.toRoute
      have z := (p.hotBelow p.src.top h (e.symm ▸ below p.src.top)).2
      rw [widthHot h,p.narrow a.1 a.2.1 z];rfl
    rw [widthCold h];rfl
  exact (p.old e).tip

theorem cold (h : ¬s.hot s.tip) : t.tip=k.φ s.tip := by rw [p.tip,widthCold h];rfl

theorem hot (h : s.hot s.tip) : t.tip=k.φ s.tip+(k.mid s t (s.rho s.tip)).length := by
  rw [p.tip,widthHot h]

theorem change (m : s.on i) (l : 0<i)
    (d : Agrees s u s.nxt) (e : Agrees t v t.nxt) :
    k.mid u v i=k.mid s t i := by
  have a := p.arc m l
  have b := p.lt m
  rw [←p.endLine] at b
  have a' := (e.common _ b).arc a (Nat.le_refl _)
  unfold Block.mid
  rw [d.q l (below m)]
  exact a'.calcInner

theorem size (m : s.on i) (d : Agrees s u s.nxt) (e : Agrees t v t.nxt) :
    k.width u v i=k.width s t i := by
  by_cases h : s.hot i
  · have u := (p.src.link m h).dest p.src.toRoute
    rw [widthHot h,widthHot ((d.hot m (below m)).mpr h),d.rho m (below m),
      p.change u.1 u.2.1 d e]
  · rw [widthCold h,widthCold (mt (d.hot m (below m)).mp h)]

theorem field (d : Agrees s u s.nxt) (e : Agrees t v t.nxt)
    (m : u.on i) (l : i<s.nxt) : k.Field u v i := by
  rcases Nat.eq_or_lt_of_le p.cap with eq|lt
  · have h : i<k.P := by omega
    have z := (d.on l).mp m
    have lt := p.lt z
    rw [←p.endLine] at lt
    have a := p.icon z
    have b := a.on
    refine ⟨⟨(e.on lt).mpr b,?_,?_,?_⟩,?_,?_,fun y => (by omega),
      fun y => (by omega),fun y => (by omega),fun y => (by omega)⟩
    · rw [e.pos b lt,d.pos z l,a.pos]
    · rw [e.slot b lt,d.slot z l,a.slot]
    · rw [e.start b lt,d.start z l,a.start]
    · intro lo
      have g := p.move z lo
      have x : k.part u v i=k.part s t i := by rw [part,p.change z lo d e,d.q lo l];rfl
      have y := p.arc z lo
      have r : k.part s t i 1 < t.nxt := Nat.lt_of_le_of_lt y.firstLe lt
      refine ⟨?_,?_,?_⟩
      · rw [x,d.slot z l,e.slot (show t.on (k.part s t i 1) from y.head.right) r]
        exact g.first
      · rw [d.start z l,d.q lo l]
        exact fun o => e.shut lt (g.cont o)
      · rw [x];exact g.fixed
    · intro _ hot
      have h' := (d.hot z l).mp hot
      have lo := Nat.lt_of_le_of_lt (Nat.zero_le _) (p.src.link z h').pLt
      rw [Rejoin,d.rho z l,d.e lo l,d.J z l]
      exact e.ray p.out.toRoute (p.small.relay i z h h') lt
  rw [p.endLine] at e
  exact Continues.field ⟨p.old lt,p.cap,d,e⟩ m l

end IBLP.WF030.Block.Receipt

/-! ## Reassemble -/
/-! Assembling a reply after appending a single marked family, possibly
    with an invisible suffix. -/
namespace IBLP.WF030.Block.Receipt
open Board Pos
variable {s t u v : Board} {k : Block} {i j : Nat}
variable (p : Receipt s k t)
include p

theorem lastShut : Block.shut t (k.φ s.tip) t.tip := by
  intro j m l h
  rcases Nat.eq_or_lt_of_le p.cap with e|e
  · rw [(p.root e).2.2.1] at h;omega
  by_cases z : s.hot s.tip
  · have r := p.old e
    rw [p.tip] at h
    have a := (r.pass _ p.src.top r.last z).new (j-k.φ s.tip) (by omega) (by omega)
    rw [Nat.add_sub_of_le (Nat.le_of_lt l)] at a
    exact a.1
  rw [p.cold z] at h
  omega

theorem startHot (h : k.φ s.tip<t.tip) : t.hot (k.φ s.tip) := by
  rcases Nat.eq_or_lt_of_le p.cap with e|e
  · rw [(p.root e).2.2.1] at h;omega
  have r := p.old e
  apply r.firstHot p.src.top r.last
  apply Classical.byContradiction
  intro z;rw [p.cold z] at h;omega

theorem leg (left : Tack s u) (right : Agrees t v t.nxt) (endAt : v.edge t.tip (k.φ s.nxt))
    (w : Live v) (ic : Icon u v s.nxt (k.φ s.nxt)) :
    k.Leg u v s.nxt := by
  have h := left.edge.qeq
  have q : k.φ s.tip≤t.tip := by rw [p.tip];omega
  have l := endAt.lt
  have n := (p.icon p.src.top).on
  have z := (right.on (below n)).mpr n
  refine ⟨?_,?_,fun a => (Nat.not_lt_of_ge p.cap a).elim⟩
  · intro a
    have e := w.arc z ic.on (by omega)
    have f := e.head
    rw [part,mid,h]
    rcases Nat.eq_or_lt_of_le q with root|lt
    · rw [root] at f ⊢
      rw [w.unique f endAt,ic.slot,a]
    exact (w.next f ((right.hot n (below n)).mpr (p.startHot lt))).2.1
  · intro d
    rw [h]
    exact (right.shut (below p.out.top) p.lastShut).join
      (Block.shut.single w.toStem endAt (mt ic.start.mp d))

theorem reassemble (left : Tack s u) (right : Agrees t v t.nxt)
    (head : v.edge t.tip (k.φ s.nxt)) (ic : Icon u v s.nxt (k.φ s.nxt))
    (wu : Live u) (wv : Live v) (gate : k.Gate u)
    (raw : v.raw=k.done u.raw.length) (hits : k.Hits u.raw.length)
    (endAt : v.tip=k.φ s.nxt+k.width u v s.nxt)
    (hot : u.hot s.nxt → k.RunHot u v s.nxt) (idle : ¬u.hot s.nxt → ¬v.hot (k.φ s.nxt)) :
    k.Reply u v := by
  refine ⟨Track.assemble wu gate raw hits (by rw [left.tip];exact endAt) ?_,wu,wv,gate⟩
  intro i m
  rcases left.on _ m with a|rfl
  · exact p.field left.earlier right m (below a)
  refine ⟨ic,fun _ => p.leg left right head wv ic,fun a => (Nat.not_lt_of_ge p.cap a).elim,
    ?_,?_,fun _ => hot,fun _ => idle⟩
  · intro h
    rw [head.qeq,left.edge.qeq];exact (p.root h.symm).2.2.1
  · intro _
    rw [head.qeq,left.edge.qeq,p.size p.src.top left.earlier right,p.tip]

theorem arrived (left : Tack s u) (right : Tack t v)
    (ic : Icon u v s.nxt t.nxt)
    (wu : Live u) (wv : Live v) (gate : k.Gate u)
    (raw : v.raw=k.done u.raw.length) (hits : k.Hits u.raw.length)
    (cold : ¬u.hot s.nxt) (newCold : ¬v.hot t.nxt) :
    k.Reply u v := by
  have q := right.edge
  rw [p.endLine] at ic q newCold
  exact p.reassemble left right.earlier q ic wu wv gate raw hits
    (by rw [right.tip,p.endLine,widthCold cold,Nat.add_zero]) (fun h => (cold h).elim) (fun _ => newCold)

end IBLP.WF030.Block.Receipt

/-! ## Silent -/
/-! Attaching any suffix which has just one new mark and no new
    pending child. The numerical suffix need not have length one. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t u v : Board} {r : Line} {l : Diagram} {a b : Rank} {n : Node} {k : Block}

structure Silent (s : Board) (r : Line) (l : Diagram) (n : Node) : Prop where
  base : Gamma n.rank s
  ready : Live (s.append r l n)
  parent : r.father=s.tip
  idle : ¬n.hot

namespace Silent
variable (d : Silent s r l n)
include d

theorem tack : Tack s (s.append r l n) := WF030.tack d.base.live.toStem d.parent

theorem inside (h : prior n.rank b) : InsideB b (s.append r l n) := by
  apply d.ready.toRoute.boundCold
  · rw [append_tip,Board.rank,append_node];exact h
  rw [append_tip,Board.hot,append_node];exact d.idle

theorem receive (q : Ask (s.append r l n) a u k) (g : Gamma a u) :
    ∃ t, Gamma n.rank t ∧ k.Receipt s t := by
  have z : (s.append r l n).rank s.nxt=n.rank := by rw [Board.rank,append_node]
  have x := q.receive g d.tack d.ready (by rw [z];exact d.base)
  rwa [z] at x

theorem win (P : Board → Line → Diagram → Prop)
    (safe : ∀ {s r l}, P s r l → Silent s r l n)
    (step : ∀ {s r l}, P s r l → ∀ {k : Block}, k.Gate (s.append r l n) →
      ∀ {t}, Gamma n.rank t → k.Receipt s t →
      ∃ r' l', P t r' l' ∧
        k.done (s.raw++r::l).length=t.raw++r'::l' ∧ k.Hits (s.raw++r::l).length)
    (z : P s r l) (h : prior n.rank b) : Gamma b (s.append r l n) := by
  let R := fun u : Board => ∃ s r l, P s r l ∧ u=s.append r l n
  apply Gamma.intro R _ _ (d.inside h) ⟨s,r,l,z,rfl⟩
  · rintro u ⟨s,r,l,p,rfl⟩;exact (safe p).ready
  · rintro u ⟨s,r,l,p,rfl⟩ a v k q g
    have b := safe p
    obtain ⟨t,w,e⟩ := b.receive q g
    obtain ⟨r',l',z,raw,hits⟩ := step p q.gate w e
    have c := safe z
    refine ⟨_,e.arrived b.tack c.tack ?_ b.ready c.ready q.gate raw.symm hits ?_ ?_,
      .inl ⟨t,r',l',z,rfl⟩⟩
    · refine ⟨c.tack.edge.right,?_,?_,?_⟩
      · rw [Board.pos,Board.pos,append_node,append_node]
      · rw [Board.slot,Board.slot,append_node,append_node]
      · rw [Board.start,Board.start,append_node,append_node]
    · rw [Board.hot,append_node];exact b.idle
    · rw [Board.hot,append_node];exact c.idle

end Silent

theorem singleLive (g : Live s) (a : Complete (s.raw++[r])) (w : Route (s.add r n))
    (q : r.father=s.tip) (refs : ∀ x∈r.pts, x<s.nxt → s.on x) :
    Live (s.add r n) := by
  refine ⟨⟨w,?_,a.sound⟩,a.indexed⟩
  apply (tack g.toStem q).covers g
  intro i lo hi
  have eq : i=s.nxt := Nat.le_antisymm (by simpa [nxt,add] using hi) lo
  rw [eq,append_line]
  exact refs

theorem silentBlue (g : Gamma n.rank s) (sh : Complete (s.raw++[r]))
    (parent : r.father=s.tip) (refs : ∀ x∈r.pts, x<s.nxt → s.on x)
    (follow : Follows (s.node s.tip) n) (start : n.start → n.slot=0)
    (cold : ¬s.hot s.tip) (idle : ¬n.hot) : Silent s r [] n := by
  refine ⟨g,singleLive g.live sh ?_ parent refs,parent,idle⟩
  apply (tack g.live.toStem parent).route g.live.toRoute
  · rw [append_node];exact follow
  · unfold Board.start Board.slot;rw [append_node];exact start
  · exact fun h => (cold h).elim
  · rw [Board.hot,append_node];exact fun h => (idle h).elim

namespace Block
theorem Gate.atFirst (h : k.Gate (s.append r l n)) :
    k.row s.nxt=r := (h.oldLine (Nat.zero_lt_succ _) ((s.append r l n).bounded
      (show (s.append r l n).on s.nxt from .inr rfl))).trans (append_line _ _ _ _)

theorem Gate.span (h : k.Gate (s.append r l n)) : (s.raw++r::l).length<k.X.length := h.length

theorem Gate.limit (h : k.Gate (s.append r l n)) : s.nxt<k.X.length :=
  Nat.lt_of_le_of_lt ((s.append r l n).bounded (show (s.append r l n).on s.nxt from .inr rfl)) h.length

end Block
end IBLP.WF030

/-! ## Plain -/
/-! Copying a row of period one. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t : Board} {r : Line} {l : Diagram} {b : Pos} {n : Node} {k : Block} {i j : Nat}

namespace Block

theorem SetUp.noMarks (p : k.SetUp) (a : k.P≤i) (z : i<k.X.length)
    (h : (k.row i).marks=[]) : (k.basic i).marks=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x m
  obtain ⟨y,d,_⟩ := p.source a z m
  rw [h] at d;contradiction

theorem SetUp.blank (p : k.SetUp) (a : k.P≤i) (z : i<k.X.length)
    (h : (k.row i).marks=[]) : k.full i=k.basic i := by
  change markCompletion _ _ (k.basic i)=_
  simp [markCompletion,p.noMarks a z h]

theorem padEq (k : Block) (i : Nat) : k.pad i=IBLP.gap (k.front i) (k.full i) := rfl
theorem groupEq (k : Block) (i : Nat) : k.group i=family (k.φ i) (k.full i) (k.pad i) := rfl
theorem groupNil (h : k.pad i=[]) : k.group i=[k.full i] := by rw [groupEq,h];rfl

theorem SetUp.emptyHit (p : k.SetUp) (a : k.P≤i) (pad : k.pad i=[])
    (gap : ∀ Y, k.front i <+: Y → Rows Y → (k.row i).period≠1 →
      inner Y (k.φ (k.row i).pivot) (k.φ (k.row i).center)=[])
    (pivot : (k.full i).pivot=k.φ (k.row i).pivot)
    (center : (k.full i).center=k.φ (k.row i).center) : k.Hit i := by
  have b := p.point a (Nat.zero_le _)
  rw [pad,nativeEmpty] at b
  constructor
  · intro Y pre rows
    rw [pad]
    split
    · rfl
    · exact (gap Y pre rows (by assumption)).symm
  · intro j h
    rw [pad,List.length_nil] at h
    rw [Nat.eq_zero_of_le_zero h,b]
    exact pivot
  · intro j h
    rw [pad,List.length_nil] at h
    rw [Nat.eq_zero_of_le_zero h,b,side,pad]
    exact center

theorem Receipt.plain (p : k.Receipt s t) (h : s.nxt<k.X.length)
    (v : k.row s.nxt=r) (per : r.period=1) (nil : r.marks=[]) :
    k.done (s.raw++[r]).length=t.raw++[⟨1,r.pts.map k.φ,[]⟩] ∧
    k.Hits (s.raw++[r]).length := by
  have a := p.cap
  have m := p.mapped a h
  have sh := p.rows _ (Nat.lt_of_lt_of_le p.pos a) (Nat.le_of_lt h)
  have marks : (k.row s.nxt).marks=[] := v.symm ▸ nil
  have small : (k.row s.nxt).period=1 := v.symm ▸ per
  have e := p.blank a h marks
  have z : k.pad s.nxt=[] := by rw [padEq,e];simp [IBLP.gap,m.per,small]
  have hit := p.emptyHit a z (fun _ _ _ f => (f small).elim)
    (by rw [e];exact m.pivot sh) (by rw [e];exact m.center sh)
  rw [List.length_append,List.length_singleton]
  change k.done s.nxt=_ ∧ _
  refine ⟨?_,p.hits.extend hit⟩
  rw [p.split a,groupNil z,e,p.raw,←v]
  exact congrArg (fun r => k.front s.nxt++[r]) (show k.basic s.nxt=_ from by
    rw [←(show (k.basic s.nxt).period=1 from m.per.trans small),←m.pts,←p.noMarks a h marks])

end Block

def blueNode (b : Pos) (i : Nat) : Node := ⟨b,i,False,none⟩
theorem blueNode.cold (b : Pos) (i) : ¬(blueNode b i).hot := fun h => h rfl

structure PairRow (b : Pos) (s : Board) : Prop where
  win : Gamma (b,1) s
  pos : s.pos s.tip=b
  slot : s.slot s.tip=0
  cold : ¬s.hot s.tip

namespace PairRow
variable (p : PairRow b s)
include p

theorem silent : Silent s (two s.tip s.nxt) [] (blueNode b 1) := by
  apply silentBlue (n:=blueNode b 1) (r:=two s.tip s.nxt) p.win (two.single p.win) rfl _ (.inr ⟨p.pos,by
    change 1=s.slot s.tip+1;rw [p.slot]⟩) (fun h => False.elim h) p.cold (blueNode.cold _ _)
  intro x m l
  rcases List.mem_cons.mp m with e|e
  · rw [e];exact p.win.live.top
  · exact (Nat.ne_of_lt l (List.mem_singleton.mp e)).elim

theorem receive (g : Gamma (b,1) t) (d : k.Receipt s t) : PairRow b t := by
  refine ⟨g,?_,?_,mt d.tipHot.mp p.cold⟩
  · rw [d.cold p.cold,(d.icon d.src.top).pos,p.pos]
  · rw [d.cold p.cold,(d.icon d.src.top).slot,p.slot]

theorem gamma {a : Rank} (bound : prior (b,1) a) :
    Gamma a (s.add (two s.tip s.nxt) (blueNode b 1)) := by
  apply p.silent.win (fun s r l => PairRow b s ∧ r=two s.tip s.nxt ∧ l=[]) _ _
    ⟨p,rfl,rfl⟩ bound
  · rintro s _ _ ⟨u,rfl,rfl⟩;exact u.silent
  rintro s _ _ ⟨u,rfl,rfl⟩ k h t g d
  have z := d.plain h.limit h.atFirst rfl rfl
  refine ⟨_,[],⟨u.receive g d,rfl,rfl⟩,?_,z.2⟩
  rw [z.1,d.cold u.cold,d.endLine];rfl

end PairRow
end IBLP.WF030

/-! ## Triple -/
/-! Three-point attachment. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t : Board} {r : Line} {a x : Nat} {b : Pos} {k : Block}

structure Triple (b : Pos) (s : Board) (a : Nat) : Prop where
  win : Gamma (b,2) s
  pos : s.pos s.tip=b
  slot : s.slot s.tip=1
  cold : ¬s.hot s.tip
  edge : s.edge a s.tip
  big : b=.k ∨ b=.top

namespace Triple
variable (p : Triple b s a)
include p

theorem silent : Silent s (three a s.tip s.nxt) [] (blueNode b 2) := by
  apply silentBlue (r:=three a s.tip s.nxt) (n:=blueNode b 2) p.win
    (three.single p.win p.edge p.slot p.pos p.cold p.big) rfl _
    (.inr ⟨p.pos,by change 2=s.slot s.tip+1;rw [p.slot]⟩)
    (fun h => False.elim h) p.cold (blueNode.cold _ _)
  intro x m l
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact p.edge.left
  · exact p.edge.right
  exact (Nat.lt_irrefl _ l).elim

theorem receive (g : Gamma (b,2) t) (d : k.Receipt s t) : Triple b t (k.φ a) := by
  have q := d.edge p.edge (d.short p.edge (by rw [p.slot];decide))
  refine ⟨g,?_,?_,mt d.tipHot.mp p.cold,?_,p.big⟩
  · rw [d.cold p.cold,(d.icon d.src.top).pos,p.pos]
  · rw [d.cold p.cold,(d.icon d.src.top).slot,p.slot]
  · rw [d.cold p.cold];exact q

theorem gamma {c : Rank} (bound : prior (b,2) c) :
    Gamma c (s.add (three a s.tip s.nxt) (blueNode b 2)) := by
  apply p.silent.win (fun s r l => ∃ a, Triple b s a ∧ r=three a s.tip s.nxt ∧ l=[]) _ _
    ⟨a,p,rfl,rfl⟩ bound
  · rintro s _ _ ⟨a,u,rfl,rfl⟩;exact u.silent
  rintro s _ _ ⟨a,u,rfl,rfl⟩ k h t g d
  have z := d.plain h.limit h.atFirst rfl rfl
  refine ⟨_,[],⟨_,u.receive g d,rfl,rfl⟩,?_,z.2⟩
  rw [z.1,d.cold u.cold,d.endLine];rfl

end Triple

namespace Board

def empty (b : Pos) (o : Prop) : Board :=
  {raw:=[],tip:=0,on:=fun i => i=0,node:=fun _ => ⟨b,0,o,none⟩,bounded:=fun h => Nat.le_of_eq h,
   off:=fun _ => rfl}

theorem empty.live (b : Pos) (o : Prop) : Live (empty b o) := by
  have inc : ∀ {i j}, (empty b o).edge i j → False := by
    intro i j e
    have x : i=0 := e.left
    have y : j=0 := e.right
    have := e.lt
    omega
  refine ⟨⟨⟨⟨rfl,rfl,fun h => Nat.le_of_eq h,?_,fun e => (inc e).elim,rfl,
    fun e => (inc e).elim,fun _ _ => rfl⟩,fun _ z => (z rfl).elim,fun e => (inc e).elim⟩,
    ?_,Sound.nil⟩,?_⟩
  · exact fun n h => (Nat.ne_of_gt h n).elim
  · intro i v x m l u h
    exact (Nat.not_le_of_lt l h).elim
  · intro i lo hi
    exact (Nat.not_le_of_lt lo hi).elim

theorem empty.gamma (b : Pos) (o : Prop) : Gamma (b,1) (empty b o) := by
  have l := empty.live b o
  apply Gamma.intro (b:=(b,1)) (· = empty b o) (fun _ h => h.symm ▸ l) _
    (l.toRoute.boundCold (b:=(b,1)) (.inr ⟨rfl,Nat.zero_lt_succ _⟩) (fun h => h rfl)) rfl
  rintro s rfl a u k q _
  exact (Nat.ne_of_gt q.gate.cutGt (show k.P=0 from q.gate.cut)).elim

end Board

def initial := Board.empty .k True
noncomputable def firstBoard := initial.add (two initial.tip initial.nxt) (blueNode .k 1)
noncomputable def secondBoard := firstBoard.add (three 0 firstBoard.tip firstBoard.nxt) (blueNode .k 2)
noncomputable def station := promote secondBoard .top False

theorem initial.first : PairRow .k initial :=
  ⟨Board.empty.gamma _ _,rfl,rfl,fun z => z rfl⟩

theorem firstBoard.triple : Triple .k firstBoard 0 := by
  have eq : firstBoard.node firstBoard.tip=blueNode .k 1 :=
    append_node _ _ _ _
  exact ⟨initial.first.gamma (.inr ⟨rfl,Nat.lt_succ_self _⟩),
    congrArg Node.pos eq,congrArg Node.slot eq,
    by rw [Board.hot,eq];exact blueNode.cold _ _,initial.first.silent.tack.edge,.inl rfl⟩

theorem secondBoard.gamma : Gamma (.k,3) secondBoard :=
  firstBoard.triple.gamma (.inr ⟨rfl,Nat.lt_succ_self _⟩)

theorem station.gamma : Gamma (.top,1) station := by
  have eq : secondBoard.node secondBoard.tip=blueNode .k 2 :=
    append_node _ _ _ _
  exact secondBoard.gamma.blue (by rw [Board.slot,eq];change 2≠0;decide)
    (by rw [Board.pos,eq];exact k_top)

end IBLP.WF030

/-! ## FamilyShape -/
/-! Genuine shape of every row of a native completion. -/
namespace IBLP.WF030
variable {r : Line} {T : List Nat} {i j n x y : Nat}

theorem sliceOrder (h : T.Pairwise (·<·)) (l : i<T.length) :
    ∀ z∈T.take i, z<T[i] := by
  have a := h.take (i:=i+1)
  rw [List.take_succ_eq_append_getElem l,List.pairwise_append] at a
  exact fun z m => a.2.2 z m _ (List.mem_singleton_self _)

theorem middleBounds (h : Shape r n) (b : 1<r.period) (p : InGap r T) (i : Nat) :
    (betweenPts r T i).length≤1 ∧ (betweenPts r T i).Pairwise (·<·) ∧
    ∀ z∈betweenPts r T i,
      r.pivot<z ∧ z<r.dst 0 ∧ ∀ x∈T.take i, x<z := by
  unfold betweenPts
  split
  · rename_i l
    have a := p.bounds T[i] (List.getElem_mem l)
    exact ⟨Nat.le_refl _,by simp,fun _ m => by
      rw [List.mem_singleton.mp m]
      exact ⟨a.1,Nat.lt_of_lt_of_le a.2 (h.rightKey b).2,sliceOrder p.sorted l⟩⟩
  rw [Line.stub]
  split
  · simp
  rename_i d
  have le := h.kind.resolve_left (by omega)
  have c : r.center<r.dst 0 := h.strictly (by omega) (by have := h.len;omega)
  exact ⟨Nat.le_refl _,by simp,fun _ m => by
    rw [List.mem_singleton.mp m]
    exact ⟨h.pivotCenter,c,fun _ a => (p.bounds _ (List.mem_of_mem_take a)).2⟩⟩

theorem familySorted (h : Shape r n) (b : 1<r.period) (p : InGap r T) (i : Nat) :
    (r.lefts++T.take i++betweenPts r T i++r.rights++follows n i).Pairwise (·<·) := by
  have u := (middleBounds h b p i).2
  have left : ∀ x∈r.lefts++T.take i++betweenPts r T i, x<r.dst 0 := by
    intro x mx
    simp only [List.mem_append] at mx
    rcases mx with (m|m)|m
    · exact Nat.lt_of_le_of_lt (h.leftLe m) (h.rightKey b).1
    · exact Nat.lt_of_lt_of_le (p.bounds _ (List.mem_of_mem_take m)).2 (h.rightKey b).2
    · exact (u.2 x m).2.1
  rw [List.pairwise_append,List.pairwise_append,List.pairwise_append,List.pairwise_append]
  refine ⟨⟨⟨⟨h.inc.take,p.sorted.take,?_⟩,u.1,?_⟩,h.inc.drop,?_⟩,List.pairwise_lt_range' 1,?_⟩
  · intro x a y c
    exact Nat.lt_of_le_of_lt (h.leftLe a) (p.bounds _ (List.mem_of_mem_take c)).1
  · intro x a y c
    rcases List.mem_append.mp a with a|a
    · exact Nat.lt_of_le_of_lt (h.leftLe a) (u.2 _ c).1
    exact (u.2 _ c).2.2 _ a
  · exact fun x a y c => Nat.lt_of_lt_of_le (left x a) (h.rightGe c)
  · intro x a y c
    have e := List.mem_range'_1.mp c
    rcases List.mem_append.mp a with a|a
    · have x' := left x a
      have r' := h.bounded (h.dstMem h.posCount)
      omega
    have r' := h.bounded (List.mem_of_mem_drop a)
    omega

theorem familyShape (h : Shape r n) (b : 1<r.period) (u : 2≤r.count) (p : InGap r T) :
    FamilyData r n T := by
  refine ⟨h,b,u,p,?_⟩
  intro i l
  obtain ⟨a,c⟩ := p.parts h b l
  have m := (middleBounds h b p i).1
  have len : (native n r T i).pts.length=(native n r T i).period+(r.count+i) := by
    rw [c,a]
    simp only [List.length_append,List.length_take,List.length_range',follows,
      h.leftLen,h.rightLen,Nat.min_eq_left l];omega
  refine ⟨by rw [c];exact familySorted h b p i,?_,by omega,by omega,?_⟩
  · rw [c]
    cases i with
    | zero => simp [follows,List.getLast?_append,h.rightLast]
    | succ i =>
      rw [follows,List.range'_1_concat,←List.append_assoc]
      simp [Nat.add_comm,Nat.add_left_comm]
  · unfold Line.count;omega

end IBLP.WF030

/-! ## FamilySites -/
/-! Native row columns and their pivots and centers. -/
namespace IBLP
open WF030
variable {r : Line} {T : List Nat} {i j n x y : Nat}

theorem nativeMarks (r : Line) (n : Nat) (l : i≤T.length) :
    (native n r T i).marks=r.marks++List.range' n i := by
  by_cases e : T=[]
  · subst T
    rw [show i=0 by simpa using l,nativeEmpty,List.range'_zero,List.append_nil]
  rw [nativeAt e l];rfl

namespace FamilyData
variable (h : IBLP.FamilyData r n T)
include h

theorem largeOut (l : i≤T.length) : 1<(native n r T i).period := by
  rw [(h.parts l).1];have := h.size;omega

theorem shortBelow (l : i<T.length) : (native n r T i).count+1=(native n r T i).period := by
  rw [h.count (Nat.le_of_lt l),(h.gap.less h.sh h.large l).1]

theorem leftNew (l : i≤T.length) (a : j<i) :
    (native n r T i).atN (r.count+j)=T[j]'(by omega) := by
  have z := (h.rows _ l).leftAt (i:=r.count+j) (by rw [h.count l];omega)
  rw [h.lefts l,List.getElem?_append_right (by rw [h.sh.leftLen];omega),
    h.sh.leftLen,Nat.add_sub_cancel_left,List.getElem?_eq_getElem (by simp;omega),List.getElem_take] at z
  exact (Option.some.inj z).symm

theorem rightNew (l : i≤T.length) (a : j<i) :
    (native n r T i).dst (r.count+j)=n+1+j := by
  have z := (h.rows _ l).rightAt (i:=r.count+j) (by rw [h.count l];omega)
  rw [h.rights l,List.getElem?_append_right (by rw [h.sh.rightLen];omega),
    h.sh.rightLen,Nat.add_sub_cancel_left,follows,List.getElem?_eq_getElem (by simp;omega),
    List.getElem_range',Nat.one_mul] at z
  exact (Option.some.inj z).symm

theorem pivotAt (l : i≤T.length) :
    (native n r T i).pivot=pathAt r.pivot T r.center i := by
  cases i with
  | zero => exact h.pivot
  | succ i =>
    rw [pathSucc (by omega),Line.pivot,h.count l,show r.count+(i+1)-1=r.count+i by omega,
        h.leftNew l (Nat.lt_succ_self _)]

theorem centerAt (l : i≤T.length) :
    (native n r T i).center=pathAt r.pivot T r.center (i+1) := by
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · rw [pathEnd];exact h.topCenter
  rw [pathSucc l,Line.center,Line.atN,h.count (Nat.le_of_lt l),
    (h.gap.less h.sh h.large l).2,List.append_assoc (r.lefts++T.take i),
    List.append_assoc (r.lefts++T.take i),
    splitAtList (show (r.lefts++T.take i).length=r.count+i by
      rw [List.length_append,h.sh.leftLen,List.length_take,Nat.min_eq_left (Nat.le_of_lt l)])]
  rfl

theorem minAt (l : i≤T.length) : (native n r T i).minPt=r.minPt :=
  h.leftPoint l h.sh.posCount

theorem headAt (l : i≤T.length) : (native n r T i).dst 0=r.dst 0 :=
  h.rightPoint l h.sh.posCount

theorem sourceAt (l : i+1≤T.length) (m : j<r.count+i) :
    (native n r T (i+1)).atN j=(native n r T i).atN j := by
  rcases Nat.lt_or_ge j r.count with a|a
  · rw [h.leftPoint l a,h.leftPoint (by omega) a]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [h.leftNew l (by omega),h.leftNew (by omega) (by omega)]

theorem pairedAt (l : i+1≤T.length) (m : j<r.count+i) :
    (native n r T (i+1)).dst j=(native n r T i).dst j := by
  rcases Nat.lt_or_ge j r.count with a|a
  · rw [h.rightPoint l a,h.rightPoint (by omega) a]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [h.rightNew l (by omega),h.rightNew (by omega) (by omega)]

end FamilyData

theorem extendInner {X Y : Diagram} (sub : X <+: Y) (h : Rows X) (l : y≤X.length) :
    inner Y x y=inner X x y := by
  have eq : ∀ i y, (0<i → 0<y) → y≤X.length → inside Y x i y=inside X x i y := by
    intro i
    induction i with
    | zero => intros; rfl
    | succ i ih =>
      intro y le a
      have pos := le (Nat.zero_lt_succ _)
      rw [inside,inside,lineInitial sub a pos]
      split
      · rfl
      · rename_i e
        rw [ih _ (by omega) (Nat.le_trans (Nat.le_of_lt (h _ pos a).left) a)]
  exact congrArg List.reverse (eq _ _ id l)
end IBLP

/-! ## BandProof -/
/-! Compute the exact multiset, including multiplicities. Thus the
    enhanced row is sorted without assuming it is a valid descendant. -/
namespace IBLP.WF030
variable {r s : Line} {n i j x : Nat} {f g : Slots} {A : Nat → Nat}

theorem bandPerm (A : Nat → Nat) (g : Slots) (n : Nat) :
    (band A g n).Perm ((List.range n).map A++(List.range n).flatMap g) := by
  induction n with
  | zero => simp [band]
  | succ n ih =>
    rw [bandSucc,List.range_succ,List.map_append,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_singleton]
    have a := ih.append_right (A n :: g n)
    apply a.trans
    rw [←List.singleton_append,List.append_assoc,List.append_assoc]
    apply List.Perm.append_left
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁:=(List.range n).flatMap g) (l₂:=[A n])).append_right (g n)

theorem slotList (T : List Nat) (r : Line) (f : Slots) :
    T.flatMap (slots r f)=((T.map r.dst).filter (fun x => decide (x∈r.marks))).flatMap f := by
  induction T with
  | nil => simp
  | cons i T ih =>
    by_cases h : r.dst i∈r.marks <;> simp [List.flatMap_cons,ih,slots,h]

theorem stampPerm (h : Shape r n) (nd : r.marks.Nodup)
    (w : ∀ b∈r.marks, Interior r b) (f : Slots) :
    ((List.range r.count).flatMap (slots r f)).Perm (r.marks.flatMap f) := by
  rw [slotList,←h.rightEq]
  apply List.Perm.flatMap_right
  have d : r.rights.Nodup := h.inc.drop.imp (fun a => Nat.ne_of_lt a)
  apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ d) nd).mpr
  intro x
  simp only [List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun a => ⟨?_,a⟩⟩
  obtain ⟨i,l,u,e⟩ := w _ a
  rw [h.rightEq]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),e⟩

theorem slotsRight (r : Line) (f : Slots) :
    followers r.dst (slots r f) = slots r (rightRec f) := by
  funext i
  simp only [followers,slots]
  split <;> simp [rightRec]

theorem totalPerm (h : Shape r n) (b : 1<r.period) (nd : r.marks.Nodup)
    (w : ∀ b∈r.marks, Interior r b) (f : Slots) :
    (lhsBand r f++r.stub++rhsBand r f).Perm (unionPts r f) := by
  have left : (lhsBand r f).Perm (r.lefts++r.marks.flatMap f) := by
    apply (bandPerm ..).trans
    rw [h.leftEq];exact List.Perm.append_left _ (stampPerm h nd w f)
  have right : (rhsBand r f).Perm (r.rights++r.marks.flatMap (rightRec f)) := by
    apply (bandPerm ..).trans
    rw [h.rightEq,slotsRight];exact List.Perm.append_left _ (stampPerm h nd w _)
  apply ((left.append_right r.stub).append right).trans
  rw [unionPts,h.splitPoints b,←List.append_assoc _ r.rights]
  apply List.Perm.append_right
  simpa only [List.append_assoc] using (appendCommuted r.lefts (r.marks.flatMap f)
    (r.stub++r.rights))

theorem exactBands (d : Frozen r s f) (h : Shape r n) (large : 1<r.period)
    (sz : 2≤r.count) (nd : r.marks.Nodup) (w : ∀ b∈r.marks, Interior r b)
    (a : Bands r.atN (slots r f) r.count)
    (b : Bands r.dst (followers r.dst (slots r f)) r.count) :
    AlignedBands r s (slots r f) n := by
  have e := d.sorted _ (totalPerm h large nd w f).symm (joinBands h large a b)
  exact d.bands h large sz w (by rw [e];exact (joinBands h large a b).imp (fun p => Nat.ne_of_lt p)) a

theorem markPerm (X : Diagram) (book : Book) (r : Line) :
    (markCompletion X book r).marks.Perm (r.marks++r.marks.flatMap (rightRec (record X book r))) := by
  unfold markCompletion
  split
  · rename_i e
    simp [List.isEmpty_iff.mp e]
  exact List.mergeSort_perm _ _

theorem markNodup (d : Frozen r s f) (nd : s.pts.Nodup) (m : r.marks.Nodup)
    (w : r.marks ⊆ r.pts)
    (p : s.marks.Perm (r.marks++r.marks.flatMap (rightRec f))) : s.marks.Nodup := by
  have z := List.nodup_append.mp (d.pts.nodup nd)
  apply p.symm.nodup
  exact List.nodup_append.mpr ⟨m,z.2.1,fun a u => z.2.2 a (List.mem_append_left _ (w u))⟩
end IBLP.WF030

/-! ## Cells -/
/-! A cell is a pair of consecutive source points and the destination
    of the first one. It does not require a star. -/
namespace IBLP.WF030
variable {r z : Line} {n m x y b c a v i j : Nat} {f : Nat → Nat}

structure Complex (r : Line) (n : Nat) : Prop extends Shape r n where
  large : 1<r.period
  size : 2≤r.count

def Cell (r : Line) (x y b : Nat) :=
  ∃ i, i+1<r.count ∧ r.atN i=x ∧ r.atN (i+1)=y ∧ r.dst i=b

namespace Cell

theorem atIndex (l : i+1<r.count) : Cell r (r.atN i) (r.atN (i+1)) (r.dst i) :=
  ⟨i,l,rfl,rfl,rfl⟩

theorem mark (h : Shape r n) (m : Interior r b) : Cell r (r.paired b) (r.afterPaired b) b := by
  obtain ⟨i,_,l,rfl⟩ := m
  rw [h.pairedAt (by omega),h.nextAt (by omega)]
  exact atIndex l

variable (p : Cell r x y b) (h : Shape r n)
include p h

theorem left : x∈r.lefts := by
  obtain ⟨i,l,rfl,_⟩ := p
  rw [h.leftEq]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩

theorem right : b∈r.rights := by
  obtain ⟨i,l,_,_,rfl⟩ := p
  rw [h.rightEq]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩

theorem old : b<n := by
  obtain ⟨_,l,_,_,rfl⟩ := p
  exact h.dstOld l

theorem atLeast : r.minPt≤x := by
  obtain ⟨i,l,rfl,_⟩ := p
  exact h.mono (Nat.zero_le _) (by have := h.within;omega)

theorem headLe : r.dst 0≤b := h.rightGe (p.right h)

theorem lt : x<y := by
  obtain ⟨i,l,rfl,rfl,_⟩ := p
  exact h.strictly (Nat.lt_succ_self _) (by have := h.within;omega)

theorem le : y≤r.pivot := by
  obtain ⟨i,l,_,rfl,_⟩ := p
  exact h.mono (by omega) (by have := h.within;omega)

theorem below : x<r.pivot := Nat.lt_of_lt_of_le (p.lt h) (p.le h)

theorem paired : r.paired b=x := by
  obtain ⟨i,l,rfl,_,rfl⟩ := p
  exact h.pairedAt (by omega)
theorem after : r.afterPaired b=y := by
  obtain ⟨i,l,_,rfl,rfl⟩ := p
  exact h.nextAt (by omega)

theorem mate : r.ap n x=b := by
  have u := p.atLeast h
  have w := p.below h
  obtain ⟨i,l,rfl,_,rfl⟩ := p
  rw [Line.ap,if_neg (by omega),if_neg (by omega),h.indexAt (by have := h.within;omega),
    Nat.add_comm];rfl

theorem unique (q : Cell r x a c) : y=a ∧ b=c := by
  have z := (p.mate h).symm.trans (q.mate h)
  subst c
  exact ⟨(p.after h).symm.trans (q.after h),rfl⟩

omit h in
theorem interior (l : r.dst 0<b) : Interior r b := by
  obtain ⟨i,hi,_,_,rfl⟩ := p
  exact ⟨i,Nat.pos_of_ne_zero (by rintro rfl;omega),hi,rfl⟩

theorem mapped (d : Mapped f r z) : Cell z (f x) (f y) (f b) := by
  obtain ⟨i,l,rfl,rfl,rfl⟩ := p
  have u := h.sum
  refine ⟨i,by rw [d.count];exact l,d.val (by omega),d.val (by omega),?_⟩
  rw [Line.dst,d.per,d.val (by omega)];rfl
end Cell

namespace Complex
variable (h : Complex r n)
include h
theorem start : Cell r r.minPt (r.atN 1) (r.dst 0) := Cell.atIndex h.size
theorem stop : Cell r (r.atN (r.count-2)) r.pivot r.father := by
  have l := h.size
  exact ⟨_,by omega,rfl,by rw [Line.pivot,show r.count-2+1=r.count-1 by omega],
    h.dstFather l⟩

theorem leftExists (a : x∈r.lefts) (b : x<r.pivot) : ∃ y z, Cell r x y z := by
  rw [h.leftEq] at a
  obtain ⟨i,u,rfl⟩ := List.mem_map.mp a
  have pos := List.mem_range.mp u
  have l : i+1<r.count := by
    have z : i≠r.count-1 := by rintro rfl;exact Nat.lt_irrefl _ b
    omega
  exact ⟨_,_,Cell.atIndex l⟩

theorem lt : r.minPt<r.pivot := h.start.below h.toShape
theorem pivPos : 0<r.pivot := Nat.lt_of_le_of_lt (Nat.zero_le _) h.lt
theorem centerLt : r.center<n :=
  h.beforeEnd (by have := h.sum;have := h.large;omega)

theorem spanMid : r.count=r.period ∨ r.count+1=r.period :=
  h.kind.resolve_left (by have := h.large;omega)

theorem pivotHead : r.pivot<r.dst 0 := (h.rightKey h.large).1
theorem centerLe : r.center≤r.dst 0 := (h.rightKey h.large).2
omit h in
theorem headEq (u : r.count=r.period) : r.dst 0=r.center := by
  rw [Line.dst,Line.center,u,Nat.add_zero]
theorem centerHead (u : r.count+1=r.period) : r.center<r.dst 0 :=
  h.strictly (by omega) (by have := h.len;omega)
theorem mapped (d : Mapped f r z) (e : Shape z m) : Complex z m :=
  ⟨e,by rw [d.per];exact h.large,by rw [d.count];exact h.size⟩
end Complex

end IBLP.WF030

/-! ## BandCell -/
/-! Old and inserted cells in an aligned pair of bands. -/
namespace IBLP
open WF030
variable {A : Nat → Nat} {g : Slots} {i j n m x y b : Nat} {r z : Line}

theorem bandPrefix (A : Nat → Nat) (g : Slots) (l : i≤n) :
    band A g i <+: band A g n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  simp only [band,List.range_add,List.flatMap_append]
  exact List.prefix_append _ _

theorem bandEntry (A : Nat → Nat) (g : Slots) (l : i<n) (a : j≤(g i).length) :
    (band A g n)[(band A g i).length+j]?=some (pathAt (A i) (g i) (A (i+1)) j) := by
  obtain ⟨d,e⟩ := bandPrefix A g (show i+1≤n from l)
  rw [←e,bandSucc,List.getElem?_append_left (by simp;omega),
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,pathAt,
    List.getElem?_eq_getElem (by simp;omega),Option.getD_some]

theorem bandNext (A : Nat → Nat) (g : Slots) (l : i+1<n) (a : j≤(g i).length) :
    (band A g n)[(band A g i).length+j+1]?=some (pathAt (A i) (g i) (A (i+1)) (j+1)) := by
  rcases Nat.eq_or_lt_of_le a with rfl|d
  · rw [pathEnd,show (band A g i).length+(g i).length+1=(band A g (i+1)).length+0
      by rw [bandSucc,List.length_append,List.length_cons];omega]
    exact bandEntry _ _ l (Nat.zero_le _)
  rw [Nat.add_assoc]
  exact bandEntry _ _ (Nat.lt_of_succ_lt l) d

theorem bandIndex (A : Nat → Nat) (g : Slots) (l : i+1<n) (a : j≤(g i).length) :
    (band A g i).length+j+1 < (band A g n).length := by
  have u := (bandPrefix A g (show i+1+1≤n from l)).length_le
  rw [bandSucc,bandSucc,List.length_append,List.length_cons,List.length_append,List.length_cons] at u
  omega

namespace AlignedBands
variable (h : AlignedBands r z g n)
include h

theorem grow : Complex z n := ⟨h.sh,h.largeOut,Nat.le_trans h.size h.count⟩

theorem col (l : i+1<r.count) (a : j≤(g i).length) :
    Cell z (pathAt (r.atN i) (g i) (r.atN (i+1)) j)
      (pathAt (r.atN i) (g i) (r.atN (i+1)) (j+1)) (r.dst i+j) := by
  let u := (band r.atN g i).length+j
  have e : u+1<z.count := by rw [←h.sh.leftLen,h.left];exact bandIndex _ _ l a
  have b : u<z.count := by omega
  refine ⟨u,e,?_,?_,?_⟩
  · have f := h.sh.leftAt b
    rw [h.left,bandEntry _ _ (Nat.lt_of_succ_lt l) a] at f
    exact (Option.some.inj f).symm
  · have f := h.sh.leftAt e
    rw [h.left,bandNext _ _ l a] at f
    exact (Option.some.inj f).symm
  · have f := h.sh.rightAt b
    have len := bandEqual r.atN r.dst g i
    have le : j≤(followers r.dst g i).length := by simp [followers,a]
    unfold u at f ⊢
    rw [len]
    rw [h.right,len,bandEntry _ _ (Nat.lt_of_succ_lt l) le,followers,pathRange a] at f
    exact (Option.some.inj f).symm

theorem index (p : Cell z x y b) :
    ∃ i, i+1<r.count ∧ ∃ j, j≤(g i).length ∧
      pathAt (r.atN i) (g i) (r.atN (i+1)) j=x ∧
      pathAt (r.atN i) (g i) (r.atN (i+1)) (j+1)=y ∧ r.dst i+j=b := by
  have l := p.left h.sh
  rw [h.left] at l
  obtain ⟨i,a,u⟩ := bandMem.mp l
  have le : i+1<r.count := by
    by_cases eq : i=r.count-1
    · subst i
      rw [h.source.lastEmpty h.old.posCount] at u
      have v := p.below h.sh
      rw [h.pivot,u.resolve_right (by simp)] at v
      exact (Nat.lt_irrefl _ v).elim
    omega
  obtain ⟨j,hi,hx⟩ : ∃ j, j≤(g i).length ∧ pathAt (r.atN i) (g i) (r.atN (i+1)) j=x := by
    rcases u with e|e
    · exact ⟨0,Nat.zero_le _,e.symm⟩
    obtain ⟨j,c,v⟩ := List.getElem_of_mem e
    exact ⟨j+1,c,by rw [pathSucc c,v]⟩
  have z := h.col le hi
  rw [hx] at z
  exact ⟨_,le,j,hi,hx,z.unique h.sh p⟩

end AlignedBands

end IBLP

/-! ## InScan -/
/-! A complex row entering the scan. We distinguish original stars,
    surviving stars and inserted stars. -/
namespace IBLP.WF030.Block
open Board
variable {r : Line} {k : Block} {n i j x y b c : Nat}

structure InScan (k : Block) (n : Nat) (r : Line) : Prop extends SetUp k where
  lo : k.P≤n
  hi : n<k.X.length
  row : k.row n=r
  shape : Complex r n

abbrev readStar (k : Block) (n : Nat) := reads k.X (k.atRaw n)
abbrev strips (k : Block) (n : Nat) := slots (k.basic n) (k.readStar n)
def retains (k : Block) (n b : Nat) := k.φ b∈(k.basic n).marks
def fill (k : Block) (n b : Nat) := if k.φ b ∈ (k.basic n).marks then k.recAt n b else []

namespace InScan
variable (p : k.InScan n r)
include p

theorem map : Mapped k.φ r (k.basic n) := p.row ▸ p.mapped p.lo p.hi
theorem base : Complex (k.basic n) (k.φ n) := p.shape.mapped p.map (p.raisedShape p.lo)
theorem domRow (a : x∈r.pts) : CanSend k.C x :=
  p.dom p.lo (Nat.le_of_lt p.hi) (by change _∈(k.row n).pts;rw [p.row];exact a)
theorem tight (a : x∈r.pts) (u : y∈r.pts) (l : x<y) : k.φ x<k.φ y :=
  p.strict (p.domRow a) (p.domRow u) l
theorem inj (a : x∈r.pts) (u : y∈r.pts) (e : k.φ x=k.φ y) : x=y := by
  rcases Nat.lt_trichotomy x y with l|l|l
  · exact (Nat.ne_of_lt (p.tight a u l) e).elim
  · exact l
  · exact (Nat.ne_of_gt (p.tight u a l) e).elim

theorem dst (l : i<r.count) : (k.basic n).dst i=k.φ (r.dst i) := by
  rw [Line.dst,p.map.per,p.map.val (by have := p.shape.sum;omega)];rfl

theorem left (l : i≤r.count) : (k.basic n).atN i=k.φ (r.atN i) :=
  p.map.val (Nat.lt_of_le_of_lt l p.shape.within)

theorem strip (l : i<r.count) : k.strips n i=k.fill n (r.dst i) := by
  rw [strips,slots,p.dst l];rfl

theorem window (a : b∈r.marks) : Interior r b := by
  have u := (p.ink _ p.lo (Nat.le_of_lt p.hi)).window b
  change b∈(k.row n).marks → Interior (k.row n) b at u
  rw [p.row] at u;exact u a

theorem origin (a : x∈(k.basic n).marks) :
    ∃ b, b∈r.marks ∧ k.kept n b ∧ k.φ b=x := by
  have v := p.source p.lo p.hi a
  rwa [p.row] at v

theorem oldMark (m : b∈r.pts) (a : k.retains n b) : b∈r.marks ∧ k.kept n b := by
  obtain ⟨c,u,h,e⟩ := p.origin a
  have eq := p.inj ((p.window u).data p.shape.toShape).1 m e
  subst c
  exact ⟨u,h⟩

theorem shiftedWindow (x) (m : x∈(k.basic n).marks) : Interior (k.basic n) x := by
  obtain ⟨b,a,_,rfl⟩ := p.origin m
  exact (p.map.star p.shape.toShape p.base.toShape (p.window a)).1

theorem distinct : (k.basic n).marks.Nodup := by
  have d := p.bounds p.lo (Nat.le_of_lt p.hi) (k.m+1)
  have u := ((p.all _).ink _ d.1 d.2).distinct
  have l : (bareRow k.X (k.atRaw n)).marks.Nodup := by
    rw [p.bare (Nat.lt_of_lt_of_le p.ne (p.high p.lo)) (p.through p.lo p.hi (k.m+1))]
    exact u
  apply List.pairwise_map.mpr
  apply l.imp
  intro a b e
  rcases Nat.lt_or_gt_of_ne e with u|u
  · exact Nat.ne_of_lt (p.rising u)
  exact Nat.ne_of_gt (p.rising u)

theorem firstEmpty : k.fill n (r.dst 0)=[] := by
  rw [←p.strip p.shape.posCount]
  exact slotsEmpty p.base.toShape p.shiftedWindow

theorem finalEmpty : k.fill n (r.dst (r.count-1))=[] := by
  apply if_neg
  intro u
  have v := p.shape.posCount
  have a := p.oldMark (p.shape.dstMem (by omega : r.count-1<r.count)) u
  have lt := ((p.window a.1).data p.shape.toShape).2.1
  rw [p.shape.dstEnd] at lt
  exact Nat.lt_irrefl _ lt

theorem frozen : Frozen (k.basic n) (k.full n) (k.readStar n) :=
  freeze p.base.toShape _ _

omit p in
theorem perm : (k.full n).marks.Perm
    ((k.basic n).marks++(k.basic n).marks.flatMap (rightRec (k.readStar n))) :=
  markPerm _ _ _

end InScan
end IBLP.WF030.Block

/-! ## Filled -/
/-! Local bounds on each insertion imply exact aligned bands. -/
namespace IBLP.WF030.Block
variable {r : Line} {k : Block} {n i j x y b c : Nat}

structure WellFilled (k : Block) (n : Nat) (r : Line) : Prop extends InScan k n r where
  sorted : ∀ {x y b}, Cell r x y b → (k.fill n b).Pairwise (·<·)
  leftBox : ∀ {x y b}, Cell r x y b → ∀ z∈k.fill n b, k.φ x<z ∧ z<k.φ y
  rightBox : ∀ {x y b}, Cell r x y b → k.fill n b≠[] →
    k.P≤b ∧ (k.fill n b).length≤(k.pad b).length

namespace WellFilled
variable (p : k.WellFilled n r)
include p

theorem next (m : b<c) (a : b∈r.pts) (d : c∈r.pts) (u : Cell r x y b) :
    k.φ b+(k.fill n b).length<k.φ c := by
  by_cases h : k.fill n b=[]
  · rw [h,List.length_nil];exact p.tight a d m
  have z := p.rightBox u h
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left z.2 _) (p.disjoint z.1 m)

theorem sourceBands :
    Bands (k.basic n).atN (k.strips n) (k.basic n).count := by
  rw [p.map.count]
  refine ⟨fun i j u l => p.base.strictly u (by
    have a := p.base.within;rw [p.map.count] at a;omega),?_,?_⟩
  · intro i u
    rw [p.strip u]
    by_cases l : i+1<r.count
    · exact p.sorted (Cell.atIndex l)
    rw [show i=r.count-1 by omega,p.finalEmpty];simp
  · intro i u x m
    rw [p.strip u] at m
    by_cases l : i+1<r.count
    · rw [p.left (Nat.le_of_lt u),p.left (Nat.le_of_lt l)]
      have b := p.leftBox (Cell.atIndex l) _ m
      exact ⟨b.1,l,b.2⟩
    rw [show i=r.count-1 by omega,p.finalEmpty] at m
    contradiction

theorem targetBands :
    Bands (k.basic n).dst (followers (k.basic n).dst (k.strips n)) (k.basic n).count := by
  rw [p.map.count]
  refine ⟨fun _ _ a l => p.base.dstStrict a (by rw [p.map.count];exact l),
    fun _ _ => List.pairwise_lt_range' 1,?_⟩
  intro i u x m
  rw [followers,List.mem_range'_1,p.strip u,p.dst u] at m
  by_cases l : i+1<r.count
  · rw [p.dst u,p.dst l]
    have z := p.next (p.shape.dstStrict (j:=i+1) (Nat.lt_succ_self _) l)
      (p.shape.dstMem u) (p.shape.dstMem l) (Cell.atIndex l)
    exact ⟨by omega,l,by omega⟩
  rw [show i=r.count-1 by omega,p.finalEmpty,List.length_nil] at m
  omega

theorem aligned : AlignedBands (k.basic n) (k.full n) (k.strips n) (k.φ n) :=
  exactBands p.frozen p.base.toShape p.base.large p.base.size p.distinct p.shiftedWindow
    p.sourceBands p.targetBands

theorem marks : (k.full n).marks.Nodup :=
  markNodup p.frozen (p.aligned.sh.inc.imp (fun e => Nat.ne_of_lt e)) p.distinct
    (fun _ m => ((p.shiftedWindow _ m).data p.base.toShape).1) InScan.perm

theorem complex : Complex (k.full n) (k.φ n) := p.aligned.grow

theorem pivot : (k.full n).pivot=k.φ r.pivot :=
  p.aligned.pivot.trans (p.map.pivot p.shape.toShape)
theorem center : (k.full n).center=k.φ r.center :=
  p.aligned.center.trans (p.map.center p.shape.toShape)
theorem first : (k.full n).minPt=k.φ r.minPt :=
  p.aligned.minPt.trans (p.left (Nat.zero_le _))
theorem head : (k.full n).dst 0=k.φ (r.dst 0) :=
  p.aligned.head.trans (p.dst p.shape.posCount)

theorem shiftType : (k.full n).count=(k.full n).period ↔ r.count=r.period := by
  rw [p.aligned.same,p.map.per,p.map.count]
theorem short (a : r.count+1=r.period) : (k.full n).count+1=(k.full n).period :=
  p.complex.spanMid.resolve_left (fun h => by have := p.shiftType.mp h;omega)

theorem father : (k.full n).father=k.φ r.father+(k.fill n r.father).length := by
  rw [p.aligned.parent,AlignedBands.width,p.map.father p.shape.toShape,p.map.count,
    p.strip (by have := p.shape.size;omega),p.shape.dstFather p.shape.size]

theorem col (a : Cell r x y b) (l : j≤(k.fill n b).length) :
    Cell (k.full n) (pathAt (k.φ x) (k.fill n b) (k.φ y) j)
      (pathAt (k.φ x) (k.fill n b) (k.φ y) (j+1)) (k.φ b+j) := by
  obtain ⟨i,u,rfl,rfl,rfl⟩ := a
  have k0 : i+1<(k.basic n).count := by rw [p.map.count];exact u
  have h := p.aligned.col k0 (j:=j) (by rw [p.strip (by omega)];exact l)
  rwa [p.left (by omega),p.left (by omega),p.strip (by omega),p.dst (by omega)] at h

theorem decode {v w d} (a : Cell (k.full n) v w d) :
    ∃ x y b, Cell r x y b ∧ ∃ j, j≤(k.fill n b).length ∧
      pathAt (k.φ x) (k.fill n b) (k.φ y) j=v ∧
      pathAt (k.φ x) (k.fill n b) (k.φ y) (j+1)=w ∧ k.φ b+j=d := by
  obtain ⟨i,l,j,m,u,z,e⟩ := p.aligned.index a
  rw [p.map.count] at l
  have c := p.strip (i:=i) (by omega)
  rw [c] at m
  rw [c,p.left (by omega),p.left (by omega)] at u z
  rw [p.dst (by omega)] at e
  exact ⟨_,_,_,Cell.atIndex l,j,m,u,z,e⟩

end WellFilled
end IBLP.WF030.Block

/-! ## FullFamily -/
/-! Retained marks and the central gap of a row after compTo. -/
namespace IBLP.WF030
open Board Block
variable {r : Line} {k : Block} {n i j x y b c : Nat} {T : List Nat} {s t : Board}

namespace Block.WellFilled
variable (p : k.WellFilled n r)
include p
theorem marked {d : Nat} (m : d∈(k.full n).marks) :
    ∃ x y b, Cell r x y b ∧ r.dst 0<b ∧ k.retains n b ∧
      ∃ j, j≤(k.fill n b).length ∧ k.φ b+j=d := by
  obtain ⟨z,a,j,l,e⟩ : ∃ z, z∈(k.basic n).marks ∧ ∃ j,
      j≤(k.readStar n z).length ∧ z+j=d := by
    rcases List.mem_append.mp ((InScan.perm (k:=k) (n:=n)).subset m) with a|a
    · exact ⟨d,a,0,Nat.zero_le _,rfl⟩
    obtain ⟨z,h,b⟩ := List.mem_flatMap.mp a
    rw [rightRec,List.mem_range'_1] at b
    exact ⟨z,h,d-z,by omega,by omega⟩
  obtain ⟨b,mb,_,rfl⟩ := p.origin a
  have w := p.window mb
  have h : r.dst 0<b := (w.data p.shape.toShape).2.2.2.2.2.2.1
  exact ⟨_,_,b,Cell.mark p.shape.toShape w,h,a,j,by rw [fill,if_pos a];exact l,e⟩

omit p in
theorem keep (m : k.retains n b) (h : j≤(k.fill n b).length) :
    k.φ b+j∈(k.full n).marks := by
  apply (InScan.perm (k:=k) (n:=n)).symm.subset
  rcases Nat.eq_zero_or_pos j with rfl|z
  · exact List.mem_append_left _ m
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨_,m,?_⟩
  rw [rightRec,List.mem_range'_1]
  unfold retains at m
  rw [fill,if_pos m] at h
  change _ ≤ (k.readStar n (k.φ b)).length at h
  omega

theorem pad : k.pad n=inner (k.front n) (k.φ r.pivot) (k.φ r.center) := by
  have c := p.complex
  have h := c.sum
  have u := c.large
  have a := c.spanMid
  rw [padEq,IBLP.gap,if_neg (by omega),p.pivot,p.center];rfl

theorem align (a : Rows t.raw) (sub : t.raw <+: k.front n)
    (g : t.Arc (k.φ r.pivot) T (k.φ r.center)) :
    k.pad n=T := by
  rw [p.pad,extendInner sub a (t.bounded g.right),g.calcInner]

theorem family (a : Rows t.raw) (sub : t.raw <+: k.front n)
    (g : t.Arc (k.φ r.pivot) T (k.φ r.center)) :
    FamilyData (k.full n) (k.φ n) (k.pad n) := by
  apply familyShape p.complex.toShape p.complex.large p.complex.size
  rw [p.align a sub g]
  have l := List.pairwise_append.mp g.sorted
  refine ⟨(List.pairwise_cons.mp l.1).2,?_⟩
  intro y m
  rw [p.pivot,p.center]
  exact (g.inRange m).2

theorem hit (a : Rows t.raw) (sub : t.raw <+: k.front n)
    (g : t.Arc (k.φ r.pivot) T (k.φ r.center)) : k.Hit n := by
  have h := p.family a sub g
  constructor
  · intro Y ext _
    rw [p.row,if_neg (Nat.ne_of_gt p.shape.large),p.align a sub g,
      extendInner (sub.trans ext) a (t.bounded g.right),g.calcInner]
  · intro j l
    rw [p.point p.lo l,h.pivotAt l,p.pivot,p.center,side,p.row]
  · intro j l
    rw [p.point p.lo l,h.centerAt l,p.pivot,p.center,side,p.row]
end Block.WellFilled
end IBLP.WF030

/-! ## Working -/
/-! Work rows use the explicit consecutive cells of the input line.
    This format also describes the very last row of a staircase. -/
namespace IBLP.WF030
open Board Block Pos
variable {op : Request} {L : Slice op} {b : Pos} {s t : Board} {r : Line}
  {i j x y z v : Nat}

structure Twin (L : Slice op) (s : Board) (x z : Nat) : Prop where
  on : s.on z
  pos : s.pos z=L.back (s.pos x)
  slot : s.slot z=s.slot x
  start : s.start z ↔ s.start x

structure Work (L : Slice op) (b : Pos) (s : Board) (r : Line) : Prop where
  shape : Complex r s.nxt
  ink : Checked s.raw r
  edge : ∀ {x y z}, Cell r x y z → s.edge x y
  central : s.edge r.pivot r.center
  parent : r.father=s.tip
  zero : s.slot r.minPt=0
  shutL : shut s r.minPt r.pivot
  shutR : shut s (r.dst 0) s.tip
  bridge : ¬s.start r.minPt → shut s r.minPt (r.dst 0)
  dest : s.hot s.tip → s.rho s.tip=r.pivot
  ferry : Ferry L (s.pos r.minPt) (s.pos r.pivot) b
  twin : ∀ {x y z}, Cell r x y z → Twin L s x z
  red : ∀ {x y z}, Cell r x y z → s.slot y=0 →
    z∈r.marks ∧ s.Ray y y z (graphOf (s.pos y) L.back)

namespace Work
variable (d : Work L b s r)
include d

theorem first : s.on r.minPt := (d.edge d.shape.start).left
theorem pivot : s.on r.pivot := d.central.left
theorem head : s.on (r.dst 0) := (d.twin d.shape.start).on
theorem lead : s.start (r.dst 0) ↔ s.start r.minPt := (d.twin d.shape.start).start
theorem far : r.minPt<r.dst 0 := Nat.lt_trans d.shape.lt d.shape.pivotHead

theorem src (l : i<r.count) : s.on (r.atN i) := by
  rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt l) with e|e
  · rw [e];exact d.pivot
  exact (d.edge (Cell.atIndex (i:=i) (by omega))).left

theorem cell (w : Route s) (m : s.on x) (a : r.minPt≤x) (c : x<r.pivot) :
    ∃ y z, Cell r x y z := by
  have e : ∀ i, i<r.count → x<r.atN i → ∃ y z, Cell r x y z := by
    intro i
    induction i with
    | zero => intro _ l; exact (Nat.not_le_of_lt l a).elim
    | succ i ih =>
      intro l u
      have p := Cell.atIndex l
      rcases Nat.eq_or_lt_of_le (w.tight (d.edge p) m u) with eq|lt
      · exact ⟨_,_,eq.symm ▸ p⟩
      exact ih (by omega) lt
  exact e _ (by have := d.shape.size;omega : r.count-1<r.count) c

theorem refs (x : Nat) (m : x∈r.pts) (l : x<s.nxt) : s.on x := by
  rw [d.shape.splitPoints d.shape.large,d.shape.leftEq,d.shape.rightEq] at m
  simp only [List.mem_append,List.mem_map,List.mem_range] at m
  rcases m with (⟨i,h,rfl⟩|q)|⟨i,h,rfl⟩
  · exact d.src h
  · rw [(d.shape.partsOf d.shape.large q).1];exact d.central.right
  · have a : i+1<r.count := by
      by_cases e : i=r.count-1
      · rw [e,d.shape.dstEnd] at l;omega
      omega
    exact (d.twin (Cell.atIndex a)).on

theorem usable (w : Route s) : Duet L b s r := by
  have h := d.shape.toShape
  have first : mate s r r.minPt=r.dst 0 := d.shape.start.mate h
  have last : mate s r (s.q r.pivot)=s.tip := by
    rw [(d.edge d.shape.stop).qeq,←d.parent]
    exact d.shape.stop.mate h
  refine ⟨h,d.ink,d.pivot,d.first,d.shape.lt,d.zero,?_,d.shutL,
    by rw [first];exact Nat.le_of_lt d.far,by rw [first];exact d.shutR,
    by rw [first];exact d.bridge,last,d.dest,d.ferry,?_,?_⟩
  · intro i n a c
    obtain ⟨_,_,z⟩ := d.cell w n a c
    exact z.left h
  · intro i n a c
    obtain ⟨_,_,z⟩ := d.cell w n a c
    have m := d.twin z
    rw [show mate s r i=_ from z.mate h]
    exact ⟨m.on,m.pos,m.slot,m.start⟩
  · intro i j e a u q
    obtain ⟨y,z,l⟩ := d.cell w e.left a (Nat.lt_of_lt_of_le e.lt u)
    have eq := w.unique e (d.edge l)
    subst y
    rw [show mate s r i=z from l.mate h]
    exact d.red l q

theorem single (g : Gamma (b,s.slot r.pivot) s) : Complete (s.raw++[r]) :=
  (d.usable g.live.toRoute).single g

theorem slot (w : Route s) (h : s.hot s.tip) : s.slot r.pivot=0 := by
  rw [←d.dest h];exact ((w.link w.top h).dest w).2.2.1

theorem occurs (w : Route s) : s.hot s.tip ↔ s.slot r.pivot=0 := by
  refine ⟨d.slot w,fun z => ?_⟩
  have u := (d.red d.shape.stop z).2.active
  rwa [d.parent] at u

theorem follows (w : Route s) (n : Node) (a : n.pos=b) (c : n.slot=s.slot r.pivot) :
    Follows (s.node s.tip) n := by
  have e := d.edge d.shape.stop
  have q := d.twin d.shape.stop
  rw [d.parent] at q
  change s.pos s.tip<n.pos ∧ n.slot=0 ∨ s.pos s.tip=n.pos ∧ n.slot=s.slot s.tip+1
  rw [q.pos,q.slot,c,a]
  by_cases z : s.slot r.pivot=0
  · have u := w.posLt e.left e.right e.lt z
    rw [←d.ferry.cut] at u
    exact .inl ⟨(L.unpoint d.ferry.named u).2.1,z⟩
  have p := w.prev e.right z
  have u := p.2
  rw [e.qeq] at u
  exact .inr ⟨by rw [u.1,d.ferry.top],u.2⟩

end Work
end IBLP.WF030

/-! ## ReadColumn -/
/-! At a surviving star, the old source edge and the real stored record
    determine the new first pair, even when its bottom is off route. -/
namespace IBLP.WF030
open Board Block Pos
variable {X Y : Diagram} {s t : Board} {r : Line} {k : Block} {x y b z i v : Nat}

def Exact (X : Diagram) (x y b : Nat) := ∃ z, Strand (line X) x z b ∧
  (line X z).center=y ∧ 1<(line X z).period

theorem Exact.shift (q : Exact X x y b) (sub : X <+: Y) (l : b≤X.length) :
    Exact Y x y b := by
  obtain ⟨z,p,h,w⟩ := q
  have e := p.ends
  refine ⟨z,p.move (fun i u v => lineInitial sub (by omega) (by omega)),?_⟩
  rw [lineInitial sub (by omega : z≤X.length) (by omega)]
  exact ⟨h,w⟩

theorem Exact.align (q : Exact X x y b) (a : Cell r x y b) (h : Shape r v) :
    Aligned (line X) r b := by
  rw [Aligned,a.paired h,a.after h];exact q

theorem Exact.make (h : Rows X) (p : Strand (line X) x z b) (e : (line X z).center=y)
    (l : b≤X.length) (a : y<z) : Exact X x y b := by
  have u := p.ends
  exact ⟨z,p,e,periodLong (h _ (by omega) (by omega)) (e.symm ▸ a)⟩

namespace Block.Receipt
variable (p : Receipt s k t)
include p

theorem subRaw : s.raw <+: t.raw := by
  rw [p.raw]
  apply p.sub.trans
  have h := (stagePrior k.X (p.toSetUp.high p.cap)).1
  unfold stage at h
  rw [Nat.sub_self] at h
  exact h

theorem inside (a : 0<i) (l : i<s.nxt) : k.row i=line s.raw i :=
  lineInitial (p.sub.trans (List.dropLast_prefix _)) (Nat.le_of_lt_succ l) a

theorem highPad (e : s.edge x y) (h : k.P≤z) (l : z<s.nxt)
    (a : s.p z=x) (b : s.e z=y) (lt : y<z) :
    k.pad z=k.mid s t y ∧ t.e (k.φ z)=k.part s t y 1 ∧ k.part s t y 1<k.φ z := by
  have g := p.old (Nat.lt_of_le_of_lt h l)
  have m := g.hits _ h (Nat.le_of_lt_succ l)
  have ed : s.edge (s.p z) (s.e z) := by rw [a,b];exact e
  have p0 := m.along g.gate.toFits h (Nat.le_of_lt_succ l)
    g.out.rows (g.plate h (Nat.le_of_lt_succ l)) ed (by rw [b];exact lt)
  rw [b] at p0
  have u := g.center h (Nat.le_of_lt_succ l) (Nat.zero_le _)
  rw [side,p.inside (by omega) l,p0] at u
  change t.e (k.φ z)=pathAt (k.φ (s.p z)) _ (k.φ (s.e z)) 1 at u
  rw [a,b,←e.qeq] at u
  refine ⟨p0,u,?_⟩
  have lo := (p.arc e.right (Nat.lt_of_le_of_lt (Nat.zero_le _) e.lt)).firstLe
  exact Nat.lt_of_le_of_lt lo
    (p.toSetUp.strict (p.domain _ e.right) (fun _ q => (Nat.not_lt_of_ge h q).elim) lt)

theorem record (c : InScan k s.nxt r) (a : Cell r x y b)
    (e : s.edge x y) (ink : Checked s.raw r) (m : k.retains s.nxt b) :
    k.fill s.nxt b=k.mid s t y ∧
    Exact t.raw (k.φ x) (k.part s t y 1) (k.φ b) := by
  have sh := c.shape.toShape
  obtain ⟨mb,kept⟩ := c.oldMark (List.mem_of_mem_drop (a.right sh)) m
  have u := ink.exact b mb
  rw [Aligned,a.paired sh,a.after sh] at u
  obtain ⟨z,st,cen,per⟩ := u
  have o := a.old sh
  have ends := st.ends
  have lt : y<z := by
    rw [←cen];exact (p.src.rows _ (by omega) (Nat.le_of_lt_succ (by omega : z<s.nxt))).beforeEnd
      (by have := (p.src.rows z (by omega) (Nat.le_of_lt_succ (by omega : z<s.nxt))).sum;omega)
  have mark : b∈(k.row s.nxt).marks := by rw [c.row];exact mb
  have st' : Strand (line k.X) ((k.row s.nxt).paired b) z b := by
    rw [c.row,a.paired sh]
    exact st.move (fun i l h => p.inside (by omega) (by omega))
  obtain ⟨q,eq⟩ := c.probe c.lo c.hi p.prior mark kept st'
  rw [←p.raw,(c.map.star sh c.base.toShape (c.window mb)).2.1,a.paired sh] at q
  have small : k.φ b≤t.raw.length := by
    apply Nat.le_of_lt_succ
    change k.φ b<t.nxt
    rw [p.endLine]
    exact c.toSetUp.strict (c.domRow (List.mem_of_mem_drop (a.right sh)))
      (fun _ h => (Nat.not_lt_of_ge p.cap h).elim) o
  unfold retains at m
  rw [fill,if_pos m,eq]
  by_cases h : k.P≤z
  · rw [if_pos h] at q ⊢
    obtain ⟨f,g,v⟩ := p.highPad e h (by omega) ends.2.2 cen lt
    exact ⟨f,Exact.make p.out.rows q g small v⟩
  rw [if_neg h] at q ⊢
  have low := BareStar.lowY c.toBare c.lo (Nat.le_of_lt c.hi) mark st' (Nat.lt_of_not_ge h)
    (by change (k.row s.nxt).afterPaired b<z;rw [c.row,a.after sh];exact lt) k.m ((c.kept_iff c.lo c.hi).mp kept)
  change (k.row s.nxt).afterPaired b<k.A at low
  rw [c.row,a.after sh] at low
  have g := p.narrow e.right (Nat.lt_of_le_of_lt (Nat.zero_le _) e.lt) low
  have f : k.part s t y 1=y := by rw [part,g,p.toSetUp.old _ low];rfl
  rw [g,f]
  exact ⟨rfl,Exact.make p.out.rows q (by
    rw [lineInitial p.subRaw (Nat.le_of_lt_succ (by omega : z<s.nxt)) (by omega)];exact cen)
    small lt⟩

end Block.Receipt
end IBLP.WF030

/-! ## NewStars -/
/-! The chase of an inserted star. Even at a blue inserted boundary
    there is a numerical strand, although there need not be a hot ray. -/
namespace IBLP.WF030
open Board Block Pos
variable {X : Diagram} {s t u : Board} {k : Block} {x y b z i j : Nat} {g : Graph}

theorem Exact.cons (h : Exact X x y b) (lt : b<z) (a : (line X z).pivot=b) :
    Exact X x y z := by
  obtain ⟨v,f,e,w⟩ := h
  exact ⟨v,.step lt a f,e,w⟩

theorem Block.Reply.precise (p : Reply s k t) (r : s.Ray y y b g) (l : k.A≤y)
    (h : j≤(k.mid s t y).length) :
    Exact t.raw (k.part s t y j) (k.part s t y (j+1)) (k.φ b+j) := by
  induction r with
  | @one b m a w d =>
    have r := Ray.one m a w d
    have z := (p.rayWidth r l).1
    have lead := p.src.link m a
    have cap := s.bounded m
    have u : j≤(k.pad b).length := by rw [p.rayPad r l];exact h
    have f := p.piv z cap u
    have e := p.center z cap u
    rw [p.toSide m z a,d] at f e
    have inTab := t.bounded (p.rayOn r l h)
    have g := p.arc (r.src p.src.toRoute) (r.pos p.src.toRoute)
    have lt := p.gate.toFits.strict (r.src p.src.toRoute) m (r.lt p.src.toRoute)
    have x : k.part s t y j<k.φ y := g.atLt h
    have y' : k.part s t y (j+1) ≤ k.φ y := by
      rcases Nat.eq_or_lt_of_le h with rfl|h
      · rw [part,pathEnd];exact Nat.le_refl _
      exact Nat.le_of_lt (g.atLt h)
    exact Exact.make p.out.rows (.last (by omega) f) e inTab (by omega)
  | @more b f m a w q ih =>
    have r := Ray.more m a w q
    have e := (p.src.link m a).fromSource
    have z := (p.rayWidth r l).1
    have u : j≤(k.pad b).length := by rw [p.rayPad r l];exact h
    have a' := p.rayWidth q l
    have lt := p.src.link m a
    have bound := p.gate.disjoint a'.1 lt.pLt
    have le : j≤(k.pad (s.p b)).length := by rw [p.rayPad q l];exact h
    have hv := p.piv z (s.bounded m) u
    rw [p.toSide m z a,p.partEq e a'.1 (by rw [a'.2];exact h)] at hv
    exact ih.cons (by omega) hv

theorem Tack.retains {r : Line} (p : Tack s u) (w : Route s) (h : Gate k u)
    (c : k.InScan s.nxt r) (a : Cell r x y b) (m : b∈r.marks)
    (q : s.Ray y y b g) (e : s.edge x y) (wu : Route u) :
    k.retains s.nxt b := by
  have z := p.earlier.ray w q (below q.on)
  have hi := u.bounded p.edge.right
  have l := (p.keep e).qeq
  have q := a.paired c.shape.toShape
  apply SetUp.basicMark
  apply h.retain wu c.lo hi (by rw [c.row];exact m) _ _ z
  · rw [c.row,q,l]
  · rw [c.row,a.after c.shape.toShape]

end IBLP.WF030

/-! ## WorkScan -/
/-! Sufficient local data to copy one work row. -/
namespace IBLP.WF030
open Board Block Pos
variable {op : Request} {L : Slice op} {b : Pos} {s t u : Board} {k : Block}
  {r : Line} {i j x y z : Nat}

structure WorkScan (L : Slice op) (b : Pos) (s : Board) (r : Line) (k : Block) (t : Board) :
    Prop where
  work : Work L b s r
  scan : InScan k s.nxt r
  got : Receipt s k t
  keeps : ∀ {x y z}, Cell r x y z → s.slot y=0 → k.retains s.nxt z

theorem Work.scan {l : Diagram} {v : Node} (d : Work L b s r)
    (w : Route (s.append r l v)) (h : k.Gate (s.append r l v)) (a : k.Receipt s t) :
    WorkScan L b s r k t := by
  have q : k.InScan s.nxt r := ⟨a.toSetUp,a.cap,h.limit,h.atFirst,d.shape⟩
  refine ⟨d,q,a,?_⟩
  intro x y z c f
  have z := d.red c f
  exact (tack a.src.toStem d.parent).retains a.src.toRoute h q c z.1 z.2 (d.edge c) w

namespace WorkScan
variable (d : WorkScan L b s r k t)
include d

theorem fill (c : Cell r x y z) : k.fill s.nxt z=k.mid s t y := by
  by_cases h : k.retains s.nxt z
  · exact (d.got.record d.scan c (d.work.edge c) d.work.ink h).1
  have v := d.got.short (d.work.edge c) (mt (d.keeps c) h)
  unfold retains at h
  rw [Block.fill,if_neg h,v]

theorem wide (c : Cell r x y z) (h : k.mid s t y≠[]) :
    s.slot y=0 ∧ k.A≤y ∧ k.P<s.nxt := by
  have e := d.work.edge c
  have a : s.slot y=0 := Classical.byContradiction (fun p => h (d.got.short e p))
  have l := e.lt
  have b : k.A≤y := Nat.le_of_not_gt (fun u => h (d.got.narrow e.right (by omega) u))
  exact ⟨a,b,d.got.high (d.work.red c a).2 b⟩

theorem shape : k.WellFilled s.nxt r := by
  refine ⟨d.scan,?_,?_,?_⟩
  · intro x y z c
    rw [d.fill c]
    exact (List.pairwise_cons.mp (List.pairwise_append.mp
      (d.got.path (d.work.edge c)).sorted).1).2
  · intro x y z c v m
    rw [d.fill c] at m
    exact ((d.got.path (d.work.edge c)).inRange m).2
  · intro x y z c h
    rw [d.fill c] at h ⊢
    obtain ⟨a,b,e⟩ := d.wide c h
    have p := d.got.old e
    have q := (d.work.red c a).2
    exact ⟨(p.rayWidth q b).1,Nat.le_of_eq (p.rayPad q b).symm⟩

theorem cell (c : Cell r x y z) (h : j≤(k.mid s t y).length) :
    Cell (k.full s.nxt) (k.part s t y j) (k.part s t y (j+1)) (k.φ z+j) := by
  have p := d.shape.col c (j:=j) (by rw [d.fill c];exact h)
  rw [d.fill c,←(d.work.edge c).qeq] at p
  exact p

theorem decode {v w a} (c : Cell (k.full s.nxt) v w a) :
    ∃ x y z, Cell r x y z ∧ ∃ j, j≤(k.mid s t y).length ∧
      k.part s t y j=v ∧ k.part s t y (j+1)=w ∧ k.φ z+j=a := by
  obtain ⟨x,y,z,r,j,h,u,p,q⟩ := d.shape.decode c
  rw [d.fill r] at h u p
  have e := (d.work.edge r).qeq
  rw [←e] at u p
  exact ⟨_,_,_,r,_,h,u,p,q⟩

theorem star (m : z∈(k.full s.nxt).marks) :
    Interior (k.full s.nxt) z ∧ Aligned (line t.raw) (k.full s.nxt) z := by
  obtain ⟨x,y,a,c,l,w,j,h,rfl⟩ := d.shape.marked m
  rw [d.fill c] at h
  have p := d.cell c h
  have u := d.got.record d.scan c (d.work.edge c) d.work.ink w
  refine ⟨p.interior ?_,Exact.align ?_ p d.shape.complex.toShape⟩
  · rw [d.shape.head]
    exact Nat.lt_of_lt_of_le (d.got.strict d.work.head (d.work.twin c).on l)
      (Nat.le_add_right _ _)
  · rcases Nat.eq_zero_or_pos j with rfl|j0
    · rw [part,pathZero,(d.work.edge c).qeq]
      exact u.2
    have z := d.wide c (by intro e;rw [e,List.length_nil] at h;omega)
    exact (d.got.old z.2.2).precise (d.work.red c z.1).2 z.2.1 h

theorem ink : Checked t.raw (k.full s.nxt) :=
  ⟨d.shape.marks,fun _ m => (d.star m).1,fun _ m => (d.star m).2⟩

theorem pad : k.pad s.nxt=k.mid s t r.center :=
  d.shape.align d.got.out.rows (by rw [d.got.raw];exact List.prefix_refl _) (d.got.path d.work.central)

theorem members : FamilyData (k.full s.nxt) (k.φ s.nxt) (k.pad s.nxt) :=
  d.shape.family d.got.out.rows (by rw [d.got.raw];exact List.prefix_refl _) (d.got.path d.work.central)
theorem hit : k.Hit s.nxt :=
  d.shape.hit d.got.out.rows (by rw [d.got.raw];exact List.prefix_refl _) (d.got.path d.work.central)

end WorkScan
end IBLP.WF030

/-! ## WorkLabel -/
/-! Simultaneous transport of the labels on each paired column. -/
namespace IBLP.WF030
open Board Block Pos
variable {op : Request} {L : Slice op} {b : Pos} {s t : Board} {k : Block}
  {r : Line} {i j x y z : Nat} {T : List Nat}

namespace WorkScan
variable (d : WorkScan L b s r k t)
include d

theorem endAt : (k.full s.nxt).father=t.tip := by
  have p := d.work.shape.stop
  rw [d.shape.father,d.fill p,d.work.parent]
  by_cases z : s.hot s.tip
  · rw [d.got.hot z,d.work.dest z]
  rw [d.got.cold z,d.got.short (d.work.edge p) (mt (d.work.occurs d.got.src.toRoute).mpr z)]
  rfl

theorem twins (c : Cell r x y z) (h : j≤(k.mid s t y).length) :
    Twin L t (k.part s t y j) (k.φ z+j) := by
  have p := d.work.twin c
  have e := d.work.edge c
  rcases Nat.eq_zero_or_pos j with rfl|l
  · have a := d.got.icon p.on
    have b := d.got.icon e.left
    rw [part,pathZero,e.qeq,Nat.add_zero]
    exact ⟨a.on,by rw [a.pos,p.pos,b.pos],by rw [a.slot,p.slot,b.slot],
      a.start.trans (p.start.trans b.start.symm)⟩
  obtain ⟨a,low,high⟩ := d.wide c (by intro m;rw [m,List.length_nil] at h;omega)
  have q := d.got.old high
  have w := (d.work.red c a).2
  have t' := q.rayWidth w low
  have m := q.rayPosition w low l h
  have y0 := e.lt
  have start := (q.pass _ w.on t'.1 w.active).new j l (by rw [t'.2];exact h)
  have shut := (d.got.move e.right (by omega)).cont (d.work.shutL _ e.right
    (Nat.lt_of_le_of_lt (c.atLeast d.work.shape.toShape) e.lt) (c.le d.work.shape.toShape))
  have g := d.got.arc e.right (by omega)
  have cont : ¬t.start (k.part s t y j) :=
    shut _ (g.step h).left (g.strict (i:=0) l (by omega)) (Nat.le_of_lt (g.atLt h))
  exact ⟨q.rayOn w low h,m.2.2.symm,m.1,iff_of_false start.1 cont⟩

theorem hot (c : Cell r x y z) (h : j≤(k.mid s t y).length)
    (slot : t.slot (k.part s t y (j+1))=0) :
    k.φ z+j∈(k.full s.nxt).marks ∧
    t.Ray (k.part s t y (j+1)) (k.part s t y (j+1)) (k.φ z+j)
      (graphOf (t.pos (k.part s t y (j+1))) L.back) := by
  have e := d.work.edge c
  have hi := d.got.icon e.right
  have on : s.slot y=0 := by
    apply Classical.byContradiction
    intro m
    have n := d.got.short e m
    rw [n,List.length_nil] at h
    rw [part,n,Nat.eq_zero_of_le_zero h] at slot
    exact m (hi.slot.symm.trans slot)
  have w := (d.work.red c on).2
  refine ⟨WellFilled.keep (d.keeps c on) (by rw [d.fill c];exact h),?_⟩
  rcases Nat.lt_or_ge y k.A with small|big
  · have m := d.got.narrow e.right (w.pos d.got.src.toRoute) small
    rw [m,List.length_nil] at h
    rw [part,m,Nat.eq_zero_of_le_zero h,Nat.add_zero]
    change t.Ray (k.φ y) (k.φ y) (k.φ z) (graphOf (t.pos (k.φ y)) L.back)
    rw [hi.pos,d.got.toSetUp.old _ small]
    exact d.got.fixedRay w small
  have p := d.got.old (d.got.high w big)
  have z := p.carryRay w big h slot
  have u := p.arc e.right (w.pos d.got.src.toRoute)
  have l : t.pos (k.part s t y (j+1))≤s.pos y := by
    rw [←hi.pos]
    rcases Nat.eq_or_lt_of_le h with rfl|h
    · rw [part,pathEnd];exact leRefl _
    exact p.out.mono (u.step h).left u.right (Nat.le_of_lt (u.atLt h))
  rwa [graphInitial l] at z

theorem edge (c : Cell (k.full s.nxt) x y z) : t.edge x y := by
  obtain ⟨u,v,w,a,j,h,rfl,rfl,rfl⟩ := d.decode c
  have e := d.work.edge a
  exact (d.got.arc e.right (Nat.lt_of_le_of_lt (Nat.zero_le _) e.lt)).step h

theorem twin (c : Cell (k.full s.nxt) x y z) : Twin L t x z := by
  obtain ⟨u,v,w,a,j,h,rfl,rfl,rfl⟩ := d.decode c
  exact d.twins a h

theorem red (c : Cell (k.full s.nxt) x y z) (h : t.slot y=0) :
    z∈(k.full s.nxt).marks ∧ t.Ray y y z (graphOf (t.pos y) L.back) := by
  obtain ⟨u,v,w,a,j,l,rfl,rfl,rfl⟩ := d.decode c
  exact d.hot a l h

end WorkScan
end IBLP.WF030

/-! ## FirstMember -/
/-! The first member is a usable row with the same reflection data. -/
namespace IBLP
open WF030
variable {r : Line} {T : List Nat} {n x y z : Nat}
namespace FamilyData
variable (h : FamilyData r n T)
include h

theorem baseCell : Cell (native n r T 0) x y z ↔ Cell r x y z := by
  have c := h.count (Nat.zero_le _)
  constructor
  · rintro ⟨i,l,a,b,d⟩
    rw [c] at l
    rw [h.leftPoint (Nat.zero_le _) (by omega)] at a b
    rw [h.rightPoint (Nat.zero_le _) (by omega)] at d
    exact ⟨_,l,a,b,d⟩
  · rintro ⟨i,l,a,b,d⟩
    exact ⟨i,by rw [c];exact l,(h.leftPoint (Nat.zero_le _) (by omega)).trans a,
      (h.leftPoint (Nat.zero_le _) l).trans b,(h.rightPoint (Nat.zero_le _) (by omega)).trans d⟩

theorem baseChecked {X} (c : Checked X r) : Checked X (native n r T 0) := by
  have m : (native n r T 0).marks=r.marks := by rw [nativeMarks r n (Nat.zero_le _)];simp
  have sh := h.rows 0 (Nat.zero_le _)
  have cells (b : Nat) (mb : b∈(native n r T 0).marks) :
      Interior (native n r T 0) b ∧ Aligned (line X) (native n r T 0) b := by
    rw [m] at mb
    have w := c.window b mb
    have a := h.baseCell.mpr (Cell.mark h.sh w)
    refine ⟨a.interior ?_,?_⟩
    · rw [h.headAt (Nat.zero_le _)];exact (w.data h.sh).2.2.2.2.2.2.1
    · rw [Aligned,a.paired sh,a.after sh];exact c.exact b mb
  exact ⟨by rw [m];exact c.distinct,fun _ p => (cells _ p).1,fun _ p => (cells _ p).2⟩

theorem baseShape : Complex (native n r T 0) n :=
  ⟨h.rows 0 (Nat.zero_le _),h.largeOut (Nat.zero_le _),
    by rw [h.count (Nat.zero_le _)];exact h.size⟩
end FamilyData

namespace WF030
open Board Block Pos
variable {op : Request} {L : Slice op} {b : Pos} {s t : Board} {k : Block} {j : Nat}
namespace Block
abbrev rowAt (k : Block) (n j : Nat) := native (k.φ n) (k.full n) (k.pad n) j
end Block

namespace WorkScan
variable (d : WorkScan L b s r k t)
include d

theorem arc : t.Arc (k.φ r.pivot) (k.pad s.nxt) (k.φ r.center) := by
  rw [d.pad];exact d.got.path d.work.central

theorem pivot (l : j≤(k.pad s.nxt).length) :
    (k.rowAt s.nxt j).pivot=pathAt (k.φ r.pivot) (k.pad s.nxt) (k.φ r.center) j := by
  rw [rowAt,d.members.pivotAt l,d.shape.pivot,d.shape.center]
theorem center (l : j≤(k.pad s.nxt).length) :
    (k.rowAt s.nxt j).center=pathAt (k.φ r.pivot) (k.pad s.nxt) (k.φ r.center) (j+1) := by
  rw [rowAt,d.members.centerAt l,d.shape.pivot,d.shape.center]
theorem head (l : j≤(k.pad s.nxt).length) :
    (k.rowAt s.nxt j).dst 0=k.φ (r.dst 0) := by
  rw [rowAt,d.members.headAt l,d.shape.head]
theorem minPt (l : j≤(k.pad s.nxt).length) :
    (k.rowAt s.nxt j).minPt=k.φ r.minPt := by
  rw [rowAt,d.members.minAt l,d.shape.first]

theorem top : Work L b t (k.rowAt s.nxt 0) := by
  have m := d.members
  have f := d.work
  have a := d.got.icon f.first
  have z := d.got.icon f.pivot
  have h := d.got.icon f.head
  have q := Nat.zero_le (k.pad s.nxt).length
  have min := d.minPt q
  have piv : (k.rowAt s.nxt 0).pivot=k.φ r.pivot := d.pivot q
  have hd := d.head q
  constructor
  · rw [d.got.endLine];exact m.baseShape
  · exact m.baseChecked d.ink
  · exact fun c => d.edge (m.baseCell.mp c)
  · rw [piv,d.center q];exact d.arc.head
  · exact m.father.trans d.endAt
  · rw [min,a.slot];exact f.zero
  · rw [min,piv];exact d.got.shut f.first f.pivot (Nat.le_of_lt f.shape.lt) f.shutL
  · rw [hd]
    exact (d.got.shut f.head d.got.src.top (d.got.src.max f.head) f.shutR).join d.got.lastShut
  · rw [min,hd,a.start]
    exact fun o => d.got.shut f.first f.head (Nat.le_of_lt f.far) (f.bridge o)
  · intro hot
    have u := d.got.tipHot.mp hot
    rw [piv,d.got.tipRho u,f.dest u]
  · rw [min,piv,a.pos,z.pos];exact f.ferry
  · exact fun c => d.twin (m.baseCell.mp c)
  · intro x y w c l
    have u := d.red (m.baseCell.mp c) l
    rw [rowAt,nativeMarks _ _ q,List.range'_zero,List.append_nil]
    exact u

theorem slot : t.slot (k.rowAt s.nxt 0).pivot=s.slot r.pivot := by
  rw [d.pivot (Nat.zero_le _),pathZero,(d.got.icon d.work.pivot).slot]

theorem same : t.pos (k.rowAt s.nxt 0).pivot=s.pos r.pivot := by
  rw [d.pivot (Nat.zero_le _),pathZero,(d.got.icon d.work.pivot).pos]

end WorkScan
end WF030
end IBLP

/-! ## ClosedWork -/
/-! Work rows with no central growth. -/
namespace IBLP.WF030
open Board Block Pos
variable {op : Request} {L : Slice op} {b : Pos} {s t : Board} {k : Block}
  {r : Line} {v : Node} {i : Nat} {a : Rank}

namespace Work
variable (d : Work L b s r)
include d

theorem live (g : Gamma (b,s.slot r.pivot) s) (p : v.pos=b) (q : v.slot=s.slot r.pivot)
    (o : ¬v.start) (hot : (s.add r v).hot s.nxt → Hot (s.add r v) s.nxt) :
    Live (s.add r v) := by
  apply singleLive g.live (d.single g) _ d.parent d.refs
  apply (tack g.live.toStem d.parent).route g.live.toRoute
  · rw [append_node];exact d.follows g.live.toRoute _ p q
  · rw [Board.start,append_node];exact fun h => (o h).elim
  · intro h
    rw [Board.p,append_line,Board.pos,Board.slot,append_node,p,q]
    exact ⟨(d.dest h).symm,d.slot g.live.toRoute h,g.room.graph h⟩
  exact hot

theorem silent (g : Gamma (b,i) s) (eq : s.slot r.pivot=i) :
    Silent s r [] (blueNode b i) := by
  refine ⟨g,d.live (by rw [eq];exact g) rfl eq.symm (fun h => h) ?_,d.parent,blueNode.cold _ _⟩
  rw [add,Board.hot,append_node]
  exact fun h => (blueNode.cold _ _ h).elim

theorem stable (g : Gamma (b,i) s) (eq : s.slot r.pivot=i)
    (blue : s.slot r.center≠0) (bound : prior (b,i) a) :
    Gamma a (s.add r (blueNode b i)) := by
  let P := fun (s : Board) (r : Line) (l : Diagram) =>
    Work L b s r ∧ Gamma (b,i) s ∧ s.slot r.pivot=i ∧ s.slot r.center≠0 ∧ l=[]
  apply (d.silent g eq).win P _ _ ⟨d,g,eq,blue,rfl⟩ bound
  · rintro s r l ⟨d,g,e,_,rfl⟩;exact d.silent g e
  rintro s r l ⟨p,g,q,blue,rfl⟩ k h t gt a
  have f := p.scan (p.silent g q).ready.toRoute h a
  have z : k.pad s.nxt=[] := f.pad.trans (f.got.short p.central blue)
  have cen : (k.rowAt s.nxt 0).center=k.φ r.center := by
    rw [f.center (Nat.zero_le _),z];rfl
  have eq : (s.raw++[r]).length=s.nxt := by simp [nxt]
  refine ⟨_,[],⟨f.top,gt,f.slot.trans q,by rw [cen,(a.icon p.central.right).slot];exact blue,rfl⟩,
    ?_,?_⟩
  · rw [eq,a.split a.cap,groupNil z,a.raw,rowAt,z,nativeEmpty]
  rw [eq];exact a.hits.extend f.hit

end Work
end IBLP.WF030

/-! ## Liftable -/
/-! A usable short row on the vertical slice. The code up to the
    next boundary is available exactly when the outgoing edge is hot. -/
namespace IBLP.WF030
open Board Block Pos Across
noncomputable section
variable {f : Request} {s t : Board} {r : Line} {k : Block} {z : Pos} {i v : Nat}

def carried (f : Request) (s : Board) (x : Nat) : Rank := (j f (s.pos x),s.slot x)

def payload (f : Request) (s : Board) (x y : Nat) : Node :=
  ⟨j f (s.pos x),s.slot x,False,
    if s.slot y=0 then some (y,graphOf (s.pos y) (j f)) else none⟩

abbrev newMark (f : Request) (s : Board) (r : Line) := payload f s r.pivot r.center

theorem payload.rank (f : Request) (s : Board) (x y : Nat) :
    (payload f s x y).rank=carried f s x := rfl
theorem payload.hot {x y} : (payload f s x y).hot ↔ s.slot y=0 := by
  simp [Node.hot,payload]
theorem payload.hotInfo {x y} (w : s.slot y=0) :
    (payload f s x y).rho=y ∧ (payload f s x y).J=graphOf (s.pos y) (j f) := by
  simp [Node.rho,Node.J,payload,w]
theorem payload.blue {x y} (q : s.slot y≠0) :
    payload f s x y=blueNode (j f (s.pos x)) (s.slot x) := by
  simp [payload,blueNode,q]

structure Liftable (f : Request) (s : Board) (r : Line) : Prop where
  work : Work (L f) (j f (s.pos r.pivot)) s r
  win : Gamma (carried f s r.pivot) s
  start : s.start (r.dst 0)
  first : s.pos r.minPt=δ f
  inside : s.pos r.center<θ f
  cont : ¬s.start r.center

namespace Liftable
variable (d : Liftable f s r)
include d

theorem less : r.center<r.dst 0 :=
  Nat.lt_of_le_of_ne d.work.shape.centerLe (by intro h;apply d.cont;rw [h];exact d.start)

theorem lower : δ f≤s.pos r.pivot := by
  rw [←d.first]
  exact d.win.live.mono d.work.first d.work.pivot (Nat.le_of_lt d.work.shape.lt)

theorem scope : s.pos r.pivot≤s.pos r.center :=
  d.win.live.mono d.work.pivot d.work.central.right (Nat.le_of_lt d.work.central.lt)

theorem moves : Adequate (L f) := d.work.ferry.moves

theorem blueBound : prior (carried f s r.pivot) (carried f s r.center) := by
  have p := d.win.live.rankEdge d.work.central
  rcases p with h|⟨e,l⟩
  · exact .inl (Across.inc f h d.inside)
  exact .inr ⟨congrArg (j f) e,l⟩

theorem arrow (hot : s.slot r.center=0) :
    Arrow (s.pos r.center) (j f (s.pos r.center)) (s.pos r.pivot)
      (j f (s.pos r.pivot)) (graphOf (s.pos r.center) (j f)) :=
  Across.arrow f d.lower
    (d.win.live.posLt d.work.pivot d.work.central.right d.work.central.lt hot) d.inside

theorem tack : Tack s (s.add r (newMark f s r)) :=
  WF030.tack d.win.live.toStem d.work.parent

theorem live : Live (s.add r (newMark f s r)) := by
  let t := s.add r (newMark f s r)
  apply d.work.live (v:=newMark f s r) d.win rfl rfl (fun h => h)
  intro h
  have p := d.tack
  have e := d.work.central
  have a : t.node s.nxt=newMark f s r := append_node _ _ _ _
  have prev : t.p s.nxt=r.pivot := congrArg Line.pivot (append_line _ _ _ _)
  have cen : t.e s.nxt=r.center := congrArg Line.center (append_line _ _ _ _)
  change (t.node s.nxt).hot at h
  rw [a] at h
  have red := payload.hot.mp h
  have hot : t.hot s.nxt := by rw [Board.hot,a];exact h
  have out := payload.hotInfo (f:=f) (x:=r.pivot) red
  have rho : t.rho s.nxt=r.center := by rw [Board.rho,a];exact out.1
  change Hot t s.nxt
  constructor
  · rw [prev,cen];exact p.keep e
  · exact ⟨_,p.inOld d.work.head,by rw [cen];exact d.less,Nat.le_of_lt (below d.work.head),
      (p.earlier.start d.work.head (below d.work.head)).mpr d.start⟩
  · rw [cen,p.earlier.slot e.right (below e.right)];exact red
  · rw [Board.start,a];exact fun h => h
  · exact ⟨_,.one p.edge.right hot (Nat.le_refl _) (cen.trans rho.symm)⟩
  · rw [prev,cen,p.earlier.pos e.left (below e.left),p.earlier.pos e.right (below e.right)]
    change Pass _ _ (t.node s.nxt).pos (t.node s.nxt).J
    rw [a]
    change Pass _ _ _ (payload _ _ _ _).J
    rw [out.2]
    exact (d.arrow red).pass

theorem room (hot : s.slot r.center=0) :
    InsideB (j f (s.pos r.center),0) (s.add r (newMark f s r)) := by
  have c : carried f s r.center=(j f (s.pos r.center),0) := Prod.ext rfl hot
  have a : (s.add r (newMark f s r)).node (s.add r (newMark f s r)).tip=newMark f s r :=
    append_node _ _ _ _
  apply d.live.toRoute.bound
  · rw [Board.rank,a,←c];exact d.blueBound
  · intro _
    rw [Board.J,a]
    have h := (payload.hotInfo (f:=f) (x:=r.pivot) hot).2
    change Has _ (payload _ _ _ _).J
    rw [h]
    exact (d.arrow hot).has

theorem cold (q : s.slot r.center≠0) :
    Gamma (carried f s r.center) (s.add r (newMark f s r)) := by
  rw [newMark,payload.blue q]
  exact d.work.stable d.win rfl q d.blueBound

end Liftable
end
end IBLP.WF030

/-! ## Step -/
/-! Two successive members of a native family, or successive work
    rows of a staircase. The new star points directly to the old row. -/
namespace IBLP.WF030
open Board Block Pos
variable {op : Request} {L : Slice op} {s t : Board} {r u : Line}
  {n i j x y v : Nat} {b c : Pos} {a : Node} {T : List Nat}

structure NextRow (r u : Line) (n : Nat) : Prop where
  form : Complex r n
  next : Complex u (n+1)
  pivot : u.pivot=r.center
  minPt : u.minPt=r.minPt
  first : u.dst 0=r.dst 0
  last : u.father=n
  marks : u.marks=r.marks++[n]
  cells : ∀ {x y z}, Cell u x y z ↔ Cell r x y z ∨ x=r.pivot ∧ y=r.center ∧ z=n

namespace NextRow
variable (d : NextRow r u n)
include d

theorem added : Cell u r.pivot r.center n := d.cells.mpr (.inr ⟨rfl,rfl,rfl⟩)

theorem check (h : Checked s.raw r) (e : n=s.nxt) : Checked (s.raw++[r]) u := by
  have eq (b : Nat) (m : b∈r.marks) : b<n :=
    ((h.window b m).data d.form.toShape).2.1
  have lift : ∀ z∈u.marks, Interior u z ∧ Aligned (line (s.raw++[r])) u z := by
    intro z m
    rw [d.marks,List.mem_append,List.mem_singleton] at m
    rcases m with m|mz
    · have w := h.window z m
      have p := d.cells.mpr (.inl (Cell.mark d.form.toShape w))
      refine ⟨p.interior (by rw [d.first];exact
        (w.data d.form.toShape).2.2.2.2.2.2.1),?_⟩
      have a : Exact s.raw (r.paired z) (r.afterPaired z) z := h.exact _ m
      exact (a.shift (List.prefix_append _ _) (Nat.le_of_lt_succ (show z<s.nxt by rw [←e];exact eq _ m))).align p d.next.toShape
    · subst z
      have q := d.added
      refine ⟨q.interior (by rw [d.first];exact d.form.start.old d.form.toShape),?_⟩
      apply Exact.align _ q d.next.toShape
      have f : line (s.raw++[r]) n=r := by rw [e];exact lastIn _ _
      exact ⟨_,.last d.form.pivotLt (by rw [f]),by rw [f],by rw [f];exact d.form.large⟩
  refine ⟨?_,fun _ m => (lift _ m).1,fun _ m => (lift _ m).2⟩
  rw [d.marks,List.nodup_append]
  exact ⟨h.distinct,by simp,fun _ m _ l => (List.mem_singleton.mp l).symm ▸ Nat.ne_of_lt (eq _ m)⟩
end NextRow

structure Exit (L : Slice op) (s : Board) (r : Line) (a : Node) : Prop where
  pos : a.pos=L.back (s.pos r.pivot)
  slot : a.slot=s.slot r.pivot
  cont : ¬a.start
  hot : a.hot ↔ s.slot r.center=0
  pass : a.hot → a.rho=r.center ∧ a.J=graphOf (s.pos r.center) L.back

theorem payload.exit {f} (s r) : Exit (Across.L f) s r (newMark f s r) :=
  ⟨rfl,rfl,fun h => h,payload.hot,fun h => payload.hotInfo (payload.hot.mp h)⟩

theorem blueNode.exit (pos : b=L.back (s.pos r.pivot)) (slot : s.slot r.pivot=i)
    (cold : s.slot r.center≠0) : Exit L s r (blueNode b i) :=
  ⟨pos,slot.symm,fun h => h,iff_of_false (blueNode.cold _ _) cold,fun h => (h rfl).elim⟩

theorem Work.step (d : Work L b s r) (w : Route s) (f : Exit L s r a)
    (q : NextRow r u s.nxt) (edge : s.edge r.center u.center)
    (cont : ¬s.start r.center)
    (m : Ferry L (s.pos r.minPt) (s.pos r.center) c) :
    Work L c (s.add r a) u := by
  let t := s.add r a
  have z : Tack s t := tack w.toStem d.parent
  have g := z.earlier
  have h : t.node s.nxt=a := append_node _ _ _ _
  have j := d.central
  have left := d.first
  have cen := j.right
  have neq : ¬s.start r.pivot :=
    d.shutL _ d.pivot d.shape.lt (Nat.le_refl _)
  have first : t.start s.nxt ↔ a.start := iff_of_eq (congrArg Node.start h)
  change Work L c t u
  constructor
  · rw [show t.nxt=s.nxt+1 by simp [t,add,nxt]]
    exact q.next
  · exact q.check d.ink rfl
  · intro x y v p
    rcases q.cells.mp p with p|⟨rfl,rfl,rfl⟩
    · exact z.keep (d.edge p)
    exact z.keep j
  · rw [q.pivot];exact z.keep edge
  · exact q.last
  · rw [q.minPt,g.slot left (below left)];exact d.zero
  · rw [q.minPt,q.pivot]
    exact g.shut (below cen) (d.shutL.join (shut.single w.toStem j cont))
  · rw [q.first,z.tip]
    exact (g.shut (below w.top) d.shutR).join (shut.single (by
      exact z.stem w.toStem (by rw [h];exact d.follows w _ (f.pos.trans d.ferry.top) f.slot)
        (fun y => (f.cont (first.mp y)).elim)) z.edge (mt first.mp f.cont))
  · rw [q.minPt,q.first,g.start left (below left)]
    exact fun o => g.shut (below d.head) (d.bridge o)
  · rw [z.tip,Board.hot,Board.rho,h,q.pivot]
    exact fun y => (f.pass y).1
  · rw [q.minPt,q.pivot,g.pos left (below left),g.pos cen (below cen)]
    exact m
  · intro x y v p
    rcases q.cells.mp p with p|⟨rfl,rfl,rfl⟩
    · have u := d.twin p
      have a := (d.edge p).left
      refine ⟨z.inOld u.on,?_,?_,?_⟩
      · rw [g.pos u.on (below u.on),g.pos a (below a),u.pos]
      · rw [g.slot u.on (below u.on),g.slot a (below a),u.slot]
      · rw [g.start u.on (below u.on),g.start a (below a),u.start]
    refine ⟨z.edge.right,?_,?_,?_⟩
    · rw [g.pos j.left (below j.left),Board.pos,h];exact f.pos
    · rw [g.slot j.left (below j.left),Board.slot,h];exact f.slot
    · rw [first,g.start j.left (below j.left)];exact iff_of_false f.cont neq
  · intro x y v p e
    rw [q.marks]
    rcases q.cells.mp p with p|⟨rfl,rfl,rfl⟩
    · have y' := (d.edge p).right
      rw [g.slot y' (below y')] at e
      obtain ⟨m,h⟩ := d.red p e
      rw [g.pos y' (below y')]
      exact ⟨List.mem_append_left _ m,g.ray w h (below h.on)⟩
    rw [g.slot cen (below cen)] at e
    have hot := f.hot.mpr e
    have r' : t.hot s.nxt := by rw [Board.hot,h];exact hot
    have pass := f.pass hot
    have eq : t.J s.nxt=graphOf (s.pos r.center) L.back := by rw [Board.J,h];exact pass.2
    have rho : t.rho s.nxt=r.center := by rw [Board.rho,h];exact pass.1
    rw [g.pos cen (below cen),←eq]
    exact ⟨List.mem_append_right _ (List.mem_singleton_self _),
      .one z.edge.right r' (Nat.le_of_eq rho.symm) (congrArg Line.center (append_line _ _ _ _))⟩

end IBLP.WF030

/-! ## Sibling -/
/-! The literal family enumeration satisfies the consecutive-row law. -/
namespace IBLP
open WF030
variable {r : Line} {T : List Nat} {i j n x y z : Nat}

namespace FamilyData
variable (d : FamilyData r n T)
include d

theorem rowForm (l : i≤T.length) : Complex (native n r T i) (n+i) :=
  ⟨d.rows _ l,d.largeOut l,by rw [d.count l];have := d.size;omega⟩

theorem neighbor (l : i+1≤T.length) :
    NextRow (native n r T i) (native n r T (i+1)) (n+i) := by
  have u : i≤T.length := by omega
  have f := d.rowForm u
  have g := d.rowForm l
  have jump := (d.pivotAt l).trans (d.centerAt u).symm
  have h := d.count u
  have k := d.count l
  have eq : (native n r T (i+1)).count=(native n r T i).count+1 := by omega
  have p : (native n r T (i+1)).atN ((native n r T i).count-1)=(native n r T i).pivot :=
    d.sourceAt l (by have := f.size;omega)
  have q : (native n r T (i+1)).atN (native n r T i).count=(native n r T i).center := by
    rw [←jump,Line.pivot,eq,Nat.add_sub_cancel]
  have e : (native n r T (i+1)).dst ((native n r T i).count-1)=n+i := by
    rw [d.pairedAt l (by have := f.size;omega),f.dstEnd]
  refine ⟨f,g,jump,(d.minAt l).trans (d.minAt u).symm,
    (d.headAt l).trans (d.headAt u).symm,d.parent l,?_,?_⟩
  · rw [nativeMarks _ _ l,nativeMarks _ _ u,List.range'_1_concat,List.append_assoc]
  intro x y z
  constructor
  · rintro ⟨j,a,rfl,rfl,rfl⟩
    rcases Nat.eq_or_lt_of_le (show j+1≤(native n r T i).count by omega) with b|b
    · have m : j=(native n r T i).count-1 := by omega
      exact .inr ⟨by rw [m,p],by rw [b,q],by rw [m,e]⟩
    exact .inl ⟨j,b,(d.sourceAt l (by omega)).symm,(d.sourceAt l (by omega)).symm,
      (d.pairedAt l (by omega)).symm⟩
  rintro (⟨j,a,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
  · exact ⟨j,by omega,d.sourceAt l (by omega),d.sourceAt l (by omega),d.pairedAt l (by omega)⟩
  exact ⟨(native n r T i).count-1,by have := f.size;omega,p,by rw [Nat.sub_add_cancel f.posCount];exact q,e⟩

end FamilyData

theorem familyAll (r : Line) (n : Nat) (T : List Nat) :
    family n r T=(List.range (T.length+1)).map (native n r T) := by
  by_cases e : T=[]
  · subst T;rfl
  conv => lhs;rw [family,if_neg (by simpa using e)]
  exact List.map_congr_left (fun i h => (nativeAt e (Nat.le_of_lt_succ (List.mem_range.mp h))).symm)

end IBLP

/-! ## ListRun -/
/-! Prefixes obtained by adding successive work rows. No certificate
    for the intermediate boards is built into this definition. -/
namespace IBLP.WF030
open Board
variable {s t u : Board} {m n i j x : Nat}

theorem Agrees.trans (a : Agrees s t n) (b : Agrees t u n) : Agrees s u n :=
  ⟨fun _ l => (a.common _ l).trans (b.common _ l),fun _ h l =>
    (b.node _ ((a.on l).mpr h) l).trans (a.node _ h l)⟩

noncomputable def chain (s : Board) (R : Nat → Line) (a : Board → Line → Node) :
    Nat → Board
  | 0 => s
  | i+1 =>
    let p := chain s R a i
    p.add (R i) (a p (R i))

namespace chain
variable (s : Board) (R : Nat → Line) (a : Board → Line → Node)

@[simp] theorem zero : chain s R a 0=s := rfl
theorem next (i) :
    chain s R a (i+1)=(chain s R a i).add (R i) (a (chain s R a i) (R i)) := rfl

theorem raw (i) : (chain s R a i).raw=s.raw++(List.range i).map R := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [next,add,append_raw,ih,List.range_succ,List.map_append,List.map_singleton,
      List.append_assoc]

theorem address (i) : (chain s R a i).nxt=s.nxt+i := by
  rw [nxt,raw,nxt,List.length_append,List.length_map,List.length_range];omega

theorem tip (i) : (chain s R a (i+1)).tip=s.nxt+i := by
  rw [next,add,append_tip,address]

theorem sub (l : i≤j) : Agrees (chain s R a i) (chain s R a j) (s.nxt+i) := by
  induction l with
  | refl =>
    exact ⟨fun _ _ => ⟨fun _ _ _ => rfl,fun _ _ => Iff.rfl,fun _ _ _ => rfl⟩,fun _ _ _ => rfl⟩
  | @step j h ih =>
    apply ih.trans
    rw [next]
    exact (append_agrees ..).sub (by rw [address];exact Nat.add_le_add_left h _)

theorem base (i) : Agrees s (chain s R a i) s.nxt := sub s R a (Nat.zero_le i)

theorem marked (l : i<j) : (chain s R a j).on (s.nxt+i) := by
  have h := sub s R a (show i+1≤j from l)
  rw [h.on (by omega : s.nxt+i<s.nxt+(i+1)),next,add,append_on,address]
  exact .inr rfl

theorem node (l : i<j) :
    (chain s R a j).node (s.nxt+i)=a (chain s R a i) (R i) := by
  have h := sub s R a (show i+1≤j from l)
  rw [h.node _ (marked s R a (Nat.lt_succ_self i)) (by omega),next,add,
    ←address,append_node]

theorem head (w : Stem s) (p : (R 0).father=s.tip) (q : 0<j) :
    (chain s R a j).edge s.tip s.nxt := by
  have g := sub s R a (i:=1) q
  exact (g.common s.nxt (Nat.lt_succ_self _)).edge (tack w p).edge (Nat.le_refl _)

theorem pos (m : s.on x) (i) : (chain s R a i).pos x=s.pos x := (base s R a i).pos m (below m)
theorem slot (m : s.on x) (i) : (chain s R a i).slot x=s.slot x := (base s R a i).slot m (below m)
theorem start (m : s.on x) (i) : (chain s R a i).start x ↔ s.start x :=
  (base s R a i).start m (below m)
theorem edge {y : Nat} (e : s.edge x y) (i) : (chain s R a i).edge x y :=
  ((base s R a i).common _ (below e.right)).edge e (Nat.le_refl _)

end chain

end IBLP.WF030

/-! ## Flight -/
/-! Advancing along an unsealed row family. The hypothesis for the
    earlier red steps will be discharged by induction on positions. -/
namespace IBLP.WF030
open Board Block Pos Across
noncomputable section
variable {f : Request} {s t : Board} {r u : Line} {R : Nat → Line} {m i j : Nat}

structure Stage (f : Request) (s : Board) (r : Line) : Prop where
  work : Work (L f) (Across.j f (s.pos r.pivot)) s r
  win : Gamma (carried f s r.pivot) s

theorem Liftable.advance (d : Liftable f s r) (q : NextRow r u s.nxt)
    (e : s.edge r.center u.center) (g : Gamma (carried f s r.center) (s.add r (newMark f s r))) :
    Stage f (s.add r (newMark f s r)) u := by
  have h := d.work.central.right
  have z := d.tack.earlier
  have a := d.work.step d.win.live.toRoute (payload.exit s r) q e d.cont
    (Across.ferry f d.moves (leTrans d.lower d.scope) d.inside |>
      fun x => (show Ferry (L f) (s.pos r.minPt) (s.pos r.center) (Across.j f (s.pos r.center))
        from by rw [d.first];exact x))
  constructor
  · rw [q.pivot,z.pos h (below h)];exact a
  · rw [carried,q.pivot,z.pos h (below h),z.slot h (below h)];exact g

abbrev flight (f : Request) (s : Board) (R : Nat → Line) := chain s R (newMark f)

structure Flight (f : Request) (s : Board) (R : Nat → Line) (m : Nat) : Prop where
  base : Stage f s (R 0)
  first : s.pos (R 0).minPt=δ f
  openAt : s.start ((R 0).dst 0)
  step : ∀ i, i<m → NextRow (R i) (R (i+1)) (s.nxt+i)
  edges : ∀ i, i≤m → s.edge (R i).pivot (R i).center
  cont : ∀ i, i<m → ¬s.start (R i).center
  scope : ∀ i, i<m → s.pos (R i).center<θ f

namespace Flight
variable (q : Flight f s R m)
include q

theorem firstEq (p : i≤m) : (R i).minPt=(R 0).minPt := by
  induction i with
  | zero => rfl
  | succ i ih => exact (q.step _ p).minPt.trans (ih (by omega))
theorem headEq (p : i≤m) : (R i).dst 0=(R 0).dst 0 := by
  induction i with
  | zero => rfl
  | succ i ih => exact (q.step _ p).first.trans (ih (by omega))

theorem lift (l : i≤m) (cap : s.pos (R i).center<θ f) (c : ¬s.start (R i).center)
    (p : Stage f (flight f s R i) (R i)) : Liftable f (flight f s R i) (R i) := by
  have n := (q.edges _ l).right
  refine ⟨p.work,p.win,?_,?_,?_,?_⟩
  · rw [q.headEq l,flight,chain.start _ _ _ q.base.work.head];exact q.openAt
  · rw [q.firstEq l,flight,chain.pos _ _ _ q.base.work.first];exact q.first
  · rw [flight,chain.pos _ _ _ n];exact cap
  · rw [flight,chain.start _ _ _ n];exact c

theorem stage
    (fire : ∀ i, i<m → Liftable f (flight f s R i) (R i) →
      (flight f s R i).slot (R i).center=0 →
      Gamma (carried f (flight f s R i) (R i).center) (flight f s R (i+1)))
    (l : i≤m) : Stage f (flight f s R i) (R i) := by
  induction i with
  | zero => exact q.base
  | succ i ih =>
    have a := q.lift (Nat.le_of_lt l) (q.scope i l) (q.cont i l) (ih (by omega))
    have b := q.step i l
    have e := q.edges (i+1) l
    rw [b.pivot] at e
    rw [flight,chain.next]
    apply a.advance (by rw [flight,chain.address];exact b) (chain.edge _ _ _ e i)
    by_cases hot : (flight f s R i).slot (R i).center=0
    · exact fire _ l a hot
    exact a.cold hot

theorem sound
    (fire : ∀ i, i<m → Liftable f (flight f s R i) (R i) →
      (flight f s R i).slot (R i).center=0 →
      Gamma (carried f (flight f s R i) (R i).center) (flight f s R (i+1))) :
    Complete (s.raw++(List.range (m+1)).map R) := by
  have h := q.stage fire (Nat.le_refl _)
  have g := h.work.single h.win
  rwa [flight,chain.raw,List.append_assoc,←List.map_singleton (f:=R),←List.map_append,
    ←List.range_succ] at g
end Flight

end
end IBLP.WF030

/-! ## Growth -/
/-! The marked family after testing a row which can grow.
    Its last right endpoint has the old position. Every intermediate
    endpoint has strictly smaller position, even when it is blue. -/
namespace IBLP.WF030
open Board Block Pos Across
noncomputable section
variable {f : Request} {s t : Board} {r : Line} {k : Block} {i : Nat}

structure Growth (f : Request) (s : Board) (r : Line) (k : Block) (t : Board) : Prop where
  old : Liftable f s r
  red : s.slot r.center=0
  scan : WorkScan (L f) (j f (s.pos r.pivot)) s r k t
  win : Gamma (carried f s r.pivot) t

namespace Block
abbrev countNew (k : Block) (s : Board) := (k.pad s.nxt).length
abbrev atCol (k : Block) (s : Board) (r : Line) :=
  pathAt (k.φ r.pivot) (k.pad s.nxt) (k.φ r.center)
abbrev boards (k : Block) (f : Request) (s t : Board) :=
  flight f t (k.rowAt s.nxt)
abbrev result (k : Block) (f : Request) (s t : Board) :=
  k.boards f s t (k.countNew s+1)
end Block

namespace Growth
variable (a : Growth f s r k t)
include a

theorem step (h : i≤k.countNew s) :
    t.edge (k.rowAt s.nxt i).pivot (k.rowAt s.nxt i).center := by
  rw [a.scan.pivot h,a.scan.center h];exact a.scan.arc.step h

theorem last : (k.rowAt s.nxt (k.countNew s)).center=k.φ r.center := by
  rw [a.scan.center (Nat.le_refl _)];exact pathEnd

theorem finalPos : t.pos (k.rowAt s.nxt (k.countNew s)).center=s.pos r.center := by
  rw [a.last,(a.scan.got.icon a.old.work.central.right).pos]

theorem strict (h : i<k.countNew s) :
    t.pos (k.rowAt s.nxt i).center<s.pos r.center := by
  have e := a.scan.got.icon a.old.work.central.right
  rw [←e.pos]
  apply a.scan.got.out.posLt (a.step (Nat.le_of_lt h)).right e.on _ (e.slot.trans a.red)
  rw [a.scan.center (Nat.le_of_lt h)]
  exact a.scan.arc.atLt h

theorem shut (h : i≤k.countNew s) : ¬t.start (k.rowAt s.nxt i).center := by
  have e := a.old.work.central
  have sh := a.scan.got.shut e.left e.right (Nat.le_of_lt e.lt)
    (Block.shut.single a.old.win.live.toStem e a.old.cont)
  have l := a.scan.arc.strict (i:=0) (j:=i+1) (Nat.zero_lt_succ _) (Nat.succ_le_succ h)
  rw [a.scan.center h]
  apply sh _ (a.scan.arc.step h).right l
  rcases Nat.eq_or_lt_of_le h with rfl|h
  · rw [countNew,pathEnd];exact Nat.le_refl _
  exact Nat.le_of_lt (a.scan.arc.atLt h)

theorem build : Flight f t (k.rowAt s.nxt) (k.countNew s) := by
  have p := a.scan
  have d := a.old
  have h := Nat.zero_le (k.pad s.nxt).length
  refine ⟨⟨by rw [p.same];exact p.top,
    by rw [carried,p.same,p.slot];exact a.win⟩,?_,?_,?_,fun _ => a.step,?_,?_⟩
  · rw [p.minPt h,(p.got.icon d.work.first).pos,d.first]
  · rw [p.head h,(p.got.icon d.work.head).start];exact d.start
  · intro i l
    rw [p.got.endLine];exact p.members.neighbor l
  · exact fun _ l => a.shut (Nat.le_of_lt l)
  · exact fun _ l => trans (a.strict l) d.inside

theorem upper (h : i≤k.countNew s) :
    (k.boards f s t i).pos (k.rowAt s.nxt i).center=t.pos (k.rowAt s.nxt i).center :=
  chain.pos _ _ _ (a.step h).right i

theorem earlier (h : i<k.countNew s) :
    j f ((k.boards f s t i).pos (k.rowAt s.nxt i).center)<j f (s.pos r.center) := by
  rw [a.upper (Nat.le_of_lt h)]
  exact Across.inc f (a.strict h) a.old.inside

theorem terminalPos :
    (k.boards f s t (k.countNew s)).pos (k.rowAt s.nxt (k.countNew s)).center=
      s.pos r.center := (a.upper (Nat.le_refl _)).trans a.finalPos

theorem terminalRed :
    (k.boards f s t (k.countNew s)).slot (k.rowAt s.nxt (k.countNew s)).center=0 := by
  have e : t.slot (k.rowAt s.nxt (k.countNew s)).center=0 := by
    rw [a.last,(a.scan.got.icon a.old.work.central.right).slot,a.red]
  rw [boards,flight,chain.slot _ _ _ (a.step (Nat.le_refl _)).right]
  exact e

theorem terminal
    (ih : ∀ {u : Board} {v : Line}, Liftable f u v → u.slot v.center=0 →
      j f (u.pos v.center)<j f (s.pos r.center) →
      Gamma (carried f u v.center) (u.add v (newMark f u v))) :
    Liftable f (k.boards f s t (k.countNew s)) (k.rowAt s.nxt (k.countNew s)) := by
  apply a.build.lift (Nat.le_refl _) (by rw [a.finalPos];exact a.old.inside)
    (a.shut (Nat.le_refl _))
  exact a.build.stage (fun _ l d h => ih d h (a.earlier l)) (Nat.le_refl _)

end Growth
end
end IBLP.WF030

/-! ## FamilyTrack -/
/-! Match the marked run of the new family to all physical members. -/
namespace IBLP.WF030
open Board Block Pos Across
noncomputable section
variable {f : Request} {s t : Board} {r : Line} {k : Block} {i : Nat}

namespace Growth
variable (a : Growth f s r k t)
include a

theorem resultRaw : (k.result f s t).raw=k.done s.nxt := by
  have q := a.scan.got
  rw [result,boards,flight,chain.raw,q.raw,q.split q.cap,groupEq,familyAll]

omit a in
theorem base : Agrees t (k.result f s t) t.nxt := chain.base ..

theorem head : (k.result f s t).edge t.tip (k.φ s.nxt) := by
  rw [←a.scan.got.endLine]
  exact chain.head _ _ _ a.scan.got.out.toStem a.scan.top.parent (Nat.zero_lt_succ _)

theorem tip : (k.result f s t).tip=k.φ s.nxt+k.countNew s := by
  rw [result,boards,flight,chain.tip,a.scan.got.endLine]

theorem presence (h : i≤k.countNew s) : (k.result f s t).on (k.φ s.nxt+i) := by
  rw [←a.scan.got.endLine]
  exact chain.marked _ _ _ (Nat.lt_succ_of_le h)

theorem node (h : i≤k.countNew s) :
    (k.result f s t).node (k.φ s.nxt+i)=
      payload f t (k.atCol s r i) (k.atCol s r (i+1)) := by
  have e := a.step h
  rw [←a.scan.got.endLine,result,boards,flight,chain.node _ _ _ (Nat.lt_succ_of_le h),
    newMark,payload,chain.pos _ _ _ e.left,chain.slot _ _ _ e.left,chain.slot _ _ _ e.right,
    chain.pos _ _ _ e.right,a.scan.pivot h,a.scan.center h]
  rfl

theorem initial :
    (k.result f s t).node (k.φ s.nxt) =
      payload f t (k.φ r.pivot) (k.atCol s r 1)  := by
  have u := a.node (Nat.zero_le _)
  rw [Nat.add_zero,atCol,pathZero] at u
  exact u

abbrev source (f : Request) (s : Board) (r : Line) := s.add r (newMark f s r)

theorem icon : Icon (source f s r) (k.result f s t) s.nxt (k.φ s.nxt) := by
  have z := a.scan.got.icon a.old.work.pivot
  refine ⟨a.head.right,?_,?_,?_⟩
  · rw [Board.pos,Board.pos,a.initial,source,add,append_node]
    exact congrArg (j f) z.pos
  · rw [Board.slot,Board.slot,a.initial,source,add,append_node];exact z.slot
  · rw [Board.start,Board.start,a.initial,source,add,append_node];exact Iff.rfl

theorem before : (source f s r).hot s.nxt ∧ (source f s r).rho s.nxt=r.center ∧
    (source f s r).J s.nxt=graphOf (s.pos r.center) (j f) := by
  rw [Board.hot,Board.rho,Board.J,source,add,append_node]
  exact ⟨payload.hot.mpr a.red,payload.hotInfo a.red⟩

theorem width : k.width (source f s r) (k.result f s t) s.nxt=k.countNew s := by
  have w := a.old.work.central
  rw [widthHot a.before.1,a.before.2.1,a.scan.got.change w.right
    (Nat.lt_of_le_of_lt (Nat.zero_le _) w.lt) a.old.tack.earlier base,
    ←a.scan.pad]

theorem side : k.side s.nxt=k.atCol s r := by
  rw [Block.side,a.scan.scan.row]

theorem colPos (h : i≤k.countNew s+1) :
    (k.result f s t).pos (k.atCol s r i)=t.pos (k.atCol s r i) :=
  (base (k:=k) (s:=s) (t:=t) (f:=f)).pos (a.scan.arc.atOn h) (below (a.scan.arc.atOn h))

theorem colSlot (h : i≤k.countNew s+1) :
    (k.result f s t).slot (k.atCol s r i)=t.slot (k.atCol s r i) :=
  (base (k:=k) (s:=s) (t:=t) (f:=f)).slot (a.scan.arc.atOn h) (below (a.scan.arc.atOn h))

theorem beforeEnd (h : i≤k.countNew s) :
    t.pos (k.atCol s r i)<s.pos r.center := by
  have g := a.scan.got.icon a.old.work.central.right
  rw [←g.pos]
  exact a.scan.got.out.posLt (a.scan.arc.step h).left g.on
    (a.scan.arc.atLt h) (g.slot.trans a.red)

omit a in
theorem colEnd : k.atCol s r (k.countNew s+1)=k.φ r.center := pathEnd

theorem atMost (h : i≤k.countNew s) :
    t.pos (k.atCol s r (i+1))≤s.pos r.center := by
  rcases Nat.eq_or_lt_of_le h with q|q
  · rw [q,colEnd,(a.scan.got.icon a.old.work.central.right).pos]
    exact leRefl _
  exact leOfLt (a.beforeEnd q)

end Growth
end
end IBLP.WF030

/-! ## GrowthReply -/
/-! Check every outgoing tag in the reply, and close the invariant
    under one arbitrary admissible query. -/
namespace IBLP.WF030
open Board Block Pos Across
noncomputable section
variable {f : Request} {s t u : Board} {r : Line} {k : Block} {i : Nat} {b : Rank}
namespace Growth
variable (a : Growth f s r k t)
include a

theorem run : k.RunHot (source f s r) (k.result f s t) s.nxt := by
  constructor
  · exact .inr a.width
  · rw [a.width];exact fun _ => a.presence
  · rw [a.width]
    intro i _ h
    rw [a.side,a.colSlot (Nat.le_succ_of_le h),a.colPos (Nat.le_succ_of_le h),
      Board.start,Board.slot,Board.pos,Board.pos,a.node h,a.before.2.2]
    exact ⟨fun e => e,rfl,a.beforeEnd h,rfl⟩
  · rw [a.width]
    intro i h
    rw [a.side,a.colSlot (Nat.succ_le_succ h),Board.hot,a.node h]
    exact payload.hot
  · rw [a.width]
    intro i h
    rw [a.side,a.colPos (Nat.succ_le_succ h),a.before.2.1,a.before.2.2,
      Board.hot,Board.rho,Board.J,a.node h]
    intro e
    obtain ⟨d,g⟩ := payload.hotInfo (f:=f) (x:=k.atCol s r i) (payload.hot.mp e)
    rw [d,g,graphInitial (a.atMost h)]
    rcases Nat.eq_or_lt_of_le h with eq|lt
    · subst i
      rw [if_neg (Nat.lt_irrefl _),colEnd];exact ⟨rfl,rfl⟩
    rw [if_pos lt];exact ⟨rfl,rfl⟩

theorem reply (h : k.Gate (source f s r)) (live : Live (k.result f s t)) :
    Reply (source f s r) k (k.result f s t) := by
  have len : (source f s r).raw.length=s.nxt := by simp [source,add,nxt]
  apply a.scan.got.reassemble a.old.tack base a.head a.icon a.old.live live h
  · rw [len];exact a.resultRaw
  · rw [len];exact a.scan.got.hits.extend a.scan.hit
  · rw [a.width];exact a.tip
  · exact fun _ => a.run
  · exact fun cold => (cold a.before.1).elim

omit a in
theorem receive (d : Liftable f s r) (hot : s.slot r.center=0)
    (q : Ask (source f s r) b u k) (g : Gamma b u) :
    ∃ t, Growth f s r k t := by
  have e : (source f s r).rank s.nxt=carried f s r.pivot := by
    rw [source,add,Board.rank,append_node];rfl
  obtain ⟨t,w,p⟩ := q.receive g d.tack d.live (by rw [e];exact d.win)
  rw [e] at w
  exact ⟨t,d,hot,d.work.scan d.live.toRoute q.gate p,w⟩
end Growth

end
end IBLP.WF030

/-! ## Grow -/
/-! # Attachment with growth
    Induct on the right bound. The invariant remembers only the last
    usable row and its already winning prefix. -/
namespace IBLP.WF030
open Board Block Pos Across
noncomputable section
variable {f : Request} {s t : Board} {r : Line} {b : Pos}

def Growing (f : Request) (b : Pos) (t : Board) :=
  ∃ s r, Liftable f s r ∧ s.slot r.center=0 ∧ j f (s.pos r.center)=b ∧
    t=Growth.source f s r

theorem Growing.live (p : Growing f b t) : Live t := by
  obtain ⟨_,_,d,_,_,rfl⟩ := p
  exact d.live

theorem Growing.room (p : Growing f b t) : InsideB (b,0) t := by
  obtain ⟨_,_,d,h,rfl,rfl⟩ := p
  exact d.room h

theorem Growing.gamma (f : Request) (b : Pos) :
    ∀ {t}, Growing f b t → Gamma (b,0) t := by
  induction b using Pos.wf.induction with
  | h b ih =>
    intro t p
    apply Gamma.intro (Growing f b) (fun _ w => w.live) _ p.room p
    rintro t ⟨s,r,d,red,eq,rfl⟩ c u k q g
    obtain ⟨v,a⟩ := Growth.receive d red q g
    have term := a.terminal (by
      intro u w z m h
      have w' := ih _ (show j f (u.pos w.center)<b by rw [←eq];exact h)
        ⟨u,w,z,m,rfl,rfl⟩
      rw [carried,m]
      exact w')
    have next : Growing f b (k.result f s v) :=
      ⟨_,_,term,a.terminalRed,(congrArg (j f) a.terminalPos).trans eq,
        chain.next v (k.rowAt s.nxt) (newMark f) (k.countNew s)⟩
    exact ⟨_,a.reply q.gate next.live,.inl next⟩

theorem Liftable.gamma (d : Liftable f s r) :
    Gamma (carried f s r.center) (s.add r (newMark f s r)) := by
  by_cases h : s.slot r.center=0
  · rw [carried,h]
    exact Growing.gamma f _ ⟨s,r,d,h,rfl,rfl⟩
  exact d.cold h

theorem Flight.complete {R : Nat → Line} {m} (h : Flight f s R m) :
    Complete (s.raw++(List.range (m+1)).map R) :=
  h.sound (fun _ _ d _ => d.gamma)

end
end IBLP.WF030

/-! ## Stair -/
/-! A sealed staircase. Its first row will be marked. Every row is
    present in the table, with its own genuine stars and pointers. -/
namespace IBLP.WF030
open Board Pos Block
variable {s t : Board} {r : Line} {a u m n i j x y b : Nat} {R : Nat → Line}

def deck (R : Nat → Line) (m : Nat) := (List.range (m+1)).map R
def rest (R : Nat → Line) (m : Nat) := (List.range' 1 m).map R

theorem deck_eq (R : Nat → Line) (m : Nat) : deck R m=R 0::rest R m := by
  rw [deck,List.range_eq_range',List.range'_succ];rfl
@[simp] theorem deck_length (R m) : (deck R m).length=m+1 := by simp [deck]

structure Start (s : Board) (a u : Nat) (r : Line) : Prop where
  form : Complex r s.nxt
  two : r.count=2
  min : r.minPt=a
  piv : r.pivot=u
  head : r.dst 0=s.tip
  ink : r.marks=[]

structure Stair (s : Board) (a u m : Nat) (R : Nat → Line) : Prop where
  edge : s.edge a u
  start : Start s a u (R 0)
  steps : ∀ i, i<m → NextRow (R i) (R (i+1)) (s.nxt+i)
  central : ∀ i, i≤m → s.edge (R i).pivot (R i).center
  endAt : (R m).center=s.tip

theorem Start.parent (p : Start s a u r) : r.father=s.tip := by
  rw [←p.form.dstFather p.form.size,p.two];exact p.head

theorem Start.only (p : Start s a u r) (c : Cell r x y b) : x=a ∧ y=u ∧ b=s.tip := by
  obtain ⟨i,l,rfl,rfl,rfl⟩ := c
  rw [p.two] at l
  rw [show i=0 by omega]
  refine ⟨p.min,?_,p.head⟩
  have e := p.piv
  rw [Line.pivot,p.two] at e;exact e

namespace Stair
variable (d : Stair s a u m R)
include d

theorem form (l : i≤m) : Complex (R i) (s.nxt+i) := by
  cases i with
  | zero => exact d.start.form
  | succ i => exact (d.steps i l).next

theorem min (l : i≤m) : (R i).minPt=a := by
  induction i with
  | zero => exact d.start.min
  | succ i ih => exact (d.steps i l).minPt.trans (ih (by omega))

theorem head (l : i≤m) : (R i).dst 0=s.tip := by
  induction i with
  | zero => exact d.start.head
  | succ i ih => exact (d.steps i l).first.trans (ih (by omega))

theorem marks (l : i≤m) : (R i).marks=List.range' s.nxt i := by
  induction i with
  | zero => exact d.start.ink
  | succ i ih => rw [(d.steps i l).marks,ih (by omega),List.range'_1_concat]

theorem cell (l : i≤m) :
    Cell (R i) x y b ↔ x=a ∧ y=u ∧ b=s.tip ∨
      ∃ j, j<i ∧ x=(R j).pivot ∧ y=(R j).center ∧ b=s.nxt+j := by
  induction i with
  | zero =>
    refine ⟨fun c => .inl (d.start.only c),?_⟩
    rintro (⟨rfl,rfl,rfl⟩|⟨_,h,_⟩)
    · have e := d.start.form.start
      have p := d.start.only e
      rwa [p.1,p.2.1,p.2.2] at e
    omega
  | succ i ih =>
    rw [(d.steps i l).cells,ih (by omega)]
    constructor
    · rintro ((a|⟨j,h,b⟩)|v)
      · exact .inl a
      · exact .inr ⟨j,by omega,b⟩
      exact .inr ⟨i,Nat.lt_succ_self _,v⟩
    rintro (a|⟨j,h,e⟩)
    · exact .inl (.inl a)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|q
    · exact .inr e
    exact .inl (.inr ⟨_,q,e⟩)

theorem piv (l : i≤m) : s.on (R i).pivot := (d.central i l).left
theorem cen (l : i≤m) : s.on (R i).center := (d.central i l).right

theorem earlier (l : i<m) : (R i).center<s.tip := by
  have v := (d.central (i+1) l).lt
  rw [(d.steps i l).pivot] at v
  have lt := (d.form (i:=i+1) l).centerLe
  rw [d.head l] at lt;omega

theorem after (l : i≤m) : a<(R i).center := by
  have h := (d.form l).lt
  rw [d.min l] at h
  exact Nat.lt_trans h (d.central _ l).lt

theorem pivotBefore (l : i≤m) : (R i).pivot<s.tip := by
  have h := (d.form l).pivotHead
  rwa [d.head l] at h

theorem lt : u<s.tip := by
  have h := d.pivotBefore (Nat.zero_le _)
  rwa [d.start.piv] at h

theorem lastEq : (R m).count=(R m).period := by
  rcases (d.form (Nat.le_refl _)).spanMid with z|z
  · exact z
  have a := (d.form (Nat.le_refl _)).centerHead z
  rw [d.endAt,d.head (Nat.le_refl _)] at a;omega

theorem references (l : i≤m) (w : Stem s) (p : x∈(R i).pts) (lt : x<s.nxt) :
    s.on x := by
  have h := d.form l
  rw [h.splitPoints h.large] at p
  rcases List.mem_append.mp p with p|p
  · rcases List.mem_append.mp p with p|p
    · rcases Nat.eq_or_lt_of_le (h.leftLe p) with eq|q
      · rw [eq];exact d.piv l
      obtain ⟨_,_,c⟩ := h.leftExists p q
      rcases (d.cell l).mp c with ⟨rfl,_⟩|⟨j,b,rfl,_⟩
      · exact d.edge.left
      exact d.piv (by omega)
    rw [(h.partsOf h.large p).1];exact d.cen l
  rw [h.rightEq] at p
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp p
  have e := List.mem_range.mp mj
  by_cases z : j=(R i).count-1
  · rw [z,h.dstEnd] at lt;omega
  have c := Cell.atIndex (r:=R i) (i:=j) (by omega)
  rcases (d.cell l).mp c with ⟨_,_,a⟩|⟨_,_,_,_,a⟩
  · rw [a];exact w.top
  omega

end Stair
end IBLP.WF030

/-! ## Seat -/
/-! The sealed reading uses the first row only. In the unsealed reading
    this row has the single pair a ↦ H before its pivot. -/
namespace IBLP.WF030
open Board Pos Block
variable {s t : Board} {r : Line} {a u m n i j x y b : Nat} {R : Nat → Line}
  {z : Pos} {op : Request} {L : Slice op}

theorem deckAt (X : Diagram) (R : Nat → Line) (h : i≤m) :
    line (X++deck R m) (X.length+1+i)=R i := by
  rw [line,Nat.add_right_comm X.length 1 i,Nat.add_sub_cancel,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    deck,List.getElem?_map,List.getElem?_range (Nat.lt_succ_of_le h)];rfl

theorem Stair.silent (d : Stair s a u m R)
    (g : Gamma (z,i+1) s) (p : s.pos s.tip=z) (sl : s.slot s.tip=i)
    (cold : ¬s.hot s.tip) (ok : Complete (s.raw++deck R m)) :
    Silent s (R 0) (rest R m) (blueNode z (i+1)) := by
  let t := s.append (R 0) (rest R m) (blueNode z (i+1))
  have a : Tack s t := tack g.live.toStem d.start.parent
  have eq : t.raw=s.raw++deck R m := by rw [deck_eq];rfl
  have r : Route t := by
    apply a.route g.live.toRoute
    · rw [show t.node s.nxt=blueNode z (i+1) from append_node _ _ _ _]
      exact .inr ⟨p,by change i+1=s.slot s.tip+1;rw [sl]⟩
    · rw [Board.start,show t.node s.nxt=blueNode z (i+1) from append_node _ _ _ _]
      exact fun h => False.elim h
    · exact fun h => (cold h).elim
    · rw [Board.hot,show t.node s.nxt=blueNode z (i+1) from append_node _ _ _ _]
      exact fun h => (h rfl).elim
  have cov : Covers t := by
    apply a.covers g.live
    intro j l h
    rw [eq,List.length_append,deck_length] at h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    unfold nxt at h
    rw [eq,nxt,deckAt _ _ (by omega)]
    exact fun _ => d.references (by omega) g.live.toStem
  rw [←eq] at ok
  exact ⟨g,⟨⟨r,cov,ok.sound⟩,ok.indexed⟩,d.start.parent,blueNode.cold _ _⟩

theorem Start.retarget (d : Start s a u r) (raw : t.raw=s.raw) (tip : t.tip=s.tip) :
    Start t a u r :=
  ⟨by rw [nxt,raw];exact d.form,d.two,d.min,d.piv,d.head.trans tip.symm,d.ink⟩

theorem Start.work (d : Start s a u r) (w : Route s) (m : s.edge a u)
    (central : s.edge r.pivot r.center) (zero : s.slot a=0) (one : s.slot u=1)
    (flag : s.start s.tip ↔ s.start a) (cold : ¬s.hot s.tip)
    (bridge : ¬s.start a → Block.shut s a s.tip)
    (flat : Ferry L (s.pos a) (s.pos u) z) (p : s.pos s.tip=z) (endZero : s.slot s.tip=0) :
    Work L z s r := by
  have blue : ¬s.start u := fun h => Nat.one_ne_zero (one.symm.trans (w.begins m.right h))
  have same := (w.prev m.right (by rw [one];decide)).2.1
  rw [m.qeq] at same
  refine ⟨d.form,.noMarks d.ink,?_,central,d.parent,by rw [d.min,zero],
    by rw [d.min,d.piv];exact Block.shut.single w.toStem m blue,?_,?_,fun h => (cold h).elim,
    by rw [d.min,d.piv];exact flat,?_,?_⟩
  · intro x y v c
    obtain ⟨rfl,rfl,_⟩ := d.only c
    exact m
  · rw [d.head];exact fun _ _ l h => (Nat.not_le_of_lt l h).elim
  · rw [d.min,d.head];exact bridge
  · intro x y v c
    obtain ⟨rfl,rfl,rfl⟩ := d.only c
    exact ⟨w.top,by rw [same,flat.top,p],endZero.trans zero.symm,flag⟩
  · intro x y v c h
    obtain ⟨_,rfl,_⟩ := d.only c
    exact (Nat.one_ne_zero (one.symm.trans h)).elim

end IBLP.WF030

/-! ## UpperStair -/
/-! The A-staircase. Unseal at the common head after the vertical
    reflection. The final center need not be in the domain of j. -/
namespace IBLP.WF030
open Board Block Pos Across
variable {s t : Board} {F : Pos → Pos} {b : Pos} {o : Prop} {q : Rank}
  {a u m i j : Nat} {R : Nat → Line}

structure Reread (s t : Board) (F : Pos → Pos) (b : Pos) (o : Prop) : Prop where
  src : Route s
  raw : t.raw=s.raw
  tip : t.tip=s.tip
  sub : ∀ {i}, t.on i → s.on i
  edge : ∀ {i j}, s.edge i j → t.edge i j
  pos : ∀ {i}, s.on i → i<s.tip → t.pos i=F (s.pos i)
  slot : ∀ {i}, s.on i → i<s.tip → t.slot i=s.slot i
  start : ∀ {i}, s.on i → i<s.tip → (t.start i ↔ s.start i)
  stop : t.node t.tip=⟨b,0,o,none⟩

theorem reread (w : Route s) (g : Gamma q (s.push F)) (b : Pos) (o : Prop) :
    Reread s (promote (s.push F) b o) F b o := by
  have p := promoteCommon (s.push F) b o
  exact ⟨w,rfl,rfl,fun h => h.1,fun h => p.edge ((SameForm.mapped s F).edge.mpr h) (w.max h.right),
    fun m l => p.pos m l,fun m l => p.slot m l,fun m l => p.start m l,
    promoteLast g.live.toStem _ _⟩

namespace Reread
variable (r : Reread s t F b o)
include r

theorem endPos : t.pos t.tip=b := congrArg Node.pos r.stop
theorem endSlot : t.slot t.tip=0 := congrArg Node.slot r.stop
theorem flag : t.start t.tip ↔ o := iff_of_eq (congrArg Node.start r.stop)
theorem cold : ¬t.hot t.tip := by rw [Board.hot,r.stop];exact fun h => h rfl

end Reread

structure ASeat (s : Board) (a u m : Nat) (R : Nat → Line) : Prop extends Stair s a u m R where
  win : Gamma (.top,1) s
  pos : s.pos s.tip=.top
  slot : s.slot s.tip=0
  cold : ¬s.hot s.tip
  base : s.pos a=.k
  startAt : s.start a
  one : s.slot u=1
  cont : shut s a s.tip

namespace ASeat
variable (h : ASeat s a u m R)
include h

theorem flight {f} (d : Reread s t (L f).cut .k True) (w : Gamma (.k,1) t)
    (p : Gamma (θ f,1) (s.push (L f).cut)) (ad : Adequate (L f)) :
    Flight f t R m := by
  have l := h.lt
  have e := h.edge
  have b := Nat.lt_trans e.lt l
  have pos : s.pos u=.k := by
    have q := (d.src.prev e.right (by rw [h.one];decide)).2.1
    rw [e.qeq] at q;exact q.symm.trans h.base
  have ka : t.pos a=δ f := by rw [d.pos e.left b,h.base]
  have ku : t.pos u=δ f := by rw [d.pos e.right l,pos]
  have openA := (d.start e.left b).mpr h.startAt
  have start := h.start.retarget d.raw d.tip
  have init : Work (L f) .k t (R 0) := by
    apply start.work w.live.toRoute (d.edge e) (d.edge (h.central 0 (Nat.zero_le _)))
    · rw [d.slot e.left b];exact d.src.begins e.left h.startAt
    · rw [d.slot e.right l,h.one]
    · exact iff_of_true (d.flag.mpr trivial) openA
    · exact d.cold
    · exact fun no => (no openA).elim
    · rw [ka,ku,←Across.rise f]
      exact Across.ferry f ad (leRefl _) (Across.gap _)
    · exact d.endPos
    exact d.endSlot
  have high : Across.j f (t.pos (R 0).pivot)=.k := by rw [h.start.piv,ku,Across.rise]
  refine ⟨⟨by rw [high];exact init,by
    rw [carried,high,h.start.piv,d.slot e.right l,h.one];exact w⟩,
    by rw [h.start.min,ka],by rw [start.head];exact d.flag.mpr trivial,
    ?_,fun i q => d.edge (h.central i q),?_,?_⟩
  · intro i hi
    rw [nxt,d.raw];exact h.steps _ hi
  · intro i hi
    have r := h.cen (Nat.le_of_lt hi)
    rw [d.start r (h.earlier hi)]
    exact h.cont _ r (h.after (Nat.le_of_lt hi)) (d.src.max r)
  · intro i hi
    have r := h.cen (Nat.le_of_lt hi)
    have y : (s.push (L f).cut).pos s.tip=θ f := by rw [push_pos,h.pos]
    rw [d.pos r (h.earlier hi),←y]
    exact p.live.posLt (show (s.push (L f).cut).on _ from r) p.live.top
      (h.earlier hi) h.slot

theorem complete : Complete (s.raw++deck R m) := by
  obtain ⟨f,ad,_,p⟩ := vertical h.win
  have up := p.red (by rw [push_tip,push_slot,h.slot]) (y:=.k)
    (by rw [push_tip,push_pos,h.pos];exact leOfLt (Across.below f))
  exact (h.flight (reread h.win.live.toRoute p .k True) up p ad).complete

theorem silent : Silent s (R 0) (rest R m) (blueNode .top 1) :=
  h.toStair.silent h.win h.pos h.slot h.cold h.complete

end ASeat
end IBLP.WF030

/-! ## BlueStair -/
/-! The B-staircase after horizontal reflection. All intermediate
    centers are blue. No extension of a graph is needed. -/
namespace IBLP.WF030
open Board Block Pos
noncomputable section
variable {s t : Board} {r : Line} {a u m i x y j : Nat} {R : Nat → Line}
  {z b c : Pos} {op : Request} {L : Slice op}

theorem Board.Stem.samePos (w : Stem s) (a' : s.on a) (m : s.on i) (lo : a≤i)
    (p : s.pos a=b) (q : s.pos s.tip=b) : s.pos i=b := by
  have h := w.mono a' m lo
  have e := w.mono m w.top (w.max m)
  rw [p] at h;rw [q] at e
  rcases e with z|z
  · exact z
  exact (irrefl b (leLt h z)).elim

theorem Board.Stem.sameSlot (w : Stem s) (e : s.edge i j) (l : s.pos i=s.pos j) :
    s.slot j=s.slot i+1 := by
  rcases w.follow e with p|p
  · exact (irrefl _ (ltLe p.1 (.inl l.symm))).elim
  exact p.2

theorem Reread.continues {F : Pos → Pos} (d : Reread s t F b False)
    (h : Block.shut s a s.tip) : Block.shut t a t.tip := by
  intro i m lo hi
  rcases Nat.eq_or_lt_of_le hi with rfl|l
  · exact d.flag.mp
  rw [d.tip] at l hi
  exact mt (d.start (d.sub m) l).mp (h _ (d.sub m) lo hi)

structure BlueFlight (L : Slice op) (c b : Pos) (t : Board) (R : Nat → Line) (m : Nat) :
    Prop where
  base : Work L b t (R 0)
  win : Gamma (b,t.slot (R 0).pivot) t
  ferry : Ferry L c c b
  steps : ∀ i, i<m → NextRow (R i) (R (i+1)) (t.nxt+i)
  central : ∀ i, i≤m → t.edge (R i).pivot (R i).center
  left : ∀ i, i≤m → t.on (R i).minPt ∧ t.pos (R i).minPt=c
  pos : ∀ i, i≤m → t.pos (R i).pivot=c
  cont : ∀ i, i<m → ¬t.start (R i).center

def blueExit (b : Pos) (s : Board) (r : Line) := blueNode b (s.slot r.pivot)

namespace BlueFlight
variable (d : BlueFlight L c b t R m)
include d

theorem stage (l : i≤m) :
    let s := chain t R (blueExit b) i
    Work L b s (R i) ∧ Gamma (b,s.slot (R i).pivot) s := by
  induction i with
  | zero => exact ⟨d.base,d.win⟩
  | succ i ih =>
    let s := chain t R (blueExit b) i
    obtain ⟨p,w⟩ := ih (by omega)
    have q := d.steps i l
    have e := d.central i (Nat.le_of_lt l)
    have h := d.central (i+1) l
    have z := d.pos (i+1) l
    rw [q.pivot] at h z
    have a : s.pos (R i).pivot=c :=
      (chain.pos _ _ _ e.left i).trans (d.pos _ (Nat.le_of_lt l))
    have y : s.pos (R i).center=c := (chain.pos _ _ _ e.right i).trans z
    have v : s.slot (R i).center=s.slot (R i).pivot+1 :=
      w.live.sameSlot p.central (a.trans y.symm)
    have blue : s.slot (R i).center≠0 := by omega
    have g : Exit L s (R i) (blueExit b s (R i)) :=
      blueNode.exit (by rw [a,d.ferry.top]) rfl blue
    have small : prior (b,s.slot (R i).pivot) (b,s.slot (R i).center) :=
      .inr ⟨rfl,by change s.slot _ < s.slot _;omega⟩
    have live := p.stable w rfl blue small
    have A := d.left _ (Nat.le_of_lt l)
    have pos : s.pos (R i).minPt=c := (chain.pos _ _ _ A.1 i).trans A.2
    have hl : ¬s.start (R i).center := mt (chain.start _ _ _ e.right i).mp (d.cont _ l)
    have rel : NextRow (R i) (R (i+1)) s.nxt := by unfold s;rw [chain.address];exact q
    have b' := p.step w.live.toRoute g rel (chain.edge _ _ _ h i) hl
      (c:=b) (by rw [pos,y];exact d.ferry)
    refine ⟨b',?_⟩
    have n : s.on (R i).center := p.central.right
    have eq := (append_agrees s (R i) [] (blueExit b s (R i))).slot n (below n)
    change Gamma (b,(s.add (R i) (blueExit b s (R i))).slot (R (i+1)).pivot) _
    rw [q.pivot,add,eq]
    exact live

theorem complete : Complete (t.raw++deck R m) := by
  obtain ⟨p,w⟩ := d.stage (Nat.le_refl _)
  have z := p.single w
  rwa [chain.raw,List.append_assoc,←List.map_singleton (f:=R),←List.map_append,←List.range_succ] at z
end BlueFlight

end
end IBLP.WF030

/-! ## LowerStair -/
/-! Unsealing a B staircase. Its length is not needed in the bound. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t : Board} {a u m i x y j : Nat} {R : Nat → Line}
  {b : Pos} {op : Request} {L : Slice op}

structure BSeat (b : Pos) (i : Nat) (s : Board) (a u m : Nat) (R : Nat → Line) :
    Prop extends Stair s a u m R where
  win : Gamma (b,i+1) s
  big : b=.k ∨ b=.top
  pos : s.pos s.tip=b
  slot : s.slot s.tip=i
  cold : ¬s.hot s.tip
  base : s.pos a=b
  zero : s.slot a=0
  shutAt : ¬s.start a
  cont : shut s a s.tip

namespace BSeat
variable (h : BSeat b i s a u m R)
include h

theorem same (l : s.on x) (a' : a≤x) : s.pos x=b :=
  h.win.live.samePos h.edge.left l a' h.base h.pos

theorem second : s.pos u=b := h.same h.edge.right (Nat.le_of_lt h.edge.lt)
theorem one : s.slot u=1 := by
  rw [h.win.live.sameSlot h.edge (h.base.trans h.second.symm),h.zero]
theorem high : s.slot s.tip≠0 := by
  intro z
  have l := h.win.live.posLt h.edge.right h.win.live.top h.lt z
  rw [h.second,h.pos] at l;exact irrefl _ l

theorem flight (d : Reread s t L.cut b False) (w : Gamma (b,1) t)
    (flat : L.Flat b) (ad : Adequate L) : BlueFlight L (L.cut b) b t R m := by
  have e := h.edge
  have l := h.lt
  have p := Nat.lt_trans e.lt l
  have a0 : t.pos a=L.cut b := by rw [d.pos e.left p,h.base]
  have u0 : t.pos u=L.cut b := by rw [d.pos e.right l,h.second]
  have start := h.start.retarget d.raw d.tip
  have one : t.slot u=1 := by rw [d.slot e.right l,h.one]
  have f := flat.ferry ad (leRefl _)
  have init := start.work w.live.toRoute (d.edge e)
    (d.edge (h.central 0 (Nat.zero_le _))) (by rw [d.slot e.left p,h.zero]) one
    (iff_of_false d.flag.mp (mt (d.start e.left p).mp h.shutAt)) d.cold
    (fun _ => d.continues h.cont) (by rw [a0,u0];exact f) d.endPos d.endSlot
  refine ⟨init,by rw [h.start.piv,one];exact w,f,?_,fun _ l => d.edge (h.central _ l),?_,?_,?_⟩
  · intro j q
    rw [nxt,d.raw];exact h.steps _ q
  · intro j q;rw [h.min q];exact ⟨(d.edge e).left,a0⟩
  · intro j q
    have lt := (h.form q).lt
    rw [h.min q] at lt
    rw [d.pos (h.piv q) (h.pivotBefore q),h.same (h.piv q) (Nat.le_of_lt lt)]
  · intro j q
    have z := h.cen (Nat.le_of_lt q)
    rw [d.start z (h.earlier q)]
    exact h.cont _ z (h.after (Nat.le_of_lt q)) (d.src.max z)

theorem complete : Complete (s.raw++deck R m) := by
  obtain ⟨f,L,ad,flat,_,p⟩ := horizontal h.win h.big
  have up : Gamma (b,1) (promote (s.push L.cut) b False) :=
    p.blue (by rw [push_tip,push_slot];exact h.high)
      (by rw [push_tip,push_pos,h.pos];exact flat.2.1)
  exact (h.flight (reread h.win.live.toRoute p b False) up flat ad).complete

theorem silent : Silent s (R 0) (rest R m) (blueNode b (i+1)) :=
  h.toStair.silent h.win h.pos h.slot h.cold h.complete
end BSeat
end IBLP.WF030

/-! ## Survey -/
/-! A test of the marked first row also scans all the rest of its seat.
    Every interior star is high and has a one-step chase. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t : Board} {k : Block} {a u m i l x y b : Nat} {R : Nat → Line} {v : Node}

structure Survey (k : Block) (s t : Board) (a u m : Nat) (R : Nat → Line) :
    Prop extends Stair s a u m R where
  got : Receipt s k t
  one : s.slot u=1
  cold : ¬s.hot s.tip
  sub : s.raw++deck R m <+: k.X.dropLast

theorem Stair.survey (d : Stair s a u m R) (g : k.Gate (s.append (R 0) (rest R m) v))
    (p : k.Receipt s t) (h : s.slot u=1) (z : ¬s.hot s.tip) : Survey k s t a u m R :=
  ⟨d,p,h,z,by rw [deck_eq];exact g.sub⟩

namespace Survey
variable (d : Survey k s t a u m R)
include d

theorem limit : s.nxt+m<k.X.length := by
  have l := d.sub.length_le
  rw [List.length_append,deck_length,List.length_dropLast] at l
  unfold nxt;omega

theorem high (i : Nat) : k.P≤s.nxt+i := Nat.le_trans d.got.cap (Nat.le_add_right _ _)

theorem row (h : i≤m) : k.row (s.nxt+i)=R i := by
  have e : s.nxt+i≤(s.raw++deck R m).length := by
    rw [List.length_append,deck_length,nxt];omega
  exact (lineInitial (d.sub.trans (List.dropLast_prefix _)) e
    (by unfold nxt;omega)).trans (deckAt _ _ h)

theorem scan (h : i≤m) : k.InScan (s.nxt+i) (R i) :=
  ⟨d.got.toSetUp,d.high _,by have := d.limit;omega,d.row h,d.form h⟩

theorem startEdge : t.edge (k.φ a) (k.φ u) :=
  d.got.edge d.edge (d.got.short d.edge (by rw [d.one];decide))

theorem endAt' : t.tip=k.φ s.tip := d.got.cold d.cold

theorem plate (i) : t.raw <+: k.front (s.nxt+i) := by
  rw [d.got.raw]
  exact d.got.toSetUp.prior d.got.cap (Nat.le_add_right _ _)

theorem startEmpty (p : i≤m) : k.fill (s.nxt+i) s.tip=[] := by
  have h := (d.scan p).firstEmpty
  rwa [d.head p] at h

theorem direct (h : i≤m) (p : l<i) :
    (s.nxt+l)∈(R i).marks ∧
    Strand (line k.X) ((k.row (s.nxt+i)).paired (s.nxt+l)) (s.nxt+l) (s.nxt+l) := by
  have q := d.form h
  have a : Cell (R i) (R l).pivot (R l).center (s.nxt+l) :=
    (d.cell h).mpr (.inr ⟨l,p,rfl,rfl,rfl⟩)
  rw [d.marks h,d.row h,a.paired q.toShape]
  have o := below (d.piv (i:=l) (by omega))
  exact ⟨List.mem_range'_1.mpr (by omega),.last (by omega) (congrArg Line.pivot (d.row (by omega)))⟩

theorem retained (h : i≤m) (p : l<i) : k.kept (s.nxt+i) (s.nxt+l) := by
  have c := d.scan h
  have a := d.direct h p
  exact c.highKept c.lo c.hi (by rw [c.row];exact a.1) a.2 (d.high _)

theorem star (h : i≤m) (p : l<i) : k.retains (s.nxt+i) (s.nxt+l) :=
  SetUp.basicMark (d.retained h p)

theorem fill (h : i≤m) (p : l<i) (hist : k.PriorPivots (k.atRaw (s.nxt+i))) :
    k.fill (s.nxt+i) (s.nxt+l)=k.pad (s.nxt+l) := by
  have c := d.scan h
  have a := d.direct h p
  have z := (c.probe c.lo c.hi hist (by rw [c.row];exact a.1) (d.retained h p) a.2).2
  have t := d.star h p
  unfold retains at t
  rw [Block.fill,if_pos t,z,if_pos (d.high _)]

end Survey
end IBLP.WF030

/-! ## SurveyRows -/
/-! Induct through the old staircase with the real frozen book. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t : Board} {k : Block} {a u m i l x y b : Nat} {R : Nat → Line}

namespace Survey
variable (d : Survey k s t a u m R)
include d

theorem filledStep (h : i≤m)
    (prev : ∀ j, j<i → k.pad (s.nxt+j)=k.mid s t (R j).center)
    (prior : k.PriorPivots (k.atRaw (s.nxt+i))) :
    k.WellFilled (s.nxt+i) (R i) := by
  have c := d.scan h
  have chain : ∀ x y b, Cell (R i) x y b → t.Arc (k.φ x) (k.fill (s.nxt+i) b) (k.φ y) := by
    intro x y b cell
    rcases (d.cell h).mp cell with ⟨rfl,rfl,rfl⟩|⟨j,q,rfl,rfl,rfl⟩
    · rw [d.startEmpty h];exact .single d.startEdge
    rw [d.fill h q prior,prev _ q];exact d.got.path (d.central _ (by omega))
  refine ⟨c,?_,?_,?_⟩
  · intro x y b m
    exact (List.pairwise_cons.mp (List.pairwise_append.mp (chain _ _ _ m).sorted).1).2
  · intro x y b m z l
    exact ((chain _ _ _ m).inRange l).2
  · intro x y b m n
    rcases (d.cell h).mp m with ⟨rfl,rfl,rfl⟩|⟨j,q,rfl,rfl,rfl⟩
    · exact (n (d.startEmpty h)).elim
    rw [d.fill h q prior];exact ⟨d.high _,Nat.le_refl _⟩

theorem inductionStep (l : i≤m+1) :
    k.Hits (s.raw.length+i) ∧
    ∀ j, j<i → k.WellFilled (s.nxt+j) (R j) ∧ k.pad (s.nxt+j)=k.mid s t (R j).center := by
  induction i with
  | zero => exact ⟨d.got.hits,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ i ih =>
    obtain ⟨hits,rest⟩ := ih (by omega)
    have le : i≤m := by omega
    have p := d.scan le
    have eq : s.raw.length+i+1=s.nxt+i := by unfold nxt;omega
    have prev : k.PriorPivots (k.atRaw (s.nxt+i)) := by
      rw [←eq]
      exact hits.pre p.toSetUp (by rw [eq];exact p.lo) (by have := p.hi;omega)
    have v := d.filledStep le (fun _ l => (rest _ l).2) prev
    have a := d.got.path (d.central _ le)
    have z := v.hit d.got.out.rows (d.plate i) a
    have pad := v.align d.got.out.rows (d.plate i) a
    refine ⟨hits.extend (by rw [eq];exact z),?_⟩
    intro j h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · subst j;exact ⟨v,pad⟩
    exact rest j e

theorem hits : k.Hits (s.raw++R 0::rest R m).length := by
  rw [←deck_eq,List.length_append,deck_length];exact (d.inductionStep (Nat.le_refl _)).1

theorem filled (h : i≤m) : k.WellFilled (s.nxt+i) (R i) :=
  ((d.inductionStep (Nat.le_refl _)).2 i (Nat.lt_succ_of_le h)).1

theorem pad (h : i≤m) : k.pad (s.nxt+i)=k.mid s t (R i).center :=
  ((d.inductionStep (Nat.le_refl _)).2 i (Nat.lt_succ_of_le h)).2

theorem family (h : i≤m) :
    FamilyData (k.full (s.nxt+i)) (k.φ (s.nxt+i)) (k.pad (s.nxt+i)) :=
  (d.filled h).family d.got.out.rows (d.plate i) (d.got.path (d.central _ h))

theorem fillEq (h : i≤m) (p : l<i) :
    k.fill (s.nxt+i) (s.nxt+l)=k.pad (s.nxt+l) := by
  have c := d.scan h
  have z := (d.inductionStep (show i≤m+1 by omega)).1
  have eq : s.raw.length+i+1=s.nxt+i := by unfold nxt;omega
  apply d.fill h p
  rw [←eq]
  exact z.pre c.toSetUp (by rw [eq];exact c.lo) (by have := c.hi;omega)

theorem fillAgree (h : i<m) (c : Cell (R i) x y b) :
    k.fill (s.nxt+(i+1)) b=k.fill (s.nxt+i) b := by
  rcases (d.cell (Nat.le_of_lt h)).mp c with ⟨rfl,rfl,rfl⟩|⟨l,e,rfl,rfl,rfl⟩
  · rw [d.startEmpty h,d.startEmpty (Nat.le_of_lt h)]
  rw [d.fillEq h (Nat.lt_succ_of_lt e),d.fillEq (Nat.le_of_lt h) e]

end Survey
end IBLP.WF030

/-! ## SurveyMarks -/
/-! The marks on every member of a copied staircase form the whole
    interval from the first row of the seat to the row before it. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t : Board} {k : Block} {a u m n i j y v : Nat} {R : Nat → Line}

theorem Block.SetUp.cover (p : SetUp k) (l : k.P≤n) :
    k.φ n≤v ∧ v<k.φ (n+i) ↔
      ∃ x, x<i ∧ ∃ j, j≤(k.pad (n+x)).length ∧ k.φ (n+x)+j=v := by
  induction i with
  | zero => simp
  | succ i ih =>
    have z := p.step (i:=n+i) (Nat.le_trans l (Nat.le_add_right _ _))
    have low : k.φ n≤k.φ (n+i) := by
      rcases Nat.eq_zero_or_pos i with rfl|h
      · exact Nat.le_refl _
      exact Nat.le_of_lt (p.siteOrder l (by omega : n<n+i) k.m)
    rw [←Nat.add_assoc,z]
    constructor
    · rintro ⟨a,b⟩
      rcases Nat.lt_or_ge v (k.φ (n+i)) with small|big
      · obtain ⟨x,h,q⟩ := ih.mp ⟨a,small⟩
        exact ⟨x,Nat.lt_succ_of_lt h,q⟩
      exact ⟨i,Nat.lt_succ_self _,v-k.φ (n+i),by omega,by omega⟩
    rintro ⟨x,h,j,le,e⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with eq|lt
    · subst x;omega
    have a := ih.mpr ⟨x,lt,j,le,e⟩
    omega

theorem markSort (X : Diagram) (B : Book) (r : Line) :
    (markCompletion X B r).marks.Pairwise (·≤·) := by
  unfold markCompletion
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h];simp
  have p (l : List Nat) : (ordered l).Pairwise (·≤·) := by
    apply List.Pairwise.imp _ (List.pairwise_mergeSort (le:=fun x y : Nat => decide (x≤y))
      (by simp;omega) (by simp;omega) l)
    exact fun e => of_decide_eq_true e
  exact p _

namespace Survey
variable (d : Survey k s t a u m R)
include d

theorem eqAt (i : Nat) : t.nxt+(k.φ (s.nxt+i)-t.nxt)=k.φ (s.nxt+i) := by
  rw [d.got.endLine]
  apply Nat.add_sub_of_le
  rcases Nat.eq_zero_or_pos i with rfl|h
  · exact Nat.le_refl _
  exact Nat.le_of_lt (d.got.siteOrder d.got.cap (by omega : s.nxt<s.nxt+i) k.m)

theorem fullMarks (h : i≤m) :
    (k.full (s.nxt+i)).marks=List.range' t.nxt (k.φ (s.nxt+i)-t.nxt) := by
  have p := d.filled h
  apply List.Perm.eq_of_pairwise (le:=fun x y : Nat => x≤y)
    (fun _ _ _ _ a b => Nat.le_antisymm a b) (markSort _ _ _)
    ((List.pairwise_lt_range' 1).imp (fun a => Nat.le_of_lt a))
  apply (List.perm_ext_iff_of_nodup p.marks ((List.pairwise_lt_range' 1).imp
    (fun a => Nat.ne_of_lt a))).mpr
  intro x
  rw [List.mem_range'_1,d.eqAt i,d.got.endLine,d.got.toSetUp.cover d.got.cap]
  constructor
  · intro g
    obtain ⟨x,y,z,c,_,q,j,l,w⟩ := p.marked g
    have mb := (p.oldMark (List.mem_of_mem_drop (c.right p.shape.toShape)) q).1
    rw [d.marks h,List.mem_range'_1] at mb
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le mb.1
    have lt : b<i := by omega
    rw [d.fillEq h lt] at l
    exact ⟨b,lt,j,l,w⟩
  rintro ⟨b,lt,j,l,rfl⟩
  exact WellFilled.keep (d.star h lt) (by rw [d.fillEq h lt];exact l)

theorem memberMarks (h : i≤m) (l : j≤(k.pad (s.nxt+i)).length) :
    (k.rowAt (s.nxt+i) j).marks=List.range' t.nxt (k.φ (s.nxt+i)-t.nxt+j) := by
  rw [rowAt,nativeMarks _ _ l,d.fullMarks h,←List.range'_append_1]
  rw [d.eqAt i]

end Survey
end IBLP.WF030

/-! ## SurveyCells -/
/-! Crossing from one old row to the next. compTo on the next row
    and compFrom on the preceding row give the same internal pairs. -/
namespace IBLP
open WF030
variable {r : Line} {T : List Nat} {i j n x y b : Nat}

theorem FamilyData.cells (d : FamilyData r n T) (l : i≤T.length) :
    Cell (native n r T i) x y b ↔ Cell r x y b ∨
      ∃ j, j<i ∧ pathAt r.pivot T r.center j=x ∧
        pathAt r.pivot T r.center (j+1)=y ∧ n+j=b := by
  induction i with
  | zero => simp [d.baseCell]
  | succ i ih =>
    rw [(d.neighbor l).cells,ih (Nat.le_of_succ_le l),
      d.pivotAt (Nat.le_of_succ_le l),d.centerAt (Nat.le_of_succ_le l)]
    constructor
    · rintro ((a|⟨j,b,c⟩)|⟨u,v,w⟩)
      · exact .inl a
      · exact .inr ⟨j,Nat.lt_succ_of_lt b,c⟩
      exact .inr ⟨i,Nat.lt_succ_self _,u.symm,v.symm,w.symm⟩
    rintro (a|⟨j,b,u,v,w⟩)
    · exact .inl (.inl a)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with e|e
    · subst j;exact .inr ⟨u.symm,v.symm,w.symm⟩
    exact .inl (.inr ⟨_,e,u,v,w⟩)

namespace WF030.Survey
open Board Block
variable {k : Block} {s t : Board} {R : Nat → Line} {m a u : Nat}
variable (d : Survey k s t a u m R)
include d

theorem fullCell (l : i<m) :
    Cell (k.full (s.nxt+(i+1))) x y b ↔
    Cell (k.full (s.nxt+i)) x y b ∨
      ∃ j, j≤(k.pad (s.nxt+i)).length ∧
        pathAt (k.full (s.nxt+i)).pivot (k.pad (s.nxt+i)) (k.full (s.nxt+i)).center j=x ∧
        pathAt (k.full (s.nxt+i)).pivot (k.pad (s.nxt+i)) (k.full (s.nxt+i)).center (j+1)=y ∧
        k.φ (s.nxt+i)+j=b := by
  have q := d.filled (Nat.le_of_lt l)
  have p := d.filled (i:=i+1) l
  have z := d.steps i l
  rw [q.pivot,q.center]
  have e := d.fillEq (i:=i+1) l (Nat.lt_succ_self i)
  constructor
  · intro cell
    obtain ⟨a,c,g,h,j,v,rfl,rfl,rfl⟩ := p.decode cell
    rcases z.cells.mp h with h|⟨rfl,rfl,rfl⟩
    · rw [d.fillAgree l h] at v ⊢
      exact .inl (q.col h v)
    rw [e] at v ⊢
    exact .inr ⟨_,v,rfl,rfl,rfl⟩
  rintro (cell|⟨j,v,rfl,rfl,rfl⟩)
  · obtain ⟨a,c,g,h,j,v,rfl,rfl,rfl⟩ := q.decode cell
    rw [←d.fillAgree l h] at v ⊢
    exact p.col (z.cells.mpr (.inl h)) v
  rw [←e] at v ⊢
  exact p.col z.added v

theorem linkCells (l : i<m) :
    let v := s.nxt+i
    let r := k.rowAt v (k.pad v).length
    let u := k.rowAt (s.nxt+(i+1)) 0
    Cell u x y b ↔ Cell r x y b ∨ x=r.pivot ∧ y=r.center ∧ b=k.φ v+(k.pad v).length := by
  have q := d.family (Nat.le_of_lt l)
  have p := d.family (i:=i+1) l
  dsimp only
  rw [rowAt,rowAt,p.baseCell,d.fullCell l,q.cells (Nat.le_refl _),q.pivotAt (Nat.le_refl _),
    q.centerAt (Nat.le_refl _)]
  constructor
  · rintro (h|⟨j,v,z,w,b⟩)
    · exact .inl (.inl h)
    rcases Nat.eq_or_lt_of_le v with e|e
    · subst j;exact .inr ⟨z.symm,w.symm,b.symm⟩
    exact .inl (.inr ⟨_,e,z,w,b⟩)
  rintro ((h|⟨j,v,z,w,b⟩)|⟨x,y,b⟩)
  · exact .inl h
  · exact .inr ⟨_,Nat.le_of_lt v,z,w,b⟩
  exact .inr ⟨_,Nat.le_refl _,x.symm,y.symm,b.symm⟩

end WF030.Survey
end IBLP

/-! ## SurveyJoin -/
/-! The last new member of old row i and the first new member of old
    row i+1 are adjacent work rows of one staircase. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t : Board} {k : Block} {a u m i j : Nat} {R : Nat → Line}

namespace Survey
variable (d : Survey k s t a u m R)
include d

theorem position (h : i≤m) (l : j≤(k.pad (s.nxt+i)).length) :
    t.edge (k.rowAt (s.nxt+i) j).pivot (k.rowAt (s.nxt+i) j).center := by
  have p := d.filled h
  have q := d.family h
  rw [rowAt,q.pivotAt l,q.centerAt l,p.pivot,p.center]
  have r := d.got.path (d.central i h)
  rw [←d.pad h] at r
  exact r.step l

theorem topCenter (h : i≤m) :
    (k.rowAt (s.nxt+i) (k.pad (s.nxt+i)).length).center=k.φ (R i).center := by
  rw [rowAt,(d.family h).topCenter,(d.filled h).center]

theorem join (h : i<m) :
    NextRow (k.rowAt (s.nxt+i) (k.pad (s.nxt+i)).length) (k.rowAt (s.nxt+(i+1)) 0)
      (k.φ (s.nxt+i)+(k.pad (s.nxt+i)).length) := by
  have lo := Nat.le_of_lt h
  have p := d.filled lo
  have u := d.filled (i:=i+1) h
  have q := d.family lo
  have v := d.family (i:=i+1) h
  have r := d.steps _ h
  have z := d.got.step (d.high i)
  rw [Nat.add_assoc] at z
  have a := Nat.le_refl (k.pad (s.nxt+i)).length
  have l := Nat.zero_le (k.pad (s.nxt+(i+1))).length
  refine ⟨q.rowForm a,by rw [←z];exact v.baseShape,?_,?_,?_,?_,?_,?_⟩
  · rw [d.topCenter lo,rowAt,v.pivot,u.pivot,r.pivot]
  · rw [rowAt,rowAt,v.minAt l,q.minAt a,u.first,p.first,r.minPt]
  · rw [rowAt,rowAt,v.headAt l,q.headAt a,u.head,p.head,r.first]
  · rw [rowAt,v.father,u.father,r.last,d.fillEq (i:=i+1) h (Nat.lt_succ_self i)]
  · rw [d.memberMarks (i:=i+1) h l,d.memberMarks lo a,Nat.add_zero,z]
    have e := d.eqAt i
    rw [show k.φ (s.nxt+i)+(k.pad (s.nxt+i)).length+1-t.nxt=
      k.φ (s.nxt+i)-t.nxt+(k.pad (s.nxt+i)).length+1 by omega,List.range'_1_concat,
      ←Nat.add_assoc,e]
  · exact d.linkCells h

theorem first : Start t (k.φ a) (k.φ u) (k.rowAt s.nxt 0) := by
  have l := Nat.zero_le m
  have q := d.filled l
  have f := d.family l
  rw [Nat.add_zero] at q f
  have z : (k.row s.nxt).marks=[] := by rw [q.row];exact d.start.ink
  have eq := d.got.blank d.got.cap q.hi z
  have v := Nat.zero_le (k.pad s.nxt).length
  rw [rowAt]
  refine ⟨by rw [d.got.endLine];exact f.baseShape,?_,?_,?_,?_,?_⟩
  · rw [f.count v,eq,q.map.count,d.start.two]
  · rw [f.minAt v,q.first,d.start.min]
  · rw [f.pivot,q.pivot,d.start.piv]
  · rw [f.headAt v,q.head,d.start.head,d.endAt']
  rw [nativeMarks _ _ v,List.range'_zero,List.append_nil,eq]
  exact d.got.noMarks d.got.cap q.hi z

end Survey
end IBLP.WF030

/-! ## SurveyChain -/
/-! Re-index the actual stream on the interval occupied by the seat.
    Consecutive positions are either within a family or at a join. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t : Board} {k : Block} {a u m i j l : Nat} {R : Nat → Line}

def Block.spanLen (k : Block) (s t : Board) (m : Nat) :=
  k.φ (s.nxt+m)-t.nxt+(k.pad (s.nxt+m)).length
def Block.chunk (k : Block) (t : Board) (j : Nat) := k.atNew (t.nxt+j)

namespace Survey
variable (d : Survey k s t a u m R)
include d

theorem terminal :
    t.nxt+k.spanLen s t m=k.φ (s.nxt+m)+(k.pad (s.nxt+m)).length := by
  rw [spanLen,←Nat.add_assoc,d.eqAt]

theorem bound : t.nxt+k.spanLen s t m+1=k.φ (s.nxt+(m+1)) := by
  rw [d.terminal,←Nat.add_assoc,d.got.step (d.high m)]

theorem locate (h : i≤k.spanLen s t m) :
    ∃ j, j≤m ∧ ∃ l, l≤(k.pad (s.nxt+j)).length ∧ k.φ (s.nxt+j)+l=t.nxt+i := by
  have c := d.got.toSetUp.cover (i:=m+1) (v:=t.nxt+i) d.got.cap
  obtain ⟨j,e,f⟩ := c.mp ⟨by rw [←d.got.endLine]; omega,by rw [←d.bound];omega⟩
  exact ⟨j,Nat.le_of_lt_succ e,f⟩

theorem read (p : l≤(k.pad (s.nxt+j)).length) (z : k.φ (s.nxt+j)+l=t.nxt+i) :
    k.chunk t i=k.rowAt (s.nxt+j) l := by
  rw [chunk,←z];exact d.got.point (d.high _) p

theorem advance (h : i<k.spanLen s t m) :
    NextRow (k.chunk t i) (k.chunk t (i+1)) (t.nxt+i) := by
  obtain ⟨j,q,l,p,z⟩ := d.locate (Nat.le_of_lt h)
  rw [d.read p z]
  rcases Nat.eq_or_lt_of_le p with rfl|small
  · have b : j<m := by
      rcases Nat.eq_or_lt_of_le q with eq|lt
      · subst j
        have := d.terminal;omega
      exact lt
    have n : k.φ (s.nxt+(j+1))+0=t.nxt+(i+1) := by
      rw [←Nat.add_assoc,d.got.step (d.high j),Nat.add_zero,z,Nat.add_assoc]
    rw [d.read (Nat.zero_le _) n,←z];exact d.join b
  have n : k.φ (s.nxt+j)+(l+1)=t.nxt+(i+1) := by omega
  rw [d.read small n,←z]
  exact (d.family q).neighbor small

theorem stair : Stair t (k.φ a) (k.φ u) (k.spanLen s t m) (k.chunk t) := by
  refine ⟨d.startEdge,?_,fun _ l => d.advance l,?_,?_⟩
  · have z : k.φ (s.nxt+0)+0=t.nxt+0 := by rw [Nat.add_zero s.nxt,d.got.endLine]
    rw [d.read (Nat.zero_le _) z,Nat.add_zero];exact d.first
  · intro i h
    obtain ⟨j,q,l,p,z⟩ := d.locate h
    rw [d.read p z];exact d.position q p
  rw [d.read (Nat.le_refl _) d.terminal.symm,d.topCenter (Nat.le_refl _),d.endAt,d.endAt']

end Survey
end IBLP.WF030

/-! ## SurveyRaw -/
/-! There are no omitted rows before, within, or after the new seat. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t : Board} {k : Block} {a u m i j l : Nat} {R : Nat → Line}

theorem byLines {X Y : Diagram} (len : X.length=Y.length)
    (f : ∀ i, 0<i → i≤Y.length → line X i=line Y i) : X=Y := by
  apply List.ext_getElem len
  intro i p q
  have e := f (i+1) (Nat.zero_lt_succ _) q
  simpa only [line,Nat.add_sub_cancel,List.getElem?_eq_getElem p,List.getElem?_eq_getElem q,
    Option.getD_some] using e

namespace Survey
variable (d : Survey k s t a u m R)
include d

theorem width :
    (k.done (s.nxt+m)).length=(t.raw++deck (k.chunk t) (k.spanLen s t m)).length := by
  rw [done,Nat.add_assoc,List.length_append,deck_length]
  have f := d.got.frontLength (d.high (m+1))
  rw [←d.bound,show t.nxt=t.raw.length+1 from rfl] at f
  omega

theorem stream (h : i≤k.spanLen s t m) :
    line (k.done (s.nxt+m)) (t.nxt+i)=k.chunk t i := by
  obtain ⟨j,q,l,p,z⟩ := d.locate h
  rw [chunk,←z]
  exact d.got.lookup (d.high j) p (Nat.add_le_add_left q _)

theorem assembles :
    k.done (s.raw++R 0::rest R m).length=
      t.raw++k.chunk t 0::rest (k.chunk t) (k.spanLen s t m) := by
  rw [←deck_eq,←deck_eq,List.length_append,deck_length,
    show s.raw.length+(m+1)=s.nxt+m by unfold nxt;omega]
  apply byLines d.width
  intro i lo hi
  by_cases left : i≤t.raw.length
  · have sub : t.raw <+: k.done (s.nxt+m) := by
      rw [done,Nat.add_assoc];exact d.plate _
    exact (lineInitial sub left lo).trans
      (lineInitial (List.prefix_append _ _) left lo).symm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show t.nxt≤i by unfold nxt;omega)
  rw [List.length_append,deck_length] at hi
  have p : j≤k.spanLen s t m := by unfold nxt at hi;omega
  exact (d.stream p).trans (deckAt _ _ p).symm

end Survey
end IBLP.WF030

/-! ## Sealed -/
/-! Stability under a complete test of a sealed A or B staircase. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t : Board} {k : Block} {a u m i : Nat} {R : Nat → Line} {b : Pos} {c : Rank}

theorem Survey.continues (d : Survey k s t a u m R)
    (z : shut s a s.tip) : shut t (k.φ a) t.tip := by
  rw [d.endAt']
  exact d.got.shut d.edge.left d.got.src.top (d.got.src.max d.edge.left) z

namespace ASeat
variable (h : ASeat s a u m R)
include h

theorem receive (d : Survey k s t a u m R) (g : Gamma (.top,1) t) :
    ASeat t (k.φ a) (k.φ u) (k.spanLen s t m) (k.chunk t) := by
  have v := d.got.icon d.got.src.top
  have q := d.got.icon h.edge.left
  refine ⟨d.stair,g,?_,?_,mt d.got.tipHot.mp h.cold,q.pos.trans h.base,
    q.start.mpr h.startAt,(d.got.icon h.edge.right).slot.trans h.one,d.continues h.cont⟩
  · rw [d.endAt',v.pos,h.pos]
  rw [d.endAt',v.slot,h.slot]

theorem gamma (bound : prior (.top,1) c) :
    Gamma c (s.append (R 0) (rest R m) (blueNode .top 1)) := by
  apply h.silent.win (fun s r l => ∃ a u m R, ASeat s a u m R ∧ r=R 0 ∧ l=rest R m)
    _ _ ⟨a,u,m,R,h,rfl,rfl⟩ bound
  · rintro s _ _ ⟨a,u,m,R,z,rfl,rfl⟩;exact z.silent
  rintro s _ _ ⟨a,u,m,R,z,rfl,rfl⟩ k q t g p
  have d := z.survey q p z.one z.cold
  exact ⟨_,_,⟨_,_,_,_,z.receive d g,rfl,rfl⟩,d.assembles,d.hits⟩

end ASeat

namespace BSeat
variable (h : BSeat b i s a u m R)
include h

theorem receive (d : Survey k s t a u m R) (g : Gamma (b,i+1) t) :
    BSeat b i t (k.φ a) (k.φ u) (k.spanLen s t m) (k.chunk t) := by
  have v := d.got.icon d.got.src.top
  have q := d.got.icon h.edge.left
  refine ⟨d.stair,g,h.big,?_,?_,mt d.got.tipHot.mp h.cold,q.pos.trans h.base,q.slot.trans h.zero,
    mt q.start.mp h.shutAt,d.continues h.cont⟩
  · rw [d.endAt',v.pos,h.pos]
  rw [d.endAt',v.slot,h.slot]

theorem gamma (bound : prior (b,i+1) c) :
    Gamma c (s.append (R 0) (rest R m) (blueNode b (i+1))) := by
  apply h.silent.win (fun s r l => ∃ a u m R, BSeat b i s a u m R ∧ r=R 0 ∧ l=rest R m)
    _ _ ⟨a,u,m,R,h,rfl,rfl⟩ bound
  · rintro s _ _ ⟨a,u,m,R,z,rfl,rfl⟩;exact z.silent
  rintro s _ _ ⟨a,u,m,R,z,rfl,rfl⟩ k q t g p
  have d := z.survey q p z.one z.cold
  exact ⟨_,_,⟨_,_,_,_,z.receive d g,rfl,rfl⟩,d.assembles,d.hits⟩

end BSeat
end IBLP.WF030

/-! ## Quad -/
/-! The entire native family of a four-point row with period two
    is a staircase, including the case of an empty gap. -/
namespace IBLP.WF030
open Board Pos
variable {s : Board} {a u h n : Nat} {T : List Nat}

def quad (a u h n : Nat) : Line := ⟨2,[a,u,h,n],[]⟩

theorem quad.form (p : a<u) (q : u<h) (l : h<n) : Complex (quad a u h n) n := by
  refine ⟨⟨?_,rfl,Nat.zero_lt_succ 1,by simp [quad],.inr (.inl rfl)⟩,Nat.lt_succ_self 1,Nat.le_refl _⟩
  simp [quad];omega

abbrev packRows (s : Board) (a u : Nat) (T : List Nat) :=
  native s.nxt (quad a u s.tip s.nxt) T

theorem quad.stair (e : s.edge a u) (d : s.Arc u T s.tip) :
    Stair s a u T.length (packRows s a u T) := by
  have w := quad.form e.lt d.lt (below d.right)
  have g : InGap (quad a u s.tip s.nxt) T :=
    ⟨(List.pairwise_cons.mp (List.pairwise_append.mp d.sorted).1).2,fun _ m => (d.inRange m).2⟩
  have f := familyShape w.toShape w.large w.size g
  have l := Nat.zero_le T.length
  refine ⟨e,⟨f.baseShape,?_,f.minAt l,f.pivot,f.headAt l,?_⟩,fun _ h => f.neighbor h,
    ?_,f.topCenter⟩
  · rw [packRows,f.count l];rfl
  · rw [packRows,nativeMarks _ _ l];rfl
  intro i h
  rw [packRows,f.pivotAt h,f.centerAt h];exact d.step h

end IBLP.WF030

/-! ## Foundation -/
/-! The first three rows of the actual six-row root. -/
namespace IBLP.WF030
open Board Block Pos
noncomputable section

theorem station.first : station.edge 0 1 := by
  have a : firstBoard.edge 0 1 := initial.first.silent.tack.edge
  have b : secondBoard.edge 0 1 := firstBoard.triple.silent.tack.keep a
  exact (promoteCommon secondBoard .top False).edge b (show 1≤2 by decide)

theorem station.second : station.edge 1 station.tip := by
  have a : secondBoard.edge 1 secondBoard.tip := firstBoard.triple.silent.tack.edge
  exact (promoteCommon secondBoard .top False).edge a (Nat.le_refl _)

theorem station.origin : station.node 0=⟨.k,0,True,none⟩ := by
  have p : firstBoard.node 0=initial.node 0 := initial.first.silent.tack.node rfl
  have q : secondBoard.node 0=firstBoard.node 0 :=
    firstBoard.triple.silent.tack.node firstBoard.triple.edge.left
  have r : station.node 0=secondBoard.node 0 :=
    (promoteCommon secondBoard .top False).node secondBoard.gamma.live.root
      (show 0<2 by decide)
  exact r.trans (q.trans p)

theorem station.one : station.node 1=blueNode .k 1 := by
  have p : firstBoard.node 1=blueNode .k 1 := append_node _ _ _ _
  have q : secondBoard.node 1=firstBoard.node 1 :=
    firstBoard.triple.silent.tack.node firstBoard.triple.edge.right
  have r : station.node 1=secondBoard.node 1 :=
    (promoteCommon secondBoard .top False).node firstBoard.triple.silent.tack.edge.left
      (show 1<2 by decide)
  exact r.trans (q.trans p)

theorem station.last : station.node station.tip=⟨.top,0,False,none⟩ :=
  promoteLast secondBoard.gamma.live.toStem _ _

theorem station.seat : ASeat station 0 1 0 (packRows station 0 1 []) := by
  have p : ¬station.start 1 := by
    rw [Board.start,station.one];exact fun h => h
  have q : ¬station.start station.tip := by
    rw [Board.start,station.last];exact fun h => h
  have w := station.gamma.live.toStem
  refine ⟨quad.stair station.first (.single station.second),station.gamma,congrArg Node.pos station.last,
    congrArg Node.slot station.last,?_,congrArg Node.pos station.origin,?_,congrArg Node.slot station.one,
    (shut.single w station.first p).join (shut.single w station.second q)⟩
  · rw [Board.hot,station.last];exact fun e => e rfl
  rw [Board.start,station.origin];trivial

def baseBoard := station.add (quad 0 1 2 3) (blueNode .top 1)
theorem baseBoard.gamma : Gamma (.top,2) baseBoard :=
  station.seat.gamma (.inr ⟨rfl,Nat.lt_succ_self _⟩)
theorem baseBoard.edge : baseBoard.edge 2 3 := station.seat.silent.tack.edge
theorem baseBoard.origin : baseBoard.node 2=⟨.top,0,False,none⟩ :=
  (station.seat.silent.tack.node station.gamma.live.top).trans station.last
theorem baseBoard.last : baseBoard.node 3=blueNode .top 1 := append_node _ _ _ _
theorem baseBoard.triple : Triple .top baseBoard 2 :=
  ⟨baseBoard.gamma,congrArg Node.pos baseBoard.last,congrArg Node.slot baseBoard.last,
   by change ¬baseBoard.hot 3;rw [Board.hot,baseBoard.last];exact blueNode.cold _ _,
   baseBoard.edge,.inr rfl⟩

theorem baseBoard.raw_eq : baseBoard.raw=base := rfl
end
end IBLP.WF030

/-! ## Pool -/
/-! The marked route beginning at row two is sufficient for every
    subsequent block. Lengths of hidden families are unrestricted. -/
namespace IBLP.WF030
open Board Block Pos
noncomputable section
variable {s t : Board} {i m : Nat} {R : Nat → Line} {T : List Nat}

structure Pool (s : Board) (i : Nat) : Prop where
  win : Gamma (.top,i+1) s
  pos : s.pos s.tip=.top
  slot : s.slot s.tip=i
  cold : ¬s.hot s.tip
  base : s.pos 2=.top
  zero : s.slot 2=0
  shutAt : ¬s.start 2
  cont : shut s 2 s.tip
  edge : s.edge 2 3
  lt : 3<s.tip

def fourBoard := baseBoard.add (three 2 3 4) (blueNode .top 2)
theorem fourBoard.gamma : Gamma (.top,3) fourBoard :=
  baseBoard.triple.gamma (.inr ⟨rfl,Nat.lt_succ_self _⟩)
theorem fourBoard.tack : Tack baseBoard fourBoard := baseBoard.triple.silent.tack
theorem fourBoard.next : fourBoard.edge 3 fourBoard.tip := fourBoard.tack.edge
theorem fourBoard.raw_eq : fourBoard.raw=four := rfl
theorem fourBoard.pool : Pool fourBoard 2 := by
  have u := fourBoard.tack
  have e := u.keep baseBoard.edge
  have r := (u.node baseBoard.edge.left).trans baseBoard.origin
  have b := (u.node baseBoard.edge.right).trans baseBoard.last
  have v : fourBoard.node fourBoard.tip=blueNode .top 2 := append_node _ _ _ _
  have z : ¬fourBoard.start 3 := by rw [Board.start,b];exact fun h => h
  have q : ¬fourBoard.start fourBoard.tip := by rw [Board.start,v];exact fun h => h
  have w := fourBoard.gamma.live.toStem
  refine ⟨fourBoard.gamma,congrArg Node.pos v,congrArg Node.slot v,?_,
    congrArg Node.pos r,congrArg Node.slot r,?_,
    (shut.single w e z).join (shut.single w fourBoard.next q),e,fourBoard.next.lt⟩
  · rw [Board.hot,v];exact blueNode.cold _ _
  rw [Board.start,r];exact fun h => h

namespace Pool
variable (p : Pool s i)
include p

theorem arc : s.Arc 3 (inner s.raw 3 s.tip) s.tip :=
  p.win.live.arc p.edge.right p.win.live.top p.lt

theorem extend (d : Stair s 2 3 m R) :
    ∃ t, Pool t (i+1) ∧ t.raw=s.raw++deck R m ∧ t.tip=s.nxt := by
  have a : BSeat .top i s 2 3 m R :=
    ⟨d,p.win,.inr rfl,p.pos,p.slot,p.cold,p.base,p.zero,p.shutAt,p.cont⟩
  let t := s.append (R 0) (rest R m) (blueNode .top (i+1))
  have g : Gamma (.top,i+1+1) t := a.gamma (.inr ⟨rfl,Nat.lt_succ_self _⟩)
  have z : Tack s t := a.silent.tack
  have u := p.edge.left
  have l := below p.win.live.top
  have w : t.node s.nxt=blueNode .top (i+1) := append_node _ _ _ _
  have b : ¬t.start s.nxt := by rw [Board.start,w];exact fun h => h
  refine ⟨t,⟨g,congrArg Node.pos w,congrArg Node.slot w,?_,
    (z.earlier.pos u (below u)).trans p.base,(z.earlier.slot u (below u)).trans p.zero,
    mt (z.earlier.start u (below u)).mp p.shutAt,
    (z.earlier.shut l p.cont).join (shut.single g.live.toStem z.edge b),
    z.keep p.edge,Nat.lt_trans p.lt l⟩,by rw [deck_eq];rfl,rfl⟩
  rw [z.tip,Board.hot,w];exact blueNode.cold _ _

theorem family (d : s.Arc 3 T s.tip) :
    ∃ t, Pool t (i+1) ∧
      t.raw=s.raw++IBLP.family s.nxt (quad 2 3 s.tip s.nxt) T ∧ t.tip=s.nxt := by
  rw [familyAll];exact p.extend (quad.stair p.edge d)

end Pool

theorem B_pool : ∃ s, Pool s 3 ∧ s.raw=B ∧ s.tip=5 :=
  fourBoard.pool.family (.single fourBoard.next)

end
end IBLP.WF030

/-! ## RootSetup -/
/-! Root-specific facts. The control row is (4,5,6) of period one.
    The only row to be scanned in each new block is the old fifth row. -/
namespace IBLP.WF030
open Board Block

theorem B_complete : Complete B := by
  obtain ⟨s,p,r,_⟩ := B_pool
  rw [←r];exact p.win.live.complete

theorem D_rows : Rows D :=
  rowsPush B_complete.sound.rows (r:=⟨1,[4,5,6],[]⟩)
    ⟨by decide,rfl,Nat.zero_lt_succ _,by decide,.inl rfl⟩

theorem D_ready : Ready D := by
  refine ⟨by decide,by decide,?_⟩
  intro r _ x _ lo hi
  change 4≤x at lo
  change x<5 at hi
  rw [show x=4 by omega]
  exact List.mem_cons_self

theorem D_bare : Bare D D.length := by
  refine ⟨⟨D_ready,D_rows⟩,?_⟩
  intro v lo hi
  change 5≤v at lo
  change v≤6 at hi
  have e : (line D v).marks=[] := by
    rcases (show v=5 ∨ v=6 by omega) with rfl|rfl <;> rfl
  exact ⟨by simp [e],by simp [e],by simp [e]⟩

structure RootBlock (k : Block) (s : Board) (i : Nat) : Prop extends SetUp k where
  root : k.X=D
  pool : Pool s i
  raw : s.raw=k.Q
  tip : s.tip=k.prev 5

namespace RootBlock
variable {k : Block} {s : Board} {i : Nat}

theorem init : ∃ s, RootBlock ⟨D,0⟩ s 3 := by
  obtain ⟨s,p,r,z⟩ := B_pool
  refine ⟨s,⟨⟨D_bare,?_⟩,rfl,p,r,z⟩⟩
  intro u a b
  exact (Nat.not_lt_of_ge a b).elim

variable (h : RootBlock k s i)
include h

theorem cut : k.P=5 := by rw [P,C,h.root];rfl
theorem low : k.A=4 := by rw [A,C,h.root];rfl
theorem size : k.X.length=6 := by rw [h.root];rfl
theorem row : k.row 5=quad 2 3 4 5 := by rw [Block.row,h.root];rfl
theorem front : k.front 5=s.raw := by rw [←h.cut,h.before,h.raw]
theorem newSite : k.φ 5=s.nxt := by
  rw [←h.frontLength (Nat.le_of_eq h.cut),h.front]
theorem fixed2 : k.φ 2=2 := h.old 2 (by rw [h.low];decide)
theorem fixed3 : k.φ 3=3 := h.old 3 (by rw [h.low];decide)
theorem moved4 : k.φ 4=s.tip := by
  have a : 4∈k.C.pts := by rw [C,h.root];exact List.mem_cons_self
  have b : shiftPt k.X 4=5 := by rw [h.root];rfl
  rw [h.middle (Nat.le_of_eq h.low) (by rw [h.cut];decide) a,b,h.tip]

theorem scan : k.InScan 5 (quad 2 3 4 5) :=
  ⟨h.toSetUp,Nat.le_of_eq h.cut,by rw [h.size];decide,h.row,quad.form (by decide) (by decide) (by decide)⟩

theorem filled : k.WellFilled 5 (quad 2 3 4 5) := by
  have m := h.noMarks h.scan.lo h.scan.hi (by rw [h.row];rfl)
  have e (b) : k.fill 5 b=[] := by simp [fill,m]
  refine ⟨h.scan,?_,?_,?_⟩
  · intro x y b _;simp [e]
  · intro x y b _;simp [e]
  intro x y b _ a;exact (a (e b)).elim

end RootBlock
end IBLP.WF030

/-! ## RootStep -/
/-! Exact induction on the number of bare copies at the root. -/
namespace IBLP.WF030
open Board Block

theorem line_ext {r r' : Line} (a : r.period=r'.period) (b : r.pts=r'.pts)
    (c : r.marks=r'.marks) : r=r' := by
  cases r;cases r'
  simp only at a b c
  subst_vars;rfl

def Block.nextBlock (k : Block) := Block.mk k.X (k.m+1)

namespace RootBlock
variable {k : Block} {s : Board} {i : Nat}
variable (h : RootBlock k s i)
include h

theorem whole : k.full 5=quad 2 3 s.tip s.nxt := by
  have p := h.scan
  have e : (k.row 5).marks=[] := by rw [h.row];rfl
  rw [h.blank p.lo p.hi e]
  refine line_ext p.map.per ?_ (h.noMarks p.lo p.hi e)
  rw [p.map.pts]
  simp only [quad,List.map_cons,List.map_nil,h.fixed2,h.fixed3,h.moved4,h.newSite]

theorem arc : s.Arc (k.φ (quad 2 3 4 5).pivot) (inner s.raw 3 s.tip)
    (k.φ (quad 2 3 4 5).center) := by
  change s.Arc (k.φ 3) _ (k.φ 4)
  rw [h.fixed3,h.moved4];exact h.pool.arc

theorem sub : s.raw <+: k.front 5 := by rw [h.front];exact List.prefix_refl _

theorem hit : k.Hit 5 := h.filled.hit h.pool.win.live.rows h.sub h.arc
theorem pad : k.pad 5=inner s.raw 3 s.tip :=
  h.filled.align h.pool.win.live.rows h.sub h.arc

theorem hits : k.Hits 5 := by
  intro j lo hi
  rw [Nat.le_antisymm hi (h.cut ▸ lo : 5≤j)]
  exact h.hit

theorem later : k.nextBlock.SetUp := by
  have z := h.hits.pre h.toSetUp (by rw [h.cut];decide) h.scan.hi
  rw [show 5+1=k.X.length from h.size.symm,h.terminal] at z
  exact ⟨h.toBare,z⟩

theorem copied :
    k.nextBlock.Q=s.raw++family s.nxt (quad 2 3 s.tip s.nxt) (inner s.raw 3 s.tip) := by
  change expand k.X (k.m+1)=_
  rw [←h.finish,h.size,show 6-1=5 from rfl,h.split h.scan.lo,h.front,
    groupEq,h.whole,h.pad,h.newSite]

theorem step : ∃ t, RootBlock k.nextBlock t (i+1) := by
  obtain ⟨t,p,r,z⟩ := h.pool.family h.pool.arc
  exact ⟨t,h.later,h.root,p,r.trans h.copied.symm,z.trans h.newSite.symm⟩

end RootBlock

theorem rootBlocks (m : Nat) : ∃ s, RootBlock ⟨D,m⟩ s (3+m) := by
  induction m with
  | zero => exact RootBlock.init
  | succ m ih =>
    obtain ⟨s,h⟩ := ih
    exact h.step

theorem expansions (m : Nat) : Complete (expand D m) := by
  obtain ⟨s,h⟩ := rootBlocks m
  rw [←show s.raw=expand D m from h.raw];exact h.pool.win.live.complete

end IBLP.WF030

/-! ## Root -/
/-! Unconditional well-foundedness for the DEN2 operation at I[0][3][0].
    The empty list is terminal. No index or diagram size is bounded. -/
namespace IBLP.WF030

theorem rootIndexed : Indexed D :=
  B_complete.indexed.push B_complete.sound.rows (r:=⟨1,[4,5,6],[]⟩) (.noMarks rfl)

theorem sound030 : Sound D :=
  Sound.ofFull D_rows rootIndexed (show Sound B from B_complete.sound)
    (fun _ => D_ready.permit D_rows) (fun _ m _ => (expansions m).sound)

theorem complete030 : Complete D :=
  ⟨sound030,sound030.indexed⟩

theorem admissible030 : ∀ X : Diagram, Path D X → Rows X ∧ ∀ i, Allowed X i :=
  (properties sound030).2.2

theorem acc030 : Acc Child (op (op I0 3) 0) := by
  rw [I030];exact sound030.acc

theorem noBranch030 (chain : Nat → Diagram) (start : chain 0=D)
    (step : ∀ i, Child (chain (i+1)) (chain i)) : False :=
  sound030.noBranch chain start step

theorem wf030 : WellFounded (Earlier D) := sound030.wf

theorem wf02 : WellFounded (Earlier (op I0 2)) := by
  rw [I02];exact B_complete.sound.wf

end IBLP.WF030

/-! ## Nested -/
/-! The reachable diagrams form a chain. Prefixes of the larger
    immediate child include each smaller child. A path leaving that
    prefix must have visited it first. -/
namespace IBLP.WF030
variable {X Y Z T : Diagram} {i j : Nat}

theorem opLength (X : Diagram) (n : Nat) : X.dropLast <+: op X n := by
  rw [op]
  split
  · exact List.prefix_refl _
  split
  · rw [List.prefix_take_iff,List.length_dropLast]
    exact ⟨scanPrior _ _ _ _,Nat.sub_le _ _⟩
  exact scanPrior _ _ _ _

theorem keepPrefix (p : X <+: Y) (ne : X≠Y) (i : Nat) : X <+: op Y i := by
  apply List.IsPrefix.trans _ (opLength Y i)
  rw [List.dropLast_eq_take,List.prefix_take_iff]
  have le := p.length_le
  by_cases e : X.length=Y.length
  · have h := List.prefix_iff_eq_take.mp p
    rw [e,List.take_length] at h;contradiction
  exact ⟨p,by omega⟩

theorem Sound.ready (s : Sound X) (h : 0<(active X).pivot) : Ready X := by
  have a := ((s.always 2).resolve_left (by decide)).resolve_left (by omega)
  exact a 0 (by decide)

theorem Sound.nested (s : Sound X) (h : i≤j) : op X i <+: op X j := by
  by_cases v : (active X).pivot=0
  · simp [op,v]
  by_cases z : i=0
  · subst i;rw [zero];exact opLength _ _
  have r := s.ready (Nat.pos_of_ne_zero v)
  have sh := s.rows.top (Nat.lt_trans r.1 r.2.1)
  rw [op,op,if_neg (show ¬(i=0 ∨ (active X).pivot=0) by omega),
    if_neg (show ¬(j=0 ∨ (active X).pivot=0) by omega)]
  by_cases q : j=1
  · have e : i=j := by omega
    rw [e];exact List.prefix_refl _
  rw [if_neg q]
  split
  · exact (List.take_prefix _ _).trans (r.more sh (show 1≤j-1 by omega))
  exact r.more sh (by omega)

theorem barrier (p : Path X Y) (sub : T <+: X) : T <+: Y ∨ Path T Y := by
  induction p with
  | here => exact .inl sub
  | @next E _ n ok ih =>
    rcases ih with pre|r
    · by_cases eq : T=E
      · subst T;exact .inr (Path.single _ _ ok)
      exact .inl (keepPrefix pre eq n)
    exact .inr (.next r n ok)

theorem unroll (p : Path X Y) : X=Y ∨ X≠[] ∧ ∃ i, Path (op X i) Y := by
  induction p with
  | here => exact .inl rfl
  | next _ n ok ih =>
    rcases ih with rfl|⟨a,i,h⟩
    · by_cases z : X=[]
      · subst X;left;rw [op,if_pos (.inr rfl)];rfl
      exact .inr ⟨z,n,.here _⟩
    exact .inr ⟨a,i,.next h n ok⟩

theorem Sound.comparable (s : Sound T) (x : Path T X) (y : Path T Y) :
    Path X Y ∨ Path Y X := by
  induction s with
  | @check T rows indexed allowed sub ih =>
    rcases unroll x with rfl|⟨ne,i,u⟩
    · exact .inl y
    rcases unroll y with rfl|⟨_,j,v⟩
    · exact .inr x
    have s := Sound.check rows indexed allowed sub
    rcases Nat.le_total i j with l|l
    · rcases barrier v (s.nested l) with a|a
      · exact .inr ((Path.ofPrefix a).trans u)
      exact ih ne i u a
    rcases barrier u (s.nested l) with a|a
    · exact .inl ((Path.ofPrefix a).trans v)
    exact ih ne j a v

theorem pathCases (p : Path X Y) : X=Y ∨ Descent Y X := by
  induction p with
  | here => exact .inl rfl
  | @next E _ n _ ih =>
    by_cases z : E=[]
    · subst E;rw [op,if_pos (.inr rfl)];exact ih
    have d : Descent (op E n) E := .single ⟨z,n,rfl⟩
    right
    rcases ih with rfl|h
    · exact d
    exact d.trans h

theorem Sound.tri (s : Sound T) (x : Path T X) (y : Path T Y) :
    Descent X Y ∨ X=Y ∨ Descent Y X := by
  rcases s.comparable x y with p|p
  · exact .inr (pathCases p)
  rcases pathCases p with e|e
  · exact .inr (.inl e.symm)
  exact .inl e

end IBLP.WF030

/-! ## KeyOrder -/
/-! The native Lean order on List (List Nat) is the nested lexicographic
    order used by the finite DEN2 compare function. -/
namespace IBLP.WF030
variable {X Y Z T : Diagram} {n a : Nat}

theorem keyLoss {old kept low : List Nat}
    (p : List.Sublist kept old) (s : old.Pairwise (·>·))
    (high : ∀ x ∈ old, a<x) (small : ∀ x ∈ low, x<a) :
    List.Lex (· < ·) (kept++low) (old++[a]) := by
  induction p with
  | slnil =>
    cases low with
    | nil => exact .nil
    | cons x xs => exact .rel (small x (by simp))
  | @cons xs ys x sub _ =>
    have big := high x (by simp)
    cases xs with
    | nil =>
      cases low with
      | nil => exact .nil
      | cons b bs => exact .rel (Nat.lt_trans (small b (by simp)) big)
    | cons b bs =>
      have later : b ∈ ys := sub.subset (by simp)
      exact .rel ((List.pairwise_cons.mp s).1 b later)
  | cons_cons x _ ih =>
    exact .cons (ih (List.pairwise_cons.mp s).2 (fun y m => high y (List.mem_cons_of_mem _ m)))

theorem keyStep {x y : Line} (p t : Diagram) (lt : x.key < y.key) :
    keys (p++(x::t)) < keys (p++[y]) := by
  induction p with
  | nil => exact List.Lex.rel lt
  | cons _ p ih => exact List.Lex.cons ih

theorem keyDrop (ne : X≠[]) : keys X.dropLast < keys X := by
  have e (p : Diagram) (x : Line) : keys p < keys (p++[x]) := by
    induction p with
    | nil => exact List.Lex.nil
    | cons _ _ ih => exact List.Lex.cons ih
  have d := e X.dropLast (X.getLast ne)
  rwa [List.dropLast_concat_getLast ne] at d

theorem Sound.smaller (s : Sound X) (ne : X≠[]) (n : Nat) :
    keys (op X n)<keys X := by
  by_cases e : n=0 ∨ (active X).pivot=0
  · rw [op,if_pos e];exact keyDrop ne
  obtain ⟨y,t,old,kept,low,a,b,c,d,sub,p,h,l⟩ :=
    frontKeys s.rows n (s.always n) (by omega) (by omega)
  have z : y.key < (active X).key := by
    rw [c,d];exact List.Lex.cons (keyLoss sub p h l)
  have g := keyStep X.dropLast t z
  rw [←a,←b] at g;exact g

theorem Sound.down (s : Sound X) (r : Descent Y X) :
    Path X Y ∧ keys Y<keys X := by
  induction r with
  | single e =>
    obtain ⟨h,n,rfl⟩ := e
    exact ⟨.single _ n (s.always _),s.smaller h n⟩
  | tail _ e ih =>
    obtain ⟨h,n,rfl⟩ := e
    obtain ⟨p,q⟩ := ih (s.next n)
    exact ⟨(Path.single _ n (s.always _)).trans p,List.lt_trans q (s.smaller h n)⟩

theorem Sound.order (s : Sound T) (x : Path T X) (y : Path T Y) :
    Descent X Y ↔ keys X<keys Y := by
  refine ⟨fun h => ((s.ofPath y).down h).2,?_⟩
  intro q
  rcases s.tri x y with h|rfl|h
  · exact h
  · exact (List.lt_irrefl _ q).elim
  exact (List.lt_irrefl _ (List.lt_trans q ((s.ofPath x).down h).2)).elim

theorem Sound.unique (s : Sound T) (x : Path T X) (y : Path T Y) (k : keys X=keys Y) :
    X=Y := by
  rcases s.tri x y with h|h|h
  · have lt := (s.order x y).mp h
    rw [k] at lt;exact (List.lt_irrefl _ lt).elim
  · exact h
  have lt := (s.order y x).mp h
  rw [k] at lt;exact (List.lt_irrefl _ lt).elim

end IBLP.WF030

/-! ## WellOrder -/
/-! Strict total well-order with an explicit least-element theorem.
    The set of keys is the image of the generated diagrams. -/
namespace IBLP.WF030

structure StrictWO {α : Type} (r : α → α → Prop) : Prop where
  wf : WellFounded r
  irrefl : ∀ x, ¬r x x
  trans : ∀ {x y z}, r x y → r y z → r x z
  tri : ∀ x y, r x y ∨ x=y ∨ r y x

namespace StrictWO
variable {α β : Type} {r : α → α → Prop}
theorem least (w : StrictWO r) (P : α → Prop) (nonempty : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → x=y ∨ r x y := by
  obtain ⟨a,u⟩ := nonempty
  induction a using w.wf.induction with
  | h a ih =>
    by_cases h : ∃ b, P b ∧ r b a
    · obtain ⟨b,p,q⟩ := h
      exact ih b q p
    refine ⟨a,u,?_⟩
    intro y v
    rcases w.tri a y with l|e|l
    · exact .inr l
    · exact .inl e
    exact (h ⟨y,v,l⟩).elim

theorem restrict (w : StrictWO r) (P : α → Prop) :
    StrictWO (fun x y : Subtype P => r x.val y.val) := by
  refine ⟨InvImage.wf Subtype.val w.wf,fun _ => w.irrefl _,fun a b => w.trans a b,?_⟩
  intro x y
  exact (w.tri x.val y.val).imp_right (Or.imp_left Subtype.ext)
end StrictWO

def ByKey (T : Diagram) (x y : Domain T) := keys x.val < keys y.val
def Words (T : Diagram) := {k : List (List Nat) // ∃ X, Path T X ∧ keys X=k}
def WordLt (T : Diagram) (x y : Words T) := x.val < y.val
def Below (T : Diagram) := {x : Domain T // keys x.val < keys T}
def BelowLt (T : Diagram) (x y : Below T) := keys x.val.val < keys y.val.val

namespace Sound
variable {T : Diagram} (s : Sound T)
include s

theorem byKey_iff (x y : Domain T) : ByKey T x y ↔ Earlier T x y :=
  (s.order x.property y.property).symm

theorem wo : StrictWO (ByKey T) := by
  refine ⟨Subrelation.wf (fun {x y} => (s.byKey_iff x y).mp) s.wf,fun _ => List.lt_irrefl _,
    fun a b => List.lt_trans a b,?_⟩
  intro x y
  rw [s.byKey_iff,s.byKey_iff]
  exact (s.tri x.property y.property).imp_right (Or.imp_left Subtype.ext)

theorem words : StrictWO (WordLt T) := by
  let f : Words T → Domain T := fun x =>
    ⟨Classical.choose x.property,(Classical.choose_spec x.property).1⟩
  have k (x : Words T) : keys (f x).val=x.val := (Classical.choose_spec x.property).2
  have e (x y : Words T) : WordLt T x y ↔ ByKey T (f x) (f y) := by
    rw [ByKey,k,k];exact Iff.rfl
  refine ⟨Subrelation.wf (fun {x y} => (e x y).mp) (InvImage.wf f s.wo.wf),
    fun _ => List.lt_irrefl _,fun a b => List.lt_trans a b,?_⟩
  intro x y
  rw [e,e]
  apply (s.wo.tri (f x) (f y)).imp_right
  apply Or.imp_left
  intro eq
  apply Subtype.ext
  rw [←k,←k,eq]

end Sound

theorem order030 (x y : Domain D) : Earlier D x y ↔ keys x.val < keys y.val :=
  sound030.order x.property y.property

theorem wellOrder030 : StrictWO (ByKey D) := sound030.wo

theorem wellOrderBelow030 : StrictWO (BelowLt D) :=
  sound030.wo.restrict (fun x => keys x.val < keys D)

theorem wellOrderWords030 : StrictWO (WordLt D) := sound030.words

theorem least030 (P : Domain D → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → x=y ∨ keys x.val < keys y.val := wellOrder030.least P h

theorem leastBelow030 (P : Below D → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → x=y ∨ keys x.val.val < keys y.val.val :=
  wellOrderBelow030.least P h

end IBLP.WF030

/-! ## Sequences -/
/-! Arbitrary operation sequences with no legality filter. We also compare
    the default fundamental sequence to op seq. -/
namespace IBLP.WF030
abbrev Rule := Diagram → Nat → Diagram

def run (F : Rule) (T : Diagram) (is : List Nat) := is.foldl F T
def Generated (F : Rule) (T X : Diagram) := ∃ is : List Nat, run F T is=X

/-- Default finite fundamental sequence. At zero copies the scan has
    empty input. Successors always lose the last row. -/
def fs (X : Diagram) (i : Nat) :=
  if (active X).pivot=0 then X.dropLast else expand X i

variable {T X Y Z : Diagram} {F : Rule}
namespace Generated

theorem here (F : Rule) (T : Diagram) : Generated F T T := ⟨[],rfl⟩
theorem once (F : Rule) (T : Diagram) (i : Nat) : Generated F T (F T i) := ⟨[i],rfl⟩
theorem trans (p : Generated F T X) (q : Generated F X Y) : Generated F T Y := by
  obtain ⟨a,rfl⟩ := p
  obtain ⟨b,rfl⟩ := q
  exact ⟨a++b,List.foldl_append⟩

theorem ofPrefix (skip : ∀ X, F X 0=X.dropLast) (h : X <+: Y) : Generated F Y X := by
  obtain ⟨t,rfl⟩ := h
  suffices a : ∀ l : Diagram, Generated F (X++l.reverse) X from by simpa using a t.reverse
  intro l
  induction l with
  | nil => simpa using here F X
  | cons r l ih =>
    rw [List.reverse_cons,←List.append_assoc]
    have p := once F (X++l.reverse++[r]) 0
    rw [skip,List.dropLast_concat] at p
    exact p.trans ih

theorem path (p : Generated F T X) (s : Sound T)
    (h : ∀ Y, Sound Y → ∀ n, Path Y (F Y n)) : Path T X := by
  obtain ⟨is,rfl⟩ := p
  induction is generalizing T with
  | nil => exact .here _
  | cons i is ih =>
    have d := h T s i
    exact d.trans (ih (s.ofPath d))

end Generated

theorem expand_zero (X : Diagram) : expand X 0=X.dropLast := by
  have e : (copies X 0).dropLast.drop (X.length-1)=[] := by
    rw [copies,List.drop_eq_nil_iff,List.length_dropLast]
    exact Nat.le_refl _
  simp only [expand,e,List.length_nil,scan]

theorem fs_zero (X : Diagram) : fs X 0=X.dropLast := by simp [fs,expand_zero]

theorem fs_succ (X : Diagram) (n : Nat) : fs X (n+1)=op X (n+2) := by
  unfold fs op
  simp only [show n+2≠0 by omega, false_or,show n+2≠1 by omega,if_false,show n+2-1=n+1 by omega]

theorem fs_path (s : Sound X) (n : Nat) : Path X (fs X n) := by
  cases n with
  | zero =>
    rw [fs_zero,←zero];exact .single _ _ (.inl rfl)
  | succ n =>
    rw [fs_succ];exact .single _ _ (s.always _)

theorem op_fs (X : Diagram) (n : Nat) : Generated fs X (op X n) := by
  cases n with
  | zero => rw [zero,←fs_zero];exact .once _ _ _
  | succ n =>
    cases n with
    | zero =>
      have p : Generated fs X (op X 2) := by rw [←fs_succ];exact .once _ _ _
      apply p.trans
      apply Generated.ofPrefix fs_zero
      by_cases e : (active X).pivot=0
      · simp [op,e]
      simp only [op,show (1:Nat)≠0 by decide,show (2:Nat)≠0 by decide,e,
        or_self,if_false,if_true,show (2:Nat)≠1 by decide]
      exact List.take_prefix _ _
    | succ n => rw [←fs_succ];exact .once _ _ _

theorem Sound.paths (s : Sound T) : Generated op T X ↔ Path T X := by
  refine ⟨fun p => p.path s (fun _ a n => .single _ _ (a.always n)),?_⟩
  intro h
  induction h with
  | here => exact .here _ _
  | next _ n _ ih => exact ih.trans (.once _ _ _)

theorem Sound.fundamental (s : Sound T) : Generated fs T X ↔ Path T X := by
  refine ⟨fun p => p.path s (fun _ a n => fs_path a n),?_⟩
  intro h
  induction h with
  | here => exact .here _ _
  | next _ n _ ih => exact ih.trans (op_fs _ _)

theorem reachable030 (X : Diagram) :
    (Generated op D X ↔ Path D X) ∧ (Generated fs D X ↔ Path D X) :=
  ⟨sound030.paths,sound030.fundamental⟩

theorem everyInput030 (is : List Nat) :
    Rows (run op D is) ∧ ∀ n, Allowed (run op D is) n :=
  admissible030 _ (sound030.paths.mp ⟨is,rfl⟩)

end IBLP.WF030

/-! ## Variants -/
/-! The two other finite sequence conventions from DEN2 are also
    covered by descent. A partial last block is a genuine prefix. -/
namespace IBLP.WF030

def extra (X : Diagram) (n : Nat) :=
  let A := copies X n
  let src := (A.dropLast++[replacement A]).drop (X.length-1)
  scan src.length X.dropLast (List.replicate (X.length-1) []) src

def fsAlter (X : Diagram) (n : Nat) :=
  if (active X).pivot=0 then X.dropLast else extra X n

def fsShort (X : Diagram) (n : Nat) :=
  if (active X).pivot=0 ∨ n=0 then X.dropLast
  else if n=1 then (fsAlter X 1).take X.length
  else fs X (if (fs X 1).length=X.length then n else n-1)

variable {X Y : Diagram} {F : Rule} {n : Nat}

/-- The first newly copied row, followed by all the remaining
    rows except the temporary control row. -/
theorem extraPrefix (s : Sound X) (h : 0<(active X).pivot) (n : Nat) :
    extra X n <+: expand X (n+1) := by
  have e := s.ready h
  have sh := s.rows.top (Nat.lt_trans e.1 e.2.1)
  obtain ⟨t,eq⟩ := (e.every sh n).1.start
  have le := e.longer sh n
  have aux : (copies X (n+1)).dropLast.drop (X.length-1)=
      ((copies X n).dropLast++[replacement (copies X n)]).drop (X.length-1)++t := by
    rw [copies,eq,show (copies X n).dropLast++replacement (copies X n)::t =
        ((copies X n).dropLast++[replacement (copies X n)])++t by simp,
        List.drop_append_of_le_length (by rw [List.length_append,List.length_dropLast];omega)]
  unfold expand
  rw [aux]
  exact scanExtends _ _ _ _

def Supported (F : Rule) :=
  ∀ X, Sound X → ∀ n, ∃ i, F X n <+: op X i

theorem opSupported : Supported op := fun _ _ n => ⟨n,List.prefix_refl _⟩

theorem fsSupported : Supported fs := by
  intro X _ n
  cases n with
  | zero => exact ⟨0,by rw [zero,fs_zero];exact List.prefix_refl _⟩
  | succ n => exact ⟨n+2,by rw [fs_succ];exact List.prefix_refl _⟩

theorem alterSupported : Supported fsAlter := by
  intro X s n
  unfold fsAlter
  split
  · exact ⟨0,by rw [zero];exact List.prefix_refl _⟩
  rename_i h
  have p := Nat.pos_of_ne_zero h
  exact ⟨n+2,by rw [(s.ready p).opExpand];exact extraPrefix s p n⟩

theorem shortSupported : Supported fsShort := by
  intro X s n
  unfold fsShort
  split
  · exact ⟨0,by rw [zero];exact List.prefix_refl _⟩
  split
  · obtain ⟨i,p⟩ := alterSupported X s 1
    exact ⟨i,(List.take_prefix _ _).trans p⟩
  exact fsSupported _ s _

theorem Supported.step (d : Supported F) (s : Sound X) (n : Nat) :
    Path X (F X n) ∧ (X≠[] → Descent (F X n) X) := by
  obtain ⟨i,pre⟩ := d X s n
  have a := Path.ofPrefix pre
  refine ⟨(Path.single _ i (s.always _)).trans a,?_⟩
  intro ne
  have u : Descent (op X i) X := .single ⟨ne,i,rfl⟩
  rcases pathCases a with e|e
  · rw [←e];exact u
  exact e.trans u

theorem Supported.paths (d : Supported F) (s : Sound X) (p : Generated F X Y) :
    Path X Y := p.path s (fun _ v i => (d.step v i).1)

theorem Supported.smaller (d : Supported F) (s : Sound X) (a : X≠[]) (n : Nat) :
    keys (F X n) < keys X := (s.down ((d.step s n).2 a)).2

end IBLP.WF030

/-! ## Execution -/
/-! Unfiltered operation strings, arbitrary infinite choices and
    generation directly from op seq [0,3,0]. -/
namespace IBLP.WF030
variable {T X Y : Diagram} {F : Rule}

/-- Run exactly the first n indices of an arbitrary stream. -/
def play (F : Rule) (X : Diagram) (f : Nat → Nat) : Nat → Diagram
  | 0 => X
  | n+1 => F (play F X f n) (f n)

theorem play_run (F : Rule) (X : Diagram) (f : Nat → Nat) (n : Nat) :
    play F X f n = run F X ((List.range n).map f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [play,ih,List.range_succ,List.map_append,run,run,List.foldl_append];rfl

theorem Supported.done (h : Supported F) (s : Sound X) (f : Nat → Nat) :
    ∃ n, play F X f n=[] := by
  have a := s.acc.transGen
  induction a generalizing f with
  | intro X _ ih =>
    by_cases e : X=[]
    · exact ⟨0,e⟩
    have q := h.step s (f 0)
    obtain ⟨n,u⟩ := ih _ (q.2 e) (s.ofPath q.1) (fun i => f (i+1))
    have v (i) : play F X f (i+1) = play F (F X (f 0)) (fun i => f (i+1)) i := by
      induction i with
      | zero => rfl
      | succ i k => rw [play,k,play]
    exact ⟨n+1,(v n).trans u⟩

def From (F : Rule) (T : Diagram) := {X : Diagram // Generated F T X}
def Compare (F : Rule) (T : Diagram) (x y : From F T) := keys x.val < keys y.val

theorem Sound.onSubset (s : Sound T) (P : Diagram → Prop)
    (h : ∀ X, P X → Path T X) :
    StrictWO (fun x y : Subtype P => keys x.val < keys y.val) := by
  let g : Subtype P → Domain T := fun x => ⟨x.val,h _ x.property⟩
  refine ⟨InvImage.wf g s.wo.wf,fun _ => List.lt_irrefl _,fun a b => List.lt_trans a b,?_⟩
  intro x y
  rcases s.wo.tri (g x) (g y) with l|e|l
  · exact .inl l
  · exact .inr (.inl (Subtype.ext (congrArg (fun a : Domain T => a.val) e)))
  exact .inr (.inr l)

theorem Supported.wellOrder (h : Supported F) (s : Sound T) : StrictWO (Compare F T) :=
  s.onSubset (Generated F T) (fun _ p => h.paths s p)

theorem opSeq030 : StrictWO (Compare op (op (op I0 3) 0)) := by
  rw [I030];exact opSupported.wellOrder sound030

theorem fs030 : StrictWO (Compare fs D) := fsSupported.wellOrder sound030

theorem variants030 : StrictWO (Compare fsAlter D) ∧ StrictWO (Compare fsShort D) :=
  ⟨alterSupported.wellOrder sound030,shortSupported.wellOrder sound030⟩

theorem stops030 (f : Nat → Nat) : ∃ n, play op D f n=[] :=
  opSupported.done sound030 f

theorem fsStops030 (f : Nat → Nat) : ∃ n, play fs D f n=[] :=
  fsSupported.done sound030 f

theorem noConditions030 (P : Diagram → Prop) (p : ∃ is, P (run op D is)) :
    ∃ is, P (run op D is) ∧ ∀ js, P (run op D js) →
      run op D is=run op D js ∨ keys (run op D is)<keys (run op D js) := by
  have h : ∃ x : From op D, P x.val := by
    obtain ⟨is,a⟩ := p
    exact ⟨⟨_,is,rfl⟩,a⟩
  obtain ⟨⟨x,is,rfl⟩,a,b⟩ := (opSupported.wellOrder sound030).least _ h
  exact ⟨is,a,fun js u =>
    (b ⟨_,js,rfl⟩ u).imp_left (fun e => congrArg Subtype.val e)⟩

theorem allRows030 (is : List Nat) : Complete (run op D is) :=
  let s := sound030.ofPath (sound030.paths.mp (show Generated op D (run op D is) from ⟨is,rfl⟩))
  ⟨s,s.indexed⟩

theorem starTrace030 (is : List Nat) (v b : Nat) (lo : 0<v) (hi : v≤(run op D is).length)
    (mark : b∈(line (run op D is) v).marks) :
    let X := run op D is
    let r := line X v
    Interior r b ∧ ∃ t, r.paired b < t ∧ t≤b ∧ b<v ∧
      (trace X r b).getLast?=some t ∧ (line X t).pivot=r.paired b ∧
        (line X t).center=r.afterPaired b ∧ 1<(line X t).period := by
  have z := allRows030 is
  have c := z.indexed v lo hi
  have d := c.window b mark
  obtain ⟨t,q,h⟩ := c.exact b mark
  exact ⟨d,t,q.ends.1,q.ends.2.1,(d.data (z.sound.rows v lo hi)).2.1,
    q.chaseLast (Nat.le_refl _),q.ends.2.2,h⟩

theorem allCopies030 (is : List Nat) (p : 0<(active (run op D is)).pivot) (m : Nat) :
    Bare (copies (run op D is) m) (run op D is).length :=
  let s := allRows030 is
  (s.bare (s.sound.ready p)).all m

end IBLP.WF030

/-! ## Origin -/
/-! Finite op-seq entries from Limit. I0 is special and is handled
    directly, with no shape assumption for its last row. -/
namespace IBLP.WF030
variable {X Y : Diagram} {a m n : Nat}

def limitRow (n : Nat) : Line := ⟨2,List.range (3+n),List.range' 3 (n-1)⟩
def entry (n : Nat) : Diagram :=
  [⟨1,[0,1],[]⟩,⟨1,[0,1,2],[]⟩] ++ (List.range n).map (fun i => limitRow (1+i))

def fromLimit (i : Nat) (is : List Nat) := run op (entry (i+2)) is

theorem entry0 : entry 2=I0 := by decide
theorem at030 : fromLimit 0 [3,0]=D := by
  rw [fromLimit,entry0];exact I030
theorem entry_prefix (le : m≤n) : entry m <+: entry n := by
  induction le with
  | refl => exact List.prefix_refl _
  | @step n _ ih =>
    apply ih.trans
    unfold entry
    rw [List.range_succ,List.map_append,←List.append_assoc]
    exact List.prefix_append _ _

structure Special (X : Diagram) (a : Nat) : Prop where
  len : X.length=a+4
  per : (active X).period=2
  pts : (active X).pts=[a,a+1,a+2,a+3,a+4]

namespace Special
variable (h : Special X a)
include h

theorem pivot : (active X).pivot=a+2 := by
  rw [Line.pivot,Line.atN,Line.count,h.pts,h.per];rfl
theorem first : (active X).minPt=a := by
  rw [Line.minPt,Line.atN,h.pts];rfl
theorem ready : Ready X := by
  unfold Ready
  simp only [h.pivot,h.first,h.len]
  refine ⟨by omega,by omega,?_⟩
  intro r _ x _ l u
  rw [Line.count,h.pts,h.per]
  change x∈[a,a+1,a+2]
  simp;omega

theorem low : (active X).ap X.length a = a+2 ∧ (active X).ap X.length (a+1)=a+3 := by
  rw [Line.ap,Line.ap,h.first,h.pivot,Line.atN,Line.atN,h.per,h.pts,
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have p : [a,a+1,a+2,a+3,a+4].Nodup :=
    List.Pairwise.imp (fun e => Nat.ne_of_lt e) (by simp)
  have z := p.idxOf_getElem 0 (by simp)
  have o := p.idxOf_getElem 1 (by simp)
  change [a,a+1,a+2,a+3,a+4].idxOf a=0 at z
  change [a,a+1,a+2,a+3,a+4].idxOf (a+1)=1 at o
  rw [z,o];exact ⟨rfl,rfl⟩

theorem high (p : a+2≤n) : (active X).ap X.length n=n+2 := by
  rw [Line.ap,h.first,h.pivot,h.len,if_neg (by omega),if_pos p];omega

theorem advance : Special (copy X) (a+2) := by
  refine ⟨by rw [h.ready.size,h.pivot,h.len];omega,by rw [h.ready.control,transferPeriod,h.per],?_⟩
  rw [h.ready.control]
  change (active X).pts.map ((active X).ap X.length)=_
  rw [h.pts]
  simp only [List.map_cons,List.map_nil,h.low.1,h.low.2,h.high (Nat.le_refl _),
    h.high (show a+2≤a+3 by omega),h.high (show a+2≤a+4 by omega)]
end Special

theorem copies0 (m : Nat) : Special (copies I0 m) (2*m) := by
  induction m with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ m ih => rw [copies,Nat.mul_succ];exact ih.advance

theorem ready0 : Ready I0 := (copies0 0).ready

theorem grows0 (n : Nat) : expand I0 n <+: expand I0 (n+1) := by
  obtain ⟨t,eq⟩ := (copies0 n).ready.start
  have l : I0.length-1≤(copies I0 n).dropLast.length := by
    rw [List.length_dropLast,(copies0 n).len,show I0.length=4 from rfl];omega
  unfold expand
  rw [copies,eq,List.drop_append_of_le_length l]
  exact scanExtends _ _ _ _

theorem aboveD (n : Nat) : D <+: op I0 (n+3) := by
  induction n with
  | zero =>
    have z := I030
    rw [zero] at z
    rw [←z];exact List.dropLast_prefix _
  | succ n ih =>
    exact ih.trans (by rw [ready0.opExpand,ready0.opExpand];exact grows0 _)

theorem startCases (i : Nat) : Path D (op I0 i) ∨ D <+: op I0 i := by
  match i with
  | 0 =>
    left;apply Path.ofPrefix
    rw [zero]
    exact ⟨[⟨1,[2,3,4],[]⟩,quad 2 3 4 5,⟨1,[4,5,6],[]⟩],rfl⟩
  | 1 =>
    left;apply Path.ofPrefix
    rw [show op I0 1=four by decide]
    exact ⟨[quad 2 3 4 5,⟨1,[4,5,6],[]⟩],rfl⟩
  | 2 => rw [I02];exact .inl Path.belowB
  | n+3 => exact .inr (aboveD n)
end IBLP.WF030

/-! ## InitialSegment -/
/-! The entire standard initial segment. Even paths starting from
    larger entries cannot acquire new diagrams below D. Outside the
    protected region only prefix preservation is needed. -/
namespace IBLP.WF030
variable {X Y Z : Diagram} {F : Rule}

def Contains (X : Diagram) := I0 <+: X ∨ D <+: X ∨ Path D X

theorem strictPrefix (p : X <+: Y) (ne : X≠Y) : keys X < keys Y := by
  obtain ⟨l,rfl⟩ := p
  have aux (X : Diagram) (l : Diagram) (h : l≠[]) : keys X<keys (X++l) := by
    induction X with
    | nil => cases l with
      | nil => exact (h rfl).elim
      | cons => exact List.Lex.nil
    | cons _ _ ih => exact List.Lex.cons ih
  exact aux X l (by rintro rfl;simp at ne)

theorem greater0 : keys D < keys I0 := by decide

theorem Contains.small (p : Contains X) (le : keys X ≤ keys D) : Path D X := by
  change ¬keys D < keys X at le
  rcases p with a|a|a
  · by_cases eq : I0=X
    · subst X;exact (le greater0).elim
    exact (le (List.lt_trans greater0 (strictPrefix a eq))).elim
  · by_cases eq : D=X
    · subst X;exact .here _
    exact (le (strictPrefix a eq)).elim
  exact a

theorem path_le (p : Path D X) : keys X ≤ keys D := by
  change ¬keys D < keys X
  rcases pathCases p with rfl|e
  · exact List.lt_irrefl _
  exact fun h => List.lt_irrefl _ (List.lt_trans h (sound030.down e).2)

theorem Contains.advance (p : Contains X) (pre : X.dropLast <+: Y)
    (init : X=I0 → ∃ i, Y=op I0 i) (old : Path D X → Path X Y) : Contains Y := by
  have stay {Z : Diagram} (a : Z <+: X) (ne : Z≠X) : Z <+: Y := by
    have b := keepPrefix a ne 0
    rw [zero] at b;exact b.trans pre
  rcases p with a|a|a
  · by_cases eq : I0=X
    · obtain ⟨i,rfl⟩ := init eq.symm
      exact .inr (startCases i).symm
    exact .inl (stay a eq)
  · by_cases eq : D=X
    · subst X;exact .inr (.inr (old (.here _)))
    exact .inr (.inl (stay a eq))
  exact .inr (.inr (a.trans (old a)))

/-- Any convention on the other diagrams is harmless if it keeps
    the rows strictly preceding its active row. -/
structure Compatible (F : Rule) : Prop where
  pre : ∀ X i, X.dropLast <+: F X i
  init : ∀ i, ∃ j, F I0 i=op I0 j
  old : ∀ X, Path D X → ∀ i, Path X (F X i)

theorem Compatible.close (h : Compatible F) (d : Contains X) (is : List Nat) :
    Contains (run F X is) := by
  induction is generalizing X with
  | nil => exact d
  | cons i is ih =>
    apply ih
    exact d.advance (h.pre X i) (by rintro rfl;exact h.init i) (fun a => h.old X a i)

theorem opCompatible : Compatible op :=
  ⟨opLength,fun i => ⟨i,rfl⟩,fun _ p i => .single _ _ ((sound030.ofPath p).always i)⟩

theorem fsCompatible : Compatible fs := by
  have e (X i) : ∃ j, fs X i=op X j := by
    cases i with
    | zero => exact ⟨0,by rw [fs_zero,zero]⟩
    | succ i => exact ⟨i+2,fs_succ X i⟩
  refine ⟨?_,e _,fun _ p i => fs_path (sound030.ofPath p) i⟩
  intro X i
  obtain ⟨j,q⟩ := e X i
  rw [q];exact opLength X j

theorem entry_mem (n : Nat) : Contains (entry n) := by
  by_cases h : 2≤n
  · left;rw [←entry0];exact entry_prefix h
  right;right;apply Path.ofPrefix
  have z : entry 1=base := by decide
  exact (entry_prefix (show n≤1 by omega)).trans (by
    rw [z];exact ⟨[⟨1,[2,3,4],[]⟩,quad 2 3 4 5,⟨1,[4,5,6],[]⟩],rfl⟩)

def Standard (X : Diagram) := ∃ i is, fromLimit i is=X
def StandardFS (X : Diagram) := ∃ n, Generated fs (entry n) X

theorem fromD (p : Path D X) : Standard X ∧ StandardFS X := by
  obtain ⟨is,e⟩ := sound030.paths.mpr p
  constructor
  · exact ⟨0,[3,0]++is,by rw [←e,←at030];exact List.foldl_append⟩
  refine ⟨2,?_⟩
  rw [entry0]
  have d : Generated fs I0 D := by
    rw [←I030]
    exact (op_fs _ _).trans (op_fs _ _)
  exact d.trans (sound030.fundamental.mpr p)

theorem initial030 (X : Diagram) : Standard X ∧ keys X ≤ keys D ↔ Path D X := by
  constructor
  · rintro ⟨⟨i,is,rfl⟩,le⟩
    exact (opCompatible.close (entry_mem (i+2)) is).small le
  exact fun p => ⟨(fromD p).1,path_le p⟩

theorem initialFS030 (X : Diagram) : StandardFS X ∧ keys X ≤ keys D ↔ Path D X := by
  constructor
  · rintro ⟨⟨n,is,rfl⟩,le⟩
    exact (fsCompatible.close (entry_mem n) is).small le
  exact fun p => ⟨(fromD p).2,path_le p⟩

def Initial030 := {X : Diagram // Standard X ∧ keys X ≤ keys D}
def InitialLt (x y : Initial030) := keys x.val < keys y.val

theorem initialWellOrder030 : StrictWO InitialLt :=
  sound030.onSubset (fun X => Standard X ∧ keys X ≤ keys D) (fun X => (initial030 X).mp)

theorem strictlyBelow030 :
    StrictWO (fun x y : {X : Diagram // Standard X ∧ keys X < keys D} =>
      keys x.val < keys y.val) :=
  sound030.onSubset _ (fun X u =>
    (initial030 X).mp ⟨u.1,fun e => List.lt_irrefl _ (List.lt_trans e u.2)⟩)

end IBLP.WF030

/-! ## Convention -/
/-! Interface to the decreasing order of entries in a displayed row.
    Invalid patterns outside the initial segment may have any fallback
    preserving the proper prefix. The choice cannot affect the result. -/
namespace IBLP.WF030
variable {X Y : Diagram}

/-- The slice preceding the last 'period' points, followed by the
    last point. Input points to this function are in descending order. -/
def shortRow (period : Nat) (xs : List Nat) :=
  xs.take (xs.length-period) ++ xs.getLast?.toList
def toShort (X : Diagram) := X.map (fun r => shortRow r.period r.pts.reverse)

theorem short_eq (X : Diagram) : toShort X=keys X := by
  have aux (r : Line) : shortRow r.period r.pts.reverse=r.key := by
    rw [shortRow,Line.key,List.length_reverse,List.reverse_drop,List.getLast?_reverse,List.take_one]
  exact List.map_congr_left (fun r _ => aux r)

/-- A point strictly inside the source interval is absent from the
    control row. The active row itself is excluded from the test. -/
def Missing (X : Diagram) : Prop :=
  let C := active X
  ∃ r ∈ (X.drop (C.pivot-1)).dropLast, ∃ x ∈ r.pts,
    C.minPt<x ∧ x<C.pivot ∧ x∉C.pts.take C.count

theorem noMissing (r : Ready X) : ¬Missing X := by
  rintro ⟨t,m,x,b,l,u,n⟩
  exact n (r.2.2 t ((List.dropLast_prefix _).subset m) x b (Nat.le_of_lt l) u)

theorem noFallback030 (is : List Nat) (p : 0<(active (run op D is)).pivot) (m : Nat) :
    ¬ Missing (copies (run op D is) m) :=
  noMissing (allCopies030 is p m).ready

noncomputable section
open Classical
/-- The suffix on a bad pattern is left completely arbitrary. -/
def guarded (bad : Rule) (X : Diagram) (i : Nat) :=
  if i=0 ∨ (active X).pivot=0 then X.dropLast
  else if Missing X then X.dropLast++bad X i else op X i

variable (bad : Rule)
theorem atGood (a : 0<(active X).pivot → Ready X) (i : Nat) :
    guarded bad X i=op X i := by
  rw [guarded]
  split
  · rename_i h;rw [op,if_pos h]
  rename_i h
  rw [if_neg (noMissing (a (by omega)))]

theorem guardedOK : Compatible (guarded bad) := by
  refine ⟨?_,fun i => ⟨i,atGood bad (fun _ => ready0) i⟩,?_⟩
  · intro X i
    unfold guarded
    split
    · exact List.prefix_refl _
    split
    · exact List.prefix_append _ _
    exact opLength _ _
  intro X p i
  rw [atGood bad (sound030.ofPath p).ready]
  exact .single _ _ ((sound030.ofPath p).always i)

theorem guarded_run (s : Sound X) (is : List Nat) :
    run (guarded bad) X is=run op X is := by
  induction is generalizing X with
  | nil => rfl
  | cons i is ih =>
    change run (guarded bad) (guarded bad X i) is=run op (op X i) is
    rw [atGood bad s.ready,ih (s.next i)]

theorem guarded_root : run (guarded bad) (entry (0+2)) [3,0]=D := by
  rw [entry0]
  change guarded bad (guarded bad I0 3) 0=D
  rw [atGood bad (fun _ => ready0),guarded,if_pos (.inl rfl),←zero,I030]

def Enumerated (X : Diagram) := ∃ i is, run (guarded bad) (entry (i+2)) is=X

theorem fallbackInvariant (X : Diagram) :
    Enumerated bad X ∧ toShort X ≤ toShort D ↔ Path D X := by
  rw [short_eq,short_eq]
  constructor
  · rintro ⟨⟨i,is,rfl⟩,l⟩
    exact ((guardedOK bad).close (entry_mem _) is).small l
  intro p
  obtain ⟨is,e⟩ := sound030.paths.mpr p
  refine ⟨⟨0,[3,0]++is,?_⟩,path_le p⟩
  have k : run (guarded bad) D is=X := (guarded_run bad sound030 _).trans e
  rw [←guarded_root bad] at k
  exact List.foldl_append.trans k

theorem compare030 :
    StrictWO (fun x y : {X : Diagram // Enumerated bad X ∧ toShort X ≤ toShort D} =>
      toShort x.val < toShort y.val) := by
  have e : toShort=keys := funext short_eq
  have p := sound030.onSubset _ (fun X => (fallbackInvariant bad X).mp)
  rw [e] at p ⊢
  exact p

end
end IBLP.WF030

/-! ## Conclusion -/
/-!
## 用户可直接引用的结论

起点是从 Limit 运行 [0,3,0] 得到的六行图案。Standard 的定义允许
任意非空有限操作串。toShort 先把行内点逆转为网页的显示顺序，再取键。
比较使用 Lean 自带的 List (List Nat) 字典序。下面的命题不含额外理论假设。
-/
namespace IBLP.WF030

theorem iblp030 :
    WellFounded (fun x y : {X : Diagram // Standard X ∧ toShort X ≤ toShort (fromLimit 0 [3,0])} =>
      toShort x.val < toShort y.val) := by
  rw [at030,show toShort=keys from funext short_eq]
  exact initialWellOrder030.wf

theorem iblp030_strict :
    WellFounded (fun x y : {X : Diagram // Standard X ∧ toShort X < toShort (fromLimit 0 [3,0])} =>
      toShort x.val < toShort y.val) := by
  rw [at030,show toShort=keys from funext short_eq]
  exact strictlyBelow030.wf

theorem leastStandard030 (P : Diagram → Prop)
    (h : ∃ X, Standard X ∧ toShort X ≤ toShort D ∧ P X) :
    ∃ X, Standard X ∧ toShort X ≤ toShort D ∧ P X ∧
      ∀ Y, Standard Y → toShort Y ≤ toShort D → P Y → X=Y ∨ toShort X < toShort Y := by
  rw [show toShort=keys from funext short_eq] at h ⊢
  obtain ⟨X,a,b,c⟩ := h
  obtain ⟨x,l,p⟩ := initialWellOrder030.least (fun x => P x.val) ⟨⟨X,a,b⟩,c⟩
  exact ⟨x.val,x.property.1,x.property.2,l,fun Y q r u =>
    (p ⟨Y,q,r⟩ u).imp_left (fun e => congrArg Subtype.val e)⟩

theorem unique030 {X Y : Diagram}
    (x : Standard X) (y : Standard Y) (l : toShort X ≤ toShort D)
    (p : toShort X=toShort Y) : X=Y := by
  rw [show toShort=keys from funext short_eq] at l p
  exact sound030.unique ((initial030 _).mp ⟨x,l⟩) ((initial030 _).mp ⟨y,by rw [←p];exact l⟩) p

theorem noInfiniteDescending030 :
    ¬∃ f : Nat → Diagram, (∀ n, Standard (f n)) ∧
      toShort (f 0) ≤ toShort D ∧ ∀ n, toShort (f (n+1)) < toShort (f n) := by
  rintro ⟨f,u,q,r⟩
  have l (i : Nat) : toShort (f i) ≤ toShort D := by
    induction i with
    | zero => exact q
    | succ i ih => exact fun e => ih (List.lt_trans e (r i))
  obtain ⟨_,_,_,⟨i,rfl⟩,p⟩ := leastStandard030 (fun X => ∃ i, f i=X)
    ⟨_,u 0,q,0,rfl⟩
  have a := r i
  rcases p _ (u (i+1)) (l (i+1)) ⟨i+1,rfl⟩ with e|e
  · rw [e] at a;exact List.lt_irrefl _ a
  exact List.lt_irrefl _ (List.lt_trans a e)

/-- No validity conditions are imposed on the sequence of choices. -/
theorem finiteTermination030 :
    ∀ f : Nat → Nat, ∃ n : Nat, run op (fromLimit 0 [3,0]) ((List.range n).map f) = [] := by
  intro f
  obtain ⟨n,p⟩ := stops030 f
  exact ⟨n,by rw [at030,←play_run];exact p⟩

end IBLP.WF030

/-!
## 核验入口

显示主要结论和公理依赖。iblp030 的起点及序关系均在类型内显式给出。
-/
set_option pp.funBinderTypes true in
#check IBLP.WF030.iblp030
set_option pp.funBinderTypes true in
#check IBLP.WF030.iblp030_strict
#check IBLP.WF030.initial030
#check IBLP.WF030.leastStandard030
#check IBLP.WF030.noInfiniteDescending030
#check IBLP.WF030.finiteTermination030
#print axioms IBLP.WF030.at030
#print axioms IBLP.WF030.sound030
#print axioms IBLP.WF030.acc030
#print axioms IBLP.WF030.wf030
#print axioms IBLP.WF030.admissible030
#print axioms IBLP.WF030.starTrace030
#print axioms IBLP.WF030.noFallback030
#print axioms IBLP.WF030.reachable030
#print axioms IBLP.WF030.order030
#print axioms IBLP.WF030.initial030
#print axioms IBLP.WF030.initialFS030
#print axioms IBLP.WF030.fallbackInvariant
#print axioms IBLP.WF030.initialWellOrder030
#print axioms IBLP.WF030.strictlyBelow030
#print axioms IBLP.WF030.wellOrderWords030
#print axioms IBLP.WF030.fs030
#print axioms IBLP.WF030.variants030
#print axioms IBLP.WF030.iblp030
#print axioms IBLP.WF030.iblp030_strict
#print axioms IBLP.WF030.leastStandard030
#print axioms IBLP.WF030.noInfiniteDescending030
#print axioms IBLP.WF030.finiteTermination030
