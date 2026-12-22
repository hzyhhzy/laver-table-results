import Hub.ForcingGraphGapReflect




/-! # Completing the chain of six stages
After the second reflection the source stages are x < u. Their
respective images are a < v. The final stage b is the image of a.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image ready emptyTail emptyProof renBinary bothWays)
open Source.Forcing.Realize (dcStage)
open Source.Forcing.Realize.Critical (stageDepth)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R L : Fin n}
  {P : HF.Formula 1} {p q : HF.Formula n}

open Premise (atIndex)
variable {a b t : Fin n}

structure Second (Γ : List (HF.Formula n)) (E W R κ l L x a : Fin n) : Prop
    extends BaseRows Γ E W R κ l L where
  xw : Pf Γ (.mem x W) 128
  kx : Pf Γ (.mem κ x) 470
  mid : ∃ i j, Pf Γ (entry E κ i) 0 ∧ Pf Γ (entry E i j) 0 ∧ Pf Γ (entry E j l) 0 ∧ Pf Γ (.mem j x) 128
  top : Pf Γ (atIndex dcStage l) 192
  px : Pf Γ (atIndex dcStage x) 128
  xa : Pf Γ (entry E x a) 0

theorem Second.map (s : Second Γ E W R κ l L x a) (i : Force.extend f Γ Δ) :
    Second Δ (f E) (f W) (f R) (f κ) (f l) (f L) (f x) (f a) := by
  have t := carry i s.px
  rw [renIndex] at t
  obtain ⟨y,j,start,via,edge,low⟩ := s.mid
  have r := carry i s.top
  rw [renIndex] at r
  exact ⟨s.toBaseRows.map i,carry i s.xw,carry i s.kx,
    ⟨f y,f j,carry i start,carry i via,carry i edge,carry i low⟩,r,t,carry i s.xa⟩

structure First (Γ : List (HF.Formula n)) (E W R κ l L x a u : Fin n) : Prop
    extends Second Γ E W R κ l L x a where
  uw : Pf Γ (.mem u W) 128
  xu : Pf Γ (.mem x u) 128
  pu : Pf Γ (atIndex dcStage u) 128

theorem First.map (s : First Γ E W R κ l L x a u) (i : Force.extend f Γ Δ) :
    First Δ (f E) (f W) (f R) (f κ) (f l) (f L) (f x) (f a) (f u) := by
  have t := carry i s.pu
  rw [renIndex] at t
  exact ⟨s.toSecond.map i,carry i s.uw,carry i s.xu,t⟩

theorem First.done (s : First Γ E W R κ l L x a u) (uv : Pf Γ (entry E u v) 0)
    (ab : Pf Γ (entry E a b) 0) : Pf Γ (Goal E) 1000 := by
  have aa := applyOne (stageDepth.trans (by decide)) s.send s.xa s.px
  have av := applyOne (stageDepth.trans (by decide)) s.send uv s.pu
  have bb := applyOne (stageDepth.trans (by decide)) s.send ab aa
  have ku := ordinalStep s.pu s.xu s.kx
  have ul := s.below s.uw s.pu
  obtain ⟨_,_,ki,ij,jl,jx⟩ := s.mid
  have ju := ordinalStep s.pu s.xu jx
  have la := s.moveMem jl s.xa jx
  have aV := s.moveMem s.xa uv s.xu
  have ua := ordinalStep aa la ul
  have vb := s.moveMem uv ab ua
  exact s.close ki ij jl ju s.top s.pu (pad aa (by decide)) (pad av (by decide)) (pad bb (by decide))
    (pad ku (by decide)) (pad ul (by decide)) (pad la (by decide)) (pad aV (by decide))
    (pad vb (by decide)) uv ab

theorem First.finish (s : First Γ E W R κ l L x a u) (inside : Pf Γ (image E a) 0) : Pf Γ (Goal E) 1100 := by
  apply pad (openImage (h:=1050) (s.domainLeft s.uw) (goalDepth E) ?_) (by decide)
  intro m Δ f i v uv
  rw [renGoal]
  have t := s.map i
  apply pad (openImage (h:=1000) (show Pf Δ (image (f E) (f a)) 0 from carry i inside)
    (goalDepth (f E)) ?_) (by decide)
  intro n' Θ g j b ab
  rw [renGoal]
  exact (t.map j).done (v:=g v) (b:=b) (carry j uv) ab

theorem Second.long (s : Second Γ E W R κ l L x a) (lt : Pf Γ (entry E l t) 0)
    (inside : Pf Γ (image E a) 0) :
    Pf Γ (Goal E) 1150 := by
  let context : Fixed Γ E W R l t := ⟨s.toArea,lt,s.top⟩
  apply pad (openStage (h:=1100) (context.next s.xa (pad s.xw (by decide)) s.px (pad inside (by decide))) (goalDepth E) ?_) (by decide)
  intro m Δ f i u uw xu pu
  rw [renGoal]
  exact First.finish ⟨s.map i,uw,xu,pu⟩ (carry i inside)

open private domainBelow from Hub.ForcingGraphGapReflect
open Order (extra)

private theorem stageOrd (st : Pf Γ (atIndex dcStage z) d) :
    Pf Γ (Q5Bounds.Theory.ordinalFormula z) (d+72) := by
  have sz : depth (atIndex dcStage z) ≤ 580 := (depth_rename ..).le.trans stageDepth
  simp only [atIndex,dcStage,Orders.both,stage,Line.rename_and] at st sz
  have a := st.left (capGap (sz.trans (by decide)))
  rw [depth_and] at sz
  have b := a.left (capGap (by omega))
  rw [depth_and] at sz
  exact b.left (capGap (by omega))

private theorem splitImage (u : Pf (p :: Γ) q 1150) (v : Pf (p.imp .bot :: Γ) q 1150)
    (a : depth p ≤ 100) (b : depth q ≤ 750) : Pf Γ q 1180 := by
  let t := q.imp .bot
  have k : Pf (t :: Γ) t 0 := get List.mem_cons_self
  have n := ((extra p k).mp (u.weaken (Θ:=p :: t :: Γ) (by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    exact .tail _ (.tail _ hr)))).impI
  have bad := k.mp ((v.impI.weaken (Θ:=t :: Γ) (fun _ i => .tail _ i)).mp n)
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [t,price,depth,K]
  omega

/-- Any good domain witness z lies below a good height a outside the domain. -/
private theorem insideOutside (s : BaseRows Γ E W R κ l L)
    (zb : Pf Γ (entry E z b) 0) (zr : Pf Γ (.mem z R) 128)
    (sz : Pf Γ (atIndex dcStage z) 128) (sa : Pf Γ (atIndex dcStage a) 192)
    (missing : Pf Γ ((image E a).imp .bot) 0) : Pf Γ (.mem z a) 512 := by
  have axisLaw : Pf Γ (ordLink z a R) 6 := by
    have h : Pf Γ (rename (Fin.elim0 : Fin 0 → Fin _) (axis 0)) 0 := s.compare
    unfold axis at h
    have w := h.specialise z (of_decide_eq_true rfl)
    have u := w.specialise a (of_decide_eq_true rfl)
    exact u.specialise R (of_decide_eq_true rfl)
  have t := ap (ap (ap axisLaw (stageOrd sz)) (stageOrd sa)) zr
  have notLo : Pf Γ ((HF.Formula.mem a z).imp .bot) 12 := by
    let P := HF.Formula.mem a z
    have dom := domainBelow (s.map (Force.addContext Γ P)) (extra P zb)
      (z:=a) (pad (get List.mem_cons_self) (Nat.zero_le 7)) (by decide)
    exact ((extra P missing).mp dom).impI.enlarge (of_decide_eq_true rfl) (by decide)
  let N := (HF.Formula.mem z a).imp .bot
  have ar := ap (ap (extra N t) (show Pf (N::Γ) N 0 from get List.mem_cons_self)) (extra N notLo)
  have im := (s.map (Force.addContext Γ N)).call ar
  exact ((extra N missing).mp im).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

private theorem Second.outside (s : Second Γ E W R κ l L x a)
    (missing : Pf Γ ((image E a).imp .bot) 0)
    (zb : Pf Γ (entry E z b) 0) (zr : Pf Γ (.mem z R) 128)
    (lz : Pf Γ (.mem l z) 128) (sz : Pf Γ (atIndex dcStage z) 128) :
    Pf Γ (Goal E) 1000 := by
  have aa := applyOne (stageDepth.trans (by decide)) s.send s.xa s.px
  have bb := applyOne (stageDepth.trans (by decide)) s.send zb sz
  have za := insideOutside s.toBaseRows zb zr sz aa missing
  have xl := s.below s.xw s.px
  have xz := ordinalStep sz lz xl
  have ab := s.moveMem s.xa zb xz
  obtain ⟨_,_,ki,ij,jl,jx⟩ := s.mid
  exact s.close ki ij jl (pad jx (by decide)) s.top s.px (pad sz (by decide))
    (pad aa (by decide)) (pad bb (by decide)) (pad s.kx (by decide)) (pad xl (by decide))
    (pad lz (by decide)) za (pad ab (by decide)) s.xa zb

private theorem Second.short (s : Second Γ E W R κ l L x a)
    (missing : Pf Γ ((image E a).imp .bot) 0) : Pf Γ (Goal E) 1150 := by
  obtain ⟨_,_,_,_,jl,jx⟩ := s.mid
  have la := s.moveMem jl s.xa jx
  have aa := applyOne (stageDepth.trans (by decide)) s.send s.xa s.px
  have go := s.over (s.call s.old) la aa
  rw [bounded] at go
  apply pad (openStage (h:=1100) go (goalDepth E) ?_) (by decide)
  intro m Δ f i z zr lz sz
  rw [renGoal]
  have t := s.map i
  apply pad (openImage (h:=1000) (t.call zr) (goalDepth (f E)) ?_) (by decide)
  intro k Θ g j b zb
  rw [renGoal]
  have z' := carry j sz
  rw [renIndex] at z'
  exact (t.map j).outside (carry (Force.comp i j) missing) zb (carry j zr) (carry j lz) z'

theorem Second.finish (s : Second Γ E W R κ l L x a) (lt : Pf Γ (entry E l t) 0) :
    Pf Γ (Goal E) 1180 := by
  refine splitImage (p:=image E a) (q:=Goal E) (Γ:=Γ) ?_ ?_ (of_decide_eq_true rfl) (goalDepth E)
  · exact (s.map (Force.addContext Γ (image E a))).long (extra _ lt) (get List.mem_cons_self)
  · exact (s.map (Force.addContext Γ ((image E a).imp .bot))).short (get List.mem_cons_self)

private theorem backMember (s : BaseRows Γ E W R κ l L)
    (xy : Pf Γ (entry E x y) 0) (uv : Pf Γ (entry E u v) 0)
    (h : Pf Γ (.mem y v) d) : Pf Γ (.mem x u) (max d 124 + 1) := by
  have q := applyTwo (P:=.mem 0 1) (by decide) s.relate xy uv
  have r : Pf Γ ((HF.Formula.mem y v).imp (.mem x u)) 124 :=
    q.right (of_decide_eq_true rfl)
  exact pad (ap r h) (by omega)

theorem BaseRows.second (s : BaseRows Γ E W R κ l L)
    (lt : Pf Γ (entry E l t) 0) {b : Fin n}
    {r : Fin n} (k₀ : Pf Γ (entry E κ r) 0) (k₁ : Pf Γ (entry E r b) 0) (k₂ : Pf Γ (entry E b l) 0) :
    Pf Γ (Goal E) 1300 := by
  have first := applyOne (stageDepth.trans (by decide)) s.send k₀ s.stageK
  have mid := applyOne (stageDepth.trans (by decide)) s.send k₁ first
  have top := applyOne (stageDepth.trans (by decide)) s.send k₂ mid
  have bw := ap (canopyPull s.relate k₂ s.left) s.old
  have bl := s.below bw mid
  have rb := backMember s k₁ k₂ bl
  have kr := backMember s k₀ k₁ rb
  have kb := ordinalStep mid rb kr
  let context : Fixed Γ E W R l t := ⟨s.toArea,lt,top⟩
  have stage := context.next k₂ (pad bw (by decide)) (pad mid (by decide)) (s.call s.old)
  apply pad (openStage (h:=1250) stage (goalDepth E) ?_) (by decide)
  intro m Δ f i x xw bx px
  rw [renGoal]
  have h := s.map i
  have kx := ordinalStep px bx (show Pf Δ (.mem (f κ) (f b)) 339 from carry i kb)
  apply pad (openImage (h:=1180) (h.domainLeft xw) (goalDepth (f E)) ?_) (by decide)
  intro n' Θ g j a xa
  rw [renGoal]
  have v := carry j px
  have z := carry (Force.comp i j) top
  rw [renIndex] at v z
  have w : Second Θ _ _ _ _ _ _ (g x) a :=
    ⟨h.map j,carry j xw,pad (carry j kx) (by decide),
     ⟨g (f r),g (f b),carry (Force.comp i j) k₀,carry (Force.comp i j) k₁,carry (Force.comp i j) k₂,carry j bx⟩,z,v,xa⟩
  exact w.finish (t:=g (f t)) (carry (Force.comp i j) lt)

theorem BaseRows.gaps (s : BaseRows Γ E W R κ l L) : Pf Γ (Goal E) 1500 := by
  apply pad (openStep s.sendK (p:=Goal E) (h:=1350) (goalDepth E) ?_) (by decide)
  intro m Δ f i r b k₀ k₁ k₂
  rw [renGoal]
  have c := s.map i
  apply pad (openImage (h:=1300) (c.call c.old) (goalDepth (f E)) ?_) (by decide)
  intro m' Θ g j t lt
  rw [renGoal]
  exact (c.map j).second lt (b:=g b) (r:=g r) (carry j k₀) (carry j k₁) (carry j k₂)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
