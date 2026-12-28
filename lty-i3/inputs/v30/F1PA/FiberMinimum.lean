import F1PA.SerialCode

namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B (Fm holds_iffF holds_exF holds_andF)
open LTF.B.Fm (Holds setAt)
open LaverReflection (T Z N)
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {X : Type} {r : X → X → Prop} {x y z a b c d e f g h k i j l m n o p s t u v w : X}

/-- A serial family suffices. Use the minimum in each fiber, rather
than making infinitely many consecutive choices of successors. -/
theorem cut_fiber (U : PureZF r) (l d t : X) : ∃ c, ∀ x, r x c ↔ r x l ∧ At r d t x := by
  apply cut U l (i := N 3) (s := setAt (fun _ => d) 2 t)
    (φ := LaverReflection.atZ (N 1) (N 2) (N 0))
  intro x
  apply view_At
  all_goals exact ⟨by decide,rfl⟩

theorem cut_select (U : PureZF r) (d w : X) : ∃ c, ∀ a, r a c ↔ r a d ∧ Select r a d w := by
  apply cut U d (i := N 3) (s := setAt (fun _ => d) 2 w)
    (φ := selectZ (N 0) (N 1) (N 2))
  intro a
  apply view_Select
  all_goals exact ⟨by decide,rfl⟩

theorem cut_occupied (U : PureZF r) (d w : X) :
    ∃ c, ∀ t, r t c ↔ r t w ∧ Occupied r t d := by
  apply cut U w (i := N 2) (s := fun _ => d) (φ := occupiedZ (N 0) (N 1))
  intro t
  apply view_Occupied
  all_goals exact ⟨by decide,rfl⟩

theorem Serial.range (H : Serial r m w k p d) (L : Ordinal r l)
    (K : Maps r k w l) (iw : r i w) (h : At r d i x) : r x l := by
  obtain ⟨_,_,_,b,_,_,_,kb,xb,_⟩ := H.2 i iw x h
  exact L.1 b (kb.mem K) x xb

theorem Serial.total (H : Serial r m w k p d) (U : PureZF r) (W : Omega r w)
    (iw : r i w) : Occupied r i d := by
  obtain ⟨a,ha⟩ := cut_occupied U d w
  have ind : Ind r a := by
    constructor
    · obtain ⟨o,x,ho,hx⟩ := H.1
      exact ⟨o,(ha o).mpr ⟨W.zero U ho,x,hx⟩,ho⟩
    · intro j hj
      obtain ⟨jw,x,hx⟩ := (ha j).mp hj
      obtain ⟨u,y,_,_,_,ju,_,_,_,_,_,hy,_⟩ := H.2 j jw x hx
      exact ⟨u,(ha u).mpr ⟨W.next U jw ju,y,hy⟩,ju⟩
  exact ((ha i).mp (((W i).mp iw) a ind)).2

theorem Serial.minimum (H : Serial r m w k p d) (U : PureZF r) (W : Omega r w)
    (L : Ordinal r l) (K : Maps r k w l) (iw : r i w) : ∃ x, Least r d i x := by
  obtain ⟨c,hc⟩ := cut_fiber U l d i
  obtain ⟨z,hz⟩ := H.total U W iw
  obtain ⟨x,hx,sm⟩ := foundation U ((hc z).mpr ⟨H.range L K iw hz,hz⟩)
  exact ⟨x,((hc x).mp hx).2,fun y hy q => sm y hy ((hc y).mpr ⟨H.range L K iw q,q⟩)⟩

theorem Least.compare (h : Least r d i x) (g : At r d i y)
    (L : Ordinal r l) (xl : r x l) (yl : r y l) : r x y ∨ x = y :=
  (L.2.2 x xl y yl).imp id fun v => v.resolve_right fun e => h.2 _ e g

theorem selected (ha : ∀ a, r a f ↔ r a d ∧ Select r a d w) :
    At r f i x ↔ r i w ∧ Least r d i x := by
  constructor
  · rintro ⟨a,h,op⟩
    obtain ⟨_,t,tw,y,q,min⟩ := (ha a).mp h
    obtain ⟨rfl,rfl⟩ := op.inj q
    exact ⟨tw,min⟩
  · rintro ⟨iw,min⟩
    obtain ⟨a,ad,op⟩ := min.1
    exact ⟨a,(ha a).mpr ⟨ad,i,iw,x,op,min⟩,op⟩

theorem Serial.descent (H : Serial r m w k p d) (U : PureZF r) (W : Omega r w)
    (L : Ordinal r l) (K : Maps r k w l) : ∃ a, Descent r m w l k p a := by
  obtain ⟨a,ha⟩ := cut_select U d w
  refine ⟨a,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro u hu
    obtain ⟨_,t,tw,x,op,_⟩ := (ha u).mp hu
    exact ⟨t,tw,x,op⟩
  · intro i iw
    obtain ⟨x,hx⟩ := H.minimum U W L K iw
    refine ⟨x,(selected ha).mpr ⟨iw,hx⟩,?_⟩
    intro y hy
    have gy := ((selected ha).mp hy).2
    have cmp := hx.compare gy.1 L (H.range L K iw hx.1) (H.range L K iw gy.1)
    exact cmp.resolve_left fun xy => gy.2 x xy hx.1
  · intro i x h
    obtain ⟨iw,min⟩ := (selected ha).mp h
    exact H.range L K iw min.1
  · intro i iw
    obtain ⟨x,hx⟩ := H.minimum U W L K iw
    obtain ⟨u,y,f,b,z,su,pf,kb,xb,fx,tz,hy,yz⟩ := H.2 i iw x hx.1
    have uw := W.next U iw su
    obtain ⟨v,hv⟩ := H.minimum U W L K uw
    refine ⟨u,x,v,f,b,z,su,(selected ha).mpr ⟨iw,hx⟩,(selected ha).mpr ⟨uw,hv⟩,
      pf,kb,xb,fx,?_⟩
    rcases hv.compare hy L (H.range L K uw hv.1) (H.range L K uw hy) with vy|rfl
    · exact tz y yz v vy
    · exact yz

theorem no_serial (U : PureZF r) (m : X) (h : HasSeg r m) : NoSerial r m := by
  obtain ⟨nat,pos,w,l,v,j,k,p,C,no⟩ := h
  refine ⟨nat,pos,w,l,v,j,k,p,C,?_⟩
  rintro ⟨d,hd⟩
  exact no (hd.descent U C.1 C.2.1.1 C.2.2.2.2.2.1.1)

end
end F1PA.Sets

