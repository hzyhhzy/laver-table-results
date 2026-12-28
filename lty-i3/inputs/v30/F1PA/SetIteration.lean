import F1PA.SetUpper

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

/-! The recursions used by the arithmetic translation, including
existence and uniqueness on *all* members of internal omega. -/
theorem no_self (U : PureZF r) (x : X) : ¬ r x x := by
  intro h
  obtain ⟨a,p⟩ := pair U x x
  obtain ⟨y,hy,mn⟩ := foundation U p.left
  have e := ((p y).mp hy).elim id id
  subst y
  exact mn x h hy

theorem Succ.inj (U : PureZF r) (h : Succ r a b) (k : Succ r c b) (t : Trans r a) : a = c := by
  rcases (k a).mp h.self with e|e
  · rcases (h c).mp k.self with q|q
    · exact False.elim (no_self U a (t c q a e))
    · exact q.symm
  · exact e

theorem insert (U : PureZF r) (a b : X) : ∃ c, ∀ x, r x c ↔ r x a ∨ x = b := by
  obtain ⟨s,hs⟩ := pair U b b
  obtain ⟨t,ht⟩ := pair U a s
  obtain ⟨c,hc⟩ := union U t
  refine ⟨c,fun x => (hc x).trans ?_⟩
  constructor
  · rintro ⟨y,h,k⟩
    rcases (ht y).mp h with rfl|rfl
    · exact .inl k
    · exact .inr (((hs x).mp k).elim id id)
  · rintro (e|rfl)
    · exact ⟨a,ht.left,e⟩
    · exact ⟨s,ht.right,hs.left⟩

theorem Fn.extend (U : PureZF r) (hf : Fn r f d) (hs : Succ r d e) (y : X) :
    ∃ g, Fn r g e ∧ At r g d y ∧ (∀ i x, At r f i x → At r g i x) := by
  obtain ⟨p,hp⟩ := ordered U d y
  obtain ⟨g,hg⟩ := insert U f p
  have keep : ∀ i x, At r f i x → At r g i x :=
    fun _ _ ⟨q,hq,k⟩ => ⟨q,(hg q).mpr (.inl hq),k⟩
  have gd : At r g d y := ⟨p,(hg p).mpr (.inr rfl),hp⟩
  have split : ∀ i x, At r g i x → At r f i x ∨ (i = d ∧ x = y) := by
    rintro i x ⟨q,hq,op⟩
    rcases (hg q).mp hq with h|rfl
    · exact .inl ⟨q,h,op⟩
    · exact .inr (op.inj hp)
  refine ⟨g,⟨?_,?_⟩,gd,keep⟩
  · intro q hq
    rcases (hg q).mp hq with h|rfl
    · obtain ⟨i,hi,m⟩ := hf.1 q h
      exact ⟨i,hs.sub _ hi,m⟩
    · exact ⟨d,hs.self,y,hp⟩
  · intro i hi
    rcases (hs i).mp hi with id' | rfl
    · obtain ⟨x,hx⟩ := hf.get id'
      refine ⟨x,keep _ _ hx,?_⟩
      intro z hz
      rcases split i z hz with fz | ⟨rfl,_⟩
      · exact hf.unique hx fz
      · exact False.elim (no_self U _ id')
    · refine ⟨y,gd,?_⟩
      intro z hz
      rcases split _ _ hz with fz | ⟨_,e⟩
      · exact False.elim (no_self U _ (hf.dom fz))
      · exact e.symm

theorem singleton_map (U : PureZF r) (ho : Empty r o) (hs : Succ r o d) (x : X) :
    ∃ f, Fn r f d ∧ At r f o x := by
  have base : Fn r o o := ⟨fun y h => False.elim (ho y h),fun y h => False.elim (ho y h)⟩
  obtain ⟨f,hf,t,_⟩ := base.extend U hs x
  exact ⟨f,hf,t⟩

def RecGraph (r : X → X → Prop) (B : X → Prop) (F : X → X → Prop) (m a : X) :=
  ∃ d f o, Succ r m d ∧ Fn r f d ∧ Empty r o ∧ (∃ z, B z ∧ At r f o z) ∧
    At r f m a ∧ ∀ i, r i m → ∃ j u v, Succ r i j ∧ At r f i u ∧ At r f j v ∧ F u v

namespace RecGraph
variable {B : X → Prop} {F : X → X → Prop}

theorem start (U : PureZF r) (ho : Empty r o) (b : B x) : RecGraph r B F o x := by
  obtain ⟨d,hd⟩ := succ U o
  obtain ⟨f,hf,t⟩ := singleton_map U ho hd x
  exact ⟨_,_,_,hd,hf,ho,⟨x,b,t⟩,t,fun i h => False.elim (ho i h)⟩

theorem next (U : PureZF r) (h : RecGraph r B F m a)
    (s : Succ r m n) (step : F a b) : RecGraph r B F n b := by
  obtain ⟨d,f,o,hd,hf,ho,⟨z,bz,fz⟩,fa,run⟩ := h
  have e := hd.unique U s
  subst d
  obtain ⟨c,hc⟩ := succ U n
  obtain ⟨g,hg,gb,keep⟩ := hf.extend U hc b
  refine ⟨_,_,_,hc,hg,ho,⟨_,bz,keep _ _ fz⟩,gb,?_⟩
  intro i hi
  rcases (s i).mp hi with im|rfl
  · obtain ⟨j,x,y,ij,fx,fy,xy⟩ := run i im
    exact ⟨_,_,_,ij,keep _ _ fx,keep _ _ fy,xy⟩
  · exact ⟨_,_,_,s,keep _ _ fa,gb,step⟩

open LaverReflection (joinZ andS exZ notZ memZ eqZ atZ)
def badZ (z f g w : T) : Z := exZ fun a => exZ fun b =>
  joinZ andS (atZ f z a) (joinZ andS (atZ g z b)
    (notZ (joinZ andS (eqZ a b) (memZ a w))))

theorem cut_bad (U : PureZF r) (d f g w : X) : ∃ D, ∀ z, r z D ↔
    r z d ∧ ∃ a b, At r f z a ∧ At r g z b ∧ ¬(a = b ∧ r a w) := by
  let s := setAt (setAt (fun _ => f) 2 g) 3 w
  apply cut U d (s := s) (i := N 4) (φ := badZ (N 0) (N 1) (N 2) (N 3))
  intro z
  have hz : Slot (N 4) (setAt s 0 z) (N 0) z := ⟨by decide,rfl⟩
  have hf : Slot (N 4) (setAt s 0 z) (N 1) f := ⟨by decide,rfl⟩
  have hg : Slot (N 4) (setAt s 0 z) (N 2) g := ⟨by decide,rfl⟩
  have hw : Slot (N 4) (setAt s 0 z) (N 3) w := ⟨by decide,rfl⟩
  apply View.ex; intro a
  apply View.ex; intro b
  exact (view_At hf.wk.wk hz.wk.wk Slot.top.wk).both
    ((view_At hg.wk.wk hz.wk.wk Slot.top).both
      ((View.eq Slot.top.wk Slot.top).both (View.mem Slot.top.wk hw.wk.wk)).neg)

theorem uniqueIn {space : X} (U : PureZF r) (hw : Omega r w) (hm : NatSet r m)
    (init : ∀ x y, B x → B y → x = y ∧ r x space)
    (det : ∀ x y z, r x space → F x y → F x z → y = z ∧ r y space)
    (h : RecGraph r B F m a) (q : RecGraph r B F m b) : a = b := by
  obtain ⟨d,f,o,hd,hf,ho,⟨x,bx,hf₀⟩,ha,stepf⟩ := h
  obtain ⟨_,g,o',_,hg,ho',⟨x',bx',hg₀⟩,hb,stepg⟩ := q
  obtain ⟨ex0,xw⟩ := init _ _ bx bx'
  subst x'
  apply Classical.byContradiction
  intro ne
  obtain ⟨D,hD⟩ := cut_bad U d f g space
  have bad : r m D := (hD m).mpr ⟨hd.self,a,b,ha,hb,fun e => ne e.1⟩
  obtain ⟨j,hj,minimal⟩ := foundation U bad
  obtain ⟨hjd,s,t,hfs,hgt,hst⟩ := (hD j).mp hj
  obtain ⟨tr,sub,_⟩ := nice U hw hm
  have jw : r j w := ((hd j).mp hjd).elim (sub j) fun eq => eq ▸ (hw m).mpr hm
  rcases (nice U hw ((hw j).mp jw)).2.2 with hj₀ | ⟨i,hij⟩
  · have eq := hj₀.unique U ho
    have eq' := hj₀.unique U ho'
    have sx := hf.unique hfs (show At r f j x from eq.symm ▸ hf₀)
    exact hst ⟨sx.trans (hg.unique (eq'.symm ▸ hg₀) hgt),sx.symm ▸ xw⟩
  · have him : r i m := by
      rcases (hd j).mp hjd with jm | rfl
      · exact tr j jm i hij.self
      · exact hij.self
    obtain ⟨jf,u,v,sf,hfu,hfv,uv⟩ := stepf i him
    obtain ⟨jg,u',v',sg,hgu,hgv,uv'⟩ := stepg i him
    have smaller : u = u' ∧ r u space := by
      apply Classical.byContradiction
      intro neq
      exact minimal i hij.self ((hD i).mpr ⟨hd.sub i him,u,u',hfu,hgu,neq⟩)
    obtain ⟨equal,uw⟩ := smaller
    subst u'
    have sv := hf.unique hfs (show At r f j v from sf.unique U hij ▸ hfv)
    have tv := hg.unique hgt (show At r g j v' from sg.unique U hij ▸ hgv)
    obtain ⟨ee,vw⟩ := det _ _ _ uw uv uv'
    exact hst ⟨sv.trans (ee.trans tv.symm),sv.symm ▸ vw⟩

theorem unique (U : PureZF r) (hw : Omega r w) (hm : NatSet r m)
    (init : ∀ x y, B x → B y → x = y ∧ r x w)
    (det : ∀ x y z, r x w → F x y → F x z → y = z ∧ r y w)
    (h : RecGraph r B F m a) (q : RecGraph r B F m b) : a = b :=
  uniqueIn U hw hm (space:=w) init det h q

end RecGraph

end
end F1PA.Sets

