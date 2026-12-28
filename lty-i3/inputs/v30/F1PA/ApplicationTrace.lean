import F1PA.RankImage
/-! Read the trace of an actual application using one bounded restriction.
This is an internal proof, with no use of external well-foundedness. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
variable {X M I J : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}

open LTF.A.Model (add mul lt_irrefl le_refl zero_le lt_succ lt_of_lt_of_le
 lt_of_le_of_lt le_of_lt lt_succ_self zero_lt_succ le_trans le_of_not_lt not_lt_of_le lt_trans)
variable [Ops M] {A : Presentation r w M}

variable {θ δ η U V W R T' G H Y d q o s t : X}

variable {a' b' c' f' g' : X}


theorem MemTrace.cut (u : MemTrace r U f R) (s : TraceSlice r V R t) (sub : Sub r V U) :
    MemTrace r V f t := by
  intro q
  rw [s,u]
  constructor
  · rintro ⟨⟨x,_,y,_,op,h⟩,a,b,av,bv,o⟩
    obtain ⟨rfl,rfl⟩ := op.inj o
    exact ⟨_,av,_,bv,op,h⟩
  rintro ⟨x,hx,y,hy,o,d⟩
  exact ⟨⟨_,sub _ hx,_,sub _ hy,o,d⟩,_,_,hx,hy,o⟩

theorem MemTrace.reads (Zf : PureZF r) (h : MemTrace r V f R) : ReadsTrace r V R f := by
  intro x hx y hy
  rw [h.read Zf]
  exact ⟨fun z => z.2.2,fun z => ⟨hx,hy,z⟩⟩

theorem OP.entry (Zf : PureZF r) (o : OP r q x y) (s : X) : r q s ↔ At r s x y := by
  refine ⟨fun h => ⟨_,h,o⟩,?_⟩
  rintro ⟨z,h,p⟩
  exact p.unique Zf o ▸ h

theorem Applied.extend (h : Applied r l j f f') (al : r a l) (R : Level r a V)
    (t : Restricted r f V u) (d : At r j u g) (e : At r g x y) : At r f' x y := by
  obtain ⟨q,m,o⟩ := e
  exact ⟨_,(h _).mpr ⟨a,al,V,u,g,R,t,d,m⟩,o⟩

namespace Presentation
variable [IsPA M] (A : Presentation r w M)
include A

theorem application_trace (lim : Limit r l) (L : Level r l v) (J : Elem r j v v)
    (th : r θ l) (B : Limit r θ) (W : Level r θ U)
    (E : Elem r f v v) (app : Applied r l j f f') (F : Fn r f' v)
    (H : MemTrace r U j g) (P : MemTrace r U f T') (Q : MemTrace r U f' R) :
    Compose r θ U g T' R := by
  constructor
  · intro q h
    obtain ⟨x,hx,y,hy,e,_⟩ := (Q _).mp h
    exact ⟨x,y,hx,hy,e⟩
  rintro a at' V rank q ⟨x,y,hx,hy,o⟩ s cut
  have al := lim.1.1 _ th _ at'
  have vt := L.transitive lim.1.1
  have vu := W.below A.U B.1 at' rank
  have vv := L.member A.U lim.1 al rank
  obtain ⟨u,restr⟩ := E.1.1.truncate A.U (L.below A.U lim.1 al rank)
  have uv := L.restriction_mem A.U lim vv E restr
  obtain ⟨D,jd⟩ := J.1.1.get vv
  obtain ⟨G,jg⟩ := J.1.1.get uv
  have sub := A.rank_image lim L J al rank jd
  have dom := A.carry_domain vt vt J jd jg (fun _ h => restr.1.get h)
  obtain ⟨z,m⟩ := dom _ (sub _ hx)
  have val := app.extend al rank restr jg m
  obtain ⟨I,mem,iu,keep⟩ := W.space A.U B at' rank
  have su := keep s fun z h => mem z ((cut z).mp h).2
  have qu := iu _ (mem _ ⟨x,y,hx,hy,o⟩)
  obtain ⟨S,js⟩ := J.1.1.get (L.below A.U lim.1 th W s su)
  have read := ((P.cut cut vu).same restr E.1.1 (fun _ h => h)).reads A.U
  have dst := A.carry_trace vt vt J jd js jg read
  rw [H.at_value A.U J.1.1 su qu js,o.entry A.U R,o.entry A.U S,
    Q.at_value A.U F (vu _ hx) (vu _ hy) val,dst x (sub _ hx) y (sub _ hy)]
  constructor
  · exact fun e => ⟨_,m,e⟩
  rintro ⟨t,gt,yt⟩
  have e := F.unique (app.extend al rank restr jg gt) val
  exact e ▸ yt

end Presentation

theorem Core.transfer (Zf : PureZF r) (C : Core r w l v j k p)
    (th : r θ l) (B : Limit r θ) (L : Level r θ U) (H : MemTrace r U j g) :
    Transfer r w l v j p θ U g := by
  obtain ⟨M,ops,pa,⟨A⟩⟩ := arithmetic_exists X r Zf w C.1
  intro i _ f y _ E app F R T h u
  exact A.application_trace C.2.1 C.2.2.2.1 C.2.2.2.2.1 th B L E app F H h u

end
end F1PA.Sets
