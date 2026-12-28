import F1PA.SetElem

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

/-- The commutative cone excludes an internal descent.  No external
recursion on the omega of a possibly ill-founded model occurs here. -/
theorem excludes (U : PureZF r) (hm : NatSet r m) (C : Core r w l v j k p)
    (H : Cone r m w k p) (D : Descent r m w l k p a) : False := by
  obtain ⟨hw,hl,_,_,_,orbit,powers⟩ := C
  obtain ⟨t,B,d,_,_,hd,cone⟩ := H
  obtain ⟨seq,desc⟩ := D
  have point : ∀ i, r i w → ∀ x g, At r a i x → At r d i g →
      ∃ A, Elem r g A B ∧ r x A := by
    intro i iw x g ax dg
    obtain ⟨_,_,_,_,b,_,_,ax',_,_,kb,xb,_,_⟩ := desc i iw
    obtain ⟨_,_,c,A,g',_,_,_,kc,lev,dg',_,eg,_⟩ := cone i iw
    have eq := kb.unique U hw hm orbit.1.1 kc
    have eqx := seq.1.unique ax' ax
    have eqg := hd.unique dg' dg
    subst c
    subst g'
    refine ⟨A,eg,lev.contains U (hl.1.2.1 b (kb.mem orbit.1)) x ?_⟩
    exact eqx ▸ xb
  obtain ⟨I,hI⟩ := cut_Image U B w a d
  obtain ⟨o,ho⟩ := empty U w
  have ow := hw.zero U ho
  obtain ⟨x₀,hx₀⟩ := seq.1.get ow
  obtain ⟨g₀,hg₀⟩ := hd.get ow
  obtain ⟨_,eg₀,dom₀⟩ := point o ow x₀ g₀ hx₀ hg₀
  obtain ⟨z₀,hz₀⟩ := eg₀.1.1.get dom₀
  have mem₀ := (hI z₀).mpr ⟨eg₀.1.2 _ _ hz₀,o,ow,x₀,g₀,hx₀,hg₀,hz₀⟩
  obtain ⟨z,hz,minimal⟩ := foundation U mem₀
  obtain ⟨_,i,iw,x,g,ax,dg,gz⟩ := (hI z).mp hz
  obtain ⟨s,x',y,f,b,u,su,ax',ay,pf,kb,xb,fx,yu⟩ := desc i iw
  obtain ⟨s',f',b',A,g',h,su',pf',kb',lev,dg',dh,eg,commute⟩ := cone i iw
  have es := su'.unique U su
  have ex' := seq.1.unique ax' ax
  have ef := powers.1.unique pf' pf
  have eb := kb'.unique U hw hm orbit.1.1 kb
  have eg' := hd.unique dg' dg
  subst s'
  subst x'
  subst f'
  subst b'
  subst g'
  have xA := lev.contains U (hl.1.2.1 b (kb.mem orbit.1)) x xb
  obtain ⟨u',z',fx',hu,gz'⟩ := commute x xA
  obtain ⟨_,_,_,_,pfi,_,efi,_⟩ := powers.2.2 i iw
  have eqf := powers.1.unique pfi pf
  rw [eqf] at efi
  have eu := efi.1.1.unique fx' fx
  have ez := eg.1.1.unique gz' gz
  subst u'
  subst z'
  have sw := hw.next U iw su
  obtain ⟨_,eh,hy⟩ := point s sw y h ay dh
  obtain ⟨q,hq⟩ := eh.1.1.get hy
  exact minimal q (eh.preserves U hq hu yu) ((hI q).mpr ⟨eh.1.2 _ _ hq,s,sw,y,h,ay,dh,hq⟩)

theorem cone_seg (U : PureZF r) (m : X) (h : HasCone r m) : HasSeg r m := by
  obtain ⟨hm,pos,w,l,v,j,k,p,C,H⟩ := h
  exact ⟨hm,pos,w,l,v,j,k,p,C,fun ⟨_,D⟩ => excludes U hm C H D⟩

open LaverReflection (allZ joinZ impS)

/-- The literal checker uses the numeral 1, while the general binder
constructor uses the expression 0 + 1. The slot equality is numerical. -/
def matrixZ := joinZ impS (extra .cone (N 0)) (extra .seg (N 0))

theorem view_matrix (r : X → X → Prop) (s : Nat → X) (m : X) :
    View r (N 1) (setAt s 0 m) matrixZ (HasCone r m → HasSeg r m) := by
  have h : Slot (N 1) (setAt s 0 m) (N 0) m := ⟨by decide,rfl⟩
  exact (view_HasCone h).imp (view_HasSeg h)

theorem ixAll {A : Fm} {t : T} (c : A.code = ix t) :
    (Fm.all 0 A).code = ix (LaverReflection.allS (N 0) t) := by
  rw [Fm.code,c]; rfl

def uniformZ : Z := fun _ => Scheme.uniform

theorem view_uniform (r : X → X → Prop) (s : Nat → X) :
    View r (N 0) s uniformZ (∀ m, HasCone r m → HasSeg r m) := by
  obtain ⟨A,c,_⟩ := view_matrix r s (s 0)
  refine ⟨.all 0 A,?_,?_⟩
  · exact ixAll c
  · rw [Holds]
    exact forall_congr' fun m => (view_matrix r s m).atForm c

open LTF.HUGE.Standard (Proved completeness)
open LTF.HUGE.Finite

theorem pure_derivation : ∃ A : Fm, A.code = StdN.val StdN.empty (Scheme.uniform 0) ∧
    Proved A := by
  obtain ⟨A,c,_⟩ := view_uniform (fun _ _ : Unit => False) (fun _ => ())
  refine ⟨A,c,completeness ?_⟩
  intro X r U s
  exact ((view_uniform r s).atForm c).mpr (cone_seg U)

theorem fixed_proof : FixedProof := by
  obtain ⟨A,c,h⟩ := pure_derivation
  have t : ZF.TheoremOf .cone A.code := LTF.HUGE.Rows.into_scheme h
  rw [c] at t
  obtain ⟨d,hd⟩ := (ZF.code_iff .cone _).mpr t
  exact ⟨d,(satNat _ _).mp hd⟩

end
end F1PA.Sets

namespace F1PA
open Laver.Arith (PA)
theorem proof_translation : PA ProofTranslation := compile_proofs Sets.fixed_proof
theorem reflection_translation : PA ((RF .cone).imp (RF .seg)) :=
  compile_reflection Sets.fixed_proof

theorem remaining (read : ReadBack .cone) (run : ZFRun) : Target :=
  along_manuscript read Sets.fixed_proof run
end F1PA

