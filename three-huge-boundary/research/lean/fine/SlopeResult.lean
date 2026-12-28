import SlopeLocate
import FineResult
import ThirdBound

/-!
An earlier point of the 3-huge witness bound in the interval from q(16) to q(17).
A direct proof using the original six-edge diagram, without an extension
of the reflection interface.
-/
noncomputable section
set_option autoImplicit false
namespace Q5Bounds.ThirdBarrier
open Q5 Q5.Lower FiniteTable Q5Bounds.Membership Q5.Lower.Third
universe u

theorem slopeWitness {d : Nat} (hit : slopeWord d ≠ 0) :
    Covers (treeAt (Hierarchy.fastEpsilon 120)) d ∧
    Covers (linesAt (Hierarchy.fastEpsilon 119)) d :=
  covers (witness_limit_of_funded (slopeFunding hit))

theorem shortBelowSlope {d : Nat} (hit : slopeWord d ≠ 0) :
    ∃ a b,
      IsGreatest (insert 0 (minima (treeAt (Hierarchy.fastEpsilon 120)))) a ∧
      IsGreatest (insert 0 (minima (linesAt (Hierarchy.fastEpsilon 119)))) b ∧
      a < d ∧ b < d := by
  have hd : Two.Funded d := slopeFunding hit
  obtain ⟨t,l⟩ := slopeWitness hit
  obtain ⟨a,u,atop⟩ := t.maximum hd.pos
  obtain ⟨b,v,btop⟩ := l.maximum hd.pos
  exact ⟨a,b,u,v,atop,btop⟩

theorem between_16_17_slope (h : ThreeHuge.H4.{u}) :
    ∃ a b c d e f g,
      IsGreatest (insert 0 (minima (treeAt (Hierarchy.fastEpsilon 120)))) a ∧
      IsGreatest (insert 0 (minima (linesAt (Hierarchy.fastEpsilon 119)))) b ∧
      FirstAt 1 (2^16) c ∧ IsLeast {i | slopeWord i ≠ 0} d ∧
      IsLeast {i | fineWord i ≠ 0} e ∧ IsLeast {i | word i ≠ 0} f ∧
      FirstAt 1 (2^17) g ∧ c < d ∧ d < e ∧ e < f ∧ f < g ∧
      a < d ∧ b < d ∧ Long Cert.closedWord ∧ Long Cert.seventeen := by
  obtain ⟨m,p,q,r,s,t,u,v,w,z⟩ := slopeChain h
  have a' := p.trans (q.trans r)
  have b' := s.trans t
  have cm := w.trans z
  have fm := (u.trans v).trans cm
  have sm := b'.trans fm
  have test := slopeFirst sm
  have prev := first_word cm
  obtain ⟨a,b,l,k,sa,sb⟩ := shortBelowSlope (show slopeWord (slope tables m + 1) ≠ 0 from test.1)
  exact ⟨a,b,_,_,_,_,_,l,k,cross_action (a'.trans sm),test,fineFirst fm,prev,cross_action z,
    Nat.succ_lt_succ a',Nat.succ_lt_succ b',Nat.succ_lt_succ (u.trans v),Nat.succ_lt_succ w,sa,sb,
    no_short_word_of_hit (show word (Q5.Lower.Third.cut tables m + 1) ≠ 0 from prev.1),
    no_short_seventeen w z⟩

#print axioms slopeWitness
#print axioms shortBelowSlope
#print axioms between_16_17_slope
end Q5Bounds.ThirdBarrier
