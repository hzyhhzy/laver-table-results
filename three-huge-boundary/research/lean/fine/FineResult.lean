import FineLocate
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

theorem fineWitness {d : Nat} (hit : fineWord d ≠ 0) :
    Covers (treeAt (Hierarchy.fastEpsilon 120)) d ∧
    Covers (linesAt (Hierarchy.fastEpsilon 119)) d :=
  covers (witness_limit_of_funded (fineFunding hit))

theorem shortBelowFine {d : Nat} (hit : fineWord d ≠ 0) :
    ∃ a b,
      IsGreatest (insert 0 (minima (treeAt (Hierarchy.fastEpsilon 120)))) a ∧
      IsGreatest (insert 0 (minima (linesAt (Hierarchy.fastEpsilon 119)))) b ∧
      a < d ∧ b < d := by
  have hd : Two.Funded d := fineFunding hit
  obtain ⟨t,l⟩ := fineWitness hit
  obtain ⟨a,u,atop⟩ := t.maximum hd.pos
  obtain ⟨b,v,btop⟩ := l.maximum hd.pos
  exact ⟨a,b,u,v,atop,btop⟩

theorem between_16_17_finer (h : ThreeHuge.H4.{u}) :
    ∃ a b c d e f g,
      IsGreatest (insert 0 (minima (treeAt (Hierarchy.fastEpsilon 120)))) a ∧
      IsGreatest (insert 0 (minima (linesAt (Hierarchy.fastEpsilon 119)))) b ∧
      FirstAt 1 (2^16) c ∧ IsLeast {i | fineWord i ≠ 0} d ∧
      IsLeast {i | pivotWord i ≠ 0} e ∧ IsLeast {i | word i ≠ 0} f ∧
      FirstAt 1 (2^17) g ∧ c < d ∧ d < e ∧ e < f ∧ f < g ∧
      a < d ∧ b < d ∧ Long Cert.closedWord ∧ Long Cert.seventeen := by
  obtain ⟨m,p,q,r,s,t,u,v,w,x,y,z⟩ := fineChain h
  have a' := p.trans (q.trans (r.trans s))
  have b' := t.trans (u.trans (v.trans w))
  have cm := y.trans z
  have pm := x.trans cm
  have fm := b'.trans pm
  have test := fineFirst fm
  have prev := first_word cm
  obtain ⟨a,b,l,k,sa,sb⟩ := shortBelowFine (show fineWord (fine tables m + 1) ≠ 0 from test.1)
  exact ⟨a,b,_,_,_,_,_,l,k,cross_action (a'.trans fm),test,pivot_first pm,prev,cross_action z,
    Nat.succ_lt_succ a',Nat.succ_lt_succ b',Nat.succ_lt_succ x,Nat.succ_lt_succ y,sa,sb,
    no_short_word_of_hit (show word (Q5.Lower.Third.cut tables m + 1) ≠ 0 from prev.1),
    no_short_seventeen y z⟩

#print axioms fineWitness
#print axioms shortBelowFine
#print axioms between_16_17_finer
end Q5Bounds.ThirdBarrier
