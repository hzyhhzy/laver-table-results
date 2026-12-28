import F1PA.Statement
import LTF.B.FromTape.Readers

/-! None of the symbols introduced by the two extra set-theory
schemes can capture variables of the arithmetic proof checker. -/
namespace F1PA.Fixed
open LTF.B.FromTape.Source (Stable Template)
open LTF.B.FromTape.Source.Stability
open LaverReflection (T N)
variable {x y z w l V j κ J i m b f g : T}

theorem restrict (G : Stable g) (D : Stable x) (F : Stable f) :
    Template (restricted g x f) :=
  conj (func F D) (u2 fun _ a _ b => arr (entry F a b) (entry G a b))

theorem applyOp (L : Stable l) (A : Stable j) (G : Stable g) (F : Stable f) :
    Template (applied l j g f) :=
  univ fun _ p => equiv (mem p F) (inS L fun _ a => e3 fun _ d _ r _ u =>
    conj (stage a d) (conj (restrict G d r) (conj (entry A r u) (mem p u))))

theorem orbital (W : Stable w) (L : Stable l) (A : Stable j) (K : Stable κ) :
    Template (orbit w l j κ) :=
  conj (map K W L) (conj
    (e2 fun _ o _ a => conj (empty o) (conj (entry K o a) (conj (ord a)
      (conj (neg (entry A a a)) (onS a fun _ b => entry A b b)))))
    (conj (onS W fun _ t => e3 fun _ k _ a _ b => conj (succ t k)
      (conj (entry K t a) (conj (entry K k b) (entry A a b))))
      (onS L fun _ a => inS W fun _ n => exist fun _ b => conj (entry K n b) (mem a b))))

theorem iterates (W : Stable w) (L : Stable l) (U : Stable V) (A : Stable j) (P : Stable J) :
    Template (powers w l V j J) :=
  conj (func P W) (conj (exist fun _ o => conj (empty o) (entry P o A))
    (onS W fun _ t => e3 fun _ k _ a _ b => conj (succ t k) (conj (entry P t a)
      (conj (entry P k b) (conj (elem a U U) (applyOp L A a b))))))

theorem common (W : Stable w) (L : Stable l) (U : Stable V)
    (A : Stable j) (K : Stable κ) (P : Stable J) :
    Template (core w l V j κ J) :=
  conj (omegaSet W) (conj (lim L) (conj (mem W L) (conj (stage L U)
    (conj (elem A U U) (conj (orbital W L A K) (iterates W L U A P))))))

theorem addition (X : Stable x) (Y : Stable y) (Z : Stable z) :
    Template (LaverReflection.addZ x y z) :=
  e3 fun _ d _ a _ o => conj (succ Y d) (conj (func a d) (conj (empty o)
    (conj (exist fun _ b => conj (eqn X b) (entry a o b)) (conj (entry a Y Z)
      (onS Y fun _ t => e3 fun _ k _ u _ v => conj (succ t k)
        (conj (entry a t u) (conj (entry a k v) (succ u v))))))))

theorem limitAt (K : Stable κ) (I : Stable i) (M : Stable m) (B : Stable b) :
    Template (boundAt κ i m b) :=
  exist fun _ n => conj (addition I M n) (entry K n B)

theorem descent (M : Stable m) (W : Stable w) (L : Stable l)
    (K : Stable κ) (P : Stable J) (X : Stable x) : Template (descending m w l κ J x) :=
  conj (map X W L) (onS W fun _ t => e3 fun _ k _ a _ b => e3 fun _ u _ v _ y =>
    conj (succ t k) (conj (entry X t a) (conj (entry X k b) (conj (entry P t u)
      (conj (limitAt K t M v) (conj (mem a v) (conj (entry u a y) (mem b y))))))))

theorem cone (M : Stable m) (W : Stable w) (K : Stable κ) (P : Stable J) :
    Template (coneAt m w κ J) :=
  e3 fun _ t _ u _ d => conj (lim t) (conj (stage t u) (conj (func d W)
    (onS W fun _ i => e3 fun _ k _ f _ b => e3 fun _ v _ g _ h =>
      conj (succ i k) (conj (entry P i f) (conj (limitAt K i M b) (conj (stage b v)
        (conj (entry d i g) (conj (entry d k h) (conj (elem g v u)
          (onS v fun _ x => e2 fun _ y _ z =>
            conj (entry f x y) (conj (entry h y z) (entry g x z))))))))))))

theorem scheme (k : Kind) (M : Stable m) : Template (extra k m) := by
  unfold extra
  refine conj (natural M) (conj (neg (empty M))
    (e3 fun _ w _ l _ v => e3 fun _ j _ a _ p => conj (common w l v j a p) ?_))
  cases k with
  | seg => exact neg (exist fun _ x => descent M w l a p x)
  | cone => exact cone M w a p

theorem stable (k : Kind) : Stable (extra k (N 0) (N 1)) :=
  scheme k (num 0) _ (num 1)

end F1PA.Fixed
