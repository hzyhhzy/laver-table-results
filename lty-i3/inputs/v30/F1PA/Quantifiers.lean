import F1PA.OmegaPA

/-! Additional admissible rules in the actual Hilbert checker.
Freshness and substitution mean that the associated syntax rows exist. -/
namespace F1PA.ZF
open LTF.A.Model
open LTF.B.FromTape.Source
noncomputable section
variable {M : Type} [Ops M] {k : Kind} {x y i j u v p q r t : M}
def Fresh (k : Kind) (x p : M) := Row k 1 [p,x]
def Subrow (k : Kind) (x y p q : M) := Row k 2 [p,x,y,q]

variable [IsPA M]
theorem Fresh.eq (l : i ≠ x) (r : j ≠ x) : Fresh k x (equal i j) :=
  absent_in (.inl ⟨i,j,.inl rfl,l,r⟩)
theorem Fresh.mem (l : i ≠ x) (r : j ≠ x) : Fresh k x (member i j) :=
  absent_in (.inl ⟨i,j,.inr rfl,l,r⟩)
theorem Fresh.neg (a : Fresh k x p) : Fresh k x (negS p) :=
  absent_in (.inr (.inl ⟨p,rfl,a⟩))
theorem Fresh.imp (a : Fresh k x p) (b : Fresh k x q) : Fresh k x (impS p q) :=
  absent_in (.inr (.inr (.inl ⟨p,q,rfl,a,b⟩)))
theorem Fresh.both (a : Fresh k x p) (b : Fresh k x q) : Fresh k x (andS p q) :=
  (a.imp b.neg).neg
theorem Fresh.all (a : Fresh k x p) (i : M) : Fresh k x (allS i p) :=
  absent_in (.inr (.inr (.inr ⟨i,p,rfl,.inr a⟩)))
theorem Fresh.ex (a : Fresh k x p) (i : M) : Fresh k x (exS i p) := (a.neg.all i).neg
theorem Fresh.binder (k : Kind) (x p : M) : Fresh k x (exS x p) :=
  Fresh.neg (bound k x (negS p))
theorem replace_in (e : Replace (refs (Sequence.Prov (step k))) p x y q) : Subrow k x y p q :=
  append_row (.inl (.inr (.inr (.inl ⟨_,_,_,_,rfl,e⟩))))
theorem Subrow.eq (l : Change x y i u) (r : Change x y j v) :
    Subrow k x y (equal i j) (equal u v) :=
  replace_in (.inr (.inl ⟨i,j,u,v,l,r,.inl ⟨rfl,rfl⟩⟩))
theorem Subrow.mem (l : Change x y i u) (r : Change x y j v) :
    Subrow k x y (member i j) (member u v) :=
  replace_in (.inr (.inl ⟨i,j,u,v,l,r,.inr ⟨rfl,rfl⟩⟩))
theorem Subrow.neg (a : Subrow k x y p q) : Subrow k x y (negS p) (negS q) :=
  replace_in (.inr (.inr (.inl ⟨p,q,rfl,rfl,a⟩)))
theorem Subrow.imp (a : Subrow k x y p q) (b : Subrow k x y r t) :
    Subrow k x y (impS p r) (impS q t) :=
  replace_in (.inr (.inr (.inr (.inl ⟨p,r,q,t,rfl,rfl,a,b⟩))))
theorem Subrow.both (a : Subrow k x y p q) (b : Subrow k x y r t) :
    Subrow k x y (andS p r) (andS q t) := (a.imp b.neg).neg
theorem Subrow.all (a : Subrow k x y p q) (l : i ≠ x) (r : i ≠ y) :
    Subrow k x y (allS i p) (allS i q) :=
  replace_in (.inr (.inr (.inr (.inr ⟨i,p,q,rfl,rfl,l,r,a⟩))))

namespace Formula
variable {a b c d : Formula M k}
local prefix:80 "∼" => Formula.neg
local infixr:40 " ⇒ " => Formula.imp
def eqn (k : Kind) (x y : M) : Formula M k := ⟨equal x y,formed_equal k x y⟩
theorem refl (k : Kind) (x : M) : Pr (eqn k x x) :=
  logic _ (.inr (.inr (.inr (.inr (.inl ⟨x,rfl⟩)))))
theorem inst (h : Subrow k x y a.code b.code) : Pr (all x a ⇒ b) :=
  logic _ (.inr (.inr (.inr (.inr (.inr ⟨_,_,_,_,h,.inl rfl⟩)))))
theorem move (h : Subrow k x y a.code b.code) : Pr (eqn k x y ⇒ a ⇒ b) :=
  logic _ (.inr (.inr (.inr (.inr (.inr ⟨_,_,_,_,h,.inr rfl⟩)))))
theorem bind (h : Pr (a ⇒ b)) (f : Fresh k x a.code) : Pr (a ⇒ all x b) :=
  MP (logic _ (.inr (.inr (.inr (.inl ⟨_,_,_,f,rfl⟩))))) (generalize x h)
theorem introEx (a : Formula M k) (x : M) : Pr (a ⇒ ex x a) :=
  Local.close (Local.chain (Local.dni a) (.known (contra (univ (∼a) x))))
theorem elimEx (h : Pr (a ⇒ b)) (f : Fresh k x b.code) : Pr (ex x a ⇒ b) :=
  Local.close (Local.chain (.known (contra (bind (contra h) f.neg))) (Local.dn b))
theorem exists_eq (k : Kind) (x y : M) (h : x ≠ y) : Pr (ex y (eqn k x y)) := by
  have sub : Subrow k y x (equal x y) (equal x x) :=
    Subrow.eq (.inr ⟨h,rfl⟩) (.inl ⟨rfl,rfl⟩)
  exact MP (contra (inst (a:=∼eqn k x y) (b:=∼eqn k x x) sub.neg))
    (MP (Local.close (Local.dni _)) (refl k x))

namespace Local
variable {Γ : List (Formula M k)}
theorem first (a : Formula M k) (Γ : List (Formula M k)) : Local (a :: Γ) a :=
  .hyp (.head _)
theorem pair (l : Local Γ a) (r : Local Γ b) : Local Γ (conj a b) := by
  have t : Local Γ ((a ⇒ ∼b) ⇒ ∼b) :=
    discharge (.mp (first _ _) (l.add _))
  exact .mp (Local.contra t) (.mp (dni b) r)
theorem left (h : Local Γ (conj a b)) : Local Γ a := by
  have t : Local Γ (∼a ⇒ (a ⇒ ∼b)) :=
    discharge (discharge (explode (first _ _) ((first _ _).add _) _))
  exact .mp (dn a) (.mp (Local.contra t) h)
theorem right (h : Local Γ (conj a b)) : Local Γ b :=
  .mp (dn b) (.mp (Local.contra (.known (K (∼b) a))) h)
end Local

theorem swap (h : Pr (a ⇒ b ⇒ c)) : Pr (b ⇒ a ⇒ c) :=
  Local.close (.discharge (.discharge (.mp (.mp (.known h) (.first _ _)) ((Local.first _ _).add _))))

theorem use_ex (h : Pr (a ⇒ b ⇒ c)) (f : Fresh k x a.code) (g : Fresh k x c.code) :
    Pr (a ⇒ ex x b ⇒ c) := swap (elimEx (swap h) (f.imp g))

theorem with_eq (h : Pr (a ⇒ eqn k i j ⇒ c)) (f : Fresh k j a.code)
    (g : Fresh k j c.code) (ne : i ≠ j) : Pr (a ⇒ c) :=
  MP (swap (use_ex h f g)) (exists_eq k i j ne)

end Formula
end
end F1PA.ZF
