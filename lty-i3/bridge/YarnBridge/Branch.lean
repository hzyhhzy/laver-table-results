import YarnBridge.WalkRule

/-! An actual sequence indexed by the internal omega follows from a serial set and choice on its nonempty subsets. -/
namespace YarnBridge
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
open LTF.CHOICE
open YarnI3 YarnI3.FiniteLift
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Tree
variable {x y z a b c f g p q v w A B D W H : X}
open Collapse
variable {δ i j h : X} {B₀ : Collapse.Sets r}

open LTF.A.Model (Ops IsPA num S le lt lt_succ_self le_refl)
variable {M : Type} [Ops M] {P : F1PA.Sets.Presentation r w M}
  {u l : X} {n m : M}

theorem next_output (S₀ : Collapse.Sets r) (o : LTF.G.Ordinal r w)
    (hi : r i w) (p : Succ r i j)
    (m : Maps r h w A) (e : Collapse.History r h j u) (k : Maps r g A A)
    (hx : At r h i x) (gx : At r g x y) :
    Unique r A g u y := by
  have ip := (p i).mpr (.inr rfl)
  have row : At r u i x := (e.read S₀.rows).mpr ⟨ip,hx⟩
  refine ⟨⟨k.2 _ _ gx,i,x,row,fun a b t => (p a).mp ((e.read S₀.rows).mp t).1,gx⟩,?_⟩
  rintro z ⟨_,a,b,t,d,f⟩
  obtain ⟨l,v⟩ := (e.read S₀.rows).mp t
  have eq : a = i := by
    rcases (p a).mp l with l|l
    · rcases d _ _ row with q|q
      · exact (S₀.irrefl i (o.2.1 _ hi _ l _ q)).elim
      exact q.symm
    exact l
  subst a
  have eq := m.1.unique hx v
  subst b
  exact k.1.unique gx f

def Branch (P : F1PA.Sets.Presentation r w M) (A h : X) :=
  Maps r h w A ∧ ∀ i a b, At r h (P.bar i) a → At r h (P.bar (S i)) b → Follows r w a b

theorem branch (S₀ : Collapse.Sets r) (P : F1PA.Sets.Presentation r w M)
    (s : SerialSet r w A v) (u : Picks r v f) :
    ∃ h, Branch P A h := by
  have o := ordinal.mp (F1PA.Labels.Arena.Interpretation.Full.omega_ord P.U P.omega)
  obtain ⟨g,k,d⟩ := successor S₀ s u
  obtain ⟨x,b⟩ := s.2.1
  obtain ⟨h,m,t⟩ := path S₀ o b g
  refine ⟨h,m.weaken s.1,?_⟩
  intro i a z ha hz
  obtain ⟨U,e,q⟩ := t _ _ hz
  obtain ⟨y,gy⟩ := k.1.get (m.2 _ _ ha)
  have hit := next_output S₀ o (P.mem i) (P.next i) m e k ha gy
  rcases q with q|⟨n,_⟩
  · have h := hit.2 _ q.1
    exact h ▸ d _ _ gy
  exact (n ⟨y,hit⟩).elim

end Tree

end
end YarnBridge
