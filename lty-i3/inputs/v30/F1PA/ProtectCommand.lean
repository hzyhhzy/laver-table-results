import F1PA.ProtectZigzag
/-! Witnesses and the two comparison directions. The intermediate
worlds used for the long comparison can be different for each
surviving arrow. In particular they need not be in the same stage. -/
namespace F1PA.Protect
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {M W X Y : Type} [Ops M]
variable {k n m g d h t : M} {x y z u : W}
variable {P Q R T U V : W → Prop}

open Path
variable {F : Path M W}

variable {e : Bool}


namespace Box
variable (B : Box)

/-- An extension of the low-qualified pairs from D W P O to D W T.
The first pair is replaced by a smaller one. This permits the
actual command to have an unqualified start. -/
structure Landing (g : M) (e : Bool) where
  World : Type
  path : Path M World
  atHead : World
  length : path.room atHead (six g)
  entry : B.L × B.L
  ready : B.ok entry
  trans : ∀ a, B.below B.start a → B.below entry a
  sign : ∀ a, B.ok a → Signs path g
  mono : ∀ a b d h, B.below a b → (sign a d).Below (sign b h)
  initial : (sign entry ready).yes e atHead
  terminal : ∀ a d, B.reject a.1 a.2 → (sign a d).no e atHead

variable {B} [IsPA M]
theorem Landing.safe (D : B.Landing g e) : ¬B.bad := by
  rintro ⟨a,b,c,d,f,h,ka,kb,kc,kd,kf,kh,sa,ba,bc,dc,df,hf,z⟩
  exact Signs.line e (D.sign _ D.ready) (D.sign _ ka) (D.sign _ kb) (D.sign _ kc)
    (D.sign _ kd) (D.sign _ kf) (D.sign _ kh) (D.mono _ _ _ _ (D.trans _ sa))
    (D.mono _ _ _ _ ba) (D.mono _ _ _ _ bc) (D.mono _ _ _ _ dc)
    (D.mono _ _ _ _ df) (D.mono _ _ _ _ hf) _ D.length D.initial (D.terminal _ kh z)

end Box

/-- One read test. Candidates include the fixed-cell and two-coordinate
conditions. Legal arrows are those that preserve the third coordinate. -/
structure Test where
  Candidate : Type
  Allowed : Candidate → Type
  atImage : ∀ c, Allowed c → Box

def Test.read (t : Test) := ∃ c, ∀ d, ¬(t.atImage c d).bad

/-- The label calculations that precede use of the six-step
argument. 'back' transfers a refusal to the pair (Ix',Iy),
not to the starting pair of the command. -/
structure Comparison (B : Signs F g) (e : Bool) where
  test : W → Test
  refusal : W → Prop
  reading : F.Stable (fun x => (test x).read)
  stays : F.Stable refusal
  command : F.Block (fun x => (test x).read) refusal
  arrival : ∀ x y, F.step (S (six g)) x y → B.yes e x →
    ∃ c, ∀ d, Nonempty (((test y).atImage c d).Landing g e)
  back : ∀ x, B.no e x → ∀ c, ∃ d, ∃ r : ((test x).atImage c d).Route,
    ((test x).atImage c d).reject (r.I r.shifted) (r.I r.y)

namespace Comparison
variable {B : Signs F g} (C : Comparison B e)

abbrev reads (x : W) := (C.test x).read

theorem excludes : F.Clash n C.reads (B.no e) := by
  rintro x _ ⟨c,m⟩ h
  obtain ⟨d,r,q⟩ := C.back x h c
  exact m d (r.conflict q)

variable [IsPA M]

theorem arrive : F.After (S (six g)) (B.yes e) C.reads := by
  intro x y s h
  obtain ⟨c,k⟩ := C.arrival x y s h
  exact ⟨c,fun d => (Classical.choice (k d)).safe⟩

theorem refusal_clash : F.Clash (S (six g)) C.refusal (B.yes e) := by
  intro x t k h
  have d : F.room x (add (S (six g)) (num 0)) := by rwa [add_zero]
  obtain ⟨y,s,_⟩ := F.next d
  exact C.command.excludes _ (C.arrive s h) (C.stays (F.future s) k)

theorem no_after : F.After (S (S (six g))) C.refusal (B.no e) :=
  (B.command e).compress C.stays C.refusal_clash

/-- The sign transfer needed for arbitrary new inputs. -/
theorem compare (u : F.Stable P) (t : F.Clash g P (B.yes e)) :
    F.Clash (S g) P C.reads := by
  intro x r p h
  have d : F.room x (add (S g) (num 0)) := by rwa [add_zero]
  obtain ⟨y,s,v⟩ := F.next d
  exact C.excludes _ v (C.reading (F.future s) h) ((B.command e).compress u t s p)

end Comparison

end
end F1PA.Protect
