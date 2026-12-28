import Init

/-! A rank-gap argument for the 3-huge lower bound.  This is the
abstract ordinal part, without the HF derivation or the cost estimate. -/

namespace ShortCut

variable {α : Type}

structure Frame (α : Type) where
  lt : α → α → Prop
  ok : α → Prop
  dom : α → Prop
  e : α → α
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  down : ∀ {a b}, dom b → lt a b → dom a
  send : ∀ {a}, dom a → ok a → ok (e a)
  move : ∀ {a b}, dom a → dom b → lt a b → lt (e a) (e b)
  pull : ∀ {a b}, dom a → dom b →
    (∃ z, lt (e a) z ∧ lt z (e b) ∧ ok z) → ∃ z, lt a z ∧ lt z b ∧ ok z
  reflect : ∀ {a}, dom a → (∃ z, lt a z ∧ ok z) → ∃ z, dom z ∧ lt a z ∧ ok z
  compare : ∀ {a b}, dom a → ok a → ok b → lt a b ∨ dom b

namespace Frame

variable (F : Frame α)
local infix:50 " ≺ " => F.lt
local notation "j" => F.e

structure Chain (κ : α) : Prop where
  start : F.ok κ
  first : κ ≺ j κ
  second : j κ ≺ j (j κ)
  third : j (j κ) ≺ j (j (j κ))
  old : F.dom (j (j (j κ)))
  top : ∀ x, F.dom x → F.ok x → x ≺ j (j (j (j κ)))

/-- The two interlacings in Premise.arrows, without any order requirement
between w and u. The bridge may be produced after the six main stages. -/
def Output (κ : α) : Prop :=
  ∃ z u a, F.dom z ∧ F.dom (j z) ∧ F.dom u ∧ F.dom a ∧
    F.ok z ∧ F.ok (j z) ∧ F.ok (j (j z)) ∧ F.ok u ∧ F.ok (j u) ∧ F.ok a ∧ F.ok (j a) ∧
    κ ≺ z ∧ z ≺ j κ ∧ j κ ≺ j z ∧ j z ≺ j (j κ) ∧
    j (j κ) ≺ j (j z) ∧ j (j z) ≺ j (j (j κ)) ∧
    κ ≺ u ∧ j (j κ) ≺ u ∧ u ≺ j (j (j κ)) ∧ j (j (j κ)) ≺ a ∧ a ≺ j u ∧ j u ≺ j a

/-- Above an image in the domain, first reflect inside the domain,
then pull the resulting interval through the upper edge. -/
theorem bridge {q v : α}
    (dv : F.dom v) (pt : F.ok (j v))
    (top : ∀ x, F.dom x → F.ok x → x ≺ j v)
    (qv : q ≺ v) (qb : j q = v) :
    ∃ u a, F.dom u ∧ F.dom a ∧ F.ok u ∧ F.ok a ∧ q ≺ u ∧ u ≺ v ∧ v ≺ a ∧ a ≺ j u := by
  have dq := F.down dv qv
  have vt : v ≺ j v := by
    have h := F.move dq dv qv
    rw [qb] at h
    exact h
  obtain ⟨z,dz,vz,pz⟩ := F.reflect dv ⟨j v, vt, pt⟩
  have qz : j q ≺ z := qb.symm ▸ vz
  obtain ⟨x,qx,xv,px⟩ := F.pull dq dv ⟨z,qz,top z dz pz,pz⟩
  have dx := F.down dv xv
  have ax := F.send dx px
  rcases F.compare dz pz ax with prior | inside
  · exact ⟨x,z,dx,dz,px,pz,qx,xv,vz,prior⟩
  · obtain ⟨t,dt,yt,st⟩ := F.reflect inside ⟨j v,F.move dx dv xv,pt⟩
    obtain ⟨u,xu,uv,pu⟩ := F.pull dx dv ⟨t,yt,top t dt st,st⟩
    have du := F.down dv uv
    have vy : v ≺ j x := by
      have h := F.move dq dx qx
      rw [qb] at h
      exact h
    exact ⟨u,j x,du,inside,pu,ax,F.trans qx xu,uv,vy,F.move dx du xu⟩

theorem stages {κ : α} (h : F.Chain κ) : F.Output κ := by
  have dq := F.down h.old h.third
  have db := F.down dq h.second
  have dk := F.down db h.first
  have pb := F.send dk h.start
  have pq := F.send db pb
  have pv := F.send dq pq
  obtain ⟨u,a,du,da,pu,pa,qu,uv,va,au⟩ :=
    F.bridge h.old (F.send h.old pv) h.top h.third rfl
  obtain ⟨x,bx,xq,px⟩ := F.pull db dq ⟨u,qu,uv,pu⟩
  obtain ⟨z,kz,zb,pz⟩ := F.pull dk db ⟨x,bx,xq,px⟩
  have dz := F.down db zb
  have b₁ := F.move dk dz kz
  have b₂ := F.move dz db zb
  have db' := F.down dq b₂
  have pq' := F.send dz pz
  exact ⟨z,u,a,dz,db',du,da,pz,pq',F.send db' pq',pu,F.send du pu,pa,F.send da pa,
    kz,zb,b₁,b₂,F.move db db' b₁,F.move db' dq b₂,
    F.trans (F.trans h.first h.second) qu,qu,uv,va,au,F.move du da (F.trans uv va)⟩

#print axioms stages

end Frame
end ShortCut
