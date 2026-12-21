import Lean.Elab.BuiltinEvalCommand

/-! A small certificate generator for an individual product of the order-17
Laver table. The output only consists of literal natural numbers and decision
trees. All recurrence checks are separate kernel proofs. The generator is
not part of the trusted argument. -/
set_option autoImplicit false
namespace Q5Bounds.FiniteTable.A17Gen
open Lean

structure Stream where
  bits : Nat
  chunk : Nat
  blocks : Array Nat := #[]
  used : Nat := 0
  pack : Nat := 0
  size : Nat := 0

def Stream.push (s : Stream) (v : Nat) : Stream :=
  let p := s.pack + (v <<< (s.used*s.bits))
  if s.used + 1 = s.chunk then
    {s with blocks := s.blocks.push p, pack := 0, used := 0, size := s.size + 1}
  else
    {s with pack := p, used := s.used+1, size := s.size+1}

def Stream.words (s : Stream) := s.blocks.push s.pack

def table (n : Nat) : Stream × Stream := Id.run do
  let N := 2^n
  let mut rows : Array (Array Nat) := #[]
  for i in [1:N] do
    let a := N-i
    let mut b := (a+1) % N
    let mut r : Array Nat := #[0]
    for _ in [0:N] do
      if b = 0 then break
      r := r.push b
      let p := rows[N-1-b]!
      b := p[(a+1)%p.size]!
    rows := rows.push r
  let mut directory := Stream.push {bits := 40, chunk := 384} 0
  let mut cells : Stream := {bits := 17, chunk := 1024}
  for a in [1:N] do
    let r := rows[N-1-a]!
    directory := directory.push (cells.size*N+r.size)
    for v in r do cells := cells.push v
  return (directory,cells)

def installFun (name : Name) (body : Expr) : CoreM Unit :=
  addDecl (.defnDecl {
    name, levelParams := [], type := mkForall `x .default (mkConst ``Nat) (mkConst ``Nat)
    value := .lam `x (mkConst ``Nat) body .default
    hints := .regular 1, safety := .safe })

def tree (stem : Name) (v : Array Nat) (a b : Nat) : Nat → CoreM Expr
  | 0 => throwError "insufficient fuel for the certificate tree"
  | h+1 => do
    if b ≤ a+1 then return mkRawNatLit v[a]!
    let m := (a+b)/2
    let left ← tree stem v a m h
    let right ← tree stem v m b h
    let test := mkApp2 (mkConst ``Nat.ble) (.bvar 0) (mkRawNatLit (m-1))
    let e := mkApp4 (mkConst ``cond [.succ .zero]) (mkConst ``Nat) test left right
    if b-a < 4 then return e
    let name := stem.str ("n" ++ toString a ++ "_" ++ toString b)
    installFun name e
    return mkApp (mkConst name) (.bvar 0)

def install (name : Name) (s : Stream) : CoreM Unit := do
  let v := s.words
  let e ← tree name v 0 v.size 32
  installFun name e

def emit (n : Nat) : CoreM Unit := do
  let (dir,cells) := table n
  install `Q5Bounds.FiniteTable.A17.dirBlock dir
  install `Q5Bounds.FiniteTable.A17.cellBlock cells

end Q5Bounds.FiniteTable.A17Gen
