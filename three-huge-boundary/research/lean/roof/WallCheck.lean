import BlockCheck
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 80000000
namespace Q5Bounds.FiniteTable.A17

noncomputable def wallCheck (a : Nat) : Bool :=
  strict a fun i =>
    Nat.beq (lowerCell (Nat.mul 4 i) 2) (Nat.add (Nat.mul 4 i) 2) &&
    cond (Nat.blt i 4096)
      (strict (Nat.mul 16 i) fun x =>
        Nat.beq (lowerCell x 3) (Nat.add x 3) &&
        Nat.beq (lowerCell x 4) (Nat.add x 4) &&
        Nat.beq (lowerCell x 5) (Nat.add x 5) &&
        Nat.beq (lowerCell x 6) (Nat.add x 6) &&
        Nat.beq (lowerCell x 7) (Nat.add x 7) &&
        Nat.beq (lowerCell x 12) (Nat.add x 12)) true &&
    cond (Nat.blt i 256) (strict (Nat.mul 256 i) fun x =>
        Nat.beq (lowerCell x 240) (Nat.add x 240)) true

private theorem glueW {i j k : Nat}
    (a : Span (fun t => wallCheck t = true) i j)
    (b : Span (fun t => wallCheck t = true) j k) :
    Span (fun t => wallCheck t = true) i k := join a b

private theorem w1 : Span (fun t => wallCheck t = true) 1 1024 :=
  checked (p:=wallCheck) (i:=1) (j:=1024) (by decide +kernel)
private theorem w1024 : Span (fun t => wallCheck t = true) 1024 2048 :=
  checked (p:=wallCheck) (i:=1024) (j:=2048) (by decide +kernel)
private theorem w2048 : Span (fun t => wallCheck t = true) 2048 3072 :=
  checked (p:=wallCheck) (i:=2048) (j:=3072) (by decide +kernel)
private theorem w3072 : Span (fun t => wallCheck t = true) 3072 4096 :=
  checked (p:=wallCheck) (i:=3072) (j:=4096) (by decide +kernel)
private theorem w4096 : Span (fun t => wallCheck t = true) 4096 5120 :=
  checked (p:=wallCheck) (i:=4096) (j:=5120) (by decide +kernel)
private theorem w5120 : Span (fun t => wallCheck t = true) 5120 6144 :=
  checked (p:=wallCheck) (i:=5120) (j:=6144) (by decide +kernel)
private theorem w6144 : Span (fun t => wallCheck t = true) 6144 7168 :=
  checked (p:=wallCheck) (i:=6144) (j:=7168) (by decide +kernel)
private theorem w7168 : Span (fun t => wallCheck t = true) 7168 8192 :=
  checked (p:=wallCheck) (i:=7168) (j:=8192) (by decide +kernel)
private theorem w8192 : Span (fun t => wallCheck t = true) 8192 9216 :=
  checked (p:=wallCheck) (i:=8192) (j:=9216) (by decide +kernel)
private theorem w9216 : Span (fun t => wallCheck t = true) 9216 10240 :=
  checked (p:=wallCheck) (i:=9216) (j:=10240) (by decide +kernel)
private theorem w10240 : Span (fun t => wallCheck t = true) 10240 11264 :=
  checked (p:=wallCheck) (i:=10240) (j:=11264) (by decide +kernel)
private theorem w11264 : Span (fun t => wallCheck t = true) 11264 12288 :=
  checked (p:=wallCheck) (i:=11264) (j:=12288) (by decide +kernel)
private theorem w12288 : Span (fun t => wallCheck t = true) 12288 13312 :=
  checked (p:=wallCheck) (i:=12288) (j:=13312) (by decide +kernel)
private theorem w13312 : Span (fun t => wallCheck t = true) 13312 14336 :=
  checked (p:=wallCheck) (i:=13312) (j:=14336) (by decide +kernel)
private theorem w14336 : Span (fun t => wallCheck t = true) 14336 15360 :=
  checked (p:=wallCheck) (i:=14336) (j:=15360) (by decide +kernel)
private theorem w15360 : Span (fun t => wallCheck t = true) 15360 16384 :=
  checked (p:=wallCheck) (i:=15360) (j:=16384) (by decide +kernel)

theorem wallChecked : Span (fun t => wallCheck t = true) 1 16384 := (glueW (glueW (glueW (glueW w1 w1024) (glueW w2048 w3072)) (glueW (glueW w4096 w5120) (glueW w6144 w7168))) (glueW (glueW (glueW w8192 w9216) (glueW w10240 w11264)) (glueW (glueW w12288 w13312) (glueW w14336 w15360))))
#print axioms wallChecked
end Q5Bounds.FiniteTable.A17
