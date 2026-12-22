import Two.A17
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 80000000
namespace Q5Bounds.FiniteTable.A17

def lowerCell (x i : Nat) := Nat.mod (entry x i) 65536
def hit (x i y : Nat) := Nat.beq (Nat.mod (entry x i) (Nat.mul 2 y)) y
def headFour (x t : Nat) : Bool :=
  hit x 1 t && hit x 2 (Nat.mul 2 t) && hit x 4 (Nat.mul 4 t) && hit x 8 (Nat.mul 8 t)
def blockClassifier (a : Nat) : Bool :=
  strict a fun x =>
    cond (Nat.beq (lowerCell x 16) 0) true
      ((headFour x 1 || headFour x 16 || headFour x 256) &&
      (Nat.beq (lowerCell x 256) 0 ||
         (hit x 1 1 && hit x 128 128 && (Nat.beq (lowerCell x 4096) 0 || hit x 2048 2048))))

private theorem glueC {i j k : Nat}
    (a : Span (fun t => blockClassifier t = true) i j)
    (b : Span (fun t => blockClassifier t = true) j k) :
    Span (fun t => blockClassifier t = true) i k := join a b

private theorem c1 : Span (fun t => blockClassifier t = true) 1 2048 :=
  checked (p:=blockClassifier) (i:=1) (j:=2048) (by decide +kernel)
private theorem c2048 : Span (fun t => blockClassifier t = true) 2048 4096 :=
  checked (p:=blockClassifier) (i:=2048) (j:=4096) (by decide +kernel)
private theorem c4096 : Span (fun t => blockClassifier t = true) 4096 6144 :=
  checked (p:=blockClassifier) (i:=4096) (j:=6144) (by decide +kernel)
private theorem c6144 : Span (fun t => blockClassifier t = true) 6144 8192 :=
  checked (p:=blockClassifier) (i:=6144) (j:=8192) (by decide +kernel)
private theorem c8192 : Span (fun t => blockClassifier t = true) 8192 10240 :=
  checked (p:=blockClassifier) (i:=8192) (j:=10240) (by decide +kernel)
private theorem c10240 : Span (fun t => blockClassifier t = true) 10240 12288 :=
  checked (p:=blockClassifier) (i:=10240) (j:=12288) (by decide +kernel)
private theorem c12288 : Span (fun t => blockClassifier t = true) 12288 14336 :=
  checked (p:=blockClassifier) (i:=12288) (j:=14336) (by decide +kernel)
private theorem c14336 : Span (fun t => blockClassifier t = true) 14336 16384 :=
  checked (p:=blockClassifier) (i:=14336) (j:=16384) (by decide +kernel)
private theorem c16384 : Span (fun t => blockClassifier t = true) 16384 18432 :=
  checked (p:=blockClassifier) (i:=16384) (j:=18432) (by decide +kernel)
private theorem c18432 : Span (fun t => blockClassifier t = true) 18432 20480 :=
  checked (p:=blockClassifier) (i:=18432) (j:=20480) (by decide +kernel)
private theorem c20480 : Span (fun t => blockClassifier t = true) 20480 22528 :=
  checked (p:=blockClassifier) (i:=20480) (j:=22528) (by decide +kernel)
private theorem c22528 : Span (fun t => blockClassifier t = true) 22528 24576 :=
  checked (p:=blockClassifier) (i:=22528) (j:=24576) (by decide +kernel)
private theorem c24576 : Span (fun t => blockClassifier t = true) 24576 26624 :=
  checked (p:=blockClassifier) (i:=24576) (j:=26624) (by decide +kernel)
private theorem c26624 : Span (fun t => blockClassifier t = true) 26624 28672 :=
  checked (p:=blockClassifier) (i:=26624) (j:=28672) (by decide +kernel)
private theorem c28672 : Span (fun t => blockClassifier t = true) 28672 30720 :=
  checked (p:=blockClassifier) (i:=28672) (j:=30720) (by decide +kernel)
private theorem c30720 : Span (fun t => blockClassifier t = true) 30720 32768 :=
  checked (p:=blockClassifier) (i:=30720) (j:=32768) (by decide +kernel)
private theorem c32768 : Span (fun t => blockClassifier t = true) 32768 34816 :=
  checked (p:=blockClassifier) (i:=32768) (j:=34816) (by decide +kernel)
private theorem c34816 : Span (fun t => blockClassifier t = true) 34816 36864 :=
  checked (p:=blockClassifier) (i:=34816) (j:=36864) (by decide +kernel)
private theorem c36864 : Span (fun t => blockClassifier t = true) 36864 38912 :=
  checked (p:=blockClassifier) (i:=36864) (j:=38912) (by decide +kernel)
private theorem c38912 : Span (fun t => blockClassifier t = true) 38912 40960 :=
  checked (p:=blockClassifier) (i:=38912) (j:=40960) (by decide +kernel)
private theorem c40960 : Span (fun t => blockClassifier t = true) 40960 43008 :=
  checked (p:=blockClassifier) (i:=40960) (j:=43008) (by decide +kernel)
private theorem c43008 : Span (fun t => blockClassifier t = true) 43008 45056 :=
  checked (p:=blockClassifier) (i:=43008) (j:=45056) (by decide +kernel)
private theorem c45056 : Span (fun t => blockClassifier t = true) 45056 47104 :=
  checked (p:=blockClassifier) (i:=45056) (j:=47104) (by decide +kernel)
private theorem c47104 : Span (fun t => blockClassifier t = true) 47104 49152 :=
  checked (p:=blockClassifier) (i:=47104) (j:=49152) (by decide +kernel)
private theorem c49152 : Span (fun t => blockClassifier t = true) 49152 51200 :=
  checked (p:=blockClassifier) (i:=49152) (j:=51200) (by decide +kernel)
private theorem c51200 : Span (fun t => blockClassifier t = true) 51200 53248 :=
  checked (p:=blockClassifier) (i:=51200) (j:=53248) (by decide +kernel)
private theorem c53248 : Span (fun t => blockClassifier t = true) 53248 55296 :=
  checked (p:=blockClassifier) (i:=53248) (j:=55296) (by decide +kernel)
private theorem c55296 : Span (fun t => blockClassifier t = true) 55296 57344 :=
  checked (p:=blockClassifier) (i:=55296) (j:=57344) (by decide +kernel)
private theorem c57344 : Span (fun t => blockClassifier t = true) 57344 59392 :=
  checked (p:=blockClassifier) (i:=57344) (j:=59392) (by decide +kernel)
private theorem c59392 : Span (fun t => blockClassifier t = true) 59392 61440 :=
  checked (p:=blockClassifier) (i:=59392) (j:=61440) (by decide +kernel)
private theorem c61440 : Span (fun t => blockClassifier t = true) 61440 63488 :=
  checked (p:=blockClassifier) (i:=61440) (j:=63488) (by decide +kernel)
private theorem c63488 : Span (fun t => blockClassifier t = true) 63488 65536 :=
  checked (p:=blockClassifier) (i:=63488) (j:=65536) (by decide +kernel)

theorem blockCheck : Span (fun t => blockClassifier t = true) 1 65536 :=
  (glueC (glueC (glueC (glueC (glueC c1 c2048) (glueC c4096 c6144)) (glueC (glueC c8192 c10240) (glueC c12288 c14336))) (glueC (glueC (glueC c16384 c18432) (glueC c20480 c22528)) (glueC (glueC c24576 c26624) (glueC c28672 c30720)))) (glueC (glueC (glueC (glueC c32768 c34816) (glueC c36864 c38912)) (glueC (glueC c40960 c43008) (glueC c45056 c47104))) (glueC (glueC (glueC c49152 c51200) (glueC c53248 c55296)) (glueC (glueC c57344 c59392) (glueC c61440 c63488)))))
#print axioms blockCheck
end Q5Bounds.FiniteTable.A17
