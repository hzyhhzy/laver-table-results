import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem r12289 : Rows 12289 12800 := rowSpan (by decide +kernel)

private theorem r12800 : Rows 12800 13056 := rowSpan (by decide +kernel)

private theorem r13056 : Rows 13056 13312 := rowSpan (by decide +kernel)

private theorem r13312 : Rows 13312 13736 := rowSpan (by decide +kernel)

private theorem r13736 : Rows 13736 14336 := rowSpan (by decide +kernel)

private theorem r14336 : Rows 14336 14760 := rowSpan (by decide +kernel)

private theorem r14760 : Rows 14760 15360 := rowSpan (by decide +kernel)

private theorem r15360 : Rows 15360 15784 := rowSpan (by decide +kernel)

private theorem r15784 : Rows 15784 16380 := rowSpan (by decide +kernel)

private theorem r16380 : Rows 16380 16384 := rowSpan (by decide +kernel)

private theorem u16384p0 : Span (fun k => step 16384 k = true) 0 4096 :=
  checked (p:=step 16384) (i:=0) (j:=4096) (by decide +kernel)
private theorem u16384p4096 : Span (fun k => step 16384 k = true) 4096 8192 :=
  checked (p:=step 16384) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u16384p8192 : Span (fun k => step 16384 k = true) 8192 12288 :=
  checked (p:=step 16384) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u16384p12288 : Span (fun k => step 16384 k = true) 12288 16384 :=
  checked (p:=step 16384) (i:=12288) (j:=16384) (by decide +kernel)
private theorem u16384p16384 : Span (fun k => step 16384 k = true) 16384 20480 :=
  checked (p:=step 16384) (i:=16384) (j:=20480) (by decide +kernel)
private theorem u16384p20480 : Span (fun k => step 16384 k = true) 20480 24576 :=
  checked (p:=step 16384) (i:=20480) (j:=24576) (by decide +kernel)
private theorem u16384p24576 : Span (fun k => step 16384 k = true) 24576 28672 :=
  checked (p:=step 16384) (i:=24576) (j:=28672) (by decide +kernel)
private theorem u16384p28672 : Span (fun k => step 16384 k = true) 28672 32768 :=
  checked (p:=step 16384) (i:=28672) (j:=32768) (by decide +kernel)
private theorem u16384p32768 : Span (fun k => step 16384 k = true) 32768 36864 :=
  checked (p:=step 16384) (i:=32768) (j:=36864) (by decide +kernel)
private theorem u16384p36864 : Span (fun k => step 16384 k = true) 36864 40960 :=
  checked (p:=step 16384) (i:=36864) (j:=40960) (by decide +kernel)
private theorem u16384p40960 : Span (fun k => step 16384 k = true) 40960 45056 :=
  checked (p:=step 16384) (i:=40960) (j:=45056) (by decide +kernel)
private theorem u16384p45056 : Span (fun k => step 16384 k = true) 45056 49152 :=
  checked (p:=step 16384) (i:=45056) (j:=49152) (by decide +kernel)
private theorem u16384p49152 : Span (fun k => step 16384 k = true) 49152 53248 :=
  checked (p:=step 16384) (i:=49152) (j:=53248) (by decide +kernel)
private theorem u16384p53248 : Span (fun k => step 16384 k = true) 53248 57344 :=
  checked (p:=step 16384) (i:=53248) (j:=57344) (by decide +kernel)
private theorem u16384p57344 : Span (fun k => step 16384 k = true) 57344 61440 :=
  checked (p:=step 16384) (i:=57344) (j:=61440) (by decide +kernel)
private theorem u16384p61440 : Span (fun k => step 16384 k = true) 61440 65536 :=
  checked (p:=step 16384) (i:=61440) (j:=65536) (by decide +kernel)
private theorem r16384 : Rows 16384 16385 :=
  big (l:=65536) (by decide +kernel) (by decide +kernel)
    (join (join (join (join u16384p0 u16384p4096) (join u16384p8192 u16384p12288)) (join (join u16384p16384 u16384p20480) (join u16384p24576 u16384p28672))) (join (join (join u16384p32768 u16384p36864) (join u16384p40960 u16384p45056)) (join (join u16384p49152 u16384p53248) (join u16384p57344 u16384p61440))))

private theorem r16385 : Rows 16385 16896 := rowSpan (by decide +kernel)

private theorem r16896 : Rows 16896 17152 := rowSpan (by decide +kernel)

private theorem r17152 : Rows 17152 17408 := rowSpan (by decide +kernel)

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS02 : Rows 12289 17408 :=
  (glue (glue (glue r12289 (glue r12800 r13056)) (glue (glue r13312 r13736) (glue r14336 r14760))) (glue (glue r15360 (glue r15784 r16380)) (glue (glue r16384 r16385) (glue r16896 r17152))))

end Q5Bounds.FiniteTable.A17
