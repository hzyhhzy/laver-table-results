import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem r63488 : Rows 63488 63912 := rowSpan (by decide +kernel)

private theorem r63912 : Rows 63912 64512 := rowSpan (by decide +kernel)

private theorem r64512 : Rows 64512 65038 := rowSpan (by decide +kernel)

private theorem r65038 : Rows 65038 65536 := rowSpan (by decide +kernel)

private theorem u65536p0 : Span (fun k => step 65536 k = true) 0 4096 :=
  checked (p:=step 65536) (i:=0) (j:=4096) (by decide +kernel)
private theorem u65536p4096 : Span (fun k => step 65536 k = true) 4096 8192 :=
  checked (p:=step 65536) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u65536p8192 : Span (fun k => step 65536 k = true) 8192 12288 :=
  checked (p:=step 65536) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u65536p12288 : Span (fun k => step 65536 k = true) 12288 16384 :=
  checked (p:=step 65536) (i:=12288) (j:=16384) (by decide +kernel)
private theorem u65536p16384 : Span (fun k => step 65536 k = true) 16384 20480 :=
  checked (p:=step 65536) (i:=16384) (j:=20480) (by decide +kernel)
private theorem u65536p20480 : Span (fun k => step 65536 k = true) 20480 24576 :=
  checked (p:=step 65536) (i:=20480) (j:=24576) (by decide +kernel)
private theorem u65536p24576 : Span (fun k => step 65536 k = true) 24576 28672 :=
  checked (p:=step 65536) (i:=24576) (j:=28672) (by decide +kernel)
private theorem u65536p28672 : Span (fun k => step 65536 k = true) 28672 32768 :=
  checked (p:=step 65536) (i:=28672) (j:=32768) (by decide +kernel)
private theorem u65536p32768 : Span (fun k => step 65536 k = true) 32768 36864 :=
  checked (p:=step 65536) (i:=32768) (j:=36864) (by decide +kernel)
private theorem u65536p36864 : Span (fun k => step 65536 k = true) 36864 40960 :=
  checked (p:=step 65536) (i:=36864) (j:=40960) (by decide +kernel)
private theorem u65536p40960 : Span (fun k => step 65536 k = true) 40960 45056 :=
  checked (p:=step 65536) (i:=40960) (j:=45056) (by decide +kernel)
private theorem u65536p45056 : Span (fun k => step 65536 k = true) 45056 49152 :=
  checked (p:=step 65536) (i:=45056) (j:=49152) (by decide +kernel)
private theorem u65536p49152 : Span (fun k => step 65536 k = true) 49152 53248 :=
  checked (p:=step 65536) (i:=49152) (j:=53248) (by decide +kernel)
private theorem u65536p53248 : Span (fun k => step 65536 k = true) 53248 57344 :=
  checked (p:=step 65536) (i:=53248) (j:=57344) (by decide +kernel)
private theorem u65536p57344 : Span (fun k => step 65536 k = true) 57344 61440 :=
  checked (p:=step 65536) (i:=57344) (j:=61440) (by decide +kernel)
private theorem u65536p61440 : Span (fun k => step 65536 k = true) 61440 65536 :=
  checked (p:=step 65536) (i:=61440) (j:=65536) (by decide +kernel)
private theorem r65536 : Rows 65536 65537 :=
  big (l:=65536) (by decide +kernel) (by decide +kernel)
    (join (join (join (join u65536p0 u65536p4096) (join u65536p8192 u65536p12288)) (join (join u65536p16384 u65536p20480) (join u65536p24576 u65536p28672))) (join (join (join u65536p32768 u65536p36864) (join u65536p40960 u65536p45056)) (join (join u65536p49152 u65536p53248) (join u65536p57344 u65536p61440))))

private theorem r65537 : Rows 65537 66048 := rowSpan (by decide +kernel)

private theorem r66048 : Rows 66048 66304 := rowSpan (by decide +kernel)

private theorem r66304 : Rows 66304 66560 := rowSpan (by decide +kernel)

private theorem r66560 : Rows 66560 66984 := rowSpan (by decide +kernel)

private theorem r66984 : Rows 66984 67584 := rowSpan (by decide +kernel)

private theorem r67584 : Rows 67584 68008 := rowSpan (by decide +kernel)

private theorem r68008 : Rows 68008 68608 := rowSpan (by decide +kernel)

private theorem r68608 : Rows 68608 69032 := rowSpan (by decide +kernel)

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS10 : Rows 63488 69032 :=
  (glue (glue (glue r63488 (glue r63912 r64512)) (glue r65038 (glue r65536 r65537))) (glue (glue r66048 (glue r66304 r66560)) (glue (glue r66984 r67584) (glue r68008 r68608))))

end Q5Bounds.FiniteTable.A17
