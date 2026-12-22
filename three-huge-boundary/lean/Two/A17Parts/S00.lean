import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem r1 : Rows 1 384 := rowSpan (by decide +kernel)

private theorem r384 : Rows 384 768 := rowSpan (by decide +kernel)

private theorem r768 : Rows 768 1024 := rowSpan (by decide +kernel)

private theorem r1024 : Rows 1024 1448 := rowSpan (by decide +kernel)

private theorem r1448 : Rows 1448 2048 := rowSpan (by decide +kernel)

private theorem r2048 : Rows 2048 2472 := rowSpan (by decide +kernel)

private theorem r2472 : Rows 2472 3072 := rowSpan (by decide +kernel)

private theorem r3072 : Rows 3072 3496 := rowSpan (by decide +kernel)

private theorem r3496 : Rows 3496 3840 := rowSpan (by decide +kernel)

private theorem u3840p0 : Span (fun k => step 3840 k = true) 0 4096 :=
  checked (p:=step 3840) (i:=0) (j:=4096) (by decide +kernel)
private theorem u3840p4096 : Span (fun k => step 3840 k = true) 4096 8192 :=
  checked (p:=step 3840) (i:=4096) (j:=8192) (by decide +kernel)
private theorem r3840 : Rows 3840 3841 :=
  big (l:=8192) (by decide +kernel) (by decide +kernel)
    (join u3840p0 u3840p4096)

private theorem r3841 : Rows 3841 4096 := rowSpan (by decide +kernel)

private theorem u4096p0 : Span (fun k => step 4096 k = true) 0 4096 :=
  checked (p:=step 4096) (i:=0) (j:=4096) (by decide +kernel)
private theorem u4096p4096 : Span (fun k => step 4096 k = true) 4096 8192 :=
  checked (p:=step 4096) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u4096p8192 : Span (fun k => step 4096 k = true) 8192 12288 :=
  checked (p:=step 4096) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u4096p12288 : Span (fun k => step 4096 k = true) 12288 16384 :=
  checked (p:=step 4096) (i:=12288) (j:=16384) (by decide +kernel)
private theorem u4096p16384 : Span (fun k => step 4096 k = true) 16384 20480 :=
  checked (p:=step 4096) (i:=16384) (j:=20480) (by decide +kernel)
private theorem u4096p20480 : Span (fun k => step 4096 k = true) 20480 24576 :=
  checked (p:=step 4096) (i:=20480) (j:=24576) (by decide +kernel)
private theorem u4096p24576 : Span (fun k => step 4096 k = true) 24576 28672 :=
  checked (p:=step 4096) (i:=24576) (j:=28672) (by decide +kernel)
private theorem u4096p28672 : Span (fun k => step 4096 k = true) 28672 32768 :=
  checked (p:=step 4096) (i:=28672) (j:=32768) (by decide +kernel)
private theorem r4096 : Rows 4096 4097 :=
  big (l:=32768) (by decide +kernel) (by decide +kernel)
    (join (join (join u4096p0 u4096p4096) (join u4096p8192 u4096p12288)) (join (join u4096p16384 u4096p20480) (join u4096p24576 u4096p28672)))

private theorem r4097 : Rows 4097 4608 := rowSpan (by decide +kernel)

private theorem r4608 : Rows 4608 4864 := rowSpan (by decide +kernel)

private theorem r4864 : Rows 4864 5120 := rowSpan (by decide +kernel)

private theorem r5120 : Rows 5120 5544 := rowSpan (by decide +kernel)

private theorem r5544 : Rows 5544 6144 := rowSpan (by decide +kernel)

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS00 : Rows 1 6144 :=
  (glue (glue (glue (glue r1 r384) (glue r768 r1024)) (glue (glue r1448 r2048) (glue r2472 r3072))) (glue (glue (glue r3496 r3840) (glue r3841 r4096)) (glue (glue r4097 r4608) (glue r4864 (glue r5120 r5544)))))

end Q5Bounds.FiniteTable.A17
