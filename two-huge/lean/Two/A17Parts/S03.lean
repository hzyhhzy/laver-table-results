import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem r17408 : Rows 17408 17832 := rowSpan (by decide +kernel)

private theorem r17832 : Rows 17832 18432 := rowSpan (by decide +kernel)

private theorem r18432 : Rows 18432 18856 := rowSpan (by decide +kernel)

private theorem r18856 : Rows 18856 19456 := rowSpan (by decide +kernel)

private theorem r19456 : Rows 19456 19880 := rowSpan (by decide +kernel)

private theorem r19880 : Rows 19880 20324 := rowSpan (by decide +kernel)

private theorem r20324 : Rows 20324 20480 := rowSpan (by decide +kernel)

private theorem u20480p0 : Span (fun k => step 20480 k = true) 0 4096 :=
  checked (p:=step 20480) (i:=0) (j:=4096) (by decide +kernel)
private theorem u20480p4096 : Span (fun k => step 20480 k = true) 4096 8192 :=
  checked (p:=step 20480) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u20480p8192 : Span (fun k => step 20480 k = true) 8192 12288 :=
  checked (p:=step 20480) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u20480p12288 : Span (fun k => step 20480 k = true) 12288 16384 :=
  checked (p:=step 20480) (i:=12288) (j:=16384) (by decide +kernel)
private theorem r20480 : Rows 20480 20481 :=
  big (l:=16384) (by decide +kernel) (by decide +kernel)
    (join (join u20480p0 u20480p4096) (join u20480p8192 u20480p12288))

private theorem r20481 : Rows 20481 20992 := rowSpan (by decide +kernel)

private theorem r20992 : Rows 20992 21340 := rowSpan (by decide +kernel)

private theorem r21340 : Rows 21340 21776 := rowSpan (by decide +kernel)

private theorem r21776 : Rows 21776 22432 := rowSpan (by decide +kernel)

private theorem r22432 : Rows 22432 22857 := rowSpan (by decide +kernel)

private theorem r22857 : Rows 22857 23550 := rowSpan (by decide +kernel)

private theorem r23550 : Rows 23550 23975 := rowSpan (by decide +kernel)

private theorem r23975 : Rows 23975 24576 := rowSpan (by decide +kernel)

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS03 : Rows 17408 24576 :=
  (glue (glue (glue (glue r17408 r17832) (glue r18432 r18856)) (glue (glue r19456 r19880) (glue r20324 r20480))) (glue (glue (glue r20481 r20992) (glue r21340 r21776)) (glue (glue r22432 r22857) (glue r23550 r23975))))

end Q5Bounds.FiniteTable.A17
