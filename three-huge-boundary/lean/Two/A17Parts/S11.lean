import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem r69032 : Rows 69032 69476 := rowSpan (by decide +kernel)

private theorem r69476 : Rows 69476 69632 := rowSpan (by decide +kernel)

private theorem u69632p0 : Span (fun k => step 69632 k = true) 0 4096 :=
  checked (p:=step 69632) (i:=0) (j:=4096) (by decide +kernel)
private theorem u69632p4096 : Span (fun k => step 69632 k = true) 4096 8192 :=
  checked (p:=step 69632) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u69632p8192 : Span (fun k => step 69632 k = true) 8192 12288 :=
  checked (p:=step 69632) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u69632p12288 : Span (fun k => step 69632 k = true) 12288 16384 :=
  checked (p:=step 69632) (i:=12288) (j:=16384) (by decide +kernel)
private theorem r69632 : Rows 69632 69633 :=
  big (l:=16384) (by decide +kernel) (by decide +kernel)
    (join (join u69632p0 u69632p4096) (join u69632p8192 u69632p12288))

private theorem r69633 : Rows 69633 70144 := rowSpan (by decide +kernel)

private theorem r70144 : Rows 70144 70492 := rowSpan (by decide +kernel)

private theorem r70492 : Rows 70492 70928 := rowSpan (by decide +kernel)

private theorem r70928 : Rows 70928 71584 := rowSpan (by decide +kernel)

private theorem r71584 : Rows 71584 72009 := rowSpan (by decide +kernel)

private theorem r72009 : Rows 72009 72702 := rowSpan (by decide +kernel)

private theorem r72702 : Rows 72702 73127 := rowSpan (by decide +kernel)

private theorem r73127 : Rows 73127 73728 := rowSpan (by decide +kernel)

private theorem u73728p0 : Span (fun k => step 73728 k = true) 0 4096 :=
  checked (p:=step 73728) (i:=0) (j:=4096) (by decide +kernel)
private theorem u73728p4096 : Span (fun k => step 73728 k = true) 4096 8192 :=
  checked (p:=step 73728) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u73728p8192 : Span (fun k => step 73728 k = true) 8192 12288 :=
  checked (p:=step 73728) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u73728p12288 : Span (fun k => step 73728 k = true) 12288 16384 :=
  checked (p:=step 73728) (i:=12288) (j:=16384) (by decide +kernel)
private theorem r73728 : Rows 73728 73729 :=
  big (l:=16384) (by decide +kernel) (by decide +kernel)
    (join (join u73728p0 u73728p4096) (join u73728p8192 u73728p12288))

private theorem r73729 : Rows 73729 74240 := rowSpan (by decide +kernel)

private theorem r74240 : Rows 74240 74588 := rowSpan (by decide +kernel)

private theorem r74588 : Rows 74588 75024 := rowSpan (by decide +kernel)

private theorem r75024 : Rows 75024 75680 := rowSpan (by decide +kernel)

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS11 : Rows 69032 75680 :=
  (glue (glue (glue (glue r69032 r69476) (glue r69632 r69633)) (glue (glue r70144 r70492) (glue r70928 r71584))) (glue (glue (glue r72009 r72702) (glue r73127 r73728)) (glue (glue r73729 r74240) (glue r74588 r75024))))

end Q5Bounds.FiniteTable.A17
