import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem r102401 : Rows 102401 102912 := rowSpan (by decide +kernel)

private theorem r102912 : Rows 102912 103260 := rowSpan (by decide +kernel)

private theorem r103260 : Rows 103260 103696 := rowSpan (by decide +kernel)

private theorem r103696 : Rows 103696 104352 := rowSpan (by decide +kernel)

private theorem r104352 : Rows 104352 104777 := rowSpan (by decide +kernel)

private theorem r104777 : Rows 104777 105470 := rowSpan (by decide +kernel)

private theorem r105470 : Rows 105470 105895 := rowSpan (by decide +kernel)

private theorem r105895 : Rows 105895 106496 := rowSpan (by decide +kernel)

private theorem u106496p0 : Span (fun k => step 106496 k = true) 0 4096 :=
  checked (p:=step 106496) (i:=0) (j:=4096) (by decide +kernel)
private theorem u106496p4096 : Span (fun k => step 106496 k = true) 4096 8192 :=
  checked (p:=step 106496) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u106496p8192 : Span (fun k => step 106496 k = true) 8192 12288 :=
  checked (p:=step 106496) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u106496p12288 : Span (fun k => step 106496 k = true) 12288 16384 :=
  checked (p:=step 106496) (i:=12288) (j:=16384) (by decide +kernel)
private theorem r106496 : Rows 106496 106497 :=
  big (l:=16384) (by decide +kernel) (by decide +kernel)
    (join (join u106496p0 u106496p4096) (join u106496p8192 u106496p12288))

private theorem r106497 : Rows 106497 107008 := rowSpan (by decide +kernel)

private theorem r107008 : Rows 107008 107356 := rowSpan (by decide +kernel)

private theorem r107356 : Rows 107356 107792 := rowSpan (by decide +kernel)

private theorem r107792 : Rows 107792 108448 := rowSpan (by decide +kernel)

private theorem r108448 : Rows 108448 108873 := rowSpan (by decide +kernel)

private theorem r108873 : Rows 108873 109566 := rowSpan (by decide +kernel)

private theorem r109566 : Rows 109566 109991 := rowSpan (by decide +kernel)

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS16 : Rows 102401 109991 :=
  (glue (glue (glue (glue r102401 r102912) (glue r103260 r103696)) (glue (glue r104352 r104777) (glue r105470 r105895))) (glue (glue (glue r106496 r106497) (glue r107008 r107356)) (glue (glue r107792 r108448) (glue r108873 r109566))))

end Q5Bounds.FiniteTable.A17
