import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem r89086 : Rows 89086 89511 := rowSpan (by decide +kernel)

private theorem r89511 : Rows 89511 90112 := rowSpan (by decide +kernel)

private theorem u90112p0 : Span (fun k => step 90112 k = true) 0 4096 :=
  checked (p:=step 90112) (i:=0) (j:=4096) (by decide +kernel)
private theorem u90112p4096 : Span (fun k => step 90112 k = true) 4096 8192 :=
  checked (p:=step 90112) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u90112p8192 : Span (fun k => step 90112 k = true) 8192 12288 :=
  checked (p:=step 90112) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u90112p12288 : Span (fun k => step 90112 k = true) 12288 16384 :=
  checked (p:=step 90112) (i:=12288) (j:=16384) (by decide +kernel)
private theorem r90112 : Rows 90112 90113 :=
  big (l:=16384) (by decide +kernel) (by decide +kernel)
    (join (join u90112p0 u90112p4096) (join u90112p8192 u90112p12288))

private theorem r90113 : Rows 90113 90624 := rowSpan (by decide +kernel)

private theorem r90624 : Rows 90624 90972 := rowSpan (by decide +kernel)

private theorem r90972 : Rows 90972 91408 := rowSpan (by decide +kernel)

private theorem r91408 : Rows 91408 92064 := rowSpan (by decide +kernel)

private theorem r92064 : Rows 92064 92489 := rowSpan (by decide +kernel)

private theorem r92489 : Rows 92489 93182 := rowSpan (by decide +kernel)

private theorem r93182 : Rows 93182 93607 := rowSpan (by decide +kernel)

private theorem r93607 : Rows 93607 94208 := rowSpan (by decide +kernel)

private theorem u94208p0 : Span (fun k => step 94208 k = true) 0 4096 :=
  checked (p:=step 94208) (i:=0) (j:=4096) (by decide +kernel)
private theorem u94208p4096 : Span (fun k => step 94208 k = true) 4096 8192 :=
  checked (p:=step 94208) (i:=4096) (j:=8192) (by decide +kernel)
private theorem r94208 : Rows 94208 94209 :=
  big (l:=8192) (by decide +kernel) (by decide +kernel)
    (join u94208p0 u94208p4096)

private theorem r94209 : Rows 94209 94720 := rowSpan (by decide +kernel)

private theorem r94720 : Rows 94720 95216 := rowSpan (by decide +kernel)

private theorem r95216 : Rows 95216 95632 := rowSpan (by decide +kernel)

private theorem r95632 : Rows 95632 96256 := rowSpan (by decide +kernel)

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS14 : Rows 89086 96256 :=
  (glue (glue (glue (glue r89086 r89511) (glue r90112 r90113)) (glue (glue r90624 r90972) (glue r91408 r92064))) (glue (glue (glue r92489 r93182) (glue r93607 r94208)) (glue (glue r94209 r94720) (glue r95216 r95632))))

end Q5Bounds.FiniteTable.A17
