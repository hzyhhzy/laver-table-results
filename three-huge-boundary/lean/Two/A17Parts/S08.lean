import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem r49153 : Rows 49153 49664 := rowSpan (by decide +kernel)

private theorem r49664 : Rows 49664 49920 := rowSpan (by decide +kernel)

private theorem r49920 : Rows 49920 50176 := rowSpan (by decide +kernel)

private theorem r50176 : Rows 50176 50600 := rowSpan (by decide +kernel)

private theorem r50600 : Rows 50600 51200 := rowSpan (by decide +kernel)

private theorem r51200 : Rows 51200 51624 := rowSpan (by decide +kernel)

private theorem r51624 : Rows 51624 52224 := rowSpan (by decide +kernel)

private theorem r52224 : Rows 52224 52648 := rowSpan (by decide +kernel)

private theorem r52648 : Rows 52648 53244 := rowSpan (by decide +kernel)

private theorem r53244 : Rows 53244 53248 := rowSpan (by decide +kernel)

private theorem u53248p0 : Span (fun k => step 53248 k = true) 0 4096 :=
  checked (p:=step 53248) (i:=0) (j:=4096) (by decide +kernel)
private theorem u53248p4096 : Span (fun k => step 53248 k = true) 4096 8192 :=
  checked (p:=step 53248) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u53248p8192 : Span (fun k => step 53248 k = true) 8192 12288 :=
  checked (p:=step 53248) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u53248p12288 : Span (fun k => step 53248 k = true) 12288 16384 :=
  checked (p:=step 53248) (i:=12288) (j:=16384) (by decide +kernel)
private theorem r53248 : Rows 53248 53249 :=
  big (l:=16384) (by decide +kernel) (by decide +kernel)
    (join (join u53248p0 u53248p4096) (join u53248p8192 u53248p12288))

private theorem r53249 : Rows 53249 53760 := rowSpan (by decide +kernel)

private theorem r53760 : Rows 53760 54108 := rowSpan (by decide +kernel)

private theorem r54108 : Rows 54108 54544 := rowSpan (by decide +kernel)

private theorem r54544 : Rows 54544 55200 := rowSpan (by decide +kernel)

private theorem r55200 : Rows 55200 55625 := rowSpan (by decide +kernel)

private theorem r55625 : Rows 55625 56318 := rowSpan (by decide +kernel)

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS08 : Rows 49153 56318 :=
  (glue (glue (glue (glue r49153 r49664) (glue r49920 r50176)) (glue (glue r50600 r51200) (glue r51624 r52224))) (glue (glue (glue r52648 r53244) (glue r53248 r53249)) (glue (glue r53760 r54108) (glue r54544 (glue r55200 r55625)))))

end Q5Bounds.FiniteTable.A17
