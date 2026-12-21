import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem r81921 : Rows 81921 82432 := rowSpan (by decide +kernel)

private theorem r82432 : Rows 82432 82688 := rowSpan (by decide +kernel)

private theorem r82688 : Rows 82688 82944 := rowSpan (by decide +kernel)

private theorem r82944 : Rows 82944 83368 := rowSpan (by decide +kernel)

private theorem r83368 : Rows 83368 83968 := rowSpan (by decide +kernel)

private theorem r83968 : Rows 83968 84392 := rowSpan (by decide +kernel)

private theorem r84392 : Rows 84392 84992 := rowSpan (by decide +kernel)

private theorem r84992 : Rows 84992 85416 := rowSpan (by decide +kernel)

private theorem r85416 : Rows 85416 86012 := rowSpan (by decide +kernel)

private theorem r86012 : Rows 86012 86016 := rowSpan (by decide +kernel)

private theorem u86016p0 : Span (fun k => step 86016 k = true) 0 4096 :=
  checked (p:=step 86016) (i:=0) (j:=4096) (by decide +kernel)
private theorem u86016p4096 : Span (fun k => step 86016 k = true) 4096 8192 :=
  checked (p:=step 86016) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u86016p8192 : Span (fun k => step 86016 k = true) 8192 12288 :=
  checked (p:=step 86016) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u86016p12288 : Span (fun k => step 86016 k = true) 12288 16384 :=
  checked (p:=step 86016) (i:=12288) (j:=16384) (by decide +kernel)
private theorem r86016 : Rows 86016 86017 :=
  big (l:=16384) (by decide +kernel) (by decide +kernel)
    (join (join u86016p0 u86016p4096) (join u86016p8192 u86016p12288))

private theorem r86017 : Rows 86017 86528 := rowSpan (by decide +kernel)

private theorem r86528 : Rows 86528 86876 := rowSpan (by decide +kernel)

private theorem r86876 : Rows 86876 87312 := rowSpan (by decide +kernel)

private theorem r87312 : Rows 87312 87968 := rowSpan (by decide +kernel)

private theorem r87968 : Rows 87968 88393 := rowSpan (by decide +kernel)

private theorem r88393 : Rows 88393 89086 := rowSpan (by decide +kernel)

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS13 : Rows 81921 89086 :=
  (glue (glue (glue (glue r81921 r82432) (glue r82688 r82944)) (glue (glue r83368 r83968) (glue r84392 r84992))) (glue (glue (glue r85416 r86012) (glue r86016 r86017)) (glue (glue r86528 r86876) (glue r87312 (glue r87968 r88393)))))

end Q5Bounds.FiniteTable.A17
