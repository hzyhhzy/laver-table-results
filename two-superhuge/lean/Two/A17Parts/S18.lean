import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem r117065 : Rows 117065 117758 := rowSpan (by decide +kernel)

private theorem r117758 : Rows 117758 118183 := rowSpan (by decide +kernel)

private theorem r118183 : Rows 118183 118784 := rowSpan (by decide +kernel)

private theorem u118784p0 : Span (fun k => step 118784 k = true) 0 4096 :=
  checked (p:=step 118784) (i:=0) (j:=4096) (by decide +kernel)
private theorem u118784p4096 : Span (fun k => step 118784 k = true) 4096 8192 :=
  checked (p:=step 118784) (i:=4096) (j:=8192) (by decide +kernel)
private theorem r118784 : Rows 118784 118785 :=
  big (l:=8192) (by decide +kernel) (by decide +kernel)
    (join u118784p0 u118784p4096)

private theorem r118785 : Rows 118785 119296 := rowSpan (by decide +kernel)

private theorem r119296 : Rows 119296 119792 := rowSpan (by decide +kernel)

private theorem r119792 : Rows 119792 120208 := rowSpan (by decide +kernel)

private theorem r120208 : Rows 120208 120832 := rowSpan (by decide +kernel)

private theorem r120832 : Rows 120832 121256 := rowSpan (by decide +kernel)

private theorem r121256 : Rows 121256 121856 := rowSpan (by decide +kernel)

private theorem r121856 : Rows 121856 122382 := rowSpan (by decide +kernel)

private theorem r122382 : Rows 122382 122880 := rowSpan (by decide +kernel)

private theorem u122880p0 : Span (fun k => step 122880 k = true) 0 4096 :=
  checked (p:=step 122880) (i:=0) (j:=4096) (by decide +kernel)
private theorem u122880p4096 : Span (fun k => step 122880 k = true) 4096 8192 :=
  checked (p:=step 122880) (i:=4096) (j:=8192) (by decide +kernel)
private theorem r122880 : Rows 122880 122881 :=
  big (l:=8192) (by decide +kernel) (by decide +kernel)
    (join u122880p0 u122880p4096)

private theorem r122881 : Rows 122881 123392 := rowSpan (by decide +kernel)

private theorem r123392 : Rows 123392 123888 := rowSpan (by decide +kernel)

private theorem r123888 : Rows 123888 124304 := rowSpan (by decide +kernel)

private theorem r124304 : Rows 124304 124928 := rowSpan (by decide +kernel)

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS18 : Rows 117065 124928 :=
  (glue (glue (glue (glue r117065 r117758) (glue r118183 r118784)) (glue (glue r118785 r119296) (glue r119792 r120208))) (glue (glue (glue r120832 r121256) (glue r121856 r122382)) (glue (glue r122880 r122881) (glue r123392 (glue r123888 r124304)))))

end Q5Bounds.FiniteTable.A17
