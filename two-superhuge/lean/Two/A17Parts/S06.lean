import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem r36264 : Rows 36264 36708 := rowSpan (by decide +kernel)

private theorem r36708 : Rows 36708 36864 := rowSpan (by decide +kernel)

private theorem u36864p0 : Span (fun k => step 36864 k = true) 0 4096 :=
  checked (p:=step 36864) (i:=0) (j:=4096) (by decide +kernel)
private theorem u36864p4096 : Span (fun k => step 36864 k = true) 4096 8192 :=
  checked (p:=step 36864) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u36864p8192 : Span (fun k => step 36864 k = true) 8192 12288 :=
  checked (p:=step 36864) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u36864p12288 : Span (fun k => step 36864 k = true) 12288 16384 :=
  checked (p:=step 36864) (i:=12288) (j:=16384) (by decide +kernel)
private theorem r36864 : Rows 36864 36865 :=
  big (l:=16384) (by decide +kernel) (by decide +kernel)
    (join (join u36864p0 u36864p4096) (join u36864p8192 u36864p12288))

private theorem r36865 : Rows 36865 37376 := rowSpan (by decide +kernel)

private theorem r37376 : Rows 37376 37724 := rowSpan (by decide +kernel)

private theorem r37724 : Rows 37724 38160 := rowSpan (by decide +kernel)

private theorem r38160 : Rows 38160 38816 := rowSpan (by decide +kernel)

private theorem r38816 : Rows 38816 39241 := rowSpan (by decide +kernel)

private theorem r39241 : Rows 39241 39934 := rowSpan (by decide +kernel)

private theorem r39934 : Rows 39934 40359 := rowSpan (by decide +kernel)

private theorem r40359 : Rows 40359 40960 := rowSpan (by decide +kernel)

private theorem u40960p0 : Span (fun k => step 40960 k = true) 0 4096 :=
  checked (p:=step 40960) (i:=0) (j:=4096) (by decide +kernel)
private theorem u40960p4096 : Span (fun k => step 40960 k = true) 4096 8192 :=
  checked (p:=step 40960) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u40960p8192 : Span (fun k => step 40960 k = true) 8192 12288 :=
  checked (p:=step 40960) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u40960p12288 : Span (fun k => step 40960 k = true) 12288 16384 :=
  checked (p:=step 40960) (i:=12288) (j:=16384) (by decide +kernel)
private theorem r40960 : Rows 40960 40961 :=
  big (l:=16384) (by decide +kernel) (by decide +kernel)
    (join (join u40960p0 u40960p4096) (join u40960p8192 u40960p12288))

private theorem r40961 : Rows 40961 41472 := rowSpan (by decide +kernel)

private theorem r41472 : Rows 41472 41820 := rowSpan (by decide +kernel)

private theorem r41820 : Rows 41820 42256 := rowSpan (by decide +kernel)

private theorem r42256 : Rows 42256 42912 := rowSpan (by decide +kernel)

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS06 : Rows 36264 42912 :=
  (glue (glue (glue (glue r36264 r36708) (glue r36864 r36865)) (glue (glue r37376 r37724) (glue r38160 r38816))) (glue (glue (glue r39241 r39934) (glue r40359 r40960)) (glue (glue r40961 r41472) (glue r41820 r42256))))

end Q5Bounds.FiniteTable.A17
