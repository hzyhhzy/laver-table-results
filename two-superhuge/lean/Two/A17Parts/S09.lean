import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem r56318 : Rows 56318 56743 := rowSpan (by decide +kernel)

private theorem r56743 : Rows 56743 57344 := rowSpan (by decide +kernel)

private theorem u57344p0 : Span (fun k => step 57344 k = true) 0 4096 :=
  checked (p:=step 57344) (i:=0) (j:=4096) (by decide +kernel)
private theorem u57344p4096 : Span (fun k => step 57344 k = true) 4096 8192 :=
  checked (p:=step 57344) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u57344p8192 : Span (fun k => step 57344 k = true) 8192 12288 :=
  checked (p:=step 57344) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u57344p12288 : Span (fun k => step 57344 k = true) 12288 16384 :=
  checked (p:=step 57344) (i:=12288) (j:=16384) (by decide +kernel)
private theorem r57344 : Rows 57344 57345 :=
  big (l:=16384) (by decide +kernel) (by decide +kernel)
    (join (join u57344p0 u57344p4096) (join u57344p8192 u57344p12288))

private theorem r57345 : Rows 57345 57856 := rowSpan (by decide +kernel)

private theorem r57856 : Rows 57856 58204 := rowSpan (by decide +kernel)

private theorem r58204 : Rows 58204 58640 := rowSpan (by decide +kernel)

private theorem r58640 : Rows 58640 59296 := rowSpan (by decide +kernel)

private theorem r59296 : Rows 59296 59721 := rowSpan (by decide +kernel)

private theorem r59721 : Rows 59721 60414 := rowSpan (by decide +kernel)

private theorem r60414 : Rows 60414 60839 := rowSpan (by decide +kernel)

private theorem r60839 : Rows 60839 61440 := rowSpan (by decide +kernel)

private theorem u61440p0 : Span (fun k => step 61440 k = true) 0 4096 :=
  checked (p:=step 61440) (i:=0) (j:=4096) (by decide +kernel)
private theorem u61440p4096 : Span (fun k => step 61440 k = true) 4096 8192 :=
  checked (p:=step 61440) (i:=4096) (j:=8192) (by decide +kernel)
private theorem r61440 : Rows 61440 61441 :=
  big (l:=8192) (by decide +kernel) (by decide +kernel)
    (join u61440p0 u61440p4096)

private theorem r61441 : Rows 61441 61952 := rowSpan (by decide +kernel)

private theorem r61952 : Rows 61952 62448 := rowSpan (by decide +kernel)

private theorem r62448 : Rows 62448 62864 := rowSpan (by decide +kernel)

private theorem r62864 : Rows 62864 63488 := rowSpan (by decide +kernel)

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS09 : Rows 56318 63488 :=
  (glue (glue (glue (glue r56318 r56743) (glue r57344 r57345)) (glue (glue r57856 r58204) (glue r58640 r59296))) (glue (glue (glue r59721 r60414) (glue r60839 r61440)) (glue (glue r61441 r61952) (glue r62448 r62864))))

end Q5Bounds.FiniteTable.A17
