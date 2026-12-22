import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem u24576p0 : Span (fun k => step 24576 k = true) 0 4096 :=
  checked (p:=step 24576) (i:=0) (j:=4096) (by decide +kernel)
private theorem u24576p4096 : Span (fun k => step 24576 k = true) 4096 8192 :=
  checked (p:=step 24576) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u24576p8192 : Span (fun k => step 24576 k = true) 8192 12288 :=
  checked (p:=step 24576) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u24576p12288 : Span (fun k => step 24576 k = true) 12288 16384 :=
  checked (p:=step 24576) (i:=12288) (j:=16384) (by decide +kernel)
private theorem r24576 : Rows 24576 24577 :=
  big (l:=16384) (by decide +kernel) (by decide +kernel)
    (join (join u24576p0 u24576p4096) (join u24576p8192 u24576p12288))

private theorem r24577 : Rows 24577 25088 := rowSpan (by decide +kernel)

private theorem r25088 : Rows 25088 25436 := rowSpan (by decide +kernel)

private theorem r25436 : Rows 25436 25872 := rowSpan (by decide +kernel)

private theorem r25872 : Rows 25872 26528 := rowSpan (by decide +kernel)

private theorem r26528 : Rows 26528 26953 := rowSpan (by decide +kernel)

private theorem r26953 : Rows 26953 27646 := rowSpan (by decide +kernel)

private theorem r27646 : Rows 27646 28071 := rowSpan (by decide +kernel)

private theorem r28071 : Rows 28071 28672 := rowSpan (by decide +kernel)

private theorem u28672p0 : Span (fun k => step 28672 k = true) 0 4096 :=
  checked (p:=step 28672) (i:=0) (j:=4096) (by decide +kernel)
private theorem u28672p4096 : Span (fun k => step 28672 k = true) 4096 8192 :=
  checked (p:=step 28672) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u28672p8192 : Span (fun k => step 28672 k = true) 8192 12288 :=
  checked (p:=step 28672) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u28672p12288 : Span (fun k => step 28672 k = true) 12288 16384 :=
  checked (p:=step 28672) (i:=12288) (j:=16384) (by decide +kernel)
private theorem r28672 : Rows 28672 28673 :=
  big (l:=16384) (by decide +kernel) (by decide +kernel)
    (join (join u28672p0 u28672p4096) (join u28672p8192 u28672p12288))

private theorem r28673 : Rows 28673 29184 := rowSpan (by decide +kernel)

private theorem r29184 : Rows 29184 29532 := rowSpan (by decide +kernel)

private theorem r29532 : Rows 29532 29968 := rowSpan (by decide +kernel)

private theorem r29968 : Rows 29968 30624 := rowSpan (by decide +kernel)

private theorem r30624 : Rows 30624 31049 := rowSpan (by decide +kernel)

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS04 : Rows 24576 31049 :=
  (glue (glue (glue r24576 (glue r24577 r25088)) (glue (glue r25436 r25872) (glue r26528 r26953))) (glue (glue (glue r27646 r28071) (glue r28672 r28673)) (glue (glue r29184 r29532) (glue r29968 r30624))))

end Q5Bounds.FiniteTable.A17
