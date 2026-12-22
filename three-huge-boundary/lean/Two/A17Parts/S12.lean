import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem r75680 : Rows 75680 76105 := rowSpan (by decide +kernel)

private theorem r76105 : Rows 76105 76798 := rowSpan (by decide +kernel)

private theorem r76798 : Rows 76798 77223 := rowSpan (by decide +kernel)

private theorem r77223 : Rows 77223 77824 := rowSpan (by decide +kernel)

private theorem u77824p0 : Span (fun k => step 77824 k = true) 0 4096 :=
  checked (p:=step 77824) (i:=0) (j:=4096) (by decide +kernel)
private theorem u77824p4096 : Span (fun k => step 77824 k = true) 4096 8192 :=
  checked (p:=step 77824) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u77824p8192 : Span (fun k => step 77824 k = true) 8192 12288 :=
  checked (p:=step 77824) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u77824p12288 : Span (fun k => step 77824 k = true) 12288 16384 :=
  checked (p:=step 77824) (i:=12288) (j:=16384) (by decide +kernel)
private theorem r77824 : Rows 77824 77825 :=
  big (l:=16384) (by decide +kernel) (by decide +kernel)
    (join (join u77824p0 u77824p4096) (join u77824p8192 u77824p12288))

private theorem r77825 : Rows 77825 78336 := rowSpan (by decide +kernel)

private theorem r78336 : Rows 78336 78684 := rowSpan (by decide +kernel)

private theorem r78684 : Rows 78684 79120 := rowSpan (by decide +kernel)

private theorem r79120 : Rows 79120 79776 := rowSpan (by decide +kernel)

private theorem r79776 : Rows 79776 80201 := rowSpan (by decide +kernel)

private theorem r80201 : Rows 80201 80894 := rowSpan (by decide +kernel)

private theorem r80894 : Rows 80894 81319 := rowSpan (by decide +kernel)

private theorem r81319 : Rows 81319 81920 := rowSpan (by decide +kernel)

private theorem u81920p0 : Span (fun k => step 81920 k = true) 0 4096 :=
  checked (p:=step 81920) (i:=0) (j:=4096) (by decide +kernel)
private theorem u81920p4096 : Span (fun k => step 81920 k = true) 4096 8192 :=
  checked (p:=step 81920) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u81920p8192 : Span (fun k => step 81920 k = true) 8192 12288 :=
  checked (p:=step 81920) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u81920p12288 : Span (fun k => step 81920 k = true) 12288 16384 :=
  checked (p:=step 81920) (i:=12288) (j:=16384) (by decide +kernel)
private theorem u81920p16384 : Span (fun k => step 81920 k = true) 16384 20480 :=
  checked (p:=step 81920) (i:=16384) (j:=20480) (by decide +kernel)
private theorem u81920p20480 : Span (fun k => step 81920 k = true) 20480 24576 :=
  checked (p:=step 81920) (i:=20480) (j:=24576) (by decide +kernel)
private theorem u81920p24576 : Span (fun k => step 81920 k = true) 24576 28672 :=
  checked (p:=step 81920) (i:=24576) (j:=28672) (by decide +kernel)
private theorem u81920p28672 : Span (fun k => step 81920 k = true) 28672 32768 :=
  checked (p:=step 81920) (i:=28672) (j:=32768) (by decide +kernel)
private theorem r81920 : Rows 81920 81921 :=
  big (l:=32768) (by decide +kernel) (by decide +kernel)
    (join (join (join u81920p0 u81920p4096) (join u81920p8192 u81920p12288)) (join (join u81920p16384 u81920p20480) (join u81920p24576 u81920p28672)))

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS12 : Rows 75680 81921 :=
  (glue (glue (glue r75680 (glue r76105 r76798)) (glue (glue r77223 r77824) (glue r77825 r78336))) (glue (glue r78684 (glue r79120 r79776)) (glue (glue r80201 r80894) (glue r81319 r81920))))

end Q5Bounds.FiniteTable.A17
