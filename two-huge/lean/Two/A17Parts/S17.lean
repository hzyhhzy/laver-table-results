import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem r109991 : Rows 109991 110592 := rowSpan (by decide +kernel)

private theorem u110592p0 : Span (fun k => step 110592 k = true) 0 4096 :=
  checked (p:=step 110592) (i:=0) (j:=4096) (by decide +kernel)
private theorem u110592p4096 : Span (fun k => step 110592 k = true) 4096 8192 :=
  checked (p:=step 110592) (i:=4096) (j:=8192) (by decide +kernel)
private theorem r110592 : Rows 110592 110593 :=
  big (l:=8192) (by decide +kernel) (by decide +kernel)
    (join u110592p0 u110592p4096)

private theorem r110593 : Rows 110593 111104 := rowSpan (by decide +kernel)

private theorem r111104 : Rows 111104 111600 := rowSpan (by decide +kernel)

private theorem r111600 : Rows 111600 112016 := rowSpan (by decide +kernel)

private theorem r112016 : Rows 112016 112640 := rowSpan (by decide +kernel)

private theorem r112640 : Rows 112640 113064 := rowSpan (by decide +kernel)

private theorem r113064 : Rows 113064 113664 := rowSpan (by decide +kernel)

private theorem r113664 : Rows 113664 114190 := rowSpan (by decide +kernel)

private theorem r114190 : Rows 114190 114688 := rowSpan (by decide +kernel)

private theorem u114688p0 : Span (fun k => step 114688 k = true) 0 4096 :=
  checked (p:=step 114688) (i:=0) (j:=4096) (by decide +kernel)
private theorem u114688p4096 : Span (fun k => step 114688 k = true) 4096 8192 :=
  checked (p:=step 114688) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u114688p8192 : Span (fun k => step 114688 k = true) 8192 12288 :=
  checked (p:=step 114688) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u114688p12288 : Span (fun k => step 114688 k = true) 12288 16384 :=
  checked (p:=step 114688) (i:=12288) (j:=16384) (by decide +kernel)
private theorem r114688 : Rows 114688 114689 :=
  big (l:=16384) (by decide +kernel) (by decide +kernel)
    (join (join u114688p0 u114688p4096) (join u114688p8192 u114688p12288))

private theorem r114689 : Rows 114689 115200 := rowSpan (by decide +kernel)

private theorem r115200 : Rows 115200 115548 := rowSpan (by decide +kernel)

private theorem r115548 : Rows 115548 115984 := rowSpan (by decide +kernel)

private theorem r115984 : Rows 115984 116640 := rowSpan (by decide +kernel)

private theorem r116640 : Rows 116640 117065 := rowSpan (by decide +kernel)

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS17 : Rows 109991 117065 :=
  (glue (glue (glue (glue r109991 r110592) (glue r110593 r111104)) (glue (glue r111600 r112016) (glue r112640 r113064))) (glue (glue (glue r113664 r114190) (glue r114688 r114689)) (glue (glue r115200 r115548) (glue r115984 r116640))))

end Q5Bounds.FiniteTable.A17
