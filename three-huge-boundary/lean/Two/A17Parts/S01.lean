import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem r6144 : Rows 6144 6568 := rowSpan (by decide +kernel)

private theorem r6568 : Rows 6568 7168 := rowSpan (by decide +kernel)

private theorem r7168 : Rows 7168 7592 := rowSpan (by decide +kernel)

private theorem r7592 : Rows 7592 8188 := rowSpan (by decide +kernel)

private theorem r8188 : Rows 8188 8192 := rowSpan (by decide +kernel)

private theorem u8192p0 : Span (fun k => step 8192 k = true) 0 4096 :=
  checked (p:=step 8192) (i:=0) (j:=4096) (by decide +kernel)
private theorem u8192p4096 : Span (fun k => step 8192 k = true) 4096 8192 :=
  checked (p:=step 8192) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u8192p8192 : Span (fun k => step 8192 k = true) 8192 12288 :=
  checked (p:=step 8192) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u8192p12288 : Span (fun k => step 8192 k = true) 12288 16384 :=
  checked (p:=step 8192) (i:=12288) (j:=16384) (by decide +kernel)
private theorem u8192p16384 : Span (fun k => step 8192 k = true) 16384 20480 :=
  checked (p:=step 8192) (i:=16384) (j:=20480) (by decide +kernel)
private theorem u8192p20480 : Span (fun k => step 8192 k = true) 20480 24576 :=
  checked (p:=step 8192) (i:=20480) (j:=24576) (by decide +kernel)
private theorem u8192p24576 : Span (fun k => step 8192 k = true) 24576 28672 :=
  checked (p:=step 8192) (i:=24576) (j:=28672) (by decide +kernel)
private theorem u8192p28672 : Span (fun k => step 8192 k = true) 28672 32768 :=
  checked (p:=step 8192) (i:=28672) (j:=32768) (by decide +kernel)
private theorem r8192 : Rows 8192 8193 :=
  big (l:=32768) (by decide +kernel) (by decide +kernel)
    (join (join (join u8192p0 u8192p4096) (join u8192p8192 u8192p12288)) (join (join u8192p16384 u8192p20480) (join u8192p24576 u8192p28672)))

private theorem r8193 : Rows 8193 8704 := rowSpan (by decide +kernel)

private theorem r8704 : Rows 8704 8960 := rowSpan (by decide +kernel)

private theorem r8960 : Rows 8960 9216 := rowSpan (by decide +kernel)

private theorem r9216 : Rows 9216 9640 := rowSpan (by decide +kernel)

private theorem r9640 : Rows 9640 10240 := rowSpan (by decide +kernel)

private theorem r10240 : Rows 10240 10664 := rowSpan (by decide +kernel)

private theorem r10664 : Rows 10664 11264 := rowSpan (by decide +kernel)

private theorem r11264 : Rows 11264 11688 := rowSpan (by decide +kernel)

private theorem r11688 : Rows 11688 12284 := rowSpan (by decide +kernel)

private theorem r12284 : Rows 12284 12288 := rowSpan (by decide +kernel)

private theorem u12288p0 : Span (fun k => step 12288 k = true) 0 4096 :=
  checked (p:=step 12288) (i:=0) (j:=4096) (by decide +kernel)
private theorem u12288p4096 : Span (fun k => step 12288 k = true) 4096 8192 :=
  checked (p:=step 12288) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u12288p8192 : Span (fun k => step 12288 k = true) 8192 12288 :=
  checked (p:=step 12288) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u12288p12288 : Span (fun k => step 12288 k = true) 12288 16384 :=
  checked (p:=step 12288) (i:=12288) (j:=16384) (by decide +kernel)
private theorem u12288p16384 : Span (fun k => step 12288 k = true) 16384 20480 :=
  checked (p:=step 12288) (i:=16384) (j:=20480) (by decide +kernel)
private theorem u12288p20480 : Span (fun k => step 12288 k = true) 20480 24576 :=
  checked (p:=step 12288) (i:=20480) (j:=24576) (by decide +kernel)
private theorem u12288p24576 : Span (fun k => step 12288 k = true) 24576 28672 :=
  checked (p:=step 12288) (i:=24576) (j:=28672) (by decide +kernel)
private theorem u12288p28672 : Span (fun k => step 12288 k = true) 28672 32768 :=
  checked (p:=step 12288) (i:=28672) (j:=32768) (by decide +kernel)
private theorem r12288 : Rows 12288 12289 :=
  big (l:=32768) (by decide +kernel) (by decide +kernel)
    (join (join (join u12288p0 u12288p4096) (join u12288p8192 u12288p12288)) (join (join u12288p16384 u12288p20480) (join u12288p24576 u12288p28672)))

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS01 : Rows 6144 12289 :=
  (glue (glue (glue (glue r6144 r6568) (glue r7168 r7592)) (glue (glue r8188 r8192) (glue r8193 r8704))) (glue (glue (glue r8960 r9216) (glue r9640 r10240)) (glue (glue r10664 r11264) (glue r11688 (glue r12284 r12288)))))

end Q5Bounds.FiniteTable.A17
