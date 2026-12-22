import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem r96256 : Rows 96256 96680 := rowSpan (by decide +kernel)

private theorem r96680 : Rows 96680 97280 := rowSpan (by decide +kernel)

private theorem r97280 : Rows 97280 97806 := rowSpan (by decide +kernel)

private theorem r97806 : Rows 97806 98304 := rowSpan (by decide +kernel)

private theorem u98304p0 : Span (fun k => step 98304 k = true) 0 4096 :=
  checked (p:=step 98304) (i:=0) (j:=4096) (by decide +kernel)
private theorem u98304p4096 : Span (fun k => step 98304 k = true) 4096 8192 :=
  checked (p:=step 98304) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u98304p8192 : Span (fun k => step 98304 k = true) 8192 12288 :=
  checked (p:=step 98304) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u98304p12288 : Span (fun k => step 98304 k = true) 12288 16384 :=
  checked (p:=step 98304) (i:=12288) (j:=16384) (by decide +kernel)
private theorem u98304p16384 : Span (fun k => step 98304 k = true) 16384 20480 :=
  checked (p:=step 98304) (i:=16384) (j:=20480) (by decide +kernel)
private theorem u98304p20480 : Span (fun k => step 98304 k = true) 20480 24576 :=
  checked (p:=step 98304) (i:=20480) (j:=24576) (by decide +kernel)
private theorem u98304p24576 : Span (fun k => step 98304 k = true) 24576 28672 :=
  checked (p:=step 98304) (i:=24576) (j:=28672) (by decide +kernel)
private theorem u98304p28672 : Span (fun k => step 98304 k = true) 28672 32768 :=
  checked (p:=step 98304) (i:=28672) (j:=32768) (by decide +kernel)
private theorem r98304 : Rows 98304 98305 :=
  big (l:=32768) (by decide +kernel) (by decide +kernel)
    (join (join (join u98304p0 u98304p4096) (join u98304p8192 u98304p12288)) (join (join u98304p16384 u98304p20480) (join u98304p24576 u98304p28672)))

private theorem r98305 : Rows 98305 98816 := rowSpan (by decide +kernel)

private theorem r98816 : Rows 98816 99072 := rowSpan (by decide +kernel)

private theorem r99072 : Rows 99072 99328 := rowSpan (by decide +kernel)

private theorem r99328 : Rows 99328 99752 := rowSpan (by decide +kernel)

private theorem r99752 : Rows 99752 100352 := rowSpan (by decide +kernel)

private theorem r100352 : Rows 100352 100776 := rowSpan (by decide +kernel)

private theorem r100776 : Rows 100776 101376 := rowSpan (by decide +kernel)

private theorem r101376 : Rows 101376 101800 := rowSpan (by decide +kernel)

private theorem r101800 : Rows 101800 102396 := rowSpan (by decide +kernel)

private theorem r102396 : Rows 102396 102400 := rowSpan (by decide +kernel)

private theorem u102400p0 : Span (fun k => step 102400 k = true) 0 4096 :=
  checked (p:=step 102400) (i:=0) (j:=4096) (by decide +kernel)
private theorem u102400p4096 : Span (fun k => step 102400 k = true) 4096 8192 :=
  checked (p:=step 102400) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u102400p8192 : Span (fun k => step 102400 k = true) 8192 12288 :=
  checked (p:=step 102400) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u102400p12288 : Span (fun k => step 102400 k = true) 12288 16384 :=
  checked (p:=step 102400) (i:=12288) (j:=16384) (by decide +kernel)
private theorem r102400 : Rows 102400 102401 :=
  big (l:=16384) (by decide +kernel) (by decide +kernel)
    (join (join u102400p0 u102400p4096) (join u102400p8192 u102400p12288))

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS15 : Rows 96256 102401 :=
  (glue (glue (glue (glue r96256 r96680) (glue r97280 r97806)) (glue (glue r98304 r98305) (glue r98816 r99072))) (glue (glue (glue r99328 r99752) (glue r100352 r100776)) (glue (glue r101376 r101800) (glue r102396 r102400))))

end Q5Bounds.FiniteTable.A17
