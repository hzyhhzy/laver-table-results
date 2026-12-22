import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem r31049 : Rows 31049 31742 := rowSpan (by decide +kernel)

private theorem r31742 : Rows 31742 32167 := rowSpan (by decide +kernel)

private theorem r32167 : Rows 32167 32768 := rowSpan (by decide +kernel)

private theorem u32768p0 : Span (fun k => step 32768 k = true) 0 4096 :=
  checked (p:=step 32768) (i:=0) (j:=4096) (by decide +kernel)
private theorem u32768p4096 : Span (fun k => step 32768 k = true) 4096 8192 :=
  checked (p:=step 32768) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u32768p8192 : Span (fun k => step 32768 k = true) 8192 12288 :=
  checked (p:=step 32768) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u32768p12288 : Span (fun k => step 32768 k = true) 12288 16384 :=
  checked (p:=step 32768) (i:=12288) (j:=16384) (by decide +kernel)
private theorem u32768p16384 : Span (fun k => step 32768 k = true) 16384 20480 :=
  checked (p:=step 32768) (i:=16384) (j:=20480) (by decide +kernel)
private theorem u32768p20480 : Span (fun k => step 32768 k = true) 20480 24576 :=
  checked (p:=step 32768) (i:=20480) (j:=24576) (by decide +kernel)
private theorem u32768p24576 : Span (fun k => step 32768 k = true) 24576 28672 :=
  checked (p:=step 32768) (i:=24576) (j:=28672) (by decide +kernel)
private theorem u32768p28672 : Span (fun k => step 32768 k = true) 28672 32768 :=
  checked (p:=step 32768) (i:=28672) (j:=32768) (by decide +kernel)
private theorem u32768p32768 : Span (fun k => step 32768 k = true) 32768 36864 :=
  checked (p:=step 32768) (i:=32768) (j:=36864) (by decide +kernel)
private theorem u32768p36864 : Span (fun k => step 32768 k = true) 36864 40960 :=
  checked (p:=step 32768) (i:=36864) (j:=40960) (by decide +kernel)
private theorem u32768p40960 : Span (fun k => step 32768 k = true) 40960 45056 :=
  checked (p:=step 32768) (i:=40960) (j:=45056) (by decide +kernel)
private theorem u32768p45056 : Span (fun k => step 32768 k = true) 45056 49152 :=
  checked (p:=step 32768) (i:=45056) (j:=49152) (by decide +kernel)
private theorem u32768p49152 : Span (fun k => step 32768 k = true) 49152 53248 :=
  checked (p:=step 32768) (i:=49152) (j:=53248) (by decide +kernel)
private theorem u32768p53248 : Span (fun k => step 32768 k = true) 53248 57344 :=
  checked (p:=step 32768) (i:=53248) (j:=57344) (by decide +kernel)
private theorem u32768p57344 : Span (fun k => step 32768 k = true) 57344 61440 :=
  checked (p:=step 32768) (i:=57344) (j:=61440) (by decide +kernel)
private theorem u32768p61440 : Span (fun k => step 32768 k = true) 61440 65536 :=
  checked (p:=step 32768) (i:=61440) (j:=65536) (by decide +kernel)
private theorem r32768 : Rows 32768 32769 :=
  big (l:=65536) (by decide +kernel) (by decide +kernel)
    (join (join (join (join u32768p0 u32768p4096) (join u32768p8192 u32768p12288)) (join (join u32768p16384 u32768p20480) (join u32768p24576 u32768p28672))) (join (join (join u32768p32768 u32768p36864) (join u32768p40960 u32768p45056)) (join (join u32768p49152 u32768p53248) (join u32768p57344 u32768p61440))))

private theorem r32769 : Rows 32769 33280 := rowSpan (by decide +kernel)

private theorem r33280 : Rows 33280 33536 := rowSpan (by decide +kernel)

private theorem r33536 : Rows 33536 33792 := rowSpan (by decide +kernel)

private theorem r33792 : Rows 33792 34216 := rowSpan (by decide +kernel)

private theorem r34216 : Rows 34216 34816 := rowSpan (by decide +kernel)

private theorem r34816 : Rows 34816 35240 := rowSpan (by decide +kernel)

private theorem r35240 : Rows 35240 35840 := rowSpan (by decide +kernel)

private theorem r35840 : Rows 35840 36264 := rowSpan (by decide +kernel)

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS05 : Rows 31049 36264 :=
  (glue (glue (glue r31049 (glue r31742 r32167)) (glue r32768 (glue r32769 r33280))) (glue (glue r33536 (glue r33792 r34216)) (glue r34816 (glue r35240 r35840))))

end Q5Bounds.FiniteTable.A17
