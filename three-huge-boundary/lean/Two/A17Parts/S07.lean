import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem r42912 : Rows 42912 43337 := rowSpan (by decide +kernel)

private theorem r43337 : Rows 43337 44030 := rowSpan (by decide +kernel)

private theorem r44030 : Rows 44030 44455 := rowSpan (by decide +kernel)

private theorem r44455 : Rows 44455 45056 := rowSpan (by decide +kernel)

private theorem u45056p0 : Span (fun k => step 45056 k = true) 0 4096 :=
  checked (p:=step 45056) (i:=0) (j:=4096) (by decide +kernel)
private theorem u45056p4096 : Span (fun k => step 45056 k = true) 4096 8192 :=
  checked (p:=step 45056) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u45056p8192 : Span (fun k => step 45056 k = true) 8192 12288 :=
  checked (p:=step 45056) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u45056p12288 : Span (fun k => step 45056 k = true) 12288 16384 :=
  checked (p:=step 45056) (i:=12288) (j:=16384) (by decide +kernel)
private theorem r45056 : Rows 45056 45057 :=
  big (l:=16384) (by decide +kernel) (by decide +kernel)
    (join (join u45056p0 u45056p4096) (join u45056p8192 u45056p12288))

private theorem r45057 : Rows 45057 45568 := rowSpan (by decide +kernel)

private theorem r45568 : Rows 45568 45916 := rowSpan (by decide +kernel)

private theorem r45916 : Rows 45916 46352 := rowSpan (by decide +kernel)

private theorem r46352 : Rows 46352 47008 := rowSpan (by decide +kernel)

private theorem r47008 : Rows 47008 47433 := rowSpan (by decide +kernel)

private theorem r47433 : Rows 47433 48126 := rowSpan (by decide +kernel)

private theorem r48126 : Rows 48126 48551 := rowSpan (by decide +kernel)

private theorem r48551 : Rows 48551 49152 := rowSpan (by decide +kernel)

private theorem u49152p0 : Span (fun k => step 49152 k = true) 0 4096 :=
  checked (p:=step 49152) (i:=0) (j:=4096) (by decide +kernel)
private theorem u49152p4096 : Span (fun k => step 49152 k = true) 4096 8192 :=
  checked (p:=step 49152) (i:=4096) (j:=8192) (by decide +kernel)
private theorem u49152p8192 : Span (fun k => step 49152 k = true) 8192 12288 :=
  checked (p:=step 49152) (i:=8192) (j:=12288) (by decide +kernel)
private theorem u49152p12288 : Span (fun k => step 49152 k = true) 12288 16384 :=
  checked (p:=step 49152) (i:=12288) (j:=16384) (by decide +kernel)
private theorem u49152p16384 : Span (fun k => step 49152 k = true) 16384 20480 :=
  checked (p:=step 49152) (i:=16384) (j:=20480) (by decide +kernel)
private theorem u49152p20480 : Span (fun k => step 49152 k = true) 20480 24576 :=
  checked (p:=step 49152) (i:=20480) (j:=24576) (by decide +kernel)
private theorem u49152p24576 : Span (fun k => step 49152 k = true) 24576 28672 :=
  checked (p:=step 49152) (i:=24576) (j:=28672) (by decide +kernel)
private theorem u49152p28672 : Span (fun k => step 49152 k = true) 28672 32768 :=
  checked (p:=step 49152) (i:=28672) (j:=32768) (by decide +kernel)
private theorem r49152 : Rows 49152 49153 :=
  big (l:=32768) (by decide +kernel) (by decide +kernel)
    (join (join (join u49152p0 u49152p4096) (join u49152p8192 u49152p12288)) (join (join u49152p16384 u49152p20480) (join u49152p24576 u49152p28672)))

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS07 : Rows 42912 49153 :=
  (glue (glue (glue r42912 (glue r43337 r44030)) (glue (glue r44455 r45056) (glue r45057 r45568))) (glue (glue r45916 (glue r46352 r47008)) (glue (glue r47433 r48126) (glue r48551 r49152))))

end Q5Bounds.FiniteTable.A17
