import Two.A17Core
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 120000000
namespace Q5Bounds.FiniteTable.A17

private theorem r124928 : Rows 124928 125352 := rowSpan (by decide +kernel)

private theorem r125352 : Rows 125352 125952 := rowSpan (by decide +kernel)

private theorem r125952 : Rows 125952 126478 := rowSpan (by decide +kernel)

private theorem r126478 : Rows 126478 126991 := rowSpan (by decide +kernel)

private theorem r126991 : Rows 126991 127616 := rowSpan (by decide +kernel)

private theorem r127616 : Rows 127616 128195 := rowSpan (by decide +kernel)

private theorem r128195 : Rows 128195 128834 := rowSpan (by decide +kernel)

private theorem r128834 : Rows 128834 129443 := rowSpan (by decide +kernel)

private theorem r129443 : Rows 129443 130109 := rowSpan (by decide +kernel)

private theorem r130109 : Rows 130109 130910 := rowSpan (by decide +kernel)

private theorem r130910 : Rows 130910 131072 := rowSpan (by decide +kernel)

private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k
theorem partS19 : Rows 124928 131072 :=
  (glue (glue (glue r124928 r125352) (glue r125952 (glue r126478 r126991))) (glue (glue r127616 (glue r128195 r128834)) (glue r129443 (glue r130109 r130910))))

end Q5Bounds.FiniteTable.A17
