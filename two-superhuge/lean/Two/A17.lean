import Two.A17Parts.S00
import Two.A17Parts.S01
import Two.A17Parts.S02
import Two.A17Parts.S03
import Two.A17Parts.S04
import Two.A17Parts.S05
import Two.A17Parts.S06
import Two.A17Parts.S07
import Two.A17Parts.S08
import Two.A17Parts.S09
import Two.A17Parts.S10
import Two.A17Parts.S11
import Two.A17Parts.S12
import Two.A17Parts.S13
import Two.A17Parts.S14
import Two.A17Parts.S15
import Two.A17Parts.S16
import Two.A17Parts.S17
import Two.A17Parts.S18
import Two.A17Parts.S19
namespace Q5Bounds.FiniteTable.A17
private theorem glue {x y z : Nat} (h : Rows x y) (k : Rows y z) : Rows x z := join h k

theorem verified : Rows 1 N :=
  (glue (glue (glue (glue partS00 partS01) (glue partS02 (glue partS03 partS04))) (glue (glue partS05 partS06) (glue partS07 (glue partS08 partS09)))) (glue (glue (glue partS10 partS11) (glue partS12 (glue partS13 partS14))) (glue (glue partS15 partS16) (glue partS17 (glue partS18 partS19)))))

theorem thirteen (T : FiniteTable (2^17)) : T.mul 13 4 = 65536 :=
  (correct T verified 13 (by decide) (by decide) 4).trans cell

#print axioms thirteen
end Q5Bounds.FiniteTable.A17
