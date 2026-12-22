import CertCases
import CertPrices

set_option autoImplicit false
namespace Q5Bounds.Cert
open Item1IntrinsicQuantified Q5.Lower
theorem seventeen_cost : cost seventeen < 2^64 :=
  price seventeen (by decide +kernel)
theorem word_cost : cost closedWord < 2^64 :=
  price closedWord (by decide +kernel)
#print axioms seventeen_cost
#print axioms word_cost
end Q5Bounds.Cert
