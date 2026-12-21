import CertCases
import CertPrices

set_option autoImplicit false
namespace Q5Bounds.Cert
open Item1IntrinsicQuantified Q5.Lower
theorem first_cost : cost first < 2^64 :=
  price first (by decide +kernel)
theorem thirteen_cost : cost thirteen < 2^64 :=
  price thirteen (by decide +kernel)
theorem word_cost : cost closedWord < 2^64 :=
  price closedWord (by decide +kernel)
#print axioms first_cost
#print axioms thirteen_cost
#print axioms word_cost
end Q5Bounds.Cert