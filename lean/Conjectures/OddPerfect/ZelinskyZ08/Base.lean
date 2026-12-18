import Mathlib
open scoped Classical
namespace Zed08

noncomputable def sig (n : ℕ) := ∑ d ∈ n.divisors, d
def Prim (n : ℕ) : Prop := 2*n ≤ sig n ∧ ∀ d ∈ n.properDivisors, sig d < 2*d
noncomputable def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p
noncomputable def powP (n p : ℕ) := p^(n.factorization p+1)
def a : ℕ := 3^7*7^4*13^3*19^2
def b : ℕ := 3^31*5^21*17^12*257^6*117163^2*148727^2
def good (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, rad n < powP n p
def Listed (R : ℕ) : Prop := R ∈ ({195, 64005, 5187, 1141967133868035,
    18446744047939747845, 6992962170388485, 202317618492499837497376768005,
    482093278843953165107205, 3658018932844533311864835} : Finset ℕ)
end Zed08
