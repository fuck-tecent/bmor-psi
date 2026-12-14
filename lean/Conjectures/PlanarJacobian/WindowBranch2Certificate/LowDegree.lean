import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring.RingNF

namespace W2Wronskian
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

private theorem coeff_mul_low (P Q : K[X]) (n : ℕ) (lo : ∀ j < n, Q.coeff j=0) :
    (P*Q).coeff n = P.coeff 0*Q.coeff n := by
  rw [coeff_mul,Finset.sum_eq_single_of_mem (0,n) (by simp [Finset.mem_antidiagonal])]
  rintro ⟨i,j⟩ hj hne
  have hsum : i+j=n := Finset.mem_antidiagonal.mp hj
  have hlt : j<n := by
    apply Nat.lt_of_not_ge
    intro h
    have hi : i=0 := by omega
    have he : j=n := by omega
    exact hne (Prod.ext hi he)
  simp [lo j hlt]

private theorem coeff_step (A E : K[X]) (l n : ℕ) (a0 : A.coeff 0=0) (a1 : A.coeff 1=1)
    (lo : ∀j<n+1, E.coeff j=0) :
    (2*A*E.derivative-C (l:K)*A.derivative*E).coeff (n+1) =
      ((2:K)*(n+1)-l)*E.coeff (n+1) := by
  obtain ⟨F,hF⟩ := X_dvd_iff.mpr a0
  have ff : F.coeff 0 = 1 := by
    rw [hF] at a1
    exact (coeff_X_mul F 0).symm.trans a1
  have al : A.derivative.coeff 0=1 := by simpa [coeff_derivative] using a1
  have fl : ∀j<n, E.derivative.coeff j=0 := by
    intro j hj
    simp [coeff_derivative,lo (j+1) (by omega)]
  have c1 : (A*E.derivative).coeff (n+1) = E.coeff (n+1)*(n+1) := by
    rw [hF,mul_assoc,coeff_X_mul,coeff_mul_low F E.derivative n fl,ff,one_mul,coeff_derivative]
  have c2 := coeff_mul_low A.derivative E (n+1) lo
  rw [al,one_mul] at c2
  rw [show 2*A*E.derivative = 2*(A*E.derivative) by ring, two_mul,
      show C (l:K)*A.derivative*E = C (l:K)*(A.derivative*E) by ring,
      coeff_sub,coeff_add,coeff_C_mul,c1,c2]
  ring

private theorem small_from_coeff (A E : K[X]) (l N : ℕ)
    (a0 : A.coeff 0=0) (a1 : A.coeff 1=1) (ed : E.natDegree≤N) (e0 : E.coeff 0=0)
    (hnz : ∀n, 1≤n → 2*n≠l)
    (h : ∀n, 1≤n → n≤N →
      (2*A*E.derivative-C (l:K)*A.derivative*E).coeff n=0) : E=0 := by
  ext n
  rw [coeff_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · exact e0
    by_cases hn : n+1≤N
    · have hs := coeff_step A E l n a0 a1 (fun j hj => ih j hj)
      have hz := h (n+1) (by omega) hn
      rw [hs] at hz
      have hnon : (2:K)*(n+1) - l ≠ 0 := by
        intro ht
        have hq : (2:K)*((n+1:ℕ):K) = (l:K) := by simpa only [Nat.cast_add,Nat.cast_one] using sub_eq_zero.mp ht
        have heq : 2*(n+1)=l := by exact_mod_cast hq
        exact hnz (n+1) (by omega) heq
      exact (mul_eq_zero.mp hz).resolve_left hnon
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem layer1 (A E : K[X]) (a0 : A.coeff 0=0) (a1 : A.coeff 1=1)
    (ed : E.natDegree≤12) (e0 : E.coeff 0=0)
    (h : ∀i, 1≤i → i≤12 → (2*A*E.derivative).coeff i=0) : E=0 :=
  small_from_coeff A E 0 12 a0 a1 ed e0 (by intro i hi; omega)
    (by simpa only [Nat.cast_zero,map_zero,zero_mul,sub_zero] using h)

/-- Highest Q is uniquely recovered from highest P using the odd indicial coefficient. -/
theorem layer4 (A E : K[X]) (a0 : A.coeff 0=0) (a1 : A.coeff 1=1)
    (ed : E.natDegree≤12) (e0 : E.coeff 0=0)
    (h : ∀i, 1≤i → i≤12 →
       (2*A*E.derivative-3*A.derivative*E).coeff i=0) : E=0 :=
  small_from_coeff A E 3 12 a0 a1 ed e0 (by intro i hi; omega)
    (by simpa only [Nat.cast_ofNat,C_ofNat] using h)

end W2Wronskian

