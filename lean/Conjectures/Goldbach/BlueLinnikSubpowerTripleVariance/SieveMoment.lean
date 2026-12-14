import Mathlib
import Conjectures.Goldbach.BinaryShiftOrderTail

/- ShiftDispDefs -/
section

/-! #2753, `selberg.md` §4, equation (5), `k = 2`: shared definitions and the
interface statements of the pieces of the fourth-moment bound
`∑_{1 ≤ n ≤ N} |B(n)|^4 ≪ N (log N)^3`.
`B(n) = ∑_{q ≤ R} μ(q) c_q(n) u(log q / log R) / φ(q)` with the integer Ramanujan sum
`c_q(n) = ∑_{d ∣ (q,n)} μ(q/d) d`. -/

namespace GBLin.ShiftDisp
open scoped ContDiff
open Finset

/-- Integer Ramanujan sum `c_q(n) = ∑_{d ∣ gcd(q,n)} μ(q/d) d`. -/
def ramSum (q n : ℕ) : ℤ :=
  ∑ d ∈ (Nat.gcd q n).divisors, (ArithmeticFunction.moebius (q / d) : ℤ) * (d : ℤ)

/-- `B(n) = ∑_{1 ≤ q ≤ R} μ(q) c_q(n) u(log q / log R) / φ(q)`. -/
noncomputable def Bsum (u : ℝ → ℝ) (R n : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 R, (ArithmeticFunction.moebius q : ℝ) * (ramSum q n : ℝ) *
    u (Real.log q / Real.log R) / (Nat.totient q : ℝ)

/-- Local factor: `μ(q) c_q(n) / φ(q) = ∏_{p ∣ q} aloc p n` for squarefree `q`. -/
noncomputable def aloc (p n : ℕ) : ℝ := if p ∣ n then -1 else 1 / ((p : ℝ) - 1)

/-- `e(x) = exp(2π i x)`. -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

/-- Damped local weight `min(2, A log p / L)`. -/
noncomputable def mw (A L : ℝ) (p : ℕ) : ℝ := min 2 (A * Real.log p / L)

/-- (A) Ramanujan-sum factorisation for squarefree `q`. -/
def PieceA : Prop :=
  ∀ q n : ℕ, 1 ≤ n → Squarefree q →
    (ArithmeticFunction.moebius q : ℝ) * (ramSum q n : ℝ) / (Nat.totient q : ℝ) =
      ∏ p ∈ q.primeFactors, aloc p n

/-- (B) Reindex squarefree `q ≤ R` by sets of primes `≤ R`, using `u = 0` on `[1, ∞)`. -/
def PieceB : Prop :=
  ∀ R : ℕ, 2 ≤ R → ∀ u : ℝ → ℝ, (∀ x : ℝ, 1 ≤ x → u x = 0) → ∀ g : Finset ℕ → ℝ,
    ∑ q ∈ Icc 1 R, (if Squarefree q then g q.primeFactors * u (Real.log q / Real.log R) else 0) =
      ∑ T ∈ (Nat.primesLE R).powerset, g T * u ((∑ p ∈ T, Real.log p) / Real.log R)

/-- (C) Fourier representation of a smooth compactly supported `u` by a rapidly
decaying density. -/
def PieceC : Prop :=
  ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
    ∃ ψ : ℝ → ℂ, Continuous ψ ∧
      (∀ k : ℕ, MeasureTheory.Integrable (fun v : ℝ => ‖ψ v‖ * (1 + |v|) ^ k)) ∧
      ∀ x : ℝ, ((u x : ℝ) : ℂ) = ∫ v : ℝ, ψ v * ee (v * x)

/-- (D) Expansion of the subset sum as a Fourier integral of an Euler product. -/
def PieceD : Prop :=
  ∀ (u : ℝ → ℝ) (ψ : ℝ → ℂ), MeasureTheory.Integrable ψ →
    (∀ x : ℝ, ((u x : ℝ) : ℂ) = ∫ v : ℝ, ψ v * ee (v * x)) →
    ∀ (P : Finset ℕ) (L : ℝ) (a : ℕ → ℝ),
      (((∑ T ∈ P.powerset, (∏ p ∈ T, a p) * u ((∑ p ∈ T, Real.log p) / L) : ℝ)) : ℂ) =
        ∫ v : ℝ, ψ v * ∏ p ∈ P, (1 + (a p : ℂ) * ee (v * (Real.log p / L)))

/-- (E) Pointwise bound of the Euler product. -/
def PieceE : Prop :=
  ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → ∀ (n : ℕ) (v L : ℝ), 0 < L →
    ‖∏ p ∈ P, (1 + (aloc p n : ℂ) * ee (v * (Real.log p / L)))‖ ≤
      (∏ p ∈ P, ((p : ℝ) / ((p : ℝ) - 1))) *
        ∏ p ∈ P.filter (fun p => p ∣ n), mw (2 * Real.pi * |v|) L p

/-- (F) Hölder for the fourth power against a finite positive density. -/
def PieceF : Prop :=
  ∀ w g : ℝ → ℝ, (∀ v, 0 ≤ w v) → (∀ v, 0 ≤ g v) → MeasureTheory.Integrable w →
    Continuous g → (∃ M : ℝ, ∀ v, g v ≤ M) →
      (∫ v, w v * g v) ^ 4 ≤ (∫ v, w v) ^ 3 * ∫ v, w v * g v ^ 4

/-- (G1) Logarithmic trick: mean of a prime-supported multiplicative weight. -/
def PieceG1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ → ℝ, (∀ p, 0 ≤ h p) → (∀ p, h p ≤ 16) → ∀ N : ℕ, 2 ≤ N →
    ∑ n ∈ Icc 1 N, ∏ p ∈ n.primeFactors, h p ≤
      C * N / Real.log N * ∑ m ∈ Icc 1 N, (∏ p ∈ m.primeFactors, h p) / m

/-- (G2) Euler-product upper bound for the logarithmic mean. -/
def PieceG2 : Prop :=
  ∀ h : ℕ → ℝ, (∀ p, 0 ≤ h p) → ∀ N : ℕ,
    ∑ m ∈ Icc 1 N, (∏ p ∈ m.primeFactors, h p) / m ≤
      ∏ p ∈ Nat.primesLE N, (1 + h p / ((p : ℝ) - 1))

/-- (G3a) Mertens product over `R < p ≤ N`. -/
def PieceG3a : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R N : ℕ, 2 ≤ R → R ≤ N →
    ∏ p ∈ (Nat.primesLE N).filter (fun p => R < p), ((p : ℝ) / ((p : ℝ) - 1)) ≤
      C * Real.log N / Real.log R

/-- (G3b) Damped Euler product, polynomial in the frequency. -/
def PieceG3b : Prop :=
  ∃ C : ℝ, ∃ K : ℕ, 0 < C ∧ ∀ R : ℕ, 2 ≤ R → ∀ A : ℝ, 0 ≤ A →
    ∏ p ∈ Nat.primesLE R, (1 + (mw A (Real.log R) p) ^ 4 / ((p : ℝ) - 1)) ≤ C * (1 + A) ^ K

/-- (H) Mertens' product `∏_{p ≤ R} p/(p-1) ≪ log R`. -/
def PieceH : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 2 ≤ R →
    ∏ p ∈ Nat.primesLE R, ((p : ℝ) / ((p : ℝ) - 1)) ≤ C * Real.log R

/-- (G) Multiplicative mean of the damped weight (assembled from G1, G2, G3a, G3b). -/
def PieceG : Prop :=
  ∃ C : ℝ, ∃ K : ℕ, 0 < C ∧ ∀ R N : ℕ, 2 ≤ R → R ≤ N → ∀ A : ℝ, 0 ≤ A →
    ∑ n ∈ Icc 1 N, ∏ p ∈ (Nat.primesLE R).filter (fun p => p ∣ n), (mw A (Real.log R) p) ^ 4 ≤
      C * N / Real.log R * (1 + A) ^ K

/-- Target: `∑_{1 ≤ n ≤ N} |B(n)|^4 ≪ N (log N)^3`, uniformly in `2 ≤ R ≤ N`. -/
def FourthMoment : Prop :=
  ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u → (∀ x : ℝ, 1 ≤ x → u x = 0) →
    ∃ C : ℝ, ∀ N R : ℕ, 2 ≤ R → R ≤ N →
      ∑ n ∈ Icc 1 N, |Bsum u R n| ^ 4 ≤ C * N * Real.log N ^ 3

end GBLin.ShiftDisp

end

/- ShiftDispRam -/
section

/-! #2753, `selberg.md` §4, piece (A): Ramanujan-sum factorisation.
For squarefree `q` and `n ≥ 1`,
`μ(q) c_q(n) / φ(q) = ∏_{p ∣ q} aloc p n`, where `aloc p n = -1` if `p ∣ n` and
`1 / (p - 1)` otherwise.

Route: `μ(q/d) = μ(q) μ(d)` for `d ∣ q` (coprime split, `μ(d)^2 = 1`), so
`μ(q) c_q(n) = ∑_{d ∣ (q,n)} μ(d) d = ∏_{p ∣ (q,n)} (1 - p)`
(Mathlib `ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub`), and
`φ(q) = ∏_{p ∣ q} (p - 1)` for squarefree `q` (Mathlib `Nat.totient_mul_prod_primeFactors`). -/

namespace GBLin.ShiftDisp
open Finset

/-- For `d ∣ q` with `q` squarefree, `μ q * μ (q / d) = μ d`. -/
theorem shiftDispRam_moebius_mul_div {q d : ℕ} (hq : Squarefree q) (hd : d ∣ q) :
    ArithmeticFunction.moebius q * ArithmeticFunction.moebius (q / d) =
      ArithmeticFunction.moebius d := by
  obtain ⟨e, rfl⟩ := hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hq
  rw [Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hd0)]
  have hcop : Nat.Coprime d e := Nat.coprime_of_squarefree_mul hq
  have he : Squarefree e := Squarefree.of_mul_right hq
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, mul_assoc,
    ← pow_two, ArithmeticFunction.moebius_sq_eq_one_of_squarefree he, mul_one]

/-- `μ(q) c_q(n) = ∑_{d ∣ (q,n)} μ(d) d` for squarefree `q`. -/
theorem shiftDispRam_moebius_mul_ramSum {q : ℕ} (hq : Squarefree q) (n : ℕ) :
    (ArithmeticFunction.moebius q : ℝ) * (ramSum q n : ℝ) =
      ∑ d ∈ (Nat.gcd q n).divisors, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) := by
  unfold ramSum
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdq : d ∣ q := (Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_left q n)
  have key := shiftDispRam_moebius_mul_div hq hdq
  rw [Int.cast_mul, Int.cast_natCast, ← mul_assoc, ← Int.cast_mul, key]

/-- `∑_{d ∣ g} μ(d) d = ∏_{p ∣ g} (1 - p)` for `g ≠ 0`. -/
theorem shiftDispRam_sum_moebius_mul_self {g : ℕ} (hg : g ≠ 0) :
    ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) =
      ∏ p ∈ g.primeFactors, (1 - (p : ℝ)) := by
  have h := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub
    ((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)
    (ArithmeticFunction.isMultiplicative_id.natCast) hg
  simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.id_apply] at h
  exact h.symm

/-- The prime factors of `gcd q n` are the prime factors of `q` dividing `n`. -/
theorem shiftDispRam_primeFactors_gcd {q n : ℕ} (hq : q ≠ 0) (hn : n ≠ 0) :
    (Nat.gcd q n).primeFactors = q.primeFactors.filter (fun p => p ∣ n) := by
  rw [Nat.primeFactors_gcd hq hn]
  ext p
  simp only [Finset.mem_inter, Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.2.1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h1.1, h2, hn⟩

/-- `φ(q) = ∏_{p ∣ q} (p - 1)` for squarefree `q`. -/
theorem shiftDispRam_totient_of_squarefree {q : ℕ} (hq : Squarefree q) :
    (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
  have h := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hq] at h
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  have h' : Nat.totient q = ∏ p ∈ q.primeFactors, (p - 1) :=
    Nat.eq_of_mul_eq_mul_right hq0 (h.trans (mul_comm _ _))
  rw [h', Nat.cast_prod]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
  rw [Nat.cast_sub hp1, Nat.cast_one]

/-- Piece (A): `μ(q) c_q(n) / φ(q) = ∏_{p ∣ q} aloc p n` for squarefree `q`, `n ≥ 1`. -/
theorem pieceA : PieceA := by
  intro q n hn hq
  have hq0 : q ≠ 0 := hq.ne_zero
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hg0 : Nat.gcd q n ≠ 0 := Nat.gcd_ne_zero_left hq0
  have h1 : (ArithmeticFunction.moebius q : ℝ) * (ramSum q n : ℝ) =
      ∏ p ∈ q.primeFactors, (if p ∣ n then (1 - (p : ℝ)) else 1) := by
    rw [shiftDispRam_moebius_mul_ramSum hq, shiftDispRam_sum_moebius_mul_self hg0,
      shiftDispRam_primeFactors_gcd hq0 hn0, Finset.prod_filter]
  rw [h1, shiftDispRam_totient_of_squarefree hq, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hpne : (p : ℝ) - 1 ≠ 0 := by
    intro h
    linarith
  unfold aloc
  split_ifs with hdvd
  · rw [show (1 - (p : ℝ)) = -((p : ℝ) - 1) by ring, neg_div, div_self hpne]
  · rfl

end GBLin.ShiftDisp

end

/- ShiftDispReindex -/
section

/-! #2753, `selberg.md` §4, piece (B): reindex the squarefree `q ≤ R` by the sets of
primes `≤ R`. The map `q ↦ q.primeFactors` has inverse `T ↦ ∏ p ∈ T, p`; a set `T` with
`∏ p ∈ T, p > R` contributes nothing, because then `(∑ p ∈ T, log p) / log R > 1` and
`u = 0` on `[1, ∞)`. -/

namespace GBLin.ShiftDisp
open Finset

/-- The product of a finite set of primes is squarefree. -/
lemma shiftDispReindex_squarefree_prod {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) := by
  have h := Nat.squarefree_prod_primeFactors (∏ p ∈ T, p)
  rwa [Nat.primeFactors_prod hT] at h

/-- `log (∏ p ∈ T, p) = ∑ p ∈ T, log p` for a finite set of primes `T`. -/
lemma shiftDispReindex_log_prod {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    Real.log ((∏ p ∈ T, p : ℕ) : ℝ) = ∑ p ∈ T, Real.log (p : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (hT p hp).ne_zero

/-- (B) Reindex squarefree `q ≤ R` by sets of primes `≤ R`, using `u = 0` on `[1, ∞)`. -/
theorem pieceB : PieceB := by
  intro R hR u hu g
  have hR1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 1 < R)
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos hR1
  have hvan : ∀ T ∈ (Nat.primesLE R).powerset,
      g T * u ((∑ p ∈ T, Real.log (p : ℝ)) / Real.log R) ≠ 0 → ∏ p ∈ T, p ≤ R := by
    intro T hT hne
    by_contra hgt
    rw [not_le] at hgt
    apply hne
    have hTp : ∀ p ∈ T, p.Prime := fun p hp =>
      Nat.prime_of_mem_primesLE (Finset.mem_powerset.mp hT hp)
    have hlt : Real.log (R : ℝ) < ∑ p ∈ T, Real.log (p : ℝ) := by
      rw [← shiftDispReindex_log_prod hTp]
      exact Real.log_lt_log (by linarith) (by exact_mod_cast hgt)
    rw [hu _ ((one_le_div₀ hlogR).mpr hlt.le), mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_filter_of_ne hvan]
  apply Finset.sum_nbij' (fun q => q.primeFactors) (fun T => ∏ p ∈ T, p)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨-, hqR⟩, hsq⟩ := hq
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun p hp => ?_, ?_⟩
    · exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hqR,
        Nat.prime_of_mem_primeFactors hp⟩
    · rw [Nat.prod_primeFactors_of_squarefree hsq]
      exact hqR
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    obtain ⟨hTsub, hTR⟩ := hT
    have hTp : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hTsub hp)
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun p hp => (hTp p hp).ne_zero), hTR⟩,
      shiftDispReindex_squarefree_prod hTp⟩
  · intro q hq
    simp only [Finset.mem_filter] at hq
    exact Nat.prod_primeFactors_of_squarefree hq.2
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primesLE (hT.1 hp)
  · intro q hq
    simp only [Finset.mem_filter] at hq
    have hlog : Real.log (q : ℝ) = ∑ p ∈ q.primeFactors, Real.log (p : ℝ) := by
      rw [← shiftDispReindex_log_prod fun p hp => Nat.prime_of_mem_primeFactors hp,
        Nat.prod_primeFactors_of_squarefree hq.2]
    simp only [hlog]

end GBLin.ShiftDisp

end

/- ShiftDispFourier -/
section

/-! #2753, `selberg.md` §4, piece (C): a smooth compactly supported `u : ℝ → ℝ` is the
inverse Fourier transform of a Schwartz density `ψ = 𝓕 u`:
`u x = ∫ ψ(v) e(v x) dv`, with `∫ |ψ(v)| (1 + |v|)^k dv < ∞` for every `k`.
Uses Mathlib's `HasCompactSupport.toSchwartzMap`, the Fourier transform on Schwartz space,
and the inversion theorem `Continuous.fourierInv_fourier_eq`. -/

namespace GBLin.ShiftDisp

open MeasureTheory
open scoped FourierTransform ContDiff SchwartzMap

/-- `(1 + |v|)^k ≤ 2^k (1 + |v|^k)`. -/
lemma one_add_abs_pow_le (v : ℝ) (k : ℕ) :
    (1 + |v|) ^ k ≤ 2 ^ k * (1 + |v| ^ k) := by
  have hv := abs_nonneg v
  rcases le_total |v| 1 with h | h
  · calc (1 + |v|) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ ≤ 2 ^ k * (1 + |v| ^ k) := by
        have : (0 : ℝ) ≤ |v| ^ k := pow_nonneg hv k
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  · calc (1 + |v|) ^ k ≤ (2 * |v|) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = 2 ^ k * |v| ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (1 + |v| ^ k) := by
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]

theorem pieceC : PieceC := by
  intro u hu hsupp
  have hfs : ContDiff ℝ ∞ (fun x : ℝ => ((u x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hu
  have hfc : HasCompactSupport (fun x : ℝ => ((u x : ℝ) : ℂ)) :=
    hsupp.comp_left Complex.ofReal_zero
  let F : 𝓢(ℝ, ℂ) := hfc.toSchwartzMap hfs
  let Ψ : 𝓢(ℝ, ℂ) := 𝓕 F
  refine ⟨Ψ, Ψ.continuous, ?_, ?_⟩
  · intro k
    have h0 := Ψ.integrable_pow_mul volume 0
    have hk := Ψ.integrable_pow_mul volume k
    refine ((h0.add hk).const_mul (2 ^ k)).mono' ?_ ?_
    · exact (Ψ.continuous.norm.mul
        ((continuous_const.add continuous_abs).pow k)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun v => ?_)
      have h1 := one_add_abs_pow_le v k
      have h2 : 0 ≤ ‖Ψ v‖ := norm_nonneg _
      have h3 : 0 ≤ (1 + |v|) ^ k := pow_nonneg (by positivity) k
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h2 h3)]
      simp only [Real.norm_eq_abs, pow_zero, one_mul, Pi.add_apply]
      nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  · intro x
    have hinv : 𝓕⁻ (𝓕 (F : ℝ → ℂ)) = (F : ℝ → ℂ) :=
      F.continuous.fourierInv_fourier_eq F.integrable
        (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 F).integrable)
    have hx := congrFun hinv x
    rw [Real.fourierInv_eq'] at hx
    have hF : (F : ℝ → ℂ) x = ((u x : ℝ) : ℂ) := rfl
    rw [hF] at hx
    rw [← hx]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
    show Complex.exp (↑(2 * Real.pi * inner ℝ v x) * Complex.I) • (𝓕 (F : ℝ → ℂ)) v =
      Ψ v * ee (v * x)
    rw [smul_eq_mul, mul_comm, ← SchwartzMap.fourier_coe]
    congr 1
    simp only [ee, RCLike.inner_apply, conj_trivial]
    congr 1
    push_cast
    ring

end GBLin.ShiftDisp

end

/- ShiftDispHolder -/
section

/-! #2753, `selberg.md` §4, piece (F): the fourth-power Hölder inequality
`(∫ w g)^4 ≤ (∫ w)^3 ∫ w g^4` for a nonnegative integrable density `w` and a nonnegative
bounded continuous `g`.  The proof integrates the tangent-line bound
`4 A^3 (W g) - 3 A^4 ≤ (W g)^4`, i.e. `(x - A)^2 ((x + A)^2 + 2 A^2) ≥ 0` with `x = W g`,
against `w`, where `W = ∫ w` and `A = ∫ w g`. -/

namespace GBLin.ShiftDisp

open MeasureTheory

theorem pieceF : PieceF := by
  intro w g hw hg hwi hgc hMex
  obtain ⟨M, hM⟩ := hMex
  have hgb : ∀ v, ‖g v‖ ≤ M := fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg v)]; exact hM v
  have hg4b : ∀ v, ‖g v ^ 4‖ ≤ M ^ 4 := fun v => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hgb v) 4
  have hI1 : Integrable (fun v => w v * g v) :=
    hwi.mul_bdd hgc.aestronglyMeasurable (Filter.Eventually.of_forall hgb)
  have hI4 : Integrable (fun v => w v * g v ^ 4) :=
    hwi.mul_bdd (hgc.pow 4).aestronglyMeasurable (Filter.Eventually.of_forall hg4b)
  obtain ⟨W, hWd⟩ : ∃ W : ℝ, W = ∫ v, w v := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A : ℝ, A = ∫ v, w v * g v := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = ∫ v, w v * g v ^ 4 := ⟨_, rfl⟩
  rw [← hWd, ← hAd, ← hBd]
  have hW0 : 0 ≤ W := hWd ▸ integral_nonneg hw
  have hA0 : 0 ≤ A := hAd ▸ integral_nonneg (fun v => mul_nonneg (hw v) (hg v))
  have hAM : A ≤ M * W := by
    have h1 : ∫ v, w v * g v ≤ ∫ v, M * w v :=
      integral_mono hI1 (hwi.const_mul M) (fun v => by
        have h2 := mul_le_mul_of_nonneg_left (hM v) (hw v)
        show w v * g v ≤ M * w v
        linarith [mul_comm (w v) M])
    rw [integral_const_mul] at h1
    rw [hAd, hWd]
    exact h1
  have hkey : W * A ^ 4 ≤ W ^ 4 * B := by
    have h1 : ∫ v, ((4 * A ^ 3 * W) * (w v * g v) - (3 * A ^ 4) * w v) ≤
        ∫ v, W ^ 4 * (w v * g v ^ 4) := by
      refine integral_mono ((hI1.const_mul _).sub (hwi.const_mul _)) (hI4.const_mul _) ?_
      intro v
      have h := mul_nonneg (hw v) (mul_nonneg (sq_nonneg (W * g v - A))
        (add_nonneg (sq_nonneg (W * g v + A))
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg A))))
      show (4 * A ^ 3 * W) * (w v * g v) - (3 * A ^ 4) * w v ≤ W ^ 4 * (w v * g v ^ 4)
      nlinarith [h]
    rw [integral_sub (hI1.const_mul _) (hwi.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, ← hWd, ← hAd, ← hBd] at h1
    nlinarith [h1]
  rcases hW0.lt_or_eq with hWpos | hW
  · have h3 : W * A ^ 4 ≤ W * (W ^ 3 * B) := by
      calc W * A ^ 4 ≤ W ^ 4 * B := hkey
        _ = W * (W ^ 3 * B) := by ring
    exact le_of_mul_le_mul_left h3 hWpos
  · subst hW
    have hA : A = 0 := le_antisymm (by simpa using hAM) hA0
    subst hA
    simp

end GBLin.ShiftDisp

end

/- ShiftDispExpand -/
section

/-! #2753, `selberg.md` §4, piece (D): expansion of the subset sum as a Fourier integral
of an Euler product,

`∑_{T ⊆ P} (∏_{p ∈ T} a p) u((∑_{p ∈ T} log p)/L) = ∫ ψ(v) ∏_{p ∈ P} (1 + a p e(v log p / L)) dv`,

given `u(x) = ∫ ψ(v) e(v x) dv` with `ψ` integrable. Expand the product over subsets,
use `∏_{p ∈ T} e(v log p / L) = e(v (∑_{p ∈ T} log p) / L)` and exchange the finite sum
with the integral. Original proof (no upstream source adapted). -/

namespace GBLin.ShiftDisp
open Finset

private lemma expand_ee_eq (x : ℝ) :
    ee x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
  unfold ee
  congr 1
  push_cast
  ring

private lemma expand_norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  rw [expand_ee_eq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma expand_continuous_ee : Continuous ee := by
  unfold ee
  fun_prop

private lemma expand_ee_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  unfold ee
  rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]

/-- (D) Expansion of the subset sum as a Fourier integral of an Euler product. -/
theorem pieceD : PieceD := by
  intro u ψ hψ hu P L a
  have hpt : ∀ v : ℝ, ψ v * ∏ p ∈ P, (1 + (a p : ℂ) * ee (v * (Real.log p / L))) =
      ∑ T ∈ P.powerset, (∏ p ∈ T, (a p : ℂ)) *
        (ψ v * ee (v * ((∑ p ∈ T, Real.log p) / L))) := by
    intro v
    rw [Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [Finset.prod_mul_distrib, Finset.sum_div, Finset.mul_sum, expand_ee_sum]
    ring
  have hint : ∀ T ∈ P.powerset, MeasureTheory.Integrable (fun v : ℝ =>
      (∏ p ∈ T, (a p : ℂ)) * (ψ v * ee (v * ((∑ p ∈ T, Real.log p) / L)))) := by
    intro T _
    refine MeasureTheory.Integrable.const_mul ?_ _
    refine hψ.mul_bdd (c := 1) ?_ ?_
    · exact (expand_continuous_ee.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun v => (expand_norm_ee _).le)
  simp only [hpt]
  rw [MeasureTheory.integral_finsetSum _ hint, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [MeasureTheory.integral_const_mul, ← hu, Complex.ofReal_mul, Complex.ofReal_prod]

end GBLin.ShiftDisp

end

/- ShiftDispPtwise -/
section

/-! #2753, `selberg.md` §4, piece (E): pointwise bound of the Euler product

`‖∏_{p ∈ P} (1 + aloc p n · e(v log p / L))‖ ≤ (∏_{p ∈ P} p/(p-1)) · ∏_{p ∈ P, p ∣ n} mw(2π|v|, L, p)`.

Factorwise: for `p ∤ n`, `|1 + e(θ)/(p-1)| ≤ p/(p-1)`; for `p ∣ n`,
`|1 - e(θ)| ≤ min(2, 2π|θ|)` and `p/(p-1) ≥ 1`. Original proof (no upstream source adapted). -/

namespace GBLin.ShiftDisp
open Finset

private lemma ptwise_ee_eq (x : ℝ) :
    ee x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
  unfold ee
  congr 1
  push_cast
  ring

private lemma ptwise_norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  rw [ptwise_ee_eq]
  exact Complex.norm_exp_I_mul_ofReal _

private lemma ptwise_norm_ee_sub_one (x : ℝ) : ‖ee x - 1‖ ≤ 2 * Real.pi * |x| := by
  rw [ptwise_ee_eq]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_two]

/-- (E) Pointwise bound of the Euler product. -/
theorem pieceE : PieceE := by
  intro P hP n v L hL
  have hfac : ∀ p ∈ P, ‖1 + (aloc p n : ℂ) * ee (v * (Real.log p / L))‖ ≤
      ((p : ℝ) / ((p : ℝ) - 1)) * (if p ∣ n then mw (2 * Real.pi * |v|) L p else 1) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hratio : 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      rw [le_div_iff₀ hp1]
      linarith
    by_cases hd : p ∣ n
    · rw [ite_eq_left hd]
      have e1 : ‖1 + (aloc p n : ℂ) * ee (v * (Real.log p / L))‖ =
          ‖ee (v * (Real.log p / L)) - 1‖ := by
        have h1 : (1 : ℂ) + (aloc p n : ℂ) * ee (v * (Real.log p / L)) =
            1 - ee (v * (Real.log p / L)) := by
          rw [aloc, ite_eq_left hd]
          push_cast
          ring
        rw [h1, norm_sub_rev]
      have hθ : ‖ee (v * (Real.log p / L)) - 1‖ ≤ mw (2 * Real.pi * |v|) L p := by
        unfold mw
        refine le_min ?_ ?_
        · calc ‖ee (v * (Real.log p / L)) - 1‖
              ≤ ‖ee (v * (Real.log p / L))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by
              rw [ptwise_norm_ee, norm_one]
              norm_num
        · refine (ptwise_norm_ee_sub_one _).trans (le_of_eq ?_)
          have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
          rw [abs_mul, abs_div, abs_of_nonneg hlog, abs_of_pos hL]
          ring
      have hmw0 : 0 ≤ mw (2 * Real.pi * |v|) L p := (norm_nonneg _).trans hθ
      rw [e1]
      calc ‖ee (v * (Real.log p / L)) - 1‖ ≤ mw (2 * Real.pi * |v|) L p := hθ
        _ = 1 * mw (2 * Real.pi * |v|) L p := (one_mul _).symm
        _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) * mw (2 * Real.pi * |v|) L p :=
            mul_le_mul_of_nonneg_right hratio hmw0
    · rw [ite_eq_right hd, mul_one]
      have e2 : (aloc p n : ℂ) = ((1 / ((p : ℝ) - 1) : ℝ) : ℂ) := by
        rw [aloc, ite_eq_right hd]
      have hq : ‖(aloc p n : ℂ) * ee (v * (Real.log p / L))‖ = 1 / ((p : ℝ) - 1) := by
        rw [e2, norm_mul, ptwise_norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (one_div_pos.mpr hp1)]
      calc ‖1 + (aloc p n : ℂ) * ee (v * (Real.log p / L))‖
          ≤ ‖(1 : ℂ)‖ + ‖(aloc p n : ℂ) * ee (v * (Real.log p / L))‖ := norm_add_le _ _
        _ = 1 + 1 / ((p : ℝ) - 1) := by rw [norm_one, hq]
        _ = (p : ℝ) / ((p : ℝ) - 1) := by
          rw [eq_div_iff hp1.ne', add_mul, one_div, inv_mul_cancel₀ hp1.ne']
          ring
  rw [norm_prod]
  calc ∏ p ∈ P, ‖1 + (aloc p n : ℂ) * ee (v * (Real.log p / L))‖
      ≤ ∏ p ∈ P, (((p : ℝ) / ((p : ℝ) - 1)) *
          (if p ∣ n then mw (2 * Real.pi * |v|) L p else 1)) :=
        Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) hfac
    _ = (∏ p ∈ P, ((p : ℝ) / ((p : ℝ) - 1))) *
        ∏ p ∈ P.filter (fun p => p ∣ n), mw (2 * Real.pi * |v|) L p := by
      rw [Finset.prod_mul_distrib, Finset.prod_filter]

end GBLin.ShiftDisp

end

/- ShiftDispLogTrick -/
section

/-! #2753, `selberg.md` §4, piece (G1): the Halberstam–Richert logarithmic trick.
For `F(n) = ∏_{p ∣ n} h p` with `0 ≤ h ≤ 16` and `N ≥ 2`,
`∑_{n ≤ N} F(n) ≤ C N / log N · ∑_{m ≤ N} F(m) / m`.
Route: `log n = ∑_{d ∣ n} Λ(d)` (`ArithmeticFunction.vonMangoldt_sum`), `F(n) ≤ 16 F(n / d)` for a
prime power `d ∣ n`, the swap `ArithmeticFunction.sum_Ioc_mul_eq_sum_sum`, Chebyshev's bound
`Chebyshev.psi_le_const_mul_self`, and `log N ≤ log n + N / n`. -/

namespace GBLin.ShiftDisp
open Finset
open scoped ArithmeticFunction

/-- The weight `F(n) = ∏_{p ∣ n} h p` as an arithmetic function (`0` at `0`). -/
noncomputable def shiftDispLogTrickFA (h : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ∏ p ∈ n.primeFactors, h p, ite_eq_left rfl⟩

theorem shiftDispLogTrickFA_apply (h : ℕ → ℝ) (n : ℕ) :
    shiftDispLogTrickFA h n = if n = 0 then 0 else ∏ p ∈ n.primeFactors, h p := rfl

theorem shiftDispLogTrick_F_nonneg (h : ℕ → ℝ) (h0 : ∀ p, 0 ≤ h p) (n : ℕ) :
    0 ≤ ∏ p ∈ n.primeFactors, h p :=
  Finset.prod_nonneg fun p _ => h0 p

/-- `F(n) ≤ 16 F(n / d)` when `d ∣ n`, `n ≠ 0` and `d` is a prime power. -/
theorem shiftDispLogTrick_F_le (h : ℕ → ℝ) (h0 : ∀ p, 0 ≤ h p) (h16 : ∀ p, h p ≤ 16)
    {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hpp : IsPrimePow d) :
    ∏ p ∈ n.primeFactors, h p ≤ 16 * ∏ p ∈ (n / d).primeFactors, h p := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff d).1 hpp
  have hn' : n = p ^ k * (n / p ^ k) := (Nat.mul_div_cancel' hd).symm
  have hm : n / p ^ k ≠ 0 := by
    intro h'
    rw [h', mul_zero] at hn'
    exact hn hn'
  have hpf : n.primeFactors = insert p (n / p ^ k).primeFactors := by
    conv_lhs => rw [hn']
    rw [Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) hm,
      Nat.primeFactors_prime_pow hk.ne' hp, Finset.insert_eq]
  rw [hpf]
  have hF := shiftDispLogTrick_F_nonneg h h0 (n / p ^ k)
  by_cases hmem : p ∈ (n / p ^ k).primeFactors
  · rw [Finset.insert_eq_of_mem hmem]
    linarith
  · rw [Finset.prod_insert hmem]
    exact mul_le_mul_of_nonneg_right (h16 p) hF

/-- Pointwise: `F(n) log n ≤ 16 (F * Λ)(n)` for `n ≠ 0`. -/
theorem shiftDispLogTrick_ptwise (h : ℕ → ℝ) (h0 : ∀ p, 0 ≤ h p) (h16 : ∀ p, h p ≤ 16)
    {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, h p) * Real.log n ≤ 16 * (shiftDispLogTrickFA h * Λ) n := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun a b => shiftDispLogTrickFA h a * Λ b),
    ← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hΛ0 : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
  by_cases hΛ : Λ d = 0
  · rw [hΛ]
    simp
  · have hpp : IsPrimePow d := ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ
    have hm : n / d ≠ 0 := by
      intro h'
      have hn' : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
      rw [h', mul_zero] at hn'
      exact hn hn'
    rw [shiftDispLogTrickFA_apply, ite_eq_right hm]
    have hle := shiftDispLogTrick_F_le h h0 h16 hn hdn hpp
    calc (∏ p ∈ n.primeFactors, h p) * Λ d
        ≤ (16 * ∏ p ∈ (n / d).primeFactors, h p) * Λ d :=
          mul_le_mul_of_nonneg_right hle hΛ0
      _ = 16 * ((∏ p ∈ (n / d).primeFactors, h p) * Λ d) := by ring

/-- Chebyshev in the form `∑_{0 < m ≤ K} Λ(m) ≤ (log 4 + 4) K`. -/
theorem shiftDispLogTrick_psi (K : ℕ) :
    ∑ m ∈ Ioc 0 K, Λ m ≤ (Real.log 4 + 4) * K := by
  have h1 := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
  rwa [Chebyshev.psi, Nat.floor_natCast] at h1

/-- `∑_{n ≤ N} F(n) log n ≤ 16 (log 4 + 4) N ∑_{m ≤ N} F(m) / m`. -/
theorem shiftDispLogTrick_Lbound (h : ℕ → ℝ) (h0 : ∀ p, 0 ≤ h p) (h16 : ∀ p, h p ≤ 16)
    (N : ℕ) :
    ∑ n ∈ Icc 1 N, (∏ p ∈ n.primeFactors, h p) * Real.log n ≤
      16 * (Real.log 4 + 4) * N * ∑ m ∈ Icc 1 N, (∏ p ∈ m.primeFactors, h p) / m := by
  have hIcc : Icc 1 N = Ioc 0 N := by
    ext x
    simp only [mem_Icc, mem_Ioc]
    omega
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hc : 0 ≤ Real.log 4 + 4 := by linarith
  rw [hIcc]
  calc ∑ n ∈ Ioc 0 N, (∏ p ∈ n.primeFactors, h p) * Real.log n
      ≤ ∑ n ∈ Ioc 0 N, 16 * (shiftDispLogTrickFA h * Λ) n := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn0 : n ≠ 0 := by
          have := (Finset.mem_Ioc.1 hn).1
          omega
        exact shiftDispLogTrick_ptwise h h0 h16 hn0
    _ = 16 * ∑ n ∈ Ioc 0 N, shiftDispLogTrickFA h n * ∑ m ∈ Ioc 0 (N / n), Λ m := by
        rw [← Finset.mul_sum, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
    _ ≤ 16 * ∑ n ∈ Ioc 0 N,
          (∏ p ∈ n.primeFactors, h p) * ((Real.log 4 + 4) * ((N : ℝ) / n)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_) (by norm_num)
        have hn0 : n ≠ 0 := by
          have := (Finset.mem_Ioc.1 hn).1
          omega
        rw [shiftDispLogTrickFA_apply, ite_eq_right hn0]
        refine mul_le_mul_of_nonneg_left ?_ (shiftDispLogTrick_F_nonneg h h0 n)
        calc ∑ m ∈ Ioc 0 (N / n), Λ m ≤ (Real.log 4 + 4) * ((N / n : ℕ) : ℝ) :=
              shiftDispLogTrick_psi _
          _ ≤ (Real.log 4 + 4) * ((N : ℝ) / n) :=
              mul_le_mul_of_nonneg_left Nat.cast_div_le hc
    _ = 16 * (Real.log 4 + 4) * N * ∑ m ∈ Ioc 0 N, (∏ p ∈ m.primeFactors, h p) / m := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring

/-- (G1) The logarithmic trick, with `C = 16 (log 4 + 4) + 1`. -/
theorem pieceG1 : PieceG1 := by
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨16 * (Real.log 4 + 4) + 1, by linarith, ?_⟩
  intro h h0 h16 N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL := shiftDispLogTrick_Lbound h h0 h16 N
  have hsplit : (∑ n ∈ Icc 1 N, ∏ p ∈ n.primeFactors, h p) * Real.log N ≤
      ∑ n ∈ Icc 1 N, (∏ p ∈ n.primeFactors, h p) * Real.log n +
        N * ∑ m ∈ Icc 1 N, (∏ p ∈ m.primeFactors, h p) / m := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hF := shiftDispLogTrick_F_nonneg h h0 n
    have hlogle : Real.log N ≤ Real.log n + N / n := by
      have h1 : Real.log ((N : ℝ) / n) ≤ (N : ℝ) / n - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hNpos.ne' hnpos.ne'] at h1
      linarith
    calc (∏ p ∈ n.primeFactors, h p) * Real.log N
        ≤ (∏ p ∈ n.primeFactors, h p) * (Real.log n + N / n) :=
          mul_le_mul_of_nonneg_left hlogle hF
      _ = (∏ p ∈ n.primeFactors, h p) * Real.log n +
            N * ((∏ p ∈ n.primeFactors, h p) / n) := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hlogN]
  nlinarith [hsplit, hL]

end GBLin.ShiftDisp

end

/- ShiftDispEuler -/
section

/-! #2753, piece (G2): Euler-product upper bound for the logarithmic mean
`∑_{m ≤ N} (∏_{p ∣ m} h p) / m ≤ ∏_{p ≤ N} (1 + h p / (p - 1))` for `h ≥ 0`.
Route: Mathlib's `EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum`
applied to the multiplicative weight `m ↦ (∏_{p ∣ m} h p) / m`. -/

namespace GBLin.ShiftDisp
open Finset

/-- The multiplicative weight `m ↦ (∏_{p ∣ m} h p) / m`. -/
noncomputable def shiftDispEulerW (h : ℕ → ℝ) (m : ℕ) : ℝ :=
  (∏ p ∈ m.primeFactors, h p) / (m : ℝ)

lemma shiftDispEulerW_one (h : ℕ → ℝ) : shiftDispEulerW h 1 = 1 := by
  simp [shiftDispEulerW]

lemma shiftDispEulerW_mul (h : ℕ → ℝ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    shiftDispEulerW h (m * n) = shiftDispEulerW h m * shiftDispEulerW h n := by
  unfold shiftDispEulerW
  rw [hmn.primeFactors_mul, prod_union hmn.disjoint_primeFactors, Nat.cast_mul,
    mul_div_mul_comm]

lemma shiftDispEulerW_nonneg (h : ℕ → ℝ) (hh : ∀ p, 0 ≤ h p) (m : ℕ) :
    0 ≤ shiftDispEulerW h m :=
  div_nonneg (prod_nonneg fun p _ => hh p) (Nat.cast_nonneg m)

lemma shiftDispEulerW_prime_pow_succ (h : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    shiftDispEulerW h (p ^ (e + 1)) = h p * (1 / (p : ℝ)) * (1 / (p : ℝ)) ^ e := by
  unfold shiftDispEulerW
  rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero e) hp, prod_singleton, Nat.cast_pow]
  ring

lemma shiftDispEulerW_prime_pow_le (h : ℕ → ℝ) (hh : ∀ p, 0 ≤ h p) {p : ℕ} (hp : p.Prime)
    (e : ℕ) : shiftDispEulerW h (p ^ e) ≤ (1 + h p) * (1 / (p : ℝ)) ^ e := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rcases e with _ | e
  · simp [shiftDispEulerW, hh p]
  · rw [shiftDispEulerW_prime_pow_succ h hp e, pow_succ]
    have h1 : 0 ≤ (1 / (p : ℝ)) ^ e := pow_nonneg (by positivity) e
    have h2 : 0 ≤ 1 / (p : ℝ) := by positivity
    have h3 : h p ≤ 1 + h p := by linarith
    calc h p * (1 / (p : ℝ)) * (1 / (p : ℝ)) ^ e
        = h p * ((1 / (p : ℝ)) ^ e * (1 / (p : ℝ))) := by ring
      _ ≤ (1 + h p) * ((1 / (p : ℝ)) ^ e * (1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg h1 h2)

lemma shiftDispEulerW_summable (h : ℕ → ℝ) (hh : ∀ p, 0 ≤ h p) {p : ℕ} (hp : p.Prime) :
    Summable (fun e : ℕ => ‖shiftDispEulerW h (p ^ e)‖) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hr0 : 0 ≤ 1 / (p : ℝ) := by positivity
  have hr1 : 1 / (p : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    exact hp1
  refine Summable.of_nonneg_of_le (fun e => norm_nonneg _) (fun e => ?_)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (1 + h p))
  rw [Real.norm_of_nonneg (shiftDispEulerW_nonneg h hh _)]
  exact shiftDispEulerW_prime_pow_le h hh hp e

lemma shiftDispEulerW_tsum (h : ℕ → ℝ) (hh : ∀ p, 0 ≤ h p) {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, shiftDispEulerW h (p ^ e) = 1 + h p / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hr0 : 0 ≤ 1 / (p : ℝ) := by positivity
  have hr1 : 1 / (p : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    exact hp1
  have hs : Summable (fun e : ℕ => shiftDispEulerW h (p ^ e)) :=
    (shiftDispEulerW_summable h hh hp).of_norm
  rw [hs.tsum_eq_zero_add, pow_zero, shiftDispEulerW_one]
  simp_rw [shiftDispEulerW_prime_pow_succ h hp]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  congr 1
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1' : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp

theorem pieceG2 : PieceG2 := by
  intro h hh N
  have hf₁ : shiftDispEulerW h 1 = 1 := shiftDispEulerW_one h
  have key := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := shiftDispEulerW h) hf₁ (fun hmn => shiftDispEulerW_mul h hmn)
    (fun hp => shiftDispEulerW_summable h hh hp) (N + 1)).2
  have key' := (hasSum_subtype_iff_indicator (f := shiftDispEulerW h)
    (s := (N + 1).smoothNumbers)).mp key
  have hle := sum_le_hasSum (Icc 1 N)
    (fun m _ => Set.indicator_nonneg (fun k _ => shiftDispEulerW_nonneg h hh k) m) key'
  have hsum : ∑ m ∈ Icc 1 N, (∏ p ∈ m.primeFactors, h p) / (m : ℝ) =
      ∑ m ∈ Icc 1 N, ((N + 1).smoothNumbers.indicator (shiftDispEulerW h) m) := by
    refine sum_congr rfl fun m hm => ?_
    rw [mem_Icc] at hm
    rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (by omega) (by omega))]
    rfl
  have hprod : ∏ p ∈ (N + 1).primesBelow, ∑' e : ℕ, shiftDispEulerW h (p ^ e) =
      ∏ p ∈ Nat.primesLE N, (1 + h p / ((p : ℝ) - 1)) := by
    refine prod_congr rfl fun p hp => ?_
    exact shiftDispEulerW_tsum h hh (Nat.prime_of_mem_primesBelow hp)
  rw [hsum, ← hprod]
  exact hle

end GBLin.ShiftDisp

end

/- ShiftDispMertens -/
section

/-! #2753, `selberg.md` §4, pieces (H) and (G3a): Mertens product bounds
`∏_{p ≤ R} p/(p-1) ≪ log R` and `∏_{R < p ≤ N} p/(p-1) ≪ log N / log R`.

The input is Mertens' second theorem
`ErdosStraus.PrimeEstimates.Mertens.mertensSecond` from
`Conjectures.Goldbach.BinaryShiftOrderTail` (excerpted there from Sushaan Kandukoori,
erdos-straus-lean, revision f6c99eaaca6ec7a7226a7a16bef1cd2b09e36660, Apache-2.0).
Local factors: `p/(p-1) = 1 + 1/p + 1/(p(p-1)) ≤ exp(1/p + 1/(p(p-1)))`, and
`∑_{p} 1/(p(p-1)) ≤ ∑_{n ≥ 2} 1/(n(n-1)) ≤ 1` by telescoping. -/

namespace GBLin.ShiftDisp
open Finset

/-- Telescoping identity `∑_{2 ≤ n ≤ M} 1/(n(n-1)) = 1 - 1/M` for `M ≥ 1`. -/
theorem shiftDispMertens_telescope_eq (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Icc 2 M, 1 / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty_of_lt (by norm_num)]
    simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hsub : ((m : ℝ) + 1 - 1) = m := by ring
    push_cast
    rw [hsub]
    field_simp
    ring

/-- `∑_{p ∈ S} 1/(p(p-1)) ≤ 1` for a finite set `S` of integers `≥ 2`. -/
theorem shiftDispMertens_sum_inv_sq_le (S : Finset ℕ) (M : ℕ)
    (hS : ∀ p ∈ S, 2 ≤ p ∧ p ≤ M) :
    ∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
  have hsub : S ⊆ Icc 2 (M + 1) := fun p hp =>
    mem_Icc.mpr ⟨(hS p hp).1, by have := (hS p hp).2; omega⟩
  calc ∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ n ∈ Icc 2 (M + 1), 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro n hn _
        have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
        exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    _ = 1 - 1 / ((M + 1 : ℕ) : ℝ) := shiftDispMertens_telescope_eq (M + 1) (by omega)
    _ ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
        linarith

/-- `∏_{p ∈ S} p/(p-1) ≤ exp(∑_{p ∈ S} 1/p + 1)` for a finite set `S` of integers `≥ 2`. -/
theorem shiftDispMertens_prod_le_exp (S : Finset ℕ) (M : ℕ)
    (hS : ∀ p ∈ S, 2 ≤ p ∧ p ≤ M) :
    ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ Real.exp (∑ p ∈ S, 1 / (p : ℝ) + 1) := by
  have hloc : ∀ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) ≤
      Real.exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1
    have hp0 : (p : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hp1 : (p : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
    have heq : (p : ℝ) / ((p : ℝ) - 1) =
        1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) + 1 := by
      field_simp
      ring
    rw [heq]
    exact Real.add_one_le_exp _
  calc ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))
      ≤ ∏ p ∈ S, Real.exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        apply prod_le_prod₀
        · intro p hp
          have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1
          exact div_nonneg (by linarith) (by linarith)
        · exact hloc
    _ = Real.exp (∑ p ∈ S, (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑ p ∈ S, 1 / (p : ℝ) + 1) := by
        rw [sum_add_distrib]
        apply Real.exp_le_exp.mpr
        have := shiftDispMertens_sum_inv_sq_le S M hS
        linarith

/-- `primeReciprocalSum x = ∑_{p ∈ primesLE x} 1/p`. -/
theorem shiftDispMertens_recip_eq (x : ℕ) :
    ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum x =
      ∑ p ∈ Nat.primesLE x, 1 / (p : ℝ) := by
  unfold ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum
  congr 1

/-- `exp(log a + K) = exp K * a` for `a > 0`. -/
theorem shiftDispMertens_exp_log_add (a K : ℝ) (ha : 0 < a) :
    Real.exp (Real.log a + K) = Real.exp K * a := by
  rw [Real.exp_add, Real.exp_log ha]
  ring

/-- `exp(log a - log b + K) = exp K * a / b` for `a, b > 0`. -/
theorem shiftDispMertens_exp_log_sub (a b K : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.exp (Real.log a - Real.log b + K) = Real.exp K * a / b := by
  rw [Real.exp_add, Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
  ring

/-- (H) Mertens' product `∏_{p ≤ R} p/(p-1) ≪ log R`. -/
theorem pieceH : PieceH := by
  obtain ⟨C, hC, hrec⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  refine ⟨Real.exp (ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant +
    C / Real.log 2 + 1), Real.exp_pos _, ?_⟩
  intro R hR
  have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm := (abs_le.mp (hrec (R : ℝ) hR2)).2
  rw [Nat.floor_natCast, shiftDispMertens_recip_eq] at hm
  have hCdiv : C / Real.log R ≤ C / Real.log 2 :=
    div_le_div_of_nonneg_left hC.le hlog2 (Real.log_le_log (by norm_num) hR2)
  have hS : ∀ p ∈ Nat.primesLE R, 2 ≤ p ∧ p ≤ R := fun p hp =>
    ⟨Nat.two_le_of_mem_primesLE hp, Nat.le_of_mem_primesLE hp⟩
  calc ∏ p ∈ Nat.primesLE R, ((p : ℝ) / ((p : ℝ) - 1))
      ≤ Real.exp (∑ p ∈ Nat.primesLE R, 1 / (p : ℝ) + 1) :=
        shiftDispMertens_prod_le_exp _ R hS
    _ ≤ Real.exp (Real.log (Real.log R) +
          (ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant +
            C / Real.log 2 + 1)) := by
        apply Real.exp_le_exp.mpr
        linarith
    _ = Real.exp (ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant +
          C / Real.log 2 + 1) * Real.log R :=
        shiftDispMertens_exp_log_add _ _ hlogR

/-- (G3a) Mertens product over `R < p ≤ N`: `∏_{R < p ≤ N} p/(p-1) ≪ log N / log R`. -/
theorem pieceG3a : PieceG3a := by
  obtain ⟨C, hC, hrec⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  refine ⟨Real.exp (C / Real.log 2 + C / Real.log 2 + 1), Real.exp_pos _, ?_⟩
  intro R N hR hRN
  have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hR.trans hRN)
  have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmR := (abs_le.mp (hrec (R : ℝ) hR2)).1
  have hmN := (abs_le.mp (hrec (N : ℝ) hN2)).2
  rw [Nat.floor_natCast, shiftDispMertens_recip_eq] at hmR hmN
  have hCR : C / Real.log R ≤ C / Real.log 2 :=
    div_le_div_of_nonneg_left hC.le hlog2 (Real.log_le_log (by norm_num) hR2)
  have hCN : C / Real.log N ≤ C / Real.log 2 :=
    div_le_div_of_nonneg_left hC.le hlog2 (Real.log_le_log (by norm_num) hN2)
  have hsplit := sum_filter_add_sum_filter_not (Nat.primesLE N) (fun p => R < p)
    (fun p => 1 / (p : ℝ))
  have hlow : ∑ p ∈ Nat.primesLE R, 1 / (p : ℝ) ≤
      ∑ p ∈ (Nat.primesLE N).filter (fun p => ¬ R < p), 1 / (p : ℝ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [mem_filter]
      exact ⟨Nat.primesLE_mono hRN hp, not_lt.mpr (Nat.le_of_mem_primesLE hp)⟩
    · intro p _ _
      positivity
  have hT : ∀ p ∈ (Nat.primesLE N).filter (fun p => R < p), 2 ≤ p ∧ p ≤ N := fun p hp =>
    ⟨Nat.two_le_of_mem_primesLE (mem_filter.mp hp).1,
      Nat.le_of_mem_primesLE (mem_filter.mp hp).1⟩
  have hsumT : ∑ p ∈ (Nat.primesLE N).filter (fun p => R < p), 1 / (p : ℝ) + 1 ≤
      Real.log (Real.log N) - Real.log (Real.log R) +
        (C / Real.log 2 + C / Real.log 2 + 1) := by
    linarith
  calc ∏ p ∈ (Nat.primesLE N).filter (fun p => R < p), ((p : ℝ) / ((p : ℝ) - 1))
      ≤ Real.exp (∑ p ∈ (Nat.primesLE N).filter (fun p => R < p), 1 / (p : ℝ) + 1) :=
        shiftDispMertens_prod_le_exp _ N hT
    _ ≤ Real.exp (Real.log (Real.log N) - Real.log (Real.log R) +
          (C / Real.log 2 + C / Real.log 2 + 1)) := Real.exp_le_exp.mpr hsumT
    _ = Real.exp (C / Real.log 2 + C / Real.log 2 + 1) * Real.log N / Real.log R :=
        shiftDispMertens_exp_log_sub _ _ _ hlogN hlogR

end GBLin.ShiftDisp

end

/- ShiftDispDamped -/
section

/-! #2753, `selberg.md` §4, piece (G3b): the damped Euler product
`∏_{p ≤ R} (1 + min(2, A log p / log R)^4 / (p - 1)) ≪ (1 + A)^32`.

Split at `y = exp (log R / (1 + A))`. Primes `p ≤ y` use `min(2,t)^4 ≤ 8 t` and Mertens'
first theorem; primes `y < p ≤ R` use `min(2,t)^4 ≤ 16` and Mertens' second theorem,
`∑_{y < p ≤ R} 1/p ≤ log (1 + A) + O(1)`.

Uses `WeightedTorusJets.Mertens.prime_log_div_bounded_error` and
`ErdosStraus.PrimeEstimates.Mertens.mertensSecond` from
`Conjectures.Goldbach.BinaryShiftOrderTail` (adapted there from PrimeNumberTheoremAnd,
IEANTN/Mertens.lean, and from Sushaan Kandukoori, erdos-straus-lean). -/

namespace GBLin.ShiftDisp
open Finset Real

/-- Small primes: `min(2,t)^4 / (p - 1) ≤ 16 (t / p)` for `t ≥ 0`, `p ≥ 2`. -/
theorem dampedG3b_term_small {t p : ℝ} (ht : 0 ≤ t) (hp : 2 ≤ p) :
    (min 2 t) ^ 4 / (p - 1) ≤ 16 * (t / p) := by
  have hm0 : 0 ≤ min 2 t := le_min (by norm_num) ht
  have hm2 : min 2 t ≤ 2 := min_le_left _ _
  have hmt : min 2 t ≤ t := min_le_right _ _
  have h3 : (min 2 t) ^ 3 ≤ 8 := by
    have h := pow_le_pow_left₀ hm0 hm2 3
    norm_num at h
    exact h
  have h4 : (min 2 t) ^ 4 ≤ 8 * t := by
    have e : (min 2 t) ^ 4 = (min 2 t) ^ 3 * min 2 t := by ring
    rw [e]
    exact mul_le_mul h3 hmt hm0 (by norm_num)
  have e2 : 16 * (t / p) = (16 * t) / p := by ring
  rw [e2, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0 : ℝ) ≤ p),
    mul_nonneg ht (by linarith : (0 : ℝ) ≤ p - 2)]

/-- Large primes: `min(2,t)^4 / (p - 1) ≤ 32 (1 / p)` for `p ≥ 2`. -/
theorem dampedG3b_term_large {t p : ℝ} (ht : 0 ≤ t) (hp : 2 ≤ p) :
    (min 2 t) ^ 4 / (p - 1) ≤ 32 * (1 / p) := by
  have hm0 : 0 ≤ min 2 t := le_min (by norm_num) ht
  have hm2 : min 2 t ≤ 2 := min_le_left _ _
  have h4 : (min 2 t) ^ 4 ≤ 16 := by
    have h := pow_le_pow_left₀ hm0 hm2 4
    norm_num at h
    exact h
  have e2 : 32 * (1 / p) = 32 / p := by ring
  rw [e2, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0 : ℝ) ≤ p)]

/-- Small primes `p ≤ y = exp (log R / (1 + A))`, via Mertens' first theorem. -/
theorem dampedG3b_small_sum : ∃ D : ℝ, 0 < D ∧ ∀ R : ℕ, 2 ≤ R → ∀ A : ℝ, 0 ≤ A →
    ∑ p ∈ (Nat.primesLE R).filter (fun p : ℕ => (p : ℝ) ≤ exp (log R / (1 + A))),
      A * log p / log R / p ≤ D := by
  obtain ⟨C, hC, hM⟩ := WeightedTorusJets.Mertens.prime_log_div_bounded_error
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  refine ⟨1 + C / log 2, by positivity, ?_⟩
  intro R hR A hA
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hL2 : log 2 ≤ log (R : ℝ) := log_le_log (by norm_num) hR2
  have hL : 0 < log (R : ℝ) := lt_of_lt_of_le hlog2 hL2
  have hA1 : 0 < 1 + A := by linarith
  by_cases hy : 2 ≤ exp (log R / (1 + A))
  · have hy1 : 1 ≤ exp (log R / (1 + A)) := by linarith
    have hlogy : log (exp (log R / (1 + A))) = log R / (1 + A) := log_exp _
    have hsub : (Nat.primesLE R).filter (fun p : ℕ => (p : ℝ) ≤ exp (log R / (1 + A))) ⊆
        Nat.primesLE ⌊exp (log R / (1 + A))⌋₊ := by
      intro p hp
      rw [mem_filter, Nat.mem_primesLE] at hp
      rw [Nat.mem_primesLE]
      exact ⟨Nat.le_floor hp.2, hp.1.2⟩
    have hnn : ∀ p ∈ Nat.primesLE ⌊exp (log R / (1 + A))⌋₊,
        0 ≤ A * log p / log R / (p : ℝ) := by
      intro p _
      have := log_natCast_nonneg p
      positivity
    have hlog2y : log 2 ≤ log R / (1 + A) := by
      rw [← hlogy]
      exact log_le_log (by norm_num) hy
    have hAL : A * log 2 ≤ log R := by
      rw [le_div_iff₀ hA1] at hlog2y
      nlinarith
    calc ∑ p ∈ (Nat.primesLE R).filter (fun p : ℕ => (p : ℝ) ≤ exp (log R / (1 + A))),
          A * log p / log R / p
        ≤ ∑ p ∈ Nat.primesLE ⌊exp (log R / (1 + A))⌋₊, A * log p / log R / p :=
          sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnn p hp)
      _ = A / log R * ∑ p ∈ Nat.primesLE ⌊exp (log R / (1 + A))⌋₊, log p / p := by
          rw [mul_sum]
          refine sum_congr rfl (fun p _ => ?_)
          ring
      _ ≤ A / log R * (log R / (1 + A) + C) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h := (abs_le.mp (hM _ hy1)).2
          rw [hlogy] at h
          linarith
      _ = A / (1 + A) + C * (A / log R) := by
          field_simp
      _ ≤ 1 + C / log 2 := by
          have h1 : A / (1 + A) ≤ 1 := by
            rw [div_le_one hA1]
            linarith
          have h2 : A / log R ≤ 1 / log 2 := by
            rw [div_le_div_iff₀ hL hlog2]
            linarith
          have h3 : C * (A / log R) ≤ C / log 2 := by
            calc C * (A / log R) ≤ C * (1 / log 2) := mul_le_mul_of_nonneg_left h2 hC.le
              _ = C / log 2 := by ring
          linarith
  · have hempty : (Nat.primesLE R).filter (fun p : ℕ => (p : ℝ) ≤ exp (log R / (1 + A))) = ∅ := by
      rw [filter_eq_empty_iff]
      intro p hp hpy
      rw [Nat.mem_primesLE] at hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
      exact hy (le_trans h2 hpy)
    rw [hempty, sum_empty]
    positivity

/-- Large primes `y < p ≤ R`, via Mertens' second theorem. -/
theorem dampedG3b_large_sum : ∃ D : ℝ, ∀ R : ℕ, 2 ≤ R → ∀ A : ℝ, 0 ≤ A →
    ∑ p ∈ (Nat.primesLE R).filter (fun p : ℕ => ¬ (p : ℝ) ≤ exp (log R / (1 + A))),
      1 / (p : ℝ) ≤ log (1 + A) + D := by
  obtain ⟨C, hC, hM⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  refine ⟨|ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant| + 2 * (C / log 2), ?_⟩
  intro R hR A hA
  have hB := le_abs_self ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant
  have hB' := neg_abs_le ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hL2 : log 2 ≤ log (R : ℝ) := log_le_log (by norm_num) hR2
  have hL : 0 < log (R : ℝ) := lt_of_lt_of_le hlog2 hL2
  have hA1 : 0 < 1 + A := by linarith
  have hS : ∀ n : ℕ, ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum n =
      ∑ p ∈ Nat.primesLE n, 1 / (p : ℝ) := fun n => rfl
  have hMR := hM (R : ℝ) hR2
  rw [Nat.floor_natCast, hS] at hMR
  have hMR' := (abs_le.mp hMR).2
  have hCL : C / log R ≤ C / log 2 := div_le_div_of_nonneg_left hC.le hlog2 hL2
  have hlogy : log (exp (log R / (1 + A))) = log R / (1 + A) := log_exp _
  by_cases hy : 2 ≤ exp (log R / (1 + A))
  · have hlogy2 : log 2 ≤ log (exp (log R / (1 + A))) := log_le_log (by norm_num) hy
    have hMy := hM _ hy
    rw [hS] at hMy
    have hMy' := (abs_le.mp hMy).1
    have hCy : C / log (exp (log R / (1 + A))) ≤ C / log 2 :=
      div_le_div_of_nonneg_left hC.le hlog2 hlogy2
    have hyR : exp (log R / (1 + A)) ≤ R := by
      calc exp (log R / (1 + A)) ≤ exp (log R) :=
            exp_le_exp.mpr (div_le_self hL.le (by linarith))
        _ = R := exp_log (by linarith)
    have hfloor : ⌊exp (log R / (1 + A))⌋₊ ≤ R := Nat.floor_le_of_le hyR
    have hfilt : (Nat.primesLE R).filter (fun p : ℕ => (p : ℝ) ≤ exp (log R / (1 + A))) =
        Nat.primesLE ⌊exp (log R / (1 + A))⌋₊ := by
      ext p
      simp only [mem_filter, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨_, hp⟩, hpy⟩
        exact ⟨Nat.le_floor hpy, hp⟩
      · rintro ⟨hpy, hp⟩
        exact ⟨⟨hpy.trans hfloor, hp⟩, (Nat.le_floor_iff (by linarith)).mp hpy⟩
    have hsplit := sum_filter_add_sum_filter_not (Nat.primesLE R)
      (fun p : ℕ => (p : ℝ) ≤ exp (log R / (1 + A))) (fun p : ℕ => 1 / (p : ℝ))
    rw [hfilt] at hsplit
    have hll : log (log (exp (log R / (1 + A)))) = log (log R) - log (1 + A) := by
      rw [hlogy, log_div hL.ne' hA1.ne']
    rw [hll] at hMy'
    linarith
  · have hy2 : exp (log R / (1 + A)) < 2 := not_le.mp hy
    have hlogylt : log (exp (log R / (1 + A))) < log 2 := log_lt_log (exp_pos _) hy2
    rw [hlogy, div_lt_iff₀ hA1] at hlogylt
    have hlog21 : log (2 : ℝ) ≤ 1 := by
      have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      linarith
    have hLA : log (R : ℝ) ≤ 1 + A := by nlinarith
    have hlogL : log (log (R : ℝ)) ≤ log (1 + A) := log_le_log hL hLA
    have hsub : ∑ p ∈ (Nat.primesLE R).filter (fun p : ℕ => ¬ (p : ℝ) ≤ exp (log R / (1 + A))),
        1 / (p : ℝ) ≤ ∑ p ∈ Nat.primesLE R, 1 / (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => by positivity)
    have hC2 : 0 ≤ C / log 2 := by positivity
    linarith

/-- (G3b) Damped Euler product, polynomial in the frequency: `K = 32`. -/
theorem pieceG3b : PieceG3b := by
  obtain ⟨D1, _, hsmall⟩ := dampedG3b_small_sum
  obtain ⟨D2, hlarge⟩ := dampedG3b_large_sum
  refine ⟨exp (16 * D1 + 32 * D2), 32, exp_pos _, ?_⟩
  intro R hR A hA
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hL2 : log 2 ≤ log (R : ℝ) := log_le_log (by norm_num) hR2
  have hL : 0 < log (R : ℝ) := lt_of_lt_of_le hlog2 hL2
  have hA1 : 0 < 1 + A := by linarith
  have ht : ∀ p : ℕ, 0 ≤ A * log p / log R := by
    intro p
    have := log_natCast_nonneg p
    positivity
  have hp2 : ∀ p ∈ Nat.primesLE R, (2 : ℝ) ≤ p := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    exact_mod_cast hp.2.two_le
  have hx0 : ∀ p ∈ Nat.primesLE R, 0 ≤ (mw A (log R) p) ^ 4 / ((p : ℝ) - 1) := by
    intro p hp
    have := hp2 p hp
    have h1 : 0 ≤ (p : ℝ) - 1 := by linarith
    positivity
  have hsum : ∑ p ∈ Nat.primesLE R, (mw A (log R) p) ^ 4 / ((p : ℝ) - 1) ≤
      16 * D1 + 32 * (log (1 + A) + D2) := by
    rw [← sum_filter_add_sum_filter_not (Nat.primesLE R)
      (fun p : ℕ => (p : ℝ) ≤ exp (log R / (1 + A)))]
    have h1 : ∑ p ∈ (Nat.primesLE R).filter (fun p : ℕ => (p : ℝ) ≤ exp (log R / (1 + A))),
        (mw A (log R) p) ^ 4 / ((p : ℝ) - 1) ≤
        16 * ∑ p ∈ (Nat.primesLE R).filter (fun p : ℕ => (p : ℝ) ≤ exp (log R / (1 + A))),
          A * log p / log R / p := by
      rw [mul_sum]
      refine sum_le_sum (fun p hp => ?_)
      exact dampedG3b_term_small (ht p) (hp2 p (mem_filter.mp hp).1)
    have h2 : ∑ p ∈ (Nat.primesLE R).filter (fun p : ℕ => ¬ (p : ℝ) ≤ exp (log R / (1 + A))),
        (mw A (log R) p) ^ 4 / ((p : ℝ) - 1) ≤
        32 * ∑ p ∈ (Nat.primesLE R).filter (fun p : ℕ => ¬ (p : ℝ) ≤ exp (log R / (1 + A))),
          1 / (p : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum (fun p hp => ?_)
      exact dampedG3b_term_large (ht p) (hp2 p (mem_filter.mp hp).1)
    have h3 := hsmall R hR A hA
    have h4 := hlarge R hR A hA
    linarith
  calc ∏ p ∈ Nat.primesLE R, (1 + (mw A (log R) p) ^ 4 / ((p : ℝ) - 1))
      ≤ ∏ p ∈ Nat.primesLE R, exp ((mw A (log R) p) ^ 4 / ((p : ℝ) - 1)) := by
        refine prod_le_prod₀ (fun p hp => ?_) (fun p _ => ?_)
        · linarith [hx0 p hp]
        · linarith [add_one_le_exp ((mw A (log R) p) ^ 4 / ((p : ℝ) - 1))]
    _ = exp (∑ p ∈ Nat.primesLE R, (mw A (log R) p) ^ 4 / ((p : ℝ) - 1)) :=
        (exp_sum _ _).symm
    _ ≤ exp (16 * D1 + 32 * (log (1 + A) + D2)) := exp_le_exp.mpr hsum
    _ = exp (16 * D1 + 32 * D2) * (1 + A) ^ 32 := by
        have e : 16 * D1 + 32 * (log (1 + A) + D2) =
            (16 * D1 + 32 * D2) + log ((1 + A) ^ 32) := by
          rw [log_pow]
          push_cast
          ring
        rw [e, exp_add, exp_log (by positivity)]

end GBLin.ShiftDisp

end

/- ShiftDispMultSum -/
section

/-! #2753 §4: assembly of the multiplicative mean `PieceG` from the log trick (G1),
the Euler product bound (G2) and the two Mertens-type products (G3a, G3b). -/

namespace GBLin.ShiftDisp
open Finset

theorem sdms_mw_nonneg {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (p : ℕ) : 0 ≤ mw A L p := by
  unfold mw
  exact le_min (by norm_num) (div_nonneg (mul_nonneg hA (Real.log_natCast_nonneg p)) hL)

theorem sdms_mw_le_two (A L : ℝ) (p : ℕ) : mw A L p ≤ 2 := min_le_left _ _

/-- Primes `p ≤ R` dividing `n` versus prime factors of `n`, padded by `1`. -/
theorem sdms_prod_filter_dvd (R n : ℕ) (hn : n ≠ 0) (x : ℕ → ℝ) :
    ∏ p ∈ (Nat.primesLE R).filter (fun p => p ∣ n), x p =
      ∏ p ∈ n.primeFactors, (if p ≤ R then x p else 1) := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h2, h3, hn⟩, h1⟩
  · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨⟨h3, h1⟩, h2⟩

/-- Split the Euler product at `R`. -/
theorem sdms_prod_split (R N : ℕ) (hRN : R ≤ N) (y : ℕ → ℝ) :
    ∏ p ∈ Nat.primesLE N, (1 + (if p ≤ R then y p else 1) / ((p : ℝ) - 1)) =
      (∏ p ∈ Nat.primesLE R, (1 + y p / ((p : ℝ) - 1))) *
        ∏ p ∈ (Nat.primesLE N).filter (fun p => R < p), ((p : ℝ) / ((p : ℝ) - 1)) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Nat.primesLE N) (fun p => p ≤ R)]
  congr 1
  · have hs : (Nat.primesLE N).filter (fun p => p ≤ R) = Nat.primesLE R := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1.trans hRN, h2⟩, h1⟩
    rw [hs]
    apply Finset.prod_congr rfl
    intro p hp
    rw [ite_eq_left (Nat.mem_primesLE.mp hp).1]
  · have hs : (Nat.primesLE N).filter (fun p => ¬ p ≤ R) =
        (Nat.primesLE N).filter (fun p => R < p) := by
      apply Finset.filter_congr
      intro p _
      exact not_le
    rw [hs]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.two_le
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [ite_eq_right (not_le.mpr (Finset.mem_filter.mp hp).2)]
    rw [eq_div_iff hne, add_mul, one_div, inv_mul_cancel₀ hne]
    ring

theorem pieceG_of (h1 : PieceG1) (h2 : PieceG2) (h3a : PieceG3a) (h3b : PieceG3b) : PieceG := by
  obtain ⟨C1, hC1, hG1⟩ := h1
  obtain ⟨C3, hC3, hG3a⟩ := h3a
  obtain ⟨C4, K, hC4, hG3b⟩ := h3b
  refine ⟨C1 * C3 * C4, K, by positivity, ?_⟩
  intro R N hR hRN A hA
  have hR1 : (1 : ℝ) < R := by exact_mod_cast (by omega : 1 < R)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hLpos : 0 < Real.log R := Real.log_pos hR1
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have hN2 : 2 ≤ N := le_trans hR hRN
  set L := Real.log R with hL
  set h : ℕ → ℝ := fun p => if p ≤ R then (mw A L p) ^ 4 else 1 with hh
  have h0 : ∀ p, 0 ≤ h p := by
    intro p
    simp only [hh]
    split_ifs
    · exact pow_nonneg (sdms_mw_nonneg hA hLpos.le p) 4
    · norm_num
  have h16 : ∀ p, h p ≤ 16 := by
    intro p
    simp only [hh]
    split_ifs
    · have h0' := sdms_mw_nonneg hA hLpos.le p
      have h2' := sdms_mw_le_two A L p
      calc (mw A L p) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ h0' h2' 4
        _ = 16 := by norm_num
    · norm_num
  have hrw : ∀ n ∈ Icc 1 N, ∏ p ∈ (Nat.primesLE R).filter (fun p => p ∣ n), (mw A L p) ^ 4 =
      ∏ p ∈ n.primeFactors, h p := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    exact sdms_prod_filter_dvd R n hn0 (fun p => (mw A L p) ^ 4)
  rw [Finset.sum_congr rfl hrw]
  have hP3a := hG3a R N hR hRN
  have hP3b := hG3b R hR A hA
  have hnn1 : 0 ≤ ∏ p ∈ Nat.primesLE R, (1 + (mw A L p) ^ 4 / ((p : ℝ) - 1)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : 0 ≤ (mw A L p) ^ 4 / ((p : ℝ) - 1) :=
      div_nonneg (pow_nonneg (sdms_mw_nonneg hA hLpos.le p) 4) (by linarith)
    linarith
  have hnn2 : 0 ≤ ∏ p ∈ (Nat.primesLE N).filter (fun p => R < p), ((p : ℝ) / ((p : ℝ) - 1)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.two_le
    exact div_nonneg (by linarith) (by linarith)
  have hpre : 0 ≤ C1 * (N : ℝ) / Real.log N := by positivity
  calc ∑ n ∈ Icc 1 N, ∏ p ∈ n.primeFactors, h p
      ≤ C1 * N / Real.log N * ∑ m ∈ Icc 1 N, (∏ p ∈ m.primeFactors, h p) / m :=
        hG1 h h0 h16 N hN2
    _ ≤ C1 * N / Real.log N * ∏ p ∈ Nat.primesLE N, (1 + h p / ((p : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (h2 h h0 N) hpre
    _ = C1 * N / Real.log N * ((∏ p ∈ Nat.primesLE R, (1 + (mw A L p) ^ 4 / ((p : ℝ) - 1))) *
          ∏ p ∈ (Nat.primesLE N).filter (fun p => R < p), ((p : ℝ) / ((p : ℝ) - 1))) := by
        rw [← sdms_prod_split R N hRN (fun p => (mw A L p) ^ 4)]
    _ ≤ C1 * N / Real.log N * ((C4 * (1 + A) ^ K) * (C3 * Real.log N / L)) := by
        apply mul_le_mul_of_nonneg_left _ hpre
        exact mul_le_mul hP3b hP3a hnn2 (by positivity)
    _ = C1 * C3 * C4 * N / L * (1 + A) ^ K := by
        field_simp

end GBLin.ShiftDisp

end

/- ShiftDispFourth -/
section

/-! #2753, `selberg.md` §4, equation (5) with `k = 2`: assembly of the fourth-moment bound
`∑_{1 ≤ n ≤ N} |B(n)|^4 ≪ N (log N)^3` from the interface pieces of `ShiftDispDefs`. -/

namespace GBLin.ShiftDisp
open Finset MeasureTheory
open scoped ContDiff

/-- `G_v(n)`-type damped product over a finite set of primes. -/
noncomputable def sdfG (L : ℝ) (S : Finset ℕ) (v : ℝ) : ℝ :=
  ∏ p ∈ S, mw (2 * Real.pi * |v|) L p

theorem sdf_mw_nonneg {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (p : ℕ) : 0 ≤ mw A L p := by
  unfold mw
  exact le_min (by norm_num) (div_nonneg (mul_nonneg hA (Real.log_natCast_nonneg p)) hL)

theorem sdfG_nonneg {L : ℝ} (hL : 0 ≤ L) (S : Finset ℕ) (v : ℝ) : 0 ≤ sdfG L S v :=
  prod_nonneg fun p _ => sdf_mw_nonneg (by positivity) hL p

theorem sdfG_le {L : ℝ} (hL : 0 ≤ L) (S : Finset ℕ) (v : ℝ) : sdfG L S v ≤ 2 ^ S.card := by
  unfold sdfG
  calc ∏ p ∈ S, mw (2 * Real.pi * |v|) L p ≤ ∏ _p ∈ S, (2 : ℝ) :=
        prod_le_prod₀ (fun p _ => sdf_mw_nonneg (by positivity) hL p) (fun p _ => min_le_left _ _)
    _ = 2 ^ S.card := prod_const 2

theorem sdfG_cont (L : ℝ) (S : Finset ℕ) : Continuous (sdfG L S) := by
  unfold sdfG mw
  exact continuous_finsetProd _ fun p _ => continuous_const.min
    (((continuous_const.mul continuous_abs).mul continuous_const).div_const _)

theorem sdf_integrable_mul {ψ : ℝ → ℂ} (hψn : Integrable (fun v => ‖ψ v‖)) {g : ℝ → ℝ}
    (hg : Continuous g) {c : ℝ} (hgc : ∀ v, |g v| ≤ c) :
    Integrable (fun v => ‖ψ v‖ * g v) :=
  hψn.mul_bdd hg.aestronglyMeasurable (Filter.Eventually.of_forall fun v => by
    rw [Real.norm_eq_abs]; exact hgc v)

theorem fourthMoment_of (hA : PieceA) (hB : PieceB) (hC : PieceC) (hD : PieceD) (hE : PieceE)
    (hF : PieceF) (hG : PieceG) (hH : PieceH) : FourthMoment := by
  intro u hu hsupp hu1
  obtain ⟨ψ, hψc, hψint, hψrep⟩ := hC u hu hsupp
  obtain ⟨CG, K, hCG, hGb⟩ := hG
  obtain ⟨CH, hCH, hHb⟩ := hH
  have hψn : Integrable (fun v => ‖ψ v‖) := by simpa using hψint 0
  have hψi : Integrable ψ := (integrable_norm_iff hψc.aestronglyMeasurable).mp hψn
  set K0 : ℝ := ∫ v, ‖ψ v‖ with hK0
  set JK : ℝ := ∫ v, ‖ψ v‖ * (1 + |v|) ^ K with hJK
  have hK0n : 0 ≤ K0 := integral_nonneg fun v => norm_nonneg _
  have hJKn : 0 ≤ JK :=
    integral_nonneg fun v => mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) _)
  refine ⟨CH ^ 4 * K0 ^ 3 * (CG * (2 * Real.pi) ^ K * JK), ?_⟩
  intro N R hR hRN
  have hR1 : (1 : ℝ) < R := by exact_mod_cast (by omega : 1 < R)
  have hLpos : 0 < Real.log R := Real.log_pos hR1
  have hLN : Real.log R ≤ Real.log N :=
    Real.log_le_log (by positivity) (by exact_mod_cast hRN)
  set L := Real.log R with hL
  set P := Nat.primesLE R with hP
  set M : ℝ := ∏ p ∈ P, ((p : ℝ) / ((p : ℝ) - 1)) with hM
  have hPprime : ∀ p ∈ P, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp hp).2
  have hMn : 0 ≤ M := prod_nonneg fun p hp => by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hPprime p hp).two_le
    exact div_nonneg (by linarith) (by linarith)
  have hGabs : ∀ (S : Finset ℕ) (v : ℝ), |sdfG L S v| ≤ 2 ^ S.card := fun S v => by
    rw [abs_of_nonneg (sdfG_nonneg hLpos.le S v)]; exact sdfG_le hLpos.le S v
  have hGabs4 : ∀ (S : Finset ℕ) (v : ℝ), |sdfG L S v ^ 4| ≤ (2 ^ S.card) ^ 4 := fun S v => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hGabs S v) 4
  -- pointwise bound for `|B(n)|`
  have hstep : ∀ n ∈ Icc 1 N,
      |Bsum u R n| ≤ M * ∫ v, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have h1 : Bsum u R n =
        ∑ T ∈ P.powerset, (∏ p ∈ T, aloc p n) * u ((∑ p ∈ T, Real.log p) / L) := by
      rw [← hB R hR u hu1 (fun T => ∏ p ∈ T, aloc p n)]
      unfold Bsum
      apply sum_congr rfl
      intro q _
      by_cases hsq : Squarefree q
      · rw [ite_eq_left hsq, ← hA q n hn1 hsq]
        ring
      · rw [ite_eq_right hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp
    have h2 := hD u ψ hψi hψrep P L (fun p => aloc p n)
    rw [← h1] at h2
    have hcont : Continuous (fun v => M * sdfG L (P.filter (fun p => p ∣ n)) v) :=
      continuous_const.mul (sdfG_cont L (P.filter (fun p => p ∣ n)))
    have hint : Integrable (fun v => ‖ψ v‖ * (M * sdfG L (P.filter (fun p => p ∣ n)) v)) := by
      refine sdf_integrable_mul hψn hcont
        (c := M * 2 ^ (P.filter (fun p => p ∣ n)).card) fun v => ?_
      rw [abs_mul, abs_of_nonneg hMn]
      exact mul_le_mul_of_nonneg_left (hGabs _ v) hMn
    calc |Bsum u R n| = ‖((Bsum u R n : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖∫ v : ℝ, ψ v * ∏ p ∈ P, (1 + ((aloc p n : ℝ) : ℂ) * ee (v * (Real.log p / L)))‖ := by
          rw [h2]
      _ ≤ ∫ v, ‖ψ v‖ * (M * sdfG L (P.filter (fun p => p ∣ n)) v) := by
          refine norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun v => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hE P hPprime n v L hLpos) (norm_nonneg _)
      _ = M * ∫ v, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v := by
          rw [← integral_const_mul]
          congr 1
          funext v
          ring
  -- fourth power via Hölder
  have hstep4 : ∀ n ∈ Icc 1 N, |Bsum u R n| ^ 4 ≤
      M ^ 4 * (K0 ^ 3 * ∫ v, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v ^ 4) := by
    intro n hn
    have hI := hF (fun v => ‖ψ v‖) (sdfG L (P.filter (fun p => p ∣ n)))
      (fun v => norm_nonneg _) (sdfG_nonneg hLpos.le _) hψn (sdfG_cont L _)
      ⟨_, sdfG_le hLpos.le _⟩
    have hIn : 0 ≤ ∫ v, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v :=
      integral_nonneg fun v => mul_nonneg (norm_nonneg _) (sdfG_nonneg hLpos.le _ v)
    calc |Bsum u R n| ^ 4 ≤ (M * ∫ v, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v) ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) (hstep n hn) 4
      _ = M ^ 4 * (∫ v, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v) ^ 4 := by ring
      _ ≤ M ^ 4 * (K0 ^ 3 * ∫ v, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v ^ 4) :=
          mul_le_mul_of_nonneg_left hI (pow_nonneg hMn 4)
  -- integrability of the summands
  have hintn : ∀ n ∈ Icc 1 N,
      Integrable (fun v => ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v ^ 4) := fun n _ =>
    sdf_integrable_mul hψn ((sdfG_cont L _).pow 4) (hGabs4 _)
  -- the multiplicative mean
  have hmean : ∀ v : ℝ, ∑ n ∈ Icc 1 N, sdfG L (P.filter (fun p => p ∣ n)) v ^ 4 ≤
      CG * N / L * (2 * Real.pi) ^ K * (1 + |v|) ^ K := by
    intro v
    have h0 : 0 ≤ 2 * Real.pi * |v| := by positivity
    have hb := hGb R N hR hRN (2 * Real.pi * |v|) h0
    have hpow : ∀ n ∈ Icc 1 N, sdfG L (P.filter (fun p => p ∣ n)) v ^ 4 =
        ∏ p ∈ (Nat.primesLE R).filter (fun p => p ∣ n), (mw (2 * Real.pi * |v|) (Real.log R) p) ^ 4 :=
      fun n _ => by unfold sdfG; rw [prod_pow]
    rw [sum_congr rfl hpow]
    refine hb.trans ?_
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hbase : 1 + 2 * Real.pi * |v| ≤ 2 * Real.pi * (1 + |v|) := by
      nlinarith [abs_nonneg v]
    have hcoef : 0 ≤ CG * N / L := by positivity
    calc CG * N / Real.log R * (1 + 2 * Real.pi * |v|) ^ K
        ≤ CG * N / L * (2 * Real.pi * (1 + |v|)) ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase K) hcoef
      _ = CG * N / L * (2 * Real.pi) ^ K * (1 + |v|) ^ K := by rw [mul_pow]; ring
  have hsumint : ∫ v, ∑ n ∈ Icc 1 N, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v ^ 4 ≤
      CG * N / L * (2 * Real.pi) ^ K * JK := by
    have hJint : Integrable (fun v => ‖ψ v‖ * (1 + |v|) ^ K) := hψint K
    calc ∫ v, ∑ n ∈ Icc 1 N, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v ^ 4
        ≤ ∫ v, CG * N / L * (2 * Real.pi) ^ K * (‖ψ v‖ * (1 + |v|) ^ K) := by
          refine integral_mono (integrable_finsetSum _ hintn) (hJint.const_mul _) fun v => ?_
          simp only
          rw [← mul_sum]
          calc ‖ψ v‖ * ∑ n ∈ Icc 1 N, sdfG L (P.filter (fun p => p ∣ n)) v ^ 4
              ≤ ‖ψ v‖ * (CG * N / L * (2 * Real.pi) ^ K * (1 + |v|) ^ K) :=
                mul_le_mul_of_nonneg_left (hmean v) (norm_nonneg _)
            _ = CG * N / L * (2 * Real.pi) ^ K * (‖ψ v‖ * (1 + |v|) ^ K) := by ring
      _ = CG * N / L * (2 * Real.pi) ^ K * JK := integral_const_mul _ _
  have hMb : M ≤ CH * L := hHb R hR
  calc ∑ n ∈ Icc 1 N, |Bsum u R n| ^ 4
      ≤ ∑ n ∈ Icc 1 N, M ^ 4 * (K0 ^ 3 * ∫ v, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v ^ 4) :=
        sum_le_sum hstep4
    _ = M ^ 4 * K0 ^ 3 * ∫ v, ∑ n ∈ Icc 1 N, ‖ψ v‖ * sdfG L (P.filter (fun p => p ∣ n)) v ^ 4 := by
        rw [integral_finsetSum _ hintn, mul_sum]
        apply sum_congr rfl
        intro n _
        ring
    _ ≤ M ^ 4 * K0 ^ 3 * (CG * N / L * (2 * Real.pi) ^ K * JK) :=
        mul_le_mul_of_nonneg_left hsumint (by positivity)
    _ ≤ (CH * L) ^ 4 * K0 ^ 3 * (CG * N / L * (2 * Real.pi) ^ K * JK) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hMn hMb 4) (by positivity)
    _ = CH ^ 4 * K0 ^ 3 * (CG * (2 * Real.pi) ^ K * JK) * N * L ^ 3 := by
        field_simp
    _ ≤ CH ^ 4 * K0 ^ 3 * (CG * (2 * Real.pi) ^ K * JK) * N * Real.log N ^ 3 := by
        apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLpos.le hLN 3) (by positivity)

end GBLin.ShiftDisp

end

/- ShiftDispFinal -/
section

/-! #2753, `scouts/round29/siegelone/selberg.md` §4, equation (5) for `B`, `k = 2`:
`∑_{1 ≤ n ≤ N} |B(n)|^4 ≪ N (log N)^3` for
`B(n) = ∑_{1 ≤ q ≤ R} μ(q) c_q(n) u(log q / log R) / φ(q)` (integer Ramanujan sum `c_q`),
`u` smooth, compactly supported, `u = 0` on `[1, ∞)`, uniformly in `2 ≤ R ≤ N`; in particular for
`R = ⌊N^0.2857⌋` and for any `N^0.28 ≤ R ≤ N`. Route: Fourier inversion of `u` (Schwartz),
Euler-product factorisation, Hölder, Halberstam–Richert log trick, Euler product, and Mertens
(via `BinaryShiftOrderTail`, adapted from PrimeNumberTheoremAnd / erdos-straus-lean). -/

namespace GBLin.ShiftDisp
open Finset
open scoped ContDiff


/-- Equation (5) with `k = 2`, uniformly in `2 ≤ R ≤ N`. -/
theorem fourthMoment : FourthMoment :=
  fourthMoment_of pieceA pieceB pieceC pieceD pieceE pieceF
    (pieceG_of pieceG1 pieceG2 pieceG3a pieceG3b) pieceH

theorem sdfin_two_le_rpow {N : ℕ} (hN : 16 ≤ N) {θ : ℝ} (hθ : 1 / 4 ≤ θ) :
    (2 : ℝ) ≤ (N : ℝ) ^ θ := by
  have h16 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hN' : (16 : ℝ) ≤ N := by exact_mod_cast hN
  calc (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := h16.symm
    _ ≤ (16 : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ
    _ ≤ (N : ℝ) ^ θ := Real.rpow_le_rpow (by norm_num) hN' (by linarith)

theorem fourthMoment_range_of (hM : FourthMoment) (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (h1 : ∀ x : ℝ, 1 ≤ x → u x = 0) :
    ∃ C : ℝ, ∀ N R : ℕ, 16 ≤ N → (N : ℝ) ^ (0.28 : ℝ) ≤ R → R ≤ N →
      ∑ n ∈ Icc 1 N, |Bsum u R n| ^ 4 ≤ C * N * Real.log N ^ 3 := by
  obtain ⟨C, hC⟩ := hM u hu hc h1
  refine ⟨C, fun N R hN hNR hRN => hC N R ?_ hRN⟩
  have h2 := sdfin_two_le_rpow hN (θ := 0.28) (by norm_num)
  have : (2 : ℝ) ≤ R := h2.trans hNR
  exact_mod_cast this

theorem fourthMoment_fixed_of (hM : FourthMoment) (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (h1 : ∀ x : ℝ, 1 ≤ x → u x = 0) :
    ∃ C : ℝ, ∀ N : ℕ, 16 ≤ N →
      ∑ n ∈ Icc 1 N, |Bsum u ⌊(N : ℝ) ^ (0.2857 : ℝ)⌋₊ n| ^ 4 ≤ C * N * Real.log N ^ 3 := by
  obtain ⟨C, hC⟩ := hM u hu hc h1
  refine ⟨C, fun N hN => hC N _ ?_ ?_⟩
  · have h2 := sdfin_two_le_rpow hN (θ := 0.2857) (by norm_num)
    exact Nat.le_floor (by exact_mod_cast h2)
  · apply Nat.floor_le_of_le
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    calc (N : ℝ) ^ (0.2857 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = N := Real.rpow_one _

/-- Range form: any `N^0.28 ≤ R ≤ N`. -/
theorem fourthMoment_range (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (h1 : ∀ x : ℝ, 1 ≤ x → u x = 0) :
    ∃ C : ℝ, ∀ N R : ℕ, 16 ≤ N → (N : ℝ) ^ (0.28 : ℝ) ≤ R → R ≤ N →
      ∑ n ∈ Icc 1 N, |Bsum u R n| ^ 4 ≤ C * N * Real.log N ^ 3 :=
  fourthMoment_range_of fourthMoment u hu hc h1

/-- Fixed form: `R = ⌊N^0.2857⌋`. -/
theorem fourthMoment_fixed (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (h1 : ∀ x : ℝ, 1 ≤ x → u x = 0) :
    ∃ C : ℝ, ∀ N : ℕ, 16 ≤ N →
      ∑ n ∈ Icc 1 N, |Bsum u ⌊(N : ℝ) ^ (0.2857 : ℝ)⌋₊ n| ^ 4 ≤ C * N * Real.log N ^ 3 :=
  fourthMoment_fixed_of fourthMoment u hu hc h1

end GBLin.ShiftDisp

end
