import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SieveKernel
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.PrimeBands

/-! Local probabilities at the primes left after the fixed congruences.
The estimate for the logarithm adapts Disc47.EulerProduct (Apache-2.0).
We keep the exact finite Euler product in the normalization. -/
open Finset Filter Real Topology Mine41
open scoped Classical
noncomputable section
namespace Disc35

theorem freq_product (d : Finset Idl) :
    coeff freq d = 1 / ∏ p ∈ d, (massN p - 1) := by
  simp only [coeff,freq,one_div,prod_inv_distrib]

namespace Sieve
variable {p : Idl} {s d : Finset Idl} {B L M : ℝ}

theorem Primes.regular (hs : Primes s) : Regular freq s := by
  intro p hp
  have h : (3:ℝ) ≤ massN p := by
    unfold massN
    exact_mod_cast (show 3 ≤ p.absNorm from norm_large (hs p hp))
  exact ⟨(freq_pos (hs p hp)).le,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem Primes.coeff_pos (hs : Primes s) : 0 < coeff freq s :=
  prod_pos fun _ hp => freq_pos (hs _ hp)

theorem band_primes (B L : ℝ) : Primes (primeBand B L) :=
  fun _ hp => (mem_primeBand.mp hp).1

theorem band_subset {B' L' : ℝ} (hb : B ≤ B') (hl : L' ≤ L) :
    primeBand B' L' ⊆ primeBand B L := by
  intro p hp
  obtain ⟨pp,h₁,h₂⟩ := mem_primeBand.mp hp
  exact mem_primeBand.mpr ⟨pp,hb.trans_lt h₁,h₂.trans hl⟩

theorem band_empty (h : L ≤ B) : primeBand B L = ∅ :=
  eq_empty_of_forall_notMem fun _ hp =>
    (mem_primeBand.mp hp).2.1.not_ge ((mem_primeBand.mp hp).2.2.trans h)

theorem freq_le_double {p : Idl} (hp : Prime p) : freq p ≤ 2 * invN p := by
  have h := (Primes.regular (s:={p}) (by simpa [Primes])) p (mem_singleton_self p)
  rw [freq_split hp]
  exact mul_le_mul_of_nonneg_right (by linarith [h.2]) (one_div_nonneg.mpr (massN_pos hp.ne_zero).le)

theorem freq_small (hp : p ∈ primeBand B L) : freq p ≤ 2 * exp (-B) := by
  obtain ⟨hp,hb,_⟩ := mem_primeBand.mp hp
  refine (freq_le_double hp).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [invN,one_div,exp_neg]
  exact inv_anti₀ (exp_pos B) ((lt_log_iff_exp_lt (massN_pos hp.ne_zero)).mp hb).le

theorem log_local {x : ℝ} (h : x ≤ 1/2) :
    x ≤ -log (1-x) ∧ -log (1-x) ≤ (1+2*x)*x := by
  have hp : 0 < 1-x := by linarith
  have hb := one_sub_inv_le_log_of_pos hp
  have hu : (1-x)⁻¹ ≤ 1+(1+2*x)*x := by
    rw [← one_div,div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2*x by linarith)]
  constructor <;> linarith [log_le_sub_one_of_pos hp]

def euler (B L : ℝ) := V freq (primeBand B L)

theorem euler_pos (B L : ℝ) : 0 < euler B L := (band_primes B L).regular.V_pos

theorem euler_le (B L : ℝ) : euler B L ≤ 1 := (band_primes B L).regular.V_le_one

theorem log_est (B L : ℝ) {δ : ℝ} (hd : ∀ i ∈ primeBand B L, freq i ≤ δ) :
    (∑ i ∈ primeBand B L, freq i) ≤ -log (euler B L) ∧
    -log (euler B L) ≤ (1+2*δ)*(∑ i ∈ primeBand B L, freq i) := by
  have h := (band_primes B L).regular
  rw [euler,V,log_prod (fun _ hi => (h.pos hi).ne'),← sum_neg_distrib,mul_sum]
  constructor
  · exact sum_le_sum fun i hi => (log_local (h i hi).2).1
  exact sum_le_sum fun i hi => (log_local (h i hi).2).2.trans
    (mul_le_mul_of_nonneg_right (by linarith [hd i hi]) (h i hi).1)

theorem sum_coeff (hs : Primes s) :
    ∑ d ∈ s.powerset, coeff freq d ≤ (V freq s)⁻¹ := by
  rw [V,← prod_inv_distrib]
  simp only [coeff,← prod_one_add]
  apply prod_le_prod₀ (fun _ hp => add_nonneg zero_le_one (freq_pos (hs _ hp)).le)
  intro p hp
  rw [← one_div,le_div_iff₀ (hs.regular.pos hp)]
  nlinarith [sq_nonneg (freq p)]

/-- Simultaneously for all levels above a fixed threshold. -/
def Mild (B : ℝ) : Prop := ∀ L : ℝ, 1 ≤ L → (euler B L)⁻¹ ≤ L^8

theorem mild : ∀ᶠ B in atTop, Mild B := by
  obtain ⟨A,hA,h⟩ := prime_band_uniform (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop (exp 1)] with B hb hb' L hl
  by_cases ht : L ≤ B
  · rw [euler,band_empty ht,V,prod_empty,inv_one]
    exact one_le_pow₀ hl
  have hbl := le_of_not_ge ht
  have hp := (band_primes B L).regular
  have he := (log_est B L (δ:=1/2) (fun i hi => (hp i hi).2)).2
  have hd : (∑ p ∈ primeBand B L, freq p) ≤ 2 * ∑ p ∈ primeBand B L, invN p := by
    rw [mul_sum]
    exact sum_le_sum fun p hp => freq_le_double (band_primes B L p hp)
  have hu := (abs_le.mp (h B L hb hbl)).2
  have hL := zero_lt_one.trans_le hl
  have hB : 0 < B := by linarith
  have hy := (le_log_iff_exp_le hB).mpr hb'
  rw [log_div hL.ne' hB.ne'] at hu
  rw [← log_le_log_iff (inv_pos.mpr (euler_pos ..)) (pow_pos hL _),log_inv,log_pow]
  push_cast
  linarith [log_nonneg hl]

theorem Mild.sum (h : Mild B) (hl : 1 ≤ L) :
    ∑ d ∈ (primeBand B L).powerset, coeff freq d ≤ L^8 :=
  (sum_coeff (band_primes B L)).trans (h L hl)

/-- All squarefree moduli supported away from the base, up to level 0.4999. -/
def budget (X : ℕ) : ℝ := 4999/10000 * log X

def level (B : ℝ) (X : ℕ) := cut ell (primeBand B (log X)) (budget X)

theorem mem_level {X : ℕ} : d ∈ level B X ↔
    d ⊆ primeBand B (log X) ∧ wt ell d ≤ budget X := mem_cut

theorem level_primes {X : ℕ} (hd : d ∈ level B X) : Primes d :=
  (band_primes _ _).sub (mem_level.mp hd).1

def cutoff (X : ℕ) : ℝ := 3 * logScale X

theorem cutoff_pos {X : ℕ} (hx : 1 < X) : 0 < cutoff X :=
  mul_pos (by norm_num) (logScale_pos hx)

theorem cutoff_le {X : ℕ} (hx : 1 < X) : cutoff X ≤ log X := by
  unfold cutoff logScale
  linarith [log_pos (show (1:ℝ) < X by exact_mod_cast hx)]

def survival (B : ℝ) (X : ℕ) := euler B (cutoff X)

end Sieve
end Disc35
end
