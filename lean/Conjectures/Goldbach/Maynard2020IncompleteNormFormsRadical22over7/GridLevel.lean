import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.TruncatedMinorant
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.LevelComparison

/-! Rounding exponents after the initial sieve. -/
namespace RadicalSieve
open Finset Filter NumberField MaynardTruncated RadicalTypeI MaynardComparison MaynardStatement
open MaynardMaximal MaynardCell MaynardFrozenSeries
open scoped Classical Topology
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k θ M H z : ℕ} {a c l B τ δ : ℝ}
variable {A T : Finset (Ideal (𝓞 K))} {I : Ideal (𝓞 K)}

def ht (n H : ℕ) (P : Ideal (𝓞 K)) : ℝ :=
  (22/(n:ℝ)) * (Real.log P.absNorm / Real.log H)

def idx (n H : ℕ) (δ : ℝ) (P : Ideal (𝓞 K)) := ⌈ht n H P / δ⌉₊

def grid (n H : ℕ) (δ : ℝ) (P : Ideal (𝓞 K)) : ℝ :=
  (idx n H δ P:ℝ) * δ

def supp (H z : ℕ) (l : ℝ) (I : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  (pool K H z l).filter (fun P => P ∣ I)

def levelPow (n : ℕ) := level * (n:ℝ) / 22

theorem supp_sub (H z : ℕ) (l : ℝ) (I : Ideal (𝓞 K)) : supp H z l I ⊆ pool K H z l :=
  filter_subset ..

theorem supp_dvd (H z : ℕ) (l : ℝ) (I : Ideal (𝓞 K)) : modulus (supp H z l I) ∣ I :=
  (modulus_dvd_iff (supp_sub ..) _).mpr fun _ hp => (mem_filter.mp hp).2

theorem grid_nonneg (n H : ℕ) (hδ : 0 < δ) (P : Ideal (𝓞 K)) :
    0 ≤ grid n H δ P := mul_nonneg (Nat.cast_nonneg _) hδ.le

theorem ht_le_grid (n H : ℕ) (hδ : 0 < δ) (P : Ideal (𝓞 K)) :
    ht n H P ≤ grid n H δ P :=
  (div_le_iff₀ hδ).mp (Nat.le_ceil _)

theorem norm_pos (hI : I ≠ ⊥) : (0:ℝ) < I.absNorm :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI))

theorem ht_nonneg (n : ℕ) (hH : 1 < (H:ℝ)) (hI : I ≠ ⊥) : 0 ≤ ht n H I := by
  have hp : 1 ≤ (I.absNorm:ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero
    (Ideal.absNorm_eq_zero_iff.not.mpr hI))
  exact mul_nonneg (by positivity) (div_nonneg (Real.log_nonneg hp) (Real.log_pos hH).le)

theorem grid_lt (n : ℕ) (hH : 1 < (H:ℝ)) (hδ : 0 < δ) (hI : I ≠ ⊥) :
    grid n H δ I < ht n H I + δ := by
  have h := (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
    (div_nonneg (ht_nonneg n hH hI) hδ.le)) hδ)
  rw [add_mul,div_mul_cancel₀ _ hδ.ne',one_mul] at h
  exact h

theorem sum_ht (n H : ℕ) (hne : ∀ P ∈ A, P ≠ ⊥) :
    mass (ht n H) A = ht n H (modulus A) := by
  unfold mass ht modulus
  rw [← mul_sum,← sum_div, map_prod,Nat.cast_prod,Real.log_prod]
  exact fun P h => (norm_pos (hne P h)).ne'

theorem grid_bounds (n : ℕ) (hH : 1 < (H:ℝ)) (hδ : 0 < δ)
    (hne : ∀ P ∈ A, P ≠ ⊥) :
    ht n H (modulus A) ≤ mass (grid n H δ) A ∧
    mass (grid n H δ) A ≤ ht n H (modulus A) + (A.card:ℝ)*δ := by
  rw [← sum_ht n H hne]
  refine ⟨sum_le_sum fun P _ => ht_le_grid n H hδ P,?_⟩
  simpa only [mass,sum_add_distrib,sum_const,nsmul_eq_mul] using
    (sum_le_sum (s:=A) (fun P hp => (grid_lt n hH hδ (hne P hp)).le))

theorem ht_le_iff (hn : 0 < n) (hH : 1 < (H:ℝ)) (hI : I ≠ ⊥) (t : ℝ) :
    ht n H I ≤ t ↔ (I.absNorm:ℝ) ≤ (H:ℝ)^(t*n/22) := by
  have h := zero_lt_one.trans hH
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← Real.log_le_log_iff (norm_pos hI) (Real.rpow_pos_of_pos h _), Real.log_rpow h]
  unfold ht
  field_simp [Real.log_pos hH]

theorem le_ht_iff (hn : 0 < n) (hH : 1 < (H:ℝ)) (hI : I ≠ ⊥) (t : ℝ) :
    t ≤ ht n H I ↔ (H:ℝ)^(t*n/22) ≤ I.absNorm := by
  have h := zero_lt_one.trans hH
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos h _) (norm_pos hI), Real.log_rpow h]
  unfold ht
  field_simp [Real.log_pos hH]

theorem sieve_divSum (hn : 0 < n) (hH : 1 < (H:ℝ)) (hδ : 0 < δ)
    (l : ℝ) (hcop : (primorial z).Coprime I.absNorm) :
    sieve (grid n H δ) (supp H z l I) =
      divSum H z l (levelPow n) (coeff (grid n H δ)) I := by
  unfold sieve divSum
  rw [if_pos hcop]
  symm
  apply sum_subset
  · intro T ht
    obtain ⟨hs,hd⟩ := mem_filter.mp ht
    have he := mem_powerset.mp (mem_filter.mp hs).1
    exact mem_powerset.mpr fun P hp => mem_filter.mpr
      ⟨he hp,(modulus_dvd_iff he _).mp hd P hp⟩
  intro T ht hu
  have he := mem_powerset.mp ht
  have hs := he.trans (supp_sub ..)
  apply if_neg
  intro hm
  apply hu
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hs,?_⟩,
    (modulus_dvd_iff hs _).mpr (fun _ hp => (mem_filter.mp (he hp)).2)⟩
  have h := (grid_bounds n hH hδ (A:=T) fun _ hp => (mem_pool.mp (hs hp)).1).1
  exact (ht_le_iff hn hH (modulus_ne_zero hs) level).mp (h.trans hm)

def roughWeight (n H z : ℕ) (l δ : ℝ) (I : Ideal (𝓞 K)) :=
  if (primorial z).Coprime I.absNorm then sieve (grid n H δ) (supp H z l I) else 0

theorem roughWeight_eq (hn : 0 < n) (hH : 1 < (H:ℝ)) (hδ : 0 < δ)
    (z : ℕ) (l : ℝ) (I : Ideal (𝓞 K)) :
    roughWeight n H z l δ I = divSum H z l (levelPow n) (coeff (grid n H δ)) I := by
  by_cases h : (primorial z).Coprime I.absNorm
  · rw [roughWeight,if_pos h,sieve_divSum hn hH hδ l h]
  rw [roughWeight,if_neg h,divSum,if_neg h]

theorem level_good (hn : 0 < n) (hkn : 22*k ≤ 7*n) :
    0 < levelPow n ∧ levelPow n < ((n-k:ℕ):ℝ) := by
  have hk : k ≤ n := by omega
  rw [Nat.cast_sub hk]
  have h : 22*(k:ℝ) ≤ 7*n := by exact_mod_cast hkn
  have h' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold levelPow level
  constructor <;> linarith

theorem weight_small (hn : 0<n) (hkn : 22*k ≤ 7*n) (hk : 1 ≤ k)
    (e : RationalOrder n θ ≃ₐ[ℚ] K) (hθpos : 0<θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    {b : Fin (n-k) → Fin M} (ha : 0<a) (hac : a<c)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (l ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ᶠ H : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
      |∑ I ∈ window K n a c H, roughWeight n H ⌊(H:ℝ)^τ⌋₊ l δ I *
        discrepancy hn e b a c H I| < ε * scale (n-k) H := by
  obtain ⟨hB,hBm⟩ := level_good hn hkn
  filter_upwards [levelTotal_arbitrarily_small hn (by omega : 2 ≤ n-k)
    e hθpos hθ ha hac hband hB hBm l (ε/16385) (by positivity)] with τ hτ
  filter_upwards [hτ,eventually_gt_atTop (1:ℕ)] with H hh hH
  intro δ hδ
  have hh' : 1 < (H:ℝ) := by exact_mod_cast hH
  simp_rw [roughWeight_eq hn hh' hδ]
  have hs : 0 < scale (n-k) H :=
    div_pos (pow_pos (zero_lt_one.trans hh') _) (Real.log_pos hh')
  apply lt_of_le_of_lt (divSum_bound _ _ _ _ _ _
    (C:=16385) (fun _ _ => coeff_abs fun _ _ => grid_nonneg n H hδ _))
  have he := (div_lt_iff₀ hs).mp hh
  linarith only [he]

end
end RadicalSieve
