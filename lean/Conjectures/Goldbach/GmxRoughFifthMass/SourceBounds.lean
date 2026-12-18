import Conjectures.Goldbach.GmxRoughFifthMass.ZeroRows
import Conjectures.Goldbach.GmxRoughFifthMass.WeightCore

/-! Group removed prime powers by their base. Every fibre of Λ is bounded
by the divisor sum at the largest power of that base not exceeding n. -/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Source
open Finset Real GoldbachR581 AlcDirectBridge
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_sum vonMangoldt_le_log
  vonMangoldt_ne_zero_iff)

def z (n : ℕ) := exp (log n / 5)

lemma pow_le_z {p n : ℕ} (hn : 0 < n) (h : p^5 ≤ n) : (p:ℝ) ≤ z n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hz : z n ^ 5 = n := by
    rw [z,← Real.exp_nat_mul,show (5:ℕ)*(log n / 5) = log n by push_cast; ring,exp_log hn']
  by_contra! h'
  have hpos : 0 < z n := exp_pos _
  have hle : (p:ℝ)^5 ≤ n := by exact_mod_cast h
  exact (not_lt_of_ge hle) (hz ▸ pow_lt_pow_left₀ h' hpos.le (by decide : 5 ≠ 0))

lemma fibre_le {n p : ℕ} (hn : 0 < n) (s : Finset ℕ) (hs : ∀ b ∈ s, b ≤ n)
    (hp : ∀ b ∈ s, b.minFac = p) : (∑ b ∈ s, vonMangoldt b) ≤ log n := by
  have sub : s.filter (fun b => vonMangoldt b ≠ 0) ⊆ (p^(Nat.log p n)).divisors := by
    intro b hb
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    have hpow := vonMangoldt_ne_zero_iff.mp hb'
    have heq := hpow.minFac_pow_factorization_eq
    rw [hp b hb] at heq
    have hgt : 1 < p := by
      rw [← hp b hb]
      exact (Nat.minFac_prime (by rintro rfl; simp at hb')).one_lt
    have hlog := Nat.le_log_of_pow_le hgt (heq.le.trans (hs b hb))
    exact Nat.mem_divisors.mpr ⟨heq ▸ pow_dvd_pow p hlog, pow_ne_zero _ (by omega)⟩
  have hpos : 0 < p^(Nat.log p n) := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · exact pow_pos (by omega) _
  calc
    _ = ∑ b ∈ s with vonMangoldt b ≠ 0, vonMangoldt b := by
      rw [sum_filter]
      apply sum_congr rfl
      intro b _
      split
      · rfl
      · rename_i h; exact not_ne_iff.mp h
    _ ≤ ∑ b ∈ (p^(Nat.log p n)).divisors, vonMangoldt b :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ _ := by
      rw [vonMangoldt_sum]
      exact Real.log_le_log (by exact_mod_cast hpos)
        (by exact_mod_cast Nat.pow_log_le_self p hn.ne')

def removed (n : ℕ) := (Ico 1 n).filter (fun b => ¬ n < b.minFac^5)

lemma removed_sum {n : ℕ} (hn : 0 < n) :
    (∑ b ∈ removed n, vonMangoldt b) ≤ z n * log n := by
  have hmap : ∀ b ∈ removed n, b.minFac ∈ Icc 1 ⌊z n⌋₊ := by
    intro b hb
    obtain ⟨_,h⟩ := mem_filter.mp hb
    exact mem_Icc.mpr ⟨Nat.minFac_pos _, Nat.le_floor (pow_le_z hn (le_of_not_gt h))⟩
  rw [← sum_fiberwise_of_maps_to (g := Nat.minFac) hmap]
  calc
    _ ≤ ∑ _p ∈ Icc 1 ⌊z n⌋₊, log (n:ℝ) := by
      apply sum_le_sum
      intro p _
      apply fibre_le hn
      · intro b hb
        exact (mem_Ico.mp (mem_filter.mp (mem_filter.mp hb).1).1).2.le
      · exact fun b hb => (mem_filter.mp hb).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
      simp only [Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (exp_pos _).le) (log_natCast_nonneg n)

variable {m : ℕ} [NeZero m]
def term (n : ℕ) (χ : DirichletCharacter ℂ m) (b : ℕ) : ℂ :=
  ((vonMangoldt b * W ((b:ℝ)/n) : ℝ) : ℂ) * χ (b:ZMod m)

def full (n : ℕ) (χ : DirichletCharacter ℂ m) := ∑ b ∈ Ico 1 n, term n χ b

def rough (n : ℕ) (χ : DirichletCharacter ℂ m) :=
  ∑ b ∈ (Ico 1 n).filter (fun b => n < b.minFac^5), term n χ b

theorem deletion {n : ℕ} (hn : 0 < n) (χ : DirichletCharacter ℂ m) :
    ‖full n χ - rough n χ‖ ≤ 61/50*(z n * log n) := by
  have hd : full n χ - rough n χ = ∑ b ∈ removed n, term n χ b := by
    unfold full rough removed
    rw [← sum_filter_add_sum_filter_not (Ico 1 n) (fun b => n < b.minFac^5) (term n χ), add_sub_cancel_left]
  rw [hd]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ b ∈ removed n, (61/50)*vonMangoldt b := by
      apply sum_le_sum
      intro b hb
      have hu := (mem_Ico.mp (mem_filter.mp hb).1).2
      have hm : (b:ℝ)/n ∈ Set.Icc (0:ℝ) 1 :=
        ⟨by positivity,(div_le_one (by exact_mod_cast hn : (0:ℝ) < n)).mpr
          (by exact_mod_cast hu.le)⟩
      rw [term,norm_mul,Complex.norm_real,Real.norm_of_nonneg
        (mul_nonneg vonMangoldt_nonneg (W_nonneg hm))]
      have h1 := mul_le_mul_of_nonneg_left (norm_dirichletChar_le_one χ b)
        (mul_nonneg (vonMangoldt_nonneg (n := b)) (W_nonneg hm))
      have h2 := mul_le_mul_of_nonneg_left (W_le hm) (vonMangoldt_nonneg (n := b))
      linarith only [h1,h2]
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (removed_sum hn) (by norm_num)

theorem smoothing {n : ℕ} (hn : 0 < n) (χ : DirichletCharacter ℂ m) (h : ℝ → ℝ)
    (herr : ∀ b : ℕ, 2 ≤ b → b < n → |h (log b) - W ((b:ℝ)/n)| ≤ 1/(n:ℝ)^2)
    (hzero : ∀ b : ℕ, n ≤ b → h (log b) = 0) :
    ‖mangoldtSum χ h - full n χ‖ ≤ 1 := by
  have hms : mangoldtSum χ h = ∑ b ∈ Ico 1 n,
      (χ (b:ZMod m)*(vonMangoldt b:ℂ)) * (h (log b):ℂ) := by
    unfold mangoldtSum
    rw [tsum_eq_sum (s := Ico 1 n)]
    intro b hb
    rw [mem_Ico] at hb
    by_cases hb0 : b = 0
    · subst b; simp
    · simp [hzero b (by omega)]
  rw [hms,full,← sum_sub_distrib]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _b ∈ Ico 1 n, 1/(n:ℝ) := by
      apply sum_le_sum
      intro b hb
      obtain ⟨hb,hu⟩ := mem_Ico.mp hb
      by_cases hb1 : b = 1
      · subst b; simp [term]
      have he : (χ (b:ZMod m)*(vonMangoldt b:ℂ))*(h (log b):ℂ) - term n χ b =
          χ (b:ZMod m)*(vonMangoldt b:ℂ)*((h (log b) - W ((b:ℝ)/n) : ℝ):ℂ) := by
        unfold term; push_cast; ring
      have hvm : vonMangoldt b ≤ n := by
        have hlog := Real.log_le_log (show (0:ℝ) < b by exact_mod_cast hb)
          (show (b:ℝ) ≤ n by exact_mod_cast hu.le)
        exact vonMangoldt_le_log.trans (hlog.trans ((Real.log_le_sub_one_of_pos hn').trans
          (by linarith)))
      rw [he,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg vonMangoldt_nonneg,Real.norm_eq_abs]
      calc
        _ ≤ 1*(n:ℝ)*(1/(n:ℝ)^2) :=
          mul_le_mul (mul_le_mul (norm_dirichletChar_le_one χ b) hvm vonMangoldt_nonneg
            zero_le_one) (herr b (by omega) hu) (abs_nonneg _) (by positivity)
        _ = _ := by field_simp
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,mul_one_div,div_le_one hn']
      exact_mod_cast Nat.sub_le n 1

end Conjectures.Goldbach.GmxRoughFifthMass.Source
