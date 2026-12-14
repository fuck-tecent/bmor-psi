import Conjectures.PlanarJacobian.RedAsymptoticCurveSingularParametrizations.AbhyankarMohGap

noncomputable section

namespace AsymCurve

open MvPolynomial

/-! ### Lemma 3(a): GCD sequence, `z`-degrees, injectivity mod `n`, and Bezout surjectivity -/

def zDegStd (n : ℕ) (m : ℕ → ℤ) (a : ℕ → ℕ) (k : ℕ) (i : ℤ) (idx : ℕ) : ℤ :=
  i * (n : ℤ) + ∑ l ∈ Finset.range (k + 1), (digitRadix a idx l : ℤ) * m l

lemma degRadix_mul_d {n : ℕ} {d a : ℕ → ℕ} {k : ℕ}
    (hd0 : d 0 ∣ n) (ha0 : a 0 = n / d 0)
    (hd_step : ∀ l < k, d (l + 1) ∣ d l ∧ a (l + 1) = d l / d (l + 1)) :
    degRadix a (k + 1) * d k = n := by
  induction k with
  | zero =>
    simp only [degRadix, one_mul, ha0]
    exact Nat.div_mul_cancel hd0
  | succ k ih =>
    have ihk := ih (fun l hl => hd_step l (Nat.lt_succ_of_lt hl))
    obtain ⟨hdvd, ha_eq⟩ := hd_step k (Nat.lt_succ_self k)
    change degRadix a (k + 1) * a (k + 1) * d (k + 1) = n
    rw [mul_assoc, ha_eq, Nat.div_mul_cancel hdvd, ihk]

lemma zDegStd_dvd_d {n : ℕ} {m : ℕ → ℤ} {d a : ℕ → ℕ} {k : ℕ}
    (hdn : (d k : ℤ) ∣ (n : ℤ)) (hdm : ∀ l ≤ k, (d k : ℤ) ∣ m l) (i : ℤ) (idx : ℕ) :
    (d k : ℤ) ∣ zDegStd n m a k i idx := by
  unfold zDegStd
  refine dvd_add (dvd_mul_of_dvd_right hdn i) ?_
  apply Finset.dvd_sum
  intro l hl
  exact dvd_mul_of_dvd_right (hdm l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))) _

lemma zDegStd_inj_mod_n {n : ℕ} {m : ℕ → ℤ} {d a : ℕ → ℕ} {k : ℕ}
    (hd_pos : ∀ l ≤ k, 0 < d l)
    (hd0 : d 0 = Nat.gcd n (m 0).natAbs ∧ a 0 = n / d 0)
    (hd_step : ∀ l < k, d (l + 1) = Nat.gcd (d l) (m (l + 1)).natAbs ∧ a (l + 1) = d l / d (l + 1))
    {idx₁ idx₂ : ℕ} (h1 : idx₁ < degRadix a (k + 1)) (h2 : idx₂ < degRadix a (k + 1))
    (hmod : (n : ℤ) ∣ zDegStd n m a k 0 idx₁ - zDegStd n m a k 0 idx₂) :
    idx₁ = idx₂ := by
  have hn_pos : 0 < n := by
    have hDn : degRadix a (k + 1) * d k = n := degRadix_mul_d (hd0.1 ▸ Nat.gcd_dvd_left _ _) hd0.2
      (fun l hl => ⟨(hd_step l hl).1 ▸ Nat.gcd_dvd_left _ _, (hd_step l hl).2⟩)
    have hDpos : 0 < degRadix a (k + 1) := by omega
    have hdkpos : 0 < d k := hd_pos k (le_refl k)
    nlinarith
  have ha_pos : ∀ l ≤ k, 0 < a l := by
    intro l hl
    cases l with
    | zero =>
      rw [hd0.2]
      have hdvd : d 0 ∣ n := hd0.1 ▸ Nat.gcd_dvd_left _ _
      exact Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) (hd_pos 0 (Nat.zero_le k))
    | succ l =>
      obtain ⟨hgcd, ha_eq⟩ := hd_step l (by omega)
      rw [ha_eq]
      exact Nat.div_pos (Nat.le_of_dvd (hd_pos l (by omega)) (hgcd ▸ Nat.gcd_dvd_left _ _))
        (hd_pos (l + 1) hl)
  -- Show digitRadix a idx₁ l = digitRadix a idx₂ l for all l ≤ k by downward induction!
  have hdig_eq : ∀ r ≤ k + 1, ∀ l, k + 1 - r ≤ l → l ≤ k → digitRadix a idx₁ l = digitRadix a idx₂ l := by
    intro r
    induction r with
    | zero => intro _ l h1' h2'; omega
    | succ r ih =>
      intro hr l hl1 hl2
      by_cases hlt : k + 1 - r ≤ l
      · exact ih (by omega) l hlt hl2
      · have hl_eq : l = k - r := by omega
        subst hl_eq
        set l₀ := k - r
        have hprev_dvd : (if l₀ = 0 then (n : ℤ) else (d (l₀ - 1) : ℤ)) ∣
            ((digitRadix a idx₁ l₀ : ℤ) - (digitRadix a idx₂ l₀ : ℤ)) * m l₀ := by
          have hdvd_n : (if l₀ = 0 then (n : ℤ) else (d (l₀ - 1) : ℤ)) ∣ (n : ℤ) := by
            split_ifs with hz
            · exact dvd_refl _
            · exact_mod_cast (by
                have hchain : ∀ j ≤ k, d j ∣ n := by
                  intro j; induction j with
                  | zero => intro _; exact hd0.1 ▸ Nat.gcd_dvd_left _ _
                  | succ j ihj =>
                    intro hj
                    exact ((hd_step j (by omega)).1 ▸ Nat.gcd_dvd_left _ _).trans (ihj (by omega))
                exact hchain (l₀ - 1) (by omega))
          have hsub_eq : zDegStd n m a k 0 idx₁ - zDegStd n m a k 0 idx₂ =
              (∑ j ∈ Finset.range l₀, ((digitRadix a idx₁ j : ℤ) - (digitRadix a idx₂ j : ℤ)) * m j) +
              ((digitRadix a idx₁ l₀ : ℤ) - (digitRadix a idx₂ l₀ : ℤ)) * m l₀ := by
            unfold zDegStd
            simp only [zero_mul, zero_add, ← Finset.sum_sub_distrib, ← sub_mul]
            have hsplit : Finset.range (k + 1) = Finset.range (l₀ + 1) ∪ Finset.Ico (l₀ + 1) (k + 1) := by
              ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
            rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
              rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega)]
            have hhi : ∑ j ∈ Finset.Ico (l₀ + 1) (k + 1),
                ((digitRadix a idx₁ j : ℤ) - (digitRadix a idx₂ j : ℤ)) * m j = 0 := by
              apply Finset.sum_eq_zero; intro j hj
              rw [Finset.mem_Ico] at hj
              rw [ih (by omega) j (by omega) (by omega), sub_self, zero_mul]
            rw [hhi, add_zero, Finset.sum_range_succ]
          have hdvd_sum : (if l₀ = 0 then (n : ℤ) else (d (l₀ - 1) : ℤ)) ∣
              ∑ j ∈ Finset.range l₀, ((digitRadix a idx₁ j : ℤ) - (digitRadix a idx₂ j : ℤ)) * m j := by
            split_ifs with hz
            · rw [hz]; simp
            · apply Finset.dvd_sum; intro j hj
              have hjlt : j ≤ l₀ - 1 := by have := Finset.mem_range.mp hj; omega
              have hdj : (d (l₀ - 1) : ℤ) ∣ m j := by
                have hd_chain : ∀ u v, u ≤ v → v ≤ k → d v ∣ d u := by
                  intro u v huv hv
                  induction v with
                  | zero =>
                    have hu0 : u = 0 := by omega
                    subst hu0; exact dvd_refl _
                  | succ v ihv =>
                    by_cases heq : u = v + 1
                    · subst heq; exact dvd_refl _
                    · exact ((hd_step v (by omega)).1 ▸ Nat.gcd_dvd_left _ _).trans
                        (ihv (by omega) (by omega))
                have hd_mj : d j ∣ (m j).natAbs := by
                  cases j with
                  | zero => exact hd0.1 ▸ Nat.gcd_dvd_right _ _
                  | succ j' => exact (hd_step j' (by omega)).1 ▸ Nat.gcd_dvd_right _ _
                have hnat : d (l₀ - 1) ∣ (m j).natAbs := (hd_chain j (l₀ - 1) hjlt (by omega)).trans hd_mj
                exact Int.natCast_dvd.mpr hnat
              exact dvd_mul_of_dvd_right hdj _
          have hdvd_tot : (if l₀ = 0 then (n : ℤ) else (d (l₀ - 1) : ℤ)) ∣
              zDegStd n m a k 0 idx₁ - zDegStd n m a k 0 idx₂ := hdvd_n.trans hmod
          rw [hsub_eq] at hdvd_tot
          exact (dvd_add_right hdvd_sum).mp hdvd_tot
        -- Deduce a l₀ ∣ |digit₁ - digit₂|, hence digit₁ = digit₂!
        have hnat_dvd : (if l₀ = 0 then n else d (l₀ - 1)) ∣
            ((digitRadix a idx₁ l₀ : ℤ) - (digitRadix a idx₂ l₀ : ℤ)).natAbs * (m l₀).natAbs := by
          rw [← Int.natAbs_mul]
          by_cases hl0 : l₀ = 0
          · simp only [hl0, ↓reduceIte] at hprev_dvd ⊢
            exact Int.natCast_dvd.mp hprev_dvd
          · simp only [if_neg hl0] at hprev_dvd ⊢
            exact Int.natCast_dvd.mp hprev_dvd
        have hal₀ : a l₀ ∣ ((digitRadix a idx₁ l₀ : ℤ) - (digitRadix a idx₂ l₀ : ℤ)).natAbs := by
          set Dp := if l₀ = 0 then n else d (l₀ - 1)
          have hgcd : d l₀ = Nat.gcd Dp (m l₀).natAbs := by
            by_cases hl0 : l₀ = 0
            · dsimp only [Dp]; simp only [hl0, ↓reduceIte]; exact hd0.1
            · dsimp only [Dp]; simp only [if_neg hl0]
              have hl1 : l₀ - 1 + 1 = l₀ := by omega
              rw [← hl1]; exact (hd_step (l₀ - 1) (by omega)).1
          have ha_eq : a l₀ = Dp / d l₀ := by
            by_cases hl0 : l₀ = 0
            · dsimp only [Dp]; simp only [hl0, ↓reduceIte]; exact hd0.2
            · dsimp only [Dp]; simp only [if_neg hl0]
              have hl1 : l₀ - 1 + 1 = l₀ := by omega
              rw [← hl1]; exact (hd_step (l₀ - 1) (by omega)).2
          have hd_pos_l : 0 < d l₀ := hd_pos l₀ (by omega)
          have hcop : Nat.Coprime (Dp / d l₀) ((m l₀).natAbs / d l₀) := by
            rw [hgcd]; exact Nat.coprime_div_gcd_div_gcd (hgcd ▸ hd_pos_l)
          have hdvd1 : d l₀ ∣ Dp := hgcd ▸ Nat.gcd_dvd_left _ _
          have hdvd2 : d l₀ ∣ (m l₀).natAbs := hgcd ▸ Nat.gcd_dvd_right _ _
          have hdvd_div : (Dp / d l₀) ∣
              ((digitRadix a idx₁ l₀ : ℤ) - (digitRadix a idx₂ l₀ : ℤ)).natAbs * ((m l₀).natAbs / d l₀) := by
            obtain ⟨q, hq⟩ := hnat_dvd
            refine ⟨q, ?_⟩
            apply Nat.eq_of_mul_eq_mul_left hd_pos_l
            calc d l₀ * (((digitRadix a idx₁ l₀ : ℤ) - (digitRadix a idx₂ l₀ : ℤ)).natAbs * ((m l₀).natAbs / d l₀))
                = ((digitRadix a idx₁ l₀ : ℤ) - (digitRadix a idx₂ l₀ : ℤ)).natAbs * (d l₀ * ((m l₀).natAbs / d l₀)) := by ring
              _ = ((digitRadix a idx₁ l₀ : ℤ) - (digitRadix a idx₂ l₀ : ℤ)).natAbs * (m l₀).natAbs := by
                    rw [Nat.mul_div_cancel' hdvd2]
              _ = Dp * q := hq
              _ = d l₀ * ((Dp / d l₀) * q) := by rw [← mul_assoc, Nat.mul_div_cancel' hdvd1]
          rw [ha_eq]
          exact hcop.dvd_of_dvd_mul_right hdvd_div
        have hlt1 := digitRadix_lt (ha_pos l₀ (by omega)) idx₁
        have hlt2 := digitRadix_lt (ha_pos l₀ (by omega)) idx₂
        have habs_lt : ((digitRadix a idx₁ l₀ : ℤ) - (digitRadix a idx₂ l₀ : ℤ)).natAbs < a l₀ := by omega
        have habs_0 : ((digitRadix a idx₁ l₀ : ℤ) - (digitRadix a idx₂ l₀ : ℤ)).natAbs = 0 :=
          Nat.eq_zero_of_dvd_of_lt hal₀ habs_lt
        omega
  rw [← sum_digitRadix_mul (fun l hl => ha_pos l (Nat.lt_succ_iff.mp hl)) idx₁ h1,
      ← sum_digitRadix_mul (fun l hl => ha_pos l (Nat.lt_succ_iff.mp hl)) idx₂ h2]
  apply Finset.sum_congr rfl
  intro l hl
  have hlk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [hdig_eq (k + 1) (le_refl _) l (by omega) hlk]

lemma exists_zDegStd_of_dvd {n : ℕ} (hn : 0 < n) {m : ℕ → ℤ} {d a : ℕ → ℕ} {k : ℕ}
    (hd_pos : ∀ l ≤ k, 0 < d l)
    (hd0 : d 0 = Nat.gcd n (m 0).natAbs ∧ a 0 = n / d 0)
    (hd_step : ∀ l < k, d (l + 1) = Nat.gcd (d l) (m (l + 1)).natAbs ∧ a (l + 1) = d l / d (l + 1))
    {M : ℤ} (hM : (d k : ℤ) ∣ M) :
    ∃ (i : ℤ) (idx : ℕ), idx < degRadix a (k + 1) ∧ zDegStd n m a k i idx = M := by
  induction k generalizing M with
  | zero =>
    obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (n : ℤ) * u + m 0 * v = (d 0 : ℤ) := by
      have hgcd : (d 0 : ℤ) = Int.gcd (n : ℤ) (m 0) := by
        rw [hd0.1]; rfl
      refine ⟨Int.gcdA (n : ℤ) (m 0), Int.gcdB (n : ℤ) (m 0), ?_⟩
      rw [hgcd, ← Int.gcd_eq_gcd_ab]
    obtain ⟨q, rfl⟩ := hM
    have ha0_pos : 0 < a 0 := by
      rw [hd0.2]
      exact Nat.div_pos (Nat.le_of_dvd hn (hd0.1 ▸ Nat.gcd_dvd_left _ _)) (hd_pos 0 (le_refl 0))
    set r : ℤ := Int.emod (v * q) (a 0 : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast (by omega : a 0 ≠ 0))
    have hr_lt : r < (a 0 : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast ha0_pos)
    set idx : ℕ := r.toNat
    have hidx_lt : idx < a 0 := by omega
    have hidx_cast : (idx : ℤ) = r := Int.toNat_of_nonneg hr_nn
    have hdvd_rem : (n : ℤ) ∣ (d 0 : ℤ) * q - (idx : ℤ) * m 0 := by
      set qdiv : ℤ := (v * q) / (a 0 : ℤ)
      have hdiv_eq : v * q = (a 0 : ℤ) * qdiv + r :=
        (Int.mul_ediv_add_emod (v * q) (a 0 : ℤ)).symm
      have ham0 : (n : ℤ) ∣ (a 0 : ℤ) * m 0 := by
        have hd0_m : (d 0 : ℤ) ∣ m 0 := Int.natCast_dvd.mpr (hd0.1 ▸ Nat.gcd_dvd_right _ _)
        obtain ⟨c, hc⟩ := hd0_m
        refine ⟨c, ?_⟩
        have hmul_a : (a 0 : ℤ) * (d 0 : ℤ) = (n : ℤ) := by
          exact_mod_cast (hd0.2 ▸ Nat.div_mul_cancel (hd0.1 ▸ Nat.gcd_dvd_left _ _))
        rw [hc]; linear_combination c * hmul_a
      obtain ⟨c, hc⟩ := ham0
      refine ⟨u * q + qdiv * c, ?_⟩
      rw [hidx_cast]
      have h1 : (d 0 : ℤ) * q = (n : ℤ) * (u * q) + (v * q) * m 0 := by linear_combination -q * huv
      rw [h1, hdiv_eq]
      linear_combination qdiv * hc
    obtain ⟨i, hi⟩ := hdvd_rem
    refine ⟨i, idx, by simpa [degRadix] using hidx_lt, ?_⟩
    unfold zDegStd
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    have hdig0 : digitRadix a idx 0 = idx := by
      unfold digitRadix; simp [degRadix, Nat.mod_eq_of_lt hidx_lt]
    rw [hdig0]
    linarith
  | succ k ih =>
    obtain ⟨hgcd, ha_eq⟩ := hd_step k (Nat.lt_succ_self k)
    have ha_pos_all : ∀ l ≤ k + 1, 0 < a l := by
      intro l hl
      cases l with
      | zero =>
        rw [hd0.2]
        exact Nat.div_pos (Nat.le_of_dvd hn (hd0.1 ▸ Nat.gcd_dvd_left _ _)) (hd_pos 0 (Nat.zero_le _))
      | succ l' =>
        obtain ⟨hg, ha'⟩ := hd_step l' (by omega)
        rw [ha']
        exact Nat.div_pos (Nat.le_of_dvd (hd_pos l' (by omega)) (hg ▸ Nat.gcd_dvd_left _ _))
          (hd_pos (l' + 1) hl)
    obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (d k : ℤ) * u + m (k + 1) * v = (d (k + 1) : ℤ) := by
      have hg : (d (k + 1) : ℤ) = Int.gcd (d k : ℤ) (m (k + 1)) := by rw [hgcd]; rfl
      refine ⟨Int.gcdA (d k : ℤ) (m (k + 1)), Int.gcdB (d k : ℤ) (m (k + 1)), ?_⟩
      rw [hg, ← Int.gcd_eq_gcd_ab]
    obtain ⟨q, rfl⟩ := hM
    have hak1_pos : 0 < a (k + 1) := ha_pos_all (k + 1) (le_refl _)
    set r : ℤ := Int.emod (v * q) (a (k + 1) : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast (by omega : a (k + 1) ≠ 0))
    have hr_lt : r < (a (k + 1) : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hak1_pos)
    set rk : ℕ := r.toNat
    have hrk_lt : rk < a (k + 1) := by omega
    have hrk_cast : (rk : ℤ) = r := Int.toNat_of_nonneg hr_nn
    have hdvd_rem : (d k : ℤ) ∣ (d (k + 1) : ℤ) * q - (rk : ℤ) * m (k + 1) := by
      set qdiv : ℤ := (v * q) / (a (k + 1) : ℤ)
      have hdiv_eq : v * q = (a (k + 1) : ℤ) * qdiv + r :=
        (Int.mul_ediv_add_emod (v * q) (a (k + 1) : ℤ)).symm
      have ham : (d k : ℤ) ∣ (a (k + 1) : ℤ) * m (k + 1) := by
        have hdm : (d (k + 1) : ℤ) ∣ m (k + 1) := Int.natCast_dvd.mpr (hgcd ▸ Nat.gcd_dvd_right _ _)
        obtain ⟨c, hc⟩ := hdm
        refine ⟨c, ?_⟩
        have hmul_a : (a (k + 1) : ℤ) * (d (k + 1) : ℤ) = (d k : ℤ) := by
          exact_mod_cast (ha_eq ▸ Nat.div_mul_cancel (hgcd ▸ Nat.gcd_dvd_left _ _))
        rw [hc]; linear_combination c * hmul_a
      obtain ⟨c, hc⟩ := ham
      refine ⟨u * q + qdiv * c, ?_⟩
      rw [hrk_cast]
      have h1 : (d (k + 1) : ℤ) * q = (d k : ℤ) * (u * q) + (v * q) * m (k + 1) := by linear_combination -q * huv
      rw [h1, hdiv_eq]
      linear_combination qdiv * hc
    obtain ⟨i, idx₀, hidx₀_lt, hidx₀_eq⟩ := ih (fun l hl => hd_pos l (Nat.le_succ_of_le hl))
      (fun l hl => hd_step l (Nat.lt_succ_of_lt hl)) hdvd_rem
    set e : ℕ → ℕ := fun l => if l = k + 1 then rk else digitRadix a idx₀ l
    have he_lt : ∀ l < k + 2, e l < a l := by
      intro l hl
      dsimp only [e]
      split_ifs with hlk
      · subst hlk; exact hrk_lt
      · exact digitRadix_lt (ha_pos_all l (by omega)) idx₀
    obtain ⟨hsum_lt, hdig_sum⟩ := digitRadix_of_sum (fun l hl => ha_pos_all l (by omega)) he_lt
    set idx := ∑ l ∈ Finset.range (k + 2), e l * degRadix a l
    refine ⟨i, idx, hsum_lt, ?_⟩
    unfold zDegStd at hidx₀_eq ⊢
    rw [Finset.sum_range_succ]
    have hsum_prev : ∑ l ∈ Finset.range (k + 1), (digitRadix a idx l : ℤ) * m l =
        ∑ l ∈ Finset.range (k + 1), (digitRadix a idx₀ l : ℤ) * m l := by
      apply Finset.sum_congr rfl; intro l hl
      have hlt : l < k + 1 := Finset.mem_range.mp hl
      rw [hdig_sum l (by omega)]
      simp [e, ne_of_lt hlt]
    rw [hsum_prev, hdig_sum (k + 1) (Nat.lt_succ_self _)]
    simp only [e, ↓reduceIte]
    linarith

/-! ### Part 4: Standard-monomial combinations and Lemma 4 (`tower_step_gt_one`, `tower_step_eq_one`) -/

noncomputable def stdMon (g : ℕ → LPoly) (a : ℕ → ℕ) (k : ℕ) (i : ℤ) (idx : ℕ) : LPoly :=
  Polynomial.C (LaurentPolynomial.T i) * bStd g a k idx

noncomputable def stdSum (g : ℕ → LPoly) (a : ℕ → ℕ) (k : ℕ)
    (S : Finset (ℤ × ℕ)) (c : ℤ × ℕ → ℂ) : LPoly :=
  ∑ x ∈ S, Polynomial.C (LaurentPolynomial.C (c x)) * stdMon g a k x.1 x.2

lemma evL_stdMon {f₀ g₀ : Polynomial ℂ} (hf₀ : f₀ ≠ 0) (hg₀ : g₀ ≠ 0)
    {g : ℕ → LPoly} {m : ℕ → ℤ} {a : ℕ → ℕ} {k : ℕ}
    (hg_ne : ∀ l ≤ k, evL f₀ g₀ hf₀ (g l) ≠ 0)
    (hg_deg : ∀ l ≤ k, (evL f₀ g₀ hf₀ (g l)).intDegree = m l)
    (i : ℤ) (idx : ℕ) :
    evL f₀ g₀ hf₀ (stdMon g a k i idx) ≠ 0 ∧
    (evL f₀ g₀ hf₀ (stdMon g a k i idx)).intDegree = zDegStd f₀.natDegree m a k i idx := by
  have hb_props : ∀ r ≤ k + 1,
      evL f₀ g₀ hf₀ (∏ l ∈ Finset.range r, (g l) ^ (digitRadix a idx l)) ≠ 0 ∧
      (evL f₀ g₀ hf₀ (∏ l ∈ Finset.range r, (g l) ^ (digitRadix a idx l))).intDegree =
        ∑ l ∈ Finset.range r, (digitRadix a idx l : ℤ) * m l := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      obtain ⟨hne_r, hdeg_r⟩ := ih (by omega)
      have hgr_ne : evL f₀ g₀ hf₀ (g r) ≠ 0 := hg_ne r (by omega)
      have hpow_ne : evL f₀ g₀ hf₀ ((g r) ^ (digitRadix a idx r)) ≠ 0 := by
        rw [map_pow]; exact pow_ne_zero _ hgr_ne
      rw [Finset.prod_range_succ, map_mul, Finset.sum_range_succ]
      refine ⟨mul_ne_zero hne_r hpow_ne, ?_⟩
      rw [RatFunc.intDegree_mul hne_r hpow_ne, hdeg_r, map_pow, intDegree_pow hgr_ne, hg_deg r (by omega)]
  obtain ⟨hb_ne, hb_deg⟩ := hb_props (k + 1) (le_refl _)
  have hTi_eq : evL f₀ g₀ hf₀ (Polynomial.C (LaurentPolynomial.T i)) =
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) f₀) ^ i := by
    simp [evL, Polynomial.coe_eval₂RingHom, lpToRF_T]
  have hιf_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) f₀ ≠ 0 := RatFunc.algebraMap_ne_zero hf₀
  have hTi_ne : evL f₀ g₀ hf₀ (Polynomial.C (LaurentPolynomial.T i)) ≠ 0 := by
    rw [hTi_eq]; exact zpow_ne_zero i hιf_ne
  unfold stdMon bStd
  rw [map_mul]
  refine ⟨mul_ne_zero hTi_ne hb_ne, ?_⟩
  rw [RatFunc.intDegree_mul hTi_ne hb_ne, hTi_eq, intDegree_zpow hιf_ne, RatFunc.intDegree_polynomial,
    hb_deg]
  rfl

lemma expand_in_bStd {g : ℕ → LPoly} {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ l ≤ k, 0 < a l)
    (hg_mon : ∀ l ≤ k, (g l).Monic)
    (hg_deg : ∀ l ≤ k, (g l).natDegree = degRadix a l)
    (W : LPoly) (hW_deg : W = 0 ∨ W.natDegree < degRadix a (k + 1)) :
    ∃ (S : Finset (ℤ × ℕ)) (c : ℤ × ℕ → ℂ),
      (∀ x ∈ S, c x ≠ 0 ∧ x.2 < degRadix a (k + 1)) ∧
      (IsPolyL W → (∀ l ≤ k, IsPolyL (g l)) → ∀ x ∈ S, 0 ≤ x.1) ∧
      W = stdSum g a k S c := by
  classical
  -- Strong induction on n = W.natDegree (or W = 0)
  suffices hind : ∀ N : ℕ, ∀ W : LPoly,
      (W = 0 ∨ W.natDegree < N) → N ≤ degRadix a (k + 1) →
      ∃ (S : Finset (ℤ × ℕ)) (c : ℤ × ℕ → ℂ),
        (∀ x ∈ S, c x ≠ 0 ∧ x.2 < N) ∧
        (IsPolyL W → (∀ l ≤ k, IsPolyL (g l)) → ∀ x ∈ S, 0 ≤ x.1) ∧
        W = stdSum g a k S c by
    exact hind (degRadix a (k + 1)) W hW_deg (le_refl _)
  intro N
  induction N with
  | zero =>
    intro W hW _
    have hW0 : W = 0 := by rcases hW with rfl | hlt; rfl; omega
    subst hW0
    exact ⟨∅, fun _ => 0, by simp, fun _ _ x hx => by simp at hx, by simp [stdSum]⟩
  | succ N ih =>
    intro W hW hN_le
    by_cases hlt : W = 0 ∨ W.natDegree < N
    · obtain ⟨S, c, hSc, hSpoly, hWeq⟩ := ih W hlt (by omega)
      exact ⟨S, c, fun x hx => ⟨(hSc x hx).1, Nat.lt_succ_of_lt (hSc x hx).2⟩, hSpoly, hWeq⟩
    · push Not at hlt
      have hW_ne : W ≠ 0 := hlt.1
      have hW_degN : W.natDegree = N := by
        rcases hW with rfl | hlt'
        · exact absurd rfl hW_ne
        · omega
      set q : LaurentPolynomial ℂ := W.coeff N
      have hq_ne : q ≠ 0 := by dsimp only [q]; rw [← hW_degN]; exact Polynomial.leadingCoeff_ne_zero.mpr hW_ne
      obtain ⟨hb_mon, hb_deg⟩ := bStd_monic_and_deg ha hg_mon hg_deg (show N < degRadix a (k + 1) by omega)
      set W' : LPoly := W - Polynomial.C q * bStd g a k N
      have hW'_lt : W' = 0 ∨ W'.natDegree < N := by
        by_cases h0 : W' = 0
        · exact Or.inl h0
        · right
          have hsub_le : W'.natDegree ≤ N := by
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le (le_of_eq hW_degN) ?_)
            refine (Polynomial.natDegree_mul_le).trans ?_
            rw [Polynomial.natDegree_C, zero_add, hb_deg]
          refine lt_of_le_of_ne hsub_le ?_
          intro heqN
          have hlc : W'.coeff N ≠ 0 := by rw [← heqN]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
          apply hlc
          dsimp only [W']
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have hbN : (bStd g a k N).coeff N = 1 := by
            have hlc_b : (bStd g a k N).coeff (bStd g a k N).natDegree = 1 := hb_mon.leadingCoeff
            rwa [hb_deg] at hlc_b
          rw [hbN, mul_one, sub_self]
      obtain ⟨S', c', hS'c, hS'poly, hW'eq⟩ := ih W' hW'_lt (by omega)
      set S_top : Finset (ℤ × ℕ) := q.coeff.support.image fun i => (i, N)
      have hdisj : Disjoint S_top S' := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
        have := (hS'c (i, N) hx2).2
        omega
      set c : ℤ × ℕ → ℂ := fun x => if x.2 = N then q.coeff x.1 else c' x
      refine ⟨S_top ∪ S', c, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
          exact ⟨by simp [c, Finsupp.mem_support_iff.mp hi], Nat.lt_succ_self N⟩
        · have hne : x.2 ≠ N := ne_of_lt (hS'c x h2).2
          exact ⟨by simp [c, hne, (hS'c x h2).1], Nat.lt_succ_of_lt (hS'c x h2).2⟩
      · intro hWpoly hgpoly x hx
        have hqpoly : ∀ i < 0, q.coeff i = 0 := fun i hi => hWpoly N i hi
        have hW'poly : IsPolyL W' :=
          isPolyL_sub hWpoly (isPolyL_mul (isPolyL_C_laurent hqpoly) (bStd_isPolyL hgpoly N))
        rcases Finset.mem_union.mp hx with h1 | h2
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
          by_contra hlt0
          exact (Finsupp.mem_support_iff.mp hi) (hqpoly i (by omega))
        · exact hS'poly hW'poly hgpoly x h2
      · have hW_eq : W = Polynomial.C q * bStd g a k N + W' := by dsimp only [W']; ring
        rw [hW_eq, hW'eq]
        unfold stdSum
        rw [Finset.sum_union hdisj]
        apply congrArg₂ (· + ·)
        · have hq_sum : q = ∑ i ∈ q.coeff.support, LaurentPolynomial.C (q.coeff i) * LaurentPolynomial.T i := by
            ext j
            have hsingle : ∀ (n : ℤ) (a : ℂ),
                (LaurentPolynomial.C a * LaurentPolynomial.T n).coeff = Finsupp.single n a := fun n a => by
              rw [← LaurentPolynomial.single_eq_C_mul_T]; rfl
            have hsum_coeff : ∀ s : Finset ℤ,
                (∑ i ∈ s, LaurentPolynomial.C (q.coeff i) * LaurentPolynomial.T i).coeff j =
                  ∑ i ∈ s, (LaurentPolynomial.C (q.coeff i) * LaurentPolynomial.T i).coeff j := by
              intro s; induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ihs =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha]
                change (LaurentPolynomial.C (q.coeff a) * LaurentPolynomial.T a).coeff j +
                  (∑ i ∈ s, LaurentPolynomial.C (q.coeff i) * LaurentPolynomial.T i).coeff j = _
                rw [ihs]
            rw [hsum_coeff]
            simp_rw [hsingle, Finsupp.single_apply]
            by_cases hj : j ∈ q.coeff.support
            · rw [Finset.sum_eq_single j]
              · rw [if_pos rfl]
              · intro i _ hij; rw [if_neg hij]
              · intro hnot; exact absurd hj hnot
            · rw [Finset.sum_eq_zero (fun i hi => if_neg (fun h : i = j => hj (h ▸ hi))),
                Finsupp.notMem_support_iff.mp hj]
          conv_lhs => rw [hq_sum]
          rw [map_sum, Finset.sum_mul]
          dsimp only [S_top]
          rw [Finset.sum_image (fun i₁ _ i₂ _ h => (Prod.mk.inj h).1)]
          apply Finset.sum_congr rfl
          intro i _
          simp only [c, ↓reduceIte, stdMon, map_mul, mul_assoc]
        · apply Finset.sum_congr rfl
          intro x hx
          have hne : x.2 ≠ N := ne_of_lt (hS'c x hx).2
          simp only [c, if_neg hne]

lemma tower_step_eq_one {f₀ g₀ : Polynomial ℂ} (hf₀ : 0 < f₀.natDegree) (hg₀ : 0 < g₀.natDegree)
    {g : ℕ → LPoly} {m : ℕ → ℤ} {d a : ℕ → ℕ} {k : ℕ}
    (hd_pos : ∀ l ≤ k, 0 < d l)
    (hd0 : d 0 = Nat.gcd f₀.natDegree (m 0).natAbs ∧ a 0 = f₀.natDegree / d 0)
    (hd_step : ∀ l < k, d (l + 1) = Nat.gcd (d l) (m (l + 1)).natAbs ∧ a (l + 1) = d l / d (l + 1))
    (hdk1 : d k = 1)
    (hg_mon : ∀ l ≤ k, (g l).Monic)
    (hg_deg : ∀ l ≤ k, (g l).natDegree = degRadix a l)
    (hf₀_ne : f₀ ≠ 0) (hg₀_ne : g₀ ≠ 0)
    (hg_ev_ne : ∀ l ≤ k, evL f₀ g₀ hf₀_ne (g l) ≠ 0)
    (hg_ev_deg : ∀ l ≤ k, (evL f₀ g₀ hf₀_ne (g l)).intDegree = m l) :
    ∃ (S : Finset (ℤ × ℕ)) (c : ℤ × ℕ → ℂ),
      let H₀ : LPoly := toL (curveResultant f₀ g₀)
      H₀.Monic ∧ H₀.natDegree = degRadix a (k + 1) ∧ IsPolyL H₀ ∧
      (∀ x ∈ S, c x ≠ 0 ∧ x.2 < degRadix a (k + 1) ∧
        zDegStd f₀.natDegree m a k x.1 x.2 ≤ (a k : ℤ) * m k) ∧
      H₀ = (g k) ^ (a k) - stdSum g a k S c := by
  classical
  have ha_pos : ∀ l ≤ k, 0 < a l := by
    intro l hl
    cases l with
    | zero =>
      rw [hd0.2]
      exact Nat.div_pos (Nat.le_of_dvd hf₀ (hd0.1 ▸ Nat.gcd_dvd_left _ _)) (hd_pos 0 (Nat.zero_le _))
    | succ l' =>
      obtain ⟨hg, ha'⟩ := hd_step l' (by omega)
      rw [ha']
      exact Nat.div_pos (Nat.le_of_dvd (hd_pos l' (by omega)) (hg ▸ Nat.gcd_dvd_left _ _))
        (hd_pos (l' + 1) hl)
  have hDn : degRadix a (k + 1) = f₀.natDegree := by
    have := degRadix_mul_d (hd0.1 ▸ Nat.gcd_dvd_left _ _) hd0.2
      (fun l hl => ⟨(hd_step l hl).1 ▸ Nat.gcd_dvd_left _ _, (hd_step l hl).2⟩)
    rw [hdk1, mul_one] at this; exact this
  set H₀ : LPoly := toL (curveResultant f₀ g₀)
  have hH₀_poly : IsPolyL H₀ := isPolyL_toL _
  have hH₀_mon_deg : H₀.Monic ∧ H₀.natDegree = f₀.natDegree := by
    obtain ⟨hdeg, hmon⟩ := toPolyY_curveResultant_monic hf₀ hg₀
    rw [show H₀ = (toPolyY (curveResultant f₀ g₀)).map
      (Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T 1)) from toL_eq_toPolyY_map _]
    exact ⟨hmon.map _, by rw [hmon.natDegree_map, hdeg]⟩
  have hH₀_ev : evL f₀ g₀ hf₀_ne H₀ = 0 := by
    rw [evL_toL]
    have h0 : eval₂Hom Polynomial.C ![f₀, g₀] (curveResultant f₀ g₀) = 0 := by
      apply Polynomial.funext; intro t
      have hφ_ev : ∀ P : A, (eval₂Hom Polynomial.C ![f₀, g₀] P).eval t = eval ![f₀.eval t, g₀.eval t] P := by
        intro P; induction P using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => rw [map_add, Polynomial.eval_add, map_add, hp, hq]
        | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, map_mul, hp]; fin_cases i <;> simp
      rw [hφ_ev, Polynomial.eval_zero, ← evalX_eval, evalX_curveResultant hf₀ hg₀ (f₀.eval t),
        Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
      have hfu_ne : f₀ - Polynomial.C (f₀.eval t) ≠ 0 := fun h => by
        have hd : (f₀ - Polynomial.C (f₀.eval t)).natDegree = f₀.natDegree :=
          Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; exact hf₀)
        rw [h, Polynomial.natDegree_zero] at hd; omega
      have ht_mem : t ∈ (f₀ - Polynomial.C (f₀.eval t)).roots :=
        (Polynomial.mem_roots hfu_ne).mpr (by simp)
      exact Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C (g₀.eval t),
        Multiset.mem_map.mpr ⟨t, ht_mem, rfl⟩, by simp⟩
    rw [h0, map_zero]
  set gk_pow := (g k) ^ (a k)
  have hgk_mon : gk_pow.Monic := (hg_mon k (le_refl _)).pow (a k)
  have hgk_deg : gk_pow.natDegree = degRadix a (k + 1) := by
    rw [Polynomial.Monic.natDegree_pow (hg_mon k (le_refl _)), hg_deg k (le_refl _)]
    change a k * degRadix a k = degRadix a k * a k; ring
  set W : LPoly := gk_pow - H₀
  have hW_lt : W = 0 ∨ W.natDegree < degRadix a (k + 1) := by
    by_cases h0 : W = 0
    · exact Or.inl h0
    · right
      have hle : W.natDegree ≤ degRadix a (k + 1) :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (le_of_eq hgk_deg) (le_of_eq (hH₀_mon_deg.2.trans hDn.symm)))
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hlc : W.coeff (degRadix a (k + 1)) ≠ 0 := by rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
      apply hlc
      dsimp only [W]
      rw [Polynomial.coeff_sub, ← hgk_deg, ← Polynomial.leadingCoeff, hgk_mon.leadingCoeff,
        hgk_deg, hDn, ← hH₀_mon_deg.2, ← Polynomial.leadingCoeff, hH₀_mon_deg.1.leadingCoeff, sub_self]
  obtain ⟨S, c, hSc, _, hWeq⟩ := expand_in_bStd ha_pos hg_mon hg_deg W hW_lt
  have hH₀_sub : H₀ = gk_pow - stdSum g a k S c := by
    rw [← hWeq]; dsimp only [W]; ring
  -- Every x ∈ S has zDegStd ≤ a k * m k!
  have hzdeg_le : ∀ x ∈ S, zDegStd f₀.natDegree m a k x.1 x.2 ≤ (a k : ℤ) * m k := by
    by_cases hS : S.Nonempty
    · have hv_ne : ∀ x ∈ S, evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c x)) * stdMon g a k x.1 x.2) ≠ 0 := by
        intro x hx
        rw [map_mul]
        have hC_eq : evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c x))) =
            algebraMap ℂ (RatFunc ℂ) (c x) := by
          simp [evL, Polynomial.coe_eval₂RingHom, lpToRF_C]
        rw [hC_eq]
        exact mul_ne_zero (by simpa using (hSc x hx).1) (evL_stdMon hf₀_ne hg₀_ne hg_ev_ne hg_ev_deg x.1 x.2).1
      have hv_deg : ∀ x ∈ S, (evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c x)) * stdMon g a k x.1 x.2)).intDegree =
          zDegStd f₀.natDegree m a k x.1 x.2 := by
        intro x hx
        rw [map_mul]
        have hC_eq : evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c x))) =
            algebraMap ℂ (RatFunc ℂ) (c x) := by
          simp [evL, Polynomial.coe_eval₂RingHom, lpToRF_C]
        rw [hC_eq, intDegree_C_mul (hSc x hx).1 (evL_stdMon hf₀_ne hg₀_ne hg_ev_ne hg_ev_deg x.1 x.2).1,
          (evL_stdMon hf₀_ne hg₀_ne hg_ev_ne hg_ev_deg x.1 x.2).2]
      have hv_inj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
          (evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c x)) * stdMon g a k x.1 x.2)).intDegree ≠
          (evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c y)) * stdMon g a k y.1 y.2)).intDegree := by
        intro x hx y hy hxy heq
        rw [hv_deg x hx, hv_deg y hy] at heq
        have hmod : (f₀.natDegree : ℤ) ∣ zDegStd f₀.natDegree m a k 0 x.2 - zDegStd f₀.natDegree m a k 0 y.2 := by
          refine ⟨y.1 - x.1, ?_⟩
          unfold zDegStd at heq ⊢
          simp only [zero_mul, zero_add]
          linarith
        have hidx_eq : x.2 = y.2 := zDegStd_inj_mod_n hd_pos hd0 hd_step (hSc x hx).2 (hSc y hy).2 hmod
        have hi_eq : x.1 = y.1 := by
          unfold zDegStd at heq; rw [hidx_eq] at heq
          have : (x.1 - y.1) * (f₀.natDegree : ℤ) = 0 := by linarith
          have hn0 : (f₀.natDegree : ℤ) ≠ 0 := by exact_mod_cast (by omega : f₀.natDegree ≠ 0)
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hn0)
        exact hxy (Prod.ext hi_eq hidx_eq)
      obtain ⟨_, hmax, _⟩ := intDegree_sum_distinct S
        (fun x => evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c x)) * stdMon g a k x.1 x.2))
        hv_ne hv_inj hS
      have hsum_eq : ∑ x ∈ S, evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c x)) * stdMon g a k x.1 x.2) =
          evL f₀ g₀ hf₀_ne gk_pow := by
        rw [← map_sum]
        have h1 := congrArg (evL f₀ g₀ hf₀_ne) hH₀_sub
        rw [hH₀_ev, map_sub] at h1
        exact (sub_eq_zero.mp h1.symm).symm
      rw [hsum_eq, map_pow, intDegree_pow (hg_ev_ne k (le_refl _)), hg_ev_deg k (le_refl _)] at hmax
      intro x hx
      calc zDegStd f₀.natDegree m a k x.1 x.2
          = (evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c x)) * stdMon g a k x.1 x.2)).intDegree :=
              (hv_deg x hx).symm
        _ ≤ (S.image fun y => (evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c y)) * stdMon g a k y.1 y.2)).intDegree).max' (hS.image _) :=
              Finset.le_max' (S.image fun y => (evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c y)) * stdMon g a k y.1 y.2)).intDegree)
                _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
        _ = (a k : ℤ) * m k := hmax.symm
    · intro x hx; exact absurd ⟨x, hx⟩ hS
  exact ⟨S, c, hH₀_mon_deg.1, hH₀_mon_deg.2.trans hDn.symm, hH₀_poly,
    fun x hx => ⟨(hSc x hx).1, (hSc x hx).2, hzdeg_le x hx⟩, hH₀_sub⟩

lemma lpToRF_mem_adjoin {f₀ : Polynomial ℂ} (hf₀ : f₀ ≠ 0) (q : LaurentPolynomial ℂ) :
    lpToRF f₀ hf₀ q ∈ IntermediateField.adjoin ℂ {algebraMap (Polynomial ℂ) (RatFunc ℂ) f₀} := by
  set F := IntermediateField.adjoin ℂ {algebraMap (Polynomial ℂ) (RatFunc ℂ) f₀}
  induction q using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | C_mul_T k c =>
    rw [map_mul, lpToRF_C, lpToRF_T]
    exact mul_mem (IntermediateField.algebraMap_mem F c)
      (zpow_mem (IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)) k)

private lemma tower_step_gt_one_lower_bound {f₀ g₀ : Polynomial ℂ} (hf₀ : 0 < f₀.natDegree) (hg₀ : 0 < g₀.natDegree)
    {R : A} (hR : eval₂Hom Polynomial.C ![f₀, g₀] R = Polynomial.X)
    {g : ℕ → LPoly} {m : ℕ → ℤ} {d a : ℕ → ℕ} {k : ℕ}
    (hd_pos : ∀ l ≤ k, 0 < d l)
    (hd0 : d 0 = Nat.gcd f₀.natDegree (m 0).natAbs ∧ a 0 = f₀.natDegree / d 0)
    (hd_step : ∀ l < k, d (l + 1) = Nat.gcd (d l) (m (l + 1)).natAbs ∧ a (l + 1) = d l / d (l + 1))
    (hdk_gt : 1 < d k)
    (hg_mon : ∀ l ≤ k, (g l).Monic)
    (hg_deg : ∀ l ≤ k, (g l).natDegree = degRadix a l)
    (hf₀_ne : f₀ ≠ 0) (hg₀_ne : g₀ ≠ 0)
    (hg_ev_ne : ∀ l ≤ k, evL f₀ g₀ hf₀_ne (g l) ≠ 0)
    (hg_ev_deg : ∀ l ≤ k, (evL f₀ g₀ hf₀_ne (g l)).intDegree = m l) :
    ∃ D_low : ℤ, ¬ ((d k : ℤ) ∣ D_low) ∧
      ∀ (S : Finset (ℤ × ℕ)) (c : ℤ × ℕ → ℂ),
        (∀ x ∈ S, x.2 < degRadix a (k + 1)) →
        evL f₀ g₀ hf₀_ne ((g k) ^ (a k) - stdSum g a k S c) ≠ 0 ∧
        D_low ≤ (evL f₀ g₀ hf₀_ne ((g k) ^ (a k) - stdSum g a k S c)).intDegree := by
  classical
  set n := f₀.natDegree
  set ι := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  set F : IntermediateField ℂ (RatFunc ℂ) := IntermediateField.adjoin ℂ {ι f₀}
  have ha_pos : ∀ l ≤ k, 0 < a l := by
    intro l hl
    cases l with
    | zero =>
      rw [hd0.2]
      exact Nat.div_pos (Nat.le_of_dvd hf₀ (hd0.1 ▸ Nat.gcd_dvd_left _ _)) (hd_pos 0 (Nat.zero_le _))
    | succ l' =>
      obtain ⟨hg, ha'⟩ := hd_step l' (by omega)
      rw [ha']
      exact Nat.div_pos (Nat.le_of_dvd (hd_pos l' (by omega)) (hg ▸ Nat.gcd_dvd_left _ _))
        (hd_pos (l' + 1) hl)
  have hDpos : 0 < degRadix a (k + 1) := degRadix_pos fun l hl => ha_pos l (Nat.lt_succ_iff.mp hl)
  have hDn : degRadix a (k + 1) * d k = n :=
    degRadix_mul_d (hd0.1 ▸ Nat.gcd_dvd_left _ _) hd0.2
      (fun l hl => ⟨(hd_step l hl).1 ▸ Nat.gcd_dvd_left _ _, (hd_step l hl).2⟩)
  have hdk_dvd_n : d k ∣ n := ⟨degRadix a (k + 1), by linarith⟩
  have hdk_dvd_m : ∀ l ≤ k, (d k : ℤ) ∣ m l := by
    intro l hl
    have hd_chain : ∀ u v, u ≤ v → v ≤ k → d v ∣ d u := by
      intro u v huv hv
      induction v with
      | zero =>
        have hu0 : u = 0 := by omega
        subst hu0; exact dvd_refl _
      | succ v ihv =>
        by_cases heq : u = v + 1
        · subst heq; exact dvd_refl _
        · exact ((hd_step v (by omega)).1 ▸ Nat.gcd_dvd_left _ _).trans
            (ihv (by omega) (by omega))
    have hd_ml : d l ∣ (m l).natAbs := by
      cases l with
      | zero => exact hd0.1 ▸ Nat.gcd_dvd_right _ _
      | succ l' => exact (hd_step l' (by omega)).1 ▸ Nat.gcd_dvd_right _ _
    exact Int.natCast_dvd.mpr ((hd_chain l k hl (le_refl _)).trans hd_ml)
  have hb_ev : ∀ idx : ℕ, evL f₀ g₀ hf₀_ne (bStd g a k idx) ≠ 0 ∧
      (evL f₀ g₀ hf₀_ne (bStd g a k idx)).intDegree = zDegStd n m a k 0 idx := fun idx => by
    have h1 := evL_stdMon (a := a) hf₀_ne hg₀_ne hg_ev_ne hg_ev_deg 0 idx
    have hstd0 : stdMon g a k 0 idx = bStd g a k idx := by
      simp [stdMon, LaurentPolynomial.T_zero]
    rwa [hstd0] at h1
  set B : Fin (degRadix a (k + 1)) × Fin (d k) → RatFunc ℂ :=
    fun p => (RatFunc.X : RatFunc ℂ) ^ p.2.1 * evL f₀ g₀ hf₀_ne (bStd g a k p.1.1)
  have hB_ne : ∀ p, B p ≠ 0 := fun p =>
    mul_ne_zero (pow_ne_zero p.2.1 RatFunc.X_ne_zero) (hb_ev p.1.1).1
  have hB_deg : ∀ p, (B p).intDegree = (p.2.1 : ℤ) + zDegStd n m a k 0 p.1.1 := fun p => by
    dsimp only [B]
    rw [RatFunc.intDegree_mul (pow_ne_zero p.2.1 RatFunc.X_ne_zero) (hb_ev p.1.1).1,
      intDegree_pow RatFunc.X_ne_zero, RatFunc.intDegree_X, mul_one, (hb_ev p.1.1).2]
  have hB_inj_deg : ∀ (c₁ c₂ : F) (p₁ p₂ : Fin (degRadix a (k + 1)) × Fin (d k)),
      c₁ ≠ 0 → c₂ ≠ 0 → p₁ ≠ p₂ →
      ((c₁ : RatFunc ℂ) * B p₁).intDegree ≠ ((c₂ : RatFunc ℂ) * B p₂).intDegree := by
    intro c₁ c₂ p₁ p₂ hc₁ hc₂ hp heq
    have hc₁' : (c₁ : RatFunc ℂ) ≠ 0 := fun h => hc₁ (Subtype.ext h)
    have hc₂' : (c₂ : RatFunc ℂ) ≠ 0 := fun h => hc₂ (Subtype.ext h)
    rw [RatFunc.intDegree_mul hc₁' (hB_ne p₁), RatFunc.intDegree_mul hc₂' (hB_ne p₂),
      hB_deg p₁, hB_deg p₂] at heq
    have hd1 := intDegree_dvd_of_mem_adjoin hf₀ c₁.2 hc₁'
    have hd2 := intDegree_dvd_of_mem_adjoin hf₀ c₂.2 hc₂'
    have hmod_n : (n : ℤ) ∣ ((p₁.2.1 : ℤ) - (p₂.2.1 : ℤ)) +
        (zDegStd n m a k 0 p₁.1.1 - zDegStd n m a k 0 p₂.1.1) := by
      have h1 : (n : ℤ) ∣ (c₂ : RatFunc ℂ).intDegree - (c₁ : RatFunc ℂ).intDegree := dvd_sub hd2 hd1
      have h2 : ((p₁.2.1 : ℤ) - (p₂.2.1 : ℤ)) +
          (zDegStd n m a k 0 p₁.1.1 - zDegStd n m a k 0 p₂.1.1) =
          (c₂ : RatFunc ℂ).intDegree - (c₁ : RatFunc ℂ).intDegree := by linarith
      rwa [h2]
    have hmod_dk : (d k : ℤ) ∣ (p₁.2.1 : ℤ) - (p₂.2.1 : ℤ) := by
      have h1 : (d k : ℤ) ∣ ((p₁.2.1 : ℤ) - (p₂.2.1 : ℤ)) +
          (zDegStd n m a k 0 p₁.1.1 - zDegStd n m a k 0 p₂.1.1) :=
        (Int.natCast_dvd_natCast.mpr hdk_dvd_n).trans hmod_n
      have h2 : (d k : ℤ) ∣ zDegStd n m a k 0 p₁.1.1 - zDegStd n m a k 0 p₂.1.1 :=
        dvd_sub (zDegStd_dvd_d (Int.natCast_dvd_natCast.mpr hdk_dvd_n) hdk_dvd_m 0 p₁.1.1)
          (zDegStd_dvd_d (Int.natCast_dvd_natCast.mpr hdk_dvd_n) hdk_dvd_m 0 p₂.1.1)
      exact (dvd_add_left h2).mp h1
    have hr_eq : p₁.2 = p₂.2 := by
      have habs_lt : ((p₁.2.1 : ℤ) - (p₂.2.1 : ℤ)).natAbs < d k := by
        have := p₁.2.2; have := p₂.2.2; omega
      have habs_0 : ((p₁.2.1 : ℤ) - (p₂.2.1 : ℤ)).natAbs = 0 :=
        Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp hmod_dk) habs_lt
      exact Fin.ext (by omega)
    rw [hr_eq, sub_self, zero_add] at hmod_n
    have hidx_eq : p₁.1 = p₂.1 := Fin.ext (zDegStd_inj_mod_n hd_pos hd0 hd_step p₁.1.2 p₂.1.2 hmod_n)
    exact hp (Prod.ext hidx_eq hr_eq)
  have hli : LinearIndependent F B := by
    rw [Fintype.linearIndependent_iff]
    intro coef hsum p
    by_contra hne
    set Snz := Finset.univ.filter fun q => coef q ≠ 0
    have hSnz : Snz.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩⟩
    have hsum_mul : ∑ q : Fin (degRadix a (k + 1)) × Fin (d k), (coef q : RatFunc ℂ) * B q = 0 := by
      simpa only [Algebra.smul_def, IntermediateField.algebraMap_apply] using hsum
    have hsum_nz : ∑ q ∈ Snz, (coef q : RatFunc ℂ) * B q = 0 := by
      rw [← hsum_mul]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q _ hnot
      have hq0 : coef q = 0 := by
        by_contra h; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩)
      simp [hq0]
    have hdist := (intDegree_sum_distinct Snz (fun q => (coef q : RatFunc ℂ) * B q)
      (fun q hq => mul_ne_zero (fun h => (Finset.mem_filter.mp hq).2 (Subtype.ext h)) (hB_ne q))
      (fun q₁ hq₁ q₂ hq₂ hq => hB_inj_deg (coef q₁) (coef q₂) q₁ q₂
        (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2 hq) hSnz).1
    exact hdist hsum_nz
  have hfinrank : Module.finrank F (RatFunc ℂ) = n := by
    have h1 := RatFunc.finrank_eq_max_natDegree (f := ι f₀)
    rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, Polynomial.natDegree_one] at h1
    simpa [F, n] using h1
  have hcard : Fintype.card (Fin (degRadix a (k + 1)) × Fin (d k)) = Module.finrank F (RatFunc ℂ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hDn, hfinrank]
  haveI : Nonempty (Fin (degRadix a (k + 1)) × Fin (d k)) := ⟨(⟨0, hDpos⟩, ⟨0, hd_pos k (le_refl _)⟩)⟩
  set bas := basisOfLinearIndependentOfCardEqFinrank hli hcard
  set v := evL f₀ g₀ hf₀_ne ((g k) ^ (a k))
  set coef : Fin (degRadix a (k + 1)) × Fin (d k) → F := fun p => bas.repr v p
  have hv_decomp : v = ∑ p : Fin (degRadix a (k + 1)) × Fin (d k), (coef p : RatFunc ℂ) * B p := by
    have h1 := (bas.sum_repr v).symm
    convert h1 using 1
    apply Finset.sum_congr rfl; intro p _
    simp [bas, coef, Algebra.smul_def]
  set S_rem := Finset.univ.filter fun p : Fin (degRadix a (k + 1)) × Fin (d k) => 0 < p.2.1 ∧ coef p ≠ 0
  set E_rem : RatFunc ℂ := ∑ p ∈ S_rem, (coef p : RatFunc ℂ) * B p
  have hS_rem_ne : S_rem.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ p : Fin (degRadix a (k + 1)) × Fin (d k), 0 < p.2.1 → coef p = 0 := by
      intro p hp; by_contra hne
      have : p ∈ S_rem := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp, hne⟩
      rw [hemp] at this; simp at this
    set r0 : Fin (d k) := ⟨0, hd_pos k (le_refl _)⟩
    have hv_main : v = ∑ idx : Fin (degRadix a (k + 1)), (coef (idx, r0) : RatFunc ℂ) *
        evL f₀ g₀ hf₀_ne (bStd g a k idx.1) := by
      rw [hv_decomp, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro idx _
      rw [Finset.sum_eq_single r0]
      · simp [B, r0]
      · intro r _ hne
        have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        simp [hall0 (idx, r) hr_pos]
      · intro hnot; exact absurd (Finset.mem_univ r0) hnot
    set Q : Polynomial (RatFunc ℂ) :=
      ((g k) ^ (a k)).map (lpToRF f₀ hf₀_ne) -
      ∑ idx : Fin (degRadix a (k + 1)), Polynomial.C (coef (idx, r0) : RatFunc ℂ) *
        (bStd g a k idx.1).map (lpToRF f₀ hf₀_ne)
    have hgk_mon : ((g k) ^ (a k)).Monic := (hg_mon k (le_refl _)).pow (a k)
    have hgk_deg : ((g k) ^ (a k)).natDegree = degRadix a (k + 1) := by
      rw [(hg_mon k (le_refl _)).natDegree_pow, hg_deg k (le_refl _)]
      change a k * degRadix a k = degRadix a k * a k; ring
    have hsum_deg_lt : (∑ idx : Fin (degRadix a (k + 1)), Polynomial.C (coef (idx, r0) : RatFunc ℂ) *
        (bStd g a k idx.1).map (lpToRF f₀ hf₀_ne)).natDegree < degRadix a (k + 1) := by
      have hle_all : ∀ idx ∈ (Finset.univ : Finset (Fin (degRadix a (k + 1)))),
          (Polynomial.C (coef (idx, r0) : RatFunc ℂ) * (bStd g a k idx.1).map (lpToRF f₀ hf₀_ne)).natDegree ≤
          degRadix a (k + 1) - 1 := by
        intro idx _
        obtain ⟨hbm, hbd⟩ := bStd_monic_and_deg ha_pos hg_mon hg_deg idx.2
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_C, zero_add, hbm.natDegree_map, hbd]
        have := idx.2; omega
      have hsum_le := Polynomial.natDegree_sum_le_of_forall_le _ _ hle_all
      omega
    have hQ_deg : Q.natDegree = degRadix a (k + 1) := by
      dsimp only [Q]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [hgk_mon.natDegree_map, hgk_deg]; exact hsum_deg_lt),
        hgk_mon.natDegree_map, hgk_deg]
    have hQ_ne : Q ≠ 0 := fun h0 => by
      rw [h0, Polynomial.natDegree_zero] at hQ_deg; omega
    have hQ_lt_n : Q.natDegree < n := by
      rw [hQ_deg]; nlinarith
    have hQ_coeff : ∀ j, Q.coeff j ∈ F := by
      intro j
      dsimp only [Q]
      rw [Polynomial.coeff_sub, Polynomial.coeff_map]
      refine sub_mem (lpToRF_mem_adjoin hf₀_ne _) ?_
      have hsum_c : ∀ s : Finset (Fin (degRadix a (k + 1))),
          (∑ idx ∈ s, Polynomial.C (coef (idx, r0) : RatFunc ℂ) *
            (bStd g a k idx.1).map (lpToRF f₀ hf₀_ne)).coeff j ∈ F := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          rw [Finset.sum_insert hx, Polynomial.coeff_add]
          refine add_mem ?_ ih
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
          exact mul_mem (coef (x, r0)).2 (lpToRF_mem_adjoin hf₀_ne _)
      exact hsum_c Finset.univ
    have hQ_ev0 : Q.eval (ι g₀) = 0 := by
      have hev_map : ∀ P : LPoly, (P.map (lpToRF f₀ hf₀_ne)).eval (ι g₀) = evL f₀ g₀ hf₀_ne P := fun P => by
        rw [Polynomial.eval_map]; rfl
      dsimp only [Q]
      rw [Polynomial.eval_sub, hev_map]
      change v - Polynomial.evalRingHom (ι g₀) _ = 0
      rw [map_sum]
      have hterm : ∀ idx : Fin (degRadix a (k + 1)),
          Polynomial.evalRingHom (ι g₀) (Polynomial.C (coef (idx, r0) : RatFunc ℂ) *
            (bStd g a k idx.1).map (lpToRF f₀ hf₀_ne)) =
          (coef (idx, r0) : RatFunc ℂ) * evL f₀ g₀ hf₀_ne (bStd g a k idx.1) := fun idx => by
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, hev_map]
      rw [Finset.sum_congr rfl (fun idx _ => hterm idx), ← hv_main, sub_self]
    exact no_low_deg_rel_of_epimorphism hf₀ hR Q hQ_ne hQ_lt_n hQ_coeff hQ_ev0
  obtain ⟨hE_ne, _, p₀, hp₀_mem, hE_deg_eq⟩ := intDegree_sum_distinct S_rem
    (fun p => (coef p : RatFunc ℂ) * B p)
    (fun p hp => mul_ne_zero (fun h => (Finset.mem_filter.mp hp).2.2 (Subtype.ext h)) (hB_ne p))
    (fun p₁ hp₁ p₂ hp₂ hp => hB_inj_deg (coef p₁) (coef p₂) p₁ p₂
      (Finset.mem_filter.mp hp₁).2.2 (Finset.mem_filter.mp hp₂).2.2 hp) hS_rem_ne
  set D_low : ℤ := E_rem.intDegree
  have hD_low_ndvd : ¬ ((d k : ℤ) ∣ D_low) := by
    intro hdvd
    have hp₀_spec := (Finset.mem_filter.mp hp₀_mem).2
    have hc₀ : (coef p₀ : RatFunc ℂ) ≠ 0 := fun h => hp₀_spec.2 (Subtype.ext h)
    have hdeg_p₀ : D_low = (coef p₀ : RatFunc ℂ).intDegree + (p₀.2.1 : ℤ) + zDegStd n m a k 0 p₀.1.1 := by
      rw [hE_deg_eq, RatFunc.intDegree_mul hc₀ (hB_ne p₀), hB_deg p₀]; ring
    have hd1 : (d k : ℤ) ∣ (coef p₀ : RatFunc ℂ).intDegree :=
      (Int.natCast_dvd_natCast.mpr hdk_dvd_n).trans (intDegree_dvd_of_mem_adjoin hf₀ (coef p₀).2 hc₀)
    have hd2 : (d k : ℤ) ∣ zDegStd n m a k 0 p₀.1.1 :=
      zDegStd_dvd_d (Int.natCast_dvd_natCast.mpr hdk_dvd_n) hdk_dvd_m 0 p₀.1.1
    have hd_r : (d k : ℤ) ∣ (p₀.2.1 : ℤ) := by
      rw [hdeg_p₀] at hdvd
      have hsum : (d k : ℤ) ∣ (coef p₀ : RatFunc ℂ).intDegree + zDegStd n m a k 0 p₀.1.1 := dvd_add hd1 hd2
      have : (p₀.2.1 : ℤ) = ((coef p₀ : RatFunc ℂ).intDegree + (p₀.2.1 : ℤ) + zDegStd n m a k 0 p₀.1.1) -
          ((coef p₀ : RatFunc ℂ).intDegree + zDegStd n m a k 0 p₀.1.1) := by ring
      rw [this]; exact dvd_sub hdvd hsum
    have hnat : d k ∣ p₀.2.1 := Int.natCast_dvd_natCast.mp hd_r
    have h0 : p₀.2.1 = 0 := Nat.eq_zero_of_dvd_of_lt hnat p₀.2.2
    have := hp₀_spec.1; omega
  refine ⟨D_low, hD_low_ndvd, ?_⟩
  intro S c hS
  set r0 : Fin (d k) := ⟨0, hd_pos k (le_refl _)⟩
  let lam : Fin (degRadix a (k + 1)) → F := fun idx =>
    ∑ x ∈ S.filter (fun x => x.2 = idx.1),
      ⟨algebraMap ℂ (RatFunc ℂ) (c x) * (ι f₀) ^ x.1,
        mul_mem (IntermediateField.algebraMap_mem F _)
          (zpow_mem (IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)) _)⟩
  have hstd_eq : evL f₀ g₀ hf₀_ne (stdSum g a k S c) =
      ∑ idx : Fin (degRadix a (k + 1)), (lam idx : RatFunc ℂ) * evL f₀ g₀ hf₀_ne (bStd g a k idx.1) := by
    unfold stdSum
    rw [map_sum]
    have hpart : ∀ x ∈ S,
        evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c x)) * stdMon g a k x.1 x.2) =
        (algebraMap ℂ (RatFunc ℂ) (c x) * (ι f₀) ^ x.1) * evL f₀ g₀ hf₀_ne (bStd g a k x.2) := by
      intro x _
      unfold stdMon
      rw [map_mul, map_mul]
      have h1 : evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c x))) =
          algebraMap ℂ (RatFunc ℂ) (c x) := by simp [evL, Polynomial.coe_eval₂RingHom, lpToRF_C]
      have h2 : evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.T x.1)) = (ι f₀) ^ x.1 := by
        simp [evL, Polynomial.coe_eval₂RingHom, lpToRF_T, ι]
      rw [h1, h2, mul_assoc]
    rw [Finset.sum_congr rfl hpart]
    have hrhs : ∀ idx : Fin (degRadix a (k + 1)),
        (lam idx : RatFunc ℂ) * evL f₀ g₀ hf₀_ne (bStd g a k idx.1) =
        ∑ x ∈ S.filter (fun x => x.2 = idx.1),
          (algebraMap ℂ (RatFunc ℂ) (c x) * (ι f₀) ^ x.1) * evL f₀ g₀ hf₀_ne (bStd g a k x.2) := by
      intro idx
      have hcoe : (lam idx : RatFunc ℂ) =
          ∑ x ∈ S.filter (fun x => x.2 = idx.1), algebraMap ℂ (RatFunc ℂ) (c x) * (ι f₀) ^ x.1 :=
        map_sum F.val _ _
      rw [hcoe, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl (fun idx _ => hrhs idx)]
    symm
    let g_idx : ℤ × ℕ → Fin (degRadix a (k + 1)) := fun x =>
      if hx : x.2 < degRadix a (k + 1) then ⟨x.2, hx⟩ else ⟨0, hDpos⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := g_idx) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro idx _
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hxS, hxeq⟩
      have hlt : x.2 < degRadix a (k + 1) := hS x hxS
      refine ⟨hxS, ?_⟩
      dsimp only [g_idx]
      rw [dif_pos hlt]
      exact Fin.ext hxeq
    · rintro ⟨hxS, hgx⟩
      have hlt : x.2 < degRadix a (k + 1) := hS x hxS
      have hgx' : (⟨x.2, hlt⟩ : Fin (degRadix a (k + 1))) = idx := by
        dsimp only [g_idx] at hgx; rwa [dif_pos hlt] at hgx
      exact ⟨hxS, congrArg Fin.val hgx'⟩
  set alpha : Fin (degRadix a (k + 1)) → F := fun idx => coef (idx, r0) - lam idx
  set Main : RatFunc ℂ := ∑ idx : Fin (degRadix a (k + 1)), (alpha idx : RatFunc ℂ) * evL f₀ g₀ hf₀_ne (bStd g a k idx.1)
  have hsplit_ev : evL f₀ g₀ hf₀_ne ((g k) ^ (a k) - stdSum g a k S c) = Main + E_rem := by
    rw [map_sub]
    change v - evL f₀ g₀ hf₀_ne (stdSum g a k S c) = Main + E_rem
    have hv_split : v = (∑ idx : Fin (degRadix a (k + 1)),
        (coef (idx, r0) : RatFunc ℂ) * evL f₀ g₀ hf₀_ne (bStd g a k idx.1)) + E_rem := by
      rw [hv_decomp]
      have hpart_univ : ∑ p : Fin (degRadix a (k + 1)) × Fin (d k), (coef p : RatFunc ℂ) * B p =
          (∑ p ∈ Finset.univ.filter (fun p : Fin (degRadix a (k + 1)) × Fin (d k) => p.2.1 = 0),
            (coef p : RatFunc ℂ) * B p) +
          (∑ p ∈ Finset.univ.filter (fun p : Fin (degRadix a (k + 1)) × Fin (d k) => ¬ p.2.1 = 0),
            (coef p : RatFunc ℂ) * B p) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hpart_univ]
      apply congrArg₂ (· + ·)
      · symm
        calc ∑ idx : Fin (degRadix a (k + 1)), (coef (idx, r0) : RatFunc ℂ) * evL f₀ g₀ hf₀_ne (bStd g a k idx.1)
            = ∑ idx : Fin (degRadix a (k + 1)), (coef (idx, r0) : RatFunc ℂ) * B (idx, r0) := by
                apply Finset.sum_congr rfl; intro idx _; simp [B, r0]
          _ = ∑ p ∈ Finset.univ.filter (fun p : Fin (degRadix a (k + 1)) × Fin (d k) => p.2.1 = 0),
                (coef p : RatFunc ℂ) * B p := by
                refine Finset.sum_bij (fun idx _ => (idx, r0)) ?_ ?_ ?_ ?_
                · intro idx _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
                · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
                · intro p hp
                  have hp0 : p.2.1 = 0 := (Finset.mem_filter.mp hp).2
                  exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Fin.ext hp0.symm)⟩
                · intro _ _; rfl
      · symm
        apply Finset.sum_subset
        · intro p hp; rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, by omega⟩
        · intro p hp hnot
          rw [Finset.mem_filter] at hp
          have h0 : coef p = 0 := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ p, by omega, hne⟩)
          simp [h0]
    rw [hv_split, hstd_eq]
    have hsub_main : (∑ idx : Fin (degRadix a (k + 1)),
          (coef (idx, r0) : RatFunc ℂ) * evL f₀ g₀ hf₀_ne (bStd g a k idx.1)) -
        (∑ idx : Fin (degRadix a (k + 1)),
          (lam idx : RatFunc ℂ) * evL f₀ g₀ hf₀_ne (bStd g a k idx.1)) = Main := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro idx _
      have hsub_coe : (alpha idx : RatFunc ℂ) = (coef (idx, r0) : RatFunc ℂ) - (lam idx : RatFunc ℂ) := rfl
      rw [hsub_coe]; ring
    rw [add_sub_right_comm, hsub_main]
  rw [hsplit_ev]
  by_cases hM0 : Main = 0
  · rw [hM0, zero_add]; exact ⟨hE_ne, le_rfl⟩
  · set Sm := Finset.univ.filter fun idx : Fin (degRadix a (k + 1)) => alpha idx ≠ 0
    have hSm : Sm.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hM0; dsimp only [Main]
      apply Finset.sum_eq_zero; intro idx _
      have h0 : alpha idx = 0 := by
        by_contra hne; have : idx ∈ Sm := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hemp] at this; simp at this
      simp [h0]
    have hMain_eq : Main = ∑ idx ∈ Sm, (alpha idx : RatFunc ℂ) * B (idx, r0) := by
      dsimp only [Main]
      symm
      calc ∑ idx ∈ Sm, (alpha idx : RatFunc ℂ) * B (idx, r0)
          = ∑ idx ∈ Sm, (alpha idx : RatFunc ℂ) * evL f₀ g₀ hf₀_ne (bStd g a k idx.1) := by
              apply Finset.sum_congr rfl; intro idx _; simp [B, r0]
        _ = ∑ idx ∈ Finset.univ, (alpha idx : RatFunc ℂ) * evL f₀ g₀ hf₀_ne (bStd g a k idx.1) := by
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro idx _ hnot
              have h0 : alpha idx = 0 := by
                by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              simp [h0]
    obtain ⟨_, _, idx₀, hidx₀, hM_deg⟩ := intDegree_sum_distinct Sm
      (fun idx => (alpha idx : RatFunc ℂ) * B (idx, r0))
      (fun idx hidx => mul_ne_zero (fun h => (Finset.mem_filter.mp hidx).2 (Subtype.ext h)) (hB_ne _))
      (fun i₁ h₁ i₂ h₂ hi => hB_inj_deg (alpha i₁) (alpha i₂) (i₁, r0) (i₂, r0)
        (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 (fun h => hi (Prod.mk.inj h).1)) hSm
    rw [← hMain_eq] at hM_deg
    have hM_dvd : (d k : ℤ) ∣ Main.intDegree := by
      have ha₀ : (alpha idx₀ : RatFunc ℂ) ≠ 0 := fun h => (Finset.mem_filter.mp hidx₀).2 (Subtype.ext h)
      rw [hM_deg, RatFunc.intDegree_mul ha₀ (hB_ne _), hB_deg (idx₀, r0)]
      dsimp only [r0]
      rw [Nat.cast_zero, zero_add]
      exact dvd_add
        ((Int.natCast_dvd_natCast.mpr hdk_dvd_n).trans (intDegree_dvd_of_mem_adjoin hf₀ (alpha idx₀).2 ha₀))
        (zDegStd_dvd_d (Int.natCast_dvd_natCast.mpr hdk_dvd_n) hdk_dvd_m 0 idx₀.1)
    have hne_deg : Main.intDegree ≠ D_low := fun h => hD_low_ndvd (h ▸ hM_dvd)
    have hsum_ne : Main + E_rem ≠ 0 := fun h0 => hne_deg (by
      have : Main = -E_rem := eq_neg_of_add_eq_zero_left h0
      rw [this, RatFunc.intDegree_neg])
    refine ⟨hsum_ne, ?_⟩
    by_contra hlt
    have h1 : E_rem = (Main + E_rem) + (-Main) := by ring
    have h2 := RatFunc.intDegree_add_le (x := Main + E_rem) (y := -Main) (by rw [← h1]; exact hE_ne)
    rw [← h1, RatFunc.intDegree_neg] at h2
    rcases le_max_iff.mp h2 with hle1 | hle2
    · omega
    · have h3 : Main = (Main + E_rem) + (-E_rem) := by ring
      have h4 := RatFunc.intDegree_add_le (x := Main + E_rem) (y := -E_rem) (by rw [← h3]; exact hM0)
      rw [← h3, RatFunc.intDegree_neg] at h4
      omega

lemma tower_step_gt_one {f₀ g₀ : Polynomial ℂ} (hf₀ : 0 < f₀.natDegree) (hg₀ : 0 < g₀.natDegree)
    {R : A} (hR : eval₂Hom Polynomial.C ![f₀, g₀] R = Polynomial.X)
    {g : ℕ → LPoly} {m : ℕ → ℤ} {d a : ℕ → ℕ} {k : ℕ}
    (hd_pos : ∀ l ≤ k, 0 < d l)
    (hd0 : d 0 = Nat.gcd f₀.natDegree (m 0).natAbs ∧ a 0 = f₀.natDegree / d 0)
    (hd_step : ∀ l < k, d (l + 1) = Nat.gcd (d l) (m (l + 1)).natAbs ∧ a (l + 1) = d l / d (l + 1))
    (hdk_gt : 1 < d k)
    (hg_mon : ∀ l ≤ k, (g l).Monic)
    (hg_deg : ∀ l ≤ k, (g l).natDegree = degRadix a l)
    (hf₀_ne : f₀ ≠ 0) (hg₀_ne : g₀ ≠ 0)
    (hg_ev_ne : ∀ l ≤ k, evL f₀ g₀ hf₀_ne (g l) ≠ 0)
    (hg_ev_deg : ∀ l ≤ k, (evL f₀ g₀ hf₀_ne (g l)).intDegree = m l) :
    ∃ (S : Finset (ℤ × ℕ)) (c : ℤ × ℕ → ℂ),
      let g_next : LPoly := (g k) ^ (a k) - stdSum g a k S c
      g_next.Monic ∧ g_next.natDegree = degRadix a (k + 1) ∧
      evL f₀ g₀ hf₀_ne g_next ≠ 0 ∧
      ¬ ((d k : ℤ) ∣ (evL f₀ g₀ hf₀_ne g_next).intDegree) ∧
      (evL f₀ g₀ hf₀_ne g_next).intDegree < (a k : ℤ) * m k ∧
      (∀ x ∈ S, c x ≠ 0 ∧ x.2 < degRadix a (k + 1) ∧
        (evL f₀ g₀ hf₀_ne g_next).intDegree < zDegStd f₀.natDegree m a k x.1 x.2 ∧
        zDegStd f₀.natDegree m a k x.1 x.2 ≤ (a k : ℤ) * m k) := by
  classical
  set n := f₀.natDegree
  have ha_pos : ∀ l ≤ k, 0 < a l := by
    intro l hl
    cases l with
    | zero =>
      rw [hd0.2]
      exact Nat.div_pos (Nat.le_of_dvd hf₀ (hd0.1 ▸ Nat.gcd_dvd_left _ _)) (hd_pos 0 (Nat.zero_le _))
    | succ l' =>
      obtain ⟨hg, ha'⟩ := hd_step l' (by omega)
      rw [ha']
      exact Nat.div_pos (Nat.le_of_dvd (hd_pos l' (by omega)) (hg ▸ Nat.gcd_dvd_left _ _))
        (hd_pos (l' + 1) hl)
  have hdk_dvd_mk : (d k : ℤ) ∣ m k := by
    cases k with
    | zero => exact Int.natCast_dvd.mpr (hd0.1 ▸ Nat.gcd_dvd_right _ _)
    | succ k' => exact Int.natCast_dvd.mpr ((hd_step k' (Nat.lt_succ_self k')).1 ▸ Nat.gcd_dvd_right _ _)
  obtain ⟨D_low, _, hlower_bound⟩ :=
    tower_step_gt_one_lower_bound hf₀ hg₀ hR hd_pos hd0 hd_step hdk_gt hg_mon hg_deg hf₀_ne hg₀_ne hg_ev_ne hg_ev_deg
  -- Greedy reduction loop by strong induction on N = (intDegree - D_low).toNat
  have hgreedy : ∀ N : ℕ, ∀ (S : Finset (ℤ × ℕ)) (c : ℤ × ℕ → ℂ),
      (∀ x ∈ S, c x ≠ 0 ∧ x.2 < degRadix a (k + 1) ∧
        (evL f₀ g₀ hf₀_ne ((g k) ^ (a k) - stdSum g a k S c)).intDegree < zDegStd n m a k x.1 x.2 ∧
        zDegStd n m a k x.1 x.2 ≤ (a k : ℤ) * m k) →
      (evL f₀ g₀ hf₀_ne ((g k) ^ (a k) - stdSum g a k S c)).intDegree ≤ (a k : ℤ) * m k →
      ((evL f₀ g₀ hf₀_ne ((g k) ^ (a k) - stdSum g a k S c)).intDegree - D_low).toNat = N →
      ∃ (S' : Finset (ℤ × ℕ)) (c' : ℤ × ℕ → ℂ),
        let g_next : LPoly := (g k) ^ (a k) - stdSum g a k S' c'
        evL f₀ g₀ hf₀_ne g_next ≠ 0 ∧
        ¬ ((d k : ℤ) ∣ (evL f₀ g₀ hf₀_ne g_next).intDegree) ∧
        (evL f₀ g₀ hf₀_ne g_next).intDegree < (a k : ℤ) * m k ∧
        (∀ x ∈ S', c' x ≠ 0 ∧ x.2 < degRadix a (k + 1) ∧
          (evL f₀ g₀ hf₀_ne g_next).intDegree < zDegStd n m a k x.1 x.2 ∧
          zDegStd n m a k x.1 x.2 ≤ (a k : ℤ) * m k) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro S c hS hdeg_le hN
      set hcur := (g k) ^ (a k) - stdSum g a k S c
      obtain ⟨hcur_ne, hcur_ge⟩ := hlower_bound S c (fun x hx => (hS x hx).2.1)
      by_cases hdvd : (d k : ℤ) ∣ (evL f₀ g₀ hf₀_ne hcur).intDegree
      · obtain ⟨i₀, idx₀, hidx₀_lt, hidx₀_deg⟩ := exists_zDegStd_of_dvd hf₀ hd_pos hd0 hd_step hdvd
        have hnot_mem : (i₀, idx₀) ∉ S := fun hm => by
          have hgt := (hS (i₀, idx₀) hm).2.2.1
          dsimp only at hgt
          omega
        obtain ⟨hmon_ne, hmon_deg⟩ := evL_stdMon hf₀_ne hg₀_ne hg_ev_ne hg_ev_deg i₀ idx₀
        obtain ⟨c₀, hc₀_ne, hdrop⟩ := exists_cancel_intDegree hcur_ne hmon_ne (by rw [hmon_deg, hidx₀_deg])
        set S₁ : Finset (ℤ × ℕ) := insert (i₀, idx₀) S
        set c₁ : ℤ × ℕ → ℂ := fun x => if x = (i₀, idx₀) then c₀ else c x
        have hstd₁ : stdSum g a k S₁ c₁ =
            Polynomial.C (LaurentPolynomial.C c₀) * stdMon g a k i₀ idx₀ + stdSum g a k S c := by
          unfold stdSum
          rw [Finset.sum_insert hnot_mem]
          simp only [c₁, ↓reduceIte]
          apply congrArg (Polynomial.C (LaurentPolynomial.C c₀) * stdMon g a k i₀ idx₀ + ·)
          apply Finset.sum_congr rfl; intro x hx
          have hne : x ≠ (i₀, idx₀) := fun h => hnot_mem (h ▸ hx)
          simp only [if_neg hne]
        have hnext_eq : (g k) ^ (a k) - stdSum g a k S₁ c₁ =
            hcur - Polynomial.C (LaurentPolynomial.C c₀) * stdMon g a k i₀ idx₀ := by
          rw [hstd₁]; dsimp only [hcur]; ring
        have hnext_ev : evL f₀ g₀ hf₀_ne ((g k) ^ (a k) - stdSum g a k S₁ c₁) =
            evL f₀ g₀ hf₀_ne hcur - algebraMap ℂ (RatFunc ℂ) c₀ * evL f₀ g₀ hf₀_ne (stdMon g a k i₀ idx₀) := by
          rw [hnext_eq, map_sub, map_mul]
          have hC : evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C c₀)) =
              algebraMap ℂ (RatFunc ℂ) c₀ := by simp [evL, Polynomial.coe_eval₂RingHom, lpToRF_C]
          rw [hC]
        have hS₁_sub : ∀ x ∈ S₁, x.2 < degRadix a (k + 1) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact hidx₀_lt
          · exact (hS x hxS).2.1
        obtain ⟨hnext_ne, hnext_ge⟩ := hlower_bound S₁ c₁ hS₁_sub
        have hnext_lt : (evL f₀ g₀ hf₀_ne ((g k) ^ (a k) - stdSum g a k S₁ c₁)).intDegree <
            (evL f₀ g₀ hf₀_ne hcur).intDegree := by
          rw [hnext_ev] at hnext_ne ⊢
          exact hdrop.resolve_left hnext_ne
        have hN₁_lt : ((evL f₀ g₀ hf₀_ne ((g k) ^ (a k) - stdSum g a k S₁ c₁)).intDegree - D_low).toNat < N := by
          omega
        refine ih _ hN₁_lt S₁ c₁ ?_ (by omega) rfl
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact ⟨by simp [c₁, hc₀_ne], hidx₀_lt, by dsimp only; omega, by dsimp only; omega⟩
        · have hne : x ≠ (i₀, idx₀) := fun h => hnot_mem (h ▸ hxS)
          have hx_spec := hS x hxS
          exact ⟨by simp [c₁, hne, hx_spec.1], hx_spec.2.1, by omega, hx_spec.2.2.2⟩
      · have hlt_strict : (evL f₀ g₀ hf₀_ne hcur).intDegree < (a k : ℤ) * m k := by
          refine lt_of_le_of_ne hdeg_le ?_
          intro heq
          apply hdvd
          rw [heq]
          exact dvd_mul_of_dvd_right hdk_dvd_mk _
        exact ⟨S, c, hcur_ne, hdvd, hlt_strict, hS⟩
  have hinit_deg : (evL f₀ g₀ hf₀_ne ((g k) ^ (a k) - stdSum g a k ∅ (fun _ => 0))).intDegree = (a k : ℤ) * m k := by
    simp only [stdSum, Finset.sum_empty, sub_zero, map_pow, intDegree_pow (hg_ev_ne k (le_refl _)),
      hg_ev_deg k (le_refl _)]
  obtain ⟨S, c, hnext_ne, hnext_ndvd, hnext_lt, hS_spec⟩ :=
    hgreedy _ ∅ (fun _ => 0) (by simp) (le_of_eq hinit_deg) rfl
  set g_next := (g k) ^ (a k) - stdSum g a k S c
  have hgk_mon : ((g k) ^ (a k)).Monic := (hg_mon k (le_refl _)).pow (a k)
  have hgk_deg : ((g k) ^ (a k)).natDegree = degRadix a (k + 1) := by
    rw [(hg_mon k (le_refl _)).natDegree_pow, hg_deg k (le_refl _)]
    change a k * degRadix a k = degRadix a k * a k; ring
  have hstd_deg_lt : (stdSum g a k S c).natDegree < degRadix a (k + 1) := by
    unfold stdSum
    have hDpos : 0 < degRadix a (k + 1) := degRadix_pos fun l hl => ha_pos l (Nat.lt_succ_iff.mp hl)
    have hle_all : ∀ x ∈ S,
        (Polynomial.C (LaurentPolynomial.C (c x)) * stdMon g a k x.1 x.2).natDegree ≤
        degRadix a (k + 1) - 1 := by
      intro x hx
      obtain ⟨hbm, hbd⟩ := bStd_monic_and_deg ha_pos hg_mon hg_deg (hS_spec x hx).2.1
      unfold stdMon
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add, hbd]
      have := (hS_spec x hx).2.1; omega
    have hsum_le := Polynomial.natDegree_sum_le_of_forall_le _ _ hle_all
    omega
  have hnext_deg : g_next.natDegree = degRadix a (k + 1) := by
    dsimp only [g_next]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [hgk_deg]; exact hstd_deg_lt), hgk_deg]
  have hnext_mon : g_next.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hnext_deg]
    dsimp only [g_next]
    rw [Polynomial.coeff_sub, ← hgk_deg, ← Polynomial.leadingCoeff, hgk_mon.leadingCoeff,
      hgk_deg, Polynomial.coeff_eq_zero_of_natDegree_lt hstd_deg_lt, sub_zero]
  exact ⟨S, c, hnext_mon, hnext_deg, hnext_ne, hnext_ndvd, hnext_lt, hS_spec⟩

/-! ### Part 5: Unified Lemma 6 (`gapL` monotonicity) and `all_g_isPolyL` -/

lemma gapL_bStd_ge {g : ℕ → LPoly} {a : ℕ → ℕ} {k : ℕ}
    (hg_mon : ∀ l ≤ k, (g l).Monic) {γ : WithTop MonIdx}
    (hγ : ∀ l ≤ k, γ ≤ gapL (g l)) (idx : ℕ) :
    γ ≤ gapL (bStd g a k idx) := by
  unfold bStd
  have hind : ∀ r ≤ k + 1,
      (∏ l ∈ Finset.range r, (g l) ^ (digitRadix a idx l)).Monic ∧
      γ ≤ gapL (∏ l ∈ Finset.range r, (g l) ^ (digitRadix a idx l)) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨Polynomial.monic_one, ?_⟩
      rw [Finset.prod_range_zero, gapL_eq_top_of_isPolyL isPolyL_one]; exact le_top
    | succ r ih =>
      intro hr
      obtain ⟨hmon_r, hgap_r⟩ := ih (by omega)
      have hgm := hg_mon r (by omega)
      have hpow_mon : ((g r) ^ (digitRadix a idx r)).Monic := hgm.pow _
      rw [Finset.prod_range_succ]
      refine ⟨hmon_r.mul hpow_mon, ?_⟩
      refine le_trans ?_ (gapL_mul_ge hmon_r hpow_mon)
      rw [le_min_iff]
      refine ⟨hgap_r, ?_⟩
      by_cases hd0 : digitRadix a idx r = 0
      · rw [hd0, pow_zero, gapL_eq_top_of_isPolyL isPolyL_one]; exact le_top
      · rw [gapL_pow hgm (by omega)]; exact hγ r (by omega)
  exact (hind (k + 1) (le_refl _)).2

lemma coeffL_stdSum_eq_sum {g : ℕ → LPoly} {a : ℕ → ℕ} {k : ℕ}
    (S : Finset (ℤ × ℕ)) (c : ℤ × ℕ → ℂ) (q : MonIdx) :
    coeffL (stdSum g a k S c) q =
      ∑ x ∈ S, c x * coeffL (stdMon g a k x.1 x.2) q := by
  unfold stdSum
  induction S using Finset.induction_on with
  | empty => simp [coeffL_zero]
  | insert y s hy ih =>
    rw [Finset.sum_insert hy, Finset.sum_insert hy, coeffL_add, coeffL_C_mul, ih]

lemma coeffL_pos_stdMon_zero {g : ℕ → LPoly} {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ l ≤ k, 0 < a l) (hg_mon : ∀ l ≤ k, (g l).Monic)
    (hg_deg : ∀ l ≤ k, (g l).natDegree = degRadix a l)
    {γ : MonIdx} (hγ : ∀ l ≤ k, (γ : WithTop MonIdx) ≤ gapL (g l))
    {i : ℤ} (hi : 0 ≤ i) {idx : ℕ} (hidx : idx < degRadix a (k + 1))
    {q : MonIdx} (hq_neg : (ofLex q).2 < 0)
    (hq_ge : mkIdx (degRadix a (k + 1)) 0 - γ ≤ q) :
    coeffL (stdMon g a k i idx) q = 0 := by
  by_contra hne
  obtain ⟨hbm, hbd⟩ := bStd_monic_and_deg ha hg_mon hg_deg hidx
  have hq_mem : q ∈ negSuppL (stdMon g a k i idx) := (mem_negSuppL_iff _ _).mpr ⟨hne, hq_neg⟩
  have hle := negSuppL_T_mul_lt hbm hi (gapL_bStd_ge hg_mon hγ idx) hq_mem
  rw [hbd] at hle
  have hlt_top : toLex ((idx : ℤ), i) < mkIdx (degRadix a (k + 1)) 0 := by
    left; change (idx : ℤ) < (degRadix a (k + 1) : ℤ); omega
  have hlt : toLex ((idx : ℤ), i) - γ < mkIdx (degRadix a (k + 1)) 0 - γ := sub_lt_sub_right hlt_top γ
  exact not_lt_of_ge (hq_ge.trans hle) hlt

lemma degRadix_mono {a : ℕ → ℕ} {k : ℕ} (ha : ∀ l ≤ k, 0 < a l) :
    ∀ u v, u ≤ v → v ≤ k + 1 → degRadix a u ≤ degRadix a v := by
  intro u v huv hv
  induction v with
  | zero =>
    have hu0 : u = 0 := by omega
    subst hu0; exact le_rfl
  | succ v ihv =>
    by_cases heq : u = v + 1
    · subst heq; exact le_rfl
    · have h1 := ihv (by omega) (by omega)
      have h2 : degRadix a v ≤ degRadix a v * a v := Nat.le_mul_of_pos_right _ (ha v (by omega))
      exact h1.trans h2

lemma sum_pred_mul_degRadix {a : ℕ → ℕ} {p k : ℕ} (hpk : p ≤ k) (ha : ∀ l ≤ k, 0 < a l) :
    ∑ l ∈ Finset.Icc p k, (a l - 1) * degRadix a l = degRadix a (k + 1) - degRadix a p := by
  induction k with
  | zero =>
    have hp0 : p = 0 := by omega
    subst hp0
    simp only [Finset.Icc_self, Finset.sum_singleton, degRadix, mul_one, one_mul]
  | succ k ih =>
    by_cases heq : p = k + 1
    · subst heq
      simp only [Finset.Icc_self, Finset.sum_singleton]
      change (a (k + 1) - 1) * degRadix a (k + 1) = degRadix a (k + 1) * a (k + 1) - degRadix a (k + 1)
      have ha1 := ha (k + 1) (le_refl _)
      zify [ha1, Nat.le_mul_of_pos_right (degRadix a (k + 1)) ha1]; ring
    · have hIcc : Finset.Icc p (k + 1) = insert (k + 1) (Finset.Icc p k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc p k := by simp
      rw [hIcc, Finset.sum_insert hnot, ih (by omega) (fun l hl => ha l (by omega))]
      have h1 : degRadix a p ≤ degRadix a (k + 1) := degRadix_mono ha p (k + 1) (by omega) (by omega)
      have h2 : degRadix a (k + 1) ≤ degRadix a (k + 2) := degRadix_mono ha (k + 1) (k + 2) (by omega) (le_refl _)
      have ha1 := ha (k + 1) (le_refl _)
      have hD : degRadix a (k + 2) = degRadix a (k + 1) * a (k + 1) := rfl
      zify [h1, h2, h1.trans h2, ha1]
      rw [hD]; push_cast; ring

lemma telescoping_zdeg_gt {m : ℕ → ℤ} {a : ℕ → ℕ} {p k : ℕ} (hpk : p ≤ k)
    (hm_step : ∀ l, p ≤ l → l < k → m (l + 1) < (a l : ℤ) * m l)
    {z₀ : ℤ} (hz₀ : m p < z₀) :
    (a k : ℤ) * m k < z₀ + ∑ l ∈ Finset.Icc p k, ((a l : ℤ) - 1) * m l := by
  induction k with
  | zero =>
    have hp0 : p = 0 := by omega
    subst hp0
    simp only [Finset.Icc_self, Finset.sum_singleton]
    linarith
  | succ k ih =>
    by_cases heq : p = k + 1
    · subst heq
      simp only [Finset.Icc_self, Finset.sum_singleton]
      linarith
    · have hIcc : Finset.Icc p (k + 1) = insert (k + 1) (Finset.Icc p k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc p k := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hprev := ih (by omega) (fun l hl1 hl2 => hm_step l hl1 (by omega))
      have hstep := hm_step k (by omega) (Nat.lt_succ_self k)
      linarith


end AsymCurve
