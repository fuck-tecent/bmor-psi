import Mathlib

private theorem qs_square_bound {a d : ℕ} (ha : 0 < a) (hd : d ^ 2 ∣ a) :
    a.primeFactors.prod (fun p => p) * d ≤ a := by
  obtain ⟨k, hk⟩ := hd
  have he : a = d * k * d := by rw [hk]; ring
  have hdk : d * k ≠ 0 := by
    intro h
    rw [he, h, zero_mul] at ha
    exact (lt_irrefl 0) ha
  have hdiv : a ∣ (d * k) ^ 2 := by
    refine ⟨k, ?_⟩
    rw [hk]
    ring
  have hs := Nat.primeFactors_mono hdiv (pow_ne_zero 2 hdk)
  rw [Nat.primeFactors_pow (d * k) (by decide : (2 : ℕ) ≠ 0)] at hs
  have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero hdk)
    ((Nat.prod_primeFactors_dvd_iff hdk).mpr hs)
  exact (Nat.mul_le_mul_right d hl).trans he.symm.le

private theorem qs_absorb {x u v r C δ : ℝ} (hx : 0 < x)
    (hv : 0 ≤ v) (hr : 0 ≤ r) (hδ : 0 < δ)
    (hC : C ≤ x ^ (δ / 4)) (hs : u ≤ x ^ (δ / 4))
    (he : r = u * v) (hb : r ≤ x ^ 5) :
    C * r ^ (1 + δ / 10) ≤ v * x ^ δ := by
  have hp : r ^ (δ / 10) ≤ x ^ (δ / 2) := by
    calc
      _ ≤ (x ^ 5) ^ (δ / 10) := Real.rpow_le_rpow hr hb (by positivity)
      _ = x ^ (δ / 2) := by
        rw [← Real.rpow_natCast_mul hx.le 5 (δ / 10)]
        congr 1
        ring
  rw [Real.rpow_one_add' (y := δ / 10) hr (by positivity)]
  calc
    _ ≤ x ^ (δ / 4) * (r * x ^ (δ / 2)) :=
      mul_le_mul hC (mul_le_mul_of_nonneg_left hp hr) (by positivity) (by positivity)
    _ = v * (u * (x ^ (δ / 4) * x ^ (δ / 2))) := by rw [he]; ring
    _ ≤ v * (x ^ (δ / 4) * (x ^ (δ / 4) * x ^ (δ / 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (by positivity)) hv
    _ = v * x ^ δ := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx, show δ / 4 + (δ / 4 + δ / 2) = δ by ring]

theorem Conjectures.QuadraticPrimes.SparseRadicalSquareDivisors : (by
  classical
  exact
    let rad : ℕ → ℕ := fun n => n.primeFactors.prod (fun p => p)
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x y : ℕ,
      0 < x → 0 < y → Nat.Coprime x y →
        ((x+y : ℕ) : ℝ) ≤ C * (rad (x*y*(x+y)) : ℝ)^(1+ε)) →
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (rad n : ℝ) ≤ (n : ℝ)^(δ/4) →
        (↑(n^2+1 : ℕ) : ℝ) ≤ (rad (n^2+1) : ℝ) * (n : ℝ)^δ ∧
        ∀ d : ℕ, d^2 ∣ n^2+1 → (d : ℝ) ≤ (n : ℝ)^δ) := by
  intro rad habc δ hδ
  obtain ⟨C, _, hABC⟩ := habc (δ / 10) (by positivity)
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (δ / 4)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < δ / 4)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually (Filter.eventually_ge_atTop C))
  refine ⟨max 2 N, le_max_left _ _, ?_⟩
  intro n hn hs
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have ha : 0 < n ^ 2 + 1 := by positivity
  have hc : Nat.Coprime (n ^ 2) (n ^ 2 + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have he : rad (n ^ 2 * (n ^ 2 + 1)) = rad n * rad (n ^ 2 + 1) := by
    unfold rad
    rw [hc.primeFactors_mul, Finset.prod_union hc.disjoint_primeFactors,
      Nat.primeFactors_pow n (by decide : (2 : ℕ) ≠ 0)]
  have hb : rad (n ^ 2 * (n ^ 2 + 1)) ≤ n ^ 5 := by
    calc
      _ ≤ n ^ 2 * (n ^ 2 + 1) := Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
      _ ≤ n ^ 2 * (n ^ 2 * n) := by
        have ho : 1 ≤ n ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hn0.ne')
        apply Nat.mul_le_mul_left
        calc
          _ ≤ n ^ 2 + n ^ 2 := Nat.add_le_add_left ho _
          _ = n ^ 2 * 2 := (mul_two _).symm
          _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn2
      _ = n ^ 5 := by ring
  have h := hABC (n ^ 2) 1 (by positivity) (by decide) (Nat.coprime_one_right _)
  rw [mul_one] at h
  have hmain : (↑(n ^ 2 + 1 : ℕ) : ℝ) ≤ (rad (n ^ 2 + 1) : ℝ) * (n : ℝ) ^ δ := by
    refine h.trans (qs_absorb hnR (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) hδ (hN n ((le_max_right _ _).trans hn)) hs ?_ ?_)
    · exact_mod_cast he
    · exact_mod_cast hb
  refine ⟨hmain, ?_⟩
  intro d hd
  have hr : 0 < rad (n ^ 2 + 1) :=
    Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp
  have hrR : 0 < (rad (n ^ 2 + 1) : ℝ) := by exact_mod_cast hr
  apply le_of_mul_le_mul_left _ hrR
  have hbound : rad (n ^ 2 + 1) * d ≤ n ^ 2 + 1 := qs_square_bound ha hd
  exact (show (rad (n ^ 2 + 1) : ℝ) * d ≤ (↑(n ^ 2 + 1 : ℕ) : ℝ) by
    exact_mod_cast hbound).trans hmain
