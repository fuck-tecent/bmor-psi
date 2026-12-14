import Conjectures.Erdos.P145.Belyi

/-!
Part I of the Erdos 145 argument: under the abc conjecture, if each of the
k terms n + j M of an arithmetic progression is divisible by the square of a
prime p j, then the product of the p j is at most C n ^ 2 (Langevin, Granville),
via a Belyi polynomial taking the marks to 0 or 1.
-/

open Polynomial Filter

namespace Erdos145

/-- The radical, written as in the abc hypothesis. -/
def rad (m : ℕ) : ℕ := m.primeFactors.prod id

lemma rad_pos (m : ℕ) : 0 < rad m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma rad_le_self {m : ℕ} (hm : m ≠ 0) : rad m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

lemma rad_le_of_subset {a b : ℕ} (h : a.primeFactors ⊆ b.primeFactors) : rad a ≤ rad b :=
  Finset.prod_le_prod_of_subset_of_one_le h fun _ hp _ =>
    (Nat.prime_of_mem_primeFactors hp).one_lt.le

lemma rad_mono {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) : rad a ≤ rad b :=
  rad_le_of_subset (Nat.primeFactors_mono h hb)

lemma rad_mul_le (a b : ℕ) : rad (a * b) ≤ rad a * rad b := by
  have h0 : rad 0 = 1 := by simp [rad]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul, h0, one_mul]; exact rad_pos b
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero, h0, mul_one]; exact rad_pos a
  classical
  unfold rad
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)

lemma rad_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    rad (∏ i ∈ s, f i) ≤ ∏ i ∈ s, rad (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rad]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (rad_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

lemma rad_mul_prime_le {m p : ℕ} (hp : p.Prime) (h : p ^ 2 ∣ m) (hm : m ≠ 0) :
    rad m * p ≤ m := by
  obtain ⟨t, rfl⟩ := h
  have ht : t ≠ 0 := by rintro rfl; simp at hm
  have hpt : p * t ≠ 0 := mul_ne_zero hp.ne_zero ht
  have hsub : (p ^ 2 * t).primeFactors ⊆ (p * t).primeFactors := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq ⊢
    refine ⟨hq.1, ?_, hpt⟩
    rcases (Nat.Prime.dvd_mul hq.1).mp hq.2.1 with h1 | h1
    · exact dvd_mul_of_dvd_left (hq.1.dvd_of_dvd_pow h1) _
    · exact dvd_mul_of_dvd_right h1 _
  calc rad (p ^ 2 * t) * p ≤ (p * t) * p :=
        Nat.mul_le_mul_right _ ((rad_le_of_subset hsub).trans (rad_le_self hpt))
    _ = p ^ 2 * t := by ring

/-- Clearing denominators of a rational polynomial at integer points. -/
lemma int_clear (f : ℚ[X]) : ∃ N : ℕ, 0 < N ∧ ∀ x : ℤ, ∃ z : ℤ,
    (N : ℚ) * f.eval (x : ℚ) = z := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨N₁, hN₁, h₁⟩ := hp
    obtain ⟨N₂, hN₂, h₂⟩ := hq
    refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, fun x => ?_⟩
    obtain ⟨z₁, hz₁⟩ := h₁ x
    obtain ⟨z₂, hz₂⟩ := h₂ x
    refine ⟨z₁ * N₂ + z₂ * N₁, ?_⟩
    push_cast
    rw [eval_add, ← hz₁, ← hz₂]
    ring
  | monomial n a =>
    refine ⟨a.den, a.den_pos, fun x => ⟨a.num * x ^ n, ?_⟩⟩
    rw [eval_monomial]
    push_cast
    rw [← mul_assoc, Rat.den_mul_eq_num]

/-- Growth of a rational polynomial at natural arguments: an upper bound and
a lower bound by half the leading term, for all large arguments. -/
lemma poly_growth (f : ℚ[X]) : ∃ c : ℝ, 0 ≤ c ∧ ∃ x₀ : ℝ, ∀ n : ℕ, x₀ ≤ n →
    |((f.eval (n : ℚ) : ℚ) : ℝ)| ≤ c * (n : ℝ) ^ f.natDegree ∧
    |(f.leadingCoeff : ℝ)| / 2 * (n : ℝ) ^ f.natDegree ≤ |((f.eval (n : ℚ) : ℚ) : ℝ)| := by
  set g := f.map (algebraMap ℚ ℝ) with hgdef
  have hg := Polynomial.isEquivalent_atTop_lead g
  have hdeg : g.natDegree = f.natDegree := natDegree_map _
  have hlc : g.leadingCoeff = f.leadingCoeff := leadingCoeff_map _
  obtain ⟨c, hc⟩ := hg.isBigO.bound
  have hlo := hg.isLittleO.def (c := 1 / 2) (by norm_num)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (hc.and hlo)
  refine ⟨max c 0 * |(f.leadingCoeff : ℝ)|, by positivity, x₀, fun n hn => ?_⟩
  have hev : g.eval (n : ℝ) = ((f.eval (n : ℚ) : ℚ) : ℝ) := by
    rw [hgdef, eval_natCast_map]
    rfl
  obtain ⟨h1, h2⟩ := hx₀ n hn
  simp only [Real.norm_eq_abs, Pi.sub_apply, hev, hdeg, hlc, abs_mul, abs_pow,
    Nat.abs_cast] at h1 h2
  have hb : 0 ≤ |(f.leadingCoeff : ℝ)| * (n : ℝ) ^ f.natDegree := by positivity
  constructor
  · calc _ ≤ c * (|(f.leadingCoeff : ℝ)| * (n : ℝ) ^ f.natDegree) := h1
      _ ≤ max c 0 * (|(f.leadingCoeff : ℝ)| * (n : ℝ) ^ f.natDegree) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hb
      _ = _ := by ring
  · have h3 := abs_sub_abs_le_abs_sub ((f.leadingCoeff : ℝ) * (n : ℝ) ^ f.natDegree)
      ((f.eval (n : ℚ) : ℚ) : ℝ)
    rw [abs_sub_comm, abs_mul, abs_pow, Nat.abs_cast] at h3
    linarith

/-- The abc hypothesis applied to a triple `A + N = B`, for any common divisor. -/
lemma abc_diff
    (abc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A N : ℕ, 0 < A → 0 < N →
      ((A + N : ℕ) : ℝ) ≤ N * K * (rad (A * N * (A + N)) : ℝ) ^ (1 + ε) := by
  obtain ⟨K, hK⟩ := abc ε hε
  refine ⟨max K 0, le_max_right _ _, fun A N hA hN => ?_⟩
  have hg0 : 0 < Nat.gcd A N := Nat.gcd_pos_of_pos_left _ hA
  have hcop := Nat.coprime_div_gcd_div_gcd hg0
  have hAe : A = Nat.gcd A N * (A / Nat.gcd A N) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left A N)).symm
  have hNe : N = Nat.gcd A N * (N / Nat.gcd A N) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right A N)).symm
  generalize A / Nat.gcd A N = a at hcop hAe
  generalize N / Nat.gcd A N = b at hcop hNe
  have hgN : Nat.gcd A N ≤ N := Nat.le_of_dvd hN (Nat.gcd_dvd_right A N)
  generalize Nat.gcd A N = g at hg0 hAe hNe hgN
  subst hAe hNe
  have ha : 0 < a := Nat.pos_of_mul_pos_left hA
  have hb : 0 < b := Nat.pos_of_mul_pos_left hN
  have h1 : Nat.Coprime a (a + b) := Nat.coprime_self_add_right.mpr hcop
  have h2 : Nat.Coprime b (a + b) := Nat.coprime_add_self_right.mpr hcop.symm
  have hpw : ({a, b, a + b} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> subst hx hy <;>
      first | exact (hxy rfl).elim | exact hcop | exact hcop.symm | exact h1 | exact h1.symm | exact h2 | exact h2.symm
  have habc := hK a b (a + b) ha hb (by omega) hpw rfl
  have hrad : (rad (a * b * (a + b)) : ℝ) ≤ rad (g * a * (g * b) * (g * a + g * b)) := by
    have hne : g * a * (g * b) * (g * a + g * b) ≠ 0 := by positivity
    exact_mod_cast rad_mono hne ⟨g ^ 3, by ring⟩
  have hK' : (((a + b : ℕ)) : ℝ) ≤ max K 0 * (rad (a * b * (a + b)) : ℝ) ^ (1 + ε) :=
    habc.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hmono : (rad (a * b * (a + b)) : ℝ) ^ (1 + ε) ≤
      (rad (g * a * (g * b) * (g * a + g * b)) : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow (by positivity) hrad (by positivity)
  have hgb : ((g : ℕ) : ℝ) ≤ ((g * b : ℕ) : ℝ) := by
    exact_mod_cast hgN
  calc (((g * a + g * b : ℕ)) : ℝ) = (g : ℝ) * ((a + b : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((g * b : ℕ) : ℝ) * (max K 0 * (rad (a * b * (a + b)) : ℝ) ^ (1 + ε)) :=
        mul_le_mul hgb hK' (by positivity) (by positivity)
    _ ≤ ((g * b : ℕ) : ℝ) * (max K 0 *
          (rad (g * a * (g * b) * (g * a + g * b)) : ℝ) ^ (1 + ε)) := by
        gcongr
    _ = _ := by ring

/-- Splitting `u (u - N)` with `|u|` large into a product `A (A + N)` of naturals. -/
lemma split_pair (u : ℤ) (N : ℕ) (hN : 0 < N) (h : 2 * (N : ℤ) ≤ |u|) :
    ∃ A : ℕ, 0 < A ∧ ((A * (A + N) : ℕ) : ℤ) = |u * (u - N)| ∧ |u| ≤ ((A + N : ℕ) : ℤ) := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu] at h ⊢
    refine ⟨(u - N).toNat, by omega, ?_, by push_cast; omega⟩
    push_cast
    rw [Int.toNat_of_nonneg (by omega), abs_of_nonneg (by nlinarith)]
    ring
  · rw [abs_of_neg hu] at h ⊢
    refine ⟨(-u).toNat, by omega, ?_, by push_cast; omega⟩
    push_cast
    rw [Int.toNat_of_nonneg (by omega), abs_of_nonneg (by nlinarith)]
    ring

/-- The final real inequality. -/
lemma final_ineq {c₁ K B ρ P x : ℝ} (D : ℕ) (hc₁ : 0 < c₁) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hρ : 0 ≤ ρ) (hP : 1 ≤ P) (hx : 0 < x)
    (h1 : c₁ * x ^ D ≤ K * ρ ^ (1 + 1 / ((D : ℝ) + 1)))
    (h2 : ρ * P ≤ B * x ^ (D + 1)) :
    P ≤ K * B ^ (1 + 1 / ((D : ℝ) + 1)) / c₁ * x ^ 2 := by
  set t : ℝ := 1 + 1 / ((D : ℝ) + 1) with ht
  have ht1 : 1 ≤ t := by
    rw [ht]; linarith [show (0 : ℝ) ≤ 1 / ((D : ℝ) + 1) by positivity]
  have hxt : (x ^ (D + 1)) ^ t = x ^ D * x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    have : ((D + 1 : ℕ) : ℝ) * t = ((D + 2 : ℕ) : ℝ) := by
      rw [ht]; push_cast; field_simp; ring
    rw [this, Real.rpow_natCast, pow_add]
  have h3 : (ρ * P) ^ t ≤ (B * x ^ (D + 1)) ^ t :=
    Real.rpow_le_rpow (by positivity) h2 (by positivity)
  rw [Real.mul_rpow hρ (by positivity), Real.mul_rpow hB (by positivity), hxt] at h3
  have hPt : 0 ≤ P ^ t := by positivity
  have h4 : c₁ * x ^ D * P ^ t ≤ K * B ^ t * x ^ 2 * x ^ D := by
    calc c₁ * x ^ D * P ^ t ≤ K * ρ ^ t * P ^ t := mul_le_mul_of_nonneg_right h1 hPt
      _ = K * (ρ ^ t * P ^ t) := by ring
      _ ≤ K * (B ^ t * (x ^ D * x ^ 2)) := mul_le_mul_of_nonneg_left h3 hK
      _ = _ := by ring
  have hxD : 0 < x ^ D := by positivity
  have h5 : c₁ * P ^ t ≤ K * B ^ t * x ^ 2 := by
    have : x ^ D * (c₁ * P ^ t) ≤ x ^ D * (K * B ^ t * x ^ 2) := by linarith
    exact le_of_mul_le_mul_left this hxD
  have h6 : P ≤ P ^ t := by
    calc P = P ^ (1 : ℝ) := (Real.rpow_one P).symm
      _ ≤ P ^ t := Real.rpow_le_rpow_of_exponent_le hP ht1
  calc P ≤ P ^ t := h6
    _ ≤ K * B ^ t / c₁ * x ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
      linarith

lemma rad_prod_mul_le (k M n : ℕ) (hn : 0 < n) (p : ℕ → ℕ)
    (hp : ∀ j < k, (p j).Prime ∧ (p j) ^ 2 ∣ n + j * M) :
    rad (∏ j ∈ Finset.range k, (n + j * M)) * ∏ j ∈ Finset.range k, p j ≤
      ∏ j ∈ Finset.range k, (n + j * M) := by
  calc _ ≤ (∏ j ∈ Finset.range k, rad (n + j * M)) * ∏ j ∈ Finset.range k, p j :=
        Nat.mul_le_mul_right _ (rad_prod_le _ _)
    _ = ∏ j ∈ Finset.range k, (rad (n + j * M) * p j) := Finset.prod_mul_distrib.symm
    _ ≤ _ := Finset.prod_le_prod fun j hj => by
        have := hp j (Finset.mem_range.mp hj)
        exact rad_mul_prime_le this.1 this.2 (by omega)

theorem abc_ap_bound
    (abc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε))
    (k M : ℕ) (hk : 0 < k) (hM : 0 < M) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ p : ℕ → ℕ,
      (∀ j < k, (p j).Prime ∧ (p j) ^ 2 ∣ n + j * M) →
      (∏ j ∈ Finset.range k, (p j : ℝ)) ≤ C * (n : ℝ) ^ 2 := by
  classical
  let L := AlgebraicClosure ℚ
  let S : Finset L := (Finset.range k).image fun j : ℕ => algebraMap ℚ L (-((j : ℚ) * M))
  obtain ⟨R, E, hR, hE, -, hdvd, hS⟩ := exists_belyi S
  set m := (R * (R - 1)).natDegree with hm
  have hroot : ∀ j ∈ Finset.range k, E.IsRoot (-((j : ℚ) * M)) := by
    intro j hj
    have h := hS _ (Finset.mem_image_of_mem _ hj)
    rw [aeval_algebraMap_apply_eq_algebraMap_eval] at h
    exact (algebraMap ℚ L).injective (h.trans (map_zero _).symm)
  have hinj : Function.Injective fun j : ℕ => -((j : ℚ) * M) := by
    intro i j hij
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
    simp only [neg_inj] at hij
    exact_mod_cast mul_right_cancel₀ hM' hij
  obtain ⟨W, hW⟩ : (∏ j ∈ Finset.range k, (X - C (-((j : ℚ) * M)))) ∣ E :=
    Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C hinj).set_pairwise _)
      fun j hj => dvd_iff_isRoot.mpr (hroot j hj)
  obtain ⟨Q, hQ⟩ := hdvd
  obtain ⟨N, hN, hNR⟩ := int_clear R
  obtain ⟨q₀, hq₀, hq₀Q⟩ := int_clear Q
  obtain ⟨e, he, heW⟩ := int_clear W
  obtain ⟨cR, -, xR, hxR⟩ := poly_growth R
  obtain ⟨cE, hcE, xE, hxE⟩ := poly_growth E
  set D := R.natDegree with hD
  set ε : ℝ := 1 / ((D : ℝ) + 1) with hε
  obtain ⟨K, hK0, hK⟩ := abc_diff abc (ε := ε) (by positivity)
  have hR0 : R ≠ 0 := ne_zero_of_natDegree_gt hR
  have hE0 : E ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  set c₁ : ℝ := |(R.leadingCoeff : ℝ)| / 2 with hc₁
  have hc₁0 : 0 < c₁ := by
    have : (R.leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hR0
    positivity
  have hcEl : 0 < |(E.leadingCoeff : ℝ)| / 2 := by
    have : (E.leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hE0
    positivity
  set B : ℝ := N * q₀ * e * cE with hBdef
  have hB : 0 ≤ B := mul_nonneg (by positivity) hcE
  refine ⟨K * B ^ (1 + ε) / c₁, max (max ⌈xR⌉₊ ⌈xE⌉₊) (max ⌈2 / c₁⌉₊ 1),
    fun n hn p hp => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨hnR, hnE⟩, hn2, hn1⟩ := hn
  have hxRn : xR ≤ n := Nat.ceil_le.mp hnR
  have hxEn : xE ≤ n := Nat.ceil_le.mp hnE
  have h2n : 2 / c₁ ≤ n := Nat.ceil_le.mp hn2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hRlow := (hxR n hxRn).2
  obtain ⟨hEup, hElow⟩ := hxE n hxEn
  rw [hE] at hEup hElow
  have hEn0 : E.eval (n : ℚ) ≠ 0 := by
    intro h0
    have : 0 < |(E.leadingCoeff : ℝ)| / 2 * (n : ℝ) ^ (D + 1) := by positivity
    rw [h0, Rat.cast_zero, abs_zero] at hElow
    linarith
  have hRn2 : 2 ≤ |((R.eval (n : ℚ) : ℚ) : ℝ)| := by
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ D := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ D := pow_le_pow_right₀ (by exact_mod_cast hn1) hR
    have h2 : 2 ≤ c₁ * n := by rw [div_le_iff₀ hc₁0] at h2n; linarith
    have h3 := mul_le_mul_of_nonneg_left h1 hc₁0.le
    linarith
  obtain ⟨u, hu⟩ := hNR n
  obtain ⟨w, hw⟩ := hq₀Q n
  obtain ⟨y, hy⟩ := heW n
  simp only [Int.cast_natCast] at hu hw hy
  set Pn : ℕ := ∏ j ∈ Finset.range k, (n + j * M) with hPn
  have hEval : E.eval (n : ℚ) = (Pn : ℚ) * W.eval (n : ℚ) := by
    rw [hW, eval_mul, eval_prod, hPn]
    push_cast
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    simp only [eval_sub, eval_X, eval_C]
    ring
  set z : ℤ := Pn * y with hzdef
  have hz : (e : ℚ) * E.eval (n : ℚ) = (z : ℚ) := by
    rw [hEval, hzdef]
    push_cast
    rw [← hy]
    ring
  have hEm : E.eval (n : ℚ) ^ m = R.eval (n : ℚ) * (R.eval (n : ℚ) - 1) * Q.eval (n : ℚ) := by
    have := congrArg (eval (n : ℚ)) hQ
    rw [eval_pow, eval_mul, eval_mul, eval_sub, eval_one] at this
    exact this
  have hid : u * (u - N) * (w * e ^ m) = N ^ 2 * q₀ * z ^ m := by
    have : (u : ℚ) * (u - N) * (w * e ^ m) = N ^ 2 * q₀ * (z : ℚ) ^ m := by
      rw [← hu, ← hw, ← hz]
      linear_combination (-(N : ℚ) ^ 2 * q₀ * e ^ m) * hEm
    exact_mod_cast this
  have huR : (u : ℝ) = N * ((R.eval (n : ℚ) : ℚ) : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hu
    push_cast at this
    linarith
  have hu2 : 2 * (N : ℤ) ≤ |u| := by
    have hN' : (0 : ℝ) ≤ N := by positivity
    have : (2 * N : ℝ) ≤ |(u : ℝ)| := by
      rw [huR, abs_mul, Nat.abs_cast]
      nlinarith
    exact_mod_cast this
  obtain ⟨A, hA, hAeq, hAu⟩ := split_pair u N hN hu2
  have hT : A * (A + N) = (u * (u - N)).natAbs := by
    have : ((A * (A + N) : ℕ) : ℤ) = ((u * (u - N)).natAbs : ℤ) := by
      rw [hAeq, Int.natCast_natAbs]
    exact_mod_cast this
  have hzne : z ≠ 0 := by
    intro h0
    have : (e : ℚ) * E.eval (n : ℚ) = 0 := by rw [hz, h0]; simp
    rcases mul_eq_zero.mp this with h | h
    · exact (show (e : ℚ) ≠ 0 by exact_mod_cast he.ne') h
    · exact hEn0 h
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hzne (by rw [hzdef, mul_zero])
  have hNq : N * q₀ ≠ 0 := (Nat.mul_pos hN hq₀).ne'
  have hsub : (A * N * (A + N)).primeFactors ⊆ (N * q₀ * z.natAbs).primeFactors := by
    intro r hr
    rw [Nat.mem_primeFactors] at hr ⊢
    obtain ⟨hr, hrd, -⟩ := hr
    refine ⟨hr, ?_, mul_ne_zero hNq (Int.natAbs_ne_zero.mpr hzne)⟩
    have hrd' : r ∣ N * (A * (A + N)) := by
      have : A * N * (A + N) = N * (A * (A + N)) := by ring
      rwa [this] at hrd
    rcases (Nat.Prime.dvd_mul hr).mp hrd' with h | h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    · rw [hT] at h
      have h2 : r ∣ (N ^ 2 * q₀ * z ^ m : ℤ).natAbs := by
        rw [← hid, Int.natAbs_mul]
        exact dvd_mul_of_dvd_left h _
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
        Int.natAbs_natCast, Int.natAbs_natCast] at h2
      rcases (Nat.Prime.dvd_mul hr).mp h2 with h3 | h3
      · rcases (Nat.Prime.dvd_mul hr).mp h3 with h4 | h4
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow h4) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h4 _) _
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h3) _
  have hzabs : z.natAbs = Pn * y.natAbs := by
    rw [hzdef, Int.natAbs_mul, Int.natAbs_natCast]
  have hradN : rad (A * N * (A + N)) * ∏ j ∈ Finset.range k, p j ≤ N * q₀ * z.natAbs := by
    calc rad (A * N * (A + N)) * ∏ j ∈ Finset.range k, p j
        ≤ rad (N * q₀ * z.natAbs) * ∏ j ∈ Finset.range k, p j :=
          Nat.mul_le_mul_right _ (rad_le_of_subset hsub)
      _ ≤ (N * q₀ * (rad Pn * y.natAbs)) * ∏ j ∈ Finset.range k, p j := by
          apply Nat.mul_le_mul_right
          calc rad (N * q₀ * z.natAbs) ≤ rad (N * q₀) * rad z.natAbs := rad_mul_le _ _
            _ ≤ (N * q₀) * (rad Pn * y.natAbs) := by
              apply Nat.mul_le_mul (rad_le_self hNq)
              rw [hzabs]
              exact (rad_mul_le _ _).trans
                (Nat.mul_le_mul_left _ (rad_le_self (Int.natAbs_ne_zero.mpr hy0)))
      _ = N * q₀ * y.natAbs * (rad Pn * ∏ j ∈ Finset.range k, p j) := by ring
      _ ≤ N * q₀ * y.natAbs * Pn :=
          Nat.mul_le_mul_left _ (rad_prod_mul_le k M n (by omega) p hp)
      _ = N * q₀ * z.natAbs := by rw [hzabs]; ring
  have hzR : (z.natAbs : ℝ) = e * |((E.eval (n : ℚ) : ℚ) : ℝ)| := by
    have h1 : ((z : ℚ) : ℝ) = (e : ℝ) * ((E.eval (n : ℚ) : ℚ) : ℝ) := by
      rw [← hz]; push_cast; ring
    rw [Nat.cast_natAbs, Int.cast_abs, show ((z : ℤ) : ℝ) = ((z : ℚ) : ℝ) by norm_cast, h1,
      abs_mul, Nat.abs_cast]
  have hP1 : (1 : ℝ) ≤ ∏ j ∈ Finset.range k, (p j : ℝ) := by
    have : 0 < ∏ j ∈ Finset.range k, p j :=
      Finset.prod_pos fun j hj => (hp j (Finset.mem_range.mp hj)).1.pos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this.ne'
  have hρP : (rad (A * N * (A + N)) : ℝ) * (∏ j ∈ Finset.range k, (p j : ℝ)) ≤
      B * (n : ℝ) ^ (D + 1) := by
    have h1 : ((rad (A * N * (A + N)) * ∏ j ∈ Finset.range k, p j : ℕ) : ℝ) ≤
        ((N * q₀ : ℕ) : ℝ) * (z.natAbs : ℝ) := by
      rw [← Nat.cast_mul]
      exact_mod_cast hradN
    rw [hzR] at h1
    push_cast at h1
    calc _ ≤ _ := h1
      _ ≤ (N : ℝ) * q₀ * (e * (cE * (n : ℝ) ^ (D + 1))) := by
          gcongr
      _ = _ := by rw [hBdef]; ring
  have hc : c₁ * (n : ℝ) ^ D ≤ K * (rad (A * N * (A + N)) : ℝ) ^ (1 + ε) := by
    have h1 := hK A N hA hN
    have h2 : (|u| : ℝ) ≤ ((A + N : ℕ) : ℝ) := by exact_mod_cast hAu
    have h3 : |(u : ℝ)| = N * |((R.eval (n : ℚ) : ℚ) : ℝ)| := by
      rw [huR, abs_mul, Nat.abs_cast]
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h4 : (N : ℝ) * (c₁ * (n : ℝ) ^ D) ≤ N * (K * (rad (A * N * (A + N)) : ℝ) ^ (1 + ε)) := by
      calc (N : ℝ) * (c₁ * (n : ℝ) ^ D) ≤ N * |((R.eval (n : ℚ) : ℚ) : ℝ)| :=
            mul_le_mul_of_nonneg_left hRlow hN'.le
        _ = |(u : ℝ)| := h3.symm
        _ ≤ _ := h2
        _ ≤ _ := h1
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 hN'
  exact final_ineq D hc₁0 hK0 hB (by positivity) hP1 hnpos hc hρP

end Erdos145
