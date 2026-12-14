import Mathlib

theorem Conjectures.Goldbach.Ms06TwoSquarePadicCorrelationFactorConvergence : (letI := Classical.propDecidable;
∀ (p h : ℕ) (F_p G_p : ℕ → ℝ),
  p.Prime → 1 ≤ h →
  F_p 0 = 1 → G_p 0 = 1 →
  (∀ j : ℕ, 0 ≤ F_p j ∧ F_p j ≤ (((j + 1 : ℕ) : ℝ) ^ 2)) →
  (∀ j : ℕ, 0 ≤ G_p j ∧ G_p j ≤ (((j + 1 : ℕ) : ℝ) ^ 2)) →
  let eh : ℕ := h.factorization p
  let bF : ℕ → ℝ := fun i => if i = 0 then 1 else F_p i - F_p (i - 1)
  let bG : ℕ → ℝ := fun j => if j = 0 then 1 else G_p j - G_p (j - 1)
  let DpF : ℝ := (1 - 1 / (p : ℝ)) * (∑' j : ℕ, F_p j * ((p : ℝ) ^ (- (j : ℤ))))
  let DpG : ℝ := (1 - 1 / (p : ℝ)) * (∑' j : ℕ, G_p j * ((p : ℝ) ^ (- (j : ℤ))))
  let J_div : ℝ :=
    ∑' i : ℕ, ∑' j : ℕ,
      if min i j ≤ eh then bF i * bG j * ((p : ℝ) ^ (- (max i j : ℤ))) else 0
  let J_haar : ℝ :=
    ((Finset.range eh).sum (fun u =>
      F_p u * G_p u * (1 - 1 / (p : ℝ)) * ((p : ℝ) ^ (- (u : ℤ))))) +
    (∑' u : ℕ, if eh < u then
      (F_p u * G_p eh + F_p eh * G_p u) * (1 - 1 / (p : ℝ)) * ((p : ℝ) ^ (- (u : ℤ)))
     else 0) +
    F_p eh * G_p eh * (1 - 2 / (p : ℝ)) * ((p : ℝ) ^ (- (eh : ℤ)))
  J_div = J_haar ∧
  (¬ (p ∣ h) →
    J_div = DpF + DpG - 1 ∧
    J_div / (DpF * DpG) - 1 = - ((DpF - 1) * (DpG - 1)) / (DpF * DpG) ∧
    |J_div / (DpF * DpG) - 1| ≤ 9 / ((p : ℝ) ^ 2))) := by
  have hgen0 : ∀ x a : ℝ, 0 < x → x ≤ 1/2 → 1 - x ≤ a → a ≤ (1 + x) / (1 - x)^2 → |(a - 1) / a| ≤ 3 * x := by
    intro x a hx0 hx2 ha1 ha2
    have hapos : 0 < a := by linarith
    have hxx : 0 < (1 - x)^2 := pow_pos (by linarith) 2
    rw [le_div_iff₀ hxx] at ha2
    rw [abs_le, le_div_iff₀ hapos, div_le_iff₀ hapos]
    constructor
    · nlinarith
    · by_cases hc : 1 - 3 * x ≤ 0
      · nlinarith
      · push_neg at hc
        have h3 : a * (1 - 3 * x) * (1 - x)^2 ≤ (1 + x) * (1 - 3 * x) := by nlinarith
        have h4 : (1 + x) * (1 - 3 * x) ≤ (1 - x)^2 := by nlinarith
        have h5 : a * (1 - 3 * x) ≤ 1 := by
          by_contra hcon; push_neg at hcon; nlinarith
        nlinarith
  intro p h F G hp hh hF0 hG0 hF hG eh bF bG DpF DpG J_div J_haar
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hx0 : (0:ℝ) < (p:ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hx2 : (p:ℝ)⁻¹ ≤ 1/2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp2
  set x : ℝ := (p:ℝ)⁻¹ with hxdef
  have hxn : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx0]; linarith
  have hx1 : x < 1 := by linarith
  have hz : ∀ k : ℕ, (p:ℝ)^(-(k:ℤ)) = x^k := by intro k; rw [zpow_neg, zpow_natCast, inv_pow]
  have h1p : 1 / (p:ℝ) = x := one_div _
  have hQ : HasSum (fun j : ℕ => ((j:ℝ) + 1)^2 * x^j) ((1 + x) / (1 - x)^3) := by
    have a := hasSum_sq_mul_geometric_of_norm_lt_one hxn
    have b := (hasSum_coe_mul_geometric_of_norm_lt_one hxn).mul_left 2
    have c := hasSum_geometric_of_lt_one hx0.le hx1
    convert (a.add b).add c using 1
    · funext j; ring
    · have : (1 - x) ≠ 0 := by linarith
      field_simp
      ring
  have hsumm : ∀ A : ℕ → ℝ, (∀ j, |A j| ≤ ((j:ℝ) + 1)^2) → Summable (fun j => A j * x^j) := by
    intro A hA
    refine Summable.of_norm_bounded hQ.summable (fun j => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hx0 j)]
    exact mul_le_mul_of_nonneg_right (hA j) (pow_nonneg hx0.le j)
  have hshift : ∀ (A : ℕ → ℝ) (k : ℕ), Summable (fun j => A j * x^j) → Summable (fun j => A (j + k) * x^(j + k)) := by
    intro A k hA
    exact (summable_nat_add_iff k).mpr hA
  have hFa : ∀ j, |F j| ≤ ((j:ℝ) + 1)^2 := fun j => by rw [abs_of_nonneg (hF j).1]; have := (hF j).2; push_cast at this; exact this
  have hGa : ∀ j, |G j| ≤ ((j:ℝ) + 1)^2 := fun j => by rw [abs_of_nonneg (hG j).1]; have := (hG j).2; push_cast at this; exact this
  have hdiff : ∀ (A : ℕ → ℝ), (∀ j, 0 ≤ A j ∧ A j ≤ (((j + 1 : ℕ) : ℝ) ^ 2)) → A 0 = 1 → ∀ j, |(if j = 0 then 1 else A j - A (j - 1))| ≤ ((j:ℝ) + 1)^2 := by
    intro A hA hA0 j
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; simp
    · rw [if_neg (by omega)]
      have h1 := hA j; have h2 := hA (j - 1)
      push_cast at h1 h2
      have h3 : ((j - 1 : ℕ) : ℝ) = (j:ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [h3] at h2
      rw [abs_le]; constructor <;> nlinarith
  have hbFa : ∀ j, |bF j| ≤ ((j:ℝ) + 1)^2 := fun j => by have := hdiff F hF hF0 j; convert this using 3
  have hbGa : ∀ j, |bG j| ≤ ((j:ℝ) + 1)^2 := fun j => by have := hdiff G hG hG0 j; convert this using 3
  have hSF := hsumm F hFa
  have hSG := hsumm G hGa
  have hSbF := hsumm bF hbFa
  have hSbG := hsumm bG hbGa
  -- telescoping
  have htel : ∀ (A : ℕ → ℝ), A 0 = 1 → ∀ n, ∑ j ∈ Finset.range (n + 1), (if j = 0 then 1 else A j - A (j - 1)) = A n := by
    intro A hA0 n
    induction n with
    | zero => simp [hA0]
    | succ n ih => rw [Finset.sum_range_succ, ih, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]; ring
  have htelF : ∀ n, ∑ j ∈ Finset.range (n + 1), bF j = F n := fun n => by have := htel F hF0 n; convert this using 3
  have htelG : ∀ n, ∑ j ∈ Finset.range (n + 1), bG j = G n := fun n => by have := htel G hG0 n; convert this using 3
  -- Abel
  have habel : ∀ (A : ℕ → ℝ), Summable (fun j => A j * x^j) → ∀ k, ∑' j, (A (j + (k + 1)) - A (j + k)) * x^(j + (k + 1)) = (1 - x) * ∑' j, A (j + (k + 1)) * x^(j + (k + 1)) - A k * x^(k + 1) := by
    intro A hA k
    have s1 := hshift A (k + 1) hA
    have s2 := hshift A k hA
    have e1 : ∀ j, (A (j + (k + 1)) - A (j + k)) * x^(j + (k + 1)) = A (j + (k + 1)) * x^(j + (k + 1)) - x * (A (j + k) * x^(j + k)) := by
      intro j; rw [show j + (k + 1) = (j + k) + 1 by ring, pow_succ]; ring
    simp_rw [e1]
    rw [Summable.tsum_sub s1 (s2.mul_left x), tsum_mul_left, s2.tsum_eq_zero_add]
    have e2 : ∀ j, A (j + 1 + k) * x^(j + 1 + k) = A (j + (k + 1)) * x^(j + (k + 1)) := by
      intro j; rw [show j + 1 + k = j + (k + 1) by ring]
    simp_rw [e2]
    simp only [zero_add]
    ring
  have hU_succ : ∀ i, ∑' j, G (j + i) * x^(j + i) = G i * x^i + ∑' j, G (j + (i + 1)) * x^(j + (i + 1)) := by
    intro i
    rw [(hshift G i hSG).tsum_eq_zero_add]
    simp only [zero_add]
    congr 1
    apply tsum_congr; intro j; rw [show j + 1 + i = j + (i + 1) by ring]
  have hUI : ∀ n i, ∑' j, G (j + i) * x^(j + i) = ∑ j ∈ Finset.range n, G (i + j) * x^(i + j) + ∑' j, G (j + (i + n)) * x^(j + (i + n)) := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [ih i, Finset.sum_range_succ]
      have := hU_succ (i + n)
      rw [this, show i + (n + 1) = i + n + 1 by ring]
      ring
  have hinner : ∀ i, ∑' j, bG j * x^(max i j) = (1 - x) * ∑' j, G (j + i) * x^(j + i) := by
    intro i
    have sf : Summable (fun j => bG j * x^(max i j)) := by
      refine Summable.of_norm_bounded hQ.summable (fun j => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hx0 _)]
      exact mul_le_mul (hbGa j) (pow_le_pow_of_le_one hx0.le hx1.le (le_max_right i j)) (pow_nonneg hx0.le _) (by positivity)
    rw [← sf.sum_add_tsum_nat_add (i + 1)]
    have head : ∑ j ∈ Finset.range (i + 1), bG j * x^(max i j) = G i * x^i := by
      rw [Finset.sum_congr rfl (fun j hj => by rw [max_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]), ← Finset.sum_mul, htelG]
    have tail : ∑' j, bG (j + (i + 1)) * x^(max i (j + (i + 1))) = ∑' j, (G (j + (i + 1)) - G (j + i)) * x^(j + (i + 1)) := by
      apply tsum_congr; intro j
      rw [max_eq_right (by omega)]
      congr 1
      simp only [bG]
      rw [if_neg (by omega), show j + (i + 1) - 1 = j + i by omega]
    rw [head, tail, habel G hSG i, hU_succ i]
    ring
  have hJdiv : J_div = ∑' i, (if i ≤ eh then bF i * ((1 - x) * ∑' j, G (j + i) * x^(j + i)) else bF i * G eh * x^i) := by
    simp only [J_div]
    apply tsum_congr; intro i
    by_cases hi : i ≤ eh
    · rw [if_pos hi]
      rw [← hinner i, ← tsum_mul_left]
      apply tsum_congr; intro j
      rw [if_pos (show min i j ≤ eh from (min_le_left _ _).trans hi)]
      rw [← Nat.cast_max, hz]; ring
    · rw [if_neg hi]
      rw [tsum_eq_sum (s := Finset.range (eh + 1))]
      · rw [Finset.sum_congr rfl (fun j hj => by
          have hj' := Finset.mem_range.mp hj
          rw [if_pos (show min i j ≤ eh by omega), ← Nat.cast_max, hz, max_eq_left (by omega)])]
        rw [← Finset.sum_mul, ← Finset.mul_sum, htelG]
      · intro j hj
        have hj' : ¬ j < eh + 1 := fun h => hj (Finset.mem_range.mpr h)
        rw [if_neg (show ¬ min i j ≤ eh by omega)]
  have hD : ∑ i ∈ Finset.range (eh + 1), bF i * ∑ j ∈ Finset.Ico i (eh + 1), G j * x^j = ∑ j ∈ Finset.range (eh + 1), F j * G j * x^j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm' (t' := Finset.range (eh + 1)) (s' := fun j => Finset.range (j + 1))]
    · apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_mul, htelF]; ring
    · intro i j; simp only [Finset.mem_range, Finset.mem_Ico]; omega
  have hJ : J_div = (1 - x) * (∑ j ∈ Finset.range (eh + 1), F j * G j * x^j + F eh * ∑' j, G (j + (eh + 1)) * x^(j + (eh + 1))) + G eh * ((1 - x) * ∑' j, F (j + (eh + 1)) * x^(j + (eh + 1)) - F eh * x^(eh + 1)) := by
    rw [hJdiv]
    have sT : Summable (fun i => bF (i + (eh + 1)) * G eh * x^(i + (eh + 1))) :=
      ((hshift bF (eh + 1) hSbF).mul_right (G eh)).congr (fun i => by ring)
    have sR : Summable (fun i => if i ≤ eh then bF i * ((1 - x) * ∑' j, G (j + i) * x^(j + i)) else bF i * G eh * x^i) := by
      refine (summable_nat_add_iff (eh + 1)).mp (sT.congr (fun i => ?_))
      beta_reduce
      rw [if_neg (show ¬ (i + (eh + 1) ≤ eh) by omega)]
    rw [← sR.sum_add_tsum_nat_add (eh + 1)]
    have tail : ∑' i, (if i + (eh + 1) ≤ eh then bF (i + (eh + 1)) * ((1 - x) * ∑' j, G (j + (i + (eh + 1))) * x^(j + (i + (eh + 1)))) else bF (i + (eh + 1)) * G eh * x^(i + (eh + 1)))
        = G eh * ((1 - x) * ∑' j, F (j + (eh + 1)) * x^(j + (eh + 1)) - F eh * x^(eh + 1)) := by
      rw [← habel F hSF eh, ← tsum_mul_left]
      apply tsum_congr; intro i
      rw [if_neg (show ¬ (i + (eh + 1) ≤ eh) by omega)]
      simp only [bF]
      rw [if_neg (by omega), show i + (eh + 1) - 1 = i + eh by omega]
      ring
    rw [tail]
    have hUi : ∀ i ∈ Finset.range (eh + 1), ∑' j, G (j + i) * x^(j + i) = ∑ j ∈ Finset.Ico i (eh + 1), G j * x^j + ∑' j, G (j + (eh + 1)) * x^(j + (eh + 1)) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [hUI (eh + 1 - i) i, show i + (eh + 1 - i) = eh + 1 by omega, Finset.sum_Ico_eq_sum_range]
    have head : ∑ i ∈ Finset.range (eh + 1), (if i ≤ eh then bF i * ((1 - x) * ∑' j, G (j + i) * x^(j + i)) else bF i * G eh * x^i)
        = (1 - x) * (∑ j ∈ Finset.range (eh + 1), F j * G j * x^j + F eh * ∑' j, G (j + (eh + 1)) * x^(j + (eh + 1))) := by
      rw [Finset.sum_congr rfl (fun i hi => by
        rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), hUi i hi])]
      rw [← hD, ← htelF eh, Finset.sum_mul, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [head]
  have hmid : ∀ (f : ℕ → ℝ), (∀ u, u < eh + 1 → f u = 0) → (∀ u, f (u + (eh + 1)) = (F (u + (eh + 1)) * G eh + F eh * G (u + (eh + 1))) * (1 - x) * x^(u + (eh + 1))) →
      ∑' u, f u = (1 - x) * (G eh * ∑' j, F (j + (eh + 1)) * x^(j + (eh + 1)) + F eh * ∑' j, G (j + (eh + 1)) * x^(j + (eh + 1))) := by
    intro f h0 htail
    have s1 := hshift F (eh + 1) hSF
    have s2 := hshift G (eh + 1) hSG
    have e : ∀ u, f (u + (eh + 1)) = ((1 - x) * G eh) * (F (u + (eh + 1)) * x^(u + (eh + 1))) + ((1 - x) * F eh) * (G (u + (eh + 1)) * x^(u + (eh + 1))) := by
      intro u; rw [htail]; ring
    have st : Summable (fun u => f (u + (eh + 1))) := ((s1.mul_left ((1 - x) * G eh)).add (s2.mul_left ((1 - x) * F eh))).congr (fun u => (e u).symm)
    have sf : Summable f := (summable_nat_add_iff (eh + 1)).mp st
    rw [← sf.sum_add_tsum_nat_add (eh + 1), Finset.sum_eq_zero (fun u hu => h0 u (Finset.mem_range.mp hu)), zero_add, tsum_congr e,
      Summable.tsum_add (s1.mul_left _) (s2.mul_left _), tsum_mul_left, tsum_mul_left]
    ring
  have h2p : 2 / (p:ℝ) = 2 * x := by rw [hxdef, div_eq_mul_inv]
  have hJh : J_haar = ∑ u ∈ Finset.range eh, F u * G u * (1 - x) * x^u + (1 - x) * (G eh * ∑' j, F (j + (eh + 1)) * x^(j + (eh + 1)) + F eh * ∑' j, G (j + (eh + 1)) * x^(j + (eh + 1))) + F eh * G eh * (1 - 2 * x) * x^eh := by
    simp only [J_haar, hz, h1p, h2p]
    rw [hmid _ (fun u hu => if_neg (by omega)) (fun u => if_pos (by omega))]
  have hmain : J_div = J_haar := by
    have hs : ∑ u ∈ Finset.range eh, F u * G u * (1 - x) * x^u = (1 - x) * ∑ u ∈ Finset.range eh, F u * G u * x^u := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
    rw [hJ, hJh, Finset.sum_range_succ, hs]
    generalize (∑' j, F (j + (eh + 1)) * x^(j + (eh + 1))) = TF
    generalize (∑' j, G (j + (eh + 1)) * x^(j + (eh + 1))) = TG
    rw [pow_succ]
    ring
  refine ⟨hmain, ?_⟩
  intro hnd
  have heh : eh = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
  have hDp : ∀ (A : ℕ → ℝ), A 0 = 1 → Summable (fun j => A j * x^j) → (1 - 1 / (p:ℝ)) * (∑' j : ℕ, A j * ((p : ℝ) ^ (- (j : ℤ)))) = (1 - x) * (1 + ∑' j, A (j + (0 + 1)) * x^(j + (0 + 1))) := by
    intro A hA0 hA
    simp only [hz, h1p]
    rw [hA.tsum_eq_zero_add, hA0, pow_zero, mul_one]
  have hDpF : DpF = (1 - x) * (1 + ∑' j, F (j + (0 + 1)) * x^(j + (0 + 1))) := hDp F hF0 hSF
  have hDpG : DpG = (1 - x) * (1 + ∑' j, G (j + (0 + 1)) * x^(j + (0 + 1))) := hDp G hG0 hSG
  have hJ0 := hJ
  rw [heh] at hJ0
  rw [Finset.sum_range_one, hF0, hG0, pow_zero, mul_one] at hJ0
  have hJ1 : J_div = DpF + DpG - 1 := by
    rw [hJ0, hDpF, hDpG]
    ring
  have hTnn : ∀ (A : ℕ → ℝ), (∀ j, 0 ≤ A j) → 0 ≤ ∑' j, A (j + (0 + 1)) * x^(j + (0 + 1)) :=
    fun A hA => tsum_nonneg (fun j => mul_nonneg (hA _) (pow_nonneg hx0.le _))
  have hup : ∀ (A : ℕ → ℝ), (∀ j, 0 ≤ A j ∧ A j ≤ (((j + 1 : ℕ) : ℝ) ^ 2)) → Summable (fun j => A j * x^j) →
      (1 - 1 / (p:ℝ)) * (∑' j : ℕ, A j * ((p : ℝ) ^ (- (j : ℤ)))) ≤ (1 + x) / (1 - x)^2 := by
    intro A hA sA
    simp only [hz, h1p]
    have h1 : ∑' j, A j * x^j ≤ ∑' j : ℕ, ((j:ℝ) + 1)^2 * x^j := by
      refine Summable.tsum_le_tsum (fun j => ?_) sA hQ.summable
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx0.le j)
      have := (hA j).2; push_cast at this; exact this
    rw [hQ.tsum_eq] at h1
    have h2 : (1 - x) * ∑' j, A j * x^j ≤ (1 - x) * ((1 + x) / (1 - x)^3) := mul_le_mul_of_nonneg_left h1 (by linarith)
    refine h2.trans (le_of_eq ?_)
    have : (1 - x) ≠ 0 := by linarith
    field_simp
  have hFup : DpF ≤ (1 + x) / (1 - x)^2 := hup F hF hSF
  have hGup : DpG ≤ (1 + x) / (1 - x)^2 := hup G hG hSG
  have hFlo : 1 - x ≤ DpF := by
    rw [hDpF, mul_add, mul_one]; have := hTnn F (fun j => (hF j).1); linarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - x) this]
  have hGlo : 1 - x ≤ DpG := by
    rw [hDpG, mul_add, mul_one]; have := hTnn G (fun j => (hG j).1); linarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - x) this]
  have hFpos : 0 < DpF := by linarith
  have hGpos : 0 < DpG := by linarith
  have hid : J_div / (DpF * DpG) - 1 = - ((DpF - 1) * (DpG - 1)) / (DpF * DpG) := by
    rw [hJ1]; field_simp; ring
  refine ⟨hJ1, hid, ?_⟩
  rw [hid]
  have e9 : 9 / (p:ℝ)^2 = (3 * x) * (3 * x) := by rw [hxdef]; field_simp; ring
  rw [e9, show -((DpF - 1) * (DpG - 1)) / (DpF * DpG) = -(((DpF - 1) / DpF) * ((DpG - 1) / DpG)) by field_simp, abs_neg, abs_mul]
  exact mul_le_mul (hgen0 x DpF hx0 hx2 hFlo hFup) (hgen0 x DpG hx0 hx2 hGlo hGup) (abs_nonneg _) (by linarith)
