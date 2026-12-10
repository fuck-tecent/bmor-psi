import Mathlib

namespace LichtmanPascadiBridge

open Finset Polynomial

/-- A nonzero tuple has a nonzero power sum in every block of `n` consecutive powers.
    Interpolation separates a nonzero value, retaining its positive multiplicity. -/
theorem some_power_sum_ne_zero {n : ℕ} (z : Fin n → ℂ) (hz : z ≠ 0) (J : ℕ) :
    ∃ j : Fin n, (∑ r, z r ^ (J + (j : ℕ))) ≠ 0 := by
  classical
  obtain ⟨r₀, hr₀⟩ : ∃ r, z r ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  let T : Finset (Fin n) := univ.filter (fun r => z r ≠ z r₀)
  let P : ℂ[X] := ∏ r ∈ T, (X - C (z r))
  have hne : T ≠ univ := by
    intro h
    have hm : r₀ ∈ T := h.symm ▸ mem_univ r₀
    simpa [T] using hm
  have hdeg : P.natDegree < n := by
    have hu : T.card < n := by simpa using card_lt_card (lt_of_le_of_ne (subset_univ T) hne)
    exact lt_of_le_of_lt (by simpa [P] using natDegree_prod_le T (fun r => X - C (z r))) hu
  have evalP (x : ℂ) : P.eval x = ∏ r ∈ T, (x - z r) := by simp [P, eval_prod]
  have center : P.eval (z r₀) ≠ 0 := by
    rw [evalP]
    exact prod_ne_zero_iff.mpr fun r hr => sub_ne_zero.mpr (Ne.symm (mem_filter.mp hr).2)
  have away (r : Fin n) (h : z r ≠ z r₀) : P.eval (z r) = 0 := by
    rw [evalP]
    exact prod_eq_zero (mem_filter.mpr ⟨mem_univ _, h⟩ : r ∈ T) (sub_self _)
  have hweighted : (∑ r, z r ^ J * P.eval (z r)) ≠ 0 := by
    let U : Finset (Fin n) := univ.filter (fun r => z r = z r₀)
    have hcard : 0 < U.card := card_pos.mpr ⟨r₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have heq : (∑ r, z r ^ J * P.eval (z r)) = (U.card : ℂ) * (z r₀ ^ J * P.eval (z r₀)) := by
      calc
        _ = ∑ r, (if z r = z r₀ then z r₀ ^ J * P.eval (z r₀) else 0) := by
          apply sum_congr rfl
          intro r _
          by_cases h : z r = z r₀
          · simp [h]
          · simp [h, away r h]
        _ = _ := by simp [U, ← sum_filter]
    rw [heq]
    exact mul_ne_zero (by exact_mod_cast hcard.ne') (mul_ne_zero (pow_ne_zero _ hr₀) center)
  by_contra! hzero
  apply hweighted
  calc
    _ = ∑ r, ∑ k ∈ range n, P.coeff k * z r ^ (J + k) := by
      apply sum_congr rfl
      intro r _
      rw [P.eval_eq_sum_range' hdeg, mul_sum]
      apply sum_congr rfl
      intro k _
      rw [pow_add]
      ring
    _ = ∑ k ∈ range n, P.coeff k * (∑ r, z r ^ (J + k)) := by
      rw [sum_comm]
      simp_rw [mul_sum]
    _ = 0 := sum_eq_zero fun k hk => by rw [hzero ⟨k, mem_range.mp hk⟩, mul_zero]

/-- A fixed block has a uniform positive lower bound on the unit sphere. -/
theorem power_window {n : ℕ} (hn : 0 < n) (J : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : Fin n → ℂ, ‖z‖ = 1 →
      ∃ j : Fin n, c ≤ ‖∑ r, z r ^ (J + (j : ℕ))‖ := by
  classical
  let G (z : Fin n → ℂ) : ℝ := ∑ j : Fin n, ‖∑ r, z r ^ (J + (j : ℕ))‖
  have hc : Continuous G := by unfold G; fun_prop
  have good : ∀ z ∈ Metric.sphere (0 : Fin n → ℂ) 1, 0 < G z := by
    intro z hz
    have hz' : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hne : z ≠ 0 := by rintro rfl; simp at hz'
    obtain ⟨j, hj⟩ := some_power_sum_ne_zero z hne J
    exact sum_pos' (fun _ _ => norm_nonneg _) ⟨j, mem_univ _, norm_pos_iff.mpr hj⟩
  obtain ⟨b, hb, hG⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_forall_le' hc.continuousOn good
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨b / n, div_pos hb hn', ?_⟩
  intro z hz
  have hm := hG z (by simpa [Metric.mem_sphere, dist_zero_right] using hz)
  by_contra! h
  have hsum : G z < ∑ _j : Fin n, b / n := by
    apply sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    intro j _
    exact h j
  have hnb : (∑ _j : Fin n, b / n) = b := by simp [mul_div_cancel₀, hn'.ne']
  linarith

end LichtmanPascadiBridge

namespace RankinSelbergNormalization

theorem power_sum_lower {n l J : ℕ} {T c : ℝ} (z : Fin n → ℂ)
    (hT : 0 < T) (hz : ∃ r, T ≤ ‖z r‖)
    (disk : ∀ w : Fin n → ℂ, (∀ r, ‖w r‖ ≤ 1) → (∃ r, ‖w r‖ = 1) →
      ∃ j : ℕ, J ≤ j ∧ j < J + n ∧ c ≤ ‖∑ r, w r ^ j‖) :
    ∃ j : ℕ, J ≤ j ∧ j < J + n ∧ c * T ^ (l * j) ≤ ‖∑ r, z r ^ (l * j)‖ := by
  classical
  obtain ⟨i, hi⟩ := hz
  obtain ⟨r₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun r => ‖z r‖) ⟨i, Finset.mem_univ i⟩
  let R : ℝ := ‖z r₀‖
  have hTR : T ≤ R := hi.trans (hmax i (Finset.mem_univ i))
  have hR : 0 < R := hT.trans_le hTR
  have hC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hnorm : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR.le]
  let w : Fin n → ℂ := fun r => (z r / (R : ℂ)) ^ l
  have inside : ∀ r, ‖w r‖ ≤ 1 := by
    intro r
    change ‖(z r / (R : ℂ)) ^ l‖ ≤ 1
    rw [norm_pow, norm_div, hnorm]
    exact pow_le_one₀ (div_nonneg (norm_nonneg _) hR.le)
      ((div_le_one hR).2 (hmax r (Finset.mem_univ r)))
  have boundary : ‖w r₀‖ = 1 := by
    change ‖(z r₀ / (R : ℂ)) ^ l‖ = 1
    rw [norm_pow, norm_div, hnorm]
    change (R / R) ^ l = 1
    rw [div_self hR.ne', one_pow]
  obtain ⟨j, hj, hjn, hjc⟩ := disk w inside ⟨r₀, boundary⟩
  refine ⟨j, hj, hjn, ?_⟩
  have scale : (R : ℂ) ^ (l * j) * (∑ r, w r ^ j) = ∑ r, z r ^ (l * j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    change (R : ℂ) ^ (l * j) * ((z r / (R : ℂ)) ^ l) ^ j = z r ^ (l * j)
    rw [← pow_mul, div_pow]
    exact mul_div_cancel₀ _ (pow_ne_zero _ hC)
  have norm_scale := congrArg (fun u : ℂ => ‖u‖) scale
  change ‖(R : ℂ) ^ (l * j) * (∑ r, w r ^ j)‖ = _ at norm_scale
  rw [norm_mul, norm_pow, hnorm] at norm_scale
  by_cases hc : 0 ≤ c
  · calc
      c * T ^ (l * j) ≤ c * R ^ (l * j) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hTR _) hc
      _ ≤ ‖∑ r, w r ^ j‖ * R ^ (l * j) :=
        mul_le_mul_of_nonneg_right hjc (pow_nonneg hR.le _)
      _ = ‖∑ r, z r ^ (l * j)‖ := by rw [mul_comm]; exact norm_scale
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hc))
      (pow_nonneg hT.le _)).trans (norm_nonneg _)

end RankinSelbergNormalization

open scoped BigOperators

namespace GoldbachRankinSelberg

private noncomputable def coord (j : Fin 4) : ℂ →+ ℝ :=
  if j = 0 then Complex.reAddGroupHom else
  if j = 1 then -Complex.reAddGroupHom else
  if j = 2 then Complex.imAddGroupHom else -Complex.imAddGroupHom

private theorem coord_le_norm (j : Fin 4) (z : ℂ) : coord j z ≤ ‖z‖ := by
  have hr := Complex.abs_re_le_norm z
  have hi := Complex.abs_im_le_norm z
  fin_cases j <;> norm_num [coord] <;>
    first | exact (le_abs_self _).trans hr | exact (neg_le_abs _).trans hr
          | exact (le_abs_self _).trans hi | exact (neg_le_abs _).trans hi

private theorem exists_large_coord (z : ℂ) {R : ℝ} (h : R ≤ ‖z‖) :
    ∃ j : Fin 4, R ≤ 2 * coord j z := by
  by_cases h₀ : R ≤ 2 * z.re
  · exact ⟨0, by simpa [coord] using h₀⟩
  by_cases h₁ : R ≤ 2 * -z.re
  · refine ⟨1, ?_⟩
    norm_num [coord] at * <;> linarith
  by_cases h₂ : R ≤ 2 * z.im
  · refine ⟨2, ?_⟩
    norm_num [coord] at * <;> linarith
  refine ⟨3, ?_⟩
  have hr : |z.re| < R / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hz := h.trans (Complex.norm_le_abs_re_add_abs_im z)
  by_contra! hn
  norm_num [coord] at hn
  have hi : |z.im| < R / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

theorem exists_sector_fiber {M n : ℕ} (hn : 0 < n) (v : Fin n → Fin M → ℂ)
    (f : Fin M → Fin n) {R : ℝ} (h : ∀ i, R ≤ ‖v (f i) i‖) :
    ∃ (a : Fin n) (S : Finset (Fin M)), M ≤ 4 * n * S.card ∧
      R * (S.card : ℝ) ≤ 2 * ‖∑ i ∈ S, v a i‖ := by
  classical
  choose j hj using fun i => exists_large_coord (v (f i) i) (h i)
  let code (i : Fin M) : Fin n × Fin 4 := (f i, j i)
  let fiber (b : Fin n × Fin 4) : Finset (Fin M) := Finset.univ.filter (code · = b)
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨⟨a, k⟩, _, hm⟩ := Finset.exists_max_image Finset.univ
    (fun b : Fin n × Fin 4 => (fiber b).card) Finset.univ_nonempty
  refine ⟨a, fiber (a,k), ?_, ?_⟩
  · calc
      M = ∑ b : Fin n × Fin 4, (fiber b).card := by
        simpa [fiber] using (Finset.card_eq_sum_card_fiberwise
          (f := code) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
      _ ≤ ∑ _b : Fin n × Fin 4, (fiber (a,k)).card :=
        Finset.sum_le_sum (fun b hb => hm b hb)
      _ = 4 * n * (fiber (a,k)).card := by simp [Nat.mul_comm 4 n]
  · have hsel (i : Fin M) (hi : i ∈ fiber (a,k)) : R ≤ 2 * coord k (v a i) := by
      have he : code i = (a,k) := (Finset.mem_filter.mp hi).2
      have hf : f i = a := congrArg Prod.fst he
      have hk : j i = k := congrArg Prod.snd he
      simpa [hf, hk] using hj i
    calc
      R * ((fiber (a,k)).card : ℝ) = ∑ i ∈ fiber (a,k), R := by simp [mul_comm]
      _ ≤ ∑ i ∈ fiber (a,k), 2 * coord k (v a i) := Finset.sum_le_sum hsel
      _ = 2 * coord k (∑ i ∈ fiber (a,k), v a i) := by rw [map_sum, Finset.mul_sum]
      _ ≤ 2 * ‖∑ i ∈ fiber (a,k), v a i‖ :=
        mul_le_mul_of_nonneg_left (coord_le_norm _ _) (by norm_num)

end GoldbachRankinSelberg

namespace RankinDensity

private theorem chooseLength {n : ℕ} {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) :
    ∃ J : ℕ, 0 < J ∧ (n : ℝ) / J ≤ 4 * θ * ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((n : ℝ) / (4 * θ * ε))
  refine ⟨m+1, by omega, ?_⟩
  have hden : 0 < 4 * θ * ε := by positivity
  have h := (div_lt_iff₀ hden).mp hm
  apply (div_le_iff₀ (by positivity : 0 < ((m+1 : ℕ) : ℝ))).mpr
  push_cast
  nlinarith

private theorem chooseScale {P θ ε D : ℝ} {n J : ℕ}
    (hP : 1 < P) (hθ : 0 < θ) (hθhalf : θ < 1/2)
    (hJ : 0 < J) (hD : 0 < D)
    (hsize : (n : ℝ) / J ≤ 4 * θ * ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ Q : ℝ, 1 ≤ Q → ∃ l : ℕ, 0 < l ∧
      D * Real.sqrt Q ≤ ((P ^ θ) ^ (l * J)) ^ 2 ∧
      P ^ (l * (J+n)) ≤ K * Q ^ ((1 - 2*θ)/(4*θ) + ε) * ((P ^ θ) ^ (l * J)) ^ 2 := by
  let a : ℝ := 1/(4*θ)
  let b : ℝ := 1+(n:ℝ)/J-2*θ
  let A : ℝ := (max 1 D) ^ (1/(2*θ))
  have hP0 : 0 < P := by linarith
  have hJr : (0:ℝ) < J := by exact_mod_cast hJ
  have hα : 0 < a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; have := div_nonneg (Nat.cast_nonneg n) hJr.le; linarith
  have hA : 1 ≤ A := Real.one_le_rpow (le_max_left 1 D) (by positivity)
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hD' : D ≤ A ^ (2*θ) := by
    dsimp [A]
    rw [← Real.rpow_mul (by positivity : 0 ≤ max 1 D)]
    have : (1 / (2*θ)) * (2*θ) = 1 := by field_simp
    rw [this, Real.rpow_one]
    exact le_max_right _ _
  have hPj : 1 < P ^ J := one_lt_pow₀ hP (by omega)
  refine ⟨(P ^ J * A) ^ b, Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  intro Q hQ
  have hQ0 : 0 < Q := by linarith
  have hY : 1 ≤ A * Q ^ a := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hQ hα.le)
  obtain ⟨u, hlow, hupp⟩ := exists_nat_pow_near hY hPj
  let l := u + 1
  let t := (P ^ J) ^ l
  have ht : 0 < t := by dsimp [t]; positivity
  have hlo : A * Q ^ a ≤ t := hupp.le
  have hhi : t ≤ (P ^ J * A) * Q ^ a := by
    change (P ^ J) ^ (u+1) ≤ _
    rw [pow_succ]
    calc
      _ ≤ (A * Q ^ a) * P ^ J := mul_le_mul_of_nonneg_right hlow (by positivity)
      _ = _ := by ring
  have htdef : t = P ^ (l * J) := by
    dsimp [t]; rw [← pow_mul, Nat.mul_comm J l]
  have hW : ((P ^ θ) ^ (l * J)) ^ 2 = t ^ (2*θ) := by
    rw [htdef, ← Real.rpow_mul_natCast hP0.le, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le,
      ← Real.rpow_natCast P (l*J), ← Real.rpow_mul hP0.le]
    congr 1 <;> push_cast <;> ring
  have hmul : a*(2*θ) = (1/2:ℝ) := by dsimp [a]; field_simp; ring
  have hbudget : D * Real.sqrt Q ≤ t ^ (2*θ) := by
    calc
      D * Real.sqrt Q ≤ A ^ (2*θ) * Real.sqrt Q := mul_le_mul_of_nonneg_right hD' (Real.sqrt_nonneg _)
      _ = (A * Q ^ a) ^ (2*θ) := by
        rw [Real.mul_rpow hA0.le (Real.rpow_nonneg hQ0.le a), ← Real.rpow_mul hQ0.le, hmul, Real.sqrt_eq_rpow]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hlo (by positivity)
  have hQB : a*b ≤ (1-2*θ)/(4*θ) + ε := by
    have hsize' := (div_le_iff₀ hJr).mp hsize
    dsimp [a,b]
    apply (le_of_mul_le_mul_right ?_ (by positivity : 0 < 4*θ))
    field_simp
    nlinarith
  have hut : t ^ b ≤ (P ^ J * A) ^ b * Q ^ ((1-2*θ)/(4*θ) + ε) := by
    calc
      _ ≤ ((P ^ J * A) * Q ^ a) ^ b := Real.rpow_le_rpow ht.le hhi hb
      _ = (P ^ J * A) ^ b * Q ^ (a*b) := by rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hQ0.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ hQB) (by positivity)
  have hpower : P ^ (l * (J+n)) = t ^ b * t ^ (2*θ) := by
    rw [← Real.rpow_add ht, htdef, ← Real.rpow_natCast P (l*J), ← Real.rpow_mul hP0.le,
        ← Real.rpow_natCast P (l*(J+n))]
    congr 1
    push_cast
    dsimp [b]
    field_simp
    ring
  refine ⟨l, by dsimp [l]; omega, hW ▸ hbudget, ?_⟩
  rw [hpower, hW]
  exact mul_le_mul_of_nonneg_right hut (by positivity)

end RankinDensity

theorem Conjectures.Goldbach.LichtmanPascadi2024GlnRankinSelbergDensity : (∀ (n p : ℕ) (θ ε C₁ C₂ : ℝ), 1 ≤ n → 2 ≤ p → 0 < θ → θ < (1 : ℝ) / 2 → 0 < ε → 0 < C₁ → 0 < C₂ → ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ) (M : ℕ) (α : Fin M → Fin n → ℂ), 1 ≤ Q → (∀ i : Fin M, ∃ r : Fin n, (p : ℝ) ^ θ ≤ ‖α i r‖) → (∀ (S : Finset (Fin M)) (k : ℕ) (X : ℝ), 1 ≤ k → ((p ^ k : ℕ) : ℝ) ≤ X → Real.exp (-(((p ^ k : ℕ) : ℝ) / X)) * ‖∑ i ∈ S, ∑ r : Fin n, (α i r) ^ k‖ ^ 2 ≤ C₁ * (S.card : ℝ) * X + C₂ * (S.card : ℝ) ^ 2 * Real.sqrt Q) → (M : ℝ) ≤ C * Q ^ ((1 - 2 * θ) / (4 * θ) + ε)) := by
  classical
  intro n p θ ε C₁ C₂ hn hp hθ hh hε hC₁ hC₂
  have hn0 : 0 < n := by omega
  have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨J,hJ,hJsize⟩ := RankinDensity.chooseLength (n:=n) hθ hε
  obtain ⟨c,hc,hwin⟩ := LichtmanPascadiBridge.power_window hn0 J
  let e : ℝ := Real.exp (-1)
  let A : ℝ := e * c^2 / 8
  have he : 0 < e := Real.exp_pos _
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨K,hK,hscale⟩ := RankinDensity.chooseScale (n:=n) (J:=J) hp' hθ hh hJ
    (div_pos hC₂ hA) hJsize
  let E : ℝ := (1 - 2*θ)/(4*θ) + ε
  refine ⟨4*n*(C₁*K/A), by positivity, ?_⟩
  intro Q M α hQ hlarge htrace
  obtain ⟨l,hl,habs,hupper⟩ := hscale Q hQ
  let T : ℝ := (p : ℝ) ^ θ
  let W : ℝ := T ^ (l*J)
  have hT : 0 < T := Real.rpow_pos_of_pos hp0 _
  have hT1 : 1 ≤ T := Real.one_le_rpow hp'.le hθ.le
  have hW : 0 < W := pow_pos hT _
  have herr : C₂ * Real.sqrt Q ≤ A * W^2 := by
    have h := mul_le_mul_of_nonneg_left habs hA.le
    calc
      C₂ * Real.sqrt Q = A * (C₂ / A * Real.sqrt Q) := by field_simp
      _ ≤ _ := h
  let v : Fin n → Fin M → ℂ := fun b i => ∑ r, (α i r) ^ (l * (J+(b:ℕ)))
  have each (i : Fin M) : ∃ b : Fin n, c*W ≤ ‖v b i‖ := by
    have disk (w : Fin n → ℂ) (hle : ∀ r, ‖w r‖ ≤ 1) (heq : ∃ r, ‖w r‖ = 1) :
        ∃ j : ℕ, J ≤ j ∧ j < J+n ∧ c ≤ ‖∑ r, w r ^ j‖ := by
      obtain ⟨u, hu⟩ := heq
      have hnw : ‖w‖ = 1 := le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hle)
        (hu ▸ norm_le_pi_norm w u)
      obtain ⟨j,hj⟩ := hwin w hnw
      exact ⟨J+(j:ℕ), by omega, by omega, hj⟩
    obtain ⟨j,hlo,hhi,hresult⟩ := RankinSelbergNormalization.power_sum_lower
      (l:=l) (J:=J) (T:=T) (c:=c) (α i) hT (hlarge i) disk
    let b : Fin n := ⟨j-J, by omega⟩
    have hj : J+(b:ℕ)=j := by dsimp [b]; omega
    refine ⟨b, ?_⟩
    calc
      c*W ≤ c*T^(l*j) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hT1 (Nat.mul_le_mul_left l hlo)) hc.le
      _ ≤ ‖v b i‖ := by simpa [v,hj] using hresult
  choose f hf using each
  obtain ⟨b,S,hsize,hsector⟩ := GoldbachRankinSelberg.exists_sector_fiber hn0 v f hf
  let k := l * (J+(b:ℕ))
  let X := (p:ℝ)^k
  let s := (S.card:ℝ)
  let U := ‖∑ i ∈ S, v b i‖
  have hk : 1 ≤ k := by change 0 < l*(J+(b:ℕ)); positivity
  have hX : 0 < X := pow_pos hp0 _
  have hXcast : ((p^k : ℕ):ℝ) = X := by push_cast; rfl
  have hupper' : X ≤ K * Q^E * W^2 := by
    calc
      X ≤ (p:ℝ)^(l*(J+n)) := pow_le_pow_right₀ hp'.le
        (Nat.mul_le_mul_left l (by have := b.isLt; omega))
      _ ≤ _ := hupper
  have hq : e * U^2 ≤ C₁ * s * X + C₂ * s^2 * Real.sqrt Q := by
    have h := htrace S k X hk hXcast.le
    rw [hXcast, div_self hX.ne'] at h
    exact h
  have hM : (M:ℝ) ≤ 4*n*s := by dsimp [s]; exact_mod_cast hsize
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hU0 : 0 ≤ U := norm_nonneg _
  have hsq : (c*W*s)^2 ≤ (2*U)^2 :=
    pow_le_pow_left₀ (by positivity) hsector 2
  have hsW : 2*A*W^2*s^2 ≤ e*U^2 := by
    dsimp [A]
    have h := mul_le_mul_of_nonneg_left hsq he.le
    nlinarith only [h]
  have hbad : C₂*s^2*Real.sqrt Q ≤ A*W^2*s^2 := by
    simpa only [mul_right_comm C₂ (s^2) (Real.sqrt Q)] using
      mul_le_mul_of_nonneg_right herr (sq_nonneg s)
  have huse : A*W^2*s^2 ≤ C₁*s*X := by linarith only [hsW,hbad,hq]
  have hSX : A * s ≤ C₁ * K * Q^E := by
    by_cases hs : s=0
    · rw [hs,mul_zero]; positivity
    have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    have h1 : A*W^2*s ≤ C₁*X := by
      apply le_of_mul_le_mul_right _ hspos
      calc
        _ = A*W^2*s^2 := by ring
        _ ≤ C₁*s*X := huse
        _ = _ := by ring
    have h2 := mul_le_mul_of_nonneg_left hupper' hC₁.le
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hW)
    calc
      _ = A*W^2*s := by ring
      _ ≤ C₁*X := h1
      _ ≤ _ := by simpa only [mul_assoc] using h2
  calc
    (M:ℝ) ≤ 4*n*s := hM
    _ ≤ 4*n*((C₁*K/A)*Q^E) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_of_mul_le_mul_right _ hA
      calc
        _ = A*s := mul_comm _ _
        _ ≤ C₁*K*Q^E := hSX
        _ = _ := by field_simp
    _ = _ := by ring
