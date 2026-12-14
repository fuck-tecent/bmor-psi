import Conjectures.Goldbach.MoebiusShiftedPrimesSubexpShift

/-!
Adapted from MoebiusShiftedPrimesSubexpShift (Goldbach-Proofs contributors,
Apache-2.0), specifically the reciprocal prime sum in the major arc argument.
We intersect an arbitrary prime interval with a dyadic interval and exclude
prime divisors of the scale H, which is a factor of the character modulus.
-/

namespace CU.MA
open Filter GoldbachQuasiRh GoldbachSubexpMajor

private lemma norm_nat_cpow_I {k : ℕ} (hk : 0 < k) (u : ℝ) :
    ‖(k : ℂ) ^ ((u : ℂ) * Complex.I)‖ = 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]
  simp

set_option maxHeartbeats 800000 in
private lemma interval_bound
    {C_grh : ℝ} (hC_grh : 0 < C_grh)
    (hgrh_rec : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q)
      (A B : ℕ), 16 ≤ A → A ≤ B → B ≤ 2 * A → ∀ (u : ℝ),
      ‖∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
          χ (p : ZMod Q) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ)‖ ≤
        C_grh * ((if χ = 1 then 1 / (1 + |u|) else 0) +
          (A : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (2 * (Q : ℝ) * (2 + |u| + (B : ℝ))) ^ 2))
    {h P q : ℕ} (lo hi : ℕ) [NeZero (q * h)]
    (hP16 : 16 ≤ P)
    (χ : DirichletCharacter ℂ (q * h)) (u : ℝ) :
    let S_P := ((Finset.Ioc lo hi).filter (fun p => p.Prime ∧ ¬ p ∣ h)).filter (fun p => P ≤ p ∧ p < 2 * P)
    ‖q2l S_P (fun _ => (1 : ℂ)) (q * h) χ u‖ ≤
      1 / (P : ℝ) + C_grh * ((if χ = 1 then 1 / (1 + |u|) else 0) +
        (P : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (2 * ((q * h : ℕ) : ℝ) * (2 + |u| + (2 * P : ℝ))) ^ 2) := by
  intro S_P
  set A := max lo P
  set B := min hi (2 * P - 1)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hsplit : q2l S_P (fun _ => (1 : ℂ)) (q * h) χ u =
      (∑ p ∈ S_P.filter (fun p => p = P), χ (p : ZMod (q * h)) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ)) +
      (∑ p ∈ S_P.filter (fun p => P < p), χ (p : ZMod (q * h)) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ)) := by
    unfold q2l
    simp only [one_mul]
    rw [← Finset.sum_filter_add_sum_filter_not S_P (fun p => p = P)]
    congr 1
    refine Finset.sum_congr (by
      ext p; simp only [Finset.mem_filter, S_P]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, hne⟩; exact ⟨⟨h1, h2, h3⟩, by omega⟩
      · rintro ⟨⟨h1, h2, h3⟩, hgt⟩; exact ⟨⟨h1, h2, h3⟩, by omega⟩) fun _ _ => rfl
  have hpart1 : ‖∑ p ∈ S_P.filter (fun p => p = P),
      χ (p : ZMod (q * h)) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ)‖ ≤ 1 / (P : ℝ) := by
    by_cases hmem : P ∈ S_P
    · have hfilt : S_P.filter (fun p => p = P) = {P} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
      rw [hfilt, Finset.sum_singleton, norm_div, norm_mul, Complex.norm_natCast]
      have hcpow : ‖(P : ℂ) ^ ((u : ℂ) * Complex.I)‖ = 1 := norm_nat_cpow_I (by omega) u
      rw [hcpow, mul_one]
      exact div_le_div_of_nonneg_right (χ.norm_le_one _) hP_pos.le
    · have hfilt : S_P.filter (fun p => p = P) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hp heq; exact hmem (heq ▸ hp)
      rw [hfilt, Finset.sum_empty, norm_zero]
      positivity
  have hpart2_eq : (∑ p ∈ S_P.filter (fun p => P < p),
        χ (p : ZMod (q * h)) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ)) =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
        χ (p : ZMod (q * h)) * (p : ℂ) ^ ((u : ℂ) * Complex.I) / (p : ℂ) := by
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ fun _ _ => rfl
    · intro p hp
      simp only [Finset.mem_filter, S_P, Finset.mem_Ioc, A, B] at hp ⊢
      exact ⟨⟨by omega, by omega⟩, hp.1.1.2.1⟩
    · intro p hp
      rw [Finset.mem_sdiff] at hp
      have h1 := Finset.mem_filter.mp hp.1
      have hIoc := Finset.mem_Ioc.mp h1.1
      have hprime : Nat.Prime p := h1.2
      have hdvd_h : p ∣ h := by
        by_contra hndvd
        apply hp.2
        simp only [Finset.mem_filter, S_P, Finset.mem_Ioc]
        exact ⟨⟨⟨⟨by omega, by omega⟩, hprime, hndvd⟩, by omega, by omega⟩, by omega⟩
      have hdvd_qh : p ∣ q * h := dvd_mul_of_dvd_right hdvd_h q
      have hnotunit : ¬ IsUnit (p : ZMod (q * h)) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        exact hprime.not_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_refl p) hdvd_qh)
      have hzero : χ (p : ZMod (q * h)) = 0 := MulChar.map_nonunit χ hnotunit
      simp [hzero]
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add hpart1 ?_)
  rw [hpart2_eq]
  by_cases hAB : A ≤ B
  · have hA16 : 16 ≤ A := le_trans hP16 (le_max_right _ _)
    have hB2A : B ≤ 2 * A := by omega
    have hrec := hgrh_rec (q * h) χ A B hA16 hAB hB2A u
    refine hrec.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC_grh.le)
    have hPA : (P : ℝ) ≤ (A : ℝ) := by exact_mod_cast le_max_right lo P
    have hBP : (B : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast (show B ≤ 2 * P by omega)
    have hrpow : (A : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (P : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hP_pos hPA (by norm_num)
    have hQpos : (0 : ℝ) < ((q * h : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q * h))
    have hlog_le : Real.log (2 * ((q * h : ℕ) : ℝ) * (2 + |u| + (B : ℝ))) ≤
        Real.log (2 * ((q * h : ℕ) : ℝ) * (2 + |u| + (2 * P : ℝ))) := by
      refine Real.log_le_log (by positivity) ?_
      have : (B : ℝ) ≤ (2 * P : ℝ) := by exact_mod_cast (show B ≤ 2 * P by omega)
      nlinarith [hQpos, abs_nonneg u]
    have hlog_nn : 0 ≤ Real.log (2 * ((q * h : ℕ) : ℝ) * (2 + |u| + (B : ℝ))) := by
      refine Real.log_nonneg ?_
      have hQ1 : (1 : ℝ) ≤ ((q * h : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q * h))
      nlinarith [abs_nonneg u, Nat.cast_nonneg (α := ℝ) B]
    exact mul_le_mul hrpow (pow_le_pow_left₀ hlog_nn hlog_le 2) (sq_nonneg _) (by positivity)
  · have hempty : Finset.Ioc A B = ∅ := Finset.Ioc_eq_empty_of_le (by omega)
    rw [hempty, Finset.filter_empty, Finset.sum_empty, norm_zero]
    have : 0 ≤ (if χ = 1 then 1 / (1 + |u|) else 0) := by split_ifs <;> positivity
    positivity

private lemma log_factor {q H P : ℕ} [NeZero (q*H)] {u : ℝ}
    (hH : 10 ≤ (H : ℝ)) (hq : (q : ℝ) ≤ H) (hP : P ≤ H) (hu : |u| ≤ (H : ℝ)^3) :
    Real.log (2 * ((q*H : ℕ) : ℝ) * (2 + |u| + (2 * P : ℝ))) ^ 2 ≤
      (6 * Real.log (H : ℝ)) ^ 2 := by
  have hm : (1 : ℝ) ≤ ((q*H : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q*H))
  have hn : 1 ≤ 2 * ((q*H : ℕ) : ℝ) * (2 + |u| + (2 * P : ℝ)) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith [abs_nonneg u, Nat.cast_nonneg (α := ℝ) P])
  refine pow_le_pow_left₀ (Real.log_nonneg hn) ?_ 2
  have h1 : (1 : ℝ) ≤ H := by linarith
  have h3 : (H : ℝ) ≤ (H : ℝ)^3 := le_self_pow₀ h1 (by decide)
  have hp : (P : ℝ) ≤ H := by exact_mod_cast hP
  have ht : 2 + |u| + (2 * P : ℝ) ≤ 5 * (H : ℝ)^3 := by linarith
  calc
    _ ≤ Real.log ((H : ℝ)^6) := by
      refine Real.log_le_log (zero_lt_one.trans_le hn) ?_
      rw [Nat.cast_mul]
      calc
        _ ≤ 2 * ((H : ℝ) * H) * (5 * (H : ℝ)^3) := by gcongr
        _ = 10 * (H : ℝ)^5 := by ring
        _ ≤ (H : ℝ) * (H : ℝ)^5 := by gcongr
        _ = (H : ℝ)^6 := by ring
    _ = _ := by rw [Real.log_pow]; norm_num

private lemma pay {D C L P t r : ℝ}
    (hC : 0 < C) (hL : 1 ≤ L) (hcap : 1 + 37*C ≤ L)
    (hP : 1 ≤ P) (hlarge : L^(4*(D+4)) ≤ P)
    (ht : t ≤ L^(-(D+2))) (hr : r ≤ (6*L)^2) :
    1/P + C * (t + P^(-(1/4 : ℝ)) * r) ≤ L^(-D) := by
  have h0 : 0 < L := zero_lt_one.trans_le hL
  have hquarter : P ^ (-(1/4 : ℝ)) ≤ L^(-(D+4)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hlarge (by norm_num : -(1/4 : ℝ) ≤ 0)).trans_eq ?_
    rw [← Real.rpow_mul h0.le]
    ring_nf
  have hone : 1/P ≤ L^(-(D+2)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hP (by norm_num : (-1 : ℝ) ≤ -(1/4 : ℝ))).trans
      (hquarter.trans (Real.rpow_le_rpow_of_exponent_le hL (by linarith)))
  have heq : L^(-(D+4)) * (6*L)^2 = 36 * L^(-(D+2)) := by
    rw [mul_pow, ← mul_assoc, mul_right_comm, ← Real.rpow_two, ← Real.rpow_add h0]
    ring_nf
  calc
    _ ≤ L^(-(D+2)) + C * (L^(-(D+2)) + L^(-(D+4)) * (6*L)^2) := by
      refine add_le_add hone (mul_le_mul_of_nonneg_left (add_le_add ht ?_) hC.le)
      exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans
        (mul_le_mul_of_nonneg_right hquarter (sq_nonneg _))
    _ = (1+37*C) * L^(-(D+2)) := by rw [heq]; ring
    _ ≤ L^2 * L^(-(D+2)) :=
      mul_le_mul_of_nonneg_right (hcap.trans (le_self_pow₀ hL (by decide))) (by positivity)
    _ = _ := by rw [← Real.rpow_two, ← Real.rpow_add h0]; ring_nf

/-- Uniform reciprocal sum over the intersection of two prime intervals. -/
theorem prime_interval_small {ε A0 D : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hA : 1 ≤ A0) (hD : 1 ≤ D) :
    ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H : ℝ);
      ∀ (q lo hi P : ℕ) [NeZero (q*H)], (q : ℝ) ≤ L^A0 →
        Real.exp (L^(ε/8)) ≤ 2 * (P : ℝ) → P ≤ H →
        ∀ (χ : DirichletCharacter ℂ (q*H)) (u : ℝ), |u| ≤ (H : ℝ)^3 →
          (χ ≠ 1 ∨ L^(D+2) ≤ |u|) →
          ‖GoldbachQuasiRh.q2l (((Finset.Ioc lo hi).filter
            (fun p => p.Prime ∧ ¬ p ∣ H)).filter (fun p => P ≤ p ∧ p < 2*P))
              (fun _ => (1 : ℂ)) (q*H) χ u‖ ≤ L^(-D) := by
  obtain ⟨C,hC,hr⟩ := GoldbachSubexp.grh_twisted_prime_reciprocal_sum
  have hl : Tendsto (fun H : ℕ => Real.log (H : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgrowth := eventually_C_log_pow_le_exp_rpow 2 (A0+4*(D+4)) (ε/8) (by positivity)
  filter_upwards [hl.eventually hgrowth, hl.eventually (eventually_ge_atTop 16),
    hl.eventually (eventually_ge_atTop (1+37*C)), eventually_ge_atTop 10]
    with H hg h16 hc hH
  let L := Real.log (H : ℝ)
  change 16 ≤ L at h16
  change 2 * L^(A0+4*(D+4)) ≤ Real.exp (L^(ε/8)) at hg
  have hL : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have hH' : (10 : ℝ) ≤ H := by exact_mod_cast hH
  intro _ q lo hi P _ hq hP huP χ u hu ht
  have hbig : L^(4*(D+4)) ≤ P := by
    have hs := Real.rpow_le_rpow_of_exponent_le hL
      (show 4*(D+4) ≤ A0+4*(D+4) by linarith)
    change Real.exp (L^(ε/8)) ≤ 2 * (P : ℝ) at hP
    linarith only [hs,hg,hP]
  have hP16 : (16 : ℝ) ≤ P := by
    refine h16.trans (le_trans ?_ hbig)
    simpa using (Real.rpow_le_rpow_of_exponent_le hL (show 1 ≤ 4*(D+4) by linarith))
  have hqH : (q : ℝ) ≤ H := by
    have he : Real.exp (L^(ε/8)) ≤ (H : ℝ) := by
      have hs : L^(ε/8) ≤ L := by
        simpa using Real.rpow_le_rpow_of_exponent_le hL (show ε/8 ≤ 1 by linarith)
      exact (Real.exp_le_exp.mpr hs).trans_eq (Real.exp_log (by linarith : 0 < (H : ℝ)))
    have hs := Real.rpow_le_rpow_of_exponent_le hL (show A0 ≤ A0+4*(D+4) by linarith)
    exact hq.trans (hs.trans (by linarith only [hg,he, Nat.cast_nonneg (α := ℝ) H]))
  have hmain : (if χ = 1 then 1/(1+|u|) else 0) ≤ L^(-(D+2)) := by
    split_ifs with h
    · rw [Real.rpow_neg h0.le, one_div]
      exact inv_anti₀ (by positivity) ((ht.resolve_left (not_not.mpr h)).trans (by linarith))
    · positivity
  exact (interval_bound hC hr (h := H) (q := q) lo hi
    (by exact_mod_cast hP16 : 16 ≤ P) χ u).trans
    (pay hC hL hc (by linarith only [hP16]) hbig hmain (log_factor hH' hqH huP hu))

end CU.MA
