import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicMangoldtWeightEnvelope
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicPrimePowerGeometricBudget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Totient

open Set
open scoped BigOperators

namespace DoubledPrincipalAnchor

noncomputable section

private def L (N : ℕ) : ℝ := 1 + Real.log (N : ℝ)

private def decay (N n : ℕ) : ℝ := Real.exp (-(n : ℝ) / N)

private def invSquare (n : ℕ) : ℝ := ((n : ℝ) ^ 2)⁻¹

private def powerMask (N p : ℕ) : ℕ → ℝ :=
  (Set.range (fun a : ℕ => p ^ (a + 1))).indicator (decay N)

private def badMass (N n : ℕ) : ℝ := ∑ p ∈ N.primeFactors, powerMask N p n

private lemma decay_nonneg (N n : ℕ) : 0 ≤ decay N n := (Real.exp_pos _).le

private lemma decay_le_one (N n : ℕ) : decay N n ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

private lemma mask_nonneg (N p n : ℕ) : 0 ≤ powerMask N p n := by
  classical
  unfold powerMask
  rw [Set.indicator_apply]
  split
  · exact decay_nonneg _ _
  · rfl

private lemma mass_nonneg (N n : ℕ) : 0 ≤ badMass N n :=
  Finset.sum_nonneg fun _ _ => mask_nonneg _ _ _

private lemma sinc_sq_double_le (x : ℝ) : Real.sinc (2 * x)^2 ≤ Real.sinc x^2 := by
  by_cases h : x = 0
  · simp [h]
  have he : Real.sinc (2 * x) = Real.sinc x * Real.cos x := by
    rw [Real.sinc_of_ne_zero (mul_ne_zero (by norm_num) h), Real.sinc_of_ne_zero h, Real.sin_two_mul]
    field_simp
  rw [he, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one _)

private lemma primeFactors_card_le (N : ℕ) (hN : 2 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ 2 * L N := by
  have hN₀ : 0 < N := by omega
  have hp : 2 ^ N.primeFactors.card ≤ N := by
    calc
      _ = ∏ p ∈ N.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, p :=
        Finset.prod_le_prod fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
      _ ≤ N := Nat.le_of_dvd hN₀ (Nat.prod_primeFactors_dvd N)
  have hl := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ N.primeFactors.card)
    (by exact_mod_cast hp : (2 : ℝ) ^ N.primeFactors.card ≤ N)
  rw [Real.log_pow] at hl
  have h₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg N.primeFactors.card : 0 ≤ (N.primeFactors.card : ℝ))
  dsimp [L]
  linarith

private lemma decay_sum (N : ℕ) (hN : 2 ≤ N) :
    Summable (decay N) ∧ (∑' n, decay N n) ≤ 2 * (N : ℝ) := by
  change Summable (fun n : ℕ => Real.exp (-(n : ℝ) / N)) ∧
    (∑' n : ℕ, Real.exp (-(n : ℝ) / N)) ≤ 2 * (N : ℝ)
  simpa using
    (Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicPrimePowerGeometricBudget N hN).2
      1 0 (by decide) (by omega)

private lemma mask_sum (N p : ℕ) (hN : 2 ≤ N) (hp : 2 ≤ p) :
    Summable (powerMask N p) ∧ (∑' n, powerMask N p n) ≤ 2 * L N := by
  let f : ℕ → ℕ := fun a => p ^ (a + 1)
  let e : ℕ ≃ Set.range f := Equiv.ofInjective f
    (fun a b hab => Nat.add_right_cancel (Nat.pow_right_injective hp hab))
  have h := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicPrimePowerGeometricBudget N hN).1 p hp
  change Summable (fun a => decay N (f a)) ∧ (∑' a, decay N (f a)) ≤ 2 * L N at h
  change Summable ((Set.range f).indicator (decay N)) ∧
    (∑' n, (Set.range f).indicator (decay N) n) ≤ 2 * L N
  refine ⟨summable_subtype_iff_indicator.mp (e.summable_iff.mp h.1), ?_⟩
  rw [← tsum_subtype, ← e.tsum_eq (fun x : Set.range f => decay N x.1)]
  exact h.2

private lemma mass_sum (N : ℕ) (hN : 2 ≤ N) :
    Summable (badMass N) ∧ (∑' n, badMass N n) ≤ 4 * L N ^ 2 := by
  have h (p : ℕ) (hp : p ∈ N.primeFactors) := mask_sum N p hN (Nat.mem_primeFactors.mp hp).1.two_le
  refine ⟨summable_sum fun p hp => (h p hp).1, ?_⟩
  have hL : 0 ≤ L N := by
    unfold L
    linarith [Real.log_nonneg (by exact_mod_cast Nat.one_le_of_lt (show 0 < N by omega) : (1 : ℝ) ≤ N)]
  unfold badMass
  rw [Summable.tsum_finsetSum (fun p hp => (h p hp).1)]
  calc
    _ ≤ ∑ p ∈ N.primeFactors, 2 * L N := Finset.sum_le_sum fun p hp => (h p hp).2
    _ = (N.primeFactors.card : ℝ) * (2 * L N) := by simp
    _ ≤ (2 * L N) * (2 * L N) := mul_le_mul_of_nonneg_right (primeFactors_card_le N hN) (by positivity)
    _ = _ := by ring

private lemma decay_le_mass (N n : ℕ) (hN : N ≠ 0) (hcop : ¬ N.Coprime n)
    (hΛ : ArithmeticFunction.vonMangoldt n ≠ 0) : decay N n ≤ badMass N n := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
  have hnp : ¬ N.Coprime p := fun hc => hcop (hc.pow_right k)
  have hdiv : p ∣ N := by
    by_contra hd
    exact hnp (hp.coprime_iff_not_dvd.mpr hd).symm
  have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hdiv,hN⟩
  have hr : p ^ k ∈ Set.range (fun a : ℕ => p ^ (a + 1)) := by
    refine ⟨k - 1, ?_⟩
    change p ^ (k - 1 + 1) = p ^ k
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  calc
    _ = powerMask N p (p ^ k) := (Set.indicator_of_mem hr _).symm
    _ ≤ _ := Finset.single_le_sum (fun q _ => mask_nonneg N q _) hmem

private lemma invSquare_sum : Summable invSquare ∧ (∑' n, invSquare n) ≤ 2 := by
  have h : Summable invSquare := Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))
  refine ⟨h,h.tsum_le_of_sum_le ?_⟩
  intro s
  classical
  have he : ∑ n ∈ s.erase 0, invSquare n = ∑ n ∈ s, invSquare n := by
    by_cases hs : 0 ∈ s
    · simpa [invSquare] using (Finset.sum_erase_add s invSquare hs)
    · rw [Finset.erase_eq_of_notMem hs]
  rw [← he]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Ioo 0 (s.sup id + 1)) ?_
    (fun n _ _ => by unfold invSquare; positivity)).trans ?_
  · intro n hn
    exact Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero (Finset.mem_erase.mp hn).1,
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_erase.mp hn).2)⟩
  · simpa [invSquare] using (sum_Ioo_inv_sq_le (α := ℝ) 0 (s.sup id + 1))

private lemma anchor_bounds {η : ℝ} (hη : η ≤ 1 / 16) {n : ℕ} (hn : n ≠ 0) :
    0 ≤ (n : ℝ) ^ (η - 5 / 2) ∧ (n : ℝ) ^ (η - 5 / 2) ≤ invSquare n ∧
    (n : ℝ) ^ (η - 5 / 2) ≤ 1 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have he : η - 5 / 2 ≤ (-2 : ℝ) := by linarith
  have hp := Real.rpow_le_rpow_of_exponent_le h he
  rw [Real.rpow_neg (by positivity), Real.rpow_two] at hp
  exact ⟨Real.rpow_nonneg (by positivity) _,hp,Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)⟩

private lemma final_constant (N : ℕ) (hN : 4000000000000000000 ≤ N) :
    (3072 : ℝ) * L N ^ 4 / N.totient ≤ 1 / 16777216 := by
  let x : ℝ := N
  let M : ℝ := 4000000000000000000
  let z := x / M
  have hx : 0 < x := by dsimp [x]; positivity
  have hM : 0 < M := by norm_num [M]
  have hMz : M ≤ x := by
    change (4000000000000000000 : ℝ) ≤ (N : ℝ)
    exact_mod_cast hN
  have hz : 1 ≤ z := (le_div_iff₀ hM).mpr (by simpa using hMz)
  have hz₀ : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have he : x = M * z := by dsimp only [z]; field_simp
  have hlogM : Real.log M ≤ 44 := by
    have h := Real.log_le_log hM (show M ≤ (2 : ℝ) ^ 62 by norm_num [M])
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h, Real.log_two_lt_d9]
  have hL : L N ≤ 45 * z ^ (1 / 8 : ℝ) := by
    have hlz := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz₀ (1 / 8 : ℝ))
    rw [Real.log_rpow hz₀] at hlz
    have hp : 1 ≤ z ^ (1 / 8 : ℝ) := Real.one_le_rpow hz (by norm_num)
    unfold L
    change 1 + Real.log x ≤ _
    rw [he, Real.log_mul hM.ne' hz₀.ne']
    linarith
  have hL₀ : 0 ≤ L N := by
    unfold L
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))]
  have hL4 : L N ^ 4 ≤ 45 ^ 4 * z ^ (1 / 2 : ℝ) := by
    have hh := pow_le_pow_left₀ hL₀ hL 4
    rw [mul_pow] at hh
    have ex : (z ^ (1 / 8 : ℝ)) ^ 4 = z ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hz₀.le]
      norm_num
    rwa [ex] at hh
  have hMpow : M ^ (1 / 160 : ℝ) ≤ 2 := by
    calc
      _ ≤ ((2 : ℝ) ^ (160 : ℕ)) ^ (1 / 160 : ℝ) :=
        Real.rpow_le_rpow hM.le (by norm_num [M]) (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast_mul (by norm_num)]; norm_num
  have hp : x ^ (1 / 160 : ℝ) ≤ 2 * z ^ (1 / 2 : ℝ) := by
    rw [he, Real.mul_rpow hM.le hz₀.le]
    exact mul_le_mul hMpow (Real.rpow_le_rpow_of_exponent_le hz (by norm_num))
      (Real.rpow_nonneg hz₀.le _) (by norm_num)
  have ht0 : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < N by omega)
  have ht := SqrtPrincipalEndpoint.totient_bound (show 0 < N by omega)
  change x / (N.totient : ℝ) ≤ 8 * x ^ (1 / 160 : ℝ) at ht
  have ht' : 1 / (N.totient : ℝ) ≤ 16 * z ^ (1 / 2 : ℝ) / x := by
    have ht'' := ht.trans (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 8))
    apply (le_div_iff₀ hx).mpr
    calc
      _ = x / (N.totient : ℝ) := by ring
      _ ≤ _ := ht''.trans_eq (by ring)
  calc
    _ = (3072 * L N ^ 4) * (1 / (N.totient : ℝ)) := by ring
    _ ≤ (3072 * 45 ^ 4 * z ^ (1 / 2 : ℝ)) * (16 * z ^ (1 / 2 : ℝ) / x) :=
      mul_le_mul ((mul_le_mul_of_nonneg_left hL4 (by norm_num : (3072 : ℝ) ≥ 0)).trans_eq (by ring))
        ht' (by positivity) (by positivity)
    _ = (3072 * 45 ^ 4 * 16) / M := by
      have hzsq : z ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ) = z := by rw [← Real.rpow_add hz₀]; norm_num
      calc
        _ = ((3072 * 45 ^ 4 * 16) * (z ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ))) / x := by ring
        _ = _ := by rw [hzsq,he]; field_simp
    _ ≤ _ := by norm_num [M]

end
end DoubledPrincipalAnchor

open DoubledPrincipalAnchor

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledPrincipalAnchorDeletions : (by
  classical
  exact
    let w := fun u : ℝ =>
      u^64*Real.exp (84*(1-u))*(Real.sinc (2*Real.pi*(u-1)))^2
    let Λ := ArithmeticFunction.vonMangoldt
    let integralMain := (Real.pi/8)*(∫ u : ℝ in Set.Ioi (0 : ℝ), u^2*w u)
    let count := fun (N : ℕ) (p : ℕ × ℕ) =>
      Real.sqrt ((p.1 : ℝ)/N*((p.2 : ℝ)/N))*Λ p.1*Λ p.2*
        w (((p.1 : ℝ)+(p.2 : ℝ))/N)
    let anchor := fun (η : ℝ) (n : ℕ) => if n = 0 then (0 : ℝ) else 1-(n : ℝ)^(η-5/2)
    let coprimeCount := fun (N : ℕ) (η : ℝ) (p : ℕ × ℕ) =>
      if N.Coprime (p.1*p.2) then count N p*anchor η p.1*anchor η p.2 else 0
    ∀ N : ℕ, 4000000000000000000 ≤ N →
      ∀ η : ℝ, 0 < η → η ≤ 1/16 →
        Summable (count N) ∧ Summable (coprimeCount N η) ∧
        0 ≤ (∑' p : ℕ × ℕ, count N p)-(∑' p : ℕ × ℕ, coprimeCount N η p) ∧
        ((∑' p : ℕ × ℕ, count N p)-(∑' p : ℕ × ℕ, coprimeCount N η p))/
          ((N : ℝ)*(N.totient : ℝ)) ≤ 1/16777216) := by
  classical
  intro w Λ _integralMain count anchor coprimeCount N hN η hη₀ hη
  have hN₂ : 2 ≤ N := by omega
  have hN₀ : 0 < N := by omega
  have hx : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hφ : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr hN₀
  have hL : 1 ≤ L N := by
    unfold L
    linarith [Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1 : ℝ) ≤ N)]
  let C := (128 : ℝ) * L N ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let F (n : ℕ) := badMass N n + invSquare n
  have hD (n : ℕ) : 0 ≤ invSquare n := by unfold invSquare; positivity
  have hF (n : ℕ) : 0 ≤ F n := add_nonneg (mass_nonneg N n) (hD n)
  have hFmass (n : ℕ) : badMass N n ≤ F n := le_add_of_nonneg_right (hD n)
  have hFinv (n : ℕ) : invSquare n ≤ F n := le_add_of_nonneg_left (mass_nonneg N n)
  have hcount₀ (p : ℕ × ℕ) : 0 ≤ count N p := by dsimp only [count,w,Λ]; positivity
  have hcount (p : ℕ × ℕ) : count N p ≤ C * decay N p.1 * decay N p.2 := by
    let x : ℝ := p.1 / (N : ℝ)
    let y : ℝ := p.2 / (N : ℝ)
    let r := x + y
    have hr : ((p.1 : ℝ) + (p.2 : ℝ)) / N = r := by dsimp only [r,x,y]; rw [add_div]
    have h := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicMangoldtWeightEnvelope N p.1 p.2 hN₂).2
    change Real.sqrt (x*y)*r^64*Real.exp (84*(1-r))*Real.sinc (Real.pi*(r-1))^2*
      Λ p.1*Λ p.2 ≤ 128*(L N)^2*Real.exp (-((p.1 : ℝ)+(p.2 : ℝ))/N) at h
    calc
      _ ≤ Real.sqrt (x*y)*r^64*Real.exp (84*(1-r))*Real.sinc (Real.pi*(r-1))^2*Λ p.1*Λ p.2 := by
        dsimp only [count,w]
        rw [hr, show 2 * Real.pi * (r-1) = 2 * (Real.pi * (r-1)) by ring]
        calc
          _ ≤ Real.sqrt (x*y)*Λ p.1*Λ p.2*
              (r^64*Real.exp (84*(1-r))*Real.sinc (Real.pi*(r-1))^2) := by
            dsimp only [x,y,Λ]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (sinc_sq_double_le (Real.pi * (r - 1))) (by positivity))
              (by positivity)
          _ = _ := by ring
      _ ≤ _ := h
      _ = _ := by
        dsimp only [C,decay]
        rw [show -((p.1 : ℝ) + (p.2 : ℝ)) / N = -(p.1 : ℝ) / N + -(p.2 : ℝ) / N by ring,
          Real.exp_add]
        ring
  have ha (n : ℕ) : 0 ≤ anchor η n ∧ anchor η n ≤ 1 := by
    by_cases hn : n = 0
    · simp [anchor,hn]
    · obtain ⟨ha,_,hb⟩ := anchor_bounds hη hn
      simpa only [anchor, ite_eq_right hn] using
        (show 0 ≤ 1 - (n : ℝ) ^ (η-5/2) ∧ 1 - (n : ℝ) ^ (η-5/2) ≤ 1 by constructor <;> linarith)
  have hcop (p : ℕ × ℕ) : 0 ≤ coprimeCount N η p ∧ coprimeCount N η p ≤ count N p := by
    unfold coprimeCount
    split
    · refine ⟨by positivity [(hcount₀ p), (ha p.1).1, (ha p.2).1],?_⟩
      exact (mul_le_of_le_one_right (mul_nonneg (hcount₀ p) (ha p.1).1) (ha p.2).2).trans
        (mul_le_of_le_one_right (hcount₀ p) (ha p.1).2)
    · exact ⟨le_rfl,hcount₀ p⟩
  let loss (p : ℕ × ℕ) := count N p - coprimeCount N η p
  have hmajor (p : ℕ × ℕ) : loss p ≤ C * (F p.1 * decay N p.2 + decay N p.1 * F p.2) := by
    have hp₀ : 0 ≤ decay N p.1 := decay_nonneg _ _
    have hq₀ : 0 ≤ decay N p.2 := decay_nonneg _ _
    by_cases hz : count N p = 0
    · have he : coprimeCount N η p = 0 := le_antisymm (hz ▸ (hcop p).2) (hcop p).1
      simp only [loss, he, hz, sub_self]
      positivity [hF p.1, hF p.2]
    have hnΛ : Λ p.1 ≠ 0 := fun hh => hz (by simp [count,hh])
    have hmΛ : Λ p.2 ≠ 0 := fun hh => hz (by simp [count,hh])
    have hn : p.1 ≠ 0 := fun hh => hnΛ (by simp [Λ,hh])
    have hm : p.2 ≠ 0 := fun hh => hmΛ (by simp [Λ,hh])
    by_cases hc : N.Coprime (p.1 * p.2)
    · have hd : 1 - anchor η p.1 * anchor η p.2 ≤ invSquare p.1 + invSquare p.2 := by
        obtain ⟨ha₀,ha₁,_⟩ := anchor_bounds hη hn
        obtain ⟨hb₀,hb₁,_⟩ := anchor_bounds hη hm
        simp only [anchor, ite_eq_right hn, ite_eq_right hm]
        nlinarith only [ha₁,hb₁,mul_nonneg ha₀ hb₀]
      have hf₁ : decay N p.1 * invSquare p.1 ≤ F p.1 :=
        (mul_le_of_le_one_left (hD p.1) (decay_le_one _ _)).trans (hFinv p.1)
      have hf₂ : decay N p.2 * invSquare p.2 ≤ F p.2 :=
        (mul_le_of_le_one_left (hD p.2) (decay_le_one _ _)).trans (hFinv p.2)
      calc
        _ = count N p * (1 - anchor η p.1 * anchor η p.2) := by simp only [loss,coprimeCount,ite_eq_left hc]; ring
        _ ≤ (C * decay N p.1 * decay N p.2) * (invSquare p.1 + invSquare p.2) :=
          mul_le_mul (hcount p) hd
            (sub_nonneg.mpr ((mul_le_of_le_one_right (ha p.1).1 (ha p.2).2).trans (ha p.1).2)) (by positivity)
        _ = C * ((decay N p.1 * invSquare p.1) * decay N p.2 + decay N p.1 * (decay N p.2 * invSquare p.2)) := by ring
        _ ≤ _ := by gcongr
    · rw [show loss p = count N p by simp [loss,coprimeCount,hc]]
      refine (hcount p).trans ?_
      have hcases : ¬ N.Coprime p.1 ∨ ¬ N.Coprime p.2 := by simpa only [Nat.coprime_mul_iff_right,not_and_or] using hc
      rcases hcases with h | h
      · have hn' := (decay_le_mass N p.1 hN₀.ne' h hnΛ).trans (hFmass p.1)
        have ht : decay N p.1 * decay N p.2 ≤ F p.1 * decay N p.2 + decay N p.1 * F p.2 :=
          (mul_le_mul_of_nonneg_right hn' hq₀).trans (le_add_of_nonneg_right (mul_nonneg hp₀ (hF p.2)))
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ht hC
      · have hm' := (decay_le_mass N p.2 hN₀.ne' h hmΛ).trans (hFmass p.2)
        have ht : decay N p.1 * decay N p.2 ≤ F p.1 * decay N p.2 + decay N p.1 * F p.2 :=
          (mul_le_mul_of_nonneg_left hm' hp₀).trans (le_add_of_nonneg_left (mul_nonneg (hF p.1) hq₀))
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ht hC
  obtain ⟨he,he_sum⟩ := decay_sum N hN₂
  obtain ⟨hmass,hmass_sum⟩ := mass_sum N hN₂
  have hf : Summable F := hmass.add invSquare_sum.1
  have hf_sum : (∑' n, F n) ≤ 4 * L N ^ 2 + 2 := by
    simp only [F,hmass.tsum_add invSquare_sum.1]
    exact add_le_add hmass_sum invSquare_sum.2
  have hc_sum : Summable (count N) :=
    ((he.mul_of_nonneg he (decay_nonneg N) (decay_nonneg N)).mul_left C).of_nonneg_of_le hcount₀
      (fun p => by simpa only [← mul_assoc] using hcount p)
  have hcop_sum : Summable (coprimeCount N η) :=
    hc_sum.of_nonneg_of_le (fun p => (hcop p).1) (fun p => (hcop p).2)
  have hloss : Summable loss := hc_sum.sub hcop_sum
  have hloss₀ (p : ℕ × ℕ) : 0 ≤ loss p := sub_nonneg.mpr (hcop p).2
  have hS₁ := hf.mul_of_nonneg he hF (decay_nonneg N)
  have hS₂ := he.mul_of_nonneg hf (decay_nonneg N) hF
  have hsum : (∑' p, loss p) ≤ (3072 : ℝ) * (N : ℝ) * L N ^ 4 := by
    calc
      _ ≤ ∑' p : ℕ × ℕ, C * (F p.1 * decay N p.2 + decay N p.1 * F p.2) :=
        hloss.tsum_le_tsum hmajor ((hS₁.add hS₂).mul_left C)
      _ = C * 2 * ((∑' n, F n) * ∑' n, decay N n) := by
        rw [tsum_mul_left, hS₁.tsum_add hS₂, ← tsum_mul_tsum_of_summable_norm hf.norm he.norm,
          ← tsum_mul_tsum_of_summable_norm he.norm hf.norm]
        ring
      _ ≤ C * 2 * ((4 * L N ^ 2 + 2) * (2 * (N : ℝ))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hf_sum he_sum (tsum_nonneg (decay_nonneg N)) (by positivity)) (by positivity)
      _ = 2048 * (N : ℝ) * L N ^ 4 + 1024 * (N : ℝ) * L N ^ 2 := by dsimp [C]; ring
      _ ≤ _ := by
        have he₁ : L N ^ 2 ≤ L N ^ 4 := pow_right_mono₀ hL (by decide : 2 ≤ (4 : ℕ))
        nlinarith only [mul_le_mul_of_nonneg_left he₁ (show 0 ≤ (1024 : ℝ) * N by positivity)]
  refine ⟨hc_sum,hcop_sum,?_,?_⟩
  · rw [← hc_sum.tsum_sub hcop_sum]
    exact tsum_nonneg hloss₀
  rw [← hc_sum.tsum_sub hcop_sum]
  refine (div_le_div_of_nonneg_right hsum (mul_nonneg hx.le hφ.le)).trans ?_
  calc
    _ = (3072 : ℝ) * L N ^ 4 / N.totient := by field_simp
    _ ≤ _ := final_constant N hN
