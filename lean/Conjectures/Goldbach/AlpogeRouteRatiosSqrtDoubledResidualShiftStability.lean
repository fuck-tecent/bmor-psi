import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicMangoldtWeightEnvelope
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicPrimePowerGeometricBudget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Totient
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledCoprimeResidualProjection

/-!
# Stability of the signed residual under changes of anchor

The threshold here is 4·10^15. The principal anchor/deletion theorem
starts at 4·10^18, so we compare with the *coprime* unanchored series
and pay only for the anchors. The resulting normalized loss is at most
1024 (1 + log N)^2 / φ(N).

The geometric and inverse-square estimates, weight comparison, and scaling
calculation below adapt team109's Goldbach proof at 22c76bdce,
`AlpogeRouteRatiosSqrtDoubledPrincipalAnchorDeletions.lean`.
We use the exact doubled coprime residual projection (698022edb).
-/

open Set
open scoped BigOperators

namespace DoubledShiftAnchor

noncomputable section

private def L (N : ℕ) : ℝ := 1 + Real.log (N : ℝ)

private def decay (N n : ℕ) : ℝ := Real.exp (-(n : ℝ) / N)

private def invSquare (n : ℕ) : ℝ := ((n : ℝ) ^ 2)⁻¹

private lemma decay_nonneg (N n : ℕ) : 0 ≤ decay N n := (Real.exp_pos _).le

private lemma decay_le_one (N n : ℕ) : decay N n ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

private lemma sinc_sq_double_le (x : ℝ) : Real.sinc (2 * x)^2 ≤ Real.sinc x^2 := by
  by_cases h : x = 0
  · simp [h]
  have he : Real.sinc (2 * x) = Real.sinc x * Real.cos x := by
    rw [Real.sinc_of_ne_zero (mul_ne_zero (by norm_num) h), Real.sinc_of_ne_zero h, Real.sin_two_mul]
    field_simp
  rw [he, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one _)

private lemma decay_sum (N : ℕ) (hN : 2 ≤ N) :
    Summable (decay N) ∧ (∑' n, decay N n) ≤ 2 * (N : ℝ) := by
  change Summable (fun n : ℕ => Real.exp (-(n : ℝ) / N)) ∧
    (∑' n : ℕ, Real.exp (-(n : ℝ) / N)) ≤ 2 * (N : ℝ)
  simpa using
    (Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicPrimePowerGeometricBudget N hN).2
      1 0 (by decide) (by omega)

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

private lemma final_constant (N : ℕ) (hN : 4000000000000000 ≤ N) :
    (1024 : ℝ) * L N ^ 2 / N.totient ≤ 1 / 16777216 := by
  let x : ℝ := N
  let M : ℝ := 4000000000000000
  let z := x / M
  have hx : 0 < x := by dsimp [x]; positivity
  have hM : 0 < M := by norm_num [M]
  have hMz : M ≤ x := by
    change (4000000000000000 : ℝ) ≤ (N : ℝ)
    exact_mod_cast hN
  have hz : 1 ≤ z := (le_div_iff₀ hM).mpr (by simpa using hMz)
  have hz₀ : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have he : x = M * z := by dsimp only [z]; field_simp
  have hlogM : Real.log M ≤ 44 := by
    have h := Real.log_le_log hM (show M ≤ (2 : ℝ) ^ 62 by norm_num [M])
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h, Real.log_two_lt_d9]
  have hL : L N ≤ 45 * z ^ (1 / 4 : ℝ) := by
    have hlz := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz₀ (1 / 4 : ℝ))
    rw [Real.log_rpow hz₀] at hlz
    have hp : 1 ≤ z ^ (1 / 4 : ℝ) := Real.one_le_rpow hz (by norm_num)
    unfold L
    change 1 + Real.log x ≤ _
    rw [he, Real.log_mul hM.ne' hz₀.ne']
    linarith
  have hL₀ : 0 ≤ L N := by
    unfold L
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))]
  have hL2 : L N ^ 2 ≤ 45 ^ 2 * z ^ (1 / 2 : ℝ) := by
    have hh := pow_le_pow_left₀ hL₀ hL 2
    rw [mul_pow] at hh
    have ex : (z ^ (1 / 4 : ℝ)) ^ 2 = z ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hz₀.le]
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
    _ = (1024 * L N ^ 2) * (1 / (N.totient : ℝ)) := by ring
    _ ≤ (1024 * 45 ^ 2 * z ^ (1 / 2 : ℝ)) * (16 * z ^ (1 / 2 : ℝ) / x) :=
      mul_le_mul ((mul_le_mul_of_nonneg_left hL2 (by norm_num : (1024 : ℝ) ≥ 0)).trans_eq (by ring))
        ht' (by positivity) (by positivity)
    _ = (1024 * 45 ^ 2 * 16) / M := by
      have hzsq : z ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ) = z := by rw [← Real.rpow_add hz₀]; norm_num
      calc
        _ = ((1024 * 45 ^ 2 * 16) * (z ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ))) / x := by ring
        _ = _ := by rw [hzsq,he]; field_simp
    _ ≤ _ := by norm_num [M]

end
end DoubledShiftAnchor

open DoubledShiftAnchor

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma anchor_loss : (by
  classical
  exact
    let w := fun u : ℝ =>
      u^64*Real.exp (84*(1-u))*(Real.sinc (2*Real.pi*(u-1)))^2
    let Λ := ArithmeticFunction.vonMangoldt
    let count := fun (N : ℕ) (p : ℕ × ℕ) =>
      Real.sqrt ((p.1 : ℝ)/N*((p.2 : ℝ)/N))*Λ p.1*Λ p.2*
        w (((p.1 : ℝ)+(p.2 : ℝ))/N)
    let anchor := fun (η : ℝ) (n : ℕ) => if n = 0 then (0 : ℝ) else 1-(n : ℝ)^(η-5/2)
    let coprimeCount := fun (N : ℕ) (η : ℝ) (p : ℕ × ℕ) =>
      if N.Coprime (p.1*p.2) then count N p*anchor η p.1*anchor η p.2 else 0
    let baseline := fun (N : ℕ) (p : ℕ × ℕ) =>
      if N.Coprime (p.1*p.2) then count N p else 0
    ∀ N : ℕ, 4000000000000000 ≤ N →
      ∀ η : ℝ, 0 < η → η ≤ 1/16 →
        0 ≤ (∑' p : ℕ × ℕ, baseline N p)-(∑' p : ℕ × ℕ, coprimeCount N η p) ∧
        ((∑' p : ℕ × ℕ, baseline N p)-(∑' p : ℕ × ℕ, coprimeCount N η p))/
          ((N : ℝ)*(N.totient : ℝ)) ≤ 1/16777216) := by
  classical
  intro w Λ count anchor coprimeCount baseline N hN η _hη₀ hη
  have hN₂ : 2 ≤ N := by omega
  have hN₀ : 0 < N := by omega
  have hx : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hφ : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr hN₀
  let C := (128 : ℝ) * L N ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let F := invSquare
  have hF (n : ℕ) : 0 ≤ F n := by unfold F invSquare; positivity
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
  have hbase (p : ℕ × ℕ) : coprimeCount N η p ≤ baseline N p ∧ baseline N p ≤ count N p := by
    by_cases hc : N.Coprime (p.1*p.2)
    · simp only [baseline, ite_eq_left hc, le_refl, and_true]
      exact (hcop p).2
    · simp only [baseline, coprimeCount, ite_eq_right hc, le_refl, true_and]
      exact hcount₀ p
  let loss (p : ℕ × ℕ) := baseline N p - coprimeCount N η p
  have hmajor (p : ℕ × ℕ) : loss p ≤ C * (F p.1 * decay N p.2 + decay N p.1 * F p.2) := by
    have hp₀ : 0 ≤ decay N p.1 := decay_nonneg _ _
    have hq₀ : 0 ≤ decay N p.2 := decay_nonneg _ _
    by_cases hz : count N p = 0
    · have he : coprimeCount N η p = 0 := le_antisymm (hz ▸ (hcop p).2) (hcop p).1
      have hb : baseline N p = 0 := by simp [baseline,hz]
      simp only [loss, he, hb, sub_self]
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
        (mul_le_of_le_one_left (hF p.1) (decay_le_one _ _))
      have hf₂ : decay N p.2 * invSquare p.2 ≤ F p.2 :=
        (mul_le_of_le_one_left (hF p.2) (decay_le_one _ _))
      calc
        _ = count N p * (1 - anchor η p.1 * anchor η p.2) := by simp only [loss,baseline,coprimeCount,ite_eq_left hc]; ring
        _ ≤ (C * decay N p.1 * decay N p.2) * (invSquare p.1 + invSquare p.2) :=
          mul_le_mul (hcount p) hd
            (sub_nonneg.mpr ((mul_le_of_le_one_right (ha p.1).1 (ha p.2).2).trans (ha p.1).2)) (by positivity)
        _ = C * ((decay N p.1 * invSquare p.1) * decay N p.2 + decay N p.1 * (decay N p.2 * invSquare p.2)) := by ring
        _ ≤ _ := by gcongr
    · simp only [loss, baseline, coprimeCount, ite_eq_right hc, sub_self]
      positivity [hF p.1, hF p.2]
  obtain ⟨he,he_sum⟩ := decay_sum N hN₂
  obtain ⟨hf, hf_sum⟩ : Summable F ∧ (∑' n, F n) ≤ 2 := invSquare_sum
  have hc_sum : Summable (count N) :=
    ((he.mul_of_nonneg he (decay_nonneg N) (decay_nonneg N)).mul_left C).of_nonneg_of_le hcount₀
      (fun p => by simpa only [← mul_assoc] using hcount p)
  have hcop_sum : Summable (coprimeCount N η) :=
    hc_sum.of_nonneg_of_le (fun p => (hcop p).1) (fun p => (hcop p).2)
  have hb_sum : Summable (baseline N) :=
    hc_sum.of_nonneg_of_le (fun p => (hcop p).1.trans (hbase p).1) (fun p => (hbase p).2)
  have hloss : Summable loss := hb_sum.sub hcop_sum
  have hloss₀ (p : ℕ × ℕ) : 0 ≤ loss p := sub_nonneg.mpr (hbase p).1
  have hS₁ := hf.mul_of_nonneg he hF (decay_nonneg N)
  have hS₂ := he.mul_of_nonneg hf (decay_nonneg N) hF
  have hsum : (∑' p, loss p) ≤ (1024 : ℝ) * (N : ℝ) * L N ^ 2 := by
    calc
      _ ≤ ∑' p : ℕ × ℕ, C * (F p.1 * decay N p.2 + decay N p.1 * F p.2) :=
        hloss.tsum_le_tsum hmajor ((hS₁.add hS₂).mul_left C)
      _ = C * 2 * ((∑' n, F n) * ∑' n, decay N n) := by
        rw [tsum_mul_left, hS₁.tsum_add hS₂, ← tsum_mul_tsum_of_summable_norm hf.norm he.norm,
          ← tsum_mul_tsum_of_summable_norm he.norm hf.norm]
        ring
      _ ≤ C * 2 * (2 * (2 * (N : ℝ))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hf_sum he_sum (tsum_nonneg (decay_nonneg N)) (by positivity)) (by positivity)
      _ = _ := by dsimp [C]; ring
  constructor
  · rw [← hb_sum.tsum_sub hcop_sum]
    exact tsum_nonneg hloss₀
  rw [← hb_sum.tsum_sub hcop_sum]
  refine (div_le_div_of_nonneg_right hsum (mul_nonneg hx.le hφ.le)).trans ?_
  calc
    _ = (1024 : ℝ) * L N ^ 2 / N.totient := by field_simp
    _ ≤ _ := final_constant N hN

-- The finite convolution admits a simpler envelope on 0 ≤ n ≤ N.
-- The two losses have identical sums by reflection n ↦ N-n.
private lemma mass_loss : (by
  classical
  exact
    let Λ := ArithmeticFunction.vonMangoldt
    let anchor := fun (η : ℝ) (n : ℕ) => if n = 0 then (0 : ℝ) else 1-(n : ℝ)^(η-5/2)
    let v := fun (N n : ℕ) =>
      Real.sqrt ((n : ℝ)*((N-n : ℕ) : ℝ))/(N : ℝ)^2*Λ n*Λ (N-n)
    let total := fun (N : ℕ) =>
      ∑ n ∈ Finset.range (N+1), if N.Coprime n then v N n else 0
    let mass := fun (N : ℕ) (η : ℝ) =>
      ∑ n ∈ Finset.range (N+1),
        if N.Coprime n then v N n*anchor η n*anchor η (N-n) else 0
    ∀ (N : ℕ), 4000000000000000 ≤ N →
      ∀ η : ℝ, η ≤ 1/16 → 0 ≤ total N - mass N η ∧ total N - mass N η ≤ 1/16777216) := by
  intro Λ anchor v total mass N hN η hη
  have hpos : 0 < N := by omega
  have hx : (0 : ℝ) < N := by positivity
  have hl : 0 ≤ L N := by
    unfold L
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hpos)]
  have hv (n : ℕ) : 0 ≤ v N n := by dsimp [v, Λ]; positivity
  have hb (n : ℕ) (hn : n ≤ N) : Λ n ≤ L N := by
    by_cases hz : n = 0
    · simpa [hz, Λ] using hl
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      ((Real.log_le_log (by positivity : (0:ℝ) < n) (by exact_mod_cast hn : (n:ℝ) ≤ N)).trans
        (le_add_of_nonneg_left zero_le_one))
  let D := L N ^ 2 / (N : ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  have hu (n : ℕ) (hn : n ≤ N) : v N n ≤ D := by
    have hs : Real.sqrt ((n:ℝ) * ((N-n:ℕ):ℝ)) ≤ (N:ℝ) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨hx.le, ?_⟩
      rw [sq]
      exact_mod_cast Nat.mul_le_mul hn (Nat.sub_le N n)
    calc
      _ ≤ (N:ℝ)/(N:ℝ)^2*L N*L N := by
        dsimp only [v, Λ]
        have h1 := hb n hn
        have h2 := hb (N-n) (Nat.sub_le N n)
        dsimp only [Λ] at h1 h2
        gcongr
      _ = D := by unfold D; field_simp
  have ha (n : ℕ) : 0 ≤ anchor η n ∧ anchor η n ≤ 1 := by
    by_cases hn : n = 0
    · simp [anchor, hn]
    obtain ⟨h0, _, h1⟩ := anchor_bounds hη hn
    simp only [anchor, ite_eq_right hn]
    constructor <;> linarith
  dsimp only [total,mass]
  rw [← Finset.sum_sub_distrib]
  constructor
  · apply Finset.sum_nonneg
    intro n _
    split
    · exact sub_nonneg.mpr ((mul_le_of_le_one_right
        (mul_nonneg (hv n) (ha n).1) (ha (N-n)).2).trans
        (mul_le_of_le_one_right (hv n) (ha n).2))
    · exact sub_nonneg.mpr le_rfl
  calc
    _ ≤ ∑ n ∈ Finset.range (N+1), D * (invSquare n + invSquare (N-n)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      split
      · by_cases hz : n = 0
        · simp [hz, v, invSquare]
          positivity
        by_cases hm : N-n = 0
        · simp [hm, v, invSquare]
          positivity
        have hd : 1 - anchor η n * anchor η (N-n) ≤ invSquare n + invSquare (N-n) := by
          obtain ⟨ha₀,ha₁,_⟩ := anchor_bounds hη hz
          obtain ⟨hb₀,hb₁,_⟩ := anchor_bounds hη hm
          simp only [anchor, ite_eq_right hz, ite_eq_right hm]
          nlinarith only [ha₁,hb₁,mul_nonneg ha₀ hb₀]
        rw [mul_assoc, ← mul_one_sub]
        exact mul_le_mul (hu n hn') hd
          (sub_nonneg.mpr ((mul_le_of_le_one_right (ha n).1 (ha (N-n)).2).trans (ha n).2)) hD
      · rw [sub_self]
        unfold invSquare
        positivity
    _ ≤ D * (2 + 2) := by
      have hr := Finset.sum_range_reflect invSquare (N+1)
      rw [Nat.add_sub_cancel] at hr
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hr]
      have hi := (invSquare_sum.1.sum_le_tsum (Finset.range (N+1))
        (fun i _ => by unfold invSquare; positivity)).trans invSquare_sum.2
      exact mul_le_mul_of_nonneg_left (add_le_add hi hi) hD
    _ ≤ (1024 : ℝ) * L N ^ 2 / N.totient := by
      have ht : (0:ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr hpos
      have htn : (N.totient:ℝ) ≤ N := by exact_mod_cast Nat.totient_le N
      rw [show D * (2 + 2) = 4 * L N ^ 2 / N by unfold D; ring]
      gcongr
      norm_num
    _ ≤ _ := final_constant N hN

private lemma residual_change {a b u v r s d S T : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1)
    (e₁ : a+r = d*u) (e₂ : b+s = d*v)
    (pa : 0 ≤ S-a ∧ S-a ≤ 1/16777216)
    (pb : 0 ≤ S-b ∧ S-b ≤ 1/16777216)
    (mu : 0 ≤ T-u ∧ T-u ≤ 1/16777216)
    (mv : 0 ≤ T-v ∧ T-v ≤ 1/16777216) :
    |r-s| ≤ 1/8388608 := by
  have h₁ := mul_le_mul_of_nonneg_left (show u-v ≤ 1/16777216 by linarith) hd
  have h₂ := mul_le_mul_of_nonneg_left (show v-u ≤ 1/16777216 by linarith) hd
  rw [abs_sub_le_iff]
  constructor <;> linarith

open Conjectures.Goldbach

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledResidualShiftStability : (by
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
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let P0 := fun (N : ℕ) (η : ℝ) =>
      (∑' p : ℕ × ℕ, coprimeCount N η p)/((N : ℝ)*(N.totient : ℝ))
    let coeff := fun (N j n : ℕ) (η : ℝ) =>
      if N.Coprime n then
        Λ n/Real.sqrt (n : ℝ)*anchor η n*((n : ℝ)/(N : ℝ))^(j+1)*
          Real.exp (-84*(n : ℝ)/(N : ℝ))
      else 0
    let F := fun (q N j : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η θ : ℝ) =>
      ∑' n : ℕ, (coeff N j n η : ℂ)*χ (n : ZMod q)*
        Complex.exp (((2*Real.pi*θ*(n : ℝ)/(N : ℝ) : ℝ) : ℂ)*Complex.I)
    let spectrum := fun (q N : ℕ) [NeZero q] (η : ℝ) =>
      ∫ θ : ℝ in Set.Icc (-2 : ℝ) 2,
        ((1-|θ|/2)/2)*(Complex.exp (-((2*Real.pi*θ : ℝ) : ℂ)*Complex.I)*
          (∑ χ ∈ prim q, χ (-1 : ZMod q)*∑ j ∈ Finset.range 65,
            (Nat.choose 64 j : ℂ)*F q N j χ η θ*star (F q N (64-j) χ η (-θ)))).re
    let remaining := fun (N : ℕ) (η : ℝ) =>
      Real.exp 84/(N.totient : ℝ)*(∑ q ∈ (N/2).divisors.filter (fun q => 2 ≤ q),
        if hq : q = 0 then 0 else @spectrum q N ⟨hq⟩ η)
    let mass := fun (N : ℕ) (η : ℝ) =>
      ∑ n ∈ Finset.range (N+1),
        if N.Coprime n then
          Real.sqrt ((n : ℝ)*((N-n : ℕ) : ℝ))/(N : ℝ)^2*
            Λ n*Λ (N-n)*anchor η n*anchor η (N-n)
        else 0
    ∀ (N : ℕ), 4000000000000000 ≤ N → Even N →
      ∀ η ξ : ℝ, 0 < η → η ≤ 1/16 → 0 < ξ → ξ ≤ 1/16 →
        |remaining N η - remaining N ξ| ≤ 1/8388608) := by
  intro w Λ integralMain count anchor coprimeCount prim P0 coeff F spectrum remaining mass
    N hN hEven η ξ hη hη' hξ hξ'
  have hpos : 0 < N := by omega
  have hφ : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr hpos
  have hdiv : N/2 ∣ N := Nat.div_dvd_of_dvd hEven.two_dvd
  have hd : ((N/2).totient : ℝ) / (N.totient : ℝ) ≤ 1 := by
    rw [div_le_one hφ]
    exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hpos) (Nat.totient_dvd_of_dvd hdiv)
  let S := (∑' p : ℕ × ℕ, if N.Coprime (p.1*p.2) then count N p else 0) /
    ((N:ℝ) * (N.totient:ℝ))
  have hp (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/16) :
      0 ≤ S - P0 N t ∧ S - P0 N t ≤ 1/16777216 := by
    obtain ⟨hn, hb⟩ := anchor_loss N hN t ht ht'
    dsimp only [S, P0]
    rw [← sub_div]
    exact ⟨div_nonneg hn (by positivity), hb⟩
  exact residual_change (by positivity) hd
    (AlpogeRouteRatiosSqrtDoubledCoprimeResidualProjection N (by omega) hEven η hη hη')
    (AlpogeRouteRatiosSqrtDoubledCoprimeResidualProjection N (by omega) hEven ξ hξ hξ')
    (hp η hη hη') (hp ξ hξ hξ') (mass_loss N hN η hη') (mass_loss N hN ξ hξ')
