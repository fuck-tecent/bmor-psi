import Conjectures.Goldbach.PcSphericalMeanSquare.WeightFourier
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseFixedShiftApDistribution1
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseFixedShiftApDistribution2

namespace SphMS
noncomputable section
open Finset
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.MinorArcs
open PCMom PCFourier PCDist
open scoped Classical

namespace PCSphere

theorem low_box_fourier_le {b H : ℕ} (lo hi : Fin (H + 1) → ℕ)
    (θ : ℝ) :
    let B := Fintype.piFinset (fun j : Fin (H + 1) => Icc (lo j) (hi j))
    let m_shift : ℕ → ℕ := fun i =>
      if hi' : i < H then (Icc (lo (Fin.succ ⟨i, hi'⟩)) (hi (Fin.succ ⟨i, hi'⟩))).card else b
    ‖∑ x ∈ B, ee ((valD b x : ℝ) * θ)‖ ≤
      (B.card : ℝ) * PCDist.A b m_shift H ((b : ℝ) * θ) := by
  intro B m_shift
  let f : Fin (H + 1) → ℕ → ℂ := fun j n => ee ((n : ℝ) * ((b : ℝ) ^ (j : ℕ) * θ))
  have hprod : (∑ x ∈ B, ee ((valD b x : ℝ) * θ)) =
      ∏ j : Fin (H + 1), ∑ n ∈ Icc (lo j) (hi j), f j n := by
    dsimp only [B]
    rw [prod_univ_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [valD, Nat.cast_sum, sum_mul, PCDist.ee_sum]
    refine prod_congr rfl fun j _ => ?_
    dsimp only [f]
    rw [Nat.cast_mul, Nat.cast_pow]
    congr 1
    ring
  rw [hprod, norm_prod]
  have hcard : (B.card : ℝ) = ∏ j : Fin (H + 1), ((Icc (lo j) (hi j)).card : ℝ) := by
    dsimp only [B]
    rw [Fintype.card_piFinset, Nat.cast_prod]
  rw [hcard, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h0 : ‖∑ n ∈ Icc (lo 0) (hi 0), f 0 n‖ ≤ ((Icc (lo 0) (hi 0)).card : ℝ) := by
    dsimp only [f]
    rw [PCDist.ee_digit]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (PCMom.gu _ _)
  have htail : (∏ i : Fin H, ‖∑ n ∈ Icc (lo i.succ) (hi i.succ), f i.succ n‖) =
      (∏ i : Fin H, ((Icc (lo i.succ) (hi i.succ)).card : ℝ)) *
        PCDist.A b m_shift H ((b : ℝ) * θ) := by
    unfold PCDist.A
    rw [← Fin.prod_univ_eq_prod_range, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    dsimp only [f, m_shift]
    rw [PCDist.ee_digit, dite_eq_left_of_eq_true (eq_true i.2)]
    congr 2
    · rw [Fin.val_succ, pow_succ]
      ring
  rw [htail, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h0 (prod_nonneg fun _ _ => Nat.cast_nonneg _))
    (PCDist.A_nn _ _ _ _)

theorem exact_rat_shift_lower {b r a : ℕ} (hr : 1 < r) (hcop_rb : r.Coprime b)
    (hcop_ar : a.Coprime r) (i : ℕ) :
    1 ≤ (r : ℝ) * |PCFourier.shift ((b : ℝ) ^ i * ((a : ℝ) / (r : ℝ)))| := by
  let x : ℝ := (b : ℝ) ^ i * ((a : ℝ) / (r : ℝ))
  let m : ℤ := round x
  have hne : ((b ^ i * a : ℕ) : ℤ) - m * (r : ℤ) ≠ 0 := by
    intro h0
    have hdvd_z : (r : ℤ) ∣ ((b ^ i * a : ℕ) : ℤ) := ⟨m, by linarith⟩
    have hdvd : r ∣ b ^ i * a := Int.natCast_dvd_natCast.mp hdvd_z
    have hr_cop : r.Coprime (b ^ i * a) := (hcop_rb.pow_right i).mul_right hcop_ar.symm
    have hr1 : r ∣ 1 := hr_cop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl r) hdvd
    have : r ≤ 1 := Nat.le_of_dvd one_pos hr1
    omega
  have hgap : (1 : ℝ) ≤ |(((b ^ i * a : ℕ) : ℤ) - m * (r : ℤ) : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |((b ^ i * a : ℕ) : ℤ) - m * (r : ℤ)| := Int.one_le_abs hne
    exact_mod_cast h1
  have hid : (((b ^ i * a : ℕ) : ℤ) - m * (r : ℤ) : ℝ) = (r : ℝ) * PCFourier.shift x := by
    unfold PCFourier.shift
    dsimp only [x, m]
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  rwa [hid, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)] at hgap

theorem small_denom_decay {b H L_sh k r a : ℕ} {m : ℕ → ℕ}
    (hb : 100 ≤ b) (hm : PCDist.Valid b m H)
    (hL : (PCDist.rho b) ^ L_sh ≤ ((b : ℝ) ^ 4)⁻¹)
    (hk : 0 < k) (hH : L_sh * k * (k + 1) ≤ H)
    (hr1 : 1 < r) (hrk : r ≤ b ^ k) (hcop_rb : r.Coprime b) (hcop_ar : a.Coprime r) :
    PCDist.A b m H ((a : ℝ) / (r : ℝ)) ≤ (((b : ℝ) ^ k) ^ 4)⁻¹ := by
  have hcut := PCDist.A_cut b m hH ((a : ℝ) / (r : ℝ))
  have hhit : ∀ i, i < (L_sh * k) * (k + 1) →
      1 < 2 * (b : ℝ) ^ (k + 1) * |PCFourier.shift ((b : ℝ) ^ i * ((a : ℝ) / (r : ℝ)))| := by
    intro i _
    have h1 := exact_rat_shift_lower hr1 hcop_rb hcop_ar i
    have hr_le : (r : ℝ) ≤ (b : ℝ) ^ k := by exact_mod_cast hrk
    have hb_ge : (100 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hsh_nn : 0 ≤ |PCFourier.shift ((b : ℝ) ^ i * ((a : ℝ) / (r : ℝ)))| := abs_nonneg _
    have hmul : (r : ℝ) * |PCFourier.shift ((b : ℝ) ^ i * ((a : ℝ) / (r : ℝ)))| ≤
        (b : ℝ) ^ k * |PCFourier.shift ((b : ℝ) ^ i * ((a : ℝ) / (r : ℝ)))| :=
      mul_le_mul_of_nonneg_right hr_le hsh_nn
    have hpow_succ : 2 * (b : ℝ) ^ (k + 1) = 2 * (b : ℝ) * (b : ℝ) ^ k := by
      rw [pow_succ]; ring
    rw [hpow_succ, mul_assoc]
    nlinarith
  have hsh := PCDist.shrink_many hb (fun i hi => hm i (hi.trans_le hH)) hhit (by omega : 0 < k + 1)
  refine hcut.trans (hsh.trans ?_)
  rw [pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (PCDist.rho_spec hb).1.le _) hL k).trans_eq ?_
  rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm]

theorem large_band_sum {b H n : ℕ} {m : ℕ → ℕ}
    (hb : 100 ≤ b) (hm : PCDist.Valid b m H) (h2n : 2 * n + 2 ≤ H) :
    ∑ r ∈ Ico (b ^ n) (b ^ (n + 1)),
      ∑ a ∈ (range r).filter (fun a => 1 ≤ a ∧ a.Coprime r),
        PCDist.A b m H ((a : ℝ) / (r : ℝ)) ≤
      ((b : ℝ) ^ (12 / 25 : ℝ)) ^ (2 * n + 2) := by
  let B_hi := b ^ (n + 1)
  have hB_pos : 0 < B_hi := pow_pos (by omega) _
  let pairs := (Ico (b ^ n) B_hi).biUnion (fun r =>
    ((range r).filter (fun a => 1 ≤ a ∧ a.Coprime r)).image (fun a => r * B_hi + a))
  let x_of : ℕ → ℝ := fun idx => ((Nat.mod idx B_hi : ℕ) : ℝ) / ((idx / B_hi : ℕ) : ℝ)
  have henc : ∀ r ∈ Ico (b ^ n) B_hi, ∀ a ∈ (range r).filter (fun a => 1 ≤ a ∧ a.Coprime r),
      (r * B_hi + a) / B_hi = r ∧ Nat.mod (r * B_hi + a) B_hi = a := by
    intro r hr a ha
    have ha_lt : a < B_hi := (mem_range.mp (mem_filter.mp ha).1).trans (mem_Ico.mp hr).2
    refine ⟨?_, ?_⟩
    · rw [mul_comm r B_hi, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt ha_lt, add_zero]
    · change HMod.hMod (r * B_hi + a) B_hi = a
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha_lt]
  have hx_mem : ∀ idx ∈ pairs, 0 ≤ x_of idx ∧ x_of idx < 1 := by
    intro idx hidx
    obtain ⟨r, hr, himg⟩ := mem_biUnion.mp hidx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp himg
    obtain ⟨hd, hmd⟩ := henc r hr a ha
    dsimp only [x_of]
    rw [hd, hmd]
    have ha_lt : a < r := mem_range.mp (mem_filter.mp ha).1
    have hr_pos : 0 < r := by omega
    exact ⟨by positivity, (div_lt_one (by exact_mod_cast hr_pos)).mpr (by exact_mod_cast ha_lt)⟩
  have hsep : ∀ i ∈ pairs, ∀ j ∈ pairs, i ≠ j →
      1 ≤ (b : ℝ) ^ (2 * n + 2) * |x_of i - x_of j| := by
    intro i hi j hj hij
    obtain ⟨r₁, hr₁, himg₁⟩ := mem_biUnion.mp hi
    obtain ⟨a₁, ha₁, rfl⟩ := mem_image.mp himg₁
    obtain ⟨r₂, hr₂, himg₂⟩ := mem_biUnion.mp hj
    obtain ⟨a₂, ha₂, rfl⟩ := mem_image.mp himg₂
    obtain ⟨hd₁, hm₁⟩ := henc r₁ hr₁ a₁ ha₁
    obtain ⟨hd₂, hm₂⟩ := henc r₂ hr₂ a₂ ha₂
    dsimp only [x_of]
    rw [hd₁, hm₁, hd₂, hm₂]
    have hr₁_lt : r₁ < B_hi := (mem_Ico.mp hr₁).2
    have hr₂_lt : r₂ < B_hi := (mem_Ico.mp hr₂).2
    obtain ⟨ha₁_rng, _, ha₁_cop⟩ := mem_filter.mp ha₁
    obtain ⟨ha₂_rng, _, ha₂_cop⟩ := mem_filter.mp ha₂
    have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (Nat.zero_le a₁) (mem_range.mp ha₁_rng)
    have hr₂_pos : 0 < r₂ := lt_of_le_of_lt (Nat.zero_le a₂) (mem_range.mp ha₂_rng)
    have hcross_ne : (a₁ : ℤ) * (r₂ : ℤ) - (a₂ : ℤ) * (r₁ : ℤ) ≠ 0 := by
      intro h0
      have heq_mul : a₁ * r₂ = a₂ * r₁ := by omega
      have hr₁_dvd : r₁ ∣ r₂ :=
        ha₁_cop.symm.dvd_of_dvd_mul_left ⟨a₂, by linarith⟩
      have hr₂_dvd : r₂ ∣ r₁ :=
        ha₂_cop.symm.dvd_of_dvd_mul_left ⟨a₁, by linarith⟩
      have hrr : r₁ = r₂ := Nat.dvd_antisymm hr₁_dvd hr₂_dvd
      subst r₂
      have haa : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right hr₁_pos heq_mul
      subst a₂
      exact hij rfl
    have h1_int : (1 : ℝ) ≤ |((a₁ : ℤ) * (r₂ : ℤ) - (a₂ : ℤ) * (r₁ : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hcross_ne
    have hdiff_eq : |(a₁ : ℝ) / (r₁ : ℝ) - (a₂ : ℝ) / (r₂ : ℝ)| =
        |((a₁ : ℤ) * (r₂ : ℤ) - (a₂ : ℤ) * (r₁ : ℤ) : ℝ)| / ((r₁ : ℝ) * (r₂ : ℝ)) := by
      have : (a₁ : ℝ) / (r₁ : ℝ) - (a₂ : ℝ) / (r₂ : ℝ) =
          (((a₁ : ℤ) * (r₂ : ℤ) - (a₂ : ℤ) * (r₁ : ℤ) : ℤ) : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ)) := by
        push_cast
        field_simp
      rw [this, abs_div, abs_of_pos (by positivity : 0 < (r₁ : ℝ) * (r₂ : ℝ))]
      push_cast
      rfl
    have hprod_lt : (r₁ : ℝ) * (r₂ : ℝ) ≤ (b : ℝ) ^ (2 * n + 2) := by
      have h1 : (r₁ : ℝ) ≤ (B_hi : ℝ) := by exact_mod_cast hr₁_lt.le
      have h2 : (r₂ : ℝ) ≤ (B_hi : ℝ) := by exact_mod_cast hr₂_lt.le
      calc
        (r₁ : ℝ) * (r₂ : ℝ) ≤ (B_hi : ℝ) * (B_hi : ℝ) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (b : ℝ) ^ (2 * n + 2) := by
          dsimp [B_hi]
          push_cast
          rw [← pow_add]
          congr 1
          omega
    rw [hdiff_eq, mul_div_assoc', one_le_div (by positivity : 0 < (r₁ : ℝ) * (r₂ : ℝ))]
    calc
      (r₁ : ℝ) * (r₂ : ℝ) ≤ (b : ℝ) ^ (2 * n + 2) * 1 := by linarith
      _ ≤ (b : ℝ) ^ (2 * n + 2) * |((a₁ : ℤ) * (r₂ : ℤ) - (a₂ : ℤ) * (r₁ : ℤ) : ℝ)| :=
        mul_le_mul_of_nonneg_left h1_int (by positivity)
  have hvalid_sub : PCDist.Valid b m (2 * n + 2) := fun i hi => hm i (hi.trans_le h2n)
  have hsep_bound := PCDist.separated hb hvalid_sub pairs x_of hx_mem hsep
  refine le_trans ?_ hsep_bound
  have hdisj : Set.PairwiseDisjoint ((Ico (b ^ n) B_hi : Finset ℕ) : Set ℕ)
      (fun r => ((range r).filter (fun a => 1 ≤ a ∧ a.Coprime r)).image (fun a => r * B_hi + a)) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Function.onFun, disjoint_left]
    intro idx h1 h2
    obtain ⟨a₁, ha₁, rfl⟩ := mem_image.mp h1
    obtain ⟨a₂, ha₂, heq⟩ := mem_image.mp h2
    have d₁ := (henc r₁ hr₁ a₁ ha₁).1
    have d₂ := (henc r₂ hr₂ a₂ ha₂).1
    rw [heq] at d₂
    exact hne (d₁.symm.trans d₂)
  dsimp only [pairs]
  rw [sum_biUnion hdisj]
  refine sum_le_sum fun r hr => ?_
  have hinj_r : Set.InjOn (fun a : ℕ => r * B_hi + a)
      ((((range r).filter (fun a => 1 ≤ a ∧ a.Coprime r)) : Finset ℕ) : Set ℕ) :=
    fun _ _ _ _ h => Nat.add_left_cancel h
  rw [sum_image hinj_r]
  refine sum_le_sum fun a ha => ?_
  dsimp only [x_of]
  rw [(henc r hr a ha).1, (henc r hr a ha).2]
  exact PCDist.A_cut b m h2n _

theorem small_coprime_sum {b H L_sh k K_pow Q2 : ℕ} {C_div1 : ℝ} {m : ℕ → ℕ}
    (hb : 100 ≤ b) (hm : PCDist.Valid b m H)
    (hL_rho : (PCDist.rho b) ^ L_sh ≤ ((b : ℝ) ^ 4)⁻¹)
    (hk_pos : 0 < k) (hk_block : L_sh * k * (k + 1) ≤ H)
    (hCd1 : 1 ≤ C_div1)
    (hdiv_K : ∀ r : ℕ, 1 ≤ r → (r.divisors.card : ℝ) ^ K_pow ≤ C_div1 * (r : ℝ)) :
    ∑ r ∈ ((Icc 2 Q2).filter (fun r => r.Coprime b)).filter (fun r => r ≤ b ^ k),
      (((r.divisors.card : ℝ) ^ K_pow) / (r.totient : ℝ)) *
        ∑ a ∈ (range r).filter (fun a => a.Coprime r),
          PCDist.A b m H ((a : ℝ) / (r : ℝ)) ≤
      C_div1 * PCDist.saving b k := by
  let S_sm := ((Icc 2 Q2).filter (fun r => r.Coprime b)).filter (fun r => r ≤ b ^ k)
  let F_term : ℕ → ℝ := fun r =>
    (((r.divisors.card : ℝ) ^ K_pow) / (r.totient : ℝ)) *
      ∑ a ∈ (range r).filter (fun a => a.Coprime r),
        PCDist.A b m H ((a : ℝ) / (r : ℝ))
  have hrow : ∀ r ∈ S_sm, F_term r ≤ C_div1 * ((b : ℝ) ^ k) * (((b : ℝ) ^ k) ^ 4)⁻¹ := by
    intro r hr
    obtain ⟨hrS, hrk⟩ := mem_filter.mp hr
    obtain ⟨hrI, hcop_rb⟩ := mem_filter.mp hrS
    have hr2 : 2 ≤ r := (mem_Icc.mp hrI).1
    dsimp only [F_term]
    have hcard_cop : ((range r).filter (fun a => a.Coprime r)).card = r.totient := by
      rw [Nat.totient_eq_card_coprime]
      exact congrArg Finset.card (filter_congr fun a _ => Nat.coprime_comm)
    have ha_sum : ∑ a ∈ (range r).filter (fun a => a.Coprime r),
        PCDist.A b m H ((a : ℝ) / (r : ℝ)) ≤
        (r.totient : ℝ) * (((b : ℝ) ^ k) ^ 4)⁻¹ := by
      calc
        ∑ a ∈ (range r).filter (fun a => a.Coprime r), PCDist.A b m H ((a : ℝ) / (r : ℝ))
          ≤ ∑ _a ∈ (range r).filter (fun a => a.Coprime r), (((b : ℝ) ^ k) ^ 4)⁻¹ :=
            sum_le_sum fun a ha =>
              small_denom_decay hb hm hL_rho hk_pos hk_block (by omega) hrk hcop_rb (mem_filter.mp ha).2
        _ = (r.totient : ℝ) * (((b : ℝ) ^ k) ^ 4)⁻¹ := by
            rw [sum_const, nsmul_eq_mul, hcard_cop]
    have htot_pos : (0 : ℝ) < (r.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    calc
      (((r.divisors.card : ℝ) ^ K_pow) / (r.totient : ℝ)) *
          ∑ a ∈ (range r).filter (fun a => a.Coprime r), PCDist.A b m H ((a : ℝ) / (r : ℝ))
        ≤ (((r.divisors.card : ℝ) ^ K_pow) / (r.totient : ℝ)) *
            ((r.totient : ℝ) * (((b : ℝ) ^ k) ^ 4)⁻¹) :=
          mul_le_mul_of_nonneg_left ha_sum (by positivity)
      _ = ((r.divisors.card : ℝ) ^ K_pow) * (((b : ℝ) ^ k) ^ 4)⁻¹ := by
          field_simp
      _ ≤ (C_div1 * (r : ℝ)) * (((b : ℝ) ^ k) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_right (hdiv_K r (by omega)) (by positivity)
      _ ≤ C_div1 * ((b : ℝ) ^ k) * (((b : ℝ) ^ k) ^ 4)⁻¹ := by
          have : (r : ℝ) ≤ (b : ℝ) ^ k := by exact_mod_cast hrk
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by linarith)) (by positivity)
  have hcard_sm : (S_sm.card : ℝ) ≤ (b : ℝ) ^ k := by
    have hsub : S_sm ⊆ Icc 1 (b ^ k) := fun r hr =>
      mem_Icc.mpr ⟨by have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hr).1).1).1; omega,
        (mem_filter.mp hr).2⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact_mod_cast hc
  calc
    ∑ r ∈ S_sm, F_term r
      ≤ ∑ _r ∈ S_sm, (C_div1 * ((b : ℝ) ^ k) * (((b : ℝ) ^ k) ^ 4)⁻¹) := sum_le_sum hrow
    _ = (S_sm.card : ℝ) * (C_div1 * ((b : ℝ) ^ k) * (((b : ℝ) ^ k) ^ 4)⁻¹) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((b : ℝ) ^ k) * (C_div1 * ((b : ℝ) ^ k) * (((b : ℝ) ^ k) ^ 4)⁻¹) :=
        mul_le_mul_of_nonneg_right hcard_sm (by positivity)
    _ = C_div1 * ((b : ℝ) ^ (-(2 * (k : ℝ)))) := by
        rw [Real.rpow_neg (by positivity), show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        have hbk_ne : (b : ℝ) ^ k ≠ 0 := by positivity
        have hpow4 : ((b : ℝ) ^ k) ^ 4 = ((b : ℝ) ^ k) * ((b : ℝ) ^ k) * ((b : ℝ) ^ (2 * k)) := by
          rw [mul_comm 2 k, pow_mul]; ring
        rw [hpow4]
        field_simp
    _ ≤ C_div1 * PCDist.saving b k := by
        unfold PCDist.saving
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega))
          (by linarith [Nat.cast_nonneg (α := ℝ) k])

theorem large_band_weighted {b H X Q2 k n K_pow : ℕ} {C_div2 : ℝ} {m : ℕ → ℕ}
    (hb : 100 ≤ b) (hX10 : 10 ≤ X) (hQ2_le_X : Q2 ≤ X) (hm : PCDist.Valid b m H)
    (hnk : k ≤ n) (hCd2 : 1 ≤ C_div2)
    (hdiv2 : ∀ r : ℕ, 0 < r → (r.divisors.card : ℝ) ^ (100 * max 1 K_pow) ≤ C_div2 * (r : ℝ))
    (hQ2_log : ∀ r ∈ ((Icc 2 Q2).filter (fun r => r.Coprime b)).filter (fun r => ¬ r ≤ b ^ k),
      2 * Nat.log b r + 2 ≤ H) :
    let S_lg := ((Icc 2 Q2).filter (fun r => r.Coprime b)).filter (fun r => ¬ r ≤ b ^ k)
    ∑ r ∈ S_lg.filter (fun r => Nat.log b r = n),
      (((r.divisors.card : ℝ) ^ K_pow) / (r.totient : ℝ)) *
        ∑ a ∈ (range r).filter (fun a => a.Coprime r),
          PCDist.A b m H ((a : ℝ) / (r : ℝ)) ≤
      30 * C_div2 * (b : ℝ) ^ 3 * (PCFourier.logs X) ^ 2 * PCDist.saving b k := by
  intro S_lg
  by_cases hne_fib : (S_lg.filter (fun r => Nat.log b r = n)).Nonempty
  · obtain ⟨r₀_w, hr₀_w⟩ := hne_fib
    obtain ⟨hr₀_lg, hlog_eq⟩ := mem_filter.mp hr₀_w
    have h2n : 2 * n + 2 ≤ H := hlog_eq ▸ hQ2_log r₀_w hr₀_lg
    have hsub_ico : S_lg.filter (fun r => Nat.log b r = n) ⊆ Ico (b ^ n) (b ^ (n + 1)) := by
      intro r hr
      obtain ⟨hr_lg, hln⟩ := mem_filter.mp hr
      have hr_pos : 0 < r := by
        have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hr_lg).1).1).1
        omega
      rw [← hln]
      exact mem_Ico.mpr ⟨Nat.pow_log_le_self b hr_pos.ne', Nat.lt_pow_succ_log_self (by omega) r⟩
    have hcoeff_le : ∀ r ∈ S_lg.filter (fun r => Nat.log b r = n),
        ((r.divisors.card : ℝ) ^ K_pow) / (r.totient : ℝ) ≤
        30 * C_div2 * (b : ℝ) * (PCFourier.logs X) ^ 2 * (b : ℝ) ^ (-(99 / 100 : ℝ) * (n : ℝ)) := by
      intro r hr
      obtain ⟨hr_lo, _⟩ := mem_Ico.mp (hsub_ico hr)
      have hrQ2 : r ≤ Q2 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).1).2
      have hrX : r ≤ X := hrQ2.trans hQ2_le_X
      have hr2 : 2 ≤ r := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).1).1
      have htau100 : (r.divisors.card : ℝ) ^ K_pow ≤ C_div2 * (r : ℝ) ^ ((1 / 100 : ℝ)) := by
        apply le_of_pow_le_pow_left₀ (by decide : (100 : ℕ) ≠ 0) (by positivity)
        rw [mul_pow, ← pow_mul, mul_comm K_pow 100, ← Real.rpow_mul_natCast (by positivity)]
        norm_num
        have h1 : 1 ≤ (r.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
        exact (pow_le_pow_right₀ h1 (Nat.mul_le_mul_left 100 (le_max_right 1 K_pow))).trans
          ((hdiv2 r (by omega)).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hCd2 (by decide)) (by positivity)))
      have htot_r : (r : ℝ) / (r.totient : ℝ) ≤ 30 * (PCFourier.logs X) ^ 2 := by
        have h1 := div_totient_le (show 1 ≤ r by omega)
        have hlog : Real.log ((r : ℝ) + 2) ≤ PCFourier.logs X :=
          PCFourier.small_log hX10 (by positivity)
            (by nlinarith [show (10 : ℝ) ≤ X by exact_mod_cast hX10, show (r : ℝ) ≤ X by exact_mod_cast hrX])
        have hlog_nn : 0 ≤ Real.log ((r : ℝ) + 2) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])
        exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog 2) (by norm_num))
      have hr_rpow : (r : ℝ) ^ ((1 / 100 : ℝ)) * (r : ℝ)⁻¹ ≤
          (b : ℝ) * (b : ℝ) ^ (-(99 / 100 : ℝ) * (n : ℝ)) := by
        have hr_posR : (0 : ℝ) < (r : ℝ) := by positivity
        rw [← Real.rpow_neg_one (r : ℝ), ← Real.rpow_add hr_posR]
        have hbn_le : (b : ℝ) ^ (n : ℝ) ≤ (r : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast hr_lo
        have hr_pow_le : (r : ℝ) ^ (-(99 / 100 : ℝ)) ≤ ((b : ℝ) ^ (n : ℝ)) ^ (-(99 / 100 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hbn_le (by norm_num)
        rw [← Real.rpow_mul (by positivity), mul_comm (n : ℝ)] at hr_pow_le
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
        calc
          (r : ℝ) ^ ((1 / 100 : ℝ) + -1) = (r : ℝ) ^ (-(99 / 100 : ℝ)) := by norm_num
          _ ≤ (b : ℝ) ^ (-(99 / 100 : ℝ) * (n : ℝ)) := hr_pow_le
          _ ≤ (b : ℝ) * (b : ℝ) ^ (-(99 / 100 : ℝ) * (n : ℝ)) :=
              le_mul_of_one_le_left (by positivity) hb1
      calc
        ((r.divisors.card : ℝ) ^ K_pow) / (r.totient : ℝ)
          = ((r.divisors.card : ℝ) ^ K_pow) * ((r : ℝ) / (r.totient : ℝ)) * (r : ℝ)⁻¹ := by
              have : (r : ℝ) ≠ 0 := by positivity
              field_simp
        _ ≤ (C_div2 * (r : ℝ) ^ ((1 / 100 : ℝ))) * (30 * (PCFourier.logs X) ^ 2) * (r : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul htau100 htot_r (by positivity) (by positivity)) (by positivity)
        _ = 30 * C_div2 * (PCFourier.logs X) ^ 2 * ((r : ℝ) ^ ((1 / 100 : ℝ)) * (r : ℝ)⁻¹) := by ring
        _ ≤ 30 * C_div2 * (PCFourier.logs X) ^ 2 * ((b : ℝ) * (b : ℝ) ^ (-(99 / 100 : ℝ) * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hr_rpow (by positivity)
        _ = 30 * C_div2 * (b : ℝ) * (PCFourier.logs X) ^ 2 * (b : ℝ) ^ (-(99 / 100 : ℝ) * (n : ℝ)) := by ring
    have hcop_a_pos : ∀ r : ℕ, 2 ≤ r →
        (range r).filter (fun a => a.Coprime r) =
        (range r).filter (fun a => 1 ≤ a ∧ a.Coprime r) := by
      intro r hr2
      refine filter_congr fun a _ => ?_
      constructor
      · intro hc
        refine ⟨?_, hc⟩
        by_contra ha0
        have : a = 0 := by omega
        subst a
        rw [Nat.coprime_zero_left] at hc
        omega
      · exact And.right
    have hsum_A : ∑ r ∈ S_lg.filter (fun r => Nat.log b r = n),
        ∑ a ∈ (range r).filter (fun a => a.Coprime r),
          PCDist.A b m H ((a : ℝ) / (r : ℝ)) ≤
        ((b : ℝ) ^ (12 / 25 : ℝ)) ^ (2 * n + 2) := by
      calc
        ∑ r ∈ S_lg.filter (fun r => Nat.log b r = n),
            ∑ a ∈ (range r).filter (fun a => a.Coprime r), PCDist.A b m H ((a : ℝ) / (r : ℝ))
          = ∑ r ∈ S_lg.filter (fun r => Nat.log b r = n),
              ∑ a ∈ (range r).filter (fun a => 1 ≤ a ∧ a.Coprime r), PCDist.A b m H ((a : ℝ) / (r : ℝ)) := by
              refine sum_congr rfl fun r hr => ?_
              have hr2 : 2 ≤ r := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).1).1
              rw [hcop_a_pos r hr2]
        _ ≤ ∑ r ∈ Ico (b ^ n) (b ^ (n + 1)),
              ∑ a ∈ (range r).filter (fun a => 1 ≤ a ∧ a.Coprime r), PCDist.A b m H ((a : ℝ) / (r : ℝ)) :=
              sum_le_sum_of_subset_of_nonneg hsub_ico (fun _ _ _ => sum_nonneg fun _ _ => PCDist.A_nn _ _ _ _)
        _ ≤ ((b : ℝ) ^ (12 / 25 : ℝ)) ^ (2 * n + 2) := large_band_sum hb hm h2n
    let coeff_bd := 30 * C_div2 * (b : ℝ) * (PCFourier.logs X) ^ 2 * (b : ℝ) ^ (-(99 / 100 : ℝ) * (n : ℝ))
    calc
      ∑ r ∈ S_lg.filter (fun r => Nat.log b r = n),
          (((r.divisors.card : ℝ) ^ K_pow) / (r.totient : ℝ)) *
            ∑ a ∈ (range r).filter (fun a => a.Coprime r), PCDist.A b m H ((a : ℝ) / (r : ℝ))
        ≤ ∑ r ∈ S_lg.filter (fun r => Nat.log b r = n),
            coeff_bd * ∑ a ∈ (range r).filter (fun a => a.Coprime r), PCDist.A b m H ((a : ℝ) / (r : ℝ)) := by
          refine sum_le_sum fun r hr => ?_
          exact mul_le_mul_of_nonneg_right (hcoeff_le r hr) (sum_nonneg fun _ _ => PCDist.A_nn _ _ _ _)
      _ = coeff_bd * ∑ r ∈ S_lg.filter (fun r => Nat.log b r = n),
            ∑ a ∈ (range r).filter (fun a => a.Coprime r), PCDist.A b m H ((a : ℝ) / (r : ℝ)) := by
          rw [← mul_sum]
      _ ≤ coeff_bd * (((b : ℝ) ^ (12 / 25 : ℝ)) ^ (2 * n + 2)) :=
          mul_le_mul_of_nonneg_left hsum_A (by dsimp [coeff_bd]; positivity)
      _ ≤ 30 * C_div2 * (b : ℝ) ^ 3 * (PCFourier.logs X) ^ 2 * PCDist.saving b k := by
          dsimp only [coeff_bd]
          unfold PCDist.saving
          have hprod_exp : (b : ℝ) ^ (-(99 / 100 : ℝ) * (n : ℝ)) * (((b : ℝ) ^ (12 / 25 : ℝ)) ^ (2 * n + 2)) ≤
              (b : ℝ) ^ 2 * (b : ℝ) ^ (-(k : ℝ) / 50) := by
            rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ (b : ℝ)),
              ← Real.rpow_add (by positivity : (0 : ℝ) < (b : ℝ)),
              ← Real.rpow_natCast (b : ℝ) 2,
              ← Real.rpow_add (by positivity : (0 : ℝ) < (b : ℝ))]
            apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega))
            push_cast
            have hnk_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnk
            linarith
          calc
            30 * C_div2 * (b : ℝ) * (PCFourier.logs X) ^ 2 * (b : ℝ) ^ (-(99 / 100 : ℝ) * (n : ℝ)) *
                (((b : ℝ) ^ (12 / 25 : ℝ)) ^ (2 * n + 2))
              = 30 * C_div2 * (b : ℝ) * (PCFourier.logs X) ^ 2 *
                  ((b : ℝ) ^ (-(99 / 100 : ℝ) * (n : ℝ)) * (((b : ℝ) ^ (12 / 25 : ℝ)) ^ (2 * n + 2))) := by ring
            _ ≤ 30 * C_div2 * (b : ℝ) * (PCFourier.logs X) ^ 2 * ((b : ℝ) ^ 2 * (b : ℝ) ^ (-(k : ℝ) / 50)) :=
                mul_le_mul_of_nonneg_left hprod_exp (by positivity)
            _ = 30 * C_div2 * (b : ℝ) ^ 3 * (PCFourier.logs X) ^ 2 * (b : ℝ) ^ (-(k : ℝ) / 50) := by ring
  · rw [not_nonempty_iff_eq_empty.mp hne_fib, sum_empty]
    unfold PCDist.saving
    positivity

theorem master_coprime_fourier_sum (b K_pow : ℕ) (hb : 100 ≤ b) :
    ∃ C_low c_low : ℝ, ∃ h_low0 : ℕ, 0 < C_low ∧ 0 < c_low ∧ 1000 ≤ h_low0 ∧
      ∀ (h : ℕ) (m : ℕ → ℕ), h_low0 ≤ h →
        PCDist.Valid b m (h_low h - 1) →
        ∑ r ∈ (Icc 2 ((Q_cut (b ^ h)) ^ 2)).filter (fun r => r.Coprime b),
          (((r.divisors.card : ℝ) ^ K_pow) / (r.totient : ℝ)) *
            ∑ a ∈ (range r).filter (fun a => a.Coprime r),
              PCDist.A b m (h_low h - 1) ((a : ℝ) / (r : ℝ)) ≤
          C_low * Real.exp (-c_low * Real.sqrt (Real.log ((b ^ h : ℕ) : ℝ))) := by
  obtain ⟨L_sh, hL1, hL_rho⟩ := PCDist.contraction hb
  obtain ⟨C_div1, hCd1, hdiv1⟩ := PCDist.divisorPower (max 1 K_pow) (by positivity)
  obtain ⟨C_div2, hCd2, hdiv2⟩ := PCDist.divisorPower (100 * max 1 K_pow) (by positivity)
  let M_par : ℕ := 10 * L_sh
  have hM_pos : 0 < M_par := by dsimp [M_par]; omega
  let C_band : ℝ := 30 * C_div2 * (b : ℝ) ^ 3
  let c_low : ℝ := PCDist.rate M_par
  have hc_pos : 0 < c_low := PCDist.rate_pos hM_pos
  let C_all : ℝ := (C_div1 + C_band) * PCDist.loss M_par
  refine ⟨C_all, c_low, max 1000 (10 * M_par * 70 ^ 2),
    mul_pos (by dsimp [C_band]; positivity) (PCDist.loss_pos hM_pos),
    hc_pos, le_max_left _ _, ?_⟩
  intro h m hh hm
  have hh1000 : 1000 ≤ h := (le_max_left _ _).trans hh
  have hhM : 10 * M_par * 70 ^ 2 ≤ h := (le_max_right _ _).trans hh
  let X := b ^ h
  have hX10 : 10 ≤ X := by
    dsimp [X]
    calc
      10 ≤ 100 ^ 2 := by decide
      _ ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
      _ ≤ b ^ h := Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ h)
  let H := h_low h - 1
  have hH_ge : 5 * L_sh * 70 ^ 2 ≤ H := by
    let T := 5 * L_sh * 70 ^ 2
    have hT1 : 1 ≤ T := by
      have : 1 ≤ 70 ^ 2 := by decide
      exact Nat.mul_pos (Nat.mul_pos (by decide) hL1) this
    have h20T : 20 * T ≤ h := by
      calc
        20 * T = 10 * M_par * 70 ^ 2 := by dsimp [T, M_par]; ring
        _ ≤ h := hhM
    have hdiv : T + 1 ≤ (98 * h) / 100 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      calc
        (T + 1) * 100 ≤ 200 * T := by nlinarith
        _ ≤ 98 * (20 * T) := by nlinarith
        _ ≤ 98 * h := Nat.mul_le_mul_left 98 h20T
    dsimp [H, h_low]
    exact Nat.le_sub_one_of_lt (lt_of_lt_of_le (Nat.lt_succ_self T) hdiv)
  obtain ⟨k, hk_pos, hkH1, _, hkH3⟩ := PCDist.choose_k hL1 hH_ge
  have hk_block : L_sh * k * (k + 1) ≤ H := by
    have : k + 1 ≤ 2 * k := by omega
    nlinarith
  have hh_le_M : (h - 1) + 1 ≤ 4 * M_par * k ^ 2 := by
    rw [Nat.sub_add_cancel (show 1 ≤ h by omega)]
    have h2H : h ≤ 2 * (H + 1) := by dsimp [H, h_low]; omega
    dsimp [M_par]
    nlinarith
  have hX_split : X = b * b ^ (h - 1) := by
    dsimp [X]
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ h by omega), pow_succ']
  let Q2 := (Q_cut X) ^ 2
  have hQ2_le_X : Q2 ≤ X := by
    have hfl : (Q_cut X : ℝ) ≤ (X : ℝ) ^ ((244 / 1000 : ℝ)) := Nat.floor_le (by positivity)
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hsq : (Q2 : ℝ) ≤ (X : ℝ) := by
      dsimp [Q2]
      rw [Nat.cast_pow]
      calc
        (Q_cut X : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((244 / 1000 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2
        _ = (X : ℝ) ^ ((488 / 1000 : ℝ)) := by
          rw [← Real.rpow_mul_natCast (by positivity)]
          norm_num
        _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    exact_mod_cast hsq
  let S_all := (Icc 2 Q2).filter (fun r => r.Coprime b)
  let S_sm := S_all.filter (fun r => r ≤ b ^ k)
  let S_lg := S_all.filter (fun r => ¬ r ≤ b ^ k)
  let F_term : ℕ → ℝ := fun r =>
    (((r.divisors.card : ℝ) ^ K_pow) / (r.totient : ℝ)) *
      ∑ a ∈ (range r).filter (fun a => a.Coprime r),
        PCDist.A b m H ((a : ℝ) / (r : ℝ))
  have hsplit_S : ∑ r ∈ S_all, F_term r = (∑ r ∈ S_sm, F_term r) + (∑ r ∈ S_lg, F_term r) :=
    (sum_filter_add_sum_filter_not S_all (fun r => r ≤ b ^ k) F_term).symm
  change ∑ r ∈ S_all, F_term r ≤ _
  rw [hsplit_S]
  have hdiv_K : ∀ r : ℕ, 1 ≤ r → (r.divisors.card : ℝ) ^ K_pow ≤ C_div1 * (r : ℝ) := by
    intro r hr1
    have h1 : 1 ≤ (r.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    exact (pow_le_pow_right₀ h1 (le_max_right 1 K_pow)).trans (hdiv1 r (by omega))
  have hlogs1 : 1 ≤ PCFourier.logs X := PCFourier.one_le_logs hX10
  have hsm_raw := small_coprime_sum (Q2 := Q2) hb hm hL_rho hk_pos hk_block hCd1 hdiv_K
  have hsm_bound : ∑ r ∈ S_sm, F_term r ≤ C_div1 * (PCFourier.logs X) ^ 5 * PCDist.saving b k := by
    refine hsm_raw.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by unfold PCDist.saving; positivity) (one_le_pow₀ hlogs1))
      (by linarith)
  have hQ2_log : ∀ r ∈ S_lg, 2 * Nat.log b r + 2 ≤ H := by
    intro r hr
    have hrQ2 : r ≤ Q2 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hr).1).1).2
    have hr_pos : 0 < r := by
      have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hr).1).1).1
      omega
    let n := Nat.log b r
    have hbn_le : ((b ^ n : ℕ) : ℝ) ≤ (Q2 : ℝ) := by
      have h1 : b ^ n ≤ r := Nat.pow_log_le_self b hr_pos.ne'
      exact_mod_cast h1.trans hrQ2
    have hQ2_le : (Q2 : ℝ) ≤ ((b : ℝ) ^ ((488 / 1000 : ℝ) * (h : ℝ))) := by
      dsimp only [Q2, Q_cut, X]
      rw [Nat.cast_pow]
      have hfl : (Nat.floor (((b ^ h : ℕ) : ℝ) ^ ((244 / 1000 : ℝ))) : ℝ) ≤
          (((b ^ h : ℕ) : ℝ) ^ ((244 / 1000 : ℝ))) := Nat.floor_le (by positivity)
      calc
        (Nat.floor (((b ^ h : ℕ) : ℝ) ^ ((244 / 1000 : ℝ))) : ℝ) ^ 2
          ≤ ((((b ^ h : ℕ) : ℝ) ^ ((244 / 1000 : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2
        _ = (b : ℝ) ^ ((488 / 1000 : ℝ) * (h : ℝ)) := by
            rw [Nat.cast_pow, ← Real.rpow_natCast (b : ℝ) h,
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul_natCast (by positivity)]
            congr 1
            ring
    have hn_le : (n : ℝ) ≤ (488 / 1000 : ℝ) * (h : ℝ) := by
      have hpow_r : (b : ℝ) ^ (n : ℝ) ≤ (b : ℝ) ^ ((488 / 1000 : ℝ) * (h : ℝ)) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hbn_le.trans hQ2_le
      exact (Real.rpow_le_rpow_left_iff (by exact_mod_cast (show 1 < b by omega))).mp hpow_r
    have h2n_real : (2 : ℝ) * (n : ℝ) + 2 ≤ (H : ℝ) := by
      have hh_r : (1000 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1000
      have hH_r : (98 : ℝ) * (h : ℝ) / 100 - 2 ≤ (H : ℝ) := by
        have h1 : (98 : ℝ) * (h : ℝ) ≤ 100 * ((H : ℝ) + 1) + 99 := by
          have : 98 * h ≤ 100 * (H + 1) + 99 := by dsimp [H, h_low]; omega
          exact_mod_cast this
        linarith
      linarith
    exact_mod_cast h2n_real
  have hlg_bound : ∑ r ∈ S_lg, F_term r ≤ C_band * (PCFourier.logs X) ^ 5 * PCDist.saving b k := by
    have hmaps : ∀ r ∈ S_lg, Nat.log b r ∈ Icc k H := by
      intro r hr
      have h2n := hQ2_log r hr
      have hgt : b ^ k < r := not_le.mp (mem_filter.mp hr).2
      have hk_le : k ≤ Nat.log b r :=
        Nat.le_log_of_pow_le (by omega : 1 < b) hgt.le
      exact mem_Icc.mpr ⟨hk_le, by omega⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hcard_bands : ((Icc k H).card : ℝ) ≤ (PCFourier.logs X) ^ 3 := by
      have hc : (Icc k H).card ≤ h := by
        rw [Nat.card_Icc]
        dsimp [H, h_low]
        omega
      have hh_le_logs : (h : ℝ) ≤ PCFourier.logs X := by
        unfold PCFourier.logs
        dsimp [X]
        rw [Nat.cast_pow, Real.log_pow]
        have hlogb1 : 1 ≤ Real.log (b : ℝ) := by
          rw [Real.le_log_iff_exp_le (by positivity)]
          linarith [Real.exp_one_lt_d9, show (100 : ℝ) ≤ (b : ℝ) by exact_mod_cast hb]
        nlinarith [Nat.cast_nonneg (α := ℝ) h]
      have h1 : ((Icc k H).card : ℝ) ≤ PCFourier.logs X :=
        (show ((Icc k H).card : ℝ) ≤ (h : ℝ) by exact_mod_cast hc).trans hh_le_logs
      have h3 : PCFourier.logs X ≤ (PCFourier.logs X) ^ 3 := by
        nlinarith [sq_nonneg (PCFourier.logs X - 1)]
      exact h1.trans h3
    calc
      ∑ n ∈ Icc k H, ∑ r ∈ S_lg.filter (fun r => Nat.log b r = n), F_term r
        ≤ ∑ _n ∈ Icc k H, (30 * C_div2 * (b : ℝ) ^ 3 * (PCFourier.logs X) ^ 2 * PCDist.saving b k) :=
          sum_le_sum fun n hn =>
            large_band_weighted hb hX10 hQ2_le_X hm (mem_Icc.mp hn).1 hCd2 hdiv2 hQ2_log
      _ = ((Icc k H).card : ℝ) * (30 * C_div2 * (b : ℝ) ^ 3 * (PCFourier.logs X) ^ 2 * PCDist.saving b k) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (PCFourier.logs X) ^ 3 * (30 * C_div2 * (b : ℝ) ^ 3 * (PCFourier.logs X) ^ 2 * PCDist.saving b k) :=
          mul_le_mul_of_nonneg_right hcard_bands (by unfold PCDist.saving; positivity)
      _ = C_band * (PCFourier.logs X) ^ 5 * PCDist.saving b k := by
          dsimp [C_band]; ring
  have hfin := PCDist.final_rate hb hM_pos hX_split hh_le_M
  calc
    (∑ r ∈ S_sm, F_term r) + (∑ r ∈ S_lg, F_term r)
      ≤ C_div1 * (PCFourier.logs X) ^ 5 * PCDist.saving b k +
          C_band * (PCFourier.logs X) ^ 5 * PCDist.saving b k := add_le_add hsm_bound hlg_bound
    _ = (C_div1 + C_band) * ((PCFourier.logs X) ^ 5 * PCDist.saving b k) := by ring
    _ ≤ (C_div1 + C_band) * (PCDist.loss M_par * Real.exp (-c_low * Real.sqrt (Real.log (X : ℝ)))) :=
        mul_le_mul_of_nonneg_left hfin (by dsimp [C_band]; positivity)
    _ = C_all * Real.exp (-c_low * Real.sqrt (Real.log (X : ℝ))) := by
        dsimp [C_all]; ring

end PCSphere
end
end SphMS
