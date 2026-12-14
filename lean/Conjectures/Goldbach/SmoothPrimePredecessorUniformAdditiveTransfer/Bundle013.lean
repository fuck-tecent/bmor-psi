import Mathlib
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle010
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle011
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle012

section
namespace SmoothPred

open Filter Finset
open scoped Classical


noncomputable def vaughanCut (x : ℕ) : ℕ :=
  ⌊(x : ℝ) ^ (1 / 5 : ℝ)⌋₊


noncomputable def roughCut (κ : ℝ) (x : ℕ) : ℕ :=
  ⌊Real.exp ((Real.log (x : ℝ)) ^ (1 - κ : ℝ))⌋₊

theorem vaughanCut_le (x : ℕ) : vaughanCut x ≤ x := by
  by_cases hx : x = 0
  · subst x
    simp [vaughanCut]
  · have hxR : (1 : ℝ) ≤ x := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hx)
    have hp : (x : ℝ) ^ (1 / 5 : ℝ) ≤ (x : ℝ) := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hxR (by norm_num : (1 / 5 : ℝ) ≤ 1))
    have hf : (vaughanCut x : ℝ) ≤ (x : ℝ) ^ (1 / 5 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg x) _)
    exact_mod_cast hf.trans hp

theorem half_rpow_le_vaughanCut (x : ℕ) (hx : 1 ≤ x) :
    (x : ℝ) ^ (1 / 5 : ℝ) / 2 ≤ (vaughanCut x : ℝ) := by
  let t := (x : ℝ) ^ (1 / 5 : ℝ)
  change t / 2 ≤ (⌊t⌋₊ : ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast hx) (by norm_num)
  have hr := Nat.lt_floor_add_one t
  by_cases ht₂ : 2 ≤ t
  · linarith
  · have hn : 1 ≤ ⌊t⌋₊ := (Nat.one_le_floor_iff t).mpr ht
    have hnR : (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hn
    linarith

private theorem tendsto_nat_log_atTop :
    Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop


theorem eventually_roughCut_subpower {κ α : ℝ} (hκ : 0 < κ) (hα : 0 < α) :
    ∀ᶠ x : ℕ in atTop, (roughCut κ x : ℝ) ≤ (x : ℝ) ^ α := by
  have hgrowth := ((tendsto_rpow_atTop hκ).comp tendsto_nat_log_atTop).eventually_ge_atTop (1 / α)
  filter_upwards [hgrowth, tendsto_nat_log_atTop.eventually_gt_atTop 0,
    eventually_ge_atTop (1 : ℕ)] with x hg hlog hx
  have hxR : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x from hx)
  let L := Real.log (x : ℝ)
  have hL : 0 < L := hlog
  change 1 / α ≤ L ^ κ at hg
  have hcoef : 1 ≤ α * L ^ κ := by
    simpa only [mul_comm] using (div_le_iff₀ hα).mp hg
  have hpower : L ^ (1 - κ) ≤ L * α := by
    calc
      L ^ (1 - κ) ≤ L ^ (1 - κ) * (α * L ^ κ) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hcoef (Real.rpow_nonneg hL.le (1 - κ))
      _ = (L ^ (1 - κ) * L ^ κ) * α := by ring
      _ = L * α := by rw [← Real.rpow_add hL, sub_add_cancel, Real.rpow_one]
  calc
    _ ≤ Real.exp (L ^ (1 - κ)) := Nat.floor_le (Real.exp_pos _).le
    _ ≤ Real.exp (L * α) := Real.exp_le_exp.mpr hpower
    _ = _ := (Real.rpow_def_of_pos hxR α).symm

theorem eventually_roughCut_bounds {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) :
    ∀ᶠ x : ℕ in atTop, 2 ≤ roughCut κ x ∧ (roughCut κ x : ℝ) ≤ Real.sqrt (x : ℝ) ∧
      (Real.log (x : ℝ)) ^ (1 - κ : ℝ) / 2 ≤ Real.log (roughCut κ x : ℝ) := by
  have hpowGrowth := (tendsto_rpow_atTop (sub_pos.mpr hκ₁)).comp tendsto_nat_log_atTop
  have hgrowth := hpowGrowth.eventually_ge_atTop 2
  filter_upwards [hgrowth, eventually_roughCut_subpower hκ (by norm_num : (0 : ℝ) < 1 / 2)]
    with x ht hupper
  let t := (Real.log (x : ℝ)) ^ (1 - κ : ℝ)
  have ht₂ : 2 ≤ t := ht
  have he₂ : 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  have he : Real.exp (t / 2) + 1 ≤ Real.exp t := by
    calc
      Real.exp (t / 2) + 1 ≤ Real.exp (t / 2) * 2 := by linarith
      _ ≤ Real.exp (t / 2) * Real.exp (t / 2) :=
        mul_le_mul_of_nonneg_left he₂ (Real.exp_nonneg _)
      _ = Real.exp t := by rw [← Real.exp_add, show t / 2 + t / 2 = t by ring]
  have hfloor : Real.exp t < (roughCut κ x : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp t)
  have hefloor : Real.exp (t / 2) ≤ (roughCut κ x : ℝ) := by linarith
  have htwo : 2 ≤ roughCut κ x := by exact_mod_cast he₂.trans hefloor
  have hlog : t / 2 ≤ Real.log (roughCut κ x : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hefloor
  exact ⟨htwo, by simpa only [Real.sqrt_eq_rpow] using hupper, hlog⟩


theorem eventually_roughCut_count_le {κ δ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop, ∀ N : ℕ, (x : ℝ) ^ δ ≤ (N : ℝ) →
      (((Icc 1 N).filter (Rough (roughCut κ x))).card : ℝ) ≤
        6 * (N : ℝ) / (Real.log (x : ℝ)) ^ (1 - κ : ℝ) := by
  filter_upwards [eventually_roughCut_bounds hκ hκ₁,
    eventually_roughCut_subpower hκ (by positivity : 0 < δ / 33),
    tendsto_nat_log_atTop.eventually_gt_atTop 0] with x hcut hsub hlogx
  intro N hN
  let Z := roughCut κ x
  have hZpos : 0 < (Z : ℝ) := by exact_mod_cast (show 0 < Z from zero_lt_two.trans_le hcut.1)
  have hZlog : Real.log (Z : ℝ) ≤ (Z : ℝ) :=
    (Real.log_le_sub_one_of_pos hZpos).trans (sub_le_self _ zero_le_one)
  have hpow : (Z : ℝ) ^ 33 ≤ (x : ℝ) ^ δ := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg Z) hsub 33
    have hExponent : δ / 33 * ((33 : ℕ) : ℝ) = δ :=
      div_mul_cancel₀ δ (by norm_num : (33 : ℝ) ≠ 0)
    rwa [← Real.rpow_mul_natCast (Nat.cast_nonneg x), hExponent] at hp
  have hscale : (Z : ℝ) ^ 32 * Real.log (Z : ℝ) ≤ (N : ℝ) := by
    calc
      _ ≤ (Z : ℝ) ^ 33 := by
        rw [show (Z : ℝ) ^ 33 = (Z : ℝ) ^ 32 * (Z : ℝ) from pow_succ _ 32]
        exact mul_le_mul_of_nonneg_left hZlog (by positivity)
      _ ≤ _ := hpow.trans hN
  let L := (Real.log (x : ℝ)) ^ (1 - κ : ℝ)
  have hLpos : 0 < L := Real.rpow_pos_of_pos hlogx _
  calc
    _ ≤ 3 * (N : ℝ) / Real.log (Z : ℝ) := rough_count_le_three N Z hcut.1 hscale
    _ ≤ 3 * (N : ℝ) / (L / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hcut.2.2
    _ = _ := by
      change 3 * (N : ℝ) / (L / 2) = 6 * (N : ℝ) / L
      rw [div_div_eq_mul_div]
      ring

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open Filter
open scoped Classical

theorem eventually_typeII_rough_box_count_le {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) :
    ∀ᶠ x : ℕ in atTop, ∀ M N : ℕ,
      vaughanCut x ≤ M → vaughanCut x ≤ N → M * N ≤ 8 * x →
      (((Finset.Icc 1 M).filter (Rough (roughCut κ x))).card : ℝ) *
        (((Finset.Icc 1 N).filter (Rough (roughCut κ x))).card : ℝ) *
        Real.log (2 * (x : ℝ)) ≤
          600 * (x : ℝ) / (Real.log (x : ℝ)) ^ (1 - 2 * κ) := by
  have hpowLimit : Tendsto (fun x : ℕ => (x : ℝ) ^ (1 / 30 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 30)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), hpowLimit.eventually_ge_atTop (2 : ℝ),
    eventually_roughCut_count_le hκ hκ₁ (by norm_num : (0 : ℝ) < 1 / 6)]
    with x hx hpow hcount M N hM hN hMN
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hxPos : (0 : ℝ) < x := by linarith
  have hV : (x : ℝ) ^ (1 / 6 : ℝ) ≤ (vaughanCut x : ℝ) := by
    have hp : (x : ℝ) ^ (1 / 6 : ℝ) * 2 ≤ (x : ℝ) ^ (1 / 5 : ℝ) := calc
      _ ≤ (x : ℝ) ^ (1 / 6 : ℝ) * (x : ℝ) ^ (1 / 30 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hxPos.le _)
      _ = _ := by rw [← Real.rpow_add hxPos]; norm_num
    exact ((le_div_iff₀ (by norm_num)).mpr hp).trans (half_rpow_le_vaughanCut x (by omega))
  let L := Real.log (x : ℝ)
  let G := L ^ (1 - κ)
  let P := (((Finset.Icc 1 M).filter (Rough (roughCut κ x))).card : ℝ)
  let Q := (((Finset.Icc 1 N).filter (Rough (roughCut κ x))).card : ℝ)
  have hL : 0 < L := Real.log_pos (by linarith)
  have hG : 0 < G := Real.rpow_pos_of_pos hL _
  have hP : P ≤ 6 * (M : ℝ) / G := hcount M (hV.trans (Nat.cast_le.mpr hM))
  have hQ : Q ≤ 6 * (N : ℝ) / G := hcount N (hV.trans (Nat.cast_le.mpr hN))
  have hPQ : P * Q ≤ (6 * (M : ℝ) / G) * (6 * (N : ℝ) / G) :=
    mul_le_mul hP hQ (Nat.cast_nonneg _) (by positivity)
  have hlog : Real.log (2 * (x : ℝ)) ≤ 2 * L := by
    have hlog2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hxR
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hxPos.ne']
    dsimp [L] at *
    linarith only [hlog2]
  have hlog₀ : 0 ≤ Real.log (2 * (x : ℝ)) := Real.log_nonneg (by linarith)
  have hMN' : (M : ℝ) * (N : ℝ) ≤ 8 * (x : ℝ) := by exact_mod_cast hMN
  have hC : 72 * ((M : ℝ) * (N : ℝ)) ≤ 600 * (x : ℝ) := by
    nlinarith only [hMN', hxPos.le]
  have hRatio : L / G ^ 2 = 1 / L ^ (1 - 2 * κ) := calc
    _ = L ^ (1 : ℝ) / L ^ ((1 - κ) * (2 : ℝ)) := by
      rw [Real.rpow_one]
      have hPower : G ^ 2 = L ^ ((1 - κ) * (2 : ℝ)) := by
        simpa only [G, Nat.cast_ofNat] using (Real.rpow_mul_natCast hL.le (1 - κ) 2).symm
      rw [hPower]
    _ = L ^ (-(1 - 2 * κ)) := by
      rw [← Real.rpow_sub hL]
      congr 1
      ring
    _ = _ := by rw [Real.rpow_neg hL.le, one_div]
  change P * Q * Real.log (2 * (x : ℝ)) ≤ 600 * (x : ℝ) / L ^ (1 - 2 * κ)
  calc
    _ ≤ ((6 * (M : ℝ) / G) * (6 * (N : ℝ) / G)) * (2 * L) :=
      mul_le_mul hPQ hlog hlog₀ (by positivity)
    _ = (72 * ((M : ℝ) * (N : ℝ))) * (L / G ^ 2) := by
      simp only [div_eq_mul_inv, ← inv_pow]
      ring
    _ ≤ (600 * (x : ℝ)) * (1 / L ^ (1 - 2 * κ)) := by
      rw [hRatio]
      exact mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by rw [mul_one_div]

theorem typeII_box_bounds {U x M N m n : ℕ}
    (hm : m ∈ Finset.Ioc (M / 2) M) (hn : n ∈ Finset.Ioc (N / 2) N)
    (hmU : U < m) (hnU : U < n) (hx : x < m * n) (hX : m * n ≤ 2 * x) :
    U < M ∧ U < N ∧ x ≤ M * N ∧ M * N ≤ 8 * x := by
  obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ioc.mp hm
  obtain ⟨hnlo, hnhi⟩ := Finset.mem_Ioc.mp hn
  have hM : M < m * 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < (2 : ℕ))).mp hmlo
  have hN : N < n * 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < (2 : ℕ))).mp hnlo
  refine ⟨hmU.trans_le hmhi, hnU.trans_le hnhi, hx.le.trans (Nat.mul_le_mul hmhi hnhi), ?_⟩
  calc
    _ ≤ (m * 2) * (n * 2) := Nat.mul_le_mul hM.le hN.le
    _ = 4 * (m * n) := by ring
    _ ≤ _ := by omega

end

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open scoped BigOperators

def dyadicBandSlice (A : Finset ℕ) (M : ℕ) : Finset ℕ :=
  A ∩ Finset.Ioc (M / 2) M

def dyadicCofactorCap (X M : ℕ) : ℕ :=
  min (2 * X / M) X

theorem dyadicBandSlice_subset (A : Finset ℕ) (M : ℕ) : dyadicBandSlice A M ⊆ A :=
  Finset.inter_subset_left

theorem div_pred_le_dyadicCofactorCap {a X M : ℕ} (ha : a ∈ Finset.Ioc (M / 2) M) :
    (X - 1) / a ≤ dyadicCofactorCap X M := by
  obtain ⟨ha₀, haM⟩ := Finset.mem_Ioc.mp ha
  have haPos : 0 < a := lt_of_le_of_lt (Nat.zero_le _) ha₀
  have hM : 0 < M := haPos.trans_le haM
  have hMa : M < a * 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < (2 : ℕ))).mp ha₀
  apply le_min
  · apply (Nat.le_div_iff_mul_le hM).mpr
    calc
      (X - 1) / a * M ≤ (X - 1) / a * (a * 2) := Nat.mul_le_mul_left _ hMa.le
      _ = ((X - 1) / a * a) * 2 := (Nat.mul_assoc _ _ _).symm
      _ ≤ (X - 1) * 2 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ ≤ 2 * X := by
        rw [Nat.mul_comm 2 X]
        exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  · exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)

theorem mul_dyadicCofactorCap_le (X M : ℕ) : M * dyadicCofactorCap X M ≤ 2 * X := by
  calc
    _ ≤ M * (2 * X / M) := Nat.mul_le_mul_left _ (min_le_left _ _)
    _ ≤ _ := by simpa only [Nat.mul_comm M (2 * X / M)] using Nat.div_mul_le_self (2 * X) M

theorem div_pred_le_dyadicCofactorCap_of_mem {A : Finset ℕ} {a X M : ℕ}
    (ha : a ∈ dyadicBandSlice A M) : (X - 1) / a ≤ dyadicCofactorCap X M :=
  div_pred_le_dyadicCofactorCap (Finset.mem_inter.mp ha).2


theorem norm_sum_le_dyadic {E : Type*} [NormedAddCommGroup E] (f : ℕ → E)
    {A : Finset ℕ} {M : ℕ} {B : ℝ} (hM : 1 ≤ M) (hA : A ⊆ Finset.Icc 1 M)
    (hblock : ∀ m : ℕ, 1 ≤ m → m ≤ M → ‖∑ a ∈ A ∩ Finset.Ioc (m / 2) m, f a‖ ≤ B) :
    ‖∑ a ∈ A, f a‖ ≤ B * (1 + Real.log (M : ℝ) / Real.log 2) := by
  induction M using Nat.strong_induction_on generalizing A with
  | ind M ih =>
    have htop := hblock M hM le_rfl
    have hB : 0 ≤ B := (norm_nonneg _).trans htop
    by_cases hM₁ : M = 1
    · subst M
      have hsub : A ⊆ Finset.Ioc (1 / 2) 1 := by
        intro a ha
        have hn := Finset.mem_Icc.mp (hA ha)
        exact Finset.mem_Ioc.mpr ⟨by omega, hn.2⟩
      rw [Finset.inter_eq_left.mpr hsub] at htop
      simpa using htop
    · let m := M / 2
      let Alo := A.filter (fun a => a ≤ m)
      have hm : 1 ≤ m := by dsimp [m]; omega
      have hmM : m < M := by dsimp [m]; omega
      have hAlo : Alo ⊆ Finset.Icc 1 m := by
        intro a ha
        obtain ⟨haA, ham⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA haA)).1, ham⟩
      have hrestr (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
          ‖∑ a ∈ Alo ∩ Finset.Ioc (j / 2) j, f a‖ ≤ B := by
        have heq : Alo ∩ Finset.Ioc (j / 2) j = A ∩ Finset.Ioc (j / 2) j := by
          ext a
          simp only [Alo, Finset.mem_inter, Finset.mem_filter, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨ha, _⟩, hlo, hhi⟩
            exact ⟨ha, hlo, hhi⟩
          · rintro ⟨ha, hlo, hhi⟩
            exact ⟨⟨ha, hhi.trans hjm⟩, hlo, hhi⟩
        rw [heq]
        exact hblock j hj (hjm.trans hmM.le)
      have hlo := ih m hmM hm hAlo hrestr
      have hs : A.filter (fun a => ¬ a ≤ m) = A ∩ Finset.Ioc m M := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Ioc, not_le]
        constructor
        · rintro ⟨ha, ham⟩
          exact ⟨ha, ham, (Finset.mem_Icc.mp (hA ha)).2⟩
        · rintro ⟨ha, ham, _⟩
          exact ⟨ha, ham⟩
      have hsplit : (∑ a ∈ A, f a) = (∑ a ∈ Alo, f a) +
          (∑ a ∈ A ∩ Finset.Ioc m M, f a) := by
        rw [← hs]
        exact (Finset.sum_filter_add_sum_filter_not A (fun a => a ≤ m) f).symm
      have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
      have hMR : 0 < (M : ℝ) := hmR.trans_le (by exact_mod_cast hmM.le)
      have hmDiv : (m : ℝ) ≤ (M : ℝ) / 2 := by
        simpa only [m, Nat.cast_ofNat] using (Nat.cast_div_le (α := ℝ) (m := M) (n := 2))
      have hlog := Real.log_le_log hmR hmDiv
      rw [Real.log_div hMR.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hlog
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hdiv := div_le_div_of_nonneg_right hlog hl2.le
      rw [sub_div, div_self hl2.ne'] at hdiv
      have hCmp : 1 + Real.log (m : ℝ) / Real.log 2 + 1 ≤ 1 + Real.log (M : ℝ) / Real.log 2 := by
        linarith only [hdiv]
      rw [hsplit]
      calc
        _ ≤ ‖∑ a ∈ Alo, f a‖ + ‖∑ a ∈ A ∩ Finset.Ioc m M, f a‖ := norm_add_le _ _
        _ ≤ B * (1 + Real.log (m : ℝ) / Real.log 2) + B := (add_le_add hlo htop)
        _ = B * (1 + Real.log (m : ℝ) / Real.log 2 + 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hCmp hB

end

end SmoothPred

end


section
namespace SmoothPred

open ArithmeticFunction
open scoped BigOperators


noncomputable def roughVaughanLongIntegrand (U x X Z : ℕ) (H : ℕ → ℂ) (m n : ℕ) : ℂ :=
  if U < m ∧ U < n ∧ x < m * n ∧ m * n ≤ X then
    (((moebius m : ℤ) : ℂ) * rough Z m) *
      ((vaughanTail U n : ℂ) * rough Z n * H (m * n))
  else 0


noncomputable def roughVaughanLongBox (U x X Z M N : ℕ) (H : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Ioc (M / 2) M, ∑ n ∈ Finset.Ioc (N / 2) N,
    roughVaughanLongIntegrand U x X Z H m n


theorem roughVaughanLong_eq_sum_integrand (U x X Z : ℕ) (H : ℕ → ℂ) :
    roughVaughanLong U x X Z H =
      ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
        roughVaughanLongIntegrand U x X Z H m n := by
  have houter : Finset.Ioc U X = (Finset.Icc 1 X).filter (fun m => U < m) := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [roughVaughanLong, houter, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro m hm
  by_cases hUm : U < m
  · have hmpos : 0 < m := (Finset.mem_Icc.mp hm).1
    have hinner :
        (Finset.Icc 1 X).filter (fun n => U < n ∧ x < m * n ∧ m * n ≤ X) =
          Finset.Ioc (max U (x / m)) (X / m) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, max_lt_iff]
      have hleft : x / m < n ↔ x < m * n := by
        simpa only [Nat.mul_comm n m] using (Nat.div_lt_iff_lt_mul hmpos : x / m < n ↔ _)
      have hright : n ≤ X / m ↔ m * n ≤ X := by
        simpa only [Nat.mul_comm n m] using (Nat.le_div_iff_mul_le hmpos : n ≤ X / m ↔ _)
      constructor
      · rintro ⟨_, hUn, hxn, hnX⟩
        exact ⟨⟨hUn, hleft.mpr hxn⟩, hright.mpr hnX⟩
      · rintro ⟨⟨hUn, hxn⟩, hnX⟩
        exact ⟨⟨by omega, hnX.trans (Nat.div_le_self _ _)⟩, hUn, hleft.mp hxn, hright.mp hnX⟩
    rw [ite_eq_left hUm, Finset.mul_sum, ← hinner, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro n _
    simp [roughVaughanLongIntegrand, hUm]
  · simp [roughVaughanLongIntegrand, hUm]


theorem norm_sum_Icc_pair_le_dyadic {E : Type*} [NormedAddCommGroup E] (F : ℕ → ℕ → E)
    {X : ℕ} (hX : 1 ≤ X) {B : ℝ}
    (hbox : ∀ M N : ℕ, 1 ≤ M → M ≤ X → 1 ≤ N → N ≤ X →
      ‖∑ m ∈ Finset.Ioc (M / 2) M, ∑ n ∈ Finset.Ioc (N / 2) N, F m n‖ ≤ B) :
    ‖∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X, F m n‖ ≤
      B * (1 + Real.log (X : ℝ) / Real.log 2) ^ 2 := by
  have hslice (M : ℕ) (hMX : M ≤ X) :
      Finset.Icc 1 X ∩ Finset.Ioc (M / 2) M = Finset.Ioc (M / 2) M := by
    apply Finset.inter_eq_right.mpr
    intro m hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm
    exact Finset.mem_Icc.mpr ⟨by omega, hhi.trans hMX⟩
  have hfirst (M : ℕ) (hM : 1 ≤ M) (hMX : M ≤ X) :
      ‖∑ m ∈ Finset.Icc 1 X ∩ Finset.Ioc (M / 2) M, ∑ n ∈ Finset.Icc 1 X, F m n‖ ≤
        B * (1 + Real.log (X : ℝ) / Real.log 2) := by
    rw [hslice M hMX, Finset.sum_comm]
    refine norm_sum_le_dyadic (fun n => ∑ m ∈ Finset.Ioc (M / 2) M, F m n)
      hX (show Finset.Icc 1 X ⊆ Finset.Icc 1 X by intro m hm; exact hm) ?_
    intro N hN hNX
    rw [hslice N hNX, Finset.sum_comm]
    exact hbox M N hM hMX hN hNX
  simpa only [pow_two, mul_assoc] using
    norm_sum_le_dyadic (fun m => ∑ n ∈ Finset.Icc 1 X, F m n)
      hX (show Finset.Icc 1 X ⊆ Finset.Icc 1 X by intro m hm; exact hm) hfirst


theorem norm_roughVaughanLong_le_dyadic_boxes (U x X Z : ℕ) (H : ℕ → ℂ)
    (hX : 1 ≤ X) {B : ℝ}
    (hbox : ∀ M N : ℕ, 1 ≤ M → M ≤ X → 1 ≤ N → N ≤ X →
      ‖roughVaughanLongBox U x X Z M N H‖ ≤ B) :
    ‖roughVaughanLong U x X Z H‖ ≤ B * (1 + Real.log (X : ℝ) / Real.log 2) ^ 2 := by
  rw [roughVaughanLong_eq_sum_integrand]
  exact norm_sum_Icc_pair_le_dyadic (roughVaughanLongIntegrand U x X Z H) hX hbox

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open Filter ArithmeticFunction
open scoped BigOperators Classical

private theorem thinBox_n_le {x X M m n : ℕ}
    (hm : m ∈ Finset.Ioc (M / 2) M) (hX : X ≤ 2 * x) (hmn : m * n ≤ X) :
    n ≤ 4 * x / M := by
  obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ioc.mp hm
  have hm₀ : 0 < m := (Nat.zero_le _).trans_lt hmlo
  have hM₀ : 0 < M := hm₀.trans_le hmhi
  have hM' : M < m * 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < (2 : ℕ))).mp hmlo
  apply (Nat.le_div_iff_mul_le hM₀).mpr
  calc
    n * M ≤ n * (m * 2) := Nat.mul_le_mul_left _ hM'.le
    _ = 2 * (m * n) := by ring
    _ ≤ 4 * x := by omega

set_option maxHeartbeats 600000 in
theorem eventually_norm_roughVaughanLong_thinBox_le {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) :
    ∀ᶠ x : ℕ in atTop, ∀ X : ℕ, x ≤ X → X ≤ 2 * x →
      ∀ (M : ℕ) (A : Finset ℕ), A ⊆ Finset.Ioc (M / 2) M →
      ∀ (H : ℕ → ℂ) (C : ℝ), 0 ≤ C → (∀ q ∈ Finset.Ioc x X, ‖H q‖ ≤ C) →
      ∀ P : ℕ → ℕ → Prop,
        ‖∑ m ∈ A, ∑ n ∈ Finset.Icc 1 X,
            if P m n then roughVaughanLongIntegrand (vaughanCut x) x X (roughCut κ x) H m n
            else 0‖ ≤ 600 * C * (x : ℝ) / (Real.log (x : ℝ)) ^ (1 - 2 * κ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_typeII_rough_box_count_le hκ hκ₁]
    with x hx hcount X hxX hX M A hA H C hC hH P
  let U := vaughanCut x
  let Z := roughCut κ x
  let N := 4 * x / M
  let cut (p : ℕ × ℕ) := U < p.1 ∧ U < p.2 ∧ x < p.1 * p.2 ∧ p.1 * p.2 ≤ X
  let good (p : ℕ × ℕ) := P p.1 p.2 ∧ cut p ∧ Rough Z p.1 ∧ Rough Z p.2
  let S := (A ×ˢ Finset.Icc 1 X).filter good
  let F (p : ℕ × ℕ) : ℂ :=
    ((moebius p.1 : ℤ) : ℂ) * ((vaughanTail U p.2 : ℂ) * H (p.1 * p.2))
  let L := Real.log (2 * (x : ℝ))
  let MR := (Finset.Icc 1 M).filter (Rough Z)
  let NR := (Finset.Icc 1 N).filter (Rough Z)
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hsum : (∑ m ∈ A, ∑ n ∈ Finset.Icc 1 X,
      if P m n then roughVaughanLongIntegrand U x X Z H m n else 0) = ∑ p ∈ S, F p := by
    calc
      _ = ∑ p ∈ A ×ˢ Finset.Icc 1 X,
          if P p.1 p.2 then roughVaughanLongIntegrand U x X Z H p.1 p.2 else 0 :=
        (Finset.sum_product A (Finset.Icc 1 X) (fun p =>
          if P p.1 p.2 then roughVaughanLongIntegrand U x X Z H p.1 p.2 else 0)).symm
      _ = _ := by
        dsimp only [S]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hP : P p.1 p.2 <;> by_cases hcut : cut p <;>
          by_cases hmR : Rough Z p.1 <;> by_cases hnR : Rough Z p.2 <;>
            simp [good, cut, F, roughVaughanLongIntegrand, rough, hP, hcut, hmR, hnR]
  have hsupport (p : ℕ × ℕ) (hp : p ∈ S) :
      p.1 ∈ Finset.Ioc (M / 2) M ∧ 1 ≤ p.2 ∧ p.2 ≤ X ∧
        cut p ∧ Rough Z p.1 ∧ Rough Z p.2 := by
    obtain ⟨hp, _, hcut, hmR, hnR⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm, hn⟩ := Finset.mem_product.mp hp
    obtain ⟨hn₁, hnX⟩ := Finset.mem_Icc.mp hn
    exact ⟨hA hm, hn₁, hnX, hcut, hmR, hnR⟩
  have hpoint (p : ℕ × ℕ) (hp : p ∈ S) : ‖F p‖ ≤ C * L := by
    obtain ⟨_, hn₁, hnX, hcut, _, _⟩ := hsupport p hp
    have hc : U < p.1 ∧ U < p.2 ∧ x < p.1 * p.2 ∧ p.1 * p.2 ≤ X := hcut
    have hμ : ‖((moebius p.1 : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast (abs_moebius_le_one (n := p.1))
    have hnR : 0 < (p.2 : ℝ) := by exact_mod_cast (show 0 < p.2 from hn₁)
    have hnUpper : (p.2 : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hnX.trans hX
    have ht : ‖(vaughanTail U p.2 : ℂ)‖ ≤ L := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vaughanTail_nonneg _ _)]
      exact (vaughanTail_le_log _ _).trans (Real.log_le_log hnR hnUpper)
    have hH' := hH (p.1 * p.2) (Finset.mem_Ioc.mpr ⟨hc.2.2.1, hc.2.2.2⟩)
    simp only [F, norm_mul]
    calc
      _ ≤ 1 * (L * C) :=
        mul_le_mul hμ (mul_le_mul ht hH' (norm_nonneg _) hL)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = _ := by ring
  rw [hsum]
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp⟩ := hS
    obtain ⟨hm, _, _, hcut, _, _⟩ := hsupport p hp
    have hmU : U < p.1 := hcut.1
    have hnU : U < p.2 := hcut.2.1
    have hM : U ≤ M := hmU.le.trans (Finset.mem_Ioc.mp hm).2
    have hN : U ≤ N := hnU.le.trans (thinBox_n_le hm hX hcut.2.2.2)
    have hMN : M * N ≤ 8 * x := by
      have h := Nat.div_mul_le_self (4 * x) M
      dsimp only [N]
      rw [Nat.mul_comm]
      omega
    have hSub : S ⊆ MR ×ˢ NR := by
      intro q hq
      obtain ⟨hqbox, hn₁, _, hqcut, hqRm, hqRn⟩ := hsupport q hq
      obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ioc.mp hqbox
      have hm₁ : 1 ≤ q.1 := (Nat.zero_le (M / 2)).trans_lt hmlo
      have hnN : q.2 ≤ N := thinBox_n_le hqbox hX hqcut.2.2.2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm₁, hmhi⟩, hqRm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn₁, hnN⟩, hqRn⟩⟩
    have hCardNat := Finset.card_le_card hSub
    rw [Finset.card_product] at hCardNat
    have hCard : (S.card : ℝ) ≤ (MR.card : ℝ) * (NR.card : ℝ) := by exact_mod_cast hCardNat
    calc
      _ ≤ ∑ q ∈ S, ‖F q‖ := norm_sum_le _ _
      _ ≤ ∑ _q ∈ S, C * L := Finset.sum_le_sum hpoint
      _ = (S.card : ℝ) * (C * L) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (MR.card : ℝ) * (NR.card : ℝ) * (C * L) :=
        mul_le_mul_of_nonneg_right hCard (mul_nonneg hC hL)
      _ = C * ((MR.card : ℝ) * (NR.card : ℝ) * L) := by ring
      _ ≤ C * (600 * (x : ℝ) / (Real.log (x : ℝ)) ^ (1 - 2 * κ)) :=
        mul_le_mul_of_nonneg_left (hcount M N hM hN hMN) hC
      _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty, norm_zero]
    positivity

end

end SmoothPred

end


section
namespace SmoothPred

open scoped BigOperators


theorem norm_sum_le_dyadic_ratio {E : Type*} [NormedAddCommGroup E] (f : ℕ → E)
    {A : Finset ℕ} {U V : ℕ} {B : ℝ} (hU : 1 ≤ U) (hUV : U ≤ V)
    (hA : A ⊆ Finset.Icc U V)
    (hblock : ∀ m : ℕ, U ≤ m → m ≤ V → ‖∑ a ∈ A ∩ Finset.Ioc (m / 2) m, f a‖ ≤ B) :
    ‖∑ a ∈ A, f a‖ ≤ B * (1 + Real.log ((V : ℝ) / (U : ℝ)) / Real.log 2) := by
  induction V using Nat.strong_induction_on generalizing A with
  | ind V ih =>
    let m := V / 2
    have htop : ‖∑ a ∈ A ∩ Finset.Ioc m V, f a‖ ≤ B := hblock V hUV le_rfl
    have hB : 0 ≤ B := (norm_nonneg _).trans htop
    have hUR : 0 < (U : ℝ) := Nat.cast_pos.mpr (show 0 < U from hU)
    have hUVR : (U : ℝ) ≤ (V : ℝ) := Nat.cast_le.mpr hUV
    have hVR : 0 < (V : ℝ) := hUR.trans_le hUVR
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases hm : U ≤ m
    · let Alo := A.filter (fun a => a ≤ m)
      have hmV : m < V := by dsimp only [m]; omega
      have hAlo : Alo ⊆ Finset.Icc U m := by
        intro a ha
        obtain ⟨haA, ham⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA haA)).1, ham⟩
      have hrestr (j : ℕ) (hj : U ≤ j) (hjm : j ≤ m) :
          ‖∑ a ∈ Alo ∩ Finset.Ioc (j / 2) j, f a‖ ≤ B := by
        have heq : Alo ∩ Finset.Ioc (j / 2) j = A ∩ Finset.Ioc (j / 2) j := by
          ext a
          simp only [Alo, Finset.mem_inter, Finset.mem_filter, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨ha, _⟩, hlow, hhi⟩
            exact ⟨ha, hlow, hhi⟩
          · rintro ⟨ha, hlow, hhi⟩
            exact ⟨⟨ha, hhi.trans hjm⟩, hlow, hhi⟩
        rw [heq]
        exact hblock j hj (hjm.trans hmV.le)
      have hlo := ih m hmV hm hAlo hrestr
      have htopSet : A.filter (fun a => ¬ a ≤ m) = A ∩ Finset.Ioc m V := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Ioc, not_le]
        constructor
        · rintro ⟨ha, ham⟩
          exact ⟨ha, ham, (Finset.mem_Icc.mp (hA ha)).2⟩
        · rintro ⟨ha, ham, _⟩
          exact ⟨ha, ham⟩
      have hsplit : (∑ a ∈ A, f a) = (∑ a ∈ Alo, f a) + ∑ a ∈ A ∩ Finset.Ioc m V, f a := by
        rw [← htopSet]
        exact (Finset.sum_filter_add_sum_filter_not A (fun a => a ≤ m) f).symm
      have hmR : 0 < (m : ℝ) := hUR.trans_le (Nat.cast_le.mpr hm)
      have hmdiv : (m : ℝ) ≤ (V : ℝ) / 2 := by
        simpa only [m, Nat.cast_ofNat] using (Nat.cast_div_le (α := ℝ) (m := V) (n := 2))
      have hlog := Real.log_le_log hmR hmdiv
      rw [Real.log_div hVR.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hlog
      have hlogRatio : Real.log ((m : ℝ) / (U : ℝ)) + Real.log 2 ≤
          Real.log ((V : ℝ) / (U : ℝ)) := by
        rw [Real.log_div hmR.ne' hUR.ne', Real.log_div hVR.ne' hUR.ne']
        linarith only [hlog]
      have hdiv := div_le_div_of_nonneg_right hlogRatio hlog2.le
      rw [add_div, div_self hlog2.ne'] at hdiv
      have hCmp : 1 + Real.log ((m : ℝ) / (U : ℝ)) / Real.log 2 + 1 ≤
          1 + Real.log ((V : ℝ) / (U : ℝ)) / Real.log 2 := by
        linarith only [hdiv]
      rw [hsplit]
      calc
        _ ≤ ‖∑ a ∈ Alo, f a‖ + ‖∑ a ∈ A ∩ Finset.Ioc m V, f a‖ := norm_add_le _ _
        _ ≤ B * (1 + Real.log ((m : ℝ) / (U : ℝ)) / Real.log 2) + B := add_le_add hlo htop
        _ = B * (1 + Real.log ((m : ℝ) / (U : ℝ)) / Real.log 2 + 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hCmp hB
    · have hsub : A ⊆ Finset.Ioc m V := by
        intro a ha
        obtain ⟨hUa, haV⟩ := Finset.mem_Icc.mp (hA ha)
        exact Finset.mem_Ioc.mpr ⟨(lt_of_not_ge hm).trans_le hUa, haV⟩
      rw [Finset.inter_eq_left.mpr hsub] at htop
      have hratio : 1 ≤ (V : ℝ) / (U : ℝ) := (one_le_div hUR).mpr hUVR
      have hlog := Real.log_nonneg hratio
      have hfactor : 1 ≤ 1 + Real.log ((V : ℝ) / (U : ℝ)) / Real.log 2 := by
        linarith only [div_nonneg hlog hlog2.le]
      exact htop.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hfactor hB)


theorem thin_ratio_product_sqrt_bounds {x X R : ℝ} {m n : ℕ} (hR : 0 < R)
    (hm : 0 < m) (hn : 0 < n)
    (hlo : x < (m : ℝ) * (n : ℝ)) (hhi : (m : ℝ) * (n : ℝ) ≤ X)
    (hrlo : 1 / R ≤ (m : ℝ) / (n : ℝ)) (hrhi : (m : ℝ) / (n : ℝ) ≤ R) :
    Real.sqrt (x / R) < (m : ℝ) ∧ (m : ℝ) ≤ Real.sqrt (X * R) := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrlo' : (n : ℝ) ≤ (m : ℝ) * R := by
    have hdiv : (n : ℝ) / R ≤ (m : ℝ) := by
      simpa only [one_div_mul_eq_div] using (le_div_iff₀ hnR).mp hrlo
    exact (div_le_iff₀ hR).mp hdiv
  have hrhi' : (m : ℝ) ≤ R * (n : ℝ) := (div_le_iff₀ hnR).mp hrhi
  have hprodLo : (m : ℝ) * (n : ℝ) ≤ (m : ℝ) ^ 2 * R := by
    nlinarith only [mul_le_mul_of_nonneg_left hrlo' hmR.le]
  have hprodHi : (m : ℝ) ^ 2 ≤ X * R := by
    nlinarith only [mul_le_mul_of_nonneg_left hrhi' hmR.le,
      mul_le_mul_of_nonneg_left hhi hR.le]
  exact ⟨(Real.sqrt_lt' hmR).mpr ((div_lt_iff₀ hR).mpr (hlo.trans_le hprodLo)),
    Real.le_sqrt_of_sq_le hprodHi⟩


theorem thin_ratio_product_mem_window {x X R : ℝ} {m n : ℕ} (hR : 0 < R)
    (hm : 0 < m) (hn : 0 < n)
    (hlo : x < (m : ℝ) * (n : ℝ)) (hhi : (m : ℝ) * (n : ℝ) ≤ X)
    (hrlo : 1 / R ≤ (m : ℝ) / (n : ℝ)) (hrhi : (m : ℝ) / (n : ℝ) ≤ R) :
    m ∈ Finset.Icc (⌊Real.sqrt (x / R)⌋₊ + 1) ⌊Real.sqrt (X * R)⌋₊ := by
  obtain ⟨hml, hmu⟩ := thin_ratio_product_sqrt_bounds hR hm hn hlo hhi hrlo hrhi
  exact Finset.mem_Icc.mpr ⟨(Nat.floor_lt (Real.sqrt_nonneg _)).mpr hml, Nat.le_floor hmu⟩

end SmoothPred

end


section
namespace SmoothPred

open scoped BigOperators


theorem thin_sqrt_ratio_le_two_mul {x X R : ℝ} (hx : 0 < x) (hX : X ≤ 2 * x)
    (hR : 1 ≤ R) : Real.sqrt (X * R) / Real.sqrt (x / R) ≤ 2 * R := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hdiv : 0 < x / R := div_pos hx hRp
  have hroot : 0 < Real.sqrt (x / R) := Real.sqrt_pos.mpr hdiv
  have hsq : (2 * R * Real.sqrt (x / R)) ^ 2 = 4 * x * R := by
    rw [mul_pow, Real.sq_sqrt hdiv.le]
    field_simp [hRp.ne'] <;> ring
  apply (div_le_iff₀ hroot).mpr
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [hsq]
  exact (mul_le_mul_of_nonneg_right hX hRp.le).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hx]) hRp.le)


theorem norm_sum_Icc_pair_thin_ratio_le (f : ℕ → ℕ → ℂ)
    {x R B : ℝ} {X : ℕ} (hx : 0 < x) (hxX : x ≤ (X : ℝ)) (hX : (X : ℝ) ≤ 2 * x)
    (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hsupp : ∀ m ∈ Finset.Icc 1 X, ∀ n ∈ Finset.Icc 1 X, f m n ≠ 0 →
      x < (m : ℝ) * (n : ℝ) ∧ (m : ℝ) * (n : ℝ) ≤ (X : ℝ) ∧
        1 / R ≤ (m : ℝ) / (n : ℝ) ∧ (m : ℝ) / (n : ℝ) ≤ R)
    (hbox : ∀ (M : ℕ) (A : Finset ℕ), A ⊆ Finset.Ioc (M / 2) M →
      ‖∑ m ∈ A, ∑ n ∈ Finset.Icc 1 X, f m n‖ ≤ B) :
    ‖∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X, f m n‖ ≤
      B * (2 + Real.log R / Real.log 2) := by
  let S := Finset.Icc 1 X
  let U := ⌊Real.sqrt (x / R)⌋₊ + 1
  let V := ⌊Real.sqrt ((X : ℝ) * R)⌋₊
  let A := S ∩ Finset.Icc U V
  let g (m : ℕ) := ∑ n ∈ S, f m n
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hU : 1 ≤ U := by dsimp only [U]; omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : (∑ m ∈ S, g m) = ∑ m ∈ A, g m := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left ?_
    intro m hm hnot
    apply Finset.sum_eq_zero
    intro n hn
    by_contra hne
    obtain ⟨hlo, hhi, hrlo, hrhi⟩ := hsupp m hm n hn hne
    have hmem : m ∈ Finset.Icc U V :=
      thin_ratio_product_mem_window hRp (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hn).1
        hlo hhi hrlo hrhi
    exact hnot (Finset.mem_inter.mpr ⟨hm, hmem⟩)
  change ‖∑ m ∈ S, g m‖ ≤ B * (2 + Real.log R / Real.log 2)
  rw [hsum]
  by_cases hUV : U ≤ V
  · have hA : A ⊆ Finset.Icc U V := Finset.inter_subset_right
    have hdyad (M : ℕ) (_hUM : U ≤ M) (_hMV : M ≤ V) :
        ‖∑ m ∈ A ∩ Finset.Ioc (M / 2) M, g m‖ ≤ B :=
      hbox M (A ∩ Finset.Ioc (M / 2) M) Finset.inter_subset_right
    have hsumBound := norm_sum_le_dyadic_ratio g hU hUV hA hdyad
    have hrootL : 0 < Real.sqrt (x / R) := Real.sqrt_pos.mpr (div_pos hx hRp)
    have hrootU : 0 < Real.sqrt ((X : ℝ) * R) :=
      Real.sqrt_pos.mpr (mul_pos (hx.trans_le hxX) hRp)
    have hUlo : Real.sqrt (x / R) ≤ (U : ℝ) := by
      simpa only [U, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (Real.sqrt (x / R))).le
    have hVhi : (V : ℝ) ≤ Real.sqrt ((X : ℝ) * R) := Nat.floor_le hrootU.le
    have hratio : (V : ℝ) / (U : ℝ) ≤ 2 * R :=
      (div_le_div₀ hrootU.le hVhi hrootL hUlo).trans (thin_sqrt_ratio_le_two_mul hx hX hR)
    have hUR : 0 < (U : ℝ) := Nat.cast_pos.mpr hU
    have hVR : 0 < (V : ℝ) := hUR.trans_le (Nat.cast_le.mpr hUV)
    have hlog := Real.log_le_log (div_pos hVR hUR) hratio
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hRp.ne'] at hlog
    have hlogDiv := div_le_div_of_nonneg_right hlog hlog2.le
    rw [add_div, div_self hlog2.ne'] at hlogDiv
    exact hsumBound.trans (mul_le_mul_of_nonneg_left (by linarith only [hlogDiv]) hB)
  · have hempty : A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨hul, huv⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp hm).2
      exact hUV (hul.trans huv)
    rw [hempty, Finset.sum_empty, norm_zero]
    exact mul_nonneg hB (by positivity [Real.log_nonneg hR])

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open Filter
open scoped BigOperators Classical

def thinRatio (R : ℝ) (m n : ℕ) : Prop :=
  1 / R ≤ (m : ℝ) / (n : ℝ) ∧ (m : ℝ) / (n : ℝ) ≤ R

def thinLong (κ R : ℝ) (x X : ℕ) (H : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
    if thinRatio R m n then roughVaughanLongIntegrand (vaughanCut x) x X (roughCut κ x) H m n
    else 0

set_option maxHeartbeats 600000 in
theorem eventually_norm_thinLong_le {κ σ C ε : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hσ : 0 ≤ σ) (hσ₂ : σ + 2 * κ < 1)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ X ∈ Finset.Icc x (2 * x), ∀ H : ℕ → ℂ,
      (∀ q ∈ Finset.Ioc x X, ‖H q‖ ≤ C) →
        ‖thinLong κ (Real.exp ((Real.log (x : ℝ)) ^ σ)) x X H‖ ≤ ε * (x : ℝ) := by
  let δ : ℝ := 1 - 2 * κ - σ
  let K : ℝ := 600 * C * (2 + (Real.log 2)⁻¹)
  have hδ : 0 < δ := by dsimp [δ]; linarith only [hσ₂]
  have htLog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htPower := (tendsto_rpow_atTop hδ).comp htLog
  filter_upwards [eventually_ge_atTop (1 : ℕ), htLog.eventually_ge_atTop (1 : ℝ),
    htPower.eventually_ge_atTop (K / ε), eventually_norm_roughVaughanLong_thinBox_le hκ hκ₁]
    with x hx hLone hgrow hthin X hX H hH
  let L := Real.log (x : ℝ)
  let R := Real.exp (L ^ σ)
  let B := 600 * C * (x : ℝ) / L ^ (1 - 2 * κ)
  let f (m n : ℕ) : ℂ := if thinRatio R m n then
    roughVaughanLongIntegrand (vaughanCut x) x X (roughCut κ x) H m n else 0
  have hxR : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x from hx)
  have hL : 0 < L := zero_lt_one.trans_le hLone
  obtain ⟨hxX, hX2⟩ := Finset.mem_Icc.mp hX
  have hxX' : (x : ℝ) ≤ X := by exact_mod_cast hxX
  have hX2' : (X : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hX2
  have hR : 1 ≤ R := Real.one_le_exp (Real.rpow_nonneg hL.le _)
  have hB : 0 ≤ B := by
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hxR.le)
      (Real.rpow_nonneg hL.le _)
  have hsupp (m : ℕ) (_hm : m ∈ Finset.Icc 1 X) (n : ℕ) (_hn : n ∈ Finset.Icc 1 X)
      (hne : f m n ≠ 0) :
      (x : ℝ) < (m : ℝ) * (n : ℝ) ∧ (m : ℝ) * (n : ℝ) ≤ (X : ℝ) ∧
        1 / R ≤ (m : ℝ) / (n : ℝ) ∧ (m : ℝ) / (n : ℝ) ≤ R := by
    have hratio : thinRatio R m n := by
      by_contra h
      exact hne (ite_eq_right h)
    have hcut : vaughanCut x < m ∧ vaughanCut x < n ∧ x < m * n ∧ m * n ≤ X := by
      by_contra h
      exact hne (by simp only [f, roughVaughanLongIntegrand, ite_eq_left hratio, ite_eq_right h])
    exact ⟨by exact_mod_cast hcut.2.2.1, by exact_mod_cast hcut.2.2.2, hratio⟩
  have hbox (M : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Ioc (M / 2) M) :
      ‖∑ m ∈ A, ∑ n ∈ Finset.Icc 1 X, f m n‖ ≤ B :=
    hthin X hxX hX2 M A hA H C hC hH (thinRatio R)
  have hglobal : ‖thinLong κ R x X H‖ ≤ B * (2 + Real.log R / Real.log 2) :=
    norm_sum_Icc_pair_thin_ratio_le f hxR hxX' hX2' hR hB hsupp hbox
  have hfactor : 2 + Real.log R / Real.log 2 ≤ (2 + (Real.log 2)⁻¹) * L ^ σ := by
    have hpow : 1 ≤ L ^ σ := Real.one_le_rpow hLone hσ
    rw [show Real.log R = L ^ σ from Real.log_exp _, div_eq_mul_inv]
    nlinarith only [hpow]
  have hpowEq : L ^ σ / L ^ (1 - 2 * κ) = (L ^ δ)⁻¹ := by
    rw [← Real.rpow_sub hL, ← Real.rpow_neg hL.le]
    congr 1
    dsimp [δ]
    ring
  have hsmall : K / L ^ δ ≤ ε :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hL _)).mpr ((div_le_iff₀ hε).mp hgrow |>.trans_eq (mul_comm _ _))
  calc
    _ ≤ B * (2 + Real.log R / Real.log 2) := hglobal
    _ ≤ B * ((2 + (Real.log 2)⁻¹) * L ^ σ) := mul_le_mul_of_nonneg_left hfactor hB
    _ = K * (L ^ σ / L ^ (1 - 2 * κ)) * (x : ℝ) := by
      simp only [B, K, div_eq_mul_inv]
      ring
    _ = (K / L ^ δ) * (x : ℝ) := by rw [hpowEq, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hxR.le

end

end SmoothPred

end


section
namespace SmoothPred
open Finset
open scoped Classical

theorem norm_far_cut {Q X : ℕ} [NeZero Q] (hq : 2 * X < Q)
    (S : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℂ) {R : ℝ} (hR : 1 ≤ R)
    (hs : ∀ p ∈ S, p.1 ≤ X ∧ 0 < p.2 ∧ p.2 ≤ X)
    {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ a b : ℕ → ℂ, (∀ m, ‖a m‖ = 1) → (∀ n, ‖b n‖ = 1) →
      ‖∑ p ∈ S, a p.1 * b p.2 * F p‖ ≤ B) :
    ‖∑ p ∈ S, if ¬ thinRatio R p.1 p.2 then F p else 0‖ ≤
      2 * ((2 + Real.log Q) * B) := by
  let f := fun n : ℕ => min X ⌊R * n⌋₊
  have he : ∀ m n : ℕ, n ≤ X → (f m < n ↔ R * m < (n : ℝ)) := by
    intro m n hn
    have hpos : 0 < R := by linarith
    unfold f
    rw [min_lt_iff, or_iff_right (not_lt.mpr hn),
      Nat.floor_lt (by positivity : 0 ≤ R * (m : ℝ))]
  have hcut : ∀ p ∈ S, (if ¬ thinRatio R p.1 p.2 then F p else 0) =
      (if f p.1 < p.2 then F p else 0) +
      (if X - p.1 < X - f p.2 then F p else 0) := by
    intro p hp
    obtain ⟨hm,hn,hnX⟩ := hs p hp
    have hrp : 0 < R := by linarith
    have hnp : 0 < (p.2 : ℝ) := by exact_mod_cast hn
    have hlo : f p.1 < p.2 ↔ (p.1 : ℝ) / p.2 < 1 / R := by
      rw [he _ _ hnX, div_lt_div_iff₀ hnp hrp, one_mul, mul_comm R]
    have hhi : X - p.1 < X - f p.2 ↔ R < (p.1 : ℝ) / p.2 := by
      rw [show X - p.1 < X - f p.2 ↔ f p.2 < p.1 by omega, he _ _ hm, lt_div_iff₀ hnp]
    have hle : 1 / R ≤ R := (div_le_self (by norm_num : (0:ℝ) ≤ 1) hR).trans hR
    unfold thinRatio
    simp only [hlo, hhi]
    split_ifs <;> grind
  rw [sum_congr rfl hcut, sum_add_distrib, two_mul]
  apply (norm_add_le _ _).trans
  exact add_le_add
    (norm_order_cut hq S F f id (fun p hp => ⟨min_le_left _ _, (hs p hp).2.2⟩) hB hr)
    (norm_order_cut hq S F (fun m => X-m) (fun n => X-f n)
      (fun _ _ => ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩) hB hr)

end SmoothPred

end


section
namespace SmoothPred

open scoped BigOperators


def typeIIOffDiagonalBox (U x : ℕ) (R : ℝ) (M N : ℕ) : Prop :=
  U < M ∧ U < N ∧ x ≤ M * N ∧ M * N ≤ 8 * x ∧
    ((M : ℝ) * R < 2 * (N : ℝ) ∨ (N : ℝ) * R < 2 * (M : ℝ))


theorem typeII_offDiagonal_ratio_bounds {R : ℝ} {M N m n : ℕ} (hR : 0 < R)
    (hm : m ∈ Finset.Ioc (M / 2) M) (hn : n ∈ Finset.Ioc (N / 2) N)
    (hoff : (m : ℝ) / (n : ℝ) < 1 / R ∨ R < (m : ℝ) / (n : ℝ)) :
    (M : ℝ) * R < 2 * (N : ℝ) ∨ (N : ℝ) * R < 2 * (M : ℝ) := by
  obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ioc.mp hm
  obtain ⟨hnlo, hnhi⟩ := Finset.mem_Ioc.mp hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hnlo)
  have hM : M < m * 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < (2 : ℕ))).mp hmlo
  have hN : N < n * 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < (2 : ℕ))).mp hnlo
  have hMR : (M : ℝ) ≤ (m : ℝ) * 2 := by exact_mod_cast hM.le
  have hNR : (N : ℝ) ≤ (n : ℝ) * 2 := by exact_mod_cast hN.le
  rcases hoff with hlo | hhi
  · left
    have hdiv : (m : ℝ) < (n : ℝ) / R := by
      simpa only [one_div_mul_eq_div] using (div_lt_iff₀ hnR).mp hlo
    have hmR : (m : ℝ) * R < (n : ℝ) := (lt_div_iff₀ hR).mp hdiv
    calc
      _ ≤ ((m : ℝ) * 2) * R := mul_le_mul_of_nonneg_right hMR hR.le
      _ = 2 * ((m : ℝ) * R) := by ring
      _ < 2 * (n : ℝ) := mul_lt_mul_of_pos_left hmR (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnhi) (by norm_num)
  · right
    have hRn : (n : ℝ) * R < (m : ℝ) := by
      simpa only [mul_comm (n : ℝ) R] using (lt_div_iff₀ hnR).mp hhi
    calc
      _ ≤ ((n : ℝ) * 2) * R := mul_le_mul_of_nonneg_right hNR hR.le
      _ = 2 * ((n : ℝ) * R) := by ring
      _ < 2 * (m : ℝ) := mul_lt_mul_of_pos_left hRn (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmhi) (by norm_num)


theorem typeII_offDiagonal_box_bounds {R : ℝ} {U x M N m n : ℕ} (hR : 1 ≤ R)
    (hm : m ∈ Finset.Ioc (M / 2) M) (hn : n ∈ Finset.Ioc (N / 2) N)
    (hmU : U < m) (hnU : U < n) (hx : x < m * n) (hprod : m * n ≤ 2 * x)
    (hoff : (m : ℝ) / (n : ℝ) < 1 / R ∨ R < (m : ℝ) / (n : ℝ)) :
    typeIIOffDiagonalBox U x R M N := by
  obtain ⟨hMU, hNU, hMNlo, hMNhi⟩ := typeII_box_bounds hm hn hmU hnU hx hprod
  exact ⟨hMU, hNU, hMNlo, hMNhi, typeII_offDiagonal_ratio_bounds (zero_lt_one.trans_le hR) hm hn hoff⟩


theorem norm_sum_Icc_pair_offDiagonal_boxes (f : ℕ → ℕ → ℂ)
    {U x X : ℕ} {R B : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hsupp : ∀ m ∈ Finset.Icc 1 X, ∀ n ∈ Finset.Icc 1 X, f m n ≠ 0 →
      ((m : ℝ) / (n : ℝ) < 1 / R ∨ R < (m : ℝ) / (n : ℝ)) ∧
      x < m * n ∧ m * n ≤ 2 * x ∧ U < m ∧ U < n)
    (hbox : ∀ M ∈ Finset.Icc 1 X, ∀ N ∈ Finset.Icc 1 X,
      typeIIOffDiagonalBox U x R M N →
        ‖∑ m ∈ Finset.Ioc (M / 2) M, ∑ n ∈ Finset.Ioc (N / 2) N, f m n‖ ≤ B) :
    ‖∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X, f m n‖ ≤
      B * (1 + Real.log (X : ℝ) / Real.log 2) ^ 2 := by
  classical
  by_cases hX : 1 ≤ X
  · apply norm_sum_Icc_pair_le_dyadic f hX
    intro M N hM hMX hN hNX
    by_cases hvalid : typeIIOffDiagonalBox U x R M N
    · exact hbox M (Finset.mem_Icc.mpr ⟨hM, hMX⟩) N (Finset.mem_Icc.mpr ⟨hN, hNX⟩) hvalid
    · have hzero : (∑ m ∈ Finset.Ioc (M / 2) M, ∑ n ∈ Finset.Ioc (N / 2) N, f m n) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro m hm
        refine Finset.sum_eq_zero ?_
        intro n hn
        by_contra hne
        obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ioc.mp hm
        obtain ⟨hnlo, hnhi⟩ := Finset.mem_Ioc.mp hn
        have hmX : m ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨by omega, hmhi.trans hMX⟩
        have hnX : n ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨by omega, hnhi.trans hNX⟩
        obtain ⟨hoff, hlo, hhi, hmU, hnU⟩ := hsupp m hmX n hnX hne
        exact hvalid (typeII_offDiagonal_box_bounds hR hm hn hmU hnU hlo hhi hoff)
      rw [hzero, norm_zero]
      exact hB
  · have hX0 : X = 0 := by omega
    have hempty : Finset.Icc 1 X = ∅ := by
      ext n
      simp only [hX0, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty, norm_zero]
    exact mul_nonneg hB (sq_nonneg _)

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open Filter Finset
open scoped BigOperators Classical


def offDiagonalLong (κ R : ℝ) (x X : ℕ) (H : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
    if ¬ thinRatio R m n then
      roughVaughanLongIntegrand (vaughanCut x) x X (roughCut κ x) H m n
    else 0


theorem roughVaughanLong_eq_thinLong_add_offDiagonalLong
    (κ R : ℝ) (x X : ℕ) (H : ℕ → ℂ) :
    roughVaughanLong (vaughanCut x) x X (roughCut κ x) H =
      thinLong κ R x X H + offDiagonalLong κ R x X H := by
  classical
  rw [roughVaughanLong_eq_sum_integrand]
  unfold thinLong offDiagonalLong
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro n _
  by_cases h : thinRatio R m n <;> simp [h]


theorem norm_roughVaughanLong_le_thin_add_offDiagonal
    (κ R : ℝ) (x X : ℕ) (H : ℕ → ℂ) :
    ‖roughVaughanLong (vaughanCut x) x X (roughCut κ x) H‖ ≤
      ‖thinLong κ R x X H‖ + ‖offDiagonalLong κ R x X H‖ := by
  rw [roughVaughanLong_eq_thinLong_add_offDiagonalLong]
  exact norm_add_le _ _


def roughVaughanOffDiagonalBox (κ R : ℝ) (x X M N : ℕ) (H : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Ioc (M / 2) M, ∑ n ∈ Finset.Ioc (N / 2) N,
    if ¬ thinRatio R m n then
      roughVaughanLongIntegrand (vaughanCut x) x X (roughCut κ x) H m n
    else 0


theorem norm_offDiagonalLong_le_dyadic_boxes
    (κ R : ℝ) (x X : ℕ) (H : ℕ → ℂ) (hR : 1 ≤ R) (hX : X ≤ 2 * x)
    {B : ℝ} (hB : 0 ≤ B)
    (hbox : ∀ M ∈ Finset.Icc 1 X, ∀ N ∈ Finset.Icc 1 X,
      typeIIOffDiagonalBox (vaughanCut x) x R M N →
        ‖roughVaughanOffDiagonalBox κ R x X M N H‖ ≤ B) :
    ‖offDiagonalLong κ R x X H‖ ≤
      B * (1 + Real.log (X : ℝ) / Real.log 2) ^ 2 := by
  classical
  let U := vaughanCut x
  let f : ℕ → ℕ → ℂ := fun m n =>
    if ¬ thinRatio R m n then
      roughVaughanLongIntegrand U x X (roughCut κ x) H m n
    else 0
  apply norm_sum_Icc_pair_offDiagonal_boxes f hR hB
  · intro m hm n hn hne
    have hoff : (m : ℝ) / (n : ℝ) < 1 / R ∨
        R < (m : ℝ) / (n : ℝ) := by
      by_contra hnot
      push_neg at hnot
      have hthin : thinRatio R m n := by
        constructor
        · simpa only [one_div] using hnot.1
        · exact hnot.2
      exact hne (by simp [f, hthin])
    have hint : roughVaughanLongIntegrand U x X (roughCut κ x) H m n ≠ 0 := by
      have hnthin : ¬ thinRatio R m n := by
        intro hthin
        exact hne (by simp [f, hthin])
      change (if ¬ thinRatio R m n then
        roughVaughanLongIntegrand U x X (roughCut κ x) H m n else 0) ≠ 0 at hne
      rw [if_pos hnthin] at hne
      exact hne
    have hcut : U < m ∧ U < n ∧ x < m * n ∧ m * n ≤ X := by
      by_contra hcut
      exact hint (by simp [roughVaughanLongIntegrand, hcut])
    exact ⟨hoff, by exact_mod_cast hcut.2.2.1,
      by exact_mod_cast (hcut.2.2.2.trans hX), hcut.1, hcut.2.1⟩
  · intro M hM N hN hvalid
    exact hbox M hM N hN hvalid


theorem eventually_norm_roughVaughanLong_le
    {κ σ C ε : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hσ : 0 ≤ σ) (hσ₂ : σ + 2 * κ < 1)
    (hC : 0 ≤ C) (hε : 0 < ε)
    (hfar : ∀ᶠ x : ℕ in atTop, ∀ X ∈ Finset.Icc x (2 * x),
      ∀ H : ℕ → ℂ, (∀ q ∈ Finset.Ioc x X, ‖H q‖ ≤ C) →
        ‖offDiagonalLong κ (Real.exp ((Real.log (x : ℝ)) ^ σ)) x X H‖ ≤
          (ε / 2) * (x : ℝ)) :
    ∀ᶠ x : ℕ in atTop, ∀ X ∈ Finset.Icc x (2 * x),
      ∀ H : ℕ → ℂ, (∀ q ∈ Finset.Ioc x X, ‖H q‖ ≤ C) →
        ‖roughVaughanLong (vaughanCut x) x X (roughCut κ x) H‖ ≤
          ε * (x : ℝ) := by
  filter_upwards [eventually_norm_thinLong_le hκ hκ₁ hσ hσ₂ hC
    (half_pos hε), hfar] with x hthin hfarx
  intro X hX H hH
  calc
    ‖roughVaughanLong (vaughanCut x) x X (roughCut κ x) H‖
        ≤ ‖thinLong κ (Real.exp ((Real.log (x : ℝ)) ^ σ)) x X H‖ +
          ‖offDiagonalLong κ (Real.exp ((Real.log (x : ℝ)) ^ σ)) x X H‖ :=
      norm_roughVaughanLong_le_thin_add_offDiagonal _ _ _ _ _
    _ ≤ (ε / 2) * (x : ℝ) + (ε / 2) * (x : ℝ) :=
      by linarith only [hthin X hX H hH, hfarx X hX H hH]
    _ = ε * (x : ℝ) := by ring

end

end SmoothPred

end


section
namespace SmoothPred
open Finset ArithmeticFunction
open scoped Classical

noncomputable def rectTerm (κ : ℝ) (x : ℕ) (H : ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  if vaughanCut x < p.1 ∧ vaughanCut x < p.2 then
    (((moebius p.1 : ℤ) : ℂ) * rough (roughCut κ x) p.1) *
      ((vaughanTail (vaughanCut x) p.2 : ℂ) * rough (roughCut κ x) p.2 * H (p.1 * p.2))
  else 0

theorem norm_far_rect {κ R B : ℝ} {x X M N Q : ℕ} [NeZero Q]
    (H : ℕ → ℂ) (hx : 72 ≤ x) (hX : x < X) (hX' : X ≤ 2*x)
    (hm : M ≤ X) (hn : N ≤ X) (hmn : M*N ≤ 8*x)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hq : 2*X < Q)
    (hQ : (⌈(x : ℝ) ^ 2⌉ : ℝ) * Real.log (8 * x) < (Q : ℝ))
    (hr : ∀ a b : ℕ → ℂ, (∀ m, ‖a m‖ = 1) → (∀ n, ‖b n‖ = 1) →
      ‖∑ p ∈ (Ioc (M/2) M ×ˢ Ioc (N/2) N), a p.1 * b p.2 * rectTerm κ x H p‖ ≤ B) :
    ‖roughVaughanOffDiagonalBox κ R x X M N H‖ ≤
      2 * ((2 + Real.log Q) * ((2 + Real.log Q) * B)) := by
  let S := Ioc (M/2) M ×ˢ Ioc (N/2) N
  have hs : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ M ∧ 0 < p.2 ∧ p.2 ≤ N := by
    intro p hp
    simp only [S, mem_product, mem_Ioc] at hp
    omega
  have hb : 0 ≤ 2 + Real.log Q :=
    (add_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (NeZero.pos Q : 1 ≤ Q))))
  unfold roughVaughanOffDiagonalBox
  rw [← sum_product']
  apply norm_far_cut hq S (fun p => roughVaughanLongIntegrand (vaughanCut x) x X (roughCut κ x) H p.1 p.2) hR (fun p hp =>
    ⟨(hs p hp).2.1.trans hm, (hs p hp).2.2.1, (hs p hp).2.2.2.trans hn⟩) (mul_nonneg hb hB)
  intro a b ha hb'
  let F := fun p : ℕ × ℕ => a p.1 * b p.2 * rectTerm κ x H p
  have he : ∀ p : ℕ × ℕ, a p.1 * b p.2 *
      roughVaughanLongIntegrand (vaughanCut x) x X (roughCut κ x) H p.1 p.2 =
      if x+1 ≤ p.1*p.2 ∧ p.1*p.2 ≤ X then F p else 0 := by
    intro p
    unfold F rectTerm roughVaughanLongIntegrand
    split_ifs <;> grind
  simp_rw [he]
  apply norm_box_cut (C := 8) (x := (x : ℝ)) (by norm_num)
    (by norm_num; exact_mod_cast hx) (by omega) hX
    (by exact_mod_cast (show X ≤ 8*x by omega)) hQ S F _ hB
  · intro c d hc hd
    have h := hr (fun m => c m * a m) (fun n => d n * b n)
      (fun m => by rw [norm_mul, hc, ha, one_mul])
      (fun n => by rw [norm_mul, hd, hb', one_mul])
    convert h using 2
    apply sum_congr rfl
    intro p _
    unfold F
    ring
  · intro p hp
    obtain ⟨hp1,hp2,hp3,hp4⟩ := hs p hp
    exact ⟨hp1,hp3,by exact_mod_cast (Nat.mul_le_mul hp2 hp4).trans hmn⟩

end SmoothPred

end


section
namespace SmoothPred
open Finset

theorem far_modulus {x X : ℕ} (hx : 72 ≤ x) (hX : X ≤ 2*x) :
    2*X < x^4 ∧ (⌈(x : ℝ) ^ 2⌉ : ℝ) * Real.log (8 * x) < ((x^4 : ℕ) : ℝ) := by
  have hx' : (72 : ℝ) ≤ x := by exact_mod_cast hx
  have h : (8 : ℝ) * x < (x : ℝ)^2 := by nlinarith
  have hs : (8 : ℕ)*x < x^2 := by exact_mod_cast h
  constructor
  · have h2 : x^2 ≤ x^4 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  · have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8*x by linarith)
    have hc : (⌈(x : ℝ)^2⌉ : ℝ) = (x : ℝ)^2 := by
      rw [← Nat.cast_pow, Int.ceil_natCast, Int.cast_natCast]
    rw [hc, Nat.cast_pow]
    calc
      _ < (x : ℝ)^2 * (x : ℝ)^2 := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = _ := by ring

theorem far_rect_scale {κ R B : ℝ} {x X M N : ℕ}
    (H : ℕ → ℂ) (hx : 72 ≤ x) (hX : x < X) (hX' : X ≤ 2*x)
    (hm : M ≤ X) (hn : N ≤ X) (hmn : M*N ≤ 8*x)
    (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hr : ∀ a b : ℕ → ℂ, (∀ m, ‖a m‖ = 1) → (∀ n, ‖b n‖ = 1) →
      ‖∑ p ∈ (Ioc (M/2) M ×ˢ Ioc (N/2) N), a p.1 * b p.2 * rectTerm κ x H p‖ ≤ B) :
    ‖roughVaughanOffDiagonalBox κ R x X M N H‖ ≤
      2 * (2 + 4 * Real.log x)^2 * B := by
  obtain ⟨hq,hQ⟩ := far_modulus hx hX'
  letI : NeZero (x^4) := ⟨by omega⟩
  refine (norm_far_rect H hx hX hX' hm hn hmn hR hB hq hQ hr).trans_eq ?_
  rw [Nat.cast_pow, Real.log_pow]
  norm_num
  <;> ring

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open scoped BigOperators Classical


structure PrimeBands (B : ℕ → Finset ℕ) : Prop where
  prime : ∀ i p, p ∈ B i → p.Prime
  index_eq : ∀ {i j p}, p ∈ B i → p ∈ B j → i = j

def bandDivisors (B : ℕ → Finset ℕ) (n i : ℕ) : Finset ℕ :=
  (B i).filter (fun p => p ∣ n)

def hitBands (B : ℕ → Finset ℕ) (I : Finset ℕ) (n : ℕ) : Finset ℕ :=
  I.filter (fun i => (bandDivisors B n i).Nonempty)


def InitialHits (B : ℕ → Finset ℕ) (I T : Finset ℕ) (n : ℕ) : Prop :=
  T ⊆ hitBands B I n ∧
    ∀ i ∈ T, ∀ j ∈ hitBands B I n, j < i → j ∈ T

def NoBandSquares (B : ℕ → Finset ℕ) (I : Finset ℕ) (n : ℕ) : Prop :=
  ∀ i ∈ I, ∀ p ∈ B i, ¬ p ^ 2 ∣ n

abbrev BandChoice (B : ℕ → Finset ℕ) (T : Finset ℕ) :=
  ∀ i : ↥T, ↥(B i)

abbrev MarkingChoice (B : ℕ → Finset ℕ) (T : Finset ℕ) (n : ℕ) :=
  ∀ i : ↥T, ↥(bandDivisors B n i)

def markedProduct (T : Finset ℕ) (f : ↥T → ℕ) : ℕ :=
  ∏ i, f i

def markingProducts (B : ℕ → Finset ℕ) (T : Finset ℕ) : Finset ℕ :=
  Finset.univ.image (fun f : BandChoice B T => markedProduct T (fun i => f i))

def markingWeight (B : ℕ → Finset ℕ) (I T : Finset ℕ) (h : ℕ) : ℝ :=
  if ∀ j ∈ I \ T, (∃ i ∈ T, j < i) → bandDivisors B h j = ∅ then
    ∏ i : ↥T, (1 + ((bandDivisors B h i).card : ℝ))⁻¹
  else 0

def markedBandMass (B : ℕ → Finset ℕ) (I T : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ a ∈ (markingProducts B T).filter (fun a => a ∣ n), markingWeight B I T (n / a)

def markingMass (B : ℕ → Finset ℕ) (I : Finset ℕ) (K n : ℕ) : ℝ :=
  ∑ T ∈ I.powersetCard K, markedBandMass B I T n

def markedCentered (B : ℕ → Finset ℕ) (I : Finset ℕ) (K Y : ℕ) (η : ℝ) (n : ℕ) : ℝ :=
  ∑ T ∈ I.powersetCard K,
    ∑ a ∈ (markingProducts B T).filter (fun a => a ∣ n),
      markingWeight B I T (n / a) * (F Y η (n / a) - CI Y η)

private theorem prime_dvd_prod_iff {α : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset α) (f : α → ℕ) : p ∣ (∏ i ∈ s, f i) ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s ha ih => simp [Finset.prod_insert ha, hp.dvd_mul, ih]

private theorem prime_dvd_markedProduct {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {T : Finset ℕ} {f : ↥T → ℕ} (hf : ∀ i : ↥T, f i ∈ B i) {p : ℕ} (hp : p.Prime) :
    p ∣ markedProduct T f ↔ ∃ i : ↥T, p = f i := by
  unfold markedProduct
  rw [prime_dvd_prod_iff hp Finset.univ f]
  constructor
  · rintro ⟨i, -, hi⟩
    exact ⟨i, (Nat.prime_dvd_prime_iff_eq hp (hB.prime _ _ (hf i))).mp hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, Finset.mem_univ _, dvd_rfl⟩

theorem markedProduct_dvd {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {T : Finset ℕ} {n : ℕ} (hn : n ≠ 0) (f : MarkingChoice B T n) :
    markedProduct T (fun i => f i) ∣ n := by
  let p : ↥T → ℕ := fun i => f i
  have hp (i : ↥T) := Finset.mem_filter.mp (f i).property
  have hinj : Function.Injective p := by
    intro i j hij
    change (f i : ℕ) = (f j : ℕ) at hij
    have hmem : (f i : ℕ) ∈ B (j : ℕ) := by
      rw [hij]
      exact (hp j).1
    exact Subtype.ext (hB.index_eq (hp i).1 hmem)
  have hsub : Finset.univ.image p ⊆ n.primeFactors := by
    intro q hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
    exact Nat.mem_primeFactors.mpr ⟨hB.prime _ _ (hp i).1, (hp i).2, hn⟩
  have hdiv := (Finset.prod_dvd_prod_of_subset (Finset.univ.image p) n.primeFactors id hsub).trans
    (Nat.prod_primeFactors_dvd n)
  rw [Finset.prod_image hinj.injOn] at hdiv
  exact hdiv

theorem markedProduct_pos {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {T : Finset ℕ} (f : BandChoice B T) : 0 < markedProduct T (fun i => f i) := by
  exact Finset.prod_pos fun i _ => (hB.prime _ _ (f i).property).pos

theorem mark_mul_cofactor {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {T : Finset ℕ} {n : ℕ} (hn : n ≠ 0) (f : MarkingChoice B T n) :
    let a := markedProduct T (fun i => f i)
    a * (n / a) = n := by
  simpa only [Nat.mul_comm] using Nat.div_mul_cancel (markedProduct_dvd hB hn f)

private theorem markedChoice_injective {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {T : Finset ℕ} {n : ℕ} :
    Function.Injective (fun f : MarkingChoice B T n => markedProduct T (fun i => f i)) := by
  intro f g hfg
  change markedProduct T (fun j => (f j : ℕ)) = markedProduct T (fun j => (g j : ℕ)) at hfg
  funext i
  apply Subtype.ext
  have hf := (Finset.mem_filter.mp (f i).property).1
  have hd : (f i : ℕ) ∣ markedProduct T (fun j => g j) := by
    rw [← hfg]
    exact Finset.dvd_prod_of_mem (fun j : ↥T => (f j : ℕ)) (Finset.mem_univ i)
  obtain ⟨j, hj⟩ := (prime_dvd_markedProduct hB (f := fun j : ↥T => (g j : ℕ))
    (fun j : ↥T => (Finset.mem_filter.mp (g j).property).1) (hB.prime _ _ hf)).mp hd
  have hij : i = j :=
    Subtype.ext (hB.index_eq hf (hj.symm ▸ (Finset.mem_filter.mp (g j).property).1))
  exact hij.symm ▸ hj


theorem sum_markingChoices_eq {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    (T : Finset ℕ) {n : ℕ} (hn : n ≠ 0) (w : ℕ → ℝ) :
    (∑ f : MarkingChoice B T n, w (n / markedProduct T (fun i => f i))) =
      ∑ a ∈ (markingProducts B T).filter (fun a => a ∣ n), w (n / a) := by
  refine Finset.sum_bij (fun f _ => markedProduct T (fun i => f i)) ?_ ?_ ?_ ?_
  · intro f _
    refine Finset.mem_filter.mpr ⟨?_, markedProduct_dvd hB hn f⟩
    exact Finset.mem_image.mpr
      ⟨fun i => ⟨f i, (Finset.mem_filter.mp (f i).property).1⟩, Finset.mem_univ _, rfl⟩
  · intro f _ g _ hfg
    exact markedChoice_injective hB hfg
  · intro a ha
    obtain ⟨ha, hdiv⟩ := Finset.mem_filter.mp ha
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp ha
    let f : MarkingChoice B T n := fun i => ⟨g i, Finset.mem_filter.mpr
      ⟨(g i).property, (Finset.dvd_prod_of_mem (fun j => (g j : ℕ))
        (Finset.mem_univ i)).trans hdiv⟩⟩
    exact ⟨f, Finset.mem_univ f, rfl⟩
  · intro f _
    rfl

private theorem bandDivisors_mul_selected {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {T : Finset ℕ} (f : BandChoice B T) (i : ↥T) (h : ℕ) :
    bandDivisors B (markedProduct T (fun j => f j) * h) i =
      insert (f i : ℕ) (bandDivisors B h i) := by
  ext p
  simp only [bandDivisors, Finset.mem_filter, Finset.mem_insert]
  constructor
  · intro ⟨hp, hd⟩
    rcases (hB.prime _ _ hp).dvd_mul.mp hd with ha | hh
    · obtain ⟨j, hj⟩ :=
        (prime_dvd_markedProduct hB (f := fun j : ↥T => (f j : ℕ)) (fun j : ↥T => (f j).property) (hB.prime _ _ hp)).mp ha
      have hij : i = j := Subtype.ext (hB.index_eq hp (hj.symm ▸ (f j).property))
      exact Or.inl (hij.symm ▸ hj)
    · exact Or.inr ⟨hp, hh⟩
  · rintro (rfl | ⟨hp, hh⟩)
    · exact ⟨(f i).property, dvd_mul_of_dvd_left
        (Finset.dvd_prod_of_mem (fun j => (f j : ℕ)) (Finset.mem_univ i)) h⟩
    · exact ⟨hp, dvd_mul_of_dvd_right hh _⟩

private theorem bandDivisors_mul_unselected {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {T : Finset ℕ} (f : BandChoice B T) {i : ℕ} (hi : i ∉ T) (h : ℕ) :
    bandDivisors B (markedProduct T (fun j => f j) * h) i = bandDivisors B h i := by
  ext p
  simp only [bandDivisors, Finset.mem_filter]
  constructor
  · intro ⟨hp, hd⟩
    rcases (hB.prime _ _ hp).dvd_mul.mp hd with ha | hh
    · obtain ⟨j, hj⟩ :=
        (prime_dvd_markedProduct hB (f := fun j : ↥T => (f j : ℕ)) (fun j : ↥T => (f j).property) (hB.prime _ _ hp)).mp ha
      have hij : i = (j : ℕ) := hB.index_eq hp (hj.symm ▸ (f j).property)
      exact (hi (hij.symm ▸ j.property)).elim
    · exact ⟨hp, hh⟩
  · intro ⟨hp, hh⟩
    exact ⟨hp, dvd_mul_of_dvd_right hh _⟩

private def forgetMarkingChoice {B : ℕ → Finset ℕ} {T : Finset ℕ} {n : ℕ}
    (f : MarkingChoice B T n) : BandChoice B T :=
  fun i => ⟨f i, (Finset.mem_filter.mp (f i).property).1⟩

private theorem markingChoice_divisors {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {T : Finset ℕ} {n : ℕ} (hn : n ≠ 0) (f : MarkingChoice B T n) (i : ↥T) :
    let a := markedProduct T (fun j => f j)
    bandDivisors B n i = insert (f i : ℕ) (bandDivisors B (n / a) i) := by
  have h := bandDivisors_mul_selected hB (forgetMarkingChoice f) i
    (n / markedProduct T (fun j => f j))
  change bandDivisors B (markedProduct T (fun j => f j) *
    (n / markedProduct T (fun j => f j))) i = _ at h
  rw [mark_mul_cofactor hB hn f] at h
  exact h

private theorem markingChoice_early {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {T : Finset ℕ} {n : ℕ} (hn : n ≠ 0) (f : MarkingChoice B T n) {j : ℕ} (hj : j ∉ T) :
    bandDivisors B n j = bandDivisors B (n / markedProduct T (fun i => f i)) j := by
  have h := bandDivisors_mul_unselected hB (forgetMarkingChoice f) hj
    (n / markedProduct T (fun i => f i))
  change bandDivisors B (markedProduct T (fun i => f i) *
    (n / markedProduct T (fun i => f i))) j = _ at h
  rw [mark_mul_cofactor hB hn f] at h
  exact h

private theorem initialHits_iff_cofactor {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {I T : Finset ℕ} {n : ℕ} (hn : n ≠ 0) (hT : T ⊆ I) (f : MarkingChoice B T n) :
    InitialHits B I T n ↔
      ∀ j ∈ I \ T, (∃ i ∈ T, j < i) →
        bandDivisors B (n / markedProduct T (fun i => f i)) j = ∅ := by
  constructor
  · intro hinit j hj hjlt
    have hj' := Finset.mem_sdiff.mp hj
    rw [← markingChoice_early hB hn f hj'.2]
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro hhit
    obtain ⟨i, hi, hji⟩ := hjlt
    exact hj'.2 (hinit.2 i hi j (Finset.mem_filter.mpr ⟨hj'.1, hhit⟩) hji)
  · intro hgate
    refine ⟨?_, ?_⟩
    · intro i hi
      exact Finset.mem_filter.mpr ⟨hT hi, ⟨f ⟨i, hi⟩, (f ⟨i, hi⟩).property⟩⟩
    · intro i hi j hj hji
      by_contra hjT
      have hj' := Finset.mem_filter.mp hj
      have hzero := hgate j (Finset.mem_sdiff.mpr ⟨hj'.1, hjT⟩) ⟨i, hi, hji⟩
      rw [← markingChoice_early hB hn f hjT] at hzero
      exact (Finset.not_nonempty_iff_eq_empty.mpr hzero) hj'.2

private theorem initialHits_unique {B : ℕ → Finset ℕ} {I T U : Finset ℕ} {n : ℕ}
    (hT : InitialHits B I T n) (hU : InitialHits B I U n) (hcard : T.card = U.card) :
    T = U := by
  apply Finset.eq_of_subset_of_card_le _ hcard.ge
  intro i hi
  by_contra hiU
  have hnot : ¬ U ⊆ T := fun hsub =>
    hiU (Finset.eq_of_subset_of_card_le hsub hcard.le ▸ hi)
  obtain ⟨j, hjU, hjT⟩ := Finset.not_subset.mp hnot
  rcases lt_trichotomy j i with hji | hji | hij
  · exact hjT (hT.2 i hi j (hU.1 hjU) hji)
  · exact hiU (hji ▸ hjU)
  · exact hiU (hU.2 j hjU i (hT.1 hi) hij)

theorem exists_initialHits {B : ℕ → Finset ℕ} {I : Finset ℕ} {n K : ℕ}
    (hK : K ≤ (hitBands B I n).card) :
    ∃ T ∈ I.powersetCard K, InitialHits B I T n := by
  let S := hitBands B I n
  let e : Fin S.card ≃o ↥S := S.orderIsoOfFin rfl
  let d : Fin K ↪o ℕ := S.orderEmbOfCardLe hK
  let T : Finset ℕ := Finset.univ.map d.toEmbedding
  have hcard : T.card = K := by simp [T]
  have hT : T ⊆ S := by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.orderEmbOfCardLe_mem S hK k
  refine ⟨T, Finset.mem_powersetCard.mpr ⟨hT.trans (Finset.filter_subset _ _), hcard⟩, hT, ?_⟩
  intro i hi j hj hji
  obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hi
  let r : Fin S.card := e.symm ⟨j, hj⟩
  have hr : e r = ⟨j, hj⟩ := e.apply_symm_apply _
  have hlt : r < (⟨k.val, k.isLt.trans_le hK⟩ : Fin S.card) :=
    e.lt_iff_lt.mp (by
      rw [hr]
      exact hji)
  have hrK : r.val < K := Nat.lt_trans hlt k.isLt
  exact Finset.mem_map.mpr ⟨⟨r.val, hrK⟩, Finset.mem_univ _, congrArg Subtype.val hr⟩

theorem markingWeight_nonneg (B : ℕ → Finset ℕ) (I T : Finset ℕ) (h : ℕ) :
    0 ≤ markingWeight B I T h := by
  unfold markingWeight
  split
  · exact Finset.prod_nonneg fun i _ => inv_nonneg.mpr (by positivity)
  · exact le_rfl

theorem markedBandMass_eq_zero {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {I T : Finset ℕ} {n : ℕ} (hn : n ≠ 0) (hT : T ⊆ I)
    (hinit : ¬ InitialHits B I T n) :
    markedBandMass B I T n = 0 := by
  rw [markedBandMass, ← sum_markingChoices_eq hB T hn]
  apply Finset.sum_eq_zero
  intro f _
  exact ite_eq_right (fun hgate => hinit ((initialHits_iff_cofactor hB hn hT f).mpr hgate))

private def choiceCount (B : ℕ → Finset ℕ) (T : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ i : ↥T, ((bandDivisors B n i).card : ℝ)

private theorem sum_choiceCount_const (B : ℕ → Finset ℕ) (T : Finset ℕ) (n : ℕ) (c : ℝ) :
    (∑ _ : MarkingChoice B T n, c) = choiceCount B T n * c := by
  simp [choiceCount, nsmul_eq_mul, Nat.cast_prod]

theorem markedBandMass_nonneg (B : ℕ → Finset ℕ) (I T : Finset ℕ) (n : ℕ) :
    0 ≤ markedBandMass B I T n :=
  Finset.sum_nonneg fun a _ => markingWeight_nonneg B I T (n / a)

theorem markedBandMass_le_one {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    (I T : Finset ℕ) {n : ℕ} (hn : n ≠ 0) : markedBandMass B I T n ≤ 1 := by
  rw [markedBandMass, ← sum_markingChoices_eq hB T hn]
  calc
    _ ≤ ∑ _ : MarkingChoice B T n, (choiceCount B T n)⁻¹ := by
      apply Finset.sum_le_sum
      intro f _
      unfold markingWeight
      split
      · rw [choiceCount, ← Finset.prod_inv_distrib]
        apply Finset.prod_le_prod₀
        · intro i _
          exact inv_nonneg.mpr (by positivity)
        · intro i _
          apply inv_anti₀
          · have hcount : 0 < (bandDivisors B n (i : ℕ)).card :=
              Finset.card_pos.mpr ⟨(f i).val, (f i).property⟩
            exact_mod_cast hcount
          · have hcard := Finset.card_insert_le (f i : ℕ)
                (bandDivisors B (n / markedProduct T (fun j => f j)) i)
            rw [← markingChoice_divisors hB hn f i, Nat.add_comm] at hcard
            exact_mod_cast hcard
      · exact inv_nonneg.mpr (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _)
    _ ≤ 1 := by
      rw [sum_choiceCount_const]
      by_cases hz : choiceCount B T n = 0
      · simp [hz]
      · rw [mul_inv_cancel₀ hz]

theorem markedBandMass_eq_one {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {I T : Finset ℕ} {n : ℕ} (hn : n ≠ 0) (hinit : InitialHits B I T n)
    (hsq : NoBandSquares B I n) :
    markedBandMass B I T n = 1 := by
  have hT : T ⊆ I := hinit.1.trans (Finset.filter_subset _ _)
  have hpos : 0 < choiceCount B T n := by
    apply Finset.prod_pos
    intro i _
    exact_mod_cast Finset.card_pos.mpr (Finset.mem_filter.mp (hinit.1 i.property)).2
  rw [markedBandMass, ← sum_markingChoices_eq hB T hn]
  calc
    _ = ∑ _ : MarkingChoice B T n, (choiceCount B T n)⁻¹ := by
      apply Finset.sum_congr rfl
      intro f _
      rw [markingWeight, ite_eq_left ((initialHits_iff_cofactor hB hn hT f).mp hinit),
        choiceCount, ← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have hno : (f i : ℕ) ∉ bandDivisors B (n / markedProduct T (fun j => f j)) i := by
        intro hmem
        have hd : (f i : ℕ) ∣ markedProduct T (fun j => f j) :=
          Finset.dvd_prod_of_mem (fun j => (f j : ℕ)) (Finset.mem_univ i)
        have hh := (Finset.mem_filter.mp hmem).2
        have hsqDvd := Nat.mul_dvd_mul hd hh
        rw [mark_mul_cofactor hB hn f, ← pow_two] at hsqDvd
        exact hsq i (hT i.property) _ (Finset.mem_filter.mp (f i).property).1 hsqDvd
      have hcard := Finset.card_insert_of_notMem hno
      rw [← markingChoice_divisors hB hn f i, Nat.add_comm] at hcard
      congr 1
      exact_mod_cast hcard.symm
    _ = 1 := by rw [sum_choiceCount_const, mul_inv_cancel₀ hpos.ne']

theorem markingMass_nonneg (B : ℕ → Finset ℕ) (I : Finset ℕ) (K n : ℕ) :
    0 ≤ markingMass B I K n :=
  Finset.sum_nonneg fun T _ => markedBandMass_nonneg B I T n

private theorem markingMass_eq_band {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {I T : Finset ℕ} {K n : ℕ} (hn : n ≠ 0) (hT : T ∈ I.powersetCard K)
    (hinit : InitialHits B I T n) : markingMass B I K n = markedBandMass B I T n := by
  apply Finset.sum_eq_single_of_mem T hT
  intro U hU hne
  apply markedBandMass_eq_zero hB hn (Finset.mem_powersetCard.mp hU).1
  intro hinitU
  exact hne (initialHits_unique hinitU hinit
    ((Finset.mem_powersetCard.mp hU).2.trans (Finset.mem_powersetCard.mp hT).2.symm))

theorem markingMass_le_one {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    (I : Finset ℕ) (K : ℕ) {n : ℕ} (hn : n ≠ 0) : markingMass B I K n ≤ 1 := by
  by_cases hK : K ≤ (hitBands B I n).card
  · obtain ⟨T, hT, hinit⟩ := exists_initialHits hK
    rw [markingMass_eq_band hB hn hT hinit]
    exact markedBandMass_le_one hB I T hn
  · have hzero : markingMass B I K n = 0 := by
      apply Finset.sum_eq_zero
      intro T hT
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
      apply markedBandMass_eq_zero hB hn hsub
      intro hinit
      exact hK (hcard ▸ Finset.card_le_card hinit.1)
    rw [hzero]
    norm_num

theorem markingMass_eq_one {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {I : Finset ℕ} {K n : ℕ} (hn : n ≠ 0) (hK : K ≤ (hitBands B I n).card)
    (hsq : NoBandSquares B I n) : markingMass B I K n = 1 := by
  obtain ⟨T, hT, hinit⟩ := exists_initialHits hK
  rw [markingMass_eq_band hB hn hT hinit, markedBandMass_eq_one hB hn hinit hsq]

theorem F_mul_eq_of_prime_dvd_square_le {Y a h : ℕ} (η : ℝ)
    (ha : ∀ q : ℕ, q.Prime → q ∣ a → q ^ 2 ≤ Y) :
    F Y η (a * h) = F Y η h := by
  suffices heq : (interior Y η).filter (fun q => q ∣ a * h) =
      (interior Y η).filter (fun q => q ∣ h) by
    simp only [F, heq]
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter]
  constructor
  · intro ⟨hq, hd⟩
    have hqi := Finset.mem_filter.mp hq
    have hp := (Nat.mem_primesLE.mp hqi.1).2
    rcases hp.dvd_mul.mp hd with hqa | hqh
    · exact (not_lt_of_ge (ha q hp hqa) hqi.2.1).elim
    · exact ⟨hq, hqh⟩
  · intro ⟨hq, hqh⟩
    exact ⟨hq, dvd_mul_of_dvd_right hqh a⟩

theorem F_markedProduct_mul {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {I T : Finset ℕ} {Y a h : ℕ} (η : ℝ) (hT : T ⊆ I)
    (hsmall : ∀ i ∈ I, ∀ q ∈ B i, q ^ 2 ≤ Y) (ha : a ∈ markingProducts B T) :
    F Y η (a * h) = F Y η h := by
  obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp ha
  apply F_mul_eq_of_prime_dvd_square_le η
  intro q hp hq
  obtain ⟨i, rfl⟩ := (prime_dvd_markedProduct hB (f := fun i : ↥T => (f i : ℕ)) (fun i : ↥T => (f i).property) hp).mp hq
  exact hsmall i (hT i.property) _ (f i).property


theorem markedCentered_eq_mass_mul {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {I : Finset ℕ} (K Y : ℕ) (η : ℝ) (n : ℕ)
    (hsmall : ∀ i ∈ I, ∀ q ∈ B i, q ^ 2 ≤ Y) :
    markedCentered B I K Y η n = markingMass B I K n * (F Y η n - CI Y η) := by
  unfold markedCentered markingMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro T hT
  rw [markedBandMass, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨hprod, hdiv⟩ := Finset.mem_filter.mp ha
  have h := F_markedProduct_mul hB η (Finset.mem_powersetCard.mp hT).1 hsmall
    (h := n / a) hprod
  rw [Nat.mul_comm a (n / a), Nat.div_mul_cancel hdiv] at h
  rw [h]

theorem markedCentered_error_le {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {I : Finset ℕ} (K Y : ℕ) (η : ℝ) {n : ℕ} (hn : n ≠ 0)
    (hsmall : ∀ i ∈ I, ∀ q ∈ B i, q ^ 2 ≤ Y) :
    |(F Y η n - CI Y η) - markedCentered B I K Y η n| ≤
      if K ≤ (hitBands B I n).card ∧ NoBandSquares B I n then 0 else |F Y η n - CI Y η| := by
  rw [markedCentered_eq_mass_mul hB K Y η n hsmall]
  split
  · next h =>
      rw [markingMass_eq_one hB hn h.1 h.2, one_mul, sub_self, abs_zero]
  · have h₀ := markingMass_nonneg B I K n
    have h₁ := markingMass_le_one hB I K hn
    rw [← one_sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ h₀)

end

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open Filter
open scoped BigOperators

def canonicalBandScale (w : ℝ) (i : ℕ) : ℝ :=
  (16 : ℝ) ^ i * w

def canonicalBand (w : ℝ) (i : ℕ) : Finset ℕ :=
  (Nat.primesLE ⌊Real.exp (2 * canonicalBandScale w i)⌋₊).filter
    (fun p => Real.exp (canonicalBandScale w i) < (p : ℝ))

theorem mem_canonicalBand {w : ℝ} {i p : ℕ} :
    p ∈ canonicalBand w i ↔
      p.Prime ∧ Real.exp (canonicalBandScale w i) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * canonicalBandScale w i) := by
  simp only [canonicalBand, Finset.mem_filter, Nat.mem_primesLE,
    Nat.le_floor_iff (Real.exp_pos (2 * canonicalBandScale w i)).le]
  tauto

theorem le_canonicalBandScale {w : ℝ} (hw : 0 ≤ w) (i : ℕ) :
    w ≤ canonicalBandScale w i := by
  have h : (1 : ℝ) ≤ (16 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  simpa only [canonicalBandScale, one_mul] using mul_le_mul_of_nonneg_right h hw

theorem canonicalBandScale_gap {w : ℝ} (hw : 0 ≤ w) {i j : ℕ} (hij : i < j) :
    2 * canonicalBandScale w i ≤ canonicalBandScale w j := by
  unfold canonicalBandScale
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hw
  calc
    2 * (16 : ℝ) ^ i ≤ (16 : ℝ) ^ i * 16 := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ = (16 : ℝ) ^ (i + 1) := (pow_succ _ _).symm
    _ ≤ (16 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)

theorem canonicalBand_primeBands {w : ℝ} (hw : 0 < w) : PrimeBands (canonicalBand w) := by
  have hnot {i j p : ℕ} (hij : i < j) (hpi : p ∈ canonicalBand w i) (hpj : p ∈ canonicalBand w j) :
      False := by
    have hgap := Real.exp_le_exp.mpr (canonicalBandScale_gap hw.le hij)
    have hupper := (mem_canonicalBand.mp hpi).2.2
    have hlower := (mem_canonicalBand.mp hpj).2.1
    exact (not_lt_of_ge (hupper.trans hgap)) hlower
  refine ⟨fun i p hp => (mem_canonicalBand.mp hp).1, ?_⟩
  intro i j p hi hj
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (hnot hij hi hj).elim
  · exact hij
  · exact (hnot hij hj hi).elim

private theorem canonicalBand_eq_sdiff (w : ℝ) (i : ℕ) :
    canonicalBand w i = (Nat.primesLE ⌊Real.exp (2 * canonicalBandScale w i)⌋₊) \
      (Nat.primesLE ⌊Real.exp (canonicalBandScale w i)⌋₊) := by
  ext p
  simp only [mem_canonicalBand, Finset.mem_sdiff, Nat.mem_primesLE,
    Nat.le_floor_iff (Real.exp_pos (2 * canonicalBandScale w i)).le,
    Nat.le_floor_iff (Real.exp_pos (canonicalBandScale w i)).le]
  constructor
  · rintro ⟨hp, hl, hu⟩
    exact ⟨⟨hu, hp⟩, fun h => (not_le_of_gt hl) h.1⟩
  · rintro ⟨⟨hu, hp⟩, hbad⟩
    exact ⟨hp, lt_of_not_ge (fun hl => hbad ⟨hl, hp⟩), hu⟩

theorem abs_canonicalBand_reciprocals_sub_log_two_le {w : ℝ} (hw : Real.log 2 ≤ w) (i : ℕ) :
    |(∑ p ∈ canonicalBand w i, (p : ℝ)⁻¹) - Real.log 2| ≤ 4 * Mertens.mertensOneBound / w := by
  let v := canonicalBandScale w i
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw0 : 0 < w := hlog2.trans_le hw
  have hwv : w ≤ v := le_canonicalBandScale hw0.le i
  have hv : 0 < v := hw0.trans_le hwv
  have hL : 2 ≤ Real.exp v := calc
    2 = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    _ ≤ _ := Real.exp_le_exp.mpr (hw.trans hwv)
  have hLH : Real.exp v ≤ Real.exp (2 * v) := Real.exp_le_exp.mpr (by linarith)
  let lo := Nat.primesLE ⌊Real.exp v⌋₊
  let hi := Nat.primesLE ⌊Real.exp (2 * v)⌋₊
  let L := ∑ p ∈ lo, (p : ℝ)⁻¹
  let H := ∑ p ∈ hi, (p : ℝ)⁻¹
  have hsub : lo ⊆ hi := Nat.primesLE_mono (Nat.floor_mono hLH)
  have hsum : (∑ p ∈ canonicalBand w i, (p : ℝ)⁻¹) = H - L := by
    rw [canonicalBand_eq_sdiff]
    exact Finset.sum_sdiff_eq_sub hsub
  have hlo : |L - (Real.log v + Mertens.meisselMertensConstant)| ≤
      (2 * Mertens.mertensOneBound) / v := by
    simpa only [L, lo, Real.log_exp] using Mertens.abs_mertens_two_sub_le hL
  have hhi : |H - (Real.log (2 * v) + Mertens.meisselMertensConstant)| ≤
      (2 * Mertens.mertensOneBound) / (2 * v) := by
    simpa only [H, hi, Real.log_exp] using Mertens.abs_mertens_two_sub_le (hL.trans hLH)
  have hlogMul : Real.log (2 * v) = Real.log 2 + Real.log v := Real.log_mul (by norm_num) hv.ne'
  have hdiff : H - L - Real.log 2 =
      (H - (Real.log (2 * v) + Mertens.meisselMertensConstant)) -
        (L - (Real.log v + Mertens.meisselMertensConstant)) := by
    rw [hlogMul]
    ring
  have hC : 0 ≤ 2 * Mertens.mertensOneBound :=
    mul_nonneg zero_le_two Mertens.mertensOneBound_pos.le
  rw [hsum, hdiff]
  calc
    _ ≤ |H - (Real.log (2 * v) + Mertens.meisselMertensConstant)| +
        |L - (Real.log v + Mertens.meisselMertensConstant)| := abs_sub _ _
    _ ≤ (2 * Mertens.mertensOneBound) / (2 * v) + (2 * Mertens.mertensOneBound) / v :=
      (add_le_add hhi hlo)
    _ ≤ (2 * Mertens.mertensOneBound) / w + (2 * Mertens.mertensOneBound) / w :=
      (add_le_add (div_le_div_of_nonneg_left hC hw0 (by linarith))
        (div_le_div_of_nonneg_left hC hw0 hwv))
    _ = 4 * Mertens.mertensOneBound / w := by ring

theorem eventually_canonicalBand_reciprocals_bounds :
    ∀ᶠ w : ℝ in atTop, ∀ i : ℕ,
      Real.log 2 / 2 ≤ (∑ p ∈ canonicalBand w i, (p : ℝ)⁻¹) ∧
        (∑ p ∈ canonicalBand w i, (p : ℝ)⁻¹) ≤ 2 * Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (max (Real.log 2) (8 * Mertens.mertensOneBound / Real.log 2))] with w hw i
  have hw₁ : Real.log 2 ≤ w := (le_max_left _ _).trans hw
  have hw₂ : 8 * Mertens.mertensOneBound / Real.log 2 ≤ w := (le_max_right _ _).trans hw
  have hw0 : 0 < w := hlog2.trans_le hw₁
  have hsmall : 4 * Mertens.mertensOneBound / w ≤ Real.log 2 / 2 := by
    have h := (div_le_iff₀ hlog2).mp hw₂
    apply (div_le_iff₀ hw0).mpr
    nlinarith only [h]
  have habs := abs_le.mp ((abs_canonicalBand_reciprocals_sub_log_two_le hw₁ i).trans hsmall)
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

theorem eventually_canonicalBand_reciprocals_lower :
    ∀ᶠ w : ℝ in atTop, ∀ i : ℕ, Real.log 2 / 2 ≤ ∑ p ∈ canonicalBand w i, (p : ℝ)⁻¹ :=
  eventually_canonicalBand_reciprocals_bounds.mono fun _ h i => (h i).1

theorem eventually_canonicalBand_reciprocals_upper :
    ∀ᶠ w : ℝ in atTop, ∀ i : ℕ, (∑ p ∈ canonicalBand w i, (p : ℝ)⁻¹) ≤ 2 * Real.log 2 :=
  eventually_canonicalBand_reciprocals_bounds.mono fun _ h i => (h i).2

end

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open scoped BigOperators Classical

def intervalPhaseWeight (a : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) *
    Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I)

def mangoldtIntervalSum (x X Y : ℕ) (η a : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc x X, intervalPhaseWeight a n * ((F Y η (n - 1) - CI Y η : ℝ) : ℂ)

def markedMangoldtIntervalSum (B : ℕ → Finset ℕ) (I : Finset ℕ)
    (K x X Y : ℕ) (η a : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc x X, intervalPhaseWeight a n * (markedCentered B I K Y η (n - 1) : ℂ)

def fewHitsMangoldtMass (B : ℕ → Finset ℕ) (I : Finset ℕ) (K x X : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc x X).filter (fun n => ¬ K ≤ (hitBands B I (n - 1)).card),
    ArithmeticFunction.vonMangoldt n

def bandSquaresMangoldtMass (B : ℕ → Finset ℕ) (I : Finset ℕ) (x X : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc x X).filter (fun n => ¬ NoBandSquares B I (n - 1)),
    ArithmeticFunction.vonMangoldt n

def bandSquareCost (B : ℕ → Finset ℕ) (I : Finset ℕ) (X : ℕ) : ℝ :=
  (X : ℝ) * Real.log X * (∑ i ∈ I, ∑ p ∈ B i, ((p : ℝ) ^ 2)⁻¹)

theorem mangoldtSum_eq_interval (Y : ℕ) (η a : ℝ) :
    mangoldtSum Y η a = mangoldtIntervalSum 2 Y Y η a := by
  have hinterval : Finset.Icc 3 Y = Finset.Ioc 2 Y := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [mangoldtSum, mangoldtIntervalSum, hinterval]
  rfl

theorem abs_centered_le (Y : ℕ) (η : ℝ) {m : ℕ} (hm : 0 < m) (hmY : m ≤ Y) :
    |F Y η m - CI Y η| ≤ 1 + |CI Y η| := by
  have hsub : (interior Y η).filter (fun q => q ∣ m) ⊆ large Y m := by
    intro q hq
    obtain ⟨hI, hdiv⟩ := Finset.mem_filter.mp hq
    obtain ⟨hprimes, hsquare, _⟩ := Finset.mem_filter.mp hI
    have hprime := (Nat.mem_primesLE.mp hprimes).2
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hdiv, hm.ne'⟩, hsquare⟩
  have hF0 : 0 ≤ F Y η m := Nat.cast_nonneg _
  have hF1 : F Y η m ≤ 1 := by
    have hc := (Finset.card_le_card hsub).trans (card_large_le_one hm hmY)
    unfold F
    exact_mod_cast hc
  calc
    |F Y η m - CI Y η| ≤ F Y η m + |CI Y η| := by
      simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg hF0] using
        (abs_add_le (F Y η m) (-CI Y η))
    _ ≤ 1 + |CI Y η| := add_le_add hF1 le_rfl



theorem card_dividing_predecessors_le {x X d : ℕ} (hx : 2 ≤ x) (hd : 0 < d) :
    ((Finset.Ioc x X).filter (fun n => d ∣ n - 1)).card ≤ X / d := by
  let s := (Finset.Ioc x X).filter (fun n => d ∣ n - 1)
  have hc : s.card ≤ (Finset.Icc 1 (X / d)).card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => (n - 1) / d)
    · intro n hn
      obtain ⟨hn, hdiv⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnx, hnX⟩ := Finset.mem_Ioc.mp hn
      have hpos : 0 < n - 1 := by omega
      have hlow := Nat.le_of_dvd hpos hdiv
      apply Finset.mem_Icc.mpr
      constructor
      · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa only [one_mul] using hlow)
      · exact Nat.div_le_div_right (by omega)
    · intro n hn m hm heq
      obtain ⟨hn, hnd⟩ := Finset.mem_filter.mp hn
      obtain ⟨hm, hmd⟩ := Finset.mem_filter.mp hm
      have hnx := (Finset.mem_Ioc.mp hn).1
      have hmx := (Finset.mem_Ioc.mp hm).1
      have hpred : n - 1 = m - 1 := by
        calc
          n - 1 = (n - 1) / d * d := (Nat.div_mul_cancel hnd).symm
          _ = (m - 1) / d * d := congrArg (fun q : ℕ => q * d) heq
          _ = m - 1 := Nat.div_mul_cancel hmd
      omega
  simpa only [s, Nat.card_Icc, Nat.add_sub_cancel] using hc

theorem mangoldt_dividing_predecessors_le {x X d : ℕ} (hx : 2 ≤ x) (hxX : x ≤ X)
    (hd : 0 < d) :
    (∑ n ∈ (Finset.Ioc x X).filter (fun n => d ∣ n - 1),
        ArithmeticFunction.vonMangoldt n) ≤ ((X : ℝ) / (d : ℝ)) * Real.log X := by
  have hX₀ : 1 ≤ X := by omega
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX₀)
  calc
    _ ≤ ∑ n ∈ (Finset.Ioc x X).filter (fun n => d ∣ n - 1), Real.log (X : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hnx, hnX⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hnX))
    _ = (((Finset.Ioc x X).filter (fun n => d ∣ n - 1)).card : ℝ) * Real.log X := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((X : ℝ) / (d : ℝ)) * Real.log X := by
      apply mul_le_mul_of_nonneg_right _ hlog
      exact (by exact_mod_cast (card_dividing_predecessors_le (X := X) hx hd) :
        (((Finset.Ioc x X).filter (fun n => d ∣ n - 1)).card : ℝ) ≤ ((X / d : ℕ) : ℝ)).trans
          Nat.cast_div_le

theorem bandSquaresMangoldtMass_le {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    (I : Finset ℕ) {x X : ℕ} (hx : 2 ≤ x) (hxX : x ≤ X) :
    bandSquaresMangoldtMass B I x X ≤ bandSquareCost B I X := by
  let w (n p : ℕ) : ℝ := if p ^ 2 ∣ n - 1 then ArithmeticFunction.vonMangoldt n else 0
  have hw (n p : ℕ) : 0 ≤ w n p := by
    unfold w
    split
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl
  rw [bandSquaresMangoldtMass, Finset.sum_filter]
  calc
    _ ≤ ∑ n ∈ Finset.Ioc x X, ∑ i ∈ I, ∑ p ∈ B i, w n p := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hsq : NoBandSquares B I (n - 1)
      · rw [ite_eq_right (not_not_intro hsq)]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ => hw n p
      · have hbad := hsq
        unfold NoBandSquares at hbad
        push Not at hbad
        obtain ⟨i, hi, p, hp, hdiv⟩ := hbad
        rw [ite_eq_left hsq, ← show w n p = ArithmeticFunction.vonMangoldt n from ite_eq_left hdiv]
        exact (Finset.single_le_sum (fun q _ => hw n q) hp).trans
          (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun q _ => hw n q) hi)
    _ = ∑ i ∈ I, ∑ p ∈ B i, ∑ n ∈ Finset.Ioc x X, w n p := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ ≤ ∑ i ∈ I, ∑ p ∈ B i, (X : ℝ) * Real.log X * ((p : ℝ) ^ 2)⁻¹ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro p hp
      have hd : 0 < p ^ 2 := pow_pos (hB.prime i p hp).pos _
      unfold w
      rw [← Finset.sum_filter]
      calc
        _ ≤ ((X : ℝ) / ((p ^ 2 : ℕ) : ℝ)) * Real.log X :=
          mangoldt_dividing_predecessors_le hx hxX hd
        _ = _ := by push_cast; rw [div_eq_mul_inv]; ring
    _ = bandSquareCost B I X := by simp only [bandSquareCost, Finset.mul_sum]


theorem norm_mangoldtInterval_sub_marked_le_masses {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    (I : Finset ℕ) (K : ℕ) {x X Y : ℕ} (hx : 2 ≤ x) (hXY : X ≤ Y) (η a : ℝ)
    (hsmall : ∀ i ∈ I, ∀ p ∈ B i, p ^ 2 ≤ Y) :
    ‖mangoldtIntervalSum x X Y η a - markedMangoldtIntervalSum B I K x X Y η a‖ ≤
      (1 + |CI Y η|) * (fewHitsMangoldtMass B I K x X + bandSquaresMangoldtMass B I x X) := by
  let c := 1 + |CI Y η|
  let G (n : ℕ) := F Y η (n - 1) - CI Y η
  let H (n : ℕ) := markedCentered B I K Y η (n - 1)
  let w := intervalPhaseWeight a
  let L := ArithmeticFunction.vonMangoldt
  let s := Finset.Ioc x X
  have hc : 0 ≤ c := by dsimp [c]; positivity
  change ‖(∑ n ∈ s, w n * (G n : ℂ)) - (∑ n ∈ s, w n * (H n : ℂ))‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ s, ‖w n * (G n : ℂ) - w n * (H n : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ s, c *
        ((if ¬ K ≤ (hitBands B I (n - 1)).card then L n else 0) +
         (if ¬ NoBandSquares B I (n - 1) then L n else 0)) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hnx, hnX⟩ := Finset.mem_Ioc.mp hn
      have hn₀ : 0 < n - 1 := by omega
      have hnY : n - 1 ≤ Y := (Nat.sub_le n 1).trans (hnX.trans hXY)
      have hncenter : |G n| ≤ c := abs_centered_le Y η hn₀ hnY
      have hL : 0 ≤ L n := ArithmeticFunction.vonMangoldt_nonneg
      have hLcenter := mul_le_mul_of_nonneg_left hncenter hL
      have hLc := mul_nonneg hc hL
      calc
        _ = L n * |G n - H n| := by
          rw [← mul_sub, ← Complex.ofReal_sub]
          simp only [w, intervalPhaseWeight, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL, L]
        _ ≤ L n * (if K ≤ (hitBands B I (n - 1)).card ∧ NoBandSquares B I (n - 1) then
            0 else |G n|) :=
          mul_le_mul_of_nonneg_left (markedCentered_error_le hB K Y η hn₀.ne' hsmall) hL
        _ ≤ _ := by
          by_cases hK : K ≤ (hitBands B I (n - 1)).card <;>
            by_cases hsq : NoBandSquares B I (n - 1) <;>
            simp [hK, hsq] <;> linarith
    _ = _ := by simp only [c, L, s, fewHitsMangoldtMass, bandSquaresMangoldtMass,
      Finset.sum_filter, Finset.mul_sum, Finset.sum_add_distrib, mul_add]

theorem norm_mangoldtInterval_sub_marked_le {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    (I : Finset ℕ) (K : ℕ) {x X Y : ℕ} (hx : 2 ≤ x) (hxX : x ≤ X) (hXY : X ≤ Y)
    (η a : ℝ) (hsmall : ∀ i ∈ I, ∀ p ∈ B i, p ^ 2 ≤ Y) :
    ‖mangoldtIntervalSum x X Y η a - markedMangoldtIntervalSum B I K x X Y η a‖ ≤
      (1 + |CI Y η|) * (fewHitsMangoldtMass B I K x X + bandSquareCost B I X) :=
  (norm_mangoldtInterval_sub_marked_le_masses hB I K hx hXY η a hsmall).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (bandSquaresMangoldtMass_le hB I hx hxX))
      (by positivity))

end

end SmoothPred

end
