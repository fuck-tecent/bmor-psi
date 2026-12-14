import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Comparison

namespace LargeBaseDigits
noncomputable section
open Finset Filter
open scoped Classical


open Maynard2019PrimesMissingDecimalDigit

def ceilingD (X : ℕ) := ⌊(X:ℝ)^((66:ℝ)/100)⌋₊

lemma ceiling_at_powers {q k : ℕ} (hq : 1 < q) (hk : 100 ≤ k) :
    1 ≤ ceilingD (q^k) ∧ (↑(ceilingD (q^k)):ℝ) ≤ ((q:ℝ)^(k-1))^((2:ℝ)/3) := by
  have hx : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  have h1 : (1:ℝ) ≤ (↑(q^k:ℕ):ℝ)^((66:ℝ)/100) := Real.one_le_rpow
    (by rw [Nat.cast_pow];exact one_le_pow₀ hx) (by norm_num)
  refine ⟨Nat.le_floor (by simpa using h1),(Nat.floor_le (by linarith : (0:ℝ) ≤
    (↑(q^k:ℕ):ℝ)^((66:ℝ)/100))).trans ?_⟩
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),← Real.rpow_natCast_mul (by positivity),
    Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  apply Real.rpow_le_rpow_of_exponent_le hx
  linarith [show (100:ℝ) ≤ k by exact_mod_cast hk]

lemma unitWeight_vanish {q d : ℕ} (hd : ¬d.Coprime q) (m k : ℕ) :
    unitWeight q m k d 0 = 0 := by
  apply sum_eq_zero
  intro n hn
  obtain ⟨_,hc,hv⟩ := mem_filter.mp hn
  rw [sub_zero, Int.natCast_dvd_natCast] at hv
  exact (hd (hc.of_dvd_left hv)).elim

lemma residual_sum {q m D k : ℕ} :
    ∑ d ∈ Icc 1 D, sieveResidual q m k d =
      (∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime q), |unitWeight q m k d 0|)
        + (D:ℝ) * density q m k := by
  simp only [sieveResidual,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,
    Nat.add_sub_cancel]
  congr 1
  symm
  refine sum_subset (filter_subset _ _) fun d hd hn => ?_
  rw [unitWeight_vanish (show ¬d.Coprime q from fun hh => hn (mem_filter.mpr ⟨hd,hh⟩)),abs_zero]

lemma density_saving {q m : ℕ} (hq : 1 < q) (hm : 2 ≤ m) :
    ∀ᶠ k : ℕ in atTop,
    6 * (ceilingD (q^k):ℝ) * density q m k ≤ sieveMass q m k / (k:ℝ)^3 := by
  have hl := Real.log_pos (show (1:ℝ) < q by exact_mod_cast hq)
  have hq1 : (1:ℝ) < q := by exact_mod_cast hq
  have hp := Real.one_lt_rpow hq1 (by norm_num : (0:ℝ)<34/100)
  have hlim := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) 3 hp).bound
    (by positivity : (0:ℝ)<(6*Real.log q)⁻¹)
  have hc := localFactor_pos hq hm
  filter_upwards [hlim,eventually_ge_atTop (1:ℕ)] with k hh hk
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (k:ℝ)^3),
    Real.norm_of_nonneg (by positivity : 0 ≤ ((q:ℝ)^((34:ℝ)/100))^k), ← scale_power (q:ℝ)
      (by positivity) k] at hh
  have he := (le_inv_mul_iff₀ (by positivity : 0 < 6*Real.log q)).mp hh
  have hbase : (↑(ceilingD (q^k)):ℝ) * (6 * Real.log q * (k:ℝ)^3) ≤ (q:ℝ)^k := by
    have hd : (↑(ceilingD (q^k)):ℝ) ≤ ((q:ℝ)^k)^((66:ℝ)/100) := by
      unfold ceilingD;rw [Nat.cast_pow];exact Nat.floor_le (by positivity)
    apply (mul_le_mul hd he (by positivity) (by positivity)).trans_eq
    rw [← Real.rpow_add (by positivity)]
    norm_num
  rw [density,sieveMass,div_pow]
  field_simp
  linarith


lemma sieve_saving {q m : ℕ} (hf : Fine q m) (hm : 2 ≤ m) (hmq : m ≤ q) :
    ∀ᶠ k : ℕ in atTop,
    3 * ∑ d ∈ Icc 1 (ceilingD (q^k)), sieveResidual q m k d ≤
      sieveMass q m k / (k:ℝ)^3 := by
  have hq := hf.base
  have hl := Real.log_pos (show (1:ℝ) < q by exact_mod_cast hq)
  have hp := localFactor_pos hq hm
  obtain ⟨K,hK⟩ := eventually_atTop.mp (weighted_typeI hf.coarse hm hmq 4)
  have hsize := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (96*Real.log q/localFactor q m))
  filter_upwards [hsize,eventually_ge_atTop (K+100),density_saving hq hm] with k hs hk hd
  have hc := ceiling_at_powers hq (by omega : 100 ≤ k)
  have hu := hK (k-1) (by omega) _ hc.1 hc.2 (fun _ => 0)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hu
  have h1 : (k:ℝ) ≤ 2*(↑(k-1:ℕ):ℝ) := by exact_mod_cast (show k ≤ 2*(k-1) by omega)
  have h2 : 6 * ((m:ℝ)^k / (↑(k-1:ℕ):ℝ)^4) ≤ sieveMass q m k / (k:ℝ)^3 := by
    have h3 := pow_le_pow_left₀ (by positivity) h1 4
    rw [div_le_iff₀ hp] at hs
    have hk0 : 0 < k-1 := by omega
    have h4 := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (k:ℝ)^3)
    have hk' : 0 < k := by omega
    unfold sieveMass
    field_simp
    linarith only [h4,mul_le_mul_of_nonneg_right h3 hp.le]
  rw [residual_sum]
  linarith only [hu,h2,hd]


lemma small_product_eventually (P : ℕ) (a s : ℝ) (b : ℕ)
    (ha : a + s * (↑(4*b+8:ℕ):ℝ) < 66/100) :
    ∀ᶠ X : ℕ in atTop, ∀ z D : ℕ, (z:ℝ) ≤ (X:ℝ)^s → (D:ℝ) ≤ (X:ℝ)^a →
      (D:ℝ)*P*(z:ℝ)^(4*b+8) ≤ ceilingD X := by
  let t := (66:ℝ)/100 - (a + s * (↑(4*b+8:ℕ):ℝ))
  have ht : 0 < t := sub_pos.mpr ha
  have h1 := polylog ht (show 0 < 2*((P:ℝ)+1) by positivity) 0
  have h2 := polylog (show (0:ℝ) < 66/100 by norm_num) (by norm_num : (0:ℝ)<2) 0
  filter_upwards [h1,h2,eventually_ge_atTop 1] with X hp hx hxp z D hz hd
  rw [pow_zero,mul_one] at hp hx
  have hp' : (2:ℝ)*P ≤ (X:ℝ)^t := by linarith
  have hl : (2:ℝ)*(D*P*(z:ℝ)^(4*b+8)) ≤ (X:ℝ)^((66:ℝ)/100) := by
    calc
      _ = (D:ℝ)*(2*P)*(z:ℝ)^(4*b+8) := by ring
      _ ≤ (X:ℝ)^a * (X:ℝ)^t * ((X:ℝ)^s)^(4*b+8 : ℕ) := by gcongr
      _ = _ := by
        rw [← Real.rpow_natCast ((X:ℝ)^s), ← Real.rpow_mul (by positivity),
          ← Real.rpow_add (by positivity),← Real.rpow_add (by positivity)]
        congr 1
        unfold t
        ring
  unfold ceilingD
  linarith [Nat.lt_floor_add_one ((X:ℝ)^((66:ℝ)/100))]

lemma brun_log_eventually :
    ∀ᶠ X : ℕ in atTop, ∀ z : ℕ, ⌊(X:ℝ)^((1:ℝ)/2500)⌋₊ ≤ z →
      Real.log X / 5000 ≤ Real.log ((↑(z-1:ℕ):ℝ)/10) ∧ Real.log X / 5000 ≤ Real.log z := by
  have hh := polylog (show (0:ℝ)<1/5000 by norm_num) (by norm_num : (0:ℝ)<20) 0
  filter_upwards [hh,eventually_ge_atTop 1] with X hx hx1 z hz
  rw [pow_zero,mul_one] at hx
  have hz1 := Nat.lt_floor_add_one ((X:ℝ)^((1:ℝ)/2500))
  have h₀ : (X:ℝ)^((1:ℝ)/2500) < z+1 := hz1.trans_le
    (add_le_add (Nat.cast_le.mpr hz) le_rfl)
  rw [show (1:ℝ)/2500 = 1/5000 + 1/5000 by norm_num,
    Real.rpow_add (by positivity)] at h₀
  have hz0 : 1 ≤ z := by
    have : (1:ℝ) ≤ z := by nlinarith
    exact_mod_cast this
  have h₁ : (X:ℝ)^((1:ℝ)/5000) ≤ (↑(z-1:ℕ):ℝ)/10 := by
    rw [Nat.cast_sub hz0,Nat.cast_one]
    nlinarith
  have h₂ : (↑(z-1:ℕ):ℝ)/10 ≤ z := by rw [Nat.cast_sub hz0,Nat.cast_one];linarith
  have h₃ := Real.log_le_log (by positivity) h₁
  rw [Real.log_rpow (by positivity)] at h₃
  have h₄ : Real.log X / 5000 ≤ Real.log ((↑(z-1:ℕ):ℝ)/10) := by linarith
  exact ⟨h₄,h₄.trans (Real.log_le_log ((by positivity : (0:ℝ)<(X:ℝ)^((1:ℝ)/5000)).trans_le h₁) h₂)⟩

lemma floor_power_large {s : ℝ} (hs : 0 < s) (N : ℕ) :
    ∀ᶠ X : ℕ in atTop, N ≤ ⌊(X:ℝ)^s⌋₊ := by
  filter_upwards [polylog hs (by positivity : (0:ℝ)< (N:ℝ)+1) 0] with X hx
  rw [pow_zero,mul_one] at hx
  exact Nat.le_floor (by linarith)


structure Control (q m k C z b D : ℕ) : Prop where
  hq : 1 < q
  hm : 2 ≤ m
  hk : 0 < k
  hc : 20 ≤ C
  hz : 10000 ≤ z
  hcz : C ≤ z
  hb : 7 ≤ b
  hqz : q < z
  blk : ∀ j : Fin (brunNumBlocks z), ∑ p ∈ brunDyadicBlock C z j.1, (1:ℝ)/p ≤ 2
  log1 : Real.log (↑(q^k:ℕ):ℝ)/5000 ≤ Real.log ((↑(z-1:ℕ):ℝ)/10)
  log2 : Real.log (↑(q^k:ℕ):ℝ)/5000 ≤ Real.log z
  size : (D:ℝ)*(↑(∏ p ∈ brunPrimes C,p:ℕ):ℝ)*(z:ℝ)^(4*b+8) ≤ ceilingD (q^k)
  residual : 3 * ∑ d ∈ Icc 1 (ceilingD (q^k)), sieveResidual q m k d ≤
    sieveMass q m k / (k:ℝ)^3

lemma control_eventually {q m : ℕ} (hf : Fine q m) (hm : 2 ≤ m) (hmq : m ≤ q)
    (a s : ℝ) (b : ℕ) (hb : 7 ≤ b) (hs : (1:ℝ)/2500 ≤ s)
    (ha : a + s * (↑(4*b+8:ℕ):ℝ) < 66/100) :
    ∃ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ D : ℕ, (D:ℝ) ≤ (↑(q^k:ℕ):ℝ)^a →
      Control q m k C ⌊(↑(q^k:ℕ):ℝ)^s⌋₊ b D := by
  obtain ⟨C,hc,hblk⟩ := exists_brun_base_cutoff
  have hq := hf.base
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  refine ⟨C,?_⟩
  filter_upwards [ht.eventually (small_product_eventually (∏ p ∈ brunPrimes C, p) a s b ha),
    ht.eventually brun_log_eventually, ht.eventually (floor_power_large (by linarith : 0 < s)
      (C+10000+q)),sieve_saving hf hm hmq, eventually_ge_atTop (1:ℕ)] with k hprod hlog hbig hsave hk
  intro D hd
  let z := ⌊(↑(q^k:ℕ):ℝ)^s⌋₊
  have hx : (1:ℝ) ≤ ↑(q^k:ℕ) := by exact_mod_cast Nat.one_le_pow k q (by omega)
  have hz : C+10000+q ≤ z := hbig
  have h := hlog z (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx hs))
  exact ⟨hq,hm,hk,hc,by omega,by omega,hb,by omega,hblk z (by omega),h.1,h.2,
    hprod _ _ (Nat.floor_le (by positivity)) hd,hsave⟩


section
variable {q m k C z b D : ℕ}

lemma Control.scale (h : Control q m k C z b D) :
    0 < Real.log (↑(q^k:ℕ):ℝ) :=
  Real.log_pos (by exact_mod_cast one_lt_pow₀ h.hq h.hk.ne')

lemma Control.difference (h : Control q m k C z 33 D)
    {d : ℕ} (hd : 1 ≤ d) (hr : isRough z d) :
    |siftSum (discrepancy q m k) (q^k) d z| ≤
      (1/(10:ℝ)^10) * (sieveMass q m k/k) / d +
        3 * bundleErr C z 33 d (sieveResidual q m k) := by
  have hq := h.hq
  have hc := h.hc
  have hz := h.hz
  have hp := actual_pair hq h.hm k
  rw [positive_sift (by omega) h.hqz hr]
  apply (pair_rough_error hp hd (by omega : 2 ≤ C) (by omega) (b:=33)).trans
  apply add_le_add _ le_rfl
  have he := err_main h.hc h.hz h.hcz (by decide : 7 ≤ 33) h.blk
  have hs := h.scale
  have h₁ : errBrun C z 33 (fun p => 1/p) ≤
      (1/(10:ℝ)^10) / Real.log (↑(q^k:ℕ):ℝ) := by
    apply he.trans
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) h.log2).trans
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by norm_num) hs.le
  rw [← average_mass hq]
  apply (mul_le_mul_of_nonneg_left h₁ (div_nonneg hp.mass (by positivity))).trans_eq
  ring

lemma Control.absolute (h : Control q m k C z 7 D)
    {d z' : ℕ} (hd : 1 ≤ d) (hr : isRough z d) (hzz : z ≤ z') :
    ∑ n ∈ siftSet (q^k) d z', |discrepancy q m k (d*n)| ≤
      2 * (10:ℝ)^9 * (sieveMass q m k/k) / d +
        2 * bundleErr C z 7 d (sieveResidual q m k) := by
  have hq := h.hq
  have hc := h.hc
  have hz := h.hz
  have hp := actual_pair hq h.hm k
  apply (positive_sift_abs hq h.hm h.hqz hzz hr).trans
  apply (pair_rough_upper hp hd (by omega : 2 ≤ C) (by omega) (b:=7)).trans
  apply add_le_add _ le_rfl
  have he := upper_main (by omega : 2 ≤ C) (by omega : 100 ≤ z) (le_refl 7) h.blk
  have hs := h.scale
  have h₁ : upperBrun C z 7 (fun p => 1/p) ≤
      (10:ℝ)^9 / Real.log (↑(q^k:ℕ):ℝ) := by
    apply he.trans
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) h.log1).trans
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by norm_num) hs.le
  rw [← average_mass hq]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (div_nonneg hp.mass
    (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

lemma Control.cost (h : Control q m k C z b D) {J : Finset ℕ}
    (hj : ∀ d ∈ J, 1 ≤ d ∧ d ≤ D ∧ isRough z d) :
    3 * ∑ d ∈ J, bundleErr C z b d (sieveResidual q m k) ≤ sieveMass q m k / (k:ℝ)^3 := by
  have hc := h.hc
  have hz := h.hz
  have hp := actual_pair h.hq h.hm k
  exact (mul_le_mul_of_nonneg_left
    (bundle_aggregate (by omega : 2 ≤ C) (by omega : 2 ≤ z) h.size hp.pos hj)
      (by norm_num)).trans h.residual


theorem Control.combine (h : Control q m k C z b D)
    (c F : ℕ → ℝ) {W E : ℝ} (hw : 0 ≤ W)
    (hcoef : ∀ d ∈ Icc 1 D, 0 ≤ c d ∧ c d ≤ W)
    (hr : ∀ d ∈ Icc 1 D, c d ≠ 0 → isRough z d)
    (hf : ∀ d, 1 ≤ d → isRough z d →
      F d ≤ E/d + 3 * bundleErr C z b d (sieveResidual q m k)) :
    ∑ d ∈ Icc 1 D, c d * F d ≤
      E * (∑ d ∈ Icc 1 D, c d/d) + W * sieveMass q m k / (k:ℝ)^3 := by
  let J := (Icc 1 D).filter (fun d => c d ≠ 0)
  have hs (g : ℕ → ℝ) : (∑ d ∈ J, c d*g d) = ∑ d ∈ Icc 1 D, c d*g d := by
    exact sum_subset (filter_subset _ _) fun d hd hne => by
      have h0 : c d = 0 := Classical.byContradiction fun h' => hne (mem_filter.mpr ⟨hd,h'⟩)
      rw [h0,zero_mul]
  have hs' : (∑ d ∈ J, c d/d) = ∑ d ∈ Icc 1 D, c d/d := by
    simpa only [div_eq_mul_inv] using hs (fun d => (d:ℝ)⁻¹)
  have hj (d : ℕ) (hd : d ∈ J) : 1 ≤ d ∧ d ≤ D ∧ isRough z d := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
    exact ⟨(mem_Icc.mp h₁).1,(mem_Icc.mp h₁).2,hr d h₁ h₂⟩
  have hc := h.cost hj
  rw [← hs F,← hs',mul_div_assoc W]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc hw))
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  obtain ⟨h1,_,h3⟩ := hj d hd
  obtain ⟨hc1,hc2⟩ := hcoef d (mem_filter.mp hd).1
  have hn : 0 ≤ bundleErr C z b d (sieveResidual q m k) := by
    unfold bundleErr errorList
    exact sum_nonneg fun _ _ => (actual_pair h.hq h.hm k).pos _
  apply (mul_le_mul_of_nonneg_left (hf d h1 h3) hc1).trans
  rw [mul_add,show c d*(E/d) = E*(c d/d) by ring]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc2 (by positivity))

end


theorem base_sift_estimate {q m : ℕ} (hf : Fine q m) (hm : 2 ≤ m) (hmq : m ≤ q) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      let z₀ : ℕ := ⌊((q ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2000)⌋₊
      ∀ (D : ℕ) (W : ℝ) (c : ℕ → ℝ),
        0 ≤ W →
        (D : ℝ) ≤ ((q ^ k : ℕ) : ℝ) ^ ((576 : ℝ) / 1000) →
        (∀ d ∈ Icc 1 D, |c d| ≤ W) →
        (∀ d ∈ Icc 1 D, c d ≠ 0 → isRough z₀ d) →
        |∑ d ∈ Icc 1 D, c d * siftSum (discrepancy q m k) (q ^ k) d z₀| ≤
          (1 / (10 : ℝ) ^ 10) * (sieveMass q m k / (k : ℝ)) * (∑ d ∈ Icc 1 D, |c d| / (d : ℝ)) +
            W * sieveMass q m k / (k : ℝ) ^ 3 := by
  obtain ⟨C,hc⟩ := control_eventually hf hm hmq (576/1000) (1/2000) 33
    (by decide) (by norm_num) (by norm_num)
  obtain ⟨K,hK⟩ := eventually_atTop.mp hc
  refine ⟨K,?_⟩
  intro k hk z D W c hw hd hb hr
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul]
  have hh := hK k hk D hd
  exact hh.combine (fun d => |c d|) (fun d => |siftSum (discrepancy q m k) (q^k) d z|)
    hw (fun d h => ⟨abs_nonneg _,hb d h⟩)
    (fun d h h' => hr d h (fun h0 => h' (by rw [h0,abs_zero]))) (fun _ => hh.difference)

theorem diag_sift_estimate {q m : ℕ} (hf : Fine q m) (hm : 2 ≤ m) (hmq : m ≤ q) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ (D z : ℕ) (W : ℝ) (c : ℕ → ℝ),
        0 ≤ W →
        (D : ℝ) ≤ ((q ^ k : ℕ) : ℝ) ^ ((6445 : ℝ) / 10000) →
        ((q ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) →
        (∀ d ∈ Icc 1 D, 0 ≤ c d ∧ c d ≤ W) →
        (∀ d ∈ Icc 1 D, c d ≠ 0 → isRough z d) →
        ∑ d ∈ Icc 1 D, c d * ∑ n ∈ siftSet (q ^ k) d z, |discrepancy q m k (d * n)| ≤
          2 * (10 : ℝ) ^ 9 * (sieveMass q m k / (k : ℝ)) * (∑ d ∈ Icc 1 D, c d / (d : ℝ)) +
            2 * W * sieveMass q m k / (k : ℝ) ^ 3 := by
  obtain ⟨C,hc⟩ := control_eventually hf hm hmq (6445/10000) (1/2500) 7
    (by decide) le_rfl (by norm_num)
  obtain ⟨K,hK⟩ := eventually_atTop.mp hc
  refine ⟨max K 500000,le_max_right _ _,?_⟩
  intro k hk D z W c hw hd hz hb hr
  let t := ⌊(↑(q^k:ℕ):ℝ)^((1:ℝ)/2500)⌋₊
  have ht : t ≤ z := Nat.floor_le_of_le hz
  have hh := hK k ((le_max_left _ _).trans hk) D hd
  have hp := sieveMass_pos hf.base hm k
  have hcoef := hh.combine c (fun d => ∑ n ∈ siftSet (q^k) d z, |discrepancy q m k (d*n)|)
    (E:=2*10^9*(sieveMass q m k / k)) hw hb
    (fun d hi h' => isRough_of_le ht (hr d hi h')) (fun d hd' hr' => by
      refine (hh.absolute hd' hr' ht).trans (add_le_add le_rfl ?_)
      have hp' : 0 ≤ bundleErr C t 7 d (sieveResidual q m k) := by
        unfold bundleErr errorList
        exact sum_nonneg fun _ _ => (actual_pair hf.base hm k).pos _
      exact mul_le_mul_of_nonneg_right (by norm_num) hp')
  exact hcoef.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : W ≤ 2*W) hp.le) (by positivity)))


lemma small_weight_sum {q m k s : ℕ} (hq : 1 < q) (hm : 2 ≤ m) (hmq : m ≤ q) (hs : s ≤ k)
    {W : ℝ} (hw : 0 ≤ W) {S : Finset ℕ} {a : ℕ → ℝ}
    (hS : ∀ d ∈ S, d < q^(k-s) ∧ |a d| ≤ W) :
    |∑ d ∈ S, a d * discrepancy q m k d| ≤
      W * (1 + localFactor q m) * ((m:ℝ)^k / (m:ℝ)^s) := by
  have hd := localFactor_pos hq hm
  have hd' : 0 ≤ density q m k := by unfold density;positivity
  have he : ∑ d ∈ S, indSet (digits q m k) d ≤ (m:ℝ)^(k-s) := by
    have ht : S.filter (fun d => d ∈ digits q m k) ⊆ digits q m (k-s) := by
      intro d hh
      obtain ⟨hh',hdg⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨mem_range.mpr (hS d hh').1,(mem_filter.mp hdg).2⟩
    simp only [indSet,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (card_le_card ht).trans_eq (digit_count (by omega) (by omega) hmq _)
  have hcnt : (S.card:ℝ) ≤ (q:ℝ)^(k-s) := by
    have hi : S ⊆ range (q^(k-s)) := fun d h => mem_range.mpr (hS d h).1
    exact_mod_cast (card_le_card hi).trans_eq (card_range _)
  have he' : (S.card:ℝ) * density q m k ≤ localFactor q m * (m:ℝ)^(k-s) := by
    apply (mul_le_mul_of_nonneg_right hcnt hd').trans
    have h1 : ((m:ℝ)/q)^k ≤ ((m:ℝ)/q)^(k-s) :=
      pow_le_pow_of_le_one (by positivity) ((div_le_one (by positivity)).mpr
        (Nat.cast_le.mpr hmq)) (Nat.sub_le _ _)
    unfold density
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hd.le)
      (by positivity : 0 ≤ (q:ℝ)^(k-s))).trans_eq ?_
    rw [div_pow]
    field_simp
  calc
    _ ≤ ∑ d ∈ S, W * (indSet (digits q m k) d + density q m k) := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun d h => ?_
      have h0 : 0 ≤ indSet (digits q m k) d := by unfold indSet;split <;> norm_num
      rw [abs_mul,discrepancy,oneWeight,mul_one]
      apply mul_le_mul (hS d h).2 _ (abs_nonneg _) hw
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h0,abs_of_nonneg hd'])
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_left (add_le_add he he') hw).trans_eq
      rw [pow_sub₀ _ (by positivity) hs]
      ring

lemma large_digit_drop {m : ℕ} (hm : 2 ≤ m) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C * k ≤ (m:ℝ)^(k/30000) := by
  have ht : Tendsto (fun k : ℕ => k/30000) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (30000*b)] with k hk
    omega
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  have hh : Tendsto (fun n : ℕ => (|C| * 60000)*((n:ℝ)/(m:ℝ)^n)) atTop (nhds 0) := by
    simpa only [pow_one,mul_zero] using (tendsto_pow_const_div_const_pow_of_one_lt 1 hm').const_mul
      (|C| * 60000)
  filter_upwards [ht.eventually (hh.eventually (gt_mem_nhds zero_lt_one)),
    eventually_ge_atTop (30000:ℕ)] with k h hk
  rw [← mul_div_assoc,div_lt_one (by positivity)] at h
  have hle : (k:ℝ) ≤ 60000 * (↑(k/30000:ℕ):ℝ) :=
    by exact_mod_cast (show k ≤ 60000*(k/30000) by omega)
  exact (mul_le_mul (le_abs_self C) hle (by positivity) (abs_nonneg _)).trans (by linarith)

theorem small_sift_estimate {q m : ℕ} (hq : 1 < q) (hm : 2 ≤ m) (hmq : m ≤ q)
    {ε W : ℝ} (hε : 0 < ε) (hw : 0 ≤ W) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ (S : Finset ℕ) (a : ℕ → ℝ),
        (∀ d ∈ S, d < q^(k-k/30000) ∧ |a d| ≤ W) →
        |∑ d ∈ S, a d * discrepancy q m k d| ≤ ε * (sieveMass q m k/k) := by
  have hp := localFactor_pos hq hm
  have hl := Real.log_pos (show (1:ℝ) < q by exact_mod_cast hq)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (large_digit_drop hm
    (W*(1+localFactor q m)*Real.log q/(ε*localFactor q m)))
  refine ⟨max K 500000,le_max_right _ _,?_⟩
  intro k hk S a hs
  have hk0 : 0 < k := by omega
  have h := hK k ((le_max_left _ _).trans hk)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
  apply (small_weight_sum hq hm hmq (Nat.div_le_self _ _) hw hs).trans
  unfold sieveMass
  field_simp
  linarith

def realProfile {C : ℝ} (hc : APControl C) {q m : ℕ} (hq : 16 ≤ q)
    (hf : Fine q m) (hm : 2 ≤ m) (hmq : m ≤ q) : Sieving.Profile where
  radix := q
  large := hq
  mass := sieveMass q m
  pos := sieveMass_pos hf.base hm
  weight := discrepancy q m
  small := small_sift_estimate hf.base hm hmq
  baseSift := base_sift_estimate hf hm hmq
  diagonal := diag_sift_estimate hf hm hmq
  tripleSift := by
    intro ε A D R he ha hd hr
    have hp := localFactor_pos hf.base hm
    have hl := Real.log_pos (show (1:ℝ)<q by exact_mod_cast hf.base)
    have ht := typeII_uncoupled_siftSet_le hc hf hm hmq
      (show 0 < ε * (localFactor q m / Real.log q) by positivity) ha hd hr
    simp only [sieveMass,div_eq_mul_inv,mul_assoc] at ht ⊢
    exact ht

end
end LargeBaseDigits
