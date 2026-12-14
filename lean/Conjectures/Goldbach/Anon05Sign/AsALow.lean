import Conjectures.Goldbach.Anon05Sign.AsABase
import Conjectures.Goldbach.Anon05Sign.AsTwist
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianSiegelWalfisz

open GaussDisk GaussianChen Finset Filter Real
open scoped Classical
noncomputable section
namespace As05
namespace Radial

def ph (t y : ℝ) : ℂ := Complex.exp (-Complex.I * (↑(t*y) : ℂ))

lemma ph_norm (t y : ℝ) : ‖ph t y‖ = 1 := by
  simp [ph, Complex.norm_exp]

lemma ph_double (t y : ℝ) : ph t (2*y) = ph t y ^ 2 := by
  rw [ph,ph,sq,← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ph_dist {d t y v : ℝ} (ht : |t| * d ≤ 1/16) (hv : y ≤ v) (hv' : v ≤ y+d) :
    ‖ph t y - ph t v‖ ≤ 1/8 := by
  have h : ‖-Complex.I * (↑(t*(v-y)) : ℂ)‖ ≤ 1/16 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr hv)]
    exact (mul_le_mul_of_nonneg_left (by linarith : v-y ≤ d) (abs_nonneg t)).trans ht
  have h' : ph t v = ph t y * ph t (v-y) := by
    rw [ph,ph,ph,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [norm_sub_rev, h', ← mul_sub_one, norm_mul, ph_norm, one_mul]
  exact (Complex.norm_exp_sub_one_le (h.trans (by norm_num))).trans (by linarith)

def value (χ : Fn) (t y : ℝ) (z : G) : ℝ :=
  1 + (star (χ z) * ph t y).re

def cost (χ : Fn) (t : ℝ) (z : G) : ℝ :=
  value χ t (Real.log (N z)) z / N z

lemma nn {q : G} {χ : Fn} (h : Twist q χ 0) (t : ℝ) (z : G) :
    0 ≤ cost χ t z := by
  have hn := Complex.abs_re_le_norm (star (χ z) * ph t (Real.log (N z)))
  rw [norm_mul, norm_star, ph_norm, mul_one] at hn
  exact div_nonneg (by unfold value; linarith [(abs_le.mp (hn.trans (h.bound z))).1]) (N_nn _)

lemma total (χ : Fn) (t X : ℝ) :
    (∑ z ∈ (disk X).filter Prime, cost χ t z) = 4 * B2.twistLoss X Lf 0 χ 0 t := by
  let F : G → ℝ := fun z =>
    (1 - (Lf z * star (χ z) * Complex.exp
      (-Complex.I * (((0 : ℝ) + (0:ℤ)) * Complex.arg (ι z) + t * Real.log (N z)))).re)/N z
  change _ = 4 * ((∑' z : G, if Prime z ∧ N z ≤ X then F z else 0) / 4)
  rw [tsum_eq_sum (s := (disk X).filter Prime), mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  · refine sum_congr rfl ?_
    intro z hz
    obtain ⟨hd,hz⟩ := mem_filter.mp hz
    rw [ite_eq_left ⟨hz,mem_disk.mp hd⟩]
    simp [F, cost, value, ph, Lf_prime hz]
    ring
  · intro z hz
    exact ite_eq_right fun h => hz (mem_filter.mpr ⟨mem_disk.mpr h.2,h.1⟩)

def reprU {q : G} (a : (GMod q)ˣ) : G := (gModMk_surjective q a.val).choose

lemma reprU_eq {q : G} (a : (GMod q)ˣ) : gModMk q (reprU a) = a.val :=
  (gModMk_surjective q a.val).choose_spec

lemma reprU_cop {q : G} (a : (GMod q)ˣ) : IsCoprime (reprU a) q := by
  rw [← isUnit_gModMk_iff,reprU_eq]
  exact a.isUnit

lemma class_sum {q : G} [Fintype (GMod q)] [Fintype (GMod q)ˣ] {χ : Fn}
    (h : Twist q χ 0) :
    (∑ a : (GMod q)ˣ, star (χ (reprU a))) = 0 ∨
    (∑ a : (GMod q)ˣ, star (χ (reprU a))) = (gPhi q : ℂ) := by
  by_cases ha : ∀ a : (GMod q)ˣ, star (χ (reprU a)) = 1
  · right
    simp [ha,card_gMod_units h.nz]
  left
  obtain ⟨b,hb⟩ := not_forall.mp ha
  let s := ∑ a : (GMod q)ˣ, star (χ (reprU a))
  have he : star (χ (reprU b)) * s = s := by
    dsimp [s]
    rw [mul_sum]
    refine (sum_congr rfl (g := fun a => star (χ (reprU (b*a)))) ?_).trans
      (Equiv.sum_comp (Equiv.mulLeft b) (fun a => star (χ (reprU a))))
    intro a _
    have hk : χ (reprU (b*a)) = χ (reprU b * reprU a) := by
      apply h.periodic
      rw [← gModMk_eq_iff, map_mul, reprU_eq, reprU_eq, reprU_eq]
      rfl
    rw [hk,h.mul,star_mul']
    rfl
  exact (mul_eq_zero.mp (show (star (χ (reprU b)) - 1) * s = 0 by
    rw [sub_mul, he, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hb)

lemma pair_value {q : G} [Fintype (GMod q)] [Fintype (GMod q)ˣ] {χ : Fn}
    (h : Twist q χ 0) (t y : ℝ) :
    (gPhi q : ℝ) / 2 ≤
      (∑ a : (GMod q)ˣ, (value χ t y (reprU a) - 1/8)) +
      (∑ a : (GMod q)ˣ, (value χ t (2*y) (reprU a) - 1/8)) := by
  have hφ : (0:ℝ) ≤ gPhi q := by positivity
  have hsum (x : ℝ) : (∑ a : (GMod q)ˣ, (value χ t x (reprU a) - 1/8)) =
      (gPhi q : ℝ) * (7/8) + ((∑ a : (GMod q)ˣ, star (χ (reprU a))) * ph t x).re := by
    unfold value
    rw [sum_sub_distrib, sum_add_distrib, ← Complex.re_sum, ← sum_mul, sum_const, sum_const,
      card_univ, card_gMod_units h.nz, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [hsum,hsum,ph_double]
  rcases class_sum h with h0|h0
  · rw [h0, zero_mul, zero_mul, Complex.zero_re]
    linarith
  have hv : (ph t y).re ^ 2 + (ph t y).im ^ 2 = 1 := by
    have hh := Complex.sq_norm_sub_sq_re (ph t y)
    rw [ph_norm] at hh
    linarith
  have hw : 1/2 ≤ 7/8 + (ph t y).re + (7/8 + ((ph t y)^2).re) := by
    rw [sq, Complex.mul_re]
    nlinarith [sq_nonneg ((ph t y).re + 1/4)]
  rw [h0]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  linarith [mul_le_mul_of_nonneg_left hw hφ]

def level (q a : G) (n : ℕ) :=
  ∑ p ∈ (gPrimeBall n).filter (fun p => gModMk q p = gModMk q a), log (gnorm p : ℝ)

def width (L : ℝ) : ℝ := (L ^ 12)⁻¹

lemma width_pos {L : ℝ} (hl : 0 < L) : 0 < width L := by unfold width; positivity

lemma width_le {L : ℝ} (hl : 1 ≤ L) : width L ≤ 1 := by
  unfold width
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hl)

lemma width_small {L t : ℝ} (hl : 16 ≤ L) (ht : |t| ≤ L ^ 10) :
    |t| * width L ≤ 1/16 := by
  have h : 0 < L := by linarith
  rw [width, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
  calc
    _ ≤ L ^ 10 * L ^ 2 := by gcongr; nlinarith
    _ = _ := by ring

lemma level_size {L v : ℝ} (hl : 16 ≤ L) (hv : √L ≤ v) :
    2 ≤ ⌊exp v⌋₊ ∧ L ≤ 4 * log (⌊exp v⌋₊ : ℝ) ^ 2 ∧
       L ≤ log (⌊exp v⌋₊ : ℝ) ^ 4 := by
  have hL : 0 ≤ L := by linarith
  have hv' : 4 ≤ v := by nlinarith [sq_sqrt hL, sqrt_nonneg L]
  have h1 : exp (v/2) ≤ (⌊exp v⌋₊ : ℝ) := by
    have he : exp v = exp (v/2) * exp (v/2) := by
      rw [← exp_add,add_halves]
    nlinarith [add_one_le_exp (v/2), Nat.lt_floor_add_one (exp v)]
  have h2 := Real.log_le_log (exp_pos _) h1
  rw [log_exp] at h2
  have h3 : L ≤ v^2 := by nlinarith [sq_sqrt hL, sqrt_nonneg L]
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (show (2:ℝ) ≤ (⌊exp v⌋₊:ℝ) by linarith [add_one_le_exp (v/2)])
  · nlinarith
  · have h4 : 4 ≤ log (⌊exp v⌋₊:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (log (⌊exp v⌋₊:ℝ)))]

lemma exp_expands :
    ∀ᶠ L : ℝ in atTop, ∀ y : ℝ, √L ≤ y → 2 ≤ width L * exp y := by
  have h := (Real.isLittleO_pow_exp_atTop (n:=24)).bound (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [Real.tendsto_sqrt_atTop.eventually h, eventually_ge_atTop 1] with L ht hl
  intro y hy
  have hL : 0 < L := by linarith
  simp only [Real.norm_of_nonneg (pow_nonneg (sqrt_nonneg L) 24),
    Real.norm_of_nonneg (exp_pos _).le] at ht
  rw [show (24 : ℕ) = 2 * 12 by decide, pow_mul, sq_sqrt hL.le] at ht
  rw [width, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith [exp_le_exp.mpr hy]

lemma scale_error {C L v y φ : ℝ} (hC : 0 < C) (hφ : 0 < φ) (hp : φ ≤ L)
    (hl : 16 ≤ L) (hc : 12*C*4^16 ≤ L) (hv : √L ≤ v) (hu : v ≤ y+width L) :
    φ * (C * (⌊exp v⌋₊ : ℝ) / log (⌊exp v⌋₊ : ℝ) ^ 32) ≤ width L * exp y / 4 := by
  have hL : 0 < L := by linarith
  obtain ⟨hn,hn',_⟩ := level_size hl hv
  have hlog : 0 < log (⌊exp v⌋₊ : ℝ) := log_pos (by exact_mod_cast (show 1 < ⌊exp v⌋₊ by omega))
  have hv' : (⌊exp v⌋₊ : ℝ) ≤ exp y * 3 := by
    refine (Nat.floor_le (exp_pos _).le).trans ((exp_le_exp.mpr hu).trans ?_)
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left
      ((exp_le_exp.mpr (width_le (by linarith : 1 ≤ L))).trans Real.exp_one_lt_three.le)
      (exp_pos y).le
  have hpow : 12*C*φ*L^12 ≤ log (⌊exp v⌋₊ : ℝ)^32 := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4^16)
    calc
      _ = 12*C*4^16 * φ * L^12 := by ring
      _ ≤ L * L * L^12 := by gcongr
      _ = L^14 := by ring
      _ ≤ L^16 := pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide)
      _ ≤ (4 * log (⌊exp v⌋₊ : ℝ)^2)^16 := by gcongr
      _ = _ := by ring
  rw [width]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hv' (show 0 ≤ 4*C*φ*L^12 by positivity),
    mul_le_mul_of_nonneg_right hpow (exp_pos y).le]

lemma sw_level :
    ∀ᶠ L : ℝ in atTop, ∀ q a : G, q ≠ 0 → N q ≤ L → IsCoprime a q →
      ∀ y : ℝ, √L ≤ y →
        width L * exp y ≤ (gPhi q : ℝ) *
          (level q a ⌊exp (y + width L)⌋₊ - level q a ⌊exp y⌋₊) := by
  obtain ⟨C,hC,h⟩ := gaussian_siegel_walfisz_primeBall 32 4 (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 16, eventually_ge_atTop (12*C*4^16), exp_expands]
    with L hl hc hlarge
  intro q a hq hp ha y hy
  rw [N_nat] at hp
  have hφ : (0:ℝ) < gPhi q := by exact_mod_cast gPhi_pos hq
  have hφ' := (Nat.cast_le (α := ℝ) |>.mpr (gPhi_le_gnorm q)).trans hp
  have hw := width_pos (by linarith : 0 < L)
  have hv : ∀ v : ℝ, y ≤ v → v ≤ y + width L →
      |(gPhi q : ℝ) * level q a ⌊exp v⌋₊ - 4 * (⌊exp v⌋₊ : ℝ)| ≤ width L * exp y / 4 := by
    intro v hv hu
    obtain ⟨hn,_,hs⟩ := level_size hl (hy.trans hv)
    have hnq : (gnorm q : ℝ) ≤ log (⌊exp v⌋₊ : ℝ) ^ (4:ℝ) := by
      simpa using hp.trans hs
    have hd := h _ hn q hq hnq a ha
    change |level q a ⌊exp v⌋₊ - _| ≤ _ at hd
    rw [Real.rpow_ofNat] at hd
    refine le_trans ?_ (scale_error hC hφ hφ' hl hc (hy.trans hv) hu)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hd hφ.le)
    conv_rhs =>
      lhs
      rw [← abs_of_pos hφ]
    rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hφ.ne']
  have hleft := (abs_le.mp (hv y le_rfl (by linarith))).2
  have hright := (abs_le.mp (hv (y+width L) (by linarith) le_rfl)).1
  have hgap := Nat.lt_floor_add_one (exp (y+width L))
  conv at hgap => lhs; rw [exp_add]
  linarith [Nat.floor_le (exp_pos y).le, hlarge y hy,
    mul_le_mul_of_nonneg_left (add_one_le_exp (width L)) (exp_pos y).le]

def shell (X y d : ℝ) : Finset G :=
  ((disk X).filter Prime).filter fun z => y < log (N z) ∧ log (N z) ≤ y+d

lemma shell_def {X y d : ℝ} (hX : exp (y+d) ≤ X) :
    shell X y d = gPrimeBall ⌊exp (y+d)⌋₊ \ gPrimeBall ⌊exp y⌋₊ := by
  ext z
  by_cases hp : Prime z
  · have hn := N_pos hp.ne_zero
    rw [Finset.mem_sdiff]
    simp only [shell,mem_filter, mem_disk,hp,and_true, mem_gPrimeBall,true_and]
    rw [Nat.le_floor_iff (exp_pos _).le, Nat.le_floor_iff (exp_pos _).le, ← N_nat,
      Real.lt_log_iff_exp_lt hn, Real.log_le_iff_le_exp hn]
    exact ⟨fun h => ⟨h.2.2,not_le.mpr h.2.1⟩,
      fun h => ⟨h.1.trans hX,not_le.mp h.2,h.1⟩⟩
  · simp [shell,hp,mem_gPrimeBall]

theorem shell_weight :
    ∀ᶠ L : ℝ in atTop, ∀ q a : G, q ≠ 0 → N q ≤ L → IsCoprime a q →
      ∀ y X : ℝ, √L ≤ y → exp (y + width L) ≤ X →
        width L * exp y ≤ (gPhi q : ℝ) *
          (∑ p ∈ (shell X y (width L)).filter (fun z => gModMk q z = gModMk q a), log (N p)) := by
  filter_upwards [sw_level,eventually_ge_atTop 1] with L h hl
  intro q a hq hp ha y X hy hx
  have hw := width_pos (by linarith : 0 < L)
  have hsub : (gPrimeBall ⌊exp y⌋₊).filter (fun z => gModMk q z = gModMk q a) ⊆
      (gPrimeBall ⌊exp (y+width L)⌋₊).filter (fun z => gModMk q z = gModMk q a) := by
    intro z hz
    obtain ⟨hh, hmod⟩ := mem_filter.mp hz
    obtain ⟨hpr,hn⟩ := mem_gPrimeBall.mp hh
    exact mem_filter.mpr ⟨mem_gPrimeBall.mpr ⟨hpr, hn.trans
      (Nat.floor_mono (exp_le_exp.mpr (by linarith)))⟩,hmod⟩
  have e : (shell X y (width L)).filter (fun z => gModMk q z = gModMk q a) =
      (gPrimeBall ⌊exp (y+width L)⌋₊).filter (fun z => gModMk q z = gModMk q a) \
      (gPrimeBall ⌊exp y⌋₊).filter (fun z => gModMk q z = gModMk q a) := by
    ext z
    rw [shell_def hx, mem_filter, Finset.mem_sdiff, Finset.mem_sdiff, mem_filter, mem_filter]
    tauto
  rw [e,sum_sdiff_eq_sub hsub]
  simpa only [N_nat, level] using h _ _ hq hp ha y hy

variable {q : G} {χ : Fn} {t X y d : ℝ}

lemma value_cost (h : Twist q χ 0) (ht : |t| * d ≤ 1/16) (hd : d ≤ 1) (hy : 1 ≤ y)
    {a z : G} (ha : gModMk q z = gModMk q a) (hz : z ∈ shell X y d) :
    (value χ t y a - 1/8) * log (N z) ≤ (6*y*exp y) * cost χ t z := by
  obtain ⟨hz', hv, hv'⟩ := mem_filter.mp hz
  have h0 := N_pos (mem_filter.mp hz').2.ne_zero
  have hχ := h.periodic _ _ (gModMk_eq_iff.mp ha)
  have hdiff : (star (χ z) * ph t y - star (χ z) * ph t (log (N z))).re ≤ 1/8 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [← mul_sub,norm_mul,norm_star]
    simpa using mul_le_mul (h.bound z) (ph_dist ht hv.le hv') (norm_nonneg _) zero_le_one
  have ve : value χ t y a - 1/8 ≤ value χ t (log (N z)) z := by
    rw [value, value, ← hχ]
    rw [Complex.sub_re] at hdiff
    linarith
  have hv0 : 0 ≤ value χ t (log (N z)) z := by
    have hc := nn h t z
    rw [cost,le_div_iff₀ h0, zero_mul] at hc
    exact hc
  have hn : N z ≤ exp y * 3 := by
    refine ((log_le_iff_le_exp h0).mp hv').trans ?_
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr hd).trans exp_one_lt_three.le) (exp_pos y).le
  rw [cost, ← mul_div_assoc, le_div_iff₀ h0]
  calc
    _ ≤ value χ t (log (N z)) z * (2*y) * (exp y * 3) :=
      mul_le_mul (mul_le_mul ve (by linarith) (by linarith) hv0) hn h0.le
        (mul_nonneg hv0 (by linarith))
    _ = _ := by ring

lemma class_cost (h : Twist q χ 0) (ht : |t| * d ≤ 1/16) (hd : d ≤ 1) (hy : 1 ≤ y)
    (hd' : 0 ≤ d) (a : G) (hw : d * exp y ≤ (gPhi q : ℝ) *
          (∑ p ∈ (shell X y d).filter (fun z => gModMk q z = gModMk q a), log (N p))) :
    d * (value χ t y a - 1/8) ≤ (gPhi q : ℝ) * (6*y) *
      ∑ p ∈ (shell X y d).filter (fun z => gModMk q z = gModMk q a), cost χ t p := by
  have hp : (0:ℝ) ≤ gPhi q := by positivity
  let U := (shell X y d).filter (fun z => gModMk q z = gModMk q a)
  by_cases he : value χ t y a - 1/8 ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hd' he).trans
      (mul_nonneg (mul_nonneg hp (by linarith)) (sum_nonneg fun z _ => nn h t z))
  have hsum := sum_le_sum (s:=U) (fun p hp =>
    value_cost h ht hd hy (mem_filter.mp hp).2 (mem_filter.mp hp).1)
  rw [← mul_sum,← mul_sum] at hsum
  apply le_of_mul_le_mul_right _ (exp_pos y)
  calc
    _ = (value χ t y a - 1/8) * (d * exp y) := by ring
    _ ≤ (value χ t y a - 1/8) * ((gPhi q : ℝ) * (∑ p ∈ U, log (N p))) :=
      mul_le_mul_of_nonneg_left hw (le_of_not_ge he)
    _ = (gPhi q : ℝ) * ((value χ t y a - 1/8) * (∑ p ∈ U, log (N p))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsum hp).trans_eq (by unfold U; ring)

def mass (X : ℝ) (χ : Fn) (t y d : ℝ) : ℝ :=
  ∑ p ∈ shell X y d, cost χ t p

lemma units_cost [Fintype (GMod q)ˣ] (h : Twist q χ 0) (X t y d : ℝ) :
    (∑ a : (GMod q)ˣ,
      ∑ p ∈ (shell X y d).filter (fun z => gModMk q z = gModMk q (reprU a)), cost χ t p) ≤
        mass X χ t y d := by
  simp only [sum_filter, mass]
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  by_cases he : ∃ a : (GMod q)ˣ, gModMk q z = gModMk q (reprU a)
  · obtain ⟨a,ha⟩ := he
    rw [sum_eq_single_of_mem a (mem_univ _), ite_eq_left ha]
    intro b _ hb
    refine ite_eq_right ?_
    intro he
    rw [ha,reprU_eq,reprU_eq] at he
    exact hb (Units.ext he.symm)
  · simpa [not_exists.mp he] using nn h t z

lemma mass_nn (h : Twist q χ 0) (X t y d : ℝ) : 0 ≤ mass X χ t y d :=
  sum_nonneg fun z _ => nn h t z

theorem local_cost :
    ∀ᶠ L : ℝ in atTop, ∀ (q : G) (χ : Fn) (t : ℝ), Twist q χ 0 →
      N q ≤ L → |t| ≤ L ^ 10 →
      ∀ y X : ℝ, √L ≤ y → exp (2*y+width L) ≤ X →
      width L ≤ 24*y * (mass X χ t y (width L) + mass X χ t (2*y) (width L)) := by
  filter_upwards [shell_weight, eventually_ge_atTop 16] with L hL hl
  intro q χ t h hp ht y X hy hx
  have hL' : 1 ≤ L := by linarith
  have hy' : 1 ≤ y := (show 1 ≤ √L by simpa using sqrt_le_sqrt hL').trans hy
  have hd := width_pos (by linarith : 0 < L)
  let _ := fintypeGMod h.nz
  have h1 (v : ℝ) (hv : y ≤ v) (hv' : v ≤ 2*y) :
      width L * (∑ a : (GMod q)ˣ, (value χ t v (reprU a) - 1/8)) ≤
       (gPhi q : ℝ) * (6*v) * mass X χ t v (width L) := by
    rw [mul_sum]
    have hx' : exp (v + width L) ≤ X :=
      (exp_le_exp.mpr (by linarith : v + width L ≤ 2*y + width L)).trans hx
    refine (sum_le_sum fun a _ => class_cost h (width_small hl ht) (width_le hL')
      (hy'.trans hv) hd.le (reprU a)
        (hL q _ h.nz hp (reprU_cop a) v X (hy.trans hv) hx')).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (units_cost h X t v (width L))
      (mul_nonneg (by positivity) (by linarith))
  have h2 := mul_le_mul_of_nonneg_left (pair_value h t y) hd.le
  rw [mul_add] at h2
  have h3 := h2.trans (add_le_add (h1 y le_rfl (by linarith)) (h1 (2*y) (by linarith) le_rfl))
  have hφ : (0:ℝ) < gPhi q := by exact_mod_cast gPhi_pos h.nz
  have hn := mul_nonneg (mul_nonneg hφ.le (by linarith : 0 ≤ y))
    (mass_nn h X t y (width L))
  apply le_of_mul_le_mul_left _ hφ
  linarith

lemma pieces {q : G} {χ : Fn} (h : Twist q χ 0) (t X : ℝ) {d v : ℝ}
    (hd : 0 < d) (hv : 1 ≤ v) (s : Finset ℕ) :
    (∑ k ∈ s, mass X χ t (v*(k*d)) d) ≤ 4 * B2.twistLoss X Lf 0 χ 0 t := by
  let W (k : ℕ) := shell X (v*(k*d)) d
  have one {i j : ℕ} (hij : i < j) : Disjoint (W i) (W j) := by
    refine disjoint_left.mpr ?_
    intro z hzi hzj
    have hi := (mem_filter.mp hzi).2.2
    have hj := (mem_filter.mp hzj).2.1
    have hu : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hd.le)
      (by linarith : 0 ≤ v)
    linarith [mul_le_mul_of_nonneg_right hv hd.le]
  have hdis : (↑s : Set ℕ).PairwiseDisjoint W := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with he|he
    · exact one he
    · exact (one he).symm
  rw [← total]
  change (∑ k ∈ s, ∑ p ∈ W k, cost χ t p) ≤ _
  rw [← sum_biUnion hdis]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => nn h t z)
  intro z hz
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hz
  exact (mem_filter.mp hk).1

lemma harmonic {a b : ℕ} (ha : 0 < a) (hb : a ≤ b) :
    log b - log a ≤ ∑ k ∈ Ico a b, (1:ℝ)/k := by
  rw [← sum_Ico_sub (fun k : ℕ => log (k:ℝ)) hb]
  refine sum_le_sum ?_
  intro k hk
  have hk' : (0:ℝ) < k := by exact_mod_cast ha.trans_le (mem_Ico.mp hk).1
  push_cast
  rw [← log_div (by positivity) hk'.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  field_simp
  ring

lemma log_range {L d : ℝ} (hl : 4096 ≤ L) (hd : 0 < d) (hu : d ≤ 1) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ log L / 4 ≤ log b - log a ∧
      ∀ k ∈ Ico a b, √L ≤ k*d ∧ 2*(k*d)+d ≤ L := by
  have hL : 0 < L := by linarith
  have hs : 64 ≤ √L := by nlinarith [sq_sqrt hL.le, sqrt_nonneg L]
  have hv : 8*√L ≤ L := by nlinarith [sq_sqrt hL.le]
  let a := ⌈√L/d⌉₊
  let b := ⌈(L/4)/d⌉₊
  have ha : √L ≤ a*d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hb : L/4 ≤ b*d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have ht : a*d ≤ 2*√L := by
    have hh : (a:ℝ) < √L/d + 1 := Nat.ceil_lt_add_one (by positivity)
    have hw := mul_lt_mul_of_pos_right hh hd
    rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at hw
    linarith
  have ha' : (0:ℝ) < a := pos_of_mul_pos_left (by linarith : 0 < a*d) hd.le
  have hab : (a:ℝ) ≤ b := le_of_mul_le_mul_right (by linarith : a*d ≤ b*d) hd
  have hb' := ha'.trans_le hab
  refine ⟨a,b, by exact_mod_cast ha', by exact_mod_cast hab, ?_, ?_⟩
  · have hratio : √L / 8 ≤ b/(a:ℝ) := by
      apply (div_le_div_iff₀ (by norm_num) ha').mpr
      apply le_of_mul_le_mul_right _ hd
      nlinarith [mul_le_mul_of_nonneg_left ht (sqrt_nonneg L),sq_sqrt hL.le]
    have hlog := log_le_log (by positivity) hratio
    rw [log_div (by positivity) (by norm_num), log_div hb'.ne' ha'.ne', log_sqrt hL.le] at hlog
    have h8 := log_le_log (by norm_num : (0:ℝ) < 8^4) (by norm_num; exact hl : (8:ℝ)^4 ≤ L)
    rw [log_pow, Nat.cast_ofNat] at h8
    linarith
  · intro k hk
    obtain ⟨hk1,hk2⟩ := mem_Ico.mp hk
    refine ⟨ha.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk1) hd.le), ?_⟩
    have hkd : k*d < L/4 := (lt_div_iff₀ hd).mp (Nat.lt_ceil.mp hk2)
    linarith

end Radial
open Radial

theorem lowRadial :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ (q : G) (χ : Fn) (t : ℝ),
      Twist q χ 0 → N q ≤ log X → |t| ≤ log X ^ 10 →
      c * log (log X) ≤ B2.twistLoss X Lf 0 χ 0 t := by
  refine ⟨1/768, by norm_num, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually local_cost,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4096),
    eventually_gt_atTop 0] with X hw hL hX
  intro q χ t h hp ht
  let d := width (log X)
  have hd : 0 < d := width_pos (by linarith)
  obtain ⟨a,b,ha,hb,hlog,hr⟩ := log_range hL hd (width_le (by linarith))
  have hl : (∑ k ∈ Ico a b, (1:ℝ)/k) ≤
      24 * (∑ k ∈ Ico a b, (mass X χ t (1*(k*d)) d + mass X χ t (2*(k*d)) d)) := by
    rw [mul_sum]
    refine sum_le_sum ?_
    intro k hk
    obtain ⟨h1,h2⟩ := hr k hk
    have hx' : exp (2*(k*d)+d) ≤ X := (exp_le_exp.mpr h2).trans_eq (exp_log hX)
    have h3 := hw q χ t h hp ht (k*d) X h1 hx'
    have hk' : (0:ℝ) < k := by exact_mod_cast ha.trans_le (mem_Ico.mp hk).1
    rw [one_mul,div_le_iff₀ hk']
    apply le_of_mul_le_mul_right _ hd
    rw [one_mul]
    exact h3.trans_eq (by unfold d; ring)
  rw [sum_add_distrib] at hl
  have hA := pieces h t X hd (le_refl (1:ℝ)) (Ico a b)
  have hB := pieces h t X hd (by norm_num : (1:ℝ) ≤ 2) (Ico a b)
  linarith [harmonic ha hb]

end As05
