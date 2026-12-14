import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.MellinBundle
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.MellinCell

open Filter

namespace BilateralAnchor.Mellin

def gridK (N : ℕ) := 40000 * N ^ 120

instance (N : ℕ) [NeZero N] : NeZero (gridK N) := by
  unfold gridK
  infer_instance

noncomputable def gridδ (N : ℕ) := 40 * Real.log N / (gridK N : ℝ)

noncomputable def gridω (N : ℕ) := 2 * Real.pi / (40 * Real.log N)

noncomputable def gridBase (N : ℕ) := (N : ℝ) ^ (1/1000 : ℝ)

theorem gridBase_pow (N : ℕ) : gridBase N ^ (1000 : ℤ) = (N : ℝ) := by
  rw [gridBase, show (1000 : ℤ) = ((1000 : ℕ) : ℤ) by norm_num,
    zpow_natCast, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (N : ℝ))]
  norm_num

theorem gridBase_power (N m : ℕ) :
    (N : ℝ)^m = gridBase N ^ (1000 * (m : ℤ)) := by
  rw [zpow_mul, zpow_natCast, gridBase_pow]

theorem gridK_eq (N : ℕ) :
    (gridK N : ℝ) = 40000 * gridBase N ^ (120000 : ℤ) := by
  rw [gridK, Nat.cast_mul, Nat.cast_pow, gridBase_power]
  norm_num

theorem gridBase_lower (N : ℕ) :
    (N : ℝ) ^ (99 / 1000 : ℝ) = gridBase N ^ (99 : ℤ) := by
  rw [gridBase, show (99 : ℤ) = ((99 : ℕ) : ℤ) by norm_num, zpow_natCast,
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ (N : ℝ))]
  norm_num

theorem gridBase_bound (N : ℕ) :
    (N : ℝ) ^ (150 / 1000 : ℝ) = gridBase N ^ (150 : ℤ) := by
  rw [gridBase, show (150 : ℤ) = ((150 : ℕ) : ℤ) by norm_num, zpow_natCast,
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ (N : ℝ))]
  norm_num

end BilateralAnchor.Mellin

open Filter

namespace BilateralAnchor.Mellin

private theorem small_log_power (C : ℝ) (hc : 0 < C) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, C * (Real.log N)^m ≤ gridBase N := by
  have he := (isLittleO_log_rpow_rpow_atTop (m : ℝ)
    (show (0 : ℝ) < 1/1000 by norm_num)).bound (inv_pos.mpr hc)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he, eventually_ge_atTop 1] with N hn hN
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h' := Real.log_nonneg h
  simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h' m),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (1/1000))] at hn
  exact (le_inv_mul_iff₀ hc).mp hn

theorem grid_growth (C : ℝ) (hc : 0 < C) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ (N : ℝ) ∧ 20 ≤ Real.log N ∧
      2000000 ≤ gridBase N ∧ 1000 * Real.log N ≤ gridBase N ∧
      C * (1 + Real.log (2 * (N : ℝ)^100))^4 ≤ gridBase N / 4 := by
  have hlim : Tendsto gridBase atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/1000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 20), hlim.eventually (eventually_ge_atTop 2000000),
    small_log_power 1000 (by norm_num) 1,
    small_log_power (4*C*102^4) (by positivity) 4] with N hN hlog hp h1 h4
  change (2 : ℝ) ≤ N at hN
  change 20 ≤ Real.log N at hlog
  rw [pow_one] at h1
  refine ⟨hN, hlog, hp, h1, ?_⟩
  have h₂ : 1 + Real.log (2 * (N : ℝ)^100) ≤ 102 * Real.log N := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h₀ : 0 ≤ 1 + Real.log (2 * (N : ℝ)^100) := by
    have h := one_le_pow₀ (show (1 : ℝ) ≤ N by linarith) (n := 100)
    exact add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₂ 4) hc.le).trans ?_
  rw [mul_pow]
  linarith

end BilateralAnchor.Mellin

namespace BilateralAnchor.Mellin

/-- A nonnegative quantity bounded by a power of p. Integer exponents let
large fixed powers be checked with arithmetic on the exponents only. -/
def Power (p x : ℝ) (a : ℤ) : Prop := 0 ≤ x ∧ x ≤ p^a

namespace Power

variable {p x y : ℝ} {a b : ℤ}

theorem weaken (hx : Power p x a) (hp : 1 ≤ p) (hab : a ≤ b) : Power p x b :=
  ⟨hx.1, hx.2.trans (zpow_le_zpow_right₀ hp hab)⟩

theorem self (hp : 0 < p) (a : ℤ) : Power p (p^a) a := ⟨by positivity, le_rfl⟩

theorem first (h : 0 ≤ x) (h' : x ≤ p) : Power p x 1 := ⟨h, by simpa using h'⟩

theorem mul (hx : Power p x a) (hy : Power p y b) (hp : 0 < p) :
    Power p (x * y) (a+b) := by
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  rw [zpow_add₀ hp.ne']
  exact mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)

theorem pow (hx : Power p x a) (m : ℕ) : Power p (x ^ m) (a * m) := by
  refine ⟨pow_nonneg hx.1 _, ?_⟩
  rw [zpow_mul, zpow_natCast]
  exact pow_le_pow_left₀ hx.1 hx.2 _

theorem div (hx : Power p x a) (hp : 0 < p) (hy : p^b ≤ y) : Power p (x / y) (a-b) := by
  have h : 0 < p^b := by positivity
  refine ⟨div_nonneg hx.1 (h.le.trans hy), ?_⟩
  rw [zpow_sub₀ hp.ne']
  exact div_le_div₀ (hx.1.trans hx.2) hx.2 h hy

theorem add (hx : Power p x a) (hy : Power p y b) (hp : 2 ≤ p)
    (c : ℤ) (ha : a < c) (hb : b < c) : Power p (x+y) c := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 1 ≤ p := by linarith
  refine ⟨add_nonneg hx.1 hy.1, ?_⟩
  refine (add_le_add (hx.weaken hp₁ (show a ≤ c-1 by omega)).2
    (hy.weaken hp₁ (show b ≤ c-1 by omega)).2).trans ?_
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ p^(c-1))).trans_eq
    (by rw [← zpow_one_add₀ hp₀.ne', show 1 + (c - 1) = c by omega])

end Power

theorem power_cost {p T R ω : ℝ} {m w K : ℕ}
    (hp : 2000000 ≤ p) (hm : m ≤ 10) (hK : Power p K 120001)
    (hw : Power p (w / (K : ℝ)) (-899))
    (hT : Power p T 2001) (hR : p^(90000 : ℤ) ≤ R) (hω : Power p (2 + ω⁻¹) 1) :
    (2 ^ m : ℝ)^2 *
      (p^(1001 : ℤ) * (fullCost m w K p T R * K) +
      (p^(1001 : ℤ))^2 * (mixedCost m w K p T R (p^(-48 : ℤ))
        (p^(-10000 : ℤ)) ω * K)) ≤ K * p^(150 : ℤ) := by
  have h0 : 0 < p := by linarith
  have h1 : 1 ≤ p := by linarith
  have h2 : 2 ≤ p := by linarith
  have hc (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2000000) : Power p x 1 :=
    Power.first hx (hx'.trans hp)
  have h8 := hc 8 (by norm_num) (by norm_num)
  have h32 := hc 32 (by norm_num) (by norm_num)
  have h36 := hc 36 (by norm_num) (by norm_num)
  have hA := Power.first h0.le le_rfl
  have hR' : p^(180000 : ℤ) ≤ R^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hR 2)
    rw [show (180000 : ℤ) = 90000 * ((2 : ℕ) : ℤ) by norm_num, zpow_mul, zpow_natCast]
  have ht := (hT.pow m).weaken h1 (show 2001 * (m : ℤ) ≤ 20010 by omega)
  have ha := (hA.pow m).weaken h1 (show 1 * (m : ℤ) ≤ 10 by omega)
  have tail := (((h36.mul hK h0).mul (ht.pow 2) h0).div h0 hR')
  have hf : Power p (fullCost m w K p T R) (-875) :=
    ((h8.mul (ha.pow 2) h0).mul hw h0).add tail h2 _ (by norm_num) (by norm_num)
  have hE := Power.self h0 (-48)
  have hG := Power.self h0 (-10000)
  have u := (h8.mul (((hE.mul hG h0).mul ha h0).pow 2) h0).mul hw h0
  have v := ((h32.mul (((hE.mul hA h0).mul ha h0).pow 2) h0).mul
    (hw.pow 2) h0).mul (hω.pow 2) h0
  have hmixed : Power p (mixedCost m w K p T R (p^(-48 : ℤ)) (p^(-10000 : ℤ)) ω)
      (-1865) := (u.add v h2 (-1866) (by norm_num) (by norm_num)).add tail h2 _
        (by norm_num) (by norm_num)
  have hc' := hc ((2^m : ℝ)^2) (by positivity) (by
    refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm)
      2).trans ?_
    norm_num)
  have hu := Power.self h0 1001
  have hb := hc'.mul ((hu.mul hf h0).add ((hu.pow 2).mul hmixed h0) h2 140
    (by norm_num) (by norm_num)) h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hb.weaken h1 (show (1 : ℤ) + 140 ≤ 150 by norm_num)).2 (Nat.cast_nonneg K))
  exact le_of_eq (by ring)

end BilateralAnchor.Mellin

open Finset

namespace BilateralAnchor.Mellin

theorem total_buckets {N : ℕ} (hN : (2 : ℝ) ≤ N)
    {ι : Type*} [Fintype ι] (hm : Fintype.card ι ≤ 10) (u : ι → ℝ)
    (hu : ∀ i, 1 ≤ u i) (hy : ∀ i, u i ≤ (N : ℝ)^2) :
    (∑ i, bucket (gridδ N) (u i)) < gridK N := by
  have hlog := Real.log_pos (show 1 < (N : ℝ) by linarith)
  have hk : (100 : ℝ) < gridK N := by
    have hn : 0 < N := Nat.cast_pos.mp (show (0 : ℝ) < N by linarith)
    have he : 40000 ≤ gridK N := Nat.le_mul_of_pos_right _ (pow_pos hn 120)
    exact_mod_cast (lt_of_lt_of_le (by decide : 100 < 40000) he)
  have hk' : 0 < (gridK N : ℝ) := by linarith
  have hd : 0 < gridδ N := by unfold gridδ; positivity
  have he : gridδ N * gridK N = 40 * Real.log N := by
    rw [gridδ, div_mul_cancel₀ _ hk'.ne']
  have hi (i : ι) : (bucket (gridδ N) (u i) : ℝ) ≤ (gridK N : ℝ) / 20 + 1 := by
    have hg := (bucket_gap hd (hu i)).2
    have hx := Real.log_le_log (by linarith [hu i] : 0 < u i) (hy i)
    rw [Real.log_pow] at hx
    push_cast at hx
    apply le_of_mul_le_mul_left _ hd
    linarith
  have hp : ((∑ i, bucket (gridδ N) (u i) : ℕ) : ℝ) < (gridK N : ℝ) := by
    rw [Nat.cast_sum]
    refine lt_of_le_of_lt (sum_le_sum fun i _ => hi i) ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    have hm' : (Fintype.card ι : ℝ) ≤ 10 := by exact_mod_cast hm
    exact (mul_le_mul_of_nonneg_right hm' (by positivity)).trans_lt (by linarith)
  exact_mod_cast hp

theorem grid_frequency {N : ℕ} (hl : 20 ≤ Real.log N)
    (hp : 1000 * Real.log N ≤ gridBase N) (hk : 0 < (gridK N : ℝ)) :
    0 < gridδ N ∧ 0 < gridω N ∧ gridω N ≤ 1 ∧
    gridω N * gridδ N = 2 * Real.pi / gridK N ∧
    Power (gridBase N) (2 + (gridω N)⁻¹) 1 := by
  have hlog : 0 < Real.log N := by linarith
  unfold gridδ gridω
  refine ⟨by positivity, by positivity, ?_, ?_, Power.first (by positivity) ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith [Real.pi_lt_four]
  · field_simp
  · rw [inv_div]
    suffices h : 40 * Real.log N / (2 * Real.pi) ≤ 40 * Real.log N by linarith
    exact div_le_self (by positivity) (by linarith [Real.pi_gt_three])

theorem grid_round_allowance {N : ℕ} (hl : 20 ≤ Real.log N)
    (hp : 1000 * Real.log N ≤ gridBase N)
    (ho : 0 < gridω N) (ho' : gridω N ≤ 1) :
    (N : ℝ)^2 * ((1 + gridω N * (N : ℝ)^90) * gridδ N) ≤
      gridBase N ^ (-10000 : ℤ) := by
  have h0 : 0 < gridBase N := by linarith
  have h1 : 1 ≤ gridBase N := by linarith
  have hk : gridBase N ^ (120000 : ℤ) ≤ (gridK N : ℝ) := by
    rw [gridK_eq]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hδ : Power (gridBase N) (gridδ N) (1-120000) :=
    (Power.first (by linarith : 0 ≤ 40 * Real.log N) (by linarith : 40 * Real.log N ≤ gridBase N)).div h0 hk
  have hω := Power.first ho.le (ho'.trans h1)
  have ht := hω.mul (Power.self h0 90000) h0
  have hs := (Power.first zero_le_one h1).add ht (by linarith) 90002
    (by norm_num) (by norm_num)
  rw [gridBase_power N 2, gridBase_power N 90]
  exact (((Power.self h0 2000).mul (hs.mul hδ h0) h0).weaken h1 (by norm_num)).2

theorem grid_prime_allowance {N : ℕ} {C : ℝ} (hc : 0 < C)
    (_hN : 2 ≤ (N : ℝ)) (hl : 20 ≤ Real.log N) (hp : 1000 * Real.log N ≤ gridBase N)
    (hb : C * (1 + Real.log (2 * (N : ℝ)^100))^4 ≤ gridBase N / 4) :
    gridBase N ^ (-10000 : ℤ) + (2 + 2 * Real.log ((N : ℝ)^2)) ≤ gridBase N ∧
    gridBase N ^ (-48 : ℤ) ≤ gridBase N ∧
    C * (1 + Real.log (2 * (N : ℝ)^100))^4 + 2 * gridBase N ^ (-10000 : ℤ) ≤ gridBase N ∧
    C * ((N : ℝ) ^ (99 / 1000 : ℝ)) ^ (-(1/2) : ℝ) *
      (1 + Real.log (2 * (N : ℝ)^100))^4 + 2 * gridBase N ^ (-10000 : ℤ) ≤
      gridBase N ^ (-48 : ℤ) := by
  have h0 : 0 < gridBase N := by linarith
  have h1 : 1 ≤ gridBase N := by linarith
  have hsmall (a : ℤ) (ha : a ≤ 0) : gridBase N ^ a ≤ 1 := by
    simpa using zpow_le_zpow_right₀ h1 ha
  have hs := hsmall (-10000) (by decide)
  refine ⟨?_, (hsmall _ (by decide)).trans h1, by linarith, ?_⟩
  · rw [Real.log_pow]
    push_cast
    linarith
  have hx : ((N : ℝ) ^ (99 / 1000 : ℝ)) ^ (-(1/2) : ℝ) ≤ gridBase N ^ (-49 : ℤ) := by
    rw [gridBase_lower, ← Real.rpow_intCast_mul h0.le]
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have h' := mul_le_mul_of_nonneg_left hx (show 0 ≤ C * (1 + Real.log (2 * (N:ℝ)^100))^4 by
    positivity)
  have h'' := mul_le_mul_of_nonneg_right hb (show 0 ≤ gridBase N ^ (-49 : ℤ) by positivity)
  have he : gridBase N * gridBase N ^ (-49 : ℤ) = gridBase N ^ (-48 : ℤ) := by
    rw [← zpow_one_add₀ h0.ne']
    norm_num
  have hg : gridBase N ^ (-10000 : ℤ) ≤ gridBase N ^ (-49 : ℤ) :=
    zpow_le_zpow_right₀ h1 (by decide)
  have hh := mul_le_mul_of_nonneg_right (show 4 ≤ gridBase N by linarith)
    (show 0 ≤ gridBase N ^ (-49 : ℤ) by positivity)
  linarith [show 0 ≤ gridBase N ^ (-49 : ℤ) by positivity]

end BilateralAnchor.Mellin

open Filter Finset

namespace BilateralAnchor.Mellin

private theorem log_mesh_frequency {N : ℕ} (hn : (2 : ℝ) ≤ N) {t : ℝ} (ht : |t| ≤ (N : ℝ)^2)
    (ho : gridω N ≤ 1) :
    |t| + gridω N * (N : ℝ)^90 ≤ 8 * ((N : ℝ)^100)^3 := by
  have h1 : (1 : ℝ) ≤ N := by linarith
  rw [← pow_mul]
  have h₂ : |t| ≤ (N : ℝ)^(100*3) := ht.trans (pow_le_pow_right₀ h1 (by decide))
  have h₃ : gridω N * (N : ℝ)^90 ≤ (N : ℝ)^(100*3) :=
    (mul_le_of_le_one_left (by positivity) ho).trans (pow_le_pow_right₀ h1 (by decide))
  exact (add_le_add h₂ h₃).trans (by
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

set_option maxRecDepth 4000 in
theorem grid_final :
    ∀ᶠ N : ℕ in atTop,
    ∀ [NeZero N] {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
      (χ : DirichletCharacter ℂ q) (l u : ι → ℝ) (t : ℝ) (w : ℕ) (Z : Finset (ZMod (gridK N))),
      Fintype.card ι ≤ 10 → (q : ℝ) ≤ (N : ℝ)^100 → |t| ≤ (N : ℝ)^2 →
      (∀ i, (N : ℝ)^(99/1000 : ℝ) ≤ l i) → (∀ i, l i ≤ u i) → (∀ i, u i ≤ (N : ℝ)^2) →
      w ≤ gridK N → Real.exp (gridδ N * w) ≤ 2 →
      (w : ℝ) / gridK N ≤ gridBase N ^ (-899 : ℤ) →
      (∀ z ∈ Z, z.val + w ≤ gridK N) →
      (∀ z ∈ Z, Real.exp (gridδ N * z.val) ≤ gridBase N ^ (1001 : ℤ)) →
      (∑ z ∈ Z, ‖slide (bundle (fun i => primeGrid χ (gridK N) (gridδ N) t (l i) (u i)))
          (segment (gridK N) w 0) z -
        slide (bundle (fun i => mainGrid χ (gridK N) (gridδ N) t (l i) (u i)))
          (segment (gridK N) w 0) z‖ ^ 2) ≤
        gridK N * ((N : ℝ) ^ (150/1000 : ℝ)) := by
  obtain ⟨C,hc,h⟩ := grid_bound_grh
  filter_upwards [grid_growth C hc] with N hN
  obtain ⟨hn,hlog,hp,hp',hc'⟩ := hN
  intro _ q _ ι _ _ χ l u t w Z hm hq ht hl hlu hy hw hs hw' hz hu
  have h0 : 0 < gridBase N := by linarith only [hp]
  have h1 : 1 ≤ gridBase N := by linarith only [hp]
  have hn1 : (1 : ℝ) ≤ N := by linarith only [hn]
  have hX : 2 ≤ (N : ℝ)^100 :=
    hn.trans (le_self_pow₀ hn1 (by decide))
  have hY : (N : ℝ)^2 ≤ 2 * (N : ℝ)^100 :=
    (pow_le_pow_right₀ hn1 (by decide : 2 ≤ 100)).trans
      (le_mul_of_one_le_left (by positivity) one_le_two)
  have hL : 2 ≤ (N : ℝ)^(99/1000 : ℝ) := by
    rw [gridBase_lower]
    exact (show 2 ≤ gridBase N by linarith only [hp]).trans
      ((zpow_one (gridBase N)).symm.le.trans (zpow_le_zpow_right₀ h1 (by decide)))
  have hL' : 1 ≤ Real.log ((N : ℝ)^(99/1000 : ℝ)) := by
    rw [Real.log_rpow (by positivity)]
    linarith only [hlog]
  have hk := total_buckets hn hm u
    (fun i => one_le_two.trans (hL.trans ((hl i).trans (hlu i)))) hy
  obtain ⟨hd,ho,ho',hω,ho''⟩ := grid_frequency hlog hp' (Nat.cast_pos.mpr (NeZero.pos (gridK N)))
  have hR : 0 < (N : ℝ)^90 := by positivity
  have ht' := log_mesh_frequency hn ht ho'
  have hG := grid_round_allowance hlog hp' ho ho'
  obtain ⟨hA,he,hA',he'⟩ := grid_prime_allowance hc hn hlog hp' hc'
  have hall := h (K := gridK N) (w := w) (δ := gridδ N) (ω := gridω N)
    (R := (N : ℝ)^90) (U := gridBase N ^ (1001 : ℤ)) (A := gridBase N)
    (E := gridBase N ^ (-48 : ℤ)) (G := gridBase N ^ (-10000 : ℤ))
    χ l u ((N : ℝ)^100) ((N : ℝ)^(99/1000 : ℝ)) ((N : ℝ)^2) t hX hL hL' hY hq ht' hl hlu hy hk hd ho hω hR h1
    hw hs Z hz (by positivity : 0 ≤ gridBase N ^ (1001 : ℤ)) hu hG hA he hA' he'
  have hk' : Power (gridBase N) (gridK N) 120001 := by
    rw [gridK_eq]
    refine ⟨by positivity, ?_⟩
    rw [show (120001 : ℤ) = 1 + 120000 by norm_num, zpow_one_add₀ h0.ne']
    exact mul_le_mul_of_nonneg_right (by linarith only [hp]) (by positivity)
  have hT : Power (gridBase N) (2 * (N : ℝ)^2) 2001 := by
    rw [gridBase_power N 2]
    refine ⟨by positivity, ?_⟩
    rw [show (2001 : ℤ) = 1 + 2000 by norm_num, zpow_one_add₀ h0.ne']
    exact mul_le_mul_of_nonneg_right (by linarith only [hp]) (by positivity)
  have hr : gridBase N ^ (90000 : ℤ) ≤ (N : ℝ)^90 := by
    rw [gridBase_power N 90]
    exact le_rfl
  rw [gridBase_bound]
  exact hall.trans (power_cost hp hm hk' ⟨by positivity, hw'⟩ hT hr ho'')

end BilateralAnchor.Mellin

open Finset

namespace BilateralAnchor.Mellin

noncomputable def startCells (N : ℕ) [NeZero N] (x : ℕ) : Finset (ZMod (gridK N)) :=
  univ.filter fun z => Real.log x ≤ gridδ N * z.val ∧
    gridδ N * z.val < Real.log ((x : ℝ) + 1)

variable {N : ℕ} [NeZero N]

theorem mem_startCells {x : ℕ} {z : ZMod (gridK N)} :
    z ∈ startCells N x ↔ Real.log x ≤ gridδ N * z.val ∧
      gridδ N * z.val < Real.log ((x : ℝ) + 1) := by
  simp [startCells]

theorem gridδ_pos (hn : 2 ≤ (N : ℝ)) : 0 < gridδ N := by
  have h := Real.log_pos (show 1 < (N : ℝ) by linarith)
  unfold gridδ
  exact div_pos (by positivity) (Nat.cast_pos.mpr (NeZero.pos _))

theorem gridδ_total (N : ℕ) [NeZero N] : gridδ N * gridK N = 40 * Real.log N := by
  rw [gridδ, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _))]

theorem gridδ_small (hn : 2 ≤ (N : ℝ)) : gridδ N ≤ 1/(4 * (N : ℝ)) := by
  rw [gridδ, div_le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos _)) (by positivity), gridK, Nat.cast_mul, Nat.cast_pow]
  have hb : (N : ℝ)^2 ≤ (N : ℝ)^120 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (N : ℝ))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg N)]

omit [NeZero N] in
private theorem upper_start (hn : 2 ≤ (N : ℝ)) {x : ℕ} (hxn : x ≤ N) :
    Real.log ((x : ℝ)+1) ≤ 2 * Real.log N := by
  have hx : (x : ℝ) ≤ N := by exact_mod_cast hxn
  have h := Real.log_le_log (show 0 < (x : ℝ)+1 by positivity)
    (show (x : ℝ)+1 ≤ (N : ℝ)^2 by nlinarith)
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

theorem startCells_nowrap (hn : 2 ≤ (N : ℝ)) {x w : ℕ} (hxn : x ≤ N)
    (hw : Real.exp (gridδ N * w) ≤ 2) {z : ZMod (gridK N)} (hz : z ∈ startCells N x) :
    z.val + w < gridK N := by
  have hlog := Real.log_pos (show 1 < (N : ℝ) by linarith)
  have hx := (mem_startCells.mp hz).2.trans_le (upper_start hn hxn)
  have h' := (Real.le_log_iff_exp_le (by positivity : 0 < (N : ℝ))).mpr (hw.trans hn)
  suffices h : ((z.val + w : ℕ) : ℝ) < gridK N by exact_mod_cast h
  rw [Nat.cast_add]
  apply lt_of_mul_lt_mul_left _ (gridδ_pos hn).le
  rw [gridδ_total]
  linarith

theorem startCells_exp {x : ℕ} {z : ZMod (gridK N)} (hz : z ∈ startCells N x) :
    (x : ℝ) ≤ Real.exp (gridδ N * z.val) ∧ Real.exp (gridδ N * z.val) < (x : ℝ) + 1 := by
  obtain ⟨h₁,h₂⟩ := mem_startCells.mp hz
  exact ⟨Real.le_exp_of_log_le h₁, (Real.lt_log_iff_exp_lt (by positivity)).mp h₂⟩

theorem startCells_disjoint {x y : ℕ} (hne : x ≠ y) :
    Disjoint (startCells N x) (startCells N y) := by
  rw [disjoint_left]
  intro z hx hy
  obtain ⟨hx₁,hx₂⟩ := startCells_exp hx
  obtain ⟨hy₁,hy₂⟩ := startCells_exp hy
  rcases lt_or_gt_of_ne hne with h | h
  · have hxy : (x : ℝ) + 1 ≤ y := by exact_mod_cast Nat.succ_le_iff.mpr h
    linarith
  · have hyx : (y : ℝ) + 1 ≤ x := by exact_mod_cast Nat.succ_le_iff.mpr h
    linarith

omit [NeZero N] in
private theorem log_advance {x : ℕ} (hx : 0 < x) (hxn : x ≤ N) :
    1 / (2 * (N : ℝ)) ≤ Real.log ((x : ℝ) + 1) - Real.log x := by
  have hx' : 0 < (x : ℝ) := Nat.cast_pos.mpr hx
  have h : (x : ℝ) + 1 ≤ 2 * N := by
    exact_mod_cast (show x + 1 ≤ 2 * N by omega)
  refine (one_div_le_one_div_of_le (by positivity) h).trans ?_
  have hd := Real.log_le_sub_one_of_pos
    (by positivity : 0 < (x : ℝ) / ((x : ℝ)+1))
  rw [Real.log_div hx'.ne' (by positivity)] at hd
  have he : (x : ℝ) / ((x : ℝ)+1) + 1/((x : ℝ)+1) = 1 := by
    rw [← add_div, div_self (by positivity)]
  linarith

theorem startCells_card (hn : 2 ≤ (N : ℝ)) {x : ℕ} (hx : 0 < x) (hxn : x ≤ N) :
    (gridK N : ℝ) / (160 * N * Real.log N) ≤ ((startCells N x).card : ℝ) := by
  let a := ⌈Real.log x / gridδ N⌉₊
  let b := ⌈Real.log ((x : ℝ) + 1) / gridδ N⌉₊
  have hd := gridδ_pos hn
  have hlog := Real.log_pos (show 1 < (N : ℝ) by linarith)
  have hk (n : ℕ) (h : n ∈ Ico a b) : n < gridK N := by
    have he := (lt_div_iff₀ hd).mp (Nat.lt_ceil.mp (mem_Ico.mp h).2)
    suffices h' : (n : ℝ) < gridK N by exact_mod_cast h'
    apply lt_of_mul_lt_mul_left _ hd.le
    rw [gridδ_total]
    linarith [upper_start hn hxn]
  have hc : (Ico a b).card ≤ (startCells N x).card := by
    refine card_le_card_of_injOn (fun n => (n : ZMod (gridK N))) ?_ ?_
    · intro n h
      change (n : ZMod (gridK N)) ∈ startCells N x
      rw [mem_startCells, ZMod.val_natCast_of_lt (hk n h)]
      obtain ⟨hl,hu⟩ := mem_Ico.mp h
      constructor
      · rw [mul_comm]
        exact (div_le_iff₀ hd).mp (Nat.ceil_le.mp hl)
      · rw [mul_comm]
        exact (lt_div_iff₀ hd).mp (Nat.lt_ceil.mp hu)
    · intro n hn' m hm' he
      exact ((ZMod.val_natCast_of_lt (hk n hn')).symm.trans
        (congrArg ZMod.val he)).trans (ZMod.val_natCast_of_lt (hk m hm'))
  rw [Nat.card_Ico] at hc
  refine le_trans ?_ (Nat.cast_le.mpr hc)
  have hxa : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have ha : (a : ℝ) < Real.log x / gridδ N + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hxa) hd.le)
  have hb : Real.log ((x : ℝ)+1) / gridδ N ≤ b := Nat.le_ceil _
  have hab : (b : ℝ) ≤ ((b-a : ℕ) : ℝ) + a := by
    exact_mod_cast (show b ≤ b - a + a by omega)
  apply le_of_mul_le_mul_left _ hd
  have hid : gridδ N * ((gridK N : ℝ) / (160 * N * Real.log N)) = 1 / (4*N) := by
    rw [← mul_div_assoc, gridδ_total]
    field_simp
    ring
  rw [hid]
  have ha' := (lt_div_iff₀ hd).mp (show (a : ℝ) - 1 < Real.log x / gridδ N by linarith)
  have hb' := (div_le_iff₀ hd).mp hb
  have hal := mul_le_mul_of_nonneg_left hab hd.le
  have hs := gridδ_small hn
  have hl := log_advance hx hxn
  rw [show (1 : ℝ)/(2*N) = 2 * (1/(4*N)) by ring] at hl
  linarith

end BilateralAnchor.Mellin

open Finset

namespace BilateralAnchor.Mellin

variable {N : ℕ} [NeZero N] {ι : Type*}

theorem start_good (hn : 2 ≤ (N : ℝ)) (X : Finset ℕ)
    (hX : ∀ x ∈ X, 0 < x ∧ x ≤ N)
    (J : Finset ι) (F : ι → ZMod (gridK N) → ℂ) (B D : ℝ) (hb : 0 ≤ B)
    (hmean : ∀ i ∈ J, ∑ z ∈ X.biUnion (startCells N), ‖F i z‖ ^ 2 ≤ gridK N * D) :
    ∃ S ⊆ X, (S.card : ℝ) * B ^ 2 ≤ 160 * N * Real.log N * J.card * D ∧
      ∀ x ∈ X, x ∉ S → ∃ z ∈ startCells N x, ∀ i ∈ J, ‖F i z‖ < B := by
  classical
  let S := X.filter fun x => ¬ ∃ z ∈ startCells N x, ∀ i ∈ J, ‖F i z‖ < B
  have hS : S ⊆ X := filter_subset _ _
  refine ⟨S, hS, ?_, ?_⟩
  · let Z := X.biUnion (startCells N)
    let H (z : ZMod (gridK N)) := ∑ i ∈ J, ‖F i z‖ ^ 2
    have hu : ∑ z ∈ Z, H z ≤ J.card * ((gridK N : ℝ) * D) := by
      unfold H
      rw [sum_comm]
      simpa only [nsmul_eq_mul] using
        (sum_le_card_nsmul _ _ _ hmean)
    have hlo (x : ℕ) (hx : x ∈ S) (z : ZMod (gridK N)) (hz : z ∈ startCells N x) :
        B^2 ≤ H z := by
      have h := (mem_filter.mp hx).2
      push Not at h
      obtain ⟨i,hi,he⟩ := h z hz
      exact (pow_le_pow_left₀ hb he 2).trans (single_le_sum
        (f := fun i => ‖F i z‖ ^ 2) (fun _ _ => sq_nonneg _) hi)
    have hl (x : ℕ) (hx : x ∈ S) :
        gridK N / (160 * N * Real.log N) * B^2 ≤ ∑ z ∈ startCells N x, H z := by
      obtain ⟨h1,h2⟩ := hX x (hS hx)
      refine (mul_le_mul_of_nonneg_right (startCells_card hn h1 h2) (sq_nonneg _)).trans ?_
      simpa only [sum_const, nsmul_eq_mul] using (sum_le_sum (hlo x hx))
    have hs := sum_le_sum hl
    have hd : (↑S : Set ℕ).PairwiseDisjoint (startCells N) :=
      fun _ _ _ _ hne => startCells_disjoint hne
    rw [sum_const, nsmul_eq_mul, ← sum_biUnion hd] at hs
    have hsub : S.biUnion (startCells N) ⊆ Z := by
      intro z hz
      obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
      exact mem_biUnion.mpr ⟨x,hS hx,hz⟩
    have htot := hs.trans ((sum_le_sum_of_subset_of_nonneg hsub
      (fun z _ _ => sum_nonneg (fun _ _ => sq_nonneg _))).trans hu)
    have hlog := Real.log_pos (show 1 < (N : ℝ) by linarith only [hn])
    have hK : 0 < (gridK N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    apply le_of_mul_le_mul_left _ (show 0 < gridK N / (160 * N * Real.log N) by positivity)
    refine le_trans ?_ (htot.trans_eq (by field_simp))
    exact le_of_eq (by ring)
  · intro x hx hx'
    by_contra h
    exact hx' (mem_filter.mpr ⟨hx,h⟩)

end BilateralAnchor.Mellin
