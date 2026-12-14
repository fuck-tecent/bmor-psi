import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIEnergy

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Filter
open scoped Classical
noncomputable section

-- Basic Fourier / wave / near-integer helpers

def NearInteger (D x : ℝ) : Prop := ∃ a : ℤ, |x - a| ≤ D

def phaseDot (z : ℤ × ℤ) (t : ℝ × ℝ) : ℝ := (z.1 : ℝ) * t.1 + (z.2 : ℝ) * t.2

def fourier (f : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  ∑' z : ℤ × ℤ, f z * wave ((z.1 : ℝ) * x + (z.2 : ℝ) * y)

lemma wave_unit (t : ℝ) : ‖wave t‖ = 1 := by
  unfold wave
  have h : 2 * ↑Real.pi * Complex.I * ↑t = ↑(2 * Real.pi * t) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma wave_int (k : ℤ) : wave (k : ℝ) = 1 := by
  unfold wave
  have h : 2 * ↑Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma wave_neg (t : ℝ) : wave (-t) = starRingEnd ℂ (wave t) := by
  unfold wave
  have h1 : 2 * ↑Real.pi * Complex.I * ↑(-t) = ↑(-(2 * Real.pi * t)) * Complex.I := by push_cast; ring
  have h2 : 2 * ↑Real.pi * Complex.I * ↑t = ↑(2 * Real.pi * t) * Complex.I := by push_cast; ring
  rw [h1, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

lemma wave_chord (t : ℝ) : 4 * |t - round t| ≤ ‖wave t - 1‖ := by
  set u := t - round t
  have hu : |u| ≤ 1 / 2 := abs_sub_round t
  have hw : wave t = wave u := by
    have ht : t = u + (round t : ℝ) := by dsimp [u]; ring
    rw [ht, wave_add, wave_int, mul_one]
  rw [hw]
  have hnorm : ‖wave u - 1‖ = 2 * |Real.sin (Real.pi * u)| := by
    have hdiff : wave u - 1 = wave (u / 2) * (wave (u / 2) - wave (-(u / 2))) := by
      rw [mul_sub, ← wave_add, ← wave_add]
      have h1 : u / 2 + u / 2 = u := by ring
      have h2 : u / 2 + -(u / 2) = 0 := by ring
      rw [h1, h2, show wave 0 = 1 by unfold wave; simp]
    have hsin : wave (u / 2) - wave (-(u / 2)) = 2 * Complex.I * ↑(Real.sin (Real.pi * u)) := by
      unfold wave
      have h1 : 2 * ↑Real.pi * Complex.I * ↑(u / 2) = ↑(Real.pi * u) * Complex.I := by push_cast; ring
      have h2 : 2 * ↑Real.pi * Complex.I * ↑(-(u / 2)) = ↑(-(Real.pi * u)) * Complex.I := by push_cast; ring
      rw [h1, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [hdiff, hsin, norm_mul, wave_unit, one_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hpi : 0 < Real.pi := Real.pi_pos
  have harg : |Real.pi * u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hpi]
    nlinarith
  have hsin_ge : 2 / Real.pi * |Real.pi * u| ≤ Real.sin |Real.pi * u| :=
    Real.mul_le_sin (abs_nonneg _) harg
  have habs_sin : |Real.sin (Real.pi * u)| = Real.sin |Real.pi * u| := by
    rcases le_total 0 (Real.pi * u) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
        (by rw [abs_of_nonneg h] at harg; linarith))]
    · have hneg : 0 ≤ -(Real.pi * u) := by linarith
      have hsn : 0 ≤ Real.sin (-(Real.pi * u)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hneg (by rw [abs_of_nonpos h] at harg; linarith)
      rw [abs_of_nonpos h, ← abs_neg (Real.sin (Real.pi * u)), ← Real.sin_neg, abs_of_nonneg hsn]
  rw [habs_sin, abs_mul, abs_of_pos hpi]
  rw [abs_mul, abs_of_pos hpi] at hsin_ge
  have hmul : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp
  rw [hmul] at hsin_ge
  linarith

-- Fourth moment of congruence multiplicity (from Ogp12FiWeighted/FourthMoment.lean)

def simultaneous (Y : ℝ) (S : Finset ℕ) (c : ℕ → ℕ) : Finset ℕ :=
  (Icc 1 ⌊Y⌋₊).filter fun n => ∀ q ∈ S, n % q = c q % q

lemma simultaneous_bound {Y : ℝ} (S : Finset ℕ) (c : ℕ → ℕ) {d : ℕ} (hd : 0 < d)
    (hdy : (d : ℝ) ≤ Y) (hl : ∀ n m, (∀ q ∈ S, Nat.ModEq q n m) → Nat.ModEq d n m) :
    ((simultaneous Y S c).card : ℝ) ≤ 2 * Y / d := by
  have h : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hc : (simultaneous Y S c).card ≤ ⌊Y⌋₊ / d + 1 := by
    rw [← card_range (⌊Y⌋₊ / d + 1)]
    refine card_le_card_of_injOn (fun n => n / d) ?_ ?_
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
    · intro n hn m hm he
      have he' : n % d = m % d := hl n m fun q hq =>
        ((mem_filter.mp hn).2 q hq).trans ((mem_filter.mp hm).2 q hq).symm
      change n / d = m / d at he
      have hc := Nat.div_add_mod n d
      rw [he, he', Nat.div_add_mod] at hc
      exact hc.symm
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_add, Nat.cast_one, two_mul, add_div]
  exact add_le_add (Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le (h.le.trans hdy)) h.le))
    ((one_le_div h).mpr hdy)

def common (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ := (t.1.1.lcm t.1.2).lcm (t.2.1.lcm t.2.2)

def quad (Q : Finset ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (Q ×ˢ Q) ×ˢ (Q ×ˢ Q)

def matchFour (c : ℕ → ℕ) (n : ℕ) (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  (hits c n t.1.1 * hits c n t.1.2) * (hits c n t.2.1 * hits c n t.2.2)

lemma common_range {Y : ℝ} {R : ℕ} (hr : (R : ℝ) ^ 4 ≤ Y)
    {Q : Finset ℕ} (hs : Q ⊆ Icc 1 R) {t : (ℕ × ℕ) × (ℕ × ℕ)} (ht : t ∈ quad Q) :
    common t ∈ Icc 1 ⌊Y⌋₊ := by
  have hpair {p : ℕ × ℕ} (hp : p ∈ Q ×ˢ Q) : 1 ≤ p.1.lcm p.2 ∧ p.1.lcm p.2 ≤ R ^ 2 := by
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    obtain ⟨ha, ha'⟩ := mem_Icc.mp (hs ha)
    obtain ⟨hb, hb'⟩ := mem_Icc.mp (hs hb)
    exact ⟨Nat.lcm_pos ha hb, (Nat.lcm_le_mul ha hb).trans (by rw [sq]; exact Nat.mul_le_mul ha' hb')⟩
  obtain ⟨hp, hp'⟩ := hpair (mem_product.mp ht).1
  obtain ⟨hq, hq'⟩ := hpair (mem_product.mp ht).2
  refine mem_Icc.mpr ⟨Nat.lcm_pos hp hq, (Nat.lcm_le_mul hp hq).trans ((Nat.mul_le_mul hp' hq').trans ?_)⟩
  apply Nat.le_floor; push_cast; exact le_trans (le_of_eq (by ring)) hr

lemma common_bound {Y : ℝ} {t : (ℕ × ℕ) × (ℕ × ℕ)} (ht : common t ∈ Icc 1 ⌊Y⌋₊)
    (hy : 1 ≤ Y) (c : ℕ → ℕ) :
    ∑ n ∈ Icc 1 ⌊Y⌋₊, matchFour c n t ≤ 2 * Y / common t := by
  let S : Finset ℕ := {t.1.1, t.1.2, t.2.1, t.2.2}
  obtain ⟨hp, hu⟩ := mem_Icc.mp ht
  have hle := (Nat.cast_le.mpr hu).trans (Nat.floor_le (by linarith : 0 ≤ Y))
  refine le_trans ?_ (simultaneous_bound S c hp hle ?_)
  · refine le_of_eq (Eq.trans (b := ∑ _n ∈ simultaneous Y S c, (1 : ℝ)) ?_ (by simp))
    rw [simultaneous, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    simp only [S, forall_mem_insert, mem_singleton, forall_eq, matchFour, hits]
    split_ifs <;> simp_all only [one_mul, mul_zero, zero_mul] <;> tauto
  · intro n m hm
    simp only [common, ← Nat.modEq_and_modEq_iff_modEq_lcm]
    exact ⟨⟨hm _ (by simp [S]), hm _ (by simp [S])⟩, hm _ (by simp [S]), hm _ (by simp [S])⟩

lemma common_fiber (Q : Finset ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ((quad Q).filter fun t => common t = d).card ≤ d.divisors.card ^ 4 := by
  have hs : ((quad Q).filter fun t => common t = d) ⊆ quad d.divisors := by
    intro t ht
    have he := (mem_filter.mp ht).2
    have hn : common t ≠ 0 := by omega
    rw [← he]
    have hdiv (a b : ℕ) (h : a.lcm b ∣ common t) : (a, b) ∈ (common t).divisors ×ˢ (common t).divisors :=
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_left _ _).trans h, hn⟩,
        Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_right _ _).trans h, hn⟩⟩
    exact mem_product.mpr ⟨hdiv _ _ (Nat.dvd_lcm_left _ _), hdiv _ _ (Nat.dvd_lcm_right _ _)⟩
  refine (card_le_card hs).trans_eq ?_
  simp only [quad, card_product]; ring

theorem multiplicity_fourth {Y : ℝ} {R : ℕ} (hy : 1 ≤ Y) (hr : (R : ℝ) ^ 4 ≤ Y)
    {Q : Finset ℕ} (hs : Q ⊆ Icc 1 R) (c : ℕ → ℕ) :
    ∑ n ∈ Icc 1 ⌊Y⌋₊, multiplicity Q c n ^ 4 ≤ 2 * Y * (1 + Real.log Y) ^ 16 := by
  have hy' : 0 < Y := by linarith
  have hn : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hy)
  have hn' : 1 ≤ (⌊Y⌋₊ : ℝ) := Nat.one_le_cast.mpr hn
  have hl := Real.log_nonneg hn'
  have he (n : ℕ) : multiplicity Q c n ^ 4 = ∑ t ∈ quad Q, matchFour c n t := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq, sq]
    simp only [quad, matchFour, sum_product, ← mul_sum, ← sum_mul, multiplicity]
  simp_rw [he]
  rw [sum_comm]
  refine (sum_le_sum fun t ht => common_bound (common_range hr hs ht) hy c).trans ?_
  rw [← sum_fiberwise_of_maps_to (fun t ht => common_range hr hs ht) (fun t => 2 * Y / common t)]
  calc
    _ ≤ 2 * Y * (∑ d ∈ Icc 1 ⌊Y⌋₊, tau d ^ 4 / d) := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      have heq : ∑ t ∈ quad Q with common t = d, 2 * Y / common t =
          ∑ _t ∈ quad Q with common _t = d, 2 * Y / d := by
        refine sum_congr rfl fun t ht => ?_
        rw [(mem_filter.mp ht).2]
      rw [heq, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_comm _ (2 * Y), mul_div_assoc]
      gcongr
      unfold tau; exact_mod_cast common_fiber Q (mem_Icc.mp hd).1
    _ ≤ 2 * Y * (1 + Real.log ⌊Y⌋₊) ^ 16 := mul_le_mul_of_nonneg_left (harmonic_majorant hn 4) (by positivity)
    _ ≤ _ := by
      have hpos : 0 < (⌊Y⌋₊ : ℝ) := by linarith
      gcongr; exact Nat.floor_le hy'.le

-- Incidence square & physical majorant for fixed FormQuad Q

lemma multiplicity_zero {Q : Finset ℕ} {c : ℕ → ℕ} (hc : ∀ q ∈ Q, (c q).Coprime q) :
    multiplicity Q c 0 ≤ 1 := by
  have he (q : ℕ) (hq : q ∈ Q) (hne : q ≠ 1) : hits c 0 q = 0 := by
    refine ite_eq_right fun h => hne ?_
    have hm : Nat.ModEq q 0 (c q) := h
    simpa only [Nat.gcd_zero_left] using hm.gcd_eq.trans (hc q hq)
  by_cases h : 1 ∈ Q
  · rw [multiplicity, sum_eq_single_of_mem 1 h he]; simp [hits, Nat.mod_one]
  · rw [multiplicity, sum_eq_zero fun q hq => he q hq (by rintro rfl; contradiction)]
    exact zero_le_one

lemma fourth_mixed_Q {Y : ℝ} {R : ℕ} (hy : 1 ≤ Y) (hr : (R : ℝ) ^ 4 ≤ Y)
    {Qset : Finset ℕ} (hs : Qset ⊆ Icc 1 R) (c : ℕ → ℕ) :
    ∑ n ∈ Icc 1 ⌊Y⌋₊, tau n ^ 5 * multiplicity Qset c n ^ 2 ≤
      3 * Y * (1 + Real.log Y) ^ energyExp := by
  have hl := Real.log_nonneg hy
  have hy' : 0 ≤ Y := by linarith
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊Y⌋₊, (tau n ^ 10 + multiplicity Qset c n ^ 4) := by
      refine sum_le_sum fun n _ => ?_
      have h1 : (tau n ^ 5) ^ 2 = tau n ^ 10 := by rw [← pow_mul]
      have h2 : (multiplicity Qset c n ^ 2) ^ 2 = multiplicity Qset c n ^ 4 := by rw [← pow_mul]
      nlinarith only [sq_nonneg (tau n ^ 5 - multiplicity Qset c n ^ 2), h1, h2]
    _ ≤ Y * (1 + Real.log Y) ^ energyExp + 2 * Y * (1 + Real.log Y) ^ 16 := by
      rw [sum_add_distrib]
      exact add_le_add (tau_moment hy 10) (multiplicity_fourth hy hr hs c)
    _ ≤ Y * (1 + Real.log Y) ^ energyExp + 2 * Y * (1 + Real.log Y) ^ energyExp := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith)
        (by decide : 16 ≤ energyExp)) (by positivity)) _
    _ = _ := by ring

theorem incidence_square_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    {Y : ℝ} {R : ℕ} (hy : 1 ≤ Y) (hr : (R : ℝ) ^ 4 ≤ Y)
    {Qset : Finset ℕ} (hs : Qset ⊆ Icc 1 R) (c : ℕ → ℕ)
    {S : Finset ((ℤ × ℤ) × (ℤ × ℤ))} (hm : ∀ t ∈ S, pairNormQ Q t ∈ Icc 1 ⌊Y⌋₊) :
    ∑ t ∈ S, multiplicity Qset c (pairNormQ Q t) ^ 2 ≤
      3 * (56 * (a * b) ^ 3 : ℝ) ^ 2 * Y * (1 + Real.log Y) ^ energyExp := by
  rw [← sum_fiberwise_of_maps_to hm (fun t => multiplicity Qset c (pairNormQ Q t) ^ 2)]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (fourth_mixed_Q hy hr hs c)
    (by positivity : (0 : ℝ) ≤ (56 * (a * b) ^ 3 : ℝ) ^ 2)).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  let F := S.filter fun t => pairNormQ Q t = n
  have he : ∑ t ∈ F, multiplicity Qset c (pairNormQ Q t) ^ 2 = ∑ _t ∈ F, multiplicity Qset c n ^ 2 :=
    sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
  rw [he, sum_const, nsmul_eq_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold tau
  exact_mod_cast pair_bound_Q ha hb hA hB S (mem_Icc.mp hn).1

lemma radForm_zero {a b : ℤ} {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsReduced a b M)
    {z : ℤ × ℤ} (h : radForm M z = 0) : z = 0 := by
  have he : quadForm M (vec2 z) = 0 := by
    have := radForm_int hM z; omega
  have hsq := isReduced_sq_le hM (vec2 z)
  rw [he] at hsq
  dsimp [vec2] at hsq
  exact Prod.ext (by change z.1 = 0; nlinarith [sq_nonneg z.2])
    (by change z.2 = 0; nlinarith [sq_nonneg z.1])

lemma radForm_of_zero (M : Matrix (Fin 2) (Fin 2) ℤ) : radForm M 0 = 0 := by
  have hvec : vec2 (0 : ℤ × ℤ) = 0 := by ext i; fin_cases i <;> rfl
  simp [radForm, hvec, quadForm]

theorem physical_majorant_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    {Y : ℝ} {R : ℕ} (hy : 1 ≤ Y) (hr : (R : ℝ) ^ 4 ≤ Y)
    {Qset : Finset ℕ} (hs : Qset ⊆ Icc 1 R) {c : ℕ → ℕ} (hc : ∀ q ∈ Qset, (c q).Coprime q)
    {W : Finset (ℤ × ℤ)} (hw : ∀ w ∈ W, 0 < radForm Q.2.1 w) {G : ℤ × ℤ → ℤ × ℤ → ℂ}
    (hg : ∀ w ∈ W, ∀ z, ‖G w z‖ ≤ multiplicity Qset c (radForm Q.2.1 w * radForm Q.1 z))
    (hsupp : ∀ w ∈ W, ∀ z, G w z ≠ 0 → radForm Q.2.1 w * radForm Q.1 z ≤ ⌊Y⌋₊) :
    ∑ w ∈ W, ∑' z, ‖G w z‖ ^ 2 ≤
      W.card + 3 * (56 * (a * b) ^ 3 : ℝ) ^ 2 * Y * (1 + Real.log Y) ^ energyExp := by
  let S := (W ×ˢ discQ Q.1 Y).filter fun t => pairNormQ Q t ∈ Icc 1 ⌊Y⌋₊
  have hm : ∀ t ∈ S, pairNormQ Q t ∈ Icc 1 ⌊Y⌋₊ := fun _ ht => (mem_filter.mp ht).2
  refine le_trans ?_ (add_le_add_right (incidence_square_Q ha hb hA hB hy hr hs c hm) (W.card : ℝ))
  unfold S
  rw [sum_filter, sum_product, ← mul_one (W.card : ℝ), ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun w hwm => ?_
  have hw' := hw w hwm
  have hf (z : ℤ × ℤ) (hz : z ∉ discQ Q.1 Y) : ‖G w z‖ ^ 2 = 0 := by
    have h : G w z = 0 := by
      by_contra hne
      exact hz ((mem_discQ hA).mpr ((Nat.le_mul_of_pos_left _ hw').trans (hsupp w hwm z hne)))
    simp [h]
  rw [tsum_eq_sum hf]
  have hzero : radForm Q.1 0 = 0 := radForm_of_zero Q.1
  have hmem : (0 : ℤ × ℤ) ∈ discQ Q.1 Y := (mem_discQ hA).mpr (hzero.trans_le (Nat.zero_le _))
  rw [← add_sum_erase _ _ hmem]
  refine add_le_add ?_ ((sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (erase_subset 0 (discQ Q.1 Y)) (fun _ _ _ => by split <;> positivity)))
  · have h := hg w hwm 0
    rw [hzero, mul_zero] at h
    exact pow_le_one₀ (norm_nonneg _) (h.trans (multiplicity_zero hc))
  · intro z hz
    by_cases he : G w z = 0
    · rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0)]; split <;> positivity
    have hp : 0 < radForm Q.1 z := Nat.pos_of_ne_zero (mt (radForm_zero hA) (mem_erase.mp hz).1)
    have ht : pairNormQ Q (w, z) ∈ Icc 1 ⌊Y⌋₊ := mem_Icc.mpr ⟨Nat.mul_pos hw' hp, hsupp w hwm z he⟩
    rw [ite_eq_left ht]; exact pow_le_pow_left₀ (norm_nonneg _) (hg w hwm z) 2

-- PhysicalSpace for fixed FormQuad Q

def NormalKernelQ (b : ℕ) (Q : FormQuad) (X : ℝ) (q : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ) : Prop :=
  KernelQ b Q X q w p ∧ (∑' k, ‖p k‖) = 1

def boundedMaskQ (Q : FormQuad) (Y : ℝ) (q c : ℕ) (w : ℤ × ℤ) (f : ℤ × ℤ → ℂ) : Prop :=
  (∀ z, ‖f z‖ ≤ 1) ∧
  ∀ z, f z ≠ 0 → (radForm Q.2.1 w : ℝ) * radForm Q.1 z ≤ Y ∧
    radForm Q.2.1 w * radForm Q.1 z % q = c % q

def lineOpQ (C : Matrix (Fin 2) (Fin 2) ℤ) (q : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ)
    (f : ℤ × ℤ → ℂ) (z : ℤ × ℤ) : ℂ :=
  ∑' k, p k * f (shiftQ C q w k z)

def dualKernel (p : ℤ → ℂ) (k : ℤ) : ℂ := starRingEnd ℂ (p (-k))

def gramQ (Q : FormQuad) (q c : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ) (f : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ :=
  lineOpQ Q.2.2.2 q w (dualKernel p) (lineOpQ Q.2.2.2 q w p (maskQ Q q c w f))

lemma dual_normal_Q {b : ℕ} {Q : FormQuad} {X : ℝ} {q : ℕ} {w : ℤ × ℤ} {p : ℤ → ℂ}
    (hp : NormalKernelQ b Q X q w p) :
    NormalKernelQ b Q X q w (dualKernel p) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · apply (hp.1.1.preimage (Equiv.neg ℤ).injective.injOn).subset
    intro k hk
    change p (-k) ≠ 0
    exact fun h => hk (by simp [dualKernel, h])
  · have he : (∑' k : ℤ, p (-k)) = 1 := ((Equiv.neg ℤ).tsum_eq p).trans hp.1.2.1
    simp only [dualKernel, ← tsum_star, starRingEnd_apply, he, star_one]
  · intro k hk
    have hn : p (-k) ≠ 0 := fun h => hk (by simp [dualKernel, h])
    simpa using hp.1.2.2 (-k) hn
  · simp only [dualKernel, RCLike.norm_conj]
    exact ((Equiv.neg ℤ).tsum_eq (fun k => ‖p k‖)).trans hp.2

lemma line_bound_Q {p : ℤ → ℂ} (hp : (Function.support p).Finite) (hp' : (∑' k, ‖p k‖) = 1)
    {f : ℤ × ℤ → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (C : Matrix (Fin 2) (Fin 2) ℤ) (q : ℕ) (w z : ℤ × ℤ) :
    ‖lineOpQ C q w p f z‖ ≤ 1 := by
  have hz (k : ℤ) (hk : k ∉ hp.toFinset) : p k = 0 :=
    not_ne_iff.mp fun h => hk (hp.mem_toFinset.mpr h)
  rw [lineOpQ, tsum_eq_sum (s := hp.toFinset) (fun k hk => by rw [hz k hk, zero_mul])]
  rw [tsum_eq_sum (s := hp.toFinset) (fun k hk => by rw [hz k hk, norm_zero])] at hp'
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans_eq hp')
  intro k _; rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hf _)

theorem bounded_line_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X Y : ℝ} {q c : ℕ} {w : ℤ × ℤ} {p : ℤ → ℂ}
    (hp : NormalKernelQ b Q X q w p) {f : ℤ × ℤ → ℂ} (hf : boundedMaskQ Q Y q c w f) :
    boundedMaskQ Q (2 * Y + 2 * X) q c w (lineOpQ Q.2.2.2 q w p f) := by
  refine ⟨line_bound_Q hp.1.1 hp.2 hf.1 Q.2.2.2 q w, fun z hz => ?_⟩
  have hex : ∃ k, p k * f (shiftQ Q.2.2.2 q w k z) ≠ 0 := by
    by_contra! h; exact hz (by simp [lineOpQ, h])
  obtain ⟨k, hk⟩ := hex
  obtain ⟨hpk, hfk⟩ := mul_ne_zero_iff.mp hk
  obtain ⟨hn, hm⟩ := hf.2 _ hfk
  refine ⟨?_, ((shiftQ_invariants ha hb hab hA hQ q w k z).2.symm.mul_left (radForm Q.2.1 w)).trans hm⟩
  have hsz := mul_le_mul_of_nonneg_left (shiftQ_size ha hb hab hA hB hQ q w k z)
    (Nat.cast_nonneg (α := ℝ) (radForm Q.2.1 w))
  have hker := hp.1.2.2 k hpk
  nlinarith only [hsz, hker, hn]

theorem bounded_gram_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X : ℝ} (q c : ℕ) {w : ℤ × ℤ} {p : ℤ → ℂ}
    (hp : NormalKernelQ b Q X q w p) {f : ℤ × ℤ → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    (hs : ∀ z, f z ≠ 0 → (radForm Q.2.1 w : ℝ) * radForm Q.1 z ≤ X) :
    boundedMaskQ Q (10 * X) q c w (gramQ Q q c w p f) := by
  rw [show 10 * X = 2 * (2 * X + 2 * X) + 2 * X by ring]
  apply bounded_line_Q ha hb hab hA hB hQ (dual_normal_Q hp)
  apply bounded_line_Q ha hb hab hA hB hQ hp
  refine ⟨fun z => ?_, fun z hz => ⟨hs z (maskQ_ne hz).2, (maskQ_ne hz).1⟩⟩
  unfold maskQ; split
  · exact hf z
  · simp

lemma directionQ_card {a b : ℕ} {Q : FormQuad} (hB : IsReduced a b Q.2.1)
    {X θ : ℝ} (hx : 1 ≤ X) :
    ((directionsQ a b Q X θ).card : ℝ) ≤ 18 * X := by
  let R := ⌊Real.sqrt (2 * X)⌋₊
  have hs : directionsQ a b Q X θ ⊆ Icc (-(R : ℤ)) (R : ℤ) ×ˢ Icc (-(R : ℤ)) (R : ℤ) := by
    intro w hw
    have hle := (directionQ_size hB hw).2
    have hsq := isReduced_sq_le hB (vec2 w)
    have hq : quadForm Q.2.1 (vec2 w) ≤ (⌊X⌋₊ : ℤ) := by
      rw [← radForm_int hB]; exact_mod_cast hle
    have hsq' : w.1 ^ 2 + w.2 ^ 2 ≤ 2 * (⌊X⌋₊ : ℤ) := by
      have h1 : vec2 w 0 ^ 2 + vec2 w 1 ^ 2 ≤ 2 * (⌊X⌋₊ : ℤ) := by linarith
      simpa [vec2] using h1
    have hX0 : 0 ≤ X := by linarith
    have hw1 : w.1.natAbs ≤ R := by
      refine Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg _) (by linarith)).mpr ?_)
      have h1 : (w.1 : ℝ) ^ 2 ≤ 2 * (⌊X⌋₊ : ℝ) := by
        have : w.1 ^ 2 ≤ 2 * (⌊X⌋₊ : ℤ) := by nlinarith [sq_nonneg w.2]
        exact_mod_cast this
      have hnat : ((w.1.natAbs : ℕ) : ℝ) ^ 2 = (w.1 : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
      rw [hnat]
      linarith [Nat.floor_le hX0]
    have hw2 : w.2.natAbs ≤ R := by
      refine Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg _) (by linarith)).mpr ?_)
      have h2 : (w.2 : ℝ) ^ 2 ≤ 2 * (⌊X⌋₊ : ℝ) := by
        have : w.2 ^ 2 ≤ 2 * (⌊X⌋₊ : ℤ) := by nlinarith [sq_nonneg w.1]
        exact_mod_cast this
      have hnat : ((w.2.natAbs : ℕ) : ℝ) ^ 2 = (w.2 : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
      rw [hnat]
      linarith [Nat.floor_le hX0]
    exact mem_product.mpr ⟨mem_Icc.mpr (by omega), mem_Icc.mpr (by omega)⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_product, Int.card_Icc]
  have hcard : ((((R : ℤ) + 1 - -(R : ℤ)).toNat) : ℝ) = 2 * (R : ℝ) + 1 := by
    have : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
    rw [this]; push_cast; ring
  rw [Nat.cast_mul, hcard]
  have hR : (R : ℝ) ≤ Real.sqrt (2 * X) := Nat.floor_le (Real.sqrt_nonneg _)
  have h1 : (1 : ℝ) ≤ Real.sqrt (2 * X) := (Real.le_sqrt zero_le_one (by linarith)).mpr (by linarith)
  have hsq : Real.sqrt (2 * X) * Real.sqrt (2 * X) = 2 * X := Real.mul_self_sqrt (by linarith)
  nlinarith

def aggregateQ (Q : FormQuad) (Qset : Finset ℕ) (c : ℕ → ℕ) (p : ℕ → ℤ × ℤ → ℤ → ℂ)
    (f : ℤ × ℤ → ℤ × ℤ → ℂ) (w z : ℤ × ℤ) : ℂ :=
  ∑ q ∈ Qset, gramQ Q q (c q) w (p q w) (f w) z

theorem physical_space_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X θ : ℝ} (hx : 1 ≤ X) (hθ : θ < 1 / 8) {c : ℕ → ℕ}
    {Qset : Finset ℕ} (hq : Qset ⊆ unitModuli X θ c)
    {W : Finset (ℤ × ℤ)} (hw : W ⊆ directionsQ a b Q X θ)
    {p : ℕ → ℤ × ℤ → ℤ → ℂ} (hp : ∀ q ∈ Qset, ∀ w ∈ W, NormalKernelQ b Q X q w (p q w))
    {f : ℤ × ℤ → ℤ × ℤ → ℂ} (hf : ∀ w ∈ W, ∀ z, ‖f w z‖ ≤ 1)
    (hs : ∀ w ∈ W, ∀ z, f w z ≠ 0 → (radForm Q.2.1 w : ℝ) * radForm Q.1 z ≤ X) :
    ∑ w ∈ W, ∑' z, ‖aggregateQ Q Qset c p f w z‖ ^ 2 ≤
      (18 + 30 * (56 * (a * b) ^ 3 : ℝ) ^ 2) * X * (1 + Real.log (10 * X)) ^ energyExp := by
  have hx' : 0 < X := by linarith
  have hy : 1 ≤ 10 * X := by linarith
  have hr : (⌊X ^ θ⌋₊ : ℝ) ^ 4 ≤ 10 * X := by
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ X ^ θ)) 4).trans ?_
    rw [← Real.rpow_mul_natCast hx'.le]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith : θ * (↑(4 : ℕ) : ℝ) ≤ 1)).trans
      (by rw [Real.rpow_one]; linarith)
  have hqr : Qset ⊆ Icc 1 ⌊X ^ θ⌋₊ := hq.trans (filter_subset _ _)
  have hc : ∀ q ∈ Qset, (c q).Coprime q := fun _ h => (mem_filter.mp (hq h)).2
  have hb' (q : ℕ) (h : q ∈ Qset) (w : ℤ × ℤ) (h' : w ∈ W) :=
    bounded_gram_Q ha hb hab hA hB hQ q (c q) (hp q h w h') (hf w h') (hs w h')
  refine le_trans (physical_majorant_Q ha hb hA hB hy hr hqr hc
    (fun w h => (directionQ_size hB (hw h)).1) (G := aggregateQ Q Qset c p f) ?_ ?_) ?_
  · intro w h z
    refine (norm_sum_le _ _).trans (sum_le_sum fun q h' => ?_)
    have ht := hb' q h' w h
    unfold hits; split
    · exact ht.1 _
    next hn => rw [not_ne_iff.mp fun he => hn (ht.2 z he).2, norm_zero]
  · intro w h z hz
    obtain ⟨q, h', hne⟩ := exists_ne_zero_of_sum_ne_zero hz
    exact Nat.le_floor (by rw [Nat.cast_mul]; exact ((hb' q h' w h).2 z hne).1)
  · have hcard := (Nat.cast_le.mpr (card_le_card hw)).trans (directionQ_card hB hx)
    have hl := one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hy) : 1 ≤ 1 + Real.log (10 * X))
      (n := energyExp)
    have h18 : 18 * X ≤ 18 * X * (1 + Real.log (10 * X)) ^ energyExp := by
      nlinarith only [hl, hx']
    linarith only [hcard, h18]

-- Kernels (from Ogp12FiWeighted/Kernels.lean)

def walk {m n : ℕ} (f : Fin m → Fin n) : ℤ := ∑ i, ((f i).val : ℤ)

def boxPower (m n : ℕ) (k : ℤ) : ℂ :=
  ((univ.filter fun f : Fin m → Fin n => walk f = k).card : ℂ) / (n : ℂ) ^ m

lemma walk_support {m n : ℕ} : Function.support (boxPower m n) ⊆
    ((univ.image (@walk m n)) : Finset ℤ) := by
  intro k hk
  by_contra h
  have he : (univ.filter fun f : Fin m → Fin n => walk f = k) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf; exact h (mem_image.mpr ⟨f, mem_univ _, (mem_filter.mp hf).2⟩)
  exact hk (by simp [boxPower, he])

lemma walk_average (m n : ℕ) (F : ℤ → ℂ) :
    (∑' k, boxPower m n k * F k) = (∑ f : Fin m → Fin n, F (walk f)) / (n : ℂ) ^ m := by
  let S := univ.image (@walk m n)
  have hf (f : Fin m → Fin n) (h : f ∈ univ) : walk f ∈ S := mem_image_of_mem _ h
  rw [tsum_eq_sum (s := S) (fun k hk => ?_), ← sum_fiberwise_of_maps_to hf (fun f => F (walk f)), sum_div]
  · refine sum_congr rfl fun k _ => ?_
    have he : ∑ f : Fin m → Fin n with walk f = k, F (walk f) =
        ∑ _f : Fin m → Fin n with walk _f = k, F k :=
      sum_congr rfl fun f h => by rw [(mem_filter.mp h).2]
    rw [he, sum_const, nsmul_eq_mul, boxPower, div_mul_eq_mul_div]
  · have hz : boxPower m n k = 0 := not_ne_iff.mp fun h => hk (walk_support h)
    rw [hz, zero_mul]

lemma walk_normal {m n : ℕ} (hn : 0 < n) : (∑' k, boxPower m n k) = 1 := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa [Fintype.card_fun, div_self (pow_ne_zero m hn')] using walk_average m n (fun _ => 1)

lemma walk_bound {m n : ℕ} {k : ℤ} (hk : boxPower m n k ≠ 0) :
    0 ≤ k ∧ k ≤ (m : ℤ) * n := by
  obtain ⟨f, _, rfl⟩ := mem_image.mp (walk_support hk)
  refine ⟨sum_nonneg fun _ _ => Int.natCast_nonneg _, ?_⟩
  calc
    _ ≤ ∑ _i : Fin m, (n : ℤ) := sum_le_sum fun i _ => by exact_mod_cast (f i).isLt.le
    _ = _ := by simp

theorem normal_box_Q {b : ℕ} {Q : FormQuad} {X : ℝ} {q m n : ℕ} {w : ℤ × ℤ} (hn : 0 < n)
    (hs : (b : ℝ) * ((m : ℝ) * n * q * radForm Q.2.1 w) ^ 2 ≤ X) :
    NormalKernelQ b Q X q w (boxPower m n) := by
  refine ⟨⟨(univ.image (@walk m n)).finite_toSet.subset walk_support, walk_normal hn, ?_⟩, ?_⟩
  · intro k hk
    obtain ⟨hp, hu⟩ := walk_bound hk
    have hk' : (k : ℝ) ≤ m * (n : ℝ) := by exact_mod_cast hu
    refine le_trans ?_ hs
    have h0 : (0 : ℝ) ≤ k := by exact_mod_cast hp
    gcongr
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum, Complex.ofReal_one, ← walk_normal (m := m) hn]
    refine tsum_congr fun k => ?_
    simp only [boxPower, norm_div, Complex.norm_natCast, norm_pow, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast]

def multiplier (p : ℤ → ℂ) (t : ℝ) : ℂ := ∑' k : ℤ, p k * wave ((k : ℝ) * t)

lemma multiplier_norm_Q {b : ℕ} {Q : FormQuad} {X : ℝ} {q : ℕ} {w : ℤ × ℤ} {p : ℤ → ℂ}
    (hp : NormalKernelQ b Q X q w p) (t : ℝ) : ‖multiplier p t‖ ≤ 1 := by
  have hz (k : ℤ) (hk : k ∉ hp.1.1.toFinset) : p k = 0 :=
    not_ne_iff.mp fun h => hk (hp.1.1.mem_toFinset.mpr h)
  rw [multiplier, tsum_eq_sum (s := hp.1.1.toFinset) (fun k hk => by rw [hz k hk, zero_mul])]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul, wave_unit, mul_one]
  exact (tsum_eq_sum (s := hp.1.1.toFinset) (fun k hk => by rw [hz k hk, norm_zero])).symm.trans hp.2

lemma wave_power (t : ℝ) (k : ℕ) : wave (k * t) = wave t ^ k := by
  rw [wave, wave, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma box_multiplier (m n : ℕ) (t : ℝ) : multiplier (boxPower m n) t =
    ((∑ k ∈ range n, wave t ^ k) / n) ^ m := by
  rw [multiplier, walk_average m n (fun k => wave ((k : ℝ) * t)), div_pow]
  congr 1
  have he (f : Fin m → Fin n) : wave ((walk f : ℝ) * t) = ∏ i, wave t ^ (f i).val := by
    simp only [walk, Int.cast_sum, Int.cast_natCast, sum_mul, ← wave_power]
    unfold wave
    rw [Complex.ofReal_sum, mul_sum, Complex.exp_sum]
  simp_rw [he]
  have h := Fintype.prod_sum (fun (_ : Fin m) (k : Fin n) => wave t ^ k.val)
  rw [← h, prod_const, card_univ, Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun k => wave t ^ k)]

lemma geometric_decay {n : ℕ} (hn : 0 < n) {D t : ℝ} (hd : 1 ≤ (n : ℝ) * D)
    (ht : ¬ NearInteger D t) : ‖(∑ k ∈ range n, wave t ^ k) / n‖ ≤ 1 / 2 := by
  have hc : 4 * |t - round t| ≤ ‖wave t - 1‖ := wave_chord t
  have hn' : (0 : ℝ) < n := by positivity
  have ht' : D ≤ |t - round t| := le_of_not_ge fun h => ht ⟨_, h⟩
  have hch : 4 ≤ n * ‖wave t - 1‖ := by
    linarith only [hd, mul_le_mul_of_nonneg_left ht' hn'.le, mul_le_mul_of_nonneg_left hc hn'.le]
  have hmul : ‖∑ k ∈ range n, wave t ^ k‖ * ‖wave t - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    exact (norm_sub_le _ _).trans (by rw [norm_pow, wave_unit, one_pow, norm_one]; norm_num)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn']
  have hpos : 0 < ‖wave t - 1‖ := pos_of_mul_pos_right (by linarith : 0 < n * ‖wave t - 1‖) hn'.le
  exact (mul_le_mul_iff_left₀ hpos).mp (by linarith)

theorem box_decay {n : ℕ} (hn : 0 < n) (m : ℕ) {D t : ℝ} (hd : 1 ≤ (n : ℝ) * D)
    (ht : ¬ NearInteger D t) : ‖multiplier (boxPower m n) t‖ ≤ (1 / 2 : ℝ) ^ m := by
  rw [box_multiplier, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (geometric_decay hn hd ht) _

def repetitions (X : ℝ) : ℕ := ⌈32 * Real.log X⌉₊

theorem fast_decay {X : ℝ} (hx : 1 ≤ X) {n : ℕ} (hn : 0 < n) {D t : ℝ}
    (hd : 1 ≤ (n : ℝ) * D) (ht : ¬ NearInteger D t) :
    ‖multiplier (boxPower (repetitions X) n) t‖ ≤ 1 / X ^ 16 := by
  have hx' : 0 < X := by linarith
  have hl := Real.log_nonneg hx
  have hr : 32 * Real.log X ≤ repetitions X := Nat.le_ceil _
  refine (box_decay hn _ hd ht).trans ?_
  rw [div_pow, one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) (repetitions X))
  push_cast; linarith

def bandKernel (X D : ℝ) : ℤ → ℂ := boxPower (repetitions X) ⌈1 / D⌉₊

lemma bandKernel_bound {X D : ℝ} (hx : 1 ≤ Real.log X) (hd : 0 < D) (hd' : D ≤ 1) :
    (repetitions X : ℝ) * ⌈1 / D⌉₊ * D ≤ 66 * Real.log X := by
  have hl : 0 < Real.log X := by linarith
  have hr : (repetitions X : ℝ) ≤ 33 * Real.log X :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 32 * Real.log X)).le.trans (by linarith)
  have hn : (⌈1 / D⌉₊ : ℝ) * D ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / D)).le hd.le
    rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at h; linarith
  rw [mul_assoc]
  exact (mul_le_mul hr hn (by positivity) (by positivity)).trans_eq (by ring)

theorem bandKernel_normal_Q {b : ℕ} {Q : FormQuad} {X D : ℝ} (hx : 1 ≤ Real.log X)
    (hd : 0 < D) (hd' : D ≤ 1) {q : ℕ} {w : ℤ × ℤ}
    (hs : Real.sqrt (b : ℝ) * (66 * Real.log X * q * radForm Q.2.1 w) ≤ D * Real.sqrt X)
    (hx' : 0 ≤ X) :
    NormalKernelQ b Q X q w (bandKernel X D) := by
  apply normal_box_Q (Nat.ceil_pos.mpr (by positivity))
  have hle : Real.sqrt (b : ℝ) * ((repetitions X : ℝ) * ⌈1 / D⌉₊ * q * radForm Q.2.1 w) ≤ Real.sqrt X := by
    apply le_of_mul_le_mul_left _ hd
    refine le_trans ?_ hs
    rw [show D * (Real.sqrt (b : ℝ) * ((repetitions X : ℝ) * ⌈1 / D⌉₊ * q * radForm Q.2.1 w)) =
        Real.sqrt (b : ℝ) * (((repetitions X : ℝ) * ⌈1 / D⌉₊ * D) * q * radForm Q.2.1 w) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bandKernel_bound hx hd hd')
        (by positivity)) (by positivity)) (Real.sqrt_nonneg _)
  have hsq := pow_le_pow_left₀ (by positivity) hle 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg b), Real.sq_sqrt hx'] at hsq
  exact hsq

theorem bandKernel_decay {X D t : ℝ} (hx : 1 ≤ X) (hd : 0 < D) (ht : ¬ NearInteger D t) :
    ‖multiplier (bandKernel X D) t‖ ≤ 1 / X ^ 16 :=
  fast_decay hx (Nat.ceil_pos.mpr (by positivity)) ((div_le_iff₀ hd).mp (Nat.le_ceil _)) ht

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
