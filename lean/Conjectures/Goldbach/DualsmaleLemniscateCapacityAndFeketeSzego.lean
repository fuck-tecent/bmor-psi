import Mathlib
import Conjectures.Erdos.P1040
import Conjectures.Goldbach.DualsmaleRoucheRescalingAndMonodromy

/-!
Skeleton for L-goldbach-dualsmale-lemniscate-capacity-and-fekete-szego.

Conventions.
* `vprod f` is the product over pairs `i < j` of `‖f i - f j‖` (verbatim the frozen product,
  definitionally `Jsp0863.vandermondeProd f`).
* `capm K m` is the sSup over `m`-tuples in `K` of `vprod f ^ (2 / (m (m - 1)))`.
* `cap K` is the inf over `m ≥ 2` of `capm K m`; it is definitionally the let-bound `cap` of the
  frozen statement.
* Part 1 (diam / 4 ≤ cap): Chebyshev extremal bound on a segment, greedy (Leja) tuples,
  and a 1-Lipschitz projection onto the segment.
* Part 2 (cap of the filled lemniscate `{z | ‖P z‖ ≤ M}` equals `(M / ‖a‖) ^ (1 / d)`):
  greedy lower bound through the fiber product over the roots of `P - w` with `‖w‖ = M`
  (maximum modulus), and the upper bound from the Vandermonde determinant written in the
  monic basis `X ^ (j mod d) * (C a⁻¹ * P) ^ (j div d)`, letting `m = d N` tend to infinity.
* Part 3 (Theorem A): path lifting through the covering `P` over its regular values gives
  connectedness of sublevel sets above all critical values, then Parts 1 and 2, applied to the
  Dual Smale primitive `DSRM.PP`.
-/

namespace LemCapFS

/-! ### Region CapBasics -/

/-- The pair product of the frozen statement. -/
noncomputable def vprod {m : ℕ} (f : Fin m → ℂ) : ℝ :=
  ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j), ‖f i - f j‖

/-- The `m`-th diameter of `K`. -/
noncomputable def capm (K : Set ℂ) (m : ℕ) : ℝ :=
  sSup ((fun f : Fin m → ℂ => (vprod f) ^ ((2 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)))) ''
    {f : Fin m → ℂ | ∀ i, f i ∈ K})

/-- The capacity (transfinite diameter) of `K`, as in the frozen statement. -/
noncomputable def cap (K : Set ℂ) : ℝ := ⨅ m : {m : ℕ // 2 ≤ m}, capm K m.1

lemma vprod_nonneg {m : ℕ} (f : Fin m → ℂ) : 0 ≤ vprod f := by
  unfold vprod
  exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _

lemma cb_vprod_eq {m : ℕ} (f : Fin m → ℂ) :
    vprod f = ∏ i : Fin m, ∏ j : Fin m, (if i < j then ‖f i - f j‖ else 1) := by
  unfold vprod
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_filter]

lemma vprod_snoc {m : ℕ} (f : Fin m → ℂ) (x : ℂ) :
    vprod (Fin.snoc f x : Fin (m + 1) → ℂ) = vprod f * ∏ i : Fin m, ‖f i - x‖ := by
  rw [cb_vprod_eq, cb_vprod_eq, Fin.prod_univ_castSucc]
  have hlast : ∏ j : Fin (m + 1), (if Fin.last m < j then
      ‖(Fin.snoc f x : Fin (m + 1) → ℂ) (Fin.last m) - (Fin.snoc f x : Fin (m + 1) → ℂ) j‖
      else 1) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    simp [not_lt.mpr (Fin.le_last j)]
  rw [hlast, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_castSucc_iff,
    Fin.castSucc_lt_last, ↓reduceIte]

lemma capm_bddAbove {K : Set ℂ} (hK : Bornology.IsBounded K) (m : ℕ) :
    BddAbove ((fun f : Fin m → ℂ => (vprod f) ^ ((2 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)))) ''
      {f : Fin m → ℂ | ∀ i, f i ∈ K}) := by
  obtain ⟨B, hB⟩ := Jsp0863.nthDiam_bddAbove hK m
  refine ⟨B, ?_⟩
  rintro r ⟨f, hf, rfl⟩
  exact hB ⟨f, hf, rfl⟩

lemma le_capm {K : Set ℂ} (hK : Bornology.IsBounded K) {m : ℕ} (f : Fin m → ℂ)
    (hf : ∀ i, f i ∈ K) :
    (vprod f) ^ ((2 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))) ≤ capm K m := by
  exact le_csSup (capm_bddAbove hK m) ⟨f, hf, rfl⟩

lemma capm_le {K : Set ℂ} (hK : K.Nonempty) {m : ℕ} {c : ℝ}
    (h : ∀ f : Fin m → ℂ, (∀ i, f i ∈ K) →
      (vprod f) ^ ((2 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))) ≤ c) :
    capm K m ≤ c := by
  obtain ⟨z₀, hz₀⟩ := hK
  refine csSup_le ⟨_, ⟨fun _ => z₀, fun _ => hz₀, rfl⟩⟩ ?_
  rintro r ⟨f, hf, rfl⟩
  exact h f hf

lemma capm_nonneg (K : Set ℂ) (m : ℕ) : 0 ≤ capm K m := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨f, _, rfl⟩
  exact Real.rpow_nonneg (vprod_nonneg f) _

lemma cap_nonneg (K : Set ℂ) : 0 ≤ cap K := by
  exact Real.iInf_nonneg fun m => capm_nonneg K m.1

lemma cap_le_capm (K : Set ℂ) {m : ℕ} (hm : 2 ≤ m) : cap K ≤ capm K m := by
  have hbdd : BddBelow (Set.range fun i : {m : ℕ // 2 ≤ m} => capm K i.1) := by
    refine ⟨0, ?_⟩
    rintro r ⟨i, rfl⟩
    exact capm_nonneg K i.1
  exact ciInf_le hbdd (⟨m, hm⟩ : {m : ℕ // 2 ≤ m})

lemma le_cap {K : Set ℂ} {c : ℝ} (h : ∀ m : ℕ, 2 ≤ m → c ≤ capm K m) : c ≤ cap K := by
  have : Nonempty {m : ℕ // 2 ≤ m} := ⟨⟨2, le_rfl⟩⟩
  exact le_ciInf fun i => h i.1 i.2

lemma cap_mono {K₁ K₂ : Set ℂ} (h : K₁ ⊆ K₂) (hK₁ : K₁.Nonempty)
    (hK₂ : Bornology.IsBounded K₂) : cap K₁ ≤ cap K₂ := by
  refine le_cap fun m hm => ?_
  refine (cap_le_capm K₁ hm).trans ?_
  exact capm_le hK₁ fun f hf => le_capm hK₂ f fun i => h (hf i)

lemma le_vexp_rpow {m : ℕ} (hm : 2 ≤ m) {c V : ℝ} (hc : 0 ≤ c)
    (hV : c ^ (m * (m - 1) / 2) ≤ V) :
    c ≤ V ^ ((2 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))) := by
  have h2k : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self m)
  have hm1 : 1 ≤ m - 1 := by omega
  have hprod : 2 ≤ m * (m - 1) := by nlinarith
  have hk0 : m * (m - 1) / 2 ≠ 0 := by omega
  have hkR : ((m * (m - 1) / 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    have h3 : ((2 * (m * (m - 1) / 2) : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by rw [h2k]
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at h3
    linarith
  have hexp : (2 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) = ((m * (m - 1) / 2 : ℕ) : ℝ)⁻¹ := by
    rw [hkR, inv_div]
  rw [hexp]
  calc c = (c ^ (m * (m - 1) / 2)) ^ (((m * (m - 1) / 2 : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast hc hk0).symm
    _ ≤ V ^ (((m * (m - 1) / 2 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg hc _) hV (by positivity)

lemma cb_exp_succ (m : ℕ) : (m + 1) * (m + 1 - 1) / 2 = m * (m - 1) / 2 + m := by
  have h1 : (m + 1) * (m + 1 - 1) = m * (m - 1) + 2 * m := by
    cases m with
    | zero => rfl
    | succ n =>
      simp only [Nat.add_sub_cancel]
      ring
  have h2 : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self m)
  rw [h1]
  generalize m * (m - 1) = a at h2 ⊢
  omega

lemma greedy_tuple {S : Set ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ (m : ℕ) (f : Fin m → ℂ), (∀ i, f i ∈ S) →
      ∃ x ∈ S, c ^ m ≤ ∏ i : Fin m, ‖f i - x‖) :
    ∀ m : ℕ, ∃ f : Fin m → ℂ, (∀ i, f i ∈ S) ∧ c ^ (m * (m - 1) / 2) ≤ vprod f := by
  intro m
  induction m with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, by simp [vprod]⟩
  | succ m ih =>
    obtain ⟨f, hf, hfv⟩ := ih
    obtain ⟨x, hx, hxv⟩ := hstep m f hf
    refine ⟨Fin.snoc f x, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using hf j
    · rw [vprod_snoc, cb_exp_succ, pow_add]
      exact mul_le_mul hfv hxv (pow_nonneg hc _) (vprod_nonneg f)

theorem le_cap_of_greedy {S : Set ℂ} (hS : Bornology.IsBounded S) {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ (m : ℕ) (f : Fin m → ℂ), (∀ i, f i ∈ S) →
      ∃ x ∈ S, c ^ m ≤ ∏ i : Fin m, ‖f i - x‖) :
    c ≤ cap S := by
  refine le_cap fun m hm => ?_
  obtain ⟨f, hf, hfv⟩ := greedy_tuple hc hstep m
  exact (le_vexp_rpow hm hc hfv).trans (le_capm hS f hf)

theorem cap_le_of_lipschitz {K S : Set ℂ} (g : ℂ → ℂ) (hK : Bornology.IsBounded K)
    (hS : S.Nonempty) (hg : ∀ x y, ‖g x - g y‖ ≤ ‖x - y‖) (hSK : S ⊆ g '' K) :
    cap S ≤ cap K := by
  refine le_cap fun m hm => ?_
  refine (cap_le_capm S hm).trans ?_
  refine capm_le hS fun f hf => ?_
  have hex : ∀ i, ∃ y, y ∈ K ∧ g y = f i := fun i => hSK (hf i)
  choose h hhK hhg using hex
  have hle : vprod f ≤ vprod h := by
    unfold vprod
    refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
      fun i _ => ?_
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    rw [← hhg i, ← hhg j]
    exact hg _ _
  have hexp : 0 ≤ (2 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    exact div_nonneg (by norm_num) (by nlinarith)
  exact (Real.rpow_le_rpow (vprod_nonneg f) hle hexp).trans (le_capm hK h hhK)

/-! ### Region Segment -/

lemma cheb_step (m : ℕ) (Q : Polynomial ℝ) (hdeg : Q.degree ≤ m) (hlc : Q.coeff m = 1) :
    ∃ u ∈ Set.Icc (-1 : ℝ) 1, 1 ≤ (2 : ℝ) ^ (m - 1) * |Q.eval u| := by
  by_contra hcon0
  have hcon : ∀ u ∈ Set.Icc (-1 : ℝ) 1, (2 : ℝ) ^ (m - 1) * |Q.eval u| < 1 :=
    fun u hu => not_le.mp (fun h => hcon0 ⟨u, hu, h⟩)
  have hQ0 : Q ≠ 0 := by
    intro h
    simp [h] at hlc
  obtain ⟨u0, hu0, hmax⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    (Set.nonempty_Icc.2 (by norm_num)) (Q.continuous.abs.continuousOn)
  set c := |Q.eval u0| with hcdef
  have hcpos : 0 < c := by
    rcases eq_or_lt_of_le (abs_nonneg (Q.eval u0)) with h | h
    · exfalso
      have hz : ∀ x ∈ Set.Icc (-1 : ℝ) 1, Q.eval x = 0 := by
        intro x hx
        have h1 : |Q.eval x| ≤ |Q.eval u0| := hmax hx
        have h2 : |Q.eval x| ≤ 0 := by rw [h]; exact h1
        exact abs_nonpos_iff.mp h2
      apply hQ0
      apply Polynomial.eq_zero_of_infinite_isRoot
      exact Set.Infinite.mono (fun x hx => hz x hx) (Set.Icc_infinite (by norm_num))
    · exact h
  have hbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(Polynomial.C c⁻¹ * Q).eval x| ≤ 1 := by
    intro x hx
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_inv, abs_of_pos hcpos]
    rw [inv_mul_le_iff₀ hcpos, mul_one]
    exact hmax hx
  have hdeg' : (Polynomial.C c⁻¹ * Q).degree ≤ m := by
    rw [Polynomial.degree_C_mul (inv_ne_zero hcpos.ne')]
    exact hdeg
  have key := Polynomial.Chebyshev.coeff_le_of_forall_abs_le_one hdeg' hbnd
  rw [Polynomial.coeff_C_mul, hlc, mul_one] at key
  have h2 : (2 : ℝ) ^ (m - 1) * c < 1 := hcon u0 hu0
  have h3 : 1 ≤ (2 : ℝ) ^ (m - 1) * c := by
    rw [inv_le_iff_one_le_mul₀ hcpos] at key
    linarith
  linarith

lemma segment_step {L : ℝ} (hL : 0 ≤ L) (m : ℕ) (x : Fin m → ℝ) :
    ∃ y ∈ Set.Icc (0 : ℝ) L, (L / 4) ^ m ≤ ∏ i : Fin m, |y - x i| := by
  rcases eq_or_lt_of_le hL with h0 | hpos
  · subst h0
    refine ⟨0, ⟨le_refl _, le_refl _⟩, ?_⟩
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp
    · rw [zero_div, zero_pow hm.ne']
      exact Finset.prod_nonneg (fun i _ => abs_nonneg _)
  · set Qt : Polynomial ℝ :=
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (2 * x i / L - 1)) with hQt
    have hmon : Qt.Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
    have hnd : Qt.natDegree = m := by
      rw [hQt, Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    have hdeg : Qt.degree ≤ m := by
      rw [← hnd]
      exact Polynomial.degree_le_natDegree
    have hlc : Qt.coeff m = 1 := by
      rw [← hnd]
      exact hmon
    obtain ⟨u, ⟨hu1, hu2⟩, hu⟩ := cheb_step m Qt hdeg hlc
    refine ⟨L * (u + 1) / 2, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    have heval : Qt.eval u = ∏ i : Fin m, (u - (2 * x i / L - 1)) := by
      rw [hQt, Polynomial.eval_prod]
      simp
    have hterm : ∀ i : Fin m, |L * (u + 1) / 2 - x i| = (L / 2) * |u - (2 * x i / L - 1)| := by
      intro i
      have he : L * (u + 1) / 2 - x i = (L / 2) * (u - (2 * x i / L - 1)) := by
        field_simp
        ring
      rw [he, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < L / 2)]
    have hprod : ∏ i : Fin m, |L * (u + 1) / 2 - x i| = (L / 2) ^ m * |Qt.eval u| := by
      rw [heval, Finset.abs_prod, Finset.prod_congr rfl (fun i _ => hterm i),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    have hpow : (2 : ℝ) ^ (m - 1) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (Nat.sub_le m 1)
    have hQ : 1 ≤ (2 : ℝ) ^ m * |Qt.eval u| :=
      hu.trans (mul_le_mul_of_nonneg_right hpow (abs_nonneg _))
    have h42 : (L / 4) ^ m * 2 ^ m = (L / 2) ^ m := by
      rw [← mul_pow]
      congr 1
      ring
    have hL4 : 0 ≤ (L / 4) ^ m := by positivity
    calc (L / 4) ^ m = (L / 4) ^ m * 1 := (mul_one _).symm
      _ ≤ (L / 4) ^ m * (2 ^ m * |Qt.eval u|) := mul_le_mul_of_nonneg_left hQ hL4
      _ = (L / 2) ^ m * |Qt.eval u| := by rw [← mul_assoc, h42]

theorem cap_segment_ge {L : ℝ} (hL : 0 ≤ L) :
    L / 4 ≤ cap ((fun t : ℝ => (t : ℂ)) '' Set.Icc 0 L) := by
  apply le_cap_of_greedy
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := L)).subset ?_
    rintro _ ⟨t, ⟨ht0, htL⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht0]
    exact htL
  · exact div_nonneg hL (by norm_num)
  · intro m f hf
    have hf' : ∀ i, ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) L ∧ (t : ℂ) = f i := fun i => hf i
    choose x hx hfx using hf'
    obtain ⟨y, hy, hle⟩ := segment_step hL m x
    refine ⟨(y : ℂ), ⟨y, hy, rfl⟩, ?_⟩
    calc (L / 4) ^ m ≤ ∏ i : Fin m, |y - x i| := hle
      _ = ∏ i : Fin m, ‖f i - (y : ℂ)‖ := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [← hfx i, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]

theorem part1 : ∀ (K : Set ℂ), IsCompact K → IsConnected K → ∀ z ∈ K, ∀ w ∈ K,
    ‖z - w‖ / 4 ≤ cap K := by
  intro K hK hKc z hz w hw
  by_cases hzw : z = w
  · subst hzw
    simp [cap_nonneg]
  set L : ℝ := ‖w - z‖ with hLdef
  have hLpos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzw))
  set u : ℂ := (w - z) / (L : ℂ) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos, ← hLdef,
      div_self hLpos.ne']
  let φ : ℂ → ℝ := fun p => ((p - z) * (starRingEnd ℂ) u).re
  let g : ℂ → ℂ := fun p => ((φ p : ℝ) : ℂ)
  have hφc : Continuous φ := by
    exact Complex.continuous_re.comp ((continuous_id.sub continuous_const).mul continuous_const)
  have hg : ∀ x y, ‖g x - g y‖ ≤ ‖x - y‖ := by
    intro x y
    simp only [g, φ]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_re, ← sub_mul]
    calc |((x - z - (y - z)) * (starRingEnd ℂ) u).re|
        ≤ ‖(x - z - (y - z)) * (starRingEnd ℂ) u‖ := Complex.abs_re_le_norm _
      _ = ‖x - y‖ := by
        rw [norm_mul, Complex.norm_conj, hu1, mul_one]
        congr 1
        ring
  have hpre : IsPreconnected (φ '' K) := hKc.isPreconnected.image φ hφc.continuousOn
  have h0 : (0 : ℝ) ∈ φ '' K := ⟨z, hz, by simp [φ]⟩
  have hLm : L ∈ φ '' K := by
    refine ⟨w, hw, ?_⟩
    show ((w - z) * (starRingEnd ℂ) ((w - z) / (L : ℂ))).re = L
    rw [map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.mul_conj, ← Complex.ofReal_div,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq, ← hLdef]
    field_simp
  have hIcc : Set.Icc 0 L ⊆ φ '' K := hpre.Icc_subset h0 hLm
  have hS : (fun t : ℝ => (t : ℂ)) '' Set.Icc 0 L ⊆ g '' K := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨p, hp, hpt⟩ := hIcc ht
    exact ⟨p, hp, by simp only [g, hpt]⟩
  have hne : ((fun t : ℝ => (t : ℂ)) '' Set.Icc 0 L).Nonempty :=
    ⟨_, 0, ⟨le_refl _, hLpos.le⟩, rfl⟩
  rw [norm_sub_rev]
  exact (cap_segment_ge hLpos.le).trans (cap_le_of_lipschitz g hK.isBounded hne hg hS)

/-! ### Region LemLower -/

lemma lemniscate_isCompact (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) (M : ℝ) :
    IsCompact {z : ℂ | ‖P.eval z‖ ≤ M} := by
  have hdeg : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have hclosed : IsClosed {z : ℂ | ‖P.eval z‖ ≤ M} :=
    isClosed_le (Polynomial.continuous P).norm continuous_const
  apply Metric.isCompact_of_isClosed_isBounded hclosed
  have ht := Polynomial.tendsto_norm_atTop P hdeg (tendsto_norm_cocompact_atTop (E := ℂ))
  have hev := ht.eventually (Filter.eventually_gt_atTop M)
  rw [Filter.Eventually, Filter.mem_cocompact] at hev
  obtain ⟨K, hK, hKs⟩ := hev
  refine hK.isBounded.subset ?_
  intro z hz
  by_contra hzK
  have h1 : M < ‖P.eval z‖ := hKs hzK
  have h2 : ‖P.eval z‖ ≤ M := hz
  linarith

lemma lemniscate_nonempty (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) {M : ℝ} (hM : 0 ≤ M) :
    {z : ℂ | ‖P.eval z‖ ≤ M}.Nonempty := by
  have hdeg : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg
  refine ⟨z, ?_⟩
  show ‖P.eval z‖ ≤ M
  rw [Polynomial.IsRoot.def.mp hz, norm_zero]
  exact hM

lemma exists_far_value {m : ℕ} (b : Fin m → ℂ) {M : ℝ} (hM : 0 < M) :
    ∃ w : ℂ, ‖w‖ = M ∧ M ^ m ≤ ∏ i : Fin m, ‖w - b i‖ := by
  set h : ℂ → ℂ := fun u => ∏ i : Fin m, (1 - u * b i) with hh
  have hdiff : Differentiable ℂ h := by
    rw [hh]
    fun_prop
  have hr : (0 : ℝ) < 1 / M := by positivity
  obtain ⟨u0, hu0, hmax⟩ := (isCompact_sphere (0 : ℂ) (1 / M)).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hr.le) hdiff.continuous.norm.continuousOn
  have h0 : ‖h 0‖ ≤ ‖h u0‖ := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hdiff.diffContOnCl
    · intro z hz
      rw [frontier_ball (0 : ℂ) hr.ne'] at hz
      exact isMaxOn_iff.mp hmax z hz
    · exact subset_closure (Metric.mem_ball_self hr)
  have h1 : h 0 = 1 := by simp [hh]
  rw [h1, norm_one] at h0
  have hu0n : ‖u0‖ = 1 / M := by simpa using hu0
  have hu0ne : u0 ≠ 0 := by
    intro h'
    rw [h', norm_zero] at hu0n
    linarith
  refine ⟨u0⁻¹, by rw [norm_inv, hu0n]; field_simp, ?_⟩
  have hi : ∀ i, ‖u0⁻¹ - b i‖ = M * ‖1 - u0 * b i‖ := by
    intro i
    have e : u0⁻¹ - b i = u0⁻¹ * (1 - u0 * b i) := by field_simp
    rw [e, norm_mul, norm_inv, hu0n]
    field_simp
  simp_rw [hi]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hh2 : ‖h u0‖ = ∏ i : Fin m, ‖1 - u0 * b i‖ := by
    rw [hh]
    exact norm_prod _ _
  rw [← hh2]
  exact le_mul_of_one_le_right (pow_nonneg hM.le m) h0

lemma ll_multiset_prod_le_pow (s : Multiset ℂ) (g : ℂ → ℝ) (B : ℝ)
    (hg0 : ∀ z ∈ s, 0 ≤ g z) (hgB : ∀ z ∈ s, g z ≤ B) :
    (s.map g).prod ≤ B ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have ha0 := hg0 a (Multiset.mem_cons_self a s)
    have haB := hgB a (Multiset.mem_cons_self a s)
    have ih' := ih (fun z hz => hg0 z (Multiset.mem_cons_of_mem hz))
      (fun z hz => hgB z (Multiset.mem_cons_of_mem hz))
    have hnn : 0 ≤ (s.map g).prod := by
      apply Multiset.prod_nonneg
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
      exact hg0 z (Multiset.mem_cons_of_mem hz)
    exact mul_le_mul haB ih' hnn (ha0.trans haB)

lemma fiber_step (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) {M : ℝ} (hM : 0 < M) {m : ℕ}
    (f : Fin m → ℂ) :
    ∃ x : ℂ, ‖P.eval x‖ ≤ M ∧
      ((M / ‖P.leadingCoeff‖) ^ ((1 : ℝ) / (P.natDegree : ℝ))) ^ m ≤ ∏ i : Fin m, ‖f i - x‖ := by
  set d := P.natDegree with hd
  set a := P.leadingCoeff with ha
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hd
    omega
  have ha0 : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  obtain ⟨w, hw, hwM⟩ := exists_far_value (fun i => P.eval (f i)) hM
  set Q := P - Polynomial.C w with hQ
  have hQdeg : Q.natDegree = d := Polynomial.natDegree_sub_C
  have hdeg : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have hQlc : Q.leadingCoeff = a := by
    apply Polynomial.leadingCoeff_sub_of_degree_lt
    exact lt_of_le_of_lt Polynomial.degree_C_le hdeg
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := Q))
  rw [hQlc] at hfac
  set s := Q.roots with hs
  have hcard : Multiset.card s = d := by
    rw [hs, IsAlgClosed.card_roots_eq_natDegree, hQdeg]
  have heval : ∀ x : ℂ, ‖P.eval x - w‖ = ‖a‖ * (s.map (fun z => ‖x - z‖)).prod := by
    intro x
    have e1 : P.eval x - w = Q.eval x := by simp [hQ]
    rw [e1, ← hfac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      norm_mul, Multiset.norm_prod, Multiset.map_map, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro z _
    simp
  set g : ℂ → ℝ := fun z => ∏ i : Fin m, ‖f i - z‖ with hg
  have hswap : ∏ i : Fin m, (s.map (fun z => ‖f i - z‖)).prod = (s.map g).prod := by
    rw [hg, Finset.prod_eq_multiset_prod]
    simp_rw [Finset.prod_eq_multiset_prod]
    exact Multiset.prod_map_prod_map _ _
  have hprod : ∏ i : Fin m, ‖w - P.eval (f i)‖ = ‖a‖ ^ m * (s.map g).prod := by
    simp_rw [norm_sub_rev w, heval]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hswap]
  have hne : s.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  obtain ⟨z, hz, hzmax⟩ := s.toFinset.exists_max_image g hne
  have hzs : z ∈ s := Multiset.mem_toFinset.mp hz
  have hbound : (s.map g).prod ≤ g z ^ d := by
    rw [← hcard]
    apply ll_multiset_prod_le_pow s g (g z)
    · intro y _
      exact Finset.prod_nonneg (fun i _ => norm_nonneg _)
    · intro y hy
      exact hzmax y (Multiset.mem_toFinset.mpr hy)
  have hzroot : Q.IsRoot z := Polynomial.isRoot_of_mem_roots hzs
  have hPz : P.eval z = w := by
    have e := hzroot.eq_zero
    rw [hQ, Polynomial.eval_sub, Polynomial.eval_C] at e
    exact sub_eq_zero.mp e
  refine ⟨z, by rw [hPz, hw], ?_⟩
  have hB0 : 0 ≤ M / ‖a‖ := div_nonneg hM.le hapos.le
  have hc0 : 0 ≤ (M / ‖a‖) ^ ((1 : ℝ) / (d : ℝ)) := Real.rpow_nonneg hB0 _
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hcd : ((M / ‖a‖) ^ ((1 : ℝ) / (d : ℝ))) ^ d = M / ‖a‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB0, one_div_mul_cancel hdpos.ne', Real.rpow_one]
  have hgz0 : 0 ≤ g z := Finset.prod_nonneg (fun i _ => norm_nonneg _)
  rw [← pow_le_pow_iff_left₀ (pow_nonneg hc0 m) hgz0 (show d ≠ 0 by omega), ← pow_mul,
    mul_comm m d, pow_mul, hcd, div_pow, div_le_iff₀ (pow_pos hapos m)]
  calc M ^ m ≤ ∏ i : Fin m, ‖w - P.eval (f i)‖ := hwM
    _ = ‖a‖ ^ m * (s.map g).prod := hprod
    _ ≤ ‖a‖ ^ m * g z ^ d := mul_le_mul_of_nonneg_left hbound (pow_nonneg hapos.le m)
    _ = g z ^ d * ‖a‖ ^ m := mul_comm _ _

theorem lemniscate_cap_ge (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) {M : ℝ} (hM : 0 < M) :
    (M / ‖P.leadingCoeff‖) ^ ((1 : ℝ) / (P.natDegree : ℝ)) ≤ cap {z : ℂ | ‖P.eval z‖ ≤ M} := by
  apply le_cap_of_greedy (lemniscate_isCompact P hP M).isBounded
    (Real.rpow_nonneg (div_nonneg hM.le (norm_nonneg _)) _)
  intro m f _
  obtain ⟨x, hx, hxf⟩ := fiber_step P hP hM f
  exact ⟨x, hx, hxf⟩

/-! ### Region LemDet -/

lemma vprod_eq_norm_det {m : ℕ} (f : Fin m → ℂ) : vprod f = ‖(Matrix.vandermonde f).det‖ := by
  rw [Matrix.det_vandermonde, norm_prod]
  unfold vprod
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [norm_prod]
  have hset : (Finset.univ.filter (fun j : Fin m => i < j)) = Finset.Ioi i := by
    ext j
    simp
  rw [hset]
  exact Finset.prod_congr rfl (fun j _ => norm_sub_rev _ _)

lemma ld_norm_sign_smul {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : ℂ) :
    ‖Equiv.Perm.sign σ • x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  · rw [h1, one_smul]
  · rw [h1, Units.neg_smul, one_smul, norm_neg]

lemma norm_det_le_of_col_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (s : Fin m → ℝ)
    (h : ∀ i j, ‖A i j‖ ≤ s j) : ‖A.det‖ ≤ (m.factorial : ℝ) * ∏ j : Fin m, s j := by
  rw [Matrix.det_apply]
  calc ‖∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i, A (σ i) i‖
      ≤ ∑ σ : Equiv.Perm (Fin m), ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin m), ∏ j, s j := by
        refine Finset.sum_le_sum (fun σ _ => ?_)
        rw [ld_norm_sign_smul, norm_prod]
        exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => h _ _)
    _ = (m.factorial : ℝ) * ∏ j, s j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]

/-- The monic basis polynomial of degree `j` built from `P`. -/
noncomputable def basisPoly (P : Polynomial ℂ) (j : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ (j % P.natDegree) *
    (Polynomial.C (P.leadingCoeff⁻¹) * P) ^ (j / P.natDegree)

lemma ld_lc_ne_zero (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) : P.leadingCoeff ≠ 0 := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hP
  exact Polynomial.leadingCoeff_ne_zero.mpr hP0

lemma ld_normalized_monic (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) :
    (Polynomial.C (P.leadingCoeff⁻¹) * P).Monic :=
  Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (ld_lc_ne_zero P hP))

lemma basisPoly_monic (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) (j : ℕ) :
    (basisPoly P j).Monic := by
  exact (Polynomial.monic_X_pow _).mul ((ld_normalized_monic P hP).pow _)

lemma basisPoly_natDegree (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) (j : ℕ) :
    (basisPoly P j).natDegree = j := by
  have hm := ld_normalized_monic P hP
  unfold basisPoly
  rw [(Polynomial.monic_X_pow _).natDegree_mul (hm.pow _), Polynomial.natDegree_X_pow,
    hm.natDegree_pow, Polynomial.natDegree_C_mul (inv_ne_zero (ld_lc_ne_zero P hP)),
    Nat.mod_add_div']

lemma norm_basisPoly_eval_le (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) {M R : ℝ} (j : ℕ)
    {z : ℂ} (hzM : ‖P.eval z‖ ≤ M) (hzR : ‖z‖ ≤ R) :
    ‖(basisPoly P j).eval z‖ ≤
      R ^ (j % P.natDegree) * (M / ‖P.leadingCoeff‖) ^ (j / P.natDegree) := by
  have _hlc := ld_lc_ne_zero P hP
  unfold basisPoly
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    norm_mul, norm_pow, norm_inv]
  have hR : 0 ≤ R := le_trans (norm_nonneg _) hzR
  have h1 : ‖z‖ ^ (j % P.natDegree) ≤ R ^ (j % P.natDegree) :=
    pow_le_pow_left₀ (norm_nonneg _) hzR _
  have h2 : (‖P.leadingCoeff‖⁻¹ * ‖P.eval z‖) ^ (j / P.natDegree) ≤
      (M / ‖P.leadingCoeff‖) ^ (j / P.natDegree) := by
    apply pow_le_pow_left₀ (by positivity)
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hzM (norm_nonneg _)
  exact mul_le_mul h1 h2 (by positivity) (pow_nonneg hR _)

theorem vprod_lemniscate_le (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) {M R : ℝ} {m : ℕ}
    (f : Fin m → ℂ) (hfM : ∀ i, ‖P.eval (f i)‖ ≤ M) (hfR : ∀ i, ‖f i‖ ≤ R) :
    vprod f ≤ (m.factorial : ℝ) *
      ∏ j : Fin m, (R ^ ((j : ℕ) % P.natDegree) * (M / ‖P.leadingCoeff‖) ^ ((j : ℕ) / P.natDegree)) := by
  rw [vprod_eq_norm_det,
    Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde f (fun j => basisPoly P j)
      (fun j => basisPoly_natDegree P hP j) (fun j => basisPoly_monic P hP j)]
  apply norm_det_le_of_col_bound
  intro i j
  exact norm_basisPoly_eval_le P hP (j : ℕ) (hfM i) (hfR i)

/-! ### Region LemUpper -/

lemma lu_tri (n : ℕ) : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  rw [← Finset.sum_range_id, ← Finset.sum_range_id, Finset.sum_range_succ]

lemma prod_mod_div_eq (d N : ℕ) (R B : ℝ) :
    ∏ j : Fin (d * N), (R ^ ((j : ℕ) % d) * B ^ ((j : ℕ) / d)) =
      R ^ (N * (d * (d - 1) / 2)) * B ^ (d * (N * (N - 1) / 2)) := by
  rw [Fin.prod_univ_eq_prod_range (fun j => R ^ (j % d) * B ^ (j / d)) (d * N)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [mul_add_one, Finset.prod_range_add, ih]
    have hblock : ∏ x ∈ Finset.range d, (R ^ ((d * N + x) % d) * B ^ ((d * N + x) / d)) =
        ∏ x ∈ Finset.range d, (R ^ x * B ^ N) := by
      apply Finset.prod_congr rfl
      intro x hx
      rw [Finset.mem_range] at hx
      have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le x) hx
      have h1 : (d * N + x) % d = x := by
        rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hx
      have h2 : (d * N + x) / d = N := by
        rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hx, add_zero]
      rw [h1, h2]
    rw [hblock, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id,
      Finset.prod_const, Finset.card_range, lu_tri]
    ring

lemma lu_cast_half (n : ℕ) : ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [Nat.cast_div (even_iff_two_dvd.mp (Nat.even_mul_pred_self n)) (by norm_num)]
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    ring

lemma lu_rpow_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) {e c : ℝ} (h : (n : ℝ) * e = c) :
    (x ^ n) ^ e = x ^ c := by
  rw [← h, Real.rpow_mul hx, Real.rpow_natCast]

lemma lu_bound (d N : ℕ) (hd : 1 ≤ d) (hN : 2 ≤ N) {R B V : ℝ} (hR : 1 ≤ R) (hB : 0 < B)
    (hV0 : 0 ≤ V)
    (hV : V ≤ ((d * N).factorial : ℝ) *
      (R ^ (N * (d * (d - 1) / 2)) * B ^ (d * (N * (N - 1) / 2)))) :
    V ^ ((2 : ℝ) / (((d * N : ℕ) : ℝ) * (((d * N : ℕ) : ℝ) - 1))) ≤
      ((d : ℝ) * N) ^ ((2 : ℝ) / ((d : ℝ) * N - 1)) *
        R ^ (((d : ℝ) - 1) / ((d : ℝ) * N - 1)) *
        B ^ (((N : ℝ) - 1) / ((d : ℝ) * N - 1)) := by
  have hdr : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmr : (2 : ℝ) ≤ (d : ℝ) * N := by nlinarith
  have hm1 : (0 : ℝ) < (d : ℝ) * N - 1 := by linarith
  have hm0 : (0 : ℝ) < (d : ℝ) * N := by linarith
  have hcast : ((d * N : ℕ) : ℝ) = (d : ℝ) * N := by push_cast; ring
  rw [hcast]
  have he : 0 ≤ (2 : ℝ) / ((d : ℝ) * N * ((d : ℝ) * N - 1)) := by positivity
  have hR0 : 0 ≤ R := by linarith
  have hfac : ((d * N).factorial : ℝ) ≤ ((d : ℝ) * N) ^ (d * N) := by
    rw [← hcast]; exact_mod_cast Nat.factorial_le_pow (d * N)
  have hpos : 0 ≤ R ^ (N * (d * (d - 1) / 2)) * B ^ (d * (N * (N - 1) / 2)) := by positivity
  calc V ^ ((2 : ℝ) / ((d : ℝ) * N * ((d : ℝ) * N - 1)))
      ≤ (((d * N).factorial : ℝ) * (R ^ (N * (d * (d - 1) / 2)) * B ^ (d * (N * (N - 1) / 2)))) ^
          ((2 : ℝ) / ((d : ℝ) * N * ((d : ℝ) * N - 1))) :=
        Real.rpow_le_rpow hV0 hV he
    _ ≤ (((d : ℝ) * N) ^ (d * N) * (R ^ (N * (d * (d - 1) / 2)) * B ^ (d * (N * (N - 1) / 2)))) ^
          ((2 : ℝ) / ((d : ℝ) * N * ((d : ℝ) * N - 1))) := by
        apply Real.rpow_le_rpow (by positivity) _ he
        exact mul_le_mul_of_nonneg_right hfac hpos
    _ = ((d : ℝ) * N) ^ ((2 : ℝ) / ((d : ℝ) * N - 1)) *
        R ^ (((d : ℝ) - 1) / ((d : ℝ) * N - 1)) *
        B ^ (((N : ℝ) - 1) / ((d : ℝ) * N - 1)) := by
        have h1 : ((d * N : ℕ) : ℝ) * ((2 : ℝ) / ((d : ℝ) * N * ((d : ℝ) * N - 1))) =
            (2 : ℝ) / ((d : ℝ) * N - 1) := by
          rw [hcast]
          field_simp
        have h2 : ((N * (d * (d - 1) / 2) : ℕ) : ℝ) *
            ((2 : ℝ) / ((d : ℝ) * N * ((d : ℝ) * N - 1))) = ((d : ℝ) - 1) / ((d : ℝ) * N - 1) := by
          rw [Nat.cast_mul, lu_cast_half]
          field_simp
        have h3 : ((d * (N * (N - 1) / 2) : ℕ) : ℝ) *
            ((2 : ℝ) / ((d : ℝ) * N * ((d : ℝ) * N - 1))) = ((N : ℝ) - 1) / ((d : ℝ) * N - 1) := by
          rw [Nat.cast_mul, lu_cast_half]
          field_simp
        rw [Real.mul_rpow (by positivity) hpos, Real.mul_rpow (by positivity) (by positivity),
          lu_rpow_pow hm0.le _ h1, lu_rpow_pow hR0 _ h2, lu_rpow_pow hB.le _ h3, mul_assoc]

theorem capm_lemniscate_le (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) {M R : ℝ} (hM : 0 < M)
    (hR : 1 ≤ R) (hRL : ∀ z : ℂ, ‖P.eval z‖ ≤ M → ‖z‖ ≤ R) (N : ℕ) (hN : 2 ≤ N) :
    capm {z : ℂ | ‖P.eval z‖ ≤ M} (P.natDegree * N) ≤
      ((P.natDegree : ℝ) * N) ^ ((2 : ℝ) / ((P.natDegree : ℝ) * N - 1)) *
        R ^ (((P.natDegree : ℝ) - 1) / ((P.natDegree : ℝ) * N - 1)) *
        (M / ‖P.leadingCoeff‖) ^ (((N : ℝ) - 1) / ((P.natDegree : ℝ) * N - 1)) := by
  have ha : P.leadingCoeff ≠ 0 := by
    intro h
    rw [Polynomial.leadingCoeff_eq_zero] at h
    rw [h, Polynomial.natDegree_zero] at hP
    exact absurd hP (by norm_num)
  have hB : 0 < M / ‖P.leadingCoeff‖ := div_pos hM (norm_pos_iff.mpr ha)
  apply capm_le (lemniscate_nonempty P hP hM.le)
  intro f hf
  have hfM : ∀ i, ‖P.eval (f i)‖ ≤ M := hf
  have hfR : ∀ i, ‖f i‖ ≤ R := fun i => hRL _ (hf i)
  have hv := vprod_lemniscate_le P hP f hfM hfR
  rw [prod_mod_div_eq] at hv
  exact lu_bound P.natDegree N hP hN hR hB (vprod_nonneg f) hv

lemma tendsto_upper_bound (d : ℕ) (hd : 1 ≤ d) {R B : ℝ} (hR : 1 ≤ R) (hB : 0 < B) :
    Filter.Tendsto (fun N : ℕ => ((d : ℝ) * N) ^ ((2 : ℝ) / ((d : ℝ) * N - 1)) *
        R ^ (((d : ℝ) - 1) / ((d : ℝ) * N - 1)) * B ^ (((N : ℝ) - 1) / ((d : ℝ) * N - 1)))
      Filter.atTop (nhds (B ^ ((1 : ℝ) / (d : ℝ)))) := by
  have hdr : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlin : Filter.Tendsto (fun N : ℕ => (d : ℝ) * N) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hdpos tendsto_natCast_atTop_atTop
  have hlin1 : Filter.Tendsto (fun N : ℕ => (d : ℝ) * N - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ (-1) hlin
  have h1 : Filter.Tendsto (fun N : ℕ => ((d : ℝ) * N) ^ ((2 : ℝ) / ((d : ℝ) * N - 1)))
      Filter.atTop (nhds 1) := by
    have := (tendsto_rpow_div_mul_add 2 1 (-1) (by norm_num)).comp hlin
    refine this.congr (fun N => ?_)
    simp only [Function.comp_apply, one_mul]
    ring_nf
  have h2 : Filter.Tendsto (fun N : ℕ => R ^ (((d : ℝ) - 1) / ((d : ℝ) * N - 1)))
      Filter.atTop (nhds 1) := by
    have hexp : Filter.Tendsto (fun N : ℕ => ((d : ℝ) - 1) / ((d : ℝ) * N - 1))
        Filter.atTop (nhds 0) :=
      Filter.Tendsto.div_atTop tendsto_const_nhds hlin1
    have hc : ContinuousAt (fun t : ℝ => R ^ t) 0 :=
      Real.continuousAt_const_rpow (by linarith)
    have := hc.tendsto.comp hexp
    rw [Real.rpow_zero] at this
    exact this
  have h3 : Filter.Tendsto (fun N : ℕ => B ^ (((N : ℝ) - 1) / ((d : ℝ) * N - 1)))
      Filter.atTop (nhds (B ^ ((1 : ℝ) / (d : ℝ)))) := by
    have hinv : Filter.Tendsto (fun N : ℕ => 1 / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hq : Filter.Tendsto (fun N : ℕ => (1 - 1 / (N : ℝ)) / ((d : ℝ) - 1 / (N : ℝ)))
        Filter.atTop (nhds ((1 - 0) / ((d : ℝ) - 0))) :=
      Filter.Tendsto.div (tendsto_const_nhds.sub hinv) (tendsto_const_nhds.sub hinv)
        (by rw [sub_zero]; exact hdpos.ne')
    rw [sub_zero, sub_zero] at hq
    have hexp : Filter.Tendsto (fun N : ℕ => ((N : ℝ) - 1) / ((d : ℝ) * N - 1))
        Filter.atTop (nhds (1 / (d : ℝ))) := by
      refine hq.congr' ?_
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨2, fun N hN => ?_⟩
      have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      have hm1 : (d : ℝ) * N - 1 ≠ 0 := by nlinarith
      have hden : (d : ℝ) - 1 / (N : ℝ) ≠ 0 := by
        have : 1 / (N : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      rw [div_eq_div_iff hden hm1]
      field_simp
    have hc : ContinuousAt (fun t : ℝ => B ^ t) (1 / (d : ℝ)) :=
      Real.continuousAt_const_rpow hB.ne'
    exact hc.tendsto.comp hexp
  have := (h1.mul h2).mul h3
  rw [one_mul, one_mul] at this
  exact this

theorem lemniscate_cap_le (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) {M : ℝ} (hM : 0 < M) :
    cap {z : ℂ | ‖P.eval z‖ ≤ M} ≤ (M / ‖P.leadingCoeff‖) ^ ((1 : ℝ) / (P.natDegree : ℝ)) := by
  obtain ⟨R0, hR0⟩ := (lemniscate_isCompact P hP M).isBounded.subset_closedBall 0
  have hRL : ∀ z : ℂ, ‖P.eval z‖ ≤ M → ‖z‖ ≤ max 1 R0 := by
    intro z hz
    have h := hR0 hz
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact le_trans h (le_max_right _ _)
  have ha : P.leadingCoeff ≠ 0 := by
    intro h
    rw [Polynomial.leadingCoeff_eq_zero] at h
    rw [h, Polynomial.natDegree_zero] at hP
    exact absurd hP (by norm_num)
  have hB : 0 < M / ‖P.leadingCoeff‖ := div_pos hM (norm_pos_iff.mpr ha)
  apply ge_of_tendsto (tendsto_upper_bound P.natDegree hP (le_max_left 1 R0) hB)
  rw [Filter.eventually_atTop]
  refine ⟨2, fun N hN => ?_⟩
  have hdN : 2 ≤ P.natDegree * N := le_trans hN (Nat.le_mul_of_pos_left N hP)
  exact le_trans (cap_le_capm _ hdN) (capm_lemniscate_le P hP hM (le_max_left _ _) hRL N hN)

theorem part2 : ∀ (P : Polynomial ℂ) (M : ℝ), 1 ≤ P.natDegree → 0 < M →
    cap {z : ℂ | ‖P.eval z‖ ≤ M} = (M / ‖P.leadingCoeff‖) ^ ((1 : ℝ) / (P.natDegree : ℝ)) := by
  intro P M hP hM
  exact le_antisymm (lemniscate_cap_le P hP hM) (lemniscate_cap_ge P hP hM)

/-! ### Region Connect -/

lemma critPreimage_finite (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) :
    {x : ℂ | ∃ c : ℂ, P.derivative.eval c = 0 ∧ P.eval x = P.eval c}.Finite := by
  have hne : ∀ a : ℂ, P ≠ Polynomial.C a := by
    intro a h
    rw [h, Polynomial.natDegree_C] at hP
    omega
  have hd : P.derivative ≠ 0 := by
    intro h
    exact hne _ (Polynomial.eq_C_of_derivative_eq_zero h)
  have hroots : {c : ℂ | P.derivative.eval c = 0}.Finite :=
    Polynomial.finite_setOfPred_isRoot hd
  have hset : {x : ℂ | ∃ c : ℂ, P.derivative.eval c = 0 ∧ P.eval x = P.eval c} =
      ⋃ c ∈ {c : ℂ | P.derivative.eval c = 0}, (fun x => P.eval x) ⁻¹' {P.eval c} := by
    ext x
    simp
  rw [hset]
  refine hroots.biUnion fun c _ => ?_
  rw [Polynomial.preimage_eval_singleton (hne _)]
  exact Polynomial.rootSet_finite _ _

lemma exists_path_avoiding {E : Set ℂ} (hE : E.Finite) {z z' : ℂ} (hz : z ∉ E) (hz' : z' ∉ E) :
    ∃ γ : Path z z', ∀ t, γ t ∉ E := by
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hpc := hE.countable.isPathConnected_compl_of_one_lt_rank hr
  have hj := hpc.joinedIn z hz z' hz'
  exact ⟨hj.somePath, fun t => hj.somePath_mem t⟩

lemma cn_max_eq_one {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ ≤ r) :
    max 1 (‖w‖ / r) = 1 := by
  apply max_eq_left
  rw [div_le_one hr]
  exact hw

lemma cn_H_eq_self {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ ≤ r) (θ : ℝ) :
    (((1 - θ + θ / max 1 (‖w‖ / r) : ℝ) : ℂ) * w) = w := by
  rw [cn_max_eq_one hr hw]
  simp

lemma cn_H_norm_ge {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : r < ‖w‖) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) : r ≤ ‖(((1 - θ + θ / max 1 (‖w‖ / r) : ℝ) : ℂ) * w)‖ := by
  have hwpos : 0 < ‖w‖ := hr.trans hw
  have hm : max 1 (‖w‖ / r) = ‖w‖ / r := by
    apply max_eq_right
    rw [le_div_iff₀ hr]
    linarith
  have hfac : 1 - θ + θ / (‖w‖ / r) = 1 - θ + θ * r / ‖w‖ := by
    rw [div_div_eq_mul_div]
  have hnn : 0 ≤ 1 - θ + θ * r / ‖w‖ := by
    have : 0 ≤ θ * r / ‖w‖ := by positivity
    linarith
  rw [hm, hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  have hexp : (1 - θ + θ * r / ‖w‖) * ‖w‖ = (1 - θ) * ‖w‖ + θ * r := by
    field_simp
  rw [hexp]
  nlinarith

lemma cn_H_norm_le {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ‖(((1 - 1 + 1 / max 1 (‖w‖ / r) : ℝ) : ℂ) * w)‖ ≤ r := by
  have hmpos : 0 < max 1 (‖w‖ / r) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hfac : (1 : ℝ) - 1 + 1 / max 1 (‖w‖ / r) = 1 / max 1 (‖w‖ / r) := by ring
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [one_div_mul_eq_div, div_le_iff₀ hmpos]
  have h2 : ‖w‖ / r ≤ max 1 (‖w‖ / r) := le_max_right _ _
  rw [div_le_iff₀ hr] at h2
  linarith

lemma cn_H_not_mem {r : ℝ} (hr : 0 < r) {S : Set ℂ} (hS : ∀ v ∈ S, ‖v‖ < r) {w : ℂ}
    (hw : w ∉ S) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (((1 - θ + θ / max 1 (‖w‖ / r) : ℝ) : ℂ) * w) ∉ S := by
  intro hmem
  rcases le_or_gt ‖w‖ r with hle | hlt
  · rw [cn_H_eq_self hr hle] at hmem
    exact hw hmem
  · exact absurd (hS _ hmem) (not_lt.2 (cn_H_norm_ge hr hlt h0 h1))

lemma cn_H_cont {r : ℝ} {α : Type*} [TopologicalSpace α] (f : α → ℝ) (g : α → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => (((1 - f a + f a / max 1 (‖g a‖ / r) : ℝ) : ℂ) * g a)) := by
  have hm : Continuous (fun a => max 1 (‖g a‖ / r)) := by fun_prop
  have hfac : Continuous (fun a => (1 - f a + f a / max 1 (‖g a‖ / r) : ℝ)) :=
    (continuous_const.sub hf).add
      (hf.div hm fun a => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')
  exact (Complex.continuous_ofReal.comp hfac).mul hg

theorem exists_path_in_sublevel (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) {r : ℝ}
    (hcrit : ∀ c : ℂ, P.derivative.eval c = 0 → ‖P.eval c‖ < r) {z z' : ℂ}
    (hz : ‖P.eval z‖ < r) (hz' : ‖P.eval z'‖ < r)
    (hzc : ∀ c : ℂ, P.derivative.eval c = 0 → P.eval z ≠ P.eval c)
    (hz'c : ∀ c : ℂ, P.derivative.eval c = 0 → P.eval z' ≠ P.eval c) :
    ∃ γ : Path z z', ∀ t, ‖P.eval (γ t)‖ ≤ r := by
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hz
  set S : Set ℂ := (fun x => P.eval x) '' {k | P.derivative.eval k = 0} with hS_def
  have hS : ∀ v ∈ S, ‖v‖ < r := by
    rintro v ⟨k, hk, rfl⟩
    exact hcrit k hk
  have cov : IsCoveringMap (Sᶜ.restrictPreimage (fun x => P.eval x)) :=
    (Polynomial.isCoveringMapOn_eval P).isCoveringMap_restrictPreimage
  have hzE : z ∉ {x : ℂ | ∃ c : ℂ, P.derivative.eval c = 0 ∧ P.eval x = P.eval c} := by
    rintro ⟨c, hc, h⟩
    exact hzc c hc h
  have hz'E : z' ∉ {x : ℂ | ∃ c : ℂ, P.derivative.eval c = 0 ∧ P.eval x = P.eval c} := by
    rintro ⟨c, hc, h⟩
    exact hz'c c hc h
  obtain ⟨g0, hg0⟩ := exists_path_avoiding (critPreimage_finite P hP) hzE hz'E
  have hg0s : ∀ t, P.eval (g0 t) ∈ Sᶜ := by
    rintro t ⟨k, hk, hkeq⟩
    exact hg0 t ⟨k, hk, hkeq.symm⟩
  have hPc : Continuous (fun x => P.eval x) := Polynomial.continuous P
  have hHmem : ∀ (θ : ℝ), 0 ≤ θ → θ ≤ 1 → ∀ t : unitInterval,
      (((1 - θ + θ / max 1 (‖P.eval (g0 t)‖ / r) : ℝ) : ℂ) * P.eval (g0 t)) ∈ Sᶜ :=
    fun θ h0 h1 t => cn_H_not_mem hr hS (hg0s t) h0 h1
  let sgE : C(unitInterval, ↥((fun x => P.eval x) ⁻¹' Sᶜ)) :=
    ⟨fun t => ⟨g0 t, hg0s t⟩, by fun_prop⟩
  let γ₀ : C(unitInterval, ↥(Sᶜ)) := ⟨fun t => ⟨P.eval (g0 t), hg0s t⟩, by fun_prop⟩
  let γ₁ : C(unitInterval, ↥(Sᶜ)) :=
    ⟨fun t => ⟨(((1 - 1 + 1 / max 1 (‖P.eval (g0 t)‖ / r) : ℝ) : ℂ) * P.eval (g0 t)),
      hHmem 1 zero_le_one le_rfl t⟩, by
        apply Continuous.subtype_mk
        exact cn_H_cont (r := r) (fun _ => 1) (fun t => P.eval (g0 t)) continuous_const
          (hPc.comp g0.continuous)⟩
  let F : ContinuousMap.HomotopyRel γ₀ γ₁ {0, 1} :=
    { toFun := fun q => ⟨(((1 - (q.1 : ℝ) + (q.1 : ℝ) / max 1 (‖P.eval (g0 q.2)‖ / r) : ℝ) : ℂ) *
          P.eval (g0 q.2)), hHmem q.1 q.1.2.1 q.1.2.2 q.2⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact cn_H_cont (r := r) (fun q : unitInterval × unitInterval => (q.1 : ℝ))
          (fun q : unitInterval × unitInterval => P.eval (g0 q.2))
          (continuous_subtype_val.comp continuous_fst) (hPc.comp (g0.continuous.comp continuous_snd))
      map_zero_left := fun t => by
        apply Subtype.ext
        simp [γ₀]
      map_one_left := fun t => by
        apply Subtype.ext
        simp [γ₁]
      prop' := fun θ x hx => by
        apply Subtype.ext
        rcases hx with rfl | rfl
        · show (((1 - (θ : ℝ) + (θ : ℝ) / max 1 (‖P.eval (g0 0)‖ / r) : ℝ) : ℂ) *
              P.eval (g0 0)) = P.eval (g0 0)
          rw [g0.source]
          exact cn_H_eq_self hr hz.le _
        · show (((1 - (θ : ℝ) + (θ : ℝ) / max 1 (‖P.eval (g0 1)‖ / r) : ℝ) : ℂ) *
              P.eval (g0 1)) = P.eval (g0 1)
          rw [g0.target]
          exact cn_H_eq_self hr hz'.le _ }
  have h : γ₀.HomotopicRel γ₁ {0, 1} := ⟨F⟩
  have h₀ : γ₀ 0 = Sᶜ.restrictPreimage (fun x => P.eval x) (sgE 0) := rfl
  have h₁ : γ₁ 0 = Sᶜ.restrictPreimage (fun x => P.eval x) (sgE 0) := by
    apply Subtype.ext
    show (((1 - 1 + 1 / max 1 (‖P.eval (g0 0)‖ / r) : ℝ) : ℂ) * P.eval (g0 0)) = P.eval (g0 0)
    rw [g0.source]
    exact cn_H_eq_self hr hz.le _
  have hlift0 : sgE = cov.liftPath γ₀ (sgE 0) h₀ := (cov.eq_liftPath_iff' h₀).2 ⟨rfl, rfl⟩
  have hend := cov.liftPath_apply_one_eq_of_homotopicRel h (sgE 0) h₀ h₁
  have hG0 : cov.liftPath γ₁ (sgE 0) h₁ 0 = sgE 0 := cov.liftPath_zero γ₁ (sgE 0) h₁
  have hG1 : (cov.liftPath γ₁ (sgE 0) h₁ 1).1 = z' := by
    rw [← hend, ← hlift0]
    exact g0.target
  have hlifts := cov.liftPath_lifts γ₁ (sgE 0) h₁
  have hGP : ∀ t, P.eval (cov.liftPath γ₁ (sgE 0) h₁ t).1 =
      (((1 - 1 + 1 / max 1 (‖P.eval (g0 t)‖ / r) : ℝ) : ℂ) * P.eval (g0 t)) := by
    intro t
    exact congrArg (fun f => (f t).1) hlifts
  refine ⟨{ toFun := fun t => (cov.liftPath γ₁ (sgE 0) h₁ t).1
            continuous_toFun := continuous_subtype_val.comp (cov.liftPath γ₁ (sgE 0) h₁).continuous
            source' := ?_
            target' := hG1 }, ?_⟩
  · show (cov.liftPath γ₁ (sgE 0) h₁ 0).1 = z
    rw [hG0]
    exact g0.source
  · intro t
    show ‖P.eval (cov.liftPath γ₁ (sgE 0) h₁ t).1‖ ≤ r
    rw [hGP]
    exact cn_H_norm_le hr _

/-! ### Region ThmA -/

lemma ta_path_bound (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) {r : ℝ} (hr : 0 < r)
    (hcrit : ∀ c : ℂ, P.derivative.eval c = 0 → ‖P.eval c‖ < r) {z z' : ℂ}
    (hz : ‖P.eval z‖ < r) (hz' : ‖P.eval z'‖ < r)
    (hzE : z ∉ {x : ℂ | ∃ c : ℂ, P.derivative.eval c = 0 ∧ P.eval x = P.eval c})
    (hz'E : z' ∉ {x : ℂ | ∃ c : ℂ, P.derivative.eval c = 0 ∧ P.eval x = P.eval c}) :
    ‖z - z'‖ / 4 ≤ (r / ‖P.leadingCoeff‖) ^ ((1 : ℝ) / (P.natDegree : ℝ)) := by
  have hzc : ∀ c : ℂ, P.derivative.eval c = 0 → P.eval z ≠ P.eval c :=
    fun c hc he => hzE ⟨c, hc, he⟩
  have hz'c : ∀ c : ℂ, P.derivative.eval c = 0 → P.eval z' ≠ P.eval c :=
    fun c hc he => hz'E ⟨c, hc, he⟩
  obtain ⟨γ, hγ⟩ := exists_path_in_sublevel P hP hcrit hz hz' hzc hz'c
  have hK1 : IsCompact (Set.range γ) := isCompact_range γ.continuous
  have hK2 : IsConnected (Set.range γ) := isConnected_range γ.continuous
  have hzK : z ∈ Set.range γ := ⟨0, γ.source⟩
  have hz'K : z' ∈ Set.range γ := ⟨1, γ.target⟩
  have h1 := part1 (Set.range γ) hK1 hK2 z hzK z' hz'K
  have hsub : Set.range γ ⊆ {w : ℂ | ‖P.eval w‖ ≤ r} := by
    rintro _ ⟨t, rfl⟩
    exact hγ t
  have h2 := cap_mono hsub ⟨z, hzK⟩ (lemniscate_isCompact P hP r).isBounded
  have h3 := lemniscate_cap_le P hP hr
  linarith

lemma ta_approx (P : Polynomial ℂ) {E : Set ℂ} (hE : E.Finite) {r : ℝ} {z0 : ℂ}
    (h0 : ‖P.eval z0‖ < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℂ, z ∉ E ∧ ‖P.eval z‖ < r ∧ ‖z0 - z‖ < ε := by
  have hD : Dense Eᶜ := hE.countable.dense_compl ℂ
  have hU : IsOpen (Metric.ball z0 ε ∩ {w : ℂ | ‖P.eval w‖ < r}) :=
    Metric.isOpen_ball.inter (isOpen_lt P.continuous.norm continuous_const)
  obtain ⟨z, ⟨hzb, hzr⟩, hzE⟩ :=
    hD.inter_open_nonempty _ hU ⟨z0, Metric.mem_ball_self hε, h0⟩
  refine ⟨z, hzE, hzr, ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact hzb

theorem sublevel_diam_bound (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) {M0 : ℝ}
    (hcrit : ∀ c : ℂ, P.derivative.eval c = 0 → ‖P.eval c‖ ≤ M0) {z0 z1 : ℂ}
    (h0 : ‖P.eval z0‖ ≤ M0) (h1 : ‖P.eval z1‖ ≤ M0) :
    ‖z0 - z1‖ / 4 ≤ (M0 / ‖P.leadingCoeff‖) ^ ((1 : ℝ) / (P.natDegree : ℝ)) := by
  have hM0 : 0 ≤ M0 := (norm_nonneg _).trans h0
  have hE := critPreimage_finite P hP
  have key : ∀ r : ℝ, M0 < r →
      ‖z0 - z1‖ / 4 ≤ (r / ‖P.leadingCoeff‖) ^ ((1 : ℝ) / (P.natDegree : ℝ)) := by
    intro r hr
    have hr0 : 0 < r := lt_of_le_of_lt hM0 hr
    have hcrit' : ∀ c : ℂ, P.derivative.eval c = 0 → ‖P.eval c‖ < r :=
      fun c hc => lt_of_le_of_lt (hcrit c hc) hr
    have hle : ‖z0 - z1‖ ≤
        4 * (r / ‖P.leadingCoeff‖) ^ ((1 : ℝ) / (P.natDegree : ℝ)) := by
      refine le_of_forall_pos_le_add (fun ε hε => ?_)
      obtain ⟨z, hzE, hzr, hzd⟩ := ta_approx P hE (lt_of_le_of_lt h0 hr) (half_pos hε)
      obtain ⟨z', hz'E, hz'r, hz'd⟩ := ta_approx P hE (lt_of_le_of_lt h1 hr) (half_pos hε)
      have hb := ta_path_bound P hP hr0 hcrit' hzr hz'r hzE hz'E
      have htri : ‖z0 - z1‖ ≤ ‖z0 - z‖ + ‖z - z'‖ + ‖z1 - z'‖ := by
        calc ‖z0 - z1‖ = ‖(z0 - z) + (z - z') - (z1 - z')‖ := by congr 1; ring
          _ ≤ ‖(z0 - z) + (z - z')‖ + ‖z1 - z'‖ := norm_sub_le _ _
          _ ≤ ‖z0 - z‖ + ‖z - z'‖ + ‖z1 - z'‖ := by
            gcongr
            exact norm_add_le _ _
      linarith
    linarith
  have hcont : Continuous
      (fun x : ℝ => (x / ‖P.leadingCoeff‖) ^ ((1 : ℝ) / (P.natDegree : ℝ))) := by
    refine (continuous_id.div_const _).rpow_const (fun x => Or.inr ?_)
    positivity
  have ht : Filter.Tendsto
      (fun x : ℝ => (x / ‖P.leadingCoeff‖) ^ ((1 : ℝ) / (P.natDegree : ℝ)))
      (nhdsWithin M0 (Set.Ioi M0))
      (nhds ((M0 / ‖P.leadingCoeff‖) ^ ((1 : ℝ) / (P.natDegree : ℝ)))) :=
    (hcont.tendsto M0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using key r hr

lemma PP_natDegree (n : ℕ) (ζ : Fin n → ℂ) (hζ : ∀ j, ζ j ≠ 0) :
    (DSRM.PP n ζ).natDegree = n + 1 := by
  have h0 : (DSRM.PP n ζ).natDegree ≠ 0 := by
    intro h
    rw [Polynomial.natDegree_eq_zero] at h
    obtain ⟨x, hx⟩ := h
    have := DSRM.PP_derivative n ζ
    rw [← hx, Polynomial.derivative_C] at this
    exact DSRM.A_Pp_ne_zero n ζ this.symm
  have h1 := Polynomial.natDegree_derivative (DSRM.PP n ζ)
  rw [DSRM.PP_derivative, DSRM.A_Pp_natDegree n ζ hζ] at h1
  omega

lemma ta_factor_leadingCoeff (c : ℂ) (hc : c ≠ 0) :
    ((1 : Polynomial ℂ) - Polynomial.C c * Polynomial.X).leadingCoeff = -c := by
  have : (1 : Polynomial ℂ) - Polynomial.C c * Polynomial.X
      = Polynomial.C (-c) * Polynomial.X + Polynomial.C 1 := by
    simp only [Polynomial.C_neg, Polynomial.C_1]; ring
  rw [this]
  exact Polynomial.leadingCoeff_linear (neg_ne_zero.mpr hc)

lemma ta_Pp_coeff_n (n : ℕ) (ζ : Fin n → ℂ) (hζ : ∀ j, ζ j ≠ 0) :
    (DSRM.Pp n ζ).coeff n = ∏ j : Fin n, -(ζ j)⁻¹ := by
  have h := DSRM.A_Pp_natDegree n ζ hζ
  have : (DSRM.Pp n ζ).coeff n = (DSRM.Pp n ζ).leadingCoeff := by
    rw [Polynomial.leadingCoeff, h]
  rw [this]
  unfold DSRM.Pp
  rw [Polynomial.leadingCoeff_prod]
  exact Finset.prod_congr rfl (fun j _ => ta_factor_leadingCoeff _ (inv_ne_zero (hζ j)))

lemma ta_PP_leadingCoeff (n : ℕ) (ζ : Fin n → ℂ) (hζ : ∀ j, ζ j ≠ 0) :
    (DSRM.PP n ζ).leadingCoeff = (∏ j : Fin n, -(ζ j)⁻¹) / ((n + 1 : ℕ) : ℂ) := by
  rw [Polynomial.leadingCoeff, PP_natDegree n ζ hζ]
  unfold DSRM.PP
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single n]
  · simp [ta_Pp_coeff_n n ζ hζ]
  · intro b _ hb
    rw [ite_eq_right_iff]
    intro hb2
    omega
  · intro hn
    simp at hn

lemma PP_norm_leadingCoeff (n : ℕ) (ζ : Fin n → ℂ) (hζ : ∀ j, ζ j ≠ 0) :
    ‖(DSRM.PP n ζ).leadingCoeff‖ = 1 / (((n : ℝ) + 1) * ∏ j : Fin n, ‖ζ j‖) := by
  rw [ta_PP_leadingCoeff n ζ hζ, norm_div, norm_prod]
  simp only [norm_neg, norm_inv]
  rw [Finset.prod_inv_distrib]
  have h1 : ‖((n + 1 : ℕ) : ℂ)‖ = (n : ℝ) + 1 := by
    rw [Complex.norm_natCast]; push_cast; ring
  rw [h1]
  have h2 : (0 : ℝ) < ∏ j : Fin n, ‖ζ j‖ :=
    Finset.prod_pos (fun j _ => norm_pos_iff.mpr (hζ j))
  field_simp

lemma PP_crit (n : ℕ) (ζ : Fin n → ℂ) (hζ : ∀ j, ζ j ≠ 0) (c : ℂ)
    (hc : (DSRM.PP n ζ).derivative.eval c = 0) : ∃ j : Fin n, c = ζ j := by
  rw [DSRM.PP_derivative] at hc
  unfold DSRM.Pp at hc
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hc
  obtain ⟨k, _, hk⟩ := hc
  refine ⟨k, ?_⟩
  have hzk := hζ k
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at hk
  field_simp at hk
  linear_combination -hk

lemma integral_eq_PP (n : ℕ) (ζ : Fin n → ℂ) (hζ : ∀ j, ζ j ≠ 0) (k : Fin n) :
    ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (ζ k / ζ j)) =
      (DSRM.PP n ζ).eval (ζ k) / ζ k := by
  have h := DSRM.poly_eval_sub_eval_zero_eq_integral (DSRM.PP n ζ) (ζ k)
  rw [DSRM.PP_eval_zero, sub_zero, DSRM.PP_derivative] at h
  have h2 : (fun t : ℝ => ζ k * (DSRM.Pp n ζ).eval ((t : ℂ) * ζ k)) =
      (fun t : ℝ => ζ k * ∏ j : Fin n, (1 - (t : ℂ) * (ζ k / ζ j))) := by
    funext t
    congr 1
    unfold DSRM.Pp
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    rw [div_eq_mul_inv]
    ring
  rw [h2, intervalIntegral.integral_const_mul] at h
  rw [h, mul_div_cancel_left₀ _ (hζ k)]

theorem thmA_core (n : ℕ) (ζ : Fin n → ℂ) (hζ : ∀ j, ζ j ≠ 0) (k0 : Fin n) (V : ℝ)
    (hV : ∀ k : Fin n,
      ‖((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (ζ k / ζ j))‖ ≤ V)
    (hk0 : ∀ j : Fin n, ‖ζ j‖ ≤ ‖ζ k0‖) :
    (‖ζ k0‖ / 4) ^ (n + 1) ≤ V * ‖ζ k0‖ * ∏ j : Fin n, ‖ζ j‖ := by
  have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV k0)
  have hval : ∀ k : Fin n,
      ‖(DSRM.PP n ζ).eval (ζ k)‖ ≤ V * ‖ζ k0‖ / ((n : ℝ) + 1) := by
    intro k
    have h1 := hV k
    rw [integral_eq_PP n ζ hζ k, norm_mul, norm_div, Complex.norm_natCast] at h1
    push_cast at h1
    have hzk : 0 < ‖ζ k‖ := norm_pos_iff.mpr (hζ k)
    have e : ‖(DSRM.PP n ζ).eval (ζ k)‖ =
        (((n : ℝ) + 1) * (‖(DSRM.PP n ζ).eval (ζ k)‖ / ‖ζ k‖)) * ‖ζ k‖ / ((n : ℝ) + 1) := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul h1 (hk0 k) (norm_nonneg _) hV0) hd.le
  have hP : 1 ≤ (DSRM.PP n ζ).natDegree := by rw [PP_natDegree n ζ hζ]; omega
  have hcrit : ∀ c : ℂ, (DSRM.PP n ζ).derivative.eval c = 0 →
      ‖(DSRM.PP n ζ).eval c‖ ≤ V * ‖ζ k0‖ / ((n : ℝ) + 1) := by
    intro c hc
    obtain ⟨j, rfl⟩ := PP_crit n ζ hζ c hc
    exact hval j
  have h0 : ‖(DSRM.PP n ζ).eval 0‖ ≤ V * ‖ζ k0‖ / ((n : ℝ) + 1) := by
    rw [DSRM.PP_eval_zero, norm_zero]
    exact div_nonneg (mul_nonneg hV0 (norm_nonneg _)) hd.le
  have hb := sublevel_diam_bound (DSRM.PP n ζ) hP hcrit (hval k0) h0
  rw [sub_zero, PP_natDegree n ζ hζ, PP_norm_leadingCoeff n ζ hζ] at hb
  have hX : V * ‖ζ k0‖ / ((n : ℝ) + 1) / (1 / (((n : ℝ) + 1) * ∏ j : Fin n, ‖ζ j‖)) =
      V * ‖ζ k0‖ * ∏ j : Fin n, ‖ζ j‖ := by
    field_simp
  rw [hX] at hb
  have hX0 : 0 ≤ V * ‖ζ k0‖ * ∏ j : Fin n, ‖ζ j‖ :=
    mul_nonneg (mul_nonneg hV0 (norm_nonneg _)) (Finset.prod_nonneg (fun j _ => norm_nonneg _))
  have hpow := pow_le_pow_left₀ (by positivity) hb (n + 1)
  rwa [one_div, Real.rpow_inv_natCast_pow hX0 (Nat.succ_ne_zero n)] at hpow

/-! ### Region MAIN -/

theorem part3 : ∀ (n : ℕ) (ζ : Fin n → ℂ) (hn : 1 ≤ n), (∀ j, ζ j ≠ 0) → let d : ℕ := n + 1; let v : Fin n → ℂ := fun k => (d : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (ζ k / ζ j)); let Mval : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun k => ‖v k‖); let zmax : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => ‖ζ j‖); let G : ℝ := (∏ j : Fin n, ‖ζ j‖) ^ ((1 : ℝ) / (n : ℝ)); (1 / 4 : ℝ) * (zmax / (4 * G)) ^ n ≤ Mval ∧ (G / zmax ≤ (1 / 4 : ℝ) * (4 : ℝ) ^ (-(1 : ℝ) / (n : ℝ)) → ∃ k : Fin n, (1 : ℝ) ≤ ‖v k‖) := by
  intro n ζ hn hζ d v Mval zmax G
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨k0, -, hk0eq⟩ := Finset.exists_mem_eq_sup' hne (fun j => ‖ζ j‖)
  have hzmax : zmax = ‖ζ k0‖ := hk0eq
  have hk0 : ∀ j : Fin n, ‖ζ j‖ ≤ ‖ζ k0‖ := by
    intro j
    rw [← hzmax]
    exact Finset.le_sup' (fun j => ‖ζ j‖) (Finset.mem_univ j)
  have hV : ∀ k : Fin n,
      ‖((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (ζ k / ζ j))‖ ≤ Mval := by
    intro k
    exact Finset.le_sup' (fun k => ‖v k‖) (Finset.mem_univ k)
  have hA := thmA_core n ζ hζ k0 Mval hV hk0
  rw [← hzmax] at hA
  have hz0 : 0 < zmax := by
    rw [hzmax]
    exact norm_pos_iff.mpr (hζ k0)
  have hPi : 0 < ∏ j : Fin n, ‖ζ j‖ := Finset.prod_pos (fun j _ => norm_pos_iff.mpr (hζ j))
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hG0 : 0 < G := Real.rpow_pos_of_pos hPi _
  have hGn : G ^ n = ∏ j : Fin n, ‖ζ j‖ := by
    show ((∏ j : Fin n, ‖ζ j‖) ^ ((1 : ℝ) / (n : ℝ))) ^ n = ∏ j : Fin n, ‖ζ j‖
    rw [← Real.rpow_natCast, ← Real.rpow_mul hPi.le]
    rw [show (1 : ℝ) / (n : ℝ) * (n : ℝ) = 1 by field_simp]
    exact Real.rpow_one _
  have ha : (1 / 4 : ℝ) * (zmax / (4 * G)) ^ n ≤ Mval := by
    have hkey : (1 / 4 : ℝ) * (zmax / (4 * G)) ^ n
        = (zmax / 4) ^ (n + 1) / (zmax * ∏ j : Fin n, ‖ζ j‖) := by
      rw [← hGn, div_pow, div_pow, mul_pow, pow_succ, pow_succ]
      field_simp
    rw [hkey, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨ha, ?_⟩
  intro hb
  set c : ℝ := (4 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hcn : c ^ n = 4 := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show (1 : ℝ) / (n : ℝ) * (n : ℝ) = 1 by field_simp]
    exact Real.rpow_one _
  have hb' : G / zmax ≤ (1 / 4 : ℝ) * c⁻¹ := by
    rw [hc, ← Real.rpow_neg (by norm_num), ← neg_div]
    exact hb
  have hcle : c ≤ zmax / (4 * G) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ hz0] at hb'
    have h1 : c * (G * c⁻¹) = G := by field_simp
    nlinarith
  have h4 : (4 : ℝ) ≤ (zmax / (4 * G)) ^ n := by
    calc (4 : ℝ) = c ^ n := hcn.symm
      _ ≤ (zmax / (4 * G)) ^ n := pow_le_pow_left₀ hc0.le hcle n
  have hM1 : (1 : ℝ) ≤ Mval := by linarith
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' hne (fun k => ‖v k‖)
  refine ⟨k, ?_⟩
  have hk' : Mval = ‖v k‖ := hk
  rw [← hk']
  exact hM1

theorem main_statement : (by
  classical
  exact (let cap : Set ℂ → ℝ := fun K => ⨅ m : {m : ℕ // 2 ≤ m}, sSup ((fun f : Fin m.1 → ℂ => (∏ i : Fin m.1, ∏ j ∈ Finset.univ.filter (fun j : Fin m.1 => i < j), ‖f i - f j‖) ^ ((2 : ℝ) / ((m.1 : ℝ) * ((m.1 : ℝ) - 1)))) '' {f : Fin m.1 → ℂ | ∀ i, f i ∈ K}); (∀ (K : Set ℂ), IsCompact K → IsConnected K → ∀ z ∈ K, ∀ w ∈ K, ‖z - w‖ / 4 ≤ cap K) ∧ (∀ (P : Polynomial ℂ) (M : ℝ), 1 ≤ P.natDegree → 0 < M → cap {z : ℂ | ‖P.eval z‖ ≤ M} = (M / ‖P.leadingCoeff‖) ^ ((1 : ℝ) / (P.natDegree : ℝ))) ∧ (∀ (n : ℕ) (ζ : Fin n → ℂ) (hn : 1 ≤ n), (∀ j, ζ j ≠ 0) → let d : ℕ := n + 1; let v : Fin n → ℂ := fun k => (d : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (ζ k / ζ j)); let Mval : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun k => ‖v k‖); let zmax : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => ‖ζ j‖); let G : ℝ := (∏ j : Fin n, ‖ζ j‖) ^ ((1 : ℝ) / (n : ℝ)); (1 / 4 : ℝ) * (zmax / (4 * G)) ^ n ≤ Mval ∧ (G / zmax ≤ (1 / 4 : ℝ) * (4 : ℝ) ^ (-(1 : ℝ) / (n : ℝ)) → ∃ k : Fin n, (1 : ℝ) ≤ ‖v k‖)))) := by
  intro cap
  exact ⟨part1, part2, part3⟩

end LemCapFS

/-! ### Region FINAL -/

theorem Conjectures.Goldbach.DualsmaleLemniscateCapacityAndFeketeSzego : (by
  classical
  exact (let cap : Set ℂ → ℝ := fun K => ⨅ m : {m : ℕ // 2 ≤ m}, sSup ((fun f : Fin m.1 → ℂ => (∏ i : Fin m.1, ∏ j ∈ Finset.univ.filter (fun j : Fin m.1 => i < j), ‖f i - f j‖) ^ ((2 : ℝ) / ((m.1 : ℝ) * ((m.1 : ℝ) - 1)))) '' {f : Fin m.1 → ℂ | ∀ i, f i ∈ K}); (∀ (K : Set ℂ), IsCompact K → IsConnected K → ∀ z ∈ K, ∀ w ∈ K, ‖z - w‖ / 4 ≤ cap K) ∧ (∀ (P : Polynomial ℂ) (M : ℝ), 1 ≤ P.natDegree → 0 < M → cap {z : ℂ | ‖P.eval z‖ ≤ M} = (M / ‖P.leadingCoeff‖) ^ ((1 : ℝ) / (P.natDegree : ℝ))) ∧ (∀ (n : ℕ) (ζ : Fin n → ℂ) (hn : 1 ≤ n), (∀ j, ζ j ≠ 0) → let d : ℕ := n + 1; let v : Fin n → ℂ := fun k => (d : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (ζ k / ζ j)); let Mval : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun k => ‖v k‖); let zmax : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => ‖ζ j‖); let G : ℝ := (∏ j : Fin n, ‖ζ j‖) ^ ((1 : ℝ) / (n : ℝ)); (1 / 4 : ℝ) * (zmax / (4 * G)) ^ n ≤ Mval ∧ (G / zmax ≤ (1 / 4 : ℝ) * (4 : ℝ) ^ (-(1 : ℝ) / (n : ℝ)) → ∃ k : Fin n, (1 : ℝ) ≤ ‖v k‖)))) := by
  exact LemCapFS.main_statement
