import Mathlib
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.TwoStageSieve
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.RichertP2

/-!
# Two-Stage Sieve Combination (`< z₀` Fundamental Lemma + `[z₀, z)` Well-Factorable Sieve)

Applies `GaussianChen.linear_sieve_main_bounds`, `abs_wfG_sub_le`, and `wfSum_bilinear_error_bound`
to produce:
1. `quad_lower_sieve_bound` for `#{k ≤ X : ∀ p < z, ¬(p ∣ g(k))}` at `u = 9/2`,
2. `quad_richert_prime_upper_sieve_bound` for `∑_{z ≤ q < y} (1 - log q / log y) * #{k ≤ X : q ∣ g(k), ∀ p < z, ¬(p ∣ g(k))}`
   using `GaussianChen.sieveConst * richertFUb (log (D₁ / q) / log z)`.
-/

noncomputable section

open Finset Real
open scoped BigOperators Classical

namespace Iwaniec1978

/-- For any prime `p` with `¬(p ∣ g.badMod)`, either `g.rho p = 0` or `g.rho p = 2`. -/
lemma rho_prime_zero_or_two (g : QuadPoly) {p : ℕ} (hp : p.Prime) (hbad : ¬(p ∣ g.badMod)) :
    g.rho p = 0 ∨ g.rho p = 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hleg := g.rho_prime_eq_legendre hbad
  have hpD : ¬((p : ℤ) ∣ g.disc) := by
    intro h; apply hbad
    unfold QuadPoly.badMod
    exact dvd_mul_of_dvd_right (Int.natCast_dvd.mp h) _
  have hD_ne : (g.disc : ZMod p) ≠ 0 := fun h0 =>
    hpD ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  rcases legendreSym.eq_one_or_neg_one p hD_ne with h1 | h1
  · right; rw [h1] at hleg; omega
  · left; rw [h1] at hleg; omega

/-- If `p.Prime` divides `g.eval k` for some `k : ℤ`, then `g.rho p ≠ 0`. -/
lemma rho_ne_zero_of_dvd_eval (g : QuadPoly) {p : ℕ} (hp : p.Prime) {k : ℤ}
    (hdvd : (p : ℤ) ∣ g.eval k) : g.rho p ≠ 0 := by
  have hp_pos : 0 < p := hp.pos
  let r : ℕ := (k % (p : ℤ)).toNat
  have hr_lt : r < p := by
    have h1 : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k (by exact_mod_cast hp_pos.ne')
    have h2 : k % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos k (by exact_mod_cast hp_pos)
    omega
  have hr_mod : ((r : ℤ) : ZMod p) = (k : ZMod p) := by
    have h1 : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k (by exact_mod_cast hp_pos.ne')
    have h2 : (r : ℤ) = k % (p : ℤ) := Int.toNat_of_nonneg h1
    rw [h2, ZMod.intCast_eq_intCast_iff]
    exact Int.mod_modEq k (p : ℤ)
  have hrdvd : (p : ℤ) ∣ g.eval (r : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd ⊢
    rw [g.eval_mod_eq hr_mod]; exact hdvd
  have hmem : r ∈ g.rootSet p := (g.mem_rootSet_iff).mpr ⟨hr_lt, hrdvd⟩
  exact (Finset.card_pos.mpr ⟨r, hmem⟩).ne'

/-- Product over a `Nodup` list of primes in `[w, z)` of `(1 - omegaQuad g p)⁻¹`
is bounded by `VQuad g w / VQuad g z`. -/
lemma prod_inv_one_sub_omegaQuad_le_VQuad_ratio (g : QuadPoly) {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z)
    (L : List ℕ) (hnd : L.Nodup)
    (hL : ∀ p ∈ L, p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z) :
    (L.map (fun p => (1 - omegaQuad g p)⁻¹)).prod ≤ VQuad g w / VQuad g z := by
  have hV_ratio : VQuad g w / VQuad g z =
      ∏ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime, (1 - omegaQuad g p)⁻¹ := by
    unfold VQuad
    have hle : ⌈w⌉₊ ≤ ⌈z⌉₊ := Nat.ceil_mono hwz
    have hsplit : (Finset.range ⌈z⌉₊).filter Nat.Prime =
        (Finset.range ⌈w⌉₊).filter Nat.Prime ∪ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      constructor
      · rintro ⟨hpz, hpr⟩
        by_cases hpw : p < ⌈w⌉₊
        · exact Or.inl ⟨hpw, hpr⟩
        · exact Or.inr ⟨⟨by omega, hpz⟩, hpr⟩
      · rintro (⟨hpw, hpr⟩ | ⟨⟨_, hpz⟩, hpr⟩)
        · exact ⟨lt_of_lt_of_le hpw hle, hpr⟩
        · exact ⟨hpz, hpr⟩
    have hdisj : Disjoint ((Finset.range ⌈w⌉₊).filter Nat.Prime) ((Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.prod_union hdisj]
    have hne1 : (∏ p ∈ (Finset.range ⌈w⌉₊).filter Nat.Prime, (1 - omegaQuad g p)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ => sub_ne_zero.mpr (ne_of_gt (omegaQuad_lt_one g p))
    have hne2 : (∏ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime, (1 - omegaQuad g p)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ => sub_ne_zero.mpr (ne_of_gt (omegaQuad_lt_one g p))
    rw [div_mul_eq_div_div, div_self hne1, one_div, Finset.prod_inv_distrib]
  rw [hV_ratio, ← List.prod_toFinset _ hnd]
  have hsub : L.toFinset ⊆ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpr, hpw, hpz⟩ := hL p (List.mem_toFinset.mp hp)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hpr⟩
    · exact Nat.ceil_le.mpr hpw
    · exact (Nat.lt_ceil).mpr hpz
  have hpart : (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime = L.toFinset ∪ (((Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime) \ L.toFinset) :=
    (Finset.union_sdiff_of_subset hsub).symm
  rw [hpart, Finset.prod_union Finset.disjoint_sdiff]
  refine le_mul_of_one_le_right (Finset.prod_nonneg fun p _ => inv_nonneg.mpr (sub_pos.mpr (omegaQuad_lt_one g p)).le) ?_
  have h1prod : ∀ S : Finset ℕ, (1 : ℝ) ≤ ∏ p ∈ S, (1 - omegaQuad g p)⁻¹ := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le
        ((one_le_inv₀ (sub_pos.mpr (omegaQuad_lt_one g a))).mpr (by linarith [omegaQuad_nonneg g a])) ih
  exact h1prod _

/-- Linear-sieve Mertens hypothesis for box-rounded splitting primes `L_G = L.map (⟨P_box ·, 0⟩)`
with `ω_G q = 2 / √(gnorm q) = 2 / P_box p` (and also for `P_box = id`!). -/
lemma gaussian_mertens_of_box_primes (g : QuadPoly) {L_g η : ℝ} (hLg : 1 ≤ L_g)
    (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / 100)
    (hmert : ∀ w z : ℝ, 2 ≤ w → w ≤ z → VQuad g w / VQuad g z ≤ (Real.log z / Real.log w) * (1 + L_g / Real.log w))
    (P_box : ℕ → ℕ) (L : List ℕ) (hnd : L.Nodup)
    (hL : ∀ p ∈ L, p.Prime ∧ ¬(p ∣ g.badMod) ∧ g.rho p = 2 ∧
      p ≤ P_box p ∧ (P_box p : ℝ) ≤ (1 + 2 * η) * (p : ℝ)) :
    let ω_G : GaussianInt → ℝ := fun q => 2 / Real.sqrt (GaussianChen.gnorm q : ℝ)
    let L_G : List GaussianInt := L.map (fun p => ⟨(P_box p : ℤ), 0⟩)
    ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
      ((L_G.filter (fun q => decide (w₁ ≤ (GaussianChen.gnorm q : ℝ) ∧ (GaussianChen.gnorm q : ℝ) ≤ z₁))).map
        (fun q => (1 - ω_G q)⁻¹)).prod ≤
      (Real.log z₁ / Real.log w₁) * (1 + (80 * L_g + 20) / Real.log w₁) := by
  intro ω_G L_G w₁ z₁ hw₁ hwz₁
  have hlogw1_pos : 0 < Real.log w₁ := Real.log_pos (by linarith)
  have hlogz1_pos : 0 < Real.log z₁ := Real.log_pos (by linarith)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogw1_ge : (1 / 2 : ℝ) ≤ Real.log w₁ :=
    hlog2.le.trans (Real.log_le_log (by norm_num) hw₁)
  -- Pull back filter from L_G to L
  let L_filt := L.filter (fun p => decide (w₁ ≤ ((P_box p : ℝ) ^ 2) ∧ ((P_box p : ℝ) ^ 2) ≤ z₁))
  have hgnorm : ∀ p : ℕ, (GaussianChen.gnorm (⟨(P_box p : ℤ), 0⟩ : GaussianInt) : ℝ) = (P_box p : ℝ) ^ 2 := by
    intro p; unfold GaussianChen.gnorm
    have hN : (⟨(P_box p : ℤ), 0⟩ : GaussianInt).norm.natAbs = P_box p * P_box p := by
      simp [Zsqrtd.norm_def, Int.natAbs_mul]
    rw [hN, Nat.cast_mul, sq]
  have hprod_eq :
      ((L_G.filter (fun q => decide (w₁ ≤ (GaussianChen.gnorm q : ℝ) ∧ (GaussianChen.gnorm q : ℝ) ≤ z₁))).map
        (fun q => (1 - ω_G q)⁻¹)).prod =
      (L_filt.map (fun p => (1 - 2 / (P_box p : ℝ))⁻¹)).prod := by
    dsimp only [L_G, L_filt]
    rw [List.filter_map, List.map_map]
    congr 1
    have hfilt_eq : L.filter ((fun q => decide (w₁ ≤ (GaussianChen.gnorm q : ℝ) ∧ (GaussianChen.gnorm q : ℝ) ≤ z₁)) ∘
        fun p => (⟨(P_box p : ℤ), 0⟩ : GaussianInt)) =
        L.filter (fun p => decide (w₁ ≤ ((P_box p : ℝ) ^ 2) ∧ ((P_box p : ℝ) ^ 2) ≤ z₁)) := by
      congr 1; funext p; simp only [Function.comp_def, hgnorm]
    rw [hfilt_eq]
    apply List.map_congr_left
    intro p _
    dsimp only [Function.comp_def, ω_G]
    rw [hgnorm p, Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [hprod_eq]
  -- Pointwise comparison: (1 - 2 / P_box p)⁻¹ ≤ (1 - omegaQuad g p)⁻¹
  have hpt_le : (L_filt.map (fun p => (1 - 2 / (P_box p : ℝ))⁻¹)).prod ≤
      (L_filt.map (fun p => (1 - omegaQuad g p)⁻¹)).prod := by
    have haux : ∀ (l : List ℕ), (∀ p ∈ l, p ∈ L) →
        (l.map (fun p => (1 - 2 / (P_box p : ℝ))⁻¹)).prod ≤
        (l.map (fun p => (1 - omegaQuad g p)⁻¹)).prod := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons p l ihl =>
        intro hl
        have hpL := hl p (List.mem_cons_self ..)
        have hLp := hL p hpL
        have hom : omegaQuad g p = 2 / (p : ℝ) := by
          unfold omegaQuad; rw [if_pos ⟨hLp.1, hLp.2.1⟩, hLp.2.2.1]; norm_num
        have h1 : 2 / (P_box p : ℝ) ≤ omegaQuad g p := by
          rw [hom]; exact div_le_div_of_nonneg_left (by norm_num)
            (by exact_mod_cast hLp.1.pos) (by exact_mod_cast hLp.2.2.2.1)
        have hinv : (1 - 2 / (P_box p : ℝ))⁻¹ ≤ (1 - omegaQuad g p)⁻¹ :=
          inv_anti₀ (sub_pos.mpr (omegaQuad_lt_one g p)) (by linarith)
        have hnn1 : 0 ≤ (1 - 2 / (P_box p : ℝ))⁻¹ :=
          inv_nonneg.mpr (by linarith [omegaQuad_lt_one g p])
        have hnn2 : 0 ≤ (l.map (fun q => (1 - 2 / (P_box q : ℝ))⁻¹)).prod :=
          List.prod_nonneg fun x hx => by
            rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
            have hLq := hL q (hl q (List.mem_cons_of_mem p hq))
            have homq : omegaQuad g q = 2 / (q : ℝ) := by
              unfold omegaQuad; rw [if_pos ⟨hLq.1, hLq.2.1⟩, hLq.2.2.1]; norm_num
            have h1q : 2 / (P_box q : ℝ) ≤ omegaQuad g q := by
              rw [homq]; exact div_le_div_of_nonneg_left (by norm_num)
                (by exact_mod_cast hLq.1.pos) (by exact_mod_cast hLq.2.2.2.1)
            exact inv_nonneg.mpr (by linarith [omegaQuad_lt_one g q])
        simp only [List.map_cons, List.prod_cons]
        exact mul_le_mul hinv (ihl fun q hq => hl q (List.mem_cons_of_mem p hq)) hnn2 (inv_nonneg.mpr (sub_pos.mpr (omegaQuad_lt_one g p)).le)
    exact haux L_filt fun p hp => (List.mem_filter.mp hp).1
  -- Map L_filt into [w', z') where w' = max 2 (√w₁ / (1 + 2 η)) and z' = √z₁ + 1
  let w' : ℝ := max 2 (Real.sqrt w₁ / (1 + 2 * η))
  let z' : ℝ := Real.sqrt z₁ + 1
  have hw'2 : 2 ≤ w' := le_max_left _ _
  have hw'z' : w' ≤ z' := by
    refine max_le ?_ ?_
    · have : (1 : ℝ) ≤ Real.sqrt z₁ := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      linarith
    · have h1 : Real.sqrt w₁ / (1 + 2 * η) ≤ Real.sqrt w₁ :=
        div_le_self (Real.sqrt_nonneg _) (by linarith)
      have h2 : Real.sqrt w₁ ≤ Real.sqrt z₁ := Real.sqrt_le_sqrt hwz₁
      linarith
  have hL_filt_range : ∀ p ∈ L_filt, p.Prime ∧ w' ≤ (p : ℝ) ∧ (p : ℝ) < z' := by
    intro p hp
    have hmem := List.mem_filter.mp hp
    have hLp := hL p hmem.1
    have hbounds := of_decide_eq_true hmem.2
    have hsq_lo : Real.sqrt w₁ ≤ (P_box p : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]; exact hbounds.1
    have hsq_hi : (P_box p : ℝ) ≤ Real.sqrt z₁ := by
      rw [Real.le_sqrt (by positivity) (by linarith)]; exact hbounds.2
    refine ⟨hLp.1, max_le (by exact_mod_cast hLp.1.two_le) ?_, ?_⟩
    · rw [div_le_iff₀ (by linarith)]; linarith [hsq_lo, hLp.2.2.2.2]
    · have : (p : ℝ) ≤ (P_box p : ℝ) := by exact_mod_cast hLp.2.2.2.1
      linarith
  have hV_bd : (L_filt.map (fun p => (1 - omegaQuad g p)⁻¹)).prod ≤
      (Real.log z' / Real.log w') * (1 + L_g / Real.log w') :=
    (prod_inv_one_sub_omegaQuad_le_VQuad_ratio g hw'2 hw'z' L_filt (hnd.filter _) hL_filt_range).trans
      (hmert w' z' hw'2 hw'z')
  -- Elementary log comparison: (log z' / log w') * (1 + L_g / log w') ≤ (log z₁ / log w₁) * (1 + (80 L_g + 20) / log w₁)
  have hlogw'_pos : 0 < Real.log w' := Real.log_pos (by linarith)
  have hlogz'_le : Real.log z' ≤ ((1 / 2 : ℝ) * Real.log z₁) * (1 + 2 / Real.log w₁) := by
    have hsq_pos : 0 < Real.sqrt z₁ := Real.sqrt_pos.mpr (by linarith)
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt z₁ := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have h1 : Real.log z' = Real.log (Real.sqrt z₁) + Real.log (1 + 1 / Real.sqrt z₁) := by
      rw [← Real.log_mul hsq_pos.ne' (by positivity)]
      congr 1; dsimp only [z']; field_simp [hsq_pos.ne']
    have h2 : Real.log (Real.sqrt z₁) = (1 / 2 : ℝ) * Real.log z₁ := by
      rw [Real.log_sqrt (by linarith)]; ring
    have h3 : Real.log (1 + 1 / Real.sqrt z₁) ≤ 1 / Real.sqrt z₁ := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / Real.sqrt z₁)
      linarith
    have h4 : 1 / Real.sqrt z₁ ≤ 1 := div_le_one_of_le₀ hsq_ge1 (by positivity)
    have h5 : (1 : ℝ) ≤ Real.log z₁ / Real.log w₁ := (one_le_div hlogw1_pos).mpr (Real.log_le_log (by linarith) hwz₁)
    rw [h1, h2]
    have hrew : ((1 / 2 : ℝ) * Real.log z₁) * (1 + 2 / Real.log w₁) =
        (1 / 2 : ℝ) * Real.log z₁ + Real.log z₁ / Real.log w₁ := by ring
    linarith
  have hinv_logw'_le : 1 / Real.log w' ≤ (2 / Real.log w₁) * (1 + 1 / Real.log w₁) := by
    by_cases hcase : Real.sqrt w₁ / (1 + 2 * η) ≤ 2
    · have hw'_eq : w' = 2 := max_eq_left hcase
      rw [hw'_eq]
      have hsq_le : Real.sqrt w₁ ≤ 2 * (1 + 2 * η) := (div_le_iff₀ (by linarith)).mp hcase
      have hw1_le : w₁ ≤ 4 * (1 + 2 * η) ^ 2 := by
        have h := mul_le_mul hsq_le hsq_le (Real.sqrt_nonneg _) (by positivity)
        rw [Real.mul_self_sqrt (by linarith)] at h; linarith
      have hlog_w1 : Real.log w₁ ≤ 2 * Real.log 2 + 4 * η := by
        have h1 : Real.log w₁ ≤ Real.log (4 * (1 + 2 * η) ^ 2) := Real.log_le_log (by linarith) hw1_le
        have h2 : Real.log (4 * (1 + 2 * η) ^ 2) = 2 * Real.log 2 + 2 * Real.log (1 + 2 * η) := by
          rw [Real.log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
            Real.log_pow, Real.log_pow]; push_cast; ring
        have h3 : Real.log (1 + 2 * η) ≤ 2 * η := by
          have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * η); linarith
        linarith
      have hlogw1_le2 : Real.log w₁ ≤ 2 := by
        have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
        linarith
      have h4η_le : 4 * η ≤ 2 * Real.log 2 / Real.log w₁ := by
        rw [le_div_iff₀ hlogw1_pos]; nlinarith
      rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      have hrew : (2 / Real.log w₁) * (1 + 1 / Real.log w₁) * Real.log 2 =
          (2 * Real.log 2 + 2 * Real.log 2 / Real.log w₁) / Real.log w₁ := by field_simp
      rw [hrew, one_le_div hlogw1_pos]; linarith
    · push Not at hcase
      have hw'_eq : w' = Real.sqrt w₁ / (1 + 2 * η) := max_eq_right hcase.le
      rw [hw'_eq]
      have hlog_eq : Real.log (Real.sqrt w₁ / (1 + 2 * η)) = (1 / 2 : ℝ) * Real.log w₁ - Real.log (1 + 2 * η) := by
        rw [Real.log_div (Real.sqrt_pos.mpr (by linarith)).ne' (by linarith), Real.log_sqrt (by linarith)]; ring
      have hlog_eta : Real.log (1 + 2 * η) ≤ 2 * η := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * η); linarith
      have hlow : (1 / 2 : ℝ) * Real.log w₁ - 2 * η ≤ Real.log (Real.sqrt w₁ / (1 + 2 * η)) := by linarith
      have hpos_lw' : 0 < Real.log (Real.sqrt w₁ / (1 + 2 * η)) := Real.log_pos (by linarith)
      rw [div_le_iff₀ hpos_lw']
      have hprod_ge : (1 : ℝ) ≤ (2 / Real.log w₁) * (1 + 1 / Real.log w₁) * ((1 / 2 : ℝ) * Real.log w₁ - 2 * η) := by
        have hrew : (2 / Real.log w₁) * (1 + 1 / Real.log w₁) * ((1 / 2 : ℝ) * Real.log w₁ - 2 * η) =
            1 + (1 - 4 * η) / Real.log w₁ - 4 * η / (Real.log w₁) ^ 2 := by field_simp [hlogw1_pos.ne']; ring
        rw [hrew]
        have h1 : 4 * η / (Real.log w₁) ^ 2 ≤ (1 - 4 * η) / Real.log w₁ := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hlogw1_pos) hlogw1_pos]
          nlinarith
        linarith
      exact hprod_ge.trans (mul_le_mul_of_nonneg_left hlow (by positivity))
  have hinv_logw'_4 : 1 / Real.log w' ≤ 6 / Real.log w₁ := by
    have h1 : 1 + 1 / Real.log w₁ ≤ 3 := by
      have : 1 / Real.log w₁ ≤ 2 := by rw [div_le_iff₀ hlogw1_pos]; linarith
      linarith
    exact hinv_logw'_le.trans (by
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / Real.log w₁)
      have hrew : 2 / Real.log w₁ * 3 = 6 / Real.log w₁ := by ring
      linarith)
  refine hpt_le.trans (hV_bd.trans ?_)
  have hfac1 : Real.log z' / Real.log w' ≤ (Real.log z₁ / Real.log w₁) * ((1 + 2 / Real.log w₁) * (1 + 1 / Real.log w₁)) := by
    rw [div_eq_mul_one_div]
    calc Real.log z' * (1 / Real.log w')
        ≤ (((1 / 2 : ℝ) * Real.log z₁) * (1 + 2 / Real.log w₁)) * ((2 / Real.log w₁) * (1 + 1 / Real.log w₁)) :=
          mul_le_mul hlogz'_le hinv_logw'_le (by positivity) (by positivity)
      _ = (Real.log z₁ / Real.log w₁) * ((1 + 2 / Real.log w₁) * (1 + 1 / Real.log w₁)) := by ring
  have hfac2 : 1 + L_g / Real.log w' ≤ 1 + 6 * L_g / Real.log w₁ := by
    have h1 : L_g * (1 / Real.log w') ≤ L_g * (6 / Real.log w₁) :=
      mul_le_mul_of_nonneg_left hinv_logw'_4 (by linarith)
    have hrew1 : L_g / Real.log w' = L_g * (1 / Real.log w') := by ring
    have hrew2 : 6 * L_g / Real.log w₁ = L_g * (6 / Real.log w₁) := by ring
    linarith
  set t : ℝ := 1 / Real.log w₁
  have ht_pos : 0 < t := div_pos one_pos hlogw1_pos
  have hlogw1_69 : (2 / 3 : ℝ) ≤ Real.log w₁ :=
    (by linarith [Real.log_two_gt_d9] : (2 / 3 : ℝ) ≤ Real.log 2).trans (Real.log_le_log (by norm_num) hw₁)
  have ht_le : t ≤ 3 / 2 := by dsimp only [t]; rw [div_le_iff₀ hlogw1_pos]; linarith
  have hpoly : ((1 + 2 * t) * (1 + t)) * (1 + 6 * L_g * t) ≤ 1 + (80 * L_g + 20) * t := by
    have ht2 : t ^ 2 ≤ (3 / 2 : ℝ) * t := by nlinarith
    have ht3 : t ^ 3 ≤ (9 / 4 : ℝ) * t := by nlinarith
    have hexp : ((1 + 2 * t) * (1 + t)) * (1 + 6 * L_g * t) =
        1 + (3 + 6 * L_g) * t + (2 + 18 * L_g) * t ^ 2 + (12 * L_g) * t ^ 3 := by ring
    have h2 : (2 + 18 * L_g) * t ^ 2 ≤ (2 + 18 * L_g) * ((3 / 2 : ℝ) * t) := mul_le_mul_of_nonneg_left ht2 (by linarith)
    have h3 : (12 * L_g) * t ^ 3 ≤ (12 * L_g) * ((9 / 4 : ℝ) * t) := mul_le_mul_of_nonneg_left ht3 (by linarith)
    have hcomb : (3 + 6 * L_g) * t + (2 + 18 * L_g) * ((3 / 2 : ℝ) * t) + (12 * L_g) * ((9 / 4 : ℝ) * t) =
        (60 * L_g + 6) * t := by ring
    have hfin : (60 * L_g + 6) * t ≤ (80 * L_g + 20) * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
    rw [hexp]
    linarith
  have hprod_le := mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
  refine hprod_le.trans ?_
  have hrewL : (Real.log z₁ / Real.log w₁) * ((1 + 2 / Real.log w₁) * (1 + 1 / Real.log w₁)) * (1 + 6 * L_g / Real.log w₁) =
      (Real.log z₁ / Real.log w₁) * (((1 + 2 * t) * (1 + t)) * (1 + 6 * L_g * t)) := by dsimp only [t]; ring
  have hrewR : (Real.log z₁ / Real.log w₁) * (1 + (80 * L_g + 20) / Real.log w₁) =
      (Real.log z₁ / Real.log w₁) * (1 + (80 * L_g + 20) * t) := by dsimp only [t]; ring
  rw [hrewL, hrewR]
  exact mul_le_mul_of_nonneg_left hpoly (by positivity)

/-- Pointwise sieve sandwich on multiplicative factors: `wfV ω L ≤ wfG true` and `wfG false ≤ wfV ω L`. -/
lemma wfV_wfG_sandwich (P_box : ℕ → ℕ) (ω : ℕ → ℝ) (D : ℝ) (L : List ℕ)
    (hω : ∀ p ∈ L, 0 ≤ ω p ∧ ω p ≤ 1) :
    wfV ω L ≤ wfG P_box ω true D L ∧ wfG P_box ω false D L ≤ wfV ω L := by
  induction L generalizing D with
  | nil => simp [wfV, wfG]
  | cons p L ih =>
    have hp := hω p (List.mem_cons_self ..)
    have hL : ∀ q ∈ L, 0 ≤ ω q ∧ ω q ≤ 1 := fun q hq => hω q (List.mem_cons_of_mem p hq)
    have hV_nn : 0 ≤ wfV ω L := by
      rw [wfV_eq_prod]
      exact List.prod_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; linarith [(hL q hq).2]
    have hD := ih D hL
    have hDp := ih (D / (P_box p : ℝ)) hL
    constructor
    · simp only [wfV, wfG]
      split_ifs
      · nlinarith [hD.1, hDp.2, hp.1]
      · nlinarith [hD.1, hV_nn, hp.1]
    · simp only [wfV, wfG]
      split_ifs
      · nlinarith [hD.2, hDp.1, hp.1]
      · nlinarith [hV_nn, hp.2]

/-- Direct linear-sieve upper and lower bounds for `wfG` on box-rounded splitting primes `L`
(applying `GaussianChen.linear_sieve_main_bounds` via `wfG_eq_gaussian_sieveG`). -/
lemma wfG_box_linear_sieve_bounds (g : QuadPoly) {L_g η : ℝ} (hLg : 1 ≤ L_g)
    (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / 100)
    (hmert : ∀ w z : ℝ, 2 ≤ w → w ≤ z → VQuad g w / VQuad g z ≤ (Real.log z / Real.log w) * (1 + L_g / Real.log w))
    {C_lin : ℝ}
    (hmain : ∀ (ω : GaussianInt → ℝ) (L : List GaussianInt),
      (∀ p ∈ L, 2 ≤ GaussianChen.gnorm p) →
      (∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1) →
      L.Pairwise (fun a b => GaussianChen.gnorm b ≤ GaussianChen.gnorm a) →
      (∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
        ((L.filter (fun p => decide (w₁ ≤ (GaussianChen.gnorm p : ℝ) ∧ (GaussianChen.gnorm p : ℝ) ≤ z₁))).map
          (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z₁ / Real.log w₁) * (1 + (80 * L_g + 20) / Real.log w₁)) →
      ∀ (D z : ℝ), 2 ≤ z → z ≤ D → (∀ p ∈ L, (GaussianChen.gnorm p : ℝ) ≤ z) →
        GaussianChen.sieveAPlus ω D L ≤ GaussianChen.sieveV ω L * (GaussianChen.sievePhi (Real.log D / Real.log z) +
          C_lin * (Real.log D) ^ (-(1 / 10 : ℝ)) * GaussianChen.sieveHPlus (Real.log D / Real.log z)) ∧
        GaussianChen.sieveAMinus ω D L ≤ GaussianChen.sieveV ω L * (GaussianChen.sievePsi (Real.log D / Real.log z) +
          C_lin * (Real.log D) ^ (-(1 / 10 : ℝ)) * GaussianChen.sieveHMinus (Real.log D / Real.log z)))
    (P_box : ℕ → ℕ) (L : List ℕ) (hnd : L.Nodup)
    (hsort : L.Pairwise (fun a b => P_box b ≤ P_box a))
    (hL : ∀ p ∈ L, p.Prime ∧ ¬(p ∣ g.badMod) ∧ g.rho p = 2 ∧
      3 ≤ p ∧ p ≤ P_box p ∧ (P_box p : ℝ) ≤ (1 + 2 * η) * (p : ℝ))
    {D z_box : ℝ} (hz2 : 2 ≤ z_box) (hzD : z_box ≤ D)
    (hL_z : ∀ p ∈ L, (P_box p : ℝ) ≤ z_box) :
    let ω_box : ℕ → ℝ := fun p => 2 / (P_box p : ℝ)
    wfG P_box ω_box true D L ≤
      wfV ω_box L * (GaussianChen.sieveF (Real.log D / Real.log z_box) +
        C_lin * (Real.log (D ^ 2)) ^ (-(1 / 10 : ℝ)) * GaussianChen.sieveHPlus (Real.log D / Real.log z_box)) ∧
    wfV ω_box L * (GaussianChen.sievef (Real.log D / Real.log z_box) -
        C_lin * (Real.log (D ^ 2)) ^ (-(1 / 10 : ℝ)) * GaussianChen.sieveHMinus (Real.log D / Real.log z_box)) ≤
      wfG P_box ω_box false D L := by
  intro ω_box
  let P_pos : ℕ → ℕ := fun p => max 1 (P_box p)
  have hPpos_eq : ∀ p ∈ L, P_pos p = P_box p := fun p hp =>
    max_eq_right (le_trans (by omega) ((hL p hp).2.2.2.1.trans (hL p hp).2.2.2.2.1))
  let ω_G : GaussianInt → ℝ := fun q => 2 / Real.sqrt (GaussianChen.gnorm q : ℝ)
  let L_G : List GaussianInt := L.map (fun p => ⟨(P_pos p : ℤ), 0⟩)
  have hgnorm : ∀ p : ℕ, GaussianChen.gnorm (⟨(P_pos p : ℤ), 0⟩ : GaussianInt) = (P_pos p) ^ 2 := by
    intro p; unfold GaussianChen.gnorm; simp [Zsqrtd.norm_def, Int.natAbs_mul, sq]
  have hL_G2 : ∀ q ∈ L_G, 2 ≤ GaussianChen.gnorm q := by
    intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    rw [hgnorm, hPpos_eq p hp]; have h3 : 3 ≤ P_box p := (hL p hp).2.2.2.1.trans (hL p hp).2.2.2.2.1; nlinarith
  have hL_Gω : ∀ q ∈ L_G, 0 ≤ ω_G q ∧ ω_G q < 1 := by
    intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    have h3 : 3 ≤ P_box p := (hL p hp).2.2.2.1.trans (hL p hp).2.2.2.2.1
    dsimp only [ω_G]; rw [hgnorm, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _), hPpos_eq p hp]
    have h3R : (3 : ℝ) ≤ (P_box p : ℝ) := by exact_mod_cast h3
    exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hL_Gsort : L_G.Pairwise (fun a b => GaussianChen.gnorm b ≤ GaussianChen.gnorm a) := by
    dsimp only [L_G]; rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hsort
    intro a b ha hb hle
    rw [hgnorm, hgnorm, hPpos_eq a ha, hPpos_eq b hb]; exact Nat.pow_le_pow_left hle 2
  have hL_Gmert := gaussian_mertens_of_box_primes g hLg hη0 hη_le hmert P_pos L hnd
    (fun p hp => by
      rw [hPpos_eq p hp]
      exact ⟨(hL p hp).1, (hL p hp).2.1, (hL p hp).2.2.1, (hL p hp).2.2.2.2.1, (hL p hp).2.2.2.2.2⟩)
  have hL_Gz : ∀ q ∈ L_G, (GaussianChen.gnorm q : ℝ) ≤ z_box ^ 2 := by
    intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    rw [hgnorm, Nat.cast_pow, hPpos_eq p hp]; exact pow_le_pow_left₀ (by positivity) (hL_z p hp) 2
  have hres := hmain ω_G L_G hL_G2 hL_Gω hL_Gsort hL_Gmert (D ^ 2) (z_box ^ 2)
    (by nlinarith) (pow_le_pow_left₀ (by linarith) hzD 2) hL_Gz
  have hlog_ratio : Real.log (D ^ 2) / Real.log (z_box ^ 2) = Real.log D / Real.log z_box := by
    rw [Real.log_pow, Real.log_pow]; push_cast
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    field_simp [h2]
  rw [hlog_ratio] at hres
  have hω_eq : ∀ p ∈ L, ω_G ⟨(P_pos p : ℤ), 0⟩ = ω_box p := by
    intro p hp
    dsimp only [ω_G, ω_box]; rw [hgnorm, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _), hPpos_eq p hp]
  have hwfG_Ppos : ∀ (b : Bool) (D' : ℝ) (l : List ℕ), (∀ p ∈ l, P_pos p = P_box p) →
      wfG P_box ω_box b D' l = wfG P_pos (fun p => 2 / (P_pos p : ℝ)) b D' l := by
    intro b D' l
    induction l generalizing b D' with
    | nil => intro _; simp [wfG]
    | cons p l ihl =>
      intro hl
      have hp := hl p (List.mem_cons_self ..)
      have hl' : ∀ q ∈ l, P_pos q = P_box q := fun q hq => hl q (List.mem_cons_of_mem p hq)
      cases b <;> simp only [wfG, ω_box, hp] <;> split_ifs
      · rw [ihl false D' hl', ihl true _ hl']
      · rfl
      · rw [ihl true D' hl', ihl false _ hl']
      · exact ihl true D' hl'
  have hG_true : wfG P_box ω_box true D L = GaussianChen.sieveGPlus ω_G (D ^ 2) L_G := by
    rw [hwfG_Ppos true D L hPpos_eq]
    unfold GaussianChen.sieveGPlus
    exact wfG_eq_gaussian_sieveG P_pos (fun p => le_max_left 1 _) true D (by linarith) L
  have hG_false : wfG P_box ω_box false D L = GaussianChen.sieveGMinus ω_G (D ^ 2) L_G := by
    rw [hwfG_Ppos false D L hPpos_eq]
    unfold GaussianChen.sieveGMinus
    exact wfG_eq_gaussian_sieveG P_pos (fun p => le_max_left 1 _) false D (by linarith) L
  have hV_eq : wfV ω_box L = GaussianChen.sieveV ω_G L_G := by
    rw [wfV_eq_prod, GaussianChen.sieveV_eq_prod]
    dsimp only [L_G]; rw [List.map_map]
    congr 1; apply List.map_congr_left; intro p hp; simp only [Function.comp_def, hω_eq p hp]
  rw [hG_true, hG_false, hV_eq]
  unfold GaussianChen.sieveAPlus GaussianChen.sieveAMinus GaussianChen.sievePhi GaussianChen.sievePsi at hres
  constructor <;> linarith [hres.1, hres.2]

/-- Comparison between `wfV (omegaQuad g) L` and `wfV (fun p => 2 / P_box p) L` when
`4 ≤ p ≤ P_box p ≤ (1 + 2 η) p`. -/
lemma wfV_omegaQuad_vs_box (g : QuadPoly) {η : ℝ} (hη0 : 0 ≤ η) (P_box : ℕ → ℕ) (L : List ℕ)
    (hL : ∀ p ∈ L, p.Prime ∧ ¬(p ∣ g.badMod) ∧ g.rho p = 2 ∧
      4 ≤ p ∧ p ≤ P_box p ∧ (P_box p : ℝ) ≤ (1 + 2 * η) * (p : ℝ)) :
    let ω_box : ℕ → ℝ := fun p => 2 / (P_box p : ℝ)
    wfV (omegaQuad g) L ≤ wfV ω_box L ∧
    wfV ω_box L ≤ wfV (omegaQuad g) L * Real.exp (4 * η * (L.map (omegaQuad g)).sum) := by
  intro ω_box
  induction L with
  | nil => simp [wfV]
  | cons p L ih =>
    have hLp := hL p (List.mem_cons_self ..)
    have hL' : ∀ q ∈ L, q.Prime ∧ ¬(q ∣ g.badMod) ∧ g.rho q = 2 ∧
        4 ≤ q ∧ q ≤ P_box q ∧ (P_box q : ℝ) ≤ (1 + 2 * η) * (q : ℝ) :=
      fun q hq => hL q (List.mem_cons_of_mem p hq)
    obtain ⟨ih1, ih2⟩ := ih hL'
    have hom : omegaQuad g p = 2 / (p : ℝ) := by
      unfold omegaQuad; rw [if_pos ⟨hLp.1, hLp.2.1⟩, hLp.2.2.1]; norm_num
    have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hLp.2.2.2.1
    have hPp : (p : ℝ) ≤ (P_box p : ℝ) := by exact_mod_cast hLp.2.2.2.2.1
    have h1m_pos : (1 / 2 : ℝ) ≤ 1 - omegaQuad g p := by
      rw [hom]; have : 2 / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hω_le : ω_box p ≤ omegaQuad g p := by
      dsimp only [ω_box]; rw [hom]
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hPp
    have hV_nn : 0 ≤ wfV (omegaQuad g) L := by
      rw [wfV_eq_prod]
      exact List.prod_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; linarith [omegaQuad_lt_one g q]
    have hstep2 : 1 - ω_box p ≤ (1 - omegaQuad g p) * Real.exp (4 * η * omegaQuad g p) := by
      have hdiff : omegaQuad g p - ω_box p ≤ 2 * η * omegaQuad g p := by
        dsimp only [ω_box]; rw [hom]
        have h1 : 2 / (p : ℝ) - 2 / (P_box p : ℝ) = (2 / (p : ℝ)) * (1 - (p : ℝ) / (P_box p : ℝ)) := by
          field_simp [show (p : ℝ) ≠ 0 by linarith, show (P_box p : ℝ) ≠ 0 by linarith]
        rw [h1]
        have h2 : 1 - (p : ℝ) / (P_box p : ℝ) ≤ 2 * η := by
          have : (p : ℝ) / (P_box p : ℝ) ≥ 1 / (1 + 2 * η) := by
            rw [ge_iff_le, div_le_div_iff₀ (by linarith) (by linarith)]
            linarith [hLp.2.2.2.2.2]
          have h3 : 1 - 1 / (1 + 2 * η) ≤ 2 * η := by
            have : 1 - 1 / (1 + 2 * η) = 2 * η / (1 + 2 * η) := by field_simp [show 1 + 2 * η ≠ 0 by linarith]; ring
            rw [this]; exact div_le_self (by linarith) (by linarith)
          linarith
        have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / (p : ℝ))
        linarith
      have hexp : 1 + 4 * η * omegaQuad g p ≤ Real.exp (4 * η * omegaQuad g p) := by
        linarith [Real.add_one_le_exp (4 * η * omegaQuad g p)]
      have hmul : (1 - omegaQuad g p) * (1 + 4 * η * omegaQuad g p) =
          (1 - omegaQuad g p) + (1 - omegaQuad g p) * (4 * η * omegaQuad g p) := by ring
      have hge : 2 * η * omegaQuad g p ≤ (1 - omegaQuad g p) * (4 * η * omegaQuad g p) := by
        nlinarith [omegaQuad_nonneg g p]
      have hle1 : 1 - ω_box p ≤ (1 - omegaQuad g p) * (1 + 4 * η * omegaQuad g p) := by linarith
      exact hle1.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
    simp only [wfV, List.map_cons, List.sum_cons, mul_add, Real.exp_add]
    constructor
    · exact mul_le_mul (by linarith) ih1 hV_nn (by linarith)
    · calc (1 - ω_box p) * wfV ω_box L
          ≤ ((1 - omegaQuad g p) * Real.exp (4 * η * omegaQuad g p)) *
              (wfV (omegaQuad g) L * Real.exp (4 * η * (L.map (omegaQuad g)).sum)) :=
            mul_le_mul hstep2 ih2 (le_trans hV_nn ih1) (by positivity)
        _ = (1 - omegaQuad g p) * wfV (omegaQuad g) L *
              (Real.exp (4 * η * omegaQuad g p) * Real.exp (4 * η * (L.map (omegaQuad g)).sum)) := by ring

end Iwaniec1978
