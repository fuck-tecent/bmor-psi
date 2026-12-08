import Mathlib
import Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure.SmythCore

namespace LehmerDobrowolski

open MeasureTheory

/-! #### Blaschke product power series and Smyth's main theorem -/

lemma blaschke_factor_series (β : ℂ) (hβ : ‖β‖ < 1) :
    ∃ a : ℕ → ℂ, Summable (fun n => ‖a n‖) ∧ a 0 = -β ∧
      ∀ θ : ℝ, ∑' n : ℕ, a n * circlePt ((n : ℝ) * θ) =
        (circlePt θ - β) / (1 - β * circlePt θ) := by
  let a : ℕ → ℂ := fun n => match n with | 0 => -β | k + 1 => (1 - β ^ 2) * β ^ k
  have ha_sum : Summable (fun n => ‖a n‖) := by
    rw [← summable_nat_add_iff 1]
    have hg : Summable (fun k : ℕ => ‖1 - β ^ 2‖ * ‖β‖ ^ k) :=
      (summable_geometric_of_lt_one (norm_nonneg β) hβ).mul_left _
    refine hg.congr fun k => ?_
    simp [a, norm_mul, norm_pow]
  refine ⟨a, ha_sum, rfl, fun θ => ?_⟩
  have h1 : ‖β * circlePt θ‖ < 1 := by rw [norm_mul, norm_circlePt, mul_one]; exact hβ
  have hgeom : HasSum (fun k : ℕ => (β * circlePt θ) ^ k) (1 - β * circlePt θ)⁻¹ :=
    hasSum_geometric_of_norm_lt_one h1
  have hmul := hgeom.mul_left ((1 - β ^ 2) * circlePt θ)
  have hne : 1 - β * circlePt θ ≠ 0 := by
    intro h0
    have hnorm : ‖β * circlePt θ‖ = 1 := by
      have : β * circlePt θ = 1 := sub_eq_zero.mp h0 |>.symm
      rw [this, norm_one]
    linarith
  have hval : (1 - β ^ 2) * circlePt θ * (1 - β * circlePt θ)⁻¹ + (-β) =
      (circlePt θ - β) / (1 - β * circlePt θ) := by
    field_simp; ring
  have hhs : HasSum (fun n : ℕ => a n * circlePt ((n : ℝ) * θ))
      ((circlePt θ - β) / (1 - β * circlePt θ)) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    have ha0 : a 0 * circlePt (((0 : ℕ) : ℝ) * θ) = -β := by simp [a, circlePt]
    rw [ha0]
    have heq_target : (circlePt θ - β) / (1 - β * circlePt θ) - (-β) =
        (1 - β ^ 2) * circlePt θ * (1 - β * circlePt θ)⁻¹ := by rw [← hval]; ring
    rw [heq_target]
    refine hmul.congr_fun fun k => ?_
    simp only [a, mul_pow]
    have hc : circlePt (((k + 1 : ℕ) : ℝ) * θ) = circlePt θ * (circlePt θ) ^ k := by
      unfold circlePt
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hc]; ring
  exact hhs.tsum_eq

lemma cauchy_prod_summable (a b : ℕ → ℂ)
    (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun n => ‖b n‖)) :
    ∃ c : ℕ → ℂ, Summable (fun n => ‖c n‖) ∧ c 0 = a 0 * b 0 ∧
      ∀ θ : ℝ, ∑' n : ℕ, c n * circlePt ((n : ℝ) * θ) =
        (∑' n : ℕ, a n * circlePt ((n : ℝ) * θ)) * (∑' n : ℕ, b n * circlePt ((n : ℝ) * θ)) := by
  let c : ℕ → ℂ := fun n => ∑ k ∈ Finset.range (n + 1), a k * b (n - k)
  have hc_sum : Summable (fun n => ‖c n‖) := by
    refine summable_of_sum_range_le (c := (∑' k : ℕ, ‖a k‖) * (∑' j : ℕ, ‖b j‖))
      (fun _ => norm_nonneg _) fun N => ?_
    have h1 : ∑ n ∈ Finset.range N, ‖c n‖ ≤
        ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖ := by
      refine Finset.sum_le_sum fun n _ => ?_
      dsimp only [c]
      exact (norm_sum_le _ _).trans (by simp [norm_mul])
    have h2 : ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖ ≤
        (∑ k ∈ Finset.range N, ‖a k‖) * (∑ j ∈ Finset.range N, ‖b j‖) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma' (Finset.range N) (fun n => Finset.range (n + 1)) (fun n k => ‖a k‖ * ‖b (n - k)‖)]
      rw [← Finset.sum_product']
      let f : ((_ : ℕ) × ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
      have hinj : Set.InjOn f ↑((Finset.range N).sigma fun n => Finset.range (n + 1)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_sigma.mp hp₁ with ⟨_, h1b⟩
        rcases Finset.mem_sigma.mp hp₂ with ⟨_, h2b⟩
        have hle1 : p₁.2 ≤ p₁.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1b)
        have hle2 : p₂.2 ≤ p₂.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2b)
        have hf1 : p₁.2 = p₂.2 := congrArg Prod.fst heq
        have hf2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd heq
        exact Sigma.ext (by omega) (by simp [hf1])
      have hsub : ((Finset.range N).sigma fun n => Finset.range (n + 1)).image f ⊆ Finset.range N ×ˢ Finset.range N := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        rcases Finset.mem_sigma.mp hp with ⟨h1a, h1b⟩
        have hn := Finset.mem_range.mp h1a
        have hk := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1b)
        dsimp only [f]
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      calc ∑ p ∈ (Finset.range N).sigma fun n => Finset.range (n + 1), ‖a p.2‖ * ‖b (p.1 - p.2)‖
          = ∑ q ∈ ((Finset.range N).sigma fun n => Finset.range (n + 1)).image f, ‖a q.1‖ * ‖b q.2‖ := by
              rw [Finset.sum_image hinj]
        _ ≤ ∑ q ∈ Finset.range N ×ˢ Finset.range N, ‖a q.1‖ * ‖b q.2‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have h3 : (∑ k ∈ Finset.range N, ‖a k‖) * (∑ j ∈ Finset.range N, ‖b j‖) ≤
        (∑' k : ℕ, ‖a k‖) * (∑' j : ℕ, ‖b j‖) :=
      mul_le_mul (ha.sum_le_tsum _ fun _ _ => norm_nonneg _) (hb.sum_le_tsum _ fun _ _ => norm_nonneg _)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
    linarith
  refine ⟨c, hc_sum, by simp [c], fun θ => ?_⟩
  have hsa : Summable (fun n => ‖a n * circlePt ((n : ℝ) * θ)‖) := by
    simpa [norm_mul, norm_circlePt] using ha
  have hsb : Summable (fun n => ‖b n * circlePt ((n : ℝ) * θ)‖) := by
    simpa [norm_mul, norm_circlePt] using hb
  have hcp := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsa hsb
  rw [hcp]
  congr 1; funext n
  dsimp only [c]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hadd : circlePt ((n : ℝ) * θ) = circlePt ((k : ℝ) * θ) * circlePt (((n - k : ℕ) : ℝ) * θ) := by
    rw [← circlePt_add]; congr 1
    have hnat : (n : ℝ) = (k : ℝ) + ((n - k : ℕ) : ℝ) := by exact_mod_cast (Nat.add_sub_of_le hk').symm
    rw [hnat]; ring
  rw [hadd]; ring

lemma blaschke_multiset_series (S : Multiset ℂ) (hS : ∀ β ∈ S, ‖β‖ < 1) :
    ∃ a : ℕ → ℂ, Summable (fun n => ‖a n‖) ∧ a 0 = (S.map (fun β => -β)).prod ∧
      ∀ θ : ℝ, ∑' n : ℕ, a n * circlePt ((n : ℝ) * θ) =
        (S.map (fun β => (circlePt θ - β) / (1 - β * circlePt θ))).prod := by
  induction S using Multiset.induction_on with
  | empty =>
    refine ⟨fun n => if n = 0 then 1 else 0, ?_, by simp, fun θ => ?_⟩
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      have hne : n ≠ 0 := by simpa using hn
      simp [hne]
    · rw [tsum_eq_single 0]
      · simp [circlePt]
      · intro n hn; simp [hn]
  | @cons β T ih =>
    have ⟨a1, h1s, h10, h1e⟩ := blaschke_factor_series β (hS β (Multiset.mem_cons_self β T))
    have ⟨a2, h2s, h20, h2e⟩ := ih (fun z hz => hS z (Multiset.mem_cons_of_mem hz))
    have ⟨c, hcs, hc0, hce⟩ := cauchy_prod_summable a1 a2 h1s h2s
    refine ⟨c, hcs, by rw [hc0, h10, h20, Multiset.map_cons, Multiset.prod_cons], fun θ => ?_⟩
    rw [hce θ, h1e θ, h2e θ, Multiset.map_cons, Multiset.prod_cons]

lemma roots_conj_invariant (P : Polynomial ℤ) :
    (P.map (Int.castRingHom ℂ)).roots.map (starRingEnd ℂ) = (P.map (Int.castRingHom ℂ)).roots := by
  set Pc := P.map (Int.castRingHom ℂ)
  have hPc : Pc.map (starRingEnd ℂ) = Pc := by
    ext k
    simp only [Pc, Polynomial.coeff_map, Int.coe_castRingHom, map_intCast]
  have h1 := Polynomial.roots_map_of_injective_of_card_eq_natDegree (f := starRingEnd ℂ)
    (starRingEnd ℂ).injective (p := Pc)
    ((Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits Pc)).symm)
  rw [hPc] at h1
  exact h1

lemma multiset_prod_div {α : Type*} (s : Multiset α) (f g : α → ℂ) :
    (s.map (fun x => f x / g x)).prod = (s.map f).prod / (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x t ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih]; ring

lemma blaschke_norm_one_and_conj (S : Multiset ℂ) (hS : ∀ β ∈ S, ‖β‖ < 1)
    (hconj : S.map (starRingEnd ℂ) = S) (θ : ℝ) :
    ‖(S.map (fun β => (circlePt θ - β) / (1 - β * circlePt θ))).prod‖ = 1 ∧
    starRingEnd ℂ ((S.map (fun β => (circlePt θ - β) / (1 - β * circlePt θ))).prod) =
      (S.map (fun β => (circlePt (-θ) - β) / (1 - β * circlePt (-θ)))).prod := by
  have hconj_eq : starRingEnd ℂ ((S.map (fun β => (circlePt θ - β) / (1 - β * circlePt θ))).prod) =
      (S.map (fun β => (circlePt (-θ) - β) / (1 - β * circlePt (-θ)))).prod := by
    rw [map_multiset_prod, Multiset.map_map]
    conv_rhs => rw [← hconj, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun β _ => ?_)
    simp only [Function.comp_apply, map_div₀, map_sub, map_mul, map_one, circlePt_conj]
  refine ⟨?_, hconj_eq⟩
  have hnorm_mprod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := by
    intro s; induction s using Multiset.induction_on with | empty => simp | @cons x t ih => simp [ih]
  have hnum : ‖(S.map (fun β => circlePt θ - β)).prod‖ = ‖(S.map (fun β => 1 - β * circlePt θ)).prod‖ := by
    have hden_conj : (S.map (fun β => 1 - β * circlePt θ)).prod =
        (S.map (fun β => 1 - starRingEnd ℂ β * circlePt θ)).prod := by
      conv_lhs => rw [← hconj, Multiset.map_map]
      rfl
    rw [hden_conj, hnorm_mprod, hnorm_mprod, Multiset.map_map, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun β _ => ?_)
    simp only [Function.comp_apply]
    have h1 : 1 - starRingEnd ℂ β * circlePt θ = circlePt θ * starRingEnd ℂ (circlePt θ - β) := by
      rw [map_sub, circlePt_conj, mul_sub, ← circlePt_add, add_neg_cancel]
      simp [circlePt]; ring
    rw [h1, norm_mul, norm_circlePt, one_mul, Complex.norm_conj]
  have hdiv := multiset_prod_div S (fun β => circlePt θ - β) (fun β => 1 - β * circlePt θ)
  have hden_ne : (S.map (fun β => 1 - β * circlePt θ)).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h0 => ?_
    rcases Multiset.mem_map.mp h0 with ⟨β, hβ, hβ0⟩
    have hlt := hS β hβ
    have h1 : ‖β * circlePt θ‖ = 1 := by
      have : β * circlePt θ = 1 := (sub_eq_zero.mp hβ0).symm
      rw [this, norm_one]
    rw [norm_mul, norm_circlePt, mul_one] at h1
    linarith
  rw [hdiv, norm_div, hnum, div_self (norm_ne_zero_iff.mpr hden_ne)]

lemma coeff_real_of_conj_neg (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖))
    (hconj : ∀ θ : ℝ, starRingEnd ℂ (∑' n : ℕ, a n * circlePt ((n : ℝ) * θ)) =
      ∑' n : ℕ, a n * circlePt ((n : ℝ) * (-θ))) (m : ℕ) :
    (a m).im = 0 := by
  have h1 := integral_tsum_mul_conj_circlePt a ha m
  have h2 : starRingEnd ℂ (a m) = a m := by
    rw [← h1]
    have hconj_int : starRingEnd ℂ (∫ θ in (0 : ℝ)..1,
        (∑' n : ℕ, a n * circlePt ((n : ℝ) * θ)) * starRingEnd ℂ (circlePt ((m : ℝ) * θ))) =
        ∫ θ in (0 : ℝ)..1,
        starRingEnd ℂ ((∑' n : ℕ, a n * circlePt ((n : ℝ) * θ)) * starRingEnd ℂ (circlePt ((m : ℝ) * θ))) := by
      have hint : IntervalIntegrable
          (fun θ : ℝ => (∑' n : ℕ, a n * circlePt ((n : ℝ) * θ)) * starRingEnd ℂ (circlePt ((m : ℝ) * θ))) volume 0 1 :=
        ((continuous_tsum_circlePt a ha).mul (Complex.continuous_conj.comp
          (continuous_circlePt.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
      have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm Complex.conjCLE.toContinuousLinearMap hint
      simpa using hcomm.symm
    rw [hconj_int]
    let g : ℝ → ℂ := fun θ => (∑' n : ℕ, a n * circlePt ((n : ℝ) * θ)) * starRingEnd ℂ (circlePt ((m : ℝ) * θ))
    have hfun : (fun θ : ℝ => starRingEnd ℂ ((∑' n : ℕ, a n * circlePt ((n : ℝ) * θ)) *
        starRingEnd ℂ (circlePt ((m : ℝ) * θ)))) = (fun θ => g (-θ)) := by
      funext θ
      dsimp only [g]
      rw [map_mul, hconj θ, Complex.conj_conj, circlePt_conj]
      congr 2; ring
    rw [hfun, intervalIntegral.integral_comp_neg g]
    have hper : Function.Periodic g 1 := by
      intro θ; dsimp only [g]
      have hpc : ∀ n : ℕ, circlePt ((n : ℝ) * (θ + 1)) = circlePt ((n : ℝ) * θ) := by
        intro n
        have : (n : ℝ) * (θ + 1) = (n : ℝ) * θ + (n : ℕ) * (1 : ℝ) := by ring
        rw [this]
        exact circlePt_periodic.nat_mul n ((n : ℝ) * θ)
      simp_rw [hpc]
    have hpeq := hper.intervalIntegral_add_eq (-1) 0
    norm_num at hpeq
    exact hpeq
  exact Complex.conj_eq_iff_im.mp h2

lemma complex_eq_ofReal_re {z : ℂ} (hz : z.im = 0) : (z.re : ℂ) = z :=
  Complex.ext rfl (by simp [hz])

lemma norm_eq_abs_re_of_im_zero {z : ℂ} (hz : z.im = 0) : ‖z‖ = |z.re| := by
  conv_lhs => rw [← complex_eq_ofReal_re hz]
  rw [Complex.norm_real, Real.norm_eq_abs]

def divSeries (num den : ℕ → ℤ) : ℕ → ℤ
  | n => num n - (Finset.range n).attach.sum (fun j => divSeries num den j.1 * den (n - j.1))
termination_by n => n
decreasing_by exact Finset.mem_range.mp j.2

lemma divSeries_rec (num den : ℕ → ℤ) (hden0 : den 0 = 1) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), divSeries num den j * den (n - j) = num n := by
  rw [Finset.sum_range_succ, Nat.sub_self, hden0, mul_one]
  conv_lhs => rhs; rw [divSeries]
  rw [Finset.sum_attach (Finset.range n) (fun j => divSeries num den j * den (n - j))]
  ring

lemma smyth_rev_eval_factor (z : ℂ) (hz_ne : z ≠ 0) (s : Multiset ℂ) :
    z ^ s.card * ((s.map (fun w => Polynomial.X - Polynomial.C w)).prod).eval z⁻¹ =
      (s.map (fun w => 1 - w * z)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons w t ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      pow_succ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hzw : z * (z⁻¹ - w) = 1 - w * z := by rw [mul_sub, mul_inv_cancel₀ hz_ne]; ring
    set Q := ((t.map (fun x => Polynomial.X - Polynomial.C x)).prod).eval z⁻¹
    calc z ^ t.card * z * ((z⁻¹ - w) * Q)
        = (z * (z⁻¹ - w)) * (z ^ t.card * Q) := by ring
      _ = (1 - w * z) * (t.map (fun x => 1 - x * z)).prod := by rw [hzw, ih]

lemma smyth_monic_no_unit_roots (P : Polynomial ℤ) (hPmon : P.Monic)
    (hP0 : |P.coeff 0| = 1) (hrev1 : P.reverse ≠ P) (hrev2 : P.reverse ≠ -P)
    (hno_unit : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ‖z‖ ≠ 1)
    (θ₀ : ℝ) (hθ0 : 1 < θ₀) (hθeq : θ₀ ^ 3 - θ₀ - 1 = 0) :
    θ₀ ≤ mahler P := by
  by_contra hlt
  push Not at hlt
  have hPne : P ≠ 0 := hPmon.ne_zero
  have hP0_ne : P.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    intro h0; rw [h0, abs_zero] at hP0; norm_num at hP0
  set Pc : Polynomial ℂ := P.map (Int.castRingHom ℂ)
  set c : ℝ := (mahler P)⁻¹
  have hm_pos : 0 < mahler P := mahler_pos P hPne
  have hc0 : 0 < c := inv_pos.mpr hm_pos
  have hc_gt : 1 < c ^ 3 + c ^ 2 := by
    have h1 : θ₀⁻¹ < c := inv_strictAnti₀ hm_pos hlt
    have h0inv : 0 < θ₀⁻¹ := inv_pos.mpr (by linarith)
    have hceq : (θ₀⁻¹) ^ 3 + (θ₀⁻¹) ^ 2 = 1 := by
      have hne : θ₀ ≠ 0 := by linarith
      field_simp; linarith
    have hsq : (θ₀⁻¹) ^ 2 < c ^ 2 := by nlinarith
    have hcb : (θ₀⁻¹) ^ 3 < c ^ 3 := by nlinarith
    linarith
  -- Split roots into B (‖z‖ < 1) and A (1 < ‖z‖)
  set B : Multiset ℂ := Pc.roots.filter (fun z => ‖z‖ < 1)
  set A : Multiset ℂ := Pc.roots.filter (fun z => 1 < ‖z‖)
  have hBA : B + A = Pc.roots := by
    have hpart := Multiset.filter_add_not (fun z : ℂ => ‖z‖ < 1) Pc.roots
    have hA_eq : A = Pc.roots.filter (fun z : ℂ => ¬ ‖z‖ < 1) := by
      refine Multiset.filter_congr fun z hz => ?_
      have hne := hno_unit z hz
      constructor <;> intro h <;> (rcases lt_trichotomy ‖z‖ 1 with h1 | h1 | h1 <;> first | exact h1 | exact (hne h1).elim | linarith)
    rw [hA_eq]; exact hpart
  have hB_lt : ∀ z ∈ B, ‖z‖ < 1 := fun z hz => (Multiset.mem_filter.mp hz).2
  have hA_gt : ∀ z ∈ A, 1 < ‖z‖ := fun z hz => (Multiset.mem_filter.mp hz).2
  have hA_ne : ∀ z ∈ A, z ≠ 0 := fun z hz h0 => by
    have := hA_gt z hz; rw [h0, norm_zero] at this; linarith
  set Ainv : Multiset ℂ := A.map (fun α => α⁻¹)
  have hAinv_lt : ∀ z ∈ Ainv, ‖z‖ < 1 := by
    intro z hz
    rcases Multiset.mem_map.mp hz with ⟨α, hα, rfl⟩
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ (hA_gt α hα)
  have hconj_roots := roots_conj_invariant P
  have hB_conj : B.map (starRingEnd ℂ) = B := by
    dsimp only [B]
    conv_rhs => rw [← hconj_roots]
    rw [Multiset.filter_map]
    refine Multiset.map_congr ?_ fun _ _ => rfl
    exact Multiset.filter_congr fun z _ => by simp
  have hA_conj : A.map (starRingEnd ℂ) = A := by
    dsimp only [A]
    conv_rhs => rw [← hconj_roots]
    rw [Multiset.filter_map]
    refine Multiset.map_congr ?_ fun _ _ => rfl
    exact Multiset.filter_congr fun z _ => by simp
  have hAinv_conj : Ainv.map (starRingEnd ℂ) = Ainv := by
    dsimp only [Ainv]
    rw [Multiset.map_map]
    conv_rhs => rw [← hA_conj, Multiset.map_map]
    congr 1; ext α; simp [Function.comp_apply]
  -- Blaschke series for B and Ainv
  obtain ⟨afC, haf_sum, haf0_val, haf_eq⟩ := blaschke_multiset_series B hB_lt
  obtain ⟨agC, hag_sum, hag0_val, hag_eq⟩ := blaschke_multiset_series Ainv hAinv_lt
  have hnorm_B := fun θ => blaschke_norm_one_and_conj B hB_lt hB_conj θ
  have hnorm_A := fun θ => blaschke_norm_one_and_conj Ainv hAinv_lt hAinv_conj θ
  have haf_im : ∀ n, (afC n).im = 0 := coeff_real_of_conj_neg afC haf_sum fun θ => by
    rw [haf_eq θ, haf_eq (-θ)]; exact (hnorm_B θ).2
  have hag_im : ∀ n, (agC n).im = 0 := coeff_real_of_conj_neg agC hag_sum fun θ => by
    rw [hag_eq θ, hag_eq (-θ)]; exact (hnorm_A θ).2
  -- Compute afC 0 and agC 0 (nonzero reals with |afC 0| = |agC 0| = c)
  have hfac : (Pc.roots.map (fun z => Polynomial.X - Polynomial.C z)).prod = Pc :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hPmon.map _)
      ((Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits Pc)).symm)
  have hmahler_A : mahler P = (A.map norm).prod := by
    unfold mahler
    rw [hPmon.leadingCoeff, Int.cast_one, norm_one, one_mul, ← hBA, Multiset.map_add, Multiset.prod_add]
    have hB1 : (B.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod = 1 := by
      refine Multiset.prod_eq_one fun x hx => ?_
      rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩
      exact max_eq_left (hB_lt z hz).le
    have hA1 : A.map (fun z : ℂ => max (1 : ℝ) ‖z‖) = A.map norm := by
      refine Multiset.map_congr rfl fun z hz => max_eq_right (hA_gt z hz).le
    rw [hB1, one_mul, hA1]
  have hnorm_mprod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := by
    intro s; induction s using Multiset.induction_on with | empty => simp | @cons x t ih => simp [ih]
  have hprod_all : (B.map norm).prod * (A.map norm).prod = 1 := by
    have h0 := congrArg (Polynomial.eval (0 : ℂ)) hfac
    rw [Polynomial.eval_multiset_prod, Multiset.map_map] at h0
    have hev0 : Pc.eval 0 = (P.coeff 0 : ℂ) := by
      simp [Pc, Polynomial.eval_map, Polynomial.eval₂_at_zero]
    rw [hev0] at h0
    have hn0 := congrArg norm h0
    rw [hnorm_mprod, Multiset.map_map, Complex.norm_intCast] at hn0
    have h1 : (Pc.roots.map (norm ∘ Polynomial.eval 0 ∘ fun z : ℂ => Polynomial.X - Polynomial.C z)).prod =
        (Pc.roots.map norm).prod := by
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => by simp)
    rw [h1, ← hBA, Multiset.map_add, Multiset.prod_add] at hn0
    have habs1 : (|P.coeff 0| : ℝ) = 1 := by exact_mod_cast hP0
    linarith
  have haf0_abs : |(afC 0).re| = c := by
    have h1 := norm_eq_abs_re_of_im_zero (haf_im 0)
    rw [← h1, haf0_val, hnorm_mprod, Multiset.map_map]
    have h2 : (B.map (norm ∘ fun β : ℂ => -β)).prod = (B.map norm).prod :=
      congrArg Multiset.prod (Multiset.map_congr rfl fun β _ => by simp)
    rw [h2]
    dsimp only [c]; rw [hmahler_A]
    exact eq_inv_of_mul_eq_one_left hprod_all
  have hag0_abs : |(agC 0).re| = c := by
    have h1 := norm_eq_abs_re_of_im_zero (hag_im 0)
    rw [← h1, hag0_val, hnorm_mprod, Multiset.map_map]
    have h2 : (Ainv.map (norm ∘ fun β : ℂ => -β)).prod = (A.map (fun α : ℂ => ‖α‖⁻¹)).prod := by
      dsimp only [Ainv]; rw [Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun α _ => by simp)
    rw [h2]
    have hinv_prod : ∀ s : Multiset ℂ, (s.map (fun α => ‖α‖⁻¹)).prod = ((s.map norm).prod)⁻¹ := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons x t ih => rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, ih, mul_inv]
    rw [hinv_prod, ← hmahler_A]
  -- Sign-normalize af and ag so cf 0 = c and dg 0 = c
  let sf : ℝ := if 0 ≤ (afC 0).re then 1 else -1
  let sg : ℝ := if 0 ≤ (agC 0).re then 1 else -1
  have hsf_abs : |sf| = 1 := by dsimp only [sf]; split_ifs <;> norm_num
  have hsg_abs : |sg| = 1 := by dsimp only [sg]; split_ifs <;> norm_num
  let cf : ℕ → ℝ := fun n => sf * (afC n).re
  let dg : ℕ → ℝ := fun n => sg * (agC n).re
  have hcf0 : cf 0 = c := by
    dsimp only [cf, sf]
    split_ifs with h
    · rw [one_mul, ← abs_of_nonneg h, haf0_abs]
    · push Not at h; rw [neg_one_mul, ← abs_of_neg h, haf0_abs]
  have hdg0 : dg 0 = c := by
    dsimp only [dg, sg]
    split_ifs with h
    · rw [one_mul, ← abs_of_nonneg h, hag0_abs]
    · push Not at h; rw [neg_one_mul, ← abs_of_neg h, hag0_abs]
  have hcf_C : ∀ n, (cf n : ℂ) = (sf : ℂ) * afC n := by
    intro n; dsimp only [cf]
    rw [Complex.ofReal_mul, complex_eq_ofReal_re (haf_im n)]
  have hdg_C : ∀ n, (dg n : ℂ) = (sg : ℂ) * agC n := by
    intro n; dsimp only [dg]
    rw [Complex.ofReal_mul, complex_eq_ofReal_re (hag_im n)]
  have hcf_sum : Summable (fun n => |cf n|) := by
    refine haf_sum.congr fun n => ?_
    have h1 := norm_eq_abs_re_of_im_zero (haf_im n)
    dsimp only [cf]; rw [abs_mul, hsf_abs, one_mul, h1]
  have hdg_sum : Summable (fun n => |dg n|) := by
    refine hag_sum.congr fun n => ?_
    have h1 := norm_eq_abs_re_of_im_zero (hag_im n)
    dsimp only [dg]; rw [abs_mul, hsg_abs, one_mul, h1]
  have hcf_bound : ∀ θ : ℝ, ‖∑' n : ℕ, (cf n : ℂ) * circlePt ((n : ℝ) * θ)‖ ≤ 1 := by
    intro θ
    have h1 : (∑' n : ℕ, (cf n : ℂ) * circlePt ((n : ℝ) * θ)) =
        (sf : ℂ) * ∑' n : ℕ, afC n * circlePt ((n : ℝ) * θ) := by
      rw [← tsum_mul_left]; congr 1; funext n; rw [hcf_C n]; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsf_abs, one_mul, haf_eq θ, (hnorm_B θ).1]
  have hdg_bound : ∀ θ : ℝ, ‖∑' n : ℕ, (dg n : ℂ) * circlePt ((n : ℝ) * θ)‖ ≤ 1 := by
    intro θ
    have h1 : (∑' n : ℕ, (dg n : ℂ) * circlePt ((n : ℝ) * θ)) =
        (sg : ℂ) * ∑' n : ℕ, agC n * circlePt ((n : ℝ) * θ) := by
      rw [← tsum_mul_left]; congr 1; funext n; rw [hdg_C n]; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsg_abs, one_mul, hag_eq θ, (hnorm_A θ).1]
  have hpf := parseval_poly_le cf hcf_sum hcf_bound
  have hpg := parseval_poly_le dg hdg_sum hdg_bound
  -- Pointwise identity on |z| = 1: Pc(z) * ag(z) = Pc.reverse(z) * af(z)
  have hpt_id : ∀ θ : ℝ,
      Pc.eval (circlePt θ) * (∑' n : ℕ, agC n * circlePt ((n : ℝ) * θ)) =
        Pc.reverse.eval (circlePt θ) * (∑' n : ℕ, afC n * circlePt ((n : ℝ) * θ)) := by
    intro θ
    set z := circlePt θ
    have hz_norm : ‖z‖ = 1 := norm_circlePt θ
    have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
    rw [haf_eq θ, hag_eq θ]
    have hPc_z : Pc.eval z = (B.map (fun β => z - β)).prod * (A.map (fun α => z - α)).prod := by
      rw [← hfac, ← hBA, Multiset.map_add, Multiset.prod_add, Polynomial.eval_mul,
        Polynomial.eval_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
      congr 1 <;> (congr 1; refine Multiset.map_congr rfl fun w _ => by simp)
    have hrev_z : Pc.reverse.eval z = (B.map (fun β => 1 - β * z)).prod * (A.map (fun α => 1 - α * z)).prod := by
      have hdeg : Pc.natDegree = B.card + A.card := by
        rw [Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits Pc), ← hBA, Multiset.card_add]
      have hB_ev := smyth_rev_eval_factor z hz_ne B
      have hA_ev := smyth_rev_eval_factor z hz_ne A
      rw [eval_reverse_eq Pc z hz_ne, hdeg, ← hfac, ← hBA, pow_add, Multiset.map_add, Multiset.prod_add,
        Polynomial.eval_mul, ← hB_ev, ← hA_ev]
      ring
    have hdiv_B := multiset_prod_div B (fun β => z - β) (fun β => 1 - β * z)
    have hdiv_A : (Ainv.map (fun β => (z - β) / (1 - β * z))).prod =
        (A.map (fun α => z - α⁻¹)).prod / (A.map (fun α => 1 - α⁻¹ * z)).prod := by
      dsimp only [Ainv]
      rw [Multiset.map_map]
      exact multiset_prod_div A (fun α => z - α⁻¹) (fun α => 1 - α⁻¹ * z)
    have hdenB_ne : (B.map (fun β => 1 - β * z)).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 => ?_
      rcases Multiset.mem_map.mp h0 with ⟨β, hβ, hβ0⟩
      have h1 : ‖β * z‖ = 1 := by rw [(sub_eq_zero.mp hβ0).symm, norm_one]
      rw [norm_mul, hz_norm, mul_one] at h1
      linarith [hB_lt β hβ]
    have hdenA_ne : (A.map (fun α => 1 - α⁻¹ * z)).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 => ?_
      rcases Multiset.mem_map.mp h0 with ⟨α, hα, hα0⟩
      have h1 : ‖α⁻¹ * z‖ = 1 := by rw [(sub_eq_zero.mp hα0).symm, norm_one]
      rw [norm_mul, norm_inv, hz_norm, mul_one] at h1
      have := inv_lt_one_of_one_lt₀ (hA_gt α hα)
      linarith
    have hA_cancel : (A.map (fun α => z - α)).prod * (A.map (fun α => z - α⁻¹)).prod =
        (A.map (fun α => 1 - α * z)).prod * (A.map (fun α => 1 - α⁻¹ * z)).prod := by
      have haux : ∀ s : Multiset ℂ, (∀ α ∈ s, α ≠ 0) →
          (s.map (fun α => z - α)).prod * (s.map (fun α => z - α⁻¹)).prod =
            (s.map (fun α => 1 - α * z)).prod * (s.map (fun α => 1 - α⁻¹ * z)).prod := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | @cons α t ih =>
          have hα : α ≠ 0 := hs α (Multiset.mem_cons_self α t)
          have hstep : (z - α) * (z - α⁻¹) = (1 - α * z) * (1 - α⁻¹ * z) := by
            field_simp [hα]; ring
          simp only [Multiset.map_cons, Multiset.prod_cons]
          calc (z - α) * (t.map (fun α => z - α)).prod * ((z - α⁻¹) * (t.map (fun α => z - α⁻¹)).prod)
              = ((z - α) * (z - α⁻¹)) * ((t.map (fun α => z - α)).prod * (t.map (fun α => z - α⁻¹)).prod) := by ring
            _ = ((1 - α * z) * (1 - α⁻¹ * z)) * ((t.map (fun α => 1 - α * z)).prod * (t.map (fun α => 1 - α⁻¹ * z)).prod) := by
                rw [hstep, ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))]
            _ = (1 - α * z) * (t.map (fun α => 1 - α * z)).prod * ((1 - α⁻¹ * z) * (t.map (fun α => 1 - α⁻¹ * z)).prod) := by ring
      exact haux A hA_ne
    rw [hPc_z, hrev_z, hdiv_B, hdiv_A, mul_div_assoc', mul_div_assoc', div_eq_div_iff hdenA_ne hdenB_ne]
    calc (B.map (fun β => z - β)).prod * (A.map (fun α => z - α)).prod *
          (A.map (fun α => z - α⁻¹)).prod * (B.map (fun β => 1 - β * z)).prod
        = (B.map (fun β => z - β)).prod * (B.map (fun β => 1 - β * z)).prod *
          ((A.map (fun α => z - α)).prod * (A.map (fun α => z - α⁻¹)).prod) := by ring
      _ = (B.map (fun β => z - β)).prod * (B.map (fun β => 1 - β * z)).prod *
          ((A.map (fun α => 1 - α * z)).prod * (A.map (fun α => 1 - α⁻¹ * z)).prod) := by rw [hA_cancel]
      _ = (B.map (fun β => 1 - β * z)).prod * (A.map (fun α => 1 - α * z)).prod *
          (B.map (fun β => z - β)).prod * (A.map (fun α => 1 - α⁻¹ * z)).prod := by ring
  -- Extract convolution identity: ∀ n, ∑_{m ≤ n} cf m * P.reverse.coeff (n - m) = σ * ∑_{m ≤ n} dg m * P.coeff (n - m)
  let σ : ℝ := sf * sg
  have hσ_pm : σ = 1 ∨ σ = -1 := by
    dsimp only [σ, sf, sg]; split_ifs <;> norm_num
  have hconv_poly : ∀ n : ℕ,
      ∑ m ∈ Finset.range (n + 1), cf m * (P.reverse.coeff (n - m) : ℝ) =
        σ * ∑ m ∈ Finset.range (n + 1), dg m * (P.coeff (n - m) : ℝ) := by
    intro n
    have hpoly_tsum : ∀ (u : ℕ → ℝ) (hu : Summable (fun k => |u k|)) (R : Polynomial ℤ),
        ∫ θ in (0 : ℝ)..1,
          ((R.map (Int.castRingHom ℂ)).eval (circlePt θ) * ∑' k : ℕ, (u k : ℂ) * circlePt ((k : ℝ) * θ)) *
            starRingEnd ℂ (circlePt ((n : ℝ) * θ)) =
          ((∑ m ∈ Finset.range (n + 1), u m * (R.coeff (n - m) : ℝ) : ℝ) : ℂ) := by
      intro u hu R
      let Rc := R.map (Int.castRingHom ℂ)
      let N := R.natDegree + 1
      have hR_eval : ∀ θ : ℝ, Rc.eval (circlePt θ) = ∑ j ∈ Finset.range N, (R.coeff j : ℂ) * circlePt ((j : ℝ) * θ) := by
        intro θ
        rw [Polynomial.eval_eq_sum_range' (n := N) (by
          have : Rc.natDegree = R.natDegree := Polynomial.natDegree_map_eq_of_injective Int.cast_injective R
          omega)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Rc, Polynomial.coeff_map, Int.coe_castRingHom]
        congr 1
        unfold circlePt; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      let w : ℕ → ℂ := fun m => ∑ j ∈ Finset.range N, if j ≤ m then ((u (m - j) * (R.coeff j : ℝ) : ℝ) : ℂ) else 0
      have huC : Summable (fun k => ‖(u k : ℂ)‖) := by simpa [Complex.norm_real, Real.norm_eq_abs] using hu
      have hw_sum : Summable (fun m => ‖w m‖) := by
        have hterm : ∀ j ∈ Finset.range N, Summable (fun m : ℕ => ‖if j ≤ m then ((u (m - j) * (R.coeff j : ℝ) : ℝ) : ℂ) else 0‖) := by
          intro j _
          rw [← summable_nat_add_iff j]
          refine (hu.mul_right |(R.coeff j : ℝ)|).congr fun m => ?_
          have hle : j ≤ m + j := Nat.le_add_left j m
          simp [hle, Nat.add_sub_cancel, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (summable_sum hterm)
        exact norm_sum_le _ _
      have hprod_eq : ∀ θ : ℝ,
          Rc.eval (circlePt θ) * (∑' k : ℕ, (u k : ℂ) * circlePt ((k : ℝ) * θ)) =
            ∑' m : ℕ, w m * circlePt ((m : ℝ) * θ) := by
        intro θ
        rw [hR_eval θ, Finset.sum_mul]
        have hhs : ∀ j ∈ Finset.range N, HasSum
            (fun m : ℕ => (if j ≤ m then ((u (m - j) * (R.coeff j : ℝ) : ℝ) : ℂ) else 0) * circlePt ((m : ℝ) * θ))
            (((R.coeff j : ℂ) * circlePt ((j : ℝ) * θ)) * ∑' k : ℕ, (u k : ℂ) * circlePt ((k : ℝ) * θ)) := by
          intro j _
          have hbase : HasSum (fun k : ℕ => (u k : ℂ) * circlePt ((k : ℝ) * θ))
              (∑' k : ℕ, (u k : ℂ) * circlePt ((k : ℝ) * θ)) :=
            (Summable.of_norm (by simpa [norm_mul, norm_circlePt] using huC)).hasSum
          have hmul := hbase.mul_left ((R.coeff j : ℂ) * circlePt ((j : ℝ) * θ))
          rw [← hasSum_nat_add_iff' j]
          have hz : ∑ i ∈ Finset.range j, (if j ≤ i then ((u (i - j) * (R.coeff j : ℝ) : ℝ) : ℂ) else 0) * circlePt ((i : ℝ) * θ) = 0 := by
            refine Finset.sum_eq_zero fun i hi => by simp [not_le.mpr (Finset.mem_range.mp hi)]
          rw [hz, sub_zero]
          refine hmul.congr_fun fun k => ?_
          have hle : j ≤ k + j := Nat.le_add_left j k
          simp only [hle, ↓reduceIte, Nat.add_sub_cancel, Complex.ofReal_mul, Complex.ofReal_intCast]
          have hadd : circlePt (((k + j : ℕ) : ℝ) * θ) = circlePt ((j : ℝ) * θ) * circlePt ((k : ℝ) * θ) := by
            rw [← circlePt_add]; congr 1; push_cast; ring
          rw [hadd]; ring
        symm
        refine HasSum.tsum_eq ((hasSum_sum hhs).congr_fun fun m => ?_)
        dsimp only [w]; rw [Finset.sum_mul]
      change ∫ θ in (0 : ℝ)..1,
          (Rc.eval (circlePt θ) * ∑' k : ℕ, (u k : ℂ) * circlePt ((k : ℝ) * θ)) *
            starRingEnd ℂ (circlePt ((n : ℝ) * θ)) = _
      simp_rw [hprod_eq]
      rw [integral_tsum_mul_conj_circlePt w hw_sum n]
      dsimp only [w]
      rw [Complex.ofReal_sum]
      -- Match ∑_{j < N, j ≤ n} u (n - j) * R.coeff j = ∑_{m ≤ n} u m * R.coeff (n - m)
      have hreidx : ∑ j ∈ Finset.range N, (if j ≤ n then ((u (n - j) * (R.coeff j : ℝ) : ℝ) : ℂ) else 0) =
          ∑ j ∈ Finset.range (n + 1), ((u (n - j) * (R.coeff j : ℝ) : ℝ) : ℂ) := by
        rw [← Finset.sum_filter]
        have hsub : (Finset.range N).filter (fun j => j ≤ n) ⊆ Finset.range (n + 1) := by
          intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
        refine Finset.sum_subset hsub fun j hj hnot => ?_
        have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hjN : N ≤ j := by
          by_contra hlt; apply hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjle⟩
        have hR0 : R.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hR0]; simp
      rw [hreidx]
      rw [← Finset.sum_range_reflect (fun m => ((u m * (R.coeff (n - m) : ℝ) : ℝ) : ℂ)) (n + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : n + 1 - 1 - j = n - j := by omega
      have h2 : n - (n - j) = j := by omega
      rw [h1, h2]
    have hL := hpoly_tsum cf hcf_sum P.reverse
    have hR := hpoly_tsum dg hdg_sum P
    have heq_int : ∫ θ in (0 : ℝ)..1,
        ((P.reverse.map (Int.castRingHom ℂ)).eval (circlePt θ) * ∑' k : ℕ, (cf k : ℂ) * circlePt ((k : ℝ) * θ)) *
          starRingEnd ℂ (circlePt ((n : ℝ) * θ)) =
        (σ : ℂ) * ∫ θ in (0 : ℝ)..1,
          ((P.map (Int.castRingHom ℂ)).eval (circlePt θ) * ∑' k : ℕ, (dg k : ℂ) * circlePt ((k : ℝ) * θ)) *
            starRingEnd ℂ (circlePt ((n : ℝ) * θ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have h1 : ∑' k : ℕ, (cf k : ℂ) * circlePt ((k : ℝ) * θ) =
          (sf : ℂ) * ∑' k : ℕ, afC k * circlePt ((k : ℝ) * θ) := by
        rw [← tsum_mul_left]; congr 1; funext k; rw [hcf_C k]; ring
      have h2 : ∑' k : ℕ, (dg k : ℂ) * circlePt ((k : ℝ) * θ) =
          (sg : ℂ) * ∑' k : ℕ, agC k * circlePt ((k : ℝ) * θ) := by
        rw [← tsum_mul_left]; congr 1; funext k; rw [hdg_C k]; ring
      have hsg2 : (sg : ℂ) * (sg : ℂ) = 1 := by
        have : sg * sg = 1 := by dsimp only [sg]; split_ifs <;> norm_num
        exact_mod_cast this
      rw [h1, h2, reverse_map_eq]
      have hpt := hpt_id θ
      dsimp only [σ]
      push_cast
      calc (Pc.reverse.eval (circlePt θ) * ((sf : ℂ) * ∑' k, afC k * circlePt ((k : ℝ) * θ))) *
              starRingEnd ℂ (circlePt ((n : ℝ) * θ))
          = (sf : ℂ) * (Pc.reverse.eval (circlePt θ) * ∑' k, afC k * circlePt ((k : ℝ) * θ)) *
              starRingEnd ℂ (circlePt ((n : ℝ) * θ)) := by ring
        _ = (sf : ℂ) * (Pc.eval (circlePt θ) * ∑' k, agC k * circlePt ((k : ℝ) * θ)) *
              starRingEnd ℂ (circlePt ((n : ℝ) * θ)) := by rw [← hpt]
        _ = (sf : ℂ) * ((sg : ℂ) * (sg : ℂ)) * (Pc.eval (circlePt θ) * ∑' k, agC k * circlePt ((k : ℝ) * θ)) *
              starRingEnd ℂ (circlePt ((n : ℝ) * θ)) := by rw [hsg2, mul_one]
        _ = (sf : ℂ) * (sg : ℂ) * ((Pc.eval (circlePt θ) * ((sg : ℂ) * ∑' k, agC k * circlePt ((k : ℝ) * θ))) *
              starRingEnd ℂ (circlePt ((n : ℝ) * θ))) := by ring
    rw [hL, hR] at heq_int
    have hre := congrArg Complex.re heq_int
    simpa using hre
  -- Deduce σ = (P.coeff 0 : ℝ) from n = 0
  have hrev0 : P.reverse.coeff 0 = 1 := by
    rw [reverse_coeff_eq P (Nat.zero_le _), Nat.sub_zero]; exact hPmon.leadingCoeff
  have hσ_int : σ = (P.coeff 0 : ℝ) := by
    have h0 := hconv_poly 0
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, hcf0, hdg0, hrev0, Int.cast_one, mul_one] at h0
    have hP0_sq : (P.coeff 0 : ℝ) * (P.coeff 0 : ℝ) = 1 := by
      have : (P.coeff 0) ^ 2 = 1 := by rw [← sq_abs, hP0]; norm_num
      have hR : ((P.coeff 0 : ℝ)) ^ 2 = 1 := by exact_mod_cast this
      linarith [sq (P.coeff 0 : ℝ)]
    have h1 : σ * (P.coeff 0 : ℝ) = 1 := by nlinarith only [h0, hc0]
    calc σ = σ * ((P.coeff 0 : ℝ) * (P.coeff 0 : ℝ)) := by rw [hP0_sq, mul_one]
      _ = (σ * (P.coeff 0 : ℝ)) * (P.coeff 0 : ℝ) := by ring
      _ = (P.coeff 0 : ℝ) := by rw [h1, one_mul]
  -- Construct integer quotient series e : ℕ → ℤ with (e * P.reverse)_n = (P.coeff 0) * P.coeff n
  let sgn : ℤ := P.coeff 0
  have hsgn_sq : sgn * sgn = 1 := by
    have : (P.coeff 0) ^ 2 = 1 := by rw [← sq_abs, hP0]; norm_num
    dsimp only [sgn]; nlinarith
  let e : ℕ → ℤ := divSeries (fun m => sgn * P.coeff m) (fun m => P.reverse.coeff m)
  have he_rec : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), e j * P.reverse.coeff (n - j) = sgn * P.coeff n :=
    divSeries_rec (fun m => sgn * P.coeff m) (fun m => P.reverse.coeff m) hrev0
  have he0 : e 0 = 1 := by
    have h0 := he_rec 0
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, hrev0, mul_one] at h0
    exact h0.trans hsgn_sq
  -- Prove cf n = ∑_{m ≤ n} dg m * e (n - m) by strong induction on n
  have hcf_conv : ∀ n : ℕ, cf n = ∑ m ∈ Finset.range (n + 1), dg m * (e (n - m) : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hpoly := hconv_poly n
      rw [Finset.sum_range_succ, Nat.sub_self, hrev0, Int.cast_one, mul_one] at hpoly
      -- Expand RHS: σ * ∑_{m ≤ n} dg m * P.coeff (n - m) = ∑_{m ≤ n} dg m * ∑_{j ≤ n - m} e j * P.reverse.coeff (n - m - j)
      have hrhs : σ * ∑ m ∈ Finset.range (n + 1), dg m * (P.coeff (n - m) : ℝ) =
          ∑ r ∈ Finset.range (n + 1), (∑ m ∈ Finset.range (r + 1), dg m * (e (r - m) : ℝ)) * (P.reverse.coeff (n - r) : ℝ) := by
        rw [Finset.mul_sum]
        have hstep1 : ∑ m ∈ Finset.range (n + 1), σ * (dg m * (P.coeff (n - m) : ℝ)) =
            ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - m + 1),
              dg m * (e j : ℝ) * (P.reverse.coeff (n - m - j) : ℝ) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          have hre := he_rec (n - m)
          have hreR : (∑ j ∈ Finset.range (n - m + 1), (e j : ℝ) * (P.reverse.coeff (n - m - j) : ℝ)) =
              (sgn : ℝ) * (P.coeff (n - m) : ℝ) := by exact_mod_cast hre
          rw [hσ_int]
          calc (P.coeff 0 : ℝ) * (dg m * (P.coeff (n - m) : ℝ))
              = dg m * ((sgn : ℝ) * (P.coeff (n - m) : ℝ)) := by dsimp only [sgn]; ring
            _ = dg m * ∑ j ∈ Finset.range (n - m + 1), (e j : ℝ) * (P.reverse.coeff (n - m - j) : ℝ) := by rw [← hreR]
            _ = ∑ j ∈ Finset.range (n - m + 1), dg m * (e j : ℝ) * (P.reverse.coeff (n - m - j) : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hstep1]
        -- Reindex double sum over m + j = r ≤ n
        have hbij : ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - m + 1),
              dg m * (e j : ℝ) * (P.reverse.coeff (n - m - j) : ℝ) =
            ∑ r ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (r + 1),
              dg m * (e (r - m) : ℝ) * (P.reverse.coeff (n - r) : ℝ) := by
          rw [Finset.sum_sigma' (Finset.range (n + 1)) (fun m => Finset.range (n - m + 1))
                (fun m j => dg m * (e j : ℝ) * (P.reverse.coeff (n - m - j) : ℝ)),
              Finset.sum_sigma' (Finset.range (n + 1)) (fun r => Finset.range (r + 1))
                (fun r m => dg m * (e (r - m) : ℝ) * (P.reverse.coeff (n - r) : ℝ))]
          refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
          · intro p hp
            rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
            have hm := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
            have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2)
            exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩
          · intro p₁ _ p₂ _ heq
            have h1 : p₁.1 = p₂.1 := congrArg Sigma.snd heq
            have h2 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst heq
            exact Sigma.ext h1 (by simp; omega)
          · intro q hq
            rcases Finset.mem_sigma.mp hq with ⟨h1, h2⟩
            have hr := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
            have hm := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2)
            refine ⟨⟨q.2, q.1 - q.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
              Finset.mem_range.mpr (by dsimp only; omega)⟩, ?_⟩
            exact Sigma.ext (by simp; omega) (by simp)
          · intro p _
            simp only [Nat.add_sub_cancel_left]
            rw [Nat.sub_add_eq]
        rw [hbij]
        refine Finset.sum_congr rfl fun r _ => (Finset.sum_mul _ _ _).symm
      rw [hrhs, Finset.sum_range_succ, Nat.sub_self, hrev0, Int.cast_one, mul_one] at hpoly
      have hprev : ∑ m ∈ Finset.range n, cf m * (P.reverse.coeff (n - m) : ℝ) =
          ∑ r ∈ Finset.range n, (∑ m ∈ Finset.range (r + 1), dg m * (e (r - m) : ℝ)) * (P.reverse.coeff (n - r) : ℝ) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [ih r (Finset.mem_range.mp hr)]
      linarith
  -- Show ∃ k ≥ 1, e k ≠ 0
  have hex_k : ∃ k : ℕ, 0 < k ∧ e k ≠ 0 := by
    by_contra hall
    push Not at hall
    have hcoeff : ∀ n : ℕ, P.reverse.coeff n = sgn * P.coeff n := by
      intro n
      have hre := he_rec n
      rw [Finset.sum_eq_single 0] at hre
      · simpa [he0] using hre
      · intro j hj hj0
        rw [hall j (Nat.pos_of_ne_zero hj0)]; simp
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos n))
    rcases eq_or_eq_neg_of_abs_eq hP0 with h1 | hm1
    · apply hrev1; ext n; rw [hcoeff n]; dsimp only [sgn]; rw [h1, one_mul]
    · apply hrev2; ext n; rw [hcoeff n, Polynomial.coeff_neg]; dsimp only [sgn]; rw [hm1]; ring
  classical
  let k := Nat.find hex_k
  have hk_spec := Nat.find_spec hex_k
  have hk_pos : 0 < k := hk_spec.1
  have hek_ne : e k ≠ 0 := hk_spec.2
  have he_zero : ∀ m, 0 < m → m < k → e m = 0 := by
    intro m hm hmk
    by_contra hne
    exact Nat.find_min hex_k hmk ⟨hm, hne⟩
  by_cases hek_pos : 1 ≤ e k
  · exact smyth_core_contradiction cf dg e hpf hpg c hc0 hc_gt hcf0 hdg0 he0 k hk_pos hek_pos he_zero hcf_conv
  · -- e k ≤ -1: invert e to e' with (e' * e)_n = δ_{n, 0} and swap cf, dg!
    let e' : ℕ → ℤ := divSeries (fun m => if m = 0 then 1 else 0) e
    have he'_rec : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), e' j * e (n - j) = if n = 0 then 1 else 0 :=
      divSeries_rec (fun m => if m = 0 then 1 else 0) e he0
    have he'0 : e' 0 = 1 := by
      have h0 := he'_rec 0; simpa [he0] using h0
    have he'_zero : ∀ m, 0 < m → m < k → e' m = 0 := by
      intro m hm hmk
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        have hr := he'_rec m
        rw [if_neg hm.ne', Finset.sum_range_succ, Nat.sub_self, he0, mul_one] at hr
        have hrest : ∑ j ∈ Finset.range m, e' j * e (m - j) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj' : j < m := Finset.mem_range.mp hj
          rw [he_zero (m - j) (by omega) (by omega), mul_zero]
        linarith
    have he'k : e' k = -e k := by
      have hr := he'_rec k
      rw [if_neg hk_pos.ne', Finset.sum_range_succ, Nat.sub_self, he0, mul_one] at hr
      have hrest : ∑ j ∈ Finset.range k, e' j * e (k - j) = e' 0 * e k := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j hj hj0
          have hj' : j < k := Finset.mem_range.mp hj
          rw [he'_zero j (Nat.pos_of_ne_zero hj0) hj', zero_mul]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr hk_pos)
      rw [hrest, he'0, one_mul] at hr
      linarith
    have hdg_conv : ∀ n : ℕ, dg n = ∑ m ∈ Finset.range (n + 1), cf m * (e' (n - m) : ℝ) := by
      intro n
      have hstep : ∑ m ∈ Finset.range (n + 1), cf m * (e' (n - m) : ℝ) =
          ∑ r ∈ Finset.range (n + 1), dg r * (∑ j ∈ Finset.range (n - r + 1), (e' j : ℝ) * (e (n - r - j) : ℝ)) := by
        simp_rw [hcf_conv]
        have h1 : ∀ m ∈ Finset.range (n + 1),
            (∑ r ∈ Finset.range (m + 1), dg r * (e (m - r) : ℝ)) * (e' (n - m) : ℝ) =
              ∑ r ∈ Finset.range (m + 1), dg r * (e (m - r) : ℝ) * (e' (n - m) : ℝ) := fun m _ =>
          Finset.sum_mul _ _ _
        rw [Finset.sum_congr rfl h1]
        have h2 : ∑ r ∈ Finset.range (n + 1), dg r * ∑ j ∈ Finset.range (n - r + 1), (e' j : ℝ) * (e (n - r - j) : ℝ) =
            ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - r + 1), dg r * (e (n - r - j) : ℝ) * (e' j : ℝ) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [h2,
          Finset.sum_sigma' (Finset.range (n + 1)) (fun m => Finset.range (m + 1))
            (fun m r => dg r * (e (m - r) : ℝ) * (e' (n - m) : ℝ)),
          Finset.sum_sigma' (Finset.range (n + 1)) (fun r => Finset.range (n - r + 1))
            (fun r j => dg r * (e (n - r - j) : ℝ) * (e' j : ℝ))]
        refine Finset.sum_bij (fun p _ => ⟨p.2, n - p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
          have hm := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
          have hr := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2)
          exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          rcases Finset.mem_sigma.mp hp₁ with ⟨h1a, _⟩
          rcases Finset.mem_sigma.mp hp₂ with ⟨h2a, _⟩
          have hm1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1a)
          have hm2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2a)
          have hr : p₁.2 = p₂.2 := congrArg Sigma.fst heq
          have hsub : n - p₁.1 = n - p₂.1 := congrArg Sigma.snd heq
          exact Sigma.ext (by omega) (by simp [hr])
        · intro q hq
          rcases Finset.mem_sigma.mp hq with ⟨h1, h2⟩
          have hr := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
          have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2)
          refine ⟨⟨n - q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
            Finset.mem_range.mpr (by dsimp only; omega)⟩, ?_⟩
          exact Sigma.ext rfl (by simp; omega)
        · intro p hp
          rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
          have hm := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
          have hr := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2)
          have hidx : n - p.2 - (n - p.1) = p.1 - p.2 := by omega
          simp [hidx]
      rw [hstep, Finset.sum_eq_single n]
      · simp [he'0, he0]
      · intro r hr hrn
        have hr' : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hreR : ∑ j ∈ Finset.range (n - r + 1), (e' j : ℝ) * (e (n - r - j) : ℝ) = 0 := by
          have h0 := he'_rec (n - r)
          rw [if_neg (by omega : n - r ≠ 0)] at h0
          exact_mod_cast h0
        rw [hreR, mul_zero]
      · intro hn; exfalso; exact hn (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact smyth_core_contradiction dg cf e' hpg hpf c hc0 hc_gt hdg0 hcf0 he'0 k hk_pos (by omega) he'_zero hdg_conv

lemma nonrecip_iff_reverse_ne (P : Polynomial ℤ) (hP0 : P.eval 0 ≠ 0) :
    ((¬ ∀ k ≤ P.natDegree, P.coeff k = P.coeff (P.natDegree - k)) ↔ P.reverse ≠ P) ∧
    ((¬ ∀ k ≤ P.natDegree, P.coeff k = -P.coeff (P.natDegree - k)) ↔ P.reverse ≠ -P) := by
  have hdeg : P.reverse.natDegree = P.natDegree := reverse_natDegree_eq P hP0
  constructor
  · refine not_congr ⟨fun h => ?_, fun h k hk => ?_⟩
    · ext k
      by_cases hk : k ≤ P.natDegree
      · rw [reverse_coeff_eq P hk]; exact (h k hk).symm
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    · rw [← reverse_coeff_eq P hk, h]
  · refine not_congr ⟨fun h => ?_, fun h k hk => ?_⟩
    · ext k
      by_cases hk : k ≤ P.natDegree
      · rw [reverse_coeff_eq P hk, Polynomial.coeff_neg]; linarith [h k hk]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_neg,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), neg_zero]
    · have hk' := congrArg (fun q : Polynomial ℤ => q.coeff k) h
      rw [reverse_coeff_eq P hk, Polynomial.coeff_neg] at hk'
      linarith

lemma smyth_mahler :
    ∃ θ₀ : ℝ, 1 < θ₀ ∧ θ₀ ^ 3 - θ₀ - 1 = 0 ∧
      ∀ P : Polynomial ℤ, P ≠ 0 → P.eval 0 ≠ 0 →
        (¬ ∀ k ≤ P.natDegree, P.coeff k = P.coeff (P.natDegree - k)) →
        (¬ ∀ k ≤ P.natDegree, P.coeff k = -P.coeff (P.natDegree - k)) →
        θ₀ ≤ mahler P := by
  obtain ⟨θ₀, hθ1, hθeq⟩ := exists_plastic
  have hθ_lt2 : θ₀ < 2 := by
    by_contra hge
    push Not at hge
    have hsq : 4 ≤ θ₀ ^ 2 := by nlinarith
    have hcb : 8 ≤ θ₀ ^ 3 := by nlinarith
    nlinarith
  refine ⟨θ₀, hθ1, hθeq, ?_⟩
  have hstrong : ∀ d : ℕ, ∀ P : Polynomial ℤ, P.natDegree = d → P ≠ 0 → P.eval 0 ≠ 0 →
      P.reverse ≠ P → P.reverse ≠ -P → θ₀ ≤ mahler P := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro P hdeg hP hP0 hrev1 hrev2
      by_cases hm2 : 2 ≤ mahler P
      · linarith
      · push Not at hm2
        -- |P.leadingCoeff| = 1 and |P.coeff 0| = 1
        have hlc1 : |P.leadingCoeff| = 1 := by
          have hge : (1 : ℝ) ≤ ((P.map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod :=
            Multiset.one_le_prod fun x hx => by rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩; exact le_max_left 1 ‖z‖
          have hlt2 : ‖(P.leadingCoeff : ℂ)‖ < 2 := by unfold mahler at hm2; nlinarith
          rw [Complex.norm_intCast] at hlt2
          have hlt2Z : |P.leadingCoeff| < 2 := by exact_mod_cast hlt2
          have hge1Z : 1 ≤ |P.leadingCoeff| := Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hP)
          omega
        have hc01 : |P.coeff 0| = 1 := by
          have hmrev : mahler P.reverse < 2 := by rwa [mahler_reverse P hP hP0]
          have hrev_ne : P.reverse ≠ 0 := reverse_ne_zero P hP0
          have hge : (1 : ℝ) ≤ ((P.reverse.map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod :=
            Multiset.one_le_prod fun x hx => by rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩; exact le_max_left 1 ‖z‖
          have hlt2 : ‖(P.reverse.leadingCoeff : ℂ)‖ < 2 := by unfold mahler at hmrev; nlinarith
          rw [reverse_leadingCoeff P hP0, Complex.norm_intCast] at hlt2
          have hlt2Z : |P.coeff 0| < 2 := by exact_mod_cast hlt2
          have h0ne : P.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
          have hge1Z : 1 ≤ |P.coeff 0| := Int.one_le_abs h0ne
          omega
        -- Normalize P to be monic (replacing P by -P if P.leadingCoeff = -1)
        set P1 : Polynomial ℤ := if P.leadingCoeff = 1 then P else -P
        have hP1_mon : P1.Monic := by
          dsimp only [P1]
          rcases eq_or_eq_neg_of_abs_eq hlc1 with h | h <;> simp [Polynomial.Monic, h]
        have hP1_deg : P1.natDegree = d := by
          dsimp only [P1]; split_ifs <;> simp [hdeg]
        have hP1_c0 : |P1.coeff 0| = 1 := by
          dsimp only [P1]; split_ifs <;> simp [hc01]
        have hP1_mahler : mahler P1 = mahler P := by
          dsimp only [P1]; split_ifs <;> simp [mahler_neg]
        have hP1_rev1 : P1.reverse ≠ P1 := by
          dsimp only [P1]; split_ifs
          · exact hrev1
          · intro h; apply hrev1; rw [Polynomial.reverse_neg] at h; exact neg_inj.mp h
        have hP1_rev2 : P1.reverse ≠ -P1 := by
          dsimp only [P1]; split_ifs
          · exact hrev2
          · intro h; apply hrev2; rw [Polynomial.reverse_neg, neg_neg] at h; exact neg_eq_iff_eq_neg.mp h
        rw [← hP1_mahler]
        -- Check whether P1 has any root on the unit circle
        by_cases hunit : ∃ z ∈ (P1.map (Int.castRingHom ℂ)).roots, ‖z‖ = 1
        · rcases hunit with ⟨z, hz, hz_norm⟩
          have hz_root : Polynomial.aeval z P1 = 0 := by
            have hr := Polynomial.isRoot_of_mem_roots hz
            simpa [Polynomial.aeval_def, Polynomial.eval_map] using hr
          have hz_int : IsIntegral ℤ z := ⟨P1, hP1_mon, hz_root⟩
          set Q : Polynomial ℤ := minpoly ℤ z
          have hQ_mon : Q.Monic := minpoly.monic hz_int
          have hQ_dvd : Q ∣ P1 := minpoly.isIntegrallyClosed_dvd hz_int hz_root
          rcases hQ_dvd with ⟨R, hP1_eq⟩
          have hQ_ne : Q ≠ 0 := hQ_mon.ne_zero
          have hR_ne : R ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hP1_eq; exact hP1_mon.ne_zero hP1_eq
          have hQ_pos : 0 < Q.natDegree := minpoly.natDegree_pos hz_int
          have hP1_c0_ne : P1.coeff 0 ≠ 0 := by intro h0; rw [h0, abs_zero] at hP1_c0; norm_num at hP1_c0
          have hQR_c0 : Q.coeff 0 * R.coeff 0 = P1.coeff 0 := by
            rw [← Polynomial.mul_coeff_zero, ← hP1_eq]
          have hQ_c0_abs : |Q.coeff 0| = 1 := by
            have habs : |Q.coeff 0| * |R.coeff 0| = 1 := by rw [← abs_mul, hQR_c0, hP1_c0]
            have hQ0ne : Q.coeff 0 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hQR_c0; exact hP1_c0_ne hQR_c0.symm
            have hR0ne : R.coeff 0 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hQR_c0; exact hP1_c0_ne hQR_c0.symm
            have h1 : 1 ≤ |Q.coeff 0| := Int.one_le_abs hQ0ne
            have h2 : 1 ≤ |R.coeff 0| := Int.one_le_abs hR0ne
            nlinarith
          have hQ0_ne : Q.eval 0 ≠ 0 := by
            rw [← Polynomial.coeff_zero_eq_eval_zero]; intro h0; rw [h0, abs_zero] at hQ_c0_abs; norm_num at hQ_c0_abs
          have hR0_ne : R.eval 0 ≠ 0 := by
            rw [← Polynomial.coeff_zero_eq_eval_zero]; intro h0; rw [h0, mul_zero] at hQR_c0; exact hP1_c0_ne hQR_c0.symm
          -- Show Q is reciprocal: Q.reverse = Q ∨ Q.reverse = -Q
          have hQ_recip : Q.reverse = Q ∨ Q.reverse = -Q := by
            have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
            have hz_inv : z⁻¹ = starRingEnd ℂ z := by
              apply inv_eq_of_mul_eq_one_right
              rw [Complex.mul_conj', hz_norm]; norm_num
            have hQ_z0 : (Q.map (Int.castRingHom ℂ)).eval z = 0 := by
              have := minpoly.aeval ℤ z
              simpa [Q, Polynomial.aeval_def, Polynomial.eval_map] using this
            have hQ_conj0 : (Q.map (Int.castRingHom ℂ)).eval (starRingEnd ℂ z) = 0 := by
              have h1 := congrArg (starRingEnd ℂ) hQ_z0
              rw [map_zero] at h1
              have h2 : starRingEnd ℂ ((Q.map (Int.castRingHom ℂ)).eval z) =
                  (Q.map (Int.castRingHom ℂ)).eval (starRingEnd ℂ z) := by
                rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                simp [Polynomial.coeff_map, map_mul, map_pow]
              exact h2.symm.trans h1
            have hQrev_z0 : Polynomial.aeval z Q.reverse = 0 := by
              rw [Polynomial.aeval_def, ← Polynomial.eval_map]
              change (Q.reverse.map (Int.castRingHom ℂ)).eval z = 0
              rw [reverse_map_eq, eval_reverse_eq _ z hz_ne, hz_inv, hQ_conj0, mul_zero]
            have hdvd_rev : Q ∣ Q.reverse := minpoly.isIntegrallyClosed_dvd hz_int hQrev_z0
            rcases hdvd_rev with ⟨U, hU⟩
            have hU_ne : U ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hU; exact reverse_ne_zero Q hQ0_ne hU
            have hU_deg : U.natDegree = 0 := by
              have h1 := Polynomial.natDegree_mul hQ_ne hU_ne
              have h2 := reverse_natDegree_eq Q hQ0_ne
              rw [← hU, h2] at h1
              omega
            have hU_eq : U = Polynomial.C (U.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hU_deg
            have hU_lc : Q.reverse.leadingCoeff = U.coeff 0 := by
              conv_lhs => rw [hU, Polynomial.leadingCoeff_mul, hQ_mon.leadingCoeff, one_mul, hU_eq, Polynomial.leadingCoeff_C]
            rw [reverse_leadingCoeff Q hQ0_ne] at hU_lc
            rcases eq_or_eq_neg_of_abs_eq hQ_c0_abs with h1 | hm1
            · left; rw [hU, hU_eq, ← hU_lc, h1, Polynomial.C_1, mul_one]
            · right; rw [hU, hU_eq, ← hU_lc, hm1, Polynomial.C_neg, Polynomial.C_1, mul_neg, mul_one]
          -- R is non-reciprocal with strictly smaller degree
          have hR_deg_lt : R.natDegree < d := by
            have := Polynomial.natDegree_mul hQ_ne hR_ne
            rw [← hP1_eq, hP1_deg] at this
            omega
          have hP1_rev_mul : P1.reverse = Q.reverse * R.reverse := by
            rw [hP1_eq]
            exact Polynomial.reverse_mul (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
              (Polynomial.leadingCoeff_ne_zero.mpr hR_ne))
          have hR_rev1 : R.reverse ≠ R := by
            intro hR1
            rcases hQ_recip with hQ1 | hQ2
            · exact hP1_rev1 (by rw [hP1_rev_mul, hQ1, hR1, hP1_eq])
            · exact hP1_rev2 (by rw [hP1_rev_mul, hQ2, hR1, neg_mul, hP1_eq])
          have hR_rev2 : R.reverse ≠ -R := by
            intro hR2
            rcases hQ_recip with hQ1 | hQ2
            · exact hP1_rev2 (by rw [hP1_rev_mul, hQ1, hR2, mul_neg, hP1_eq])
            · exact hP1_rev1 (by rw [hP1_rev_mul, hQ2, hR2, neg_mul_neg, hP1_eq])
          have hR_lb : θ₀ ≤ mahler R := ih R.natDegree hR_deg_lt R rfl hR_ne hR0_ne hR_rev1 hR_rev2
          have hQ_ge1 : 1 ≤ mahler Q := mahler_ge_one Q hQ_ne
          rw [hP1_eq, mahler_mul Q R hQ_ne hR_ne]
          nlinarith [mahler_pos R hR_ne]
        · push Not at hunit
          exact smyth_monic_no_unit_roots P1 hP1_mon hP1_c0 hP1_rev1 hP1_rev2 hunit θ₀ hθ1 hθeq
  intro P hP hP0 h1 h2
  have ⟨hr1, hr2⟩ := nonrecip_iff_reverse_ne P hP0
  exact hstrong P.natDegree P rfl hP hP0 (hr1.mp h1) (hr2.mp h2)



end LehmerDobrowolski
