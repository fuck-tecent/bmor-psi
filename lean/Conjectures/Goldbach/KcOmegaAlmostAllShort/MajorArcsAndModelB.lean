import Mathlib
import Conjectures.Goldbach.KcOmegaAlmostAllShort.Defs
import Conjectures.Goldbach.KcOmegaAlmostAllShort.ShortMinorArcs
import Conjectures.Goldbach.KcOmegaAlmostAllShort.MajorArcsAndModelA

namespace KcAAS
namespace MAM

noncomputable section

open Finset Filter MeasureTheory
open scoped BigOperators Interval Classical


lemma expSum_add_one {c : ℤ → ℂ} {s : Finset ℤ} (hs : ∀ n, n ∉ s → c n = 0) (ϑ : ℝ) :
    expSum c (ϑ + 1) = expSum c ϑ := by
  rw [expSum_eq_sum hs, expSum_eq_sum hs]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_add, mul_one, show (n : ℝ) = ((n : ℤ) : ℝ) from rfl, eExp_add_int]


lemma fBlock_support {X' : ℝ} (hX' : 1 ≤ X') (n : ℤ)
    (hn : n ∉ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).image (fun k : ℕ => (k : ℤ))) : fBlock X' n = 0 := by
  unfold fBlock; split_ifs with h
  · exfalso; apply hn
    have hn0 : (0 : ℤ) ≤ n := by
      have hpos : (0 : ℝ) < (n : ℝ) := by linarith [h.1]
      exact_mod_cast hpos.le
    have hnc : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
    refine mem_image.mpr ⟨n.toNat, mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr (by linarith [h.1]),
      (Nat.le_floor_iff (by linarith)).mpr (by linarith [h.2])⟩, Int.toNat_of_nonneg hn0⟩
  · rfl


lemma gFun_support (w : Statistic) (X' y : ℝ) (N0 : ℕ) (n : ℤ)
    (hn : n ∉ Icc (2 : ℤ) (N0 : ℤ)) : gFun w X' y N0 n = 0 := by
  unfold gFun; split_ifs with h
  · exfalso; apply hn; rw [mem_Icc]; omega
  · rfl
  · rfl


lemma abs_evalStat_le_one (w : Statistic) (n : ℕ) : |evalStat w n| ≤ 1 := by
  unfold evalStat; split_ifs; exacts [w.hc_bound _, by simp, by simp]


lemma ell_bounds {X' : ℝ} (hX' : 2 * rexp 1 ≤ X') (t : ℝ) : 0 ≤ ell X' t ∧ ell X' t ≤ 1 := by
  unfold ell; split_ifs with h
  · have hlg : 1 ≤ lg t := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [h.1])
    exact ⟨div_nonneg zero_le_one (by linarith), div_le_one_of_le₀ hlg (by linarith)⟩
  · exact ⟨le_rfl, zero_le_one⟩


lemma norm_gFun_le_one {X' : ℝ} (hX' : 2 * rexp 1 ≤ X') (w : Statistic) (y : ℝ) (N0 : ℕ) (n : ℤ) :
    ‖gFun w X' y N0 n‖ ≤ 1 := by
  unfold gFun; split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have he := ell_bounds hX' ((N0 : ℝ) - (n.toNat : ℝ))
    rw [abs_of_nonneg he.1]
    exact (mul_le_mul (abs_evalStat_le_one w _) he.2 he.1 zero_le_one).trans (by norm_num)
  · simp
  · simp


lemma tsum_norm_sq_gFun_le {X' : ℝ} (hX' : 2 * rexp 1 ≤ X') (w : Statistic) (y : ℝ) (N0 : ℕ) :
    (∑' n : ℤ, ‖gFun w X' y N0 n‖ ^ 2) ≤ (N0 : ℝ) := by
  rw [tsum_eq_sum (s := Icc (2 : ℤ) (N0 : ℤ)) (fun n hn => by rw [gFun_support w X' y N0 n hn]; simp)]
  calc (∑ n ∈ Icc (2 : ℤ) (N0 : ℤ), ‖gFun w X' y N0 n‖ ^ 2)
      ≤ ∑ _n ∈ Icc (2 : ℤ) (N0 : ℤ), (1 : ℝ) := sum_le_sum fun n _ => by
        have h := norm_gFun_le_one hX' w y N0 n; nlinarith [norm_nonneg (gFun w X' y N0 n)]
    _ = ((Icc (2 : ℤ) (N0 : ℤ)).card : ℝ) := by simp
    _ ≤ (N0 : ℝ) := by rw [Int.card_Icc]; exact_mod_cast (show ((N0 : ℤ) + 1 - 2).toNat ≤ N0 by omega)


lemma norm_expSum_fBlock_le {X' : ℝ} (hX' : 100 ≤ X') (ϑ : ℝ) :
    ‖expSum (fBlock X') ϑ‖ ≤ 4 * X' := by
  rw [expSum_eq_sum (fBlock_support (by linarith))]
  calc ‖∑ n ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).image (fun k : ℕ => (k : ℤ)), fBlock X' n * eExp ((n : ℝ) * ϑ)‖
      ≤ ∑ n ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).image (fun k : ℕ => (k : ℤ)), ‖fBlock X' n * eExp ((n : ℝ) * ϑ)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊, Λ k := by
        rw [sum_image (g := fun k : ℕ => (k : ℤ)) (fun _ _ _ _ h => Nat.cast_inj.mp h)]
        refine sum_congr rfl fun k hk => ?_
        rw [norm_mul, norm_eExp, mul_one]; unfold fBlock
        have hI := mem_Ioc.mp hk
        have hcond : X' < (k : ℝ) ∧ (k : ℝ) ≤ 2 * X' :=
          ⟨(Nat.floor_lt (by linarith)).mp hI.1, (Nat.le_floor_iff (by linarith)).mp hI.2⟩
        simp only [Int.cast_natCast, hcond, and_self, ↓reduceIte, Int.toNat_natCast, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    _ ≤ ∑ k ∈ Icc 1 ⌊2 * X'⌋₊, Λ k := sum_le_sum_of_subset_of_nonneg
        (fun k hk => mem_Icc.mpr ⟨by have := (mem_Ioc.mp hk).1; omega, (mem_Ioc.mp hk).2⟩)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ 4 * X' := by linarith [psi_le_two_mul (show 100 ≤ 2 * X' by linarith)]


lemma maxPrimeFac_mul_prime {e q : ℕ} (he : 1 ≤ e) (hq : Nat.Prime q) (hle : maxPrimeFac e ≤ q) :
    maxPrimeFac (e * q) = q ∧ ePart (e * q) = e := by
  have heq0 : e * q ≠ 0 := mul_ne_zero (by omega) hq.ne_zero
  have hne : (e * q).primeFactors.Nonempty := ⟨q, Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q e, heq0⟩⟩
  have hmax : maxPrimeFac (e * q) = q := by
    unfold maxPrimeFac; simp only [hne, ↓reduceDIte]
    refine le_antisymm (max'_le _ _ _ fun p hp => ?_) (le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q e, heq0⟩))
    rw [Nat.primeFactors_mul (by omega) hq.ne_zero, hq.primeFactors, union_singleton, mem_insert] at hp
    rcases hp with rfl | hpe
    · exact le_rfl
    · have hne_e : e.primeFactors.Nonempty := ⟨p, hpe⟩
      have h1 : p ≤ maxPrimeFac e := by unfold maxPrimeFac; simp only [hne_e, ↓reduceDIte]; exact le_max' _ _ hpe
      exact h1.trans hle
  exact ⟨hmax, by unfold ePart; rw [hmax, Nat.mul_div_cancel e hq.pos]⟩


lemma eq_ePart_mul_maxPrimeFac {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ ePart n ∧ Nat.Prime (maxPrimeFac n) ∧ maxPrimeFac (ePart n) ≤ maxPrimeFac n ∧
    ePart n * maxPrimeFac n = n := by
  obtain ⟨p0, hp0, hd0⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hne : n.primeFactors.Nonempty := ⟨p0, Nat.mem_primeFactors.mpr ⟨hp0, hd0, by omega⟩⟩
  have hmax_eq : maxPrimeFac n = n.primeFactors.max' hne := by unfold maxPrimeFac; simp [hne]
  have hqmem : maxPrimeFac n ∈ n.primeFactors := hmax_eq ▸ max'_mem _ hne
  have hqpr : Nat.Prime (maxPrimeFac n) := Nat.prime_of_mem_primeFactors hqmem
  have hqdvd : maxPrimeFac n ∣ n := Nat.dvd_of_mem_primeFactors hqmem
  have hmul : ePart n * maxPrimeFac n = n := Nat.div_mul_cancel hqdvd
  have he1 : 1 ≤ ePart n := Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) hqpr.pos
  have hle : maxPrimeFac (ePart n) ≤ maxPrimeFac n := by
    rw [hmax_eq]; unfold maxPrimeFac; split_ifs with he_ne
    · refine max'_le _ _ _ fun p hp => ?_
      have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.div_dvd_of_dvd hqdvd), by omega⟩
      exact le_max' _ _ hpn
    · rw [← hmax_eq]; exact hqpr.one_lt.le
  exact ⟨he1, hqpr, hle, hmul⟩


lemma major_arcs_integral_eq {X' U V : ℝ}
    (hQ1 : 1 ≤ (lg X') ^ U) (hδ0 : 0 < (lg X') ^ V / X')
    (hdisj : 2 * ((lg X') ^ V / X') < 1 / ((lg X') ^ U) ^ 2)
    (F : ℝ → ℂ) (hFcont : Continuous F) (hFper : ∀ ϑ : ℝ, F (ϑ + 1) = F ϑ) :
    (∫ ϑ in Mset X' U V ∩ Set.Ico 0 1, F ϑ) =
      ∑ d ∈ Icc 1 ⌊(lg X') ^ U⌋₊, ∑ a ∈ (range d).filter (fun a => Nat.Coprime a d),
        ∫ β in (-((lg X') ^ V / X'))..((lg X') ^ V / X'), F ((a : ℝ) / (d : ℝ) + β) := by
  set Q := (lg X') ^ U; set δ := (lg X') ^ V / X'
  have hδhalf : δ < 1 / (2 * Q) := by
    have h1 : 1 / Q ^ 2 ≤ 1 / Q := div_le_div_of_nonneg_left zero_le_one (by linarith) (by nlinarith)
    have h2 : 1 / (2 * Q) = (1 / Q) / 2 := by ring
    linarith
  have hδQ : δ < 1 / Q := by
    have h1 : 1 / (2 * Q) ≤ 1 / Q := div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
    linarith
  have hδ1 : δ < 1 := by
    have h1 : 1 / Q ≤ 1 := div_le_one_of_le₀ hQ1 (by linarith)
    linarith
  let J : Finset (Σ d : ℕ, ℕ) := (Icc 1 ⌊Q⌋₊).sigma fun d => (range d).filter (fun a => Nat.Coprime a d)
  let arc : (Σ d : ℕ, ℕ) → Set ℝ := fun p =>
    if p.1 = 1 then Set.Icc 0 δ ∪ Set.Ico (1 - δ) 1
    else Set.Icc ((p.2 : ℝ) / (p.1 : ℝ) - δ) ((p.2 : ℝ) / (p.1 : ℝ) + δ)
  have hfrac_sep : ∀ (a1 a2 : ℤ) (d1 d2 : ℕ), 1 ≤ d1 → (d1 : ℝ) ≤ Q → 1 ≤ d2 → (d2 : ℝ) ≤ Q →
      (a1 : ℝ) / (d1 : ℝ) ≠ (a2 : ℝ) / (d2 : ℝ) → 2 * δ < |(a1 : ℝ) / (d1 : ℝ) - (a2 : ℝ) / (d2 : ℝ)| := by
    intro a1 a2 d1 d2 hd1 hQ1' hd2 hQ2' hne
    have hnum0 : a1 * (d2 : ℤ) - a2 * (d1 : ℤ) ≠ 0 := fun h => hne (by
      have hR : (a1 : ℝ) * (d2 : ℝ) = (a2 : ℝ) * (d1 : ℝ) := by exact_mod_cast (sub_eq_zero.mp h)
      exact (div_eq_div_iff (by positivity) (by positivity)).mpr hR)
    have habs1 : (1 : ℝ) ≤ |(a1 : ℝ) * (d2 : ℝ) - (a2 : ℝ) * (d1 : ℝ)| := by
      have h1 : 1 ≤ (a1 * (d2 : ℤ) - a2 * (d1 : ℤ)).natAbs := Int.natAbs_pos.mpr hnum0
      have hcast : ((a1 * (d2 : ℤ) - a2 * (d1 : ℤ)).natAbs : ℝ) = |(a1 : ℝ) * (d2 : ℝ) - (a2 : ℝ) * (d1 : ℝ)| := by
        rw [Nat.cast_natAbs]; push_cast; rfl
      rw [← hcast]; exact_mod_cast h1
    have hd1pos : (0 : ℝ) < (d1 : ℝ) := by positivity
    have hd2pos : (0 : ℝ) < (d2 : ℝ) := by positivity
    have heq : |(a1 : ℝ) / (d1 : ℝ) - (a2 : ℝ) / (d2 : ℝ)| =
        |(a1 : ℝ) * (d2 : ℝ) - (a2 : ℝ) * (d1 : ℝ)| / ((d1 : ℝ) * (d2 : ℝ)) := by
      rw [div_sub_div _ _ hd1pos.ne' hd2pos.ne', abs_div, abs_of_pos (mul_pos hd1pos hd2pos), mul_comm (d1 : ℝ) (a2 : ℝ)]
    rw [heq]
    have hle : 1 / Q ^ 2 ≤ 1 / ((d1 : ℝ) * (d2 : ℝ)) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    have hle2 : 1 / ((d1 : ℝ) * (d2 : ℝ)) ≤ |(a1 : ℝ) * (d2 : ℝ) - (a2 : ℝ) * (d1 : ℝ)| / ((d1 : ℝ) * (d2 : ℝ)) :=
      div_le_div_of_nonneg_right habs1 (by positivity)
    linarith
  have hcov : Mset X' U V ∩ Set.Ico 0 1 = ⋃ p ∈ J, arc p := by
    ext ϑ; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_iUnion, Mset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨a, d, hd1, hdQ, hcop, hdist⟩, hϑ0, hϑ1⟩
      change (d : ℝ) ≤ Q at hdQ; change |ϑ - (a : ℝ) / (d : ℝ)| ≤ δ at hdist
      have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
      have ha_lo : 0 ≤ a := by
        by_contra hlt; push Not at hlt
        have ha1 : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
        have h1 : (a : ℝ) / (d : ℝ) ≤ -1 / Q := by
          have : (a : ℝ) / (d : ℝ) ≤ (-1 : ℝ) / (d : ℝ) := div_le_div_of_nonneg_right ha1 hdpos.le
          have : (-1 : ℝ) / (d : ℝ) ≤ (-1 : ℝ) / Q := by
            rw [neg_div, neg_div, neg_le_neg_iff]; exact div_le_div_of_nonneg_left zero_le_one hdpos hdQ
          linarith
        have hneg : -1 / Q = -(1 / Q) := by ring
        linarith [(abs_le.mp hdist).2]
      have ha_hi : a ≤ (d : ℤ) := by
        by_contra hlt; push Not at hlt
        have ha1 : (d : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (show (d : ℤ) + 1 ≤ a by omega)
        have h1 : 1 + 1 / Q ≤ (a : ℝ) / (d : ℝ) := by
          have : ((d : ℝ) + 1) / (d : ℝ) = 1 + 1 / (d : ℝ) := by field_simp [hdpos.ne']
          have : 1 / Q ≤ 1 / (d : ℝ) := div_le_div_of_nonneg_left zero_le_one hdpos hdQ
          have : ((d : ℝ) + 1) / (d : ℝ) ≤ (a : ℝ) / (d : ℝ) := div_le_div_of_nonneg_right ha1 hdpos.le
          linarith
        linarith [(abs_le.mp hdist).1]
      by_cases ha0 : a = 0
      · subst ha0; simp only [Int.natAbs_zero, Nat.coprime_zero_left] at hcop; subst hcop
        refine ⟨⟨1, 0⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.le_floor hQ1⟩, by simp⟩, ?_⟩
        dsimp only [arc]; rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
        exact Or.inl ⟨hϑ0, by simp at hdist; linarith [(abs_le.mp hdist).2]⟩
      · by_cases had : a = (d : ℤ)
        · subst had; simp only [Int.natAbs_natCast, Nat.coprime_self] at hcop; subst hcop
          refine ⟨⟨1, 0⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.le_floor hQ1⟩, by simp⟩, ?_⟩
          dsimp only [arc]; rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
          exact Or.inr ⟨by simp at hdist; linarith [(abs_le.mp hdist).1], hϑ1⟩
        · have hd2 : 2 ≤ d := by omega
          have hatn : a.toNat = a.natAbs := by omega
          refine ⟨⟨d, a.toNat⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd1, Nat.le_floor hdQ⟩,
            mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega), by dsimp; rw [hatn]; exact hcop⟩⟩, ?_⟩
          dsimp only [arc]; rw [ite_eq_right_iff.mpr (fun h => by omega)]
          have hac : (a.toNat : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha_lo
          rw [hac]; exact ⟨by linarith [(abs_le.mp hdist).1], by linarith [(abs_le.mp hdist).2]⟩
    · rintro ⟨⟨d, a⟩, hpJ, hϑ⟩
      rcases mem_sigma.mp hpJ with ⟨hdI, haF⟩
      dsimp only at hdI haF
      have hd1 := (mem_Icc.mp hdI).1; have hdQ : (d : ℝ) ≤ Q := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hdI).2
      have haR := (mem_filter.mp haF).1; have hcop := (mem_filter.mp haF).2
      dsimp only [arc] at hϑ; split_ifs at hϑ with hd1eq
      · subst hd1eq; rcases hϑ with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · exact ⟨⟨0, 1, le_rfl, hQ1, by simp, by simp [abs_le]; constructor <;> linarith⟩, h0, by linarith⟩
        · exact ⟨⟨1, 1, le_rfl, hQ1, by simp, by simp [abs_le]; constructor <;> linarith⟩, by linarith, h1⟩
      · have ha1 : 1 ≤ a := by
          by_contra h0
          have ha0 : a = 0 := by omega
          subst ha0; simp at hcop; exact hd1eq hcop
        have had : a + 1 ≤ d := by rw [mem_range] at haR; omega
        have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
        have hlo0 : 0 ≤ (a : ℝ) / (d : ℝ) - δ := by
          have h1 : 1 / Q ≤ (a : ℝ) / (d : ℝ) :=
            (div_le_div_of_nonneg_left zero_le_one hdpos hdQ).trans (div_le_div_of_nonneg_right (by exact_mod_cast ha1) hdpos.le)
          linarith
        have hhi1 : (a : ℝ) / (d : ℝ) + δ < 1 := by
          have h2 : (a : ℝ) ≤ (d : ℝ) - 1 := by exact_mod_cast (show a ≤ d - 1 by omega)
          have h3 : (a : ℝ) / (d : ℝ) ≤ 1 - 1 / (d : ℝ) := by
            have h3eq : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) := by field_simp [hdpos.ne']
            rw [h3eq]; exact div_le_div_of_nonneg_right h2 hdpos.le
          have h4 : 1 / Q ≤ 1 / (d : ℝ) := div_le_div_of_nonneg_left zero_le_one hdpos hdQ
          linarith
        exact ⟨⟨(a : ℤ), d, hd1, hdQ, by simpa using hcop, abs_le.mpr ⟨by push_cast; linarith [hϑ.1], by push_cast; linarith [hϑ.2]⟩⟩,
          by linarith [hϑ.1], by linarith [hϑ.2]⟩
  have hpair : (J : Set (Σ d : ℕ, ℕ)).PairwiseDisjoint arc := by
    intro ⟨d1, a1⟩ h1 ⟨d2, a2⟩ h2 hne
    rcases mem_sigma.mp h1 with ⟨hd1I, ha1F⟩; rcases mem_sigma.mp h2 with ⟨hd2I, ha2F⟩
    dsimp only at hd1I ha1F hd2I ha2F
    have hd1 := (mem_Icc.mp hd1I).1; have hd1Q : (d1 : ℝ) ≤ Q := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hd1I).2
    have hd2 := (mem_Icc.mp hd2I).1; have hd2Q : (d2 : ℝ) ≤ Q := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hd2I).2
    have hc1 := (mem_filter.mp ha1F).2; have hc2 := (mem_filter.mp ha2F).2
    have hlt1 := mem_range.mp (mem_filter.mp ha1F).1; have hlt2 := mem_range.mp (mem_filter.mp ha2F).1
    refine Set.disjoint_left.mpr fun ϑ hϑ1 hϑ2 => ?_
    have hfrac_ne : (a1 : ℝ) / (d1 : ℝ) ≠ (a2 : ℝ) / (d2 : ℝ) := fun heq => hne (by
      have hmul : a1 * d2 = a2 * d1 := by
        exact_mod_cast (div_eq_div_iff (by positivity : (d1 : ℝ) ≠ 0) (by positivity : (d2 : ℝ) ≠ 0)).mp heq
      have hdd1 : d1 ∣ d2 := hc1.symm.dvd_of_dvd_mul_left ⟨a2, by linarith⟩
      have hdd2 : d2 ∣ d1 := hc2.symm.dvd_of_dvd_mul_left ⟨a1, by linarith⟩
      have hd_eq : d1 = d2 := Nat.dvd_antisymm hdd1 hdd2
      subst hd_eq
      have ha_eq : a1 = a2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < d1) hmul
      subst ha_eq; rfl)
    dsimp only [arc] at hϑ1 hϑ2
    split_ifs at hϑ1 hϑ2 with he1 he2 he2
    · subst he1; subst he2
      have ha1z : a1 = 0 := by omega
      have ha2z : a2 = 0 := by omega
      subst ha1z; subst ha2z; exact hne rfl
    · subst he1
      have ha2_pos : 1 ≤ a2 := by
        by_contra h0
        have ha0 : a2 = 0 := by omega
        subst ha0; simp at hc2; exact he2 hc2
      have hd2pos : (0 : ℝ) < (d2 : ℝ) := by positivity
      have ha2posR : (0 : ℝ) < (a2 : ℝ) / (d2 : ℝ) := div_pos (by exact_mod_cast ha2_pos) hd2pos
      rcases hϑ1 with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
      · have hsep := hfrac_sep 0 (a2 : ℤ) 1 d2 le_rfl hQ1 hd2 hd2Q (by push_cast; simp; exact ha2posR.ne)
        simp only [Int.cast_zero, Nat.cast_one, div_one, zero_sub, abs_neg, Int.cast_natCast] at hsep
        rw [abs_of_pos ha2posR] at hsep; linarith [hϑ2.1]
      · have hlt_one : (a2 : ℝ) / (d2 : ℝ) < 1 := (div_lt_one hd2pos).mpr (by exact_mod_cast hlt2)
        have hsep := hfrac_sep 1 (a2 : ℤ) 1 d2 le_rfl hQ1 hd2 hd2Q (by push_cast; simp; exact hlt_one.ne')
        simp only [Int.cast_one, Nat.cast_one, div_one, Int.cast_natCast] at hsep
        rw [abs_of_pos (by linarith)] at hsep; linarith [hϑ2.2]
    · subst he2
      have ha1_pos : 1 ≤ a1 := by
        by_contra h0
        have ha0 : a1 = 0 := by omega
        subst ha0; simp at hc1; exact he1 hc1
      have hd1pos : (0 : ℝ) < (d1 : ℝ) := by positivity
      have ha1posR : (0 : ℝ) < (a1 : ℝ) / (d1 : ℝ) := div_pos (by exact_mod_cast ha1_pos) hd1pos
      rcases hϑ2 with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
      · have hsep := hfrac_sep 0 (a1 : ℤ) 1 d1 le_rfl hQ1 hd1 hd1Q (by push_cast; simp; exact ha1posR.ne)
        simp only [Int.cast_zero, Nat.cast_one, div_one, zero_sub, abs_neg, Int.cast_natCast] at hsep
        rw [abs_of_pos ha1posR] at hsep; linarith [hϑ1.1]
      · have hlt_one : (a1 : ℝ) / (d1 : ℝ) < 1 := (div_lt_one hd1pos).mpr (by exact_mod_cast hlt1)
        have hsep := hfrac_sep 1 (a1 : ℤ) 1 d1 le_rfl hQ1 hd1 hd1Q (by push_cast; simp; exact hlt_one.ne')
        simp only [Int.cast_one, Nat.cast_one, div_one, Int.cast_natCast] at hsep
        rw [abs_of_pos (by linarith)] at hsep; linarith [hϑ1.2]
    · have hsep := hfrac_sep (a1 : ℤ) (a2 : ℤ) d1 d2 hd1 hd1Q hd2 hd2Q (by push_cast; exact hfrac_ne)
      have : |(a1 : ℝ) / (d1 : ℝ) - (a2 : ℝ) / (d2 : ℝ)| ≤ 2 * δ := by
        rw [abs_le]; constructor <;> linarith [hϑ1.1, hϑ1.2, hϑ2.1, hϑ2.2]
      push_cast at hsep; linarith
  have hmeas : ∀ p ∈ J, MeasurableSet (arc p) := fun p _ => by
    dsimp only [arc]; split_ifs; exacts [measurableSet_Icc.union measurableSet_Ico, measurableSet_Icc]
  have hint : ∀ p ∈ J, IntegrableOn F (arc p) := fun p _ => by
    dsimp only [arc]; split_ifs
    · exact hFcont.continuousOn.integrableOn_Icc.union (hFcont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
    · exact hFcont.continuousOn.integrableOn_Icc
  rw [hcov, integral_biUnion_finset J hmeas hpair hint, sum_sigma]
  refine sum_congr rfl fun d hd => sum_congr rfl fun a ha => ?_
  dsimp only [arc]; split_ifs with hd1
  · subst hd1
    have ha0 : a = 0 := by have := mem_range.mp (mem_filter.mp ha).1; omega
    subst ha0
    have h2δ1 : 2 * δ < 1 := hdisj.trans_le (div_le_one_of_le₀ (by nlinarith) (by positivity))
    have hdisj01 : Disjoint (Set.Icc (0 : ℝ) δ) (Set.Ico (1 - δ) 1) :=
      Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
    rw [setIntegral_union hdisj01 measurableSet_Ico hFcont.continuousOn.integrableOn_Icc
      (hFcont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)]
    have hshift : (∫ ϑ in Set.Ico (1 - δ) 1, F ϑ) = ∫ ϑ in Set.Ico (-δ) 0, F ϑ := by
      rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ico,
        ← integral_add_right_eq_self _ (1 : ℝ)]
      congr 1; ext x; by_cases hx : x ∈ Set.Ico (-δ) 0
      · have hx1 : x + 1 ∈ Set.Ico (1 - δ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx, hFper x]
      · have hx1 : x + 1 ∉ Set.Ico (1 - δ) 1 := fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx]
    rw [hshift, integral_Ico_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -δ ≤ 0),
      ← intervalIntegral.integral_of_le hδ0.le, add_comm,
      intervalIntegral.integral_add_adjacent_intervals (hFcont.intervalIntegrable _ _) (hFcont.intervalIntegrable _ _)]
    simp
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), sub_eq_add_neg]
    exact (intervalIntegral.integral_comp_add_left F ((a : ℝ) / (d : ℝ)) (a := -δ) (b := δ)).symm


lemma Sf_major_arc_approx
    (C_ap : ℝ) (hCap : 0 < C_ap)
    (hgrh : ∀ q a M : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ M →
      |(∑ k ∈ (range (M + 1)).filter (fun k => k % q = a % q), Λ k) - (M : ℝ) / (φ q : ℝ)| ≤
        C_ap * Real.sqrt (M : ℝ) * (lg (2 * (q : ℝ) * (M : ℝ))) ^ 2)
    {X' : ℝ} (hX' : 4 ≤ X') {d : ℕ} (hd : 1 ≤ d) (a : ℤ) (hcop : Nat.Coprime a.natAbs d) (β : ℝ) :
    ‖expSum (fBlock X') ((a : ℝ) / (d : ℝ) + β) - ((μ d : ℂ) / (φ d : ℂ)) * TInt X' β‖ ≤
      (d : ℝ) * (2 * lg (2 * X') + 1) * lg (2 * X') +
      (d : ℝ) * (2 + 2 * Real.pi * |β| * X') * (C_ap * Real.sqrt (2 * X') * (lg (4 * (d : ℝ) * X')) ^ 2 + 1) := by
  rw [expSum_eq_sum (fBlock_support (by linarith)), sum_image (g := fun k : ℕ => (k : ℤ)) (fun _ _ _ _ h => Nat.cast_inj.mp h)]
  have hsum_eq : (∑ k ∈ Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊, fBlock X' (k : ℤ) * eExp (((k : ℤ) : ℝ) * ((a : ℝ) / (d : ℝ) + β))) =
      ∑ k ∈ Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊, (Λ k : ℂ) * eExp ((k : ℝ) * ((a : ℝ) / (d : ℝ) + β)) :=
    sum_congr rfl fun k hk => by
      unfold fBlock; have hI := mem_Ioc.mp hk
      have hc : X' < (k : ℝ) ∧ (k : ℝ) ≤ 2 * X' :=
        ⟨(Nat.floor_lt (by linarith)).mp hI.1, (Nat.le_floor_iff (by linarith)).mp hI.2⟩
      simp only [Int.cast_natCast, hc, and_self, ↓reduceIte, Int.toNat_natCast]
  rw [hsum_eq, ← sum_filter_add_sum_filter_not (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊) (fun k => Nat.Coprime k d)]
  have hnoncop : ‖∑ k ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => ¬ Nat.Coprime k d),
      (Λ k : ℂ) * eExp ((k : ℝ) * ((a : ℝ) / (d : ℝ) + β))‖ ≤
      (d : ℝ) * (2 * lg (2 * X') + 1) * lg (2 * X') := by
    let P := d.primeFactors; let M := ⌊2 * lg (2 * X')⌋₊ + 1
    have hsub : (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => ¬ Nat.Coprime k d ∧ Λ k ≠ 0) ⊆
        (P ×ˢ Icc 1 M).image (fun pm => pm.1 ^ pm.2) := fun k hk => by
      rw [mem_filter, mem_Ioc] at hk
      have hpp : IsPrimePow k := by by_contra h; exact hk.2.2 (by simp [Λ, ArithmeticFunction.vonMangoldt_apply, h])
      rcases (isPrimePow_nat_iff k).mp hpp with ⟨p, m, hp, hmpos, rfl⟩
      have hpdvd : p ∣ d := by
        by_contra hnd; exact hk.2.1 ((hp.coprime_iff_not_dvd.mpr hnd).pow_left m)
      have hkv : (2 : ℝ) ^ m ≤ 2 * X' :=
        (pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp.two_le) m).trans
          (by rw [← Nat.cast_pow]; exact (Nat.le_floor_iff (by linarith)).mp hk.1.2)
      have hlg : (m : ℝ) * lg 2 ≤ lg (2 * X') := by rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hkv
      have hl2 : (1 : ℝ) / 2 < lg 2 := by
        rw [div_lt_iff₀ (by norm_num), mul_comm, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2),
          Real.lt_log_iff_exp_lt (by positivity), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; linarith [Real.exp_one_lt_d9]
      have hmM : m ≤ M := by
        have := Nat.le_floor (show (m : ℝ) ≤ 2 * lg (2 * X') by nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]); omega
      exact mem_image.mpr ⟨(p, m), mem_product.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩, mem_Icc.mpr ⟨hmpos, hmM⟩⟩, rfl⟩
    have hcard : (((Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => ¬ Nat.Coprime k d ∧ Λ k ≠ 0)).card : ℝ) ≤
        (d : ℝ) * (2 * lg (2 * X') + 1) := by
      have hc : ((Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => ¬ Nat.Coprime k d ∧ Λ k ≠ 0)).card ≤ P.card * (Icc 1 M).card :=
        (card_le_card hsub).trans (card_image_le.trans_eq (card_product _ _))
      have hPc : (P.card : ℝ) ≤ (d : ℝ) := by
        have : P.card ≤ d := (card_le_card fun p hp => mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le,
          Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)⟩).trans_eq (by rw [Nat.card_Icc]; omega)
        exact_mod_cast this
      have hMc : ((Icc 1 M).card : ℝ) ≤ 2 * lg (2 * X') + 1 := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]; dsimp only [M]; push_cast
        linarith [Nat.floor_le (show 0 ≤ 2 * lg (2 * X') by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X' by linarith); positivity)]
      exact (by exact_mod_cast hc : _ ≤ (P.card : ℝ) * ((Icc 1 M).card : ℝ)).trans (mul_le_mul hPc hMc (by positivity) (by positivity))
    calc ‖∑ k ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => ¬ Nat.Coprime k d),
          (Λ k : ℂ) * eExp ((k : ℝ) * ((a : ℝ) / (d : ℝ) + β))‖
        = ‖∑ k ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => ¬ Nat.Coprime k d ∧ Λ k ≠ 0),
          (Λ k : ℂ) * eExp ((k : ℝ) * ((a : ℝ) / (d : ℝ) + β))‖ := by
          congr 1
          exact (sum_subset (fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).1, (mem_filter.mp hk).2.1⟩)
            (fun k hk hnot => by
              have h0 : Λ k = 0 := by
                by_contra hne; exact hnot (mem_filter.mpr ⟨(mem_filter.mp hk).1, (mem_filter.mp hk).2, hne⟩)
              simp [h0])).symm
      _ ≤ ∑ _k ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => ¬ Nat.Coprime k d ∧ Λ k ≠ 0), lg (2 * X') :=
          (norm_sum_le _ _).trans (sum_le_sum fun k hk => by
            rw [norm_mul, norm_eExp, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hk_le : (k : ℝ) ≤ 2 * X' := (Nat.le_floor_iff (by linarith)).mp (mem_Ioc.mp (mem_filter.mp hk).1).2
            have hk_pos : (0 : ℝ) < (k : ℝ) := by
              have h1 := (mem_Ioc.mp (mem_filter.mp hk).1).1; exact_mod_cast (show 0 < k by omega)
            exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hk_pos hk_le))
      _ = (((Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => ¬ Nat.Coprime k d ∧ Λ k ≠ 0)).card : ℝ) * lg (2 * X') := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.log_nonneg (by linarith))
  have hcop_part : (∑ k ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => Nat.Coprime k d),
      (Λ k : ℂ) * eExp ((k : ℝ) * ((a : ℝ) / (d : ℝ) + β))) =
      ∑ r ∈ (range d).filter (fun r => Nat.Coprime r d), eExp ((a : ℝ) * (r : ℝ) / (d : ℝ)) *
        ∑ k ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => k % d = r % d), eExp (β * (k : ℝ)) * (Λ k : ℂ) := by
    rw [← sum_fiberwise_of_maps_to (g := fun k => k % d) (t := (range d).filter (fun r => Nat.Coprime r d))
      (fun k hk => mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt k (by omega)), by
        have hc := (mem_filter.mp hk).2
        rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]; exact hc⟩)]
    · refine sum_congr rfl fun r hr => ?_
      rw [mul_sum, filter_filter]
      have hfeq : (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => Nat.Coprime k d ∧ k % d = r) =
          (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => k % d = r % d) := by
        ext k; simp only [mem_filter]
        have hrlt : r < d := mem_range.mp (mem_filter.mp hr).1
        have hrc : Nat.Coprime r d := (mem_filter.mp hr).2
        rw [Nat.mod_eq_of_lt hrlt]
        exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, by
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h3]; exact hrc, h3⟩⟩
      rw [hfeq]; refine sum_congr rfl fun k hk => ?_
      have hkm : k % d = r := by rw [← Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr).1)]; exact (mem_filter.mp hk).2
      have harg : (k : ℝ) * ((a : ℝ) / (d : ℝ) + β) =
          ((a : ℝ) * (r : ℝ) / (d : ℝ) + β * (k : ℝ)) + ((a * ((k / d : ℕ) : ℤ) : ℤ) : ℝ) := by
        have hdiv : (k : ℝ) = (d : ℝ) * ((k / d : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast (by rw [← hkm]; exact (Nat.div_add_mod k d).symm)
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        rw [hdiv, Int.cast_mul, Int.cast_natCast]; field_simp [hd0]; ring
      rw [harg, eExp_add_int, eExp_add]; ring
  have hmain_eq : ((μ d : ℂ) / (φ d : ℂ)) * TInt X' β =
      ∑ r ∈ (range d).filter (fun r => Nat.Coprime r d), eExp ((a : ℝ) * (r : ℝ) / (d : ℝ)) *
        (((1 / (φ d : ℝ) : ℝ) : ℂ) * TInt X' β) := by
    rw [← sum_mul, ramanujanSum_coprime_mul hd a hcop]; push_cast; ring
  have hcop_err : ‖(∑ k ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => Nat.Coprime k d),
      (Λ k : ℂ) * eExp ((k : ℝ) * ((a : ℝ) / (d : ℝ) + β))) - ((μ d : ℂ) / (φ d : ℂ)) * TInt X' β‖ ≤
      (d : ℝ) * (2 + 2 * Real.pi * |β| * X') * (C_ap * Real.sqrt (2 * X') * (lg (4 * (d : ℝ) * X')) ^ 2 + 1) := by
    rw [hcop_part, hmain_eq, ← sum_sub_distrib]
    calc ‖∑ r ∈ (range d).filter (fun r => Nat.Coprime r d),
          (eExp ((a : ℝ) * (r : ℝ) / (d : ℝ)) * ∑ k ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => k % d = r % d), eExp (β * (k : ℝ)) * (Λ k : ℂ) -
            eExp ((a : ℝ) * (r : ℝ) / (d : ℝ)) * (((1 / (φ d : ℝ) : ℝ) : ℂ) * TInt X' β))‖
        ≤ ∑ r ∈ (range d).filter (fun r => Nat.Coprime r d),
          (2 + 2 * Real.pi * |β| * X') * (C_ap * Real.sqrt (2 * X') * (lg (4 * (d : ℝ) * X')) ^ 2 + 1) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
          rw [← mul_sub, norm_mul, norm_eExp, one_mul]
          have h1 := abel_ap_vonMangoldt_approx C_ap hCap hgrh d r hd (mem_filter.mp hr).2 X' (2 * X')
            (by linarith) (by linarith) (fun t => eExp (β * t)) (fun t => (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)) * eExp (β * t))
            (fun t _ => eExp_hasDerivAt β t) (by unfold eExp; fun_prop : Continuous fun t : ℝ => _).continuousOn
            1 (2 * Real.pi * |β| * X') (fun t _ => by rw [norm_eExp]) (by
              have hc : ∀ t : ℝ, ‖(2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)) * eExp (β * t)‖ = 2 * Real.pi * |β| := fun t => by
                rw [norm_mul, norm_eExp, mul_one, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
                  Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; ring
              simp_rw [hc]; rw [intervalIntegral.integral_const, smul_eq_mul]; linarith)
          simpa [TInt, mul_assoc, show 2 * (d : ℝ) * (2 * X') = 4 * (d : ℝ) * X' by ring] using h1
      _ ≤ (d : ℝ) * ((2 + 2 * Real.pi * |β| * X') * (C_ap * Real.sqrt (2 * X') * (lg (4 * (d : ℝ) * X')) ^ 2 + 1)) := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : ((range d).filter (fun r => Nat.Coprime r d)).card ≤ d := (card_filter_le _ _).trans_eq (card_range d)
          exact_mod_cast this
      _ = _ := by ring
  have hrearr : (∑ k ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => Nat.Coprime k d),
      (Λ k : ℂ) * eExp ((k : ℝ) * ((a : ℝ) / (d : ℝ) + β))) +
      (∑ k ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => ¬ Nat.Coprime k d),
      (Λ k : ℂ) * eExp ((k : ℝ) * ((a : ℝ) / (d : ℝ) + β))) - ((μ d : ℂ) / (φ d : ℂ)) * TInt X' β =
      (∑ k ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => ¬ Nat.Coprime k d),
      (Λ k : ℂ) * eExp ((k : ℝ) * ((a : ℝ) / (d : ℝ) + β))) +
      ((∑ k ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => Nat.Coprime k d),
      (Λ k : ℂ) * eExp ((k : ℝ) * ((a : ℝ) / (d : ℝ) + β))) - ((μ d : ℂ) / (φ d : ℂ)) * TInt X' β) := by abel
  rw [hrearr]; exact (norm_add_le _ _).trans (add_le_add hnoncop hcop_err)


lemma prime_inv_log_ap_approx
    (C_ap : ℝ) (hCap : 0 < C_ap)
    (hgrh : ∀ q a M : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ M →
      |(∑ k ∈ (range (M + 1)).filter (fun k => k % q = a % q), Λ k) - (M : ℝ) / (φ q : ℝ)| ≤
        C_ap * Real.sqrt (M : ℝ) * (lg (2 * (q : ℝ) * (M : ℝ))) ^ 2)
    {N0 e d r : ℕ} (he : 1 ≤ e) (hd : 1 ≤ d) (hcop : Nat.Coprime r d)
    {lo hi B : ℝ} (hlo_hi : lo ≤ hi) (hlo : rexp 1 ≤ lo) (hhi : rexp 1 ≤ (N0 : ℝ) - (e : ℝ) * hi)
    (hlen : (hi - lo) * (e : ℝ) ≤ B) (β : ℝ) :
    ‖(∑ q ∈ (Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter (fun q => Nat.Prime q ∧ q % d = r % d),
        ((1 / lg ((N0 : ℝ) - (e : ℝ) * (q : ℝ)) : ℝ) : ℂ) * eExp (β * (e : ℝ) * (q : ℝ))) -
      (((1 / (φ d : ℝ) : ℝ) : ℂ) * TeInt N0 e lo hi β)‖ ≤
    Real.sqrt hi * (2 * lg hi + 1) +
    (4 + 2 * Real.pi * |β| * B) * (C_ap * Real.sqrt hi * (lg (2 * (d : ℝ) * hi)) ^ 2 + 1) := by
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hlo2 : 2 ≤ lo := by linarith [Real.exp_one_gt_d9]
  obtain ⟨hderiv, hcont', hbound, htv⟩ := inv_log_prod_deriv_and_tv (N0 := N0) he hlo_hi hlo hhi
  let f_q : ℕ → ℂ := fun q => ((1 / lg ((N0 : ℝ) - (e : ℝ) * (q : ℝ)) : ℝ) : ℂ) * eExp (β * (e : ℝ) * (q : ℝ))
  let h' : ℝ → ℝ := fun t =>
    (e : ℝ) / (((N0 : ℝ) - (e : ℝ) * t) * (lg ((N0 : ℝ) - (e : ℝ) * t)) ^ 2 * lg t) -
      1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * t * (lg t) ^ 2)
  let Ψ : ℝ → ℂ := fun t => ((1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * lg t) : ℝ) : ℂ) * eExp (β * (e : ℝ) * t)
  let Ψ' : ℝ → ℂ := fun t =>
    (h' t : ℂ) * eExp (β * (e : ℝ) * t) +
      ((1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * lg t) : ℝ) : ℂ) *
        ((2 * (Real.pi : ℂ) * Complex.I * (((β * (e : ℝ) : ℝ) : ℂ))) * eExp (β * (e : ℝ) * t))
  have hfq1 : ∀ k ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, ‖f_q k‖ ≤ 1 := fun k hk => by
    have hk_le : (k : ℝ) ≤ hi := (Nat.le_floor_iff (by linarith)).mp (mem_Ioc.mp hk).2
    have hlg : 1 ≤ lg ((N0 : ℝ) - (e : ℝ) * (k : ℝ)) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by nlinarith)
    dsimp only [f_q]; rw [norm_mul, norm_eExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg zero_le_one (by linarith))]
    exact div_le_one_of_le₀ hlg (by linarith)
  have hΨ_deriv : ∀ t ∈ Set.Icc lo hi, HasDerivAt Ψ (Ψ' t) t := fun t ht =>
    (hderiv t ht).ofReal_comp.fun_mul (eExp_hasDerivAt (β * (e : ℝ)) t)
  have hch_Ψ : ContinuousOn (fun t : ℝ => ((1 / (lg ((N0 : ℝ) - (e : ℝ) * t) * lg t) : ℝ) : ℂ)) (Set.Icc lo hi) :=
    fun t ht => (hderiv t ht).ofReal_comp.continuousAt.continuousWithinAt
  have hΨ'_cont : ContinuousOn Ψ' (Set.Icc lo hi) :=
    ((Complex.continuous_ofReal.continuousOn.comp hcont' (fun _ _ => Set.mem_univ _)).mul
      (by unfold eExp; fun_prop : Continuous fun t : ℝ => eExp (β * (e : ℝ) * t)).continuousOn).add
      (hch_Ψ.mul (by unfold eExp; fun_prop : Continuous fun t : ℝ => _).continuousOn)
  have hΨ_M1 : (∫ t in lo..hi, ‖Ψ' t‖) ≤ 2 + 2 * Real.pi * |β| * B := by
    have hdom : ∀ t ∈ Set.Icc lo hi, ‖Ψ' t‖ ≤ |h' t| + 2 * Real.pi * |β| * (e : ℝ) := fun t ht => by
      dsimp only [Ψ']; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eExp, mul_one]
      · rw [norm_mul, norm_mul, norm_eExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hbound t ht).1, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, abs_mul, abs_of_pos hepos]
        nlinarith [(hbound t ht).2, show 0 ≤ 2 * Real.pi * |β| * (e : ℝ) by positivity]
    have hle := intervalIntegral.integral_mono_on hlo_hi (hΨ'_cont.norm.intervalIntegrable_of_Icc (μ := volume) hlo_hi)
      ((hcont'.abs.intervalIntegrable_of_Icc (μ := volume) hlo_hi).add intervalIntegrable_const) hdom
    rw [intervalIntegral.integral_add (hcont'.abs.intervalIntegrable_of_Icc (μ := volume) hlo_hi) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hle
    have h2 : (hi - lo) * (2 * Real.pi * |β| * (e : ℝ)) ≤ 2 * Real.pi * |β| * B := by
      have hre : (hi - lo) * (2 * Real.pi * |β| * (e : ℝ)) = (2 * Real.pi * |β|) * ((hi - lo) * (e : ℝ)) := by ring
      rw [hre]; exact (mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq (by ring)
    linarith
  have hpp := prime_power_diff_bound (u := lo) (v := hi) hlo2 hlo_hi (fun k => k % d = r % d) f_q hfq1
  have hab := abel_ap_vonMangoldt_approx C_ap hCap hgrh d r hd hcop lo hi hlo2 hlo_hi Ψ Ψ' hΨ_deriv hΨ'_cont
    1 (2 + 2 * Real.pi * |β| * B)
    (fun t ht => by dsimp only [Ψ]; rw [norm_mul, norm_eExp, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hbound t ht).1]; exact (hbound t ht).2)
    hΨ_M1
  have hmatch : (∑ k ∈ (Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter (fun k => k % d = r % d), (f_q k / (lg (k : ℝ) : ℂ)) * (Λ k : ℂ)) =
      ∑ k ∈ (Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter (fun k => k % d = r % d), Ψ (k : ℝ) * (Λ k : ℂ) :=
    sum_congr rfl fun k _ => by dsimp only [f_q, Ψ]; push_cast; ring
  have hTe_eq : TeInt N0 e lo hi β = ∫ t in lo..hi, Ψ t := by unfold TeInt; simp only [hlo_hi, ↓reduceIte]; rfl
  have hpp' : ‖(∑ q ∈ (Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter (fun q => Nat.Prime q ∧ q % d = r % d), f_q q) -
      (∑ k ∈ (Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter (fun k => k % d = r % d), Ψ (k : ℝ) * (Λ k : ℂ))‖ ≤
      Real.sqrt hi * (2 * lg hi + 1) := by rw [← hmatch]; convert hpp
  rw [hTe_eq]
  change ‖(∑ q ∈ (Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter (fun q => Nat.Prime q ∧ q % d = r % d), f_q q) -
      (((1 / (φ d : ℝ) : ℝ) : ℂ) * ∫ t in lo..hi, Ψ t)‖ ≤ _
  have htri := (norm_sub_le_norm_sub_add_norm_sub _
    (∑ k ∈ (Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter (fun k => k % d = r % d), Ψ (k : ℝ) * (Λ k : ℂ)) _).trans (add_le_add hpp' hab)
  linarith


lemma Sg_term_major_arc_approx
    (C_ap : ℝ) (hCap : 0 < C_ap)
    (hgrh : ∀ q a M : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ M →
      |(∑ k ∈ (range (M + 1)).filter (fun k => k % q = a % q), Λ k) - (M : ℝ) / (φ q : ℝ)| ≤
        C_ap * Real.sqrt (M : ℝ) * (lg (2 * (q : ℝ) * (M : ℝ))) ^ 2)
    (w : Statistic) {X' y : ℝ} (hX' : 2 * rexp 1 ≤ X') (hy : 10 ≤ y)
    {N0 d e : ℕ} (hN0 : 2 ≤ N0) (hd1 : 1 ≤ d) (hdy : (d : ℝ) < y) (he1 : 1 ≤ e)
    (a : ℤ) (hcop : Nat.Coprime a.natAbs d) (β : ℝ) :
    ‖(∑ q ∈ (Icc 1 N0).filter (fun q => Nat.Prime q ∧ y < (q : ℝ) ∧ maxPrimeFac e ≤ q ∧
          inQ w e (q : ℝ) ∧ X' / 2 ≤ (N0 : ℝ) - (e : ℝ) * (q : ℝ) ∧ (N0 : ℝ) - (e : ℝ) * (q : ℝ) < 4 * X'),
        ((1 / lg ((N0 : ℝ) - (e : ℝ) * (q : ℝ)) : ℝ) : ℂ) * eExp ((e : ℝ) * (q : ℝ) * ((a : ℝ) / (d : ℝ) + β))) -
      ((μ (d / Nat.gcd d e) : ℂ) / (φ (d / Nat.gcd d e) : ℂ)) *
        TeInt N0 e (qLoEff w e y N0 X') (qHiEff w e N0 X') β‖ ≤
      1 + (d : ℝ) * (4 + 8 * Real.pi * |β| * X') *
        (C_ap * Real.sqrt ((N0 : ℝ) / (e : ℝ)) * (lg (2 * (d : ℝ) * (N0 : ℝ))) ^ 2 +
          Real.sqrt ((N0 : ℝ) / (e : ℝ)) * (2 * lg (N0 : ℝ) + 2)) := by
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
  have hN0_pos : (0 : ℝ) < (N0 : ℝ) := by positivity
  have hX'0 : 0 ≤ X' := by linarith [Real.exp_pos 1]
  set lo := qLoEff w e y N0 X'; set hi := qHiEff w e N0 X'
  set Se := (Icc 1 N0).filter (fun q => Nat.Prime q ∧ y < (q : ℝ) ∧ maxPrimeFac e ≤ q ∧
    inQ w e (q : ℝ) ∧ X' / 2 ≤ (N0 : ℝ) - (e : ℝ) * (q : ℝ) ∧ (N0 : ℝ) - (e : ℝ) * (q : ℝ) < 4 * X')
  set Ie := (Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime
  have hlo_ge_y : y ≤ lo := (le_max_right _ _).trans (le_max_left _ _)
  have hSe_sub : Se ⊆ insert (maxPrimeFac e) Ie := fun q hq => by
    rcases mem_filter.mp hq with ⟨_, hpr, hqy, hmp, hQ, hlo', hhi'⟩
    by_cases hqeq : q = maxPrimeFac e
    · exact mem_insert.mpr (Or.inl hqeq)
    · refine mem_insert_of_mem (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr ?_,
        Nat.le_floor ?_⟩, hpr⟩)
      · dsimp only [lo, qLoEff]; rw [max_lt_iff, max_lt_iff, max_lt_iff]
        refine ⟨⟨hQ.1, hqy⟩, ⟨by exact_mod_cast lt_of_le_of_ne hmp (Ne.symm hqeq), (div_lt_iff₀ hepos).mpr (by linarith)⟩⟩
      · dsimp only [hi, qHiEff]; split_ifs with hu
        · exact (le_div_iff₀ hepos).mpr (by linarith)
        · exact le_min (hQ.2.resolve_left hu) ((le_div_iff₀ hepos).mpr (by linarith))
  have hIe_sub : Ie ⊆ Se := fun q hq => by
    rcases mem_filter.mp hq with ⟨hI, hpr⟩
    have hqgt : lo < (q : ℝ) := (Nat.floor_lt (by linarith)).mp (mem_Ioc.mp hI).1
    have hhi0 : 0 ≤ hi := by
      by_contra hn; push Not at hn
      have hfl0 : ⌊hi⌋₊ = 0 := Nat.floor_of_nonpos hn.le
      have hI1 := (mem_Ioc.mp hI).1; have hI2 := (mem_Ioc.mp hI).2; omega
    have hqle : (q : ℝ) ≤ hi := (Nat.le_floor_iff hhi0).mp (mem_Ioc.mp hI).2
    have hlo1 : w.qLo e < (q : ℝ) ∧ y < (q : ℝ) := max_lt_iff.mp ((max_lt_iff.mp hqgt).1)
    have hlo2 : (maxPrimeFac e : ℝ) < (q : ℝ) ∧ ((N0 : ℝ) - 4 * X') / (e : ℝ) < (q : ℝ) :=
      max_lt_iff.mp ((max_lt_iff.mp hqgt).2)
    have hhi1 : (q : ℝ) ≤ ((N0 : ℝ) - X' / 2) / (e : ℝ) ∧ (w.qUpperUnbdd e ∨ (q : ℝ) ≤ w.qHi e) := by
      dsimp only [hi, qHiEff] at hqle; split_ifs at hqle with hu
      · exact ⟨hqle, Or.inl hu⟩
      · exact ⟨(le_min_iff.mp hqle).2, Or.inr (le_min_iff.mp hqle).1⟩
    have hqe_le : (e : ℝ) * (q : ℝ) ≤ (N0 : ℝ) - X' / 2 := by
      have := (le_div_iff₀ hepos).mp hhi1.1; linarith
    have hqe_gt : (N0 : ℝ) - 4 * X' < (e : ℝ) * (q : ℝ) := by
      have := (div_lt_iff₀ hepos).mp hlo2.2; linarith
    have hqN : q ≤ N0 := by
      have hX'p : 0 < X' / 2 := by linarith [Real.exp_pos 1]
      have he1R : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
      have hqR : (q : ℝ) ≤ (N0 : ℝ) := by nlinarith
      exact_mod_cast hqR
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_lt.le, hqN⟩, hpr, hlo1.2, by exact_mod_cast hlo2.1.le,
      ⟨hlo1.1, hhi1.2⟩, by linarith, by linarith⟩
  have hdiff_end : ‖(∑ q ∈ Se, ((1 / lg ((N0 : ℝ) - (e : ℝ) * (q : ℝ)) : ℝ) : ℂ) * eExp ((e : ℝ) * (q : ℝ) * ((a : ℝ) / (d : ℝ) + β))) -
      (∑ q ∈ Ie, ((1 / lg ((N0 : ℝ) - (e : ℝ) * (q : ℝ)) : ℝ) : ℂ) * eExp ((e : ℝ) * (q : ℝ) * ((a : ℝ) / (d : ℝ) + β)))‖ ≤ 1 := by
    rw [← sum_sdiff hIe_sub, add_sub_cancel_right]
    have hsdiff : Se \ Ie ⊆ {maxPrimeFac e} := fun q hq => by
      rw [Finset.mem_sdiff] at hq; rw [mem_singleton]
      rcases mem_insert.mp (hSe_sub hq.1) with h1 | h2
      · exact h1
      · exact (hq.2 h2).elim
    calc ‖∑ q ∈ Se \ Ie, _‖ ≤ ∑ q ∈ Se \ Ie, (1 : ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun q hq => by
          have hqS := (Finset.mem_sdiff.mp hq).1
          have hlg : 1 ≤ lg ((N0 : ℝ) - (e : ℝ) * (q : ℝ)) := by
            rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [(mem_filter.mp hqS).2.2.2.2.2.1])
          rw [norm_mul, norm_eExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg zero_le_one (by linarith))]
          exact div_le_one_of_le₀ hlg (by linarith))
      _ ≤ (({maxPrimeFac e} : Finset ℕ).card : ℝ) := by simp; exact_mod_cast card_le_card hsdiff
      _ = 1 := by simp
  by_cases horder : lo ≤ hi
  · have hhi_le : hi ≤ ((N0 : ℝ) - X' / 2) / (e : ℝ) := by
      dsimp only [hi, qHiEff]; split_ifs; exacts [le_rfl, min_le_right _ _]
    have hlo_ge : ((N0 : ℝ) - 4 * X') / (e : ℝ) ≤ lo := (le_max_right _ _).trans (le_max_right _ _)
    have hhi_N0 : hi ≤ (N0 : ℝ) / (e : ℝ) := hhi_le.trans (div_le_div_of_nonneg_right (by linarith [Real.exp_pos 1]) hepos.le)
    have hlen : hi - lo ≤ 4 * X' / (e : ℝ) := by
      have h1 : hi - lo ≤ (((N0 : ℝ) - X' / 2) - ((N0 : ℝ) - 4 * X')) / (e : ℝ) := by rw [sub_div]; linarith
      refine h1.trans (div_le_div_of_nonneg_right (by linarith [Real.exp_pos 1]) hepos.le)
    have hlo_exp : rexp 1 ≤ lo := by linarith [Real.exp_one_lt_d9]
    have hhi_exp : rexp 1 ≤ (N0 : ℝ) - (e : ℝ) * hi := by linarith [(le_div_iff₀ hepos).mp hhi_le]
    let g := Nat.gcd d e; let de := d / g; let ae : ℤ := a * ((e / g : ℕ) : ℤ)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left e (by omega)
    have hde_pos : 1 ≤ de := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d e)) hg_pos
    have hde_le : de ≤ d := Nat.div_le_self d g
    have hae_cop : Nat.Coprime ae.natAbs de := by
      dsimp only [ae]; rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact (hcop.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d e))).mul_left
        (Nat.coprime_div_gcd_div_gcd hg_pos).symm
    have hsplit : (∑ q ∈ Ie, ((1 / lg ((N0 : ℝ) - (e : ℝ) * (q : ℝ)) : ℝ) : ℂ) * eExp ((e : ℝ) * (q : ℝ) * ((a : ℝ) / (d : ℝ) + β))) =
        ∑ r ∈ (range de).filter (fun r => Nat.Coprime r de), eExp ((ae : ℝ) * (r : ℝ) / (de : ℝ)) *
          ∑ q ∈ (Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter (fun q => Nat.Prime q ∧ q % de = r % de),
            ((1 / lg ((N0 : ℝ) - (e : ℝ) * (q : ℝ)) : ℝ) : ℂ) * eExp (β * (e : ℝ) * (q : ℝ)) := by
      dsimp only [Ie]
      rw [← sum_fiberwise_of_maps_to (g := fun q => q % de) (t := (range de).filter (fun r => Nat.Coprime r de))
        (fun q hq => by
          rcases mem_filter.mp hq with ⟨hI, hpr⟩
          have hqy : y < (q : ℝ) := hlo_ge_y.trans_lt ((Nat.floor_lt (by linarith)).mp (mem_Ioc.mp hI).1)
          have hqcop : Nat.Coprime q de := hpr.coprime_iff_not_dvd.mpr fun hdvd => by
            have hle_q : (q : ℝ) ≤ (de : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hdvd
            have hde_d : (de : ℝ) ≤ (d : ℝ) := by exact_mod_cast hde_le
            linarith
          refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt q (by omega)), ?_⟩
          rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]; exact hqcop)]
      refine sum_congr rfl fun r hr => ?_
      rw [mul_sum, filter_filter, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr).1)]
      refine sum_congr rfl fun q hq => ?_
      have hqm : q % de = r := (mem_filter.mp hq).2.2
      have harg : (e : ℝ) * (q : ℝ) * ((a : ℝ) / (d : ℝ) + β) =
          ((ae : ℝ) * (r : ℝ) / (de : ℝ) + β * (e : ℝ) * (q : ℝ)) + ((ae * ((q / de : ℕ) : ℤ) : ℤ) : ℝ) := by
        have hfrac : (e : ℝ) * ((a : ℝ) / (d : ℝ)) = (ae : ℝ) / (de : ℝ) := by
          have hd_eq : (d : ℝ) = (g : ℝ) * (de : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)).symm
          have he_eq : (e : ℝ) = (g : ℝ) * ((e / g : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)).symm
          have haeR : (ae : ℝ) = (a : ℝ) * ((e / g : ℕ) : ℝ) := by dsimp only [ae]; rw [Int.cast_mul, Int.cast_natCast]
          rw [hd_eq, he_eq, haeR]
          field_simp [show (g : ℝ) ≠ 0 by positivity, show (de : ℝ) ≠ 0 by positivity]
        have hdiv : (q : ℝ) = (de : ℝ) * ((q / de : ℕ) : ℝ) + (r : ℝ) := by
          exact_mod_cast (by rw [← hqm]; exact (Nat.div_add_mod q de).symm)
        have hde0 : (de : ℝ) ≠ 0 := by positivity
        have haeqR : ((ae * ((q / de : ℕ) : ℤ) : ℤ) : ℝ) = (ae : ℝ) * ((q / de : ℕ) : ℝ) := by
          rw [Int.cast_mul, Int.cast_natCast]
        calc (e : ℝ) * (q : ℝ) * ((a : ℝ) / (d : ℝ) + β)
            = (q : ℝ) * ((e : ℝ) * ((a : ℝ) / (d : ℝ))) + β * (e : ℝ) * (q : ℝ) := by ring
          _ = ((de : ℝ) * ((q / de : ℕ) : ℝ) + (r : ℝ)) * ((ae : ℝ) / (de : ℝ)) + β * (e : ℝ) * (q : ℝ) := by rw [hfrac, hdiv]
          _ = _ := by rw [haeqR]; field_simp [hde0]; ring
      rw [harg, eExp_add_int, eExp_add]; ring
    have hTe_split : ((μ de : ℂ) / (φ de : ℂ)) * TeInt N0 e lo hi β =
        ∑ r ∈ (range de).filter (fun r => Nat.Coprime r de), eExp ((ae : ℝ) * (r : ℝ) / (de : ℝ)) *
          (((1 / (φ de : ℝ) : ℝ) : ℂ) * TeInt N0 e lo hi β) := by
      rw [← sum_mul, ramanujanSum_coprime_mul hde_pos ae hae_cop]; push_cast; ring
    have hIe_err : ‖(∑ q ∈ Ie, ((1 / lg ((N0 : ℝ) - (e : ℝ) * (q : ℝ)) : ℝ) : ℂ) * eExp ((e : ℝ) * (q : ℝ) * ((a : ℝ) / (d : ℝ) + β))) -
        ((μ de : ℂ) / (φ de : ℂ)) * TeInt N0 e lo hi β‖ ≤
        (d : ℝ) * (4 + 8 * Real.pi * |β| * X') *
          (C_ap * Real.sqrt ((N0 : ℝ) / (e : ℝ)) * (lg (2 * (d : ℝ) * (N0 : ℝ))) ^ 2 +
            Real.sqrt ((N0 : ℝ) / (e : ℝ)) * (2 * lg (N0 : ℝ) + 2)) := by
      rw [hsplit, hTe_split, ← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hlen_e : (hi - lo) * (e : ℝ) ≤ 4 * X' := (le_div_iff₀ hepos).mp hlen
      have hhi_pos : 0 < hi := by linarith
      have hhi_le_N0 : hi ≤ (N0 : ℝ) := hhi_N0.trans (div_le_self hN0_pos.le (by exact_mod_cast he1))
      have hsq_le : Real.sqrt hi ≤ Real.sqrt ((N0 : ℝ) / (e : ℝ)) := Real.sqrt_le_sqrt hhi_N0
      have hlg_hi : lg hi ≤ lg (N0 : ℝ) := Real.log_le_log hhi_pos hhi_le_N0
      have hlg_dhi : lg (2 * (de : ℝ) * hi) ≤ lg (2 * (d : ℝ) * (N0 : ℝ)) :=
        Real.log_le_log (by positivity) (by nlinarith [show (de : ℝ) ≤ (d : ℝ) by exact_mod_cast hde_le])
      have hde1R : (1 : ℝ) ≤ (de : ℝ) := by exact_mod_cast hde_pos
      have hlg_dhi0 : 0 ≤ lg (2 * (de : ℝ) * hi) := Real.log_nonneg (by nlinarith)
      have hsq1 : (1 : ℝ) ≤ Real.sqrt ((N0 : ℝ) / (e : ℝ)) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      have h1 : C_ap * Real.sqrt hi * (lg (2 * (de : ℝ) * hi)) ^ 2 ≤
          C_ap * Real.sqrt ((N0 : ℝ) / (e : ℝ)) * (lg (2 * (d : ℝ) * (N0 : ℝ))) ^ 2 := by gcongr
      have h2 : Real.sqrt hi * (2 * lg hi + 1) ≤ Real.sqrt ((N0 : ℝ) / (e : ℝ)) * (2 * lg (N0 : ℝ) + 1) := by
        have : 0 ≤ 2 * lg hi + 1 := by have := Real.log_nonneg (show (1 : ℝ) ≤ hi by linarith); linarith
        gcongr
      have h4 : 1 ≤ 4 + 8 * Real.pi * |β| * X' := by linarith [show 0 ≤ 8 * Real.pi * |β| * X' by positivity]
      have hlg0 : 0 ≤ lg (N0 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N0 by omega))
      have h2m : Real.sqrt hi * (2 * lg hi + 1) ≤
          (4 + 8 * Real.pi * |β| * X') * (Real.sqrt ((N0 : ℝ) / (e : ℝ)) * (2 * lg (N0 : ℝ) + 1)) :=
        h2.trans (by
          have hnn : 0 ≤ Real.sqrt ((N0 : ℝ) / (e : ℝ)) * (2 * lg (N0 : ℝ) + 1) := by positivity
          calc Real.sqrt ((N0 : ℝ) / (e : ℝ)) * (2 * lg (N0 : ℝ) + 1)
              = 1 * (Real.sqrt ((N0 : ℝ) / (e : ℝ)) * (2 * lg (N0 : ℝ) + 1)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h4 hnn)
      have h1m : (4 + 2 * Real.pi * |β| * (4 * X')) * (C_ap * Real.sqrt hi * (lg (2 * (de : ℝ) * hi)) ^ 2 + 1) ≤
          (4 + 8 * Real.pi * |β| * X') *
            (C_ap * Real.sqrt ((N0 : ℝ) / (e : ℝ)) * (lg (2 * (d : ℝ) * (N0 : ℝ))) ^ 2 + Real.sqrt ((N0 : ℝ) / (e : ℝ))) := by
        rw [show 4 + 2 * Real.pi * |β| * (4 * X') = 4 + 8 * Real.pi * |β| * X' by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hterm : ∀ r ∈ (range de).filter (fun r => Nat.Coprime r de),
          ‖eExp ((ae : ℝ) * (r : ℝ) / (de : ℝ)) *
              (∑ q ∈ (Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter (fun q => Nat.Prime q ∧ q % de = r % de),
                ((1 / lg ((N0 : ℝ) - (e : ℝ) * (q : ℝ)) : ℝ) : ℂ) * eExp (β * (e : ℝ) * (q : ℝ))) -
            eExp ((ae : ℝ) * (r : ℝ) / (de : ℝ)) * (((1 / (φ de : ℝ) : ℝ) : ℂ) * TeInt N0 e lo hi β)‖ ≤
          (4 + 8 * Real.pi * |β| * X') *
            (C_ap * Real.sqrt ((N0 : ℝ) / (e : ℝ)) * (lg (2 * (d : ℝ) * (N0 : ℝ))) ^ 2 +
              Real.sqrt ((N0 : ℝ) / (e : ℝ)) * (2 * lg (N0 : ℝ) + 2)) := fun r hr => by
        rw [← mul_sub, norm_mul, norm_eExp, one_mul]
        have hba := prime_inv_log_ap_approx C_ap hCap hgrh he1 hde_pos (mem_filter.mp hr).2 horder hlo_exp hhi_exp hlen_e β
        linarith
      refine (sum_le_sum hterm).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_assoc (d : ℝ)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : ((range de).filter (fun r => Nat.Coprime r de)).card ≤ d :=
        ((card_filter_le _ _).trans_eq (card_range de)).trans hde_le
      exact_mod_cast this
    exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ q ∈ Ie, ((1 / lg ((N0 : ℝ) - (e : ℝ) * (q : ℝ)) : ℝ) : ℂ) * eExp ((e : ℝ) * (q : ℝ) * ((a : ℝ) / (d : ℝ) + β))) _).trans (add_le_add hdiff_end hIe_err)
  · have hIe_empty : Ie = ∅ := by
      ext q; simp only [Ie, mem_filter, mem_Ioc, notMem_empty, iff_false, not_and]
      intro hI _; exfalso; apply horder
      have hhi0 : 0 ≤ hi := by
        by_contra hn; push Not at hn
        have hfl0 : ⌊hi⌋₊ = 0 := Nat.floor_of_nonpos hn.le
        have hI1 := hI.1; have hI2 := hI.2; omega
      have hqgt : lo < (q : ℝ) := (Nat.floor_lt (by linarith)).mp hI.1
      have hqle : (q : ℝ) ≤ hi := (Nat.le_floor_iff hhi0).mp hI.2
      linarith
    have hTe0 : TeInt N0 e lo hi β = 0 := by unfold TeInt; simp [horder]
    rw [hIe_empty, sum_empty, sub_zero] at hdiff_end
    rw [hTe0, mul_zero, sub_zero]
    have hlg0 : 0 ≤ lg (N0 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N0 by omega))
    have hnn : 0 ≤ (d : ℝ) * (4 + 8 * Real.pi * |β| * X') *
      (C_ap * Real.sqrt ((N0 : ℝ) / (e : ℝ)) * (lg (2 * (d : ℝ) * (N0 : ℝ))) ^ 2 +
        Real.sqrt ((N0 : ℝ) / (e : ℝ)) * (2 * lg (N0 : ℝ) + 2)) := by positivity
    linarith


lemma Sg_major_arc_approx
    (C_ap : ℝ) (hCap : 0 < C_ap)
    (hgrh : ∀ q a M : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ M →
      |(∑ k ∈ (range (M + 1)).filter (fun k => k % q = a % q), Λ k) - (M : ℝ) / (φ q : ℝ)| ≤
        C_ap * Real.sqrt (M : ℝ) * (lg (2 * (q : ℝ) * (M : ℝ))) ^ 2)
    (w : Statistic) {X' y : ℝ} (hX' : 2 * rexp 1 ≤ X') (hy : 10 ≤ y)
    {N0 d : ℕ} (hN0 : 2 ≤ N0) (hd1 : 1 ≤ d) (hdy : (d : ℝ) < y)
    (a : ℤ) (hcop : Nat.Coprime a.natAbs d) (β : ℝ) :
    ‖expSum (gFun w X' y N0) ((a : ℝ) / (d : ℝ) + β) -
      ∑ e ∈ Icc 1 ⌊(N0 : ℝ) / y⌋₊, (w.cstar e : ℂ) *
        (((μ (d / Nat.gcd d e) : ℂ) / (φ (d / Nat.gcd d e) : ℂ)) *
          TeInt N0 e (qLoEff w e y N0 X') (qHiEff w e N0 X') β)‖ ≤
      (N0 : ℝ) / y +
      2 * (d : ℝ) * (4 + 8 * Real.pi * |β| * X') *
        (C_ap * Real.sqrt ((N0 : ℝ) ^ 2 / y) * (lg (2 * (d : ℝ) * (N0 : ℝ))) ^ 2 +
          Real.sqrt ((N0 : ℝ) ^ 2 / y) * (2 * lg (N0 : ℝ) + 2)) := by
  have hy_pos : 0 < y := by linarith
  have hN0_pos : (0 : ℝ) < (N0 : ℝ) := by positivity
  have hX'0 : 0 ≤ X' := by linarith [Real.exp_pos 1]
  let M : ℕ := ⌊(N0 : ℝ) / y⌋₊
  have hbij : expSum (gFun w X' y N0) ((a : ℝ) / (d : ℝ) + β) =
      ∑ e ∈ Icc 1 M, (w.cstar e : ℂ) *
        ∑ q ∈ (Icc 1 N0).filter (fun q => Nat.Prime q ∧ y < (q : ℝ) ∧ maxPrimeFac e ≤ q ∧
            inQ w e (q : ℝ) ∧ X' / 2 ≤ (N0 : ℝ) - (e : ℝ) * (q : ℝ) ∧ (N0 : ℝ) - (e : ℝ) * (q : ℝ) < 4 * X'),
          ((1 / lg ((N0 : ℝ) - (e : ℝ) * (q : ℝ)) : ℝ) : ℂ) * eExp ((e : ℝ) * (q : ℝ) * ((a : ℝ) / (d : ℝ) + β)) := by
    rw [expSum_eq_sum (gFun_support w X' y N0)]
    let S := (Icc 2 (N0 - 1)).filter (fun m => y < (maxPrimeFac m : ℝ) ∧ inQ w (ePart m) (maxPrimeFac m : ℝ) ∧
      X' / 2 ≤ (N0 : ℝ) - (m : ℝ) ∧ (N0 : ℝ) - (m : ℝ) < 4 * X')
    have h1 : (∑ n ∈ Icc (2 : ℤ) (N0 : ℤ), gFun w X' y N0 n * eExp ((n : ℝ) * ((a : ℝ) / (d : ℝ) + β))) =
        ∑ m ∈ S, (w.cstar (ePart m) : ℂ) * ((1 / lg ((N0 : ℝ) - (m : ℝ)) : ℝ) : ℂ) *
          eExp ((m : ℝ) * ((a : ℝ) / (d : ℝ) + β)) := by
      have himg : (Icc 2 (N0 - 1)).image (fun m : ℕ => (m : ℤ)) ⊆ Icc (2 : ℤ) (N0 : ℤ) := fun z hz => by
        rcases mem_image.mp hz with ⟨m, hm, rfl⟩; rw [mem_Icc] at hm ⊢; omega
      rw [← sum_subset himg (fun z hz hnot => by
        have hbadz : ¬ (2 ≤ z ∧ z < (N0 : ℤ)) := fun h => hnot (mem_image.mpr ⟨z.toNat, mem_Icc.mpr (by omega), Int.toNat_of_nonneg (by omega)⟩)
        simp [gFun, hbadz]), sum_image (g := fun m : ℕ => (m : ℤ)) (fun _ _ _ _ h => Nat.cast_inj.mp h)]
      dsimp only [S]; rw [sum_filter]
      refine sum_congr rfl fun m hm => ?_
      have hmI := mem_Icc.mp hm
      have hcond : (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) < (N0 : ℤ) := by omega
      unfold gFun evalStat ell; simp only [hcond, and_self, ↓reduceIte, Int.toNat_natCast, hmI.1, Int.cast_natCast]
      by_cases hyq : y < (maxPrimeFac m : ℝ) <;> by_cases hQ : inQ w (ePart m) (maxPrimeFac m : ℝ) <;>
        by_cases hE : X' / 2 ≤ (N0 : ℝ) - (m : ℝ) ∧ (N0 : ℝ) - (m : ℝ) < 4 * X' <;>
        simp [hyq, hQ, hE, mul_assoc]
    rw [h1]
    rw [← sum_fiberwise_of_maps_to (g := ePart) (t := Icc 1 M) (fun m hm => by
      have hmI := mem_Icc.mp (mem_filter.mp hm).1
      obtain ⟨he1, _, _, hmul⟩ := eq_ePart_mul_maxPrimeFac hmI.1
      have hqgt : y < (maxPrimeFac m : ℝ) := (mem_filter.mp hm).2.1
      have hle : (ePart m : ℝ) * y ≤ (N0 : ℝ) := by
        have h1 : (ePart m : ℝ) * (maxPrimeFac m : ℝ) = (m : ℝ) := by exact_mod_cast hmul
        have h2 : (m : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast (show m ≤ N0 by omega)
        nlinarith [show (0 : ℝ) ≤ (ePart m : ℝ) by positivity]
      exact mem_Icc.mpr ⟨he1, Nat.le_floor ((le_div_iff₀ hy_pos).mpr hle)⟩)]
    refine sum_congr rfl fun e he => ?_
    have he1 := (mem_Icc.mp he).1; rw [mul_sum]
    refine sum_bij' (fun m _ => maxPrimeFac m) (fun q _ => e * q) ?_ ?_ ?_ ?_ ?_
    · intro m hm; rw [mem_filter] at hm; rcases hm with ⟨hmS, rfl⟩
      have hmI := mem_Icc.mp (mem_filter.mp hmS).1
      obtain ⟨_, hqpr, hle, hmul⟩ := eq_ePart_mul_maxPrimeFac hmI.1
      have hqN : maxPrimeFac m ≤ N0 := by
        have hqm : maxPrimeFac m ≤ m := (Nat.le_mul_of_pos_left _ he1).trans_eq hmul; omega
      have hmulR : (ePart m : ℝ) * (maxPrimeFac m : ℝ) = (m : ℝ) := by exact_mod_cast hmul
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hqpr.one_lt.le, hqN⟩, hqpr, (mem_filter.mp hmS).2.1, hle,
        (mem_filter.mp hmS).2.2.1, by rw [hmulR]; exact (mem_filter.mp hmS).2.2.2.1,
        by rw [hmulR]; exact (mem_filter.mp hmS).2.2.2.2⟩
    · intro q hq; rcases mem_filter.mp hq with ⟨_, hqpr, hqy, hle, hQ, hlo, hhi⟩
      obtain ⟨hmax, hep⟩ := maxPrimeFac_mul_prime he1 hqpr hle
      have hX'p : 0 < X' / 2 := by linarith [Real.exp_pos 1]
      have heq_m : 2 ≤ e * q ∧ e * q ≤ N0 - 1 := by
        have h1 : 2 ≤ q := hqpr.two_le
        have h3 : e * q < N0 := by exact_mod_cast (show (e : ℝ) * (q : ℝ) < (N0 : ℝ) by linarith)
        exact ⟨by nlinarith, by omega⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr heq_m, by rw [hmax]; exact hqy,
        by rw [hep, hmax]; exact hQ, by push_cast; exact hlo, by push_cast; exact hhi⟩, hep⟩
    · intro m hm; rcases mem_filter.mp hm with ⟨hmS, rfl⟩
      exact (eq_ePart_mul_maxPrimeFac (mem_Icc.mp (mem_filter.mp hmS).1).1).2.2.2
    · intro q hq; exact (maxPrimeFac_mul_prime he1 (mem_filter.mp hq).2.1 (mem_filter.mp hq).2.2.2.1).1
    · intro m hm; rcases mem_filter.mp hm with ⟨hmS, rfl⟩
      have hmulR : (ePart m : ℝ) * (maxPrimeFac m : ℝ) = (m : ℝ) := by
        exact_mod_cast (eq_ePart_mul_maxPrimeFac (mem_Icc.mp (mem_filter.mp hmS).1).1).2.2.2
      rw [hmulR, mul_assoc]
  rw [hbij, ← sum_sub_distrib]
  have heach : ∀ e ∈ Icc 1 M,
      ‖(w.cstar e : ℂ) * (∑ q ∈ (Icc 1 N0).filter (fun q => Nat.Prime q ∧ y < (q : ℝ) ∧ maxPrimeFac e ≤ q ∧
            inQ w e (q : ℝ) ∧ X' / 2 ≤ (N0 : ℝ) - (e : ℝ) * (q : ℝ) ∧ (N0 : ℝ) - (e : ℝ) * (q : ℝ) < 4 * X'),
          ((1 / lg ((N0 : ℝ) - (e : ℝ) * (q : ℝ)) : ℝ) : ℂ) * eExp ((e : ℝ) * (q : ℝ) * ((a : ℝ) / (d : ℝ) + β))) -
        (w.cstar e : ℂ) * (((μ (d / Nat.gcd d e) : ℂ) / (φ (d / Nat.gcd d e) : ℂ)) *
          TeInt N0 e (qLoEff w e y N0 X') (qHiEff w e N0 X') β)‖ ≤
      1 + (d : ℝ) * (4 + 8 * Real.pi * |β| * X') *
        (C_ap * Real.sqrt ((N0 : ℝ) / (e : ℝ)) * (lg (2 * (d : ℝ) * (N0 : ℝ))) ^ 2 +
          Real.sqrt ((N0 : ℝ) / (e : ℝ)) * (2 * lg (N0 : ℝ) + 2)) := fun e he => by
    rw [← mul_sub, norm_mul]
    have hcw : ‖(w.cstar e : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact w.hc_bound e
    exact (mul_le_mul_of_nonneg_right hcw (norm_nonneg _)).trans
      (by rw [one_mul]; exact Sg_term_major_arc_approx C_ap hCap hgrh w hX' hy hN0 hd1 hdy (mem_Icc.mp he).1 a hcop β)
  refine (norm_sum_le _ _).trans ((sum_le_sum heach).trans ?_)
  rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hMle : (M : ℝ) ≤ (N0 : ℝ) / y := Nat.floor_le (by positivity)
  have hsum_sq : (∑ e ∈ Icc 1 M, Real.sqrt ((N0 : ℝ) / (e : ℝ))) ≤ 2 * Real.sqrt ((N0 : ℝ) ^ 2 / y) := by
    have h1 : (∑ e ∈ Icc 1 M, Real.sqrt ((N0 : ℝ) / (e : ℝ))) = Real.sqrt (N0 : ℝ) * ∑ e ∈ Icc 1 M, (1 : ℝ) / Real.sqrt (e : ℝ) := by
      rw [mul_sum]; refine sum_congr rfl fun e _ => ?_; rw [Real.sqrt_div hN0_pos.le]; ring
    have hsq_eq : 2 * Real.sqrt ((N0 : ℝ) ^ 2 / y) = 2 * (Real.sqrt (N0 : ℝ) * Real.sqrt ((N0 : ℝ) / y)) := by
      rw [← Real.sqrt_mul hN0_pos.le, show (N0 : ℝ) * ((N0 : ℝ) / y) = (N0 : ℝ) ^ 2 / y by ring]
    rw [h1]
    calc Real.sqrt (N0 : ℝ) * ∑ e ∈ Icc 1 M, (1 : ℝ) / Real.sqrt (e : ℝ)
        ≤ Real.sqrt (N0 : ℝ) * (2 * Real.sqrt (M : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le M) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (N0 : ℝ) * (2 * Real.sqrt ((N0 : ℝ) / y)) := by gcongr
      _ = 2 * Real.sqrt ((N0 : ℝ) ^ 2 / y) := by rw [hsq_eq]; ring
  have hfac : (∑ e ∈ Icc 1 M, (d : ℝ) * (4 + 8 * Real.pi * |β| * X') *
      (C_ap * Real.sqrt ((N0 : ℝ) / (e : ℝ)) * (lg (2 * (d : ℝ) * (N0 : ℝ))) ^ 2 +
        Real.sqrt ((N0 : ℝ) / (e : ℝ)) * (2 * lg (N0 : ℝ) + 2))) =
      (d : ℝ) * (4 + 8 * Real.pi * |β| * X') *
        (C_ap * (lg (2 * (d : ℝ) * (N0 : ℝ))) ^ 2 + (2 * lg (N0 : ℝ) + 2)) *
        ∑ e ∈ Icc 1 M, Real.sqrt ((N0 : ℝ) / (e : ℝ)) := by
    rw [mul_sum]; refine sum_congr rfl fun e _ => by ring
  rw [hfac]
  have hlg0 : 0 ≤ lg (N0 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N0 by omega))
  have h2 := mul_le_mul_of_nonneg_left hsum_sq (show 0 ≤ (d : ℝ) * (4 + 8 * Real.pi * |β| * X') *
    (C_ap * (lg (2 * (d : ℝ) * (N0 : ℝ))) ^ 2 + (2 * lg (N0 : ℝ) + 2)) by positivity)
  linarith


lemma abs_log_sub_log_le {m u v H : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v)
    (hdiff : |u - v| ≤ H) : |lg u - lg v| ≤ H / m := by
  have h1 : ∀ a b : ℝ, m ≤ a → m ≤ b → a - b ≤ H → lg a - lg b ≤ H / m := fun a b ha hb hd => by
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    calc lg a - lg b = lg (a / b) := (Real.log_div ha0.ne' hb0.ne').symm
      _ ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
      _ = (a - b) / b := by field_simp [hb0.ne']
      _ ≤ H / b := div_le_div_of_nonneg_right hd hb0.le
      _ ≤ H / m := div_le_div_of_nonneg_left (le_trans (abs_nonneg _) hdiff) hm hb
  have hab := abs_le.mp hdiff
  exact abs_le.mpr ⟨by linarith [h1 v u hv hu (by linarith)], h1 u v hu hv hab.2⟩


lemma block_step_a (w : Statistic) {X' y : ℝ} (hX' : 100 ≤ X')
    {N0 N H0 : ℕ} (hH0 : (H0 : ℝ) ≤ X' / 4) (hdiff : |(N : ℝ) - (N0 : ℝ)| ≤ (H0 : ℝ)) :
    ‖(∑' n : ℤ, fBlock X' n * gFun w X' y N0 ((N : ℤ) - n)) -
      ((∑ p ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun p => Nat.Prime p ∧ p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ)),
        evalStat w (N - p) : ℝ) : ℂ)‖ ≤
      Real.sqrt (2 * X') * (2 * lg (2 * X') + 1) * lg (2 * X') + 4 * (H0 : ℝ) := by
  have hX'exp : 2 * rexp 1 ≤ X' := by linarith [Real.exp_one_lt_d9]
  have htsum : (∑' n : ℤ, fBlock X' n * gFun w X' y N0 ((N : ℤ) - n)) =
      ∑ k ∈ Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊, (Λ k : ℂ) * gFun w X' y N0 ((N : ℤ) - (k : ℤ)) := by
    rw [tsum_eq_sum (s := (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).image (fun k : ℕ => (k : ℤ)))
      (fun n hn => by rw [fBlock_support (by linarith) n hn, zero_mul]),
      sum_image (g := fun k : ℕ => (k : ℤ)) (fun _ _ _ _ h => Nat.cast_inj.mp h)]
    refine sum_congr rfl fun k hk => ?_
    unfold fBlock; have hI := mem_Ioc.mp hk
    have hc : X' < (k : ℝ) ∧ (k : ℝ) ≤ 2 * X' :=
      ⟨(Nat.floor_lt (by linarith)).mp hI.1, (Nat.le_floor_iff (by linarith)).mp hI.2⟩
    simp only [Int.cast_natCast, hc, and_self, ↓reduceIte, Int.toNat_natCast]
  rw [htsum, ← sum_filter_add_sum_filter_not (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊) Nat.Prime]
  have hnonpr : ‖∑ k ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => ¬ Nat.Prime k),
      (Λ k : ℂ) * gFun w X' y N0 ((N : ℤ) - (k : ℤ))‖ ≤
      Real.sqrt (2 * X') * (2 * lg (2 * X') + 1) * lg (2 * X') := by
    let S := (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k)
    have heq : (∑ k ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => ¬ Nat.Prime k),
        (Λ k : ℂ) * gFun w X' y N0 ((N : ℤ) - (k : ℤ))) =
        ∑ k ∈ S, (Λ k : ℂ) * gFun w X' y N0 ((N : ℤ) - (k : ℤ)) :=
      (sum_subset (fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).1, (mem_filter.mp hk).2.2⟩)
        fun k hk hnot => by
          have hnp : ¬ IsPrimePow k := fun hpp => hnot (mem_filter.mpr ⟨(mem_filter.mp hk).1, hpp, (mem_filter.mp hk).2⟩)
          simp [Λ, ArithmeticFunction.vonMangoldt_apply, hnp]).symm
    rw [heq]
    calc ‖∑ k ∈ S, (Λ k : ℂ) * gFun w X' y N0 ((N : ℤ) - (k : ℤ))‖
        ≤ ∑ _k ∈ S, lg (2 * X') := (norm_sum_le _ _).trans (sum_le_sum fun k hk => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hI := mem_Ioc.mp (mem_filter.mp hk).1
          have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by have := hI.1; omega)
          have hkl : (k : ℝ) ≤ 2 * X' := (Nat.le_floor_iff (by linarith)).mp hI.2
          have hΛ := ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hk0 hkl)
          exact (mul_le_mul hΛ (norm_gFun_le_one hX'exp w y N0 _) (norm_nonneg _) (Real.log_nonneg (by linarith))).trans (by linarith))
      _ = (S.card : ℝ) * lg (2 * X') := by simp
      _ ≤ Real.sqrt (2 * X') * (2 * lg (2 * X') + 1) * lg (2 * X') := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by linarith))
          have hsub : S ⊆ (Icc 1 ⌊2 * X'⌋₊).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k) := fun k hk => by
            rw [mem_filter, mem_Ioc] at hk; rw [mem_filter, mem_Icc]; exact ⟨⟨by omega, hk.1.2⟩, hk.2⟩
          exact (by exact_mod_cast card_le_card hsub : (S.card : ℝ) ≤ _).trans (nonprime_primePow_card_le (by linarith))
  have hpr : ‖(∑ p ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter Nat.Prime, (Λ p : ℂ) * gFun w X' y N0 ((N : ℤ) - (p : ℤ))) -
      ((∑ p ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun p => Nat.Prime p ∧ p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ)),
        evalStat w (N - p) : ℝ) : ℂ)‖ ≤ 4 * (H0 : ℝ) := by
    have hrhs : ((∑ p ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun p => Nat.Prime p ∧ p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ)),
        evalStat w (N - p) : ℝ) : ℂ) =
        ∑ p ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter Nat.Prime,
          if p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ) then (evalStat w (N - p) : ℂ) else 0 := by
      rw [Complex.ofReal_sum, ← sum_filter, filter_filter]
    rw [hrhs, ← sum_sub_distrib]
    calc ‖∑ p ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter Nat.Prime, _‖
        ≤ ∑ _p ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter Nat.Prime, (2 * (H0 : ℝ) / X') :=
          (norm_sum_le _ _).trans (sum_le_sum fun p hp => by
            have hI := mem_Ioc.mp (mem_filter.mp hp).1
            have hprime := (mem_filter.mp hp).2
            have hp_gt : X' < (p : ℝ) := (Nat.floor_lt (by linarith)).mp hI.1
            have hp_le : (p : ℝ) ≤ 2 * X' := (Nat.le_floor_iff (by linarith)).mp hI.2
            have hltN0 : (N : ℤ) - (p : ℤ) < (N0 : ℤ) := by
              have hR : ((N : ℤ) - (p : ℤ) : ℝ) < (N0 : ℝ) := by push_cast; linarith [(abs_le.mp hdiff).2]
              exact_mod_cast hR
            by_cases hc : p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ)
            · have h2le : (2 : ℤ) ≤ (N : ℤ) - (p : ℤ) := by omega
              have htoN : ((N : ℤ) - (p : ℤ)).toNat = N - p := by omega
              have hq : (N0 : ℝ) - ((N - p : ℕ) : ℝ) = (p : ℝ) + (N0 : ℝ) - (N : ℝ) := by
                rw [Nat.cast_sub (by omega)]; ring
              have hq_lo : X' / 2 ≤ (p : ℝ) + (N0 : ℝ) - (N : ℝ) := by linarith [(abs_le.mp hdiff).2]
              have hq_hi : (p : ℝ) + (N0 : ℝ) - (N : ℝ) < 4 * X' := by linarith [(abs_le.mp hdiff).1]
              have hq_lg : 1 ≤ lg ((p : ℝ) + (N0 : ℝ) - (N : ℝ)) := by
                rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
              have hgval : gFun w X' y N0 ((N : ℤ) - (p : ℤ)) =
                  ((evalStat w (N - p) * (1 / lg ((p : ℝ) + (N0 : ℝ) - (N : ℝ))) : ℝ) : ℂ) := by
                unfold gFun ell
                simp only [h2le, hltN0, and_self, ↓reduceIte, htoN, hc.2, hq, hq_lo, hq_hi]
              rw [hgval, ArithmeticFunction.vonMangoldt_apply_prime hprime, ite_eq_left_iff.mpr (fun h => (h hc).elim)]
              rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              have hfac : lg (p : ℝ) * (evalStat w (N - p) * (1 / lg ((p : ℝ) + (N0 : ℝ) - (N : ℝ)))) - evalStat w (N - p) =
                  evalStat w (N - p) * ((lg (p : ℝ) - lg ((p : ℝ) + (N0 : ℝ) - (N : ℝ))) / lg ((p : ℝ) + (N0 : ℝ) - (N : ℝ))) := by
                field_simp [show lg ((p : ℝ) + (N0 : ℝ) - (N : ℝ)) ≠ 0 by linarith]
              rw [hfac, abs_mul, abs_div, abs_of_pos (by linarith : 0 < lg ((p : ℝ) + (N0 : ℝ) - (N : ℝ)))]
              have hlr := abs_log_sub_log_le (m := X' / 2) (u := (p : ℝ)) (v := (p : ℝ) + (N0 : ℝ) - (N : ℝ))
                (H := (H0 : ℝ)) (by linarith) (by linarith) hq_lo (by
                  rw [show (p : ℝ) - ((p : ℝ) + (N0 : ℝ) - (N : ℝ)) = (N : ℝ) - (N0 : ℝ) by ring]; exact hdiff)
              have hdiv : |lg (p : ℝ) - lg ((p : ℝ) + (N0 : ℝ) - (N : ℝ))| / lg ((p : ℝ) + (N0 : ℝ) - (N : ℝ)) ≤ 2 * (H0 : ℝ) / X' := by
                refine (div_le_self (abs_nonneg _) hq_lg).trans (hlr.trans_eq (by ring))
              exact (mul_le_mul (abs_evalStat_le_one w _) hdiv (by positivity) zero_le_one).trans (by rw [one_mul])
            · have hg0 : gFun w X' y N0 ((N : ℤ) - (p : ℤ)) = 0 := by
                unfold gFun; split_ifs with h1 h2
                · exfalso; apply hc; refine ⟨by omega, ?_⟩
                  have htoN : ((N : ℤ) - (p : ℤ)).toNat = N - p := by omega
                  rwa [htoN] at h2
                · rfl
                · rfl
              rw [hg0, mul_zero, ite_eq_right_iff.mpr (fun h => (hc h).elim), sub_zero, norm_zero]; positivity)
      _ = (((Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter Nat.Prime).card : ℝ) * (2 * (H0 : ℝ) / X') := by simp
      _ ≤ (2 * X') * (2 * (H0 : ℝ) / X') := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : ((Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter Nat.Prime).card ≤ ⌊2 * X'⌋₊ := by
            have := card_filter_le (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊) Nat.Prime; rw [Nat.card_Ioc] at this; omega
          exact (by exact_mod_cast h1 : _ ≤ (⌊2 * X'⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
      _ = 4 * (H0 : ℝ) := by field_simp [show X' ≠ 0 by linarith]; ring
  have hrearr : (∑ k ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter Nat.Prime, (Λ k : ℂ) * gFun w X' y N0 ((N : ℤ) - (k : ℤ))) +
      (∑ k ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => ¬ Nat.Prime k), (Λ k : ℂ) * gFun w X' y N0 ((N : ℤ) - (k : ℤ))) -
      ((∑ p ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun p => Nat.Prime p ∧ p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ)),
        evalStat w (N - p) : ℝ) : ℂ) =
      (∑ k ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun k => ¬ Nat.Prime k), (Λ k : ℂ) * gFun w X' y N0 ((N : ℤ) - (k : ℤ))) +
      ((∑ k ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter Nat.Prime, (Λ k : ℂ) * gFun w X' y N0 ((N : ℤ) - (k : ℤ))) -
      ((∑ p ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun p => Nat.Prime p ∧ p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ)),
        evalStat w (N - p) : ℝ) : ℂ)) := by abel
  rw [hrearr]; exact (norm_add_le _ _).trans (add_le_add hnonpr hpr)


def BdTerm (d e N : ℕ) : ℂ :=
  ((μ d : ℤ) : ℂ) * ((μ (d / Nat.gcd d e) : ℤ) : ℂ) * ramanujanSum d N /
    ((φ d : ℂ) * (φ (d / Nat.gcd d e) : ℂ))


lemma norm_moebius_div_totient_le_one {k : ℕ} (hk : 1 ≤ k) :
    ‖((μ k : ℂ) / (φ k : ℂ))‖ ≤ 1 := by
  rw [norm_div, Complex.norm_natCast]
  have hμ : ‖(μ k : ℂ)‖ ≤ 1 := by
    by_cases hs : Squarefree k
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
  have hφ : (1 : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  exact (div_le_one (by linarith)).mpr (hμ.trans hφ)


lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [sum_insert hi]
    have hs : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
      have h0 := IntervalIntegrable.sum s fun j hj => hf j (mem_insert_of_mem hj)
      convert h0 using 1; ext x; simp
    rw [intervalIntegral.integral_add (hf i (mem_insert_self i s)) hs,
      ih fun j hj => hf j (mem_insert_of_mem hj)]


lemma continuous_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : ℝ => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have heq : (fun x : ℝ => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x :=
      funext fun x => sum_insert hi
    rw [heq]; exact (hf i (mem_insert_self i s)).add (ih fun j hj => hf j (mem_insert_of_mem hj))


lemma block_step_c_approx
    (C_ap : ℝ) (hCap : 0 < C_ap)
    (hgrh : ∀ q a M : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ M →
      |(∑ k ∈ (range (M + 1)).filter (fun k => k % q = a % q), Λ k) - (M : ℝ) / (φ q : ℝ)| ≤
        C_ap * Real.sqrt (M : ℝ) * (lg (2 * (q : ℝ) * (M : ℝ))) ^ 2)
    (w : Statistic) {X' U V y : ℝ} (hX' : 100 ≤ X') (hy : 10 ≤ y)
    (hQ1 : 1 ≤ (lg X') ^ U) (hQy : (lg X') ^ U < y) (hδ0 : 0 < (lg X') ^ V / X')
    (hdisj : 2 * ((lg X') ^ V / X') < 1 / ((lg X') ^ U) ^ 2)
    {N0 N : ℕ} (hN0 : 2 ≤ N0) :
    let Q := (lg X') ^ U
    let δ := (lg X') ^ V / X'
    let M := ⌊(N0 : ℝ) / y⌋₊
    let Ef := Q * (2 * lg (2 * X') + 1) * lg (2 * X') +
      Q * (2 + 2 * Real.pi * δ * X') * (C_ap * Real.sqrt (2 * X') * (lg (4 * Q * X')) ^ 2 + 1)
    let Eg := (N0 : ℝ) / y + 2 * Q * (4 + 8 * Real.pi * δ * X') *
      (C_ap * Real.sqrt ((N0 : ℝ) ^ 2 / y) * (lg (2 * Q * (N0 : ℝ))) ^ 2 +
        Real.sqrt ((N0 : ℝ) ^ 2 / y) * (2 * lg (N0 : ℝ) + 2))
    ‖(∫ ϑ in Mset X' U V ∩ Set.Ico 0 1,
        expSum (fBlock X') ϑ * expSum (gFun w X' y N0) ϑ *
          cexp (-2 * (Real.pi : ℂ) * Complex.I * ((N : ℤ) : ℂ) * (ϑ : ℂ))) -
      ∑ e ∈ Icc 1 M, (w.cstar e : ℂ) * (∑ d ∈ Icc 1 ⌊Q⌋₊, BdTerm d e N) *
        ∫ β in (-δ)..δ, TInt X' β * TeInt N0 e (qLoEff w e y N0 X') (qHiEff w e N0 X') β * eExp (-(N : ℝ) * β)‖ ≤
      2 * δ * Q ^ 2 * (4 * X' * (lg (N0 : ℝ) + 1) * Ef + 4 * X' * Eg) := by
  intro Q δ M Ef Eg
  have hX'exp : 2 * rexp 1 ≤ X' := by linarith [Real.exp_one_lt_d9]
  let F : ℝ → ℂ := fun ϑ => expSum (fBlock X') ϑ * expSum (gFun w X' y N0) ϑ * eExp (-(N : ℝ) * ϑ)
  have hFeq : (fun ϑ : ℝ => expSum (fBlock X') ϑ * expSum (gFun w X' y N0) ϑ *
      cexp (-2 * (Real.pi : ℂ) * Complex.I * ((N : ℤ) : ℂ) * (ϑ : ℂ))) = F := by
    ext ϑ; dsimp only [F]; refine congrArg (expSum (fBlock X') ϑ * expSum (gFun w X' y N0) ϑ * ·) ?_
    unfold eExp; congr 1; push_cast; ring
  rw [hFeq]
  have hFcont : Continuous F :=
    ((expSum_continuous (fBlock_support (by linarith))).mul (expSum_continuous (gFun_support w X' y N0))).mul
      (by unfold eExp; fun_prop)
  have hFper : ∀ ϑ : ℝ, F (ϑ + 1) = F ϑ := fun ϑ => by
    dsimp only [F]
    rw [expSum_add_one (fBlock_support (by linarith)), expSum_add_one (gFun_support w X' y N0)]
    refine congrArg (expSum (fBlock X') ϑ * expSum (gFun w X' y N0) ϑ * ·) ?_
    rw [mul_add, mul_one, show -(N : ℝ) = ((-(N : ℤ) : ℤ) : ℝ) by push_cast; ring, eExp_add_int]
  rw [major_arcs_integral_eq hQ1 hδ0 hdisj F hFcont hFper]
  let G : ℕ → ℕ → ℝ → ℂ := fun d a β =>
    (((μ d : ℂ) / (φ d : ℂ)) * TInt X' β) *
      (∑ e ∈ Icc 1 M, (w.cstar e : ℂ) * (((μ (d / Nat.gcd d e) : ℂ) / (φ (d / Nat.gcd d e) : ℂ)) *
        TeInt N0 e (qLoEff w e y N0 X') (qHiEff w e N0 X') β)) *
      eExp (-(N : ℝ) * ((a : ℝ) / (d : ℝ) + β))
  have hcontTe : ∀ e ∈ Icc 1 M, Continuous (TeInt N0 e (qLoEff w e y N0 X') (qHiEff w e N0 X')) := fun e he => by
    have he1 := (mem_Icc.mp he).1; have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
    have hhi_le : qHiEff w e N0 X' ≤ ((N0 : ℝ) - X' / 2) / (e : ℝ) := by unfold qHiEff; split_ifs; exacts [le_rfl, min_le_right _ _]
    have hlo_exp : rexp 1 ≤ qLoEff w e y N0 X' := by
      have : y ≤ qLoEff w e y N0 X' := (le_max_right _ _).trans (le_max_left _ _); linarith [Real.exp_one_lt_d9]
    have hhi_exp : rexp 1 ≤ (N0 : ℝ) - (e : ℝ) * qHiEff w e N0 X' := by
      linarith [(le_div_iff₀ hepos).mp hhi_le, Real.exp_one_lt_d9]
    exact continuous_TeInt he1 hlo_exp hhi_exp
  have hmain_id : (∑ d ∈ Icc 1 ⌊Q⌋₊, ∑ a ∈ (range d).filter (fun a => Nat.Coprime a d),
      ∫ β in (-δ)..δ, G d a β) =
      ∑ e ∈ Icc 1 M, (w.cstar e : ℂ) * (∑ d ∈ Icc 1 ⌊Q⌋₊, BdTerm d e N) *
        ∫ β in (-δ)..δ, TInt X' β * TeInt N0 e (qLoEff w e y N0 X') (qHiEff w e N0 X') β * eExp (-(N : ℝ) * β) := by
    have hinner : ∀ d ∈ Icc 1 ⌊Q⌋₊, ∀ a ∈ (range d).filter (fun a => Nat.Coprime a d),
        (∫ β in (-δ)..δ, G d a β) =
        ∑ e ∈ Icc 1 M, (w.cstar e : ℂ) * (((μ d : ℂ) / (φ d : ℂ)) * ((μ (d / Nat.gcd d e) : ℂ) / (φ (d / Nat.gcd d e) : ℂ)) *
          eExp (-((N : ℝ) * (a : ℝ) / (d : ℝ)))) *
          ∫ β in (-δ)..δ, TInt X' β * TeInt N0 e (qLoEff w e y N0 X') (qHiEff w e N0 X') β * eExp (-(N : ℝ) * β) := fun d _ a _ => by
      have hpt : ∀ β : ℝ, G d a β = ∑ e ∈ Icc 1 M,
          ((w.cstar e : ℂ) * (((μ d : ℂ) / (φ d : ℂ)) * ((μ (d / Nat.gcd d e) : ℂ) / (φ (d / Nat.gcd d e) : ℂ)) *
            eExp (-((N : ℝ) * (a : ℝ) / (d : ℝ))))) *
          (TInt X' β * TeInt N0 e (qLoEff w e y N0 X') (qHiEff w e N0 X') β * eExp (-(N : ℝ) * β)) := fun β => by
        dsimp only [G]; rw [mul_sum, sum_mul]
        refine sum_congr rfl fun e _ => ?_
        rw [show -(N : ℝ) * ((a : ℝ) / (d : ℝ) + β) = -((N : ℝ) * (a : ℝ) / (d : ℝ)) + (-(N : ℝ) * β) by ring, eExp_add]; ring
      simp_rw [hpt]
      rw [intervalIntegral_finset_sum_aux (Icc 1 M) (fun e β =>
        ((w.cstar e : ℂ) * (((μ d : ℂ) / (φ d : ℂ)) * ((μ (d / Nat.gcd d e) : ℂ) / (φ (d / Nat.gcd d e) : ℂ)) *
          eExp (-((N : ℝ) * (a : ℝ) / (d : ℝ))))) *
        (TInt X' β * TeInt N0 e (qLoEff w e y N0 X') (qHiEff w e N0 X') β * eExp (-(N : ℝ) * β))) (-δ) δ
        fun e he => (continuous_const.mul (((continuous_TInt X').mul (hcontTe e he)).mul (by unfold eExp; fun_prop))).intervalIntegrable _ _]
      exact sum_congr rfl fun e _ => intervalIntegral.integral_const_mul _ _
    calc (∑ d ∈ Icc 1 ⌊Q⌋₊, ∑ a ∈ (range d).filter (fun a => Nat.Coprime a d), ∫ β in (-δ)..δ, G d a β)
        = ∑ d ∈ Icc 1 ⌊Q⌋₊, ∑ a ∈ (range d).filter (fun a => Nat.Coprime a d), ∑ e ∈ Icc 1 M,
            (w.cstar e : ℂ) * (((μ d : ℂ) / (φ d : ℂ)) * ((μ (d / Nat.gcd d e) : ℂ) / (φ (d / Nat.gcd d e) : ℂ)) *
              eExp (-((N : ℝ) * (a : ℝ) / (d : ℝ)))) *
              ∫ β in (-δ)..δ, TInt X' β * TeInt N0 e (qLoEff w e y N0 X') (qHiEff w e N0 X') β * eExp (-(N : ℝ) * β) :=
          sum_congr rfl fun d hd => sum_congr rfl fun a ha => hinner d hd a ha
      _ = ∑ d ∈ Icc 1 ⌊Q⌋₊, ∑ e ∈ Icc 1 M, (w.cstar e : ℂ) * BdTerm d e N *
            ∫ β in (-δ)..δ, TInt X' β * TeInt N0 e (qLoEff w e y N0 X') (qHiEff w e N0 X') β * eExp (-(N : ℝ) * β) :=
          sum_congr rfl fun d hd => by
            rw [sum_comm]; refine sum_congr rfl fun e _ => ?_
            rw [← sum_mul, ← mul_sum, ← mul_sum, ramanujanSum_neg_eq (mem_Icc.mp hd).1 N]
            unfold BdTerm; ring
      _ = _ := by rw [sum_comm]; refine sum_congr rfl fun e _ => by rw [← sum_mul, ← mul_sum]
  rw [← hmain_id, ← sum_sub_distrib]
  have hterm : ∀ d ∈ Icc 1 ⌊Q⌋₊, ∀ a ∈ (range d).filter (fun a => Nat.Coprime a d),
      ‖(∫ β in (-δ)..δ, F ((a : ℝ) / (d : ℝ) + β)) - (∫ β in (-δ)..δ, G d a β)‖ ≤
      2 * δ * (4 * X' * (lg (N0 : ℝ) + 1) * Ef + 4 * X' * Eg) := fun d hd a ha => by
    have hd1 := (mem_Icc.mp hd).1
    have hdQ : (d : ℝ) ≤ Q := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hd).2
    have hcop : Nat.Coprime ((a : ℤ)).natAbs d := by simpa using (mem_filter.mp ha).2
    have hGcont : Continuous (G d a) :=
      ((continuous_const.mul (continuous_TInt X')).mul (continuous_finset_sum_aux (Icc 1 M)
        (fun e β => (w.cstar e : ℂ) * (((μ (d / Nat.gcd d e) : ℂ) / (φ (d / Nat.gcd d e) : ℂ)) *
          TeInt N0 e (qLoEff w e y N0 X') (qHiEff w e N0 X') β))
        fun e he => continuous_const.mul (continuous_const.mul (hcontTe e he)))).mul (by unfold eExp; fun_prop)
    have hFi : IntervalIntegrable (fun β : ℝ => F ((a : ℝ) / (d : ℝ) + β)) volume (-δ) δ :=
      (hFcont.comp (continuous_const.add continuous_id : Continuous fun β : ℝ => (a : ℝ) / (d : ℝ) + β)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hFi (hGcont.intervalIntegrable _ _)]
    have hpt : ∀ β ∈ Set.uIoc (-δ) δ, ‖F ((a : ℝ) / (d : ℝ) + β) - G d a β‖ ≤ 4 * X' * (lg (N0 : ℝ) + 1) * Ef + 4 * X' * Eg := fun β hβ => by
      rw [Set.uIoc_of_le (by linarith)] at hβ
      have hβle : |β| ≤ δ := abs_le.mpr ⟨hβ.1.le, hβ.2⟩
      set Sf := expSum (fBlock X') ((a : ℝ) / (d : ℝ) + β)
      set Sg := expSum (gFun w X' y N0) ((a : ℝ) / (d : ℝ) + β)
      set Sfm := ((μ d : ℂ) / (φ d : ℂ)) * TInt X' β
      set Sgm := ∑ e ∈ Icc 1 M, (w.cstar e : ℂ) * (((μ (d / Nat.gcd d e) : ℂ) / (φ (d / Nat.gcd d e) : ℂ)) *
        TeInt N0 e (qLoEff w e y N0 X') (qHiEff w e N0 X') β)
      have hid : F ((a : ℝ) / (d : ℝ) + β) - G d a β =
          ((Sf - Sfm) * Sgm + Sf * (Sg - Sgm)) * eExp (-(N : ℝ) * ((a : ℝ) / (d : ℝ) + β)) := by
        dsimp only [F, G, Sf, Sg, Sfm, Sgm]; ring
      rw [hid, norm_mul, norm_eExp, mul_one]
      have hSf_bd : ‖Sf‖ ≤ 4 * X' := norm_expSum_fBlock_le hX' _
      have hSgm_bd : ‖Sgm‖ ≤ 4 * X' * (lg (N0 : ℝ) + 1) := by
        calc ‖Sgm‖ ≤ ∑ e ∈ Icc 1 M, 4 * X' / (e : ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun e he => by
              have he1 := (mem_Icc.mp he).1; have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
              have hde1 : 1 ≤ d / Nat.gcd d e := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d e)) (Nat.gcd_pos_of_pos_left e (by omega))
              rw [norm_mul, norm_mul]
              have hc1 : ‖(w.cstar e : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact w.hc_bound e
              have hc2 : ‖((μ (d / Nat.gcd d e) : ℂ) / (φ (d / Nat.gcd d e) : ℂ))‖ ≤ 1 := norm_moebius_div_totient_le_one hde1
              have hc3 : ‖TeInt N0 e (qLoEff w e y N0 X') (qHiEff w e N0 X') β‖ ≤ 4 * X' / (e : ℝ) := by
                by_cases hord : qLoEff w e y N0 X' ≤ qHiEff w e N0 X'
                · have hhi_le : qHiEff w e N0 X' ≤ ((N0 : ℝ) - X' / 2) / (e : ℝ) := by unfold qHiEff; split_ifs; exacts [le_rfl, min_le_right _ _]
                  have hlo_ge : ((N0 : ℝ) - 4 * X') / (e : ℝ) ≤ qLoEff w e y N0 X' := (le_max_right _ _).trans (le_max_right _ _)
                  have hlo_exp : rexp 1 ≤ qLoEff w e y N0 X' := by
                    have : y ≤ qLoEff w e y N0 X' := (le_max_right _ _).trans (le_max_left _ _); linarith [Real.exp_one_lt_d9]
                  have hhi_exp : rexp 1 ≤ (N0 : ℝ) - (e : ℝ) * qHiEff w e N0 X' := by
                    linarith [(le_div_iff₀ hepos).mp hhi_le, Real.exp_one_lt_d9]
                  refine (norm_TeInt_le_len he1 hord hlo_exp hhi_exp β).trans ?_
                  have h1 : qHiEff w e N0 X' - qLoEff w e y N0 X' ≤ (((N0 : ℝ) - X' / 2) - ((N0 : ℝ) - 4 * X')) / (e : ℝ) := by rw [sub_div]; linarith
                  exact h1.trans (div_le_div_of_nonneg_right (by linarith) hepos.le)
                · unfold TeInt; simp only [hord, ↓reduceIte, norm_zero]; positivity
              calc ‖(w.cstar e : ℂ)‖ * (‖((μ (d / Nat.gcd d e) : ℂ) / (φ (d / Nat.gcd d e) : ℂ))‖ * ‖TeInt N0 e (qLoEff w e y N0 X') (qHiEff w e N0 X') β‖)
                  ≤ 1 * (1 * (4 * X' / (e : ℝ))) := mul_le_mul hc1 (mul_le_mul hc2 hc3 (norm_nonneg _) zero_le_one) (by positivity) zero_le_one
                _ = 4 * X' / (e : ℝ) := by ring)
          _ = 4 * X' * ∑ e ∈ Icc 1 M, (1 : ℝ) / (e : ℝ) := by rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
          _ ≤ 4 * X' * (lg (M : ℝ) + 1) := mul_le_mul_of_nonneg_left (harmonic_Icc_le M) (by linarith)
          _ ≤ 4 * X' * (lg (N0 : ℝ) + 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (by linarith)
              by_cases hM0 : M = 0
              · dsimp only [lg]; rw [hM0, Nat.cast_zero, Real.log_zero]
                linarith [Real.log_nonneg (show (1 : ℝ) ≤ (N0 : ℝ) by exact_mod_cast (show 1 ≤ N0 by omega))]
              · have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM0
                have hMle : (M : ℝ) ≤ (N0 : ℝ) := (Nat.floor_le (by positivity)).trans (div_le_self (by positivity) (by linarith))
                linarith [Real.log_le_log hMpos hMle]
      have hEf : ‖Sf - Sfm‖ ≤ Ef := by
        have h := Sf_major_arc_approx C_ap hCap hgrh (X' := X') (by linarith) hd1 (a : ℤ) hcop β
        push_cast at h
        refine h.trans (add_le_add ?_ ?_)
        · have hlg0 : 0 ≤ lg (2 * X') := Real.log_nonneg (by linarith)
          gcongr
        · have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          have hlg0 : 0 ≤ lg (4 * (d : ℝ) * X') := Real.log_nonneg (by nlinarith)
          have hlg_le : lg (4 * (d : ℝ) * X') ≤ lg (4 * Q * X') := Real.log_le_log (by positivity) (by nlinarith)
          gcongr
      have hEg : ‖Sg - Sgm‖ ≤ Eg := by
        have h := Sg_major_arc_approx C_ap hCap hgrh w hX'exp hy hN0 hd1 (by linarith) (a : ℤ) hcop β
        push_cast at h
        refine h.trans (add_le_add le_rfl ?_)
        have hlgN0 : 0 ≤ lg (N0 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N0 by omega))
        have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have hN02R : (2 : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hN0
        have hlg0 : 0 ≤ lg (2 * (d : ℝ) * (N0 : ℝ)) := Real.log_nonneg (by nlinarith)
        have hlg_le : lg (2 * (d : ℝ) * (N0 : ℝ)) ≤ lg (2 * Q * (N0 : ℝ)) := Real.log_le_log (by positivity) (by nlinarith)
        gcongr
      have hlgN0 : 0 ≤ lg (N0 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N0 by omega))
      calc ‖(Sf - Sfm) * Sgm + Sf * (Sg - Sgm)‖
          ≤ ‖Sf - Sfm‖ * ‖Sgm‖ + ‖Sf‖ * ‖Sg - Sgm‖ := (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ Ef * (4 * X' * (lg (N0 : ℝ) + 1)) + (4 * X') * Eg := by
            exact add_le_add (mul_le_mul hEf hSgm_bd (norm_nonneg _) (le_trans (norm_nonneg _) hEf))
              (mul_le_mul hSf_bd hEg (norm_nonneg _) (by linarith))
        _ = 4 * X' * (lg (N0 : ℝ) + 1) * Ef + 4 * X' * Eg := by ring
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [show δ - -δ = 2 * δ by ring, abs_of_pos (by linarith), mul_comm] at hbd
  calc ‖∑ d ∈ Icc 1 ⌊Q⌋₊, ((∑ a ∈ (range d).filter (fun a => Nat.Coprime a d), ∫ β in (-δ)..δ, F ((a : ℝ) / (d : ℝ) + β)) -
        (∑ a ∈ (range d).filter (fun a => Nat.Coprime a d), ∫ β in (-δ)..δ, G d a β))‖
      ≤ ∑ d ∈ Icc 1 ⌊Q⌋₊, ∑ a ∈ (range d).filter (fun a => Nat.Coprime a d),
          (2 * δ * (4 * X' * (lg (N0 : ℝ) + 1) * Ef + 4 * X' * Eg)) :=
        (norm_sum_le _ _).trans (sum_le_sum fun d hd => by
          rw [← sum_sub_distrib]; exact (norm_sum_le _ _).trans (sum_le_sum fun a ha => hterm d hd a ha))
    _ ≤ Q ^ 2 * (2 * δ * (4 * X' * (lg (N0 : ℝ) + 1) * Ef + 4 * X' * Eg)) := by
        simp_rw [sum_const, nsmul_eq_mul, ← sum_mul]
        have hlgN0 : 0 ≤ lg (N0 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N0 by omega))
        have hlg2X : 0 ≤ lg (2 * X') := Real.log_nonneg (by linarith)
        have hEf0 : 0 ≤ Ef := by dsimp only [Ef]; positivity
        have hEg0 : 0 ≤ Eg := by dsimp only [Eg]; positivity
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (∑ d ∈ Icc 1 ⌊Q⌋₊, (((range d).filter (fun a => Nat.Coprime a d)).card : ℝ))
            ≤ ∑ _d ∈ Icc 1 ⌊Q⌋₊, Q := sum_le_sum fun d hd => by
              have h1 : ((range d).filter (fun a => Nat.Coprime a d)).card ≤ d := (card_filter_le _ _).trans_eq (card_range d)
              exact (by exact_mod_cast h1 : _ ≤ (d : ℝ)).trans ((Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hd).2)
          _ = (⌊Q⌋₊ : ℝ) * Q := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          _ ≤ Q * Q := mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (by linarith)
          _ = Q ^ 2 := by ring
    _ = _ := by ring

end
end MAM
end KcAAS
