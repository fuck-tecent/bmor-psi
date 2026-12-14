import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Exit

namespace LargeBaseDigits.Sieving

open scoped BigOperators
open Finset Filter Maynard2019PrimesMissingDecimalDigit

section MasterTypeISetBound

private lemma prod_primeIco_pos_and_rough {z₀ z₁ : ℕ} {S : Finset ℕ} (hS : S ⊆ primeIco z₀ z₁) :
    1 ≤ ∏ q ∈ S, q ∧ isRough z₀ (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨le_rfl, isRough_one z₀⟩
  | @insert a s has ih =>
    have ha := Finset.mem_filter.mp (hS (Finset.mem_insert_self a s))
    have hs := ih (fun q hq => hS (Finset.mem_insert_of_mem hq))
    rw [Finset.prod_insert has]
    exact ⟨Nat.mul_pos ha.2.one_le hs.1,
      isRough_mul (prime_isRough_of_ge ha.2 (Finset.mem_Ico.mp ha.1).1) hs.2⟩

theorem eventually_typeI_set_siftSum_le (cfg : Profile)
    {ε C_D : ℝ} (hε : 0 < ε) (hCD : 1 ≤ C_D) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k → ∀ (hX : 2 ^ 40 ≤ cfg.radix ^ k),
      let C := maynardDecimalCutoffs (cfg.radix ^ k) hX
      ∀ (D : Finset ℕ),
        (∀ d ∈ D, 1 ≤ d ∧ d < C.z₆ ∧ isRough C.z₁ d) →
        (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) ≤ C_D →
        |∑ d ∈ D, siftSum (cfg.weight k) C.X d C.z₁| ≤
          ((1 / (10 : ℝ) ^ 10) * (450 * C_D) + ε) * (cfg.mass k / (k : ℝ)) := by
  obtain ⟨K_cut, _, hK_cut⟩ := maynardDecimalCutoffs_eventually_bounds cfg
  obtain ⟨K_pi, _, hK_pi⟩ := eventually_primeIco_inv_bounds cfg
  obtain ⟨K_sm, _, hK_sm⟩ := harmanWeight_small_d_sum_le cfg (ε := ε / 8) (C_w := 1) (by positivity) (by norm_num)
  obtain ⟨K_eng, _, hK_eng⟩ := typeII_uncoupled_siftSet_le cfg
    (ε := ε / 8) (C_w := 1) (C_mult := 1) (C_UV := C_D)
    (by positivity) le_rfl le_rfl hCD
  obtain ⟨K_br, hK_br⟩ := brun_harmanWeight_sum_le cfg
  obtain ⟨K_ex, _, hK_ex⟩ := eventually_typeI_exit_leaves_le cfg
    (ε := ε / 2) (C_U := 450 * C_D) (by positivity) (by linarith)
  set K_tail : ℕ := max (Nat.ceil (8 / ε) + 1) 500000
  refine ⟨max (max (max K_cut K_pi) (max K_sm K_eng)) (max (max K_br K_ex) K_tail),
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun k hk hX => ?_⟩
  intro C D hD hD_inv
  have hk_cut : K_cut ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hk)
  have hk_pi : K_pi ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hk)
  have hk_sm : K_sm ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hk)
  have hk_eng : K_eng ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hk)
  have hk_br : K_br ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hk)
  have hk_ex : K_ex ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hk)
  have hk_tail : K_tail ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
  have hk500 : 500000 ≤ k := le_trans (le_max_right _ _) hk_tail
  have hk_eps : 8 / ε ≤ (k : ℝ) := by
    have h1 : (Nat.ceil (8 / ε) : ℝ) ≤ (k : ℝ) := by
      have hnat : Nat.ceil (8 / ε) ≤ k := le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) hk_tail)
      exact_mod_cast hnat
    exact (Nat.le_ceil _).trans h1
  have hmass_div : 0 ≤ cfg.mass k / (k : ℝ) := div_nonneg (cfg.pos k).le (Nat.cast_nonneg k)
  set X : ℝ := ((cfg.radix ^ k : ℕ) : ℝ)
  set z₀ : ℕ := ⌊X ^ ((1 : ℝ) / 2000)⌋₊
  have hCX : C.X = cfg.radix ^ k := rfl
  have hX1 : 1 ≤ X := by
    dsimp only [X]
    exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 2 ^ 40) hX)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hcut := hK_cut k hk_cut hX
  have hz₀_lo : X ^ ((1 : ℝ) / 2500) ≤ (z₀ : ℝ) := hcut.1
  have hz₀_lt_z1 : z₀ < C.z₁ := hcut.2.2.1
  have hz1_lo : X ^ ((1 : ℝ) / 2500) ≤ (C.z₁ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans hcut.2.2.2.1
  have hz2_lo : X ^ ((36005 : ℝ) / 100000) ≤ (C.z₂ : ℝ) := hcut.2.2.2.2.2.2.1
  have hz3_hi : (C.z₃ : ℝ) ≤ X ^ ((42495 : ℝ) / 100000) := hcut.2.2.2.2.2.2.2.2.2.1
  have hz5_lo : X ^ ((57505 : ℝ) / 100000) ≤ (C.z₅ : ℝ) := hcut.2.2.2.2.2.2.2.2.2.2.1
  have hz5_hi : (C.z₅ : ℝ) ≤ X ^ ((5751 : ℝ) / 10000) := hcut.2.2.2.2.2.2.2.2.2.2.2.1
  have hz6_hi : (C.z₆ : ℝ) ≤ X ^ ((63991 : ℝ) / 100000) := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hz51 : C.z₅ * C.z₁ ≤ C.z₆ := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hz1_eq_C : C.z₁ = ⌊X ^ ((648 : ℝ) / 10000)⌋₊ := by
    dsimp [C, maynardDecimalCutoffs, maynardParamCutoffs, X]; congr 2; norm_num
  have hsum_z0_z1 : ∑ p ∈ primeIco z₀ C.z₁, (1 : ℝ) / (p : ℝ) ≤ 6 := by
    rw [hz1_eq_C]; exact (hK_pi k hk_pi).2.2
  have hpowerset_le : ∑ S ∈ (primeIco z₀ C.z₁).powerset, (1 : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ) ≤ 450 :=
    (sum_powerset_prod_inv_le_exp (primeIco z₀ C.z₁)).trans
      ((Real.exp_le_exp.mpr hsum_z0_z1).trans exp_six_le_450)
  rw [hCX]

  set D_II := D.filter (inTypeII C)
  set D_rem := D.filter (fun d => ¬ inTypeII C d)
  rw [sum_split_pred D (inTypeII C)]

  have hDII_bd : |∑ d ∈ D_II, siftSum (cfg.weight k) (cfg.radix ^ k) d C.z₁| ≤
      (3 * ε / 8) * (cfg.mass k / (k : ℝ)) := by
    have hsplit_II : ∑ d ∈ D_II, siftSum (cfg.weight k) (cfg.radix ^ k) d C.z₁ =
        (∑ d ∈ D_II, (1 : ℝ) * cfg.weight k d) +
        (∑ d ∈ D_II.filter (fun d => d < C.z₃),
          ∑ n ∈ (siftSet (cfg.radix ^ k) d C.z₁).erase 1, cfg.weight k (d * n)) +
        (∑ d ∈ D_II.filter (fun d => ¬ d < C.z₃),
          ∑ n ∈ (siftSet (cfg.radix ^ k) d C.z₁).erase 1, cfg.weight k (d * n)) := by
      have h1 : ∑ d ∈ D_II, siftSum (cfg.weight k) (cfg.radix ^ k) d C.z₁ =
          (∑ d ∈ D_II, cfg.weight k d) +
          (∑ d ∈ D_II, ∑ n ∈ (siftSet (cfg.radix ^ k) d C.z₁).erase 1, cfg.weight k (d * n)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdD := (Finset.mem_filter.mp hd).1
        have hdX : d < cfg.radix ^ k := (hD d hdD).2.1.trans_le C.h6X
        have hsp := siftSum_split_cutoff (cfg.weight k) (hD d hdD).1 (le_refl C.z₁) (X := cfg.radix ^ k)
        simp only [hdX, ↓reduceIte, sdiff_self, Finset.bot_eq_empty, Finset.erase_empty, Finset.sum_empty, add_zero] at hsp
        exact hsp
      have h2 := sum_split_pred D_II (fun d => d < C.z₃)
        (fun d => ∑ n ∈ (siftSet (cfg.radix ^ k) d C.z₁).erase 1, cfg.weight k (d * n))
      rw [h1, h2]
      simp only [one_mul]; ring
    have hpow_sm := typeI_rpow_lt_small_cutoff cfg hk500
    have hn1_bd : |∑ d ∈ D_II, (1 : ℝ) * cfg.weight k d| ≤ (ε / 8) * (cfg.mass k / (k : ℝ)) := by
      refine hK_sm k hk_sm D_II (fun _ => 1) fun d hd => ⟨?_, by norm_num⟩
      have hd6 : (d : ℝ) < X ^ ((9 : ℝ) / 10) :=
        (by exact_mod_cast (hD d (Finset.mem_filter.mp hd).1).2.1 : (d : ℝ) < (C.z₆ : ℝ)).trans_le
          (hz6_hi.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)))
      exact_mod_cast (hd6.trans hpow_sm)
    have hsub_eng : ∀ (U' : Finset ℕ), U' ⊆ D_II →
        ((∀ u ∈ U', X ^ ((36005 : ℝ) / 100000) ≤ (u : ℝ) ∧ (u : ℝ) ≤ X ^ ((42495 : ℝ) / 100000)) ∨
         (∀ u ∈ U', X ^ ((57505 : ℝ) / 100000) ≤ (u : ℝ) ∧ (u : ℝ) ≤ X ^ ((63991 : ℝ) / 100000))) →
        |∑ d ∈ U', ∑ n ∈ (siftSet (cfg.radix ^ k) d C.z₁).erase 1, cfg.weight k (d * n)| ≤
        (ε / 8) * (cfg.mass k / (k : ℝ)) := by
      intro U' hU' hrange
      have hrew : ∑ d ∈ U', ∑ n ∈ (siftSet (cfg.radix ^ k) d C.z₁).erase 1, cfg.weight k (d * n) =
          ∑ u ∈ U', ∑ v ∈ ({1} : Finset ℕ),
            ∑ n ∈ (siftSet (cfg.radix ^ k) (u * v) C.z₁).erase 1, (1 : ℝ) * (1 : ℝ) * cfg.weight k (u * v * n) := by
        refine Finset.sum_congr rfl fun u _ => by simp
      rw [hrew]
      have hinv' : ∑ u ∈ U', (1 : ℝ) / (u : ℝ) ≤ C_D :=
        (Finset.sum_le_sum_of_subset_of_nonneg (hU'.trans (Finset.filter_subset _ _))
          fun _ _ _ => by positivity).trans hD_inv
      refine hK_eng k hk_eng C.z₁ C.z₁ U' {1} (fun _ => 1) (fun _ => 1) hz1_lo le_rfl hrange ?_ ?_ ?_ ?_ ?_
      · intro u hu; have huD := (Finset.mem_filter.mp (hU' hu)).1
        exact ⟨(hD u huD).1, (hD u huD).2.2, by norm_num⟩
      · intro v hv; rcases Finset.mem_singleton.mp hv with rfl; exact ⟨le_rfl, isRough_one C.z₁, by norm_num⟩
      · intro m _
        calc ∑ _v ∈ ({1} : Finset ℕ).filter (fun v => v ∣ m ∧ 2 ≤ m / v ∧ isRough C.z₁ (m / v)), |(1 : ℝ)|
            ≤ ∑ _v ∈ ({1} : Finset ℕ), (1 : ℝ) :=
              (Finset.sum_le_sum fun _ _ => by norm_num).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by norm_num)
          _ = 1 := by simp
      · simpa using hinv'
      · simpa using hCD
    have hlo_bd := hsub_eng (D_II.filter (fun d => d < C.z₃)) (Finset.filter_subset _ _) (Or.inl fun u hu => by
      have huII := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have hlt3 := (Finset.mem_filter.mp hu).2
      have h35 : C.z₃ ≤ C.z₅ := le_trans C.h34 C.h45
      rcases huII with ⟨h2, _⟩ | ⟨h5, _⟩
      · exact ⟨hz2_lo.trans (by exact_mod_cast h2), (by exact_mod_cast hlt3.le : (u : ℝ) ≤ (C.z₃ : ℝ)).trans hz3_hi⟩
      · exact absurd (le_trans h35 h5) (not_le.mpr hlt3))
    have hhi_bd := hsub_eng (D_II.filter (fun d => ¬ d < C.z₃)) (Finset.filter_subset _ _) (Or.inr fun u hu => by
      have huII := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have hge3 := not_lt.mp (Finset.mem_filter.mp hu).2
      rcases huII with ⟨_, h3⟩ | ⟨h5, h6⟩
      · exact absurd h3 (not_lt.mpr hge3)
      · exact ⟨hz5_lo.trans (by exact_mod_cast h5), (by exact_mod_cast h6.le : (u : ℝ) ≤ (C.z₆ : ℝ)).trans hz6_hi⟩)
    rw [hsplit_II]
    have htri : ∀ x y z : ℝ, |x + y + z| ≤ |x| + |y| + |z| := fun x y z =>
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hfin : (ε / 8) * (cfg.mass k / (k : ℝ)) + (ε / 8) * (cfg.mass k / (k : ℝ)) +
        (ε / 8) * (cfg.mass k / (k : ℝ)) = (3 * ε / 8) * (cfg.mass k / (k : ℝ)) := by ring
    exact ((htri _ _ _).trans (add_le_add (add_le_add hn1_bd hlo_bd) hhi_bd)).trans_eq hfin

  set P_brun := D_rem.sigma (fun d => (primeIco z₀ C.z₁).powerset.filter (isBrunLeaf C d))
  set P_exit := D_rem.sigma (fun d => (primeIco z₀ C.z₁).powerset.filter (isExitLeaf C d))
  have htree_sum : ∑ d ∈ D_rem, siftSum (cfg.weight k) (cfg.radix ^ k) d C.z₁ =
      (∑ x ∈ P_brun, (-1 : ℝ) ^ x.2.card * siftSum (cfg.weight k) (cfg.radix ^ k) (x.1 * ∏ q ∈ x.2, q) z₀) +
      (∑ x ∈ P_exit, (-1 : ℝ) ^ x.2.card * siftSum (cfg.weight k) (cfg.radix ^ k) (x.1 * ∏ q ∈ x.2, q) (finsetMin x.2)) := by
    dsimp only [P_brun, P_exit]
    rw [Finset.sum_sigma, Finset.sum_sigma, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdD := (Finset.mem_filter.mp hd).1
    have hd_not := (Finset.mem_filter.mp hd).2
    exact buchstab_tree_identity C (cfg.weight k) (cfg.radix ^ k) z₀ C.z₁ d (hD d hdD).1 hz₀_lt_z1.le hd_not

  have hbrun_bd :
      |∑ x ∈ P_brun, (-1 : ℝ) ^ x.2.card * siftSum (cfg.weight k) (cfg.radix ^ k) (x.1 * ∏ q ∈ x.2, q) z₀| ≤
      ((1 / (10 : ℝ) ^ 10) * (450 * C_D) + ε / 8) * (cfg.mass k / (k : ℝ)) := by
    let c_brun : ℕ → ℝ := fun u =>
      ∑ x ∈ P_brun.filter (fun x => x.1 * ∏ q ∈ x.2, q = u), (-1 : ℝ) ^ x.2.card
    have hPbrun_props : ∀ x ∈ P_brun,
        1 ≤ x.1 * ∏ q ∈ x.2, q ∧ x.1 * ∏ q ∈ x.2, q ≤ C.z₅ ∧ isRough z₀ (x.1 * ∏ q ∈ x.2, q) := by
      intro ⟨d, S⟩ hx
      rcases Finset.mem_sigma.mp hx with ⟨hd, hS⟩
      have hdD := (Finset.mem_filter.mp hd).1
      have hd_not := (Finset.mem_filter.mp hd).2
      have hSsub : S ⊆ primeIco z₀ C.z₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hSbr : isBrunLeaf C d S := (Finset.mem_filter.mp hS).2
      have hd5 : d < C.z₅ := by
        by_contra hge
        exact hd_not (Or.inr ⟨not_lt.mp hge, (hD d hdD).2.1⟩)
      have hpr := prod_primeIco_pos_and_rough hSsub
      exact ⟨Nat.mul_pos (hD d hdD).1 hpr.1,
        (isBrunLeaf_prod_lt_z5 hz51 hd5 hSsub hSbr).le,
        isRough_mul (isRough_of_le hz₀_lt_z1.le (hD d hdD).2.2) hpr.2⟩
    have hmaps_brun : ∀ x ∈ P_brun, x.1 * ∏ q ∈ x.2, q ∈ Finset.Icc 1 C.z₅ := fun x hx =>
      Finset.mem_Icc.mpr ⟨(hPbrun_props x hx).1, (hPbrun_props x hx).2.1⟩
    have hrew_brun :
        ∑ x ∈ P_brun, (-1 : ℝ) ^ x.2.card * siftSum (cfg.weight k) (cfg.radix ^ k) (x.1 * ∏ q ∈ x.2, q) z₀ =
        ∑ u ∈ Finset.Icc 1 C.z₅, c_brun u * siftSum (cfg.weight k) (cfg.radix ^ k) u z₀ := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_brun]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [c_brun]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    have hfib_card : ∀ u : ℕ, (P_brun.filter (fun x => x.1 * ∏ q ∈ x.2, q = u)).card ≤ 1 := by
      intro u
      refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ => ?_
      rcases x₁ with ⟨d₁, S₁⟩; rcases x₂ with ⟨d₂, S₂⟩
      have hx₁' := Finset.mem_filter.mp hx₁; have hx₂' := Finset.mem_filter.mp hx₂
      rcases Finset.mem_sigma.mp hx₁'.1 with ⟨hd₁, hS₁⟩
      rcases Finset.mem_sigma.mp hx₂'.1 with ⟨hd₂, hS₂⟩
      have hd₁D := (Finset.mem_filter.mp hd₁).1; have hd₂D := (Finset.mem_filter.mp hd₂).1
      have ⟨hd_eq, hS_eq⟩ := mul_prod_inj_of_isRough
        (hD d₁ hd₁D).1 (hD d₁ hd₁D).2.2 (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1)
        (hD d₂ hd₂D).1 (hD d₂ hd₂D).2.2 (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1)
        (hx₁'.2.trans hx₂'.2.symm)
      exact Sigma.ext hd_eq (heq_of_eq hS_eq)
    have hc_bd : ∀ u ∈ Finset.Icc 1 C.z₅, |c_brun u| ≤ 1 := by
      intro u _
      dsimp only [c_brun]
      calc |∑ x ∈ P_brun.filter (fun x => x.1 * ∏ q ∈ x.2, q = u), (-1 : ℝ) ^ x.2.card|
          ≤ ∑ x ∈ P_brun.filter (fun x => x.1 * ∏ q ∈ x.2, q = u), |(-1 : ℝ) ^ x.2.card| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ((P_brun.filter (fun x => x.1 * ∏ q ∈ x.2, q = u)).card : ℝ) := by
            simp only [abs_pow, abs_neg, abs_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ 1 := by exact_mod_cast hfib_card u
    have hc_rough : ∀ u ∈ Finset.Icc 1 C.z₅, c_brun u ≠ 0 → isRough z₀ u := by
      intro u _ hne
      by_contra hnr
      apply hne
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' := Finset.mem_filter.mp hx
      exact absurd (hx'.2 ▸ (hPbrun_props x hx'.1).2.2) hnr
    have hinv_brun : ∑ u ∈ Finset.Icc 1 C.z₅, |c_brun u| / (u : ℝ) ≤ 450 * C_D := by
      have hstep1 : ∑ u ∈ Finset.Icc 1 C.z₅, |c_brun u| / (u : ℝ) ≤
          ∑ x ∈ P_brun, (1 : ℝ) / ((x.1 * ∏ q ∈ x.2, q : ℕ) : ℝ) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps_brun]
        refine Finset.sum_le_sum fun u _ => ?_
        dsimp only [c_brun]
        calc |∑ x ∈ P_brun.filter (fun x => x.1 * ∏ q ∈ x.2, q = u), (-1 : ℝ) ^ x.2.card| / (u : ℝ)
            ≤ (∑ x ∈ P_brun.filter (fun x => x.1 * ∏ q ∈ x.2, q = u), |(-1 : ℝ) ^ x.2.card|) / (u : ℝ) :=
              div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ = ∑ x ∈ P_brun.filter (fun x => x.1 * ∏ q ∈ x.2, q = u), (1 : ℝ) / (u : ℝ) := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by simp
          _ = ∑ x ∈ P_brun.filter (fun x => x.1 * ∏ q ∈ x.2, q = u), (1 : ℝ) / ((x.1 * ∏ q ∈ x.2, q : ℕ) : ℝ) :=
              Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      refine hstep1.trans ?_
      dsimp only [P_brun]
      rw [Finset.sum_sigma]
      have hle_prod :
          ∑ d ∈ D_rem, ∑ S ∈ (primeIco z₀ C.z₁).powerset.filter (isBrunLeaf C d),
            (1 : ℝ) / ((d * ∏ q ∈ S, q : ℕ) : ℝ) ≤
          (∑ d ∈ D_rem, (1 : ℝ) / (d : ℝ)) *
          (∑ S ∈ (primeIco z₀ C.z₁).powerset, (1 : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun d _ => ?_
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans_eq ?_
        refine Finset.sum_congr rfl fun S _ => by rw [Nat.cast_mul]; ring
      have hDrem_inv : ∑ d ∈ D_rem, (1 : ℝ) / (d : ℝ) ≤ C_D :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans hD_inv
      calc ∑ d ∈ D_rem, ∑ S ∈ (primeIco z₀ C.z₁).powerset.filter (isBrunLeaf C d),
              (1 : ℝ) / ((d * ∏ q ∈ S, q : ℕ) : ℝ)
          ≤ (∑ d ∈ D_rem, (1 : ℝ) / (d : ℝ)) *
              (∑ S ∈ (primeIco z₀ C.z₁).powerset, (1 : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ)) := hle_prod
        _ ≤ C_D * 450 := mul_le_mul hDrem_inv hpowerset_le (Finset.sum_nonneg fun _ _ => by positivity) (by linarith only [hCD])
        _ = 450 * C_D := by ring
    have hz5_le : (C.z₅ : ℝ) ≤ X ^ ((576 : ℝ) / 1000) :=
      hz5_hi.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
    rw [hrew_brun]
    have hbr := hK_br k hk_br C.z₅ 1 c_brun zero_le_one hz5_le hc_bd hc_rough
    refine hbr.trans ?_
    have hk_sq_le : (1 : ℝ) / (k : ℝ) ^ 2 ≤ ε / 8 := by
      have hm := (div_le_iff₀ hε).mp hk_eps
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      have hksq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk1]
      rw [div_le_iff₀ (sq_pos_of_pos hkpos)]
      nlinarith only [hm, hksq, hε]
    have hterm1 : (1 / (10 : ℝ) ^ 10) * (cfg.mass k / (k : ℝ)) * (∑ u ∈ Finset.Icc 1 C.z₅, |c_brun u| / (u : ℝ)) ≤
        ((1 / (10 : ℝ) ^ 10) * (450 * C_D)) * (cfg.mass k / (k : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hinv_brun (show 0 ≤ (1 / (10 : ℝ) ^ 10) * (cfg.mass k / (k : ℝ)) from
        mul_nonneg (by positivity) hmass_div)
      exact h1.trans_eq (by ring)
    have hterm2 : 1 * cfg.mass k / (k : ℝ) ^ 3 ≤ (ε / 8) * (cfg.mass k / (k : ℝ)) := by
      have hrew2 : 1 * cfg.mass k / (k : ℝ) ^ 3 = ((1 : ℝ) / (k : ℝ) ^ 2) * (cfg.mass k / (k : ℝ)) := by ring
      rw [hrew2]
      exact mul_le_mul_of_nonneg_right hk_sq_le hmass_div
    exact (add_le_add hterm1 hterm2).trans_eq (by ring)

  have hexit_bd :
      |∑ x ∈ P_exit, (-1 : ℝ) ^ x.2.card * siftSum (cfg.weight k) (cfg.radix ^ k) (x.1 * ∏ q ∈ x.2, q) (finsetMin x.2)| ≤
      (ε / 2) * (cfg.mass k / (k : ℝ)) := by
    set U_exit : Finset ℕ := P_exit.image (fun x => x.1 * ∏ q ∈ x.2, q)
    let α_exit : ℕ → ℝ := fun u =>
      ∑ x ∈ P_exit.filter (fun x => x.1 * ∏ q ∈ x.2, q = u), (-1 : ℝ) ^ x.2.card
    have hPexit_min : ∀ x ∈ P_exit, (x.1 * ∏ q ∈ x.2, q).minFac = finsetMin x.2 := by
      intro ⟨d, S⟩ hx
      rcases Finset.mem_sigma.mp hx with ⟨hd, hS⟩
      have hdD := (Finset.mem_filter.mp hd).1
      exact minFac_mul_prod_eq_finsetMin (hD d hdD).1 (hD d hdD).2.2
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) (Finset.mem_filter.mp hS).2.1
    have hrew_exit :
        ∑ x ∈ P_exit, (-1 : ℝ) ^ x.2.card * siftSum (cfg.weight k) (cfg.radix ^ k) (x.1 * ∏ q ∈ x.2, q) (finsetMin x.2) =
        ∑ u ∈ U_exit, α_exit u * siftSum (cfg.weight k) (cfg.radix ^ k) u u.minFac := by
      have hmaps_ex : ∀ x ∈ P_exit, x.1 * ∏ q ∈ x.2, q ∈ U_exit := fun x hx => Finset.mem_image_of_mem _ hx
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_ex]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [α_exit]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_filter.mp hx
      rw [← hPexit_min x hx'.1, hx'.2]
    have hfib_exit : ∀ u : ℕ, (P_exit.filter (fun x => x.1 * ∏ q ∈ x.2, q = u)).card ≤ 1 := by
      intro u
      refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ => ?_
      rcases x₁ with ⟨d₁, S₁⟩; rcases x₂ with ⟨d₂, S₂⟩
      have hx₁' := Finset.mem_filter.mp hx₁; have hx₂' := Finset.mem_filter.mp hx₂
      rcases Finset.mem_sigma.mp hx₁'.1 with ⟨hd₁, hS₁⟩
      rcases Finset.mem_sigma.mp hx₂'.1 with ⟨hd₂, hS₂⟩
      have hd₁D := (Finset.mem_filter.mp hd₁).1; have hd₂D := (Finset.mem_filter.mp hd₂).1
      have ⟨hd_eq, hS_eq⟩ := mul_prod_inj_of_isRough
        (hD d₁ hd₁D).1 (hD d₁ hd₁D).2.2 (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1)
        (hD d₂ hd₂D).1 (hD d₂ hd₂D).2.2 (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1)
        (hx₁'.2.trans hx₂'.2.symm)
      exact Sigma.ext hd_eq (heq_of_eq hS_eq)
    have hU_spec : ∀ u ∈ U_exit, inTypeII C u ∧ isRough z₀ u ∧ u.minFac ∈ primeIco z₀ C.z₁ ∧ |α_exit u| ≤ 1 := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨d, S⟩, hx, rfl⟩
      rcases Finset.mem_sigma.mp hx with ⟨hd, hS⟩
      have hdD := (Finset.mem_filter.mp hd).1
      have hSsub : S ⊆ primeIco z₀ C.z₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hSex : isExitLeaf C d S := (Finset.mem_filter.mp hS).2
      have hpr := prod_primeIco_pos_and_rough hSsub
      have hmin_mem : (d * ∏ q ∈ S, q).minFac ∈ primeIco z₀ C.z₁ := by
        rw [hPexit_min ⟨d, S⟩ hx, finsetMin_eq_min' hSex.1]
        exact hSsub (Finset.min'_mem S hSex.1)
      have hα_le : |α_exit (d * ∏ q ∈ S, q)| ≤ 1 := by
        dsimp only [α_exit]
        calc |∑ x ∈ P_exit.filter (fun x => x.1 * ∏ q ∈ x.2, q = d * ∏ q ∈ S, q), (-1 : ℝ) ^ x.2.card|
            ≤ ∑ x ∈ P_exit.filter (fun x => x.1 * ∏ q ∈ x.2, q = d * ∏ q ∈ S, q), |(-1 : ℝ) ^ x.2.card| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ((P_exit.filter (fun x => x.1 * ∏ q ∈ x.2, q = d * ∏ q ∈ S, q)).card : ℝ) := by
              simp only [abs_pow, abs_neg, abs_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ 1 := by exact_mod_cast hfib_exit (d * ∏ q ∈ S, q)
      exact ⟨hSex.2.2.2, isRough_mul (isRough_of_le hz₀_lt_z1.le (hD d hdD).2.2) hpr.2, hmin_mem, hα_le⟩
    have hU_inv : ∑ u ∈ U_exit, (1 : ℝ) / (u : ℝ) ≤ 450 * C_D := by
      have hinj : Set.InjOn (fun x : Σ _ : ℕ, Finset ℕ => x.1 * ∏ q ∈ x.2, q) (P_exit : Set (Σ _ : ℕ, Finset ℕ)) := by
        intro x₁ hx₁ x₂ hx₂ heq
        rcases x₁ with ⟨d₁, S₁⟩; rcases x₂ with ⟨d₂, S₂⟩
        rcases Finset.mem_sigma.mp hx₁ with ⟨hd₁, hS₁⟩
        rcases Finset.mem_sigma.mp hx₂ with ⟨hd₂, hS₂⟩
        have hd₁D := (Finset.mem_filter.mp hd₁).1; have hd₂D := (Finset.mem_filter.mp hd₂).1
        have ⟨hd_eq, hS_eq⟩ := mul_prod_inj_of_isRough
          (hD d₁ hd₁D).1 (hD d₁ hd₁D).2.2 (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1)
          (hD d₂ hd₂D).1 (hD d₂ hd₂D).2.2 (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1) heq
        exact Sigma.ext hd_eq (heq_of_eq hS_eq)
      dsimp only [U_exit]
      rw [Finset.sum_image hinj]
      dsimp only [P_exit]
      rw [Finset.sum_sigma]
      have hle_prod :
          ∑ d ∈ D_rem, ∑ S ∈ (primeIco z₀ C.z₁).powerset.filter (isExitLeaf C d),
            (1 : ℝ) / ((d * ∏ q ∈ S, q : ℕ) : ℝ) ≤
          (∑ d ∈ D_rem, (1 : ℝ) / (d : ℝ)) *
          (∑ S ∈ (primeIco z₀ C.z₁).powerset, (1 : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun d _ => ?_
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans_eq ?_
        refine Finset.sum_congr rfl fun S _ => by rw [Nat.cast_mul]; ring
      have hDrem_inv : ∑ d ∈ D_rem, (1 : ℝ) / (d : ℝ) ≤ C_D :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans hD_inv
      calc ∑ d ∈ D_rem, ∑ S ∈ (primeIco z₀ C.z₁).powerset.filter (isExitLeaf C d),
              (1 : ℝ) / ((d * ∏ q ∈ S, q : ℕ) : ℝ)
          ≤ (∑ d ∈ D_rem, (1 : ℝ) / (d : ℝ)) *
              (∑ S ∈ (primeIco z₀ C.z₁).powerset, (1 : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ)) := hle_prod
        _ ≤ C_D * 450 := mul_le_mul hDrem_inv hpowerset_le (Finset.sum_nonneg fun _ _ => by positivity) (by linarith only [hCD])
        _ = 450 * C_D := by ring
    rw [hrew_exit]
    exact hK_ex k hk_ex hX U_exit α_exit hU_spec hU_inv

  rw [htree_sum]
  have htri : ∀ x y z : ℝ, |x + (y + z)| ≤ |x| + |y| + |z| := fun x y z =>
    (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans_eq (by ring))
  have hfin : (3 * ε / 8) * (cfg.mass k / (k : ℝ)) +
      ((1 / (10 : ℝ) ^ 10) * (450 * C_D) + ε / 8) * (cfg.mass k / (k : ℝ)) +
      (ε / 2) * (cfg.mass k / (k : ℝ)) =
      ((1 / (10 : ℝ) ^ 10) * (450 * C_D) + ε) * (cfg.mass k / (k : ℝ)) := by ring
  exact ((htri _ _ _).trans (add_le_add (add_le_add hDII_bd hbrun_bd) hexit_bd)).trans_eq hfin

end MasterTypeISetBound

section HarmanTypeIClosure

private lemma mul_injOn_ordered_primes {S : Finset (ℕ × ℕ)}
    (hS : ∀ x ∈ S, x.1.Prime ∧ x.2.Prime ∧ x.2 < x.1) :
    Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (S : Set (ℕ × ℕ)) := by
  intro x₁ hx₁ x₂ hx₂ heq
  rcases x₁ with ⟨p₁, q₁⟩; rcases x₂ with ⟨p₂, q₂⟩
  dsimp only at heq
  rcases hS (p₁, q₁) hx₁ with ⟨hp₁, hq₁, hlt₁⟩
  rcases hS (p₂, q₂) hx₂ with ⟨hp₂, hq₂, hlt₂⟩
  have hm1 : (p₁ * q₁).minFac = q₁ := by
    rw [mul_comm]; exact minFac_mul_of_isRough hq₁ hp₁.one_le (prime_isRough_of_ge hp₁ hlt₁.le)
  have hm2 : (p₂ * q₂).minFac = q₂ := by
    rw [mul_comm]; exact minFac_mul_of_isRough hq₂ hp₂.one_le (prime_isRough_of_ge hp₂ hlt₂.le)
  have hq_eq : q₁ = q₂ := by rw [← hm1, heq, hm2]
  subst hq_eq
  have hp_eq : p₁ = p₂ := Nat.eq_of_mul_eq_mul_right hq₁.pos heq
  subst hp_eq; rfl

private lemma mul_injOn_ordered_prime_triples {T : Finset (Σ _ : ℕ × ℕ, ℕ)}
    (hT : ∀ y ∈ T, y.1.1.Prime ∧ y.1.2.Prime ∧ y.2.Prime ∧ y.2 < y.1.2 ∧ y.1.2 < y.1.1) :
    Set.InjOn (fun y : Σ _ : ℕ × ℕ, ℕ => y.1.1 * y.1.2 * y.2) (T : Set (Σ _ : ℕ × ℕ, ℕ)) := by
  intro y₁ hy₁ y₂ hy₂ heq
  rcases y₁ with ⟨⟨p₁, q₁⟩, r₁⟩; rcases y₂ with ⟨⟨p₂, q₂⟩, r₂⟩
  dsimp only at heq
  rcases hT ⟨(p₁, q₁), r₁⟩ hy₁ with ⟨hp₁, hq₁, hr₁, hrq₁, hqp₁⟩
  rcases hT ⟨(p₂, q₂), r₂⟩ hy₂ with ⟨hp₂, hq₂, hr₂, hrq₂, hqp₂⟩
  have hmin1 : (p₁ * q₁ * r₁).minFac = r₁ := by
    rw [show p₁ * q₁ * r₁ = r₁ * (p₁ * q₁) by ring]
    exact minFac_mul_of_isRough hr₁ (Nat.mul_pos hp₁.one_le hq₁.one_le)
      (isRough_mul (prime_isRough_of_ge hp₁ (hrq₁.trans hqp₁).le) (prime_isRough_of_ge hq₁ hrq₁.le))
  have hmin2 : (p₂ * q₂ * r₂).minFac = r₂ := by
    rw [show p₂ * q₂ * r₂ = r₂ * (p₂ * q₂) by ring]
    exact minFac_mul_of_isRough hr₂ (Nat.mul_pos hp₂.one_le hq₂.one_le)
      (isRough_mul (prime_isRough_of_ge hp₂ (hrq₂.trans hqp₂).le) (prime_isRough_of_ge hq₂ hrq₂.le))
  have hr_eq : r₁ = r₂ := by rw [← hmin1, heq, hmin2]
  subst hr_eq
  have hpq_eq : p₁ * q₁ = p₂ * q₂ := Nat.eq_of_mul_eq_mul_right hr₁.pos heq
  have hm1 : (p₁ * q₁).minFac = q₁ := by
    rw [mul_comm]; exact minFac_mul_of_isRough hq₁ hp₁.one_le (prime_isRough_of_ge hp₁ hqp₁.le)
  have hm2 : (p₂ * q₂).minFac = q₂ := by
    rw [mul_comm]; exact minFac_mul_of_isRough hq₂ hp₂.one_le (prime_isRough_of_ge hp₂ hqp₂.le)
  have hq_eq : q₁ = q₂ := by rw [← hm1, hpq_eq, hm2]
  subst hq_eq
  have hp_eq : p₁ = p₂ := Nat.eq_of_mul_eq_mul_right hq₁.pos hpq_eq
  subst hp_eq; rfl

set_option maxHeartbeats 400000 in

theorem eventually_harmanTypeISum_le (cfg : Profile) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k → ∀ (hX : 2 ^ 40 ≤ cfg.radix ^ k),
      let C := maynardDecimalCutoffs (cfg.radix ^ k) hX
      |harmanTypeISum C (cfg.weight k)| ≤
        ((1 : ℝ) / 20000) * (cfg.mass k / (k : ℝ)) := by
  obtain ⟨K_cut, _, hK_cut⟩ := maynardDecimalCutoffs_eventually_bounds cfg
  obtain ⟨K_pi, _, hK_pi⟩ := eventually_primeIco_inv_bounds cfg
  obtain ⟨K_set, hK_set500, hK_set⟩ := eventually_typeI_set_siftSum_le cfg
    (ε := (1 : ℝ) / 500000) (C_D := 64) (by norm_num) (by norm_num)
  refine ⟨max (max K_cut K_pi) K_set, le_trans hK_set500 (le_max_right _ _), fun k hk hX => ?_⟩
  intro C
  have hk_cut : K_cut ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk_pi : K_pi ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk_set : K_set ≤ k := le_trans (le_max_right _ _) hk
  have hmass_div : 0 ≤ cfg.mass k / (k : ℝ) := div_nonneg (cfg.pos k).le (Nat.cast_nonneg k)
  set X : ℝ := ((cfg.radix ^ k : ℕ) : ℝ)
  have hX1 : 1 ≤ X := by
    dsimp only [X]
    exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 2 ^ 40) hX)
  have hcut := hK_cut k hk_cut hX
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hz2_hi : (C.z₂ : ℝ) ≤ X ^ ((3601 : ℝ) / 10000) := hcut.2.2.2.2.2.2.2.1
  have hz6_lo : X ^ ((63985 : ℝ) / 100000) ≤ (C.z₆ : ℝ) := hcut.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hz1_eq_C : C.z₁ = ⌊X ^ ((648 : ℝ) / 10000)⌋₊ := by
    dsimp [C, maynardDecimalCutoffs, maynardParamCutoffs, X]; congr 2; norm_num
  have hS1_le : ∑ p ∈ primeIco C.z₁ (cfg.radix ^ k), (1 : ℝ) / (p : ℝ) ≤ 4 := by
    rw [hz1_eq_C]; exact (hK_pi k hk_pi).2.1
  have hB : ((1 / (10 : ℝ) ^ 10) * (450 * 64) + 1 / 500000) * (cfg.mass k / (k : ℝ)) ≥ 0 :=
    mul_nonneg (by positivity) hmass_div
  set B : ℝ := ((1 / (10 : ℝ) ^ 10) * (450 * 64) + 1 / 500000) * (cfg.mass k / (k : ℝ))
  have hbound : ∀ (D : Finset ℕ),
      (∀ d ∈ D, 1 ≤ d ∧ d < C.z₆ ∧ isRough C.z₁ d) →
      (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) ≤ 64 →
      |∑ d ∈ D, siftSum (cfg.weight k) C.X d C.z₁| ≤ B :=
    fun D hD hinv => hK_set k hk_set hX D hD hinv
  have hz1_ge : 2 ≤ C.z₁ := C.hz₁
  have h12 := C.h12; have h23 := C.h23; have h34 := C.h34; have h45 := C.h45
  have h56 := C.h56; have h6X : C.z₆ ≤ cfg.radix ^ k := C.h6X

  have ht1 : |siftSum (cfg.weight k) C.X 1 C.z₁| ≤ B := by
    have h := hbound {1} (fun d hd => by
      rcases Finset.mem_singleton.mp hd with rfl
      exact ⟨le_rfl, by omega, isRough_one C.z₁⟩) (by simp)
    simpa using h

  have ht2 : |∑ p ∈ primeIco C.z₁ C.z₂, siftSum (cfg.weight k) C.X p C.z₁| ≤ B := by
    refine hbound (primeIco C.z₁ C.z₂) (fun p hp => ?_) ?_
    · have hp' := Finset.mem_filter.mp hp; have hico := Finset.mem_Ico.mp hp'.1
      exact ⟨hp'.2.one_le, by omega, prime_isRough_of_ge hp'.2 hico.1⟩
    · have hsub : primeIco C.z₁ C.z₂ ⊆ primeIco C.z₁ (cfg.radix ^ k) := fun p hp => by
        have hp' := Finset.mem_filter.mp hp; have hico := Finset.mem_Ico.mp hp'.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hico.1, by omega⟩, hp'.2⟩
      exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hS1_le).trans (by norm_num)

  have ht3 : |∑ p ∈ primeIco C.z₃ C.z₄, siftSum (cfg.weight k) C.X p C.z₁| ≤ B := by
    refine hbound (primeIco C.z₃ C.z₄) (fun p hp => ?_) ?_
    · have hp' := Finset.mem_filter.mp hp; have hico := Finset.mem_Ico.mp hp'.1
      exact ⟨hp'.2.one_le, by omega, prime_isRough_of_ge hp'.2 (by omega)⟩
    · have hsub : primeIco C.z₃ C.z₄ ⊆ primeIco C.z₁ (cfg.radix ^ k) := fun p hp => by
        have hp' := Finset.mem_filter.mp hp; have hico := Finset.mem_Ico.mp hp'.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hp'.2⟩
      exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hS1_le).trans (by norm_num)

  have hpair_bd : ∀ (S : Finset (ℕ × ℕ)),
      (∀ x ∈ S, x.1 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧ x.2 ∈ primeIco C.z₁ x.1 ∧ x.1 * x.2 < C.z₆) →
      |∑ x ∈ S, siftSum (cfg.weight k) C.X (x.1 * x.2) C.z₁| ≤ B := by
    intro S hS
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (S : Set (ℕ × ℕ)) :=
      mul_injOn_ordered_primes fun x hx => by
        rcases hS x hx with ⟨hp, hq, _⟩
        exact ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2⟩
    set D_im : Finset ℕ := S.image (fun x => x.1 * x.2)
    have hrew : ∑ x ∈ S, siftSum (cfg.weight k) C.X (x.1 * x.2) C.z₁ =
        ∑ d ∈ D_im, siftSum (cfg.weight k) C.X d C.z₁ :=
      (Finset.sum_image (f := fun d => siftSum (cfg.weight k) C.X d C.z₁) hinj).symm
    rw [hrew]
    refine hbound D_im (fun d hd => ?_) ?_
    · rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
      rcases hS x hx with ⟨hp, hq, hlt⟩
      have hp' := Finset.mem_filter.mp hp; have hq' := Finset.mem_filter.mp hq
      exact ⟨Nat.mul_pos hp'.2.one_le hq'.2.one_le, hlt,
        isRough_mul (prime_isRough_of_ge hp'.2 (Finset.mem_Ico.mp hp'.1).1)
          (prime_isRough_of_ge hq'.2 (Finset.mem_Ico.mp hq'.1).1)⟩
    · dsimp only [D_im]
      rw [Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) hinj]
      have hsub : S ⊆ primeIco C.z₁ (cfg.radix ^ k) ×ˢ primeIco C.z₁ (cfg.radix ^ k) := fun x hx => by
        rcases hS x hx with ⟨hp, hq, _⟩
        have hp_lt : x.1 < cfg.radix ^ k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
        have hq' := Finset.mem_filter.mp hq; have hq_ico := Finset.mem_Ico.mp hq'.1
        exact Finset.mem_product.mpr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq_ico.1, hq_ico.2.trans hp_lt⟩, hq'.2⟩⟩
      calc ∑ x ∈ S, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)
          ≤ ∑ x ∈ primeIco C.z₁ (cfg.radix ^ k) ×ˢ primeIco C.z₁ (cfg.radix ^ k), (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (∑ p ∈ primeIco C.z₁ (cfg.radix ^ k), (1 : ℝ) / (p : ℝ)) ^ 2 := by
            rw [Finset.sum_product, sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by rw [Nat.cast_mul]; ring
        _ ≤ 4 ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hS1_le 2
        _ ≤ 64 := by norm_num
  have htriple_bd : ∀ (S : Finset (ℕ × ℕ)),
      (∀ x ∈ S, x.1 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧ x.2 ∈ primeIco C.z₁ x.1 ∧ x.1 * x.2 * x.2 < C.z₆) →
      |∑ x ∈ S, ∑ r ∈ primeIco C.z₁ x.2, siftSum (cfg.weight k) C.X (x.1 * x.2 * r) C.z₁| ≤ B := by
    intro S hS
    set T := S.sigma (fun x => primeIco C.z₁ x.2)
    have hinj : Set.InjOn (fun y : Σ _ : ℕ × ℕ, ℕ => y.1.1 * y.1.2 * y.2) (T : Set (Σ _ : ℕ × ℕ, ℕ)) :=
      mul_injOn_ordered_prime_triples fun y hy => by
        rcases Finset.mem_sigma.mp hy with ⟨hx, hr⟩
        rcases hS y.1 hx with ⟨hp, hq, _⟩
        exact ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp hr).2,
          (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2⟩
    set D_im : Finset ℕ := T.image (fun y => y.1.1 * y.1.2 * y.2)
    have hrew : ∑ x ∈ S, ∑ r ∈ primeIco C.z₁ x.2, siftSum (cfg.weight k) C.X (x.1 * x.2 * r) C.z₁ =
        ∑ d ∈ D_im, siftSum (cfg.weight k) C.X d C.z₁ := by
      dsimp only [D_im]
      rw [Finset.sum_image (f := fun d => siftSum (cfg.weight k) C.X d C.z₁) hinj]
      dsimp only [T]; rw [Finset.sum_sigma]
    rw [hrew]
    refine hbound D_im (fun d hd => ?_) ?_
    · rcases Finset.mem_image.mp hd with ⟨⟨x, r⟩, hy, rfl⟩
      rcases Finset.mem_sigma.mp hy with ⟨hx, hr⟩
      rcases hS x hx with ⟨hp, hq, hpq2⟩
      have hp' := Finset.mem_filter.mp hp; have hq' := Finset.mem_filter.mp hq; have hr' := Finset.mem_filter.mp hr
      have hr_lt : r < x.2 := (Finset.mem_Ico.mp hr'.1).2
      have hprod_lt : x.1 * x.2 * r < C.z₆ :=
        (Nat.mul_lt_mul_of_pos_left hr_lt (Nat.mul_pos hp'.2.pos hq'.2.pos)).trans hpq2
      exact ⟨Nat.mul_pos (Nat.mul_pos hp'.2.one_le hq'.2.one_le) hr'.2.one_le, hprod_lt,
        isRough_mul (isRough_mul (prime_isRough_of_ge hp'.2 (Finset.mem_Ico.mp hp'.1).1)
          (prime_isRough_of_ge hq'.2 (Finset.mem_Ico.mp hq'.1).1))
          (prime_isRough_of_ge hr'.2 (Finset.mem_Ico.mp hr'.1).1)⟩
    · dsimp only [D_im]
      rw [Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) hinj]
      dsimp only [T]; rw [Finset.sum_sigma]
      have hle_sum :
          ∑ x ∈ S, ∑ r ∈ primeIco C.z₁ x.2, (1 : ℝ) / ((x.1 * x.2 * r : ℕ) : ℝ) ≤
          (∑ p ∈ primeIco C.z₁ (cfg.radix ^ k), (1 : ℝ) / (p : ℝ)) ^ 3 := by
        have hsub : S ⊆ primeIco C.z₁ (cfg.radix ^ k) ×ˢ primeIco C.z₁ (cfg.radix ^ k) := fun x hx => by
          rcases hS x hx with ⟨hp, hq, _⟩
          have hp_lt : x.1 < cfg.radix ^ k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
          have hq' := Finset.mem_filter.mp hq; have hq_ico := Finset.mem_Ico.mp hq'.1
          exact Finset.mem_product.mpr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq_ico.1, hq_ico.2.trans hp_lt⟩, hq'.2⟩⟩
        have hinner : ∀ x ∈ S,
            ∑ r ∈ primeIco C.z₁ x.2, (1 : ℝ) / ((x.1 * x.2 * r : ℕ) : ℝ) ≤
            (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) * (∑ r ∈ primeIco C.z₁ (cfg.radix ^ k), (1 : ℝ) / (r : ℝ)) := fun x hx => by
          rcases hS x hx with ⟨hp, hq, _⟩
          have hp_lt : x.1 < cfg.radix ^ k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
          have hq_lt : x.2 < cfg.radix ^ k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2.trans hp_lt
          have hr_sub : primeIco C.z₁ x.2 ⊆ primeIco C.z₁ (cfg.radix ^ k) := fun r hr => by
            have hr' := Finset.mem_filter.mp hr; have hr_ico := Finset.mem_Ico.mp hr'.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr_ico.1, hr_ico.2.trans hq_lt⟩, hr'.2⟩
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum fun r _ => le_of_eq (by rw [Nat.cast_mul]; ring :
            (1 : ℝ) / ((x.1 * x.2 * r : ℕ) : ℝ) = (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) * ((1 : ℝ) / (r : ℝ)))).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg hr_sub fun _ _ _ => by positivity
        calc ∑ x ∈ S, ∑ r ∈ primeIco C.z₁ x.2, (1 : ℝ) / ((x.1 * x.2 * r : ℕ) : ℝ)
            ≤ ∑ x ∈ S, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) * (∑ r ∈ primeIco C.z₁ (cfg.radix ^ k), (1 : ℝ) / (r : ℝ)) :=
              Finset.sum_le_sum hinner
          _ = (∑ x ∈ S, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)) * (∑ r ∈ primeIco C.z₁ (cfg.radix ^ k), (1 : ℝ) / (r : ℝ)) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (∑ x ∈ primeIco C.z₁ (cfg.radix ^ k) ×ˢ primeIco C.z₁ (cfg.radix ^ k), (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)) *
                (∑ r ∈ primeIco C.z₁ (cfg.radix ^ k), (1 : ℝ) / (r : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
                (Finset.sum_nonneg fun _ _ => by positivity)
          _ = (∑ p ∈ primeIco C.z₁ (cfg.radix ^ k), (1 : ℝ) / (p : ℝ)) ^ 3 := by
              have hsq : ∑ x ∈ primeIco C.z₁ (cfg.radix ^ k) ×ˢ primeIco C.z₁ (cfg.radix ^ k), (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) =
                  (∑ p ∈ primeIco C.z₁ (cfg.radix ^ k), (1 : ℝ) / (p : ℝ)) ^ 2 := by
                rw [Finset.sum_product, sq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by rw [Nat.cast_mul]; ring
              rw [hsq]; ring
      exact hle_sum.trans ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hS1_le 3).trans (by norm_num))

  have h5_spec : ∀ x ∈ reg5Base C, x.1 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧ x.2 ∈ primeIco C.z₁ x.1 ∧ x.1 * x.2 * x.2 < C.z₆ := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    rcases mem_pairSet.mp hx'.1 with ⟨hp, hq⟩
    have hp' := Finset.mem_filter.mp hp; have hp_ico := Finset.mem_Ico.mp hp'.1
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp_ico.1, by omega⟩, hp'.2⟩, hq, hx'.2.2.2.2⟩
  have h6_spec : ∀ x ∈ reg6Base C, x.1 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧ x.2 ∈ primeIco C.z₁ x.1 ∧ x.1 * x.2 * x.2 < C.z₆ := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    rcases mem_pairSet.mp hx'.1 with ⟨hp, hq⟩
    have hp' := Finset.mem_filter.mp hp; have hp_ico := Finset.mem_Ico.mp hp'.1
    have hq_lt_p : x.2 < x.1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2
    have hpq_lt : x.1 * x.2 < C.z₂ := hx'.2.2
    have hq2_lt : x.2 * x.2 < C.z₂ := (Nat.mul_lt_mul_of_pos_right hq_lt_p (Finset.mem_filter.mp hq).2.pos).trans hpq_lt
    have hsq_lt : ((x.1 * x.2 * x.2 : ℕ) : ℝ) ^ (2 : ℕ) < (C.z₆ : ℝ) ^ (2 : ℕ) := by
      have h1 : ((x.1 * x.2 * x.2 : ℕ) : ℝ) ^ (2 : ℕ) = ((x.1 * x.2 : ℕ) : ℝ) ^ (2 : ℕ) * ((x.2 * x.2 : ℕ) : ℝ) := by
        push_cast; ring
      have hpqR : ((x.1 * x.2 : ℕ) : ℝ) < (C.z₂ : ℝ) := by exact_mod_cast hpq_lt
      have hq2R : ((x.2 * x.2 : ℕ) : ℝ) < (C.z₂ : ℝ) := by exact_mod_cast hq2_lt
      have hz2_pos : (0 : ℝ) < (C.z₂ : ℝ) := by exact_mod_cast (by omega : 0 < C.z₂)
      have hlt_z23 : ((x.1 * x.2 * x.2 : ℕ) : ℝ) ^ (2 : ℕ) < (C.z₂ : ℝ) ^ (3 : ℕ) := by
        rw [h1, show (C.z₂ : ℝ) ^ (3 : ℕ) = (C.z₂ : ℝ) ^ (2 : ℕ) * (C.z₂ : ℝ) by ring]
        have hq2_pos : (0 : ℝ) < ((x.2 * x.2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (Finset.mem_filter.mp hq).2.pos (Finset.mem_filter.mp hq).2.pos
        exact mul_lt_mul (pow_lt_pow_left₀ hpqR (by positivity) (by omega)) hq2R.le hq2_pos (by positivity)
      have hz23_le : (C.z₂ : ℝ) ^ (3 : ℕ) ≤ (C.z₆ : ℝ) ^ (2 : ℕ) := by
        calc (C.z₂ : ℝ) ^ (3 : ℕ) ≤ (X ^ ((3601 : ℝ) / 10000)) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) hz2_hi 3
          _ = X ^ (((3601 : ℝ) / 10000) * ((3 : ℕ) : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
          _ ≤ X ^ (((63985 : ℝ) / 100000) * ((2 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          _ = (X ^ ((63985 : ℝ) / 100000)) ^ (2 : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
          _ ≤ (C.z₆ : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hz6_lo 2
      exact hlt_z23.trans_le hz23_le
    have hpq2_lt : x.1 * x.2 * x.2 < C.z₆ := by
      by_contra hge
      have hgeR : (C.z₆ : ℝ) ≤ ((x.1 * x.2 * x.2 : ℕ) : ℝ) := by exact_mod_cast (not_lt.mp hge)
      have := pow_le_pow_left₀ (by positivity) hgeR 2
      linarith only [hsq_lt, this]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp_ico.1, by omega⟩, hp'.2⟩, hq, hpq2_lt⟩
  have h9_spec : ∀ x ∈ reg9Base C, x.1 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧ x.2 ∈ primeIco C.z₁ x.1 ∧ x.1 * x.2 * x.2 < C.z₆ := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    rcases mem_pairSet.mp hx'.1 with ⟨hp, hq⟩
    have hp' := Finset.mem_filter.mp hp; have hp_ico := Finset.mem_Ico.mp hp'.1
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hp'.2⟩, hq, hx'.2.2.2.2⟩
  have hlt_of_pq2 : ∀ x : ℕ × ℕ, x.2 ∈ primeIco C.z₁ x.1 → x.1 * x.2 * x.2 < C.z₆ → x.1 * x.2 < C.z₆ := fun x hq h =>
    (Nat.le_mul_of_pos_right _ (Finset.mem_filter.mp hq).2.pos).trans_lt h
  have ht4 := hpair_bd (reg5Base C) fun x hx => ⟨(h5_spec x hx).1, (h5_spec x hx).2.1, hlt_of_pq2 x (h5_spec x hx).2.1 (h5_spec x hx).2.2⟩
  have ht5 := hpair_bd (reg6Base C) fun x hx => ⟨(h6_spec x hx).1, (h6_spec x hx).2.1, hlt_of_pq2 x (h6_spec x hx).2.1 (h6_spec x hx).2.2⟩
  have ht6 := hpair_bd (reg9Base C) fun x hx => ⟨(h9_spec x hx).1, (h9_spec x hx).2.1, hlt_of_pq2 x (h9_spec x hx).2.1 (h9_spec x hx).2.2⟩
  have ht7 := htriple_bd (reg5Base C) h5_spec
  have ht8 := htriple_bd (reg6Base C) h6_spec
  have ht9 := htriple_bd (reg9Base C) h9_spec

  have habs9 : ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ,
      |a1 - a2 - a3 + a4 + a5 + a6 - a7 - a8 - a9| ≤
      |a1| + |a2| + |a3| + |a4| + |a5| + |a6| + |a7| + |a8| + |a9| := by
    intro a1 a2 a3 a4 a5 a6 a7 a8 a9
    have h1 := abs_sub (a1 - a2 - a3 + a4 + a5 + a6 - a7 - a8) a9
    have h2 := abs_sub (a1 - a2 - a3 + a4 + a5 + a6 - a7) a8
    have h3 := abs_sub (a1 - a2 - a3 + a4 + a5 + a6) a7
    have h4 := abs_add_le (a1 - a2 - a3 + a4 + a5) a6
    have h5 := abs_add_le (a1 - a2 - a3 + a4) a5
    have h6 := abs_add_le (a1 - a2 - a3) a4
    have h7 := abs_sub (a1 - a2) a3
    have h8 := abs_sub a1 a2
    linarith only [h1, h2, h3, h4, h5, h6, h7, h8]
  unfold harmanTypeISum
  have hsum9 : |siftSum (cfg.weight k) C.X 1 C.z₁
      - ∑ p ∈ primeIco C.z₁ C.z₂, siftSum (cfg.weight k) C.X p C.z₁
      - ∑ p ∈ primeIco C.z₃ C.z₄, siftSum (cfg.weight k) C.X p C.z₁
      + ∑ x ∈ reg5Base C, siftSum (cfg.weight k) C.X (x.1 * x.2) C.z₁
      + ∑ x ∈ reg6Base C, siftSum (cfg.weight k) C.X (x.1 * x.2) C.z₁
      + ∑ x ∈ reg9Base C, siftSum (cfg.weight k) C.X (x.1 * x.2) C.z₁
      - ∑ x ∈ reg5Base C, ∑ r ∈ primeIco C.z₁ x.2, siftSum (cfg.weight k) C.X (x.1 * x.2 * r) C.z₁
      - ∑ x ∈ reg6Base C, ∑ r ∈ primeIco C.z₁ x.2, siftSum (cfg.weight k) C.X (x.1 * x.2 * r) C.z₁
      - ∑ x ∈ reg9Base C, ∑ r ∈ primeIco C.z₁ x.2, siftSum (cfg.weight k) C.X (x.1 * x.2 * r) C.z₁| ≤ 9 * B := by
    refine (habs9 _ _ _ _ _ _ _ _ _).trans ?_
    linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9]
  refine hsum9.trans ?_
  dsimp only [B]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) hmass_div

end HarmanTypeIClosure

end LargeBaseDigits.Sieving
