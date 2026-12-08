import Mathlib
import Conjectures.Erdos.P731.Part06
import Conjectures.Erdos.P731.Part12

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.Global ===
section
/-!
# The global density-tight scale (`cor:global`)

Conditional on the mesoscopic tail bounds, `log A(n)` is tight in natural
density around `√((log 2)·log n) + ¼ log log n`.
-/


namespace Erdos731

open scoped BigOperators
open Classical

/-
**Dyadic closeness of the scale** (`eq:F-dyadic-close`).  On a dyadic block
`[2^j, 2^{j+1})`, the logarithm of the global scale `F` is uniformly close to
`log 𝓕_{2^j}`.
-/
set_option maxHeartbeats 1600000 in
lemma F_dyadic_close :
    ∀ ε : ℝ, 0 < ε → ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j → ∀ n : ℕ,
      2 ^ j ≤ n → n < 2 ^ (j + 1) →
        |Real.log (F n) - Real.log (calF ((2 ^ j : ℕ) : ℝ))| ≤ ε := by
  intro ε hε_pos
  obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j → ∀ t T : ℝ, Real.log (2 ^ j) ≤ t ∧ t ≤ T ∧ T - t ≤ Real.log 2 ∧ t ≥ Real.log (2 ^ j) → |Real.sqrt (Real.log 2 * t) - Real.sqrt (Real.log 2 * T)| + (1 / 4) * |Real.log t - Real.log T| ≤ ε := by
    have h_sqrt_bound : ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j → ∀ t T : ℝ, Real.log (2 ^ j) ≤ t ∧ t ≤ T ∧ T - t ≤ Real.log 2 ∧ t ≥ Real.log (2 ^ j) → |Real.sqrt (Real.log 2 * t) - Real.sqrt (Real.log 2 * T)| ≤ (ε / 2) := by
      have h_sqrt_bound : ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j → ∀ t T : ℝ, Real.log (2 ^ j) ≤ t ∧ t ≤ T ∧ T - t ≤ Real.log 2 ∧ t ≥ Real.log (2 ^ j) → |Real.sqrt (Real.log 2 * t) - Real.sqrt (Real.log 2 * T)| ≤ Real.log 2 * Real.log 2 / (2 * Real.sqrt (Real.log 2 * Real.log (2 ^ j))) := by
        use 1
        intro j hj t T ht
        have h_sqrt_bound : |Real.sqrt (Real.log 2 * t) - Real.sqrt (Real.log 2 * T)| ≤ (Real.log 2 * (T - t)) / (2 * Real.sqrt (Real.log 2 * t)) := by
          rw [ abs_of_nonpos ] <;> norm_num at *;
          · rw [ div_add', le_div_iff₀ ] <;> try nlinarith [ Real.sqrt_pos.mpr ( show 0 < Real.log 2 * t by exact mul_pos ( Real.log_pos one_lt_two ) ( by nlinarith [ Real.log_pos one_lt_two, show ( j : ℝ ) ≥ 1 by norm_cast ] ) ) ];
            nlinarith [ sq_nonneg ( Real.sqrt ( Real.log 2 * T ) - Real.sqrt ( Real.log 2 * t ) ), Real.mul_self_sqrt ( show 0 ≤ Real.log 2 * T by exact mul_nonneg ( Real.log_nonneg one_le_two ) ( by nlinarith [ Real.log_nonneg one_le_two, show ( j : ℝ ) ≥ 1 by norm_cast ] ) ), Real.mul_self_sqrt ( show 0 ≤ Real.log 2 * t by exact mul_nonneg ( Real.log_nonneg one_le_two ) ( by nlinarith [ Real.log_nonneg one_le_two, show ( j : ℝ ) ≥ 1 by norm_cast ] ) ) ];
          · exact Real.sqrt_le_sqrt <| mul_le_mul_of_nonneg_left ht.2.1 <| Real.log_nonneg one_le_two;
        refine le_trans h_sqrt_bound ?_;
        gcongr <;> try linarith;
        exact mul_pos zero_lt_two ( Real.sqrt_pos.mpr ( mul_pos ( Real.log_pos ( by norm_num ) ) ( Real.log_pos ( one_lt_pow₀ ( by norm_num ) ( by linarith ) ) ) ) );
      have h_sqrt_bound : Filter.Tendsto (fun j : ℕ => Real.log 2 * Real.log 2 / (2 * Real.sqrt (Real.log 2 * Real.log (2 ^ j)))) Filter.atTop (nhds 0) := by
        norm_num [ Real.log_pow ];
        exact tendsto_const_nhds.div_atTop ( Filter.Tendsto.const_mul_atTop ( by positivity ) <| Filter.tendsto_atTop_atTop.mpr fun x => ⟨ Nat.ceil <| x ^ 2 / ( Real.log 2 * Real.log 2 ), fun n hn => Real.le_sqrt_of_sq_le <| by nlinarith [ Nat.ceil_le.mp hn, Real.log_pos one_lt_two, mul_div_cancel₀ ( x ^ 2 ) ( by positivity : ( Real.log 2 * Real.log 2 ) ≠ 0 ), mul_nonneg ( Real.log_nonneg one_le_two ) ( Nat.cast_nonneg n ) ] ⟩ );
      exact Filter.eventually_atTop.mp ( h_sqrt_bound.eventually ( ge_mem_nhds <| half_pos hε_pos ) ) |> fun ⟨ j0, hj0 ⟩ ↦ by obtain ⟨ j1, hj1 ⟩ := ‹∃ j0, ∀ j : ℕ, j0 ≤ j → ∀ t T : ℝ, Real.log ( 2 ^ j ) ≤ t ∧ t ≤ T ∧ T - t ≤ Real.log 2 ∧ t ≥ Real.log ( 2 ^ j ) → |Real.sqrt ( Real.log 2 * t ) - Real.sqrt ( Real.log 2 * T )| ≤ Real.log 2 * Real.log 2 / ( 2 * Real.sqrt ( Real.log 2 * Real.log ( 2 ^ j ) ) ) ›; exact ⟨ Max.max j0 j1, fun j hj t T h ↦ le_trans ( hj1 j ( le_trans ( le_max_right _ _ ) hj ) t T h ) ( hj0 j ( le_trans ( le_max_left _ _ ) hj ) ) ⟩ ;
    have h_log_bound : ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j → ∀ t T : ℝ, Real.log (2 ^ j) ≤ t ∧ t ≤ T ∧ T - t ≤ Real.log 2 ∧ t ≥ Real.log (2 ^ j) → |Real.log t - Real.log T| ≤ ε / 2 := by
      have h_log_bound : ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j → ∀ t T : ℝ, Real.log (2 ^ j) ≤ t ∧ t ≤ T ∧ T - t ≤ Real.log 2 ∧ t ≥ Real.log (2 ^ j) → |Real.log t - Real.log T| ≤ Real.log 2 / (Real.log (2 ^ j)) := by
        use 2; intros j hj t T h; rw [ abs_sub_le_iff ] ; constructor <;> norm_num at *;
        · exact le_add_of_nonneg_of_le ( div_nonneg ( Real.log_nonneg ( by norm_num ) ) ( mul_nonneg ( Nat.cast_nonneg _ ) ( Real.log_nonneg ( by norm_num ) ) ) ) ( Real.log_le_log ( by nlinarith [ Real.log_pos one_lt_two, show ( j : ℝ ) ≥ 2 by norm_cast ] ) ( by linarith ) );
        · rw [ div_add', le_div_iff₀ ] <;> try nlinarith [ Real.log_pos one_lt_two, show ( j : ℝ ) ≥ 2 by norm_cast ];
          have := Real.log_le_sub_one_of_pos ( show 0 < T / t by exact div_pos ( by nlinarith [ Real.log_pos one_lt_two, show ( j : ℝ ) ≥ 2 by norm_cast ] ) ( by nlinarith [ Real.log_pos one_lt_two, show ( j : ℝ ) ≥ 2 by norm_cast ] ) );
          rw [ Real.log_div ( by nlinarith [ Real.log_pos one_lt_two, show ( j : ℝ ) ≥ 2 by norm_cast ] ) ( by nlinarith [ Real.log_pos one_lt_two, show ( j : ℝ ) ≥ 2 by norm_cast ] ) ] at this;
          rw [ div_sub_one, le_div_iff₀ ] at this <;> nlinarith [ show ( j : ℝ ) ≥ 2 by norm_cast, Real.log_pos one_lt_two, mul_pos ( show ( j : ℝ ) > 0 by positivity ) ( Real.log_pos one_lt_two ) ];
      have h_log_bound : Filter.Tendsto (fun j : ℕ => Real.log 2 / (Real.log (2 ^ j))) Filter.atTop (nhds 0) := by
        norm_num [ Real.log_pow ];
        exact tendsto_const_nhds.div_atTop ( tendsto_natCast_atTop_atTop.atTop_mul_const ( by positivity ) );
      rcases Metric.tendsto_atTop.mp h_log_bound ( ε / 2 ) ( half_pos hε_pos ) with ⟨ j0, hj0 ⟩ ; rcases ‹∃ j0, ∀ j : ℕ, j0 ≤ j → ∀ t T : ℝ, Real.log ( 2 ^ j ) ≤ t ∧ t ≤ T ∧ T - t ≤ Real.log 2 ∧ t ≥ Real.log ( 2 ^ j ) → |Real.log t - Real.log T| ≤ Real.log 2 / Real.log ( 2 ^ j ) › with ⟨ j1, hj1 ⟩ ; exact ⟨ Max.max j0 j1, fun j hj t T h => le_trans ( hj1 j ( le_trans ( le_max_right _ _ ) hj ) t T h ) ( by linarith [ abs_lt.mp ( hj0 j ( le_trans ( le_max_left _ _ ) hj ) ) ] ) ⟩ ;
    exact ⟨ Max.max h_sqrt_bound.choose h_log_bound.choose, fun j hj t T h => by linarith [ h_sqrt_bound.choose_spec j ( le_trans ( le_max_left _ _ ) hj ) t T h, h_log_bound.choose_spec j ( le_trans ( le_max_right _ _ ) hj ) t T h ] ⟩;
  refine' ⟨ j0 + 1, fun j hj n hn hn' => _ ⟩ ; specialize hj0 j ( by linarith ) ( Real.log n ) ( Real.log ( 2 * ( 2 ^ j : ℝ ) ) ) _;
  · refine' ⟨ Real.log_le_log ( by positivity ) ( mod_cast hn ), Real.log_le_log ( by norm_cast; linarith [ Nat.one_le_pow j 2 zero_lt_two ] ) ( mod_cast by rw [ pow_succ' ] at hn'; linarith ), _, _ ⟩ <;> norm_num [ Real.log_mul, Real.log_pow ] at *; all_goals rw [ ← Real.log_pow ] ; gcongr ; norm_cast;
  · by_cases hn'' : n ≤ 1 <;> simp_all +decide [ F, calF, u0, sval, Ldef, cval ];
    · linarith [ Nat.pow_le_pow_right two_pos ( by linarith : j ≥ 1 ) ];
    · simp_all +decide [ if_neg ( not_le.mpr hn'' ), Real.log_mul, Real.log_pow ];
      rw [ Real.log_mul, Real.log_mul, Real.log_mul, Real.log_exp, Real.log_sqrt, Real.log_rpow, Real.log_rpow ] <;> ring_nf <;> norm_num;
      any_goals positivity;
      · rw [ Real.log_mul ( by positivity ) ( by positivity ), Real.log_sqrt ( by positivity ) ] ; ring_nf at * ; norm_num at *;
        rw [ show ( Real.log 2 ^ 2 + Real.log 2 ^ 2 * j : ℝ ) = ( Real.log 2 ) ^ 2 * ( 1 + j ) by ring, Real.log_mul ( by positivity ) ( by positivity ), Real.log_pow ] ; ring_nf at * ; norm_num at *;
        rw [ show ( 1 + j : ℝ ) = ( Real.log 2 + Real.log 2 * j ) / Real.log 2 by rw [ eq_div_iff ( by positivity ) ] ; ring ] ; rw [ Real.log_div ( by positivity ) ( by positivity ) ] ; ring_nf at * ; norm_num at *;
        grind +splitImp;
      · exact Real.log_pos <| Nat.one_lt_cast.mpr hn'';
      · exact ne_of_gt ( Real.rpow_pos_of_pos ( Real.log_pos ( Nat.one_lt_cast.mpr hn'' ) ) _ );
      · exact ⟨ by positivity, by exact ne_of_gt ( Real.rpow_pos_of_pos ( Real.log_pos ( Nat.one_lt_cast.mpr hn'' ) ) _ ) ⟩

/-
`Odens` is preserved under adding a bounded (here constant) shift.
-/
set_option maxHeartbeats 1600000 in
lemma Odens_add_const {R : ℕ → ℝ} (c : ℝ) (h : Odens R) :
    Odens (fun n => R n + c) := by
  refine' squeeze_zero ( fun C => upperDensity_nonneg _ ) ( fun C => _ ) ( h.comp ( show Filter.Tendsto ( fun C : ℝ => C - |c| ) Filter.atTop Filter.atTop from Filter.tendsto_id.atTop_add tendsto_const_nhds ) );
  refine' upperDensity_mono _;
  intro n hn; norm_num at *; cases abs_cases ( R n + c ) <;> cases abs_cases c <;> cases abs_cases ( R n ) <;> linarith;

/-
**Global density-tight scale** (`cor:global`), conditional on the mesoscopic
tail bounds.  `log A(n) − √((log 2)·log n) − ¼ log log n = O_dens(1)`.
-/
set_option maxHeartbeats 1600000 in
theorem global_density_tight (h : MesoscopicTailBounds) :
    Odens (fun n => Real.log (A n)
        - Real.sqrt (cval * Real.log n) - (1/4) * Real.log (Real.log n)) := by
  have hOdens : Odens (fun n => Real.log (A n) - Real.log (F n)) := by
    obtain ⟨ C₁, C₂, C₃, hC₁, hC₂, hC₃, h ⟩ := h;
    -- By definition of $R$, we know that $|R(n)| > C$ implies $A(n) > \mathcal{F}(n) e^z$ or $A(n) < \mathcal{F}(n) e^{-z}$ for $z = C - 1$.
    have h_bound : ∀ C : ℝ, C ≥ 2 → ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j →
      (({n : ℕ | C < |Real.log (A n) - Real.log (F n)|} ∩ Set.Ico (2 ^ j) (2 ^ (j + 1))).ncard : ℝ) ≤ (2 * (C₂ + C₃) * Real.exp (-2 * (C - 1))) * 2 ^ j := by
        intro C hC
        obtain ⟨X₀, hX₀⟩ := h (C - 1) (by linarith)
        obtain ⟨j1, hj1⟩ := F_dyadic_close 1 zero_lt_one
        use max (Nat.log 2 X₀ + 1) j1 + 1;
        intro j hj
        have h_block : {n : ℕ | C < |Real.log (A n) - Real.log (F n)|} ∩ Set.Ico (2 ^ j) (2 ^ (j + 1)) ⊆ eventAle (calF ((2 ^ j : ℕ) : ℝ) * Real.exp (-(C - 1))) ∪ eventAgt (calF ((2 ^ j : ℕ) : ℝ) * Real.exp (C - 1)) := by
          intro n hn; simp_all +decide [ eventAle, eventAgt ] ;
          cases abs_cases ( Real.log ( A n ) - Real.log ( F n ) ) <;> simp_all +decide [ abs_le ];
          · right;
            rw [ ← Real.log_lt_log_iff ( by exact mul_pos ( calF_pos _ ) ( Real.exp_pos _ ) ) ( Nat.cast_pos.mpr <| Nat.pos_of_ne_zero <| by
              exact Nat.ne_of_gt <| Nat.sInf_mem ( show { m : ℕ | 1 ≤ m ∧ ¬m ∣ B n }.Nonempty from ⟨ A n, Nat.sInf_mem <| show { m : ℕ | 1 ≤ m ∧ ¬m ∣ B n }.Nonempty from by
                                                                                                                            exact ⟨ B n + 1, Nat.succ_pos _, Nat.not_dvd_of_pos_of_lt ( Nat.centralBinom_pos _ ) ( Nat.lt_succ_self _ ) ⟩ ⟩ ) |>.1 ), Real.log_mul ( by exact ne_of_gt <| calF_pos _ ) ( by positivity ), Real.log_exp ];
            linarith [ hj1 j ( by linarith ) n hn.2.1 hn.2.2 ];
          · left;
            rw [ ← Real.log_le_log_iff ( Nat.cast_pos.mpr <| Nat.pos_of_ne_zero <| by
              exact Nat.ne_of_gt <| Nat.sInf_mem ( show { m : ℕ | 1 ≤ m ∧ ¬m ∣ B n }.Nonempty from ⟨ B n + 1, Nat.succ_pos _, Nat.not_dvd_of_pos_of_lt ( Nat.centralBinom_pos _ ) ( Nat.lt_succ_self _ ) ⟩ ) |>.1 ) ( mul_pos ( calF_pos _ ) <| Real.exp_pos _ ), Real.log_mul ( by exact ne_of_gt <| calF_pos _ ) <| by positivity, Real.log_exp ];
            linarith [ hj1 j ( by linarith ) n hn.2.1 hn.2.2 ];
        have h_card : (({n : ℕ | C < |Real.log (A n) - Real.log (F n)|} ∩ Set.Ico (2 ^ j) (2 ^ (j + 1))).ncard : ℝ) ≤ PP (2 ^ j) (eventAle (calF ((2 ^ j : ℕ) : ℝ) * Real.exp (-(C - 1))) ∪ eventAgt (calF ((2 ^ j : ℕ) : ℝ) * Real.exp (C - 1))) * 2 ^ j := by
          have h_card : (({n : ℕ | C < |Real.log (A n) - Real.log (F n)|} ∩ Set.Ico (2 ^ j) (2 ^ (j + 1))).ncard : ℝ) ≤ PP (2 ^ j) ({n : ℕ | C < |Real.log (A n) - Real.log (F n)|} ∩ Set.Ico (2 ^ j) (2 ^ (j + 1))) * 2 ^ j := by
            unfold PP; norm_num [ Set.ncard_eq_toFinset_card' ] ;
            refine' Finset.card_mono _;
            simp +contextual [ Finset.subset_iff, pow_succ' ];
          refine le_trans h_card ?_;
          gcongr;
          apply_rules [ PP_mono ];
        have h_card_union : PP (2 ^ j) (eventAle (calF ((2 ^ j : ℕ) : ℝ) * Real.exp (-(C - 1))) ∪ eventAgt (calF ((2 ^ j : ℕ) : ℝ) * Real.exp (C - 1))) ≤ PP (2 ^ j) (eventAle (calF ((2 ^ j : ℕ) : ℝ) * Real.exp (-(C - 1)))) + PP (2 ^ j) (eventAgt (calF ((2 ^ j : ℕ) : ℝ) * Real.exp (C - 1))) := by
          apply PP_union_le;
        have := hX₀ ( 2 ^ j ) ( by linarith [ Nat.le_max_left ( Nat.log 2 X₀ + 1 ) j1, Nat.le_max_right ( Nat.log 2 X₀ + 1 ) j1, Nat.lt_pow_of_log_lt one_lt_two ( by linarith [ Nat.le_max_left ( Nat.log 2 X₀ + 1 ) j1, Nat.le_max_right ( Nat.log 2 X₀ + 1 ) j1 ] : Nat.log 2 X₀ < j ) ] ) ; norm_num at *;
        exact h_card.trans ( mul_le_mul_of_nonneg_right ( h_card_union.trans ( by nlinarith [ Real.exp_pos ( - ( 2 * ( C - 1 ) ) ) ] ) ) ( by positivity ) );
    -- Apply the dyadic-global lemma to conclude the proof.
    have h_dyadic_global : ∀ C : ℝ, C ≥ 2 → upperDensity {n : ℕ | C < |Real.log (A n) - Real.log (F n)|} ≤ 2 * (2 * (C₂ + C₃) * Real.exp (-2 * (C - 1))) := by
      intros C hC
      obtain ⟨ j0, hj0 ⟩ := h_bound C hC
      apply dyadic_global
      generalize_proofs at *;
      · positivity;
      · exact Filter.eventually_atTop.mpr ⟨ j0, hj0 ⟩;
    have h_tendsto_zero : Filter.Tendsto (fun C : ℝ => 2 * (2 * (C₂ + C₃) * Real.exp (-2 * (C - 1)))) Filter.atTop (nhds 0) := by
      simpa [sub_eq_add_neg] using tendsto_const_nhds.mul ( tendsto_const_nhds.mul ( Real.tendsto_exp_atBot.comp <| Filter.tendsto_neg_atTop_atBot.comp <| Filter.tendsto_id.atTop_add tendsto_const_nhds |> Filter.Tendsto.const_mul_atTop zero_lt_two ) );
    refine' squeeze_zero_norm' _ h_tendsto_zero;
    filter_upwards [ Filter.eventually_ge_atTop 2 ] with C hC using by rw [ Real.norm_of_nonneg ( upperDensity_nonneg _ ) ] ; exact h_dyadic_global C hC;
  -- Since $T(n) = R(n) + K$ for $n \geq 2$, and $K$ is a constant, we can use the fact that $Odens$ is preserved under adding a constant.
  have hT_eq_R_plus_K : ∀ n ≥ 2, Real.log (A n) - Real.sqrt (cval * Real.log n) - (1 / 4) * Real.log (Real.log n) = Real.log (A n) - Real.log (F n) + ((1 / 2) * Real.log 2 + (1 / 4) * Real.log (Real.log 2)) := by
    intro n hn; rw [ show F n = Real.sqrt 2 * ( Real.log 2 ) ^ ( 1 / 4 : ℝ ) * ( Real.log n ) ^ ( 1 / 4 : ℝ ) * Real.exp ( Real.sqrt ( Real.log 2 * Real.log n ) ) by rw [ F ] ; split_ifs <;> linarith ] ; norm_num [ Real.log_mul, Real.log_sqrt, Real.log_exp, hn, ne_of_gt, Real.log_pos, Real.log_lt_log ] ; ring_nf;
    rw [ Real.log_mul, Real.log_mul, Real.log_mul, Real.log_sqrt, Real.log_rpow, Real.log_rpow, Real.log_exp ] <;> ring_nf <;> norm_num [ Real.log_pos, show ( n : ℝ ) ≥ 2 by norm_cast ];
    exacts [ by rw [ show cval = Real.log 2 by rfl ] ; ring_nf, Real.log_pos <| by norm_cast, by positivity, by positivity, by exact ne_of_gt <| Real.rpow_pos_of_pos ( Real.log_pos <| by norm_cast ) _, ⟨ by positivity, by exact ne_of_gt <| Real.rpow_pos_of_pos ( Real.log_pos <| by norm_cast ) _ ⟩ ];
  have hT_eq_R_plus_K : ∀ C : ℝ, upperDensity {n | C < |Real.log (A n) - Real.sqrt (cval * Real.log n) - (1 / 4) * Real.log (Real.log n)|} ≤ upperDensity {n | C - |(1 / 2) * Real.log 2 + (1 / 4) * Real.log (Real.log 2)| < |Real.log (A n) - Real.log (F n)|} := by
    intros C
    apply upperDensity_mono;
    intro n hn; by_cases hn' : 2 ≤ n <;> simp_all +decide ;
    · cases abs_cases ( Real.log ( A n ) - Real.log ( F n ) + ( 2⁻¹ * Real.log 2 + 4⁻¹ * Real.log ( Real.log 2 ) ) ) <;> cases abs_cases ( Real.log ( A n ) - Real.log ( F n ) ) <;> cases abs_cases ( 2⁻¹ * Real.log 2 + 4⁻¹ * Real.log ( Real.log 2 ) ) <;> linarith;
    · interval_cases n <;> norm_num [ A, F ] at *; all_goals exact lt_of_le_of_lt ( sub_le_self _ ( abs_nonneg _ ) ) hn;
  refine' squeeze_zero ( fun C => upperDensity_nonneg _ ) hT_eq_R_plus_K _;
  convert hOdens.comp ( show Filter.Tendsto ( fun t : ℝ => t - |1 / 2 * Real.log 2 + 1 / 4 * Real.log ( Real.log 2 )| ) Filter.atTop Filter.atTop from Filter.tendsto_id.atTop_add tendsto_const_nhds ) using 1 <;> rfl

end Erdos731
end
