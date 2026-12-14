import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart086
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart087

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperHPacking

namespace Wu2008DoubleSieve.SingleUpperHPacking

open Finset Set Real Filter SingleUpperCounts SingleUpperSplice SingleUpperLowPacking

open SingleUpperHSource SingleUpperNormalization

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def sample (Q : Finset ℝ) (a : ℝ) : ℝ :=
  if h : (Q.filter (fun q => q ≤ a)).Nonempty then
    (Q.filter (fun q => q ≤ a)).max' h
  else truncatedSixthLowerAlpha/2

theorem sample_mem_le {Q : Finset ℝ} {a : ℝ}
    (hQ : truncatedSixthLowerAlpha/2 ∈ Q) (ha : truncatedSixthLowerAlpha/2 ≤ a) :
    sample Q a ∈ Q ∧ sample Q a ≤ a := by
  have h : (Q.filter (fun q => q ≤ a)).Nonempty :=
    ⟨truncatedSixthLowerAlpha/2,mem_filter.mpr ⟨hQ,ha⟩⟩
  unfold sample
  rw [dite_eq_left h]
  exact mem_filter.mp (max'_mem _ h)

noncomputable def packingMass (Q : Finset ℝ) (N : ℕ) (δ η Δ a : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n,
    (effective δ (argument δ (sample Q (gamma5GainPoint N Δ a j)))+η) *
      boxTheta N ((N : ℝ)^(1/2-δ))
        (convolutionWuWindows N Δ (fun _ : Fin 1 => gamma5GainEnd N Δ a j))

theorem grid_upper {δ η : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hη : 0 < η)
    (Q : Finset ℝ) (hanchor : truncatedSixthLowerAlpha/2 ∈ Q)
    (hQ : ∀ q ∈ Q, truncatedSixthLowerAlpha/2 ≤ q ∧ q ≤ (1/2-δ)/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ Δ : ℝ, 1+log (N : ℝ)^(-4 : ℝ) ≤ Δ →
        Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ a : ℝ, ∀ n : ℕ, truncatedSixthLowerAlpha/2 ≤ a →
        gamma5GainPoint N Δ a n ≤ (1/2-δ)/2 →
      (∑ p ∈ primeWindow N ((N : ℝ)^a) ((N : ℝ)^gamma5GainPoint N Δ a n),
        (sieveCount N p N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ)) ≤
        packingMass Q N δ η Δ a n := by
  obtain ⟨T,hT4,hT⟩ := finite_samples hδ hδhi hη Q hQ
  refine ⟨T,hT4,?_⟩
  intro N hN he Δ hΔlo hΔhi a n ha hn
  have hN4 := hT4.trans hN
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 2 ≤ N by omega)
  have hΔ : 1 < Δ := by
    have hp : 0 < log (N : ℝ)^(-4 : ℝ) := rpow_pos_of_pos (log_pos hNr) _
    linarith
  have hm := (gamma5Gain_point_strictMono hNr hΔ a).monotone
  rw [SingleUpperLowPacking.grid_sum (by omega) hΔ]
  apply sum_le_sum
  intro j hj
  have hjn : j+1 ≤ n := by have := mem_range.mp hj; omega
  have haj : a ≤ gamma5GainPoint N Δ a j := by
    simpa only [gamma5GainPoint,Nat.cast_zero,zero_mul,add_zero] using hm (Nat.zero_le j)
  have hs := sample_mem_le hanchor (ha.trans haj)
  exact hT N hN he _ hs.1 Δ hΔlo hΔhi _ _ hs.2 (hm (by omega))
    ((hm hjn).trans hn) (gamma5Gain_end_lower hNr hΔ a j)

theorem low_packing_upper {δ η : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hη : 0 < η)
    (Q : Finset ℝ) (hanchor : truncatedSixthLowerAlpha/2 ∈ Q)
    (hQ : ∀ q ∈ Q, truncatedSixthLowerAlpha/2 ≤ q ∧ q ≤ (1/2-δ)/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ Δ : ℝ, 1+log (N : ℝ)^(-4 : ℝ) ≤ Δ →
        Δ < 1+2*log (N : ℝ)^(-4 : ℝ) → ∀ r : ℝ,
      lowCount N δ r ≤ packingMass Q N δ η Δ
        (packingStart N δ Δ) (packingSize N δ Δ) := by
  obtain ⟨TG,hTG4,hG⟩ := grid_upper hδ hδhi hη Q hanchor hQ
  obtain ⟨TM,_,hM⟩ := mesh_small (show 0 < truncatedSixthLowerAlpha/2 by
    norm_num [truncatedSixthLowerAlpha])
  refine ⟨max TG TM,hTG4.trans (le_max_left _ _),?_⟩
  intro N hN he Δ hΔlo hΔhi r
  have hNG : TG ≤ N := (le_max_left _ _).trans hN
  have hNM : TM ≤ N := (le_max_right _ _).trans hN
  have hN4 := hTG4.trans hNG
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 2 ≤ N by omega)
  have hΔ : 1 < Δ := by
    have hp : 0 < log (N : ℝ)^(-4 : ℝ) := rpow_pos_of_pos (log_pos hNr) _
    linarith
  have hb := packing_start_bounds (by omega : 2 ≤ N) hδhi hΔ
  have hm := hM N hNM Δ hΔlo hΔhi
  have hg := hG N hNG he Δ hΔlo hΔhi (packingStart N δ Δ) (packingSize N δ Δ)
    (by linarith) ((packing_endpoint N δ Δ).le)
  rw [packing_endpoint] at hg
  apply le_trans _ hg
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have hw := mem_primeWindow.mp (mem_filter.mp hp).1
    exact mem_primeWindow.mpr ⟨hw.1,hw.2.1,
      (rpow_le_rpow_of_exponent_le hNr.le hb.2.le).trans hw.2.2.1,
      (mem_filter.mp hp).2⟩
  · intro p _ _
    unfold sieveCount
    positivity

theorem packing_exact {Q : Finset ℝ} {N : ℕ} {δ η Δ a : ℝ} {n : ℕ}
    (hN : 2 ≤ N) (hΔ : 1 < Δ)
    (hp : ∀ j ∈ range n, ∀ p ∈ primeWindow N
      ((N : ℝ)^gamma5GainPoint N Δ a j)
      ((N : ℝ)^gamma5GainPoint N Δ a (j+1)), 2 < p) :
    packingMass Q N δ η Δ a n =
      (4*logarithmicIntegral N*wuSingularSeries N/log N) *
      ∑ j ∈ range n, ∑ p ∈ primeWindow N
        ((N : ℝ)^gamma5GainPoint N Δ a j)
        ((N : ℝ)^gamma5GainPoint N Δ a (j+1)),
        (effective δ (argument δ (sample Q (gamma5GainPoint N Δ a j)))+η) /
          (((p : ℝ)-2)*((1/2-δ)-log p/log N)) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  unfold packingMass
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have hw : convolutionWuWindows N Δ (fun _ : Fin 1 => gamma5GainEnd N Δ a j) =
      (fun _ : Fin 1 => primeWindow N ((N : ℝ)^gamma5GainPoint N Δ a j)
        ((N : ℝ)^gamma5GainPoint N Δ a (j+1))) := by
    funext k
    change primeWindow N (gamma5GainEnd N Δ a j / Δ) (gamma5GainEnd N Δ a j) = _
    rw [gamma5Gain_end_lower hNr hΔ]
    rfl
  rw [hw,theta_single_exact hN _ (fun p h =>
    ⟨(mem_primeWindow.mp h).1,hp j hj p h,(mem_primeWindow.mp h).2.1⟩)]
  rw [mul_left_comm,mul_sum]
  congr 1
  apply sum_congr rfl
  intro p _
  ring

end Wu2008DoubleSieve.SingleUpperHPacking

end

section

-- Source: FifthHMesh

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

theorem fifthH_mesh_source {N : ℕ} {δ x y : ℝ}
    (hN : 1 < N) (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000)
    (hx : truncatedSixthLowerAlpha ≤ x) (hxy : x ≤ y)
    (hy : y ≤ truncatedSixthLowerBeta) :
    wuSourceBox 2 δ N 2 (truncatedSixthMassDelta N)
      ![(N : ℝ) ^ y, (N : ℝ) ^ x] := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hg := fifthPair_triangle_bounds hδ.le hδhi hx hxy hy
  have hd := truncatedSixthLower_depth_two hδ (by linarith)
  have hD := truncatedSixthMass_delta_legal hN
  refine ⟨le_rfl, hD.2.1, hD.2.2, ?_, ?_, ?_⟩
  · intro j k hjk
    have hj : j = 0 ∨ j = 1 := by omega
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
    · exact le_rfl
    · exact rpow_le_rpow_of_exponent_le hNR hxy
    · simp at hjk
    · exact le_rfl
  · intro j
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · exact rpow_le_rpow_of_exponent_le hNR (hd.le.trans (hx.trans hxy))
    · exact rpow_le_rpow_of_exponent_le hNR (hd.le.trans hx)
  · intro j
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · norm_num [Finset.prod_filter, Fin.prod_univ_two]
      change ((N : ℝ) ^ y) ^ 2 ≤ (N : ℝ) ^ (1 / 2 - δ)
      rw [← rpow_natCast, ← rpow_mul hN0.le]
      apply rpow_le_rpow_of_exponent_le hNR
      change y * 2 ≤ truncatedSixthLowerC δ
      linarith [hg.2.2.2.2.1, hg.2.2.2.2.2]
    · norm_num [Finset.prod_filter, Fin.prod_univ_two]
      change (N : ℝ) ^ y * ((N : ℝ) ^ x) ^ 2 ≤ (N : ℝ) ^ (1 / 2 - δ)
      rw [← rpow_natCast, ← rpow_mul hN0.le, ← rpow_add hN0]
      apply rpow_le_rpow_of_exponent_le hNR
      change y + x * 2 ≤ truncatedSixthLowerC δ
      linarith [hg.2.2.2.2.1, hg.2.2.2.2.2]

theorem fifthH_mesh_sum {N : ℕ} (hN : 1 < N) (a b c d : ℝ) (f : ℕ × ℕ → ℝ) :
    (∑ j ∈ truncatedSixthMassPacking N a b c d,
      ∑ p ∈ truncatedSixthMassPackingBox N a c j, f p) =
    ∑ p ∈ truncatedSixthClosurePairs N a (truncatedSixthMassTerminal N a b)
      c (truncatedSixthMassTerminal N c d), f p := by
  unfold truncatedSixthMassPacking truncatedSixthMassPackingBox truncatedSixthLowerBoxPairs
    truncatedSixthClosurePairs
  simp only [sum_product]
  rw [truncatedSixthMass_grid_sum hN a b]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [truncatedSixthMass_grid_sum hN c d]

theorem fifthH_mesh_subset {N : ℕ} {a b c d : ℝ}
    (hN : 1 < N) (hab : a ≤ b) (hcd : c ≤ d) :
    truncatedSixthClosurePairs N a (truncatedSixthMassTerminal N a b)
      c (truncatedSixthMassTerminal N c d) ⊆ truncatedSixthClosurePairs N a b c d := by
  intro p hp
  obtain ⟨hp, hq⟩ := mem_product.mp hp
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hp' := mem_primeWindow.mp hp
  have hq' := mem_primeWindow.mp hq
  exact mem_product.mpr ⟨mem_primeWindow.mpr ⟨hp'.1, hp'.2.1, hp'.2.2.1,
    hp'.2.2.2.trans_le (rpow_le_rpow_of_exponent_le hNR
      (truncatedSixthMass_grid_terminal_bounds hN hab).2.1)⟩,
    mem_primeWindow.mpr ⟨hq'.1, hq'.2.1, hq'.2.2.1,
    hq'.2.2.2.trans_le (rpow_le_rpow_of_exponent_le hNR
      (truncatedSixthMass_grid_terminal_bounds hN hcd).2.1)⟩⟩

theorem fifthH_mesh_raw {δ s η a b c d : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) (hη : 0 < η)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (ha : truncatedSixthLowerAlpha ≤ a) (hd : d ≤ truncatedSixthLowerBeta)
    (hs : 1 ≤ s) (hs10 : s ≤ 10) (hsCell : s ≤ truncatedSixthLowerS δ b d) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (wuLowerCoefficient s + (wuImprovementLimit false δ s - η)) *
        truncatedSixthMassPackingTheta N δ a b c d ≤
      truncatedSixthClosureCount N a b c d := by
  obtain ⟨T, hT4, hraw⟩ := fifthH_original_cell_raw hδ (by linarith) hs hs10 hη
  refine ⟨T, hT4, ?_⟩
  intro N hN he
  have hN1 : 1 < N := by omega
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1.le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsum : (wuLowerCoefficient s + (wuImprovementLimit false δ s - η)) *
      truncatedSixthMassPackingTheta N δ a b c d ≤
      ∑ j ∈ truncatedSixthMassPacking N a b c d,
        ∑ p ∈ truncatedSixthMassPackingBox N a c j,
          (sieveCount N (p.1 * p.2) N ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ) := by
    unfold truncatedSixthMassPackingTheta
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_product.mp hj
    have hx := truncatedSixthMass_grid_point_bounds hN1 hab (mem_range.mp hj1)
    have hy := truncatedSixthMass_grid_point_bounds hN1 hcd (mem_range.mp hj2)
    have hxm := (truncatedSixthMass_grid_point_mono hN1 a).monotone (Nat.le_succ j.1)
    have hym := (truncatedSixthMass_grid_point_mono hN1 c).monotone (Nat.le_succ j.2)
    have hxy := hx.2.trans (hbc.trans (hy.1.trans hym))
    have hb := fifthH_mesh_source hN1 hδ hδhi (ha.trans (hx.1.trans hxm)) hxy (hy.2.trans hd)
    have hz : ∀ k : Fin 2, (N : ℝ) ^ truncatedSixthLowerAlpha ≤
        (![(N : ℝ) ^ truncatedSixthMassGridPoint N c (j.2 + 1),
          (N : ℝ) ^ truncatedSixthMassGridPoint N a (j.1 + 1)] k) / truncatedSixthMassDelta N := by
      intro k
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with rfl | rfl
      · simp only [Matrix.cons_val_zero]
        rw [truncatedSixthMass_grid_lower_endpoint hN1]
        exact rpow_le_rpow_of_exponent_le hNR (ha.trans (hab.trans (hbc.trans hy.1)))
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [truncatedSixthMass_grid_lower_endpoint hN1]
        exact rpow_le_rpow_of_exponent_le hNR (ha.trans hx.1)
    have hsep : (N : ℝ) ^ truncatedSixthMassGridPoint N a (j.1 + 1) ≤
        (N : ℝ) ^ truncatedSixthMassGridPoint N c (j.2 + 1) / truncatedSixthMassDelta N := by
      rw [truncatedSixthMass_grid_lower_endpoint hN1]
      exact rpow_le_rpow_of_exponent_le hNR (hx.2.trans (hbc.trans hy.1))
    have hbudget : ((N : ℝ) ^ truncatedSixthLowerAlpha) ^ s *
        ((N : ℝ) ^ truncatedSixthMassGridPoint N c (j.2 + 1) *
          (N : ℝ) ^ truncatedSixthMassGridPoint N a (j.1 + 1)) ≤
        (N : ℝ) ^ (1 / 2 - δ) := by
      rw [← rpow_mul hN0.le, ← rpow_add hN0, ← rpow_add hN0]
      apply rpow_le_rpow_of_exponent_le hNR
      have h := (le_div_iff₀ truncatedSixthLower_parameters.1).mp hsCell
      change _ ≤ truncatedSixthLowerC δ
      linarith
    exact (hraw N hN he _ _ hb hz hsep
      (rpow_le_rpow_of_exponent_le hNR (hy.2.trans hd)) hbudget).2
  rw [fifthH_mesh_sum hN1] at hsum
  apply hsum.trans
  apply sum_le_sum_of_subset_of_nonneg (fifthH_mesh_subset hN1 hab hcd)
  intro p _ _
  unfold sieveCount
  positivity

end Wu2008DoubleSieve

end

section

-- Source: FifthHMeshCount

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem fifthH_mesh_box_theta_lower {N : ℕ} {δ a c x y Δ : ℝ}
    (hN : 4 ≤ N)
    (hxy : x + y < truncatedSixthLowerC δ)
    (ha : (N : ℝ) ^ a ≤ (N : ℝ) ^ x / Δ)
    (hc : (N : ℝ) ^ c ≤ (N : ℝ) ^ y / Δ) :
    (4 * logarithmicIntegral N * wuSingularSeries N /
        ((truncatedSixthLowerC δ - a - c) * log N)) *
      (∑ p ∈ truncatedSixthLowerBoxPairs N Δ x y, 1 / ((p.1 : ℝ) * p.2)) ≤
      boxTheta N ((N : ℝ) ^ truncatedSixthLowerC δ)
        (convolutionWuWindows N Δ ![(N : ℝ) ^ y, (N : ℝ) ^ x]) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNR : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog := log_pos hNR
  have hC := wuSingularSeries_pos N (by omega)
  have hli : 0 ≤ logarithmicIntegral N :=
    (show (0 : ℝ) ≤ N / (2 * log N) by positivity).trans (box_trueLi_lower hN)
  have hW : convolutionWuWindows N Δ ![(N : ℝ) ^ y, (N : ℝ) ^ x] =
      ![primeWindow N ((N : ℝ) ^ y / Δ) ((N : ℝ) ^ y),
        primeWindow N ((N : ℝ) ^ x / Δ) ((N : ℝ) ^ x)] := by
    funext j
    have hj : j.val = 0 ∨ j.val = 1 := by omega
    rcases hj with hj | hj
    · have hj0 : j = 0 := Fin.ext hj
      subst j
      rfl
    · have hj1 : j = 1 := Fin.ext hj
      subst j
      rfl
  unfold boxTheta
  rw [hW]
  have hsum :
      wuSingularSeries N / ((truncatedSixthLowerC δ - a - c) * log N) *
        (∑ p ∈ truncatedSixthLowerBoxPairs N Δ x y, 1 / ((p.1 : ℝ) * p.2)) ≤
      ∑ e ∈ boxConvolutionSupport
        ![primeWindow N ((N : ℝ) ^ y / Δ) ((N : ℝ) ^ y),
          primeWindow N ((N : ℝ) ^ x / Δ) ((N : ℝ) ^ x)],
        (convolutionCoeff
          ![primeWindow N ((N : ℝ) ^ y / Δ) ((N : ℝ) ^ y),
            primeWindow N ((N : ℝ) ^ x / Δ) ((N : ℝ) ^ x)] e : ℝ) *
          (wuSingularSeries (e * N) / ((Nat.totient e : ℝ) *
            log ((N : ℝ) ^ truncatedSixthLowerC δ / e))) := by
    rw [truncatedSixthLower_two_window_sum]
    unfold truncatedSixthLowerBoxPairs
    rw [mul_sum, sum_product, sum_product, sum_comm]
    apply sum_le_sum
    intro q hq
    apply sum_le_sum
    intro p hp
    have hp' := mem_primeWindow.mp hp
    have hq' := mem_primeWindow.mp hq
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.1.pos
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq'.1.pos
    have he0 : 0 < q * p := mul_pos hq'.1.pos hp'.1.pos
    have heR : (0 : ℝ) < (q * p : ℕ) := by exact_mod_cast he0
    have hlo : (N : ℝ) ^ (a + c) ≤ (q * p : ℕ) := by
      rw [Nat.cast_mul, rpow_add hN0, mul_comm (q : ℝ)]
      exact mul_le_mul (ha.trans hp'.2.2.1) (hc.trans hq'.2.2.1)
        (rpow_nonneg hN0.le _) hp0.le
    have hup : (q * p : ℕ) < (N : ℝ) ^ truncatedSixthLowerC δ := by
      have hprod : (q * p : ℕ) ≤ (N : ℝ) ^ (x + y) := by
        rw [Nat.cast_mul, rpow_add hN0, mul_comm (q : ℝ)]
        exact mul_le_mul hp'.2.2.2.le hq'.2.2.2.le hq0.le (rpow_nonneg hN0.le _)
      apply hprod.trans_lt (rpow_lt_rpow_of_exponent_lt hNR ?_)
      exact hxy
    have hlpos : 0 < log ((N : ℝ) ^ truncatedSixthLowerC δ / (q * p : ℕ)) :=
      log_pos ((one_lt_div heR).mpr hup)
    have hlup : log ((N : ℝ) ^ truncatedSixthLowerC δ / (q * p : ℕ)) ≤
        (truncatedSixthLowerC δ - a - c) * log N := by
      have hlogprod := log_le_log (rpow_pos_of_pos hN0 _) hlo
      rw [log_rpow hN0] at hlogprod
      rw [log_div (rpow_pos_of_pos hN0 _).ne' heR.ne', log_rpow hN0]
      nlinarith
    have htpos : (0 : ℝ) < Nat.totient (q * p) := by exact_mod_cast Nat.totient_pos.mpr he0
    have htot : (Nat.totient (q * p) : ℝ) ≤ (q * p : ℕ) := by exact_mod_cast Nat.totient_le (q * p)
    have hCmul := wuSingularSeries_le_mul (N := N) (d := q * p) (by omega) he0
    have hCmul0 : 0 ≤ wuSingularSeries (q * p * N) := (hC.trans_le hCmul).le
    calc
      _ = wuSingularSeries N / ((q * p : ℕ) *
          ((truncatedSixthLowerC δ - a - c) * log N)) := by
            push_cast
            simp only [div_eq_mul_inv, mul_inv]
            ring
      _ ≤ _ := by
        change _ ≤ wuSingularSeries (q * p * N) /
          ((Nat.totient (q * p) : ℝ) * log ((N : ℝ) ^ truncatedSixthLowerC δ / (q * p : ℕ)))
        gcongr
  have h := mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hli)
  simpa only [div_eq_mul_inv, mul_assoc] using h

theorem fifthH_mesh_theta_lower {N : ℕ} {δ a b c d : ℝ}
    (hN : 4 ≤ N) (hab : a ≤ b) (hcd : c ≤ d)
    (hbd : b + d < truncatedSixthLowerC δ) :
    (4 * logarithmicIntegral N * wuSingularSeries N /
      ((truncatedSixthLowerC δ - a - c) * log N)) *
      truncatedSixthMassPackingReciprocal N a b c d ≤
      truncatedSixthMassPackingTheta N δ a b c d := by
  unfold truncatedSixthMassPackingReciprocal truncatedSixthMassPackingTheta
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  obtain ⟨hj1, hj2⟩ := mem_product.mp hj
  have hN1 : 1 < N := by omega
  have hx := truncatedSixthMass_grid_point_bounds hN1 hab (mem_range.mp hj1)
  have hy := truncatedSixthMass_grid_point_bounds hN1 hcd (mem_range.mp hj2)
  apply fifthH_mesh_box_theta_lower hN ((add_le_add hx.2 hy.2).trans_lt hbd)
  · rw [truncatedSixthMass_grid_lower_endpoint hN1]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1.le) hx.1
  · rw [truncatedSixthMass_grid_lower_endpoint hN1]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1.le) hy.1

theorem fifthH_mesh_theta_sharp {δ a b c d ε : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (ha0 : 0 < a) (hc0 : 0 < c)
    (hbd : b + d < truncatedSixthLowerC δ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (truncatedSixthMassRectangleCoefficient δ a b c d - ε) * truncatedSixthMassScale N ≤
        truncatedSixthMassPackingTheta N δ a b c d := by
  have hL1 : 0 ≤ log (b / a) := log_nonneg ((one_le_div ha0).mpr hab)
  have hL2 : 0 ≤ log (d / c) := log_nonneg ((one_le_div hc0).mpr hcd)
  have hD : 0 < truncatedSixthLowerC δ - a - c := by
    linarith
  let K := truncatedSixthMassRectangleCoefficient δ a b c d
  have hK : 0 ≤ K := by dsimp [K, truncatedSixthMassRectangleCoefficient]; positivity
  let τ := ε / (4 * (K + 1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτeq : τ * (4 * (K + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  have hKτ : K * τ < ε / 2 := by nlinarith
  have hrat : K - ε / 2 < K / (1 + τ) := by
    apply (lt_div_iff₀ (by positivity : 0 < 1 + τ)).mpr
    nlinarith
  obtain ⟨T, hT4, hli⟩ := omega3X_trueLi_sharp_lower hτ
  have hmass := (truncatedSixthMass_packing_reciprocal_tendsto ha0 hab hc0 hcd).const_mul
    (4 / ((1 + τ) * (truncatedSixthLowerC δ - a - c)))
  have hlimit : 4 / ((1 + τ) * (truncatedSixthLowerC δ - a - c)) *
      (log (b / a) * log (d / c)) = K / (1 + τ) := by
    dsimp [K, truncatedSixthMassRectangleCoefficient]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hlimit] at hmass
  have he := hmass.eventually (lt_mem_nhds (show K - ε < K / (1 + τ) by linarith))
  filter_upwards [he, eventually_ge_atTop T] with N hm hN
  have hN4 := hT4.trans hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC := wuSingularSeries_pos N (by omega)
  have hR : 0 ≤ truncatedSixthMassPackingReciprocal N a b c d := by
    unfold truncatedSixthMassPackingReciprocal
    exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by positivity))
  have hscale : 0 ≤ truncatedSixthMassScale N := by
    unfold truncatedSixthMassScale
    positivity
  change K - ε < 4 / ((1 + τ) * (truncatedSixthLowerC δ - a - c)) *
    truncatedSixthMassPackingReciprocal N a b c d at hm
  calc
    _ ≤ (4 / ((1 + τ) * (truncatedSixthLowerC δ - a - c)) *
        truncatedSixthMassPackingReciprocal N a b c d) * truncatedSixthMassScale N :=
      mul_le_mul_of_nonneg_right hm.le hscale
    _ = (4 * wuSingularSeries N /
        ((1 + τ) * (truncatedSixthLowerC δ - a - c) * log N) *
        truncatedSixthMassPackingReciprocal N a b c d) * ((N : ℝ) / log N) := by
      dsimp [truncatedSixthMassScale]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ ≤ (4 * wuSingularSeries N /
        ((1 + τ) * (truncatedSixthLowerC δ - a - c) * log N) *
        truncatedSixthMassPackingReciprocal N a b c d) * ((1 + τ) * logarithmicIntegral N) :=
      mul_le_mul_of_nonneg_left (hli N hN) (by positivity)
    _ = (4 * logarithmicIntegral N * wuSingularSeries N /
        ((truncatedSixthLowerC δ - a - c) * log N)) *
        truncatedSixthMassPackingReciprocal N a b c d := by field_simp
    _ ≤ _ := fifthH_mesh_theta_lower hN4 hab hcd hbd

theorem fifthH_inner_cell_count {δ η ε : ℝ} {n : ℕ} {j : ℕ × ℕ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) (hη : 0 < η) (hε : 0 < ε)
    (hj : j ∈ fifthPairInner n) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (max 0 (wuLowerCoefficient (truncatedSixthLowerS δ
          (truncatedSixthClosureHi n j.1) (truncatedSixthClosureHi n j.2)) +
        (wuImprovementLimit false δ (truncatedSixthLowerS δ
          (truncatedSixthClosureHi n j.1) (truncatedSixthClosureHi n j.2)) - η)) *
        truncatedSixthClosureRcoef δ n j - ε) * truncatedSixthMassScale N ≤
      truncatedSixthClosureCount N
        (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
        (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2) := by
  let s := truncatedSixthLowerS δ (truncatedSixthClosureHi n j.1)
    (truncatedSixthClosureHi n j.2)
  let L := wuLowerCoefficient s + (wuImprovementLimit false δ s - η)
  change ∀ᶠ N : ℕ in atTop, Even N →
    (max 0 L * truncatedSixthClosureRcoef δ n j - ε) * truncatedSixthMassScale N ≤ _
  by_cases hL : L ≤ 0
  · filter_upwards [eventually_ge_atTop (4 : ℕ)] with N hN _
    rw [max_eq_left hL, zero_mul, zero_sub]
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le)
      (truncatedSixthClosure_scale_nonneg hN)).trans
      (truncatedSixthClosure_count_nonneg _ _ _ _ _)
  · have hL0 : 0 < L := lt_of_not_ge hL
    have hg := fifthPair_inner_geometry hj
    have hab := (truncatedSixthClosure_lo_lt_hi n j.1).le
    have hcd := (truncatedSixthClosure_lo_lt_hi n j.2).le
    have hs := fifthPair_triangle_bounds hδ.le hδhi (hg.1.trans hab)
      (hg.2.1.trans hcd) hg.2.2
    obtain ⟨T, hT4, hraw⟩ := fifthH_mesh_raw hδ hδhi hη hab hg.2.1 hcd hg.1
      hg.2.2 (by dsimp [s]; linarith [hs.2.2.1] : 1 ≤ s)
      (by dsimp [s]; linarith [hs.2.2.2.1] : s ≤ 10) (le_refl s)
    filter_upwards [eventually_ge_atTop T,
      fifthH_mesh_theta_sharp hab hcd
        (truncatedSixthLower_parameters.1.trans_le hg.1)
        (truncatedSixthLower_parameters.1.trans_le (hg.1.trans (hab.trans hg.2.1)))
        (fifthPair_inner_level hδ.le hδhi hj)
        (show 0 < ε / L by positivity)] with N hN hm he
    have hact := hraw N hN he
    have hmass := mul_le_mul_of_nonneg_left hm hL0.le
    have heq : L * ((truncatedSixthClosureRcoef δ n j - ε / L) *
        truncatedSixthMassScale N) =
        (L * truncatedSixthClosureRcoef δ n j - ε) * truncatedSixthMassScale N := by
      field_simp
    change L * ((truncatedSixthClosureRcoef δ n j - ε / L) *
      truncatedSixthMassScale N) ≤ _ at hmass
    rw [heq] at hmass
    rw [max_eq_right hL0.le]
    exact hmass.trans hact

end Wu2008DoubleSieve

end

section

-- Source: FifthHFamily

namespace Wu2008DoubleSieve

noncomputable def fifthHWeight (δ : ℝ) (n : ℕ) (j : ℕ × ℕ) : ℝ :=
  wuLowerCoefficient (truncatedSixthLowerS δ (truncatedSixthClosureHi n j.1)
    (truncatedSixthClosureHi n j.2)) +
  wuImprovementLimit false δ (truncatedSixthLowerS δ (truncatedSixthClosureHi n j.1)
    (truncatedSixthClosureHi n j.2))

open Finset Real Filter

open scoped Classical Topology

noncomputable def fifthHCellSum (δ : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ fifthPairInner n, fifthHWeight δ n j * truncatedSixthClosureRcoef δ n j

noncomputable def fifthHPerturbedSum (δ η : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ fifthPairInner n,
    max 0 (fifthHWeight δ n j - η) * truncatedSixthClosureRcoef δ n j

noncomputable def fifthHTotalR (δ : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ fifthPairInner n, truncatedSixthClosureRcoef δ n j

theorem fifthH_perturbation {δ : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1 / 1000)
    (η : ℝ) (n : ℕ) :
    fifthHCellSum δ n - η * fifthHTotalR δ n ≤ fifthHPerturbedSum δ η n := by
  unfold fifthHCellSum fifthHTotalR fifthHPerturbedSum
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro j hj
  have h := mul_le_mul_of_nonneg_right
    (le_max_right 0 (fifthHWeight δ n j - η))
    (fifthPair_rcoef_nonneg hδ hδhi hj)
  simpa only [sub_mul] using h

theorem fifthH_family_count {δ η ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) (hη : 0 < η) (hε : 0 < ε)
    (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (fifthHPerturbedSum δ η n - ε) * truncatedSixthMassScale N ≤ (fifthPairCount N : ℝ) := by
  let C : ℝ := (fifthPairInner n).card
  let e := ε / (C + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  have hclass := (eventually_all_finset (fifthPairInner n)).mpr
    (fun j hj => fifthH_inner_cell_count hδ hδhi hη he hj)
  filter_upwards [hclass, eventually_ge_atTop (4 : ℕ)] with N hclass hN hEven
  have h1 := sum_le_sum (fun j hj => hclass j hj hEven)
  simp only [← add_sub_assoc] at h1
  change (∑ j ∈ fifthPairInner n, (max 0 (fifthHWeight δ n j - η) *
    truncatedSixthClosureRcoef δ n j - e) * truncatedSixthMassScale N) ≤ _ at h1
  rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul] at h1
  have hmain := h1.trans (fifthPair_family_counts_le (by omega))
  have hbudget : C * e ≤ ε := by
    dsimp [e]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < C + 1)]
    nlinarith
  have hpaid := mul_le_mul_of_nonneg_right hbudget (truncatedSixthClosure_scale_nonneg hN)
  change (_ - C * e) * truncatedSixthMassScale N ≤ _ at hmain
  unfold fifthHPerturbedSum
  nlinarith

theorem fifthH_unperturbed_family_count {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) (hε : 0 < ε) (n : ℕ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (fifthHCellSum δ n - ε) * truncatedSixthMassScale N ≤ (fifthPairCount N : ℝ) := by
  have hR : 0 ≤ fifthHTotalR δ n :=
    sum_nonneg (fun _ hj => fifthPair_rcoef_nonneg hδ.le hδhi hj)
  let η := min 1 (ε / (2 * (fifthHTotalR δ n + 1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηcost : η * fifthHTotalR δ n ≤ ε / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (fifthHTotalR δ n + 1))).mp
      (min_le_right 1 (ε / (2 * (fifthHTotalR δ n + 1))))
    change η * (2 * (fifthHTotalR δ n + 1)) ≤ ε at h
    nlinarith
  have hmain := fifthH_family_count hδ hδhi hη (half_pos hε) n
  obtain ⟨T, hT⟩ := eventually_atTop.mp hmain
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN he
  have hN4 := (le_max_left 4 T).trans hN
  apply le_trans (mul_le_mul_of_nonneg_right
    (show fifthHCellSum δ n - ε ≤ fifthHPerturbedSum δ η n - ε / 2 by
      linarith [fifthH_perturbation hδ.le hδhi η n]) (truncatedSixthClosure_scale_nonneg hN4))
  exact hT N ((le_max_right 4 T).trans hN) he

end Wu2008DoubleSieve

end

section

-- Source: FifthHDCT

namespace Wu2008DoubleSieve

open Finset Set Real Filter MeasureTheory

open scoped Classical Topology

noncomputable def fifthHEffectiveWeight (δ : ℝ) (n : ℕ) (j : ℕ × ℕ) : ℝ :=
  truncatedSixthClosureCoefficient true δ (truncatedSixthLowerS δ
    (truncatedSixthClosureHi n j.1) (truncatedSixthClosureHi n j.2))

noncomputable def fifthHDensity (δ : ℝ) (n : ℕ) (j : ℕ × ℕ) : ℝ :=
  fifthHEffectiveWeight δ n j /
    (max truncatedSixthLowerAlpha (truncatedSixthClosureUpper n j).1 *
      max truncatedSixthLowerAlpha (truncatedSixthClosureUpper n j).2 *
      max (2 * truncatedSixthLowerAlpha)
        (truncatedSixthLowerC δ - (truncatedSixthClosureLower n j).1 -
          (truncatedSixthClosureLower n j).2))

noncomputable def fifthHStep (δ : ℝ) (n : ℕ) (v : ℝ × ℝ) : ℝ :=
  ∑ j ∈ fifthPairInner n,
    (truncatedSixthClosureCell n j).indicator (fun _ => fifthHDensity δ n j) v

noncomputable def fifthHKernel (δ : ℝ) (v : ℝ × ℝ) : ℝ :=
  if v ∈ fifthPairRegion then
    truncatedSixthClosureCoefficient true δ (truncatedSixthLowerS δ v.1 v.2) /
      (v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2)) else 0

theorem fifthH_density_bounds {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) (n : ℕ) (j : ℕ × ℕ) :
    0 ≤ fifthHDensity δ n j ∧
      fifthHDensity δ n j ≤ fifthPairKernelBound := by
  have hα := truncatedSixthLower_parameters.1
  have hβ := hα
  have hw := truncatedSixthClosure_coefficient_bounds hδ (by linarith) true
    (truncatedSixthLowerS δ (truncatedSixthClosureHi n j.1) (truncatedSixthClosureHi n j.2))
  have hx : 0 < max truncatedSixthLowerAlpha (truncatedSixthClosureUpper n j).1 :=
    hα.trans_le (le_max_left _ _)
  have hy : 0 < max truncatedSixthLowerAlpha (truncatedSixthClosureUpper n j).2 :=
    hβ.trans_le (le_max_left _ _)
  have hz : 0 < max (2 * truncatedSixthLowerAlpha)
      (truncatedSixthLowerC δ - (truncatedSixthClosureLower n j).1 -
        (truncatedSixthClosureLower n j).2) :=
    (mul_pos (by norm_num) hα).trans_le (le_max_left _ _)
  refine ⟨div_nonneg hw.1 (mul_nonneg (mul_nonneg hx.le hy.le) hz.le), ?_⟩
  apply div_le_div₀ (by norm_num : (0 : ℝ) ≤ 10) hw.2 (by positivity)
  exact mul_le_mul (mul_le_mul (le_max_left _ _) (le_max_left _ _) hβ.le hx.le)
    (le_max_left _ _) (by positivity) (mul_nonneg hx.le hy.le)

theorem fifthH_step_at_cell {δ : ℝ} {n : ℕ}
    {j : ℕ × ℕ} {v : ℝ × ℝ} (hj : j ∈ fifthPairInner n)
    (hv : v ∈ truncatedSixthClosureCell n j) :
    fifthHStep δ n v = fifthHDensity δ n j := by
  unfold fifthHStep
  rw [sum_eq_single j]
  · exact Set.indicator_of_mem hv _
  · intro k _ hkj
    exact Set.indicator_of_notMem (fun hk => hkj (truncatedSixthClosure_cell_unique hk hv)) _
  · exact fun hn => False.elim (hn hj)

theorem fifthH_step_zero {δ : ℝ} {n : ℕ} {v : ℝ × ℝ}
    (h : ∀ j ∈ fifthPairInner n, v ∉ truncatedSixthClosureCell n j) :
    fifthHStep δ n v = 0 := by
  exact sum_eq_zero (fun j hj => Set.indicator_of_notMem (h j hj) _)

theorem fifthH_step_outside {δ : ℝ} {v : ℝ × ℝ}
    (hv : v ∉ fifthPairRegion) (n : ℕ) :
    fifthHStep δ n v = 0 := by
  apply fifthH_step_zero
  intro j hj hvj
  have hg := fifthPair_inner_geometry hj
  exact hv ⟨hg.1.trans hvj.1.1,
    hvj.1.2.le.trans (hg.2.1.trans hvj.2.1), hvj.2.2.le.trans hg.2.2⟩

theorem fifthH_step_measurable (δ : ℝ) (n : ℕ) :
    Measurable (fifthHStep δ n) := by
  apply Finset.measurable_sum
  intro j _
  exact measurable_const.indicator (truncatedSixthClosure_cell_measurable n j)

theorem fifthH_step_bound {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) (n : ℕ) (v : ℝ × ℝ) :
    ‖fifthHStep δ n v‖ ≤
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
        (fun _ => fifthPairKernelBound) v := by
  have hK : 0 ≤ fifthPairKernelBound := by
    have hα := truncatedSixthLower_parameters.1
    have hβ := hα
    unfold fifthPairKernelBound
    positivity
  by_cases hex : ∃ j ∈ fifthPairInner n, v ∈ truncatedSixthClosureCell n j
  · obtain ⟨j, hj, hv⟩ := hex
    have hunit := truncatedSixthClosure_cell_mem (Finset.mem_filter.mp hj).1 hv
    have hunit' : v ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      ⟨⟨hunit.1.1, hunit.1.2.le⟩, ⟨hunit.2.1, hunit.2.2.le⟩⟩
    rw [fifthH_step_at_cell hj hv, Set.indicator_of_mem
      hunit']
    have hb := fifthH_density_bounds hδ hδhi n j
    simpa [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  · rw [fifthH_step_zero (by simpa only [not_exists, not_and] using hex), norm_zero]
    exact Set.indicator_nonneg (fun _ _ => hK) _

theorem fifthH_density_tendsto {δ : ℝ} {v : ℝ × ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000)
    (hv : v ∈ fifthPairRegion)
    (hc : ContinuousAt (truncatedSixthClosureCoefficient true δ) (truncatedSixthLowerS δ v.1 v.2)) :
    Tendsto (fun n => fifthHDensity δ n
      (truncatedSixthClosureIndex n v.1, truncatedSixthClosureIndex n v.2))
      atTop (𝓝 (fifthHKernel δ v)) := by
  let j := fun n => (truncatedSixthClosureIndex n v.1, truncatedSixthClosureIndex n v.2)
  have hr := hv
  have hb := fifthPair_region_bounds hδ.le hδhi hr
  have hx := truncatedSixthClosure_corner_tendsto hb.1.le
  have hy := truncatedSixthClosure_corner_tendsto hb.2.1.le
  have hscont : Continuous (fun v : ℝ × ℝ => truncatedSixthLowerS δ v.1 v.2) := by
    unfold truncatedSixthLowerS
    fun_prop
  have hlo : Tendsto (fun n => truncatedSixthClosureLower n (j n)) atTop (𝓝 v) :=
    hx.1.prodMk_nhds hy.1
  have hup : Tendsto (fun n => truncatedSixthClosureUpper n (j n)) atTop (𝓝 v) :=
    hx.2.prodMk_nhds hy.2
  have hw := hc.tendsto.comp (hscont.continuousAt.tendsto.comp hup)
  have hd := (((tendsto_const_nhds (x := truncatedSixthLowerAlpha)).max hx.2).mul
    ((tendsto_const_nhds (x := truncatedSixthLowerAlpha)).max hy.2)).mul
    ((tendsto_const_nhds (x := 2 * truncatedSixthLowerAlpha)).max
      (((tendsto_const_nhds (x := truncatedSixthLowerC δ)).sub hx.1).sub hy.1))
  have hde : max truncatedSixthLowerAlpha v.1 * max truncatedSixthLowerAlpha v.2 *
      max (2 * truncatedSixthLowerAlpha) (truncatedSixthLowerC δ - v.1 - v.2) =
      v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2) := by
    rw [max_eq_right hr.1, max_eq_right (hr.1.trans hr.2.1), max_eq_right hb.2.2.1]
  have hden : v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2) ≠ 0 := by
    have hα := truncatedSixthLower_parameters.1
    have hz : 0 < truncatedSixthLowerC δ - v.1 - v.2 := by linarith [hb.2.2.1]
    exact (mul_pos (mul_pos hb.1 hb.2.1) hz).ne'
  have hlim := hw.div hd (by rw [hde]; exact hden)
  change Tendsto (fun n => fifthHDensity δ n (j n)) atTop
    (𝓝 (truncatedSixthClosureCoefficient true δ (truncatedSixthLowerS δ v.1 v.2) /
      (max truncatedSixthLowerAlpha v.1 * max truncatedSixthLowerAlpha v.2 *
        max (2 * truncatedSixthLowerAlpha) (truncatedSixthLowerC δ - v.1 - v.2)))) at hlim
  rw [hde] at hlim
  simpa only [fifthHKernel, ite_eq_left hv] using hlim

theorem fifthH_step_tendsto {δ : ℝ} {v : ℝ × ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000)
    (hfront : v ∉ frontier (fifthPairRegion))
    (hc : ContinuousAt (truncatedSixthClosureCoefficient true δ) (truncatedSixthLowerS δ v.1 v.2)) :
    Tendsto (fun n => fifthHStep δ n v)
      atTop (𝓝 (fifthHKernel δ v)) := by
  by_cases hv : v ∈ fifthPairRegion
  · have hr := hv
    have hb := fifthPair_region_bounds hδ.le hδhi hr
    have hp := truncatedSixthLower_parameters
    have hx1 : v.1 < 1 := by linarith [hr.2.1, hr.2.2, hp.2.2.1, hp.2.2.2.1]
    have hy1 : v.2 < 1 := by linarith [hr.2.2, hp.2.2.1, hp.2.2.2.1]
    have hin : v ∈ interior (fifthPairRegion) := by
      by_contra h
      exact hfront ⟨subset_closure hv, h⟩
    let j := fun n => (truncatedSixthClosureIndex n v.1, truncatedSixthClosureIndex n v.2)
    have hx := truncatedSixthClosure_corner_tendsto hb.1.le
    have hy := truncatedSixthClosure_corner_tendsto hb.2.1.le
    have hlo : Tendsto (fun n => truncatedSixthClosureLower n (j n)) atTop (𝓝 v) :=
      hx.1.prodMk_nhds hy.1
    have hup : Tendsto (fun n => truncatedSixthClosureUpper n (j n)) atTop (𝓝 v) :=
      hx.2.prodMk_nhds hy.2
    have hmix : Tendsto (fun n => (truncatedSixthClosureHi n (j n).1,
        truncatedSixthClosureLo n (j n).2)) atTop (𝓝 v) := hx.2.prodMk_nhds hy.1
    apply (fifthH_density_tendsto hδ hδhi hv hc).congr'
    filter_upwards [hlo.eventually (mem_of_superset (isOpen_interior.mem_nhds hin) interior_subset),
      hup.eventually (mem_of_superset (isOpen_interior.mem_nhds hin) interior_subset),
      hmix.eventually (mem_of_superset (isOpen_interior.mem_nhds hin) interior_subset)] with n hnlo hnup hnmix
    apply (fifthH_step_at_cell ?_ ?_).symm
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mem_range.mpr (truncatedSixthClosure_index_lt n hb.1.le hx1),
          mem_range.mpr (truncatedSixthClosure_index_lt n hb.2.1.le hy1)⟩, hnlo.1, hnmix.2.1, hnup.2.2⟩
    · exact ⟨truncatedSixthClosure_index_bounds n hb.1.le, truncatedSixthClosure_index_bounds n hb.2.1.le⟩
  · simp only [fifthH_step_outside hv, fifthHKernel, ite_eq_right hv]
    exact tendsto_const_nhds

theorem fifthH_integral_tendsto {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) :
    Tendsto (fun n => ∫ v : ℝ × ℝ, fifthHStep δ n v) atTop
      (𝓝 (∫ v : ℝ × ℝ, fifthHKernel δ v)) := by
  have hcoeff : ∀ᵐ v : ℝ × ℝ, ContinuousAt (truncatedSixthClosureCoefficient true δ)
      (truncatedSixthLowerS δ v.1 v.2) :=
    truncatedSixthMass_effective_pullback_ae hδ (by linarith)
  apply tendsto_integral_of_dominated_convergence
    ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (fun _ => fifthPairKernelBound))
  · exact fun n => (fifthH_step_measurable δ n).aestronglyMeasurable
  · exact (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)
  · exact fun n => Eventually.of_forall (fifthH_step_bound hδ hδhi n)
  · filter_upwards [hcoeff, compl_mem_ae_iff.mpr (fifthPair_region_frontier)]
      with v hc hf
    exact fifthH_step_tendsto hδ hδhi hf hc

end Wu2008DoubleSieve

end

section

-- Source: FifthHIntegral

namespace Wu2008DoubleSieve

open Finset Set Real Filter MeasureTheory

open scoped Classical Topology

noncomputable def fifthHFdelta (δ : ℝ) : ℝ :=
  4 * ∫ y in truncatedSixthLowerAlpha..truncatedSixthLowerBeta,
    ∫ x in truncatedSixthLowerAlpha..y,
      (wuLowerCoefficient (truncatedSixthLowerS δ x y) +
        wuImprovementLimit false δ (truncatedSixthLowerS δ x y)) /
        (x * y * (truncatedSixthLowerC δ - x - y))

theorem fifthH_effective_weight_eq {δ : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1 / 1000)
    {n : ℕ} {j : ℕ × ℕ} (hj : j ∈ fifthPairInner n) :
    fifthHEffectiveWeight δ n j = fifthHWeight δ n j := by
  have hg := fifthPair_inner_geometry hj
  have hb := fifthPair_region_bounds hδ hδhi
    (v := (truncatedSixthClosureHi n j.1, truncatedSixthClosureHi n j.2))
    ⟨hg.1.trans (truncatedSixthClosure_lo_lt_hi n j.1).le,
      hg.2.1.trans (truncatedSixthClosure_lo_lt_hi n j.2).le, hg.2.2⟩
  simp only [fifthHEffectiveWeight, fifthHWeight, truncatedSixthClosureCoefficient,
    ite_true, truncatedSixthMassEffective, truncatedSixthMass_clip_eq hb.2.2.2]

theorem fifthH_kernel_original {δ : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1 / 1000)
    {v : ℝ × ℝ} (hv : v ∈ fifthPairRegion) :
    fifthHKernel δ v =
      (wuLowerCoefficient (truncatedSixthLowerS δ v.1 v.2) +
        wuImprovementLimit false δ (truncatedSixthLowerS δ v.1 v.2)) /
      (v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2)) := by
  simp only [fifthHKernel, ite_eq_left hv, truncatedSixthClosureCoefficient, ite_true,
    truncatedSixthMassEffective,
    truncatedSixthMass_clip_eq (fifthPair_region_bounds hδ hδhi hv).2.2.2]

theorem fifthH_kernel_measurable {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) :
    Measurable (fifthHKernel δ) := by
  have hs : Measurable (fun v : ℝ × ℝ => truncatedSixthLowerS δ v.1 v.2) := by
    unfold truncatedSixthLowerS
    fun_prop
  have hd : Measurable (fun v : ℝ × ℝ =>
      v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2)) := by fun_prop
  exact (((truncatedSixthMass_effective_monotone hδ (by linarith)).measurable.comp hs).div
    hd).ite fifthPair_region_compact.isClosed.measurableSet measurable_const

theorem fifthH_kernel_integrable {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) :
    Integrable (fifthHKernel δ) := by
  have hsupp : Function.support (fifthHKernel δ) ⊆ fifthPairRegion := by
    intro v hv
    by_contra h
    exact hv (by simp [fifthHKernel, h])
  apply (integrableOn_iff_integrable_of_support_subset hsupp).mp
  apply Measure.integrableOn_of_bounded (M := fifthPairKernelBound)
    fifthPair_region_compact.measure_lt_top.ne
    (fifthH_kernel_measurable hδ hδhi).aestronglyMeasurable
  have hc : ∀ᵐ v : ℝ × ℝ, ContinuousAt (truncatedSixthClosureCoefficient true δ)
      (truncatedSixthLowerS δ v.1 v.2) :=
    truncatedSixthMass_effective_pullback_ae hδ (by linarith)
  filter_upwards [ae_restrict_of_ae hc,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr fifthPair_region_frontier)] with v hc hf
  have hlim := (fifthH_step_tendsto hδ hδhi hf hc).norm
  apply le_of_tendsto hlim
  have hK : 0 ≤ fifthPairKernelBound := by
    have hα := truncatedSixthLower_parameters.1
    unfold fifthPairKernelBound
    positivity
  apply Eventually.of_forall
  intro n
  apply (fifthH_step_bound hδ hδhi n v).trans
  by_cases hv : v ∈ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  · simp only [Set.indicator_of_mem hv, le_refl]
  · simpa only [Set.indicator_of_notMem hv] using hK

theorem fifthH_literal_integral {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) :
    fifthHFdelta δ = 4 * ∫ v : ℝ × ℝ, fifthHKernel δ v := by
  have hp := truncatedSixthLower_parameters
  have houter : Function.support (fun y => ∫ x, fifthHKernel δ (x,y)) ⊆
      Set.Icc truncatedSixthLowerAlpha truncatedSixthLowerBeta := by
    intro y hy
    by_contra h
    apply hy
    change (∫ x, fifthHKernel δ (x,y)) = 0
    have hz : (fun x => fifthHKernel δ (x,y)) = 0 := by
      funext x
      have hn : (x,y) ∉ fifthPairRegion := fun hv => h ⟨hv.1.trans hv.2.1, hv.2.2⟩
      simp [fifthHKernel, hn]
    rw [hz]
    simp
  rw [show (∫ v : ℝ × ℝ, fifthHKernel δ v) = ∫ y, ∫ x, fifthHKernel δ (x,y) from
      integral_prod_symm _ (fifthH_kernel_integrable hδ hδhi),
    truncatedSixthMass_integral_eq_interval hp.2.1.le houter]
  unfold fifthHFdelta
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le hp.2.1.le] at hy
  have hinner : Function.support (fun x => fifthHKernel δ (x,y)) ⊆
      Set.Icc truncatedSixthLowerAlpha y := by
    intro x hx
    by_cases hv : (x,y) ∈ fifthPairRegion
    · exact ⟨hv.1, hv.2.1⟩
    · exact False.elim (hx (by simp [fifthHKernel, hv]))
  dsimp only
  rw [truncatedSixthMass_integral_eq_interval hy.1 hinner]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le hy.1] at hx
  exact (fifthH_kernel_original hδ.le hδhi (v := (x,y)) ⟨hx.1, hx.2, hy.2⟩).symm

theorem fifthH_density_mass_le {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) {n : ℕ} {j : ℕ × ℕ}
    (hj : j ∈ fifthPairInner n) :
    4 * (volume.real (truncatedSixthClosureCell n j) *
      fifthHDensity δ n j) ≤
      fifthHEffectiveWeight δ n j * truncatedSixthClosureRcoef δ n j := by
  have hg := fifthPair_inner_geometry hj
  have hα := truncatedSixthLower_parameters.1
  have ha := hα.trans_le hg.1
  have hab := (truncatedSixthClosure_lo_lt_hi n j.1).le
  have hcd := (truncatedSixthClosure_lo_lt_hi n j.2).le
  have hac := hg.1.trans (hab.trans hg.2.1)
  have hc := hα.trans_le hac
  have hb := ha.trans_le hab
  have hd := hc.trans_le hcd
  have hden : 2 * truncatedSixthLowerAlpha ≤ truncatedSixthLowerC δ -
      truncatedSixthClosureLo n j.1 - truncatedSixthClosureLo n j.2 := by
    have hl := fifthPair_region_bounds hδ.le hδhi
      (v := (truncatedSixthClosureLo n j.1, truncatedSixthClosureLo n j.2))
      ⟨hg.1, hab.trans hg.2.1, hcd.trans hg.2.2⟩
    exact hl.2.2.1
  have hden0 : 0 < truncatedSixthLowerC δ -
      truncatedSixthClosureLo n j.1 - truncatedSixthClosureLo n j.2 := by linarith
  have hw := (truncatedSixthClosure_coefficient_bounds hδ (by linarith) true
    (truncatedSixthLowerS δ (truncatedSixthClosureHi n j.1) (truncatedSixthClosureHi n j.2))).1
  change 0 ≤ fifthHEffectiveWeight δ n j at hw
  have hlogs := mul_le_mul (truncatedSixthClosure_log_lower ha hab)
    (truncatedSixthClosure_log_lower hc hcd)
    (div_nonneg (sub_nonneg.mpr hcd) hd.le)
    (log_nonneg ((one_le_div ha).mpr hab))
  have hbound := mul_le_mul_of_nonneg_left hlogs
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hw) hden0.le)
  rw [truncatedSixthClosure_cell_volume]
  unfold fifthHDensity truncatedSixthClosureRcoef truncatedSixthMassRectangleCoefficient
  simp only [truncatedSixthClosureLower, truncatedSixthClosureUpper,
    max_eq_right (hg.1.trans hab), max_eq_right (hac.trans hcd), max_eq_right hden]
  convert hbound using 1 <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

theorem fifthH_step_integral (δ : ℝ) (n : ℕ) :
    (∫ v : ℝ × ℝ, fifthHStep δ n v) =
      ∑ j ∈ fifthPairInner n,
        volume.real (truncatedSixthClosureCell n j) * fifthHDensity δ n j := by
  unfold fifthHStep
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro j _
    rw [integral_indicator_const _ (truncatedSixthClosure_cell_measurable n j), smul_eq_mul]
  · intro j _
    apply IntegrableOn.integrable_indicator _ (truncatedSixthClosure_cell_measurable n j)
    exact integrableOn_const ((measure_mono (show truncatedSixthClosureCell n j ⊆
      Set.Icc (truncatedSixthClosureLower n j) (truncatedSixthClosureUpper n j) from
        fun _ hv => ⟨⟨hv.1.1, hv.2.1⟩, ⟨hv.1.2.le, hv.2.2.le⟩⟩)).trans_lt
      isCompact_Icc.measure_lt_top |>.ne)

theorem fifthH_sum_sufficient {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) (hε : 0 < ε) :
    ∃ n : ℕ, fifthHFdelta δ - ε < fifthHCellSum δ n := by
  have hlim := (fifthH_integral_tendsto hδ hδhi).const_mul 4
  rw [← fifthH_literal_integral hδ hδhi] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  refine ⟨n, hn.trans_le ?_⟩
  rw [fifthH_step_integral, mul_sum]
  unfold fifthHCellSum
  apply sum_le_sum
  intro j hj
  have h := fifthH_density_mass_le hδ hδhi hj
  rwa [fifthH_effective_weight_eq hδ.le hδhi hj] at h

theorem fifthH_actual_Fdelta_lower {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (fifthHFdelta δ - ε) * truncatedSixthMassScale N ≤ (fifthPairCount N : ℝ) := by
  obtain ⟨n, hn⟩ := fifthH_sum_sufficient hδ hδhi (half_pos hε)
  obtain ⟨T, hT, h⟩ := fifthH_unperturbed_family_count hδ hδhi (half_pos hε) n
  refine ⟨T, hT, ?_⟩
  intro N hN he
  exact (mul_le_mul_of_nonneg_right (by linarith :
    fifthHFdelta δ - ε ≤ fifthHCellSum δ n - ε / 2)
    (truncatedSixthClosure_scale_nonneg (hT.trans hN))).trans (h N hN he)

end Wu2008DoubleSieve

end

section

-- Source: FifthHPositive

namespace Wu2008DoubleSieve

open Set Real Filter MeasureTheory

open scoped Classical Topology

noncomputable def fifthHSeed : ℝ := (11 / 2 - 5) ^ 3 / 378000

noncomputable def fifthHGain : ℝ :=
  4 * fifthHSeed * (truncatedSixthLowerBeta - truncatedSixthLowerAlpha) ^ 2

noncomputable def fifthHOnlyKernel (δ : ℝ) (v : ℝ × ℝ) : ℝ :=
  if v ∈ fifthPairRegion then
    wuImprovementLimit false δ (truncatedSixthLowerS δ v.1 v.2) /
      (v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2)) else 0

noncomputable def fifthHOnlyIntegral (δ : ℝ) : ℝ :=
  4 * ∫ v : ℝ × ℝ, fifthHOnlyKernel δ v

theorem fifthHSeed_pos : 0 < fifthHSeed := by norm_num [fifthHSeed]

theorem fifthH_uniform_seed {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000)
    {v : ℝ × ℝ} (hv : v ∈ fifthPairRegion) :
    fifthHSeed ≤ wuImprovementLimit false δ (truncatedSixthLowerS δ v.1 v.2) := by
  have hb := fifthPair_region_bounds hδ.le hδhi hv
  exact (BaseHGain.h_extended hδ hδhi (by norm_num : (4 : ℝ) ≤ 5)
    (by norm_num : (5 : ℝ) ≤ 11 / 2)).trans
    (wuImprovementLimit_lower_antitone hδ (by linarith)
      ⟨hb.2.2.2.1, by linarith [hb.2.2.2.2]⟩ (by norm_num) hb.2.2.2.2)

theorem fifthH_denominator_bounds {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000)
    {v : ℝ × ℝ} (hv : v ∈ fifthPairRegion) :
    0 < v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2) ∧
      v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2) ≤ 1 / 2 := by
  have hb := fifthPair_region_bounds hδ.le hδhi hv
  have hp := truncatedSixthLower_parameters
  have hz : 0 < truncatedSixthLowerC δ - v.1 - v.2 := by linarith [hb.2.2.1]
  have hx1 : v.1 ≤ 1 := by linarith [hv.2.1, hv.2.2, hp.2.2.1, hp.2.2.2.1]
  have hy1 : v.2 ≤ 1 := by linarith [hv.2.2, hp.2.2.1, hp.2.2.2.1]
  have hxy : v.1 * v.2 ≤ 1 := by nlinarith [mul_le_mul hx1 hy1 hb.2.1.le (by norm_num : (0 : ℝ) ≤ 1)]
  have hC : truncatedSixthLowerC δ ≤ 1 / 2 := by
    unfold truncatedSixthLowerC
    linarith
  refine ⟨mul_pos (mul_pos hb.1 hb.2.1) hz, ?_⟩
  have hm := mul_le_mul_of_nonneg_right hxy hz.le
  nlinarith

theorem fifthH_only_kernel_eq_sub {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) :
    fifthHOnlyKernel δ = fun v => fifthHKernel δ v - fifthPairKernel δ v := by
  funext v
  by_cases hv : v ∈ fifthPairRegion
  · rw [fifthH_kernel_original hδ.le hδhi hv, fifthPair_kernel_original hδ.le hδhi hv]
    simp only [fifthHOnlyKernel, ite_eq_left hv]
    ring
  · simp [fifthHOnlyKernel, fifthHKernel, fifthPairKernel, hv]

theorem fifthH_only_integrable {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) :
    Integrable (fifthHOnlyKernel δ) := by
  rw [fifthH_only_kernel_eq_sub hδ hδhi]
  exact (fifthH_kernel_integrable hδ hδhi).sub (fifthPair_kernel_integrable hδ.le hδhi)

theorem fifthH_actual_integral_split {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) :
    fifthHFdelta δ = fifthPairFdelta δ + fifthHOnlyIntegral δ := by
  rw [fifthH_literal_integral hδ hδhi, fifthPair_literal_integral hδ.le hδhi]
  unfold fifthHOnlyIntegral
  rw [fifthH_only_kernel_eq_sub hδ hδhi,
    integral_sub (fifthH_kernel_integrable hδ hδhi) (fifthPair_kernel_integrable hδ.le hδhi)]
  ring

theorem fifthH_triangle_integral {f : ℝ × ℝ → ℝ} (hi : Integrable f)
    (hsupp : Function.support f ⊆ fifthPairRegion) :
    (∫ v : ℝ × ℝ, f v) =
      ∫ y in truncatedSixthLowerAlpha..truncatedSixthLowerBeta,
        ∫ x in truncatedSixthLowerAlpha..y, f (x,y) := by
  have hz : ∀ v, v ∉ fifthPairRegion → f v = 0 := by
    intro v hv
    by_contra h
    exact hv (hsupp h)
  have houter : Function.support (fun y => ∫ x, f (x,y)) ⊆
      Icc truncatedSixthLowerAlpha truncatedSixthLowerBeta := by
    intro y hy
    by_contra h
    apply hy
    change (∫ x, f (x,y)) = 0
    have he : (fun x => f (x,y)) = 0 := by
      funext x
      exact hz (x,y) (fun hv => h ⟨hv.1.trans hv.2.1, hv.2.2⟩)
    rw [he]
    simp
  rw [show (∫ v : ℝ × ℝ, f v) = ∫ y, ∫ x, f (x,y) from integral_prod_symm _ hi,
    truncatedSixthMass_integral_eq_interval truncatedSixthLower_parameters.2.1.le houter]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le truncatedSixthLower_parameters.2.1.le] at hy
  apply truncatedSixthMass_integral_eq_interval hy.1
  intro x hx
  exact ⟨(hsupp hx).1, (hsupp hx).2.1⟩

theorem fifthH_triangle_constant (c : ℝ) :
    (∫ v : ℝ × ℝ, fifthPairRegion.indicator (fun _ => c) v) =
      c * (truncatedSixthLowerBeta - truncatedSixthLowerAlpha) ^ 2 / 2 := by
  have hi : Integrable (fifthPairRegion.indicator (fun _ : ℝ × ℝ => c)) :=
    (integrableOn_const fifthPair_region_compact.measure_lt_top.ne).integrable_indicator
      fifthPair_region_compact.isClosed.measurableSet
  rw [fifthH_triangle_integral hi (by intro v hv; by_contra hn; exact hv (Set.indicator_of_notMem hn _))]
  have he : (∫ y in truncatedSixthLowerAlpha..truncatedSixthLowerBeta,
      ∫ x in truncatedSixthLowerAlpha..y, fifthPairRegion.indicator (fun _ => c) (x,y)) =
      ∫ y in truncatedSixthLowerAlpha..truncatedSixthLowerBeta,
        (y - truncatedSixthLowerAlpha) * c := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le truncatedSixthLower_parameters.2.1.le] at hy
    have hh : (∫ x in truncatedSixthLowerAlpha..y,
        fifthPairRegion.indicator (fun _ => c) (x,y)) = ∫ x in truncatedSixthLowerAlpha..y, c := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hy.1] at hx
      exact Set.indicator_of_mem (show (x,y) ∈ fifthPairRegion from ⟨hx.1, hx.2, hy.2⟩) _
    dsimp only
    rw [hh, intervalIntegral.integral_const, smul_eq_mul]
  have hsub : (∫ x in truncatedSixthLowerAlpha..truncatedSixthLowerBeta,
      x - truncatedSixthLowerAlpha) =
      (∫ x in truncatedSixthLowerAlpha..truncatedSixthLowerBeta, x) -
        ∫ _x in truncatedSixthLowerAlpha..truncatedSixthLowerBeta, truncatedSixthLowerAlpha :=
    intervalIntegral.integral_sub (continuous_id.intervalIntegrable _ _) intervalIntegrable_const
  rw [he, intervalIntegral.integral_mul_const, hsub,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem fifthH_only_uniform_gain {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) :
    fifthHGain ≤ fifthHOnlyIntegral δ := by
  have hi : Integrable (fifthPairRegion.indicator (fun _ : ℝ × ℝ => 2 * fifthHSeed)) :=
    (integrableOn_const fifthPair_region_compact.measure_lt_top.ne).integrable_indicator
      fifthPair_region_compact.isClosed.measurableSet
  have hm := integral_mono hi (fifthH_only_integrable hδ hδhi) (fun v => by
    by_cases hv : v ∈ fifthPairRegion
    · rw [Set.indicator_of_mem hv]
      simp only [fifthHOnlyKernel, ite_eq_left hv]
      have hb := fifthH_denominator_bounds hδ hδhi hv
      apply (le_div_iff₀ hb.1).mpr
      have hh := fifthH_uniform_seed hδ hδhi hv
      have hmul := mul_le_mul_of_nonneg_left hb.2
        (show 0 ≤ 2 * fifthHSeed from mul_nonneg (by norm_num) fifthHSeed_pos.le)
      nlinarith
    · simp [fifthHOnlyKernel, hv])
  rw [fifthH_triangle_constant] at hm
  unfold fifthHGain fifthHOnlyIntegral
  linarith

theorem fifthH_Fdelta_uniform_gain {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) :
    fifthPairFdelta δ + fifthHGain ≤ fifthHFdelta δ := by
  rw [fifthH_actual_integral_split hδ hδhi]
  exact add_le_add_right (fifthH_only_uniform_gain hδ hδhi) _

end Wu2008DoubleSieve

end

section

-- Source: FifthHEndpoint

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open MathlibNt.SieveTheory.SingularSeries

noncomputable def fifthHClosedCount (N : ℕ) : ℤ :=
  ∑ q ∈ primeWindow N ((N : ℝ) ^ truncatedSixthLowerAlpha)
    ((N : ℝ) ^ truncatedSixthLowerBeta),
    ∑ p ∈ primeWindow N ((N : ℝ) ^ truncatedSixthLowerAlpha) (q : ℝ),
      sieveCountLE N (p * q) N ((N : ℝ) ^ truncatedSixthLowerAlpha)

noncomputable def fifthHEndpointLoss (N : ℕ) : ℝ :=
  ∑ t ∈ fifthPairLabels N,
    ((sieveEndpointLoss N (t.1 * t.2) N ((N : ℝ) ^ truncatedSixthLowerAlpha)).card : ℝ)

theorem fifthH_closed_count_eq (N : ℕ) :
    (fifthHClosedCount N : ℝ) = ∑ t ∈ fifthPairLabels N,
      (sieveCountLE N (t.1 * t.2) N ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ) := by
  rw [fifthPair_sum_eq]
  simp only [fifthHClosedCount, Int.cast_sum]

theorem fifthH_strict_eq_closed_add_loss (N : ℕ) :
    (fifthPairCount N : ℝ) = (fifthHClosedCount N : ℝ) + fifthHEndpointLoss N := by
  rw [fifthPair_count_eq, fifthH_closed_count_eq]
  unfold fifthHEndpointLoss
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  exact_mod_cast sieveCount_eq_closed_add_loss N (t.1 * t.2) N
    ((N : ℝ) ^ truncatedSixthLowerAlpha)

theorem fifthH_endpoint_loss_le {N : ℕ} (hN : 4 ≤ N) (he : Even N) :
    fifthHEndpointLoss N ≤ (N : ℝ) / (N : ℝ) ^ truncatedSixthLowerAlpha *
      (truncatedSixthMassPrimeSum N truncatedSixthLowerAlpha truncatedSixthLowerBeta) ^ 2 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < (N : ℝ) ^ truncatedSixthLowerAlpha := rpow_pos_of_pos hNR _
  calc
    _ ≤ ∑ t ∈ fifthPairLabels N,
        (N : ℝ) / ((t.1 * t.2 : ℕ) * (N : ℝ) ^ truncatedSixthLowerAlpha) := by
      apply sum_le_sum
      intro t ht
      obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp ht).1
      exact sieveEndpointLoss_card_le_divisor hN he
        (mul_pos (mem_primeWindow.mp ha).1.pos (mem_primeWindow.mp hb).1.pos) hp
    _ = (N : ℝ) / (N : ℝ) ^ truncatedSixthLowerAlpha *
        ∑ t ∈ fifthPairLabels N, 1 / ((t.1 : ℝ) * t.2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      rw [Nat.cast_mul]
      ring
    _ ≤ (N : ℝ) / (N : ℝ) ^ truncatedSixthLowerAlpha *
        ∑ t ∈ primeWindow N ((N : ℝ) ^ truncatedSixthLowerAlpha)
          ((N : ℝ) ^ truncatedSixthLowerBeta) ×ˢ
          primeWindow N ((N : ℝ) ^ truncatedSixthLowerAlpha)
            ((N : ℝ) ^ truncatedSixthLowerBeta), 1 / ((t.1 : ℝ) * t.2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by
      rw [pow_two]
      congr 1
      simp only [truncatedSixthMassPrimeSum, sum_product, sum_mul, mul_sum,
        one_div_mul_one_div]
      exact sum_comm

theorem fifthH_endpoint_relative {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      fifthHEndpointLoss N ≤ ε * truncatedSixthMassScale N := by
  let K := log (truncatedSixthLowerBeta / truncatedSixthLowerAlpha) ^ 2 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hlim := (truncatedSixthMass_prime_tendsto truncatedSixthLower_parameters.1
    truncatedSixthLower_parameters.2.1.le).pow 2
  have hm := hlim.eventually (gt_mem_nhds (show
    log (truncatedSixthLowerBeta / truncatedSixthLowerAlpha) ^ 2 < K by dsimp [K]; linarith))
  have hbudget := box_eventually_log_power_budget 2
    (show 0 < K / (ε * liuUniversalProduct) from div_pos hK (mul_pos hε liuUniversalProduct_pos))
    truncatedSixthLower_parameters.1
  filter_upwards [hm, hbudget, eventually_ge_atTop (4 : ℕ)] with N hm hb hN he
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hU : liuUniversalProduct ≤ wuSingularSeries N := by
    rw [wuSingularSeries_eq_liu _ (by omega)]
    exact liuUniversalProduct_le_liuSingularSeries _
  calc
    _ ≤ (N : ℝ) / (N : ℝ) ^ truncatedSixthLowerAlpha * K :=
      (fifthH_endpoint_loss_le hN he).trans
        (mul_le_mul_of_nonneg_left hm.le (by positivity))
    _ ≤ (N : ℝ) / ((K / (ε * liuUniversalProduct)) * log N ^ 2) * K :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hNR.le
        (mul_pos (div_pos hK (mul_pos hε liuUniversalProduct_pos)) (pow_pos hl 2)) hb) hK.le
    _ = ε * (liuUniversalProduct * N / log N ^ 2) := by field_simp
    _ ≤ ε * truncatedSixthMassScale N := by
      unfold truncatedSixthMassScale
      gcongr

theorem fifthH_actual_closed_Fdelta_lower {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (fifthHFdelta δ - ε) * truncatedSixthMassScale N ≤ (fifthHClosedCount N : ℝ) := by
  obtain ⟨T1, hT14, hstrict⟩ := fifthH_actual_Fdelta_lower hδ hδhi (half_pos hε)
  obtain ⟨T2, hclosed⟩ := eventually_atTop.mp (fifthH_endpoint_relative (half_pos hε))
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have hs := hstrict N ((le_max_left _ _).trans hN) he
  have hc := hclosed N ((le_max_right _ _).trans hN) he
  rw [fifthH_strict_eq_closed_add_loss] at hs
  nlinarith

end Wu2008DoubleSieve

end

section

-- Source: FifthHPositiveCount

namespace Wu2008DoubleSieve

open Set Real Filter MeasureTheory

open scoped Classical Topology

theorem fifthH_improved_delta_payment {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 1000 ∧
      fifthPairFlin + fifthHGain - ε ≤ fifthHFdelta δ - ε / 2 := by
  obtain ⟨δ, hδ, hδhi, hclose⟩ := fifthPair_Fdelta_close (half_pos hε)
  refine ⟨δ, hδ, hδhi, ?_⟩
  have hc := (abs_lt.mp hclose).1
  have hg := fifthH_Fdelta_uniform_gain hδ hδhi
  linarith

theorem fifthH_actual_improved_both {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (fifthPairFlin + fifthHGain - ε) * truncatedSixthMassScale N ≤
        (fifthPairCount N : ℝ) ∧
      (fifthPairFlin + fifthHGain - ε) * truncatedSixthMassScale N ≤
        (fifthHClosedCount N : ℝ) := by
  obtain ⟨δ, hδ, hδhi, hcoeff⟩ := fifthH_improved_delta_payment hε
  obtain ⟨Ts, hTs, hs⟩ := fifthH_actual_Fdelta_lower hδ hδhi (half_pos hε)
  obtain ⟨Tc, hTc, hc⟩ := fifthH_actual_closed_Fdelta_lower hδ hδhi (half_pos hε)
  refine ⟨max Ts Tc, hTs.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have hNs := (le_max_left Ts Tc).trans hN
  have hNc := (le_max_right Ts Tc).trans hN
  have hm := mul_le_mul_of_nonneg_right hcoeff
    (truncatedSixthClosure_scale_nonneg (hTs.trans hNs))
  exact ⟨hm.trans (hs N hNs he), hm.trans (hc N hNc he)⟩

theorem fifthH_actual_improved_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (fifthPairFlin + fifthHGain - ε) * wuSingularSeries N * N / log N ^ (2 : ℕ) ≤
        (fifthPairCount N : ℝ) := by
  obtain ⟨T, hT, h⟩ := fifthH_actual_improved_both hε
  refine ⟨T, hT, fun N hN he => ?_⟩
  simpa only [truncatedSixthMassScale, mul_div_assoc, mul_assoc] using (h N hN he).1

end Wu2008DoubleSieve

end

section

-- Source: JointHPositive

namespace Wu2008DoubleSieve.JointHPositive

open Real

open scoped Classical

theorem first_second_fifth_sixth_actual_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) +
        (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
      3*(sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ) +
        (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) +
        (fifthPairCount N : ℝ) +
        (truncatedSixthMass N ((N : ℝ)^truncatedSixthLowerAlpha)
          ((N : ℝ)^truncatedSixthLowerBeta) ((N : ℝ)^truncatedSixthLowerSigma)
          ((N : ℝ)^truncatedSixthLowerLambda) : ℝ) := by
  have heps : 0 < ε/6 := by positivity
  obtain ⟨T1,hT1,h1⟩ := BaseLowerCounts.actual_count_lower
    BaseLowerCounts.original_exponents.1 BaseLowerCounts.original_exponents.2.1 heps
  obtain ⟨T2,_,h2⟩ := BaseHGain.original_F2_actual_count heps
  obtain ⟨T5,_,h5⟩ := fifthH_actual_improved_lower heps
  obtain ⟨T6,_,h6⟩ := TruncatedSixthSmallDeltaGain.actual_count_lower heps
  refine ⟨max T1 (max T2 (max T5 T6)),hT1.trans (le_max_left _ _),?_⟩
  intro N hN he
  have hN1 := (le_max_left T1 (max T2 (max T5 T6))).trans hN
  have hN256 := (le_max_right T1 (max T2 (max T5 T6))).trans hN
  have hN2 := (le_max_left T2 (max T5 T6)).trans hN256
  have hN56 := (le_max_right T2 (max T5 T6)).trans hN256
  have hN5 := (le_max_left T5 T6).trans hN56
  have hN6 := (le_max_right T5 T6).trans hN56
  have ha := h1 N hN1 he
  have hb := h2 N hN2 he
  have hc := h5 N hN5 he
  have hd := h6 N hN6 he
  change ((8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta))+
    8*BaseHGain.originalGain)-ε/6)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
    (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) at hb
  ring_nf at ha hb hc hd ⊢
  linarith only [ha,hb,hc,hd]

end Wu2008DoubleSieve.JointHPositive

end

section

-- Source: Wu04CoupledCostProducer

namespace Wu04CoupledCostProducer

open Wu2008DoubleSieve Wu04HighCoupledSupport

open SecondFunctionalParameters SecondFunctionalPositive

open SecondFunctionalJointTail SecondFunctionalFourSevenths

open SecondFunctionalGeometricMass

open ActualNineFeedback NodeExtension

open scoped BigOperators

noncomputable section

theorem small_high_caps {a A l : ℝ} (ha : 0 < a)
    (hA : 1/30 ≤ A) (hl : 0 ≤ l) (hlhi : l ≤ 1/2) :
    max (A*l^3/(24*a))
      (A*l^3/(24*a)*l + max (l^5/(720*a)) (l^5/(720*a)*l)) ≤
        A*l^3/(24*a) := by
  have hA0 : 0 ≤ A := by linarith
  have hU : 0 ≤ A*l^3/(24*a) := by positivity
  have hV : 0 ≤ l^5/(720*a) := by positivity
  have hVl : l^5/(720*a)*l ≤ l^5/(720*a) :=
    mul_le_of_le_one_right hV (by linarith)
  rw [max_eq_left hVl]
  apply max_le le_rfl
  have hsq : l^2 ≤ 15*A := by nlinarith
  have hp := mul_le_mul_of_nonneg_right hsq (pow_nonneg hl 3)
  have hhalf : l^5/(720*a) ≤ (A*l^3/(24*a))/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 720*a)).2
    have he : (A*l^3/(24*a))/2*(720*a) = 15*A*l^3 := by
      field_simp
      ring
    rw [he]
    nlinarith only [hp]
  have hUl : A*l^3/(24*a)*l ≤ (A*l^3/(24*a))/2 := by
    have hh := mul_le_mul_of_nonneg_left hlhi hU
    linarith only [hh]
  linarith only [hhalf, hUl]

theorem original_separation (i : Fin 4) : Separated (parameters i) := by
  revert i
  simp only [parameters, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num [Separated, row1, row2, row3, row4]

theorem original_ratios (i : Fin 4) :
    0 < (1/(parameters i).kappa3)/(1/(parameters i).kappa2) ∧
    (1 : ℝ)/30 ≤ 1 - ((1/(parameters i).kappa3)/(1/(parameters i).kappa2))⁻¹ ∧
    0 < (1/(parameters i).s)/(1/(parameters i).kappa3) ∧
    (1/(parameters i).s)/(1/(parameters i).kappa3) - 1 ≤ (1 : ℝ)/2 := by
  revert i
  simp only [parameters, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num [row1, row2, row3, row4]

theorem original_high_le_U20 (i : Fin 4) (phi : ℝ) :
    highKernel (parameters i) phi ≤ U20 (parameters i) := by
  have hp := original_mother i
  have hs := original_s_ge_two i
  obtain ⟨ha, haa, hab, _hb⟩ := HighUnitSource.parameter_log_cap_bounds hp hs
  have ha0 : 0 < 1/(parameters i).kappa3 := by linarith
  have hg := original_ratios i
  have hA := (hg.2.1).trans (Real.one_sub_inv_le_log_of_pos hg.1)
  have hl : 0 ≤ L (parameters i) := Real.log_nonneg
    ((one_le_div ha0).2 hab)
  have hlhi : L (parameters i) ≤ 1/2 :=
    (Real.log_le_sub_one_of_pos hg.2.2.1).trans hg.2.2.2
  have hsmall := small_high_caps ha0 hA hl hlhi
  have h := high_coupled_cap (parameters i) hp hs (original_separation i) phi
  apply h.trans
  simpa only [U20, U21, L, HighUnitSource.unitLogCap20, HighUnitSource.unitLogCap21] using hsmall

theorem first_U20_rational : U20 row1 ≤ (207 : ℝ)/8318750 := by
  have hl0 : 0 ≤ Real.log ((61 : ℝ)/55) := Real.log_nonneg (by norm_num)
  have hA : Real.log ((145 : ℝ)/122) ≤ 23/122 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 145/122)
    linarith only [hh]
  have hl : Real.log ((61 : ℝ)/55) ≤ 6/55 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 61/55)
    linarith only [hh]
  have hp := pow_le_pow_left₀ hl0 hl 3
  have hm := mul_le_mul hA hp (pow_nonneg hl0 3) (by norm_num : (0 : ℝ) ≤ 23/122)
  have hd := div_le_div_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 24*(25/61))
  norm_num [U20, HighUnitSource.unitLogCap20, row1] at hd ⊢
  exact hd

noncomputable def kernelCap (p : SecondFunctionalParameters) : ℝ :=
  (4/7)*(∑ j : Fin 6, lowerMass p j) + (∑ j : Fin 4, fourMass p j) + U20 p

theorem kernelCap_eq_old_minus (p : SecondFunctionalParameters) :
    kernelCap p = analyticCap p - highMass20 p - highMass21 p - U21 p := by
  unfold kernelCap analyticCap U20 U21
  ring

noncomputable def elementaryKernelCap (p : SecondFunctionalParameters) : ℝ :=
  Elementary.elementaryMass p - (3/7)*elementaryLowerMass p -
    Real.log ((1/p.kappa3)/(1/p.kappa2))/2 *
      Elementary.elementaryMomentOne 2 (1/p.kappa3) (1/p.s) -
    Elementary.elementaryMomentOne 4 (1/p.kappa3) (1/p.s)/24 + U20 p

theorem kernelCap_eq_elementary (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    kernelCap p = elementaryKernelCap p := by
  obtain ⟨ha, haa, hab, _hb⟩ := HighUnitSource.parameter_log_cap_bounds hp hs
  have ha0 : 0 < 1/p.kappa3 := by linarith
  have h20 := OriginalBlocks.highMass20_blocks p hp hs
  have h21 := OriginalBlocks.highMass21_blocks p
  rw [FullReduction.selectedOrderedMass_eq_log (2 : Fin 4) ha0 hab] at h20
  rw [FullReduction.selectedOrderedMass_eq_log (4 : Fin 6) ha0 hab] at h21
  norm_num at h20 h21
  have he2 := Elementary.logMoment_one_eq 2 ha0 hab
  have he4 := Elementary.logMoment_one_eq 4 ha0 hab
  simp only [one_div] at he2 he4
  rw [he2] at h20
  rw [he4] at h21
  rw [kernelCap_eq_old_minus, analyticCap_eq_elementary p hp hs]
  unfold elementaryCap elementaryKernelCap
  rw [h20, h21]
  unfold U20 U21
  simp only [one_div, div_inv_eq_mul]
  ring

end

end Wu04CoupledCostProducer

end

section

-- Source: Wu04FullPsiMass

namespace Wu04FullPsiMass

open Wu2008DoubleSieve Wu04CoupledCostProducer

open SecondFunctionalGeometricMass SecondFunctionalGeometricMass.Elementary

open SecondFunctionalJointTail SecondFunctionalFourSevenths

noncomputable section

def x (p : SecondFunctionalParameters) : ℝ := Real.log ((1/p.kappa1)/(1/p.S))

def y (p : SecondFunctionalParameters) : ℝ := Real.log ((1/p.kappa2)/(1/p.kappa1))

def z (p : SecondFunctionalParameters) : ℝ := Real.log ((1/p.kappa3)/(1/p.kappa2))

def w (p : SecondFunctionalParameters) : ℝ := Real.log ((1/p.s)/(1/p.kappa3))

def triplePolynomial (p : SecondFunctionalParameters) : ℝ :=
  (p.kappa1-p.kappa2+2*p.kappa3)*y p +
  (2*p.kappa1-p.kappa2+p.kappa3)*z p + (p.S-p.kappa2)*w p -
  p.kappa3*y p*w p + p.kappa1*x p*z p + (p.s-p.kappa2)*x p -
  2*(p.kappa1-p.kappa3)

def fourPolynomial (p : SecondFunctionalParameters) : ℝ :=
  (p.kappa2+2*p.kappa3)*z p + (p.kappa2-p.kappa3)*w p -
  p.kappa3*z p*w p + (p.s/2)*(z p)^2 - 3*(p.kappa2-p.kappa3) +
  (p.kappa3+p.s)*y p*w p - 2*(p.kappa3-p.s)*y p

def fullCostPolynomial (p : SecondFunctionalParameters) : ℝ :=
  (4/7)*triplePolynomial p + fourPolynomial p + Wu04HighCoupledSupport.U20 p

theorem adjacent_log_join {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (c/a) = Real.log (b/a) + Real.log (c/b) := by
  rw [Real.log_div hc.ne' ha.ne', Real.log_div hb.ne' ha.ne', Real.log_div hc.ne' hb.ne']
  ring

theorem full_cost_polynomial (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    Omega3ElementaryFeedback.omegaCost p + kernelCap p = fullCostPolynomial p := by
  obtain ⟨ha,hab,hbc,hce,hef,_hf⟩ := LowerTripleContinuous.mother_compact_parameters p hp hs
  have ha0 : 0 < 1/p.S := by linarith
  have hb0 := ha0.trans_le hab
  have hc0 := hb0.trans_le hbc
  have he0 := hc0.trans_le hce
  have hf0 := he0.trans_le hef
  have hyz := adjacent_log_join hb0 hc0 he0
  have hzw := adjacent_log_join hc0 he0 hf0
  rw [kernelCap_eq_elementary p hp hs]
  unfold Omega3ElementaryFeedback.omegaCost elementaryKernelCap fullCostPolynomial
  unfold elementaryMass elementaryLowerMass
  dsimp only
  unfold elementaryMomentOne elementaryMomentZero
  rw [hyz, hzw]
  simp only [momentPolynomial, Nat.factorial, Nat.cast_ofNat, Nat.cast_one,
    one_div_one_div]
  unfold lowerThreeLog lowerFiveLog triplePolynomial fourPolynomial x y z w
  rw [hzw]
  simp only [one_div, div_inv_eq_mul]
  ring

end

end Wu04FullPsiMass

end

section

-- Source: W03Area

namespace WuTarget.W03

open Set MeasureTheory QuarterTrim DirectFiniteF6 NodeExtension

open scoped Classical

noncomputable section

def sumUpper (j : Fin 21) : ℝ := 1/2 - alpha * rNode j.val

def sumLower (j : Fin 21) : ℝ := 1/2 - alpha * rNode (j.val + 1)

def sliceLower (j : Fin 21) (x : ℝ) : ℝ := max beta (sumLower j - x)

def sliceUpper (j : Fin 21) (x : ℝ) : ℝ := min (1/4) (sumUpper j - x)

def sliceLength (j : Fin 21) (x : ℝ) : ℝ :=
  max 0 (sliceUpper j x - sliceLower j x)

theorem sum_bounds (j : Fin 21) :
    sumLower j ≤ sumUpper j ∧ sumUpper j ≤ 1/2-2*alpha := by
  have hr := rNode_mono (show j.val ≤ j.val + 1 by omega)
  have hn : (2 : ℝ) ≤ rNode j.val := by
    dsimp [rNode]
    exact le_add_of_nonneg_right (by positivity)
  have ha := alpha_pos
  dsimp [sumLower, sumUpper]
  constructor <;> nlinarith

theorem slice_domain (j : Fin 21) {x y : ℝ} (hx : x ∈ Icc alpha beta)
    (hy : y ∈ Icc (sliceLower j x) (sliceUpper j x)) :
    (x,y) ∈ StaircaseShrink.domain 0 := by
  apply (StaircaseShrink.domain_iff 0 x y).mpr
  have hl := (le_max_left beta (sumLower j-x)).trans hy.1
  have hu := hy.2.trans (min_le_left (1/4 : ℝ) (sumUpper j-x))
  have hs := hy.2.trans (min_le_right (1/4 : ℝ) (sumUpper j-x))
  exact ⟨hx.1, hx.2, hl, by linarith, by linarith [sum_bounds j]⟩

theorem slice_cell (j : Fin 21) {x y : ℝ}
    (hy : y ∈ Ioo (sliceLower j x) (sliceUpper j x)) : cell j (u x y) := by
  have hl := (le_max_right beta (sumLower j-x)).trans_lt hy.1
  have hu := hy.2.trans_le (min_le_right (1/4 : ℝ) (sumUpper j-x))
  constructor
  · apply (lt_div_iff₀ alpha_pos).mpr
    dsimp [sumUpper] at hu
    linarith
  · apply (div_le_iff₀ alpha_pos).mpr
    dsimp [sumLower] at hl
    linarith

def denominatorCap : ℝ := beta * (1/2-alpha)^2 / 4

theorem denominator_upper {x y : ℝ} (h : (x,y) ∈ StaircaseShrink.domain 0) :
    x*y*(1/2-x-y) ≤ denominatorCap := by
  have hx0 := alpha_pos.le.trans h.1.1
  have hxhalf : x ≤ 1/2 := by
    have hb : beta ≤ (1/2 : ℝ) := by norm_num [beta]
    exact h.1.2.trans hb
  have hsq : (1/2-x)^2 ≤ (1/2-alpha)^2 := by
    nlinarith [h.1.1]
  have hyz : y*(1/2-x-y) ≤ (1/2-x)^2/4 := by
    nlinarith only [sq_nonneg (y-(1/2-x)/2)]
  have h1 := mul_le_mul_of_nonneg_left hyz hx0
  have h2 := mul_le_mul_of_nonneg_left hsq hx0
  have h3 := mul_le_mul_of_nonneg_right h.1.2 (sq_nonneg (1/2-alpha))
  dsimp [denominatorCap]
  nlinarith only [h1,h2,h3]

theorem slice_kernel_lower (j : Fin 21) {x y : ℝ} (hx : x ∈ Icc alpha beta)
    (hy : y ∈ Ioo (sliceLower j x) (sliceUpper j x)) :
    1/denominatorCap ≤ kernel (profile (basis j)) x y := by
  have hd := slice_domain j hx ⟨hy.1.le, hy.2.le⟩
  change _ ≤ profile (basis j) (u x y) / _
  rw [profile_basis, ite_eq_left (slice_cell j hy)]
  exact one_div_le_one_div_of_le (denominator_bounds hd).1 (denominator_upper hd)

theorem fibre_length_lower (j : Fin 21) {x : ℝ} (hx : x ∈ Icc alpha beta) :
    sliceLength j x / denominatorCap ≤ fibre (basis j) 0 x := by
  have hn : 0 ≤ fibre (basis j) 0 x :=
    intervalIntegral.integral_nonneg (StaircaseShrink.upper_ge (by norm_num) hx.2)
      (fun y hy => kernel_nonneg (basis_nonneg j) ⟨hx,hy⟩)
  by_cases hab : sliceLower j x < sliceUpper j x
  · have ha := le_max_left beta (sumLower j-x)
    have hb : sliceUpper j x ≤ StaircaseShrink.upper 0 x :=
      (slice_domain j hx ⟨hab.le, le_rfl⟩).2.2
    have hi := segment_integrable (basis j) hx ha hab.le hb
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo hab.le
      (intervalIntegrable_const (c := 1/denominatorCap)) hi
      (fun y hy => slice_kernel_lower j hx hy)
    have he := intervalIntegral.integral_mono_interval ha hab.le hb
      (f := kernel (profile (basis j)) x)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        exact kernel_nonneg (basis_nonneg j) ⟨hx,hy.1.le,hy.2⟩)
      (inner_integrable (basis j) le_rfl (by norm_num) hx)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
    rw [sliceLength, max_eq_right (sub_nonneg.mpr hab.le)]
    have hm' : (sliceUpper j x - sliceLower j x) / denominatorCap ≤
        ∫ y in sliceLower j x..sliceUpper j x, kernel (profile (basis j)) x y := by
      simpa only [div_eq_mul_inv, one_mul] using hm
    exact hm'.trans he
  · simpa only [sliceLength, max_eq_left (sub_nonpos.mpr (le_of_not_gt hab)), zero_div]
      using hn

theorem affine_integral (c a b : ℝ) :
    (∫ x in a..b, c-x) = ((c-a)^2-(c-b)^2)/2 := by
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => c) (g := fun x : ℝ => x)
    intervalIntegrable_const
    (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

theorem ramp_integral {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    (∫ x in a..b, max 0 (c-x)) =
      ((max 0 (c-a))^2-(max 0 (c-b))^2)/2 := by
  have hc : Continuous (fun x : ℝ => max 0 (c-x)) := by fun_prop
  by_cases hca : c ≤ a
  · have he : (∫ x in a..b, max 0 (c-x)) = 0 := by
      calc
        _ = ∫ _x in a..b, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le hab] at hx
          exact max_eq_left (by linarith [hx.1])
        _ = 0 := by simp
    rw [he, max_eq_left (sub_nonpos.mpr hca),
      max_eq_left (sub_nonpos.mpr (hca.trans hab))]
    norm_num
  · by_cases hbc : b ≤ c
    · have he : (∫ x in a..b, max 0 (c-x)) = ∫ x in a..b, c-x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hab] at hx
        exact max_eq_right (by linarith [hx.2])
      rw [he, affine_integral, max_eq_right (sub_nonneg.mpr (hab.trans hbc)),
        max_eq_right (sub_nonneg.mpr hbc)]
    · have hac : a ≤ c := (lt_of_not_ge hca).le
      have hcb : c ≤ b := (lt_of_not_ge hbc).le
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hc.intervalIntegrable a c) (hc.intervalIntegrable c b)
      have hl : (∫ x in a..c, max 0 (c-x)) = ((c-a)^2)/2 := by
        calc
          _ = ∫ x in a..c, c-x := by
            apply intervalIntegral.integral_congr
            intro x hx
            rw [uIcc_of_le hac] at hx
            exact max_eq_right (sub_nonneg.mpr hx.2)
          _ = _ := by rw [affine_integral]; ring
      have hr : (∫ x in c..b, max 0 (c-x)) = 0 := by
        calc
          _ = ∫ _x in c..b, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro x hx
            rw [uIcc_of_le hcb] at hx
            exact max_eq_left (sub_nonpos.mpr hx.1)
          _ = 0 := by simp
      rw [← hsplit, hl, hr, max_eq_right (sub_nonneg.mpr hac),
        max_eq_left (sub_nonpos.mpr hcb)]
      ring

theorem clipped_length_identity {b d t s : ℝ} (hbd : b ≤ d) (hts : t ≤ s) :
    max 0 (min d s - max b t) =
      (max 0 (s-b)-max 0 (s-d))-(max 0 (t-b)-max 0 (t-d)) := by
  rcases le_total s b with hs | hs
  · have ht := hts.trans hs
    rw [min_eq_right (hs.trans hbd), max_eq_left ht,
      max_eq_left (sub_nonpos.mpr hs), max_eq_left (sub_nonpos.mpr (hs.trans hbd)),
      max_eq_left (sub_nonpos.mpr ht), max_eq_left (sub_nonpos.mpr (ht.trans hbd))]
    ring
  · rcases le_total d t with ht | ht
    · rw [min_eq_left (ht.trans hts), max_eq_right (hbd.trans ht),
        max_eq_right (sub_nonneg.mpr hs), max_eq_right (sub_nonneg.mpr (ht.trans hts)),
        max_eq_right (sub_nonneg.mpr (hbd.trans ht)), max_eq_right (sub_nonneg.mpr ht),
        max_eq_left (sub_nonpos.mpr ht)]
      ring
    · rcases le_total s d with hsd | hsd <;> rcases le_total t b with htb | htb
      · rw [min_eq_right hsd, max_eq_left htb, max_eq_right (sub_nonneg.mpr hs),
          max_eq_left (sub_nonpos.mpr hsd), max_eq_left (sub_nonpos.mpr htb),
          max_eq_left (sub_nonpos.mpr ht)]
        ring
      · rw [min_eq_right hsd, max_eq_right htb, max_eq_right (sub_nonneg.mpr hts),
          max_eq_right (sub_nonneg.mpr hs), max_eq_left (sub_nonpos.mpr hsd),
          max_eq_right (sub_nonneg.mpr htb), max_eq_left (sub_nonpos.mpr ht)]
        ring
      · rw [min_eq_left hsd, max_eq_left htb, max_eq_right (sub_nonneg.mpr hbd),
          max_eq_right (sub_nonneg.mpr hs), max_eq_right (sub_nonneg.mpr hsd),
          max_eq_left (sub_nonpos.mpr htb), max_eq_left (sub_nonpos.mpr ht)]
        ring
      · rw [min_eq_left hsd, max_eq_right htb, max_eq_right (sub_nonneg.mpr ht),
          max_eq_right (sub_nonneg.mpr hs), max_eq_right (sub_nonneg.mpr hsd),
          max_eq_right (sub_nonneg.mpr htb), max_eq_left (sub_nonpos.mpr ht)]
        ring

def triangleArea (c : ℝ) : ℝ :=
  ((max 0 (c-alpha-beta))^2 - (max 0 (c-beta-beta))^2 -
    (max 0 (c-alpha-1/4))^2 + (max 0 (c-beta-1/4))^2)/2

def cellArea (j : Fin 21) : ℝ := triangleArea (sumUpper j) - triangleArea (sumLower j)

theorem sliceLength_integral (j : Fin 21) :
    (∫ x in alpha..beta, sliceLength j x) = cellArea j := by
  have he (x : ℝ) : sliceLength j x =
      (max 0 ((sumUpper j-beta)-x) - max 0 ((sumUpper j-1/4)-x)) -
        (max 0 ((sumLower j-beta)-x) - max 0 ((sumLower j-1/4)-x)) := by
    have h := clipped_length_identity (by norm_num [beta] : beta ≤ (1/4 : ℝ))
      (sub_le_sub_right (sum_bounds j).1 x)
    simpa only [sliceLength, sliceLower, sliceUpper, sub_right_comm] using h
  have hi (c : ℝ) : IntervalIntegrable (fun x : ℝ => max 0 (c-x)) volume alpha beta :=
    (by fun_prop : Continuous (fun x : ℝ => max 0 (c-x))).intervalIntegrable _ _
  simp_rw [he]
  rw [intervalIntegral.integral_sub ((hi _).sub (hi _)) ((hi _).sub (hi _)),
    intervalIntegral.integral_sub (hi _) (hi _),
    intervalIntegral.integral_sub (hi _) (hi _)]
  simp only [ramp_integral StaircaseShrink.fixed_bounds.2.1.le]
  unfold cellArea triangleArea
  simp only [sub_right_comm]
  ring

def rationalWeight (j : Fin 21) : ℝ := 4 * cellArea j / denominatorCap

theorem rationalWeight_le (j : Fin 21) : rationalWeight j ≤ weight j := by
  have hc : Continuous (sliceLength j) := by
    unfold sliceLength sliceLower sliceUpper
    fun_prop
  have hm := intervalIntegral.integral_mono_on StaircaseShrink.fixed_bounds.2.1.le
    ((hc.intervalIntegrable _ _).div_const denominatorCap)
    (outer_integrable (basis j) le_rfl (by norm_num))
    (fun x hx => fibre_length_lower j hx)
  rw [intervalIntegral.integral_div, sliceLength_integral] at hm
  rw [weight, Gamma_eq_fibres (basis j) le_rfl (by norm_num)]
  dsimp [rationalWeight]
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 4)

end

end WuTarget.W03

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperHIntegral

namespace Wu2008DoubleSieve.SingleUpperHIntegral

open Set Real MeasureTheory SingleUpperHSource SingleUpperQuadrature

open scoped Classical Topology

theorem effective_argument_antitone {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    AntitoneOn (fun t => effective δ (argument δ t))
      (Icc (truncatedSixthLowerAlpha/2) ((1/2-δ)/2)) := by
  intro x hx y hy hxy
  have hs := argument_bounds hδ hδhi hy.1 hy.2
  have ht := argument_bounds hδ hδhi hx.1 hx.2
  have harg : argument δ y ≤ argument δ x := by
    apply div_le_div_of_nonneg_right (by linarith) (by norm_num [truncatedSixthLowerAlpha])
  exact wu_effective_upper_limit_mono hδ (by linarith) hs.1 harg ht.2

noncomputable def kernel (δ t : ℝ) : ℝ :=
  wuImprovementLimit true δ (argument δ t) / (t*((1/2-δ)-t))

noncomputable def effectiveKernel (δ t : ℝ) : ℝ :=
  effective δ (argument δ t) / (t*((1/2-δ)-t))

theorem reciprocal_continuous {δ a b : ℝ} (_hδhi : δ ≤ 1/100)
    (ha : truncatedSixthLowerAlpha/2 ≤ a) (hab : a ≤ b) (hb : b ≤ (1/2-δ)/2) :
    ContinuousOn (fun t => (t*((1/2-δ)-t))⁻¹) (uIcc a b) := by
  have hden : ContinuousOn (fun t : ℝ => t * ((1 / 2 - δ) - t)) (uIcc a b) :=
    continuousOn_id.mul ((continuousOn_const (c := (1 / 2 : ℝ) - δ)).sub continuousOn_id)
  apply hden.inv₀
  intro t ht
  rw [uIcc_of_le hab] at ht
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num [truncatedSixthLowerAlpha]) (ha.trans ht.1)
  have hd0 : 0 < (1/2-δ)-t := by linarith [ht.2]
  exact (mul_pos ht0 hd0).ne'

theorem effective_integrable {δ a b : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (ha : truncatedSixthLowerAlpha/2 ≤ a) (hab : a ≤ b) (hb : b ≤ (1/2-δ)/2) :
    IntervalIntegrable (effectiveKernel δ) volume a b := by
  have hm : AntitoneOn (fun t => effective δ (argument δ t)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (effective_argument_antitone hδ hδhi).mono
      (fun _ ht => ⟨ha.trans ht.1,ht.2.trans hb⟩)
  change IntervalIntegrable (fun t => effective δ (argument δ t) / (t*((1/2-δ)-t))) volume a b
  simpa only [div_eq_mul_inv] using
    (hm.intervalIntegrable (μ := volume)).mul_continuousOn
      (reciprocal_continuous hδhi ha hab hb)

theorem kernel_integrable {δ a b : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (ha : truncatedSixthLowerAlpha/2 ≤ a) (hab : a ≤ b) (hb : b ≤ (1/2-δ)/2) :
    IntervalIntegrable (kernel δ) volume a b := by
  have hc : ContinuousOn (fun t => wuUpperCoefficient (argument δ t)) (uIcc a b) := by
    apply continuousOn_wuUpperCoefficient.comp (by unfold argument; fun_prop)
    intro t ht
    rw [uIcc_of_le hab] at ht
    have hs := argument_bounds hδ hδhi (ha.trans ht.1) (ht.2.trans hb)
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hs.1
  have hi := hc.intervalIntegrable (μ := volume)
  have hw := hi.mul_continuousOn (reciprocal_continuous hδhi ha hab hb)
  have he := effective_integrable hδ hδhi ha hab hb
  convert hw.sub he using 1
  ext t
  dsimp [kernel,effectiveKernel,effective]
  ring

theorem kernel_nonneg {δ t : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (ht : truncatedSixthLowerAlpha/2 ≤ t) (htHi : t ≤ (1/2-δ)/2) :
    0 ≤ kernel δ t := by
  have hs := argument_bounds hδ hδhi ht htHi
  have hH := wuImprovementLimit_nonneg true hδ (by linarith) hs.1 hs.2
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num [truncatedSixthLowerAlpha]) ht
  have hd0 : 0 < (1/2-δ)-t := by linarith
  exact div_nonneg hH (mul_pos ht0 hd0).le

theorem kernel_split (δ t : ℝ) :
    effectiveKernel δ t = weight δ t/t - kernel δ t := by
  dsimp [effectiveKernel,effective,kernel,weight,argument]
  simp only [sub_div,div_div,mul_comm]

noncomputable def windowGain (δ : ℝ) : ℝ :=
  4 * ∫ t in truncatedSixthLowerAlpha..((1/2-δ)/2), kernel δ t

noncomputable def gainH34 (δ : ℝ) : ℝ := windowGain δ + windowGain δ

theorem low_integral_split {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    4 * (∫ t in truncatedSixthLowerAlpha..((1/2-δ)/2), effectiveKernel δ t) =
      4 * (∫ t in truncatedSixthLowerAlpha..((1/2-δ)/2), weight δ t/t) - windowGain δ := by
  have hab : truncatedSixthLowerAlpha ≤ (1/2-δ)/2 := by
    norm_num [truncatedSixthLowerAlpha] at *
    linarith
  have hi := SingleUpperLowEndpoint.density_integrable hδ.le hδhi
    (by norm_num [truncatedSixthLowerAlpha] : (1/15 : ℝ) ≤ truncatedSixthLowerAlpha)
    hab (by linarith : (1/2-δ)/2 ≤ 1/3)
  have hh := kernel_integrable hδ hδhi
    (by norm_num [truncatedSixthLowerAlpha] : truncatedSixthLowerAlpha/2 ≤ truncatedSixthLowerAlpha) hab le_rfl
  simp_rw [kernel_split]
  rw [intervalIntegral.integral_sub hi hh]
  dsimp [windowGain]
  ring

end Wu2008DoubleSieve.SingleUpperHIntegral

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperHAssembly

namespace Wu2008DoubleSieve.SingleUpperHAssembly

open Real MeasureTheory SingleUpperCounts SingleUpperSplice SingleUpperLowPacking

open SingleUpperHSource SingleUpperQuadrature SingleUpperHighQuadrature

open scoped Classical Topology

noncomputable def highCoefficient (δ : ℝ) : ℝ :=
  4*(∫ t in ((1/2-δ)/2)..(1/3 : ℝ), weight δ t/t) +
  4*(∫ t in ((1/2-δ)/2)..truncatedSixthLowerSigma, weight δ t/t)

noncomputable def packed34 (Q : Finset ℝ) (N : ℕ) (δ η Δ : ℝ) : ℝ :=
  2*SingleUpperHPacking.packingMass Q N δ η Δ
    (packingStart N δ Δ) (packingSize N δ Δ) +
  highCoefficient δ * truncatedSixthMassScale N

theorem actual_pair_upper {δ η ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hη : 0 < η) (hε : 0 < ε) (Q : Finset ℝ)
    (hanchor : truncatedSixthLowerAlpha/2 ∈ Q)
    (hQ : ∀ q ∈ Q, truncatedSixthLowerAlpha/2 ≤ q ∧ q ≤ (1/2-δ)/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ Δ : ℝ, 1+log (N : ℝ)^(-4 : ℝ) ≤ Δ →
        Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      (U N (1/3) : ℝ) + (U N truncatedSixthLowerSigma : ℝ) ≤
        packed34 Q N δ η Δ + ε*truncatedSixthMassScale N := by
  obtain ⟨TL,hTL,hL⟩ := SingleUpperHPacking.low_packing_upper hδ hδhi hη Q hanchor hQ
  obtain ⟨TH,_,hH⟩ := actual_high_classical_upper hδ hδhi (half_pos hε)
  refine ⟨max TL TH,hTL.trans (le_max_left _ _),?_⟩
  intro N hN he Δ hΔlo hΔhi
  have hb := SingleUpperClassicalAssembly.original_endpoint_bounds hδ.le
  have hl1 := hL N ((le_max_left _ _).trans hN) he Δ hΔlo hΔhi (1/3)
  have hl2 := hL N ((le_max_left _ _).trans hN) he Δ hΔlo hΔhi truncatedSixthLowerSigma
  have hh1 := hH N ((le_max_right _ _).trans hN) he (1/3) hb.1 le_rfl
  have hh2 := hH N ((le_max_right _ _).trans hN) he truncatedSixthLowerSigma hb.2.1 hb.2.2
  rw [count_split (δ := δ),count_split (δ := δ)]
  change lowCount N δ (1/3) + highCount N δ (1/3) +
    (lowCount N δ truncatedSixthLowerSigma + highCount N δ truncatedSixthLowerSigma) ≤ _
  unfold packed34 highCoefficient
  linarith only [hl1,hl2,hh1,hh2]

end Wu2008DoubleSieve.SingleUpperHAssembly

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperHDarboux

namespace Wu2008DoubleSieve.SingleUpperHDarboux

open Finset Set Real MeasureTheory SingleUpperHSource SingleUpperHIntegral

open scoped Classical Topology

theorem reciprocal_bounds {δ t : ℝ} (hδhi : δ ≤ 1/100)
    (ht : truncatedSixthLowerAlpha/2 ≤ t) (htHi : t ≤ (1/2-δ)/2) :
    0 ≤ (t*((1/2-δ)-t))⁻¹ ∧ (t*((1/2-δ)-t))⁻¹ ≤ 200 := by
  have ht0 : (1/30 : ℝ) ≤ t := by
    norm_num [truncatedSixthLowerAlpha] at ht ⊢
    linarith
  have hd : (1/5 : ℝ) ≤ (1/2-δ)-t := by linarith
  have hp : (1/150 : ℝ) ≤ t*((1/2-δ)-t) := by
    have hh := mul_le_mul ht0 hd (by norm_num : (0 : ℝ) ≤ 1/5) (by linarith : 0 ≤ t)
    norm_num at hh
    exact hh
  constructor
  · exact inv_nonneg.mpr (by linarith)
  · apply (inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 200)).mpr
    norm_num
    linarith

end Wu2008DoubleSieve.SingleUpperHDarboux

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperHPrimeQuadrature

namespace Wu2008DoubleSieve.SingleUpperHPrimeQuadrature

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open SingleUpperQuadrature SingleUpperHDarboux

open scoped Classical Topology

theorem rescaled_weighted_uniform {M K ε : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ f : ℝ → ℝ,
      ContinuousOn f (Icc (1/15 : ℝ) (1/3)) →
      (∀ t ∈ Icc (1/15 : ℝ) (1/3), |f t| ≤ M) →
      (∀ x ∈ Icc (1/15 : ℝ) (1/3), ∀ y ∈ Icc (1/15 : ℝ) (1/3),
        |f x-f y| ≤ K*|x-y|) →
      ∀ a b : ℝ, 1/15 ≤ a → a ≤ b → b ≤ 1/3 →
      |(∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^b),
        f (log p/log N)/(p : ℝ)) - ∫ t in a..b, f t/t| < ε := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ)^(2/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (ht.eventually (primeOrdered_weighted_uniform M K ε hM hK hε))
  refine ⟨max 4 T,le_max_left _ _,?_⟩
  intro N hN f hc hbound hlip a b ha hab hb
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hmap (t : ℝ) (ht : t ∈ Icc (1/10 : ℝ) (1/2)) :
      (2/3)*t ∈ Icc (1/15 : ℝ) (1/3) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hcomp := hc.comp (by fun_prop :
    ContinuousOn (fun t : ℝ => (2/3)*t) (Icc (1/10 : ℝ) (1/2))) hmap
  have hlip' : ∀ x ∈ Icc (1/10 : ℝ) (1/2), ∀ y ∈ Icc (1/10 : ℝ) (1/2),
      |f ((2/3)*x)-f ((2/3)*y)| ≤ K*|x-y| := by
    intro x hx y hy
    have h := hlip _ (hmap x hx) _ (hmap y hy)
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2/3)] at h
    nlinarith [mul_nonneg hK (abs_nonneg (x-y))]
  have h := hT N ((le_max_right _ _).trans hN) (fun t => f ((2/3)*t))
    (3/2*a) (3/2*b) hcomp (fun t ht => hbound _ (hmap t ht)) hlip'
    (by linarith) (by linarith) (by linarith)
  rw [rescaled_integral] at h
  have he (t : ℝ) : ((N : ℝ)^(2/3 : ℝ))^(3/2*t) = (N : ℝ)^t := by
    rw [← rpow_mul hN0.le,show (2/3 : ℝ)*(3/2*t) = t by ring]
  have htlog (p : ℕ) : (2/3)*(log (p : ℝ)/log ((N : ℝ)^(2/3 : ℝ))) = log p/log N := by
    rw [log_rpow hN0]
    field_simp
  simpa only [primeOrderedClosedSum,he,htlog] using h

theorem reciprocal_regular {δ : ℝ} (hδhi : δ ≤ 1/100) :
    ContinuousOn (fun t => 1/((1/2-δ)-t)) (Icc (1/15 : ℝ) (1/3)) ∧
    (∀ t ∈ Icc (1/15 : ℝ) (1/3), |1/((1/2-δ)-t)| ≤ 10) ∧
    (∀ x ∈ Icc (1/15 : ℝ) (1/3), ∀ y ∈ Icc (1/15 : ℝ) (1/3),
      |1/((1/2-δ)-x)-1/((1/2-δ)-y)| ≤ 100*|x-y|) := by
  have hd (t : ℝ) (ht : t ∈ Icc (1/15 : ℝ) (1/3)) : (1/10 : ℝ) ≤ (1/2-δ)-t := by
    linarith [ht.2]
  have hcont : ContinuousOn (fun t : ℝ => (1 / 2 - δ) - t) (Icc (1 / 15) (1 / 3)) :=
    (continuousOn_const (c := (1 / 2 : ℝ) - δ)).sub continuousOn_id
  refine ⟨continuousOn_const.div hcont
    (fun t ht => ((by norm_num : (0 : ℝ) < 1 / 10).trans_le (hd t ht)).ne'), ?_, ?_⟩
  · intro t ht
    rw [abs_of_pos (div_pos (by norm_num) (by linarith [hd t ht]))]
    exact (div_le_iff₀ (by linarith [hd t ht])).mpr (by linarith [hd t ht])
  · intro x hx y hy
    have hx0 : 0 < (1/2-δ)-x := by linarith [hd x hx]
    have hy0 : 0 < (1/2-δ)-y := by linarith [hd y hy]
    have hp : (1/100 : ℝ) ≤ ((1/2-δ)-x)*((1/2-δ)-y) := by
      have h := mul_le_mul (hd x hx) (hd y hy) (by norm_num) hx0.le
      norm_num at h
      exact h
    have he : 1/((1/2-δ)-x)-1/((1/2-δ)-y) =
        (x-y)/(((1/2-δ)-x)*((1/2-δ)-y)) := by
      rw [div_sub_div _ _ hx0.ne' hy0.ne']
      congr 1
      ring
    rw [he,abs_div,abs_of_pos (mul_pos hx0 hy0)]
    apply (div_le_iff₀ (mul_pos hx0 hy0)).mpr
    have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ 100*|x-y| by positivity)
    nlinarith only [h]

theorem reciprocal_prime_quadrature {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ δ a b : ℝ,
      δ ≤ 1/100 → 1/15 ≤ a → a ≤ b → b ≤ 1/3 →
      |(∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^b),
        1/((p : ℝ)*((1/2-δ)-log p/log N))) -
        ∫ t in a..b, (t*((1/2-δ)-t))⁻¹| < ε := by
  obtain ⟨T,hT4,hT⟩ := rescaled_weighted_uniform
    (by norm_num : (0 : ℝ) ≤ 10) (by norm_num : (0 : ℝ) ≤ 100) hε
  refine ⟨T,hT4,?_⟩
  intro N hN δ a b hδhi ha hab hb
  have hreg := reciprocal_regular hδhi
  have h := hT N hN _ hreg.1 hreg.2.1 hreg.2.2 a b ha hab hb
  simpa only [one_div,div_eq_mul_inv,mul_inv_rev,mul_comm,one_mul] using h

theorem finite_coarse_prime_quadrature {ι : Type*} (S : Finset ι) (C : ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ δ : ℝ, δ ≤ 1/100 →
      ∀ a b : ι → ℝ, (∀ i ∈ S, 1/15 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1/3) →
      |(∑ i ∈ S, C i * ∑ p ∈ primesIcc ((N : ℝ)^(a i)) ((N : ℝ)^(b i)),
          1/((p : ℝ)*((1/2-δ)-log p/log N))) -
        (∑ i ∈ S, C i * ∫ t in a i..b i, (t*((1/2-δ)-t))⁻¹)| < ε := by
  let M := ∑ i ∈ S, |C i|
  have hM : 0 ≤ M := sum_nonneg (fun _ _ => abs_nonneg _)
  let e := ε/(M+1)
  have he : 0 < e := div_pos hε (by linarith)
  obtain ⟨T,hT4,hT⟩ := reciprocal_prime_quadrature he
  refine ⟨T,hT4,?_⟩
  intro N hN δ hδhi a b hab
  have hbound : |(∑ i ∈ S, C i * ∑ p ∈ primesIcc ((N : ℝ)^(a i)) ((N : ℝ)^(b i)),
          1/((p : ℝ)*((1/2-δ)-log p/log N))) -
        (∑ i ∈ S, C i * ∫ t in a i..b i, (t*((1/2-δ)-t))⁻¹)| ≤ M*e := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i ∈ S, |C i| * e := by
        apply sum_le_sum
        intro i hi
        rw [← mul_sub,abs_mul]
        exact mul_le_mul_of_nonneg_left
          (hT N hN δ _ _ hδhi (hab i hi).1 (hab i hi).2.1 (hab i hi).2.2).le
          (abs_nonneg _)
      _ = M*e := (sum_mul _ _ _).symm
  refine hbound.trans_lt ?_
  have heq : (M+1)*e = ε := by dsimp [e]; field_simp
  nlinarith only [he,heq]

end Wu2008DoubleSieve.SingleUpperHPrimeQuadrature

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourRoughDensityRegularity

namespace Wu2008DoubleSieve.FourRoughClosedMass

open Set Real MeasureTheory LiLiuPrereqBuchstab

noncomputable section

def F (x y z t : ℝ) : ℝ := clippedDensity (cap x) (cap y) (cap z) t

theorem omega_clipped_bound (u : ℝ) : |buchstab (max 2 u)| ≤ 1 := by
  have hu : 1 ≤ max 2 u := le_trans (by norm_num) (le_max_left _ _)
  rw [abs_of_nonneg (buchstab_nonneg hu)]
  exact buchstab_le_one hu

theorem omega_clipped_lip (u v : ℝ) :
    |buchstab (max 2 u)-buchstab (max 2 v)| ≤ |u-v| := by
  apply (primeOrdered_buchstab_lipschitz
    (le_trans (by norm_num) (le_max_left _ _))
    (le_trans (by norm_num) (le_max_left _ _))).trans
  simpa only [max_comm] using abs_max_sub_max_le_abs u v 2

theorem F_bound (x y z t : ℝ) : |F x y z t| ≤ 15 := by
  have hy := (cap_low y).1
  have hy0 : 0 < cap y := fixed_geometry.2.1.trans_le (cap_mem y).1
  unfold F clippedDensity
  rw [abs_div, abs_of_pos hy0]
  apply (div_le_div_of_nonneg_right (omega_clipped_bound _) hy0.le).trans
  apply (div_le_iff₀ hy0).mpr
  linarith

theorem clippedDensity_difference {x y z t x' y' z' t' : ℝ}
    (_hx : x ∈ low) (hy : y ∈ low) (_hz : z ∈ low) (_ht : t ∈ low)
    (hx' : x' ∈ low) (hy' : y' ∈ low) (hz' : z' ∈ low) (ht' : t' ∈ low) :
    |clippedDensity x y z t-clippedDensity x' y' z' t'| ≤
      7200*(|x-x'|+|y-y'|+|z-z'|+|t-t'|) := by
  have hnum : |1-x'-y'-z'-t'| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2,hz'.1,hz'.2,ht'.1,ht'.2]
  have hd : |(1-x-y-z-t)-(1-x'-y'-z'-t')| ≤
      |x-x'|+|y-y'|+|z-z'|+|t-t'| := by
    have he : (1-x-y-z-t)-(1-x'-y'-z'-t') =
        -((x-x')+(y-y')+(z-z')+(t-t')) := by ring
    rw [he,abs_neg]
    have h1 := abs_add_le (x-x') (y-y')
    have h2 := abs_add_le ((x-x')+(y-y')) (z-z')
    have h3 := abs_add_le ((x-x')+(y-y')+(z-z')) (t-t')
    linarith only [h1,h2,h3]
  have hp := quotient_low hy.1 hy'.1 hnum (x := 1-x-y-z-t)
  have ho := omega_clipped_lip (parameter x y z t) (parameter x' y' z' t')
  have hq := quotient_low hy.1 hy'.1 (omega_clipped_bound (parameter x' y' z' t'))
    (x := buchstab (max 2 (parameter x y z t)))
  change |clippedDensity x y z t-clippedDensity x' y' z' t'| ≤ _ at hq
  change |parameter x y z t-parameter x' y' z' t'| ≤ _ at hp
  nlinarith only [hd,hp,ho,hq,abs_nonneg (x-x'),abs_nonneg (y-y'),
    abs_nonneg (z-z'),abs_nonneg (t-t')]

theorem F_difference {x y z t x' y' z' t' : ℝ}
    (hx : x ∈ low) (hy : y ∈ low) (hz : z ∈ low) (ht : t ∈ low)
    (hx' : x' ∈ low) (hy' : y' ∈ low) (hz' : z' ∈ low) (ht' : t' ∈ low) :
    |F x y z t-F x' y' z' t'| ≤
      7200*(|x-x'|+|y-y'|+|z-z'|+|t-t'|) := by
  have h := clippedDensity_difference (cap_low x) (cap_low y) (cap_low z) ht
    (cap_low x') (cap_low y') (cap_low z') ht'
  have h1 := cap_lip x hx x' hx'
  have h2 := cap_lip y hy y' hy'
  have h3 := cap_lip z hz z' hz'
  change |F x y z t-F x' y' z' t'| ≤ _ at h
  linarith

theorem F_first {y z t : ℝ} (hy : y ∈ low) (hz : z ∈ low) (ht : t ∈ low) :
    lip 7200 (fun x => F x y z t) := by
  intro x hx x' hx'
  simpa only [sub_self,abs_zero,add_zero] using F_difference hx hy hz ht hx' hy hz ht

theorem F_second {x z t : ℝ} (hx : x ∈ low) (hz : z ∈ low) (ht : t ∈ low) :
    lip 7200 (fun y => F x y z t) := by
  intro y hy y' hy'
  simpa only [sub_self,abs_zero,zero_add,add_zero] using F_difference hx hy hz ht hx hy' hz ht

theorem F_third {x y t : ℝ} (hx : x ∈ low) (hy : y ∈ low) (ht : t ∈ low) :
    lip 7200 (fun z => F x y z t) := by
  intro z hz z' hz'
  simpa only [sub_self,abs_zero,zero_add,add_zero] using F_difference hx hy hz ht hx hy hz' ht

theorem F_fourth {x y z : ℝ} (hx : x ∈ low) (hy : y ∈ low) (hz : z ∈ low) :
    lip 7200 (F x y z) := by
  intro t ht t' ht'
  simpa only [sub_self,abs_zero,zero_add] using F_difference hx hy hz ht hx hy hz ht'

def lower (eleven : Bool) (z : ℝ) : ℝ := if eleven then beta else cap z

def upper (eleven : Bool) (z : ℝ) : ℝ := if eleven then lam-cap z else beta

theorem lower_low (e : Bool) (z : ℝ) : lower e z ∈ low := by
  cases e <;> simp only [lower, Bool.false_eq_true, ↓reduceIte] <;> first | exact cap_low z | exact beta_low

theorem upper_low (e : Bool) (z : ℝ) : upper e z ∈ low := by
  cases e <;> simp only [upper, Bool.false_eq_true, ↓reduceIte] <;> first | exact top_low z | exact beta_low

theorem lower_lip (e : Bool) : lip 1 (lower e) := by
  cases e
  · exact cap_lip
  · intro x _ y _; simp [lower]

theorem upper_lip (e : Bool) : lip 1 (upper e) := by
  cases e
  · intro x _ y _; simp [upper]
  · exact top_lip

theorem lower_le_upper (e : Bool) (z : ℝ) : lower e z ≤ upper e z := by
  cases e
  · exact (cap_mem z).2
  · change beta ≤ lam-cap z
    linarith [(cap_mem z).2,fixed_geometry.2.2.2.2.2.2.1]

def J3 (e : Bool) (x y z : ℝ) : ℝ := ∫ t in lower e z..upper e z, F x y z t/t

def J2 (e : Bool) (x y : ℝ) : ℝ := ∫ z in cap y..beta, J3 e x y z/z

def J1 (e : Bool) (x : ℝ) : ℝ := ∫ y in cap x..beta, J2 e x y/y

def J0 (e : Bool) : ℝ := ∫ x in alpha..beta, J1 e x/x

end

end Wu2008DoubleSieve.FourRoughClosedMass

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourRoughIteratedRegularity

namespace Wu2008DoubleSieve.FourRoughClosedMass

open Set Real MeasureTheory

noncomputable section

theorem J3_bound (e : Bool) (x y z : ℝ) : |J3 e x y z| ≤ 60 := by
  simpa only [J3, show (4 : ℝ)*15 = 60 by norm_num] using
    low_integral_bound_four (lower_low e z) (upper_low e z) (by norm_num : (0 : ℝ) ≤ 15)
    (fun t _ => F_bound x y z t)

theorem J3_first (e : Bool) {y z : ℝ} (hy : y ∈ low) (hz : z ∈ low) :
    lip 28800 (fun x => J3 e x y z) := by
  intro x hx x' hx'
  have h := low_integral_sub (low_continuous (F_fourth hx hy hz))
    (low_continuous (F_fourth hx' hy hz)) (lower_low e z) (upper_low e z)
    (show 0 ≤ 7200*|x-x'| by positivity)
    (fun t ht => F_first hy hz ht x hx x' hx')
  change |J3 e x y z-J3 e x' y z| ≤ _ at h
  linarith only [h]

theorem J3_second (e : Bool) {x z : ℝ} (hx : x ∈ low) (hz : z ∈ low) :
    lip 28800 (fun y => J3 e x y z) := by
  intro y hy y' hy'
  have h := low_integral_sub (low_continuous (F_fourth hx hy hz))
    (low_continuous (F_fourth hx hy' hz)) (lower_low e z) (upper_low e z)
    (show 0 ≤ 7200*|y-y'| by positivity)
    (fun t ht => F_second hx hz ht y hy y' hy')
  change |J3 e x y z-J3 e x y' z| ≤ _ at h
  linarith only [h]

theorem J3_third (e : Bool) {x y : ℝ} (hx : x ∈ low) (hy : y ∈ low) :
    lip 29250 (J3 e x y) := by
  have h := (low_moving_lip (M := 15) (K := 7200) (by norm_num) (by norm_num)
    (fun z hz => low_continuous (F_fourth hx hy hz))
    (fun z _ t _ => F_bound x y z t)
    (fun z hz z' hz' t ht => F_third hx hy ht z hz z' hz')
    (fun z _ => lower_low e z) (fun z _ => upper_low e z) (lower_lip e) (upper_lip e)).2
  norm_num only at h
  exact h

theorem J2_bound (e : Bool) (x y : ℝ) : |J2 e x y| ≤ 240 := by
  simpa only [J2, show (4 : ℝ)*60 = 240 by norm_num] using
    low_integral_bound_four (cap_low y) beta_low (by norm_num : (0 : ℝ) ≤ 60)
    (fun z _ => J3_bound e x y z)

theorem J2_first (e : Bool) {y : ℝ} (hy : y ∈ low) :
    lip 115200 (fun x => J2 e x y) := by
  intro x hx x' hx'
  have h := low_integral_sub (low_continuous (J3_third e hx hy))
    (low_continuous (J3_third e hx' hy)) (cap_low y) beta_low
    (show 0 ≤ 28800*|x-x'| by positivity)
    (fun z hz => J3_first e hy hz x hx x' hx')
  change |J2 e x y-J2 e x' y| ≤ _ at h
  linarith only [h]

theorem J2_second (e : Bool) {x : ℝ} (hx : x ∈ low) :
    lip 116100 (J2 e x) := by
  have h := (low_moving_lip (M := 60) (K := 28800) (L := 1) (U := 0)
    (by norm_num) (by norm_num)
    (fun y hy => low_continuous (J3_third e hx hy))
    (fun y _ z _ => J3_bound e x y z)
    (fun y hy y' hy' z hz => J3_second e hx hz y hy y' hy')
    (fun y _ => cap_low y) (fun _ _ => beta_low) cap_lip
    (show lip 0 (fun _ => beta) by intro x _ y _; simp)).2
  norm_num only at h
  exact h

theorem J1_bound (e : Bool) (x : ℝ) : |J1 e x| ≤ 960 := by
  simpa only [J1, show (4 : ℝ)*240 = 960 by norm_num] using
    low_integral_bound_four (cap_low x) beta_low (by norm_num : (0 : ℝ) ≤ 240)
    (fun y _ => J2_bound e x y)

theorem J1_lip (e : Bool) : lip 464400 (J1 e) := by
  have h := (low_moving_lip (M := 240) (K := 115200) (L := 1) (U := 0)
    (by norm_num) (by norm_num)
    (fun x hx => low_continuous (J2_second e hx))
    (fun x _ y _ => J2_bound e x y)
    (fun x hx x' hx' y hy => J2_first e hy x hx x' hx')
    (fun x _ => cap_low x) (fun _ _ => beta_low) cap_lip
    (show lip 0 (fun _ => beta) by intro x _ y _; simp)).2
  norm_num only at h
  exact h

end

end Wu2008DoubleSieve.FourRoughClosedMass

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.LastPrimeFourErrorPayment

namespace Wu2008DoubleSieve.LastPrimeFour

open Finset Real Filter

open scoped Classical Topology

noncomputable abbrev alpha : ℝ := truncatedSixthLowerAlpha

theorem four_cofactor_rough {N : ℕ} {e : Bool} {t : Index}
    (ht : t ∈ labels N e) {p : ℕ} (hp : p.Prime) (hd : p ∣ cofactor t) :
    (N : ℝ)^alpha ≤ p := by
  obtain ⟨ha,_,hza,hb,_,hc,_,hab,hbc,_,_,hr⟩ := base_data (labels_base ht)
  have hzb : (N : ℝ)^alpha ≤ t.2.1 := hza.trans (by exact_mod_cast hab.le)
  have hzc : (N : ℝ)^alpha ≤ t.2.2.1 := hzb.trans (by exact_mod_cast hbc.le)
  rcases hp.dvd_mul.mp hd with habc | hn
  · rcases hp.dvd_mul.mp habc with hab' | hc'
    · rcases hp.dvd_mul.mp hab' with ha' | hb'
      · have he := ((Nat.dvd_prime ha).mp ha').resolve_left hp.ne_one
        simpa only [he, z, alpha] using hza
      · have he := ((Nat.dvd_prime hb).mp hb').resolve_left hp.ne_one
        simpa only [he] using hzb
    · have he := ((Nat.dvd_prime hc).mp hc').resolve_left hp.ne_one
      simpa only [he] using hzc
  · exact hzb.trans (hr p hp hn)

theorem four_fibre_weight {N : ℕ} (hN : 1 < N) (e : Bool) (m : ℕ) :
    (∑ t ∈ (family N e).labels.filter (fun t => (family N e).cofactor t = m),
      (family N e).weight t) ≤ (layerBound : ℝ) := by
  have h := fibre_card_le hN e m
  simpa only [family, LabelledPhysical.Family.layerFibre, sum_const,
    nsmul_eq_mul, mul_one] using (show (((family N e).layerFibre m).card : ℝ) ≤ layerBound by exact_mod_cast h)

theorem fourR2_eq (N : ℕ) (e : Bool) (D : ℕ) (Z : ℝ) :
    fourR2 N e D Z = (family N e).R2 D Z := by
  simp only [fourR2, fourMissingMass, LabelledPhysical.Family.R2,
    LabelledPhysical.Family.missing, LabelledPhysical.Family.primes, family, one_mul]
  rfl

theorem fourR2_finite_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 512 ≤ N → ∀ e : Bool,
      ∀ D : ℕ, ∀ Z : ℝ,
      Z ≤ N → (∀ q ∈ omega3SieveModuli N D Z, q ≤ N) →
      fourR2 N e D Z ≤
        C * N * ((1 + log N) * log N ^ 4 / ((N : ℝ) ^ alpha * log 2)) := by
  obtain ⟨C,hC,hE⟩ := LabelledPhysical.Family.R2_euler.{0}
  refine ⟨C*((layerBound : ℝ)+1),by positivity,?_⟩
  intro N hN e D Z hZ hqN
  rw [fourR2_eq]
  have h := hE N (by omega) Index (family N e) D Z ((N : ℝ)^alpha)
    (layerBound : ℝ) hZ (rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _)
    (Nat.cast_nonneg _) hqN (fun _ ht _ hp hd => four_cofactor_rough ht hp hd)
    (four_fibre_weight (by omega) e)
  calc
    _ ≤ C * (layerBound : ℝ) * N *
        ((1 + log N) * log N ^ 4 / ((N : ℝ) ^ alpha * log 2)) := h
    _ ≤ _ := by
      have := log_natCast_nonneg N
      gcongr
      linarith

theorem fourR2_source_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 512 ≤ N → ∀ e : Bool, ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      fourR2 N e (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
        (sqrt ((N : ℝ) ^ (1 / 2 - δ))) ≤
      C * N * ((1 + log N) * log N ^ 4 / ((N : ℝ) ^ alpha * log 2)) := by
  obtain ⟨C, hC, hb⟩ := fourR2_finite_bound
  refine ⟨C, hC, ?_⟩
  intro N hN e δ hδ hδhi
  have hg := omega3_source_sieve_geometry (by omega : 2 ≤ N) hδ hδhi
  apply hb N hN e _ _ hg.2.2.2.1
  intro q hq
  have hqD := (omega3SieveModuli_properties hq).2.2.2
  have hDN := hg.2.2.2.2.2.2.1
  omega

theorem fourR2_error_paid {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ e : Bool, ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      fourR2 N e (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
        (sqrt ((N : ℝ) ^ (1 / 2 - δ))) ≤ ε * N / log N ^ 2 := by
  obtain ⟨C, hC, hf⟩ := fourR2_source_bound
  obtain ⟨T1, hT1, hpay⟩ := ninth_power_log_error_budget 5
    (show 0 < 2 * C / log 2 by positivity) (by norm_num [alpha, truncatedSixthLowerAlpha] : 0 < alpha) hε
  have hlogTop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T2, hlogT⟩ := eventually_atTop.mp
    (hlogTop.eventually (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN e δ hδ hδhi
  have hN1 := (le_max_left T1 T2).trans hN
  have hlog1 := hlogT N ((le_max_right _ _).trans hN)
  calc
    _ ≤ C * N * ((1 + log N) * log N ^ 4 / ((N : ℝ) ^ alpha * log 2)) :=
      hf N (hT1.trans hN1) e δ hδ hδhi
    _ ≤ C * N * ((2 * log N) * log N ^ 4 / ((N : ℝ) ^ alpha * log 2)) := by
      gcongr
      linarith
    _ = (2 * C / log 2) * N * log N ^ 5 / (N : ℝ) ^ alpha := by ring
    _ ≤ _ := hpay N hN1

end Wu2008DoubleSieve.LastPrimeFour

end
