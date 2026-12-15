import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPoisson2DFreqCore

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Frequency Tail Truncation & Smooth Dyadic 81-Subpiece Shell Expansion (`ScsPoisson2DFreq`).
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped FourierTransform BigOperators ContDiff Topology
open Goldbach.Dyadic2k.HighModulus

/-! ### 3. Frequency Tail Truncation & Smooth Dyadic + 81-Subpiece Shell Expansion -/

private theorem scs_integral_finset_sum_C {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ ∧
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, heq2⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hrew]
    exact ⟨h1.add h2, by rw [integral_add h1 h2, heq2, Finset.sum_insert ha]⟩

/-- Single refined dyadic frequency shell `(K, L, sk, sl, ry, rz, rk, rl)`. -/
def scsShellSum (x : ℝ) {h : ℕ} (p : ScsSmoothBoxParams x h)
    (K L : ℝ) (sk sl : ℤ) (ry rz rk rl : Fin 3) : ℂ :=
  ∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j),
    ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ *
    ∑ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
      ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
      ∑ k ∈ Finset.Icc 1 ⌊2 * K⌋₊, ∑ l ∈ Finset.Icc 1 ⌊2 * L⌋₊,
        ((scsSubW rk ((k : ℝ) / (scsSubCenter rk * K)) *
          scsSubW rl ((l : ℝ) / (scsSubCenter rl * L)) : ℝ) : ℂ) *
        scsFhat2D (scsBoxSubF x p ry rz a q')
          (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) *
        if hq' : 0 < q' then
          have : NeZero q' := ⟨hq'.ne'⟩
          kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
            (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
        else 0

/-- Trivial bound `‖kloostermanSum q m n‖ ≤ q`. -/
theorem norm_kloostermanSum_le_self {q : ℕ} [NeZero q] (m n : ZMod q) :
    ‖kloostermanSum q m n‖ ≤ (q : ℝ) := by
  unfold kloostermanSum
  refine (norm_sum_le _ _).trans ?_
  calc (∑ u : (ZMod q)ˣ, ‖ZMod.stdAddChar (m * (u : ZMod q) + n * (↑u⁻¹ : ZMod q))‖)
      = ∑ _u : (ZMod q)ˣ, (1 : ℝ) := Finset.sum_congr rfl fun u _ => norm_stdAddChar _
    _ = ((Nat.totient q : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient]
    _ ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q

/-- Elementary telescoping bound `∑' k : ℤ, (1 + |k| / L)⁻¹ ^ 2 ≤ 2 * (1 + L)` for `L > 0`. -/
theorem tsum_inv_one_add_sq_le {L : ℝ} (hL : 0 < L) :
    Summable (fun k : ℤ => (1 + |(k : ℝ)| / L)⁻¹ ^ 2) ∧
    (∑' k : ℤ, (1 + |(k : ℝ)| / L)⁻¹ ^ 2) ≤ 2 * (1 + L) := by
  have hnat_part : ∀ N : ℕ, (∑ n ∈ Finset.range N, (1 + (n : ℝ) / L)⁻¹ ^ 2) ≤ 1 + L := fun N => by
    rcases N with _ | N
    · simp; linarith
    · rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_div, add_zero, inv_one, one_pow]
      have htele : ∀ n : ℕ, (1 + ((n + 1 : ℕ) : ℝ) / L)⁻¹ ^ 2 ≤
          L ^ 2 * (1 / (L + (n : ℝ)) - 1 / (L + ((n + 1 : ℕ) : ℝ))) := fun n => by
        have h1 : 0 < L + (n : ℝ) := by positivity
        have h2 : 0 < L + ((n + 1 : ℕ) : ℝ) := by positivity
        have hLHS : (1 + ((n + 1 : ℕ) : ℝ) / L)⁻¹ ^ 2 = L ^ 2 / (L + ((n + 1 : ℕ) : ℝ)) ^ 2 := by
          field_simp [hL.ne', h2.ne']
        have hRHS : L ^ 2 * (1 / (L + (n : ℝ)) - 1 / (L + ((n + 1 : ℕ) : ℝ))) =
            L ^ 2 / ((L + (n : ℝ)) * (L + ((n + 1 : ℕ) : ℝ))) := by
          push_cast; field_simp [h1.ne', h2.ne']; ring
        rw [hLHS, hRHS]
        refine div_le_div_of_nonneg_left (sq_nonneg L) (mul_pos h1 h2) ?_
        have hle : L + (n : ℝ) ≤ L + ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      have hsum_t : (∑ n ∈ Finset.range N, (1 + ((n + 1 : ℕ) : ℝ) / L)⁻¹ ^ 2) ≤ L := by
        calc _ ≤ ∑ n ∈ Finset.range N, L ^ 2 * (1 / (L + (n : ℝ)) - 1 / (L + ((n + 1 : ℕ) : ℝ))) :=
              Finset.sum_le_sum fun n _ => htele n
          _ = L ^ 2 * ∑ n ∈ Finset.range N, (1 / (L + (n : ℝ)) - 1 / (L + ((n + 1 : ℕ) : ℝ))) := by
              rw [← Finset.mul_sum]
          _ = L ^ 2 * (1 / (L + (0 : ℕ)) - 1 / (L + (N : ℕ))) := by
              congr 1
              induction N with
              | zero => simp
              | succ k ih => rw [Finset.sum_range_succ, ih]; ring
          _ ≤ L ^ 2 * (1 / L) := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg L)
              simp only [Nat.cast_zero, add_zero]
              linarith [show (0 : ℝ) ≤ 1 / (L + (N : ℕ)) by positivity]
          _ = L := by field_simp [hL.ne']
      linarith
  have hsum_nat : Summable (fun n : ℕ => (1 + (n : ℝ) / L)⁻¹ ^ 2) :=
    summable_of_sum_range_le (fun _ => by positivity) hnat_part
  have htsum_nat : (∑' n : ℕ, (1 + (n : ℝ) / L)⁻¹ ^ 2) ≤ 1 + L :=
    hsum_nat.tsum_le_of_sum_range_le hnat_part
  have heq_pos : (fun n : ℕ => (1 + |((n : ℤ) : ℝ)| / L)⁻¹ ^ 2) = fun n : ℕ => (1 + (n : ℝ) / L)⁻¹ ^ 2 := by
    funext n; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have heq_neg : (fun n : ℕ => (1 + |(((-(n : ℤ) : ℤ) : ℝ))| / L)⁻¹ ^ 2) = fun n : ℕ => (1 + (n : ℝ) / L)⁻¹ ^ 2 := by
    funext n; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨hs, hts⟩ := scs_summable_and_tsum_int_of_nat (f := fun k : ℤ => (1 + |(k : ℝ)| / L)⁻¹ ^ 2)
    (fun _ => by positivity) (by rwa [heq_pos]) (by rwa [heq_neg])
  refine ⟨hs, hts.trans ?_⟩
  rw [heq_pos, heq_neg]; linarith

set_option maxHeartbeats 1600000 in
/-- Linearity of `scsFhat2D` across the 9 sub-pieces `scsBoxSubF`. -/
theorem scsFhat2D_boxF_eq_sum_sub {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h) (a q' : ℕ) (ξ η : ℝ) :
    scsFhat2D (scsBoxF x p a q') ξ η =
      ∑ ry : Fin 3, ∑ rz : Fin 3, scsFhat2D (scsBoxSubF x p ry rz a q') ξ η := by
  have hA_pos : 0 < p.A := lt_of_lt_of_le zero_lt_one p.hA_ge
  have hB_pos : 0 < p.B := lt_of_lt_of_le hA_pos p.hAB
  have hC_pos : 0 < p.C := lt_of_lt_of_le hB_pos p.hBC
  have hsub_cont : ∀ ry rz : Fin 3, Continuous (fun yz : ℝ × ℝ => scsBoxSubF x p ry rz a q' yz.1 yz.2) := fun ry rz => by
    have h1 : Continuous (fun yz : ℝ × ℝ => scsSubW ry (yz.1 / (scsSubCenter ry * p.B))) :=
      (scsSubW_contDiff ry).continuous.comp (continuous_fst.div_const _)
    have h2 : Continuous (fun yz : ℝ × ℝ => scsSubW rz (yz.2 / (scsSubCenter rz * p.C))) :=
      (scsSubW_contDiff rz).continuous.comp (continuous_snd.div_const _)
    have h3 : Continuous (fun yz : ℝ × ℝ => scsCutP p.P ((a : ℝ) * yz.1 * yz.2 / p.Z₀)) :=
      (scsCutP_contDiff p.P).continuous.comp (((continuous_const.mul continuous_fst).mul continuous_snd).div_const _)
    have h4 : Continuous (fun yz : ℝ × ℝ =>
        if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * yz.1 * yz.2 / ((q' : ℝ) * Real.sqrt x)) else 1) := by
      cases p.isSum2
      · simpa using continuous_const
      · simpa [Function.comp_def] using scsDyadStep_contDiff.continuous.comp
          (((continuous_const.mul continuous_fst).mul continuous_snd).div_const _)
    exact Complex.continuous_ofReal.comp (((h1.mul h2).mul h3).mul h4)
  have hexp_cont : ∀ y : ℝ, Continuous (fun z : ℝ =>
      Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ))) := fun y =>
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_const.mul continuous_id))))
  have hsub_supp : ∀ (ry rz : Fin 3) (y z : ℝ),
      (y ∉ Set.Icc (p.B / 2) (2 * p.B) ∨ z ∉ Set.Icc (p.C / 2) (2 * p.C)) →
      scsBoxSubF x p ry rz a q' y z = 0 := fun ry rz y z h => by
    unfold scsBoxSubF
    rcases h with hy | hz
    · have h0 : scsSubW ry (y / (scsSubCenter ry * p.B)) = 0 := by
        apply scsSubW_zero_of_dyad_not_mem
        have hc : scsSubCenter ry * (y / (scsSubCenter ry * p.B)) = y / p.B := by
          field_simp [(scsSubCenter_pos ry).ne', hB_pos.ne']
        rw [hc]
        intro hmem; apply hy
        exact ⟨by linarith [(le_div_iff₀ hB_pos).mp hmem.1],
          by linarith [(div_le_iff₀ hB_pos).mp hmem.2]⟩
      rw [h0, zero_mul, zero_mul, zero_mul, Complex.ofReal_zero]
    · have h0 : scsSubW rz (z / (scsSubCenter rz * p.C)) = 0 := by
        apply scsSubW_zero_of_dyad_not_mem
        have hc : scsSubCenter rz * (z / (scsSubCenter rz * p.C)) = z / p.C := by
          field_simp [(scsSubCenter_pos rz).ne', hC_pos.ne']
        rw [hc]
        intro hmem; apply hz
        exact ⟨by linarith [(le_div_iff₀ hC_pos).mp hmem.1],
          by linarith [(div_le_iff₀ hC_pos).mp hmem.2]⟩
      rw [h0, mul_zero, zero_mul, zero_mul, Complex.ofReal_zero]
  have hint_z : ∀ (ry rz : Fin 3) (y : ℝ),
      Integrable (fun z : ℝ => scsBoxSubF x p ry rz a q' y z *
        Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ))) := fun ry rz y => by
    have hc : Continuous (fun z : ℝ => scsBoxSubF x p ry rz a q' y z *
        Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ))) :=
      ((hsub_cont ry rz).comp (continuous_const.prodMk continuous_id)).mul (hexp_cont y)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      fun z hz => by
        by_contra hnot; exact hz (by dsimp only; rw [hsub_supp ry rz y z (Or.inr hnot), zero_mul]))
  have hint_y : ∀ (ry rz : Fin 3),
      Integrable (fun y : ℝ => ∫ z : ℝ, scsBoxSubF x p ry rz a q' y z *
        Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ))) := fun ry rz => by
    have hcont_inner : Continuous (fun y : ℝ => ∫ z : ℝ, scsBoxSubF x p ry rz a q' y z *
        Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ))) := by
      have h_eq : (fun y : ℝ => ∫ z : ℝ, scsBoxSubF x p ry rz a q' y z *
          Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ))) =
          fun y : ℝ => ∫ z in Set.Icc (p.C / 2) (2 * p.C), scsBoxSubF x p ry rz a q' y z *
            Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ)) := by
        funext y; rw [← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ Set.Icc (p.C / 2) (2 * p.C)
        · rw [Set.indicator_of_mem hz]
        · dsimp only; rw [Set.indicator_of_notMem hz, hsub_supp ry rz y z (Or.inr hz), zero_mul]
      rw [h_eq]
      refine MeasureTheory.continuous_of_dominated (bound := fun _ : ℝ => (1 : ℝ)) ?_ ?_ ?_ ?_
      · intro y
        exact (((hsub_cont ry rz).comp (continuous_const.prodMk continuous_id)).mul (hexp_cont y)).aestronglyMeasurable
      · intro y; filter_upwards with z
        rw [norm_mul, show -2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ) =
          ((-2 * Real.pi * (ξ * y + η * z) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        unfold scsBoxSubF
        rw [Complex.norm_real, Real.norm_eq_abs]
        have h4n : 0 ≤ (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * y * z / ((q' : ℝ) * Real.sqrt x)) else 1) := by
          split_ifs; exact scsDyadStep_nonneg _; exact zero_le_one
        have h4l : (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * y * z / ((q' : ℝ) * Real.sqrt x)) else 1) ≤ 1 := by
          split_ifs; exact scsDyadStep_le_one _; exact le_rfl
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (scsSubW_nonneg _ _) (scsSubW_nonneg _ _)) (scsCutP_nonneg _ _)) h4n)]
        exact (mul_le_mul (mul_le_mul (mul_le_mul (scsSubW_le_one _ _) (scsSubW_le_one _ _) (scsSubW_nonneg _ _) zero_le_one)
          (scsCutP_le_one _ _) (scsCutP_nonneg _ _) (by positivity)) h4l h4n (by positivity)).trans_eq (by ring)
      · exact continuousOn_const.integrableOn_Icc
      · filter_upwards with z
        have h1c : Continuous (fun y : ℝ => scsBoxSubF x p ry rz a q' y z) := by
          unfold scsBoxSubF
          have h1 : Continuous (fun y : ℝ => scsSubW ry (y / (scsSubCenter ry * p.B))) :=
            (scsSubW_contDiff ry).continuous.comp (continuous_id.div_const _)
          have h3 : Continuous (fun y : ℝ => scsCutP p.P ((a : ℝ) * y * z / p.Z₀)) :=
            (scsCutP_contDiff p.P).continuous.comp (((continuous_const.mul continuous_id).mul continuous_const).div_const _)
          have h4 : Continuous (fun y : ℝ =>
              if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * y * z / ((q' : ℝ) * Real.sqrt x)) else 1) := by
            cases p.isSum2
            · simpa using continuous_const
            · simpa [Function.comp_def] using scsDyadStep_contDiff.continuous.comp
                (((continuous_const.mul continuous_id).mul continuous_const).div_const _)
          exact Complex.continuous_ofReal.comp (((h1.mul continuous_const).mul h3).mul h4)
        have h2c : Continuous (fun y : ℝ => Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_id).add continuous_const)))
        have hprod_cont : Continuous (fun y : ℝ => scsBoxSubF x p ry rz a q' y z *
            Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ))) := h1c.mul h2c
        exact hprod_cont
    exact hcont_inner.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      fun y hy => by
        by_contra hnot; apply hy; dsimp only
        rw [integral_congr_ae (Eventually.of_forall fun z => by rw [hsub_supp ry rz y z (Or.inl hnot), zero_mul]), integral_zero])
  unfold scsFhat2D
  have hpt : ∀ y : ℝ,
      (∫ z : ℝ, scsBoxF x p a q' y z * Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ))) =
      ∑ ry : Fin 3, ∑ rz : Fin 3,
        ∫ z : ℝ, scsBoxSubF x p ry rz a q' y z * Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ)) := fun y => by
    have hfun : (fun z : ℝ => scsBoxF x p a q' y z * Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ))) =
        fun z => ∑ ry : Fin 3, ∑ rz : Fin 3,
          scsBoxSubF x p ry rz a q' y z * Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ)) := by
      funext z; rw [← sum_scsBoxSubF_eq x p a q' y z, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ry _ => by rw [Finset.sum_mul]
    rw [hfun, (scs_integral_finset_sum_C _ fun ry _ => (scs_integral_finset_sum_C _ fun rz _ => hint_z ry rz y).1).2]
    refine Finset.sum_congr rfl fun ry _ => (scs_integral_finset_sum_C _ fun rz _ => hint_z ry rz y).2
  simp_rw [hpt]
  rw [(scs_integral_finset_sum_C _ fun ry _ => (scs_integral_finset_sum_C _ fun rz _ => hint_y ry rz).1).2]
  refine Finset.sum_congr rfl fun ry _ => (scs_integral_finset_sum_C _ fun rz _ => hint_y ry rz).2

private theorem scs_shell_alg (JK JL : ℕ) (wk : ℕ → Fin 3 → ℂ) (wl : ℕ → Fin 3 → ℂ)
    (Fh : Fin 3 → Fin 3 → ℂ) (Kl : ℂ) :
    ((∑ jk ∈ Finset.range (JK + 1), ∑ rk : Fin 3, wk jk rk) *
      (∑ jl ∈ Finset.range (JL + 1), ∑ rl : Fin 3, wl jl rl)) *
      (∑ ry : Fin 3, ∑ rz : Fin 3, Fh ry rz) * Kl =
    ∑ jk ∈ Finset.range (JK + 1), ∑ jl ∈ Finset.range (JL + 1),
      ∑ ry : Fin 3, ∑ rz : Fin 3, ∑ rk : Fin 3, ∑ rl : Fin 3,
        (wk jk rk * wl jl rl) * Fh ry rz * Kl := by
  calc ((∑ jk ∈ Finset.range (JK + 1), ∑ rk : Fin 3, wk jk rk) *
        (∑ jl ∈ Finset.range (JL + 1), ∑ rl : Fin 3, wl jl rl)) *
        (∑ ry : Fin 3, ∑ rz : Fin 3, Fh ry rz) * Kl
      = ∑ jk ∈ Finset.range (JK + 1), ∑ jl ∈ Finset.range (JL + 1),
          ((∑ rk : Fin 3, wk jk rk) * (∑ rl : Fin 3, wl jl rl)) *
          (∑ ry : Fin 3, ∑ rz : Fin 3, Fh ry rz) * Kl := by
        rw [Finset.sum_mul_sum]
        simp_rw [Finset.sum_mul]
    _ = ∑ jk ∈ Finset.range (JK + 1), ∑ jl ∈ Finset.range (JL + 1),
          ∑ ry : Fin 3, ∑ rz : Fin 3, ∑ rk : Fin 3, ∑ rl : Fin 3,
            (wk jk rk * wl jl rl) * Fh ry rz * Kl := by
        refine Finset.sum_congr rfl fun jk _ => Finset.sum_congr rfl fun jl _ => ?_
        calc ((∑ rk : Fin 3, wk jk rk) * (∑ rl : Fin 3, wl jl rl)) *
              (∑ ry : Fin 3, ∑ rz : Fin 3, Fh ry rz) * Kl
            = (∑ ry : Fin 3, ∑ rz : Fin 3,
                ((∑ rk : Fin 3, wk jk rk) * (∑ rl : Fin 3, wl jl rl)) * Fh ry rz * Kl) := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
          _ = ∑ ry : Fin 3, ∑ rz : Fin 3, ∑ rk : Fin 3, ∑ rl : Fin 3,
                (wk jk rk * wl jl rl) * Fh ry rz * Kl := by
              refine Finset.sum_congr rfl fun ry _ => Finset.sum_congr rfl fun rz _ => ?_
              rw [Finset.sum_mul_sum]
              simp_rw [Finset.sum_mul]

set_option maxHeartbeats 3200000 in
/-- **2D Poisson + Ramanujan + Tail Truncation + Smooth Dyadic 81-Subpiece Reduction**:
Reduces `|scsSmoothBoxErr h p|` to `C * x^(8/9 + 4 * δ)` plus a finite sum of `scsShellSum`s! -/
theorem scs_box_to_shells {δ δ₀ : ℝ} (hδ : 0 < δ) (hδ₀ : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 100) :
    ∃ C_sh : ℝ, 0 < C_sh ∧
      ∀ {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h), 2 ^ 18 ≤ x →
        let P_eff : ℝ := if p.A * p.B * p.C ≤ p.Z₀ / 16 then 1 else p.P
        let K_max : ℕ := ⌊p.Q₀ * (P_eff / p.B) * x ^ (4 * δ₀) / 16⌋₊
        let L_max : ℕ := ⌊p.Q₀ * (P_eff / p.C) * x ^ (4 * δ₀) / 16⌋₊
        |scsSmoothBoxErr h p| ≤ C_sh * x ^ ((8 : ℝ) / 9 + 4 * δ) +
          if 1 ≤ K_max ∧ 1 ≤ L_max then
            ∑ jk ∈ Finset.range (Nat.clog 2 K_max + 1),
              ∑ jl ∈ Finset.range (Nat.clog 2 L_max + 1),
                ∑ sk ∈ ({(1 : ℤ), -1} : Finset ℤ),
                  ∑ sl ∈ ({(1 : ℤ), -1} : Finset ℤ),
                    ∑ ry : Fin 3, ∑ rz : Fin 3, ∑ rk : Fin 3, ∑ rl : Fin 3,
                      ‖scsShellSum x p ((2 : ℝ) ^ jk) ((2 : ℝ) ^ jl) sk sl ry rz rk rl‖
          else 0 := by
  set m : ℕ := Nat.ceil (3 / δ₀) + 2
  have hm2 : 2 ≤ m := by omega
  obtain ⟨C_ram, hCram_pos, hram⟩ := scs_box_ramanujan_sum_le hδ
  obtain ⟨C4, hC4_ge1, hF4⟩ := scsBoxF_1d_bounds 4
  obtain ⟨C2m, hC2m_ge1, hF2m⟩ := scsBoxF_1d_bounds (2 * m)
  set C_tail : ℝ := 10 ^ 8 * (2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) * C2m ^ 2
  refine ⟨C_ram + C_tail + 1, by dsimp only [C_tail]; positivity, fun {x h} p hx => ?_⟩
  intro P_eff K_max L_max
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hA_pos : 0 < p.A := lt_of_lt_of_le zero_lt_one p.hA_ge
  have hB_ge1 : 1 ≤ p.B := p.hA_ge.trans p.hAB
  have hC_ge1 : 1 ≤ p.C := hB_ge1.trans p.hBC
  have hQ₀_pos : 0 < p.Q₀ := lt_of_lt_of_le zero_lt_one p.hQ₀_ge
  have hgj_ge1 : (1 : ℝ) ≤ ((p.g * p.j : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos p.hg_pos p.hj_pos
  have hP_ge1 : 1 ≤ p.P := Real.one_le_rpow hx1 (by norm_num)
  have hPeff_ge1 : 1 ≤ P_eff := by dsimp only [P_eff]; split_ifs <;> linarith
  have hPeff_le : P_eff ≤ p.P := by dsimp only [P_eff]; split_ifs <;> linarith
  have hABC_x : p.A * p.B * p.C ≤ 16 * x :=
    p.hABC_hi.trans (mul_le_mul_of_nonneg_left (div_le_self hx_pos.le hgj_ge1) (by norm_num))
  have hQ₀_x : p.Q₀ ≤ 8 * Real.sqrt x :=
    (le_mul_of_one_le_left hQ₀_pos.le (by exact_mod_cast p.hg_pos)).trans p.hQ₀_le
  have hWq_bd : ∀ t : ℝ, 0 ≤ p.Wq t ∧ p.Wq t ≤ 1 := fun t => by
    unfold ScsSmoothBoxParams.Wq
    exact ⟨mul_nonneg (scsDyadW0_nonneg _) (scsHypW_nonneg _),
      (mul_le_mul (scsDyadW0_le_one _) (scsHypW_le_one _) (scsHypW_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩
  -- Step 1: Rewrite `(scsSmoothBoxErr h p : ℂ)` via `scs_poisson2d_exact`!
  have hcast : |(scsSmoothBoxErr h p)| = ‖((scsSmoothBoxErr h p : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hcast]
  have hbox_eq : ((scsSmoothBoxErr h p : ℝ) : ℂ) =
      (∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j),
        ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) *
        ∑ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
          ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
          if hq' : 0 < q' then
            have : NeZero q' := ⟨hq'.ne'⟩
            ((q' : ℂ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ,
              if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
                scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
                  kloostermanSum q' (kl.1 : ZMod q')
                    (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
              else 0
          else 0) -
      (∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j),
        ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) *
        ∑ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
          ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
          if hq' : 0 < q' then
            have : NeZero q' := ⟨hq'.ne'⟩
            ((q' : ℂ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ,
              if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
                scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
                  (kloostermanSum q' (kl.1 : ZMod q') 0 * kloostermanSum q' (kl.2 : ZMod q') 0 /
                    (Nat.totient q' : ℂ))
              else 0
          else 0) := by
    rw [← Finset.sum_sub_distrib]
    unfold scsSmoothBoxErr scsSmoothBoxErrRaw
    push_cast
    refine Finset.sum_congr rfl fun q' hq' => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun a ha => ?_
    rw [← mul_sub]; congr 1
    obtain ⟨hq'I, hcop_h, hcop_j⟩ := Finset.mem_filter.mp hq'
    obtain ⟨haI, hcop_a⟩ := Finset.mem_filter.mp ha
    have hq'1 : 1 ≤ q' := (Finset.mem_Icc.mp hq'I).1
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp haI).1
    have ha_le : (a : ℝ) ≤ 2 * p.A :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp haI).2).trans (Nat.floor_le (by positivity))
    have : NeZero q' := ⟨by omega⟩
    rw [dite_eq_left (by omega : 0 < q'), dite_eq_left (by omega : 0 < q')]
    obtain ⟨hsm, hsupp, hb0, hby, hbz⟩ := hF4 p hx ha1 ha_le hq'1
    have hpois := scs_poisson2d_exact (q' := q') hcop_h hcop_j hcop_a
      (F := scsBoxF x p a q') hB_ge1 hC_ge1 (by positivity : 0 < C4 * P_eff / p.B)
      (by positivity : 0 < C4 * P_eff / p.C) zero_le_one
      (hsm.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp
      (fun z => (hsm.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top))
      (fun y => (hsm.comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top))
      hb0 (fun y z => by simpa only [one_mul] using hby y z)
      (fun y z => by simpa only [one_mul] using hbz y z)
    have hmatch_lhs : (∑ b ∈ Finset.Icc 1 ⌊2 * p.B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * p.C⌋₊,
        ((scsDyadW0 ((b : ℝ) / p.B) : ℂ) * (scsDyadW0 ((c : ℝ) / p.C) : ℂ) *
          (scsCutP p.P (((a * b * c : ℕ) : ℝ) / p.Z₀) : ℂ) *
          ((if p.isSum2 then scsDyadStep (2 * ((p.j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1 : ℝ) : ℂ) *
          ((if q' ∣ p.j * (a * b * c) + p.h₁ then (1 : ℂ) else 0) -
           (if (b * c).Coprime q' then ((Nat.totient q' : ℂ)⁻¹) else 0)))) =
        ∑ b ∈ Finset.Icc 1 ⌊2 * p.B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * p.C⌋₊,
          scsBoxF x p a q' (b : ℝ) (c : ℝ) *
            ((if q' ∣ p.j * (a * b * c) + p.h₁ then (1 : ℂ) else 0) -
             (if (b * c).Coprime q' then ((Nat.totient q' : ℂ)⁻¹) else 0)) := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      unfold scsBoxF; congr 1
      push_cast; ring_nf
    have hgoal_rew : (∑ x_1 ∈ Finset.Icc 1 ⌊2 * p.B⌋₊, ∑ x_2 ∈ Finset.Icc 1 ⌊2 * p.C⌋₊,
        ((scsDyadW0 ((x_1 : ℝ) / p.B) : ℝ) : ℂ) * ((scsDyadW0 ((x_2 : ℝ) / p.C) : ℝ) : ℂ) *
          ((scsCutP p.P ((a : ℝ) * (x_1 : ℝ) * (x_2 : ℝ) / p.Z₀) : ℝ) : ℂ) *
          (if p.isSum2 = true then ((scsDyadStep (2 * ((p.j : ℝ) * ((a : ℝ) * (x_1 : ℝ) * (x_2 : ℝ))) / ((q' : ℝ) * Real.sqrt x)) : ℝ) : ℂ) else 1) *
          ((if q' ∣ p.j * (a * x_1 * x_2) + p.h₁ then (1 : ℂ) else 0) -
           (if (x_1 * x_2).Coprime q' then (1 : ℂ) / ((Nat.totient q' : ℕ) : ℂ) else 0))) =
        ∑ b ∈ Finset.Icc 1 ⌊2 * p.B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * p.C⌋₊,
          scsBoxF x p a q' (b : ℝ) (c : ℝ) *
            ((if q' ∣ p.j * (a * b * c) + p.h₁ then (1 : ℂ) else 0) -
             (if (b * c).Coprime q' then ((Nat.totient q' : ℂ)⁻¹) else 0)) := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      unfold scsBoxF
      push_cast
      rw [show (2 : ℝ) * ((p.j : ℝ) * ((a : ℝ) * (b : ℝ) * (c : ℝ))) =
          2 * ((p.j : ℝ) * (a : ℝ)) * (b : ℝ) * (c : ℝ) by ring]
      split_ifs <;> push_cast <;> ring
    conv_lhs =>
      simp only [Complex.ofReal_sub, apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_one,
        Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_natCast]
    rw [hgoal_rew, hpois, ← mul_sub]
    congr 1
    -- Split `tsum` of difference into difference of `tsum`s!
    have hdec := fun (kl : ℤ × ℤ) => scsFhat2D_decay_of_1d (m := 2)
      (by linarith : 0 < p.B) (by linarith : 0 < p.C)
      (by positivity : 0 < C4 * P_eff / p.B) (by positivity : 0 < C4 * P_eff / p.C) zero_le_one
      hsm.continuous hsupp
      (fun z => (hsm.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top))
      (fun y => (hsm.comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top))
      hb0 (fun y z => by simpa only [one_mul] using hby y z)
      (fun y z => by simpa only [one_mul] using hbz y z)
      ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ))
    have hq'_posR : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
    have hsy := (tsum_inv_one_add_sq_le (L := (q' : ℝ) * (C4 * P_eff / p.B)) (by positivity)).1
    have hsz := (tsum_inv_one_add_sq_le (L := (q' : ℝ) * (C4 * P_eff / p.C)) (by positivity)).1
    have hsprod := scs_summable_prod_mul (fun _ => by positivity) (fun _ => by positivity) hsy hsz
    have hdiv_eq : ∀ (k : ℤ) (Λ : ℝ), |(k : ℝ) / (q' : ℝ)| / Λ = |(k : ℝ)| / ((q' : ℝ) * Λ) := fun k Λ => by
      rw [abs_div, abs_of_pos hq'_posR, div_div]
    have hs1 : Summable (fun kl : ℤ × ℤ =>
        if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
          scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
            kloostermanSum q' (kl.1 : ZMod q')
              (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
        else 0) := by
      refine Summable.of_norm_bounded (g := fun kl : ℤ × ℤ =>
        (2 * (2 : ℝ) ^ (2 * 2) * ((3 / 2 * p.B) * (3 / 2 * p.C) * 1) * (q' : ℝ)) *
          ((1 + |(kl.1 : ℝ)| / ((q' : ℝ) * (C4 * P_eff / p.B)))⁻¹ ^ 2 *
           (1 + |(kl.2 : ℝ)| / ((q' : ℝ) * (C4 * P_eff / p.C)))⁻¹ ^ 2)) (hsprod.mul_left _) fun kl => ?_
      split_ifs
      · rw [norm_mul]
        have h1 := hdec kl
        rw [hdiv_eq kl.1 _, hdiv_eq kl.2 _] at h1
        have h2 := norm_kloostermanSum_le_self (q := q') (kl.1 : ZMod q')
          (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
        calc _ ≤ (2 * (2 : ℝ) ^ (2 * 2) * ((3 / 2 * p.B) * (3 / 2 * p.C) * 1) *
              (1 + |(kl.1 : ℝ)| / ((q' : ℝ) * (C4 * P_eff / p.B)))⁻¹ ^ 2 *
              (1 + |(kl.2 : ℝ)| / ((q' : ℝ) * (C4 * P_eff / p.C)))⁻¹ ^ 2) * (q' : ℝ) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = _ := by ring
      · rw [norm_zero]; positivity
    have hs2 : Summable (fun kl : ℤ × ℤ =>
        if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
          scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
            (kloostermanSum q' (kl.1 : ZMod q') 0 * kloostermanSum q' (kl.2 : ZMod q') 0 /
              (Nat.totient q' : ℂ))
        else 0) := by
      have hphi_pos : (0 : ℝ) < (Nat.totient q' : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq'1
      refine Summable.of_norm_bounded (g := fun kl : ℤ × ℤ =>
        (2 * (2 : ℝ) ^ (2 * 2) * ((3 / 2 * p.B) * (3 / 2 * p.C) * 1) * ((q' : ℝ) ^ 2 / (Nat.totient q' : ℝ))) *
          ((1 + |(kl.1 : ℝ)| / ((q' : ℝ) * (C4 * P_eff / p.B)))⁻¹ ^ 2 *
           (1 + |(kl.2 : ℝ)| / ((q' : ℝ) * (C4 * P_eff / p.C)))⁻¹ ^ 2)) (hsprod.mul_left _) fun kl => ?_
      split_ifs
      · rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast]
        have h1 := hdec kl
        rw [hdiv_eq kl.1 _, hdiv_eq kl.2 _] at h1
        have h2a := norm_kloostermanSum_le_self (q := q') (kl.1 : ZMod q') 0
        have h2b := norm_kloostermanSum_le_self (q := q') (kl.2 : ZMod q') 0
        have h2 : ‖kloostermanSum q' (kl.1 : ZMod q') 0‖ * ‖kloostermanSum q' (kl.2 : ZMod q') 0‖ / (Nat.totient q' : ℝ) ≤
            (q' : ℝ) ^ 2 / (Nat.totient q' : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hphi_pos.le
          calc _ ≤ (q' : ℝ) * (q' : ℝ) := mul_le_mul h2a h2b (norm_nonneg _) (by positivity)
            _ = (q' : ℝ) ^ 2 := by ring
        calc _ ≤ (2 * (2 : ℝ) ^ (2 * 2) * ((3 / 2 * p.B) * (3 / 2 * p.C) * 1) *
              (1 + |(kl.1 : ℝ)| / ((q' : ℝ) * (C4 * P_eff / p.B)))⁻¹ ^ 2 *
              (1 + |(kl.2 : ℝ)| / ((q' : ℝ) * (C4 * P_eff / p.C)))⁻¹ ^ 2) * ((q' : ℝ) ^ 2 / (Nat.totient q' : ℝ)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = _ := by ring
      · rw [norm_zero]; positivity
    have hs1' : Summable (fun kl : ℤ × ℤ =>
        if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
          scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
            kloostermanSum q' (kl.1 : ZMod q')
              (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j : ZMod q') * (a : ZMod q'))⁻¹)))
        else 0) := by simpa only [Nat.cast_mul] using hs1
    rw [← hs1'.tsum_sub hs2]
    refine tsum_congr fun kl => ?_
    split_ifs <;> ring
  rw [hbox_eq]
  refine (norm_sub_le _ _).trans ?_
  have hram_bd := hram p hx
  -- Step 2: Split the Kloosterman `tsum` via smooth cutoff `χ_K (|k|) * χ_L (|l|)`!
  let χK : ℝ → ℝ := fun t =>
    if 1 ≤ K_max ∧ 1 ≤ L_max then ∑ jk ∈ Finset.range (Nat.clog 2 K_max + 1), scsDyadW0 (t / (2 : ℝ) ^ jk) else 0
  let χL : ℝ → ℝ := fun t =>
    if 1 ≤ K_max ∧ 1 ≤ L_max then ∑ jl ∈ Finset.range (Nat.clog 2 L_max + 1), scsDyadW0 (t / (2 : ℝ) ^ jl) else 0
  have hχ_bd : ∀ (k l : ℤ), 0 ≤ 1 - χK |(k : ℝ)| * χL |(l : ℝ)| ∧ 1 - χK |(k : ℝ)| * χL |(l : ℝ)| ≤ 1 := fun k l => by
    dsimp only [χK, χL]
    split_ifs with hKL
    · have hK0 : 0 ≤ ∑ jk ∈ Finset.range (Nat.clog 2 K_max + 1), scsDyadW0 (|(k : ℝ)| / (2 : ℝ) ^ jk) :=
        Finset.sum_nonneg fun _ _ => scsDyadW0_nonneg _
      have hK1 : (∑ jk ∈ Finset.range (Nat.clog 2 K_max + 1), scsDyadW0 (|(k : ℝ)| / (2 : ℝ) ^ jk)) ≤ 1 := by
        rw [sum_scsDyadW0_range]; linarith [scsDyadStep_le_one |(k : ℝ)|, scsDyadStep_nonneg (|(k : ℝ)| / (2 : ℝ) ^ (Nat.clog 2 K_max + 1))]
      have hL0 : 0 ≤ ∑ jl ∈ Finset.range (Nat.clog 2 L_max + 1), scsDyadW0 (|(l : ℝ)| / (2 : ℝ) ^ jl) :=
        Finset.sum_nonneg fun _ _ => scsDyadW0_nonneg _
      have hL1 : (∑ jl ∈ Finset.range (Nat.clog 2 L_max + 1), scsDyadW0 (|(l : ℝ)| / (2 : ℝ) ^ jl)) ≤ 1 := by
        rw [sum_scsDyadW0_range]; linarith [scsDyadStep_le_one |(l : ℝ)|, scsDyadStep_nonneg (|(l : ℝ)| / (2 : ℝ) ^ (Nat.clog 2 L_max + 1))]
      have hm0 : 0 ≤ (∑ jk ∈ Finset.range (Nat.clog 2 K_max + 1), scsDyadW0 (|(k : ℝ)| / (2 : ℝ) ^ jk)) *
          (∑ jl ∈ Finset.range (Nat.clog 2 L_max + 1), scsDyadW0 (|(l : ℝ)| / (2 : ℝ) ^ jl)) := mul_nonneg hK0 hL0
      have hm1 : (∑ jk ∈ Finset.range (Nat.clog 2 K_max + 1), scsDyadW0 (|(k : ℝ)| / (2 : ℝ) ^ jk)) *
          (∑ jl ∈ Finset.range (Nat.clog 2 L_max + 1), scsDyadW0 (|(l : ℝ)| / (2 : ℝ) ^ jl)) ≤ 1 :=
        (mul_le_mul hK1 hL1 hL0 zero_le_one).trans_eq (one_mul 1)
      exact ⟨by linarith, by linarith⟩
    · simp
  have hχ_one : ∀ (k l : ℤ), k ≠ 0 → l ≠ 0 → k.natAbs ≤ K_max → l.natAbs ≤ L_max →
      1 - χK |(k : ℝ)| * χL |(l : ℝ)| = 0 := fun k l hk0 hl0 hkM hlM => by
    have hk1 : 1 ≤ k.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk0)
    have hl1 : 1 ≤ l.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hl0)
    have hKL : 1 ≤ K_max ∧ 1 ≤ L_max := ⟨hk1.trans hkM, hl1.trans hlM⟩
    dsimp only [χK, χL]
    rw [ite_eq_left hKL, ite_eq_left hKL]
    have habsk : |(k : ℝ)| = (k.natAbs : ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
    have habsl : |(l : ℝ)| = (l.natAbs : ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
    have h1 : (∑ jk ∈ Finset.range (Nat.clog 2 K_max + 1), scsDyadW0 (|(k : ℝ)| / (2 : ℝ) ^ jk)) = 1 := by
      rw [habsk]
      refine sum_scsDyadW0_eq_one (by exact_mod_cast hk1) ?_
      exact_mod_cast hkM.trans (Nat.le_pow_clog (by norm_num : 1 < 2) K_max)
    have h2 : (∑ jl ∈ Finset.range (Nat.clog 2 L_max + 1), scsDyadW0 (|(l : ℝ)| / (2 : ℝ) ^ jl)) = 1 := by
      rw [habsl]
      refine sum_scsDyadW0_eq_one (by exact_mod_cast hl1) ?_
      exact_mod_cast hlM.trans (Nat.le_pow_clog (by norm_num : 1 < 2) L_max)
    rw [h1, h2, mul_one, sub_self]
  -- Define the tail sum and main sum for each `(q', a)`:
  let S_kl : ℂ :=
    ∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j),
      ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) *
      ∑ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
        ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
        if hq' : 0 < q' then
          have : NeZero q' := ⟨hq'.ne'⟩
          ((q' : ℂ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ,
            if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
              scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
                kloostermanSum q' (kl.1 : ZMod q')
                  (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
            else 0
        else 0
  let S_main : ℂ :=
    ∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j),
      ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) *
      ∑ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
        ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
        if hq' : 0 < q' then
          have : NeZero q' := ⟨hq'.ne'⟩
          ((q' : ℂ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ,
            if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
              ((χK |(kl.1 : ℝ)| * χL |(kl.2 : ℝ)| : ℝ) : ℂ) *
              scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
                kloostermanSum q' (kl.1 : ZMod q')
                  (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
            else 0
        else 0
  let S_tail : ℂ :=
    ∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j),
      ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) *
      ∑ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
        ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
        if hq' : 0 < q' then
          have : NeZero q' := ⟨hq'.ne'⟩
          ((q' : ℂ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ,
            if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
              ((1 - χK |(kl.1 : ℝ)| * χL |(kl.2 : ℝ)| : ℝ) : ℂ) *
              scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
                kloostermanSum q' (kl.1 : ZMod q')
                  (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
            else 0
        else 0
  have hS_split : S_kl = S_main + S_tail := by
    dsimp only [S_kl, S_main, S_tail]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q' hq' => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun a ha => ?_
    rw [← mul_add]; congr 1
    have hq'1 : 1 ≤ q' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have ha_le : (a : ℝ) ≤ 2 * p.A :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2).trans (Nat.floor_le (by positivity))
    have : NeZero q' := ⟨by omega⟩
    rw [dite_eq_left (by omega : 0 < q'), dite_eq_left (by omega : 0 < q'), dite_eq_left (by omega : 0 < q')]
    rw [← mul_add]; congr 1
    obtain ⟨hsm, hsupp, hb0, hby, hbz⟩ := hF4 p hx ha1 ha_le hq'1
    have hq'_posR : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
    have hsy := (tsum_inv_one_add_sq_le (L := (q' : ℝ) * (C4 * P_eff / p.B)) (by positivity)).1
    have hsz := (tsum_inv_one_add_sq_le (L := (q' : ℝ) * (C4 * P_eff / p.C)) (by positivity)).1
    have hsprod := scs_summable_prod_mul (fun _ => by positivity) (fun _ => by positivity) hsy hsz
    have hmk_sum : ∀ w : ℤ × ℤ → ℝ, (∀ kl, |w kl| ≤ 1) →
        Summable (fun kl : ℤ × ℤ =>
          if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
            ((w kl : ℝ) : ℂ) *
            scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
              kloostermanSum q' (kl.1 : ZMod q')
                (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
          else 0) := fun w hw => by
      refine Summable.of_norm_bounded (g := fun kl : ℤ × ℤ =>
        (2 * (2 : ℝ) ^ (2 * 2) * ((3 / 2 * p.B) * (3 / 2 * p.C) * 1) * (q' : ℝ)) *
          ((1 + |(kl.1 : ℝ)| / ((q' : ℝ) * (C4 * P_eff / p.B)))⁻¹ ^ 2 *
           (1 + |(kl.2 : ℝ)| / ((q' : ℝ) * (C4 * P_eff / p.C)))⁻¹ ^ 2)) (hsprod.mul_left _) fun kl => ?_
      split_ifs
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 := scsFhat2D_decay_of_1d (m := 2)
          (by linarith : 0 < p.B) (by linarith : 0 < p.C)
          (by positivity : 0 < C4 * P_eff / p.B) (by positivity : 0 < C4 * P_eff / p.C) zero_le_one
          hsm.continuous hsupp
          (fun z => (hsm.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top))
          (fun y => (hsm.comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top))
          hb0 (fun y z => by simpa only [one_mul] using hby y z)
          (fun y z => by simpa only [one_mul] using hbz y z)
          ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ))
        have hdiv : ∀ (k : ℤ) (Λ : ℝ), |(k : ℝ) / (q' : ℝ)| / Λ = |(k : ℝ)| / ((q' : ℝ) * Λ) := fun k Λ => by
          rw [abs_div, abs_of_pos hq'_posR, div_div]
        rw [hdiv kl.1 _, hdiv kl.2 _] at h1
        have h2 := norm_kloostermanSum_le_self (q := q') (kl.1 : ZMod q')
          (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
        calc |w kl| * ‖scsFhat2D _ _ _‖ * ‖kloostermanSum _ _ _‖
            ≤ 1 * ‖scsFhat2D _ _ _‖ * (q' : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hw kl) (norm_nonneg _)) h2 (norm_nonneg _) (by positivity)
          _ ≤ (2 * (2 : ℝ) ^ (2 * 2) * ((3 / 2 * p.B) * (3 / 2 * p.C) * 1) *
                (1 + |(kl.1 : ℝ)| / ((q' : ℝ) * (C4 * P_eff / p.B)))⁻¹ ^ 2 *
                (1 + |(kl.2 : ℝ)| / ((q' : ℝ) * (C4 * P_eff / p.C)))⁻¹ ^ 2) * (q' : ℝ) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = _ := by ring
      · rw [norm_zero]; positivity
    have hsm1 := hmk_sum (fun kl => χK |(kl.1 : ℝ)| * χL |(kl.2 : ℝ)|) fun kl => by
      have h := hχ_bd kl.1 kl.2; rw [abs_le]; constructor <;> linarith
    have hsm2 := hmk_sum (fun kl => 1 - χK |(kl.1 : ℝ)| * χL |(kl.2 : ℝ)|) fun kl => by
      have h := hχ_bd kl.1 kl.2; rw [abs_le]; constructor <;> linarith
    rw [← hsm1.tsum_add hsm2]
    refine tsum_congr fun kl => ?_
    split_ifs <;> push_cast <;> ring
  -- Step 3: Bound `‖S_tail‖ ≤ C_tail * x ^ (8 / 9)` via `scsFhat2D_decay_of_1d (m := m)`!
  have hS_tail_le : ‖S_tail‖ ≤ C_tail * x ^ ((8 : ℝ) / 9) := by
    dsimp only [S_tail]
    have hsingle_tail : ∀ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j),
        ∀ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
          ‖if hq' : 0 < q' then
              have : NeZero q' := ⟨hq'.ne'⟩
              ((q' : ℂ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ,
                if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
                  ((1 - χK |(kl.1 : ℝ)| * χL |(kl.2 : ℝ)| : ℝ) : ℂ) *
                  scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
                    kloostermanSum q' (kl.1 : ZMod q')
                      (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
                else 0
            else 0‖ ≤
          (1 / (q' : ℝ)) * (36 * (2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) *
            p.B * p.C * (1 + (q' : ℝ) * (C2m * P_eff / p.B)) * (1 + (q' : ℝ) * (C2m * P_eff / p.C)) *
            x ^ (-(12 : ℝ))) := fun q' hq' a ha => by
      have hq'1 : 1 ≤ q' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1
      have hq'_le : (q' : ℝ) ≤ 2 * p.Q₀ :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).2).trans (Nat.floor_le (by positivity))
      have hq'_posR : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have ha_le : (a : ℝ) ≤ 2 * p.A :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2).trans (Nat.floor_le (by positivity))
      have : NeZero q' := ⟨by omega⟩
      rw [dite_eq_left (by omega : 0 < q')]; dsimp only
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      obtain ⟨hsm, hsupp, hb0, hby, hbz⟩ := hF2m p hx ha1 ha_le hq'1
      set Λy : ℝ := C2m * P_eff / p.B
      set Λz : ℝ := C2m * P_eff / p.C
      have hΛy_pos : 0 < Λy := by dsimp only [Λy]; positivity
      have hΛz_pos : 0 < Λz := by dsimp only [Λz]; positivity
      obtain ⟨hsy, hty⟩ := tsum_inv_one_add_sq_le (L := (q' : ℝ) * Λy) (by positivity)
      obtain ⟨hsz, htz⟩ := tsum_inv_one_add_sq_le (L := (q' : ℝ) * Λz) (by positivity)
      have hsprod := scs_summable_prod_mul (fun _ => by positivity) (fun _ => by positivity) hsy hsz
      have h4m : (12 : ℝ) ≤ 4 * ((m - 2 : ℕ) : ℝ) * δ₀ := by
        have hceil : 3 / δ₀ ≤ ((Nat.ceil (3 / δ₀) : ℕ) : ℝ) := Nat.le_ceil _
        have hm_sub : m - 2 = Nat.ceil (3 / δ₀) := by dsimp only [m]; omega
        rw [hm_sub]
        have h1 := mul_le_mul_of_nonneg_right hceil (show 0 ≤ 4 * δ₀ by positivity)
        have h2 : (3 / δ₀) * (4 * δ₀) = 12 := by field_simp [hδ₀.ne']; ring
        linarith [show ((Nat.ceil (3 / δ₀) : ℕ) : ℝ) * (4 * δ₀) = 4 * ((Nat.ceil (3 / δ₀) : ℕ) : ℝ) * δ₀ by ring]
      have hx_pow_le : (x ^ (-(4 * δ₀))) ^ (m - 2) ≤ x ^ (-(12 : ℝ)) := by
        rw [← Real.rpow_natCast (x ^ (-(4 * δ₀))) (m - 2), ← Real.rpow_mul hx_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have hterm_le : ∀ kl : ℤ × ℤ,
          ‖if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
              ((1 - χK |(kl.1 : ℝ)| * χL |(kl.2 : ℝ)| : ℝ) : ℂ) *
              scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
                kloostermanSum q' (kl.1 : ZMod q')
                  (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
            else 0‖ ≤
          (9 * (2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) * p.B * p.C * (q' : ℝ) * x ^ (-(12 : ℝ))) *
            ((1 + |(kl.1 : ℝ)| / ((q' : ℝ) * Λy))⁻¹ ^ 2 * (1 + |(kl.2 : ℝ)| / ((q' : ℝ) * Λz))⁻¹ ^ 2) := fun kl => by
        split_ifs with hnz
        · by_cases hin : kl.1.natAbs ≤ K_max ∧ kl.2.natAbs ≤ L_max
          · rw [hχ_one kl.1 kl.2 hnz.1 hnz.2 hin.1 hin.2, Complex.ofReal_zero, zero_mul, zero_mul, norm_zero]
            positivity
          · have hout : K_max < kl.1.natAbs ∨ L_max < kl.2.natAbs := by omega
            have hdec := scsFhat2D_decay_of_1d (m := m) (by linarith : 0 < p.B) (by linarith : 0 < p.C)
              hΛy_pos hΛz_pos zero_le_one hsm.continuous hsupp
              (fun z => (hsm.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top))
              (fun y => (hsm.comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top))
              hb0 (fun y z => by simpa only [one_mul] using hby y z)
              (fun y z => by simpa only [one_mul] using hbz y z)
              ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ))
            have hdiv : ∀ (k : ℤ) (Λ : ℝ), |(k : ℝ) / (q' : ℝ)| / Λ = |(k : ℝ)| / ((q' : ℝ) * Λ) := fun k Λ => by
              rw [abs_div, abs_of_pos hq'_posR, div_div]
            rw [hdiv kl.1 Λy, hdiv kl.2 Λz] at hdec
            have hpow_split : ∀ t : ℝ, 0 ≤ t → (1 + t)⁻¹ ^ m = (1 + t)⁻¹ ^ (m - 2) * (1 + t)⁻¹ ^ 2 := fun t _ => by
              rw [← pow_add, Nat.sub_add_cancel hm2]
            have hinv_le1 : ∀ t : ℝ, 0 ≤ t → (1 + t)⁻¹ ^ (m - 2) ≤ 1 := fun t ht =>
              pow_le_one₀ (by positivity) ((inv_le_one₀ (by linarith)).mpr (by linarith))
            have hextra : (1 + |(kl.1 : ℝ)| / ((q' : ℝ) * Λy))⁻¹ ^ (m - 2) *
                (1 + |(kl.2 : ℝ)| / ((q' : ℝ) * Λz))⁻¹ ^ (m - 2) ≤ (32 * C2m) ^ (m - 2) * x ^ (-(12 : ℝ)) := by
              rcases hout with hk_gt | hl_gt
              · have hk_big : p.Q₀ * (P_eff / p.B) * x ^ (4 * δ₀) / 16 < |(kl.1 : ℝ)| := by
                  have h1 : p.Q₀ * (P_eff / p.B) * x ^ (4 * δ₀) / 16 < ((K_max + 1 : ℕ) : ℝ) := by
                    dsimp only [K_max]; push_cast; exact Nat.lt_floor_add_one _
                  have h2 : ((K_max + 1 : ℕ) : ℝ) ≤ (kl.1.natAbs : ℝ) := by exact_mod_cast hk_gt
                  have h3 : (kl.1.natAbs : ℝ) = |(kl.1 : ℝ)| := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
                  linarith
                have hrat : x ^ (4 * δ₀) / (32 * C2m) ≤ |(kl.1 : ℝ)| / ((q' : ℝ) * Λy) := by
                  have h1 : (q' : ℝ) * Λy ≤ 2 * p.Q₀ * (C2m * P_eff / p.B) :=
                    mul_le_mul_of_nonneg_right hq'_le hΛy_pos.le
                  calc x ^ (4 * δ₀) / (32 * C2m)
                      = (p.Q₀ * (P_eff / p.B) * x ^ (4 * δ₀) / 16) / (2 * p.Q₀ * (C2m * P_eff / p.B)) := by
                        field_simp [hQ₀_pos.ne', (by linarith : P_eff ≠ 0), (by linarith : p.B ≠ 0), (by linarith : C2m ≠ 0)]; ring
                    _ ≤ |(kl.1 : ℝ)| / ((q' : ℝ) * Λy) :=
                        div_le_div₀ (by positivity) hk_big.le (by positivity) h1
                have hinv1 : (1 + |(kl.1 : ℝ)| / ((q' : ℝ) * Λy))⁻¹ ≤ (32 * C2m) * x ^ (-(4 * δ₀)) := by
                  have hpos : 0 < x ^ (4 * δ₀) / (32 * C2m) := by positivity
                  calc (1 + |(kl.1 : ℝ)| / ((q' : ℝ) * Λy))⁻¹
                      ≤ (x ^ (4 * δ₀) / (32 * C2m))⁻¹ := inv_anti₀ hpos (by linarith)
                    _ = (32 * C2m) * x ^ (-(4 * δ₀)) := by rw [inv_div, Real.rpow_neg hx_pos.le]; ring
                calc _ ≤ ((32 * C2m) * x ^ (-(4 * δ₀))) ^ (m - 2) * 1 :=
                      mul_le_mul (pow_le_pow_left₀ (by positivity) hinv1 _) (hinv_le1 _ (by positivity)) (by positivity) (by positivity)
                  _ = (32 * C2m) ^ (m - 2) * (x ^ (-(4 * δ₀))) ^ (m - 2) := by rw [mul_one, mul_pow]
                  _ ≤ (32 * C2m) ^ (m - 2) * x ^ (-(12 : ℝ)) := mul_le_mul_of_nonneg_left hx_pow_le (by positivity)
              · have hl_big : p.Q₀ * (P_eff / p.C) * x ^ (4 * δ₀) / 16 < |(kl.2 : ℝ)| := by
                  have h1 : p.Q₀ * (P_eff / p.C) * x ^ (4 * δ₀) / 16 < ((L_max + 1 : ℕ) : ℝ) := by
                    dsimp only [L_max]; push_cast; exact Nat.lt_floor_add_one _
                  have h2 : ((L_max + 1 : ℕ) : ℝ) ≤ (kl.2.natAbs : ℝ) := by exact_mod_cast hl_gt
                  have h3 : (kl.2.natAbs : ℝ) = |(kl.2 : ℝ)| := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
                  linarith
                have hrat : x ^ (4 * δ₀) / (32 * C2m) ≤ |(kl.2 : ℝ)| / ((q' : ℝ) * Λz) := by
                  have h1 : (q' : ℝ) * Λz ≤ 2 * p.Q₀ * (C2m * P_eff / p.C) :=
                    mul_le_mul_of_nonneg_right hq'_le hΛz_pos.le
                  calc x ^ (4 * δ₀) / (32 * C2m)
                      = (p.Q₀ * (P_eff / p.C) * x ^ (4 * δ₀) / 16) / (2 * p.Q₀ * (C2m * P_eff / p.C)) := by
                        field_simp [hQ₀_pos.ne', (by linarith : P_eff ≠ 0), (by linarith : p.C ≠ 0), (by linarith : C2m ≠ 0)]; ring
                    _ ≤ |(kl.2 : ℝ)| / ((q' : ℝ) * Λz) :=
                        div_le_div₀ (by positivity) hl_big.le (by positivity) h1
                have hinv2 : (1 + |(kl.2 : ℝ)| / ((q' : ℝ) * Λz))⁻¹ ≤ (32 * C2m) * x ^ (-(4 * δ₀)) := by
                  have hpos : 0 < x ^ (4 * δ₀) / (32 * C2m) := by positivity
                  calc (1 + |(kl.2 : ℝ)| / ((q' : ℝ) * Λz))⁻¹
                      ≤ (x ^ (4 * δ₀) / (32 * C2m))⁻¹ := inv_anti₀ hpos (by linarith)
                    _ = (32 * C2m) * x ^ (-(4 * δ₀)) := by rw [inv_div, Real.rpow_neg hx_pos.le]; ring
                calc _ ≤ 1 * ((32 * C2m) * x ^ (-(4 * δ₀))) ^ (m - 2) :=
                      mul_le_mul (hinv_le1 _ (by positivity)) (pow_le_pow_left₀ (by positivity) hinv2 _) (by positivity) zero_le_one
                  _ = (32 * C2m) ^ (m - 2) * (x ^ (-(4 * δ₀))) ^ (m - 2) := by rw [one_mul, mul_pow]
                  _ ≤ (32 * C2m) ^ (m - 2) * x ^ (-(12 : ℝ)) := mul_le_mul_of_nonneg_left hx_pow_le (by positivity)
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ_bd kl.1 kl.2).1]
            have hkl_bd := norm_kloostermanSum_le_self (q := q') (kl.1 : ZMod q')
              (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
            rw [hpow_split _ (by positivity), hpow_split _ (by positivity)] at hdec
            calc (1 - χK |(kl.1 : ℝ)| * χL |(kl.2 : ℝ)|) * ‖scsFhat2D _ _ _‖ * ‖kloostermanSum _ _ _‖
                ≤ 1 * ‖scsFhat2D _ _ _‖ * (q' : ℝ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (hχ_bd kl.1 kl.2).2 (norm_nonneg _)) hkl_bd (norm_nonneg _) (by positivity)
              _ ≤ (2 * (2 : ℝ) ^ (2 * m) * ((3 / 2 * p.B) * (3 / 2 * p.C) * 1) *
                    ((1 + |(kl.1 : ℝ)| / ((q' : ℝ) * Λy))⁻¹ ^ (m - 2) * (1 + |(kl.1 : ℝ)| / ((q' : ℝ) * Λy))⁻¹ ^ 2) *
                    ((1 + |(kl.2 : ℝ)| / ((q' : ℝ) * Λz))⁻¹ ^ (m - 2) * (1 + |(kl.2 : ℝ)| / ((q' : ℝ) * Λz))⁻¹ ^ 2)) * (q' : ℝ) := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_right hdec (by positivity)
              _ = ((9 / 2) * (2 : ℝ) ^ (2 * m) * p.B * p.C * (q' : ℝ)) *
                    ((1 + |(kl.1 : ℝ)| / ((q' : ℝ) * Λy))⁻¹ ^ (m - 2) * (1 + |(kl.2 : ℝ)| / ((q' : ℝ) * Λz))⁻¹ ^ (m - 2)) *
                    ((1 + |(kl.1 : ℝ)| / ((q' : ℝ) * Λy))⁻¹ ^ 2 * (1 + |(kl.2 : ℝ)| / ((q' : ℝ) * Λz))⁻¹ ^ 2) := by ring
              _ ≤ ((9 / 2) * (2 : ℝ) ^ (2 * m) * p.B * p.C * (q' : ℝ)) * ((32 * C2m) ^ (m - 2) * x ^ (-(12 : ℝ))) *
                    ((1 + |(kl.1 : ℝ)| / ((q' : ℝ) * Λy))⁻¹ ^ 2 * (1 + |(kl.2 : ℝ)| / ((q' : ℝ) * Λz))⁻¹ ^ 2) := by gcongr
              _ ≤ _ := by
                  have hnn : 0 ≤ (2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) * p.B * p.C * (q' : ℝ) * x ^ (-(12 : ℝ)) *
                      ((1 + |(kl.1 : ℝ)| / ((q' : ℝ) * Λy))⁻¹ ^ 2 * (1 + |(kl.2 : ℝ)| / ((q' : ℝ) * Λz))⁻¹ ^ 2) := by positivity
                  linarith [show ((9 / 2) * (2 : ℝ) ^ (2 * m) * p.B * p.C * (q' : ℝ)) * ((32 * C2m) ^ (m - 2) * x ^ (-(12 : ℝ))) *
                      ((1 + |(kl.1 : ℝ)| / ((q' : ℝ) * Λy))⁻¹ ^ 2 * (1 + |(kl.2 : ℝ)| / ((q' : ℝ) * Λz))⁻¹ ^ 2) =
                      (9 / 2) * ((2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) * p.B * p.C * (q' : ℝ) * x ^ (-(12 : ℝ)) *
                      ((1 + |(kl.1 : ℝ)| / ((q' : ℝ) * Λy))⁻¹ ^ 2 * (1 + |(kl.2 : ℝ)| / ((q' : ℝ) * Λz))⁻¹ ^ 2)) by ring,
                    show (9 * (2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) * p.B * p.C * (q' : ℝ) * x ^ (-(12 : ℝ))) *
                      ((1 + |(kl.1 : ℝ)| / ((q' : ℝ) * Λy))⁻¹ ^ 2 * (1 + |(kl.2 : ℝ)| / ((q' : ℝ) * Λz))⁻¹ ^ 2) =
                      9 * ((2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) * p.B * p.C * (q' : ℝ) * x ^ (-(12 : ℝ)) *
                      ((1 + |(kl.1 : ℝ)| / ((q' : ℝ) * Λy))⁻¹ ^ 2 * (1 + |(kl.2 : ℝ)| / ((q' : ℝ) * Λz))⁻¹ ^ 2)) by ring]
        · rw [norm_zero]; positivity
      have htsum_bd : ‖∑' kl : ℤ × ℤ,
          if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
            ((1 - χK |(kl.1 : ℝ)| * χL |(kl.2 : ℝ)| : ℝ) : ℂ) *
            scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
              kloostermanSum q' (kl.1 : ZMod q')
                (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
          else 0‖ ≤
          (36 * (2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) * p.B * p.C * (q' : ℝ) *
            (1 + (q' : ℝ) * Λy) * (1 + (q' : ℝ) * Λz) * x ^ (-(12 : ℝ))) := by
        have hmaj := hsprod.mul_left (9 * (2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) * p.B * p.C * (q' : ℝ) * x ^ (-(12 : ℝ)))
        refine (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hmaj hterm_le).norm).trans ?_
        refine ((Summable.of_norm_bounded hmaj hterm_le).norm.tsum_le_tsum (fun kl => hterm_le kl) hmaj).trans ?_
        have hprod_row : ∀ k : ℤ, Summable (fun l : ℤ =>
            (1 + |(k : ℝ)| / ((q' : ℝ) * Λy))⁻¹ ^ 2 * (1 + |(l : ℝ)| / ((q' : ℝ) * Λz))⁻¹ ^ 2) :=
          fun k => hsz.mul_left _
        rw [tsum_mul_left, hsprod.tsum_prod' hprod_row]
        simp_rw [tsum_mul_left, tsum_mul_right]
        have hmul_ts : (∑' k : ℤ, (1 + |(k : ℝ)| / ((q' : ℝ) * Λy))⁻¹ ^ 2) *
            (∑' l : ℤ, (1 + |(l : ℝ)| / ((q' : ℝ) * Λz))⁻¹ ^ 2) ≤ (2 * (1 + (q' : ℝ) * Λy)) * (2 * (1 + (q' : ℝ) * Λz)) :=
          mul_le_mul hty htz (tsum_nonneg fun _ => by positivity) (by positivity)
        calc _ ≤ (9 * (2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) * p.B * p.C * (q' : ℝ) * x ^ (-(12 : ℝ))) *
              ((2 * (1 + (q' : ℝ) * Λy)) * (2 * (1 + (q' : ℝ) * Λz))) :=
            mul_le_mul_of_nonneg_left hmul_ts (by positivity)
          _ = _ := by ring
      calc ((q' : ℝ) ^ 2)⁻¹ * ‖∑' kl : ℤ × ℤ,
          if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
            ((1 - χK |(kl.1 : ℝ)| * χL |(kl.2 : ℝ)| : ℝ) : ℂ) *
            scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
              kloostermanSum q' (kl.1 : ZMod q')
                (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
          else 0‖
          ≤ ((q' : ℝ) ^ 2)⁻¹ * (36 * (2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) * p.B * p.C * (q' : ℝ) *
              (1 + (q' : ℝ) * Λy) * (1 + (q' : ℝ) * Λz) * x ^ (-(12 : ℝ))) :=
            mul_le_mul_of_nonneg_left htsum_bd (by positivity)
        _ = _ := by field_simp [hq'_posR.ne']
    -- Sum `hsingle_tail` over `q' ≤ 2 Q₀` and `a ≤ 2 A` crudely (`≤ C_tail * x^(-8) ≤ C_tail * x^(8/9)`)!
    have hq_fac : ∀ q' : ℕ, (q' : ℝ) ≤ 2 * p.Q₀ →
        (1 + (q' : ℝ) * (C2m * P_eff / p.B)) * (1 + (q' : ℝ) * (C2m * P_eff / p.C)) ≤
          256 * C2m ^ 2 * x ^ (2 : ℕ) := fun q' hq'_le => by
      have h1 : (q' : ℝ) * (C2m * P_eff / p.B) ≤ 16 * C2m * x := by
        have hP_sq : p.P ≤ Real.sqrt x := by
          rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        calc (q' : ℝ) * (C2m * P_eff / p.B) ≤ (2 * (8 * Real.sqrt x)) * (C2m * Real.sqrt x / 1) := by
              gcongr; linarith; exact hPeff_le.trans hP_sq
          _ = 16 * C2m * (Real.sqrt x * Real.sqrt x) := by ring
          _ = 16 * C2m * x := by rw [Real.mul_self_sqrt hx_pos.le]
      have h2 : (q' : ℝ) * (C2m * P_eff / p.C) ≤ 16 * C2m * x := by
        have hP_sq : p.P ≤ Real.sqrt x := by
          rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        calc (q' : ℝ) * (C2m * P_eff / p.C) ≤ (2 * (8 * Real.sqrt x)) * (C2m * Real.sqrt x / 1) := by
              gcongr; linarith; exact hPeff_le.trans hP_sq
          _ = 16 * C2m * (Real.sqrt x * Real.sqrt x) := by ring
          _ = 16 * C2m * x := by rw [Real.mul_self_sqrt hx_pos.le]
      have h3 : 1 + (q' : ℝ) * (C2m * P_eff / p.B) ≤ 16 * C2m * x + 16 * C2m * x := by
        have : (1 : ℝ) ≤ 16 * C2m * x := by nlinarith only [hC2m_ge1, hx1]
        linarith
      have h4 : 1 + (q' : ℝ) * (C2m * P_eff / p.C) ≤ 16 * C2m * x + 16 * C2m * x := by
        have : (1 : ℝ) ≤ 16 * C2m * x := by nlinarith only [hC2m_ge1, hx1]
        linarith
      -- Actually `32 * 32 = 1024`, let's use `1 + 16 C x ≤ 17 C x`? Even simpler: `(1 + 16 C x)^2` with `256` fails if `17^2 = 289 > 256`!
      -- Use `16 * Real.sqrt x * Real.sqrt x`? Notice `p.P = x^(1/9) ≤ x^(1/4)` so `16 * C * x^(3/4) + 1 ≤ 16 * C * x`!
      have h1' : 1 + (q' : ℝ) * (C2m * P_eff / p.B) ≤ 16 * C2m * x := by
        have hP_x : Real.sqrt x * p.P ≤ x / 2 := by
          have h1'' : Real.sqrt x * x ^ ((1 : ℝ) / 9) = x ^ ((11 : ℝ) / 18) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
          show Real.sqrt x * x ^ ((1 : ℝ) / 9) ≤ x / 2
          rw [h1'']
          have hx_7 : 2 ≤ x ^ ((7 : ℝ) / 18) := by
            have : (2 : ℝ) ≤ ((2 : ℝ) ^ (18 : ℕ)) ^ ((7 : ℝ) / 18) := by
              rw [← Real.rpow_natCast (2 : ℝ) 18, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              norm_num
            exact this.trans (Real.rpow_le_rpow (by positivity) hx (by norm_num))
          have hmul : x ^ ((11 : ℝ) / 18) * x ^ ((7 : ℝ) / 18) = x := by
            rw [← Real.rpow_add hx_pos]; norm_num
          nlinarith [show (0 : ℝ) < x ^ ((11 : ℝ) / 18) by positivity]
        have h_qb : (q' : ℝ) * (C2m * P_eff / p.B) ≤ 8 * C2m * x := by
          calc (q' : ℝ) * (C2m * P_eff / p.B) ≤ (2 * (8 * Real.sqrt x)) * (C2m * p.P / 1) := by gcongr; linarith
            _ = 16 * C2m * (Real.sqrt x * p.P) := by ring
            _ ≤ 16 * C2m * (x / 2) := mul_le_mul_of_nonneg_left hP_x (by positivity)
            _ = 8 * C2m * x := by ring
        have : (1 : ℝ) ≤ 8 * C2m * x := by nlinarith only [hC2m_ge1, hx1]
        linarith
      have h2' : 1 + (q' : ℝ) * (C2m * P_eff / p.C) ≤ 16 * C2m * x := by
        have hP_x : Real.sqrt x * p.P ≤ x / 2 := by
          have h1'' : Real.sqrt x * x ^ ((1 : ℝ) / 9) = x ^ ((11 : ℝ) / 18) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
          show Real.sqrt x * x ^ ((1 : ℝ) / 9) ≤ x / 2
          rw [h1'']
          have hx_7 : 2 ≤ x ^ ((7 : ℝ) / 18) := by
            have : (2 : ℝ) ≤ ((2 : ℝ) ^ (18 : ℕ)) ^ ((7 : ℝ) / 18) := by
              rw [← Real.rpow_natCast (2 : ℝ) 18, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              norm_num
            exact this.trans (Real.rpow_le_rpow (by positivity) hx (by norm_num))
          have hmul : x ^ ((11 : ℝ) / 18) * x ^ ((7 : ℝ) / 18) = x := by
            rw [← Real.rpow_add hx_pos]; norm_num
          nlinarith [show (0 : ℝ) < x ^ ((11 : ℝ) / 18) by positivity]
        have h_qc : (q' : ℝ) * (C2m * P_eff / p.C) ≤ 8 * C2m * x := by
          calc (q' : ℝ) * (C2m * P_eff / p.C) ≤ (2 * (8 * Real.sqrt x)) * (C2m * p.P / 1) := by gcongr; linarith
            _ = 16 * C2m * (Real.sqrt x * p.P) := by ring
            _ ≤ 16 * C2m * (x / 2) := mul_le_mul_of_nonneg_left hP_x (by positivity)
            _ = 8 * C2m * x := by ring
        have : (1 : ℝ) ≤ 8 * C2m * x := by nlinarith only [hC2m_ge1, hx1]
        linarith
      calc _ ≤ (16 * C2m * x) * (16 * C2m * x) := mul_le_mul h1' h2' (by positivity) (by positivity)
        _ = 256 * C2m ^ 2 * x ^ (2 : ℕ) := by ring
    refine (norm_sum_le _ _).trans ?_
    have hcardQ : (((Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j)).card : ℝ) ≤ 2 * p.Q₀ := by
      calc _ ≤ ((Finset.Icc 1 ⌊2 * p.Q₀⌋₊).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        _ = (⌊2 * p.Q₀⌋₊ : ℝ) := by simp
        _ ≤ 2 * p.Q₀ := Nat.floor_le (by positivity)
    set C_a_pt : ℝ := 36 * (2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) *
      p.B * p.C * (256 * C2m ^ 2 * x ^ (2 : ℕ)) * x ^ (-(12 : ℝ))
    have hsum_q : (∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j),
        ‖((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) *
          ∑ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
            ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
            if hq' : 0 < q' then
              have : NeZero q' := ⟨hq'.ne'⟩
              ((q' : ℂ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ,
                if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
                  ((1 - χK |(kl.1 : ℝ)| * χL |(kl.2 : ℝ)| : ℝ) : ℂ) *
                  scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
                    kloostermanSum q' (kl.1 : ZMod q')
                      (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
                else 0
            else 0‖) ≤
        (2 * p.Q₀) * ((2 * p.A) * C_a_pt) := by
      refine (Finset.sum_le_sum (g := fun _ => (2 * p.A) * C_a_pt) fun q' hq' => ?_).trans ?_
      · have hq'1 : 1 ≤ q' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1
        have hq'_le : (q' : ℝ) ≤ 2 * p.Q₀ :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).2).trans (Nat.floor_le (by positivity))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hWq_bd _).1]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hWq_bd _).2).trans ?_
        refine (norm_sum_le _ _).trans ?_
        have hcardA : (((Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q')).card : ℝ) ≤ 2 * p.A := by
          calc _ ≤ ((Finset.Icc 1 ⌊2 * p.A⌋₊).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
            _ = (⌊2 * p.A⌋₊ : ℝ) := by simp
            _ ≤ 2 * p.A := Nat.floor_le (by positivity)
        refine (Finset.sum_le_sum (g := fun _ => C_a_pt) fun a ha => ?_).trans ?_
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (scsDyadW0_nonneg _)]
          refine (mul_le_of_le_one_left (norm_nonneg _) (scsDyadW0_le_one _)).trans ?_
          refine (hsingle_tail q' hq' a ha).trans ?_
          have hinv_q : (1 : ℝ) / (q' : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hq'1) (by positivity)
          have hqf := hq_fac q' hq'_le
          have hrew : 36 * (2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) * p.B * p.C *
              (1 + (q' : ℝ) * (C2m * P_eff / p.B)) * (1 + (q' : ℝ) * (C2m * P_eff / p.C)) * x ^ (-(12 : ℝ)) =
            (36 * (2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) * p.B * p.C) *
              ((1 + (q' : ℝ) * (C2m * P_eff / p.B)) * (1 + (q' : ℝ) * (C2m * P_eff / p.C))) * x ^ (-(12 : ℝ)) := by ring
          rw [hrew]
          calc (1 / (q' : ℝ)) * ((36 * (2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) * p.B * p.C) *
                ((1 + (q' : ℝ) * (C2m * P_eff / p.B)) * (1 + (q' : ℝ) * (C2m * P_eff / p.C))) * x ^ (-(12 : ℝ)))
              ≤ 1 * ((36 * (2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) * p.B * p.C) *
                  (256 * C2m ^ 2 * x ^ (2 : ℕ)) * x ^ (-(12 : ℝ))) := by gcongr
            _ = C_a_pt := by dsimp only [C_a_pt]; ring
        · rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcardA (by dsimp only [C_a_pt]; positivity)
      · rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcardQ (by dsimp only [C_a_pt]; positivity)
    refine hsum_q.trans ?_
    have hQ₀_le_x : p.Q₀ ≤ 8 * x := hQ₀_x.trans (mul_le_mul_of_nonneg_left (by
      rw [Real.sqrt_eq_rpow]; exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x)) (by norm_num))
    have hx_neg : x ^ (4 : ℕ) * x ^ (-(12 : ℝ)) ≤ x ^ ((8 : ℝ) / 9) := by
      rw [← Real.rpow_natCast x 4, ← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    calc (2 * p.Q₀) * ((2 * p.A) * (36 * (2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) *
            p.B * p.C * (256 * C2m ^ 2 * x ^ (2 : ℕ)) * x ^ (-(12 : ℝ))))
        = (4 * 36 * 256 * (2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) * C2m ^ 2) *
            (p.Q₀ * (p.A * p.B * p.C) * x ^ (2 : ℕ)) * x ^ (-(12 : ℝ)) := by ring
      _ ≤ (4 * 36 * 256 * (2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) * C2m ^ 2) *
            ((8 * x) * (16 * x) * x ^ (2 : ℕ)) * x ^ (-(12 : ℝ)) := by gcongr
      _ = (4 * 36 * 256 * 8 * 16 * (2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) * C2m ^ 2) *
            (x ^ (4 : ℕ) * x ^ (-(12 : ℝ))) := by ring
      _ ≤ C_tail * x ^ ((8 : ℝ) / 9) := by
          dsimp only [C_tail]
          refine mul_le_mul ?_ hx_neg (by positivity) (by positivity)
          have hnn : 0 ≤ (2 : ℝ) ^ (2 * m) * (32 * C2m) ^ (m - 2) * C2m ^ 2 := by positivity
          nlinarith only [hnn]
  -- Step 4: Expand `S_main` into the exact finite sum of `scsShellSum`s!
  have hS_main_le : ‖S_main‖ ≤
      if 1 ≤ K_max ∧ 1 ≤ L_max then
        ∑ jk ∈ Finset.range (Nat.clog 2 K_max + 1),
          ∑ jl ∈ Finset.range (Nat.clog 2 L_max + 1),
            ∑ sk ∈ ({(1 : ℤ), -1} : Finset ℤ),
              ∑ sl ∈ ({(1 : ℤ), -1} : Finset ℤ),
                ∑ ry : Fin 3, ∑ rz : Fin 3, ∑ rk : Fin 3, ∑ rl : Fin 3,
                  ‖scsShellSum x p ((2 : ℝ) ^ jk) ((2 : ℝ) ^ jl) sk sl ry rz rk rl‖
      else 0 := by
    by_cases hKL : 1 ≤ K_max ∧ 1 ≤ L_max
    · rw [ite_eq_left hKL]
      set JK := Nat.clog 2 K_max
      set JL := Nat.clog 2 L_max
      have hS_main_eq : S_main =
          ∑ jk ∈ Finset.range (JK + 1),
            ∑ jl ∈ Finset.range (JL + 1),
              ∑ sk ∈ ({(1 : ℤ), -1} : Finset ℤ),
                ∑ sl ∈ ({(1 : ℤ), -1} : Finset ℤ),
                  ∑ ry : Fin 3, ∑ rz : Fin 3, ∑ rk : Fin 3, ∑ rl : Fin 3,
                    scsShellSum x p ((2 : ℝ) ^ jk) ((2 : ℝ) ^ jl) sk sl ry rz rk rl := by
        -- Expand each inner `tsum` on finite support `|k| ≤ 2^(JK+1), |l| ≤ 2^(JL+1)`!
        have hinner : ∀ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j),
            ∀ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
              (if hq' : 0 < q' then
                have : NeZero q' := ⟨hq'.ne'⟩
                ((q' : ℂ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ,
                  if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
                    ((χK |(kl.1 : ℝ)| * χL |(kl.2 : ℝ)| : ℝ) : ℂ) *
                    scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
                      kloostermanSum q' (kl.1 : ZMod q')
                        (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
                  else 0
              else 0) =
              ((q' : ℂ) ^ 2)⁻¹ *
              ∑ jk ∈ Finset.range (JK + 1), ∑ jl ∈ Finset.range (JL + 1),
                ∑ sk ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ sl ∈ ({(1 : ℤ), -1} : Finset ℤ),
                  ∑ ry : Fin 3, ∑ rz : Fin 3, ∑ rk : Fin 3, ∑ rl : Fin 3,
                    ∑ k ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ jk⌋₊, ∑ l ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ jl⌋₊,
                      ((scsSubW rk ((k : ℝ) / (scsSubCenter rk * (2 : ℝ) ^ jk)) *
                        scsSubW rl ((l : ℝ) / (scsSubCenter rl * (2 : ℝ) ^ jl)) : ℝ) : ℂ) *
                      scsFhat2D (scsBoxSubF x p ry rz a q')
                        (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) *
                      if hq' : 0 < q' then
                        have : NeZero q' := ⟨hq'.ne'⟩
                        kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
                          (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
                      else 0 := fun q' hq' a _ => by
          have hq'1 : 1 ≤ q' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1
          have hq'_pos : 0 < q' := by omega
          have : NeZero q' := ⟨hq'_pos.ne'⟩
          rw [dif_pos hq'_pos]; dsimp only
          simp_rw [dif_pos hq'_pos]
          congr 1
          set MK : ℕ := 2 ^ (JK + 1)
          set ML : ℕ := 2 ^ (JL + 1)
          let box : Finset (ℤ × ℤ) :=
            ((Finset.Icc (-(MK : ℤ)) (MK : ℤ)).erase 0) ×ˢ ((Finset.Icc (-(ML : ℤ)) (ML : ℤ)).erase 0)
          have hts_fin : (∑' kl : ℤ × ℤ,
              if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
                ((χK |(kl.1 : ℝ)| * χL |(kl.2 : ℝ)| : ℝ) : ℂ) *
                scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
                  kloostermanSum q' (kl.1 : ZMod q')
                    (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
              else 0) =
            ∑ kl ∈ box,
              ((χK |(kl.1 : ℝ)| * χL |(kl.2 : ℝ)| : ℝ) : ℂ) *
              scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
                kloostermanSum q' (kl.1 : ZMod q')
                  (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹))) := by
            rw [tsum_eq_sum (s := box)]
            · refine Finset.sum_congr rfl fun kl hkl => ?_
              have h1 := (Finset.mem_erase.mp (Finset.mem_product.mp hkl).1).1
              have h2 := (Finset.mem_erase.mp (Finset.mem_product.mp hkl).2).1
              rw [ite_eq_left ⟨h1, h2⟩]
            · intro kl hnot
              split_ifs with hnz
              · have hzero : χK |(kl.1 : ℝ)| * χL |(kl.2 : ℝ)| = 0 := by
                  have hout : MK < kl.1.natAbs ∨ ML < kl.2.natAbs := by
                    by_contra hall; push_neg at hall; apply hnot
                    refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hnz.1, Finset.mem_Icc.mpr ?_⟩,
                      Finset.mem_erase.mpr ⟨hnz.2, Finset.mem_Icc.mpr ?_⟩⟩
                    · have h1 : -(MK : ℤ) ≤ kl.1 ∧ kl.1 ≤ (MK : ℤ) := by constructor <;> omega
                      exact h1
                    · have h2 : -(ML : ℤ) ≤ kl.2 ∧ kl.2 ≤ (ML : ℤ) := by constructor <;> omega
                      exact h2
                  dsimp only [χK, χL]
                  rw [ite_eq_left hKL, ite_eq_left hKL]
                  rcases hout with hk_big | hl_big
                  · have h0 : (∑ jk ∈ Finset.range (JK + 1), scsDyadW0 (|(kl.1 : ℝ)| / (2 : ℝ) ^ jk)) = 0 := by
                      refine Finset.sum_eq_zero fun jk hjk => scsDyadW0_zero_of_two_le ?_
                      have hjle : jk ≤ JK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjk)
                      have hpow : (2 : ℝ) * (2 : ℝ) ^ jk ≤ (MK : ℝ) := by
                        have h1 : 2 * 2 ^ jk ≤ 2 ^ (JK + 1) := by
                          rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hjle)
                        exact_mod_cast h1
                      have hbig : (MK : ℝ) ≤ |(kl.1 : ℝ)| := by
                        rw [← Int.cast_abs, ← Int.natCast_natAbs]
                        exact_mod_cast hk_big.le
                      exact (le_div_iff₀ (by positivity)).mpr (hpow.trans hbig)
                    rw [h0, zero_mul]
                  · have h0 : (∑ jl ∈ Finset.range (JL + 1), scsDyadW0 (|(kl.2 : ℝ)| / (2 : ℝ) ^ jl)) = 0 := by
                      refine Finset.sum_eq_zero fun jl hjl => scsDyadW0_zero_of_two_le ?_
                      have hjle : jl ≤ JL := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjl)
                      have hpow : (2 : ℝ) * (2 : ℝ) ^ jl ≤ (ML : ℝ) := by
                        have h1 : 2 * 2 ^ jl ≤ 2 ^ (JL + 1) := by
                          rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hjle)
                        exact_mod_cast h1
                      have hbig : (ML : ℝ) ≤ |(kl.2 : ℝ)| := by
                        rw [← Int.cast_abs, ← Int.natCast_natAbs]
                        exact_mod_cast hl_big.le
                      exact (le_div_iff₀ (by positivity)).mpr (hpow.trans hbig)
                    rw [h0, mul_zero]
                rw [hzero, Complex.ofReal_zero, zero_mul, zero_mul]
              · rfl
          rw [hts_fin]
          -- Reindex `box` as `(sk, sl) ∈ {1, -1}²` and `(k, l) ∈ Icc 1 MK × Icc 1 ML`!
          have hsign_1d : ∀ (M : ℕ) (f : ℤ → ℂ),
              (∑ z ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0, f z) =
              ∑ s ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ n ∈ Finset.Icc 1 M, f (s * (n : ℤ)) := fun M f => by
            rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
            have hdisj : Disjoint ((Finset.Icc 1 M).image (fun n : ℕ => (n : ℤ)))
                ((Finset.Icc 1 M).image (fun n : ℕ => -(n : ℤ))) := by
              rw [Finset.disjoint_left]
              intro z hz1 hz2
              obtain ⟨n1, hn1, rfl⟩ := Finset.mem_image.mp hz1
              obtain ⟨n2, hn2, h2⟩ := Finset.mem_image.mp hz2
              have := (Finset.mem_Icc.mp hn1).1
              have := (Finset.mem_Icc.mp hn2).1
              omega
            have hunion : (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0 =
                (Finset.Icc 1 M).image (fun n : ℕ => (n : ℤ)) ∪ (Finset.Icc 1 M).image (fun n : ℕ => -(n : ℤ)) := by
              ext z; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
              constructor
              · rintro ⟨hz0, hlo, hhi⟩
                by_cases hpos : 0 < z
                · left; refine ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
                · right; refine ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
              · rintro (⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩) <;> refine ⟨by omega, by omega, by omega⟩
            rw [hunion, Finset.sum_union hdisj,
              Finset.sum_image (fun a _ b _ h => by omega),
              Finset.sum_image (fun a _ b _ h => by omega)]
            simp only [one_mul, neg_mul]
          rw [Finset.sum_product, hsign_1d MK]
          simp_rw [hsign_1d ML]
          -- Expand `χK`, `χL`, `scsDyadW0` → `scsSubW`, `scsBoxF` → `scsBoxSubF`, and commute sums!
          have hexp_kl : ∀ (sk sl : ℤ) (k l : ℕ),
              sk ∈ ({(1 : ℤ), -1} : Finset ℤ) → sl ∈ ({(1 : ℤ), -1} : Finset ℤ) →
              ((χK |((sk * (k : ℤ) : ℤ) : ℝ)| * χL |((sl * (l : ℤ) : ℤ) : ℝ)| : ℝ) : ℂ) *
              scsFhat2D (scsBoxF x p a q') (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) *
                kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
                  (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹))) =
              ∑ jk ∈ Finset.range (JK + 1), ∑ jl ∈ Finset.range (JL + 1),
                ∑ ry : Fin 3, ∑ rz : Fin 3, ∑ rk : Fin 3, ∑ rl : Fin 3,
                  ((scsSubW rk ((k : ℝ) / (scsSubCenter rk * (2 : ℝ) ^ jk)) *
                    scsSubW rl ((l : ℝ) / (scsSubCenter rl * (2 : ℝ) ^ jl)) : ℝ) : ℂ) *
                  scsFhat2D (scsBoxSubF x p ry rz a q')
                    (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) *
                  kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
                    (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹))) := fun sk sl k l hsk hsl => by
            have habsk : |((sk * (k : ℤ) : ℤ) : ℝ)| = (k : ℝ) := by
              rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ))]
              rcases Finset.mem_insert.mp hsk with rfl | h'
              · simp
              · rw [Finset.mem_singleton.mp h']; simp
            have habsl : |((sl * (l : ℤ) : ℤ) : ℝ)| = (l : ℝ) := by
              rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ))]
              rcases Finset.mem_insert.mp hsl with rfl | h'
              · simp
              · rw [Finset.mem_singleton.mp h']; simp
            rw [habsk, habsl, scsFhat2D_boxF_eq_sum_sub p a q']
            dsimp only [χK, χL]
            rw [ite_eq_left hKL, ite_eq_left hKL]
            simp_rw [← sum_scsSubW_eq_dyadW0 (show (0 : ℝ) < (2 : ℝ) ^ _ by positivity)]
            conv_lhs => simp only [Complex.ofReal_mul, Complex.ofReal_sum]
            conv_rhs => simp only [Complex.ofReal_mul]
            exact scs_shell_alg JK JL
              (fun jk rk => (scsSubW rk ((k : ℝ) / (scsSubCenter rk * (2 : ℝ) ^ jk)) : ℂ))
              (fun jl rl => (scsSubW rl ((l : ℝ) / (scsSubCenter rl * (2 : ℝ) ^ jl)) : ℂ))
              (fun ry rz => scsFhat2D (scsBoxSubF x p ry rz a q')
                (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)))
              (kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
                (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹))))
          -- Rewrite each `(sk, k, sl, l)` summand via `hexp_kl`!
          have hrew1 : (∑ sk ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ k ∈ Finset.Icc 1 MK,
              ∑ sl ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ l ∈ Finset.Icc 1 ML,
                ((χK |((sk * (k : ℤ) : ℤ) : ℝ)| * χL |((sl * (l : ℤ) : ℤ) : ℝ)| : ℝ) : ℂ) *
                scsFhat2D (scsBoxF x p a q') (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) *
                  kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
                    (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))) =
              ∑ sk ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ sl ∈ ({(1 : ℤ), -1} : Finset ℤ),
                ∑ k ∈ Finset.Icc 1 MK, ∑ l ∈ Finset.Icc 1 ML,
                  ∑ jk ∈ Finset.range (JK + 1), ∑ jl ∈ Finset.range (JL + 1),
                    ∑ ry : Fin 3, ∑ rz : Fin 3, ∑ rk : Fin 3, ∑ rl : Fin 3,
                      ((scsSubW rk ((k : ℝ) / (scsSubCenter rk * (2 : ℝ) ^ jk)) *
                        scsSubW rl ((l : ℝ) / (scsSubCenter rl * (2 : ℝ) ^ jl)) : ℝ) : ℂ) *
                      scsFhat2D (scsBoxSubF x p ry rz a q')
                        (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) *
                      kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
                        (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹))) := by
            refine Finset.sum_congr rfl fun sk hsk => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun sl hsl => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun l _ => hexp_kl sk sl k l hsk hsl
          rw [hrew1]
          -- Helper to pull a single outer index past `(k, l)` and trim `(MK, ML)` to `(⌊2 * 2^jk⌋₊, ⌊2 * 2^jl⌋₊)`!
          let T : ℕ → ℕ → ℤ → ℤ → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ → ℕ → ℂ :=
            fun jk jl sk sl ry rz rk rl k l =>
              ((scsSubW rk ((k : ℝ) / (scsSubCenter rk * (2 : ℝ) ^ jk)) *
                scsSubW rl ((l : ℝ) / (scsSubCenter rl * (2 : ℝ) ^ jl)) : ℝ) : ℂ) *
              scsFhat2D (scsBoxSubF x p ry rz a q')
                (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) *
              kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
                (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
          have hswap_kl : ∀ (sk sl : ℤ),
              (∑ k ∈ Finset.Icc 1 MK, ∑ l ∈ Finset.Icc 1 ML,
                ∑ jk ∈ Finset.range (JK + 1), ∑ jl ∈ Finset.range (JL + 1),
                  ∑ ry : Fin 3, ∑ rz : Fin 3, ∑ rk : Fin 3, ∑ rl : Fin 3, T jk jl sk sl ry rz rk rl k l) =
              ∑ jk ∈ Finset.range (JK + 1), ∑ jl ∈ Finset.range (JL + 1),
                ∑ ry : Fin 3, ∑ rz : Fin 3, ∑ rk : Fin 3, ∑ rl : Fin 3,
                  ∑ k ∈ Finset.Icc 1 MK, ∑ l ∈ Finset.Icc 1 ML, T jk jl sk sl ry rz rk rl k l := fun sk sl => by
            rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun jk _ => ?_
            rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun jl _ => ?_
            rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun ry _ => ?_
            rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun rz _ => ?_
            rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun rk _ => ?_
            rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
          change (∑ sk ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ sl ∈ ({(1 : ℤ), -1} : Finset ℤ),
            ∑ k ∈ Finset.Icc 1 MK, ∑ l ∈ Finset.Icc 1 ML,
              ∑ jk ∈ Finset.range (JK + 1), ∑ jl ∈ Finset.range (JL + 1),
                ∑ ry : Fin 3, ∑ rz : Fin 3, ∑ rk : Fin 3, ∑ rl : Fin 3, T jk jl sk sl ry rz rk rl k l) =
            ∑ jk ∈ Finset.range (JK + 1), ∑ jl ∈ Finset.range (JL + 1),
              ∑ sk ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ sl ∈ ({(1 : ℤ), -1} : Finset ℤ),
                ∑ ry : Fin 3, ∑ rz : Fin 3, ∑ rk : Fin 3, ∑ rl : Fin 3,
                  ∑ k ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ jk⌋₊, ∑ l ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ jl⌋₊,
                    T jk jl sk sl ry rz rk rl k l
          simp_rw [hswap_kl]
          -- Pull `(jk, jl)` outside `(sk, sl)`!
          rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun jk hjk => ?_
          rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun jl hjl => ?_
          refine Finset.sum_congr rfl fun sk _ => Finset.sum_congr rfl fun sl _ =>
            Finset.sum_congr rfl fun ry _ => Finset.sum_congr rfl fun rz _ =>
              Finset.sum_congr rfl fun rk _ => Finset.sum_congr rfl fun rl _ => ?_
          -- Trim `MK` → `⌊2 * 2^jk⌋₊` and `ML` → `⌊2 * 2^jl⌋₊` using `scsSubW_zero_of_dyad_not_mem`!
          have hjkle : ⌊2 * (2 : ℝ) ^ jk⌋₊ ≤ MK := by
            have hj1 : jk ≤ JK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjk)
            have h1 : (2 : ℝ) * (2 : ℝ) ^ jk ≤ (MK : ℝ) := by
              have h2 : 2 * 2 ^ jk ≤ 2 ^ (JK + 1) := by
                rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hj1)
              exact_mod_cast h2
            exact Nat.floor_le_of_le h1
          have hjlle : ⌊2 * (2 : ℝ) ^ jl⌋₊ ≤ ML := by
            have hj1 : jl ≤ JL := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjl)
            have h1 : (2 : ℝ) * (2 : ℝ) ^ jl ≤ (ML : ℝ) := by
              have h2 : 2 * 2 ^ jl ≤ 2 ^ (JL + 1) := by
                rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hj1)
              exact_mod_cast h2
            exact Nat.floor_le_of_le h1
          have htrim_k : ∀ (F : ℕ → ℂ), (∀ k, ⌊2 * (2 : ℝ) ^ jk⌋₊ < k → F k = 0) →
              (∑ k ∈ Finset.Icc 1 MK, F k) = ∑ k ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ jk⌋₊, F k := fun F h0 => by
            symm; refine Finset.sum_subset (Finset.Icc_subset_Icc_right hjkle) fun k hk hnot => h0 k ?_
            simp only [Finset.mem_Icc] at hk hnot; omega
          have htrim_l : ∀ (F : ℕ → ℂ), (∀ l, ⌊2 * (2 : ℝ) ^ jl⌋₊ < l → F l = 0) →
              (∑ l ∈ Finset.Icc 1 ML, F l) = ∑ l ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ jl⌋₊, F l := fun F h0 => by
            symm; refine Finset.sum_subset (Finset.Icc_subset_Icc_right hjlle) fun l hl hnot => h0 l ?_
            simp only [Finset.mem_Icc] at hl hnot; omega
          rw [htrim_k _ fun k hk => Finset.sum_eq_zero fun l _ => by
            dsimp only [T]
            have h0 : scsSubW rk ((k : ℝ) / (scsSubCenter rk * (2 : ℝ) ^ jk)) = 0 := by
              apply scsSubW_zero_of_dyad_not_mem
              have hc : scsSubCenter rk * ((k : ℝ) / (scsSubCenter rk * (2 : ℝ) ^ jk)) = (k : ℝ) / (2 : ℝ) ^ jk := by
                field_simp [(scsSubCenter_pos rk).ne', (show (0 : ℝ) < (2 : ℝ) ^ jk by positivity).ne']
              rw [hc]; intro hmem
              have hle : (k : ℝ) ≤ 2 * (2 : ℝ) ^ jk := (div_le_iff₀ (by positivity)).mp hmem.2
              have : k ≤ ⌊2 * (2 : ℝ) ^ jk⌋₊ := Nat.le_floor hle
              omega
            rw [h0, zero_mul, Complex.ofReal_zero, zero_mul, zero_mul]]
          refine Finset.sum_congr rfl fun k _ => htrim_l _ fun l hl => by
            dsimp only [T]
            have h0 : scsSubW rl ((l : ℝ) / (scsSubCenter rl * (2 : ℝ) ^ jl)) = 0 := by
              apply scsSubW_zero_of_dyad_not_mem
              have hc : scsSubCenter rl * ((l : ℝ) / (scsSubCenter rl * (2 : ℝ) ^ jl)) = (l : ℝ) / (2 : ℝ) ^ jl := by
                field_simp [(scsSubCenter_pos rl).ne', (show (0 : ℝ) < (2 : ℝ) ^ jl by positivity).ne']
              rw [hc]; intro hmem
              have hle : (l : ℝ) ≤ 2 * (2 : ℝ) ^ jl := (div_le_iff₀ (by positivity)).mp hmem.2
              have : l ≤ ⌊2 * (2 : ℝ) ^ jl⌋₊ := Nat.le_floor hle
              omega
            rw [h0, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul]
        -- Substitute `hinner` into `S_main` and commute `(q', a)` inside the 8 shell indices!
        dsimp only [S_main]
        have hstep_qa : (∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j),
            ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) *
            ∑ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
              ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
              if hq' : 0 < q' then
                have : NeZero q' := ⟨hq'.ne'⟩
                ((q' : ℂ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ,
                  if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
                    ((χK |(kl.1 : ℝ)| * χL |(kl.2 : ℝ)| : ℝ) : ℂ) *
                    scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
                      kloostermanSum q' (kl.1 : ZMod q')
                        (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
                  else 0
              else 0) =
            ∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j),
              ∑ jk ∈ Finset.range (JK + 1), ∑ jl ∈ Finset.range (JL + 1),
                ∑ sk ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ sl ∈ ({(1 : ℤ), -1} : Finset ℤ),
                  ∑ ry : Fin 3, ∑ rz : Fin 3, ∑ rk : Fin 3, ∑ rl : Fin 3,
                    ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ *
                    ∑ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
                      ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
                      ∑ k ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ jk⌋₊, ∑ l ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ jl⌋₊,
                        ((scsSubW rk ((k : ℝ) / (scsSubCenter rk * (2 : ℝ) ^ jk)) *
                          scsSubW rl ((l : ℝ) / (scsSubCenter rl * (2 : ℝ) ^ jl)) : ℝ) : ℂ) *
                        scsFhat2D (scsBoxSubF x p ry rz a q')
                          (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) *
                        if hq' : 0 < q' then
                          have : NeZero q' := ⟨hq'.ne'⟩
                          kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
                            (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
                        else 0 := by
          refine Finset.sum_congr rfl fun q' hq' => ?_
          have ha_eq : (∑ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
              ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
              if hq' : 0 < q' then
                have : NeZero q' := ⟨hq'.ne'⟩
                ((q' : ℂ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ,
                  if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
                    ((χK |(kl.1 : ℝ)| * χL |(kl.2 : ℝ)| : ℝ) : ℂ) *
                    scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
                      kloostermanSum q' (kl.1 : ZMod q')
                        (-((kl.2 : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
                  else 0
              else 0) =
              ((q' : ℂ) ^ 2)⁻¹ * ∑ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
                ∑ jk ∈ Finset.range (JK + 1), ∑ jl ∈ Finset.range (JL + 1),
                  ∑ sk ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ sl ∈ ({(1 : ℤ), -1} : Finset ℤ),
                    ∑ ry : Fin 3, ∑ rz : Fin 3, ∑ rk : Fin 3, ∑ rl : Fin 3,
                      ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
                      ∑ k ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ jk⌋₊, ∑ l ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ jl⌋₊,
                        ((scsSubW rk ((k : ℝ) / (scsSubCenter rk * (2 : ℝ) ^ jk)) *
                          scsSubW rl ((l : ℝ) / (scsSubCenter rl * (2 : ℝ) ^ jl)) : ℝ) : ℂ) *
                        scsFhat2D (scsBoxSubF x p ry rz a q')
                          (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) *
                        if hq' : 0 < q' then
                          have : NeZero q' := ⟨hq'.ne'⟩
                          kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
                            (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
                        else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [hinner q' hq' a ha]
            rw [← mul_assoc, mul_comm ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ), mul_assoc]
            congr 1
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]
          rw [ha_eq, ← mul_assoc]
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun jk _ => ?_
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun jl _ => ?_
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun sk _ => ?_
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun sl _ => ?_
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ry _ => ?_
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun rz _ => ?_
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun rk _ => ?_
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [Finset.mul_sum]
        rw [hstep_qa]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun jk _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun jl _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun sk _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun sl _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ry _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun rz _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun rk _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun rl _ => rfl
      rw [hS_main_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
      exact norm_sum_le _ _
    · rw [ite_eq_right hKL]
      have h0 : S_main = 0 := by
        dsimp only [S_main, χK, χL]
        simp only [hKL, ↓reduceIte, mul_zero, Complex.ofReal_zero, zero_mul, dite_eq_ite, ite_self,
          tsum_zero, Finset.sum_const_zero]
      rw [h0, norm_zero]
  -- Step 5: Combine `S_main`, `S_tail`, and Ramanujan!
  have hS_kl_le : ‖S_kl‖ ≤ ‖S_main‖ + ‖S_tail‖ := by rw [hS_split]; exact norm_add_le _ _
  have hx_d : x ^ ((8 : ℝ) / 9) ≤ x ^ ((8 : ℝ) / 9 + 4 * δ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h1 : C_tail * x ^ ((8 : ℝ) / 9) ≤ C_tail * x ^ ((8 : ℝ) / 9 + 4 * δ) :=
    mul_le_mul_of_nonneg_left hx_d (by dsimp only [C_tail]; positivity)
  have h2 : (C_ram + C_tail) * x ^ ((8 : ℝ) / 9 + 4 * δ) ≤ (C_ram + C_tail + 1) * x ^ ((8 : ℝ) / 9 + 4 * δ) := by
    nlinarith [show 0 ≤ x ^ ((8 : ℝ) / 9 + 4 * δ) by positivity]
  change ‖S_kl‖ + _ ≤ _
  linarith

end Bfi47Scs
