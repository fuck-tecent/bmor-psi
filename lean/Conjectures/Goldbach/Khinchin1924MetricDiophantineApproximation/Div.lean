import Mathlib
-- Adapted from Khintchine1924MetricDiophantineApproximation/Div.lean, Apache-2.0.

open MeasureTheory Filter Topology

namespace Khinchin1924Aux

private theorem div_cap_not_summable (ψ : ℕ → ℝ)
    (hd : ¬ Summable (fun q : ℕ => ψ (q + 1))) :
    ¬ Summable (fun q : ℕ => min (ψ (q + 1)) (1 / 2 : ℝ)) := by
  intro hs
  apply hd
  apply (summable_congr_atTop _).mp hs
  filter_upwards [hs.tendsto_atTop_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with n hn
  exact min_eq_left ((min_lt_iff.mp hn).resolve_right (lt_irrefl _) |>.le)

private theorem div_sum_tendsto (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hd : ¬ Summable (fun n : ℕ => f (n + 1))) :
    Tendsto (fun N => ∑ n ∈ Finset.Icc 1 N, f n) atTop atTop := by
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => hf (n + 1))).mp hd
  convert h using 1
  funext N
  have he : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by ext n; simp
  rw [he, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

private theorem div_inter_sum (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (A : ℕ → Set UnitAddCircle) (s : Finset ℕ)
    (hd : ∀ n ∈ s, (volume (A n)).toReal ≤ 2 * f n)
    (ho : ∀ n ∈ s, ∀ m ∈ s, n ≠ m →
      (volume (A n ∩ A m)).toReal ≤ 8 * f n * f m) :
    ∑ n ∈ s, ∑ m ∈ s, (volume (A n ∩ A m)).toReal ≤
      2 * (∑ n ∈ s, f n) + 8 * (∑ n ∈ s, f n) ^ 2 := by
  classical
  calc
    _ ≤ ∑ n ∈ s, ∑ m ∈ s, ((if n = m then 2 * f n else 0) + 8 * f n * f m) := by
      refine Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => ?_
      by_cases he : n = m
      · subst m
        simp only [Set.inter_self, ite_true]
        exact (hd n hn).trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (hf n)) (hf n)))
      · simpa [he] using ho n hn m hm he
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum]
      simp [← Finset.sum_mul, ← Finset.mul_sum, sq, mul_assoc]

private def div_tail (A : ℕ → Set UnitAddCircle) (M : ℕ) : Set UnitAddCircle :=
  ⋃ n, ⋃ (_ : 0 < n ∧ M ≤ n), A n

private theorem div_limsup_measure (δ : ℕ → ℝ) (b : ENNReal)
    (h : ∀ M, b ≤ volume (div_tail (fun n => approxAddOrderOf UnitAddCircle n (δ n)) M)) :
    b ≤ volume (addWellApproximable UnitAddCircle δ) := by
  let A := fun n => approxAddOrderOf UnitAddCircle n (δ n)
  have hm : Antitone (div_tail A) := by
    intro i j hij x hx
    obtain ⟨n, ⟨hn, hj⟩, hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨n, ⟨hn, hij.trans hj⟩, hx⟩
  have hmeas (M : ℕ) : MeasurableSet (div_tail A M) :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      Metric.isOpen_thickening.measurableSet
  change b ≤ volume (blimsup A atTop (fun n => 0 < n))
  rw [blimsup_eq_iInf_biSup_of_nat]
  change b ≤ volume (⋂ M, div_tail A M)
  rw [hm.measure_iInter (fun M => (hmeas M).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  exact le_iInf h

private theorem div_lift {ψ : ℕ → ℝ} {α : ℝ}
    (hx : (α : UnitAddCircle) ∈
      addWellApproximable UnitAddCircle (fun n => min (ψ n) (1 / 2 : ℝ) / n))
    (Q : ℕ) : ∃ q : ℕ, q ≥ Q ∧ q ≥ 1 ∧ ∃ a : ℤ,
      |α - (a : ℝ) / (q : ℝ)| ≤ ψ q / (q : ℝ) := by
  obtain ⟨q, ⟨m, _, _, hclose⟩, hQ⟩ :=
    ((UnitAddCircle.mem_addWellApproximable_iff _ _).mp hx).exists_gt Q
  have hq : 0 < q := by omega
  rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq] at hclose
  let k : ℤ := round (α - (m : ℝ) / q)
  refine ⟨q, hQ.le, hq, (m : ℤ) + k * (q : ℤ), ?_⟩
  have he : α - (((m : ℤ) + k * (q : ℤ) : ℤ) : ℝ) / q =
      α - (m : ℝ) / q - k := by
    push_cast
    field_simp
    ring
  rw [he]
  exact hclose.le.trans (div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))

private theorem div_real_measure (ψ : ℕ → ℝ)
    (h : ∀ᵐ x, x ∈ addWellApproximable UnitAddCircle
      (fun n => min (ψ n) (1 / 2 : ℝ) / n)) :
    volume {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
      ∀ Q : ℕ, ∃ q : ℕ, q ≥ Q ∧ q ≥ 1 ∧ ∃ a : ℤ,
        |α - (a : ℝ) / (q : ℝ)| ≤ ψ q / (q : ℝ)} = 1 := by
  have hpre := (UnitAddCircle.measurePreserving_mk 0).quasiMeasurePreserving.ae h
  rw [zero_add, ae_restrict_iff' measurableSet_Ioc] at hpre
  apply le_antisymm
  · calc
      _ ≤ volume (Set.Icc (0 : ℝ) 1) := by
        apply measure_mono
        intro x hx
        exact ⟨hx.1, hx.2.1⟩
      _ = 1 := by simp
  · calc
      1 = volume (Set.Ioc (0 : ℝ) 1) := by simp
      _ ≤ _ := by
        apply measure_mono_ae
        filter_upwards [hpre] with x hx
        intro hI
        exact ⟨hI.1.le, hI.2, div_lift (hx hI)⟩

private theorem div_tail_bound (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hgrow : Tendsto (fun N => ∑ n ∈ Finset.Icc 1 N, f n) atTop atTop)
    (A : ℕ → Set UnitAddCircle) (c : ℝ) (hc : 0 < c)
    (hfirst : ∀ N, 2 * c * (∑ n ∈ Finset.Icc 1 N, f n) ≤
      ∑ n ∈ Finset.Icc 1 N, (volume (A n)).toReal)
    (hd : ∀ n, 0 < n → (volume (A n)).toReal ≤ 2 * f n)
    (ho : ∀ n m, 0 < n → 0 < m → n ≠ m →
      (volume (A n ∩ A m)).toReal ≤ 8 * f n * f m)
    (hce : ∀ s : Finset ℕ, (∑ n ∈ s, (volume (A n)).toReal) ^ 2 ≤
      (volume (⋃ n ∈ s, A n)).toReal * ∑ n ∈ s, ∑ m ∈ s, (volume (A n ∩ A m)).toReal)
    (M : ℕ) : ENNReal.ofReal (c ^ 2 / 4) ≤ volume (div_tail A M) := by
  classical
  let head := Finset.Icc 1 M
  let B := ∑ n ∈ head, (volume (A n)).toReal
  obtain ⟨N, hMN, hbig⟩ := ((eventually_ge_atTop M).and
    (hgrow.eventually_ge_atTop (max 2 (2 * B / c)))).exists
  let allN := Finset.Icc 1 N
  let s := allN \ head
  let T := ∑ n ∈ allN, f n
  have ht : 2 ≤ T := (le_max_left _ _).trans hbig
  have ht0 : 0 < T := by linarith
  have hB : 2 * B ≤ T * c := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hbig)
  have hsub : head ⊆ allN := Finset.Icc_subset_Icc_right hMN
  have hsplit : (∑ n ∈ s, (volume (A n)).toReal) + B =
      ∑ n ∈ allN, (volume (A n)).toReal := Finset.sum_sdiff hsub
  have hmass : 3 * c * T / 2 ≤ ∑ n ∈ s, (volume (A n)).toReal := by
    have hwhole : 2 * c * T ≤ ∑ n ∈ allN, (volume (A n)).toReal := hfirst N
    linarith only [hsplit, hwhole, hB]
  have hnpos (n : ℕ) (hn : n ∈ s) : 0 < n :=
    (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hn).1).1
  have hden := div_inter_sum f hf A s (fun n hn => hd n (hnpos n hn))
    (fun n hn m hm => ho n m (hnpos n hn) (hnpos m hm))
  have ht' : (∑ n ∈ s, f n) ≤ T := Finset.sum_le_sum_of_subset_of_nonneg
    Finset.sdiff_subset (fun i _ _ => hf i)
  have hnn : 0 ≤ ∑ n ∈ s, f n := Finset.sum_nonneg fun i _ => hf i
  have hden' : ∑ n ∈ s, ∑ m ∈ s, (volume (A n ∩ A m)).toReal ≤ 9 * T ^ 2 := by
    have hsquare := pow_le_pow_left₀ hnn ht' 2
    nlinarith only [hden, hsquare, ht', mul_nonneg ht0.le (sub_nonneg.mpr ht)]
  have hu : c ^ 2 / 4 ≤ (volume (⋃ n ∈ s, A n)).toReal := by
    apply (mul_le_mul_iff_left₀ (show 0 < 9 * T ^ 2 by positivity)).mp
    calc
      c ^ 2 / 4 * (9 * T ^ 2) = (3 * c * T / 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hmass 2
      _ ≤ _ := hce s
      _ ≤ _ := mul_le_mul_of_nonneg_left hden' ENNReal.toReal_nonneg
  apply ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr hu).trans
  apply measure_mono
  intro x hx
  obtain ⟨n, hn, hx⟩ := Set.mem_iUnion₂.mp hx
  have hp := hnpos n hn
  have hnot := (Finset.mem_sdiff.mp hn).2
  change n ∉ Finset.Icc 1 M at hnot
  rw [Finset.mem_Icc] at hnot
  exact Set.mem_iUnion₂.mpr ⟨n, ⟨hp, by omega⟩, hx⟩

theorem div_half
    (H_overlap : ∀ (ψ : ℕ → ℝ), (∀ q : ℕ, 0 ≤ ψ q) → ∀ {q r : ℕ}, 0 < q → 0 < r → q ≠ r →
      MeasureTheory.volume (approxAddOrderOf UnitAddCircle q (ψ q / q) ∩
        approxAddOrderOf UnitAddCircle r (ψ r / r)) ≤ ENNReal.ofReal (8 * ψ q * ψ r))
    (H_le : ∀ (ψ : ℕ → ℝ), (∀ q : ℕ, 0 ≤ ψ q) → ∀ {q : ℕ}, 0 < q →
      MeasureTheory.volume (approxAddOrderOf UnitAddCircle q (ψ q / q)) ≤ ENNReal.ofReal (2 * ψ q))
    (H_ge : ∀ (ψ : ℕ → ℝ), (∀ q : ℕ, 0 ≤ ψ q) → ∀ {q : ℕ}, 0 < q → ψ q ≤ 1 / 2 →
      ENNReal.ofReal (2 * ψ q * (Nat.totient q : ℝ) / q) ≤
        MeasureTheory.volume (approxAddOrderOf UnitAddCircle q (ψ q / q)))
    (H_ce : ∀ (A : ℕ → Set UnitAddCircle), (∀ n, MeasurableSet (A n)) → ∀ (s : Finset ℕ),
      (∑ n ∈ s, (MeasureTheory.volume (A n)).toReal) ^ 2 ≤
        (MeasureTheory.volume (⋃ n ∈ s, A n)).toReal *
          ∑ n ∈ s, ∑ m ∈ s, (MeasureTheory.volume (A n ∩ A m)).toReal)
    (H_tot : ∃ c : ℝ, 0 < c ∧ ∀ ψ : ℕ → ℝ, (∀ q : ℕ, 0 ≤ ψ q) → Antitone ψ →
      ∀ N : ℕ, c * ∑ q ∈ Finset.Icc 1 N, ψ q ≤
        ∑ q ∈ Finset.Icc 1 N, ψ q * (Nat.totient q : ℝ) / (q : ℝ))
    (ψ : ℕ → ℝ) (hψ0 : ∀ q : ℕ, 0 ≤ ψ q) (hanti : Antitone ψ)
    (hdiv : ¬Summable (fun q : ℕ => ψ (q + 1))) :
    MeasureTheory.volume {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
      ∀ Q : ℕ, ∃ q : ℕ, q ≥ Q ∧ q ≥ 1 ∧ ∃ a : ℤ, |α - (a : ℝ) / (q : ℝ)| ≤ ψ q / (q : ℝ)} = 1 := by
  let f := fun n => min (ψ n) (1 / 2 : ℝ)
  let δ := fun n : ℕ => f n / n
  let A := fun n => approxAddOrderOf UnitAddCircle n (δ n)
  have hf (n : ℕ) : 0 ≤ f n := le_min (hψ0 n) (by norm_num)
  have hhalf (n : ℕ) : f n ≤ 1 / 2 := min_le_right _ _
  have ha : Antitone f := fun i j hij => min_le_min_right _ (hanti hij)
  obtain ⟨c, hc, hweight⟩ := H_tot
  have hfirst (N : ℕ) : 2 * c * (∑ n ∈ Finset.Icc 1 N, f n) ≤
      ∑ n ∈ Finset.Icc 1 N, (volume (A n)).toReal := by
    calc
      _ ≤ 2 * ∑ n ∈ Finset.Icc 1 N, f n * (Nat.totient n : ℝ) / n := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hweight f hf ha N) (by norm_num)
      _ = ∑ n ∈ Finset.Icc 1 N, 2 * f n * (Nat.totient n : ℝ) / n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun n hn =>
        (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
          (H_ge f hf (Finset.mem_Icc.mp hn).1 (hhalf n))
  have hd (n : ℕ) (hn : 0 < n) : (volume (A n)).toReal ≤ 2 * f n := by
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (H_le f hf hn)
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (hf n))] at he
  have ho (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (hnm : n ≠ m) :
      (volume (A n ∩ A m)).toReal ≤ 8 * f n * f m := by
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (H_overlap f hf hn hm hnm)
    rwa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) (hf n)) (hf m))] at he
  have hmeas (n : ℕ) : MeasurableSet (A n) := Metric.isOpen_thickening.measurableSet
  have hlim := div_limsup_measure δ _ (div_tail_bound f hf
    (div_sum_tendsto f hf (div_cap_not_summable ψ hdiv)) A c hc hfirst hd ho (H_ce A hmeas))
  have hz : Tendsto δ atTop (𝓝 0) := squeeze_zero
    (fun n => div_nonneg (hf n) (Nat.cast_nonneg n))
    (fun n => div_le_div_of_nonneg_right (hhalf n) (Nat.cast_nonneg n))
    (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ))
  apply div_real_measure
  apply (AddCircle.addWellApproximable_ae_empty_or_univ (T := 1) δ hz).resolve_left
  intro hempty
  rw [measure_eq_zero_iff_ae_notMem.mpr hempty] at hlim
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (by positivity : 0 < c ^ 2 / 4))) hlim

end Khinchin1924Aux
