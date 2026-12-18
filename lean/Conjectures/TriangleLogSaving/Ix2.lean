import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

theorem Conjectures.TriangleLogSaving.Ix2 : (∀ η : ℝ, 0 < η →
 ∃ N : ℕ, 1 ≤ N ∧ ∀ S : Set ℝ, MeasurableSet S →
 S ⊆ Set.Icc (1/100:ℝ) (1/50) → η ≤ (MeasureTheory.volume S).toReal →
 ∀ h ∈ Set.Icc (0:ℝ) (1/100),
 ∃ u v : ℕ → ℝ, (∀ j < N, u j ∈ S ∧ v j ∈ S) ∧
 (∑ j ∈ Finset.range N, (u j-v j)) = h ∧
 (∀ r ≤ N, |∑ j ∈ Finset.range r, (u j-v j)| ≤ 1/50)) := by
  intro η hη
  let K : ℕ := Nat.ceil ((1 / 50 : ℝ) / η) + 1
  let N : ℕ := K.factorial
  have hK1 : 1 ≤ K := by omega
  have hN1 : 1 ≤ N := Nat.factorial_pos K
  have hKN : K ≤ N := Nat.self_le_factorial K
  have hK_gt : (1 / 50 : ℝ) < ((K + 1 : ℕ) : ℝ) * η := by
    have hceil : (1 / 50 : ℝ) / η ≤ (Nat.ceil ((1 / 50 : ℝ) / η) : ℝ) :=
      Nat.le_ceil ((1 / 50 : ℝ) / η)
    have hlt : (1 / 50 : ℝ) / η < ((K + 1 : ℕ) : ℝ) := by
      have : (Nat.ceil ((1 / 50 : ℝ) / η) : ℝ) < ((K + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((1 / 50 : ℝ) / η) < K + 1)
      linarith
    exact (div_lt_iff₀ hη).mp hlt
  refine ⟨N, hN1, ?_⟩
  intro S hSm hSsub hSvol h hh
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  let δ : ℝ := h / (N : ℝ)
  have hδ0 : 0 ≤ δ := div_nonneg hh.1 (le_of_lt hN_pos)
  let T : ℕ → Set ℝ := fun j => (fun x : ℝ => x + (j : ℝ) * δ) '' S
  have hT_pre : ∀ j : ℕ, T j = (fun y : ℝ => y + (-(j : ℝ) * δ)) ⁻¹' S := by
    intro j
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [Set.mem_preimage, add_assoc] using hx
    · intro hy
      refine ⟨y + (-(j : ℝ) * δ), hy, ?_⟩
      ring
  have hT_meas : ∀ j : ℕ, MeasurableSet (T j) := by
    intro j
    rw [hT_pre j]
    exact hSm.preimage (measurable_id.add_const _)
  have hT_vol : ∀ j : ℕ, MeasureTheory.volume (T j) = MeasureTheory.volume S := by
    intro j
    rw [hT_pre j]
    exact MeasureTheory.measure_preimage_add_right MeasureTheory.volume (-(j : ℝ) * δ) S
  have hT_sub : ∀ j ∈ Finset.range (K + 1), T j ⊆ Set.Icc (1 / 100 : ℝ) (3 / 100) := by
    intro j hj y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hxI := hSsub hx
    have hjK : j ≤ K := by
      rw [Finset.mem_range] at hj
      omega
    have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans hjK hKN
    have hjδ_nonneg : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg j) hδ0
    have hjδ_le : (j : ℝ) * δ ≤ 1 / 100 := by
      have h1 : (j : ℝ) * δ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right hjN hδ0
      have h2 : (N : ℝ) * δ = h := by
        dsimp [δ]
        field_simp [hN_ne]
      linarith [hh.2]
    constructor <;> linarith [hxI.1, hxI.2]
  have hinter : ∃ i ∈ Finset.range (K + 1), ∃ j ∈ Finset.range (K + 1),
      i ≠ j ∧ (T i ∩ T j).Nonempty := by
    by_contra hnone
    push Not at hnone
    have hpd : (Finset.range (K + 1) : Set ℕ).PairwiseDisjoint T := by
      intro i hi j hj hij
      rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
      exact hnone i hi j hj hij
    have hvol_union :
        MeasureTheory.volume (⋃ j ∈ Finset.range (K + 1), T j) =
          ∑ j ∈ Finset.range (K + 1), MeasureTheory.volume (T j) :=
      MeasureTheory.measure_biUnion_finset hpd (fun j _ => hT_meas j)
    have hvol_le :
        MeasureTheory.volume (⋃ j ∈ Finset.range (K + 1), T j) ≤
          MeasureTheory.volume (Set.Icc (1 / 100 : ℝ) (3 / 100)) := by
      apply MeasureTheory.measure_mono
      intro y hy
      rcases Set.mem_iUnion₂.mp hy with ⟨j, hj, hyj⟩
      exact hT_sub j hj hyj
    have hvol_sum :
        ∑ j ∈ Finset.range (K + 1), MeasureTheory.volume (T j) =
          ((K + 1 : ℕ) : ENNReal) * MeasureTheory.volume S := by
      simp [hT_vol]
    have hIcc_vol :
        MeasureTheory.volume (Set.Icc (1 / 100 : ℝ) (3 / 100)) = ENNReal.ofReal (1 / 50) := by
      rw [Real.volume_Icc]
      norm_num
    have hS_ne_top : MeasureTheory.volume S ≠ ⊤ := by
      have hle : MeasureTheory.volume S ≤ MeasureTheory.volume (Set.Icc (1 / 100 : ℝ) (1 / 50)) :=
        MeasureTheory.measure_mono hSsub
      have hfin : MeasureTheory.volume (Set.Icc (1 / 100 : ℝ) (1 / 50)) ≠ ⊤ := by
        rw [Real.volume_Icc]
        simp
      exact ne_top_of_le_ne_top hfin hle
    have hineq_enn : ((K + 1 : ℕ) : ENNReal) * MeasureTheory.volume S ≤ ENNReal.ofReal (1 / 50) := by
      rw [← hvol_sum, ← hvol_union, ← hIcc_vol]
      exact hvol_le
    have hineq_real : ((K + 1 : ℕ) : ℝ) * (MeasureTheory.volume S).toReal ≤ 1 / 50 := by
      have hmono := ENNReal.toReal_mono (by simp : ENNReal.ofReal (1 / 50) ≠ ⊤) hineq_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by norm_num)] at hmono
      exact hmono
    have hmul_le : ((K + 1 : ℕ) : ℝ) * η ≤ ((K + 1 : ℕ) : ℝ) * (MeasureTheory.volume S).toReal :=
      mul_le_mul_of_nonneg_left hSvol (Nat.cast_nonneg _)
    linarith
  rcases hinter with ⟨i, hi, j, hj, hij, x, hxi, hxj⟩
  have hij_ord : ∃ i' j', i' < j' ∧ j' ≤ K ∧ (T i' ∩ T j').Nonempty := by
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, by omega, ⟨x, hxi, hxj⟩⟩
    · exact ⟨j, i, hgt, by omega, ⟨x, hxj, hxi⟩⟩
  rcases hij_ord with ⟨i', j', hlt, hj'K, y, hyi, hyj⟩
  rcases hyi with ⟨u, huS, hu_eq⟩
  rcases hyj with ⟨v, hvS, hv_eq⟩
  let d : ℕ := j' - i'
  have hd_pos : 1 ≤ d := by omega
  have hd_le : d ≤ K := by omega
  have huv : u - v = (d : ℝ) * δ := by
    have hd_cast : (d : ℝ) = (j' : ℝ) - (i' : ℝ) := by
      dsimp [d]
      exact Nat.cast_sub (le_of_lt hlt)
    rw [hd_cast]
    linarith
  have hdvd : d ∣ N := Nat.dvd_factorial hd_pos hd_le
  let q : ℕ := N / d
  have hqd : q * d = N := Nat.div_mul_cancel hdvd
  have hqN : q ≤ N := Nat.div_le_self N d
  let ufn : ℕ → ℝ := fun _ => u
  let vfn : ℕ → ℝ := fun idx => if idx < q then v else u
  refine ⟨ufn, vfn, ?_, ?_, ?_⟩
  · intro idx _
    dsimp [ufn, vfn]
    split_ifs
    · exact ⟨huS, hvS⟩
    · exact ⟨huS, huS⟩
  · have hsum : ∑ idx ∈ Finset.range N, (ufn idx - vfn idx) = (q : ℝ) * (u - v) := by
      have hterm : ∀ idx ∈ Finset.range N,
          ufn idx - vfn idx = if idx < q then u - v else 0 := by
        intro idx _
        dsimp [ufn, vfn]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : (Finset.range N).filter (fun idx => idx < q) = Finset.range q := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum, huv]
    dsimp [δ]
    have hqd_real : (q : ℝ) * (d : ℝ) = (N : ℝ) := by exact_mod_cast hqd
    calc
      (q : ℝ) * ((d : ℝ) * (h / (N : ℝ))) = ((q : ℝ) * (d : ℝ)) * (h / (N : ℝ)) := by ring
      _ = (N : ℝ) * (h / (N : ℝ)) := by rw [hqd_real]
      _ = h := by field_simp [hN_ne]
  · intro r hr
    have hsumr : ∑ idx ∈ Finset.range r, (ufn idx - vfn idx) = ((min r q : ℕ) : ℝ) * (u - v) := by
      have hterm : ∀ idx ∈ Finset.range r,
          ufn idx - vfn idx = if idx < q then u - v else 0 := by
        intro idx _
        dsimp [ufn, vfn]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : (Finset.range r).filter (fun idx => idx < q) = Finset.range (min r q) := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
      rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsumr, huv]
    have hnonneg : 0 ≤ ((min r q : ℕ) : ℝ) * ((d : ℝ) * δ) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hδ0)
    have hle_q : ((min r q : ℕ) : ℝ) * ((d : ℝ) * δ) ≤ (q : ℝ) * ((d : ℝ) * δ) := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast min_le_right r q
      · exact mul_nonneg (Nat.cast_nonneg _) hδ0
    have hq_eq : (q : ℝ) * ((d : ℝ) * δ) = h := by
      dsimp [δ]
      have hqd_real : (q : ℝ) * (d : ℝ) = (N : ℝ) := by exact_mod_cast hqd
      calc
        (q : ℝ) * ((d : ℝ) * (h / (N : ℝ))) = ((q : ℝ) * (d : ℝ)) * (h / (N : ℝ)) := by ring
        _ = (N : ℝ) * (h / (N : ℝ)) := by rw [hqd_real]
        _ = h := by field_simp [hN_ne]
    rw [abs_of_nonneg hnonneg]
    linarith [hh.2]
