import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Born
namespace KcShift95.Exceptional
open Finset MeasureTheory Classical KcSec10.Cells
noncomputable section
abbrev G3sum (H : ℕ) (Nr : ℝ) (k : ℕ) (lam : ℕ → ℝ) (T : ℕ → ℝ × ℝ) (Y : ℕ) (X : ℝ)
    (b d j : ℕ) (ξ ρ : ℝ) : ℂ :=
  ∑ a ∈ Born.Nb H Nr k lam T Y b, (KcThm114.varpi H k lam a:ℂ)*eC ((j:ℝ)*(T a).1*ξ/X)*
    eC ((((j*d*a:ℕ):ℤ):ℝ)*ρ)
theorem lemma1016_measure_gen (H : ℕ) (Nr : ℝ) (k : ℕ) (lam : ℕ → ℝ) (T : ℕ → ℝ × ℝ) (Y D : ℕ)
    (d₁ γ₀ X : ℝ) (c : ℕ) (hD : 1 ≤ D) (hL : 1 ≤ Real.log (H : ℝ)) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hmax : ∀ a ∈ KcThm26.AY H k lam Y, KcThm114.varpi H k lam a ≤ Δ)
    (hsum : ∑ a ∈ KcThm26.AY H k lam Y, KcThm114.varpi H k lam a ≤ 1) :
    volume.real (Set.Icc (0 : ℝ) 1 ∩ {ρ | ¬ Born.G3 H Nr k lam T Y D d₁ γ₀ X c ρ}) ≤
      ((G3divs H k lam Y D c).card : ℝ) * Real.log (H : ℝ) ^ (2 * K0of d₁) *
        (8 / deltaX H d₁ γ₀ + 1) * (Δ / (Real.log (H : ℝ) ^ (-(2 * K0of d₁))) ^ 2) := by
  set L := Real.log (H : ℝ)
  set ε := L ^ (-(2 * K0of d₁))
  have hε : 0 < ε := Real.rpow_pos_of_pos (by linarith) _
  set Bs := G3divs H k lam Y D c
  set Ls := Finset.Icc 1 ⌊L ^ (2 * K0of d₁)⌋₊
  set Js := Finset.range (⌊8 / deltaX H d₁ γ₀⌋₊ + 1)
  set I := Bs ×ˢ Ls ×ˢ Js
  set piece : ℕ × ℕ × ℕ → Set ℝ := fun t => Set.Icc (0 : ℝ) 1 ∩
    {ρ | ε < ‖G3sum H Nr k lam T Y X t.1 (c / t.1) t.2.1 (xiG H d₁ γ₀ t.2.2) ρ‖}
  set m := Δ / ε ^ 2
  have hm : 0 ≤ m := by positivity
  -- inclusion
  have hsub : Set.Icc (0 : ℝ) 1 ∩ {ρ | ¬ Born.G3 H Nr k lam T Y D d₁ γ₀ X c ρ} ⊆ ⋃ t ∈ I, piece t := by
    intro ρ ⟨hρ, hbad⟩
    simp only [Set.mem_ofPred_eq, Born.G3, not_forall, not_le] at hbad
    obtain ⟨b, hb, hbc, hD1, hD2, l, hl1, hl2, j, hj, hgt⟩ := hbad
    refine Set.mem_iUnion₂.mpr ⟨(b, l, j), ?_, ⟨hρ, hgt⟩⟩
    simp only [I, Bs, Ls, Js, G3divs, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_range]
    refine ⟨⟨hb, hbc, hD1, hD2⟩, ⟨hl1, Nat.le_floor hl2⟩, Nat.lt_succ_of_le (Nat.le_floor hj)⟩
  -- each piece
  have hpiece : ∀ t ∈ I, volume (piece t) ≤ ENNReal.ofReal m := by
    intro t ht
    simp only [I, Bs, G3divs, Finset.mem_product, Finset.mem_filter] at ht
    obtain ⟨⟨hb, _, hD1, _⟩, hl, _⟩ := ht
    have hl1 : 1 ≤ t.2.1 := (Finset.mem_Icc.mp hl).1
    have hd : 1 ≤ c / t.1 := le_trans hD hD1
    have hinj : Set.InjOn (fun a : ℕ => (((t.2.1 * (c / t.1) * a : ℕ) : ℤ))) (Born.Nb H Nr k lam T Y t.1) := by
      intro a _ a' _ h
      simp only [Nat.cast_inj] at h
      have hpos : 0 < t.2.1 * (c / t.1) := Nat.mul_pos hl1 hd
      exact Nat.eq_of_mul_eq_mul_left hpos h
    have hlv := large_values_measure (Born.Nb H Nr k lam T Y t.1)
      (fun a : ℕ => (((t.2.1 * (c / t.1) * a : ℕ) : ℤ))) hinj
      (fun a => (KcThm114.varpi H k lam a : ℂ) *
        eC ((t.2.1 : ℝ) * (T a).1 * xiG H d₁ γ₀ t.2.2 / X)) ε hε
    have hcoef : ∑ a ∈ Born.Nb H Nr k lam T Y t.1,
        ‖(KcThm114.varpi H k lam a : ℂ) * eC ((t.2.1 : ℝ) * (T a).1 * xiG H d₁ γ₀ t.2.2 / X)‖ ^ 2
          ≤ Δ := by
      have hNsub : Born.Nb H Nr k lam T Y t.1 ⊆ KcThm26.AY H k lam Y := by
        unfold Born.Nb; exact Finset.filter_subset _ _
      calc _ = ∑ a ∈ Born.Nb H Nr k lam T Y t.1, KcThm114.varpi H k lam a ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (varpi_nonneg _ _ _ _)]
        _ ≤ ∑ a ∈ Born.Nb H Nr k lam T Y t.1, Δ * KcThm114.varpi H k lam a := by
            refine Finset.sum_le_sum fun a ha => ?_
            have h0 := varpi_nonneg H k lam a
            have h1 := hmax a (hNsub ha)
            nlinarith
        _ = Δ * ∑ a ∈ Born.Nb H Nr k lam T Y t.1, KcThm114.varpi H k lam a := by rw [Finset.mul_sum]
        _ ≤ Δ * ∑ a ∈ KcThm26.AY H k lam Y, KcThm114.varpi H k lam a :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hNsub
              fun a _ _ => varpi_nonneg _ _ _ _) hΔ
        _ ≤ Δ * 1 := mul_le_mul_of_nonneg_left hsum hΔ
        _ = Δ := mul_one Δ
    have hreal : volume.real (piece t) ≤ m := by
      refine le_trans ?_ (div_le_div_of_nonneg_right hcoef (by positivity))
      exact hlv
    have hfin : volume (piece t) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (measure_mono Set.inter_subset_left)
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hreal
  have htot : volume (Set.Icc (0 : ℝ) 1 ∩ {ρ | ¬ Born.G3 H Nr k lam T Y D d₁ γ₀ X c ρ}) ≤
      ENNReal.ofReal ((I.card : ℝ) * m) := by
    calc _ ≤ volume (⋃ t ∈ I, piece t) := measure_mono hsub
      _ ≤ ∑ t ∈ I, volume (piece t) := measure_biUnion_finset_le I piece
      _ ≤ ∑ t ∈ I, ENNReal.ofReal m := Finset.sum_le_sum hpiece
      _ = ENNReal.ofReal ((I.card : ℝ) * m) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
  have hcard : (I.card : ℝ) ≤ (Bs.card : ℝ) * L ^ (2 * K0of d₁) * (8 / deltaX H d₁ γ₀ + 1) := by
    have hδ : 0 < deltaX H d₁ γ₀ := Real.rpow_pos_of_pos (by linarith) _
    simp only [I, Finset.card_product, Nat.cast_mul]
    have hLs : (Ls.card : ℝ) ≤ L ^ (2 * K0of d₁) := by
      simp only [Ls, Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.floor_le (Real.rpow_nonneg (by linarith) _)
    have hJs : (Js.card : ℝ) ≤ 8 / deltaX H d₁ γ₀ + 1 := by
      simp only [Js, Finset.card_range, Nat.cast_add, Nat.cast_one]
      have := Nat.floor_le (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 8) hδ))
      linarith
    have h0 : (0 : ℝ) ≤ Bs.card := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ Ls.card := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ Js.card := Nat.cast_nonneg _
    calc (Bs.card : ℝ) * ((Ls.card : ℝ) * (Js.card : ℝ))
        ≤ (Bs.card : ℝ) * (L ^ (2 * K0of d₁) * (8 / deltaX H d₁ γ₀ + 1)) := by
          apply mul_le_mul_of_nonneg_left _ h0
          exact mul_le_mul hLs hJs h2 (Real.rpow_nonneg (by linarith) _)
      _ = _ := by ring
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by
    have hδ : 0 < deltaX H d₁ γ₀ := Real.rpow_pos_of_pos (by linarith) _
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ L by linarith) (2 * K0of d₁)
    positivity) (htot.trans (ENNReal.ofReal_le_ofReal ?_))
  exact mul_le_mul_of_nonneg_right hcard hm

/-- **Lemma 10.16 (measure).**  With at most `2^k L^(kι)` divisors `b` and `ϖ ≤ 2 L^(-B)` on the
scale (the bound `Δ ≤ 2 L^(-B)` after (A.3)), the set of `ρ ∈ [0,1]` for which `c` and `ρ` fail
(G3) has measure at most `2^(k+5) L^(kι + 10K₀ + γ₀ + 3 - B)`. -/
theorem lemma1016_measure (H : ℕ) (Nr : ℝ) (k : ℕ) (lam : ℕ → ℝ) (T : ℕ → ℝ × ℝ) (Y D : ℕ)
    (d₁ γ₀ X ι B : ℝ) (hd₁ : 0 ≤ d₁) (hγ₀ : 0 ≤ γ₀) (c : ℕ) (hD : 1 ≤ D)
    (hL : 1 ≤ Real.log (H : ℝ))
    (hcard : ((G3divs H k lam Y D c).card : ℝ) ≤ 2 ^ k * Real.log (H : ℝ) ^ ((k : ℝ) * ι))
    (hmax : ∀ a ∈ KcThm26.AY H k lam Y, KcThm114.varpi H k lam a ≤ 2 * Real.log (H : ℝ) ^ (-B))
    (hsum : ∑ a ∈ KcThm26.AY H k lam Y, KcThm114.varpi H k lam a ≤ 1) :
    volume.real (Set.Icc (0 : ℝ) 1 ∩ {ρ | ¬ Born.G3 H Nr k lam T Y D d₁ γ₀ X c ρ}) ≤
      2 ^ (k + 5) * Real.log (H : ℝ) ^ ((k : ℝ) * ι + 10 * K0of d₁ + γ₀ + 3 - B) := by
  set L := Real.log (H : ℝ)
  have hL0 : 0 < L := by linarith
  set K := K0of d₁
  have hK : 0 ≤ K := by simp only [K, K0of]; linarith
  have hΔ : 0 ≤ 2 * L ^ (-B) := by positivity
  have hgen := lemma1016_measure_gen H Nr k lam T Y D d₁ γ₀ X c hD hL _ hΔ hmax hsum
  refine hgen.trans ?_
  set δ := deltaX H d₁ γ₀
  have hδ : 0 < δ := Real.rpow_pos_of_pos hL0 _
  have hδL : δ * L ^ (4 * K + γ₀ + 3) = 1 := by
    simp only [δ, deltaX]
    rw [← Real.rpow_add hL0]
    have : -4 * K0of d₁ - γ₀ - 3 + (4 * K + γ₀ + 3) = 0 := by simp only [K]; ring
    rw [this, Real.rpow_zero]
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have h8 : 8 / δ + 1 ≤ 9 * L ^ (4 * K + γ₀ + 3) := by
    have hinv : 1 / δ = L ^ (4 * K + γ₀ + 3) := by
      rw [div_eq_iff hδ.ne', mul_comm, hδL]
    have h1 : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    calc 8 / δ + 1 ≤ 8 / δ + 1 / δ := by linarith
      _ = 9 * (1 / δ) := by ring
      _ = _ := by rw [hinv]
  have hε : (L ^ (-(2 * K))) ^ 2 * L ^ (4 * K) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
    have : -(2 * K) * ((2 : ℕ) : ℝ) + 4 * K = 0 := by push_cast; ring
    rw [this, Real.rpow_zero]
  have hεpos : 0 < (L ^ (-(2 * K))) ^ 2 := by positivity
  have hdiv : 2 * L ^ (-B) / (L ^ (-(2 * K))) ^ 2 = 2 * L ^ (-B) * L ^ (4 * K) := by
    rw [div_eq_iff hεpos.ne']
    calc 2 * L ^ (-B) = 2 * L ^ (-B) * ((L ^ (-(2 * K))) ^ 2 * L ^ (4 * K)) := by rw [hε, mul_one]
      _ = _ := by ring
  have hexp : L ^ ((k : ℝ) * ι) * L ^ (2 * K) * L ^ (4 * K + γ₀ + 3) * L ^ (-B) * L ^ (4 * K) =
      L ^ ((k : ℝ) * ι + 10 * K + γ₀ + 3 - B) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1; ring
  rw [hdiv]
  have hA : 0 ≤ L ^ (2 * K) := by positivity
  have hB : 0 ≤ 2 * L ^ (-B) * L ^ (4 * K) := by positivity
  calc ((G3divs H k lam Y D c).card : ℝ) * L ^ (2 * K) * (8 / δ + 1) * (2 * L ^ (-B) * L ^ (4 * K))
      ≤ (2 ^ k * L ^ ((k : ℝ) * ι)) * L ^ (2 * K) * (9 * L ^ (4 * K + γ₀ + 3)) *
          (2 * L ^ (-B) * L ^ (4 * K)) := by
        gcongr
    _ = 18 * 2 ^ k * (L ^ ((k : ℝ) * ι) * L ^ (2 * K) * L ^ (4 * K + γ₀ + 3) * L ^ (-B) *
          L ^ (4 * K)) := by ring
    _ ≤ 2 ^ (k + 5) * L ^ ((k : ℝ) * ι + 10 * K + γ₀ + 3 - B) := by
        rw [hexp, pow_add]
        have : (0 : ℝ) ≤ 2 ^ k * L ^ ((k : ℝ) * ι + 10 * K + γ₀ + 3 - B) := by positivity
        nlinarith

end
end KcShift95.Exceptional
