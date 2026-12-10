import Conjectures.Goldbach.Polymath8bZhang2014BoundedPrimeGaps246.IrwinHallA
import Conjectures.Goldbach.Polymath8bZhang2014BoundedPrimeGaps246.SieveQ1

namespace Polymath246
noncomputable section
open Finset BigOperators


lemma blk4_Dsqf49_per_m_bound {Q R W : ℕ} {η0 M_F L : ℝ}
    (hQ : 100 ≤ Q) (hR2 : 2 ≤ R) (hη0_pos : 0 < η0) (hη0_le : η0 ≤ 1 / 10)
    (hL_nn : 0 ≤ L) (hG_bd : ∀ (m : Fin 50) (t : Fin 50 → ℝ), 0 ≤ GStep m t ∧ GStep m t ≤ M_F)
    (hbin_hi : ∀ q : ℕ, q < N_bin * Q → blk4_binWeight Q R (Rminus R) W q ≤ (1 + η0) * (delta_bin / (Q : ℝ)) * L)
    (Cmu : ℕ → ℝ) (hCmu_bd : ∀ mu : ℕ, |(1 / ((Q : ℝ) ^ 49)) *
      (∑ r ∈ Finset.range Q, (irwinHallCount 49 Q (mu * Q + r) : ℝ)) - muBSpline 49 0 mu| ≤ Cmu mu / (Q : ℝ))
    (C_ih_sum C_bdry : ℝ)
    (hC_ih_eq : C_ih_sum = ∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ) ^ 2) * ∑ mu ∈ Finset.range 49,
      if mu ≤ n then (dConv 49 (n - mu) : ℝ) * Cmu mu else 0)
    (hC_ih_nn : 0 ≤ C_ih_sum)
    (hC_bdry_eq : C_bdry = M_F ^ 2 * ((N_bin : ℝ) ^ 49) * 49)
    (hC_bdry_nn : 0 ≤ C_bdry)
    (m : Fin 50) :
    Dsqf49 R W m ≤
      ((1 + η0) ^ 49 * (delta_bin ^ 49) *
        (∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ) ^ 2) * W49Exact0 n) +
       ((11 / 10 : ℝ) ^ 49) * (delta_bin ^ 49) * (C_ih_sum + C_bdry) / (Q : ℝ)) * L ^ 49 := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hdb_pos : 0 < delta_bin := blk4_delta_bin_pos
  unfold Dsqf49
  let proj : (Fin 50 → ℕ) → (Fin 49 → ℕ) := fun a j => a (m.succAbove j)
  let f49 : (Fin 49 → ℕ) → ℝ := fun b =>
    (hStep (∑ j : Fin 49, Real.log (b j : ℝ) / Real.log (R : ℝ)) *
      ∏ j : Fin 49, gStep (Real.log (b j : ℝ) / Real.log (R : ℝ))) ^ 2 /
    (∏ j : Fin 49, ((b j).totient : ℝ))
  have hinj : Set.InjOn proj ↑(TminusM R W m) := by
    intro a1 ha1 a2 ha2 heq
    have h1m : a1 m = 1 := (mem_filter.mp (Finset.mem_coe.mp ha1)).2
    have h2m : a2 m = 1 := (mem_filter.mp (Finset.mem_coe.mp ha2)).2
    funext i
    by_cases hi : i = m
    · subst hi; rw [h1m, h2m]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact congrFun heq j
  have hterm_eq : ∀ a ∈ TminusM R W m,
      (GStep m (tOf R a)) ^ 2 / (∏ i : Fin 50, ((a i).totient : ℝ)) = f49 (proj a) := by
    intro a ha
    have ham : a m = 1 := (mem_filter.mp ha).2
    have hG_eq : GStep m (tOf R a) =
        hStep (∑ j : Fin 49, Real.log (proj a j : ℝ) / Real.log (R : ℝ)) *
        ∏ j : Fin 49, gStep (Real.log (proj a j : ℝ) / Real.log (R : ℝ)) := by
      unfold GStep
      have hsum_er : (∑ j ∈ (Finset.univ : Finset (Fin 50)).erase m, tOf R a j) =
          ∑ j : Fin 49, Real.log (proj a j : ℝ) / Real.log (R : ℝ) := by
        have h1 := Fin.sum_univ_succAbove (fun i => tOf R a i) m
        have h2 := Finset.add_sum_erase Finset.univ (fun i => tOf R a i) (mem_univ m)
        have h3 : (∑ j : Fin 49, tOf R a (m.succAbove j)) =
            ∑ j : Fin 49, Real.log (proj a j : ℝ) / Real.log (R : ℝ) := rfl
        linarith only [h1, h2, h3]
      have hprod_er : (∏ j ∈ (Finset.univ : Finset (Fin 50)).erase m, gStep (tOf R a j)) =
          ∏ j : Fin 49, gStep (Real.log (proj a j : ℝ) / Real.log (R : ℝ)) := by
        have hset : (Finset.univ : Finset (Fin 50)).erase m = Finset.univ.image m.succAbove := by
          ext i; simp only [mem_erase, mem_univ, and_true, mem_image, true_and]
          exact ⟨fun hne => Fin.exists_succAbove_eq hne, fun ⟨j, hj⟩ => hj ▸ m.succAbove_ne j⟩
        rw [hset, Finset.prod_image (fun _ _ _ _ h => Fin.succAbove_right_injective h)]
        rfl
      rw [hsum_er, hprod_er]
    have htot_eq : (∏ i : Fin 50, ((a i).totient : ℝ)) = ∏ j : Fin 49, ((proj a j).totient : ℝ) := by
      rw [Fin.prod_univ_succAbove (fun i => ((a i).totient : ℝ)) m, ham, Nat.totient_one, Nat.cast_one, one_mul]
    dsimp only [f49]
    rw [hG_eq, htot_eq]
  have hsub_box : (TminusM R W m).image proj ⊆ TZPS.SqfTupleBox 49 (Rminus R) W := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    have hab := TZPS.mem_SqfTupleBox_iff.mp (mem_filter.mp (mem_filter.mp ha).1).1
    exact TZPS.mem_SqfTupleBox_iff.mpr fun j => hab (m.succAbove j)
  have hstep1 : (∑ a ∈ TminusM R W m, (GStep m (tOf R a)) ^ 2 / (∏ i : Fin 50, ((a i).totient : ℝ))) ≤
      ∑ b ∈ (TZPS.SqfTupleBox 49 (Rminus R) W).filter (fun b => ∀ j : Fin 49, qbin Q R (b j) < N_bin * Q),
        f49 b := by
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_image hinj]
    have hle_box : (∑ b ∈ (TminusM R W m).image proj, f49 b) ≤
        ∑ b ∈ TZPS.SqfTupleBox 49 (Rminus R) W, f49 b :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_box fun _ _ _ => by dsimp only [f49]; positivity
    have hfilt_eq : (∑ b ∈ TZPS.SqfTupleBox 49 (Rminus R) W, f49 b) =
        ∑ b ∈ (TZPS.SqfTupleBox 49 (Rminus R) W).filter (fun b => ∀ j : Fin 49, qbin Q R (b j) < N_bin * Q),
          f49 b := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnot => ?_
      have hex_ge : ∃ j : Fin 49, N_bin * Q ≤ qbin Q R (b j) := by
        by_contra hall
        push Not at hall
        exact hnot (mem_filter.mpr ⟨hb, hall⟩)
      obtain ⟨j0, hj0⟩ := hex_ge
      have hb1 := (TZPS.mem_SqfTupleBox_iff.mp hb j0).1
      have hg0 := blk4_gStep_eq_zero_of_qbin_ge (by omega) hR2 hb1 hj0
      have hprod0 : (∏ j : Fin 49, gStep (Real.log (b j : ℝ) / Real.log (R : ℝ))) = 0 :=
        Finset.prod_eq_zero (mem_univ j0) hg0
      dsimp only [f49]
      rw [hprod0, mul_zero, zero_pow (by norm_num), zero_div]
    linarith only [hle_box, hfilt_eq]
  set QBox49 := Fintype.piFinset (fun _ : Fin 49 => Finset.range (N_bin * Q))
  let qVal : (Fin 49 → ℕ) → ℝ := fun q =>
    if Q - 49 ≤ (∑ j : Fin 49, q j % Q) % Q then M_F ^ 2
    else
      let n := (∑ j : Fin 49, q j / Q) + (∑ j : Fin 49, q j % Q) / Q
      if n < N_bin then ((hPolyNat n : ℝ) ^ 2) * ∏ j : Fin 49, (g2Fn (q j / Q) : ℝ) else 0
  have hqVal_nn : ∀ q, 0 ≤ qVal q := fun q => by dsimp only [qVal]; split_ifs <;> positivity
  have hfiber_bd : ∀ q ∈ QBox49,
      (∑ b ∈ (TZPS.SqfTupleBox 49 (Rminus R) W).filter (fun b => ∀ j : Fin 49, qbin Q R (b j) = q j), f49 b) ≤
      qVal q * (((1 + η0) * (delta_bin / (Q : ℝ)) * L) ^ 49) := by
    intro q hq
    have hq_lt : ∀ j : Fin 49, q j < N_bin * Q := fun j => mem_range.mp (Fintype.mem_piFinset.mp hq j)
    have hpt_le : ∀ b ∈ (TZPS.SqfTupleBox 49 (Rminus R) W).filter (fun b => ∀ j : Fin 49, qbin Q R (b j) = q j),
        f49 b ≤ qVal q / (∏ j : Fin 49, ((b j).totient : ℝ)) := by
      intro b hb
      have hb1 := mem_filter.mp hb
      have hb_box := TZPS.mem_SqfTupleBox_iff.mp hb1.1
      have hbq := hb1.2
      refine div_le_div_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ => Nat.cast_nonneg _)
      by_cases hbdry : Q - 49 ≤ (∑ j : Fin 49, q j % Q) % Q
      · dsimp only [qVal]; simp only [hbdry, ↓reduceIte]
        let t50 : Fin 50 → ℝ := fun i =>
          if hi : i = m then 0
          else Real.log (b (Classical.choose (Fin.exists_succAbove_eq hi)) : ℝ) / Real.log (R : ℝ)
        have hG_eq : hStep (∑ j : Fin 49, Real.log (b j : ℝ) / Real.log (R : ℝ)) *
            ∏ j : Fin 49, gStep (Real.log (b j : ℝ) / Real.log (R : ℝ)) = GStep m t50 := by
          unfold GStep
          have hchoose : ∀ j : Fin 49, t50 (m.succAbove j) = Real.log (b j : ℝ) / Real.log (R : ℝ) := by
            intro j
            have hne : m.succAbove j ≠ m := m.succAbove_ne j
            dsimp only [t50]; simp only [hne, ↓reduceDIte]
            rw [Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))]
          have hsum_er : (∑ i ∈ (Finset.univ : Finset (Fin 50)).erase m, t50 i) =
              ∑ j : Fin 49, Real.log (b j : ℝ) / Real.log (R : ℝ) := by
            have h1 := Fin.sum_univ_succAbove t50 m
            have h2 := Finset.add_sum_erase Finset.univ t50 (mem_univ m)
            have h3 : t50 m = 0 := by simp [t50]
            have h4 : (∑ j : Fin 49, t50 (m.succAbove j)) =
                ∑ j : Fin 49, Real.log (b j : ℝ) / Real.log (R : ℝ) :=
              Finset.sum_congr rfl fun j _ => hchoose j
            linarith only [h1, h2, h3, h4]
          have hprod_er : (∏ i ∈ (Finset.univ : Finset (Fin 50)).erase m, gStep (t50 i)) =
              ∏ j : Fin 49, gStep (Real.log (b j : ℝ) / Real.log (R : ℝ)) := by
            have hset : (Finset.univ : Finset (Fin 50)).erase m = Finset.univ.image m.succAbove := by
              ext i; simp only [mem_erase, mem_univ, and_true, mem_image, true_and]
              exact ⟨fun hne => Fin.exists_succAbove_eq hne, fun ⟨j, hj⟩ => hj ▸ m.succAbove_ne j⟩
            rw [hset, Finset.prod_image (fun _ _ _ _ h => Fin.succAbove_right_injective h)]
            exact Finset.prod_congr rfl fun j _ => by rw [hchoose j]
          rw [hsum_er, hprod_er]
        rw [hG_eq]
        have hbd := hG_bd m t50
        exact pow_le_pow_left₀ hbd.1 hbd.2 2
      · dsimp only [qVal]; simp only [hbdry, ↓reduceIte]
        set n := (∑ j : Fin 49, q j / Q) + (∑ j : Fin 49, q j % Q) / Q
        have hsum_q : (∑ j : Fin 49, q j) = n * Q + (∑ j : Fin 49, q j % Q) % Q := by
          have h1 : (∑ j : Fin 49, q j) = (∑ j : Fin 49, q j / Q) * Q + ∑ j : Fin 49, q j % Q := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            have := Nat.div_add_mod (q j) Q; linarith
          have h2 := Nat.div_add_mod (∑ j : Fin 49, q j % Q) Q
          dsimp only [n]
          rw [Nat.add_mul]
          linarith
        have hprod_g : (∏ j : Fin 49, gStep (Real.log (b j : ℝ) / Real.log (R : ℝ))) ^ 2 =
            ∏ j : Fin 49, (g2Fn (q j / Q) : ℝ) := by
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [blk4_gStep_of_qbin (by omega) hR2 (hb_box j).1 (hbq j) (hq_lt j)]
          unfold g2Fn; push_cast; ring
        by_cases hn : n < N_bin
        · simp only [hn, ↓reduceIte]
          have hh_eq := blk4_hStep_of_sum_qbin (Finset.univ : Finset (Fin 49)) Finset.univ_nonempty
            (by omega) hR2 hn b (fun j _ => (hb_box j).1) q (fun j _ => hbq j)
            (by rw [hsum_q]; exact Nat.le_add_right _ _)
            (by
              have hcard49 : (Finset.univ : Finset (Fin 49)).card = 49 := by simp
              have hrhs : (n + 1) * Q = n * Q + Q := by ring
              rw [hcard49, hsum_q, hrhs]
              omega)
          rw [mul_pow, hh_eq, hprod_g]
        · simp only [hn, ↓reduceIte]
          have hh0 := blk4_hStep_eq_zero_of_sum_qbin_ge (Finset.univ : Finset (Fin 49))
            (by omega) hR2 b (fun j _ => (hb_box j).1) q (fun j _ => hbq j)
            (by
              have hle : N_bin * Q ≤ n * Q := Nat.mul_le_mul_right Q (by omega)
              rw [hsum_q]; omega)
          rw [hh0, zero_mul, zero_pow (by norm_num)]
    have hsum_le := Finset.sum_le_sum hpt_le
    have hfactor : (∑ b ∈ (TZPS.SqfTupleBox 49 (Rminus R) W).filter (fun b => ∀ j : Fin 49, qbin Q R (b j) = q j),
          qVal q / (∏ j : Fin 49, ((b j).totient : ℝ))) =
        qVal q * ∏ j : Fin 49, blk4_binWeight Q R (Rminus R) W (q j) := by
      have hpi_eq : (TZPS.SqfTupleBox 49 (Rminus R) W).filter (fun b => ∀ j : Fin 49, qbin Q R (b j) = q j) =
          Fintype.piFinset (fun j : Fin 49 => (TZPS.CoordSqf (Rminus R) W).filter (fun d => qbin Q R d = q j)) := by
        ext b; simp only [TZPS.SqfTupleBox, mem_filter, Fintype.mem_piFinset]
        exact ⟨fun ⟨h1, h2⟩ j => ⟨h1 j, h2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩
      rw [hpi_eq]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.mul_sum]
      have hprod_sum : (∑ b ∈ Fintype.piFinset (fun j : Fin 49 => (TZPS.CoordSqf (Rminus R) W).filter (fun d => qbin Q R d = q j)),
            (∏ j : Fin 49, ((b j).totient : ℝ))⁻¹) =
          ∏ j : Fin 49, blk4_binWeight Q R (Rminus R) W (q j) := by
        simp_rw [← Finset.prod_inv_distrib, ← one_div]
        rw [← Finset.prod_univ_sum (t := fun j : Fin 49 => (TZPS.CoordSqf (Rminus R) W).filter (fun d => qbin Q R d = q j))
          (f := fun (_ : Fin 49) (d : ℕ) => (1 : ℝ) / (d.totient : ℝ))]
        rfl
      rw [hprod_sum]
    have hprod_le : (∏ j : Fin 49, blk4_binWeight Q R (Rminus R) W (q j)) ≤
        ((1 + η0) * (delta_bin / (Q : ℝ)) * L) ^ 49 := by
      have h1 := TZPS.prod_le_prod_nonneg
        (s := (Finset.univ : Finset (Fin 49)))
        (f := fun j => blk4_binWeight Q R (Rminus R) W (q j))
        (g := fun _ => (1 + η0) * (delta_bin / (Q : ℝ)) * L)
        (fun j _ => Finset.sum_nonneg fun _ _ => by positivity)
        (fun j _ => hbin_hi (q j) (hq_lt j))
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h1
    exact hsum_le.trans (hfactor ▸ mul_le_mul_of_nonneg_left hprod_le (hqVal_nn q))
  have hpart : (∑ b ∈ (TZPS.SqfTupleBox 49 (Rminus R) W).filter (fun b => ∀ j : Fin 49, qbin Q R (b j) < N_bin * Q), f49 b) =
      ∑ q ∈ QBox49, ∑ b ∈ (TZPS.SqfTupleBox 49 (Rminus R) W).filter (fun b => ∀ j : Fin 49, qbin Q R (b j) = q j), f49 b := by
    have hmaps : ∀ b ∈ (TZPS.SqfTupleBox 49 (Rminus R) W).filter (fun b => ∀ j : Fin 49, qbin Q R (b j) < N_bin * Q),
        (fun j => qbin Q R (b j)) ∈ QBox49 := fun b hb =>
      Fintype.mem_piFinset.mpr fun j => mem_range.mpr ((mem_filter.mp hb).2 j)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun q hq => ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext b; simp only [mem_filter]
    constructor
    · rintro ⟨⟨hb, _⟩, hfun⟩; exact ⟨hb, fun j => congrFun hfun j⟩
    · rintro ⟨hb, hall⟩
      exact ⟨⟨hb, fun j => hall j ▸ mem_range.mp (Fintype.mem_piFinset.mp hq j)⟩, funext hall⟩
  have hstep2 : (∑ a ∈ TminusM R W m, (GStep m (tOf R a)) ^ 2 / (∏ i : Fin 50, ((a i).totient : ℝ))) ≤
      ((1 + η0) ^ 49 * (delta_bin ^ 49) * ((1 / ((Q : ℝ) ^ 49)) * ∑ q ∈ QBox49, qVal q)) * L ^ 49 := by
    have h1 := hstep1.trans (hpart ▸ (Finset.sum_le_sum hfiber_bd))
    rw [← Finset.sum_mul] at h1
    have hre : (∑ q ∈ QBox49, qVal q) * (((1 + η0) * (delta_bin / (Q : ℝ)) * L) ^ 49) =
        ((1 + η0) ^ 49 * (delta_bin ^ 49) * ((1 / ((Q : ℝ) ^ 49)) * ∑ q ∈ QBox49, qVal q)) * L ^ 49 := by
      rw [mul_pow, mul_pow, div_pow]; ring
    linarith only [h1, hre]
  -- Split ∑ q ∈ QBox49, qVal q into Main + Boundary
  let mainVal : (Fin 49 → ℕ) → ℝ := fun q =>
    let n := (∑ j : Fin 49, q j / Q) + (∑ j : Fin 49, q j % Q) / Q
    if n < N_bin then ((hPolyNat n : ℝ) ^ 2) * ∏ j : Fin 49, (g2Fn (q j / Q) : ℝ) else 0
  let bdryVal : (Fin 49 → ℕ) → ℝ := fun q =>
    if Q - 49 ≤ (∑ j : Fin 49, q j % Q) % Q then M_F ^ 2 else 0
  have hpt_split : ∀ q ∈ QBox49, qVal q ≤ mainVal q + bdryVal q := by
    intro q _
    dsimp only [qVal, mainVal, bdryVal]
    split_ifs
    · have h0 : (0 : ℝ) ≤ ((hPolyNat (∑ j : Fin 49, q j / Q + (∑ j : Fin 49, q j % Q) / Q) : ℝ) ^ 2) *
          ∏ j : Fin 49, (g2Fn (q j / Q) : ℝ) := by positivity
      linarith only [h0]
    · linarith
    · linarith
    · linarith
  have hsplit_le := (Finset.sum_le_sum hpt_split).trans_eq (Finset.sum_add_distrib)
  have hmain_eq : (∑ q ∈ QBox49, mainVal q) =
      ∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ) ^ 2) *
        ∑ mu ∈ Finset.range 49,
          if mu ≤ n then
            (dConv 49 (n - mu) : ℝ) * ∑ r0 ∈ Finset.range Q, (irwinHallCount 49 Q (mu * Q + r0) : ℝ)
          else 0 := by
    have hbij := blk4_sum_QBox_bij 49 Q (by omega) (fun p =>
      if (∑ j : Fin 49, p.1 j) + (∑ j : Fin 49, p.2 j) / Q < N_bin then
        ((hPolyNat ((∑ j : Fin 49, p.1 j) + (∑ j : Fin 49, p.2 j) / Q) : ℝ) ^ 2) *
          ∏ j : Fin 49, (g2Fn (p.1 j) : ℝ)
      else 0)
    have hgen := blk4_sum_ABox_RBox_general 49 Q (by omega) (by omega) (fun n _ => ((hPolyNat n : ℝ) ^ 2))
    have heq : (∑ q ∈ QBox49, mainVal q) =
        ∑ n ∈ Finset.range N_bin, ∑ mu ∈ Finset.range 49,
          if mu ≤ n then
            (dConv 49 (n - mu) : ℝ) * ∑ r0 ∈ Finset.range Q, ((hPolyNat n : ℝ) ^ 2) * (irwinHallCount 49 Q (mu * Q + r0) : ℝ)
          else 0 := hbij.trans hgen
    rw [heq]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun mu _ => ?_
    split_ifs
    · rw [← Finset.mul_sum]; ring
    · ring
  have hbdry_eq : (∑ q ∈ QBox49, bdryVal q) = C_bdry * (Q : ℝ) ^ 48 := by
    have hbij := blk4_sum_QBox_bij 49 Q (by omega) (fun p =>
      if Q - 49 ≤ (∑ j : Fin 49, p.2 j) % Q then M_F ^ 2 else 0)
    change (∑ q ∈ Fintype.piFinset (fun _ : Fin 49 => Finset.range (N_bin * Q)), _) = _
    rw [hbij, Finset.sum_product]
    have hinner : ∀ a ∈ Fintype.piFinset (fun _ : Fin 49 => Finset.range N_bin),
        (∑ r ∈ Fintype.piFinset (fun _ : Fin 49 => Finset.range Q),
          if Q - 49 ≤ (∑ j : Fin 49, r j) % Q then M_F ^ 2 else 0) =
        (49 * (Q : ℝ) ^ 48) * M_F ^ 2 := by
      intro _ _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc := blk4_card_mod_tail 49 Q 49 (by omega) (by omega) (by omega)
      have hcR : (((Fintype.piFinset (fun _ : Fin 49 => Finset.range Q)).filter
          (fun r => Q - 49 ≤ (∑ j : Fin 49, r j) % Q)).card : ℝ) = 49 * (Q : ℝ) ^ 48 := by
        exact_mod_cast hc
      rw [hcR]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    have hcardA : ((Fintype.piFinset (fun _ : Fin 49 => Finset.range N_bin)).card : ℝ) = (N_bin : ℝ) ^ 49 := by
      rw [Fintype.card_piFinset_const, Finset.card_range, Nat.cast_pow]
    rw [hcardA, hC_bdry_eq]; ring
  -- Apply irwinHall_moment_limit to main term
  have hmain_ih : (1 / ((Q : ℝ) ^ 49)) *
        (∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ) ^ 2) *
          ∑ mu ∈ Finset.range 49,
            if mu ≤ n then
              (dConv 49 (n - mu) : ℝ) * ∑ r0 ∈ Finset.range Q, (irwinHallCount 49 Q (mu * Q + r0) : ℝ)
            else 0) ≤
      (∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ) ^ 2) * W49Exact0 n) + C_ih_sum / (Q : ℝ) := by
    rw [Finset.mul_sum]
    have hC_div : C_ih_sum / (Q : ℝ) = ∑ n ∈ Finset.range N_bin,
        (((hPolyNat n : ℝ) ^ 2) * ∑ mu ∈ Finset.range 49,
          if mu ≤ n then (dConv 49 (n - mu) : ℝ) * Cmu mu else 0) / (Q : ℝ) := by
      rw [hC_ih_eq, Finset.sum_div]
    rw [hC_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    unfold W49Exact0
    rw [mul_div_assoc, ← mul_add]
    have hre_l : (1 / ((Q : ℝ) ^ 49)) * (((hPolyNat n : ℝ) ^ 2) *
        ∑ mu ∈ Finset.range 49,
          if mu ≤ n then (dConv 49 (n - mu) : ℝ) * ∑ r0 ∈ Finset.range Q, (irwinHallCount 49 Q (mu * Q + r0) : ℝ) else 0) =
        ((hPolyNat n : ℝ) ^ 2) *
          ∑ mu ∈ Finset.range 49,
            if mu ≤ n then (dConv 49 (n - mu) : ℝ) * ((1 / ((Q : ℝ) ^ 49)) * ∑ r0 ∈ Finset.range Q, (irwinHallCount 49 Q (mu * Q + r0) : ℝ)) else 0 := by
      rw [mul_left_comm, Finset.mul_sum]
      exact congrArg (fun x => ((hPolyNat n : ℝ) ^ 2) * x)
        (Finset.sum_congr rfl fun mu _ => by split_ifs <;> ring)
    rw [hre_l]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun mu _ => ?_
    split_ifs with hmu
    · have hbd := (abs_le.mp (hCmu_bd mu)).2
      have hle : (1 / ((Q : ℝ) ^ 49)) * ∑ r0 ∈ Finset.range Q, (irwinHallCount 49 Q (mu * Q + r0) : ℝ) ≤
          muBSpline 49 0 mu + Cmu mu / (Q : ℝ) := by linarith only [hbd]
      have hm := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (dConv 49 (n - mu)))
      have hre : (dConv 49 (n - mu) : ℝ) * (muBSpline 49 0 mu + Cmu mu / (Q : ℝ)) =
          (dConv 49 (n - mu) : ℝ) * muBSpline 49 0 mu + (dConv 49 (n - mu) : ℝ) * Cmu mu / (Q : ℝ) := by ring
      linarith only [hm, hre]
    · simp
  have hQ49_le : (1 / ((Q : ℝ) ^ 49)) * ∑ q ∈ QBox49, qVal q ≤
      (∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ) ^ 2) * W49Exact0 n) + (C_ih_sum + C_bdry) / (Q : ℝ) := by
    have hQBox_split : (∑ q ∈ QBox49, qVal q) ≤
        (∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ) ^ 2) *
          ∑ mu ∈ Finset.range 49,
            if mu ≤ n then
              (dConv 49 (n - mu) : ℝ) * ∑ r0 ∈ Finset.range Q, (irwinHallCount 49 Q (mu * Q + r0) : ℝ)
            else 0) + C_bdry * (Q : ℝ) ^ 48 := by linarith only [hsplit_le, hmain_eq, hbdry_eq]
    have h1 := mul_le_mul_of_nonneg_left hQBox_split (by positivity : (0 : ℝ) ≤ 1 / ((Q : ℝ) ^ 49))
    have hbdry_simp : (1 / ((Q : ℝ) ^ 49)) * (C_bdry * (Q : ℝ) ^ 48) = C_bdry / (Q : ℝ) := by
      rw [show (Q : ℝ) ^ 49 = (Q : ℝ) ^ 48 * (Q : ℝ) by ring]
      field_simp [(pow_pos hQ_pos 48).ne', hQ_pos.ne']
    rw [mul_add, hbdry_simp] at h1
    have hadd : C_ih_sum / (Q : ℝ) + C_bdry / (Q : ℝ) = (C_ih_sum + C_bdry) / (Q : ℝ) := by ring
    linarith only [h1, hmain_ih, hadd]
  have h11 : (1 + η0) ^ 49 ≤ (11 / 10 : ℝ) ^ 49 :=
    pow_le_pow_left₀ (by linarith only [hη0_pos]) (by linarith only [hη0_le]) 49
  have hcoeff_le : (1 + η0) ^ 49 * (delta_bin ^ 49) * ((1 / ((Q : ℝ) ^ 49)) * ∑ q ∈ QBox49, qVal q) ≤
      (1 + η0) ^ 49 * (delta_bin ^ 49) * (∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ) ^ 2) * W49Exact0 n) +
      ((11 / 10 : ℝ) ^ 49) * (delta_bin ^ 49) * (C_ih_sum + C_bdry) / (Q : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hQ49_le (by positivity : 0 ≤ (1 + η0) ^ 49 * (delta_bin ^ 49))
    have herr_mono : (1 + η0) ^ 49 * (delta_bin ^ 49) * ((C_ih_sum + C_bdry) / (Q : ℝ)) ≤
        ((11 / 10 : ℝ) ^ 49) * (delta_bin ^ 49) * (C_ih_sum + C_bdry) / (Q : ℝ) := by
      have hnn : 0 ≤ (delta_bin ^ 49) * ((C_ih_sum + C_bdry) / (Q : ℝ)) := by positivity
      have h := mul_le_mul_of_nonneg_right h11 hnn
      have hre1 : (1 + η0) ^ 49 * (delta_bin ^ 49 * ((C_ih_sum + C_bdry) / (Q : ℝ))) =
          (1 + η0) ^ 49 * (delta_bin ^ 49) * ((C_ih_sum + C_bdry) / (Q : ℝ)) := by ring
      have hre2 : (11 / 10 : ℝ) ^ 49 * (delta_bin ^ 49 * ((C_ih_sum + C_bdry) / (Q : ℝ))) =
          ((11 / 10 : ℝ) ^ 49) * (delta_bin ^ 49) * (C_ih_sum + C_bdry) / (Q : ℝ) := by ring
      linarith only [h, hre1, hre2]
    rw [mul_add] at hm
    linarith only [hm, herr_mono]
  exact hstep2.trans (mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg hL_nn 49))

/-- Symbolic Q-grid upper bound on sum_m Dsqf49 in terms of DenExact. -/
theorem Dsqf49_sum_upper_bound :
    ∃ C_Q : ℝ, 0 < C_Q ∧
      ∀ (Q : ℕ), 100 ≤ Q →
        ∀ (η0 : ℝ), 0 < η0 → η0 ≤ 1 / 10 →
          ∀ (W : ℕ), 1 ≤ W →
            ∃ R0 : ℕ, 2 ≤ R0 ∧
              ∀ (R : ℕ), R0 ≤ R →
                (∑ m : Fin 50, Dsqf49 R W m) ≤
                  (((1 + η0) ^ 49) * DenExact + C_Q / (Q : ℝ)) *
                    (((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) ^ 49 := by
  obtain ⟨M_F, hMF, _hF_bd, hG_bd⟩ := FStep_nonneg_and_le
  have hex_ih : ∀ mu : ℕ, ∃ Cmu : ℝ, 0 < Cmu ∧ ∀ Q : ℕ, 1 ≤ Q →
      |(1 / ((Q : ℝ) ^ 49)) * (∑ r ∈ Finset.range Q, (irwinHallCount 49 Q (mu * Q + r) : ℝ)) -
        muBSpline 49 0 mu| ≤ Cmu / (Q : ℝ) := by
    intro mu
    obtain ⟨Cmu, hCmu, hbd⟩ := irwinHall_moment_limit 49 0 mu (by omega)
    refine ⟨Cmu, hCmu, fun Q hQ => ?_⟩
    simpa only [add_zero, pow_zero, one_mul] using hbd Q hQ
  choose Cmu hCmu_pos hCmu_bd using hex_ih
  set C_ih_sum : ℝ := freezeReal (∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ) ^ 2) * ∑ mu ∈ Finset.range 49,
        if mu ≤ n then (dConv 49 (n - mu) : ℝ) * Cmu mu else 0)
  have hC_ih_eq : C_ih_sum = ∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ) ^ 2) * ∑ mu ∈ Finset.range 49,
        if mu ≤ n then (dConv 49 (n - mu) : ℝ) * Cmu mu else 0 := freezeReal_eq _
  have hC_ih_nn : 0 ≤ C_ih_sum := by
    rw [hC_ih_eq]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun mu _ => by split_ifs; exact mul_nonneg (Nat.cast_nonneg _) (hCmu_pos mu).le; exact le_rfl)
  set C_bdry : ℝ := freezeReal (M_F ^ 2 * ((N_bin : ℝ) ^ 49) * 49)
  have hC_bdry_eq : C_bdry = M_F ^ 2 * ((N_bin : ℝ) ^ 49) * 49 := freezeReal_eq _
  have hC_bdry_nn : 0 ≤ C_bdry := by rw [hC_bdry_eq]; positivity
  set C_Q : ℝ := freezeReal (50 * ((11 / 10 : ℝ) ^ 49) * (delta_bin ^ 49) * (C_ih_sum + C_bdry) + 1)
  have hCQ_eq : C_Q = 50 * ((11 / 10 : ℝ) ^ 49) * (delta_bin ^ 49) * (C_ih_sum + C_bdry) + 1 := freezeReal_eq _
  have hCQ_pos : 0 < C_Q := by
    have hdb : 0 < delta_bin := blk4_delta_bin_pos
    have h1 : 0 ≤ 50 * ((11 / 10 : ℝ) ^ 49) * (delta_bin ^ 49) * (C_ih_sum + C_bdry) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 49))
        (pow_nonneg hdb.le 49)) (add_nonneg hC_ih_nn hC_bdry_nn)
    rw [hCQ_eq]; linarith only [h1]
  refine ⟨C_Q, hCQ_pos, fun Q hQ η0 hη0_pos hη0_le W hW => ?_⟩
  obtain ⟨R0, hR0_2, hR0⟩ := blk4_exists_R0_binWeight hW hQ hη0_pos
  refine ⟨R0, hR0_2, fun R hR => ?_⟩
  have hR2 : 2 ≤ R := hR0_2.trans hR
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW_pos : 0 < cW := div_pos (by exact_mod_cast Nat.totient_pos.mpr hW) (by exact_mod_cast hW)
  set L : ℝ := cW * Real.log (R : ℝ)
  have hL_pos : 0 < L := mul_pos hcW_pos hlogR_pos
  have hbin_hi : ∀ q : ℕ, q < N_bin * Q →
      blk4_binWeight Q R (Rminus R) W q ≤ (1 + η0) * (delta_bin / (Q : ℝ)) * L := by
    intro q hq
    have h := (hR0 R hR).1 q hq
    have hre : (1 + η0) * (cW * (delta_bin / (Q : ℝ)) * Real.log (R : ℝ)) =
        (1 + η0) * (delta_bin / (Q : ℝ)) * L := by dsimp only [L]; ring
    linarith only [h, hre]
  have hper_m : ∀ m : Fin 50,
      Dsqf49 R W m ≤
        ((1 + η0) ^ 49 * (delta_bin ^ 49) *
          (∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ) ^ 2) * W49Exact0 n) +
         ((11 / 10 : ℝ) ^ 49) * (delta_bin ^ 49) * (C_ih_sum + C_bdry) / (Q : ℝ)) * L ^ 49 :=
    fun m => blk4_Dsqf49_per_m_bound hQ hR2 hη0_pos hη0_le hL_pos.le hG_bd hbin_hi
      Cmu (fun mu => hCmu_bd mu Q (by omega)) C_ih_sum C_bdry hC_ih_eq hC_ih_nn hC_bdry_eq hC_bdry_nn m
  have hsum50 := Finset.sum_le_sum fun m (_ : m ∈ (Finset.univ : Finset (Fin 50))) => hper_m m
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum50
  refine hsum50.trans ?_
  rw [DenExact, freezeReal_eq]
  have hre : (50 : ℝ) * (((1 + η0) ^ 49 * delta_bin ^ 49 *
        ∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ) ^ 2) * W49Exact0 n +
      (11 / 10 : ℝ) ^ 49 * delta_bin ^ 49 * (C_ih_sum + C_bdry) / (Q : ℝ)) * L ^ 49) =
      (((1 + η0) ^ 49) * (50 * delta_bin ^ 49 *
          ∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ) ^ 2) * W49Exact0 n) +
        (50 * ((11 / 10 : ℝ) ^ 49) * delta_bin ^ 49 * (C_ih_sum + C_bdry)) / (Q : ℝ)) * L ^ 49 := by ring
  rw [hre]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL_pos.le 49)
  have h1 : (50 * ((11 / 10 : ℝ) ^ 49) * delta_bin ^ 49 * (C_ih_sum + C_bdry)) / (Q : ℝ) ≤ C_Q / (Q : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hQ_pos.le
    rw [hCQ_eq]; linarith
  linarith only [h1]

/-! ### Lower-bound machinery: bin fibers, coordinate splitting, Option II pair sums -/

lemma blk4_fiber_sum_eq (Q R M W k : ℕ) (q : Fin k → ℕ) (c : ℝ) :
    (∑ b ∈ (TZPS.SqfTupleBox k M W).filter (fun b => ∀ l : Fin k, qbin Q R (b l) = q l),
      c / (∏ l : Fin k, ((b l).totient : ℝ))) =
      c * ∏ l : Fin k, blk4_binWeight Q R M W (q l) := by
  have hpi_eq : (TZPS.SqfTupleBox k M W).filter (fun b => ∀ l : Fin k, qbin Q R (b l) = q l) =
      Fintype.piFinset (fun l : Fin k => (TZPS.CoordSqf M W).filter (fun d => qbin Q R d = q l)) := by
    ext b; simp only [TZPS.SqfTupleBox, mem_filter, Fintype.mem_piFinset]
    exact ⟨fun ⟨h1, h2⟩ l => ⟨h1 l, h2 l⟩, fun h => ⟨fun l => (h l).1, fun l => (h l).2⟩⟩
  rw [hpi_eq]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [← Finset.prod_inv_distrib, ← one_div]
  rw [← Finset.prod_univ_sum
    (t := fun l : Fin k => (TZPS.CoordSqf M W).filter (fun d => qbin Q R d = q l))
    (f := fun (_ : Fin k) (d : ℕ) => (1 : ℝ) / (d.totient : ℝ))]
  rfl

lemma blk4_box_sum_lower {Q R M W k : ℕ}
    (F : (Fin k → ℕ) → ℝ) (hF_nn : ∀ b, 0 ≤ F b)
    (BS : Finset (Fin k → ℕ))
    (V : (Fin k → ℕ) → ℝ) (hV_nn : ∀ q ∈ BS, 0 ≤ V q)
    (hFV : ∀ q ∈ BS, ∀ b ∈ (TZPS.SqfTupleBox k M W).filter (fun b => ∀ l : Fin k, qbin Q R (b l) = q l),
      V q / (∏ l : Fin k, ((b l).totient : ℝ)) ≤ F b)
    (wlo : ℝ) (hwlo_nn : 0 ≤ wlo)
    (hwlo : ∀ q ∈ BS, ∀ l : Fin k, wlo ≤ blk4_binWeight Q R M W (q l)) :
    (∑ q ∈ BS, V q) * wlo ^ k ≤ ∑ b ∈ TZPS.SqfTupleBox k M W, F b := by
  have hstep1 : (∑ q ∈ BS, V q) * wlo ^ k ≤
      ∑ q ∈ BS, V q * ∏ l : Fin k, blk4_binWeight Q R M W (q l) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q hq => ?_
    have hprod : wlo ^ k ≤ ∏ l : Fin k, blk4_binWeight Q R M W (q l) := by
      have h1 := TZPS.prod_le_prod_nonneg (s := (Finset.univ : Finset (Fin k)))
        (f := fun _ => wlo) (g := fun l => blk4_binWeight Q R M W (q l))
        (fun _ _ => hwlo_nn) (fun l _ => hwlo q hq l)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h1
    exact mul_le_mul_of_nonneg_left hprod (hV_nn q hq)
  have hstep2 : (∑ q ∈ BS, V q * ∏ l : Fin k, blk4_binWeight Q R M W (q l)) ≤
      ∑ q ∈ BS, ∑ b ∈ (TZPS.SqfTupleBox k M W).filter
        (fun b => ∀ l : Fin k, qbin Q R (b l) = q l), F b := by
    refine Finset.sum_le_sum fun q hq => ?_
    rw [← blk4_fiber_sum_eq Q R M W k q (V q)]
    exact Finset.sum_le_sum fun b hb => hFV q hq b hb
  have hstep3 : (∑ q ∈ BS, ∑ b ∈ (TZPS.SqfTupleBox k M W).filter
        (fun b => ∀ l : Fin k, qbin Q R (b l) = q l), F b) ≤
      ∑ b ∈ TZPS.SqfTupleBox k M W, F b := by
    set T := (TZPS.SqfTupleBox k M W).filter (fun b => (fun l => qbin Q R (b l)) ∈ BS) with hT
    have hmaps : ∀ b ∈ T, (fun l => qbin Q R (b l)) ∈ BS := fun b hb => (mem_filter.mp hb).2
    have heq : ∀ q ∈ BS, (T.filter (fun b => (fun l => qbin Q R (b l)) = q)) =
        (TZPS.SqfTupleBox k M W).filter (fun b => ∀ l : Fin k, qbin Q R (b l) = q l) := by
      intro q hq
      ext b
      simp only [hT, mem_filter]
      constructor
      · rintro ⟨⟨hb, _⟩, hfun⟩; exact ⟨hb, fun l => congrFun hfun l⟩
      · rintro ⟨hb, hall⟩
        have hfe : (fun l => qbin Q R (b l)) = q := funext hall
        exact ⟨⟨hb, by rw [hfe]; exact hq⟩, hfe⟩
    have hre : (∑ q ∈ BS, ∑ b ∈ (TZPS.SqfTupleBox k M W).filter
        (fun b => ∀ l : Fin k, qbin Q R (b l) = q l), F b) =
        ∑ q ∈ BS, ∑ b ∈ T.filter (fun b => (fun l => qbin Q R (b l)) = q), F b :=
      (Finset.sum_congr rfl fun q hq => by rw [heq q hq])
    rw [hre, Finset.sum_fiberwise_of_maps_to hmaps]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun b _ _ => hF_nn b
  linarith only [hstep1, hstep2, hstep3]

lemma blk4_sum_pi_split {k NQ : ℕ} (m : Fin (k + 1)) (f : (Fin (k + 1) → ℕ) → ℝ) :
    (∑ q ∈ Fintype.piFinset (fun _ : Fin (k + 1) => Finset.range NQ), f q) =
    ∑ p ∈ (Finset.range NQ) ×ˢ (Fintype.piFinset (fun _ : Fin k => Finset.range NQ)),
      f (Fin.insertNth m p.1 p.2) := by
  refine Finset.sum_bij (fun q _ => ((q m, Fin.removeNth m q) : ℕ × (Fin k → ℕ))) ?_ ?_ ?_ ?_
  · intro q hq
    have h1 := Fintype.mem_piFinset.mp hq
    exact mem_product.mpr ⟨h1 m, Fintype.mem_piFinset.mpr fun j => h1 _⟩
  · intro q1 _ q2 _ heq
    have hm : q1 m = q2 m := congrArg Prod.fst heq
    have hrest : Fin.removeNth m q1 = Fin.removeNth m q2 := congrArg Prod.snd heq
    funext i
    by_cases hi : i = m
    · subst hi; exact hm
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact congrFun hrest j
  · intro p hp
    obtain ⟨hc, hq'⟩ := mem_product.mp hp
    refine ⟨Fin.insertNth m p.1 p.2, Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
    · by_cases hi : i = m
      · subst hi; rwa [Fin.insertNth_apply_same]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        rw [Fin.insertNth_apply_succAbove]
        exact Fintype.mem_piFinset.mp hq' j
    · refine Prod.ext ?_ ?_
      · simp only [Fin.insertNth_apply_same]
      · simp only [Fin.removeNth_insertNth]
  · intro q _
    congr 1
    exact (Fin.eq_insertNth_iff.mpr ⟨rfl, rfl⟩)

lemma blk4_sum_range_mul (A B : ℕ) (hB : 1 ≤ B) (f : ℕ → ℕ → ℝ) :
    (∑ c ∈ Finset.range (A * B), f (c / B) (c % B)) =
      ∑ i ∈ Finset.range A, ∑ u ∈ Finset.range B, f i u := by
  have hmain : (∑ c ∈ Finset.range (A * B), f (c / B) (c % B)) =
      ∑ p ∈ (Finset.range A) ×ˢ (Finset.range B), f p.1 p.2 := by
   refine Finset.sum_bij (fun c _ => ((c / B, c % B) : ℕ × ℕ)) ?_ ?_ ?_ (fun _ _ => rfl)
   · intro c hc
     have hclt : c < A * B := mem_range.mp hc
     refine mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr (Nat.mod_lt _ (by omega))⟩
     exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hclt)
   · intro c1 _ c2 _ heq
     have hd : c1 / B = c2 / B := congrArg Prod.fst heq
     have hm : c1 % B = c2 % B := congrArg Prod.snd heq
     have h1 := Nat.div_add_mod c1 B
     have h2 := Nat.div_add_mod c2 B
     rw [← h1, ← h2, hd, hm]
   · intro p hp
     obtain ⟨hi, hu⟩ := mem_product.mp hp
     have hilt : p.1 < A := mem_range.mp hi
     have hult : p.2 < B := mem_range.mp hu
     refine ⟨p.1 * B + p.2, mem_range.mpr (by nlinarith), ?_⟩
     refine Prod.ext ?_ ?_
     · dsimp only
       rw [mul_comm p.1 B, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hult, add_zero]
     · dsimp only
       rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hult]
  rw [hmain, Finset.sum_product']

lemma blk4_div_mod_sum (k Q : ℕ) (hQ : 1 ≤ Q) (b : Fin k → ℕ) :
    (∑ j : Fin k, b j / Q) + (∑ j : Fin k, b j % Q) / Q = (∑ j : Fin k, b j) / Q ∧
    (∑ j : Fin k, b j % Q) % Q = (∑ j : Fin k, b j) % Q := by
  have h1 : (∑ j : Fin k, b j) = (∑ j : Fin k, b j % Q) + Q * (∑ j : Fin k, b j / Q) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := Nat.div_add_mod (b j) Q
    omega
  rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < Q), Nat.add_mul_mod_self_left]
  exact ⟨by omega, rfl⟩

lemma blk4_mem_optIIPairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ optIIPairs n ↔ p.1 < N_bin - n - 1 ∧ p.2 < N_bin - n - 1 ∧
      p.1 + p.2 ≤ (N_bin - n - 1) + m0_bin - 2 := by
  unfold optIIPairs
  simp only [mem_filter, mem_product, mem_range]
  tauto

lemma blk4_optIIPairs_swap (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ optIIPairs n, f p.1 p.2) = ∑ p ∈ optIIPairs n, f p.2 p.1 := by
  refine Finset.sum_bij (fun p _ => ((p.2, p.1) : ℕ × ℕ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    rw [blk4_mem_optIIPairs] at hp ⊢
    exact ⟨hp.2.1, hp.1, by omega⟩
  · intro p1 _ p2 _ heq
    exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  · intro p hp
    rw [blk4_mem_optIIPairs] at hp
    exact ⟨(p.2, p.1), blk4_mem_optIIPairs.mpr ⟨hp.2.1, hp.1, by omega⟩, rfl⟩

lemma blk4_sum_optIIPairs_mul (n : ℕ) (a b : ℕ → ℝ) (P r : ℝ) :
    (∑ p ∈ optIIPairs n, (P * a p.1 + r * b p.1) * (P * a p.2 + r * b p.2)) =
      P ^ 2 * (∑ p ∈ optIIPairs n, a p.1 * a p.2) +
      2 * (P * r) * (∑ p ∈ optIIPairs n, a p.1 * b p.2) +
      r ^ 2 * (∑ p ∈ optIIPairs n, b p.1 * b p.2) := by
  have hswap : (∑ p ∈ optIIPairs n, b p.1 * a p.2) = ∑ p ∈ optIIPairs n, a p.1 * b p.2 := by
    rw [blk4_optIIPairs_swap n (fun x y => b x * a y)]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  have hexp : ∀ p ∈ optIIPairs n,
      (P * a p.1 + r * b p.1) * (P * a p.2 + r * b p.2) =
        P ^ 2 * (a p.1 * a p.2) + (P * r) * (a p.1 * b p.2) + (P * r) * (b p.1 * a p.2) +
          r ^ 2 * (b p.1 * b p.2) := fun p _ => by ring
  rw [Finset.sum_congr rfl hexp]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hswap]
  ring

/-! ### Diagonal (m1 = m2) Option II interior terms -/

noncomputable def blk4_VdiagB (Q : ℕ) (b : Fin 49 → ℕ) (c : ℕ) : ℝ :=
  if (∀ j : Fin 49, b j < N_bin * Q) ∧ (∑ j : Fin 49, b j) / Q < N_bin ∧
      (∑ j : Fin 49, b j) % Q + 49 ≤ Q ∧
      (∑ j : Fin 49, b j) + c + 50 ≤ (N_bin + m0_bin) * Q then
    ((hPolyNat ((∑ j : Fin 49, b j) / Q) : ℝ)) ^ 2 * ∏ j : Fin 49, (g2Fn (b j / Q) : ℝ)
  else 0

lemma blk4_VdiagB_nonneg (Q : ℕ) (b : Fin 49 → ℕ) (c : ℕ) : 0 ≤ blk4_VdiagB Q b c := by
  unfold blk4_VdiagB
  split_ifs
  · exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun j _ => Nat.cast_nonneg _)
  · exact le_rfl

noncomputable def blk4_wdiag (Q n r : ℕ) : ℝ :=
  if r + 49 ≤ Q then
    ((hPolyNat n : ℝ)) ^ 2 * (((N_bin + m0_bin - n : ℕ) : ℝ) * (Q : ℝ) - (r : ℝ) - 49)
  else 0

lemma blk4_VdiagB_eval {Q : ℕ} (b : Fin 49 → ℕ) (c : ℕ)
    (hb : ∀ j : Fin 49, b j < N_bin * Q)
    (hnN : (∑ j : Fin 49, b j) / Q < N_bin)
    (hrQ : (∑ j : Fin 49, b j) % Q + 49 ≤ Q) :
    blk4_VdiagB Q b c =
      if (∑ j : Fin 49, b j) + c + 50 ≤ (N_bin + m0_bin) * Q then
        ((hPolyNat ((∑ j : Fin 49, b j) / Q) : ℝ)) ^ 2 * ∏ j : Fin 49, (g2Fn (b j / Q) : ℝ)
      else 0 := by
  unfold blk4_VdiagB
  by_cases hc : (∑ j : Fin 49, b j) + c + 50 ≤ (N_bin + m0_bin) * Q
  · simp only [hb, hnN, hrQ, hc, and_self, implies_true, ↓reduceIte]
  · simp only [hc, and_false, ↓reduceIte]

lemma blk4_sum_c_VdiagB {Q : ℕ} (hQ : 100 ≤ Q) (b : Fin 49 → ℕ)
    (hb : ∀ j : Fin 49, b j < N_bin * Q) :
    (∑ c ∈ Finset.range ((N_bin + m0_bin) * Q), blk4_VdiagB Q b c) =
      if (∑ j : Fin 49, b j) / Q < N_bin then
        blk4_wdiag Q ((∑ j : Fin 49, b j) / Q) ((∑ j : Fin 49, b j) % Q) *
          ∏ j : Fin 49, (g2Fn (b j / Q) : ℝ)
      else 0 := by
  have hQ0 : 0 < Q := by omega
  have hmul : (N_bin + m0_bin) * Q = N_bin * Q + 100 * Q := by
    unfold m0_bin; rw [Nat.add_mul]
  have hdm : (∑ j : Fin 49, b j) / Q * Q + (∑ j : Fin 49, b j) % Q = ∑ j : Fin 49, b j :=
    Nat.div_add_mod' _ _
  have hrlt : (∑ j : Fin 49, b j) % Q < Q := Nat.mod_lt _ hQ0
  by_cases hnN : (∑ j : Fin 49, b j) / Q < N_bin
  · have hnQ : (∑ j : Fin 49, b j) / Q * Q + Q ≤ N_bin * Q := by
      have h1 : ((∑ j : Fin 49, b j) / Q + 1) * Q ≤ N_bin * Q := Nat.mul_le_mul_right Q (by omega)
      have h2 : ((∑ j : Fin 49, b j) / Q + 1) * Q = (∑ j : Fin 49, b j) / Q * Q + Q := by ring
      omega
    by_cases hrQ : (∑ j : Fin 49, b j) % Q + 49 ≤ Q
    · have hNQ : (∑ j : Fin 49, b j) + 50 ≤ (N_bin + m0_bin) * Q := by omega
      rw [Finset.sum_congr rfl (fun c _ => blk4_VdiagB_eval b c hb hnN hrQ), ← Finset.sum_filter]
      have hset : ((Finset.range ((N_bin + m0_bin) * Q)).filter
          (fun c => (∑ j : Fin 49, b j) + c + 50 ≤ (N_bin + m0_bin) * Q)) =
          Finset.range ((N_bin + m0_bin) * Q - (∑ j : Fin 49, b j) - 49) := by
        ext c; simp only [mem_filter, mem_range]; omega
      rw [hset, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp only [hnN, ↓reduceIte]
      unfold blk4_wdiag
      simp only [hrQ, ↓reduceIte]
      have key : ((N_bin + m0_bin) * Q - (∑ j : Fin 49, b j) - 49) +
          ((∑ j : Fin 49, b j) % Q + 49) =
          (N_bin + m0_bin - (∑ j : Fin 49, b j) / Q) * Q := by
        have hsub : (N_bin + m0_bin - (∑ j : Fin 49, b j) / Q) * Q =
            (N_bin + m0_bin) * Q - (∑ j : Fin 49, b j) / Q * Q := by rw [Nat.sub_mul]
        omega
      have keyR : (((N_bin + m0_bin) * Q - (∑ j : Fin 49, b j) - 49 : ℕ) : ℝ) +
          ((((∑ j : Fin 49, b j) % Q : ℕ) : ℝ) + 49) =
          ((N_bin + m0_bin - (∑ j : Fin 49, b j) / Q : ℕ) : ℝ) * (Q : ℝ) := by
        exact_mod_cast key
      have hcast : (((N_bin + m0_bin) * Q - (∑ j : Fin 49, b j) - 49 : ℕ) : ℝ) =
          ((N_bin + m0_bin - (∑ j : Fin 49, b j) / Q : ℕ) : ℝ) * (Q : ℝ) -
            (((∑ j : Fin 49, b j) % Q : ℕ) : ℝ) - 49 := by linarith only [keyR]
      rw [hcast]; ring
    · have hzero : ∀ c ∈ Finset.range ((N_bin + m0_bin) * Q), blk4_VdiagB Q b c = 0 := by
        intro c _
        unfold blk4_VdiagB
        simp only [hrQ, false_and, and_false, ↓reduceIte]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
      simp only [hnN, ↓reduceIte]
      unfold blk4_wdiag
      simp only [hrQ, ↓reduceIte, zero_mul]
  · have hzero : ∀ c ∈ Finset.range ((N_bin + m0_bin) * Q), blk4_VdiagB Q b c = 0 := by
      intro c _
      unfold blk4_VdiagB
      simp only [hnN, false_and, and_false, ↓reduceIte]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
    simp only [hnN, ↓reduceIte]

lemma blk4_sum_Vdiag_eq {Q : ℕ} (hQ : 100 ≤ Q) (m : Fin 50) :
    (∑ q ∈ Fintype.piFinset (fun _ : Fin 50 => Finset.range ((N_bin + m0_bin) * Q)),
      blk4_VdiagB Q (Fin.removeNth m q) (q m)) =
    ∑ n ∈ Finset.range N_bin, ∑ mu ∈ Finset.range 49,
      (if mu ≤ n then (dConv 49 (n - mu) : ℝ) *
        ∑ r0 ∈ Finset.range Q, blk4_wdiag Q n r0 * (irwinHallCount 49 Q (mu * Q + r0) : ℝ)
       else 0) := by
  have hQ0 : 1 ≤ Q := by omega
  rw [blk4_sum_pi_split m (fun q => blk4_VdiagB Q (Fin.removeNth m q) (q m))]
  simp only [Fin.removeNth_insertNth, Fin.insertNth_apply_same]
  rw [Finset.sum_product_right]
  have hsub : Fintype.piFinset (fun _ : Fin 49 => Finset.range (N_bin * Q)) ⊆
      Fintype.piFinset (fun _ : Fin 49 => Finset.range ((N_bin + m0_bin) * Q)) := by
    intro b hb
    refine Fintype.mem_piFinset.mpr fun j => mem_range.mpr ?_
    have h1 : b j < N_bin * Q := mem_range.mp (Fintype.mem_piFinset.mp hb j)
    have h2 : N_bin * Q ≤ (N_bin + m0_bin) * Q := Nat.mul_le_mul_right Q (by omega)
    omega
  have hzero : ∀ b ∈ Fintype.piFinset (fun _ : Fin 49 => Finset.range ((N_bin + m0_bin) * Q)),
      b ∉ Fintype.piFinset (fun _ : Fin 49 => Finset.range (N_bin * Q)) →
      (∑ c ∈ Finset.range ((N_bin + m0_bin) * Q), blk4_VdiagB Q b c) = 0 := by
    intro b _ hbnot
    have hex : ∃ j : Fin 49, ¬ (b j < N_bin * Q) := by
      by_contra hall
      push Not at hall
      exact hbnot (Fintype.mem_piFinset.mpr fun j => mem_range.mpr (hall j))
    obtain ⟨j0, hj0⟩ := hex
    refine Finset.sum_eq_zero fun c _ => ?_
    unfold blk4_VdiagB
    have hnot : ¬ (∀ j : Fin 49, b j < N_bin * Q) := fun hall => hj0 (hall j0)
    simp only [hnot, false_and, ↓reduceIte]
  rw [← Finset.sum_subset hsub hzero]
  rw [Finset.sum_congr rfl (fun b hb => blk4_sum_c_VdiagB hQ b
    (fun j => mem_range.mp (Fintype.mem_piFinset.mp hb j)))]
  have hcongr : ∀ b ∈ Fintype.piFinset (fun _ : Fin 49 => Finset.range (N_bin * Q)),
      (if (∑ j : Fin 49, b j) / Q < N_bin then
        blk4_wdiag Q ((∑ j : Fin 49, b j) / Q) ((∑ j : Fin 49, b j) % Q) *
          ∏ j : Fin 49, (g2Fn (b j / Q) : ℝ) else 0) =
      (if (∑ j : Fin 49, b j / Q) + (∑ j : Fin 49, b j % Q) / Q < N_bin then
        blk4_wdiag Q ((∑ j : Fin 49, b j / Q) + (∑ j : Fin 49, b j % Q) / Q)
          ((∑ j : Fin 49, b j % Q) % Q) *
          ∏ j : Fin 49, (g2Fn (b j / Q) : ℝ) else 0) := by
    intro b _
    obtain ⟨h1, h2⟩ := blk4_div_mod_sum 49 Q hQ0 b
    rw [h1, h2]
  rw [Finset.sum_congr rfl hcongr]
  rw [blk4_sum_QBox_bij 49 Q hQ0 (fun p =>
    if (∑ j : Fin 49, p.1 j) + (∑ j : Fin 49, p.2 j) / Q < N_bin then
      blk4_wdiag Q ((∑ j : Fin 49, p.1 j) + (∑ j : Fin 49, p.2 j) / Q)
        ((∑ j : Fin 49, p.2 j) % Q) * ∏ j : Fin 49, (g2Fn (p.1 j) : ℝ)
    else 0)]
  exact blk4_sum_ABox_RBox_general 49 Q (by omega) hQ0 (fun n r0 => blk4_wdiag Q n r0)

/-! ### Off-diagonal (m1 <> m2) Option II interior terms -/

noncomputable def blk4_aRow (n i : ℕ) : ℝ :=
  (hPolyNat (n + i) : ℝ) * (gInt.getD i 0 : ℝ)

noncomputable def blk4_bRow (n i : ℕ) : ℝ :=
  (hPolyNat (n + 1 + i) : ℝ) * (gInt.getD i 0 : ℝ)

lemma blk4_aRow_nonneg (n i : ℕ) : 0 ≤ blk4_aRow n i := by
  unfold blk4_aRow; positivity

lemma blk4_bRow_nonneg (n i : ℕ) : 0 ≤ blk4_bRow n i := by
  unfold blk4_bRow; positivity

noncomputable def blk4_acoef2 (Q n r i u : ℕ) : ℝ :=
  if u + 50 + r < Q ∨ Q ≤ r + u then
    (hPolyNat (if r + u < Q then n + i else n + 1 + i) : ℝ) * (gInt.getD i 0 : ℝ)
  else 0

lemma blk4_acoef2_nonneg (Q n r i u : ℕ) : 0 ≤ blk4_acoef2 Q n r i u := by
  unfold blk4_acoef2
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

lemma blk4_sum_acoef2 {Q n r i : ℕ} (hQ : 100 ≤ Q) (hr : r + 50 ≤ Q) :
    (∑ u ∈ Finset.range Q, blk4_acoef2 Q n r i u) =
      (((Q - 50 - r : ℕ) : ℝ)) * blk4_aRow n i + ((r : ℝ)) * blk4_bRow n i := by
  have hQ0 : 0 < Q := by omega
  simp only [blk4_acoef2]
  rw [← Finset.sum_filter]
  have hset : (Finset.range Q).filter (fun u => u + 50 + r < Q ∨ Q ≤ r + u) =
      Finset.range (Q - 50 - r) ∪ Finset.Ico (Q - r) Q := by
    ext u; simp only [mem_filter, mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (Q - 50 - r)) (Finset.Ico (Q - r) Q) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rw [mem_range] at hu1
    rw [mem_Ico] at hu2
    omega
  rw [hset, Finset.sum_union hdisj]
  have hlow : ∀ u ∈ Finset.range (Q - 50 - r),
      (hPolyNat (if r + u < Q then n + i else n + 1 + i) : ℝ) * (gInt.getD i 0 : ℝ) =
        blk4_aRow n i := by
    intro u hu
    rw [mem_range] at hu
    have hlt : r + u < Q := by omega
    simp only [hlt, ↓reduceIte]
    rfl
  have hhigh : ∀ u ∈ Finset.Ico (Q - r) Q,
      (hPolyNat (if r + u < Q then n + i else n + 1 + i) : ℝ) * (gInt.getD i 0 : ℝ) =
        blk4_bRow n i := by
    intro u hu
    rw [mem_Ico] at hu
    have hge : ¬ (r + u < Q) := by omega
    simp only [hge, ↓reduceIte]
    rfl
  rw [Finset.sum_congr rfl hlow, Finset.sum_congr rfl hhigh, Finset.sum_const, Finset.sum_const,
    Finset.card_range, Nat.card_Ico, nsmul_eq_mul, nsmul_eq_mul]
  have hcard : Q - (Q - r) = r := by omega
  rw [hcard]

noncomputable def blk4_woff (Q n r : ℕ) : ℝ :=
  if r + 50 ≤ Q then
    ∑ p ∈ optIIPairs n,
      ((((Q - 50 - r : ℕ) : ℝ)) * blk4_aRow n p.1 + ((r : ℝ)) * blk4_bRow n p.1) *
      ((((Q - 50 - r : ℕ) : ℝ)) * blk4_aRow n p.2 + ((r : ℝ)) * blk4_bRow n p.2)
  else 0

noncomputable def blk4_VoffB (Q : ℕ) (b : Fin 48 → ℕ) (c1 c2 : ℕ) : ℝ :=
  if (∀ j : Fin 48, b j < N_bin * Q) ∧ (∑ j : Fin 48, b j) / Q < N_bin ∧
      (∑ j : Fin 48, b j) % Q + 50 ≤ Q then
    (if (c1 / Q, c2 / Q) ∈ optIIPairs ((∑ j : Fin 48, b j) / Q) then
      blk4_acoef2 Q ((∑ j : Fin 48, b j) / Q) ((∑ j : Fin 48, b j) % Q) (c1 / Q) (c1 % Q) *
        blk4_acoef2 Q ((∑ j : Fin 48, b j) / Q) ((∑ j : Fin 48, b j) % Q) (c2 / Q) (c2 % Q)
     else 0) * ∏ j : Fin 48, (g2Fn (b j / Q) : ℝ)
  else 0

lemma blk4_VoffB_nonneg (Q : ℕ) (b : Fin 48 → ℕ) (c1 c2 : ℕ) :
    0 ≤ blk4_VoffB Q b c1 c2 := by
  unfold blk4_VoffB
  split_ifs
  · exact mul_nonneg (mul_nonneg (blk4_acoef2_nonneg _ _ _ _ _) (blk4_acoef2_nonneg _ _ _ _ _))
      (Finset.prod_nonneg fun j _ => Nat.cast_nonneg _)
  · exact mul_nonneg le_rfl (Finset.prod_nonneg fun j _ => Nat.cast_nonneg _)
  · exact le_rfl

lemma blk4_optIIPairs_subset (n NM : ℕ) (hNM : N_bin ≤ NM) :
    optIIPairs n ⊆ (Finset.range NM) ×ˢ (Finset.range NM) := by
  intro p hp
  have h := blk4_mem_optIIPairs.mp hp
  have hle : N_bin - n - 1 ≤ NM :=
    le_trans (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) hNM
  exact Finset.mem_product.mpr ⟨mem_range.mpr (lt_of_lt_of_le h.1 hle),
    mem_range.mpr (lt_of_lt_of_le h.2.1 hle)⟩

lemma blk4_double_c_sum {Q n r : ℕ} (hQ : 1 ≤ Q) :
    (∑ c1 ∈ Finset.range ((N_bin + m0_bin) * Q), ∑ c2 ∈ Finset.range ((N_bin + m0_bin) * Q),
      (if (c1 / Q, c2 / Q) ∈ optIIPairs n then
        blk4_acoef2 Q n r (c1 / Q) (c1 % Q) * blk4_acoef2 Q n r (c2 / Q) (c2 % Q) else 0)) =
    ∑ p ∈ optIIPairs n,
      (∑ u ∈ Finset.range Q, blk4_acoef2 Q n r p.1 u) *
      (∑ v ∈ Finset.range Q, blk4_acoef2 Q n r p.2 v) := by
  have h2 : ∀ i u : ℕ,
      (∑ c2 ∈ Finset.range ((N_bin + m0_bin) * Q),
        (if (i, c2 / Q) ∈ optIIPairs n then
          blk4_acoef2 Q n r i u * blk4_acoef2 Q n r (c2 / Q) (c2 % Q) else 0)) =
      ∑ jj ∈ Finset.range (N_bin + m0_bin), ∑ v ∈ Finset.range Q,
        (if (i, jj) ∈ optIIPairs n then
          blk4_acoef2 Q n r i u * blk4_acoef2 Q n r jj v else 0) := fun i u =>
    blk4_sum_range_mul (N_bin + m0_bin) Q hQ (fun jj v =>
      if (i, jj) ∈ optIIPairs n then blk4_acoef2 Q n r i u * blk4_acoef2 Q n r jj v else 0)
  rw [blk4_sum_range_mul (N_bin + m0_bin) Q hQ (fun i u =>
    ∑ c2 ∈ Finset.range ((N_bin + m0_bin) * Q),
      (if (i, c2 / Q) ∈ optIIPairs n then
        blk4_acoef2 Q n r i u * blk4_acoef2 Q n r (c2 / Q) (c2 % Q) else 0))]
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.range (N_bin + m0_bin)) =>
    Finset.sum_congr rfl (fun u (_ : u ∈ Finset.range Q) => h2 i u))]
  have hstep : ∀ i : ℕ,
      (∑ u ∈ Finset.range Q, ∑ jj ∈ Finset.range (N_bin + m0_bin), ∑ v ∈ Finset.range Q,
        (if (i, jj) ∈ optIIPairs n then
          blk4_acoef2 Q n r i u * blk4_acoef2 Q n r jj v else 0)) =
      ∑ jj ∈ Finset.range (N_bin + m0_bin),
        (if (i, jj) ∈ optIIPairs n then
          (∑ u ∈ Finset.range Q, blk4_acoef2 Q n r i u) *
            (∑ v ∈ Finset.range Q, blk4_acoef2 Q n r jj v) else 0) := by
    intro i
    have hinner : ∀ u ∈ Finset.range Q,
        (∑ jj ∈ Finset.range (N_bin + m0_bin), ∑ v ∈ Finset.range Q,
          (if (i, jj) ∈ optIIPairs n then
            blk4_acoef2 Q n r i u * blk4_acoef2 Q n r jj v else 0)) =
        ∑ jj ∈ Finset.range (N_bin + m0_bin),
          (if (i, jj) ∈ optIIPairs n then
            blk4_acoef2 Q n r i u * (∑ v ∈ Finset.range Q, blk4_acoef2 Q n r jj v) else 0) := by
      intro u _
      refine Finset.sum_congr rfl fun jj _ => ?_
      by_cases hopt : (i, jj) ∈ optIIPairs n
      · simp only [hopt, ↓reduceIte]
        rw [Finset.mul_sum]
      · simp only [hopt, ↓reduceIte, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun jj _ => ?_
    by_cases hopt : (i, jj) ∈ optIIPairs n
    · simp only [hopt, ↓reduceIte]
      rw [← Finset.sum_mul]
    · simp only [hopt, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.range (N_bin + m0_bin)) => hstep i)]
  rw [← Finset.sum_product' (f := fun i jj =>
    if (i, jj) ∈ optIIPairs n then
      (∑ u ∈ Finset.range Q, blk4_acoef2 Q n r i u) *
        (∑ v ∈ Finset.range Q, blk4_acoef2 Q n r jj v) else 0)]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (blk4_optIIPairs_subset n (N_bin + m0_bin) (Nat.le_add_right _ _))]


end
end Polymath246
