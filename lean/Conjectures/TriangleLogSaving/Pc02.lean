import Mathlib

namespace Conjectures.TriangleLogSaving.Pc02Aux

lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  linarith

lemma sum_inv_sq_le_two (K : ℕ) : (∑ k ∈ Finset.Icc 1 K, 1 / ((k : ℝ) ^ 2)) ≤ 2 := by
  induction K with
  | zero => simp
  | succ n ih =>
    rcases n with _ | m
    · simp
    · have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
      have hstrong : ∀ N : ℕ, 1 ≤ N →
          (∑ k ∈ Finset.Icc 1 N, 1 / ((k : ℝ) ^ 2)) ≤ 2 - 1 / (N : ℝ) := by
        intro N hN
        induction N with
        | zero => omega
        | succ r ihr =>
          rcases r with _ | r'
          · norm_num
          · have hsp : Finset.Icc 1 (r' + 2) = insert (r' + 2) (Finset.Icc 1 (r' + 1)) := by
              ext k
              simp only [Finset.mem_Icc, Finset.mem_insert]
              omega
            rw [hsp, Finset.sum_insert (by simp)]
            have hprev := ihr (by omega)
            have hr1 : (0 : ℝ) < ((r' + 1 : ℕ) : ℝ) := by positivity
            have hr2 : (0 : ℝ) < ((r' + 2 : ℕ) : ℝ) := by positivity
            have hstep : 1 / (((r' + 2 : ℕ) : ℝ) ^ 2) ≤
                1 / ((r' + 1 : ℕ) : ℝ) - 1 / ((r' + 2 : ℕ) : ℝ) := by
              have heq : 1 / ((r' + 1 : ℕ) : ℝ) - 1 / ((r' + 2 : ℕ) : ℝ) =
                  1 / (((r' + 1 : ℕ) : ℝ) * ((r' + 2 : ℕ) : ℝ)) := by
                field_simp [ne_of_gt hr1, ne_of_gt hr2]
                push_cast
                ring
              rw [heq]
              apply one_div_le_one_div_of_le (by positivity)
              have hle : ((r' + 1 : ℕ) : ℝ) ≤ ((r' + 2 : ℕ) : ℝ) := by
                push_cast; linarith
              nlinarith
            linarith
      have hbound := hstrong (m + 2) (by omega)
      have hpos : (0 : ℝ) ≤ 1 / ((m + 2 : ℕ) : ℝ) := by positivity
      linarith

end Conjectures.TriangleLogSaving.Pc02Aux

open Conjectures.TriangleLogSaving.Pc02Aux in
theorem Conjectures.TriangleLogSaving.Pc02 : (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
let M := (Finset.range (⌊Real.logb 2 x⌋₊+1)).filter (fun j : ℕ =>
  Real.exp ((Real.log x)^(2/3:ℝ)) ≤ (2:ℝ)^j ∧ (2:ℝ)^j < x)
let L := Real.log x
let R := fun j : ℕ =>
 let h := Real.log ((2:ℝ)^j)
 let a := L/h
 let r := |a-2*(⌊(a+1)/2⌋₊:ℝ)|
 h/L*(r+h*Real.exp (-2*h*r))
∀ u : ℝ, 2 ≤ u →
 let B := M.filter (fun j => u < R j)
 (B.card:ℝ) ≤ C*Real.sqrt (Real.log x / u)) := by
  refine ⟨8, by norm_num, ?_⟩
  intro x hx
  dsimp only
  set L : ℝ := Real.log x
  set M : Finset ℕ := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
    Real.exp (L ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
  set R : ℕ → ℝ := fun j =>
    let h := Real.log ((2 : ℝ) ^ j)
    let a := L / h
    let r := |a - 2 * (⌊(a + 1) / 2⌋₊ : ℝ)|
    h / L * (r + h * Real.exp (-2 * h * r))
  have hL2 : 2 ≤ L := by
    have h16 : (2 : ℝ) ≤ Real.log (16 : ℝ) := by
      have hpow : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [hpow, Real.log_pow]
      push_cast
      linarith [half_le_log_two]
    have hle : Real.log (16 : ℝ) ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith
  have hLpos : 0 < L := by linarith
  intro u hu
  set B : Finset ℕ := M.filter (fun j => u < R j)
  have hupos : 0 < u := by linarith
  set S : ℝ := Real.sqrt (2 * L / u)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = 2 * L / u := Real.sq_sqrt (by positivity)
  set K : ℕ := ⌊S⌋₊
  set kfn : ℕ → ℕ := fun j => ⌊(L / Real.log ((2 : ℝ) ^ j) + 1) / 2⌋₊
  have hB_props : ∀ j ∈ B,
      1 ≤ kfn j ∧ kfn j ≤ K ∧
      |L - 2 * (kfn j : ℝ) * Real.log 2 * (j : ℝ)| ≤ S / (kfn j : ℝ) := by
    intro j hj
    have hjM : j ∈ M := (Finset.mem_filter.mp hj).1
    have hjR : u < R j := (Finset.mem_filter.mp hj).2
    have hMprops := (Finset.mem_filter.mp hjM).2
    set h : ℝ := Real.log ((2 : ℝ) ^ j)
    set a : ℝ := L / h
    set k : ℕ := kfn j
    set r : ℝ := |a - 2 * (k : ℝ)|
    have hpow_gt1 : (1 : ℝ) < (2 : ℝ) ^ j := by
      have hrpow_pos : (0 : ℝ) < L ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hLpos _
      have hexp_gt1 : (1 : ℝ) < Real.exp (L ^ (2 / 3 : ℝ)) := Real.one_lt_exp_iff.mpr hrpow_pos
      linarith [hMprops.1]
    have hh_pos : 0 < h := Real.log_pos hpow_gt1
    have hh_lt_L : h < L := Real.log_lt_log (by positivity) hMprops.2
    have ha_gt1 : 1 < a := (one_lt_div hh_pos).mpr hh_lt_L
    have hk_ge1 : 1 ≤ k := by
      have h1 : (1 : ℝ) ≤ (a + 1) / 2 := by linarith
      exact Nat.le_floor h1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk_le : (k : ℝ) ≤ (a + 1) / 2 := Nat.floor_le (by linarith)
    have hk_gt : (a + 1) / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hr_le1 : r ≤ 1 := by
      simp only [r, abs_le]
      constructor <;> linarith
    have hr_nn : 0 ≤ r := abs_nonneg _
    have hh_le_L_div_k : h ≤ L / (k : ℝ) := by
      have hk_le_a : (k : ℝ) ≤ a := by
        have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
        linarith
      rw [le_div_iff₀ hk_pos]
      have h1 : (k : ℝ) * h ≤ a * h := mul_le_mul_of_nonneg_right hk_le_a (le_of_lt hh_pos)
      have h2 : a * h = L := div_mul_cancel₀ L (ne_of_gt hh_pos)
      linarith
    have hhr_R : (h / L) * r ≤ 1 := by
      have h1 : h / L ≤ 1 := (div_le_one hLpos).mpr (le_of_lt hh_lt_L)
      nlinarith
    have hexp_bound : u / 2 < (h ^ 2 / L) * Real.exp (-2 * h * r) := by
      have hR_eq : R j = (h / L) * r + (h ^ 2 / L) * Real.exp (-2 * h * r) := by
        simp only [R, h, a, k, kfn, r]
        ring
      rw [hR_eq] at hjR
      linarith
    have hexp_le1 : Real.exp (-2 * h * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hk_sq_lt : (k : ℝ) ^ 2 < 2 * L / u := by
      have h1 : u / 2 < h ^ 2 / L := by
        have hh2L_pos : 0 < h ^ 2 / L := by positivity
        nlinarith
      have h2 : h ^ 2 / L ≤ L / (k : ℝ) ^ 2 := by
        have hh_sq : h ^ 2 ≤ (L / (k : ℝ)) ^ 2 := by nlinarith
        calc
          h ^ 2 / L ≤ (L / (k : ℝ)) ^ 2 / L := div_le_div_of_nonneg_right hh_sq (le_of_lt hLpos)
          _ = L / (k : ℝ) ^ 2 := by field_simp [ne_of_gt hLpos, ne_of_gt hk_pos]
      have h3 : u / 2 < L / (k : ℝ) ^ 2 := lt_of_lt_of_le h1 h2
      rw [lt_div_iff₀ (by positivity)] at h3
      rw [lt_div_iff₀ hupos]
      linarith
    have hk_le_S : (k : ℝ) ≤ S := by
      rw [show S = Real.sqrt (2 * L / u) from rfl, Real.le_sqrt (le_of_lt hk_pos) (by positivity)]
      exact le_of_lt hk_sq_lt
    have hk_le_K : k ≤ K := Nat.le_floor hk_le_S
    have hS_pos : 0 < S := lt_of_lt_of_le hk_pos hk_le_S
    have hexp_pos_bound : Real.exp (2 * h * r) < (S / (k : ℝ)) ^ 2 := by
      have hpos_exp : 0 < Real.exp (-2 * h * r) := Real.exp_pos _
      have hinv : Real.exp (2 * h * r) = (Real.exp (-2 * h * r))⁻¹ := by
        rw [← Real.exp_neg]
        congr 1
        ring
      have h1 : Real.exp (2 * h * r) < 2 * h ^ 2 / (L * u) := by
        rw [hinv, inv_lt_comm₀ hpos_exp (by positivity)]
        have heq : (2 * h ^ 2 / (L * u))⁻¹ = (u / 2) / (h ^ 2 / L) := by
          field_simp [ne_of_gt hLpos, ne_of_gt hupos, ne_of_gt hh_pos]
        rw [heq, div_lt_iff₀ (by positivity)]
        linarith
      have h2 : 2 * h ^ 2 / (L * u) ≤ (S / (k : ℝ)) ^ 2 := by
        have hh_sq : h ^ 2 ≤ (L / (k : ℝ)) ^ 2 := by nlinarith
        calc
          2 * h ^ 2 / (L * u)
            ≤ 2 * (L / (k : ℝ)) ^ 2 / (L * u) := by gcongr
          _ = (2 * L / u) / (k : ℝ) ^ 2 := by field_simp [ne_of_gt hLpos, ne_of_gt hupos, ne_of_gt hk_pos]
          _ = S ^ 2 / (k : ℝ) ^ 2 := by rw [hS_sq]
          _ = (S / (k : ℝ)) ^ 2 := by rw [div_pow]
      exact lt_of_lt_of_le h1 h2
    have hhr_le : h * r ≤ S / (k : ℝ) := by
      have hlog : Real.log (Real.exp (2 * h * r)) ≤ Real.log ((S / (k : ℝ)) ^ 2) :=
        Real.log_le_log (Real.exp_pos _) (le_of_lt hexp_pos_bound)
      rw [Real.log_exp, Real.log_pow] at hlog
      push_cast at hlog
      have hlog_ub : Real.log (S / (k : ℝ)) ≤ S / (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hS_pos hk_pos)
      linarith
    have hhr_eq : h * r = |L - 2 * (k : ℝ) * Real.log 2 * (j : ℝ)| := by
      have hh_eq : h = (j : ℝ) * Real.log 2 := by
        simp only [h, Real.log_pow]
      calc
        h * r = |h| * |a - 2 * (k : ℝ)| := by rw [abs_of_pos hh_pos]
        _ = |h * (a - 2 * (k : ℝ))| := (abs_mul _ _).symm
        _ = |L - 2 * (k : ℝ) * h| := by
            congr 1
            simp only [a]
            field_simp [ne_of_gt hh_pos]
        _ = |L - 2 * (k : ℝ) * Real.log 2 * (j : ℝ)| := by rw [hh_eq]; ring_nf
    exact ⟨hk_ge1, hk_le_K, by linarith⟩
  have hcard_eq : B.card = ∑ k ∈ Finset.Icc 1 K, (B.filter (fun j => kfn j = k)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · intro hj
        have hp := hB_props j hj
        exact ⟨kfn j, ⟨hp.1, hp.2.1⟩, hj, rfl⟩
      · rintro ⟨_, _, hj, _⟩
        exact hj
    · intro k1 _ k2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter] at hj1 hj2
      exact hne (hj1.2.symm.trans hj2.2)
  have hfiber_bound : ∀ k ∈ Finset.Icc 1 K,
      ((B.filter (fun j => kfn j = k)).card : ℝ) ≤ 1 + 2 * S / (k : ℝ) ^ 2 := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    set F := B.filter (fun j => kfn j = k)
    by_cases hne : F.Nonempty
    · set jmin := F.min' hne
      set jmax := F.max' hne
      have hjmin_mem : jmin ∈ F := Finset.min'_mem F hne
      have hjmax_mem : jmax ∈ F := Finset.max'_mem F hne
      have hjmin_le : jmin ≤ jmax := Finset.min'_le F jmax hjmax_mem
      have hsub : F ⊆ Finset.Icc jmin jmax := by
        intro j hj
        rw [Finset.mem_Icc]
        exact ⟨Finset.min'_le F j hj, Finset.le_max' F j hj⟩
      have hcard_nat : F.card ≤ jmax - jmin + 1 := by
        calc
          F.card ≤ (Finset.Icc jmin jmax).card := Finset.card_le_card hsub
          _ = jmax + 1 - jmin := Nat.card_Icc jmin jmax
          _ = jmax - jmin + 1 := by omega
      have h1 := (hB_props jmin (Finset.mem_filter.mp hjmin_mem).1).2.2
      have h2 := (hB_props jmax (Finset.mem_filter.mp hjmax_mem).1).2.2
      rw [(Finset.mem_filter.mp hjmin_mem).2] at h1
      rw [(Finset.mem_filter.mp hjmax_mem).2] at h2
      have hdiff_abs : 2 * (k : ℝ) * Real.log 2 * ((jmax : ℝ) - (jmin : ℝ)) ≤ 2 * S / (k : ℝ) := by
        have htri : |2 * (k : ℝ) * Real.log 2 * ((jmax : ℝ) - (jmin : ℝ))| ≤
            |L - 2 * (k : ℝ) * Real.log 2 * (jmin : ℝ)| +
            |L - 2 * (k : ℝ) * Real.log 2 * (jmax : ℝ)| := by
          have heq : 2 * (k : ℝ) * Real.log 2 * ((jmax : ℝ) - (jmin : ℝ)) =
              (L - 2 * (k : ℝ) * Real.log 2 * (jmin : ℝ)) -
              (L - 2 * (k : ℝ) * Real.log 2 * (jmax : ℝ)) := by ring
          rw [heq]
          exact abs_sub _ _
        have hnn : 0 ≤ 2 * (k : ℝ) * Real.log 2 * ((jmax : ℝ) - (jmin : ℝ)) := by
          have hjleR : (jmin : ℝ) ≤ (jmax : ℝ) := by exact_mod_cast hjmin_le
          have hlog2_pos : 0 < Real.log 2 := by linarith [half_le_log_two]
          have hsub_nn : 0 ≤ (jmax : ℝ) - (jmin : ℝ) := by linarith
          positivity
        rw [abs_of_nonneg hnn] at htri
        have h2s : S / (k : ℝ) + S / (k : ℝ) = 2 * S / (k : ℝ) := by ring
        linarith
      have hdiff_le : (jmax : ℝ) - (jmin : ℝ) ≤ 2 * S / (k : ℝ) ^ 2 := by
        have hhalf := half_le_log_two
        have hjleR : (jmin : ℝ) ≤ (jmax : ℝ) := by exact_mod_cast hjmin_le
        have hk_le_2klog2 : (k : ℝ) ≤ 2 * (k : ℝ) * Real.log 2 := by nlinarith
        have hmul : (k : ℝ) * ((jmax : ℝ) - (jmin : ℝ)) ≤ 2 * S / (k : ℝ) := by nlinarith
        rw [le_div_iff₀ (by positivity)]
        have hmul2 : (k : ℝ) * ((jmax : ℝ) - (jmin : ℝ)) * (k : ℝ) ≤ (2 * S / (k : ℝ)) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right hmul (le_of_lt hk_pos)
        rw [div_mul_cancel₀ _ (ne_of_gt hk_pos)] at hmul2
        linarith
      have hcardR : (F.card : ℝ) ≤ ((jmax - jmin : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
      have hcast_sub : ((jmax - jmin : ℕ) : ℝ) = (jmax : ℝ) - (jmin : ℝ) := Nat.cast_sub hjmin_le
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
      positivity
  have hB_le_5S : (B.card : ℝ) ≤ 5 * S := by
    calc
      (B.card : ℝ)
        = ∑ k ∈ Finset.Icc 1 K, ((B.filter (fun j => kfn j = k)).card : ℝ) := by
          rw [hcard_eq, Nat.cast_sum]
      _ ≤ ∑ k ∈ Finset.Icc 1 K, (1 + 2 * S / (k : ℝ) ^ 2) := Finset.sum_le_sum hfiber_bound
      _ = (∑ _k ∈ Finset.Icc 1 K, (1 : ℝ)) + (2 * S) * ∑ k ∈ Finset.Icc 1 K, 1 / ((k : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro k _; ring
      _ = (K : ℝ) + (2 * S) * ∑ k ∈ Finset.Icc 1 K, 1 / ((k : ℝ) ^ 2) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      _ ≤ S + (2 * S) * 2 := by
          have hK_le : (K : ℝ) ≤ S := Nat.floor_le hS_nn
          have hsum2 : (∑ k ∈ Finset.Icc 1 K, 1 / ((k : ℝ) ^ 2)) ≤ 2 := sum_inv_sq_le_two K
          have hmul : (2 * S) * (∑ k ∈ Finset.Icc 1 K, 1 / ((k : ℝ) ^ 2)) ≤ (2 * S) * 2 :=
            mul_le_mul_of_nonneg_left hsum2 (by linarith)
          linarith
      _ = 5 * S := by ring
  have h5S_le : 5 * S ≤ 8 * Real.sqrt (L / u) := by
    have hsqrt_mul : S = Real.sqrt 2 * Real.sqrt (L / u) := by
      simp only [S]
      rw [show 2 * L / u = 2 * (L / u) by ring, Real.sqrt_mul (by norm_num)]
    have h5sqrt2 : 5 * Real.sqrt 2 ≤ 8 := by
      have hsq : (5 * Real.sqrt 2) ^ 2 ≤ 8 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    rw [hsqrt_mul]
    have hnn : 0 ≤ Real.sqrt (L / u) := Real.sqrt_nonneg _
    nlinarith
  linarith
