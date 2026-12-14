import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DispersionSimplify
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PropFouvryDI

open scoped BigOperators Classical
open Real

namespace Conjectures.Goldbach.Maynard11over21

section PropFouvryExp



















private lemma eC_conj_f (θ : ℝ) : starRingEnd ℂ (SwitchSqrt.eC θ) = SwitchSqrt.eC (-θ) := by
  unfold SwitchSqrt.eC
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

lemma h5PropFouvryExp_norm_eC_f (θ : ℝ) : ‖SwitchSqrt.eC θ‖ = 1 := SwitchSqrt.norm_eC θ

private lemma eC_add_int_f (θ : ℝ) (k : ℤ) : SwitchSqrt.eC (θ + (k : ℝ)) = SwitchSqrt.eC θ := by
  unfold SwitchSqrt.eC
  have harg : ((2 * Real.pi * (θ + (k : ℝ)) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I + (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma h5PropFouvryExp_sum_mul_le_sqrt_mul_sqrt_f {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ≤ Real.sqrt (∑ i ∈ s, (f i) ^ 2) * Real.sqrt (∑ i ∈ s, (g i) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s f g
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le hcs

lemma h5PropFouvryExp_natAbs_sub_nat_cast_eq (a b : ℕ) :
    ((((a : ℤ) - (b : ℤ)).natAbs : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

lemma h5PropFouvryExp_sqrt_add_le_f {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

lemma h5PropFouvryExp_quarter_rpow_eq_sqrt_sqrt {t : ℝ} (ht : 0 ≤ t) :
    t ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt t) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht]
  congr 1; norm_num

lemma h5PropFouvryExp_quarter_add4_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a + b + c + d) ^ ((1 : ℝ) / 4) ≤
      a ^ ((1 : ℝ) / 4) + b ^ ((1 : ℝ) / 4) + c ^ ((1 : ℝ) / 4) + d ^ ((1 : ℝ) / 4) := by
  rw [h5PropFouvryExp_quarter_rpow_eq_sqrt_sqrt (by linarith only [ha, hb, hc, hd]),
    h5PropFouvryExp_quarter_rpow_eq_sqrt_sqrt ha, h5PropFouvryExp_quarter_rpow_eq_sqrt_sqrt hb,
    h5PropFouvryExp_quarter_rpow_eq_sqrt_sqrt hc, h5PropFouvryExp_quarter_rpow_eq_sqrt_sqrt hd]
  have h1 : Real.sqrt (a + b + c + d) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt d :=
    (h5PropFouvryExp_sqrt_add_le_f (by linarith only [ha, hb, hc]) hd).trans
      (add_le_add ((h5PropFouvryExp_sqrt_add_le_f (add_nonneg ha hb) hc).trans
        (add_le_add (h5PropFouvryExp_sqrt_add_le_f ha hb) le_rfl)) le_rfl)
  refine (Real.sqrt_le_sqrt h1).trans ?_
  exact (h5PropFouvryExp_sqrt_add_le_f (by positivity) (Real.sqrt_nonneg d)).trans
    (add_le_add ((h5PropFouvryExp_sqrt_add_le_f (by positivity) (Real.sqrt_nonneg c)).trans
      (add_le_add (h5PropFouvryExp_sqrt_add_le_f (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)) le_rfl)) le_rfl)

lemma h5PropFouvryExp_one_add_log_le_rpow_f {a t : ℝ} (ha : 0 < a) (ht : 1 ≤ t) :
    1 + Real.log t ≤ (1 + 1 / a) * t ^ a := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hlog : Real.log t ≤ t ^ a / a := by
    have h0 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos a)
    rw [Real.log_rpow ht_pos] at h0
    rw [le_div_iff₀ ha]; linarith only [h0]
  calc 1 + Real.log t ≤ t ^ a + t ^ a / a := add_le_add (Real.one_le_rpow ht ha.le) hlog
    _ = (1 + 1 / a) * t ^ a := by ring

private lemma sum_inv_Icc_le_one_add_log (K : ℕ) (hK : 1 ≤ K) :
    (∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (K : ℝ) := by
  induction K with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hih := ih hm1
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm1_pos hm_pos)
        have heq : 1 - (((m + 1 : ℕ) : ℝ) / (m : ℝ))⁻¹ = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
        linarith only [h1, heq]
      linarith only [hih, hstep]

private lemma card_dvd_Icc_le (d K : ℕ) (hd : 1 ≤ d) :
    (((Finset.Icc 1 K).filter (fun n => d ∣ n)).card : ℝ) ≤ (K : ℝ) / (d : ℝ) := by
  have hsub : (Finset.Icc 1 K).filter (fun n => d ∣ n) ⊆
      (Finset.Icc 1 (K / d)).image (fun m => d * m) := by
    intro n hn
    obtain ⟨hn_icc, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_Icc] at hn_icc
    refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra h0; push Not at h0; have hm0 : m = 0 := by omega
      subst hm0; simp at hn_icc
    · exact Nat.le_div_iff_mul_le hd |>.mpr (by linarith [hn_icc.2])
  have hc : ((Finset.Icc 1 K).filter (fun n => d ∣ n)).card ≤ K / d := by
    calc _ ≤ ((Finset.Icc 1 (K / d)).image (fun m => d * m)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (K / d)).card := Finset.card_image_le
      _ = K / d := by simp
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  calc (((Finset.Icc 1 K).filter (fun n => d ∣ n)).card : ℝ)
      ≤ ((K / d : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ (K : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        exact_mod_cast Nat.div_mul_le_self K d

lemma h5PropFouvryExp_card_cong_Icc_le {g K : ℕ} (hg : 1 ≤ g) (r : ℤ) :
    (((Finset.Icc 1 K).filter (fun n : ℕ => (g : ℤ) ∣ ((n : ℤ) - r))).card : ℝ) ≤
      (K : ℝ) / (g : ℝ) + 1 := by
  set S : Finset ℕ := (Finset.Icc 1 K).filter (fun n : ℕ => (g : ℤ) ∣ ((n : ℤ) - r))
  by_cases hne : S.Nonempty
  · set n₀ := S.min' hne
    have hn₀_mem : n₀ ∈ S := S.min'_mem hne
    have hn₀_icc := (Finset.mem_filter.mp hn₀_mem).1
    have hn₀_dvd := (Finset.mem_filter.mp hn₀_mem).2
    have hsub : S ⊆ (Finset.range (K / g + 1)).image (fun m => n₀ + g * m) := by
      intro n hn
      have hn_min : n₀ ≤ n := S.min'_le n hn
      have hn_icc := (Finset.mem_filter.mp hn).1
      have hn_dvd := (Finset.mem_filter.mp hn).2
      have hdiff_z : (g : ℤ) ∣ ((n : ℤ) - (n₀ : ℤ)) := by
        have := dvd_sub hn_dvd hn₀_dvd
        simpa [sub_sub_sub_cancel_right] using this
      have hdiff_n : g ∣ (n - n₀) := by
        have hcast : ((n - n₀ : ℕ) : ℤ) = (n : ℤ) - (n₀ : ℤ) := Int.ofNat_sub hn_min
        exact Int.ofNat_dvd.mp (hcast ▸ hdiff_z)
      obtain ⟨m, hm⟩ := hdiff_n
      refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr ?_, by omega⟩
      have hgm : g * m ≤ K := by have := (Finset.mem_Icc.mp hn_icc).2; omega
      have hle : m ≤ K / g := (Nat.le_div_iff_mul_le hg).mpr (by linarith)
      omega
    have hc : S.card ≤ K / g + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hdiv : ((K / g : ℕ) : ℝ) ≤ (K : ℝ) / (g : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (g : ℝ))]
      exact_mod_cast Nat.div_mul_le_self K g
    have h1 : (S.card : ℝ) ≤ ((K / g : ℕ) : ℝ) + 1 := by exact_mod_cast hc
    linarith only [h1, hdiv]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

lemma h5PropFouvryExp_sum_gcd_pairs_Icc_le (K : ℕ) (hK : 1 ≤ K) :
    (∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 K, (Nat.gcd a b : ℝ)) ≤
      (K : ℝ) ^ 2 * (1 + Real.log (K : ℝ)) := by
  have hpt : ∀ a ∈ Finset.Icc 1 K, ∀ b ∈ Finset.Icc 1 K,
      (Nat.gcd a b : ℝ) ≤ ∑ d ∈ Finset.Icc 1 K, if d ∣ a ∧ d ∣ b then (d : ℝ) else 0 := by
    intro a ha b hb
    have hga : 1 ≤ Nat.gcd a b := Nat.gcd_pos_of_pos_left b (Finset.mem_Icc.mp ha).1
    have hle : Nat.gcd a b ≤ K :=
      (Nat.le_of_dvd (Finset.mem_Icc.mp ha).1 (Nat.gcd_dvd_left a b)).trans (Finset.mem_Icc.mp ha).2
    have hmem : Nat.gcd a b ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hga, hle⟩
    have h1 := Finset.single_le_sum (f := fun d => if d ∣ a ∧ d ∣ b then (d : ℝ) else 0)
      (fun d _ => by split_ifs <;> positivity) hmem
    simpa [Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b] using h1
  have h1 : (∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 K, (Nat.gcd a b : ℝ)) ≤
      ∑ d ∈ Finset.Icc 1 K,
        (d : ℝ) * (((Finset.Icc 1 K).filter (fun a => d ∣ a)).card : ℝ) *
          (((Finset.Icc 1 K).filter (fun b => d ∣ b)).card : ℝ) := by
    calc (∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 K, (Nat.gcd a b : ℝ))
        ≤ ∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 K,
            ∑ d ∈ Finset.Icc 1 K, if d ∣ a ∧ d ∣ b then (d : ℝ) else 0 :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpt a ha b hb
      _ = ∑ d ∈ Finset.Icc 1 K, ∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 K,
            if d ∣ a ∧ d ∣ b then (d : ℝ) else 0 :=
          (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro d _
          have heq : ∀ a : ℕ, (∑ b ∈ Finset.Icc 1 K, if d ∣ a ∧ d ∣ b then (d : ℝ) else 0) =
              (if d ∣ a then (1 : ℝ) else 0) * ((d : ℝ) * (((Finset.Icc 1 K).filter (fun b => d ∣ b)).card : ℝ)) := by
            intro a
            by_cases hda : d ∣ a
            · simp only [hda, true_and, ↓reduceIte, one_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

              ring
            · simp [hda]
          simp_rw [heq, ← Finset.sum_mul]
          simp only [Finset.sum_boole]
          ring
  have h2 : (∑ d ∈ Finset.Icc 1 K,
        (d : ℝ) * (((Finset.Icc 1 K).filter (fun a => d ∣ a)).card : ℝ) *
          (((Finset.Icc 1 K).filter (fun b => d ∣ b)).card : ℝ)) ≤
      (K : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / (d : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hc := card_dvd_Icc_le d K hd1
    have hsq := mul_le_mul hc hc (Nat.cast_nonneg _) (by positivity)
    have hm := mul_le_mul_of_nonneg_left hsq hd_pos.le
    refine (le_of_eq (by ring)).trans (hm.trans_eq ?_)
    field_simp [hd_pos.ne']
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log K hK) (sq_nonneg _))

lemma h5PropFouvryExp_sum_gcd_sq_pairs_dyadic_le_f {N : ℝ} (hN : 1 ≤ N) :
    (∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, (Nat.gcd n₁ n₂ : ℝ) ^ 2) ≤ 32 * N ^ 3 := by
  set K : ℕ := ⌊2 * N⌋₊
  have hK_le : (K : ℝ) ≤ 2 * N := Nat.floor_le (by positivity)
  have hpt : ∀ a ∈ dyadicIoc N, ∀ b ∈ dyadicIoc N,
      (Nat.gcd a b : ℝ) ^ 2 ≤ ∑ d ∈ Finset.Icc 1 K, if d ∣ a ∧ d ∣ b then (d : ℝ) ^ 2 else 0 := by
    intro a ha b hb
    have ha1 : 1 ≤ a := by have := (Finset.mem_Ioc.mp ha).1; omega
    have hga : 1 ≤ Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha1
    have hle : Nat.gcd a b ≤ K :=
      (Nat.le_of_dvd ha1 (Nat.gcd_dvd_left a b)).trans (Finset.mem_Ioc.mp ha).2
    have hmem : Nat.gcd a b ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hga, hle⟩
    have h1 := Finset.single_le_sum (f := fun d => if d ∣ a ∧ d ∣ b then (d : ℝ) ^ 2 else 0)
      (fun d _ => by split_ifs <;> positivity) hmem
    simpa [Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b] using h1
  have hsub : dyadicIoc N ⊆ Finset.Icc 1 K := by
    intro n hn; rw [Finset.mem_Icc]; have := Finset.mem_Ioc.mp hn; exact ⟨by omega, this.2⟩
  have h1 : (∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, (Nat.gcd n₁ n₂ : ℝ) ^ 2) ≤
      ∑ d ∈ Finset.Icc 1 K,
        (d : ℝ) ^ 2 * (((Finset.Icc 1 K).filter (fun a => d ∣ a)).card : ℝ) *
          (((Finset.Icc 1 K).filter (fun b => d ∣ b)).card : ℝ) := by
    calc (∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, (Nat.gcd n₁ n₂ : ℝ) ^ 2)
        ≤ ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
            ∑ d ∈ Finset.Icc 1 K, if d ∣ n₁ ∧ d ∣ n₂ then (d : ℝ) ^ 2 else 0 :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpt a ha b hb
      _ ≤ ∑ n₁ ∈ Finset.Icc 1 K, ∑ n₂ ∈ Finset.Icc 1 K,
            ∑ d ∈ Finset.Icc 1 K, if d ∣ n₁ ∧ d ∣ n₂ then (d : ℝ) ^ 2 else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) |>.trans
            (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      _ = ∑ d ∈ Finset.Icc 1 K, ∑ n₁ ∈ Finset.Icc 1 K, ∑ n₂ ∈ Finset.Icc 1 K,
            if d ∣ n₁ ∧ d ∣ n₂ then (d : ℝ) ^ 2 else 0 :=
          (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro d _
          have heq : ∀ a : ℕ, (∑ b ∈ Finset.Icc 1 K, if d ∣ a ∧ d ∣ b then (d : ℝ) ^ 2 else 0) =
              (if d ∣ a then (1 : ℝ) else 0) * ((d : ℝ) ^ 2 * (((Finset.Icc 1 K).filter (fun b => d ∣ b)).card : ℝ)) := by
            intro a
            by_cases hda : d ∣ a
            · simp only [hda, true_and, ↓reduceIte, one_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

              ring
            · simp [hda]
          simp_rw [heq, ← Finset.sum_mul]
          simp only [Finset.sum_boole]; ring
  have h2 : (∑ d ∈ Finset.Icc 1 K,
        (d : ℝ) ^ 2 * (((Finset.Icc 1 K).filter (fun a => d ∣ a)).card : ℝ) *
          (((Finset.Icc 1 K).filter (fun b => d ∣ b)).card : ℝ)) ≤
      (K : ℝ) ^ 3 := by
    have hterm : ∀ d ∈ Finset.Icc 1 K,
        (d : ℝ) ^ 2 * (((Finset.Icc 1 K).filter (fun a => d ∣ a)).card : ℝ) *
          (((Finset.Icc 1 K).filter (fun b => d ∣ b)).card : ℝ) ≤ (K : ℝ) ^ 2 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hc := card_dvd_Icc_le d K hd1
      have hsq := mul_le_mul hc hc (Nat.cast_nonneg _) (by positivity)
      have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg (d : ℝ))
      refine (le_of_eq (by ring)).trans (hm.trans_eq ?_)
      field_simp [hd_pos.ne']
    exact (Finset.sum_le_sum hterm).trans_eq (by simp [pow_succ, mul_comm])
  have hK3 : (K : ℝ) ^ 3 ≤ 32 * N ^ 3 := by
    have h0 := pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le 3
    have : (2 * N) ^ 3 = 8 * N ^ 3 := by ring
    nlinarith only [h0, this, pow_nonneg (by linarith only [hN] : 0 ≤ N) 3]
  exact (h1.trans h2).trans hK3

private lemma gcd_mul_right_le_f (x a b : ℕ) : Nat.gcd x (a * b) ≤ Nat.gcd x a * Nat.gcd x b := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases ha : a = 0
  · subst ha; simp; exact Nat.le_mul_of_pos_right x (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero hx))
  by_cases hb : b = 0
  · subst hb; simp; exact Nat.le_mul_of_pos_left x (Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hx))
  have h1 : Nat.gcd x (a * b) ∣ Nat.gcd x a * Nat.gcd x b := by
    have h2 : Nat.gcd x a * Nat.gcd x b = Nat.gcd (Nat.gcd (x * x) (a * x)) (Nat.gcd (x * b) (a * b)) := by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_right, ← Nat.gcd_mul_right]
    rw [h2]
    refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right x (a * b)))
    · exact (Nat.gcd_dvd_left x (a * b)).trans (dvd_mul_right x x)
    · exact (Nat.gcd_dvd_left x (a * b)).trans (dvd_mul_left x a)
    · exact (Nat.gcd_dvd_left x (a * b)).trans (dvd_mul_right x b)
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hx))
    (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero hx))) h1



lemma h5PropFouvryExp_fouvry_coprime_iff {r₁ r₂ n₁ n₂ n₁' n₂' : ℕ}
    (h12 : Nat.Coprime n₁ n₂) (h1'2' : Nat.Coprime n₁' n₂')
    (h12' : Nat.Coprime n₁ n₂') (h1'2 : Nat.Coprime n₁' n₂) :
    (Nat.Coprime r₁ r₂ ∧ Nat.Coprime n₁ r₁ ∧ Nat.Coprime n₂ r₂ ∧
      Nat.Coprime n₁' r₁ ∧ Nat.Coprime n₂' r₂) ↔
    Nat.Coprime (r₁ * (n₂ * n₂')) (r₂ * Nat.lcm n₁ n₁') := by
  have hlcm_iff : ∀ m : ℕ, Nat.Coprime m (Nat.lcm n₁ n₁') ↔ Nat.Coprime m n₁ ∧ Nat.Coprime m n₁' := by
    intro m
    constructor
    · intro h
      exact ⟨h.coprime_dvd_right (Nat.dvd_lcm_left n₁ n₁'),
        h.coprime_dvd_right (Nat.dvd_lcm_right n₁ n₁')⟩
    · intro ⟨h1, h2⟩
      exact (h1.mul_right h2).coprime_dvd_right (Nat.lcm_dvd_mul n₁ n₁')
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
    Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left, hlcm_iff, hlcm_iff, hlcm_iff]
  constructor
  · rintro ⟨hr₁r₂, hn₁r₁, hn₂r₂, hn₁'r₁, hn₂'r₂⟩
    exact ⟨⟨hr₁r₂, hn₁r₁.symm, hn₁'r₁.symm⟩,
      ⟨⟨hn₂r₂, hn₂'r₂⟩, ⟨h12.symm, h1'2.symm⟩, ⟨h12'.symm, h1'2'.symm⟩⟩⟩
  · rintro ⟨⟨hr₁r₂, hr₁n₁, hr₁n₁'⟩, ⟨⟨hn₂r₂, hn₂'r₂⟩, _, _⟩⟩
    exact ⟨hr₁r₂, hr₁n₁.symm, hn₂r₂, hr₁n₁'.symm, hn₂'r₂⟩

private lemma fouvry_phase_single {r₁ r₂ n₁ n₂ n₁' n₂' : ℕ}
    (_hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hn₁ : 1 ≤ n₁) (_hn₂ : 1 ≤ n₂) (hn₁' : 1 ≤ n₁') (_hn₂' : 1 ≤ n₂')
    (hcop : Nat.Coprime (r₁ * (n₂ * n₂')) (r₂ * Nat.lcm n₁ n₁')) (c : ℤ) :
    SwitchSqrt.eC (((c : ℝ) * ((((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) / ((n₁ * r₂ : ℕ) : ℝ)) =
    SwitchSqrt.eC (((((c * ((n₁' / Nat.gcd n₁ n₁' : ℕ) : ℤ) * (n₂' : ℤ) : ℤ) : ℝ)) *
        (WeakChen17693.zmodInvNat (r₂ * Nat.lcm n₁ n₁') (r₁ * (n₂ * n₂')) : ℝ)) /
      ((r₂ * Nat.lcm n₁ n₁' : ℕ) : ℝ)) := by
  set v := Nat.lcm n₁ n₁'
  set u := n₂ * n₂'
  set u₁' := n₁' / Nat.gcd n₁ n₁'
  have hg_pos : 1 ≤ Nat.gcd n₁ n₁' := Nat.gcd_pos_of_pos_left n₁' hn₁
  have hv_eq : v = n₁ * u₁' := by
    dsimp only [v, u₁']
    have hmul : Nat.gcd n₁ n₁' * Nat.lcm n₁ n₁' = n₁ * n₁' := Nat.gcd_mul_lcm n₁ n₁'
    have hdvd : Nat.gcd n₁ n₁' ∣ n₁' := Nat.gcd_dvd_right n₁ n₁'
    have h1 : Nat.gcd n₁ n₁' * (n₁ * (n₁' / Nat.gcd n₁ n₁')) = n₁ * n₁' := by
      calc Nat.gcd n₁ n₁' * (n₁ * (n₁' / Nat.gcd n₁ n₁'))
          = n₁ * (Nat.gcd n₁ n₁' * (n₁' / Nat.gcd n₁ n₁')) := by ring
        _ = n₁ * n₁' := by rw [Nat.mul_div_cancel' hdvd]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (hmul.trans h1.symm)
  have hu₁'_pos : 1 ≤ u₁' := by
    dsimp only [u₁']
    exact Nat.div_pos (Nat.le_of_dvd hn₁' (Nat.gcd_dvd_right n₁ n₁')) hg_pos
  have hv_pos : 1 ≤ v := by rw [hv_eq]; exact Nat.mul_pos hn₁ hu₁'_pos
  have hQ_pos : 1 ≤ r₂ * v := Nat.mul_pos hr₂ hv_pos
  have hD_pos : 1 ≤ n₁ * r₂ := Nat.mul_pos hn₁ hr₂
  have hQ_eq : r₂ * v = (n₁ * r₂) * u₁' := by rw [hv_eq]; ring
  have hDQ : (n₁ * r₂) ∣ (r₂ * v) := ⟨u₁', hQ_eq⟩
  let _ : NeZero (r₂ * v) := ⟨by omega⟩
  let _ : NeZero (n₁ * r₂) := ⟨by omega⟩
  rw [WeakChen17693.zmodInvNat_eq (r₂ * v) (r₁ * u)]
  set x : ℕ := (((r₁ * u : ℕ) : ZMod (r₂ * v))⁻¹).val
  set y : ℕ := (((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val
  have hcop_D : Nat.Coprime (n₂ * r₁) (n₁ * r₂) := by
    have h1 : (n₂ * r₁) ∣ (r₁ * u) := ⟨n₂', by dsimp only [u]; ring⟩
    exact (hcop.coprime_dvd_left h1).coprime_dvd_right hDQ
  have hx_mul_Q : (((r₁ * u : ℕ) * x : ℕ) : ZMod (r₂ * v)) = 1 := by
    have hu_Q : IsUnit ((r₁ * u : ℕ) : ZMod (r₂ * v)) :=
      (ZMod.isUnit_iff_coprime (r₁ * u) (r₂ * v)).mpr hcop
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hu_Q]
  have hx_mul_D : (((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂)) * ((n₂' * x : ℕ) : ZMod (n₁ * r₂))) = 1 := by
    have hmap := congrArg (ZMod.castHom hDQ (ZMod (n₁ * r₂))) hx_mul_Q
    simp only [map_natCast, map_one] at hmap
    have heq : (r₁ * u) * x = (n₂ * r₁) * (n₂' * x) := by dsimp only [u]; ring
    rw [heq, Nat.cast_mul] at hmap
    exact hmap
  have hy_eq : ((y : ℕ) : ZMod (n₁ * r₂)) = ((n₂' * x : ℕ) : ZMod (n₁ * r₂)) := by
    have hu_D : IsUnit ((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂)) :=
      (ZMod.isUnit_iff_coprime (n₂ * r₁) (n₁ * r₂)).mpr hcop_D
    have hy_mul : ((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂)) * ((y : ℕ) : ZMod (n₁ * r₂)) = 1 := by
      rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hu_D]
    exact hu_D.mul_left_cancel (hy_mul.trans hx_mul_D.symm)
  have hdvd_z : ((n₁ * r₂ : ℕ) : ℤ) ∣ ((y : ℤ) - ((n₂' * x : ℕ) : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hy_eq, sub_self]
  obtain ⟨t, ht⟩ := hdvd_z
  have hreal_diff : ((y : ℝ) - (n₂' : ℝ) * (x : ℝ)) = (n₁ : ℝ) * (r₂ : ℝ) * (t : ℝ) := by
    have h1 : (((y : ℤ) - ((n₂' * x : ℕ) : ℤ) : ℤ) : ℝ) = ((((n₁ * r₂ : ℕ) : ℤ) * t : ℤ) : ℝ) := by exact_mod_cast ht
    push_cast at h1; linarith only [h1]
  have hu₁'_pos_r : (0 : ℝ) < (u₁' : ℝ) := by positivity
  have hQ_cast : ((r₂ * v : ℕ) : ℝ) = ((n₁ * r₂ : ℕ) : ℝ) * (u₁' : ℝ) := by exact_mod_cast hQ_eq
  have harg : ((c : ℝ) * (y : ℝ)) / ((n₁ * r₂ : ℕ) : ℝ) =
      ((((c * (u₁' : ℤ) * (n₂' : ℤ) : ℤ) : ℝ)) * (x : ℝ)) / ((r₂ * v : ℕ) : ℝ) + ((c * t : ℤ) : ℝ) := by
    rw [hQ_cast]; push_cast
    have hy_r : (y : ℝ) = (n₂' : ℝ) * (x : ℝ) + (n₁ : ℝ) * (r₂ : ℝ) * (t : ℝ) := by linarith only [hreal_diff]
    rw [hy_r]
    have hn1r : (n₁ : ℝ) ≠ 0 := by positivity
    have hr2r : (r₂ : ℝ) ≠ 0 := by positivity
    field_simp [hn1r, hr2r, hu₁'_pos_r.ne']
  rw [harg, eC_add_int_f]

lemma h5PropFouvryExp_fouvry_phase_merge {r₁ r₂ n₁ n₂ n₁' n₂' : ℕ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hn₁' : 1 ≤ n₁') (hn₂' : 1 ≤ n₂')
    (hcop : Nat.Coprime (r₁ * (n₂ * n₂')) (r₂ * Nat.lcm n₁ n₁'))
    (a σ k k' : ℤ) (h h' : ℕ) :
    SwitchSqrt.eC (
        (-((a : ℝ) * (((σ * (h : ℤ) : ℤ) : ℝ)) * (k : ℝ)) *
          ((((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) / ((n₁ * r₂ : ℕ) : ℝ)) *
    starRingEnd ℂ (SwitchSqrt.eC (
        (-((a : ℝ) * (((σ * (h' : ℤ) : ℤ) : ℝ)) * (k' : ℝ)) *
          ((((n₂' * r₁ : ℕ) : ZMod (n₁' * r₂))⁻¹).val : ℝ)) / ((n₁' * r₂ : ℕ) : ℝ))) =
    TwinSwitch.ETwo.phaseInv (r₁ * (n₂ * n₂')) (r₂ * Nat.lcm n₁ n₁')
      (-a * σ * ((h : ℤ) * k * ((n₁' / Nat.gcd n₁ n₁' : ℕ) : ℤ) * (n₂' : ℤ) -
        (h' : ℤ) * k' * ((n₁ / Nat.gcd n₁ n₁' : ℕ) : ℤ) * (n₂ : ℤ))) := by
  rw [eC_conj_f]
  have h1 := fouvry_phase_single hr₁ hr₂ hn₁ hn₂ hn₁' hn₂' hcop (-a * (σ * (h : ℤ)) * k)
  have hcop' : Nat.Coprime (r₁ * (n₂' * n₂)) (r₂ * Nat.lcm n₁' n₁) := by
    rwa [mul_comm n₂' n₂, Nat.lcm_comm n₁' n₁]
  have h2 := fouvry_phase_single hr₁ hr₂ hn₁' hn₂' hn₁ hn₂ hcop' (a * (σ * (h' : ℤ)) * k')
  rw [mul_comm n₂' n₂, Nat.lcm_comm n₁' n₁, Nat.gcd_comm n₁' n₁] at h2
  have ha1 : (-((a : ℝ) * (((σ * (h : ℤ) : ℤ) : ℝ)) * (k : ℝ)) *
        ((((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) / ((n₁ * r₂ : ℕ) : ℝ) =
      ((((-a * (σ * (h : ℤ)) * k : ℤ) : ℝ)) *
        ((((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) / ((n₁ * r₂ : ℕ) : ℝ) := by
    push_cast; ring
  have ha2 : -((-((a : ℝ) * (((σ * (h' : ℤ) : ℤ) : ℝ)) * (k' : ℝ)) *
        ((((n₂' * r₁ : ℕ) : ZMod (n₁' * r₂))⁻¹).val : ℝ)) / ((n₁' * r₂ : ℕ) : ℝ)) =
      ((((a * (σ * (h' : ℤ)) * k' : ℤ) : ℝ)) *
        ((((n₂' * r₁ : ℕ) : ZMod (n₁' * r₂))⁻¹).val : ℝ)) / ((n₁' * r₂ : ℕ) : ℝ) := by
    push_cast; ring
  rw [ha1, ha2, h1, h2, ← SwitchSqrt.eC_add]
  unfold TwinSwitch.ETwo.phaseInv
  congr 1; push_cast; ring

lemma h5PropFouvryExp_norm_DIKernel_zero_le {R : ℝ} (hR : 1 ≤ R) (u v : ℕ) :
    ‖TwinSwitch.ETwo.DIKernel (TwinSwitch.ETwo.spectralWeight R) R u v 0‖ ≤ 36 * R ^ 2 := by
  unfold TwinSwitch.ETwo.DIKernel TwinSwitch.ETwo.phaseInv
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r₂ _ => norm_sum_le _ _).trans ?_)
  have hterm : ∀ r₂ ∈ Finset.Icc 1 ⌈5 * R⌉₊, ∀ r₁ ∈ Finset.Icc 1 ⌈5 * R⌉₊,
      ‖if Nat.Coprime (r₁ * u) (r₂ * v) then
        (TwinSwitch.ETwo.spectralWeight R r₂ : ℂ) * (TwinSwitch.ETwo.spectralWeight R r₁ : ℂ) *
          SwitchSqrt.eC (((0 : ℤ) : ℝ) * (WeakChen17693.zmodInvNat (r₂ * v) (r₁ * u) : ℝ) / ((r₂ * v : ℕ) : ℝ))
      else 0‖ ≤ 1 := by
    intro r₂ _ r₁ _
    split_ifs
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, h5PropFouvryExp_norm_eC_f, mul_one]
      have b1 := TwinSwitch.ETwo.spectralWeight_bounds R r₂
      have b2 := TwinSwitch.ETwo.spectralWeight_bounds R r₁
      rw [Real.norm_of_nonneg b1.1, Real.norm_of_nonneg b2.1]
      nlinarith only [b1.1, b1.2, b2.1, b2.2]
    · simp
  have h1 := (Finset.sum_le_sum fun r₂ hr₂ => Finset.sum_le_sum fun r₁ hr₁ => hterm r₂ hr₂ r₁ hr₁)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, add_tsub_cancel_right] at h1
  have hceil : (⌈5 * R⌉₊ : ℝ) ≤ 6 * R := by
    have hlt := Nat.ceil_lt_add_one (a := 5 * R) (by positivity)
    linarith only [hlt, hR]
  have hsq : ((⌈5 * R⌉₊ : ℝ) * (⌈5 * R⌉₊ : ℝ)) ≤ 36 * R ^ 2 := by
    have := mul_le_mul hceil hceil (Nat.cast_nonneg _) (by positivity)
    linarith only [this, show 6 * R * (6 * R) = 36 * R ^ 2 by ring]
  exact h1.trans (by exact_mod_cast hsq)



lemma h5PropFouvryExp_dispersionE2_eq_zero_of_two_N_le_Q
    (a : ℤ) (Q R M N Δ : ℝ) (H₂ : ℕ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ)
    (hQ : (1 : ℝ) / 2 ≤ Q) (hN : 1 ≤ N) (hΔ : 1 ≤ Δ) (h2NQ : 2 * N ≤ Q) :
    dispersionE2 a Q R M N Δ H₂ lam α = 0 := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  unfold dispersionE2
  apply Finset.sum_eq_zero; intro q _
  by_cases hq_le : (q : ℝ) ≤ Q / 2
  · have hbf : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0 :=
      SwitchSqrt.bumpFun_eq_zero_of_le (by rw [div_le_iff₀ hQ_pos]; linarith only [hq_le])
    simp [hbf]
  · have hq_gt : N < (q : ℝ) := by linarith only [hq_le, h2NQ]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero; intro r₁ _
    apply Finset.sum_eq_zero; intro r₂ _
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero; intro n₁ hn₁
    have hn₁_mem := (Finset.mem_filter.mp hn₁).1
    apply Finset.sum_eq_zero; intro n₂ hn₂
    exfalso
    obtain ⟨hn₂_mem, _, _, hqdvd, hdist⟩ := Finset.mem_filter.mp hn₂
    have hn₁_gt : N < (n₁ : ℝ) := by
      have : (⌊N⌋₊ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₁_mem).1
      linarith [Nat.lt_floor_add_one N]
    have hn₁_le : (n₁ : ℝ) ≤ 2 * N :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn₁_mem).2).trans (Nat.floor_le (by positivity))
    have hn₂_gt : N < (n₂ : ℝ) := by
      have : (⌊N⌋₊ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₂_mem).1
      linarith [Nat.lt_floor_add_one N]
    have hn₂_le : (n₂ : ℝ) ≤ 2 * N :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn₂_mem).2).trans (Nat.floor_le (by positivity))
    have hne : ((n₁ : ℤ) - (n₂ : ℤ)) ≠ 0 := by
      intro h0
      have h0r : (n₁ : ℝ) - (n₂ : ℝ) = 0 := by exact_mod_cast h0
      rw [h0r, abs_zero] at hdist; linarith only [hdist, hΔ]
    have hq_le_abs : q ≤ ((n₁ : ℤ) - (n₂ : ℤ)).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hqdvd)
    have habs_lt : (((n₁ : ℤ) - (n₂ : ℤ)).natAbs : ℝ) < N := by
      rw [h5PropFouvryExp_natAbs_sub_nat_cast_eq, abs_lt]
      constructor <;> linarith only [hn₁_gt, hn₁_le, hn₂_gt, hn₂_le]
    have hqr : (q : ℝ) ≤ (((n₁ : ℤ) - (n₂ : ℤ)).natAbs : ℝ) := by exact_mod_cast hq_le_abs
    linarith only [hq_gt, hqr, habs_lt]



def h5PropFouvryExp_kQuot (q : ℕ) (p : ℕ × ℕ) : ℤ := ((p.2 : ℤ) - (p.1 : ℤ)) / (q : ℤ)

def h5PropFouvryExp_aCoeff (q : ℕ) (p p' : ℕ × ℕ) : ℤ :=
  h5PropFouvryExp_kQuot q p * ((p'.1 / Nat.gcd p.1 p'.1 : ℕ) : ℤ) * (p'.2 : ℤ)

def h5PropFouvryExp_bCoeff (q : ℕ) (p p' : ℕ × ℕ) : ℤ :=
  h5PropFouvryExp_kQuot q p' * ((p.1 / Nat.gcd p.1 p'.1 : ℕ) : ℤ) * (p.2 : ℤ)

def h5PropFouvryExp_lFreq (a σ : ℤ) (q : ℕ) (p p' : ℕ × ℕ) (h h' : ℕ) : ℤ :=
  -a * σ * ((h : ℤ) * h5PropFouvryExp_aCoeff q p p' - (h' : ℤ) * h5PropFouvryExp_bCoeff q p p')

private lemma coprime_of_dvd_sub_coprime {n₁ n₂ q : ℕ} {k : ℤ}
    (h12 : Nat.Coprime n₁ n₂) (hk : (n₂ : ℤ) - (n₁ : ℤ) = (q : ℤ) * k) :
    Nat.Coprime n₁ k.natAbs ∧ Nat.Coprime n₂ k.natAbs := by
  have haux : ∀ a b : ℕ, Nat.Coprime a b → ∀ m : ℤ, (a : ℤ) ∣ ((b : ℤ) - (a : ℤ)) ∨ True →
      (q : ℤ) * k = (b : ℤ) - (a : ℤ) → Nat.Coprime a k.natAbs := by
    intro a b hab _ _ hqk
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set d := Nat.gcd a k.natAbs
    have hd_gt : 1 < d := by
      have hpos : 0 < d := by
        by_contra h0; push Not at h0
        have : d = 0 := by omega
        have ha0 : a = 0 := Nat.eq_zero_of_gcd_eq_zero_left this
        have hk0 : k.natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_right this
        subst ha0; rw [Nat.coprime_zero_left] at hab; subst hab
        have hkz : k = 0 := Int.natAbs_eq_zero.mp hk0
        rw [hkz, mul_zero] at hqk; omega
      omega
    have hda : d ∣ a := Nat.gcd_dvd_left a k.natAbs
    have hdk : (d : ℤ) ∣ k := Int.natCast_dvd.mpr (Nat.gcd_dvd_right a k.natAbs)
    have hdb : (d : ℤ) ∣ (b : ℤ) := by
      have h1 : (d : ℤ) ∣ (q : ℤ) * k := dvd_mul_of_dvd_right hdk (q : ℤ)
      rw [hqk] at h1
      have h2 := dvd_add h1 (Int.ofNat_dvd.mpr hda)
      simpa using h2
    have hdab : d ∣ Nat.gcd a b := Nat.dvd_gcd hda (Int.ofNat_dvd.mp hdb)
    rw [hab.gcd_eq_one] at hdab
    have := Nat.le_of_dvd zero_lt_one hdab
    omega
  refine ⟨haux n₁ n₂ h12 0 (Or.inr trivial) hk.symm, ?_⟩

  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set d := Nat.gcd n₂ k.natAbs
  have hd_gt : 1 < d := by
    have hpos : 0 < d := by
      by_contra h0; push Not at h0
      have : d = 0 := by omega
      have hn20 : n₂ = 0 := Nat.eq_zero_of_gcd_eq_zero_left this
      have hk0 : k.natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_right this
      subst hn20; rw [Nat.coprime_zero_right] at h12; subst h12
      have hkz : k = 0 := Int.natAbs_eq_zero.mp hk0
      rw [hkz, mul_zero] at hk; omega
    omega
  have hdn2 : d ∣ n₂ := Nat.gcd_dvd_left n₂ k.natAbs
  have hdk : (d : ℤ) ∣ k := Int.natCast_dvd.mpr (Nat.gcd_dvd_right n₂ k.natAbs)
  have hdn1 : (d : ℤ) ∣ (n₁ : ℤ) := by
    have h1 : (d : ℤ) ∣ (q : ℤ) * k := dvd_mul_of_dvd_right hdk (q : ℤ)
    rw [← hk] at h1
    have h2 := dvd_sub (Int.ofNat_dvd.mpr hdn2) h1
    simpa using h2
  have hdab : d ∣ Nat.gcd n₁ n₂ := Nat.dvd_gcd (Int.ofNat_dvd.mp hdn1) hdn2
  rw [h12.gcd_eq_one] at hdab
  have := Nat.le_of_dvd zero_lt_one hdab
  omega

private lemma fouvry_diag_fibers {q : ℕ} {p p' : ℕ × ℕ} {h h' : ℕ}
    (_hq : 1 ≤ q) (hn₁ : 1 ≤ p.1) (hn₂ : 1 ≤ p.2) (hn₁' : 1 ≤ p'.1) (hn₂' : 1 ≤ p'.2)
    (_hh : 1 ≤ h) (_hh' : 1 ≤ h')
    (h12 : Nat.Coprime p.1 p.2) (h1'2' : Nat.Coprime p'.1 p'.2)
    (h12' : Nat.Coprime p.1 p'.2) (h1'2 : Nat.Coprime p'.1 p.2)
    (hdvd : (q : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ))) (hdvd' : (q : ℤ) ∣ ((p'.1 : ℤ) - (p'.2 : ℤ)))
    (hzero : (h : ℤ) * h5PropFouvryExp_aCoeff q p p' = (h' : ℤ) * h5PropFouvryExp_bCoeff q p p') :
    let g₁ := Nat.gcd p.1 p'.1
    let g₂ := Nat.gcd p.2 p'.2
    let u₁ := p.1 / g₁
    let u₁' := p'.1 / g₁
    let w₂ := p.2 / g₂
    let w₂' := p'.2 / g₂
    (u₁ * w₂) ∣ h ∧ (u₁' * w₂') ∣ h' ∧
    ((h / (u₁ * w₂) : ℕ) : ℤ) * h5PropFouvryExp_kQuot q p = ((h' / (u₁' * w₂') : ℕ) : ℤ) * h5PropFouvryExp_kQuot q p' := by
  intro g₁ g₂ u₁ u₁' w₂ w₂'
  have hg₁ : 1 ≤ g₁ := Nat.gcd_pos_of_pos_left p'.1 hn₁
  have hg₂ : 1 ≤ g₂ := Nat.gcd_pos_of_pos_left p'.2 hn₂
  have hp1 : g₁ * u₁ = p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p'.1)
  have hp1' : g₁ * u₁' = p'.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p'.1)
  have hp2 : g₂ * w₂ = p.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p.2 p'.2)
  have hp2' : g₂ * w₂' = p'.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p.2 p'.2)
  have hu₁ : 1 ≤ u₁ := by nlinarith only [hp1, hn₁, hg₁]
  have hu₁' : 1 ≤ u₁' := by nlinarith only [hp1', hn₁', hg₁]
  have hw₂ : 1 ≤ w₂ := by nlinarith only [hp2, hn₂, hg₂]
  have hw₂' : 1 ≤ w₂' := by nlinarith only [hp2', hn₂', hg₂]
  have hcop_u : Nat.Coprime u₁ u₁' := Nat.coprime_div_gcd_div_gcd hg₁
  have hcop_w : Nat.Coprime w₂ w₂' := Nat.coprime_div_gcd_div_gcd hg₂
  have hu₁_dvd : u₁ ∣ p.1 := ⟨g₁, by rw [mul_comm, hp1]⟩
  have hu₁'_dvd : u₁' ∣ p'.1 := ⟨g₁, by rw [mul_comm, hp1']⟩
  have hw₂_dvd : w₂ ∣ p.2 := ⟨g₂, by rw [mul_comm, hp2]⟩
  have hw₂'_dvd : w₂' ∣ p'.2 := ⟨g₂, by rw [mul_comm, hp2']⟩
  have hqdvd2 : (q : ℤ) ∣ ((p.2 : ℤ) - (p.1 : ℤ)) := by
    obtain ⟨t, ht⟩ := hdvd; exact ⟨-t, by linarith⟩
  have hqdvd2' : (q : ℤ) ∣ ((p'.2 : ℤ) - (p'.1 : ℤ)) := by
    obtain ⟨t, ht⟩ := hdvd'; exact ⟨-t, by linarith⟩
  have hk_eq : (p.2 : ℤ) - (p.1 : ℤ) = (q : ℤ) * h5PropFouvryExp_kQuot q p :=
    (Int.mul_ediv_cancel' hqdvd2).symm
  have hk'_eq : (p'.2 : ℤ) - (p'.1 : ℤ) = (q : ℤ) * h5PropFouvryExp_kQuot q p' :=
    (Int.mul_ediv_cancel' hqdvd2').symm
  obtain ⟨hk_1, hk_2⟩ := coprime_of_dvd_sub_coprime h12 hk_eq
  obtain ⟨hk'_1, hk'_2⟩ := coprime_of_dvd_sub_coprime h1'2' hk'_eq

  have hred : (h : ℤ) * h5PropFouvryExp_kQuot q p * (u₁' : ℤ) * (w₂' : ℤ) =
      (h' : ℤ) * h5PropFouvryExp_kQuot q p' * (u₁ : ℤ) * (w₂ : ℤ) := by
    dsimp only [h5PropFouvryExp_aCoeff, h5PropFouvryExp_bCoeff] at hzero
    have hg2z : ((g₂ : ℕ) : ℤ) ≠ 0 := by omega
    have hmul : ((g₂ : ℕ) : ℤ) * ((h : ℤ) * h5PropFouvryExp_kQuot q p * (u₁' : ℤ) * (w₂' : ℤ)) =
        ((g₂ : ℕ) : ℤ) * ((h' : ℤ) * h5PropFouvryExp_kQuot q p' * (u₁ : ℤ) * (w₂ : ℤ)) := by
      have hp2z : ((g₂ : ℕ) : ℤ) * (w₂ : ℤ) = (p.2 : ℤ) := by exact_mod_cast hp2
      have hp2'z : ((g₂ : ℕ) : ℤ) * (w₂' : ℤ) = (p'.2 : ℤ) := by exact_mod_cast hp2'
      calc ((g₂ : ℕ) : ℤ) * ((h : ℤ) * h5PropFouvryExp_kQuot q p * (u₁' : ℤ) * (w₂' : ℤ))
          = (h : ℤ) * (h5PropFouvryExp_kQuot q p * (u₁' : ℤ) * (((g₂ : ℕ) : ℤ) * (w₂' : ℤ))) := by ring
        _ = (h : ℤ) * (h5PropFouvryExp_kQuot q p * (u₁' : ℤ) * (p'.2 : ℤ)) := by rw [hp2'z]
        _ = (h' : ℤ) * (h5PropFouvryExp_kQuot q p' * (u₁ : ℤ) * (p.2 : ℤ)) := hzero
        _ = (h' : ℤ) * (h5PropFouvryExp_kQuot q p' * (u₁ : ℤ) * (((g₂ : ℕ) : ℤ) * (w₂ : ℤ))) := by rw [← hp2z]
        _ = _ := by ring
    exact mul_left_cancel₀ hg2z hmul
  have hu₁_h : u₁ ∣ h := by
    have hd : u₁ ∣ (h * ((h5PropFouvryExp_kQuot q p).natAbs * u₁' * w₂')) := by
      have h1 : (u₁ : ℤ) ∣ ((h : ℤ) * h5PropFouvryExp_kQuot q p * (u₁' : ℤ) * (w₂' : ℤ)) :=
        ⟨(h' : ℤ) * h5PropFouvryExp_kQuot q p' * (w₂ : ℤ), by linarith only [hred]⟩
      have h2 := Int.natCast_dvd.mp h1
      simpa [Int.natAbs_mul, mul_assoc] using h2
    have hcop : Nat.Coprime u₁ ((h5PropFouvryExp_kQuot q p).natAbs * u₁' * w₂') :=
      ((hk_1.coprime_dvd_left hu₁_dvd).mul_right hcop_u).mul_right
        ((h12'.coprime_dvd_left hu₁_dvd).coprime_dvd_right hw₂'_dvd)
    exact hcop.dvd_of_dvd_mul_right hd
  have hw₂_h : w₂ ∣ h := by
    have hd : w₂ ∣ (h * ((h5PropFouvryExp_kQuot q p).natAbs * u₁' * w₂')) := by
      have h1 : (w₂ : ℤ) ∣ ((h : ℤ) * h5PropFouvryExp_kQuot q p * (u₁' : ℤ) * (w₂' : ℤ)) :=
        ⟨(h' : ℤ) * h5PropFouvryExp_kQuot q p' * (u₁ : ℤ), by linarith only [hred]⟩
      have h2 := Int.natCast_dvd.mp h1
      simpa [Int.natAbs_mul, mul_assoc] using h2
    have hcop : Nat.Coprime w₂ ((h5PropFouvryExp_kQuot q p).natAbs * u₁' * w₂') :=
      ((hk_2.coprime_dvd_left hw₂_dvd).mul_right
        ((h1'2.symm.coprime_dvd_left hw₂_dvd).coprime_dvd_right hu₁'_dvd)).mul_right hcop_w
    exact hcop.dvd_of_dvd_mul_right hd
  have hu₁w₂_h : (u₁ * w₂) ∣ h :=
    ((h12.coprime_dvd_left hu₁_dvd).coprime_dvd_right hw₂_dvd).mul_dvd_of_dvd_of_dvd hu₁_h hw₂_h
  have hu₁'_h' : u₁' ∣ h' := by
    have hd : u₁' ∣ (h' * ((h5PropFouvryExp_kQuot q p').natAbs * u₁ * w₂)) := by
      have h1 : (u₁' : ℤ) ∣ ((h' : ℤ) * h5PropFouvryExp_kQuot q p' * (u₁ : ℤ) * (w₂ : ℤ)) :=
        ⟨(h : ℤ) * h5PropFouvryExp_kQuot q p * (w₂' : ℤ), by linarith only [hred]⟩
      have h2 := Int.natCast_dvd.mp h1
      simpa [Int.natAbs_mul, mul_assoc] using h2
    have hcop : Nat.Coprime u₁' ((h5PropFouvryExp_kQuot q p').natAbs * u₁ * w₂) :=
      ((hk'_1.coprime_dvd_left hu₁'_dvd).mul_right hcop_u.symm).mul_right
        ((h1'2.coprime_dvd_left hu₁'_dvd).coprime_dvd_right hw₂_dvd)
    exact hcop.dvd_of_dvd_mul_right hd
  have hw₂'_h' : w₂' ∣ h' := by
    have hd : w₂' ∣ (h' * ((h5PropFouvryExp_kQuot q p').natAbs * u₁ * w₂)) := by
      have h1 : (w₂' : ℤ) ∣ ((h' : ℤ) * h5PropFouvryExp_kQuot q p' * (u₁ : ℤ) * (w₂ : ℤ)) :=
        ⟨(h : ℤ) * h5PropFouvryExp_kQuot q p * (u₁' : ℤ), by linarith only [hred]⟩
      have h2 := Int.natCast_dvd.mp h1
      simpa [Int.natAbs_mul, mul_assoc] using h2
    have hcop : Nat.Coprime w₂' ((h5PropFouvryExp_kQuot q p').natAbs * u₁ * w₂) :=
      ((hk'_2.coprime_dvd_left hw₂'_dvd).mul_right
        ((h12'.symm.coprime_dvd_left hw₂'_dvd).coprime_dvd_right hu₁_dvd)).mul_right hcop_w.symm
    exact hcop.dvd_of_dvd_mul_right hd
  have hu₁'w₂'_h' : (u₁' * w₂') ∣ h' :=
    ((h1'2'.coprime_dvd_left hu₁'_dvd).coprime_dvd_right hw₂'_dvd).mul_dvd_of_dvd_of_dvd hu₁'_h' hw₂'_h'
  refine ⟨hu₁w₂_h, hu₁'w₂'_h', ?_⟩
  have hne : ((u₁ : ℤ) * (w₂ : ℤ) * (u₁' : ℤ) * (w₂' : ℤ)) ≠ 0 := by positivity
  have hh_eq : (h : ℤ) = (u₁ : ℤ) * (w₂ : ℤ) * ((h / (u₁ * w₂) : ℕ) : ℤ) := by
    have := (Nat.mul_div_cancel' hu₁w₂_h).symm
    exact_mod_cast (by simpa [mul_assoc] using this : h = u₁ * w₂ * (h / (u₁ * w₂)))
  have hh'_eq : (h' : ℤ) = (u₁' : ℤ) * (w₂' : ℤ) * ((h' / (u₁' * w₂') : ℕ) : ℤ) := by
    have := (Nat.mul_div_cancel' hu₁'w₂'_h').symm
    exact_mod_cast (by simpa [mul_assoc] using this : h' = u₁' * w₂' * (h' / (u₁' * w₂')))
  apply mul_left_cancel₀ hne
  calc ((u₁ : ℤ) * (w₂ : ℤ) * (u₁' : ℤ) * (w₂' : ℤ)) * (((h / (u₁ * w₂) : ℕ) : ℤ) * h5PropFouvryExp_kQuot q p)
      = ((u₁ : ℤ) * (w₂ : ℤ) * ((h / (u₁ * w₂) : ℕ) : ℤ)) * h5PropFouvryExp_kQuot q p * (u₁' : ℤ) * (w₂' : ℤ) := by ring
    _ = (h : ℤ) * h5PropFouvryExp_kQuot q p * (u₁' : ℤ) * (w₂' : ℤ) := by rw [← hh_eq]
    _ = (h' : ℤ) * h5PropFouvryExp_kQuot q p' * (u₁ : ℤ) * (w₂ : ℤ) := hred
    _ = ((u₁' : ℤ) * (w₂' : ℤ) * ((h' / (u₁' * w₂') : ℕ) : ℤ)) * h5PropFouvryExp_kQuot q p' * (u₁ : ℤ) * (w₂ : ℤ) := by rw [hh'_eq]
    _ = _ := by ring

lemma h5PropFouvryExp_fouvry_diag_count_le {a σ : ℤ} {Q N Δ T_div : ℝ} {H₂ : ℕ}
    {Qset : Finset ℕ} {Pset : Finset (ℕ × ℕ)}
    (ha : a ≠ 0) (hσ : σ = 1 ∨ σ = -1) (hQ : (1 : ℝ) / 2 ≤ Q) (hN : 16 ≤ N) (hΔ : 1 ≤ Δ)
    (hH₂ : 1 ≤ H₂) (hT1 : 1 ≤ T_div)
    (hQset : ∀ q ∈ Qset, 1 ≤ q ∧ Q / 2 < (q : ℝ))
    (hP_sub : ∀ p ∈ Pset, p.1 ∈ dyadicIoc N ∧ p.2 ∈ dyadicIoc N ∧ Nat.Coprime p.1 p.2)
    (hP_cross : ∀ p ∈ Pset, ∀ p' ∈ Pset, Nat.Coprime p.1 p'.2 ∧ Nat.Coprime p'.1 p.2)
    (hτ : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ max (4 * N ^ 2) ((H₂ : ℝ) * (4 * N)) → (m.divisors.card : ℝ) ≤ T_div) :
    let P_q : ℕ → Finset (ℕ × ℕ) := fun q => Pset.filter (fun p =>
      Nat.Coprime p.1 q ∧ Nat.Coprime p.2 q ∧ (q : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)) ∧ Δ ≤ |(p.1 : ℝ) - (p.2 : ℝ)|)
    (∑ q ∈ Qset, ∑ p ∈ P_q q, ∑ p' ∈ P_q q, ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂,
      if h5PropFouvryExp_lFreq a σ q p p' h h' = 0 then (1 : ℝ) else 0) ≤
      24 * T_div ^ 4 * (1 + Real.log (H₂ : ℝ)) ^ 2 * N ^ 2 * (H₂ : ℝ) := by
  intro P_q
  have hN_pos : 0 < N := by linarith only [hN]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hH₂_pos : (0 : ℝ) < (H₂ : ℝ) := by positivity

  have hper_qph : ∀ q ∈ Qset, ∀ p ∈ P_q q, ∀ h ∈ Finset.Icc 1 H₂,
      (∑ p' ∈ P_q q, ∑ h' ∈ Finset.Icc 1 H₂, if h5PropFouvryExp_lFreq a σ q p p' h h' = 0 then (1 : ℝ) else 0) ≤
      ∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors,
        2 * T_div * (1 + (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ))) := by
    intro q hq p hp h hh
    obtain ⟨hp_P, _, _, hqdvd, hdist⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1_dy, hp2_dy, h12⟩ := hP_sub p hp_P
    have hq1 : 1 ≤ q := (hQset q hq).1
    have hp1_gt : N < (p.1 : ℝ) := by
      have : (⌊N⌋₊ : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp1_dy).1
      linarith [Nat.lt_floor_add_one N]
    have hp2_gt : N < (p.2 : ℝ) := by
      have : (⌊N⌋₊ : ℝ) + 1 ≤ (p.2 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp2_dy).1
      linarith [Nat.lt_floor_add_one N]
    have hp1_pos : 1 ≤ p.1 := by have := (Finset.mem_Ioc.mp hp1_dy).1; omega
    have hp2_pos : 1 ≤ p.2 := by have := (Finset.mem_Ioc.mp hp2_dy).1; omega
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hhh2 : h ≤ H₂ := (Finset.mem_Icc.mp hh).2
    have hqdvd2 : (q : ℤ) ∣ ((p.2 : ℤ) - (p.1 : ℤ)) := by
      obtain ⟨t, ht⟩ := hqdvd; exact ⟨-t, by linarith⟩
    have hk_ne : h5PropFouvryExp_kQuot q p ≠ 0 := by
      intro h0
      have h1 : (p.2 : ℤ) - (p.1 : ℤ) = 0 := by
        have := (Int.mul_ediv_cancel' hqdvd2).symm; dsimp only [h5PropFouvryExp_kQuot] at h0; rw [h0, mul_zero] at this; exact this
      have h1r : (p.1 : ℝ) - (p.2 : ℝ) = 0 := by
        have : (p.2 : ℝ) - (p.1 : ℝ) = 0 := by exact_mod_cast h1
        linarith only [this]
      rw [h1r, abs_zero] at hdist; linarith only [hdist, hΔ]
    have hk_le : ((h5PropFouvryExp_kQuot q p).natAbs : ℝ) ≤ 2 * N := by
      have h1 : (p.2 : ℤ) - (p.1 : ℤ) = (q : ℤ) * h5PropFouvryExp_kQuot q p := (Int.mul_ediv_cancel' hqdvd2).symm
      have habs : q * (h5PropFouvryExp_kQuot q p).natAbs = ((p.2 : ℤ) - (p.1 : ℤ)).natAbs := by
        have := congrArg Int.natAbs h1; simpa [Int.natAbs_mul] using this.symm
      have hle : (h5PropFouvryExp_kQuot q p).natAbs ≤ ((p.2 : ℤ) - (p.1 : ℤ)).natAbs := by
        calc (h5PropFouvryExp_kQuot q p).natAbs = 1 * (h5PropFouvryExp_kQuot q p).natAbs := (one_mul _).symm
          _ ≤ q * (h5PropFouvryExp_kQuot q p).natAbs := Nat.mul_le_mul_right _ hq1
          _ = _ := habs
      have hp1_le : (p.1 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp1_dy).2).trans (Nat.floor_le (by positivity))
      have hp2_le : (p.2 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp2_dy).2).trans (Nat.floor_le (by positivity))
      have hdiff : (((p.2 : ℤ) - (p.1 : ℤ)).natAbs : ℝ) ≤ 2 * N := by
        rw [h5PropFouvryExp_natAbs_sub_nat_cast_eq, abs_le]
        constructor <;> linarith only [hp1_gt, hp1_le, hp2_gt, hp2_le]
      exact (Nat.cast_le.mpr hle).trans hdiff

    set S_valid := ((P_q q) ×ˢ Finset.Icc 1 H₂).filter (fun x => h5PropFouvryExp_lFreq a σ q p x.1 h x.2 = 0)
    have hlhs_eq : (∑ p' ∈ P_q q, ∑ h' ∈ Finset.Icc 1 H₂, if h5PropFouvryExp_lFreq a σ q p p' h h' = 0 then (1 : ℝ) else 0) =
        (S_valid.card : ℝ) := by
      rw [← Finset.sum_product']
      simp [S_valid, Finset.sum_boole]
    rw [hlhs_eq]
    have hmap_mem : ∀ x ∈ S_valid,
        p.1 / Nat.gcd p.1 x.1.1 ∈ (Nat.gcd h p.1).divisors ∧
        p.2 / Nat.gcd p.2 x.1.2 ∈ (Nat.gcd (h / (p.1 / Nat.gcd p.1 x.1.1)) p.2).divisors := by
      intro x hx
      obtain ⟨hx_prod, hlf⟩ := Finset.mem_filter.mp hx
      obtain ⟨hp', hh'⟩ := Finset.mem_product.mp hx_prod
      obtain ⟨hp'_P, _, _, hqdvd', _⟩ := Finset.mem_filter.mp hp'
      obtain ⟨hp1'_dy, hp2'_dy, h1'2'⟩ := hP_sub x.1 hp'_P
      obtain ⟨h12', h1'2⟩ := hP_cross p hp_P x.1 hp'_P
      have hzero : (h : ℤ) * h5PropFouvryExp_aCoeff q p x.1 = (x.2 : ℤ) * h5PropFouvryExp_bCoeff q p x.1 := by
        dsimp only [h5PropFouvryExp_lFreq] at hlf
        have haσ : (-a * σ) ≠ 0 := by rcases hσ with rfl | rfl <;> omega
        have := (mul_eq_zero.mp hlf).resolve_left haσ
        linarith only [this]
      have hfib := fouvry_diag_fibers hq1 hp1_pos hp2_pos
        (by have := (Finset.mem_Ioc.mp hp1'_dy).1; omega)
        (by have := (Finset.mem_Ioc.mp hp2'_dy).1; omega)
        hh1 (Finset.mem_Icc.mp hh').1 h12 h1'2' h12' h1'2 hqdvd hqdvd' hzero
      set u₁ := p.1 / Nat.gcd p.1 x.1.1
      set w₂ := p.2 / Nat.gcd p.2 x.1.2
      have hu₁_dvd_p1 : u₁ ∣ p.1 := ⟨Nat.gcd p.1 x.1.1, by rw [mul_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 x.1.1)]⟩
      have hw₂_dvd_p2 : w₂ ∣ p.2 := ⟨Nat.gcd p.2 x.1.2, by rw [mul_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left p.2 x.1.2)]⟩
      have hu₁_dvd_h : u₁ ∣ h := (dvd_mul_right u₁ w₂).trans hfib.1
      have hw₂_dvd_hu : w₂ ∣ (h / u₁) := by
        obtain ⟨t, ht⟩ := hfib.1
        have hu₁_pos : 0 < u₁ := Nat.div_pos (Nat.le_of_dvd hp1_pos (Nat.gcd_dvd_left _ _))
          (Nat.gcd_pos_of_pos_left _ hp1_pos)
        exact ⟨t, by
          have : h = u₁ * (w₂ * t) := by rw [ht]; ring
          rw [this, Nat.mul_div_cancel_left _ hu₁_pos]⟩
      refine ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hu₁_dvd_h hu₁_dvd_p1, (Nat.gcd_pos_of_pos_left _ hh1).ne'⟩,
        Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hw₂_dvd_hu hw₂_dvd_p2, ?_⟩⟩
      exact (Nat.gcd_pos_of_pos_right _ hp2_pos).ne'
    have hcard_split : (S_valid.card : ℝ) ≤
        ∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors,
          ((S_valid.filter (fun x => p.1 / Nat.gcd p.1 x.1.1 = u₁ ∧ p.2 / Nat.gcd p.2 x.1.2 = w₂)).card : ℝ) := by
      have hsub : S_valid ⊆ ((Nat.gcd h p.1).divisors.biUnion fun u₁ =>
          (Nat.gcd (h / u₁) p.2).divisors.biUnion fun w₂ =>
            S_valid.filter (fun x => p.1 / Nat.gcd p.1 x.1.1 = u₁ ∧ p.2 / Nat.gcd p.2 x.1.2 = w₂)) := by
        intro x hx
        obtain ⟨h1, h2⟩ := hmap_mem x hx
        exact Finset.mem_biUnion.mpr ⟨_, h1, Finset.mem_biUnion.mpr ⟨_, h2, Finset.mem_filter.mpr ⟨hx, rfl, rfl⟩⟩⟩
      have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h2 : (∑ u₁ ∈ (Nat.gcd h p.1).divisors,
          ((Nat.gcd (h / u₁) p.2).divisors.biUnion fun w₂ =>
            S_valid.filter (fun x => p.1 / Nat.gcd p.1 x.1.1 = u₁ ∧ p.2 / Nat.gcd p.2 x.1.2 = w₂)).card) ≤
          ∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors,
            (S_valid.filter (fun x => p.1 / Nat.gcd p.1 x.1.1 = u₁ ∧ p.2 / Nat.gcd p.2 x.1.2 = w₂)).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      exact_mod_cast (h1.trans h2)
    refine hcard_split.trans (Finset.sum_le_sum fun u₁ hu₁ => Finset.sum_le_sum fun w₂ hw₂ => ?_)

    set Fiber := S_valid.filter (fun x => p.1 / Nat.gcd p.1 x.1.1 = u₁ ∧ p.2 / Nat.gcd p.2 x.1.2 = w₂)
    have hu₁_pos : 1 ≤ u₁ := Nat.pos_of_mem_divisors hu₁
    have hw₂_pos : 1 ≤ w₂ := Nat.pos_of_mem_divisors hw₂
    have hu₁_dvd_p1 : u₁ ∣ p.1 := (Nat.dvd_of_mem_divisors hu₁).trans (Nat.gcd_dvd_right h p.1)
    have hw₂_dvd_p2 : w₂ ∣ p.2 := (Nat.dvd_of_mem_divisors hw₂).trans (Nat.gcd_dvd_right (h / u₁) p.2)
    have hu₁_dvd_h : u₁ ∣ h := (Nat.dvd_of_mem_divisors hu₁).trans (Nat.gcd_dvd_left h p.1)
    have hw₂_dvd_hu : w₂ ∣ (h / u₁) := (Nat.dvd_of_mem_divisors hw₂).trans (Nat.gcd_dvd_left (h / u₁) p.2)
    have hu₁w₂_dvd_h : (u₁ * w₂) ∣ h := by
      obtain ⟨t, ht⟩ := hw₂_dvd_hu
      refine ⟨t, ?_⟩
      calc h = u₁ * (h / u₁) := (Nat.mul_div_cancel' hu₁_dvd_h).symm
        _ = u₁ * (w₂ * t) := by rw [ht]
        _ = (u₁ * w₂) * t := by ring
    set g₁ := p.1 / u₁
    set g₂ := p.2 / w₂
    have hg₁_eq : g₁ * u₁ = p.1 := Nat.div_mul_cancel hu₁_dvd_p1
    have hg₂_eq : g₂ * w₂ = p.2 := Nat.div_mul_cancel hw₂_dvd_p2
    have hg₁_pos : 1 ≤ g₁ := by nlinarith only [hg₁_eq, hp1_pos, hu₁_pos]
    have hg₂_pos : 1 ≤ g₂ := by nlinarith only [hg₂_eq, hp2_pos, hw₂_pos]
    have hg₁_dvd : g₁ ∣ p.1 := ⟨u₁, hg₁_eq.symm⟩
    have hg₂_dvd : g₂ ∣ p.2 := ⟨w₂, hg₂_eq.symm⟩
    have hcop_g : Nat.Coprime g₁ g₂ := (h12.coprime_dvd_left hg₁_dvd).coprime_dvd_right hg₂_dvd
    set t := h / (u₁ * w₂)
    have ht_pos : 1 ≤ t := Nat.div_pos (Nat.le_of_dvd hh1 hu₁w₂_dvd_h) (Nat.mul_pos hu₁_pos hw₂_pos)
    set M := t * (h5PropFouvryExp_kQuot q p).natAbs
    have hM_pos : 1 ≤ M := Nat.mul_pos ht_pos (Int.natAbs_pos.mpr hk_ne)
    have hM_le : (M : ℝ) ≤ (H₂ : ℝ) * (4 * N) := by
      have ht_le : (t : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast (Nat.div_le_self h (u₁ * w₂)).trans hhh2
      have := mul_le_mul ht_le hk_le (Nat.cast_nonneg _) (by positivity)
      dsimp only [M]; push_cast; linarith only [this, show (H₂ : ℝ) * (2 * N) ≤ (H₂ : ℝ) * (4 * N) by nlinarith only [hH₂_pos, hN_pos]]

    have hfib_sub : Fiber ⊆ M.divisors.biUnion fun t' =>
        (Finset.univ : Finset Bool).biUnion fun negk =>
          Fiber.filter (fun x =>
            x.2 / ((x.1.1 / g₁) * (x.1.2 / g₂)) = t' ∧ decide (h5PropFouvryExp_kQuot q x.1 < 0) = negk) := by
      intro x hx
      obtain ⟨hx_S, hu₁_x, hw₂_x⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx_prod, hlf⟩ := Finset.mem_filter.mp hx_S
      obtain ⟨hp', hh'⟩ := Finset.mem_product.mp hx_prod
      obtain ⟨hp'_P, _, _, hqdvd', _⟩ := Finset.mem_filter.mp hp'
      obtain ⟨hp1'_dy, hp2'_dy, h1'2'⟩ := hP_sub x.1 hp'_P
      obtain ⟨h12', h1'2⟩ := hP_cross p hp_P x.1 hp'_P
      have hzero : (h : ℤ) * h5PropFouvryExp_aCoeff q p x.1 = (x.2 : ℤ) * h5PropFouvryExp_bCoeff q p x.1 := by
        dsimp only [h5PropFouvryExp_lFreq] at hlf
        have haσ : (-a * σ) ≠ 0 := by rcases hσ with rfl | rfl <;> omega
        linarith only [(mul_eq_zero.mp hlf).resolve_left haσ]
      have hfib := fouvry_diag_fibers hq1 hp1_pos hp2_pos
        (by have := (Finset.mem_Ioc.mp hp1'_dy).1; omega)
        (by have := (Finset.mem_Ioc.mp hp2'_dy).1; omega)
        hh1 (Finset.mem_Icc.mp hh').1 h12 h1'2' h12' h1'2 hqdvd hqdvd' hzero
      have hg1_x : Nat.gcd p.1 x.1.1 = g₁ := by
        have h1 : Nat.gcd p.1 x.1.1 * u₁ = p.1 := by rw [← hu₁_x]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        exact Nat.eq_of_mul_eq_mul_right hu₁_pos (h1.trans hg₁_eq.symm)
      have hg2_x : Nat.gcd p.2 x.1.2 = g₂ := by
        have h1 : Nat.gcd p.2 x.1.2 * w₂ = p.2 := by rw [← hw₂_x]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        exact Nat.eq_of_mul_eq_mul_right hw₂_pos (h1.trans hg₂_eq.symm)
      have hprod_eq : (x.2 / ((x.1.1 / g₁) * (x.1.2 / g₂))) * (h5PropFouvryExp_kQuot q x.1).natAbs = M := by
        have h3 := congrArg Int.natAbs hfib.2.2
        rw [hu₁_x, hw₂_x, hg1_x, hg2_x] at h3
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at h3
        exact h3.symm
      have ht'_mem : x.2 / ((x.1.1 / g₁) * (x.1.2 / g₂)) ∈ M.divisors :=
        Nat.mem_divisors.mpr ⟨⟨(h5PropFouvryExp_kQuot q x.1).natAbs, hprod_eq.symm⟩, by omega⟩
      exact Finset.mem_biUnion.mpr ⟨_, ht'_mem, Finset.mem_biUnion.mpr
        ⟨decide (h5PropFouvryExp_kQuot q x.1 < 0), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, rfl, rfl⟩⟩⟩
    have hfib_card : (Fiber.card : ℝ) ≤
        ∑ t' ∈ M.divisors, ∑ negk : Bool,
          ((Fiber.filter (fun x =>
            x.2 / ((x.1.1 / g₁) * (x.1.2 / g₂)) = t' ∧ decide (h5PropFouvryExp_kQuot q x.1 < 0) = negk)).card : ℝ) := by
      have h1 := (Finset.card_le_card hfib_sub).trans Finset.card_biUnion_le
      have h2 : (∑ t' ∈ M.divisors,
          ((Finset.univ : Finset Bool).biUnion fun negk =>
            Fiber.filter (fun x =>
              x.2 / ((x.1.1 / g₁) * (x.1.2 / g₂)) = t' ∧ decide (h5PropFouvryExp_kQuot q x.1 < 0) = negk)).card) ≤
          ∑ t' ∈ M.divisors, ∑ negk : Bool,
            (Fiber.filter (fun x =>
              x.2 / ((x.1.1 / g₁) * (x.1.2 / g₂)) = t' ∧ decide (h5PropFouvryExp_kQuot q x.1 < 0) = negk)).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      exact_mod_cast (h1.trans h2)

    have hsub_le : ∀ t' ∈ M.divisors, ∀ negk : Bool,
        ((Fiber.filter (fun x =>
          x.2 / ((x.1.1 / g₁) * (x.1.2 / g₂)) = t' ∧ decide (h5PropFouvryExp_kQuot q x.1 < 0) = negk)).card : ℝ) ≤
        1 + (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ)) := by
      intro t' ht' negk
      set SF := Fiber.filter (fun x =>
        x.2 / ((x.1.1 / g₁) * (x.1.2 / g₂)) = t' ∧ decide (h5PropFouvryExp_kQuot q x.1 < 0) = negk)
      by_cases hSF : SF.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hSF

        have hSF_k : ∀ x ∈ SF, h5PropFouvryExp_kQuot q x.1 = h5PropFouvryExp_kQuot q x₀.1 ∧ g₁ ∣ x.1.1 ∧ g₂ ∣ x.1.2 ∧
            x.1.1 / g₁ ∈ Finset.Icc 1 (⌊2 * N⌋₊ / g₁) ∧
            (g₂ : ℤ) ∣ (((x.1.1 / g₁ : ℕ) : ℤ) - ((x₀.1.1 / g₁ : ℕ) : ℤ)) ∧
            x.1.2 = Int.toNat ((x.1.1 : ℤ) + (q : ℤ) * h5PropFouvryExp_kQuot q x₀.1) ∧
            x.2 = (x.1.1 / g₁) * (x.1.2 / g₂) * t' := by
          intro x hx
          have hcore : ∀ y ∈ SF,
              (t' * (h5PropFouvryExp_kQuot q y.1).natAbs = M ∧ decide (h5PropFouvryExp_kQuot q y.1 < 0) = negk ∧
               g₁ ∣ y.1.1 ∧ g₂ ∣ y.1.2 ∧ (y.1.2 : ℤ) - (y.1.1 : ℤ) = (q : ℤ) * h5PropFouvryExp_kQuot q y.1 ∧
               y.2 = (y.1.1 / g₁) * (y.1.2 / g₂) * t' ∧
               1 ≤ y.1.1 / g₁ ∧ y.1.1 / g₁ ≤ ⌊2 * N⌋₊ / g₁) := by
            intro y hy
            obtain ⟨hy_F, ht'y, hnegy⟩ := Finset.mem_filter.mp hy
            obtain ⟨hy_S, hu1y, hw2y⟩ := Finset.mem_filter.mp hy_F
            obtain ⟨hy_prod, hlfy⟩ := Finset.mem_filter.mp hy_S
            obtain ⟨hp', hh'⟩ := Finset.mem_product.mp hy_prod
            obtain ⟨hp'_P, _, _, hqdvd', _⟩ := Finset.mem_filter.mp hp'
            obtain ⟨hp1'_dy, hp2'_dy, h1'2'⟩ := hP_sub y.1 hp'_P
            obtain ⟨h12', h1'2⟩ := hP_cross p hp_P y.1 hp'_P
            have hzero : (h : ℤ) * h5PropFouvryExp_aCoeff q p y.1 = (y.2 : ℤ) * h5PropFouvryExp_bCoeff q p y.1 := by
              dsimp only [h5PropFouvryExp_lFreq] at hlfy
              have haσ : (-a * σ) ≠ 0 := by rcases hσ with rfl | rfl <;> omega
              linarith only [(mul_eq_zero.mp hlfy).resolve_left haσ]
            have hp1'_pos : 1 ≤ y.1.1 := by have := (Finset.mem_Ioc.mp hp1'_dy).1; omega
            have hp2'_pos : 1 ≤ y.1.2 := by have := (Finset.mem_Ioc.mp hp2'_dy).1; omega
            have hfib := fouvry_diag_fibers hq1 hp1_pos hp2_pos hp1'_pos hp2'_pos
              hh1 (Finset.mem_Icc.mp hh').1 h12 h1'2' h12' h1'2 hqdvd hqdvd' hzero
            have hg1_y : Nat.gcd p.1 y.1.1 = g₁ := by
              have h1 : Nat.gcd p.1 y.1.1 * u₁ = p.1 := by rw [← hu1y]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
              exact Nat.eq_of_mul_eq_mul_right hu₁_pos (h1.trans hg₁_eq.symm)
            have hg2_y : Nat.gcd p.2 y.1.2 = g₂ := by
              have h1 : Nat.gcd p.2 y.1.2 * w₂ = p.2 := by rw [← hw2y]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
              exact Nat.eq_of_mul_eq_mul_right hw₂_pos (h1.trans hg₂_eq.symm)
            have hg1_dy : g₁ ∣ y.1.1 := hg1_y ▸ Nat.gcd_dvd_right p.1 y.1.1
            have hg2_dy : g₂ ∣ y.1.2 := hg2_y ▸ Nat.gcd_dvd_right p.2 y.1.2
            have hprod_eq : t' * (h5PropFouvryExp_kQuot q y.1).natAbs = M := by
              have h3 := congrArg Int.natAbs hfib.2.2
              rw [hu1y, hw2y, hg1_y, hg2_y, ht'y] at h3
              simp only [Int.natAbs_mul, Int.natAbs_natCast] at h3
              exact h3.symm
            have hqdvd2' : (q : ℤ) ∣ ((y.1.2 : ℤ) - (y.1.1 : ℤ)) := by
              obtain ⟨s, hs⟩ := hqdvd'; exact ⟨-s, by linarith⟩
            have hy2_eq : y.2 = (y.1.1 / g₁) * (y.1.2 / g₂) * t' := by
              rw [← ht'y]
              have hd := hfib.2.1; rw [hg1_y, hg2_y] at hd
              exact (Nat.mul_div_cancel' hd).symm
            exact ⟨hprod_eq, hnegy, hg1_dy, hg2_dy, (Int.mul_ediv_cancel' hqdvd2').symm, hy2_eq,
              Nat.div_pos (Nat.le_of_dvd hp1'_pos hg1_dy) hg₁_pos,
              Nat.div_le_div_right (Finset.mem_Ioc.mp hp1'_dy).2⟩
          obtain ⟨hM_x, hneg_x, hg1_x, hg2_x, hdiff_x, hy2_x, hlo_x, hhi_x⟩ := hcore x hx
          obtain ⟨hM_0, hneg_0, hg1_0, hg2_0, hdiff_0, _, _, _⟩ := hcore x₀ hx₀
          have ht'_pos : 1 ≤ t' := Nat.pos_of_mem_divisors ht'
          have hk_abs : (h5PropFouvryExp_kQuot q x.1).natAbs = (h5PropFouvryExp_kQuot q x₀.1).natAbs :=
            Nat.eq_of_mul_eq_mul_left ht'_pos (hM_x.trans hM_0.symm)
          have hk_eq : h5PropFouvryExp_kQuot q x.1 = h5PropFouvryExp_kQuot q x₀.1 := by
            have hsign : (h5PropFouvryExp_kQuot q x.1 < 0) ↔ (h5PropFouvryExp_kQuot q x₀.1 < 0) := by
              have := hneg_x.trans hneg_0.symm; simpa using this
            rcases Int.natAbs_eq_natAbs_iff.mp hk_abs with h | h
            · exact h
            · by_cases hz : h5PropFouvryExp_kQuot q x₀.1 = 0
              · rw [hz, neg_zero] at h; rw [h, hz]
              · exfalso
                by_cases hlt : h5PropFouvryExp_kQuot q x₀.1 < 0
                · have hlt2 := hsign.mpr hlt; omega
                · have hlt2 : ¬ h5PropFouvryExp_kQuot q x.1 < 0 := fun hc => hlt (hsign.mp hc); omega
          have hcong : (g₂ : ℤ) ∣ (((x.1.1 / g₁ : ℕ) : ℤ) - ((x₀.1.1 / g₁ : ℕ) : ℤ)) := by
            have h1 : (g₁ : ℤ) * (((x.1.1 / g₁ : ℕ) : ℤ) - ((x₀.1.1 / g₁ : ℕ) : ℤ)) =
                (g₂ : ℤ) * (((x.1.2 / g₂ : ℕ) : ℤ) - ((x₀.1.2 / g₂ : ℕ) : ℤ)) := by
              have hx1 : (g₁ : ℤ) * ((x.1.1 / g₁ : ℕ) : ℤ) = (x.1.1 : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hg1_x
              have hx01 : (g₁ : ℤ) * ((x₀.1.1 / g₁ : ℕ) : ℤ) = (x₀.1.1 : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hg1_0
              have hx2 : (g₂ : ℤ) * ((x.1.2 / g₂ : ℕ) : ℤ) = (x.1.2 : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hg2_x
              have hx02 : (g₂ : ℤ) * ((x₀.1.2 / g₂ : ℕ) : ℤ) = (x₀.1.2 : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hg2_0
              rw [mul_sub, mul_sub, hx1, hx01, hx2, hx02]
              rw [hk_eq] at hdiff_x; linarith only [hdiff_x, hdiff_0]
            have hd : (g₂ : ℤ) ∣ ((g₁ : ℤ) * (((x.1.1 / g₁ : ℕ) : ℤ) - ((x₀.1.1 / g₁ : ℕ) : ℤ))) :=
              ⟨((x.1.2 / g₂ : ℕ) : ℤ) - ((x₀.1.2 / g₂ : ℕ) : ℤ), h1⟩
            exact (Int.isCoprime_iff_nat_coprime (a := (g₂ : ℤ)) (b := (g₁ : ℤ))).mpr (by simpa using hcop_g.symm) |>.dvd_of_dvd_mul_left hd
          refine ⟨hk_eq, hg1_x, hg2_x, Finset.mem_Icc.mpr ⟨hlo_x, hhi_x⟩, hcong, ?_, hy2_x⟩
          rw [hk_eq] at hdiff_x
          have : (x.1.2 : ℤ) = (x.1.1 : ℤ) + (q : ℤ) * h5PropFouvryExp_kQuot q x₀.1 := by linarith only [hdiff_x]
          omega

        set T_u : Finset ℕ := (Finset.Icc 1 (⌊2 * N⌋₊ / g₁)).filter (fun u : ℕ => (g₂ : ℤ) ∣ ((u : ℤ) - ((x₀.1.1 / g₁ : ℕ) : ℤ)))
        have hcard_inj : SF.card ≤ T_u.card := by
          refine Finset.card_le_card_of_injOn (fun x => x.1.1 / g₁) ?_ ?_
          · intro x hx
            obtain ⟨_, _, _, hmem, hcong, _, _⟩ := hSF_k x hx
            exact Finset.mem_filter.mpr ⟨hmem, hcong⟩
          · intro x hx y hy hxy
            dsimp only at hxy
            obtain ⟨_, hg1_x, _, _, _, hx2, hx_h⟩ := hSF_k x hx
            obtain ⟨_, hg1_y, _, _, _, hy2, hy_h⟩ := hSF_k y hy
            have h1 : x.1.1 = y.1.1 := by
              rw [← Nat.mul_div_cancel' hg1_x, ← Nat.mul_div_cancel' hg1_y, hxy]
            have h2 : x.1.2 = y.1.2 := by rw [hx2, hy2, h1]
            have h3 : x.2 = y.2 := by rw [hx_h, hy_h, h1, h2]
            exact Prod.ext (Prod.ext h1 h2) h3
        have hTu_le := h5PropFouvryExp_card_cong_Icc_le (K := ⌊2 * N⌋₊ / g₁) hg₂_pos ((x₀.1.1 / g₁ : ℕ) : ℤ)
        have hdiv_le : ((⌊2 * N⌋₊ / g₁ : ℕ) : ℝ) / (g₂ : ℝ) ≤ (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ)) := by
          have h1 : ((⌊2 * N⌋₊ / g₁ : ℕ) : ℝ) ≤ (2 * N) / (g₁ : ℝ) := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < (g₁ : ℝ))]
            exact (by exact_mod_cast Nat.div_mul_le_self ⌊2 * N⌋₊ g₁ :
              ((⌊2 * N⌋₊ / g₁ : ℕ) : ℝ) * (g₁ : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
          have h2 : ((⌊2 * N⌋₊ / g₁ : ℕ) : ℝ) / (g₂ : ℝ) ≤ (2 * N) / ((g₁ : ℝ) * (g₂ : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h1' := (le_div_iff₀ (by positivity : (0 : ℝ) < (g₁ : ℝ))).mp h1
            nlinarith only [h1', show (0 : ℝ) < (g₂ : ℝ) by positivity]
          have hg12_gt : N ^ 2 ≤ ((g₁ : ℝ) * (g₂ : ℝ)) * ((u₁ : ℝ) * (w₂ : ℝ)) := by
            have heq : ((g₁ : ℝ) * (g₂ : ℝ)) * ((u₁ : ℝ) * (w₂ : ℝ)) = (p.1 : ℝ) * (p.2 : ℝ) := by
              have h1r : (g₁ : ℝ) * (u₁ : ℝ) = (p.1 : ℝ) := by exact_mod_cast hg₁_eq
              have h2r : (g₂ : ℝ) * (w₂ : ℝ) = (p.2 : ℝ) := by exact_mod_cast hg₂_eq
              calc ((g₁ : ℝ) * (g₂ : ℝ)) * ((u₁ : ℝ) * (w₂ : ℝ))
                  = ((g₁ : ℝ) * (u₁ : ℝ)) * ((g₂ : ℝ) * (w₂ : ℝ)) := by ring
                _ = (p.1 : ℝ) * (p.2 : ℝ) := by rw [h1r, h2r]
            rw [heq]; nlinarith only [hp1_gt, hp2_gt, hN_pos]
          have h3 : (2 * N) / ((g₁ : ℝ) * (g₂ : ℝ)) ≤ (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ)) := by
            rw [div_le_iff₀ (by positivity)]
            have : (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ)) * ((g₁ : ℝ) * (g₂ : ℝ)) =
                (2 / N) * (((g₁ : ℝ) * (g₂ : ℝ)) * ((u₁ : ℝ) * (w₂ : ℝ))) := by ring
            rw [this]
            have hm := mul_le_mul_of_nonneg_left hg12_gt (show 0 ≤ 2 / N by positivity)
            refine le_trans (le_of_eq ?_) hm
            field_simp [hN_pos.ne']
          exact h2.trans h3
        have hc1 : (SF.card : ℝ) ≤ (T_u.card : ℝ) := by exact_mod_cast hcard_inj
        linarith only [hc1, hTu_le, hdiv_le]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSF, Finset.card_empty, Nat.cast_zero]; positivity
    have hM_div : (M.divisors.card : ℝ) ≤ T_div := hτ M hM_pos (hM_le.trans (le_max_right _ _))
    refine hfib_card.trans ((Finset.sum_le_sum fun t' ht' => Finset.sum_le_sum fun negk _ => hsub_le t' ht' negk).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    have h1 := mul_le_mul_of_nonneg_right hM_div (show 0 ≤ 2 * (1 + 2 / N * ((u₁ : ℝ) * (w₂ : ℝ))) by positivity)
    exact (le_of_eq (by ring)).trans (h1.trans_eq (by ring))

  have hsum_q : (∑ q ∈ Qset, ∑ p ∈ P_q q, ∑ p' ∈ P_q q, ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂,
        if h5PropFouvryExp_lFreq a σ q p p' h h' = 0 then (1 : ℝ) else 0) ≤
      2 * T_div ^ 2 * ∑ p ∈ Pset, ∑ h ∈ Finset.Icc 1 H₂,
        ∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors,
          (1 + (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ))) := by

    have h1 : (∑ q ∈ Qset, ∑ p ∈ P_q q, ∑ p' ∈ P_q q, ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂,
          if h5PropFouvryExp_lFreq a σ q p p' h h' = 0 then (1 : ℝ) else 0) ≤
        ∑ q ∈ Qset, ∑ p ∈ P_q q, ∑ h ∈ Finset.Icc 1 H₂,
          ∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors,
            2 * T_div * (1 + (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ))) := by
      refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun p hp => ?_
      have hsw : (∑ p' ∈ P_q q, ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂,
            if h5PropFouvryExp_lFreq a σ q p p' h h' = 0 then (1 : ℝ) else 0) =
          ∑ h ∈ Finset.Icc 1 H₂, ∑ p' ∈ P_q q, ∑ h' ∈ Finset.Icc 1 H₂,
            if h5PropFouvryExp_lFreq a σ q p p' h h' = 0 then (1 : ℝ) else 0 := Finset.sum_comm
      rw [hsw]
      exact Finset.sum_le_sum fun h hh => hper_qph q hq p hp h hh
    refine h1.trans ?_
    have hswap2 : (∑ q ∈ Qset, ∑ p ∈ P_q q, ∑ h ∈ Finset.Icc 1 H₂,
          ∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors,
            2 * T_div * (1 + (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ)))) =
        ∑ p ∈ Pset, ((Qset.filter (fun q => p ∈ P_q q)).card : ℝ) *
          (∑ h ∈ Finset.Icc 1 H₂, ∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors,
            2 * T_div * (1 + (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ)))) := by
      let F : ℕ × ℕ → ℝ := fun p => ∑ h ∈ Finset.Icc 1 H₂,
        ∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors,
          2 * T_div * (1 + (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ)))
      calc (∑ q ∈ Qset, ∑ p ∈ P_q q, F p)
          = ∑ q ∈ Qset, ∑ p ∈ Pset, if p ∈ P_q q then F p else 0 := by
              apply Finset.sum_congr rfl; intro q _
              rw [← Finset.sum_filter]
              apply Finset.sum_congr _ (fun _ _ => rfl)
              ext p; simp only [Finset.mem_filter, P_q]; tauto
        _ = ∑ p ∈ Pset, ∑ q ∈ Qset, if p ∈ P_q q then F p else 0 := Finset.sum_comm
        _ = ∑ p ∈ Pset, ((Qset.filter (fun q => p ∈ P_q q)).card : ℝ) * F p := by
              apply Finset.sum_congr rfl; intro p _
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hswap2]
    have hq_card : ∀ p ∈ Pset, ((Qset.filter (fun q => p ∈ P_q q)).card : ℝ) ≤ T_div := by
      intro p hp_P
      by_cases hne : (Qset.filter (fun q => p ∈ P_q q)).Nonempty
      · obtain ⟨q₀, hq₀⟩ := hne
        obtain ⟨_, _, _, _, hdist⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq₀).2
        have hne_diff : ((p.1 : ℤ) - (p.2 : ℤ)) ≠ 0 := by
          intro h0; have h0r : (p.1 : ℝ) - (p.2 : ℝ) = 0 := by exact_mod_cast h0
          rw [h0r, abs_zero] at hdist; linarith only [hdist, hΔ]
        set D := ((p.1 : ℤ) - (p.2 : ℤ)).natAbs
        have hD_pos : 1 ≤ D := Int.natAbs_pos.mpr hne_diff
        have hsub_D : Qset.filter (fun q => p ∈ P_q q) ⊆ D.divisors := by
          intro q hq
          have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).2).2.2.2.1
          exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hd, by omega⟩
        obtain ⟨hp1_dy, hp2_dy, _⟩ := hP_sub p hp_P
        have hp1_le : (p.1 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp1_dy).2).trans (Nat.floor_le (by positivity))
        have hp2_le : (p.2 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp2_dy).2).trans (Nat.floor_le (by positivity))
        have hD_le : (D : ℝ) ≤ 4 * N ^ 2 := by
          have h1 : (D : ℝ) ≤ 2 * N := by
            dsimp only [D]; rw [h5PropFouvryExp_natAbs_sub_nat_cast_eq, abs_le]
            constructor <;> linarith only [hp1_le, hp2_le, hN_pos]
          nlinarith only [h1, hN]
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub_D)).trans (hτ D hD_pos (hD_le.trans (le_max_left _ _)))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
    refine (Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hq_card p hp)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)).trans_eq ?_
    rw [← Finset.mul_sum]
    have hpull : ∀ p ∈ Pset,
        (∑ h ∈ Finset.Icc 1 H₂, ∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors,
          2 * T_div * (1 + (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ)))) =
        (2 * T_div) * ∑ h ∈ Finset.Icc 1 H₂, ∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors,
          (1 + (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ))) := fun p _ => by
      simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum]; ring

  have hpart1 : (∑ p ∈ Pset, ∑ h ∈ Finset.Icc 1 H₂,
        ∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors, (1 : ℝ)) ≤
      4 * N ^ 2 * (H₂ : ℝ) * T_div ^ 2 := by
    have hPsub_box : Pset ⊆ dyadicIoc N ×ˢ dyadicIoc N := fun p hp =>
      Finset.mem_product.mpr ⟨(hP_sub p hp).1, (hP_sub p hp).2.1⟩
    have hper : ∀ p ∈ Pset, ∀ h ∈ Finset.Icc 1 H₂,
        (∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors, (1 : ℝ)) ≤ T_div ^ 2 := by
      intro p _ h hh
      have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
      have hhh2 : (h : ℝ) ≤ (H₂ : ℝ) * (4 * N) := by
        have : (h : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh).2
        nlinarith only [this, hN]
      have hd1 : ((Nat.gcd h p.1).divisors.card : ℝ) ≤ T_div := by
        have hsub : (Nat.gcd h p.1).divisors ⊆ h.divisors := Nat.divisors_subset_of_dvd (by omega) (Nat.gcd_dvd_left h p.1)
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hτ h hh1 (hhh2.trans (le_max_right _ _)))
      have hinner : ∀ u₁ ∈ (Nat.gcd h p.1).divisors,
          (∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors, (1 : ℝ)) ≤ T_div := by
        intro u₁ hu₁
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hu1_dvd : u₁ ∣ h := (Nat.dvd_of_mem_divisors hu₁).trans (Nat.gcd_dvd_left h p.1)
        have hsub : (Nat.gcd (h / u₁) p.2).divisors ⊆ h.divisors :=
          Nat.divisors_subset_of_dvd (by omega) ((Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd hu1_dvd))
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hτ h hh1 (hhh2.trans (le_max_right _ _)))
      calc (∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors, (1 : ℝ))
          ≤ ∑ _u₁ ∈ (Nat.gcd h p.1).divisors, T_div := Finset.sum_le_sum hinner
        _ = ((Nat.gcd h p.1).divisors.card : ℝ) * T_div := by simp
        _ ≤ T_div * T_div := mul_le_mul_of_nonneg_right hd1 (by positivity)
        _ = T_div ^ 2 := (sq T_div).symm
    have hPcard : (Pset.card : ℝ) ≤ 4 * N ^ 2 := by
      have h1 : Pset.card ≤ (dyadicIoc N).card * (dyadicIoc N).card := by
        simpa [Finset.card_product] using Finset.card_le_card hPsub_box
      have hd : ((dyadicIoc N).card : ℝ) ≤ 2 * N := by
        have hle : (dyadicIoc N).card ≤ ⌊2 * N⌋₊ := by
          have : dyadicIoc N ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn =>
            Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
          exact (Finset.card_le_card this).trans (by simp)
        exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
      have hsq := mul_le_mul hd hd (Nat.cast_nonneg _) (by positivity)
      exact (Nat.cast_le.mpr h1).trans (by push_cast; linarith only [hsq, show 2 * N * (2 * N) = 4 * N ^ 2 by ring])
    calc (∑ p ∈ Pset, ∑ h ∈ Finset.Icc 1 H₂, ∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors, (1 : ℝ))
        ≤ ∑ p ∈ Pset, ∑ _h ∈ Finset.Icc 1 H₂, T_div ^ 2 :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun h hh => hper p hp h hh
      _ = (Pset.card : ℝ) * ((H₂ : ℝ) * T_div ^ 2) := by simp [Finset.sum_const]
      _ ≤ (4 * N ^ 2) * ((H₂ : ℝ) * T_div ^ 2) := mul_le_mul_of_nonneg_right hPcard (by positivity)
      _ = 4 * N ^ 2 * (H₂ : ℝ) * T_div ^ 2 := by ring
  have hpart2 : (∑ p ∈ Pset, ∑ h ∈ Finset.Icc 1 H₂,
        ∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors,
          (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ))) ≤
      8 * N * (H₂ : ℝ) * (1 + Real.log (H₂ : ℝ)) ^ 2 := by

    set K2 := ⌊2 * N⌋₊
    have hK2_le : (K2 : ℝ) ≤ 2 * N := Nat.floor_le (by positivity)
    have hle_box : (∑ p ∈ Pset, ∑ h ∈ Finset.Icc 1 H₂,
          ∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors,
            (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ))) ≤
        (2 / N) * ∑ u₁ ∈ Finset.Icc 1 H₂, ∑ w₂ ∈ Finset.Icc 1 H₂,
          ((u₁ : ℝ) * (w₂ : ℝ)) *
            (((Finset.Icc 1 K2).filter (fun n₁ => u₁ ∣ n₁)).card : ℝ) *
            (((Finset.Icc 1 K2).filter (fun n₂ => w₂ ∣ n₂)).card : ℝ) *
            (((Finset.Icc 1 H₂).filter (fun h => (u₁ * w₂) ∣ h)).card : ℝ) := by
      have hP_K2 : Pset ⊆ Finset.Icc 1 K2 ×ˢ Finset.Icc 1 K2 := fun p hp => by
        obtain ⟨h1, h2, _⟩ := hP_sub p hp
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp h1).1; omega, (Finset.mem_Ioc.mp h1).2⟩,
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp h2).1; omega, (Finset.mem_Ioc.mp h2).2⟩⟩
      have h1 : ∀ p ∈ Pset, ∀ h ∈ Finset.Icc 1 H₂,
          (∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors,
            (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ))) ≤
          ∑ u₁ ∈ Finset.Icc 1 H₂, ∑ w₂ ∈ Finset.Icc 1 H₂,
            if u₁ ∣ p.1 ∧ w₂ ∣ p.2 ∧ (u₁ * w₂) ∣ h then (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ)) else 0 := by
        intro p _ h hh
        have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
        have hhh2 : h ≤ H₂ := (Finset.mem_Icc.mp hh).2
        have hsub1 : (Nat.gcd h p.1).divisors ⊆ Finset.Icc 1 H₂ := fun u₁ hu₁ =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hu₁,
            (Nat.le_of_dvd hh1 ((Nat.dvd_of_mem_divisors hu₁).trans (Nat.gcd_dvd_left h p.1))).trans hhh2⟩
        refine (Finset.sum_le_sum fun u₁ hu₁ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        have hu1_h : u₁ ∣ h := (Nat.dvd_of_mem_divisors hu₁).trans (Nat.gcd_dvd_left h p.1)
        have hu1_p1 : u₁ ∣ p.1 := (Nat.dvd_of_mem_divisors hu₁).trans (Nat.gcd_dvd_right h p.1)
        have hsub2 : (Nat.gcd (h / u₁) p.2).divisors ⊆ Finset.Icc 1 H₂ := fun w₂ hw₂ =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hw₂,
            (Nat.le_of_dvd hh1 (((Nat.dvd_of_mem_divisors hw₂).trans (Nat.gcd_dvd_left _ _)).trans
              (Nat.div_dvd_of_dvd hu1_h))).trans hhh2⟩
        refine (Finset.sum_le_sum fun w₂ hw₂ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by split_ifs <;> positivity)
        have hw2_p2 : w₂ ∣ p.2 := (Nat.dvd_of_mem_divisors hw₂).trans (Nat.gcd_dvd_right _ _)
        have hw2_hu : w₂ ∣ (h / u₁) := (Nat.dvd_of_mem_divisors hw₂).trans (Nat.gcd_dvd_left _ _)
        have huw_h : (u₁ * w₂) ∣ h := by
          obtain ⟨s, hs⟩ := hw2_hu
          exact ⟨s, by calc h = u₁ * (h / u₁) := (Nat.mul_div_cancel' hu1_h).symm
            _ = u₁ * (w₂ * s) := by rw [hs]
            _ = (u₁ * w₂) * s := by ring⟩
        simp [hu1_p1, hw2_p2, huw_h]
      have h2 := (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun h hh => h1 p hp h hh).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hP_K2 fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      refine h2.trans_eq ?_
      simp_rw [Finset.sum_product]

      have hsw1 : (∑ n₁ ∈ Finset.Icc 1 K2, ∑ n₂ ∈ Finset.Icc 1 K2, ∑ h ∈ Finset.Icc 1 H₂,
            ∑ u₁ ∈ Finset.Icc 1 H₂, ∑ w₂ ∈ Finset.Icc 1 H₂,
              if u₁ ∣ n₁ ∧ w₂ ∣ n₂ ∧ (u₁ * w₂) ∣ h then (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ)) else 0) =
          ∑ u₁ ∈ Finset.Icc 1 H₂, ∑ w₂ ∈ Finset.Icc 1 H₂,
            ∑ n₁ ∈ Finset.Icc 1 K2, ∑ n₂ ∈ Finset.Icc 1 K2, ∑ h ∈ Finset.Icc 1 H₂,
              if u₁ ∣ n₁ ∧ w₂ ∣ n₂ ∧ (u₁ * w₂) ∣ h then (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ)) else 0 := by
        trans (∑ n₁ ∈ Finset.Icc 1 K2, ∑ n₂ ∈ Finset.Icc 1 K2, ∑ u₁ ∈ Finset.Icc 1 H₂, ∑ w₂ ∈ Finset.Icc 1 H₂,
            ∑ h ∈ Finset.Icc 1 H₂, if u₁ ∣ n₁ ∧ w₂ ∣ n₂ ∧ (u₁ * w₂) ∣ h then (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ)) else 0)
        · refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_comm
        · trans (∑ n₁ ∈ Finset.Icc 1 K2, ∑ u₁ ∈ Finset.Icc 1 H₂, ∑ w₂ ∈ Finset.Icc 1 H₂,
              ∑ n₂ ∈ Finset.Icc 1 K2, ∑ h ∈ Finset.Icc 1 H₂,
                if u₁ ∣ n₁ ∧ w₂ ∣ n₂ ∧ (u₁ * w₂) ∣ h then (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ)) else 0)
          · refine Finset.sum_congr rfl fun n₁ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_comm
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_comm
      rw [hsw1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      have hinner : ∀ n₁ n₂ : ℕ,
          (∑ h ∈ Finset.Icc 1 H₂, if u₁ ∣ n₁ ∧ w₂ ∣ n₂ ∧ (u₁ * w₂) ∣ h then (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ)) else 0) =
          (if u₁ ∣ n₁ then (1 : ℝ) else 0) * (if w₂ ∣ n₂ then (1 : ℝ) else 0) *
            ((2 / N) * ((u₁ : ℝ) * (w₂ : ℝ)) * (((Finset.Icc 1 H₂).filter (fun h => (u₁ * w₂) ∣ h)).card : ℝ)) := by
        intro n₁ n₂
        by_cases h1 : u₁ ∣ n₁ <;> by_cases h2 : w₂ ∣ n₂ <;> simp [h1, h2, Finset.sum_ite, Finset.sum_const, mul_comm, mul_left_comm]
      simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_boole, ← Finset.sum_mul, Finset.sum_boole]
      ring
    refine hle_box.trans ?_
    have hterm : ∀ u₁ ∈ Finset.Icc 1 H₂, ∀ w₂ ∈ Finset.Icc 1 H₂,
        ((u₁ : ℝ) * (w₂ : ℝ)) *
          (((Finset.Icc 1 K2).filter (fun n₁ => u₁ ∣ n₁)).card : ℝ) *
          (((Finset.Icc 1 K2).filter (fun n₂ => w₂ ∣ n₂)).card : ℝ) *
          (((Finset.Icc 1 H₂).filter (fun h => (u₁ * w₂) ∣ h)).card : ℝ) ≤
        (4 * N ^ 2 * (H₂ : ℝ)) * ((1 / (u₁ : ℝ)) * (1 / (w₂ : ℝ))) := by
      intro u₁ hu₁ w₂ hw₂
      have hu1_pos : 1 ≤ u₁ := (Finset.mem_Icc.mp hu₁).1
      have hw2_pos : 1 ≤ w₂ := (Finset.mem_Icc.mp hw₂).1
      have hc1 : (((Finset.Icc 1 K2).filter (fun n₁ => u₁ ∣ n₁)).card : ℝ) ≤ (2 * N) / (u₁ : ℝ) :=
        (card_dvd_Icc_le u₁ K2 hu1_pos).trans (div_le_div_of_nonneg_right hK2_le (by positivity))
      have hc2 : (((Finset.Icc 1 K2).filter (fun n₂ => w₂ ∣ n₂)).card : ℝ) ≤ (2 * N) / (w₂ : ℝ) :=
        (card_dvd_Icc_le w₂ K2 hw2_pos).trans (div_le_div_of_nonneg_right hK2_le (by positivity))
      have hc3 : (((Finset.Icc 1 H₂).filter (fun h => (u₁ * w₂) ∣ h)).card : ℝ) ≤ (H₂ : ℝ) / ((u₁ : ℝ) * (w₂ : ℝ)) := by
        simpa [Nat.cast_mul] using card_dvd_Icc_le (u₁ * w₂) H₂ (Nat.mul_pos hu1_pos hw2_pos)
      have h12 := mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)
      have h123 := mul_le_mul h12 hc3 (Nat.cast_nonneg _) (by positivity)
      have hm := mul_le_mul_of_nonneg_left h123 (show 0 ≤ (u₁ : ℝ) * (w₂ : ℝ) by positivity)
      refine (le_of_eq (by ring)).trans (hm.trans_eq ?_)
      have hu1r : (u₁ : ℝ) ≠ 0 := by positivity
      have hw2r : (w₂ : ℝ) ≠ 0 := by positivity
      field_simp [hu1r, hw2r]; ring
    have hsum := Finset.sum_le_sum fun u₁ hu₁ => Finset.sum_le_sum fun w₂ hw₂ => hterm u₁ hu₁ w₂ hw₂
    have hfact : (∑ u₁ ∈ Finset.Icc 1 H₂, ∑ w₂ ∈ Finset.Icc 1 H₂,
          (4 * N ^ 2 * (H₂ : ℝ)) * ((1 / (u₁ : ℝ)) * (1 / (w₂ : ℝ)))) =
        (4 * N ^ 2 * (H₂ : ℝ)) * (∑ u₁ ∈ Finset.Icc 1 H₂, (1 : ℝ) / (u₁ : ℝ)) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hfact] at hsum
    have hlog := sum_inv_Icc_le_one_add_log H₂ hH₂
    have hlog2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hlog 2
    have hm1 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 / N by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ (2 / N) * (4 * N ^ 2 * (H₂ : ℝ)) by positivity)
    refine hm1.trans ((le_of_eq (by ring)).trans (hm2.trans_eq ?_))
    field_simp [hN_pos.ne']; ring

  have hcomb : (∑ p ∈ Pset, ∑ h ∈ Finset.Icc 1 H₂,
        ∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors,
          (1 + (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ)))) ≤
      12 * T_div ^ 2 * (1 + Real.log (H₂ : ℝ)) ^ 2 * N ^ 2 * (H₂ : ℝ) := by
    have hadd : (∑ p ∈ Pset, ∑ h ∈ Finset.Icc 1 H₂,
          ∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors,
            (1 + (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ)))) =
        (∑ p ∈ Pset, ∑ h ∈ Finset.Icc 1 H₂, ∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors, (1 : ℝ)) +
        (∑ p ∈ Pset, ∑ h ∈ Finset.Icc 1 H₂, ∑ u₁ ∈ (Nat.gcd h p.1).divisors, ∑ w₂ ∈ (Nat.gcd (h / u₁) p.2).divisors,
          (2 / N) * ((u₁ : ℝ) * (w₂ : ℝ))) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hadd]
    have hlog1 : 1 ≤ (1 + Real.log (H₂ : ℝ)) ^ 2 := by
      have : 0 ≤ Real.log (H₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hH₂)
      nlinarith only [this]
    have hT2 : 1 ≤ T_div ^ 2 := by nlinarith only [hT1]
    have hN2 : N ≤ N ^ 2 := by nlinarith only [hN]
    have hb1 : 4 * N ^ 2 * (H₂ : ℝ) * T_div ^ 2 ≤ 4 * T_div ^ 2 * (1 + Real.log (H₂ : ℝ)) ^ 2 * N ^ 2 * (H₂ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog1 (show 0 ≤ 4 * N ^ 2 * (H₂ : ℝ) * T_div ^ 2 by positivity)
      linarith only [this]
    have hb2 : 8 * N * (H₂ : ℝ) * (1 + Real.log (H₂ : ℝ)) ^ 2 ≤ 8 * T_div ^ 2 * (1 + Real.log (H₂ : ℝ)) ^ 2 * N ^ 2 * (H₂ : ℝ) := by
      have h0 := mul_le_mul hT2 hN2 hN_pos.le (by positivity)
      have := mul_le_mul_of_nonneg_left h0 (show 0 ≤ 8 * (H₂ : ℝ) * (1 + Real.log (H₂ : ℝ)) ^ 2 by positivity)
      linarith only [this]
    linarith only [hpart1, hpart2, hb1, hb2]
  refine hsum_q.trans ((mul_le_mul_of_nonneg_left hcomb (by positivity)).trans_eq (by ring))



lemma h5PropFouvryExp_fouvry_gcd_AB_le {q : ℕ} {p p' : ℕ × ℕ}
    (hn₁ : 1 ≤ p.1) (_hn₂ : 1 ≤ p.2) (_hn₁' : 1 ≤ p'.1) (_hn₂' : 1 ≤ p'.2)
    (h12 : Nat.Coprime p.1 p.2) (h1'2' : Nat.Coprime p'.1 p'.2)
    (h12' : Nat.Coprime p.1 p'.2) (h1'2 : Nat.Coprime p'.1 p.2)
    (hdvd : (q : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ))) (hdvd' : (q : ℤ) ∣ ((p'.1 : ℤ) - (p'.2 : ℤ))) :
    Nat.gcd (h5PropFouvryExp_aCoeff q p p').natAbs (h5PropFouvryExp_bCoeff q p p').natAbs ≤
      Nat.gcd (h5PropFouvryExp_kQuot q p).natAbs (h5PropFouvryExp_kQuot q p').natAbs * Nat.gcd p.2 p'.2 := by
  set g₁ := Nat.gcd p.1 p'.1
  set u₁ := p.1 / g₁
  set u₁' := p'.1 / g₁
  have hg₁ : 1 ≤ g₁ := Nat.gcd_pos_of_pos_left p'.1 hn₁
  have hcop_u : Nat.Coprime u₁ u₁' := Nat.coprime_div_gcd_div_gcd hg₁
  have hu₁_dvd : u₁ ∣ p.1 := ⟨g₁, by rw [mul_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p'.1)]⟩
  have hu₁'_dvd : u₁' ∣ p'.1 := ⟨g₁, by rw [mul_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p'.1)]⟩
  have hqdvd2 : (q : ℤ) ∣ ((p.2 : ℤ) - (p.1 : ℤ)) := by obtain ⟨t, ht⟩ := hdvd; exact ⟨-t, by linarith⟩
  have hqdvd2' : (q : ℤ) ∣ ((p'.2 : ℤ) - (p'.1 : ℤ)) := by obtain ⟨t, ht⟩ := hdvd'; exact ⟨-t, by linarith⟩
  obtain ⟨hk_1, hk_2⟩ := coprime_of_dvd_sub_coprime h12 (Int.mul_ediv_cancel' hqdvd2).symm
  obtain ⟨hk'_1, hk'_2⟩ := coprime_of_dvd_sub_coprime h1'2' (Int.mul_ediv_cancel' hqdvd2').symm
  have hA : (h5PropFouvryExp_aCoeff q p p').natAbs = u₁' * ((h5PropFouvryExp_kQuot q p).natAbs * p'.2) := by
    dsimp only [h5PropFouvryExp_aCoeff, u₁', g₁]; simp only [Int.natAbs_mul, Int.natAbs_natCast]; ring
  have hB : (h5PropFouvryExp_bCoeff q p p').natAbs = u₁ * ((h5PropFouvryExp_kQuot q p').natAbs * p.2) := by
    dsimp only [h5PropFouvryExp_bCoeff, u₁, g₁]; simp only [Int.natAbs_mul, Int.natAbs_natCast]; ring
  rw [hA, hB]
  have hcop_u1' : Nat.Coprime u₁' (u₁ * ((h5PropFouvryExp_kQuot q p').natAbs * p.2)) :=
    hcop_u.symm.mul_right ((hk'_1.coprime_dvd_left hu₁'_dvd).mul_right (h1'2.coprime_dvd_left hu₁'_dvd))
  rw [hcop_u1'.gcd_mul_left_cancel]
  have hcop_u1 : Nat.Coprime u₁ ((h5PropFouvryExp_kQuot q p).natAbs * p'.2) :=
    (hk_1.coprime_dvd_left hu₁_dvd).mul_right (h12'.coprime_dvd_left hu₁_dvd)
  rw [Nat.gcd_comm, hcop_u1.gcd_mul_left_cancel, Nat.gcd_comm]
  have hsplit : Nat.gcd ((h5PropFouvryExp_kQuot q p).natAbs * p'.2) ((h5PropFouvryExp_kQuot q p').natAbs * p.2) ≤
      Nat.gcd (h5PropFouvryExp_kQuot q p).natAbs ((h5PropFouvryExp_kQuot q p').natAbs * p.2) *
        Nat.gcd p'.2 ((h5PropFouvryExp_kQuot q p').natAbs * p.2) := by
    rw [Nat.gcd_comm, Nat.gcd_comm (h5PropFouvryExp_kQuot q p).natAbs, Nat.gcd_comm p'.2]
    exact gcd_mul_right_le_f _ _ _
  have hc1 : Nat.gcd (h5PropFouvryExp_kQuot q p).natAbs ((h5PropFouvryExp_kQuot q p').natAbs * p.2) =
      Nat.gcd (h5PropFouvryExp_kQuot q p).natAbs (h5PropFouvryExp_kQuot q p').natAbs := by
    dsimp only [h5PropFouvryExp_kQuot]; rw [mul_comm, hk_2.gcd_mul_left_cancel_right]
  have hc2 : Nat.gcd p'.2 ((h5PropFouvryExp_kQuot q p').natAbs * p.2) = Nat.gcd p.2 p'.2 := by
    dsimp only [h5PropFouvryExp_kQuot]; rw [hk'_2.symm.gcd_mul_left_cancel_right, Nat.gcd_comm]
  rw [hc1, hc2] at hsplit
  exact hsplit

end PropFouvryExp
end Conjectures.Goldbach.Maynard11over21
