import Mathlib
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.Common
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.IncompleteKloosterman
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.Range1
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.VaughanTypeI

open Finset BigOperators
open scoped ComplexConjugate

namespace SwitchSqrt

/-- Coprimality transfers across residue equality modulo k. -/
lemma coprime_of_mod_eq {a b k : ℕ} (hmod : a % k = b) (hcop : Nat.Coprime b k) :
    Nat.Coprime a k := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]
  exact hcop.gcd_eq_one

/-- Telescoping bound: sum_{t = 1}^G 1 / sqrt(t) <= 2 * sqrt(G). -/
lemma sum_inv_sqrt_Icc_le (G : ℕ) :
    ∑ t ∈ Finset.Icc 1 G, (1 : ℝ) / Real.sqrt (t : ℝ) ≤ 2 * Real.sqrt (G : ℝ) := by
  induction G with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
      have hm1_pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (by positivity)
      have hsum_pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by
        have := Real.sqrt_nonneg (m : ℝ); linarith
      have hdiff_mul : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
        have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        have h2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
        calc (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
              (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))
            = Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (m : ℝ) ^ 2 := by ring
          _ = ((m + 1 : ℕ) : ℝ) - (m : ℝ) := by rw [h1, h2]
          _ = 1 := by push_cast; ring
      have hle_sum : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤
          2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        have hmono : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
        linarith
      have h1 : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
          2 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) := by
        rw [div_le_div_iff₀ hm1_pos hsum_pos]
        linarith
      have h2 : 2 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) =
          2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
        rw [div_eq_iff hsum_pos.ne']
        calc 2 = 2 * 1 := by ring
          _ = 2 * ((Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
                (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) := by rw [hdiff_mul]
          _ = 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
                (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) := by ring
      linarith
    linarith

/-- Sum of sqrt(gcd(N, g)) / sqrt(g) over g in [1, G] is at most 2 * tau(N) * sqrt(G). -/
lemma sum_sqrt_gcd_div_sqrt_le (N G : ℕ) (hN : 1 ≤ N) :
    ∑ g ∈ Finset.Icc 1 G, Real.sqrt (Nat.gcd N g : ℝ) / Real.sqrt (g : ℝ) ≤
      2 * ((Nat.divisors N).card : ℝ) * Real.sqrt (G : ℝ) := by
  have hN0 : N ≠ 0 := by omega
  have hpt : ∀ g ∈ Finset.Icc 1 G,
      Real.sqrt (Nat.gcd N g : ℝ) / Real.sqrt (g : ℝ) ≤
        ∑ d ∈ N.divisors, if d ∣ g then Real.sqrt (d : ℝ) / Real.sqrt (g : ℝ) else 0 := by
    intro g _
    have hmem : Nat.gcd N g ∈ N.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left N g, hN0⟩
    have hdvd : Nat.gcd N g ∣ g := Nat.gcd_dvd_right N g
    have h1 := Finset.single_le_sum (f := fun d => if d ∣ g then Real.sqrt (d : ℝ) / Real.sqrt (g : ℝ) else 0)
      (fun d _ => by split_ifs <;> positivity) hmem
    simpa [hdvd] using h1
  calc ∑ g ∈ Finset.Icc 1 G, Real.sqrt (Nat.gcd N g : ℝ) / Real.sqrt (g : ℝ)
      ≤ ∑ g ∈ Finset.Icc 1 G, ∑ d ∈ N.divisors,
          (if d ∣ g then Real.sqrt (d : ℝ) / Real.sqrt (g : ℝ) else 0) :=
        Finset.sum_le_sum hpt
    _ = ∑ d ∈ N.divisors, ∑ g ∈ Finset.Icc 1 G,
          (if d ∣ g then Real.sqrt (d : ℝ) / Real.sqrt (g : ℝ) else 0) := Finset.sum_comm
    _ ≤ ∑ _d ∈ N.divisors, (2 * Real.sqrt (G : ℝ)) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
        rw [← Finset.sum_filter]
        have hsub : (Finset.Icc 1 G).filter (fun g => d ∣ g) ⊆
            (Finset.Icc 1 (G / d)).image (fun j => d * j) := by
          intro g hg
          have hg1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1
          obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hg).2
          refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
          · by_contra hj0
            have hje : j = 0 := by omega
            rw [hje, mul_zero] at hg1; omega
          · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hg1.2)
        calc ∑ g ∈ (Finset.Icc 1 G).filter (fun g => d ∣ g), Real.sqrt (d : ℝ) / Real.sqrt (g : ℝ)
            ≤ ∑ g ∈ (Finset.Icc 1 (G / d)).image (fun j => d * j),
                Real.sqrt (d : ℝ) / Real.sqrt (g : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = ∑ j ∈ Finset.Icc 1 (G / d), Real.sqrt (d : ℝ) / Real.sqrt ((d * j : ℕ) : ℝ) := by
              rw [Finset.sum_image]
              intro j₁ _ j₂ _ heq
              exact Nat.eq_of_mul_eq_mul_left (by omega) heq
          _ = ∑ j ∈ Finset.Icc 1 (G / d), (1 : ℝ) / Real.sqrt (j : ℝ) := by
              apply Finset.sum_congr rfl
              intro j _
              have hd_sq_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by positivity)
              rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg d),
                div_mul_eq_div_div, div_self hd_sq_pos.ne']
          _ ≤ 2 * Real.sqrt ((G / d : ℕ) : ℝ) := sum_inv_sqrt_Icc_le (G / d)
          _ ≤ 2 * Real.sqrt (G : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self G d)
    _ = 2 * ((Nat.divisors N).card : ℝ) * Real.sqrt (G : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Bounded AP gcd-sqrt sum: for t in range L with 1 <= k*t + b <= M and (b, k) = 1,
sum_t sqrt(gcd(k*t + b, N)) <= tau(N) * (L + sqrt(M)), with NO coprimality needed on N. -/
lemma sum_sqrt_gcd_ap_bounded_le (L k b N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hcop_b : Nat.Coprime b k) (hb_pos : 1 ≤ b)
    (hle : ∀ t ∈ Finset.range L, k * t + b ≤ M) :
    ∑ t ∈ Finset.range L, Real.sqrt (Nat.gcd N (k * t + b) : ℝ) ≤
      ((Nat.divisors N).card : ℝ) * ((L : ℝ) + Real.sqrt (M : ℝ)) := by
  have hN0 : N ≠ 0 := by omega
  let Dset : Finset ℕ := N.divisors.filter (fun e => e ≤ M ∧ Nat.Coprime k e)
  have hpt : ∀ t ∈ Finset.range L,
      Real.sqrt (Nat.gcd N (k * t + b) : ℝ) ≤
        ∑ e ∈ Dset, if e ∣ k * t + b then Real.sqrt (e : ℝ) else 0 := by
    intro t ht
    have hge1 : 1 ≤ k * t + b := by omega
    have hleM : k * t + b ≤ M := hle t ht
    have hcop_ktb : Nat.Coprime (k * t + b) k := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod,
        ← Nat.gcd_rec, Nat.gcd_comm]
      exact hcop_b.gcd_eq_one
    have hdvd1 : Nat.gcd N (k * t + b) ∣ N := Nat.gcd_dvd_left _ _
    have hdvd2 : Nat.gcd N (k * t + b) ∣ k * t + b := Nat.gcd_dvd_right _ _
    have hmem : Nat.gcd N (k * t + b) ∈ Dset := by
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd1, hN0⟩, ?_, ?_⟩
      · exact (Nat.le_of_dvd (by omega) hdvd2).trans hleM
      · exact (hcop_ktb.coprime_dvd_left hdvd2).symm
    have h1 := Finset.single_le_sum (f := fun e => if e ∣ k * t + b then Real.sqrt (e : ℝ) else 0)
      (fun e _ => by split_ifs <;> positivity) hmem
    simpa [hdvd2] using h1
  calc ∑ t ∈ Finset.range L, Real.sqrt (Nat.gcd N (k * t + b) : ℝ)
      ≤ ∑ t ∈ Finset.range L, ∑ e ∈ Dset,
          (if e ∣ k * t + b then Real.sqrt (e : ℝ) else 0) := Finset.sum_le_sum hpt
    _ = ∑ e ∈ Dset, ∑ t ∈ Finset.range L,
          (if e ∣ k * t + b then Real.sqrt (e : ℝ) else 0) := Finset.sum_comm
    _ = ∑ e ∈ Dset, (((Finset.range L).filter (fun t => e ∣ k * t + b)).card : ℝ) *
          Real.sqrt (e : ℝ) := by
        apply Finset.sum_congr rfl; intro e _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _e ∈ Dset, ((L : ℝ) + Real.sqrt (M : ℝ)) := by
        apply Finset.sum_le_sum
        intro e he
        have he_dvdN : e ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1
        have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvdN (by omega)
        have heM : e ≤ M := (Finset.mem_filter.mp he).2.1
        have hke : Nat.Coprime k e := (Finset.mem_filter.mp he).2.2
        have hcnt := count_ap_dvd L k b e he1 hke
        have hcast : (((Finset.range L).filter (fun t => e ∣ k * t + b)).card : ℝ) *
            Real.sqrt (e : ℝ) ≤ (((L / e : ℕ) : ℝ) + 1) * Real.sqrt (e : ℝ) := by
          gcongr
          exact_mod_cast hcnt
        have hsq_le : Real.sqrt (e : ℝ) ≤ (e : ℝ) := by
          have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
          rw [Real.sqrt_le_iff]
          exact ⟨by linarith, by nlinarith⟩
        have hdiv : ((L / e : ℕ) : ℝ) * Real.sqrt (e : ℝ) ≤ (L : ℝ) :=
          (mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _)).trans
            (by exact_mod_cast Nat.div_mul_le_self L e)
        have hsqM : Real.sqrt (e : ℝ) ≤ Real.sqrt (M : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast heM)
        linarith
    _ = (Dset.card : ℝ) * ((L : ℝ) + Real.sqrt (M : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.divisors N).card : ℝ) * ((L : ℝ) + Real.sqrt (M : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_filter_le _ _

/-- Submultiplicativity of gcd in the second argument: gcd(N, x * y) <= gcd(N, x) * gcd(N, y). -/
lemma gcd_mul_right_le_mul (N x y : ℕ) :
    Nat.gcd N (x * y) ≤ Nat.gcd N x * Nat.gcd N y := by
  by_cases hN : N = 0
  · subst hN; simp
  by_cases hx : x = 0
  · subst hx
    simp only [zero_mul, Nat.gcd_zero_right]
    exact Nat.le_mul_of_pos_right N (Nat.gcd_pos_of_pos_left y (by omega))
  set d₁ := Nat.gcd N x
  have hd1_pos : 0 < d₁ := Nat.gcd_pos_of_pos_left x (by omega)
  have hN1 : d₁ * (N / d₁) = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N x)
  have hx1 : d₁ * (x / d₁) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_right N x)
  have hcop : Nat.Coprime (N / d₁) (x / d₁) := Nat.coprime_div_gcd_div_gcd hd1_pos
  have heq : Nat.gcd N (x * y) = d₁ * Nat.gcd (N / d₁) ((x / d₁) * y) := by
    conv_lhs => rw [← hN1, ← hx1, mul_assoc]
    exact Nat.gcd_mul_left d₁ (N / d₁) ((x / d₁) * y)
  rw [heq, Nat.gcd_comm (N / d₁), hcop.symm.gcd_mul_left_cancel y, Nat.gcd_comm]
  apply Nat.mul_le_mul_left d₁
  have hdvd : Nat.gcd (N / d₁) y ∣ Nat.gcd N y :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans ⟨d₁, by rw [mul_comm, hN1]⟩) (Nat.gcd_dvd_right _ _)
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y (by omega)) hdvd

lemma gcd_mul_four_le (N a b c d : ℕ) :
    Nat.gcd N (a * b * c * d) ≤ Nat.gcd N a * Nat.gcd N b * Nat.gcd N c * Nat.gcd N d := by
  have h1 := gcd_mul_right_le_mul N (a * b * c) d
  have h2 := gcd_mul_right_le_mul N (a * b) c
  have h3 := gcd_mul_right_le_mul N a b
  have h4 := Nat.mul_le_mul_right (Nat.gcd N c) h3
  have h5 := h2.trans h4
  exact h1.trans (Nat.mul_le_mul_right (Nat.gcd N d) h5)

/-- For coprime u, u', gcd(|h1 * u' - h2 * u|, u) <= gcd(|h1|, u). -/
lemma gcd_linear_comb_left_le {h₁ h₂ : ℤ} {u u' : ℕ} (hu : 1 ≤ u) (hcop : Nat.Coprime u u') :
    Nat.gcd (h₁ * (u' : ℤ) - h₂ * (u : ℤ)).natAbs u ≤ Nat.gcd h₁.natAbs u := by
  have hdvd : Nat.gcd (h₁ * (u' : ℤ) - h₂ * (u : ℤ)).natAbs u ∣ Nat.gcd h₁.natAbs u := by
    apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    set d := Nat.gcd (h₁ * (u' : ℤ) - h₂ * (u : ℤ)).natAbs u
    have hd1 : (d : ℤ) ∣ (h₁ * (u' : ℤ) - h₂ * (u : ℤ)) :=
      Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : (d : ℤ) ∣ (u : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hd3 : (d : ℤ) ∣ h₁ * (u' : ℤ) := by
      have hsub := dvd_add hd1 (dvd_mul_of_dvd_right hd2 h₂)
      simpa using hsub
    have hcop_d : Nat.Coprime d u' := hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _)
    have hcop_dZ : IsCoprime (d : ℤ) (u' : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_d)
    have hd4 : (d : ℤ) ∣ h₁ := hcop_dZ.dvd_of_dvd_mul_right hd3
    exact Int.ofNat_dvd_left.mp hd4
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hdvd

/-- Symmetric version: gcd(|h1 * u' - h2 * u|, u') <= gcd(|h2|, u'). -/
lemma gcd_linear_comb_right_le {h₁ h₂ : ℤ} {u u' : ℕ} (hu' : 1 ≤ u') (hcop : Nat.Coprime u u') :
    Nat.gcd (h₁ * (u' : ℤ) - h₂ * (u : ℤ)).natAbs u' ≤ Nat.gcd h₂.natAbs u' := by
  have heq : (h₁ * (u' : ℤ) - h₂ * (u : ℤ)).natAbs = (h₂ * (u : ℤ) - h₁ * (u' : ℤ)).natAbs := by
    rw [← Int.natAbs_neg]; congr 1; ring
  rw [heq]
  exact gcd_linear_comb_left_le hu' hcop.symm

/-- Cauchy-Schwarz bound for shifted sqrt-gcd correlations on a subset S of Icc 1 M. -/
lemma sum_sqrt_gcd_inj_cs (h₁ h₂ M : ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂)
    (hS : S ⊆ Finset.Icc 1 M) (hf_mem : ∀ u ∈ S, f u ∈ Finset.Icc 1 M)
    (hf_inj : Set.InjOn f S) :
    ∑ u ∈ S, Real.sqrt (Nat.gcd h₁ u : ℝ) * Real.sqrt (Nat.gcd h₂ (f u) : ℝ) ≤
      (M : ℝ) * Real.sqrt (((Nat.divisors h₁).card : ℝ) * ((Nat.divisors h₂).card : ℝ)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun u => Real.sqrt (Nat.gcd h₁ u : ℝ)) (fun u => Real.sqrt (Nat.gcd h₂ (f u) : ℝ))
  have hs1 : ∑ u ∈ S, Real.sqrt (Nat.gcd h₁ u : ℝ) ^ 2 ≤ (M : ℝ) * ((Nat.divisors h₁).card : ℝ) := by
    calc ∑ u ∈ S, Real.sqrt (Nat.gcd h₁ u : ℝ) ^ 2
        = ∑ u ∈ S, (Nat.gcd u h₁ : ℝ) := by
          apply Finset.sum_congr rfl; intro u _
          rw [Real.sq_sqrt (Nat.cast_nonneg _), Nat.gcd_comm]
      _ ≤ ∑ u ∈ Finset.Icc 1 M, (Nat.gcd u h₁ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ (M : ℝ) * ((Nat.divisors h₁).card : ℝ) := sum_gcd_Icc_le M h₁ hh₁
  have hs2 : ∑ u ∈ S, Real.sqrt (Nat.gcd h₂ (f u) : ℝ) ^ 2 ≤ (M : ℝ) * ((Nat.divisors h₂).card : ℝ) := by
    have himg : S.image f ⊆ Finset.Icc 1 M := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      exact hf_mem u hu
    calc ∑ u ∈ S, Real.sqrt (Nat.gcd h₂ (f u) : ℝ) ^ 2
        = ∑ u ∈ S, (Nat.gcd (f u) h₂ : ℝ) := by
          apply Finset.sum_congr rfl; intro u _
          rw [Real.sq_sqrt (Nat.cast_nonneg _), Nat.gcd_comm]
      _ = ∑ v ∈ S.image f, (Nat.gcd v h₂ : ℝ) :=
          (Finset.sum_image (f := fun v => (Nat.gcd v h₂ : ℝ)) (fun x hx y hy h => hf_inj hx hy h)).symm
      _ ≤ ∑ v ∈ Finset.Icc 1 M, (Nat.gcd v h₂ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ (M : ℝ) * ((Nat.divisors h₂).card : ℝ) := sum_gcd_Icc_le M h₂ hh₂
  have hsq : (∑ u ∈ S, Real.sqrt (Nat.gcd h₁ u : ℝ) * Real.sqrt (Nat.gcd h₂ (f u) : ℝ)) ^ 2 ≤
      ((M : ℝ) * Real.sqrt (((Nat.divisors h₁).card : ℝ) * ((Nat.divisors h₂).card : ℝ))) ^ 2 := by
    calc (∑ u ∈ S, Real.sqrt (Nat.gcd h₁ u : ℝ) * Real.sqrt (Nat.gcd h₂ (f u) : ℝ)) ^ 2
        ≤ (∑ u ∈ S, Real.sqrt (Nat.gcd h₁ u : ℝ) ^ 2) *
            (∑ u ∈ S, Real.sqrt (Nat.gcd h₂ (f u) : ℝ) ^ 2) := hcs
      _ ≤ ((M : ℝ) * ((Nat.divisors h₁).card : ℝ)) * ((M : ℝ) * ((Nat.divisors h₂).card : ℝ)) :=
          mul_le_mul hs1 hs2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (M : ℝ) ^ 2 * (((Nat.divisors h₁).card : ℝ) * ((Nat.divisors h₂).card : ℝ)) := by ring
      _ = ((M : ℝ) * Real.sqrt (((Nat.divisors h₁).card : ℝ) * ((Nat.divisors h₂).card : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hnn : 0 ≤ (M : ℝ) * Real.sqrt (((Nat.divisors h₁).card : ℝ) * ((Nat.divisors h₂).card : ℝ)) := by
    positivity
  have habs := abs_le_of_sq_le_sq hsq hnn
  exact (le_abs_self _).trans habs

/-- Cardinality of the m2 slice M2set(m1) is at most D / M1 + 2. -/
lemma card_m2set_le
    {kabs b₀ A₁ B₁ D M₁ M₂ m₁ : ℕ} (hk : 1 ≤ kabs) (hb₀ : b₀ < kabs)
    (hAB₁ : A₁ < B₁) (hlen₁ : B₁ - A₁ ≤ kabs * D) (hM₁ : 1 ≤ M₁)
    (hm1_gt : M₁ < m₁) (hcop_m1 : Nat.Coprime m₁ kabs) :
    ((Finset.Ioc M₂ (2 * M₂)).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀)).card ≤
      D / M₁ + 2 := by
  have hm1_pos : 1 ≤ m₁ := by omega
  let : NeZero kabs := ⟨by omega⟩
  let b_m2 : ℕ := ((b₀ : ZMod kabs) * (m₁ : ZMod kabs)⁻¹).val
  have hbm2_lt : b_m2 < kabs := ZMod.val_lt _
  have hu_m1 : IsUnit (m₁ : ZMod kabs) := (ZMod.isUnit_iff_coprime m₁ kabs).mpr hcop_m1
  have hsub : (Finset.Ioc M₂ (2 * M₂)).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀) ⊆
      (Finset.Ioc (A₁ / m₁) (B₁ / m₁)).filter (fun m₂ => m₂ % kabs = b_m2) := by
    intro m₂ hm₂
    obtain ⟨_, hmem, hmod⟩ := Finset.mem_filter.mp hm₂
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hmem
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hlo)
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hhi)
    · have h1 : ((m₁ * m₂ : ℕ) : ZMod kabs) = (b₀ : ZMod kabs) := by
        rw [ZMod.natCast_eq_natCast_iff', hmod, Nat.mod_eq_of_lt hb₀]
      rw [Nat.cast_mul] at h1
      have h2 := congrArg (· * (m₁ : ZMod kabs)⁻¹) h1
      rw [mul_comm (m₁ : ZMod kabs), mul_assoc, ZMod.mul_inv_of_unit _ hu_m1, mul_one] at h2
      have h3 : (m₂ : ZMod kabs) = (b_m2 : ZMod kabs) := by
        rw [h2, ZMod.natCast_zmod_val]
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hbm2_lt] at h3
      exact h3
  have hcard : ((Finset.Ioc (A₁ / m₁) (B₁ / m₁)).filter (fun m₂ => m₂ % kabs = b_m2)).card ≤
      apLen (A₁ / m₁) (B₁ / m₁) kabs b_m2 := by
    rw [filter_Ioc_mod_eq_image_range (A₁ / m₁) (B₁ / m₁) kabs b_m2 hk hbm2_lt]
    exact Finset.card_image_le.trans (by rw [Finset.card_range])
  have hlen_bd : apLen (A₁ / m₁) (B₁ / m₁) kabs b_m2 ≤ D / M₁ + 2 := by
    have h1 := apLen_le (A₁ / m₁) (B₁ / m₁) kabs b_m2 hk
    have hsub_div : B₁ / m₁ - A₁ / m₁ ≤ (B₁ - A₁) / m₁ + 1 := by
      have hAB_div : A₁ / m₁ ≤ B₁ / m₁ := Nat.div_le_div_right hAB₁.le
      have ha1 := Nat.div_add_mod A₁ m₁
      have hb1 := Nat.div_add_mod B₁ m₁
      have ha_mod : A₁ % m₁ < m₁ := Nat.mod_lt A₁ (by omega)
      have hdm := Nat.div_add_mod (B₁ - A₁) m₁
      have hd_mod : (B₁ - A₁) % m₁ < m₁ := Nat.mod_lt (B₁ - A₁) (by omega)
      have hmul_lt : m₁ * (B₁ / m₁ - A₁ / m₁) < m₁ * ((B₁ - A₁) / m₁ + 2) := by
        rw [Nat.mul_sub_left_distrib, mul_add]
        have hle_m : m₁ * (A₁ / m₁) ≤ m₁ * (B₁ / m₁) := Nat.mul_le_mul_left m₁ hAB_div
        omega
      have hlt := Nat.lt_of_mul_lt_mul_left hmul_lt
      omega
    have h2 : (B₁ - A₁) / m₁ ≤ (kabs * D) / m₁ := Nat.div_le_div_right hlen₁
    have h3 : B₁ / m₁ - A₁ / m₁ ≤ (kabs * D) / m₁ + 1 := by omega
    have h4 : ((kabs * D) / m₁ + 1) / kabs ≤ D / m₁ + 1 := by
      have hadd : ((kabs * D) / m₁ + 1) / kabs ≤ ((kabs * D) / m₁) / kabs + 1 := by
        have hdm := Nat.div_add_mod ((kabs * D) / m₁) kabs
        have hlt := Nat.mod_lt ((kabs * D) / m₁) (by omega : 0 < kabs)
        have hmul_lt : ((kabs * D) / m₁ + 1) < kabs * (((kabs * D) / m₁) / kabs + 2) := by
          calc (kabs * D) / m₁ + 1
              = kabs * ((kabs * D) / m₁ / kabs) + (kabs * D) / m₁ % kabs + 1 := by rw [hdm]
            _ < kabs * ((kabs * D) / m₁ / kabs) + kabs + kabs := by omega
            _ = kabs * (((kabs * D) / m₁) / kabs + 2) := by ring
        have hlt2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < kabs)).mpr (by rw [mul_comm]; exact hmul_lt)
        omega
      have hdiv_eq : ((kabs * D) / m₁) / kabs = D / m₁ := by
        rw [Nat.div_div_eq_div_mul, mul_comm m₁ kabs, Nat.mul_div_mul_left D m₁ (by omega)]
      omega
    have h5 : D / m₁ ≤ D / M₁ := Nat.div_le_div_left hm1_gt.le (by omega)
    have h6 := (Nat.div_le_div_right h3).trans h4
    omega
  exact (Finset.card_le_card hsub).trans (hcard.trans hlen_bd)

/-- Pointwise Kloosterman sum bound over Q2all via incomplete_kloosterman_ap_bound. -/
lemma typeII_ksum_bound
    {k : ℤ} {b₀ A₁ B₁ A₂ B₂ D : ℕ} {T : ℝ}
    (hk : 1 ≤ k.natAbs) (hb₀ : b₀ < k.natAbs) (_hAB₂ : A₂ < B₂)
    (hlen₂ : B₂ - A₂ ≤ k.natAbs * D) (hD : 1 ≤ D) (hD_le_A1 : D ≤ A₁)
    (hA1_ge : 2 ≤ A₁) (hB1_ge : A₁ < B₁)
    (hT : ∀ n : ℕ, 1 ≤ n → n ≤ 4 * B₁ ^ 2 → ((Nat.divisors n).card : ℝ) ≤ T)
    {q₀ : ℕ} {A : ℤ} (hq0_lo : A₁ < q₀) (hq0_hi : q₀ ≤ 2 * B₁ ^ 2)
    (hcop_k_q0 : Nat.Coprime k.natAbs q₀) :
    ‖∑ q₂ ∈ (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂ % k.natAbs = b₀), kloosPhaseCop A q₂ q₀‖ ≤
      ((2 * (D : ℝ)) / (q₀ : ℝ)) * T * (Nat.gcd A.natAbs q₀ : ℝ) +
        T * Real.sqrt ((Nat.gcd A.natAbs q₀ : ℝ) * (q₀ : ℝ)) * (4 * Real.log (B₁ : ℝ) + 10) := by
  let kabs : ℕ := k.natAbs
  have hq0_pos : 1 ≤ q₀ := by omega
  let : NeZero q₀ := ⟨by omega⟩
  rw [filter_Ioc_mod_eq_image_range A₂ B₂ kabs b₀ hk hb₀]
  set b_q2 : ℕ := apStart A₂ kabs b₀
  set L_q2 : ℕ := apLen A₂ B₂ kabs b₀
  rw [Finset.sum_image (fun t₁ _ t₂ _ heq => ap_map_inj hk heq)]
  have hsum_eq :
      ∑ t ∈ Finset.range L_q2, kloosPhaseCop A (kabs * t + b_q2) q₀ =
      ∑ t ∈ (Finset.range L_q2).filter
          (fun t : ℕ => IsUnit ((((kabs : ℕ) : ℤ) * (t : ℤ) + (b_q2 : ℤ) : ℤ) : ZMod q₀)),
        eC ((0 : ℝ) * (t : ℝ)) *
          eC (((A : ℝ) * ((((((kabs : ℕ) : ℤ) * (t : ℤ) + (b_q2 : ℤ) : ℤ) : ZMod q₀)⁻¹).val : ℝ)) / (q₀ : ℝ)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    unfold kloosPhaseCop
    have hcast : ((((kabs : ℕ) : ℤ) * (t : ℤ) + (b_q2 : ℤ) : ℤ) : ZMod q₀) = ((kabs * t + b_q2 : ℕ) : ZMod q₀) := by
      push_cast; ring
    have hiff : Nat.Coprime (kabs * t + b_q2) q₀ ↔
        IsUnit ((((kabs : ℕ) : ℤ) * (t : ℤ) + (b_q2 : ℤ) : ℤ) : ZMod q₀) := by
      rw [hcast, ZMod.isUnit_iff_coprime]
    by_cases hc : Nat.Coprime (kabs * t + b_q2) q₀
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp hc)),
        kloosPhase_eq_eC, hcast]
      simp [eC_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc (hiff.mpr h)))]
  rw [hsum_eq]
  have hkl := incomplete_kloosterman_ap_bound q₀ L_q2 kabs (b_q2 : ℤ) A 0 hcop_k_q0
  have hL_le : L_q2 ≤ 2 * D := by
    have h1 := apLen_le A₂ B₂ kabs b₀ hk
    have h2 : (B₂ - A₂) / kabs ≤ D := by
      calc (B₂ - A₂) / kabs ≤ (kabs * D) / kabs := Nat.div_le_div_right hlen₂
        _ = D := Nat.mul_div_cancel_left D (by omega)
    omega
  have htau_le : ((Nat.divisors q₀).card : ℝ) ≤ T := hT q₀ hq0_pos (by omega)
  have hT_nn : 0 ≤ T := (Nat.cast_nonneg _).trans htau_le
  have hL_div : (L_q2 : ℝ) / (q₀ : ℝ) ≤ (2 * (D : ℝ)) / (q₀ : ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hL_le
  have hL_div2 : (L_q2 : ℝ) / (q₀ : ℝ) ≤ 2 := by
    have hq0R : (0 : ℝ) < (q₀ : ℝ) := by positivity
    rw [div_le_iff₀ hq0R]
    exact_mod_cast (show L_q2 ≤ 2 * q₀ by omega)
  have hlog_q0 : Real.log (q₀ : ℝ) ≤ 2 * Real.log (B₁ : ℝ) + 1 := by
    have hq0R : (q₀ : ℝ) ≤ 2 * (B₁ : ℝ) ^ 2 := by exact_mod_cast hq0_hi
    have h1 : Real.log (q₀ : ℝ) ≤ Real.log (2 * (B₁ : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) hq0R
    have hB1_pos : (0 : ℝ) < (B₁ : ℝ) := by exact_mod_cast (show 0 < B₁ by omega)
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hB1_pos.ne'), Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    push_cast at h1
    linarith
  have hlog_nn : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hq0_pos)
  refine hkl.trans (add_le_add ?_ ?_)
  · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul hL_div htau_le (Nat.cast_nonneg _) (by positivity)
  · apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right htau_le (Real.sqrt_nonneg _)
    · linarith
    · positivity
    · positivity

/-- Case 1 (A = 0, i.e. h1 * m2' = h2 * m2) inner sum bound for Type II. -/
lemma typeII_case1_bound
    {k : ℤ} {b₀ A₁ B₁ A₂ B₂ D H M₁ M₂ : ℕ} {T : ℝ}
    (hk : 1 ≤ k.natAbs) (hb₀ : b₀ < k.natAbs)
    (hAB₁ : A₁ < B₁) (hlen₁ : B₁ - A₁ ≤ k.natAbs * D) (hlen₂ : B₂ - A₂ ≤ k.natAbs * D)
    (hD : 1 ≤ D) (hH : 1 ≤ H) (hM₁ : 1 ≤ M₁) (_hM₂ : 1 ≤ M₂)
    (hH_le : H ≤ B₁) (hM2_le : M₂ ≤ B₁)
    (hT_nn : 0 ≤ T)
    (hT : ∀ n : ℕ, 1 ≤ n → n ≤ 4 * B₁ ^ 2 → ((Nat.divisors n).card : ℝ) ≤ T) :
    let kabs := k.natAbs
    let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
    let S₁ := (Finset.Ioc M₁ (2 * M₁)).filter (fun m₁ => Nat.Coprime m₁ kabs)
    let M2set (m₁ : ℕ) := (Finset.Ioc M₂ (2 * M₂)).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀)
    let Q2all := (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂ % kabs = b₀)
    (∑ m₁ ∈ S₁, ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
      if h₁ * (m₂' : ℤ) = h₂ * (m₂ : ℤ) then
        ‖∑ q₂ ∈ Q2all, kloosPhaseCop (2 * k * (h₁ * ((m₂' / Nat.gcd m₂ m₂' : ℕ) : ℤ) -
          h₂ * ((m₂ / Nat.gcd m₂ m₂' : ℕ) : ℤ))) q₂
          (m₁ * Nat.gcd m₂ m₂' * (m₂ / Nat.gcd m₂ m₂') * (m₂' / Nat.gcd m₂ m₂'))‖
      else 0) ≤
      4 * T * (H : ℝ) * (D : ℝ) * ((D : ℝ) + 2 * (M₁ : ℝ)) := by
  intro kabs Hset S₁ M2set Q2all
  have hQ2_card : (Q2all.card : ℝ) ≤ 2 * (D : ℝ) := by
    have h1 : Q2all.card ≤ apLen A₂ B₂ kabs b₀ := by
      dsimp only [Q2all]
      rw [filter_Ioc_mod_eq_image_range A₂ B₂ kabs b₀ hk hb₀]
      exact Finset.card_image_le.trans (by rw [Finset.card_range])
    have h2 : apLen A₂ B₂ kabs b₀ ≤ 2 * D := by
      have ha := apLen_le A₂ B₂ kabs b₀ hk
      have hb : (B₂ - A₂) / kabs ≤ D := by
        calc (B₂ - A₂) / kabs ≤ (kabs * D) / kabs := Nat.div_le_div_right hlen₂
          _ = D := Nat.mul_div_cancel_left D (by omega)
      omega
    exact_mod_cast h1.trans h2
  have hH_card : (Hset.card : ℝ) ≤ 2 * (H : ℝ) := by
    have hsub : Hset ⊆ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 := by
      intro h hh
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hh).1⟩
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hc : Hset.card ≤ 2 * H := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h0, Int.card_Icc] at h1; omega
    exact_mod_cast hc
  have hS1_card : (S₁.card : ℝ) ≤ (M₁ : ℝ) := by
    have h1 : S₁.card ≤ (Finset.Ioc M₁ (2 * M₁)).card := Finset.card_filter_le _ _
    rw [Nat.card_Ioc] at h1
    exact_mod_cast (show S₁.card ≤ M₁ by omega)
  -- For fixed m1 in S1, h1 in Hset, m2' in M2set m1, count pairs (h2, m2) with h1 * m2' = h2 * m2.
  have hpair_cnt : ∀ (m₁ : ℕ) (h₁ : ℤ) (m₂' : ℕ),
      h₁ ∈ Hset → m₂' ∈ M2set m₁ →
      (((Hset ×ˢ (M2set m₁)).filter (fun p => h₁ * (m₂' : ℤ) = p.1 * (p.2 : ℤ))).card : ℝ) ≤ T := by
    intro m₁ h₁ m₂' hh₁ hm₂'
    have hh1_ne : h₁ ≠ 0 := (Finset.mem_filter.mp hh₁).2
    have hh1_abs : h₁.natAbs ≤ H := by
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hh₁).1; omega
    have hm2'_lo : M₂ < m₂' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₂').1).1
    have hm2'_hi : m₂' ≤ 2 * M₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₂').1).2
    let P := (Hset ×ˢ (M2set m₁)).filter (fun p => h₁ * (m₂' : ℤ) = p.1 * (p.2 : ℤ))
    have hprod_pos : 1 ≤ h₁.natAbs * m₂' := by
      have h1 : 1 ≤ h₁.natAbs := Int.natAbs_pos.mpr hh1_ne
      have h2 : 1 ≤ m₂' := by omega
      exact Nat.mul_pos h1 h2
    have hprod_le : h₁.natAbs * m₂' ≤ 4 * B₁ ^ 2 := by
      have h1 : h₁.natAbs * m₂' ≤ B₁ * (2 * B₁) :=
        Nat.mul_le_mul (hh1_abs.trans hH_le) (by omega)
      calc h₁.natAbs * m₂' ≤ B₁ * (2 * B₁) := h1
        _ = 2 * B₁ ^ 2 := by ring
        _ ≤ 4 * B₁ ^ 2 := by omega
    have hinj : Set.InjOn Prod.snd (P : Set (ℤ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hm2_pos : (p₁.2 : ℤ) ≠ 0 := by
        have hm := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2).1).1
        omega
      have hmul : p₁.1 * (p₁.2 : ℤ) = p₂.1 * (p₁.2 : ℤ) := by
        rw [← h1, h2, heq]
      have hfst : p₁.1 = p₂.1 := mul_right_cancel₀ hm2_pos hmul
      exact Prod.ext hfst heq
    have himg : P.image Prod.snd ⊆ (h₁.natAbs * m₂').divisors := by
      intro d hd
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
      have heq := (Finset.mem_filter.mp hp).2
      have habs : h₁.natAbs * m₂' = p.1.natAbs * p.2 := by
        have h := congrArg Int.natAbs heq
        simpa [Int.natAbs_mul] using h
      exact Nat.mem_divisors.mpr ⟨⟨p.1.natAbs, by rw [habs, mul_comm]⟩, by omega⟩
    have hcard : P.card ≤ (h₁.natAbs * m₂').divisors.card := by
      calc P.card = (P.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (h₁.natAbs * m₂').divisors.card := Finset.card_le_card himg
    exact (by exact_mod_cast hcard : (P.card : ℝ) ≤ _).trans (hT _ hprod_pos hprod_le)
  -- Bound each Ksum by 2 * D and reorder to sum over (m1, h1, m2') first, then (h2, m2).
  have htriv : ∀ (m₁ : ℕ) (h₁ h₂ : ℤ) (m₂ m₂' : ℕ),
      (if h₁ * (m₂' : ℤ) = h₂ * (m₂ : ℤ) then
        ‖∑ q₂ ∈ Q2all, kloosPhaseCop (2 * k * (h₁ * ((m₂' / Nat.gcd m₂ m₂' : ℕ) : ℤ) -
          h₂ * ((m₂ / Nat.gcd m₂ m₂' : ℕ) : ℤ))) q₂
          (m₁ * Nat.gcd m₂ m₂' * (m₂ / Nat.gcd m₂ m₂') * (m₂' / Nat.gcd m₂ m₂'))‖
      else 0) ≤ if h₁ * (m₂' : ℤ) = h₂ * (m₂ : ℤ) then 2 * (D : ℝ) else 0 := by
    intro m₁ h₁ h₂ m₂ m₂'
    split_ifs
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ q₂ ∈ Q2all, ‖kloosPhaseCop _ q₂ _‖
          ≤ ∑ _q₂ ∈ Q2all, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => norm_kloosPhaseCop_le _ _ _)
        _ = (Q2all.card : ℝ) := by simp
        _ ≤ 2 * (D : ℝ) := hQ2_card
    · exact le_rfl
  calc ∑ m₁ ∈ S₁, ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
          (if h₁ * (m₂' : ℤ) = h₂ * (m₂ : ℤ) then
            ‖∑ q₂ ∈ Q2all, kloosPhaseCop _ q₂ _‖ else 0)
      ≤ ∑ m₁ ∈ S₁, ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
          (if h₁ * (m₂' : ℤ) = h₂ * (m₂ : ℤ) then 2 * (D : ℝ) else 0) :=
        Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun h₁ _ =>
          Finset.sum_le_sum fun h₂ _ => Finset.sum_le_sum fun m₂ _ =>
            Finset.sum_le_sum fun m₂' _ => htriv m₁ h₁ h₂ m₂ m₂'
    _ = ∑ m₁ ∈ S₁, ∑ h₁ ∈ Hset, ∑ m₂' ∈ M2set m₁,
          (((Hset ×ˢ (M2set m₁)).filter (fun p => h₁ * (m₂' : ℤ) = p.1 * (p.2 : ℤ))).card : ℝ) *
            (2 * (D : ℝ)) := by
        apply Finset.sum_congr rfl; intro m₁ _
        apply Finset.sum_congr rfl; intro h₁ _
        have hswap1 : ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
              (if h₁ * (m₂' : ℤ) = h₂ * (m₂ : ℤ) then 2 * (D : ℝ) else 0) =
            ∑ m₂' ∈ M2set m₁, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁,
              (if h₁ * (m₂' : ℤ) = h₂ * (m₂ : ℤ) then 2 * (D : ℝ) else 0) := by
          trans (∑ h₂ ∈ Hset, ∑ m₂' ∈ M2set m₁, ∑ m₂ ∈ M2set m₁,
              (if h₁ * (m₂' : ℤ) = h₂ * (m₂ : ℤ) then 2 * (D : ℝ) else 0))
          · apply Finset.sum_congr rfl; intro h₂ _; exact Finset.sum_comm
          · exact Finset.sum_comm
        rw [hswap1]
        apply Finset.sum_congr rfl; intro m₂' _
        rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m₁ ∈ S₁, ∑ _h₁ ∈ Hset, ∑ _m₂' ∈ M2set m₁, (T * (2 * (D : ℝ))) := by
        apply Finset.sum_le_sum; intro m₁ _
        apply Finset.sum_le_sum; intro h₁ hh₁
        apply Finset.sum_le_sum; intro m₂' hm₂'
        exact mul_le_mul_of_nonneg_right (hpair_cnt m₁ h₁ m₂' hh₁ hm₂') (by positivity)
    _ ≤ ∑ _m₁ ∈ S₁, (2 * (H : ℝ)) * (((D / M₁ + 2 : ℕ) : ℝ) * (T * (2 * (D : ℝ)))) := by
        apply Finset.sum_le_sum; intro m₁ hm₁
        have hm1_gt : M₁ < m₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₁).1).1
        have hcop_m1 : Nat.Coprime m₁ kabs := (Finset.mem_filter.mp hm₁).2
        have hm2_card : ((M2set m₁).card : ℝ) ≤ ((D / M₁ + 2 : ℕ) : ℝ) := by
          exact_mod_cast card_m2set_le hk hb₀ hAB₁ hlen₁ hM₁ hm1_gt hcop_m1
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul hH_card (mul_le_mul_of_nonneg_right hm2_card (by positivity))
          (by positivity) (by positivity)
    _ = (S₁.card : ℝ) * ((2 * (H : ℝ)) * (((D / M₁ + 2 : ℕ) : ℝ) * (T * (2 * (D : ℝ))))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M₁ : ℝ) * ((2 * (H : ℝ)) * (((D / M₁ + 2 : ℕ) : ℝ) * (T * (2 * (D : ℝ))))) :=
        mul_le_mul_of_nonneg_right hS1_card (by positivity)
    _ = 4 * T * (H : ℝ) * (D : ℝ) * ((M₁ : ℝ) * ((D / M₁ : ℕ) : ℝ) + 2 * (M₁ : ℝ)) := by
        push_cast; ring
    _ ≤ 4 * T * (H : ℝ) * (D : ℝ) * ((D : ℝ) + 2 * (M₁ : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hdiv : (M₁ : ℝ) * ((D / M₁ : ℕ) : ℝ) ≤ (D : ℝ) := by
          exact_mod_cast Nat.mul_div_le D M₁
        linarith

/-- Case 2a (A != 0 and m2 = m2') inner sum bound for Type II. -/
lemma typeII_case2a_bound
    {k : ℤ} {b₀ A₁ B₁ A₂ B₂ D H M₁ M₂ : ℕ} {T : ℝ}
    (hk : 1 ≤ k.natAbs) (hb₀ : b₀ < k.natAbs) (hcop_b₀ : Nat.Coprime b₀ k.natAbs)
    (hAB₁ : A₁ < B₁) (hAB₂ : A₂ < B₂) (hlen₁ : B₁ - A₁ ≤ k.natAbs * D)
    (hlen₂ : B₂ - A₂ ≤ k.natAbs * D)
    (hD : 1 ≤ D) (hH : 1 ≤ H) (hM₁ : 1 ≤ M₁) (hD_le_A1 : D ≤ A₁)
    (hA1_ge : 2 ≤ A₁) (hH_le_B1 : H ≤ B₁)
    (hT_nn : 0 ≤ T)
    (hT : ∀ n : ℕ, 1 ≤ n → n ≤ 4 * B₁ ^ 2 → ((Nat.divisors n).card : ℝ) ≤ T) :
    let kabs := k.natAbs
    let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
    let S₁ := (Finset.Ioc M₁ (2 * M₁)).filter (fun m₁ => Nat.Coprime m₁ kabs)
    let M2set (m₁ : ℕ) := (Finset.Ioc M₂ (2 * M₂)).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀)
    let Q2all := (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂ % kabs = b₀)
    (∑ m₁ ∈ S₁, ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
      if h₁ * (m₂' : ℤ) ≠ h₂ * (m₂ : ℤ) ∧ m₂ = m₂' then
        ‖∑ q₂ ∈ Q2all, kloosPhaseCop (2 * k * (h₁ * ((m₂' / Nat.gcd m₂ m₂' : ℕ) : ℤ) -
          h₂ * ((m₂ / Nat.gcd m₂ m₂' : ℕ) : ℤ))) q₂
          (m₁ * Nat.gcd m₂ m₂' * (m₂ / Nat.gcd m₂ m₂') * (m₂' / Nat.gcd m₂ m₂'))‖
      else 0) ≤
      12 * T * (4 * Real.log (B₁ : ℝ) + 10) * ((D : ℝ) + 2 * (M₁ : ℝ)) * (H : ℝ) ^ 2 *
        Real.sqrt ((H : ℝ) * (B₁ : ℝ)) := by
  intro kabs Hset S₁ M2set Q2all
  have hlogB1_nn : 0 ≤ Real.log (B₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B₁ by omega))
  have hH_card : (Hset.card : ℝ) ≤ 2 * (H : ℝ) := by
    have hsub : Hset ⊆ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 := by
      intro h hh
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hh).1⟩
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hc : Hset.card ≤ 2 * H := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h0, Int.card_Icc] at h1; omega
    exact_mod_cast hc
  have hS1_card : (S₁.card : ℝ) ≤ (M₁ : ℝ) := by
    have h1 : S₁.card ≤ (Finset.Ioc M₁ (2 * M₁)).card := Finset.card_filter_le _ _
    rw [Nat.card_Ioc] at h1
    exact_mod_cast (show S₁.card ≤ M₁ by omega)
  -- Pointwise bound when m2 = m2' and h1 != h2.
  have hpt : ∀ m₁ ∈ S₁, ∀ h₁ ∈ Hset, ∀ h₂ ∈ Hset, ∀ m₂ ∈ M2set m₁,
      (if h₁ * (m₂ : ℤ) ≠ h₂ * (m₂ : ℤ) then
        ‖∑ q₂ ∈ Q2all, kloosPhaseCop (2 * k * (h₁ * ((m₂ / Nat.gcd m₂ m₂ : ℕ) : ℤ) -
          h₂ * ((m₂ / Nat.gcd m₂ m₂ : ℕ) : ℤ))) q₂
          (m₁ * Nat.gcd m₂ m₂ * (m₂ / Nat.gcd m₂ m₂) * (m₂ / Nat.gcd m₂ m₂))‖
      else 0) ≤
        3 * T * (4 * Real.log (B₁ : ℝ) + 10) * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) := by
    intro m₁ hm₁ h₁ hh₁ h₂ hh₂ m₂ hm₂
    split_ifs with hne
    · have hm2_mem := (Finset.mem_filter.mp hm₂).2
      have hprod_lo : A₁ < m₁ * m₂ := (Finset.mem_Ioc.mp hm2_mem.1).1
      have hprod_hi : m₁ * m₂ ≤ B₁ := (Finset.mem_Ioc.mp hm2_mem.1).2
      have hm2_pos : 0 < m₂ := by
        by_contra h0
        have heq : m₂ = 0 := by omega
        rw [heq, mul_zero] at hprod_lo; omega
      have hq0_eq : m₁ * Nat.gcd m₂ m₂ * (m₂ / Nat.gcd m₂ m₂) * (m₂ / Nat.gcd m₂ m₂) = m₁ * m₂ := by
        rw [Nat.gcd_self, Nat.div_self hm2_pos, mul_one, mul_one]
      have hA_eq : 2 * k * (h₁ * ((m₂ / Nat.gcd m₂ m₂ : ℕ) : ℤ) - h₂ * ((m₂ / Nat.gcd m₂ m₂ : ℕ) : ℤ)) =
          2 * k * (h₁ - h₂) := by
        rw [Nat.gcd_self, Nat.div_self hm2_pos]; push_cast; ring
      rw [hq0_eq, hA_eq]
      have hcop_q0 : Nat.Coprime kabs (m₁ * m₂) :=
        (coprime_of_mod_eq hm2_mem.2 hcop_b₀).symm
      have hq0_hi2 : m₁ * m₂ ≤ 2 * B₁ ^ 2 := by
        calc m₁ * m₂ ≤ B₁ := hprod_hi
          _ ≤ B₁ * (2 * B₁) := Nat.le_mul_of_pos_right B₁ (by omega)
          _ = 2 * B₁ ^ 2 := by ring
      have hks := typeII_ksum_bound hk hb₀ hAB₂ hlen₂ hD hD_le_A1 hA1_ge hAB₁ hT hprod_lo hq0_hi2 hcop_q0
        (A := 2 * k * (h₁ - h₂))
      have hh1_abs : h₁.natAbs ≤ H := by
        have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hh₁).1; omega
      have hh2_abs : h₂.natAbs ≤ H := by
        have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hh₂).1; omega
      have hdiff_ne : h₁ - h₂ ≠ 0 := by
        intro hz
        have heq : h₁ = h₂ := sub_eq_zero.mp hz
        exact hne (by rw [heq])
      have hdiff_le : (h₁ - h₂).natAbs ≤ 2 * H := by
        have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hh₁).1
        have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hh₂).1
        omega
      have hgcd_le : Nat.gcd (2 * k * (h₁ - h₂)).natAbs (m₁ * m₂) ≤ 4 * H := by
        have habs : (2 * k * (h₁ - h₂)).natAbs = kabs * (2 * (h₁ - h₂).natAbs) := by
          rw [Int.natAbs_mul, Int.natAbs_mul]; norm_num [kabs]; ring
        rw [habs, hcop_q0.gcd_mul_left_cancel (2 * (h₁ - h₂).natAbs)]
        have hpos : 0 < 2 * (h₁ - h₂).natAbs := by
          have := Int.natAbs_pos.mpr hdiff_ne; omega
        exact (Nat.gcd_le_left _ hpos).trans (by omega)
      have hgcdR : (Nat.gcd (2 * k * (h₁ - h₂)).natAbs (m₁ * m₂) : ℝ) ≤ 4 * (H : ℝ) := by
        exact_mod_cast hgcd_le
      have h2D_div : 2 * (D : ℝ) / ((m₁ * m₂ : ℕ) : ℝ) ≤ 2 := by
        have hqpos : (0 : ℝ) < ((m₁ * m₂ : ℕ) : ℝ) := by exact_mod_cast (show 0 < m₁ * m₂ by omega)
        rw [div_le_iff₀ hqpos]
        exact_mod_cast (show 2 * D ≤ 2 * (m₁ * m₂) by omega)
      have hH_le_sq : (H : ℝ) ≤ Real.sqrt ((H : ℝ) * (B₁ : ℝ)) := by
        rw [Real.le_sqrt (Nat.cast_nonneg H) (by positivity), sq]
        have hHB : (H : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast hH_le_B1
        exact mul_le_mul_of_nonneg_left hHB (Nat.cast_nonneg H)
      have ht1 : (2 * (D : ℝ) / ((m₁ * m₂ : ℕ) : ℝ)) * T *
            (Nat.gcd (2 * k * (h₁ - h₂)).natAbs (m₁ * m₂) : ℝ) ≤
          T * (4 * Real.log (B₁ : ℝ) + 10) * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) := by
        calc (2 * (D : ℝ) / ((m₁ * m₂ : ℕ) : ℝ)) * T *
              (Nat.gcd (2 * k * (h₁ - h₂)).natAbs (m₁ * m₂) : ℝ)
            ≤ 2 * T * (4 * (H : ℝ)) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right h2D_div hT_nn) hgcdR
                (Nat.cast_nonneg _) (by positivity)
          _ = 8 * T * (H : ℝ) := by ring
          _ ≤ (4 * Real.log (B₁ : ℝ) + 10) * T * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hT_nn) hH_le_sq
                (Nat.cast_nonneg _) (by positivity)
          _ = T * (4 * Real.log (B₁ : ℝ) + 10) * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) := by ring
      have ht2 : T * Real.sqrt ((Nat.gcd (2 * k * (h₁ - h₂)).natAbs (m₁ * m₂) : ℝ) *
            ((m₁ * m₂ : ℕ) : ℝ)) * (4 * Real.log (B₁ : ℝ) + 10) ≤
          2 * T * (4 * Real.log (B₁ : ℝ) + 10) * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) := by
        have hsq : Real.sqrt ((Nat.gcd (2 * k * (h₁ - h₂)).natAbs (m₁ * m₂) : ℝ) * ((m₁ * m₂ : ℕ) : ℝ)) ≤
            2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) := by
          have hmul : (Nat.gcd (2 * k * (h₁ - h₂)).natAbs (m₁ * m₂) : ℝ) * ((m₁ * m₂ : ℕ) : ℝ) ≤
              4 * ((H : ℝ) * (B₁ : ℝ)) := by
            have hhiR : ((m₁ * m₂ : ℕ) : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast hprod_hi
            calc _ ≤ (4 * (H : ℝ)) * (B₁ : ℝ) :=
                  mul_le_mul hgcdR hhiR (Nat.cast_nonneg _) (by positivity)
              _ = 4 * ((H : ℝ) * (B₁ : ℝ)) := by ring
          calc Real.sqrt _ ≤ Real.sqrt (4 * ((H : ℝ) * (B₁ : ℝ))) := Real.sqrt_le_sqrt hmul
            _ = Real.sqrt 4 * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) := Real.sqrt_mul (by norm_num) _
            _ = 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) := by
                have : Real.sqrt 4 = 2 := by norm_num
                rw [this]
        calc T * Real.sqrt _ * (4 * Real.log (B₁ : ℝ) + 10)
            ≤ T * (2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ))) * (4 * Real.log (B₁ : ℝ) + 10) := by
              apply mul_le_mul_of_nonneg_right _ (by linarith)
              exact mul_le_mul_of_nonneg_left hsq hT_nn
          _ = 2 * T * (4 * Real.log (B₁ : ℝ) + 10) * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) := by ring
      linarith
    · positivity
  -- Collapse the m2' sum onto m2' = m2 and sum over m1, h1, h2, m2.
  have hcollapse : ∀ m₁ h₁ h₂, ∀ m₂ ∈ M2set m₁,
      ∑ m₂' ∈ M2set m₁,
        (if h₁ * (m₂' : ℤ) ≠ h₂ * (m₂ : ℤ) ∧ m₂ = m₂' then
          ‖∑ q₂ ∈ Q2all, kloosPhaseCop (2 * k * (h₁ * ((m₂' / Nat.gcd m₂ m₂' : ℕ) : ℤ) -
            h₂ * ((m₂ / Nat.gcd m₂ m₂' : ℕ) : ℤ))) q₂
            (m₁ * Nat.gcd m₂ m₂' * (m₂ / Nat.gcd m₂ m₂') * (m₂' / Nat.gcd m₂ m₂'))‖
        else 0) =
      if h₁ * (m₂ : ℤ) ≠ h₂ * (m₂ : ℤ) then
        ‖∑ q₂ ∈ Q2all, kloosPhaseCop (2 * k * (h₁ * ((m₂ / Nat.gcd m₂ m₂ : ℕ) : ℤ) -
          h₂ * ((m₂ / Nat.gcd m₂ m₂ : ℕ) : ℤ))) q₂
          (m₁ * Nat.gcd m₂ m₂ * (m₂ / Nat.gcd m₂ m₂) * (m₂ / Nat.gcd m₂ m₂))‖
      else 0 := by
    intro m₁ h₁ h₂ m₂ hm₂
    rw [Finset.sum_eq_single m₂]
    · simp
    · intro m₂' _ hne
      have : ¬ (h₁ * (m₂' : ℤ) ≠ h₂ * (m₂ : ℤ) ∧ m₂ = m₂') := fun h => hne h.2.symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false this)]
    · intro hnot; exact absurd hm₂ hnot
  calc ∑ m₁ ∈ S₁, ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
          (if h₁ * (m₂' : ℤ) ≠ h₂ * (m₂ : ℤ) ∧ m₂ = m₂' then
            ‖∑ q₂ ∈ Q2all, kloosPhaseCop _ q₂ _‖ else 0)
      = ∑ m₁ ∈ S₁, ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁,
          (if h₁ * (m₂ : ℤ) ≠ h₂ * (m₂ : ℤ) then
            ‖∑ q₂ ∈ Q2all, kloosPhaseCop _ q₂ _‖ else 0) := by
        apply Finset.sum_congr rfl; intro m₁ _
        apply Finset.sum_congr rfl; intro h₁ _
        apply Finset.sum_congr rfl; intro h₂ _
        apply Finset.sum_congr rfl; intro m₂ hm₂
        exact hcollapse m₁ h₁ h₂ m₂ hm₂
    _ ≤ ∑ m₁ ∈ S₁, ∑ _h₁ ∈ Hset, ∑ _h₂ ∈ Hset, ∑ _m₂ ∈ M2set m₁,
          (3 * T * (4 * Real.log (B₁ : ℝ) + 10) * Real.sqrt ((H : ℝ) * (B₁ : ℝ))) :=
        Finset.sum_le_sum fun m₁ hm₁ => Finset.sum_le_sum fun h₁ hh₁ =>
          Finset.sum_le_sum fun h₂ hh₂ => Finset.sum_le_sum fun m₂ hm₂ =>
            hpt m₁ hm₁ h₁ hh₁ h₂ hh₂ m₂ hm₂
    _ ≤ ∑ _m₁ ∈ S₁, (2 * (H : ℝ)) * ((2 * (H : ℝ)) * (((D / M₁ + 2 : ℕ) : ℝ) *
          (3 * T * (4 * Real.log (B₁ : ℝ) + 10) * Real.sqrt ((H : ℝ) * (B₁ : ℝ))))) := by
        apply Finset.sum_le_sum; intro m₁ hm₁
        have hm1_gt : M₁ < m₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₁).1).1
        have hcop_m1 : Nat.Coprime m₁ kabs := (Finset.mem_filter.mp hm₁).2
        have hm2_card : ((M2set m₁).card : ℝ) ≤ ((D / M₁ + 2 : ℕ) : ℝ) := by
          exact_mod_cast card_m2set_le hk hb₀ hAB₁ hlen₁ hM₁ hm1_gt hcop_m1
        simp only [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul hH_card _ (by positivity) (by positivity)
        apply mul_le_mul hH_card _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hm2_card (by positivity)
    _ = (S₁.card : ℝ) * ((2 * (H : ℝ)) * ((2 * (H : ℝ)) * (((D / M₁ + 2 : ℕ) : ℝ) *
          (3 * T * (4 * Real.log (B₁ : ℝ) + 10) * Real.sqrt ((H : ℝ) * (B₁ : ℝ)))))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M₁ : ℝ) * ((2 * (H : ℝ)) * ((2 * (H : ℝ)) * (((D / M₁ + 2 : ℕ) : ℝ) *
          (3 * T * (4 * Real.log (B₁ : ℝ) + 10) * Real.sqrt ((H : ℝ) * (B₁ : ℝ)))))) :=
        mul_le_mul_of_nonneg_right hS1_card (by positivity)
    _ = 12 * T * (4 * Real.log (B₁ : ℝ) + 10) * ((M₁ : ℝ) * ((D / M₁ : ℕ) : ℝ) + 2 * (M₁ : ℝ)) *
          (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) := by
        push_cast; ring
    _ ≤ 12 * T * (4 * Real.log (B₁ : ℝ) + 10) * ((D : ℝ) + 2 * (M₁ : ℝ)) *
          (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) := by
        have hdiv : (M₁ : ℝ) * ((D / M₁ : ℕ) : ℝ) ≤ (D : ℝ) := by
          exact_mod_cast Nat.mul_div_le D M₁
        have hcoef : 0 ≤ 12 * T * (4 * Real.log (B₁ : ℝ) + 10) := by positivity
        have htail : 0 ≤ (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) := by positivity
        calc 12 * T * (4 * Real.log (B₁ : ℝ) + 10) * ((M₁ : ℝ) * ((D / M₁ : ℕ) : ℝ) + 2 * (M₁ : ℝ)) *
              (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ))
            = (12 * T * (4 * Real.log (B₁ : ℝ) + 10)) * ((M₁ : ℝ) * ((D / M₁ : ℕ) : ℝ) + 2 * (M₁ : ℝ)) *
              ((H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ))) := by ring
          _ ≤ (12 * T * (4 * Real.log (B₁ : ℝ) + 10)) * ((D : ℝ) + 2 * (M₁ : ℝ)) *
              ((H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ))) := by
              apply mul_le_mul_of_nonneg_right _ htail
              exact mul_le_mul_of_nonneg_left (by linarith) hcoef
          _ = 12 * T * (4 * Real.log (B₁ : ℝ) + 10) * ((D : ℝ) + 2 * (M₁ : ℝ)) *
              (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) := by ring

/-- Nonnegative sum over an image is bounded by the sum over the domain. -/
lemma sum_image_le_sum {α β : Type*} [DecidableEq β] (s : Finset α) (φ : α → β) (f : β → ℝ)
    (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.image φ, f b ≤ ∑ a ∈ s, f (φ a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : φ a ∈ t.image φ
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hf (φ a)]
    · rw [Finset.sum_insert hmem]
      linarith

/-- Helper: u' determined by (dir, kabs, t, u). -/
def uPrime (dir : Bool) (kabs t u : ℕ) : ℕ :=
  if dir then u + kabs * t else u - kabs * t

/-- Decomposition of distinct m2, m2' in M2set(m1) into (dir, t, g, u) with m2 = g*u, m2' = g*u'. -/
lemma case2b_decomp
    {kabs b₀ A₁ B₁ D M₁ M₂ m₁ m₂ m₂' : ℕ}
    (hk : 1 ≤ kabs) (_hb₀ : b₀ < kabs) (hcop_b₀ : Nat.Coprime b₀ kabs)
    (hlen₁ : B₁ - A₁ ≤ kabs * D) (hM₁ : 1 ≤ M₁)
    (hm1_gt : M₁ < m₁) (hcop_m1 : Nat.Coprime m₁ kabs)
    (hm2_lo : M₂ < m₂) (hm2_hi : m₂ ≤ 2 * M₂)
    (hm2'_lo : M₂ < m₂') (hm2'_hi : m₂' ≤ 2 * M₂)
    (hmem1 : m₁ * m₂ ∈ Finset.Ioc A₁ B₁) (hmod1 : (m₁ * m₂) % kabs = b₀)
    (hmem2 : m₁ * m₂' ∈ Finset.Ioc A₁ B₁) (hmod2 : (m₁ * m₂') % kabs = b₀)
    (hne : m₂ ≠ m₂') :
    let g := Nat.gcd m₂ m₂'
    let u := m₂ / g
    let u' := m₂' / g
    ∃ (dir : Bool) (t : ℕ),
      1 ≤ t ∧ t ≤ D / M₁ ∧
      1 ≤ g ∧ g ≤ D / (M₁ * t) ∧ g ≤ 2 * M₂ ∧
      1 ≤ u ∧ u ≤ 2 * M₂ / g ∧
      1 ≤ u' ∧ u' ≤ 2 * M₂ / g ∧
      Nat.Coprime u u' ∧
      (dir = false → kabs * t < u) ∧
      u' = uPrime dir kabs t u ∧
      m₂ = g * u ∧ m₂' = g * u' ∧
      Nat.Coprime kabs (m₁ * g * u * u') := by
  intro g u u'
  have hm1_pos : 1 ≤ m₁ := by omega
  have hm2_pos : 0 < m₂ := by omega
  have hm2'_pos : 0 < m₂' := by omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m₂' hm2_pos
  have hg_dvd1 : g ∣ m₂ := Nat.gcd_dvd_left m₂ m₂'
  have hg_dvd2 : g ∣ m₂' := Nat.gcd_dvd_right m₂ m₂'
  have hm2_eq : g * u = m₂ := Nat.mul_div_cancel' hg_dvd1
  have hm2'_eq : g * u' = m₂' := Nat.mul_div_cancel' hg_dvd2
  have hu_pos : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd hm2_pos hg_dvd1) hg_pos
  have hu'_pos : 1 ≤ u' := Nat.div_pos (Nat.le_of_dvd hm2'_pos hg_dvd2) hg_pos
  have hcop_uu' : Nat.Coprime u u' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hu_ne : u ≠ u' := by
    intro heq; apply hne; rw [← hm2_eq, ← hm2'_eq, heq]
  have hcop_p1 : Nat.Coprime (m₁ * m₂) kabs := coprime_of_mod_eq hmod1 hcop_b₀
  have hcop_p2 : Nat.Coprime (m₁ * m₂') kabs := coprime_of_mod_eq hmod2 hcop_b₀
  have hcop_m2 : Nat.Coprime m₂ kabs := (Nat.coprime_mul_iff_left.mp hcop_p1).2
  have hcop_m2' : Nat.Coprime m₂' kabs := (Nat.coprime_mul_iff_left.mp hcop_p2).2
  have hcop_g : Nat.Coprime g kabs := hcop_m2.coprime_dvd_left hg_dvd1
  have hcop_u : Nat.Coprime u kabs := hcop_m2.coprime_dvd_left ⟨g, by rw [mul_comm, hm2_eq]⟩
  have hcop_u' : Nat.Coprime u' kabs := hcop_m2'.coprime_dvd_left ⟨g, by rw [mul_comm, hm2'_eq]⟩
  have hcop_q0 : Nat.Coprime kabs (m₁ * g * u * u') :=
    (((hcop_m1.mul_left hcop_g).mul_left hcop_u).mul_left hcop_u').symm
  -- Show u % kabs = u' % kabs.
  let : NeZero kabs := ⟨by omega⟩
  have hu_mod : u % kabs = u' % kabs := by
    have h1 : ((m₁ * m₂ : ℕ) : ZMod kabs) = ((m₁ * m₂' : ℕ) : ZMod kabs) := by
      rw [ZMod.natCast_eq_natCast_iff', hmod1, hmod2]
    rw [← hm2_eq, ← hm2'_eq] at h1
    push_cast at h1
    have hunit : IsUnit ((m₁ : ZMod kabs) * (g : ZMod kabs)) :=
      ((ZMod.isUnit_iff_coprime m₁ kabs).mpr hcop_m1).mul ((ZMod.isUnit_iff_coprime g kabs).mpr hcop_g)
    have h2 : ((m₁ : ZMod kabs) * (g : ZMod kabs)) * (u : ZMod kabs) =
        ((m₁ : ZMod kabs) * (g : ZMod kabs)) * (u' : ZMod kabs) := by
      linear_combination h1
    have h3 : (u : ZMod kabs) = (u' : ZMod kabs) := hunit.mul_left_cancel h2
    exact (ZMod.natCast_eq_natCast_iff' u u' kabs).mp h3
  have hg_le2M2 : g ≤ 2 * M₂ := (Nat.le_of_dvd hm2_pos hg_dvd1).trans hm2_hi
  have hu_le : u ≤ 2 * M₂ / g := (Nat.le_div_iff_mul_le hg_pos).mpr (by rw [mul_comm, hm2_eq]; exact hm2_hi)
  have hu'_le : u' ≤ 2 * M₂ / g := (Nat.le_div_iff_mul_le hg_pos).mpr (by rw [mul_comm, hm2'_eq]; exact hm2'_hi)
  have h1_lo := (Finset.mem_Ioc.mp hmem1).1
  have h1_hi := (Finset.mem_Ioc.mp hmem1).2
  have h2_lo := (Finset.mem_Ioc.mp hmem2).1
  have h2_hi := (Finset.mem_Ioc.mp hmem2).2
  by_cases hlt : u < u'
  · have hdiv : kabs ∣ (u' - u) := by
      have hz : ((u' - u : ℕ) : ZMod kabs) = 0 := by
        rw [Nat.cast_sub hlt.le, sub_eq_zero]
        exact (ZMod.natCast_eq_natCast_iff' u' u kabs).mpr hu_mod.symm
      exact (ZMod.natCast_eq_zero_iff (u' - u) kabs).mp hz
    obtain ⟨t, ht_eq⟩ := hdiv
    have ht_pos : 1 ≤ t := by
      by_contra h0
      have heq : t = 0 := by omega
      rw [heq, mul_zero] at ht_eq; omega
    have hu'_eq : u' = u + kabs * t := by omega
    have hdiff_mul : m₁ * g * kabs * t ≤ kabs * D := by
      have hsub_le : m₁ * m₂' - m₁ * m₂ ≤ B₁ - A₁ := by omega
      have hadd_eq : m₁ * m₂' = m₁ * m₂ + m₁ * g * kabs * t := by
        rw [← hm2_eq, ← hm2'_eq, hu'_eq]; ring
      omega
    have hm1gt_le : m₁ * g * t ≤ D := by
      have h1 : kabs * (m₁ * g * t) ≤ kabs * D := by linarith
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    have hM1gt_le : M₁ * g * t ≤ D :=
      (Nat.mul_le_mul_right t (Nat.mul_le_mul_right g hm1_gt.le)).trans hm1gt_le
    have ht_le : t ≤ D / M₁ := by
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      have h1 : t * M₁ = M₁ * 1 * t := by ring
      rw [h1]
      exact (Nat.mul_le_mul_right t (Nat.mul_le_mul_left M₁ hg_pos)).trans hM1gt_le
    have hg_le : g ≤ D / (M₁ * t) := by
      refine (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) ht_pos)).mpr ?_
      have h1 : g * (M₁ * t) = M₁ * g * t := by ring
      rw [h1]; exact hM1gt_le
    refine ⟨true, t, ht_pos, ht_le, hg_pos, hg_le, hg_le2M2, hu_pos, hu_le, hu'_pos, hu'_le,
      hcop_uu', fun h => absurd h (by decide), by simp [uPrime, hu'_eq], hm2_eq.symm, hm2'_eq.symm, hcop_q0⟩
  · have hgt : u' < u := by omega
    have hdiv : kabs ∣ (u - u') := by
      have hz : ((u - u' : ℕ) : ZMod kabs) = 0 := by
        rw [Nat.cast_sub hgt.le, sub_eq_zero]
        exact (ZMod.natCast_eq_natCast_iff' u u' kabs).mpr hu_mod
      exact (ZMod.natCast_eq_zero_iff (u - u') kabs).mp hz
    obtain ⟨t, ht_eq⟩ := hdiv
    have ht_pos : 1 ≤ t := by
      by_contra h0
      have heq : t = 0 := by omega
      rw [heq, mul_zero] at ht_eq; omega
    have hkt_lt : kabs * t < u := by omega
    have hu'_eq : u' = u - kabs * t := by omega
    have hdiff_mul : m₁ * g * kabs * t ≤ kabs * D := by
      have hsub_le : m₁ * m₂ - m₁ * m₂' ≤ B₁ - A₁ := by omega
      have hadd_eq : m₁ * m₂ = m₁ * m₂' + m₁ * g * kabs * t := by
        have hu_eq : u = u' + kabs * t := by omega
        rw [← hm2_eq, ← hm2'_eq, hu_eq]; ring
      omega
    have hm1gt_le : m₁ * g * t ≤ D := by
      have h1 : kabs * (m₁ * g * t) ≤ kabs * D := by linarith
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    have hM1gt_le : M₁ * g * t ≤ D :=
      (Nat.mul_le_mul_right t (Nat.mul_le_mul_right g hm1_gt.le)).trans hm1gt_le
    have ht_le : t ≤ D / M₁ := by
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      have h1 : t * M₁ = M₁ * 1 * t := by ring
      rw [h1]
      exact (Nat.mul_le_mul_right t (Nat.mul_le_mul_left M₁ hg_pos)).trans hM1gt_le
    have hg_le : g ≤ D / (M₁ * t) := by
      refine (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) ht_pos)).mpr ?_
      have h1 : g * (M₁ * t) = M₁ * g * t := by ring
      rw [h1]; exact hM1gt_le
    refine ⟨false, t, ht_pos, ht_le, hg_pos, hg_le, hg_le2M2, hu_pos, hu_le, hu'_pos, hu'_le,
      hcop_uu', fun _ => hkt_lt, by simp [uPrime, hu'_eq], hm2_eq.symm, hm2'_eq.symm, hcop_q0⟩

/-- Case 2b Term A (Ramanujan part) bound for m2 != m2' and A != 0. -/
lemma typeII_case2b_termA_bound
    {k : ℤ} {b₀ A₁ B₁ D H M₁ M₂ : ℕ} {T : ℝ}
    (hk : 1 ≤ k.natAbs) (hb₀ : b₀ < k.natAbs) (hcop_b₀ : Nat.Coprime b₀ k.natAbs)
    (hlen₁ : B₁ - A₁ ≤ k.natAbs * D)
    (hD : 1 ≤ D) (hH : 1 ≤ H) (hM₁ : 1 ≤ M₁) (_hM₂ : 1 ≤ M₂)
    (hH_le_B1 : H ≤ B₁) (hM2_le_B1 : M₂ ≤ B₁) (hB1_ge : 2 ≤ B₁)
    (hT_nn : 0 ≤ T)
    (hT : ∀ n : ℕ, 1 ≤ n → n ≤ 4 * B₁ ^ 2 → ((Nat.divisors n).card : ℝ) ≤ T) :
    let kabs := k.natAbs
    let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
    let S₁ := (Finset.Ioc M₁ (2 * M₁)).filter (fun m₁ => Nat.Coprime m₁ kabs)
    let M2set (m₁ : ℕ) := (Finset.Ioc M₂ (2 * M₂)).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀)
    (∑ m₁ ∈ S₁, ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
      if h₁ * (m₂' : ℤ) ≠ h₂ * (m₂ : ℤ) ∧ m₂ ≠ m₂' then
        let g := Nat.gcd m₂ m₂'
        let u := m₂ / g
        let u' := m₂' / g
        let q₀ := m₁ * g * u * u'
        let A := 2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))
        ((2 * (D : ℝ)) / (q₀ : ℝ)) * T * (Nat.gcd A.natAbs q₀ : ℝ)
      else 0) ≤
      128 * T ^ 2 * (Real.log (B₁ : ℝ) + 2) * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * (M₂ : ℝ) / (M₁ : ℝ) := by
  intro kabs Hset S₁ M2set
  have hH_card : (Hset.card : ℝ) ≤ 2 * (H : ℝ) := by
    have hsub : Hset ⊆ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 := by
      intro h hh
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hh).1⟩
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hc : Hset.card ≤ 2 * H := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h0, Int.card_Icc] at h1; omega
    exact_mod_cast hc
  -- For fixed (h1, h2), reparametrize valid (m1, m2, m2') by (dir, t, g, u, m1).
  have hinner_h : ∀ h₁ ∈ Hset, ∀ h₂ ∈ Hset,
      (∑ m₁ ∈ S₁, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
        if h₁ * (m₂' : ℤ) ≠ h₂ * (m₂ : ℤ) ∧ m₂ ≠ m₂' then
          let g := Nat.gcd m₂ m₂'
          let u := m₂ / g
          let u' := m₂' / g
          let q₀ := m₁ * g * u * u'
          let A := 2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))
          ((2 * (D : ℝ)) / (q₀ : ℝ)) * T * (Nat.gcd A.natAbs q₀ : ℝ)
        else 0) ≤
        32 * T ^ 2 * (Real.log (B₁ : ℝ) + 2) * (D : ℝ) ^ 2 * (M₂ : ℝ) / (M₁ : ℝ) := by
    intro h₁ hh₁ h₂ hh₂
    have hh1_abs : h₁.natAbs ≤ H := by
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp hh₁).1; omega
    have hh2_abs : h₂.natAbs ≤ H := by
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp hh₂).1; omega
    -- Bound each valid (m1, m2, m2') term by (4*D*T / M1) * gcd(N, m1), then push forward via (dir, t, g, u, m1).
    let P3 : Finset (ℕ × ℕ × ℕ) :=
      (S₁ ×ˢ ((Finset.Ioc M₂ (2 * M₂)) ×ˢ (Finset.Ioc M₂ (2 * M₂)))).filter (fun x =>
        x.2.1 ∈ M2set x.1 ∧ x.2.2 ∈ M2set x.1 ∧ h₁ * (x.2.2 : ℤ) ≠ h₂ * (x.2.1 : ℤ) ∧ x.2.1 ≠ x.2.2)
    let term (x : ℕ × ℕ × ℕ) : ℝ :=
      let m₁ := x.1
      let m₂ := x.2.1
      let m₂' := x.2.2
      let g := Nat.gcd m₂ m₂'
      let u := m₂ / g
      let u' := m₂' / g
      let q₀ := m₁ * g * u * u'
      let A := 2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))
      ((2 * (D : ℝ)) / (q₀ : ℝ)) * T * (Nat.gcd A.natAbs q₀ : ℝ)
    have hrew : (∑ m₁ ∈ S₁, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
          if h₁ * (m₂' : ℤ) ≠ h₂ * (m₂ : ℤ) ∧ m₂ ≠ m₂' then
            let g := Nat.gcd m₂ m₂'
            let u := m₂ / g
            let u' := m₂' / g
            let q₀ := m₁ * g * u * u'
            let A := 2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))
            ((2 * (D : ℝ)) / (q₀ : ℝ)) * T * (Nat.gcd A.natAbs q₀ : ℝ)
          else 0) = ∑ x ∈ P3, term x := by
      symm
      dsimp only [P3]
      rw [Finset.sum_filter]
      simp_rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro m₁ _
      have hsub_m2 : M2set m₁ ⊆ Finset.Ioc M₂ (2 * M₂) := Finset.filter_subset _ _
      rw [← Finset.sum_subset hsub_m2 (by
        intro m₂ _ hm2_not
        apply Finset.sum_eq_zero; intro m₂' _
        simp [hm2_not])]
      apply Finset.sum_congr rfl; intro m₂ hm₂
      rw [← Finset.sum_subset hsub_m2 (by
        intro m₂' _ hm2'_not
        simp [hm2'_not])]
      apply Finset.sum_congr rfl; intro m₂' hm₂'
      simp [hm₂, hm₂', term]
    rw [hrew]
    -- Define the surjection from parameter tuples (dir, t, g, u, m1) to (m1, m2, m2').
    let Dom : Finset (Bool × ℕ × ℕ × ℕ × ℕ) :=
      ((Finset.univ : Finset Bool) ×ˢ
        ((Finset.Icc 1 (D / M₁)) ×ˢ
          ((Finset.Icc 1 (2 * M₂)) ×ˢ
            ((Finset.Icc 1 (2 * M₂)) ×ˢ (Finset.Icc 1 (2 * M₁)))))).filter (fun z =>
        let dir := z.1
        let t := z.2.1
        let g := z.2.2.1
        let u := z.2.2.2.1
        let u' := uPrime dir kabs t u
        u ≤ 2 * M₂ / g ∧ 1 ≤ u' ∧ u' ≤ 2 * M₂ / g ∧ Nat.Coprime u u' ∧
          (h₁ * (u' : ℤ) - h₂ * (u : ℤ)) ≠ 0)
    let Φ (z : Bool × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
      (z.2.2.2.2, z.2.2.1 * z.2.2.2.1, z.2.2.1 * uPrime z.1 kabs z.2.1 z.2.2.2.1)
    have hP3_sub : P3 ⊆ Dom.image Φ := by
      intro x hx
      obtain ⟨hx_mem, hm2_in, hm2'_in, hne_lin, hne_m⟩ := Finset.mem_filter.mp hx
      have hm1_in : x.1 ∈ S₁ := (Finset.mem_product.mp hx_mem).1
      have hm1_gt : M₁ < x.1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm1_in).1).1
      have hm1_hi : x.1 ≤ 2 * M₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm1_in).1).2
      have hcop_m1 : Nat.Coprime x.1 kabs := (Finset.mem_filter.mp hm1_in).2
      have hm2_lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2_in).1).1
      have hm2_hi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2_in).1).2
      have hm2'_lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2'_in).1).1
      have hm2'_hi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2'_in).1).2
      have hdec := case2b_decomp hk hb₀ hcop_b₀ hlen₁ hM₁ hm1_gt hcop_m1 hm2_lo hm2_hi hm2'_lo hm2'_hi
        (Finset.mem_filter.mp hm2_in).2.1 (Finset.mem_filter.mp hm2_in).2.2
        (Finset.mem_filter.mp hm2'_in).2.1 (Finset.mem_filter.mp hm2'_in).2.2 hne_m
      obtain ⟨dir, t, ht1, htle, hg1, _, hgle2M2, hu1, hule, hu'1, hu'le, hcop_uu', _, hu'_eq, hm2_eq, hm2'_eq, _⟩ := hdec
      set g := Nat.gcd x.2.1 x.2.2
      set u := x.2.1 / g
      set u' := x.2.2 / g
      have hN_ne : h₁ * (u' : ℤ) - h₂ * (u : ℤ) ≠ 0 := by
        intro hz
        apply hne_lin
        have h1 : h₁ * (u' : ℤ) = h₂ * (u : ℤ) := sub_eq_zero.mp hz
        have h2 : h₁ * ((g * u' : ℕ) : ℤ) = h₂ * ((g * u : ℕ) : ℤ) := by
          push_cast; linear_combination (g : ℤ) * h1
        rw [← hm2_eq, ← hm2'_eq] at h2
        exact h2
      refine Finset.mem_image.mpr ⟨(dir, t, g, u, x.1), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, hule, by rw [← hu'_eq]; exact hu'1,
            by rw [← hu'_eq]; exact hu'le, by rw [← hu'_eq]; exact hcop_uu', by rw [← hu'_eq]; exact hN_ne⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, htle⟩,
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg1, hgle2M2⟩,
            Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hule.trans (Nat.div_le_self _ _)⟩,
              Finset.mem_Icc.mpr ⟨hM₁.trans hm1_gt.le, hm1_hi⟩⟩⟩⟩⟩
      · dsimp only [Φ]
        rw [← hu'_eq, ← hm2_eq, ← hm2'_eq]
    -- Pointwise bound on term(x) for x in P3 via gcd(A, q0) / q0 <= 2 * gcd(N, m1) / M1.
    have hpt_bd : ∀ x ∈ P3, term x ≤
        ((4 * (D : ℝ) * T) / (M₁ : ℝ)) *
          (Nat.gcd (h₁ * ((x.2.2 / Nat.gcd x.2.1 x.2.2 : ℕ) : ℤ) -
            h₂ * ((x.2.1 / Nat.gcd x.2.1 x.2.2 : ℕ) : ℤ)).natAbs x.1 : ℝ) := by
      intro x hx
      obtain ⟨hx_mem, hm2_in, hm2'_in, _, hne_m⟩ := Finset.mem_filter.mp hx
      have hm1_in : x.1 ∈ S₁ := (Finset.mem_product.mp hx_mem).1
      have hm1_gt : M₁ < x.1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm1_in).1).1
      have hcop_m1 : Nat.Coprime x.1 kabs := (Finset.mem_filter.mp hm1_in).2
      have hm2_lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2_in).1).1
      have hm2_hi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2_in).1).2
      have hm2'_lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2'_in).1).1
      have hm2'_hi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2'_in).1).2
      have hdec := case2b_decomp hk hb₀ hcop_b₀ hlen₁ hM₁ hm1_gt hcop_m1 hm2_lo hm2_hi hm2'_lo hm2'_hi
        (Finset.mem_filter.mp hm2_in).2.1 (Finset.mem_filter.mp hm2_in).2.2
        (Finset.mem_filter.mp hm2'_in).2.1 (Finset.mem_filter.mp hm2'_in).2.2 hne_m
      obtain ⟨_, _, _, _, hg1, _, _, hu1, _, hu'1, _, _, _, _, _, _, hcop_q0⟩ := hdec
      set g := Nat.gcd x.2.1 x.2.2
      set u := x.2.1 / g
      set u' := x.2.2 / g
      set q₀ := x.1 * g * u * u'
      set N := (h₁ * (u' : ℤ) - h₂ * (u : ℤ)).natAbs
      have hgcd_A : Nat.gcd (2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))).natAbs q₀ ≤
          2 * Nat.gcd N x.1 * (g * u * u') := by
        have habs : (2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))).natAbs = kabs * (2 * N) := by
          rw [Int.natAbs_mul, Int.natAbs_mul]; norm_num [kabs, N]; ring
        rw [habs, hcop_q0.gcd_mul_left_cancel (2 * N)]
        have h1 : Nat.gcd (2 * N) q₀ ≤ 2 * Nat.gcd N q₀ := by
          have h2 : Nat.gcd (2 * N) q₀ = Nat.gcd q₀ (2 * N) := Nat.gcd_comm _ _
          rw [h2]
          calc Nat.gcd q₀ (2 * N) ≤ Nat.gcd q₀ 2 * Nat.gcd q₀ N := gcd_mul_right_le_mul q₀ 2 N
            _ ≤ 2 * Nat.gcd N q₀ := by
                rw [Nat.gcd_comm q₀ N]
                exact Nat.mul_le_mul_right _ (Nat.gcd_le_right q₀ (by norm_num))
        have h2 : Nat.gcd N q₀ ≤ Nat.gcd N x.1 * (g * u * u') := by
          have hq : q₀ = x.1 * (g * u * u') := by dsimp only [q₀]; ring
          rw [hq]
          have h3 := gcd_mul_right_le_mul N x.1 (g * u * u')
          have h4 : Nat.gcd N (g * u * u') ≤ g * u * u' :=
            Nat.gcd_le_right N (by positivity)
          exact h3.trans (Nat.mul_le_mul_left _ h4)
        exact h1.trans (by
          have := Nat.mul_le_mul_left 2 h2
          simpa [mul_assoc] using this)
      have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by
        have : 0 < q₀ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hg1) hu1) hu'1
        exact_mod_cast this
      have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by positivity
      have hdiv_le : (Nat.gcd (2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))).natAbs q₀ : ℝ) / (q₀ : ℝ) ≤
          2 * (Nat.gcd N x.1 : ℝ) / (M₁ : ℝ) := by
        rw [div_le_div_iff₀ hq0_pos hM1_pos]
        have h1 : (Nat.gcd (2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))).natAbs q₀ : ℝ) * (M₁ : ℝ) ≤
            (2 * (Nat.gcd N x.1 : ℝ) * ((g * u * u' : ℕ) : ℝ)) * (x.1 : ℝ) := by
          apply mul_le_mul (by exact_mod_cast hgcd_A) (by exact_mod_cast hm1_gt.le)
            (Nat.cast_nonneg _) (by positivity)
        have hqR : (q₀ : ℝ) = (x.1 : ℝ) * ((g * u * u' : ℕ) : ℝ) := by
          dsimp only [q₀]; push_cast; ring
        rw [hqR]; linarith
      dsimp only [term]
      calc ((2 * (D : ℝ)) / (q₀ : ℝ)) * T * (Nat.gcd (2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))).natAbs q₀ : ℝ)
          = (2 * (D : ℝ) * T) * ((Nat.gcd (2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))).natAbs q₀ : ℝ) / (q₀ : ℝ)) := by ring
        _ ≤ (2 * (D : ℝ) * T) * (2 * (Nat.gcd N x.1 : ℝ) / (M₁ : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = ((4 * (D : ℝ) * T) / (M₁ : ℝ)) * (Nat.gcd N x.1 : ℝ) := by ring
    let fA (x : ℕ × ℕ × ℕ) : ℝ :=
      ((4 * (D : ℝ) * T) / (M₁ : ℝ)) *
        (Nat.gcd (h₁ * ((x.2.2 / Nat.gcd x.2.1 x.2.2 : ℕ) : ℤ) -
          h₂ * ((x.2.1 / Nat.gcd x.2.1 x.2.2 : ℕ) : ℤ)).natAbs x.1 : ℝ)
    -- For z in Dom, Φ(z) has gcd(g*u, g*u') = g since Coprime u u', so fA (Φ z) simplifies directly.
    have hfA_phi : ∀ z ∈ Dom, fA (Φ z) =
        ((4 * (D : ℝ) * T) / (M₁ : ℝ)) *
          (Nat.gcd (h₁ * (uPrime z.1 kabs z.2.1 z.2.2.2.1 : ℤ) - h₂ * (z.2.2.2.1 : ℤ)).natAbs z.2.2.2.2 : ℝ) := by
      intro z hz
      have hcop := (Finset.mem_filter.mp hz).2.2.2.2.1
      have hg_pos : 0 < z.2.2.1 := by
        have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2
        have h2 := (Finset.mem_product.mp h1).2
        exact (Finset.mem_Icc.mp (Finset.mem_product.mp h2).1).1
      have hgcd_eq : Nat.gcd (z.2.2.1 * z.2.2.2.1) (z.2.2.1 * uPrime z.1 kabs z.2.1 z.2.2.2.1) = z.2.2.1 := by
        rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
      dsimp only [fA, Φ]
      rw [hgcd_eq, Nat.mul_div_cancel_left _ hg_pos, Nat.mul_div_cancel_left _ hg_pos]
    calc ∑ x ∈ P3, term x
        ≤ ∑ x ∈ P3, fA x := Finset.sum_le_sum hpt_bd
      _ ≤ ∑ x ∈ Dom.image Φ, fA x :=
          Finset.sum_le_sum_of_subset_of_nonneg hP3_sub (fun _ _ _ => by dsimp only [fA]; positivity)
      _ ≤ ∑ z ∈ Dom, fA (Φ z) := sum_image_le_sum Dom Φ fA (fun _ => by dsimp only [fA]; positivity)
      _ = ∑ z ∈ Dom, ((4 * (D : ℝ) * T) / (M₁ : ℝ)) *
            (Nat.gcd (h₁ * (uPrime z.1 kabs z.2.1 z.2.2.2.1 : ℤ) - h₂ * (z.2.2.2.1 : ℤ)).natAbs z.2.2.2.2 : ℝ) :=
          Finset.sum_congr rfl hfA_phi
      _ ≤ ∑ dir : Bool, ∑ t ∈ Finset.Icc 1 (D / M₁), ∑ g ∈ Finset.Icc 1 (2 * M₂),
            ∑ u ∈ Finset.Icc 1 (2 * M₂ / g),
              if 1 ≤ uPrime dir kabs t u ∧ uPrime dir kabs t u ≤ 2 * M₂ / g ∧
                  Nat.Coprime u (uPrime dir kabs t u) ∧
                  (h₁ * (uPrime dir kabs t u : ℤ) - h₂ * (u : ℤ)) ≠ 0 then
                ∑ m₁ ∈ Finset.Icc 1 (2 * M₁), ((4 * (D : ℝ) * T) / (M₁ : ℝ)) *
                  (Nat.gcd (h₁ * (uPrime dir kabs t u : ℤ) - h₂ * (u : ℤ)).natAbs m₁ : ℝ)
              else 0 := by
          dsimp only [Dom]
          rw [Finset.sum_filter]
          simp_rw [Finset.sum_product]
          apply Finset.sum_le_sum; intro dir _
          apply Finset.sum_le_sum; intro t _
          apply Finset.sum_le_sum; intro g _
          have hsub_u : Finset.Icc 1 (2 * M₂ / g) ⊆ Finset.Icc 1 (2 * M₂) :=
            Finset.Icc_subset_Icc_right (Nat.div_le_self _ _)
          rw [← Finset.sum_subset hsub_u (by
            intro u hu hu_not
            apply Finset.sum_eq_zero; intro m₁ _
            have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
            have hnot_le : ¬ u ≤ 2 * M₂ / g := fun hle => hu_not (Finset.mem_Icc.mpr ⟨hu1, hle⟩)
            simp [hnot_le])]
          apply Finset.sum_le_sum; intro u hu
          have hule : u ≤ 2 * M₂ / g := (Finset.mem_Icc.mp hu).2
          by_cases hcond : 1 ≤ uPrime dir kabs t u ∧ uPrime dir kabs t u ≤ 2 * M₂ / g ∧
              Nat.Coprime u (uPrime dir kabs t u) ∧ (h₁ * (uPrime dir kabs t u : ℤ) - h₂ * (u : ℤ)) ≠ 0
          · simp [hule, hcond]
          · simp [hule, hcond]
      _ ≤ ∑ _dir : Bool, ∑ _t ∈ Finset.Icc 1 (D / M₁), ∑ g ∈ Finset.Icc 1 (2 * M₂),
            ∑ _u ∈ Finset.Icc 1 (2 * M₂ / g), (8 * (D : ℝ) * T ^ 2) := by
          apply Finset.sum_le_sum; intro dir _
          apply Finset.sum_le_sum; intro t _
          apply Finset.sum_le_sum; intro g _
          apply Finset.sum_le_sum; intro u hu
          split_ifs with hcond
          · rcases hcond with ⟨hu'1, hu'le, _, hN_ne⟩
            set N := (h₁ * (uPrime dir kabs t u : ℤ) - h₂ * (u : ℤ)).natAbs
            have hN_pos : 1 ≤ N := Int.natAbs_pos.mpr hN_ne
            have hu_le2 : u ≤ 2 * M₂ := (Finset.mem_Icc.mp hu).2.trans (Nat.div_le_self _ _)
            have hu'_le2 : uPrime dir kabs t u ≤ 2 * M₂ := hu'le.trans (Nat.div_le_self _ _)
            have hN_le : N ≤ 4 * B₁ ^ 2 := by
              have h1 : N ≤ h₁.natAbs * uPrime dir kabs t u + h₂.natAbs * u := by
                dsimp only [N]
                calc (h₁ * (uPrime dir kabs t u : ℤ) - h₂ * (u : ℤ)).natAbs
                    ≤ (h₁ * (uPrime dir kabs t u : ℤ)).natAbs + (h₂ * (u : ℤ)).natAbs := Int.natAbs_sub_le _ _
                  _ = h₁.natAbs * uPrime dir kabs t u + h₂.natAbs * u := by
                      simp [Int.natAbs_mul]
              have h2 : h₁.natAbs * uPrime dir kabs t u ≤ B₁ * (2 * B₁) :=
                Nat.mul_le_mul (hh1_abs.trans hH_le_B1) (by omega)
              have h3 : h₂.natAbs * u ≤ B₁ * (2 * B₁) :=
                Nat.mul_le_mul (hh2_abs.trans hH_le_B1) (by omega)
              calc N ≤ B₁ * (2 * B₁) + B₁ * (2 * B₁) := by omega
                _ = 4 * B₁ ^ 2 := by ring
            have hsum_m1 : ∑ m₁ ∈ Finset.Icc 1 (2 * M₁), (Nat.gcd N m₁ : ℝ) ≤
                (2 * (M₁ : ℝ)) * T := by
              have hcomm : ∑ m₁ ∈ Finset.Icc 1 (2 * M₁), (Nat.gcd N m₁ : ℝ) =
                  ∑ m₁ ∈ Finset.Icc 1 (2 * M₁), (Nat.gcd m₁ N : ℝ) :=
                Finset.sum_congr rfl fun m₁ _ => by rw [Nat.gcd_comm]
              rw [hcomm]
              calc ∑ m₁ ∈ Finset.Icc 1 (2 * M₁), (Nat.gcd m₁ N : ℝ)
                  ≤ ((2 * M₁ : ℕ) : ℝ) * ((Nat.divisors N).card : ℝ) := sum_gcd_Icc_le (2 * M₁) N hN_pos
                _ ≤ (2 * (M₁ : ℝ)) * T := by
                    push_cast; exact mul_le_mul_of_nonneg_left (hT N hN_pos hN_le) (by positivity)
            rw [← Finset.mul_sum]
            have hM1_ne : (M₁ : ℝ) ≠ 0 := by positivity
            calc ((4 * (D : ℝ) * T) / (M₁ : ℝ)) * ∑ m₁ ∈ Finset.Icc 1 (2 * M₁), (Nat.gcd N m₁ : ℝ)
                ≤ ((4 * (D : ℝ) * T) / (M₁ : ℝ)) * ((2 * (M₁ : ℝ)) * T) :=
                  mul_le_mul_of_nonneg_left hsum_m1 (by positivity)
              _ = 8 * (D : ℝ) * T ^ 2 := by field_simp [hM1_ne]; ring
          · positivity
      _ ≤ 32 * T ^ 2 * (Real.log (B₁ : ℝ) + 2) * (D : ℝ) ^ 2 * (M₂ : ℝ) / (M₁ : ℝ) := by
          have hg_sum : ∑ g ∈ Finset.Icc 1 (2 * M₂), ((2 * M₂ / g : ℕ) : ℝ) ≤
              2 * (M₂ : ℝ) * (Real.log (B₁ : ℝ) + 2) := by
            calc ∑ g ∈ Finset.Icc 1 (2 * M₂), ((2 * M₂ / g : ℕ) : ℝ)
                ≤ ∑ g ∈ Finset.Icc 1 (2 * M₂), (2 * (M₂ : ℝ)) * ((1 : ℝ) / (g : ℝ)) := by
                  apply Finset.sum_le_sum; intro g hg
                  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hg).1
                  rw [mul_one_div, le_div_iff₀ hg_pos]
                  have := Nat.div_mul_le_self (2 * M₂) g
                  exact_mod_cast (by simpa [Nat.cast_mul] using this)
              _ = (2 * (M₂ : ℝ)) * ∑ g ∈ Finset.Icc 1 (2 * M₂), (1 : ℝ) / (g : ℝ) := by
                  rw [← Finset.mul_sum]
              _ ≤ (2 * (M₂ : ℝ)) * (Real.log ((2 * M₂ : ℕ) : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log_add_one (2 * M₂) (by omega)) (by positivity)
              _ ≤ (2 * (M₂ : ℝ)) * (Real.log (B₁ : ℝ) + 2) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  have h1 : Real.log ((2 * M₂ : ℕ) : ℝ) ≤ Real.log (2 * (B₁ : ℝ)) :=
                    Real.log_le_log (by positivity) (by exact_mod_cast (show 2 * M₂ ≤ 2 * B₁ by omega))
                  rw [Real.log_mul (by norm_num) (by positivity)] at h1
                  have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
                  linarith
          have ht_card : ((D / M₁ : ℕ) : ℝ) ≤ (D : ℝ) / (M₁ : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self D M₁
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          have hmul_g : ∑ g ∈ Finset.Icc 1 (2 * M₂), ((2 * M₂ / g : ℕ) : ℝ) * (8 * (D : ℝ) * T ^ 2) =
              (∑ g ∈ Finset.Icc 1 (2 * M₂), ((2 * M₂ / g : ℕ) : ℝ)) * (8 * (D : ℝ) * T ^ 2) := by
            rw [Finset.sum_mul]
          rw [hmul_g]
          have h1 : (2 : ℝ) * (((D / M₁ : ℕ) : ℝ) *
                ((∑ g ∈ Finset.Icc 1 (2 * M₂), ((2 * M₂ / g : ℕ) : ℝ)) * (8 * (D : ℝ) * T ^ 2))) ≤
              2 * (((D : ℝ) / (M₁ : ℝ)) *
                ((2 * (M₂ : ℝ) * (Real.log (B₁ : ℝ) + 2)) * (8 * (D : ℝ) * T ^ 2))) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply mul_le_mul ht_card (mul_le_mul_of_nonneg_right hg_sum (by positivity))
              (by positivity) (by positivity)
          have h2 : 2 * (((D : ℝ) / (M₁ : ℝ)) *
                ((2 * (M₂ : ℝ) * (Real.log (B₁ : ℝ) + 2)) * (8 * (D : ℝ) * T ^ 2))) =
              32 * T ^ 2 * (Real.log (B₁ : ℝ) + 2) * (D : ℝ) ^ 2 * (M₂ : ℝ) / (M₁ : ℝ) := by ring
          exact h1.trans_eq h2
  -- Swap m1 inside (h1, h2) and sum hinner_h over Hset x Hset.
  have hswap : (∑ m₁ ∈ S₁, ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
        if h₁ * (m₂' : ℤ) ≠ h₂ * (m₂ : ℤ) ∧ m₂ ≠ m₂' then
          let g := Nat.gcd m₂ m₂'
          let u := m₂ / g
          let u' := m₂' / g
          let q₀ := m₁ * g * u * u'
          let A := 2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))
          ((2 * (D : ℝ)) / (q₀ : ℝ)) * T * (Nat.gcd A.natAbs q₀ : ℝ)
        else 0) =
      ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₁ ∈ S₁, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
        if h₁ * (m₂' : ℤ) ≠ h₂ * (m₂ : ℤ) ∧ m₂ ≠ m₂' then
          let g := Nat.gcd m₂ m₂'
          let u := m₂ / g
          let u' := m₂' / g
          let q₀ := m₁ * g * u * u'
          let A := 2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))
          ((2 * (D : ℝ)) / (q₀ : ℝ)) * T * (Nat.gcd A.natAbs q₀ : ℝ)
        else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro h₁ _
    exact Finset.sum_comm
  rw [hswap]
  have hlogB1_nn : 0 ≤ Real.log (B₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B₁ by omega))
  calc ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, _
      ≤ ∑ _h₁ ∈ Hset, ∑ _h₂ ∈ Hset,
          (32 * T ^ 2 * (Real.log (B₁ : ℝ) + 2) * (D : ℝ) ^ 2 * (M₂ : ℝ) / (M₁ : ℝ)) :=
        Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ => hinner_h h₁ hh₁ h₂ hh₂
    _ = (Hset.card : ℝ) * ((Hset.card : ℝ) *
          (32 * T ^ 2 * (Real.log (B₁ : ℝ) + 2) * (D : ℝ) ^ 2 * (M₂ : ℝ) / (M₁ : ℝ))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (H : ℝ)) * ((2 * (H : ℝ)) *
          (32 * T ^ 2 * (Real.log (B₁ : ℝ) + 2) * (D : ℝ) ^ 2 * (M₂ : ℝ) / (M₁ : ℝ))) := by
        apply mul_le_mul hH_card (mul_le_mul_of_nonneg_right hH_card (by positivity))
          (by positivity) (by positivity)
    _ = 128 * T ^ 2 * (Real.log (B₁ : ℝ) + 2) * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * (M₂ : ℝ) / (M₁ : ℝ) := by
        ring


end SwitchSqrt
