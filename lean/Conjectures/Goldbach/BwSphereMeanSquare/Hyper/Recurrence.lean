import Mathlib
import Conjectures.Goldbach.BwSphereMeanSquare.Binary.Induction

namespace SpHG
open Finset SpBW
open scoped ComplexConjugate

private lemma marked (S : Finset ℕ) (z : ℕ → ℂ) (i k : ℕ) (hi : i ∈ S) (hk : 1 ≤ k) :
    (∑ A ∈ S.powersetCard k with i ∈ A, ∏ j ∈ A, z j) =
      z i * sym z (S.erase i) (k-1) := by
  rw [sym, mul_sum]
  refine sum_nbij' (fun A => A.erase i) (insert i) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨hA, hiA⟩ := mem_filter.mp hA
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hA
    exact mem_powersetCard.mpr ⟨erase_subset_erase i hsub, by rw [card_erase_of_mem hiA, hcard]⟩
  · intro A hA
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hA
    obtain ⟨has,hiA⟩ := subset_erase.mp hsub
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi has, ?_⟩, mem_insert_self _ _⟩
    rw [card_insert_of_notMem hiA, hcard, Nat.sub_add_cancel hk]
  · exact fun _ hA => insert_erase (mem_filter.mp hA).2
  · exact fun _ hA => erase_insert (subset_erase.mp (mem_powersetCard.mp hA).1).2
  · intro A hA
    exact (mul_prod_erase A z (mem_filter.mp hA).2).symm

private lemma split_marked (S : Finset ℕ) (z : ℕ → ℂ) (i k : ℕ) (hi : i ∈ S) (hk : 1 ≤ k) :
    sym z S k = z i * sym z (S.erase i) (k-1) + sym z (S.erase i) k := by
  have he : (S.powersetCard k).filter (fun A => i ∉ A) = (S.erase i).powersetCard k := by
    ext A
    simp only [mem_filter, mem_powersetCard, subset_erase]
    tauto
  rw [← marked S z i k hi hk]
  unfold sym
  rw [← he]
  exact (sum_filter_add_sum_filter_not _ (fun A => i ∈ A) _).symm

theorem recur (S : Finset ℕ) (z : ℕ → ℂ) (k : ℕ) (hk : 1 ≤ k) :
    ((k:ℂ)+1) * sym z S (k+1) = (∑ i ∈ S, z i)*sym z S k -
      ∑ i ∈ S, z i ^ 2 * sym z (S.erase i) (k-1) := by
  calc
    _ = ∑ A ∈ S.powersetCard (k+1), ∑ i ∈ S, if i ∈ A then (∏ j ∈ A, z j) else 0 := by
      rw [sym, mul_sum]
      apply sum_congr rfl
      intro A hA
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hA
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub, sum_const,
        hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ = _ := by
      rw [sum_comm, sum_mul, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter, marked S z i (k+1) hi (by omega), Nat.add_sub_cancel,
        split_marked S z i k hi hk]
      ring

theorem flip (S : Finset ℕ) (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ = 1) (k : ℕ) (hk : k ≤ S.card) :
    ‖sym z S k‖ = ‖sym z S (S.card-k)‖ := by
  have hcomp (A : Finset ℕ) (hA : A ⊆ S) : S \ (S \ A) = A := by
    rw [sdiff_sdiff_self_left, inter_eq_right.mpr hA]
  have he : (∏ i ∈ S, z i) * conj (sym z S k) = sym z S (S.card-k) := by
    unfold sym
    rw [map_sum, mul_sum]
    refine sum_nbij' (fun A => S \ A) (fun A => S \ A) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hA
      exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hsub, hcard]⟩
    · intro A hA
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hA
      exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hsub, hcard]; omega⟩
    · exact fun A hA => hcomp A (mem_powersetCard.mp hA).1
    · exact fun A hA => hcomp A (mem_powersetCard.mp hA).1
    · intro A hA
      have hsub := (mem_powersetCard.mp hA).1
      rw [← prod_sdiff hsub, mul_assoc, Complex.mul_conj']
      simp [norm_prod, hz]
  rw [← he, norm_mul, Complex.norm_conj]
  simp [norm_prod,hz]

end SpHG

namespace SpHG

noncomputable def gain (H K : ℕ) (t : ℝ) : ℝ :=
  24*((K:ℝ)+1)*(t/H + 1/Real.sqrt H)

noncomputable def fade (k : ℕ) : ℝ := Real.exp (-(1/16384:ℝ)*k)

lemma fade_pos (k : ℕ) : 0 < fade k := Real.exp_pos _

lemma gain_nonneg {H K : ℕ} {t : ℝ} (ht : 1 ≤ t) : 0 ≤ gain H K t := by
  unfold gain
  positivity

private lemma fade_step (i j : ℕ) (h : j ≤ i+2) : fade i ≤ 3*fade j := by
  have ha : (j:ℝ) ≤ i+2 := by exact_mod_cast h
  have he : 1 ≤ 3*Real.exp (-(1/16384:ℝ)*j - -(1/16384:ℝ)*i) := by
    linarith only [ha, Real.add_one_le_exp (-(1/16384:ℝ)*j - -(1/16384:ℝ)*i)]
  rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _), one_mul] at he
  exact he

private lemma gain_cost {H K : ℕ} {t D : ℝ} (hH : 32 ≤ H) (ht : 1 ≤ t)
    (hd : (H:ℝ) ≤ 4*D) :
    6*t ≤ D*gain H K t ∧
    6*((K:ℝ)+1) ≤ D*gain H K t ∧ 6*((K:ℝ)+1) ≤ D*gain H K t ^ 2 := by
  have hh : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hq : 0 < Real.sqrt (H:ℝ) := Real.sqrt_pos.2 hh
  have hg : 0 ≤ gain H K t := gain_nonneg ht
  have h₁ : 24*((K:ℝ)+1)*t ≤ (H:ℝ)*gain H K t := by
    calc
      _ = (H:ℝ)*(24*((K:ℝ)+1)*(t/H)) := by field_simp
      _ ≤ _ := by
        unfold gain
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (by positivity)) (by positivity)) hh.le
  have h₂ : 24*((K:ℝ)+1) ≤ Real.sqrt H * gain H K t := by
    calc
      _ = Real.sqrt H * (24*((K:ℝ)+1)*(1/Real.sqrt H)) := by field_simp
      _ ≤ _ := by
        unfold gain
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (by positivity)) (by positivity)) hq.le
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [mul_pow (Real.sqrt (H:ℝ)), Real.sq_sqrt hh.le] at h₃
  have hd₁ := mul_le_mul_of_nonneg_right hd hg
  have hd₂ := mul_le_mul_of_nonneg_right hd (sq_nonneg (gain H K t))
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hd₁,h₁,mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (show 0 ≤ t by linarith)]
  · linarith only [hd₁,h₁,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 24*((K:ℝ)+1))]
  · linarith only [hd₂,h₃,sq_nonneg (K:ℝ),Nat.cast_nonneg (α := ℝ) K]

lemma gain_one {H K n : ℕ} {t : ℝ} (hH : 32 ≤ H) (ht : 1 ≤ t) (hn : H ≤ n+4) :
    t ≤ (n:ℝ) * gain H K t ^ 1 * fade 1 := by
  have hd : (H:ℝ) ≤ 4*(n:ℝ) := by exact_mod_cast (show H ≤ 4*n by omega)
  have h₁ := (gain_cost (K:=K) hH ht hd).1
  have h₂ : 1 ≤ 3*fade 1 := by simpa [fade] using fade_step 0 1 (by decide)
  rw [pow_one]
  linarith only [ht, h₁, mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (gain_nonneg (H:=H) (K:=K) ht))]

private lemma gain_pair {H K k : ℕ} {t D : ℝ} (hH : 32 ≤ H) (ht : 1 ≤ t)
    (hd : (H:ℝ) ≤ 4*D) (hk : k ≤ K) (m : ℕ) :
    t * gain H K t ^ m * fade (k+1) +
      ((k:ℝ)+1) * gain H K t ^ (m-1) * fade k ≤ D * gain H K t ^ (m+1) * fade (k+2) := by
  obtain ⟨h₁,h₂,h₃⟩ := gain_cost (K:=K) hH ht hd
  have hh : (k:ℝ) ≤ K := by exact_mod_cast hk
  have hg : 0 ≤ gain H K t := gain_nonneg ht
  have h₄ : 6*((k:ℝ)+1)*gain H K t ^ (m-1) ≤ D*gain H K t ^ (m+1) := by
    cases m with
    | zero =>
      simp only [Nat.zero_sub, pow_zero, mul_one, Nat.zero_add, pow_one]
      linarith only [hh,h₂]
    | succ m =>
      have hm := mul_le_mul_of_nonneg_right
        (show 6*((k:ℝ)+1) ≤ D*gain H K t ^ 2 by linarith only [hh,h₃]) (pow_nonneg hg m)
      rw [Nat.succ_sub_one, show m.succ+1 = m+2 by rfl, pow_add]
      linarith only [hm]
  have h₅ : 3*(t*gain H K t ^ m + ((k:ℝ)+1)*gain H K t ^ (m-1)) ≤
      D*gain H K t ^ (m+1) := by
    rw [pow_succ] at h₄ ⊢
    linarith only [h₄,mul_le_mul_of_nonneg_right h₁ (pow_nonneg hg m)]
  calc
    _ ≤ t*gain H K t ^ m * (3*fade (k+2)) +
          ((k:ℝ)+1)*gain H K t ^ (m-1) * (3*fade (k+2)) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (fade_step _ _ (by omega)) (by positivity))
        (mul_le_mul_of_nonneg_left (fade_step _ _ (by omega)) (by positivity))
    _ = 3*(t*gain H K t ^ m + ((k:ℝ)+1)*gain H K t ^ (m-1))*fade (k+2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₅ (fade_pos _).le

lemma gain_step {H K n k : ℕ} {t : ℝ} (hH : 32 ≤ H) (ht : 1 ≤ t)
    (hn : H ≤ n+4) (hk : 2*(k+2) ≤ n) (hK : k+2 ≤ K) (m : ℕ) :
    t * ((Nat.choose n (k+1) : ℝ) * gain H K t ^ m * fade (k+1)) +
      (n:ℝ) * ((Nat.choose (n-1) k : ℝ) * gain H K t ^ (m-1) * fade k) ≤
      ((k:ℝ)+2) * ((Nat.choose n (k+2) : ℝ) * gain H K t ^ (m+1) * fade (k+2)) := by
  have hB : (n:ℝ) * Nat.choose (n-1) k =
      (Nat.choose n (k+1) : ℝ) * ((k:ℝ)+1) := by
    have hh := Nat.add_one_mul_choose_eq (n-1) k
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh
    exact_mod_cast hh
  have hA : (Nat.choose n (k+2) : ℝ) * ((k:ℝ)+2) =
      (Nat.choose n (k+1) : ℝ) * ((n:ℝ)-k-1) := by
    have h := congrArg (fun i : ℕ => (i:ℝ)) (Nat.choose_succ_right_eq n (k+1))
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k+1 ≤ n)] at h
    push_cast at h
    linarith only [h]
  have hd : (H:ℝ) ≤ 4*((n:ℝ)-k-1) := by
    have h' : (H:ℝ) + 4*(k:ℝ) + 4 ≤ 4*(n:ℝ) := by
      exact_mod_cast (show H + 4*k + 4 ≤ 4*n by omega)
    linarith only [h']
  have hc := gain_pair (K:=K) hH ht hd (by omega : k ≤ K) m
  have hx := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) (Nat.choose n (k+1)))
  linarith only [hx,
    congrArg (fun x => x*gain H K t ^ (m-1)*fade k) hB,
    congrArg (fun x => x*gain H K t ^ (m+1)*fade (k+2)) hA]

end SpHG
