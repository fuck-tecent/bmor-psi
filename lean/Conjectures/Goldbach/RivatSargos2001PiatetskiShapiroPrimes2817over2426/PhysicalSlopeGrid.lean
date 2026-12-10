import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RareDenominators

namespace RivatSargos2001
open Finset
noncomputable section

/-- Count every actual Fourier pair once using its assigned slope cell.
    The large-gcd and small-gcd contributions use the same convention for
    the endpoints of the Fourier block. -/
theorem rs_weighted_slope_cells {H D K : ℕ} (hH : 0 < H) {c L : ℝ}
    (hc : 1 ≤ c) (hc2 : c ≤ 2) (hL : 0 ≤ L) (center β : Fin K → ℝ)
    (idx : ℕ × ℕ → Fin K) (hβ : ∀ i, β i ∈ Set.Icc 0 1)
    (hnear : ∀ p ∈ Ico H (2*H) ×ˢ Ico H (2*H), |fareySlope c p-center (idx p)| ≤ L/2) :
    (∑ p ∈ Ico H (2*H) ×ˢ Ico H (2*H), β (idx p)) ≤
      8*(H:ℝ)^2/(D+1:ℕ)+(D:ℝ)*K+16*(H:ℝ)^2*L*∑ i : Fin K, β i := by
  classical
  let B : Finset (ℕ × ℕ) := Ico H (2*H) ×ˢ Ico H (2*H)
  let G (p : ℕ × ℕ) := Nat.gcd p.1 p.2
  let S := B.filter fun p => G p ≤ D
  let T := B.filter fun p => D < G p
  have hparent (p : ℕ × ℕ) (hp : p ∈ S) : p ∈ B := (mem_filter.mp hp).1
  have hmaps (p : ℕ × ℕ) (hp : p ∈ S) : G p ∈ Icc 1 D := by
    have hp' := (mem_product.mp (hparent p hp)).1
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ (hH.trans_le (mem_Ico.mp hp').1),(mem_filter.mp hp).2⟩
  have small (i : Fin K) : #((S.filter fun p => idx p=i)) ≤
      ∑ d ∈ Icc 1 D, #(fareyCell H d c (center i) L) := by
    let A := S.filter fun p => idx p=i
    have hm (p : ℕ × ℕ) (hp : p ∈ A) : G p ∈ Icc 1 D := hmaps p (mem_filter.mp hp).1
    rw [show #((S.filter fun p => idx p=i)) = ∑ d ∈ Icc 1 D, #(A.filter (fun p => G p=d)) from card_eq_sum_card_fiberwise hm]
    apply sum_le_sum
    intro d _
    apply card_le_card
    intro p hp
    obtain ⟨hA,hd⟩ := mem_filter.mp hp
    obtain ⟨hS,hi⟩ := mem_filter.mp hA
    have hB := hparent p hS
    have h := hnear p hB
    rw [hi] at h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hB,hd⟩,h⟩
  have hsmall : (∑ p ∈ S, β (idx p)) ≤ (D:ℝ)*K+16*(H:ℝ)^2*L*∑ i : Fin K, β i := by
    apply le_trans _ (by simpa using farey_weighted_small (univ : Finset (Fin K)) D hH hc hc2 hL center β (fun i _ => hβ i))
    rw [← sum_fiberwise_of_maps_to (t := univ) (fun (p : ℕ × ℕ) (_ : p ∈ S) => mem_univ (idx p)) (fun p => β (idx p))]
    apply sum_le_sum
    intro i _
    rw [sum_congr rfl (fun p hp => congrArg β (mem_filter.mp hp).2),sum_const,nsmul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (hβ i).1
    exact_mod_cast small i
  have htail := farey_weighted_tail H D (fun p => β (idx p)) (fun p _ => (hβ _).2)
  have hsplit : (∑ p ∈ S, β (idx p))+(∑ p ∈ T, β (idx p))=∑ p ∈ B, β (idx p) := by
    simpa only [S,T,not_le] using sum_filter_add_sum_filter_not B (fun p => G p ≤ D) (fun p => β (idx p))
  change (∑ p ∈ T, β (idx p)) ≤ _ at htail
  change (∑ p ∈ B, β (idx p)) ≤ _
  rw [← hsplit]
  linarith only [hsmall,htail]

end
end RivatSargos2001

namespace RivatSargos2001
open Finset
noncomputable section

/-- A realization of the slope cells on the entire physical range [0,4].
    Even the right endpoint is assigned to a unique cell. The rational in
    each cell is chosen to minimize its admissible denominator. -/
theorem rs_slope_grid {K : ℕ} (hK : 4 ≤ K) :
    let L : ℝ := 4/K
    let center (i : Fin K) := L/2+(i.val:ℝ)*L
    ∃ (p : Fin K → ℚ) (idx : ℝ → Fin K),
      (∀ y ∈ Set.Icc 0 4, |y-center (idx y)| ≤ L/2 ∧ |(p (idx y):ℝ)-y| ≤ L) ∧
      (∀ i, 1/Real.sqrt L ≤ (p i).den ∧ ((p i).den:ℝ) ≤ 4/L) ∧
      ∀ B : ℝ, 0 < B → (((univ.filter fun i => B ≤ ((p i).den:ℝ)).card:ℕ):ℝ) ≤
        420*((K:ℝ)/(B^2*L)+K/B) := by
  intro L center
  have hKr : 0 < (K:ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hL : 0 < L := by dsimp only [L]; positivity
  have hL1 : L ≤ 1 := (div_le_one hKr).mpr (by exact_mod_cast hK)
  have scale : (K:ℝ)*L=4 := by dsimp only [L]; field_simp
  let J (i : Fin K) := Set.Icc ((i.val:ℝ)*L) (((i.val:ℝ)+1)*L)
  have ends (i : Fin K) : 0 ≤ (i.val:ℝ)*L ∧ ((i.val:ℝ)+1)*L ≤ 4 := by
    have h : (i.val:ℝ)+1 ≤ K := by exact_mod_cast i.isLt
    refine ⟨by positivity,?_⟩
    linarith only [mul_le_mul_of_nonneg_right h hL.le,scale]
  have mid (i : Fin K) : |L/2+(i.val:ℝ)*L| ≤ 4 := by
    have h := ends i
    rw [abs_of_nonneg (by positivity)]
    linarith only [h.2,hL]
  have hin (i : Fin K) (y : ℝ) (hy : |y-(L/2+(i.val:ℝ)*L)| < L/2) : y ∈ J i := by
    have hh := abs_lt.mp hy
    exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  obtain ⟨p,hp,htail⟩ := grid_minimum_denominator_tail (L/2) L 4 J hL hL1 (by norm_num) scale.ge mid hin
  let idx (y : ℝ) : Fin K := ⟨min ⌊y/L⌋₊ (K-1),by omega⟩
  have idxmem (y : ℝ) (hy : y ∈ Set.Icc 0 4) : y ∈ J (idx y) := by
    have hfloor := Nat.floor_le (div_nonneg hy.1 hL.le)
    have hceil := Nat.lt_floor_add_one (y/L)
    have hl : (⌊y/L⌋₊:ℝ)*L ≤ y := (le_div_iff₀ hL).mp hfloor
    have hh : y < ((⌊y/L⌋₊:ℝ)+1)*L := (div_lt_iff₀ hL).mp hceil
    by_cases h : ⌊y/L⌋₊ ≤ K-1
    · change ((min ⌊y/L⌋₊ (K-1):ℕ):ℝ)*L ≤ y ∧ y ≤ (((min ⌊y/L⌋₊ (K-1):ℕ):ℝ)+1)*L
      rw [min_eq_left h]
      exact ⟨hl,hh.le⟩
    · have h' : K-1 ≤ ⌊y/L⌋₊ := by omega
      change ((min ⌊y/L⌋₊ (K-1):ℕ):ℝ)*L ≤ y ∧ y ≤ (((min ⌊y/L⌋₊ (K-1):ℕ):ℝ)+1)*L
      rw [min_eq_right h']
      have hk : ((K-1:ℕ):ℝ)+1 = K := by exact_mod_cast (by omega : K-1+1=K)
      rw [hk,scale]
      exact ⟨(mul_le_mul_of_nonneg_right (by exact_mod_cast h') hL.le).trans hl,hy.2⟩
  refine ⟨p,idx,?_,fun i => ⟨(hp i).2.1,(hp i).2.2.1⟩,?_⟩
  · intro y hy
    obtain ⟨h₁,h₂⟩ := idxmem y hy
    obtain ⟨hp₁,hp₂⟩ := (hp (idx y)).1
    dsimp only [center]
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith
  · intro B hB
    simpa only [show max (2:ℝ) (1680/4)=420 by norm_num] using htail B hB

end
end RivatSargos2001
