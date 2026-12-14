import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.TypeIIReduction

/- The comparison with absolute values is adapted from
   Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.TypeIIReduction
   (goldbach-proofs, commit 2089407, Apache-2.0). Keeping the absolute values
   inside the sum permits general uniformly bounded divisor weights. -/
namespace RadicalTypeI
open MaynardTruncated

open Finset Filter NumberField MaynardComparison MaynardStatement MaynardCell MaynardFrozenSeries
open MaynardMaximal MaynardSquarefree MaynardBrunSandwich MaynardPreSieve
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {n k θ M : ℕ} {a c B : ℝ}

private theorem triangle {x y L d : ℝ} (hx : 0<x) (hy : 0<y) (hl : 0<L) (hd : 0<d)
    (A R V W α : ℝ) :
    |A - R*(α*x/y)| / (x/L) ≤ |A-x/d*V| / (x/L) +
      |α| * (|R-y/d*W| * (L/y)) + |V-α*W| * L/d := by
  have hsplit : (A - R*(α*x/y)) / (x/L) =
      (A-x/d*V)/(x/L) + (-α)*((R-y/d*W)*(L/y)) + (V-α*W)*L/d := by
    field_simp
    ring
  rw [← abs_of_pos (div_pos hx hl), ← abs_div, hsplit]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq ?_
  simp only [abs_div,abs_mul,abs_neg,abs_of_pos hl,abs_of_pos hd,abs_of_pos hy,abs_of_pos hx]

noncomputable def levelTotal (W : Finset (Ideal (𝓞 K))) (X z : ℕ) (l B : ℝ)
    (w : Ideal (𝓞 K) → ℝ) : ℝ :=
  ∑ S ∈ smallSets K X z l ((X:ℝ)^B), |∑ I ∈ preSift W z (modulus S), w I|

private theorem levelTotal_bound (W : Finset (Ideal (𝓞 K))) (X z : ℕ) (l B : ℝ)
    (w : Ideal (𝓞 K) → ℝ) :
    levelTotal W X z l B w ≤
      ∑ D ∈ smallModuli K X z l ((X:ℝ)^B), |∑ I ∈ preSift W z D, w I| := by
  have hi : Set.InjOn modulus (↑(smallSets K X z l ((X:ℝ)^B)) : Set (Finset (Ideal (𝓞 K)))) :=
    (modulus_injective K X z l).mono (fun _ h => (mem_filter.mp h).1)
  rw [smallModuli,sum_image hi]
  exact le_rfl

private theorem levelTotal_estimate (hn : 0<n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (a c B l : ℝ) (X z : ℕ) (hX : 1 < X)
    (hw : 0 < (window K n a c X).card) :
    let S := smallModuli K X z l ((X:ℝ)^B)
    let Win := window K n a c X
    let α := singularRatio K n θ (n-k)
    let U := euler (density n (n-k) θ) z
    let V := idealProduct K z
    levelTotal Win X z l B (discrepancy hn e b a c X) / scale (n-k) X ≤
      (∑ D ∈ S, |(∑ I ∈ preSift Win z D, multiplicity hn e b X I) - (X:ℝ)^(n-k)/D.absNorm*U|) / scale (n-k) X +
      |α| * ((∑ D ∈ S, |((preSift Win z D).card:ℝ) -
        MaynardIdealPreSieve.mainTerm K n a c X z D|) * (Real.log X/Win.card)) +
      ∑ D ∈ S, |U-α*V| * Real.log X / (D.absNorm:ℝ) := by
  intro S Win α U V
  have hx : (0:ℝ)<X := Nat.cast_pos.mpr (by omega)
  have hy : 0 < (Win.card:ℝ) := Nat.cast_pos.mpr hw
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hX)
  have hs : 0 < scale (n-k) X := div_pos (pow_pos hx _) hl
  refine (div_le_div_of_nonneg_right (levelTotal_bound ..) hs.le).trans ?_
  rw [sum_div, sum_div, sum_mul, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro D hD
  have hd := (smallModuli_spec hD).1
  have hd' : 0 < (D.absNorm:ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hd))
  unfold discrepancy
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  exact triangle (pow_pos hx (n-k)) hy hl hd' _ _ U V α

theorem levelTotal_arbitrarily_small (hn : 0<n) (hm2 : 2≤n-k)
    (e : RationalOrder n θ ≃ₐ[ℚ] K) (hθpos : 0<θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    {b : Fin (n-k) → Fin M} (ha : 0<a) (hac : a<c)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hB : 0<B) (hBm : B < ((n-k:ℕ):ℝ)) (l : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ᶠ X : ℕ in atTop,
      levelTotal (window K n a c X) X ⌊(X:ℝ)^τ⌋₊ l B (discrepancy hn e b a c X) / scale (n-k) X < ε := by
  have hBn : B < (n:ℝ) := hBm.trans_le (by exact_mod_cast Nat.sub_le n k)
  obtain ⟨κ₁,C₁,hκ₁,hC₁,hbox⟩ := truncated_box_estimate hn hm2 e hθpos hθ ha hac hband hB hBm
  obtain ⟨κ₂,C₂,hκ₂,hC₂,hwin⟩ := MaynardIdealPreSieve.truncated_window_estimate K hn ha hac hB hBn
  let α := singularRatio K n θ (n-k)
  let κ := min κ₁ κ₂
  have hκ : 0 < κ := lt_min hκ₁ hκ₂
  intro ε hε
  let η := ε/(4*(1+|α|))
  have hη : 0 < η := by unfold η; positivity
  let C := C₁+|α| * C₂
  have hC : 0 < C := by unfold C; positivity
  have ht : Tendsto (fun u : ℕ => C * ((1/2:ℝ)^u / (κ/u) * (1+B/(κ/u)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (truncation_limit κ B).const_mul C
  obtain ⟨u,hu'⟩ := eventually_atTop.mp ((eventually_ge_atTop (3:ℕ)).and
    (ht.eventually_lt_const (show (0:ℝ)<ε/8 by positivity)))
  have hu := (hu' u le_rfl).1
  have hu0 : (0:ℝ)<u := by exact_mod_cast (show 0<u by omega)
  have hsub : 0 < κ/(u:ℝ) := div_pos hκ hu0
  have hscale : η + |α| * η = ε/4 := by
    rw [← one_add_mul]
    unfold η
    field_simp
  have hnear : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ≤B := by
    exact (eventually_le_nhds hB).filter_mono nhdsWithin_le_nhds
  have hnarrow : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ < κ/(u:ℝ) :=
    (gt_mem_nhds hsub).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hnear,hnarrow] with τ hτ hτB hτu
  have hτ' : 0 < τ := hτ
  let j := ⌊κ/τ⌋₊
  have huj : u ≤ j := Nat.le_floor ((le_div_iff₀ hτ').mpr
    (by rw [mul_comm]; exact ((lt_div_iff₀ hu0).mp hτu).le))
  have hj : τ*(j:ℝ) ≤ κ := by
    rw [mul_comm]
    exact (le_div_iff₀ hτ').mp (Nat.floor_le (div_pos hκ hτ').le)
  have hj' : κ/((j:ℝ)+1) ≤ τ := (div_le_iff₀ (by positivity)).mpr (by
    rw [mul_comm]
    exact ((div_lt_iff₀ hτ').mp (Nat.lt_floor_add_one (κ/τ))).le)
  have hj0 : 0 < (j:ℝ) := hu0.trans_le (Nat.cast_le.mpr huj)
  have hlow : κ/(j:ℝ) / 2 ≤ τ := by
    rw [div_div]
    have hh : κ/((j:ℝ)*2) ≤ κ/((j:ℝ)+1) :=
      div_le_div_of_nonneg_left hκ.le (by positivity) (by
        have h1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1≤j by omega)
        linarith)
    exact hh.trans hj'
  have hleft := hbox j (hu.trans huj) τ hτ' hτB (hj.trans (min_le_left ..)) l η hη
  have hright := hwin j (hu.trans huj) τ hτ' hτB (hj.trans (min_le_right ..)) η hη
  have herr := matched_main_terms (by omega) hm2 (Nat.sub_le n k) hθpos hθ e hτ' hτB l
  filter_upwards [hleft,hright,herr.eventually_lt_const (show (0:ℝ)<ε/4 by positivity),
    eventually_gt_atTop (1:ℕ)] with X h₁ h₂ h₃ hX
  have hne : 0 < (window K n a c X).card := by
    have hz : 0 < X := by omega
    exact card_pos.mpr ⟨_, cellIdeal_mem hn e ha hac hband hz (fun _ => ⟨0,hz⟩)⟩
  refine lt_of_le_of_lt (levelTotal_estimate hn e b a c B l X _ hX hne) ?_
  have h₀ : C*((1/2:ℝ)^j/τ*(1+B/τ)) < ε/2 := by
    have hbound : C*((1/2:ℝ)^j/τ*(1+B/τ)) ≤
        4*(C*((1/2:ℝ)^j/(κ/j)*(1+B/(κ/j)))) := by
      have hk' := div_pos hκ hj0
      have hx := div_le_div_of_nonneg_left (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) j)
        (half_pos hk') hlow
      have hy := div_le_div_of_nonneg_left hB.le (half_pos hk') hlow
      rw [div_div_eq_mul_div] at hx hy
      rw [mul_comm B 2,mul_div_assoc] at hy
      have hyy : 1+B/τ ≤ 2*(1+B/(κ/j)) := by linarith only [hy]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul hx hyy (by positivity) (by positivity)) hC.le).trans_eq ?_
      ring
    exact hbound.trans_lt (by linarith only [(hu' j huj).2])
  have hα : 0 ≤ |α| := abs_nonneg _
  have h₂' := mul_le_mul_of_nonneg_left (h₂ l) hα
  refine lt_of_le_of_lt (add_le_add (add_le_add h₁ h₂') h₃.le) ?_
  unfold C at h₀
  rw [show C₁*(1/2:ℝ)^j/τ*(1+B/τ)+η + |α| * (C₂*(1/2:ℝ)^j/τ*(1+B/τ)+η) =
      (C₁+|α| * C₂) * ((1/2:ℝ)^j/τ*(1+B/τ)) + (η+|α| * η) by ring, hscale]
  linarith only [h₀]


noncomputable def divSum (X z : ℕ) (l B : ℝ) (g : Finset (Ideal (𝓞 K)) → ℝ)
    (I : Ideal (𝓞 K)) : ℝ :=
  if (primorial z).Coprime I.absNorm then
    ∑ S ∈ smallSets K X z l ((X:ℝ)^B) with modulus S ∣ I, g S
  else 0

theorem divSum_exchange (W : Finset (Ideal (𝓞 K))) (X z : ℕ) (l B : ℝ)
    (g : Finset (Ideal (𝓞 K)) → ℝ) (w : Ideal (𝓞 K) → ℝ) :
    ∑ I ∈ W, divSum X z l B g I * w I =
      ∑ S ∈ smallSets K X z l ((X:ℝ)^B), g S * ∑ I ∈ preSift W z (modulus S), w I := by
  simp only [preSift,sum_filter,mul_sum]
  rw [sum_comm (s:=smallSets K X z l ((X:ℝ)^B))]
  apply sum_congr rfl
  intro I _
  by_cases h : (primorial z).Coprime I.absNorm
  · rw [divSum, if_pos h, sum_filter, sum_mul]
    apply sum_congr rfl
    intro S hS
    by_cases hd : modulus S ∣ I
    · rw [if_pos hd,if_pos (And.intro h hd)]
    rw [if_neg hd,if_neg (fun e => hd e.2),zero_mul,mul_zero]
  rw [divSum, if_neg h, zero_mul]
  symm
  exact sum_eq_zero fun _ _ => by rw [if_neg (fun e => h e.1),mul_zero]

theorem divSum_bound (W : Finset (Ideal (𝓞 K))) (X z : ℕ) (l B : ℝ) {C : ℝ}
    {g : Finset (Ideal (𝓞 K)) → ℝ} (w : Ideal (𝓞 K) → ℝ)
    (hg : ∀ S ∈ smallSets K X z l ((X:ℝ)^B), |g S| ≤ C) :
    |∑ I ∈ W, divSum X z l B g I * w I| ≤ C * levelTotal W X z l B w := by
  rw [divSum_exchange,levelTotal,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum fun S hs => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hg S hs) (abs_nonneg _)


end RadicalTypeI
