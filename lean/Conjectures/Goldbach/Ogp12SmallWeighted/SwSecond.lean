import Conjectures.Goldbach.Ogp12SmallPrimes.EnergyBudget
import Conjectures.Goldbach.Ogp12SmallPrimes.MajorArcs
import Conjectures.Goldbach.Ogp12SmallPrimes.UniformBounds

/- The decomposition and energy comparison follow
   Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIEnergy. The count of matrices
   uses the boxes of Ogp12DiagonalWeighted.FormComposition. -/
namespace Ogp12WeightedUniform
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open Conjectures.Goldbach.Ogp12SmallPrimes_aux
open Finset Filter
open scoped Classical
noncomputable section

def UniformSecond (θ : ℝ) : Prop :=
  ∀ E j : ℕ, ∀ᶠ X : ℝ in atTop,
    ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E →
    ∀ c : ℕ → ℕ, ∑ q ∈ unitModuli X θ c, |secondSum 1 b X θ q (c q)| ≤
      X / Real.log X ^ j

lemma quad_count_one {b : ℕ} (hb : 1 ≤ b) :
    (canonicalQuadruples 1 b).card ≤ (33*b^4)^16 := by
  have hb₀ : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have hb₂ := pow_le_pow_right₀ hb₀ (show 2 ≤ 4 by decide)
  have hb₁ : (b:ℤ) ≤ (b:ℤ)^2 := le_self_pow₀ hb₀ (by decide : 2 ≠ 0)
  have hbox (B : ℤ) (hB : B ≤ 16*(b:ℤ)^4) : (matBox B).card ≤ (33*b^4)^4 := by
    have hs : (Icc (-B) B).card ≤ 33*b^4 := by
      rw [Int.card_Icc]
      have h₁ : (1:ℤ) ≤ (b:ℤ)^4 := one_le_pow₀ hb₀
      have h₂ : 33*(b:ℤ)^4 = ((33*b^4:ℕ):ℤ) := by push_cast; rfl
      omega
    unfold matBox
    apply card_image_le.trans
    simp only [card_product]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hs hs) (Nat.mul_le_mul hs hs)).trans_eq
      (by ring)
  have hred : (reducedForms 1 b).card ≤ (33*b^4)^4 := by
    unfold reducedForms
    apply (card_filter_le _ _).trans
    apply hbox
    simp only [Nat.cast_one, one_mul]
    linarith
  have hbig : 2*((b:ℤ)+b^2)*(2*((b:ℤ)+b^2)) ≤ 16*(b:ℤ)^4 := by
    have ht : 2*((b:ℤ)+b^2) ≤ 4*(b:ℤ)^2 := by linarith
    exact (mul_self_le_mul_self (by positivity) ht).trans_eq (by ring)
  unfold canonicalQuadruples
  apply (card_filter_le _ _).trans
  unfold reducedQuadruples
  apply (card_filter_le _ _).trans
  simp only [card_product, Nat.cast_one, one_mul, mul_one]
  have hsmall := hbox (2*((b:ℤ)+b^2)) (by linarith)
  exact (Nat.mul_le_mul hred (Nat.mul_le_mul hred (Nat.mul_le_mul hsmall
    (hbox _ hbig)))).trans_eq (by ring)

lemma quad_uniform_cost {b : ℕ} (hb : 1 ≤ b) {L K : ℝ} {E : ℕ}
    (hk : 0 ≤ K) (hbL : (b:ℝ) ≤ L^E) (hL : 33^16*(12*56^2*K+1) ≤ L) :
    ((canonicalQuadruples 1 b).card:ℝ) *
      (12 * ((56 * ((1:ℝ) * b) ^ 3) ^ 2) * K + 1) ≤ L ^ (E*70+1) := by
  have hcard : ((canonicalQuadruples 1 b).card:ℝ) ≤ (33*(b:ℝ)^4)^16 := by
    exact_mod_cast quad_count_one hb
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hcoeff : 12 * ((56 * ((1:ℝ) * b) ^ 3) ^ 2) * K + 1 ≤
      (12*56^2*K+1)*(b:ℝ)^6 := by
    rw [add_mul, one_mul]
    have hpow : (1:ℝ) ≤ (b:ℝ)^6 := one_le_pow₀ hb'
    linarith only [hpow]
  calc
    _ ≤ (33*(b:ℝ)^4)^16 * ((12*56^2*K+1)*(b:ℝ)^6) :=
      mul_le_mul hcard hcoeff (by positivity) (by positivity)
    _ = (b:ℝ)^70 * (33^16*(12*56^2*K+1)) := by ring
    _ ≤ (L^E)^70 * L :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hbL 70) hL (by positivity) (by positivity)
    _ = _ := by rw [pow_succ L (E*70), pow_mul]

lemma sp_second_alg (K j : ℕ) (C0 X L : ℝ) (hL : 0 < L) :
    C0 * X * (2 * L) ^ K * (L ^ 4 / L ^ (K + 4 + j)) +
      L ^ (K + 4 + j) * (X / L ^ (K + 4 + j + j)) =
      (C0 * (2 : ℝ) ^ K + 1) * (X / L ^ j) := by
  rw [mul_pow, pow_add L (K + 4 + j), pow_add L (K + 4), pow_add L K]
  set P2 : ℝ := (2 : ℝ) ^ K
  set L1 : ℝ := L ^ K
  set L4 : ℝ := L ^ 4
  set Lj : ℝ := L ^ j
  have hL1 : L1 ≠ 0 := by positivity
  have hL4 : L4 ≠ 0 := by positivity
  have hLj : Lj ≠ 0 := by positivity
  field_simp

theorem uniform_second_real {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (E : ℝ) :
    ∀ j : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E →
      ∀ c : ℕ → ℕ, ∑ q ∈ unitModuli X θ c, |secondSum 1 b X θ q (c q)| ≤
        X / Real.log X ^ j := by
  intro j
  let k := ⌈E⌉₊
  have hd := Uniform.disks_of_angular (Uniform.angular_of_inverse Uniform.inverse_family)
  have he := Ellipse.family_energy hθ hθ' hd E
  let J := k*70+1+j
  let m := energyExp + 4 + J
  filter_upwards [eventually_gt_atTop 1, log_large (1 + Real.log 4),
    log_large ((33 : ℝ)^16 * (12 * 56^2 * (2:ℝ)^energyExp + 1)),
    he (m+J)] with X hx hl hl' henergy
  intro b hb hbL c
  have ha : 0 < (1:ℕ) := Nat.one_pos
  have hab : Nat.Coprime 1 b := Nat.coprime_one_left b
  let C0 : ℝ := 12 * ((56 * ((1:ℝ) * b) ^ 3) ^ 2)
  let Nq := (canonicalQuadruples 1 b).card
  have hbLe : (b:ℝ) ≤ Real.log X ^ k := by
    have hl1 : 1 ≤ Real.log X := by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
    rw [← Real.rpow_natCast]
    exact hbL.trans (Real.rpow_le_rpow_of_exponent_le hl1 (Nat.le_ceil E))
  have hcost : (Nq:ℝ)*(C0*(2:ℝ)^energyExp+1) ≤ Real.log X^(k*70+1) :=
    quad_uniform_cost hb (by positivity : 0 ≤ (2:ℝ)^energyExp) hbLe hl'
  have hlog := Real.log_pos hx
  have hx' : 0 < X := by linarith
  have hu : 1 + Real.log (4 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) hx'.ne']; linarith
  have hu' : 0 ≤ 1 + Real.log (4 * X) := by linarith [Real.log_nonneg (show 1 ≤ 4 * X by linarith)]
  calc
    ∑ q ∈ unitModuli X θ c, |secondSum 1 b X θ q (c q)|
      ≤ ∑ q ∈ unitModuli X θ c, ∑ Q ∈ canonicalQuadruples 1 b, |bilinearQ 1 b Q X θ q (c q)| := by
        refine sum_le_sum fun q _ => ?_
        rw [secondSum_eq_bilinear ha hb hab hx.le]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Q hQ => ?_)
        obtain ⟨_, _, hA, hB, _⟩ := (mem_canonicalQuadruples ha hb).mp hQ
        have h1 : (1 : ℝ) ≤ ((autForm Q.1).card : ℝ) * ((autForm Q.2.1).card : ℝ) :=
          one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (autForm_card_pos hA))
            (Nat.one_le_cast.mpr (autForm_card_pos hB))
        rw [abs_mul, abs_of_pos (by positivity :
          0 < 1 / (((autForm Q.1).card : ℝ) * ((autForm Q.2.1).card : ℝ)))]
        exact mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ h1 (by positivity))
    _ = ∑ Q ∈ canonicalQuadruples 1 b, ∑ q ∈ unitModuli X θ c, |bilinearQ 1 b Q X θ q (c q)| :=
        sum_comm
    _ ≤ ∑ _Q ∈ canonicalQuadruples 1 b, (C0 * (2 : ℝ) ^ energyExp + 1) * (X / Real.log X ^ J) := by
        refine sum_le_sum fun Q hQ => ?_
        obtain ⟨hAcan, _, hA, hB, hs⟩ := (mem_canonicalQuadruples ha hb).mp hQ
        have hprim : IsPrimitiveForm Q.1 := (mem_filter.mp (canonicalForms_subset 1 b hAcan)).2
        obtain ⟨p, hp, hE⟩ := henergy b hb hbL trivial Q hA hprim hB hs c
        refine (bilinearQ_bound ha hb hab hQ hx.le
          (by positivity : 0 < Real.log X ^ m) hθ hθ' c p hp).trans ?_
        have hstep1 : C0 * X * (1 + Real.log (4 * X)) ^ energyExp * (Real.log X ^ 4 / Real.log X ^ m) +
            Real.log X ^ m * (∑ q ∈ unitModuli X θ c, ∑ w ∈ directionsQ 1 b Q X θ,
              energyQ 1 b Q X q (c q) w (p q w)) ≤
            C0 * X * (2 * Real.log X) ^ energyExp * (Real.log X ^ 4 / Real.log X ^ m) +
            Real.log X ^ m * (X / Real.log X ^ (m + J)) := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu' hu energyExp) (by positivity)
          · exact mul_le_mul_of_nonneg_left hE (by positivity)
        exact hstep1.trans_eq (sp_second_alg energyExp J C0 X (Real.log X) hlog)
    _ = (Nq : ℝ) * (C0 * (2 : ℝ) ^ energyExp + 1) * (X / Real.log X ^ J) := by
        rw [sum_const, nsmul_eq_mul]
        exact (mul_assoc (Nq : ℝ) (C0 * (2 : ℝ) ^ energyExp + 1) (X / Real.log X ^ J)).symm
    _ ≤ Real.log X^(k*70+1) * (X / Real.log X ^ J) :=
        mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = _ := by
        dsimp only [J]
        rw [pow_add (Real.log X) (k*70+1) j]
        field_simp

theorem uniform_second {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) : UniformSecond θ := by
  intro E
  simpa only [Real.rpow_natCast] using uniform_second_real hθ hθ' E

end
end Ogp12WeightedUniform
