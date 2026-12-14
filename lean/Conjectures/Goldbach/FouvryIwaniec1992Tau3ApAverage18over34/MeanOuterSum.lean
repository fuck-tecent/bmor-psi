import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.MeanOuterBound
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.MeanBasic
import Conjectures.Goldbach.HeathBrown1986Tau3Ap21over41.HBLarge
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.CubicFinal
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauPrincipal

/-!
Sum the pointwise estimates outside the central range, with the exact
normalization by the number of units. We first bound any subset of
moduli in the outer ranges, and then add the central band when present.
-/

noncomputable section
open Finset
namespace Dwork.Tau.Mean
namespace Outer

def gain (ε : ℝ) : ℝ := min ε (1 / 1000) / 4

lemma gain_pos {ε : ℝ} (he : 0 < ε) : 0 < gain ε := by
  unfold gain
  positivity

private lemma harmonic {X : ℕ} {η : ℝ} (hx : 1 ≤ (X : ℝ)) (hη : 0 < η) :
    (∑ q ∈ Icc 1 X, (q : ℝ)⁻¹) ≤ (1 + η⁻¹) * (X : ℝ) ^ η := by
  have h := harmonic_le_one_add_log X
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h.trans ((add_le_add (Real.one_le_rpow hx hη.le)
    (Real.log_le_rpow_div (by positivity) hη)).trans_eq (by ring))

theorem sum_outside (a : ℤ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Q u U v V w W : ℕ,
      3 ≤ X → (Q : ℝ) ≤ (X : ℝ) ^ (9 / 17 - ε) →
      u < U → v < V → w < W → U ≤ V → V ≤ W → U * V * W ≤ X →
      ∀ S ⊆ mods a Q, (∀ q ∈ S, (q : ℝ) ≤ (X : ℝ) ^ (51 / 100 : ℝ) ∨
        ¬ CoreBox X u U v V w W) →
      (∑ q ∈ S, err a q u U v V w W) ≤ C * (X : ℝ) ^ (1 - gain ε) := by
  let e := min ε (1 / 1000)
  have he₀ : 0 < e := by unfold e; positivity
  have he₁ : e ≤ ε := min_le_left _ _
  have he₂ : e ≤ 1 / 1000 := min_le_right _ _
  obtain ⟨C,hC,h⟩ := pointwise (principal_of_cubic cubic) small large_hb he₀ he₂
  refine ⟨C * (1 + (e / 4)⁻¹), by positivity, ?_⟩
  intro X Q u U v V w W hX hQ hu hv hw hUV hVW hprod S hS hout
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hQX : Q ≤ X := by
    have ht := hQ.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith : 9 / 17 - ε ≤ 1))
    rw [Real.rpow_one] at ht
    exact_mod_cast ht
  have hsub : S ⊆ Icc 1 X := by
    intro q hq
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp (hS hq)).1
    exact mem_Icc.mpr ⟨h₁,h₂.trans hQX⟩
  have hsum : (∑ q ∈ S, (q : ℝ)⁻¹) ≤ (1 + (e / 4)⁻¹) * (X : ℝ) ^ (e / 4) :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (harmonic hx (by positivity))
  calc
    _ ≤ ∑ q ∈ S, (C * (X : ℝ) ^ (1 - e / 2)) * (q : ℝ)⁻¹ := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hmem,hcop⟩ := mem_filter.mp (hS hq)
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hmem
      have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hlo
      have hqX : (q : ℝ) ≤ (X : ℝ) ^ (9 / 17 - e) :=
        (show (q : ℝ) ≤ Q by exact_mod_cast hhi).trans
          (hQ.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith)))
      rw [← div_eq_mul_inv, err]
      apply abs_dev_le hlo
      intro b hb
      rw [le_div_iff₀ hq₀, mul_comm]
      exact h X q u U v V w W hX hlo hqX hu hv hw hUV hVW hprod (hout q hq)
        (res a q) b (res_coprime hlo hcop) hb
    _ ≤ C * (X : ℝ) ^ (1 - e / 2) * ((1 + (e / 4)⁻¹) * (X : ℝ) ^ (e / 4)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      have hpow : (X : ℝ) ^ (1 - gain ε) =
          (X : ℝ) ^ (1 - e / 2) * (X : ℝ) ^ (e / 4) := by
        rw [← Real.rpow_add (by positivity), show gain ε = e / 4 from rfl]
        congr 1
        ring
      rw [hpow]
      ring

/-- The band estimate and the outer estimates together cover all moduli
for nonempty boxes whose upper endpoints are ordered. -/
lemma ordered {a : ℤ} {ε δ : ℝ} (he : 0 < ε) (hard : HardRange a ε δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Q u U v V w W : ℕ,
      3 ≤ X → 1 ≤ Q → (Q : ℝ) ≤ (X : ℝ) ^ (9 / 17 - ε) →
      u < U → v < V → w < W → U ≤ V → V ≤ W → U * V * W ≤ X →
      (∑ q ∈ mods a Q, err a q u U v V w W) ≤ C * (X : ℝ) ^ (1 - min δ (gain ε)) := by
  obtain ⟨C,hC,hc⟩ := sum_outside a he
  obtain ⟨B,hB,hb⟩ := hard
  refine ⟨C + B, by positivity, ?_⟩
  intro X Q u U v V w W hX hQ hQX hu hv hw hUV hVW hprod
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hs := hc X Q u U v V w W hX hQX hu hv hw hUV hVW hprod
  classical
  let T := (mods a Q).filter (fun q : ℕ => CoreBox X u U v V w W ∧
    (X : ℝ) ^ (51 / 100 : ℝ) < q)
  let R := mods a Q \ T
  have hT : T ⊆ mods a Q := filter_subset _ _
  have hR : R ⊆ mods a Q := sdiff_subset
  have hR' : ∀ q ∈ R, (q : ℝ) ≤ (X : ℝ) ^ (51 / 100 : ℝ) ∨ ¬ CoreBox X u U v V w W := by
    intro q hq
    by_cases hcore : CoreBox X u U v V w W
    · exact Or.inl (le_of_not_gt fun hgt => (mem_sdiff.mp hq).2
        (mem_filter.mpr ⟨hR hq,hcore,hgt⟩))
    · exact Or.inr hcore
  have hT' : (∑ q ∈ T, err a q u U v V w W) ≤ B * (X : ℝ) ^ (1 - δ) := by
    by_cases hcore : CoreBox X u U v V w W
    · have ht : T = band a X Q := by simp [T, band, hcore]
      rw [ht]
      exact hb X Q u U v V w W hX hQ hQX hcore
    · have ht : T = ∅ := by simp [T, hcore]
      rw [ht, sum_empty]
      positivity
  rw [← sum_sdiff hT, add_mul]
  exact add_le_add ((hs R hR hR').trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
        (sub_le_sub_left (min_le_right _ _) _)) hC.le))
    (hT'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
      (sub_le_sub_left (min_le_left _ _) _)) hB.le))

end Outer

private lemma swap12 (a : ℤ) (q u U v V w W : ℕ) :
    err a q u U v V w W = err a q v V u U w W := by
  unfold err
  exact congrArg (fun f => |dev a q f|) (funext fun b => N_swap q b _ _ _)

private lemma swap23 (a : ℤ) (q u U v V w W : ℕ) :
    err a q u U v V w W = err a q u U w W v V := by
  unfold err
  exact congrArg (fun f => |dev a q f|) (funext fun b => N_swap' q b _ _ _)

/-- Transfer from the central range to arbitrary boxes, including empty
intervals. The choice of the order follows the exact permutation
identities for N in the previous pointwise estimates. -/
theorem meanBox_of_hard {a : ℤ} {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (hard : HardRange a ε δ) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 8 ∧ MeanBox a (9 / 17 - ε) σ := by
  obtain ⟨C,hC,h⟩ := Outer.ordered he hard
  have hg := Outer.gain_pos he
  have hg' : Outer.gain ε ≤ 1 / 8 := by
    unfold Outer.gain
    linarith only [min_le_right ε (1 / 1000)]
  refine ⟨min δ (Outer.gain ε), by positivity, (min_le_right _ _).trans hg', C,hC,?_⟩
  intro X Q u U v V w W hX hQ hQX hprod
  let B := C * (X : ℝ) ^ (1 - min δ (Outer.gain ε))
  have hB : 0 ≤ B := by unfold B; positivity
  have aux (u U v V w W : ℕ) (hUV : U ≤ V) (hVW : V ≤ W) (hp : U * V * W ≤ X) :
      (∑ q ∈ mods a Q, err a q u U v V w W) ≤ B := by
    by_cases hu : u < U
    case neg => simpa [err, dev, N, Ioc_eq_empty_of_le (le_of_not_gt hu)] using hB
    by_cases hv : v < V
    case neg => simpa [err, dev, N, Ioc_eq_empty_of_le (le_of_not_gt hv)] using hB
    by_cases hw : w < W
    case neg => simpa [err, dev, N, Ioc_eq_empty_of_le (le_of_not_gt hw)] using hB
    exact h X Q u U v V w W hX hQ hQX hu hv hw hUV hVW hp
  have two (u U v V w W : ℕ) (hUV : U ≤ V) (hp : U * V * W ≤ X) :
      (∑ q ∈ mods a Q, err a q u U v V w W) ≤ B := by
    rcases le_total V W with hVW | hWV
    · exact aux _ _ _ _ _ _ hUV hVW hp
    simp_rw [swap23 a _ u U v V w W]
    rw [mul_right_comm] at hp
    rcases le_total U W with hUW | hWU
    · exact aux _ _ _ _ _ _ hUW hWV hp
    simp_rw [swap12 a _ u U w W v V]
    rw [mul_comm U W] at hp
    exact aux _ _ _ _ _ _ hWU hUV hp
  rcases le_total U V with hUV | hVU
  · exact two _ _ _ _ _ _ hUV hprod
  simp_rw [swap12 a _ u U v V w W]
  rw [mul_comm U V] at hprod
  exact two _ _ _ _ _ _ hVU hprod

end Dwork.Tau.Mean
