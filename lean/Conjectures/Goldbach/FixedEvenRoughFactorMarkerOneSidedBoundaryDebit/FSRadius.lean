import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.FSSelberg
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.FactorSimplexModel
/- Adapted from Conjectures/Goldbach/ChenG3SwitchedUpper.lean, goldbach-proofs,
   with the signed Selberg decomposition from WangExcluded.  See the original
   files for credits and Apache-2.0 licensing. -/
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology
open ChenG3SwitchedUpper
namespace PrimeSimplex
noncomputable section


def universalFactor : ℝ := ∏' p : Nat.Primes, c2Factor p
def divisorFactor (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
lemma divisor_one_le (N : ℕ) : 1 ≤ divisorFactor N := by
  apply ChenG3SwitchedUpper.prod_one_le_real
  intro p hp
  have h : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact (one_le_div (by linarith)).2 (by linarith)



lemma uf_pos : 0 < universalFactor := c2_pos

def radius (γ : ℝ) (N : ℕ) : ℕ := ⌊(N:ℝ) ^ γ⌋₊

lemma large_G {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (1-δ)^2 * γ / 2 * Real.log (N:ℝ) / (universalFactor * divisorFactor N) ≤
        selbergG N (radius γ N) := by
  obtain ⟨Y,_,hY⟩ := exists_cutoff_c2_approx hδ hδ'
  change (1-δ)/universalFactor ≤ _ at hY
  let P := ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, p
  have hg := (tendsto_rpow_atTop (mul_pos hδ hγ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hg.eventually (eventually_ge_atTop (2 * (P:ℝ))), eventually_ge_atTop 2]
    with N hP hN heven
  change 2 * (P:ℝ) ≤ (N:ℝ)^(δ*γ) at hP
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hN₀ : (0:ℝ) < N := by linarith
  have hlog := Real.log_pos hN'
  let pY := ∏ p ∈ (Finset.Icc 3 Y).filter (fun p => p.Prime ∧ ¬ p ∣ N), p
  have hpY : 0 < pY := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
  have hp' : (0:ℝ) < pY := by exact_mod_cast hpY
  have hsub : pY ≤ P := by
    apply Nat.le_of_dvd
    · exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
    · apply Finset.prod_dvd_prod_of_subset
      intro p hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2.1⟩
  let z := (N:ℝ)^((1-δ)*γ)
  have hz : 1 ≤ z := Real.one_le_rpow hN'.le (mul_nonneg (by linarith) hγ.le)
  have hz' : 0 < z := by linarith
  have hp1 : 1 ≤ (pY:ℝ) := by exact_mod_cast hpY
  have hR : z * (pY:ℝ) ≤ (radius γ N:ℝ) := by
    have hR₁ := Nat.lt_floor_add_one ((N:ℝ)^γ)
    have hR₂ : z * (2 * (pY:ℝ)) ≤ (N:ℝ)^γ := by
      calc
        _ ≤ z * ((N:ℝ)^(δ*γ)) :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
            (show (pY:ℝ) ≤ P by exact_mod_cast hsub) (by norm_num : (0:ℝ) ≤ 2)).trans hP) hz'.le
        _ = _ := by unfold z; rw [← Real.rpow_add hN₀]; ring_nf
    unfold radius
    linarith [one_le_mul_of_one_le_of_one_le hz hp1]
  have hR' : pY ≤ radius γ N := by
    have hr := (le_mul_of_one_le_left hp'.le hz).trans hR
    exact_mod_cast hr
  have hG := selbergG_lower_bound heven (by omega) (Y := Y) hR'
  have hinv : (∏ p ∈ N.primeFactors.filter (2 < ·), (((p:ℝ)-2)/((p:ℝ)-1))) = (divisorFactor N)⁻¹ := by
    unfold divisorFactor
    rw [← Finset.prod_inv_distrib]
    simp [inv_div]
  rw [hinv] at hG
  have hlog' : (1-δ)*γ * Real.log (N:ℝ) ≤ Real.log ((radius γ N:ℝ)/(pY:ℝ)) := by
    rw [← Real.log_rpow hN₀]
    exact Real.log_le_log hz' ((le_div_iff₀ hp').mpr hR)
  have hd : 0 < divisorFactor N := zero_lt_one.trans_le (divisor_one_le _)
  have hu := uf_pos
  have hδ₁ := sub_pos.mpr hδ'
  apply le_trans _ hG
  rw [show (1-δ)^2 * γ / 2 * Real.log (N:ℝ) / (universalFactor * divisorFactor N) =
      1/2 * ((1-δ)/universalFactor) * (divisorFactor N)⁻¹ *
        ((1-δ)*γ * Real.log (N:ℝ)) by field_simp]
  have hh := (show 0 < ((1-δ)/universalFactor) by positivity).trans_le hY
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY
    (by norm_num)) (by positivity)) hlog' (by positivity) (by positivity)

lemma const_factor : Boundary.constant = universalFactor := by
  have hs : Function.mulSupport Boundary.euler ⊆ {p | Nat.Prime p} := by
    intro p hp
    change Boundary.euler p ≠ 1 at hp
    by_contra hn
    have h : ¬p.Prime := hn
    simp [Boundary.euler,h] at hp
  unfold Boundary.constant universalFactor
  rw [←tprod_subtype_eq_of_mulSupport_subset hs]
  apply tprod_congr
  intro p
  have h : Nat.Prime p.val := p.property
  simp [Boundary.euler,c2Factor,h]

lemma series_eq (x : ℕ) : series (2*x) = 2*universalFactor*divisorFactor (2*x) := by
  rw [←const_factor]
  rfl

lemma main_coeff {C : ℝ} (hC : 4 < C) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1/4 ∧
      ∀ᶠ x : ℕ in atTop, Real.log (2*(x:ℝ)) / series (2*x) ≤
        C * selbergG (2*x) (radius γ (2*x)) := by
  have hC0 : 0 < C := by linarith
  have hi : 1/C < 1/4 := one_div_lt_one_div_of_lt (by norm_num) hC
  obtain ⟨γ,hγ,hγ'⟩ := exists_between hi
  have hγ0 : 0 < γ := lt_trans (by positivity : (0:ℝ)<1/C) hγ
  let η := (γ - 1/C)/(2*γ)
  have hη : 0 < η := div_pos (sub_pos.mpr hγ) (by positivity)
  have hη' : η < 1 := by
    rw [show η = _ from rfl,div_lt_iff₀ (by positivity : 0<2*γ)]
    linarith [show 0 < (1:ℝ)/C by positivity]
  have hfit : 1 ≤ C * ((1-η)^2 * γ) := by
    rw [mul_comm,←div_le_iff₀ hC0]
    have hh : η*(2*γ) = γ-1/C := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hh,mul_nonneg (sq_nonneg η) hγ0.le]
  refine ⟨γ,hγ0,hγ',?_⟩
  have ht : Tendsto (fun x : ℕ => 2*x) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by decide : (0:ℕ)<2)) tendsto_id
  filter_upwards [ht.eventually (large_G hγ0 hη hη'),eventually_ge_atTop 1] with x hh hx
  have hG := hh (even_two_mul x)
  have hx' : 0 ≤ Real.log (2*(x:ℝ)) := Real.log_nonneg (by exact_mod_cast
    (show 1 ≤ 2*x by omega))
  have hu := uf_pos
  have hd : 0 < divisorFactor (2*x) := zero_lt_one.trans_le (divisor_one_le _)
  push_cast at hG
  apply le_trans _ (mul_le_mul_of_nonneg_left hG hC0.le)
  rw [series_eq]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hfit hx']
end
end PrimeSimplex
