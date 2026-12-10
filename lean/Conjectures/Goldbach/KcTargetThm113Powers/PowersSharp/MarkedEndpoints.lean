import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.DyadicEnergy

open Finset KcThm26 KcThm26.MinRed
noncomputable section
open Classical
namespace GoldbachPowers113.Endpoint

/-- The sharp Λ-endpoint estimate with the concrete source mark and coefficient conventions. -/
theorem marked_endpoints :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {H k m j Y M B M₁ M₂ N₁ N₂ : ℕ} {ζ C : ℝ}
      {lam : ℕ → ℝ} {α β : ℕ → ℂ},
      4 ≤ H → 1 ≤ k → 0 < M → M₂ ≤ 2*M → N₂ ≤ 2*B →
      (∀ i j : Fin k, i ≠ j → Disjoint (markSet H k lam i) (markSet H k lam j)) →
      0 < lam 1 → (∀ i : Fin k, lam 1 ≤ lam ((i:ℕ)+1)) → 0 < Vmass H k lam →
      let L := Real.log (H:ℝ)
      let z := Real.exp (L^ζ)
      let I_M := (Ioc M₁ M₂).filter (fun m => (m=1 ∨ z<(m.minFac:ℝ)) ∧ m.Coprime H)
      let I_N := Ioc N₁ N₂
      let κ := (m.factorial:ℝ)^k/(Vmass H k lam)^m
      let D := 2^j
      2 ≤ z → z ≤ 2*(M:ℝ) → z ≤ 2*(B:ℝ) →
      (∀ n ∈ I_N, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → z < p) →
      (∀ m, ‖α m‖ ≤ L^(C/2)) → (∀ n, ‖β n‖ ≤ L^(C/2)) →
      (∑ g ∈ range H, κ * ∑ s ∈ fiber H D Y M B g (marked H k m lam),
        ‖endpointWeight I_M I_N (fun a => star (α a)) β s‖^2) ≤
      K*((D:ℝ)*Y*M*B)*L^(2*C-2*ζ)*shellMass H k m lam Y j := by
  obtain ⟨K,hK,hbase⟩ := fiber_endpoint_energy
  refine ⟨max K 1,le_max_right ..,?_⟩
  intro H k m j Y M B M₁ M₂ N₁ N₂ ζ C lam α β hH hk hM hM₂ hN₂ hd hl hdlam hV
  intro L z I_M I_N κ D hz hzM hzB hb hα hβ
  have hL : 0 < L := lt_trans zero_lt_one (one_lt_log_of_four_le hH)
  have hκ : 0 ≤ κ := div_nonneg (by positivity) (pow_nonneg hV.le _)
  have hco : ∀ c, marked H k m lam c → H.Coprime c := fun _ hc =>
    (prodCard_props hd hk hl hdlam hc).2.1.symm
  have hrough : ∀ a ∈ I_M, 0 < a ∧ a ≤ 2*M ∧ H.Coprime a ∧
      ∀ p : ℕ, p.Prime → p ∣ a → z < p := by
    intro a ha
    obtain ⟨ha',hr,hcop⟩ := mem_filter.mp ha
    obtain ⟨hal,hau⟩ := mem_Ioc.mp ha'
    refine ⟨by omega,hau.trans hM₂,hcop.symm,?_⟩
    intro p hp hp'
    rcases hr with rfl | hr
    · exact False.elim (hp.ne_one (Nat.dvd_one.mp hp'))
    exact hr.trans_le (by exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hp')
  have hW : ∀ a ∈ I_M, ∀ b ∈ I_N, ‖star (α a)*β b‖ ≤ L^C := by
    intro a _ b _
    rw [norm_mul,norm_star]
    calc ‖α a‖ * ‖β b‖ ≤ L^(C/2)*L^(C/2) :=
          mul_le_mul (hα a) (hβ b) (norm_nonneg _) (Real.rpow_nonneg hL.le _)
         _ = L^C := by rw [← Real.rpow_add hL]; congr 1; ring
  have h := hbase H D Y M B z (L^C) (marked H k m lam) I_M I_N
    (fun a => star (α a)) β hM hz hzM hzB (Real.rpow_nonneg hL.le _) hrough
    (fun n hn => ⟨by have := (mem_Ioc.mp hn).1; omega,(mem_Ioc.mp hn).2.trans hN₂⟩) hb hco hW
  have he : (L^C)^2 / (Real.log z)^2 = L^(2*C-2*ζ) := by
    dsimp only [z]; rw [Real.log_exp,Real.rpow_sub hL]
    congr 1
    all_goals rw [← Real.rpow_natCast,← Real.rpow_mul hL.le]; push_cast; ring_nf
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left h hκ).trans
  change κ * (K * (L^C)^2 * ((D*Y*M:ℕ):ℝ) * B / (Real.log z)^2 *
    ∑ c ∈ window j Y (marked H k m lam), 1/(c:ℝ)) ≤ _
  let S := ∑ c ∈ window j Y (marked H k m lam), 1/(c:ℝ)
  have hmass : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  change κ*(K*(L^C)^2*((D*Y*M:ℕ):ℝ)*B/(Real.log z)^2*S) ≤
    max K 1*((D:ℝ)*Y*M*B)*L^(2*C-2*ζ)*(κ*S)
  push_cast
  calc _ = K*((D:ℝ)*Y*M*B)*((L^C)^2/(Real.log z)^2)*(κ*S) := by ring
       _ ≤ _ := by rw [he]; gcongr; exact le_max_left ..

end GoldbachPowers113.Endpoint
