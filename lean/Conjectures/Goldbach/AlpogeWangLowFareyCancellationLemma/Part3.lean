import Mathlib
import Conjectures.Goldbach.AlpogeWangLowFareyDispersionLargeGcd
import Conjectures.Goldbach.AlpogeWangLowFareyOffcenterSaving
import Conjectures.Goldbach.AlpogeWangLowFareyPlancherelShift
import Conjectures.Goldbach.AlpogeWangLowFareyRamanujanArcEnergy
import Conjectures.Goldbach.AlpogeWangLowFareyScaledPoisson
import Conjectures.Goldbach.AlpogeWangLowFareyWeightedArcError
import Conjectures.Goldbach.AlpogeWangLowFareyZeroFrequencyDiagonal
import Conjectures.Goldbach.AlpogeWangLowFareyZeroModeLargeGcd
import Conjectures.Goldbach.AlpogeWangLowFareyZeroModeSubtraction
import Conjectures.Goldbach.AlpogeWangLowFareyCancellationLemma.Part1
import Conjectures.Goldbach.AlpogeWangLowFareyCancellationLemma.Part2

namespace AlpogeWangLowFareyCancel

open Finset MeasureTheory Set Filter Topology
open scoped BigOperators

noncomputable section

lemma major_arc_poisson_approx {X lo hi D B K_off : ℝ}
    (hX : 2 ≤ X) (hlo : 0 < lo) (_hlo_hi : lo ≤ hi) (hD : 1 ≤ D) (hB : 0 ≤ B) (hK_off : 0 ≤ K_off)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ⊤ ψ) (hsupp : Function.support ψ ⊆ Set.Icc lo hi)
    {γ : ℕ → ℂ}
    (hγ : ∀ d ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ)), ‖γ d‖ ≤ B)
    (q b : ℕ) (β : ℝ) (hq : 1 ≤ q) (hb : b ∈ reduced q)
    (hoff : ∀ d ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ)),
      let tail := fun ell : ℤ =>
        if ell * (q : ℤ) = (b : ℤ) * (d : ℤ) then 0
        else ‖FT (fun x => (ψ x : ℂ)) (X * ((ell : ℝ) / (d : ℝ) - (b : ℝ) / (q : ℝ) - β))‖
      Summable tail ∧ (X / (d : ℝ)) * (∑' ell : ℤ, tail ell) ≤ K_off * X ^ (-(5 : ℝ))) :
    let N := Finset.Icc 1 ⌊hi * X⌋₊
    let Dset : Finset ℕ := (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ))
    let T := fun α : ℝ => ∑ n ∈ N,
      (∑ d ∈ Dset.filter (fun d => d ∣ n), γ d) * (ψ ((n : ℝ) / X) : ℂ) * e ((n : ℝ) * α)
    ‖T ((b : ℝ) / (q : ℝ) + β) -
      (∑ d ∈ Dset.filter (q ∣ ·), γ d / (d : ℂ)) * (X : ℂ) *
        FT (fun x => (ψ x : ℂ)) (-X * β)‖ ≤
      2 * D * B * (K_off * X ^ (-(5 : ℝ))) := by
  intro N Dset T
  have hX0 : 0 < X := by linarith
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hcop : b.Coprime q := (Finset.mem_filter.mp hb).2
  let ψC : ℝ → ℂ := fun x => (ψ x : ℂ)
  have hψC : ContDiff ℝ ⊤ ψC := Complex.ofRealCLM.contDiff.comp hψ
  have hsuppC : Function.support ψC ⊆ Set.Icc lo hi := by
    intro x hx
    exact hsupp (Function.mem_support.mpr fun h0 => hx (by simp [ψC, h0]))
  have hcsC : HasCompactSupport ψC :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsuppC
  let α : ℝ := (b : ℝ) / (q : ℝ) + β
  -- Swap `n ∈ N` and `d ∈ Dset` in `T α`
  have hT_swap : T α = ∑ d ∈ Dset, γ d * ∑ n ∈ N.filter (d ∣ ·), ψC ((n : ℝ) / X) * e ((n : ℝ) * α) := by
    have h1 : ∀ n ∈ N,
        (∑ d ∈ Dset.filter (fun d => d ∣ n), γ d) * ψC ((n : ℝ) / X) * e ((n : ℝ) * α) =
        ∑ d ∈ Dset, if d ∣ n then γ d * (ψC ((n : ℝ) / X) * e ((n : ℝ) * α)) else 0 := by
      intro n _
      rw [Finset.sum_filter, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d _
      split_ifs <;> simp [mul_assoc]
    dsimp only [T]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum, Finset.sum_filter]
  -- Rewrite the main model as a sum over `d ∈ Dset`
  have hV_sum :
      (∑ d ∈ Dset.filter (q ∣ ·), γ d / (d : ℂ)) * (X : ℂ) * FT ψC (-X * β) =
      ∑ d ∈ Dset, γ d *
        (((X / (d : ℝ) : ℝ) : ℂ) * (if q ∣ d then FT ψC (-X * β) else 0)) := by
    rw [Finset.sum_filter, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro d _
    split_ifs
    · push_cast; ring
    · simp
  -- Bound each `d ∈ Dset` via `AlpogeWangLowFareyScaledPoisson` and `hoff`
  have hper_d : ∀ d ∈ Dset,
      ‖(∑ n ∈ N.filter (d ∣ ·), ψC ((n : ℝ) / X) * e ((n : ℝ) * α)) -
        ((X / (d : ℝ) : ℝ) : ℂ) * (if q ∣ d then FT ψC (-X * β) else 0)‖ ≤
      K_off * X ^ (-(5 : ℝ)) := by
    intro d hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hdr_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    -- Express the finite sum over `N.filter (d ∣ ·)` as `∑' u : ℤ, ψC (d * u / X) * e (d * u * α)`
    have htsum_u :
        (∑ n ∈ N.filter (d ∣ ·), ψC ((n : ℝ) / X) * e ((n : ℝ) * α)) =
        ∑' u : ℤ, ψC ((d : ℝ) * (u : ℝ) / X) * e ((d : ℝ) * (u : ℝ) * α) := by
      let U : Finset ℤ := Finset.Icc (1 : ℤ) ((⌊hi * X⌋₊ / d : ℕ) : ℤ)
      have hzero : ∀ u : ℤ, u ∉ U → ψC ((d : ℝ) * (u : ℝ) / X) * e ((d : ℝ) * (u : ℝ) * α) = 0 := by
        intro u hu
        have hψ0 : ψ ((d : ℝ) * (u : ℝ) / X) = 0 := by
          by_contra hne
          have hmem := hsupp (Function.mem_support.mpr hne)
          have hlo1 : lo * X ≤ (d : ℝ) * (u : ℝ) := (le_div_iff₀ hX0).mp hmem.1
          have hhi1 : (d : ℝ) * (u : ℝ) ≤ hi * X := (div_le_iff₀ hX0).mp hmem.2
          have hu_pos : (1 : ℤ) ≤ u := by
            have : (0 : ℝ) < (u : ℝ) := by nlinarith [mul_pos hlo hX0]
            have : (0 : ℤ) < u := by exact_mod_cast this
            omega
          have hu_le : u ≤ ((⌊hi * X⌋₊ / d : ℕ) : ℤ) := by
            have hu_nat : d * u.toNat ≤ ⌊hi * X⌋₊ := by
              rw [Nat.le_floor_iff (by linarith [mul_pos hlo hX0] : 0 ≤ hi * X)]
              have hc : ((d * u.toNat : ℕ) : ℝ) = (d : ℝ) * (u : ℝ) := by
                have : ((u.toNat : ℕ) : ℤ) = u := Int.toNat_of_nonneg (by omega)
                push_cast; rw [show (u.toNat : ℝ) = (u : ℝ) by exact_mod_cast this]
              linarith
            have hdiv : u.toNat ≤ ⌊hi * X⌋₊ / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rwa [mul_comm])
            omega
          exact hu (Finset.mem_Icc.mpr ⟨hu_pos, hu_le⟩)
        simp [ψC, hψ0]
      rw [tsum_eq_sum hzero]
      symm
      refine Finset.sum_bij (fun u _ => d * u.toNat) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [U, Finset.mem_Icc] at hu
        simp only [N, Finset.mem_filter, Finset.mem_Icc]
        have hu1 : 1 ≤ u.toNat := by omega
        have hu2 : u.toNat ≤ ⌊hi * X⌋₊ / d := by omega
        exact ⟨⟨Nat.mul_pos hd_pos hu1,
          (Nat.mul_le_mul_left d hu2).trans (Nat.mul_div_le ⌊hi * X⌋₊ d)⟩, dvd_mul_right d _⟩
      · intro u₁ h₁ u₂ h₂ heq
        simp only [U, Finset.mem_Icc] at h₁ h₂
        have hnat : u₁.toNat = u₂.toNat := Nat.eq_of_mul_eq_mul_left hd_pos heq
        omega
      · intro n hn
        simp only [N, Finset.mem_filter, Finset.mem_Icc] at hn
        refine ⟨((n / d : ℕ) : ℤ), ?_, ?_⟩
        · simp only [U, Finset.mem_Icc]
          exact ⟨by exact_mod_cast Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) hd_pos,
            by exact_mod_cast Nat.div_le_div_right hn.1.2⟩
        · rw [Int.toNat_natCast]
          exact Nat.mul_div_cancel' hn.2
      · intro u hu
        simp only [U, Finset.mem_Icc] at hu
        have hc : ((d * u.toNat : ℕ) : ℝ) = (d : ℝ) * (u : ℝ) := by
          have : ((u.toNat : ℕ) : ℤ) = u := Int.toNat_of_nonneg (by omega)
          push_cast; rw [show (u.toNat : ℝ) = (u : ℝ) by exact_mod_cast this]
        rw [hc]
    obtain ⟨hsum_ell, hpois⟩ :=
      Conjectures.Goldbach.AlpogeWangLowFareyScaledPoisson ψC hψC hcsC X (d : ℝ) hX0 hdr_pos α
    change Summable (fun ell : ℤ => FT ψC (X * ((ell : ℝ) / (d : ℝ) - α))) at hsum_ell
    change (∑' u : ℤ, ψC ((d : ℝ) * (u : ℝ) / X) * e ((d : ℝ) * (u : ℝ) * α)) =
      ((X / (d : ℝ) : ℝ) : ℂ) * ∑' ell : ℤ, FT ψC (X * ((ell : ℝ) / (d : ℝ) - α)) at hpois
    rw [htsum_u, hpois, ← mul_sub]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hX0.le hdr_pos.le)]
    let g : ℤ → ℂ := fun ell => FT ψC (X * ((ell : ℝ) / (d : ℝ) - α))
    have hg_arg : ∀ ell : ℤ,
        X * ((ell : ℝ) / (d : ℝ) - α) = X * ((ell : ℝ) / (d : ℝ) - (b : ℝ) / (q : ℝ) - β) := by
      intro ell; dsimp only [α]; ring
    obtain ⟨htail_sum, htail_le⟩ := hoff d hd
    have hdiff_le :
        ‖(∑' ell : ℤ, g ell) - (if q ∣ d then FT ψC (-X * β) else 0)‖ ≤
        ∑' ell : ℤ, if ell * (q : ℤ) = (b : ℤ) * (d : ℤ) then 0
          else ‖FT ψC (X * ((ell : ℝ) / (d : ℝ) - (b : ℝ) / (q : ℝ) - β))‖ := by
      by_cases hqd : q ∣ d
      · simp only [hqd, ↓reduceIte]
        let ell₀ : ℤ := (b : ℤ) * ((d / q : ℕ) : ℤ)
        have hell_iff : ∀ ell : ℤ, ell * (q : ℤ) = (b : ℤ) * (d : ℤ) ↔ ell = ell₀ := by
          intro ell
          have hbd : (b : ℤ) * (d : ℤ) = ell₀ * (q : ℤ) := by
            dsimp only [ell₀]
            have h1 : ((d / q : ℕ) : ℤ) * (q : ℤ) = (d : ℤ) := by
              exact_mod_cast Nat.div_mul_cancel hqd
            rw [mul_assoc, h1]
          rw [hbd]
          exact ⟨fun h => mul_right_cancel₀ (by exact_mod_cast (by omega : q ≠ 0)) h,
            fun h => by rw [h]⟩
        have hg0 : g ell₀ = FT ψC (-X * β) := by
          dsimp only [g, α]
          congr 1
          have hmul : ((d / q : ℕ) : ℝ) * (q : ℝ) = (d : ℝ) := by
            exact_mod_cast Nat.div_mul_cancel hqd
          have hell_r : (ell₀ : ℝ) = (b : ℝ) * ((d / q : ℕ) : ℝ) := by
            dsimp only [ell₀]; push_cast; rfl
          rw [hell_r]
          have hfrac : (b : ℝ) * ((d / q : ℕ) : ℝ) / (d : ℝ) = (b : ℝ) / (q : ℝ) := by
            rw [div_eq_div_iff hdr_pos.ne' hqr.ne']
            calc
              (b : ℝ) * ((d / q : ℕ) : ℝ) * (q : ℝ) = (b : ℝ) * (((d / q : ℕ) : ℝ) * (q : ℝ)) := by ring
              _ = (b : ℝ) * (d : ℝ) := by rw [hmul]
          rw [hfrac]; ring
        let c_fn : ℤ → ℂ := fun ell => if ell = ell₀ then g ell₀ else 0
        let o_fn : ℤ → ℂ := fun ell => if ell = ell₀ then 0 else g ell
        have hc_sum : Summable c_fn := by
          refine summable_of_ne_finset_zero (s := {ell₀}) ?_
          intro ell hne
          simp only [Finset.mem_singleton] at hne
          dsimp only [c_fn]
          simp only [hne, ↓reduceIte]
        have hc_tsum : ∑' ell : ℤ, c_fn ell = g ell₀ := by
          rw [tsum_eq_single ell₀ (fun ell hne => by dsimp only [c_fn]; simp only [hne, ↓reduceIte])]
          dsimp only [c_fn]
          simp
        have ho_eq : o_fn = fun ell => g ell - c_fn ell := by
          ext ell
          by_cases h : ell = ell₀
          · subst h; simp [o_fn, c_fn]
          · simp [o_fn, c_fn, h]
        have ho_sum : Summable o_fn := ho_eq ▸ hsum_ell.sub hc_sum
        have hsub_tsum : (∑' ell : ℤ, g ell) - g ell₀ = ∑' ell : ℤ, o_fn ell := by
          rw [← hc_tsum, ← hsum_ell.tsum_sub hc_sum, ho_eq]
        rw [← hg0, hsub_tsum]
        have hnorm_eq : (fun ell : ℤ => ‖o_fn ell‖) = fun ell : ℤ =>
            if ell * (q : ℤ) = (b : ℤ) * (d : ℤ) then 0
            else ‖FT ψC (X * ((ell : ℝ) / (d : ℝ) - (b : ℝ) / (q : ℝ) - β))‖ := by
          ext ell
          dsimp only [o_fn, g]
          by_cases h : ell = ell₀
          · have h' : ell * (q : ℤ) = (b : ℤ) * (d : ℤ) := (hell_iff ell).mpr h
            simp only [h', ↓reduceIte]
            simp only [h, ↓reduceIte, norm_zero]
          · have h' : ell * (q : ℤ) ≠ (b : ℤ) * (d : ℤ) := fun he => h ((hell_iff ell).mp he)
            simp only [h', ↓reduceIte]
            simp only [h, ↓reduceIte, hg_arg ell]
        have ho_norm_sum : Summable (fun ell : ℤ => ‖o_fn ell‖) := hnorm_eq ▸ htail_sum
        exact (norm_tsum_le_tsum_norm ho_norm_sum).trans_eq (congrArg tsum hnorm_eq)
      · simp only [hqd, ↓reduceIte, sub_zero]
        have hno : ∀ ell : ℤ, ell * (q : ℤ) ≠ (b : ℤ) * (d : ℤ) := by
          intro ell heq
          have hdvd_z : (q : ℤ) ∣ ((b * d : ℕ) : ℤ) := ⟨ell, by push_cast; linarith⟩
          have hdvd_n : q ∣ b * d := Int.natCast_dvd_natCast.mp hdvd_z
          exact hqd (hcop.symm.dvd_of_dvd_mul_left hdvd_n)
        have hnorm_eq : (fun ell : ℤ => ‖g ell‖) = fun ell : ℤ =>
            if ell * (q : ℤ) = (b : ℤ) * (d : ℤ) then 0
            else ‖FT ψC (X * ((ell : ℝ) / (d : ℝ) - (b : ℝ) / (q : ℝ) - β))‖ := by
          ext ell
          dsimp only [g]
          simp only [hno ell, ↓reduceIte, hg_arg ell]
        have hg_norm_sum : Summable (fun ell : ℤ => ‖g ell‖) := hnorm_eq ▸ htail_sum
        exact (norm_tsum_le_tsum_norm hg_norm_sum).trans_eq (congrArg tsum hnorm_eq)
    exact (mul_le_mul_of_nonneg_left hdiff_le (div_nonneg hX0.le hdr_pos.le)).trans htail_le
  -- Combine over `d ∈ Dset`
  rw [hT_swap, hV_sum, ← Finset.sum_sub_distrib]
  have hcardD : (Dset.card : ℝ) ≤ 2 * D := by
    have h1 : Dset.card ≤ ⌊2 * D⌋₊ := by
      have hsub := Finset.filter_subset (fun d : ℕ => D < (d : ℝ)) (Finset.Icc 1 ⌊2 * D⌋₊)
      exact (Finset.card_le_card hsub).trans_eq (by simp [Nat.card_Icc])
    exact (by exact_mod_cast h1 : (Dset.card : ℝ) ≤ (⌊2 * D⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  calc
    ‖∑ d ∈ Dset,
        (γ d * ∑ n ∈ N.filter (d ∣ ·), ψC ((n : ℝ) / X) * e ((n : ℝ) * α) -
         γ d * (((X / (d : ℝ) : ℝ) : ℂ) * (if q ∣ d then FT ψC (-X * β) else 0)))‖
        ≤ ∑ d ∈ Dset, ‖γ d * ((∑ n ∈ N.filter (d ∣ ·), ψC ((n : ℝ) / X) * e ((n : ℝ) * α)) -
            ((X / (d : ℝ) : ℝ) : ℂ) * (if q ∣ d then FT ψC (-X * β) else 0))‖ := by
          refine (norm_sum_le _ _).trans_eq ?_
          apply Finset.sum_congr rfl; intro d _; rw [mul_sub]
    _ ≤ ∑ _d ∈ Dset, (B * (K_off * X ^ (-(5 : ℝ)))) := by
          apply Finset.sum_le_sum; intro d hd
          rw [norm_mul]
          exact mul_le_mul (hγ d hd) (hper_d d hd) (norm_nonneg _) hB
    _ = (Dset.card : ℝ) * (B * (K_off * X ^ (-(5 : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * D) * (B * (K_off * X ^ (-(5 : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcardD
            (mul_nonneg hB (mul_nonneg hK_off (Real.rpow_nonneg hX0.le _)))
    _ = 2 * D * B * (K_off * X ^ (-(5 : ℝ))) := by ring

lemma major_arc_set_and_integral {X r H_arc E_arc R_arc : ℝ}
    (hX : 0 < X) (hr : 0 < r) (hH : 0 ≤ H_arc) (hE : 0 ≤ E_arc) (hR : 0 ≤ R_arc)
    (Q₀ : ℕ) (hQ₀ : 1 ≤ Q₀) (hr_sep : 2 * r < 1 / (Q₀ : ℝ) ^ 2)
    (N : Finset ℕ) (c : ℕ → ℂ) (w : ℤ → ℝ) (hw : ∀ f, 0 ≤ w f ∧ w (-f) = w f)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ⊤ ψ) (hcs : HasCompactSupport ψ)
    (z : ℕ → ℂ)
    (hW_nn : ∀ α : ℝ, 0 ≤ (∑ f ∈ Finset.Icc (-Int.floor X) (Int.floor X), (w f : ℂ) * e ((f : ℝ) * α)).re)
    (hF_int : Integrable (fun β : ℝ => X ^ 2 * ‖FT (fun x => (ψ x : ℂ)) (-X * β)‖ ^ 2))
    (harc : ∀ q ∈ Finset.Icc 1 Q₀, ∀ b ∈ reduced q, ∀ β ∈ Set.Icc (-r) r,
      ‖z q * (X : ℂ) * FT (fun x => (ψ x : ℂ)) (-X * β)‖ ≤ H_arc ∧
      ‖(∑ n ∈ N, c n * e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + β))) -
        z q * (X : ℂ) * FT (fun x => (ψ x : ℂ)) (-X * β)‖ ≤ E_arc)
    (htail : ∀ q ∈ Finset.Icc 1 Q₀,
      (∫ β in (Set.Icc (-r) r)ᶜ, ‖z q * (X : ℂ) * FT (fun x => (ψ x : ℂ)) (-X * β)‖ ^ 2) ≤ R_arc) :
    let S := Finset.Icc (-Int.floor X) (Int.floor X)
    let W := fun α : ℝ => (∑ f ∈ S, (w f : ℂ) * e ((f : ℝ) * α)).re
    let mass := ∑ f ∈ S, w f
    let T := fun α : ℝ => ∑ n ∈ N, c n * e ((n : ℝ) * α)
    let corr := fun f : ℤ => ∫ y : ℝ, ψ y * ψ (y + (f : ℝ) / X)
    let L : Set ℝ := Set.Icc (0 : ℝ) r ∪ Set.Icc (1 - r) 1 ∪
      ⋃ p ∈ (Finset.Icc 2 Q₀).sigma reduced,
        Set.Icc ((p.2 : ℝ) / (p.1 : ℝ) - r) ((p.2 : ℝ) / (p.1 : ℝ) + r)
    let Z : ℝ := (∑ f ∈ S, (w f : ℂ) * ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
      (∑ q ∈ Finset.Icc 1 Q₀, ramanujan q f * (‖z q‖ ^ 2 : ℂ))).re
    MeasurableSet L ∧ L ⊆ Set.Icc (0 : ℝ) 1 ∧
      |(∫ α in L, W α * ‖T α‖ ^ 2) - Z| ≤
        (Q₀ : ℝ) ^ 2 * mass * (2 * r * E_arc * (2 * H_arc + E_arc) + R_arc) := by
  intro S W mass T corr L Z
  have hQ0_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀
  have hQ0_ge1 : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ₀
  have hr_half : 2 * r < 1 / (Q₀ : ℝ) := by
    have hsq : (Q₀ : ℝ) ≤ (Q₀ : ℝ) ^ 2 := by nlinarith
    exact hr_sep.trans_le (one_div_le_one_div_of_le hQ0_pos hsq)
  have hr_lt_half : r < 1 / 2 := by
    have h1 : 1 / (Q₀ : ℝ) ≤ 1 := div_le_one_of_le₀ hQ0_ge1 hQ0_pos.le
    linarith
  let arc : (q : ℕ) × ℕ → Set ℝ := fun p =>
    Set.Icc ((p.2 : ℝ) / (p.1 : ℝ) - r) ((p.2 : ℝ) / (p.1 : ℝ) + r)
  let P2 : Finset ((q : ℕ) × ℕ) := (Finset.Icc 2 Q₀).sigma reduced
  -- 1. Measurability of `L`
  have hL_meas : MeasurableSet L :=
    (measurableSet_Icc.union measurableSet_Icc).union
      (Finset.measurableSet_biUnion P2 fun _ _ => measurableSet_Icc)
  -- 2. Bounds on centers of `P2`
  have hP2_bounds : ∀ p ∈ P2, r < (p.2 : ℝ) / (p.1 : ℝ) - r ∧ (p.2 : ℝ) / (p.1 : ℝ) + r < 1 - r := by
    intro p hp
    simp only [P2, Finset.mem_sigma, Finset.mem_Icc, reduced, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨⟨hq2, hqQ⟩, hb_lt, hcop⟩ := hp
    have hb_pos : 1 ≤ p.2 := by
      by_contra h0
      have hb0 : p.2 = 0 := by omega
      rw [hb0, Nat.coprime_zero_left] at hcop
      omega
    have hq_pos : (0 : ℝ) < (p.1 : ℝ) := by positivity
    have hq_le : (p.1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hqQ
    have hlo1 : 1 / (Q₀ : ℝ) ≤ (p.2 : ℝ) / (p.1 : ℝ) := by
      have h1 : (1 : ℝ) / (p.1 : ℝ) ≤ (p.2 : ℝ) / (p.1 : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hb_pos) hq_pos.le
      exact (one_div_le_one_div_of_le hq_pos hq_le).trans h1
    have hhi1 : (p.2 : ℝ) / (p.1 : ℝ) ≤ 1 - 1 / (Q₀ : ℝ) := by
      have hb_le : (p.2 : ℝ) ≤ (p.1 : ℝ) - 1 := by
        have : p.2 + 1 ≤ p.1 := hb_lt
        have : (p.2 : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast this
        linarith
      have h1 : (p.2 : ℝ) / (p.1 : ℝ) ≤ 1 - 1 / (p.1 : ℝ) := by
        rw [div_le_iff₀ hq_pos]
        have : (1 - 1 / (p.1 : ℝ)) * (p.1 : ℝ) = (p.1 : ℝ) - 1 := by field_simp
        linarith
      have h2 : 1 / (Q₀ : ℝ) ≤ 1 / (p.1 : ℝ) := one_div_le_one_div_of_le hq_pos hq_le
      linarith
    exact ⟨by linarith, by linarith⟩
  -- 3. `L ⊆ Icc 0 1`
  have hL_sub : L ⊆ Set.Icc (0 : ℝ) 1 := by
    intro α hα
    rcases hα with (h0 | h1) | h2
    · exact ⟨h0.1, h0.2.trans (by linarith)⟩
    · exact ⟨by linarith [h1.1], h1.2⟩
    · simp only [Set.mem_iUnion] at h2
      obtain ⟨p, hp, hmem⟩ := h2
      have hpb := hP2_bounds p hp
      exact ⟨by linarith [hmem.1, hpb.1], by linarith [hmem.2, hpb.2]⟩
  -- 4. Disjointness of all pieces of `L`
  have hdisj01 : Disjoint (Set.Icc (0 : ℝ) r) (Set.Icc (1 - r) 1) := by
    rw [Set.disjoint_left]; intro α h1 h2; linarith [h1.2, h2.1]
  have hdisj02 : Disjoint (Set.Icc (0 : ℝ) r ∪ Set.Icc (1 - r) 1) (⋃ p ∈ P2, arc p) := by
    rw [Set.disjoint_left]; intro α h1 h2
    simp only [Set.mem_iUnion] at h2
    obtain ⟨p, hp, hmem⟩ := h2
    have hpb := hP2_bounds p hp
    rcases h1 with h0 | h1'
    · linarith [h0.2, hmem.1, hpb.1]
    · linarith [h1'.1, hmem.2, hpb.2]
  have hpair2 : (↑P2 : Set ((q : ℕ) × ℕ)).PairwiseDisjoint arc := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro α h1 h2
    simp only [Finset.mem_coe, P2, Finset.mem_sigma, Finset.mem_Icc, reduced, Finset.mem_filter,
      Finset.mem_range] at hp₁ hp₂
    have hq1_pos : (0 : ℝ) < (p₁.1 : ℝ) := by exact_mod_cast (by omega : 0 < p₁.1)
    have hq2_pos : (0 : ℝ) < (p₂.1 : ℝ) := by exact_mod_cast (by omega : 0 < p₂.1)
    have hdet_ne : (p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ) ≠ 0 := by
      intro h0
      have hmul : p₁.2 * p₂.1 = p₂.2 * p₁.1 := by omega
      have h12 : p₁.1 ∣ p₂.1 := hp₁.2.2.symm.dvd_of_dvd_mul_left ⟨p₂.2, by linarith⟩
      have h21 : p₂.1 ∣ p₁.1 := hp₂.2.2.symm.dvd_of_dvd_mul_left ⟨p₁.2, by linarith⟩
      have hqeq : p₁.1 = p₂.1 := Nat.dvd_antisymm h12 h21
      have hbeq : p₁.2 = p₂.2 := by
        rw [hqeq] at hmul
        exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
      cases p₁; cases p₂; simp only at hqeq hbeq; subst hqeq; subst hbeq; exact hne rfl
    have habs_ge1 : (1 : ℝ) ≤ |((p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ) : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |(p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ)| :=
        Int.one_le_abs hdet_ne
      exact_mod_cast h1
    have hdiff_eq : |(p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)| =
        |((p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ) : ℝ)| / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) := by
      have h1 : (p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ) =
          (((p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ) : ℝ)) / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) := by
        push_cast; field_simp
      rw [h1, abs_div, abs_of_pos (mul_pos hq1_pos hq2_pos)]
    have hqprod : (p₁.1 : ℝ) * (p₂.1 : ℝ) ≤ (Q₀ : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul (by exact_mod_cast hp₁.1.2) (by exact_mod_cast hp₂.1.2) hq2_pos.le hQ0_pos.le
    have hsep : 1 / (Q₀ : ℝ) ^ 2 ≤ |(p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)| := by
      rw [hdiff_eq]
      exact (one_div_le_one_div_of_le (mul_pos hq1_pos hq2_pos) hqprod).trans
        (div_le_div_of_nonneg_right habs_ge1 (mul_pos hq1_pos hq2_pos).le)
    have hclose : |(p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)| ≤ 2 * r := by
      rw [abs_le]
      exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
    linarith
  -- 5. Continuity of `W`, `T`, and `f := fun α => W α * ‖T α‖^2`
  have hW_cont : Continuous W := by
    dsimp only [W]
    refine Complex.continuous_re.comp (continuous_finset_sum' S _ fun f _ => ?_)
    exact continuous_const.mul
      (continuous_cexp_ofReal_mul_I (continuous_const.mul (continuous_const.mul continuous_id)))
  have hT_cont : Continuous T := by
    dsimp only [T]
    refine continuous_finset_sum' N _ fun n _ => ?_
    exact continuous_const.mul
      (continuous_cexp_ofReal_mul_I (continuous_const.mul (continuous_const.mul continuous_id)))
  let f_int : ℝ → ℝ := fun α => W α * ‖T α‖ ^ 2
  have hf_cont : Continuous f_int := hW_cont.mul (hT_cont.norm.pow 2)
  have hf_per : ∀ α : ℝ, f_int (α + 1) = f_int α := by
    intro α
    dsimp only [f_int, W, T]
    have h1 := W_periodic (Int.floor X) w α 1
    have h2 := T_periodic N c α 1
    push_cast at h1 h2
    rw [h1, h2]
  -- 6. Split `∫ α in L, f_int α` into sum over `q ∈ Icc 1 Q₀, b ∈ reduced q` of `∫ β in Icc (-r) r, f_int (b/q + β)`
  have hL_int :
      (∫ α in L, f_int α) =
      ∑ q ∈ Finset.Icc 1 Q₀, ∑ b ∈ reduced q,
        ∫ β in Set.Icc (-r) r, f_int ((b : ℝ) / (q : ℝ) + β) := by
    have hL2_meas : MeasurableSet (⋃ p ∈ P2, arc p) :=
      Finset.measurableSet_biUnion P2 fun _ _ => measurableSet_Icc
    have hint_L2 : IntegrableOn f_int (⋃ p ∈ P2, arc p) :=
      hf_cont.continuousOn.integrableOn_Icc.mono_set (fun α hα => hL_sub (Or.inr hα))
    have hint_0 : IntegrableOn f_int (Set.Icc (0 : ℝ) r) := hf_cont.continuousOn.integrableOn_Icc
    have hint_1 : IntegrableOn f_int (Set.Icc (1 - r) 1) := hf_cont.continuousOn.integrableOn_Icc
    have hsplit1 : (∫ α in L, f_int α) =
        (∫ α in Set.Icc (0 : ℝ) r, f_int α) + (∫ α in Set.Icc (1 - r) 1, f_int α) +
        (∫ α in ⋃ p ∈ P2, arc p, f_int α) := by
      dsimp only [L]
      rw [setIntegral_union hdisj02 hL2_meas (hint_0.union hint_1) hint_L2,
        setIntegral_union hdisj01 measurableSet_Icc hint_0 hint_1]
    have hq1_int :
        (∫ α in Set.Icc (0 : ℝ) r, f_int α) + (∫ α in Set.Icc (1 - r) 1, f_int α) =
        ∫ β in Set.Icc (-r) r, f_int ((0 : ℝ) / (1 : ℝ) + β) := by
      have h1 : (∫ α in Set.Icc (1 - r) 1, f_int α) = ∫ β in Set.Icc (-r) 0, f_int β := by
        rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : 1 - r ≤ 1),
          ← intervalIntegral.integral_of_le (by linarith : -r ≤ 0)]
        have hcomp := intervalIntegral.integral_comp_add_right f_int (1 : ℝ) (a := -r) (b := 0)
        have hshift : -r + 1 = 1 - r := by ring
        have hzero : (0 : ℝ) + 1 = 1 := by ring
        rw [hshift, hzero] at hcomp
        rw [← hcomp]
        exact intervalIntegral.integral_congr fun β _ => hf_per β
      rw [h1, add_comm, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -r ≤ 0),
        ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ r),
        ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
        intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable (-r) 0) (hf_cont.intervalIntegrable 0 r)]
      exact intervalIntegral.integral_congr fun β _ => by simp
    have hL2_sum : (∫ α in ⋃ p ∈ P2, arc p, f_int α) =
        ∑ q ∈ Finset.Icc 2 Q₀, ∑ b ∈ reduced q,
          ∫ β in Set.Icc (-r) r, f_int ((b : ℝ) / (q : ℝ) + β) := by
      rw [integral_biUnion_finset P2 (fun _ _ => measurableSet_Icc) hpair2
            (fun p _ => hf_cont.continuousOn.integrableOn_Icc),
          Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro q _
      apply Finset.sum_congr rfl; intro b _
      dsimp only [arc]
      rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : (b : ℝ) / (q : ℝ) - r ≤ (b : ℝ) / (q : ℝ) + r),
        ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
      have hcomp := intervalIntegral.integral_comp_add_left f_int ((b : ℝ) / (q : ℝ)) (a := -r) (b := r)
      have hl : (b : ℝ) / (q : ℝ) + -r = (b : ℝ) / (q : ℝ) - r := by ring
      rw [hl] at hcomp
      exact hcomp.symm
    have hIcc1 : Finset.Icc 1 Q₀ = insert 1 (Finset.Icc 2 Q₀) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hred1 : reduced 1 = {0} := by
      ext b; simp only [reduced, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hb, _⟩; omega
      · rintro rfl; exact ⟨by omega, Nat.coprime_one_right 0⟩
    rw [hsplit1, hq1_int, hL2_sum, hIcc1, Finset.sum_insert (by simp), hred1, Finset.sum_singleton]
    simp
  -- 7. Express `Z` as sum of full-line integrals via `RamanujanArcEnergy` + `PlancherelShift`
  let ψC : ℝ → ℂ := fun x => (ψ x : ℂ)
  have hψC : ContDiff ℝ ⊤ ψC := Complex.ofRealCLM.contDiff.comp hψ
  have hcsC : HasCompactSupport ψC := hcs.comp_left Complex.ofReal_zero
  have hZ_eq :
      Z = ∑ q ∈ Finset.Icc 1 Q₀, ∑ b ∈ reduced q,
        ∫ β : ℝ, W ((b : ℝ) / (q : ℝ) + β) * ‖z q * (X : ℂ) * FT ψC (-X * β)‖ ^ 2 := by
    let F_c : ℝ → ℂ := fun β => ((X ^ 2 * ‖FT ψC (-X * β)‖ ^ 2 : ℝ) : ℂ)
    have hF_c_int : Integrable F_c := hF_int.ofReal
    have hK_eq : ∀ f ∈ S,
        (∫ β : ℝ, e ((f : ℝ) * β) * F_c β) = (X : ℂ) * ((corr f : ℝ) : ℂ) := by
      intro f _
      have hp := Conjectures.Goldbach.AlpogeWangLowFareyPlancherelShift ψC hψC hcsC X hX f
      dsimp only [F_c]
      rw [show (∫ β : ℝ, e ((f : ℝ) * β) * ((X ^ 2 * ‖FT ψC (-X * β)‖ ^ 2 : ℝ) : ℂ)) =
            (X : ℂ) * (∫ y : ℝ, ψC y * star (ψC (y + (f : ℝ) / X))) from hp]
      congr 1
      have hreal : (fun y : ℝ => ψC y * star (ψC (y + (f : ℝ) / X))) =
          fun y : ℝ => ((ψ y * ψ (y + (f : ℝ) / X) : ℝ) : ℂ) := by
        ext y; simp [ψC, Complex.ofReal_mul]
      rw [hreal]
      exact integral_ofReal (f := fun y => ψ y * ψ (y + (f : ℝ) / X))
    have hram := Conjectures.Goldbach.AlpogeWangLowFareyRamanujanArcEnergy
      Q₀ S (fun f => (w f : ℂ)) z F_c (fun f => (X : ℂ) * ((corr f : ℝ) : ℂ)) hF_c_int hK_eq
    have hnorm_sq : ∀ q β,
        ‖z q * (X : ℂ) * FT ψC (-X * β)‖ ^ 2 = ‖z q‖ ^ 2 * (X ^ 2 * ‖FT ψC (-X * β)‖ ^ 2) := by
      intro q β
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hX.le]
      ring
    have hlhs_cast :
        (((∑ q ∈ Finset.Icc 1 Q₀, ∑ b ∈ reduced q,
          ∫ β : ℝ, W ((b : ℝ) / (q : ℝ) + β) * ‖z q * (X : ℂ) * FT ψC (-X * β)‖ ^ 2 : ℝ)) : ℂ) =
        ∑ q ∈ Finset.Icc 1 Q₀, (‖z q‖ ^ 2 : ℂ) *
          ∑ b ∈ reduced q,
            ∫ β : ℝ, (∑ f ∈ S, (w f : ℂ) * e ((f : ℝ) * ((b : ℝ) / (q : ℝ) + β))) * F_c β := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl; intro q _
      rw [Complex.ofReal_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      rw [← integral_const_mul]
      have h1 : (((∫ β : ℝ, W ((b : ℝ) / (q : ℝ) + β) * ‖z q * (X : ℂ) * FT ψC (-X * β)‖ ^ 2 : ℝ)) : ℂ) =
          ∫ β : ℝ, ((W ((b : ℝ) / (q : ℝ) + β) * ‖z q * (X : ℂ) * FT ψC (-X * β)‖ ^ 2 : ℝ) : ℂ) :=
        (integral_ofReal (f := fun β => W ((b : ℝ) / (q : ℝ) + β) * ‖z q * (X : ℂ) * FT ψC (-X * β)‖ ^ 2)).symm
      rw [h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun β => ?_)
      dsimp only
      rw [hnorm_sq, Complex.ofReal_mul, Complex.ofReal_mul, W_ofReal_eq_sum (Int.floor X) w (fun f => (hw f).2)]
      dsimp only [F_c]
      push_cast; ring
    have heq_c :
        (((∑ q ∈ Finset.Icc 1 Q₀, ∑ b ∈ reduced q,
          ∫ β : ℝ, W ((b : ℝ) / (q : ℝ) + β) * ‖z q * (X : ℂ) * FT ψC (-X * β)‖ ^ 2 : ℝ)) : ℂ) =
        ∑ f ∈ S, (w f : ℂ) * ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
          (∑ q ∈ Finset.Icc 1 Q₀, ramanujan q f * (‖z q‖ ^ 2 : ℂ)) :=
      hlhs_cast.trans hram
    have hre := congrArg Complex.re heq_c
    simpa only [Complex.ofReal_re, Z] using hre.symm
  -- 8. Apply `AlpogeWangLowFareyWeightedArcError` on each `(q, b)` and sum!
  have hmass_nn : 0 ≤ mass := Finset.sum_nonneg fun f _ => (hw f).1
  have hFT_cont : Continuous (fun β : ℝ => FT ψC (-X * β)) := by
    have hFT_c : Continuous (FT ψC) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        continuous_inner (hψC.continuous.integrable_of_hasCompactSupport hcsC)
    exact hFT_c.comp (continuous_const.mul continuous_id)
  have hper_arc : ∀ q ∈ Finset.Icc 1 Q₀, ∀ b ∈ reduced q,
      |(∫ β in Set.Icc (-r) r, W ((b : ℝ) / (q : ℝ) + β) * ‖T ((b : ℝ) / (q : ℝ) + β)‖ ^ 2) -
       (∫ β : ℝ, W ((b : ℝ) / (q : ℝ) + β) * ‖z q * (X : ℂ) * FT ψC (-X * β)‖ ^ 2)| ≤
      mass * (2 * r * E_arc * (2 * H_arc + E_arc) + R_arc) := by
    intro q hq b hb
    have hV_int : Integrable (fun β : ℝ => ‖z q * (X : ℂ) * FT ψC (-X * β)‖ ^ 2) := by
      have heq : (fun β : ℝ => ‖z q * (X : ℂ) * FT ψC (-X * β)‖ ^ 2) =
          fun β : ℝ => ‖z q‖ ^ 2 * (X ^ 2 * ‖FT ψC (-X * β)‖ ^ 2) := by
        ext β; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hX.le]; ring
      rw [heq]; exact hF_int.const_mul _
    exact Conjectures.Goldbach.AlpogeWangLowFareyWeightedArcError
      (fun β => T ((b : ℝ) / (q : ℝ) + β))
      (fun β => z q * (X : ℂ) * FT ψC (-X * β))
      (fun β => W ((b : ℝ) / (q : ℝ) + β))
      r mass H_arc E_arc R_arc hr.le hmass_nn hH hE hR
      (hT_cont.comp (continuous_const.add continuous_id))
      (continuous_const.mul hFT_cont)
      (hW_cont.comp (continuous_const.add continuous_id))
      hV_int
      (fun β => ⟨hW_nn _, W_le_mass (Int.floor X) w (fun f => (hw f).1) _⟩)
      (harc q hq b hb)
      (htail q hq)
  have hnum_arcs : (∑ q ∈ Finset.Icc 1 Q₀, ((reduced q).card : ℝ)) ≤ (Q₀ : ℝ) ^ 2 := by
    calc
      ∑ q ∈ Finset.Icc 1 Q₀, ((reduced q).card : ℝ)
          ≤ ∑ _q ∈ Finset.Icc 1 Q₀, (Q₀ : ℝ) := by
            apply Finset.sum_le_sum; intro q hq
            have h1 : (reduced q).card ≤ q :=
              (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range q)
            have h2 : q ≤ Q₀ := (Finset.mem_Icc.mp hq).2
            exact_mod_cast h1.trans h2
      _ = ((Finset.Icc 1 Q₀).card : ℝ) * (Q₀ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Q₀ : ℝ) ^ 2 := by simp [Nat.card_Icc, sq]
  refine ⟨hL_meas, hL_sub, ?_⟩
  rw [hL_int, hZ_eq, ← Finset.sum_sub_distrib]
  have hinner_sub : ∀ q ∈ Finset.Icc 1 Q₀,
      (∑ b ∈ reduced q, ∫ β in Set.Icc (-r) r, f_int ((b : ℝ) / (q : ℝ) + β)) -
      (∑ b ∈ reduced q, ∫ β : ℝ, W ((b : ℝ) / (q : ℝ) + β) * ‖z q * (X : ℂ) * FT ψC (-X * β)‖ ^ 2) =
      ∑ b ∈ reduced q,
        ((∫ β in Set.Icc (-r) r, W ((b : ℝ) / (q : ℝ) + β) * ‖T ((b : ℝ) / (q : ℝ) + β)‖ ^ 2) -
         (∫ β : ℝ, W ((b : ℝ) / (q : ℝ) + β) * ‖z q * (X : ℂ) * FT ψC (-X * β)‖ ^ 2)) := by
    intro q _; rw [← Finset.sum_sub_distrib]
  have hstep_abs :
      |∑ q ∈ Finset.Icc 1 Q₀,
          ((∑ b ∈ reduced q, ∫ β in Set.Icc (-r) r, f_int ((b : ℝ) / (q : ℝ) + β)) -
           (∑ b ∈ reduced q, ∫ β : ℝ, W ((b : ℝ) / (q : ℝ) + β) * ‖z q * (X : ℂ) * FT ψC (-X * β)‖ ^ 2))| ≤
      ∑ q ∈ Finset.Icc 1 Q₀, ∑ b ∈ reduced q,
        |(∫ β in Set.Icc (-r) r, W ((b : ℝ) / (q : ℝ) + β) * ‖T ((b : ℝ) / (q : ℝ) + β)‖ ^ 2) -
         (∫ β : ℝ, W ((b : ℝ) / (q : ℝ) + β) * ‖z q * (X : ℂ) * FT ψC (-X * β)‖ ^ 2)| := by
    calc
      _ ≤ ∑ q ∈ Finset.Icc 1 Q₀,
            |(∑ b ∈ reduced q, ∫ β in Set.Icc (-r) r, f_int ((b : ℝ) / (q : ℝ) + β)) -
             (∑ b ∈ reduced q, ∫ β : ℝ, W ((b : ℝ) / (q : ℝ) + β) * ‖z q * (X : ℂ) * FT ψC (-X * β)‖ ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 Q₀, ∑ b ∈ reduced q,
            |(∫ β in Set.Icc (-r) r, W ((b : ℝ) / (q : ℝ) + β) * ‖T ((b : ℝ) / (q : ℝ) + β)‖ ^ 2) -
             (∫ β : ℝ, W ((b : ℝ) / (q : ℝ) + β) * ‖z q * (X : ℂ) * FT ψC (-X * β)‖ ^ 2)| := by
          apply Finset.sum_le_sum; intro q hq
          rw [hinner_sub q hq]
          exact Finset.abs_sum_le_sum_abs _ _
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q₀, ∑ _b ∈ reduced q,
          (mass * (2 * r * E_arc * (2 * H_arc + E_arc) + R_arc)) :=
        hstep_abs.trans (Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun b hb => hper_arc q hq b hb)
    _ = (∑ q ∈ Finset.Icc 1 Q₀, ((reduced q).card : ℝ)) *
          (mass * (2 * r * E_arc * (2 * H_arc + E_arc) + R_arc)) := by
        have hconst : ∀ q ∈ Finset.Icc 1 Q₀,
            (∑ _b ∈ reduced q, (mass * (2 * r * E_arc * (2 * H_arc + E_arc) + R_arc))) =
            ((reduced q).card : ℝ) * (mass * (2 * r * E_arc * (2 * H_arc + E_arc) + R_arc)) :=
          fun q _ => by rw [Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
    _ ≤ (Q₀ : ℝ) ^ 2 * (mass * (2 * r * E_arc * (2 * H_arc + E_arc) + R_arc)) :=
        mul_le_mul_of_nonneg_right hnum_arcs (by positivity)
    _ = (Q₀ : ℝ) ^ 2 * mass * (2 * r * E_arc * (2 * H_arc + E_arc) + R_arc) := by ring

lemma ramanujan_zero (q : ℕ) : ramanujan q 0 = (q.totient : ℂ) := by
  unfold ramanujan reduced
  have h1 : ∀ b ∈ (Finset.range q).filter (Nat.Coprime · q),
      e (((0 : ℤ) : ℝ) * (b : ℝ) / (q : ℝ)) = 1 := fun _ _ => by simp [e]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext b
  simp only [Finset.mem_filter, Nat.coprime_comm]

lemma abs_corr_le {X lo hi M0 : ℝ} (hlo : lo ≤ hi) (hM0 : 0 ≤ M0)
    {ψ : ℝ → ℝ} (_hψ : Continuous ψ) (hsupp : Function.support ψ ⊆ Set.Icc lo hi)
    (hbd : ∀ x, |ψ x| ≤ M0) (f : ℤ) :
    |∫ y : ℝ, ψ y * ψ (y + (f : ℝ) / X)| ≤ (hi - lo) * M0 ^ 2 := by
  have hcompl : ∀ y ∉ Set.Icc lo hi, ψ y * ψ (y + (f : ℝ) / X) = 0 := by
    intro y hy
    have h0 : ψ y = 0 := by
      by_contra hne
      exact hy (hsupp (Function.mem_support.mpr hne))
    rw [h0, zero_mul]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hpt : ∀ y ∈ Set.Icc lo hi, ‖ψ y * ψ (y + (f : ℝ) / X)‖ ≤ M0 ^ 2 := by
    intro y _
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (hbd y) (hbd _) (abs_nonneg _) hM0
  have hb := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume)
    (show volume (Set.Icc lo hi) < ⊤ from measure_Icc_lt_top) hpt
  rw [Real.norm_eq_abs, Real.volume_real_Icc, max_eq_left (by linarith : 0 ≤ hi - lo)] at hb
  linarith

lemma major_arc_disjoint_high {r X ρ : ℝ} (hr : 0 < r) (hX : 2 ≤ X)
    (Q₀ : ℕ) (hQ₀ : 1 ≤ Q₀)
    (hsep : 2 * (Q₀ : ℝ) / Real.sqrt X + (Q₀ : ℝ) * Real.sqrt X * r < 1)
    (hH : (Q₀ : ℝ) * (1 + X * r) < X ^ ρ)
    (b : ℝ → ℤ) (q : ℝ → ℕ)
    (happrox : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 < q α ∧ (q α : ℝ) ≤ Real.sqrt X ∧
      (b α).natAbs.Coprime (q α) ∧
      |α - (b α : ℝ) / (q α : ℝ)| ≤ 2 / ((q α : ℝ) * Real.sqrt X)) :
    let L : Set ℝ := Set.Icc (0 : ℝ) r ∪ Set.Icc (1 - r) 1 ∪
      ⋃ p ∈ (Finset.Icc 2 Q₀).sigma reduced,
        Set.Icc ((p.2 : ℝ) / (p.1 : ℝ) - r) ((p.2 : ℝ) / (p.1 : ℝ) + r)
    let high : Set ℝ := {α ∈ Set.Icc (0 : ℝ) 1 |
      X ^ ρ ≤ (q α : ℝ) * (1 + X * |α - (b α : ℝ) / (q α : ℝ)|)}
    Disjoint L high := by
  intro L high
  have hQ0_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀
  have hQ0_ge1 : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ₀
  have hR_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
  rw [Set.disjoint_left]
  intro α hαL hαH
  obtain ⟨hα01, hhigh⟩ := hαH
  obtain ⟨hqα, hqαR, hcopα, hdistα⟩ := happrox α hα01
  rcases hαL with (h0 | h1) | h2
  · have hlt := (wide_chart_geometry (Q₀ : ℝ) (Real.sqrt X) r X (X ^ ρ)
      hQ0_pos hR_pos hr.le (by linarith) hsep hH 1 (q α) 0 (b α) α
      one_pos hqα hQ0_ge1 hqαR (Nat.coprime_one_right 0) hcopα
      (by simp [abs_of_nonneg h0.1, h0.2]) hdistα).2.2
    linarith
  · have hlt := (wide_chart_geometry (Q₀ : ℝ) (Real.sqrt X) r X (X ^ ρ)
      hQ0_pos hR_pos hr.le (by linarith) hsep hH 1 (q α) 1 (b α) α
      one_pos hqα hQ0_ge1 hqαR (Nat.coprime_one_right 1) hcopα
      (by rw [Int.cast_one, Nat.cast_one, div_one, abs_le]; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      hdistα).2.2
    linarith
  · simp only [Set.mem_iUnion] at h2
    obtain ⟨p, hp, hmem⟩ := h2
    simp only [Finset.mem_sigma, Finset.mem_Icc, reduced, Finset.mem_filter, Finset.mem_range] at hp
    have hlt := (wide_chart_geometry (Q₀ : ℝ) (Real.sqrt X) r X (X ^ ρ)
      hQ0_pos hR_pos hr.le (by linarith) hsep hH p.1 (q α) (p.2 : ℤ) (b α) α
      (by omega) hqα (by exact_mod_cast hp.1.2) hqαR
      (by simpa using hp.2.2) hcopα
      (by rw [Int.cast_natCast, abs_le]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
      hdistα).2.2
    linarith

lemma large_X_total_decomp {X lo hi D ν : ℝ}
    (hX0 : 0 < X) (hlo : 0 < lo) (hD1 : 1 ≤ D)
    {ψ : ℝ → ℝ} (hsupp : Function.support ψ ⊆ Set.Icc lo hi)
    (γ : ℕ → ℂ) (w : ℤ → ℝ) (hsym : ∀ f, w (-f) = w f)
    (Q₀ : ℕ) :
    let N := Finset.Icc 1 ⌊hi * X⌋₊
    let S := Finset.Icc (-Int.floor X) (Int.floor X)
    let Dset : Finset ℕ := (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ))
    let W := fun α : ℝ => (∑ f ∈ S, (w f : ℂ) * e ((f : ℝ) * α)).re
    let T := fun α : ℝ => ∑ n ∈ N,
      (∑ d ∈ Dset.filter (fun d => d ∣ n), γ d) * (ψ ((n : ℝ) / X) : ℂ) * e ((n : ℝ) * α)
    let corr := fun f : ℤ => ∫ y : ℝ, ψ y * ψ (y + (f : ℝ) / X)
    let z_q : ℕ → ℂ := fun q => ∑ d ∈ Dset.filter (q ∣ ·), γ d / (d : ℂ)
    let K : ℕ := ⌊X ^ ν⌋₊
    let residual := fun f : ℤ => ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter
      (fun d => (Nat.gcd d₁ d : ℝ) ≤ X ^ ν ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
      let s := ∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
        ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X)
      let z := X * (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) * corr f
      γ d₁ * star (γ d₂) * ((s - z : ℝ) : ℂ)
    let P := ∑ f ∈ S.erase 0, (w f : ℂ) * residual f
    let Z : ℝ := (∑ f ∈ S, (w f : ℂ) * ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
      (∑ q ∈ Finset.Icc 1 Q₀, ramanujan q f * (‖z_q q‖ ^ 2 : ℂ))).re
    let diag_N : ℝ := w 0 * ∑ n ∈ N, ‖(∑ d ∈ Dset.filter (fun d => d ∣ n), γ d) * (ψ ((n : ℝ) / X) : ℂ)‖ ^ 2
    let Z0 : ℝ := w 0 * (X * corr 0) * ∑ q ∈ Finset.Icc 1 Q₀, (q.totient : ℝ) * ‖z_q q‖ ^ 2
    let rDiag : ℝ := diag_N - Z0
    let disp_large : ℂ := ∑ f ∈ S.erase 0, (w f : ℂ) *
      ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
        γ d₁ * star (γ d₂) *
          ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
            ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)
    let zmode_large : ℂ := ∑ f ∈ S.erase 0, (w f : ℂ) * ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
      ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
        ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂)
    let rGcd : ℝ := (disp_large - zmode_large).re
    let den_tail : ℂ := ∑ f ∈ S.erase 0, (w f : ℂ) * ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
      ∑ q ∈ Finset.Ioc Q₀ ⌊2 * D⌋₊, ramanujan q f * (‖z_q q‖ ^ 2 : ℂ)
    let rDen : ℝ := den_tail.re
    (∫ α in Set.Icc (0 : ℝ) 1, W α * ‖T α‖ ^ 2) = Z + P.re + rDiag + rGcd + rDen := by
  intro N S Dset W T corr z_q K residual P Z diag_N Z0 rDiag disp_large zmode_large rGcd den_tail rDen
  have hdisp_id := dispersion_identity hX0 hlo hsupp D γ w hsym
  have h0_mem : (0 : ℤ) ∈ S := by
    simp only [S, Finset.mem_Icc]
    have : (0 : ℤ) ≤ Int.floor X := Int.floor_nonneg.mpr hX0.le
    omega
  have hZ_split : Z = Z0 + (∑ f ∈ S.erase 0, (w f : ℂ) * ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
      (∑ q ∈ Finset.Icc 1 Q₀, ramanujan q f * (‖z_q q‖ ^ 2 : ℂ))).re := by
    dsimp only [Z]
    rw [← Finset.add_sum_erase S _ h0_mem, Complex.add_re]
    congr 1
    have hterm0 : (w 0 : ℂ) * ((X : ℂ) * ((corr 0 : ℝ) : ℂ)) *
        (∑ q ∈ Finset.Icc 1 Q₀, ramanujan q 0 * (‖z_q q‖ ^ 2 : ℂ)) =
        ((Z0 : ℝ) : ℂ) := by
      dsimp only [Z0]
      push_cast
      congr 1
      apply Finset.sum_congr rfl; intro q _
      rw [ramanujan_zero]
    rw [hterm0, Complex.ofReal_re]
  have hfnz_split : ∀ f ∈ S.erase 0,
      (∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => (Nat.gcd d₁ d : ℤ) ∣ f),
        γ d₁ * star (γ d₂) *
          ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
            ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)) =
      residual f +
      (∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
        γ d₁ * star (γ d₂) *
          ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
            ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)) -
      ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
        (∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
          ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂)) +
      ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
        (∑ q ∈ Finset.Icc 1 Q₀, ramanujan q f * (‖z_q q‖ ^ 2 : ℂ)) +
      ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
        (∑ q ∈ Finset.Ioc Q₀ ⌊2 * D⌋₊, ramanujan q f * (‖z_q q‖ ^ 2 : ℂ)) := by
    intro f _
    have hpart_filter : ∀ d₁ ∈ Dset,
        let F_all := Dset.filter (fun d => (Nat.gcd d₁ d : ℤ) ∣ f)
        let F_sm := Dset.filter (fun d => (Nat.gcd d₁ d : ℝ) ≤ X ^ ν ∧ (Nat.gcd d₁ d : ℤ) ∣ f)
        let F_lg := Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f)
        F_all = F_sm ∪ F_lg ∧ Disjoint F_sm F_lg := by
      intro d₁ _
      have hiff : ∀ d : ℕ, (Nat.gcd d₁ d : ℝ) ≤ X ^ ν ↔ Nat.gcd d₁ d ≤ K := fun d =>
        (Nat.le_floor_iff (Real.rpow_nonneg hX0.le ν)).symm
      constructor
      · ext d; simp only [Finset.mem_union, Finset.mem_filter, hiff]
        constructor
        · rintro ⟨hd, hdvd⟩
          by_cases hle : Nat.gcd d₁ d ≤ K
          · exact Or.inl ⟨hd, hle, hdvd⟩
          · exact Or.inr ⟨hd, by omega, hdvd⟩
        · rintro (⟨hd, _, hdvd⟩ | ⟨hd, _, hdvd⟩) <;> exact ⟨hd, hdvd⟩
      · rw [Finset.disjoint_left]; intro d h1 h2
        simp only [Finset.mem_filter, hiff] at h1 h2; omega
    have hfull_z := zero_mode_full_eq_ramanujan hD1 Q₀ γ f
    have hsplit_disp : ∀ d₁ ∈ Dset,
        (∑ d₂ ∈ Dset.filter (fun d => (Nat.gcd d₁ d : ℤ) ∣ f),
          γ d₁ * star (γ d₂) *
            ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
              ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)) =
        (∑ d₂ ∈ Dset.filter (fun d => (Nat.gcd d₁ d : ℝ) ≤ X ^ ν ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
          γ d₁ * star (γ d₂) *
            ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
              ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)) +
        (∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
          γ d₁ * star (γ d₂) *
            ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
              ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)) := by
      intro d₁ hd₁
      obtain ⟨hu, hd⟩ := hpart_filter d₁ hd₁
      rw [hu, Finset.sum_union hd]
    have hsplit_z : ∀ d₁ ∈ Dset,
        (∑ d₂ ∈ Dset.filter (fun d => (Nat.gcd d₁ d : ℤ) ∣ f),
          ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂)) =
        (∑ d₂ ∈ Dset.filter (fun d => (Nat.gcd d₁ d : ℝ) ≤ X ^ ν ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
          ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂)) +
        (∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
          ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂)) := by
      intro d₁ hd₁
      obtain ⟨hu, hd⟩ := hpart_filter d₁ hd₁
      rw [hu, Finset.sum_union hd]
    have hres_eq :
        residual f =
        (∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => (Nat.gcd d₁ d : ℝ) ≤ X ^ ν ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
          γ d₁ * star (γ d₂) *
            ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
              ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)) -
        ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
          (∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => (Nat.gcd d₁ d : ℝ) ≤ X ^ ν ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
            ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂)) := by
      dsimp only [residual]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro d₁ _
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro d₂ _
      push_cast; ring
    have hsum_disp :
        (∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => (Nat.gcd d₁ d : ℤ) ∣ f),
          γ d₁ * star (γ d₂) *
            ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
              ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)) =
        (∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => (Nat.gcd d₁ d : ℝ) ≤ X ^ ν ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
          γ d₁ * star (γ d₂) *
            ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
              ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)) +
        (∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
          γ d₁ * star (γ d₂) *
            ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
              ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hsplit_disp
    have hsum_z :
        (∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => (Nat.gcd d₁ d : ℤ) ∣ f),
          ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂)) =
        (∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => (Nat.gcd d₁ d : ℝ) ≤ X ^ ν ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
          ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂)) +
        (∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
          ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hsplit_z
    have hfull_eq :
        ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
          ((∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => (Nat.gcd d₁ d : ℝ) ≤ X ^ ν ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
            ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂)) +
           (∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
            ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂))) =
        ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
          ((∑ q ∈ Finset.Icc 1 Q₀, ramanujan q f * (‖z_q q‖ ^ 2 : ℂ)) +
           (∑ q ∈ Finset.Ioc Q₀ ⌊2 * D⌋₊, ramanujan q f * (‖z_q q‖ ^ 2 : ℂ))) := by
      rw [← hsum_z, hfull_z]
    rw [hsum_disp, hres_eq]
    linear_combination hfull_eq
  have hsum_nz :
      (∑ f ∈ S.erase 0, (w f : ℂ) *
        ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => (Nat.gcd d₁ d : ℤ) ∣ f),
          γ d₁ * star (γ d₂) *
            ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
              ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)) =
      P + (disp_large - zmode_large) +
      (∑ f ∈ S.erase 0, (w f : ℂ) * ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
        (∑ q ∈ Finset.Icc 1 Q₀, ramanujan q f * (‖z_q q‖ ^ 2 : ℂ))) +
      den_tail := by
    dsimp only [P, disp_large, zmode_large, den_tail]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro f hf
    rw [hfnz_split f hf]
    ring
  rw [hdisp_id, hsum_nz, hZ_split]
  dsimp only [rDiag, rGcd, rDen, diag_N]
  simp only [Complex.add_re]
  ring

lemma large_X_rDiag_bound {X D a η τ A hi H_hi M0 M_corr C_div mass w0 corr0 : ℝ}
    (hX1 : 1 ≤ X) (hD1 : 1 ≤ D) (hη_lt1 : η < 1) (hτ_pos : 0 < τ) (hτ_a : 6 * τ ≤ a)
    (hA : 0 ≤ A) (hhi_pos : 0 < hi) (hH_hi1 : 1 ≤ H_hi) (hM0 : 0 ≤ M0) (hM_corr0 : 0 ≤ M_corr)
    (_hC_div0 : 0 ≤ C_div) (hmass_nn : 0 ≤ mass) (hw0_nn : 0 ≤ w0)
    (hw0_le : w0 ≤ mass * X ^ (-a + τ)) (hcorr0 : |corr0| ≤ M_corr)
    (Q₀ T_div : ℕ) (hQ0_ge1 : 1 ≤ Q₀) (hQ0_le : (Q₀ : ℝ) ≤ X ^ η)
    (hT_div_le : (T_div : ℝ) ≤ 2 * C_div * H_hi ^ τ * X ^ τ)
    {ψ : ℝ → ℝ} (hψ_bd0 : ∀ x : ℝ, |ψ x| ≤ M0)
    {γ : ℕ → ℂ}
    (hγ : ∀ d ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ)), ‖γ d‖ ≤ A * X ^ τ)
    (hT_div_bound : ∀ n ∈ Finset.Icc 1 ⌊hi * X⌋₊, n.divisors.card ≤ T_div) :
    let N := Finset.Icc 1 ⌊hi * X⌋₊
    let Dset : Finset ℕ := (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ))
    let z_q : ℕ → ℂ := fun q => ∑ d ∈ Dset.filter (q ∣ ·), γ d / (d : ℂ)
    let diag_N : ℝ := w0 * ∑ n ∈ N, ‖(∑ d ∈ Dset.filter (fun d => d ∣ n), γ d) * (ψ ((n : ℝ) / X) : ℂ)‖ ^ 2
    let Z0 : ℝ := w0 * (X * corr0) * ∑ q ∈ Finset.Icc 1 Q₀, (q.totient : ℝ) * ‖z_q q‖ ^ 2
    |diag_N - Z0| ≤
      (4 * hi * C_div ^ 2 * H_hi ^ (2 * τ) * A ^ 2 * M0 ^ 2 +
        M_corr * (8 * (1 + 1 / τ) + 2) * A ^ 2) * mass * X ^ (1 - τ) := by
  intro N Dset z_q diag_N Z0
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hQ0_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ0_ge1
  let B_γ : ℝ := A * X ^ τ
  have hBγ_nn : 0 ≤ B_γ := mul_nonneg hA (Real.rpow_nonneg hX0.le _)
  have hdiagN_le : diag_N ≤
      (4 * hi * C_div ^ 2 * H_hi ^ (2 * τ) * A ^ 2 * M0 ^ 2) * mass * X ^ (1 - τ) := by
    let a_diag : ℕ → ℕ → ℂ := fun d n => if d ∈ Dset then γ d * (ψ ((n : ℝ) / X) : ℂ) else 0
    have ha_diag : ∀ d n : ℕ, ‖a_diag d n‖ ≤ B_γ * M0 := by
      intro d n; dsimp only [a_diag]; split_ifs with h
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hγ d h) (hψ_bd0 _) (abs_nonneg _) hBγ_nn
      · rw [norm_zero]; exact mul_nonneg hBγ_nn hM0
    have hdiag_eq : diag_N = w0 * ∑ n ∈ N, ‖∑ d ∈ n.divisors, a_diag d n‖ ^ 2 := by
      dsimp only [diag_N]
      congr 1
      apply Finset.sum_congr rfl; intro n hn
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
      congr 2
      rw [Finset.sum_mul]
      have hfilt_eq : Dset.filter (fun d => d ∣ n) = n.divisors.filter (fun d => d ∈ Dset) := by
        ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h2, hn_pos.ne'⟩, h1⟩, fun ⟨⟨h2, _⟩, h1⟩ => ⟨h1, h2⟩⟩
      rw [hfilt_eq, Finset.sum_filter]
    have h1 := (Conjectures.Goldbach.AlpogeWangLowFareyZeroFrequencyDiagonal
      ⌊hi * X⌋₊ 1 1 T_div (B_γ * M0) w0 a_diag (fun _ => 0)
      one_pos (mul_nonneg hBγ_nn hM0) hw0_nn hT_div_bound ha_diag
      (fun _ _ => by simp [mul_nonneg hBγ_nn hM0])).1
    rw [hdiag_eq]
    have hN_le : (⌊hi * X⌋₊ : ℝ) ≤ hi * X := Nat.floor_le (by positivity)
    have hT2 : (T_div : ℝ) ^ 2 ≤ 4 * C_div ^ 2 * H_hi ^ (2 * τ) * X ^ (2 * τ) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hT_div_le 2
      have hpow1 : (H_hi ^ τ) ^ 2 = H_hi ^ (2 * τ) := by
        rw [← Real.rpow_natCast (H_hi ^ τ) 2, ← Real.rpow_mul (by linarith : 0 ≤ H_hi)]
        push_cast; ring_nf
      have hpow2 : (X ^ τ) ^ 2 = X ^ (2 * τ) := by
        rw [← Real.rpow_natCast (X ^ τ) 2, ← Real.rpow_mul hX0.le]; push_cast; ring_nf
      calc
        (T_div : ℝ) ^ 2 ≤ (2 * C_div * H_hi ^ τ * X ^ τ) ^ 2 := hsq
        _ = 4 * C_div ^ 2 * (H_hi ^ τ) ^ 2 * (X ^ τ) ^ 2 := by ring
        _ = 4 * C_div ^ 2 * H_hi ^ (2 * τ) * X ^ (2 * τ) := by rw [hpow1, hpow2]
    have hB2 : (B_γ * M0) ^ 2 = A ^ 2 * M0 ^ 2 * X ^ (2 * τ) := by
      dsimp only [B_γ]
      have hpow : (X ^ τ) ^ 2 = X ^ (2 * τ) := by
        rw [← Real.rpow_natCast (X ^ τ) 2, ← Real.rpow_mul hX0.le]; push_cast; ring_nf
      calc
        (A * X ^ τ * M0) ^ 2 = A ^ 2 * M0 ^ 2 * (X ^ τ) ^ 2 := by ring
        _ = A ^ 2 * M0 ^ 2 * X ^ (2 * τ) := by rw [hpow]
    have hexp_le : X ^ (-a + τ) * X * X ^ (2 * τ) * X ^ (2 * τ) ≤ X ^ (1 - τ) := by
      have heq : X ^ (-a + τ) * X * X ^ (2 * τ) * X ^ (2 * τ) = X ^ (1 - a + 5 * τ) := by
        rw [rpow_mul_one hX0, ← Real.rpow_add hX0, ← Real.rpow_add hX0]; congr 1; ring
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hstep1 : w0 * (⌊hi * X⌋₊ : ℝ) * (T_div : ℝ) ^ 2 * (B_γ * M0) ^ 2 ≤
        (mass * X ^ (-a + τ)) * (hi * X) *
          (4 * C_div ^ 2 * H_hi ^ (2 * τ) * X ^ (2 * τ)) *
          (A ^ 2 * M0 ^ 2 * X ^ (2 * τ)) := by
      rw [← hB2]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul hw0_le hN_le (Nat.cast_nonneg _) (by positivity))
          hT2 (sq_nonneg _) (by positivity)) (sq_nonneg _)
    have hstep2 :
        (mass * X ^ (-a + τ)) * (hi * X) *
          (4 * C_div ^ 2 * H_hi ^ (2 * τ) * X ^ (2 * τ)) *
          (A ^ 2 * M0 ^ 2 * X ^ (2 * τ)) =
        (4 * hi * C_div ^ 2 * H_hi ^ (2 * τ) * A ^ 2 * M0 ^ 2) * mass *
          (X ^ (-a + τ) * X * X ^ (2 * τ) * X ^ (2 * τ)) := by ring
    exact h1.trans (hstep1.trans (by
      rw [hstep2]
      exact mul_le_mul_of_nonneg_left hexp_le (by positivity)))
  have hZ0_le : |Z0| ≤ (M_corr * (8 * (1 + 1 / τ) + 2) * A ^ 2) * mass * X ^ (1 - τ) := by
    have hsum_q := zero_freq_q_sum_Dset hD1 hBγ_nn Q₀ hγ
    have hinv_q := sum_inv_Icc_le_rpow Q₀ hQ0_ge1 hτ_pos
    have hQ_rpow : (Q₀ : ℝ) ^ τ ≤ X ^ τ :=
      Real.rpow_le_rpow hQ0_pos.le (hQ0_le.trans (by
        have : X ^ η ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        simpa using this)) hτ_pos.le
    have h1_le_Xτ : 1 ≤ X ^ τ := Real.one_le_rpow hX1 hτ_pos.le
    have hq_bd : ∑ q ∈ Finset.Icc 1 Q₀, (q.totient : ℝ) * ‖z_q q‖ ^ 2 ≤
        (8 * (1 + 1 / τ) + 2) * A ^ 2 * X ^ (3 * τ) := by
      have hBsq : B_γ ^ 2 = A ^ 2 * X ^ (2 * τ) := by
        dsimp only [B_γ]
        rw [mul_pow, ← Real.rpow_natCast (X ^ τ) 2, ← Real.rpow_mul hX0.le]
        push_cast; ring_nf
      have hinv_le : ∑ q ∈ Finset.Icc 1 Q₀, (1 : ℝ) / (q : ℝ) ≤ (1 + 1 / τ) * X ^ τ :=
        hinv_q.trans (mul_le_mul_of_nonneg_left hQ_rpow (by positivity))
      have h3τ : X ^ (2 * τ) * X ^ τ = X ^ (3 * τ) := by
        rw [← Real.rpow_add hX0]; congr 1; ring
      have hstep : 8 * B_γ ^ 2 * (∑ q ∈ Finset.Icc 1 Q₀, (1 : ℝ) / (q : ℝ)) + 2 * B_γ ^ 2 ≤
          8 * (A ^ 2 * X ^ (2 * τ)) * ((1 + 1 / τ) * X ^ τ) + 2 * (A ^ 2 * X ^ (2 * τ)) * X ^ τ := by
        rw [hBsq]
        have ha1 : 8 * (A ^ 2 * X ^ (2 * τ)) * (∑ q ∈ Finset.Icc 1 Q₀, (1 : ℝ) / (q : ℝ)) ≤
            8 * (A ^ 2 * X ^ (2 * τ)) * ((1 + 1 / τ) * X ^ τ) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
        have ha2 : 2 * (A ^ 2 * X ^ (2 * τ)) ≤ 2 * (A ^ 2 * X ^ (2 * τ)) * X ^ τ :=
          le_mul_of_one_le_right (by positivity) h1_le_Xτ
        linarith
      have hsimp : 8 * (A ^ 2 * X ^ (2 * τ)) * ((1 + 1 / τ) * X ^ τ) +
          2 * (A ^ 2 * X ^ (2 * τ)) * X ^ τ =
          (8 * (1 + 1 / τ) + 2) * A ^ 2 * X ^ (3 * τ) := by
        rw [← h3τ]; ring
      exact hsum_q.trans (hstep.trans_eq hsimp)
    have hZ0_abs : |Z0| = w0 * (X * |corr0|) *
        ∑ q ∈ Finset.Icc 1 Q₀, (q.totient : ℝ) * ‖z_q q‖ ^ 2 := by
      dsimp only [Z0]
      have hsum_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 Q₀, (q.totient : ℝ) * ‖z_q q‖ ^ 2 :=
        Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw0_nn, abs_of_nonneg hX0.le,
        abs_of_nonneg hsum_nn]
    rw [hZ0_abs]
    have hexp_le : X ^ (-a + τ) * X * X ^ (3 * τ) ≤ X ^ (1 - τ) := by
      have heq : X ^ (-a + τ) * X * X ^ (3 * τ) = X ^ (1 - a + 4 * τ) := by
        rw [rpow_mul_one hX0, ← Real.rpow_add hX0]; congr 1; ring
      rw [heq]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hstep1 : w0 * (X * |corr0|) * (∑ q ∈ Finset.Icc 1 Q₀, (q.totient : ℝ) * ‖z_q q‖ ^ 2) ≤
        (mass * X ^ (-a + τ)) * (X * M_corr) * ((8 * (1 + 1 / τ) + 2) * A ^ 2 * X ^ (3 * τ)) :=
      mul_le_mul
        (mul_le_mul hw0_le (mul_le_mul_of_nonneg_left hcorr0 hX0.le) (by positivity) (by positivity))
        hq_bd (Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (by positivity)
    have hstep2 :
        (mass * X ^ (-a + τ)) * (X * M_corr) * ((8 * (1 + 1 / τ) + 2) * A ^ 2 * X ^ (3 * τ)) =
        (M_corr * (8 * (1 + 1 / τ) + 2) * A ^ 2) * mass * (X ^ (-a + τ) * X * X ^ (3 * τ)) := by ring
    exact hstep1.trans (by rw [hstep2]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity))
  have hdiagN_nn : 0 ≤ diag_N :=
    mul_nonneg hw0_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have htri : |diag_N - Z0| ≤ diag_N + |Z0| := by
    calc
      |diag_N - Z0| ≤ |diag_N| + |Z0| := abs_sub _ _
      _ = diag_N + |Z0| := by rw [abs_of_nonneg hdiagN_nn]
  linarith

lemma large_X_rGcd_bound {X D ν τ A lo hi H_hi M0 M_corr C_div : ℝ}
    (hX1 : 1 ≤ X) (hD1 : 1 ≤ D) (hτ_pos : 0 < τ) (hτ_ν : 6 * τ ≤ ν)
    (hA : 0 ≤ A) (hlo : 0 < lo) (hhi_pos : 0 < hi) (hH_hi1 : 1 ≤ H_hi)
    (hM0 : 0 ≤ M0) (hM_corr0 : 0 ≤ M_corr) (hC_div0 : 0 ≤ C_div)
    (K T_div : ℕ) (hK_pos : 0 < K) (hK_ge : X ^ ν / 2 ≤ (K : ℝ))
    (hT_div_le : (T_div : ℝ) ≤ 2 * C_div * H_hi ^ τ * X ^ τ)
    {ψ : ℝ → ℝ} (hsupp : Function.support ψ ⊆ Set.Icc lo hi) (hψ_bd0 : ∀ x : ℝ, |ψ x| ≤ M0)
    {γ : ℕ → ℂ}
    (hγ : ∀ d ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ)), ‖γ d‖ ≤ A * X ^ τ)
    (w : ℤ → ℝ) (hw_nn : ∀ f, 0 ≤ w f)
    (hT_div_bound : ∀ n ∈ Finset.Icc 1 ⌊hi * X⌋₊, n.divisors.card ≤ T_div)
    (hcorr_bd : ∀ f : ℤ, |∫ y : ℝ, ψ y * ψ (y + (f : ℝ) / X)| ≤ M_corr)
    (hdiv_f : ∀ f ∈ (Finset.Icc (-Int.floor X) (Int.floor X)).erase 0,
      (f.natAbs.divisors.card : ℝ) ≤ C_div * X ^ τ) :
    let N := Finset.Icc 1 ⌊hi * X⌋₊
    let S := Finset.Icc (-Int.floor X) (Int.floor X)
    let Dset : Finset ℕ := (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ))
    let mass := ∑ f ∈ S, w f
    let corr := fun f : ℤ => ∫ y : ℝ, ψ y * ψ (y + (f : ℝ) / X)
    let disp_large : ℂ := ∑ f ∈ S.erase 0, (w f : ℂ) *
      ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
        γ d₁ * star (γ d₂) *
          ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
            ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)
    let zmode_large : ℂ := ∑ f ∈ S.erase 0, (w f : ℂ) * ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
      ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
        ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂)
    |(disp_large - zmode_large).re| ≤
      (8 * hi * C_div ^ 3 * H_hi ^ (2 * τ) * A ^ 2 * M0 ^ 2 +
        24 * M_corr * A ^ 2 * C_div) * mass * X ^ (1 - τ) := by
  intro N S Dset mass corr disp_large zmode_large
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  let B_γ : ℝ := A * X ^ τ
  have hBγ_nn : 0 ≤ B_γ := mul_nonneg hA (Real.rpow_nonneg hX0.le _)
  have hsum_w_erase : ∑ f ∈ S.erase 0, w f ≤ mass :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 S) (fun f _ _ => hw_nn f)
  have hdisp_lg_le : ‖disp_large‖ ≤
      (8 * hi * C_div ^ 3 * H_hi ^ (2 * τ) * A ^ 2 * M0 ^ 2) * mass * X ^ (1 - τ) := by
    have hper_f : ∀ f ∈ S.erase 0,
        ‖(w f : ℂ) * ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
          γ d₁ * star (γ d₂) *
            ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
              ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)‖ ≤
        w f * ((8 * hi * C_div ^ 3 * H_hi ^ (2 * τ) * A ^ 2 * M0 ^ 2) * X ^ (1 - τ)) := by
      intro f hf
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn f)]
      apply mul_le_mul_of_nonneg_left _ (hw_nn f)
      have h1 := dispersion_large_gcd_Dset hX0 hlo hD1 hBγ_nn hM0 f
        (Finset.mem_erase.mp hf).1 K T_div hK_pos hsupp hψ_bd0 hT_div_bound hγ
      have hN_le : (⌊hi * X⌋₊ : ℝ) ≤ hi * X := Nat.floor_le (by positivity)
      have hf_div := hdiv_f f hf
      have hT2 : (T_div : ℝ) ^ 2 ≤ 4 * C_div ^ 2 * H_hi ^ (2 * τ) * X ^ (2 * τ) := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hT_div_le 2
        have hpow1 : (H_hi ^ τ) ^ 2 = H_hi ^ (2 * τ) := by
          rw [← Real.rpow_natCast (H_hi ^ τ) 2, ← Real.rpow_mul (by linarith : 0 ≤ H_hi)]
          push_cast; ring_nf
        have hpow2 : (X ^ τ) ^ 2 = X ^ (2 * τ) := by
          rw [← Real.rpow_natCast (X ^ τ) 2, ← Real.rpow_mul hX0.le]; push_cast; ring_nf
        calc
          (T_div : ℝ) ^ 2 ≤ (2 * C_div * H_hi ^ τ * X ^ τ) ^ 2 := hsq
          _ = 4 * C_div ^ 2 * (H_hi ^ τ) ^ 2 * (X ^ τ) ^ 2 := by ring
          _ = 4 * C_div ^ 2 * H_hi ^ (2 * τ) * X ^ (2 * τ) := by rw [hpow1, hpow2]
      have hB2 : (B_γ * M0) ^ 2 = A ^ 2 * M0 ^ 2 * X ^ (2 * τ) := by
        dsimp only [B_γ]
        have hpow : (X ^ τ) ^ 2 = X ^ (2 * τ) := by
          rw [← Real.rpow_natCast (X ^ τ) 2, ← Real.rpow_mul hX0.le]; push_cast; ring_nf
        calc
          (A * X ^ τ * M0) ^ 2 = A ^ 2 * M0 ^ 2 * (X ^ τ) ^ 2 := by ring
          _ = A ^ 2 * M0 ^ 2 * X ^ (2 * τ) := by rw [hpow]
      have hnum : (⌊hi * X⌋₊ : ℝ) * (f.natAbs.divisors.card : ℝ) * (T_div : ℝ) ^ 2 * (B_γ * M0) ^ 2 ≤
          (hi * X) * (C_div * X ^ τ) * (4 * C_div ^ 2 * H_hi ^ (2 * τ) * X ^ (2 * τ)) *
            (A ^ 2 * M0 ^ 2 * X ^ (2 * τ)) := by
        rw [← hB2]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul hN_le hf_div (Nat.cast_nonneg _) (by positivity))
            hT2 (sq_nonneg _) (by positivity)) (sq_nonneg _)
      have hdivK := div_le_div₀ (by positivity) hnum (by positivity : (0 : ℝ) < X ^ ν / 2) hK_ge
      have hsimp : (hi * X) * (C_div * X ^ τ) * (4 * C_div ^ 2 * H_hi ^ (2 * τ) * X ^ (2 * τ)) *
          (A ^ 2 * M0 ^ 2 * X ^ (2 * τ)) / (X ^ ν / 2) =
          (8 * hi * C_div ^ 3 * H_hi ^ (2 * τ) * A ^ 2 * M0 ^ 2) *
            (X * X ^ τ * X ^ (2 * τ) * X ^ (2 * τ) / X ^ ν) := by ring
      have hexp_le : X * X ^ τ * X ^ (2 * τ) * X ^ (2 * τ) / X ^ ν ≤ X ^ (1 - τ) := by
        have heq : X * X ^ τ * X ^ (2 * τ) * X ^ (2 * τ) / X ^ ν = X ^ (1 - ν + 5 * τ) := by
          rw [rpow_one_mul hX0, ← Real.rpow_add hX0, ← Real.rpow_add hX0,
            ← Real.rpow_sub hX0]; congr 1; ring
        rw [heq]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      exact h1.trans (hdivK.trans (by
        rw [hsimp]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)))
    calc
      ‖disp_large‖ ≤ ∑ f ∈ S.erase 0,
          w f * ((8 * hi * C_div ^ 3 * H_hi ^ (2 * τ) * A ^ 2 * M0 ^ 2) * X ^ (1 - τ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hper_f)
      _ = (∑ f ∈ S.erase 0, w f) *
            ((8 * hi * C_div ^ 3 * H_hi ^ (2 * τ) * A ^ 2 * M0 ^ 2) * X ^ (1 - τ)) :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ mass * ((8 * hi * C_div ^ 3 * H_hi ^ (2 * τ) * A ^ 2 * M0 ^ 2) * X ^ (1 - τ)) :=
        mul_le_mul_of_nonneg_right hsum_w_erase (by positivity)
      _ = (8 * hi * C_div ^ 3 * H_hi ^ (2 * τ) * A ^ 2 * M0 ^ 2) * mass * X ^ (1 - τ) := by ring
  have hzmode_lg_le : ‖zmode_large‖ ≤ (24 * M_corr * A ^ 2 * C_div) * mass * X ^ (1 - τ) := by
    have hper_f : ∀ f ∈ S.erase 0,
        ‖(w f : ℂ) * ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
          ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
            ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂)‖ ≤
        w f * ((24 * M_corr * A ^ 2 * C_div) * X ^ (1 - τ)) := by
      intro f hf
      have hf_ne : f ≠ 0 := (Finset.mem_erase.mp hf).1
      have hf0_pos : 0 < f.natAbs := Int.natAbs_pos.mpr hf_ne
      have hfilt_eq : ∀ d₁,
          Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f) =
          Dset.filter (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f.natAbs) := by
        intro d₁; ext d; simp only [Finset.mem_filter, Int.natCast_dvd]
      have hzm := zero_mode_large_gcd_Dset hD1 hBγ_nn f.natAbs K hf0_pos hK_pos hγ
      have hzm' :
          ‖∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
            ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂)‖ ≤
          12 * B_γ ^ 2 * (f.natAbs.divisors.card : ℝ) / (K : ℝ) := by
        simpa only [hfilt_eq] using hzm
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn f),
        Complex.norm_real, Real.norm_of_nonneg hX0.le, Complex.norm_real, Real.norm_eq_abs,
        mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hw_nn f)
      have hBsq : B_γ ^ 2 = A ^ 2 * X ^ (2 * τ) := by
        dsimp only [B_γ]
        rw [mul_pow, ← Real.rpow_natCast (X ^ τ) 2, ← Real.rpow_mul hX0.le]
        push_cast; ring_nf
      have hf_div := hdiv_f f hf
      have hnum : 12 * B_γ ^ 2 * (f.natAbs.divisors.card : ℝ) ≤
          12 * (A ^ 2 * X ^ (2 * τ)) * (C_div * X ^ τ) := by
        rw [hBsq]
        exact mul_le_mul_of_nonneg_left hf_div (by positivity)
      have hdivK := div_le_div₀ (by positivity) hnum (by positivity : (0 : ℝ) < X ^ ν / 2) hK_ge
      have hmul1 : (X * |corr f|) *
          ‖∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
            ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂)‖ ≤
          (X * M_corr) * (12 * (A ^ 2 * X ^ (2 * τ)) * (C_div * X ^ τ) / (X ^ ν / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hcorr_bd f) hX0.le) (hzm'.trans hdivK)
          (norm_nonneg _) (by positivity)
      have hsimp : (X * M_corr) * (12 * (A ^ 2 * X ^ (2 * τ)) * (C_div * X ^ τ) / (X ^ ν / 2)) =
          (24 * M_corr * A ^ 2 * C_div) * (X * X ^ (2 * τ) * X ^ τ / X ^ ν) := by ring
      have hexp_le : X * X ^ (2 * τ) * X ^ τ / X ^ ν ≤ X ^ (1 - τ) := by
        have heq : X * X ^ (2 * τ) * X ^ τ / X ^ ν = X ^ (1 - ν + 3 * τ) := by
          rw [rpow_one_mul hX0, ← Real.rpow_add hX0, ← Real.rpow_sub hX0]; congr 1; ring
        rw [heq]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      exact hmul1.trans (by rw [hsimp]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity))
    calc
      ‖zmode_large‖ ≤ ∑ f ∈ S.erase 0, w f * ((24 * M_corr * A ^ 2 * C_div) * X ^ (1 - τ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hper_f)
      _ = (∑ f ∈ S.erase 0, w f) * ((24 * M_corr * A ^ 2 * C_div) * X ^ (1 - τ)) :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ mass * ((24 * M_corr * A ^ 2 * C_div) * X ^ (1 - τ)) :=
        mul_le_mul_of_nonneg_right hsum_w_erase (by positivity)
      _ = (24 * M_corr * A ^ 2 * C_div) * mass * X ^ (1 - τ) := by ring
  have htri : |(disp_large - zmode_large).re| ≤ ‖disp_large‖ + ‖zmode_large‖ :=
    (Complex.abs_re_le_norm _).trans (norm_sub_le _ _)
  linarith

lemma large_X_rDen_bound {X D η τ A M_corr C_div : ℝ}
    (hX1 : 1 ≤ X) (hD1 : 1 ≤ D) (hτ_η : 5 * τ ≤ η)
    (hA : 0 ≤ A) (hM_corr0 : 0 ≤ M_corr) (_hC_div0 : 0 ≤ C_div)
    (Q₀ : ℕ) (hQ0_ge1 : 1 ≤ Q₀) (hQ0_ge : X ^ η / 2 ≤ (Q₀ : ℝ))
    (corr : ℤ → ℝ) (hcorr_bd : ∀ f : ℤ, |corr f| ≤ M_corr)
    {γ : ℕ → ℂ}
    (hγ : ∀ d ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ)), ‖γ d‖ ≤ A * X ^ τ)
    (w : ℤ → ℝ) (hw_nn : ∀ f, 0 ≤ w f)
    (hdiv_f : ∀ f ∈ (Finset.Icc (-Int.floor X) (Int.floor X)).erase 0,
      (f.natAbs.divisors.card : ℝ) ≤ C_div * X ^ τ) :
    let S := Finset.Icc (-Int.floor X) (Int.floor X)
    let Dset : Finset ℕ := (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => D < (d : ℝ))
    let mass := ∑ f ∈ S, w f
    let z_q : ℕ → ℂ := fun q => ∑ d ∈ Dset.filter (q ∣ ·), γ d / (d : ℂ)
    let den_tail : ℂ := ∑ f ∈ S.erase 0, (w f : ℂ) * ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
      ∑ q ∈ Finset.Ioc Q₀ ⌊2 * D⌋₊, ramanujan q f * (‖z_q q‖ ^ 2 : ℂ)
    |den_tail.re| ≤ (16 * M_corr * A ^ 2 * C_div ^ 2) * mass * X ^ (1 - τ) := by
  intro S Dset mass z_q den_tail
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  let B_γ : ℝ := A * X ^ τ
  have hBγ_nn : 0 ≤ B_γ := mul_nonneg hA (Real.rpow_nonneg hX0.le _)
  have hsum_w_erase : ∑ f ∈ S.erase 0, w f ≤ mass :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 S) (fun f _ _ => hw_nn f)
  have hper_f : ∀ f ∈ S.erase 0,
      ‖(w f : ℂ) * ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
        ∑ q ∈ Finset.Ioc Q₀ ⌊2 * D⌋₊, ramanujan q f * (‖z_q q‖ ^ 2 : ℂ)‖ ≤
      w f * ((16 * M_corr * A ^ 2 * C_div ^ 2) * X ^ (1 - τ)) := by
    intro f hf
    have hf_ne : f ≠ 0 := (Finset.mem_erase.mp hf).1
    have hf0_pos : 0 < f.natAbs := Int.natAbs_pos.mpr hf_ne
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn f),
      Complex.norm_real, Real.norm_of_nonneg hX0.le, Complex.norm_real, Real.norm_eq_abs,
      mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hw_nn f)
    have htail_sum :
        ‖∑ q ∈ Finset.Ioc Q₀ ⌊2 * D⌋₊, ramanujan q f * (‖z_q q‖ ^ 2 : ℂ)‖ ≤
        8 * B_γ ^ 2 * (f.natAbs.divisors.card : ℝ) ^ 2 / (Q₀ : ℝ) := by
      have hterm : ∀ q ∈ Finset.Ioc Q₀ ⌊2 * D⌋₊,
          ‖ramanujan q f * (‖z_q q‖ ^ 2 : ℂ)‖ ≤
          (4 * B_γ ^ 2 * (f.natAbs.divisors.card : ℝ)) *
            ((Nat.gcd q f.natAbs : ℝ) / (q : ℝ) ^ 2) := by
        intro q hq
        have hq_pos : 0 < q := by have := (Finset.mem_Ioc.mp hq).1; omega
        rw [norm_mul, ← Complex.ofReal_pow, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _)]
        have hr1 := norm_ramanujan_le q hq_pos f hf_ne
        have hz1 := norm_zq_le hD1 hBγ_nn hγ q hq_pos
        have hz2 : ‖z_q q‖ ^ 2 ≤ (2 * B_γ / (q : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hz1 2
        have hmul := mul_le_mul hr1 hz2 (sq_nonneg _) (by positivity)
        calc
          ‖ramanujan q f‖ * ‖z_q q‖ ^ 2
              ≤ (Nat.gcd q f.natAbs : ℝ) * (f.natAbs.divisors.card : ℝ) *
                  (2 * B_γ / (q : ℝ)) ^ 2 := hmul
          _ = (4 * B_γ ^ 2 * (f.natAbs.divisors.card : ℝ)) *
                ((Nat.gcd q f.natAbs : ℝ) / (q : ℝ) ^ 2) := by ring
      calc
        ‖∑ q ∈ Finset.Ioc Q₀ ⌊2 * D⌋₊, ramanujan q f * (‖z_q q‖ ^ 2 : ℂ)‖
            ≤ ∑ q ∈ Finset.Ioc Q₀ ⌊2 * D⌋₊,
                (4 * B_γ ^ 2 * (f.natAbs.divisors.card : ℝ)) *
                  ((Nat.gcd q f.natAbs : ℝ) / (q : ℝ) ^ 2) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
        _ = (4 * B_γ ^ 2 * (f.natAbs.divisors.card : ℝ)) *
              ∑ q ∈ Finset.Ioc Q₀ ⌊2 * D⌋₊, (Nat.gcd q f.natAbs : ℝ) / (q : ℝ) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (4 * B_γ ^ 2 * (f.natAbs.divisors.card : ℝ)) *
              (2 * (f.natAbs.divisors.card : ℝ) / (Q₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (tail_gcd_div_sq_sum_le Q₀ ⌊2 * D⌋₊ hQ0_ge1 f.natAbs hf0_pos) (by positivity)
        _ = 8 * B_γ ^ 2 * (f.natAbs.divisors.card : ℝ) ^ 2 / (Q₀ : ℝ) := by ring
    have hBsq : B_γ ^ 2 = A ^ 2 * X ^ (2 * τ) := by
      dsimp only [B_γ]
      rw [mul_pow, ← Real.rpow_natCast (X ^ τ) 2, ← Real.rpow_mul hX0.le]
      push_cast; ring_nf
    have hf_div2 : (f.natAbs.divisors.card : ℝ) ^ 2 ≤ C_div ^ 2 * X ^ (2 * τ) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_f f hf) 2
      have hpow : (X ^ τ) ^ 2 = X ^ (2 * τ) := by
        rw [← Real.rpow_natCast (X ^ τ) 2, ← Real.rpow_mul hX0.le]; push_cast; ring_nf
      calc
        (f.natAbs.divisors.card : ℝ) ^ 2 ≤ (C_div * X ^ τ) ^ 2 := hsq
        _ = C_div ^ 2 * (X ^ τ) ^ 2 := by ring
        _ = C_div ^ 2 * X ^ (2 * τ) := by rw [hpow]
    have hnum : 8 * B_γ ^ 2 * (f.natAbs.divisors.card : ℝ) ^ 2 ≤
        8 * (A ^ 2 * X ^ (2 * τ)) * (C_div ^ 2 * X ^ (2 * τ)) := by
      rw [hBsq]
      exact mul_le_mul_of_nonneg_left hf_div2 (by positivity)
    have hdivQ := div_le_div₀ (by positivity) hnum (by positivity : (0 : ℝ) < X ^ η / 2) hQ0_ge
    have hmul1 : (X * |corr f|) *
        ‖∑ q ∈ Finset.Ioc Q₀ ⌊2 * D⌋₊, ramanujan q f * (‖z_q q‖ ^ 2 : ℂ)‖ ≤
        (X * M_corr) * (8 * (A ^ 2 * X ^ (2 * τ)) * (C_div ^ 2 * X ^ (2 * τ)) / (X ^ η / 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hcorr_bd f) hX0.le) (htail_sum.trans hdivQ)
        (norm_nonneg _) (by positivity)
    have hsimp : (X * M_corr) *
        (8 * (A ^ 2 * X ^ (2 * τ)) * (C_div ^ 2 * X ^ (2 * τ)) / (X ^ η / 2)) =
        (16 * M_corr * A ^ 2 * C_div ^ 2) * (X * X ^ (2 * τ) * X ^ (2 * τ) / X ^ η) := by ring
    have hexp_le : X * X ^ (2 * τ) * X ^ (2 * τ) / X ^ η ≤ X ^ (1 - τ) := by
      have heq : X * X ^ (2 * τ) * X ^ (2 * τ) / X ^ η = X ^ (1 - η + 4 * τ) := by
        rw [rpow_one_mul hX0, ← Real.rpow_add hX0, ← Real.rpow_sub hX0]; congr 1; ring
      rw [heq]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    exact hmul1.trans (by rw [hsimp]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity))
  calc
    |den_tail.re| ≤ ‖den_tail‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ f ∈ S.erase 0, w f * ((16 * M_corr * A ^ 2 * C_div ^ 2) * X ^ (1 - τ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hper_f)
    _ = (∑ f ∈ S.erase 0, w f) * ((16 * M_corr * A ^ 2 * C_div ^ 2) * X ^ (1 - τ)) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ mass * ((16 * M_corr * A ^ 2 * C_div ^ 2) * X ^ (1 - τ)) :=
        mul_le_mul_of_nonneg_right hsum_w_erase (by positivity)
    _ = (16 * M_corr * A ^ 2 * C_div ^ 2) * mass * X ^ (1 - τ) := by ring

lemma large_X_arc_error_bound {X η τ A lo hi M0 Mk K_off mass : ℝ}
    (hX1 : 1 ≤ X) (hη_ub : η < 1 / 30) (hτ_lt1 : τ < 1)
    (hA : 0 ≤ A) (hlo_hi : lo ≤ hi) (hM0 : 0 ≤ M0) (hK_off : 0 ≤ K_off) (hmass_nn : 0 ≤ mass)
    (Q₀ : ℕ) (hQ0_le : (Q₀ : ℝ) ≤ X ^ η) :
    let r : ℝ := X ^ (η - 1)
    let H_arc : ℝ := 2 * A * (hi - lo) * M0 * X ^ (1 + τ)
    let E_arc : ℝ := 2 * A * K_off * X ^ (-(3 : ℝ))
    let R_arc : ℝ := 8 * A ^ 2 * ((hi - lo) * Mk) ^ 2 * X ^ (-(2 : ℝ))
    (Q₀ : ℝ) ^ 2 * mass * (2 * r * E_arc * (2 * H_arc + E_arc) + R_arc) ≤
      (16 * A ^ 2 * K_off * (hi - lo) * M0 + 8 * A ^ 2 * K_off ^ 2 +
        8 * A ^ 2 * ((hi - lo) * Mk) ^ 2) * mass * X ^ (1 - τ) := by
  intro r H_arc E_arc R_arc
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hhi_lo : 0 ≤ hi - lo := by linarith
  have hH_arc0 : 0 ≤ H_arc := by positivity
  have hE_arc0 : 0 ≤ E_arc := by positivity
  have hR_arc0 : 0 ≤ R_arc := by positivity
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hX0 _
  have hQ0_sq : (Q₀ : ℝ) ^ 2 ≤ X ^ (2 * η) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg Q₀) hQ0_le 2
    have h2 : (X ^ η) ^ 2 = X ^ (2 * η) := by
      rw [← Real.rpow_natCast (X ^ η) 2, ← Real.rpow_mul hX0.le]; push_cast; ring_nf
    linarith
  have hterm1 : X ^ (2 * η) * (4 * r * E_arc * H_arc) ≤
      (16 * A ^ 2 * K_off * (hi - lo) * M0) * X ^ (1 - τ) := by
    have heq : X ^ (2 * η) * (4 * r * E_arc * H_arc) =
        (16 * A ^ 2 * K_off * (hi - lo) * M0) * X ^ (3 * η + τ - 3) := by
      dsimp only [r, E_arc, H_arc]
      have hpow : X ^ (2 * η) * X ^ (η - 1) * X ^ (-(3 : ℝ)) * X ^ (1 + τ) =
          X ^ (3 * η + τ - 3) := by
        rw [← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_add hX0]; congr 1; ring
      calc
        X ^ (2 * η) * (4 * X ^ (η - 1) * (2 * A * K_off * X ^ (-(3 : ℝ))) *
            (2 * A * (hi - lo) * M0 * X ^ (1 + τ)))
            = (16 * A ^ 2 * K_off * (hi - lo) * M0) *
                (X ^ (2 * η) * X ^ (η - 1) * X ^ (-(3 : ℝ)) * X ^ (1 + τ)) := by ring
        _ = _ := by rw [hpow]
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (by positivity)
  have hterm2 : X ^ (2 * η) * (2 * r * E_arc ^ 2) ≤ (8 * A ^ 2 * K_off ^ 2) * X ^ (1 - τ) := by
    have heq : X ^ (2 * η) * (2 * r * E_arc ^ 2) =
        (8 * A ^ 2 * K_off ^ 2) * X ^ (3 * η - 7) := by
      dsimp only [r, E_arc]
      have hpow : X ^ (2 * η) * X ^ (η - 1) * (X ^ (-(3 : ℝ))) ^ 2 = X ^ (3 * η - 7) := by
        rw [← Real.rpow_natCast (X ^ (-(3 : ℝ))) 2, ← Real.rpow_mul hX0.le,
          ← Real.rpow_add hX0, ← Real.rpow_add hX0]; congr 1; push_cast; ring
      calc
        X ^ (2 * η) * (2 * X ^ (η - 1) * (2 * A * K_off * X ^ (-(3 : ℝ))) ^ 2)
            = (8 * A ^ 2 * K_off ^ 2) *
                (X ^ (2 * η) * X ^ (η - 1) * (X ^ (-(3 : ℝ))) ^ 2) := by ring
        _ = _ := by rw [hpow]
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (by positivity)
  have hterm3 : X ^ (2 * η) * R_arc ≤ (8 * A ^ 2 * ((hi - lo) * Mk) ^ 2) * X ^ (1 - τ) := by
    have heq : X ^ (2 * η) * R_arc =
        (8 * A ^ 2 * ((hi - lo) * Mk) ^ 2) * X ^ (2 * η - 2) := by
      dsimp only [R_arc]
      have hpow : X ^ (2 * η) * X ^ (-(2 : ℝ)) = X ^ (2 * η - 2) := by
        rw [← Real.rpow_add hX0, ← sub_eq_add_neg]
      calc
        X ^ (2 * η) * (8 * A ^ 2 * ((hi - lo) * Mk) ^ 2 * X ^ (-(2 : ℝ)))
            = (8 * A ^ 2 * ((hi - lo) * Mk) ^ 2) * (X ^ (2 * η) * X ^ (-(2 : ℝ))) := by ring
        _ = _ := by rw [hpow]
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (by positivity)
  have hinner : (Q₀ : ℝ) ^ 2 * (2 * r * E_arc * (2 * H_arc + E_arc) + R_arc) ≤
      (16 * A ^ 2 * K_off * (hi - lo) * M0 + 8 * A ^ 2 * K_off ^ 2 +
        8 * A ^ 2 * ((hi - lo) * Mk) ^ 2) * X ^ (1 - τ) := by
    have h1 := mul_le_mul_of_nonneg_right hQ0_sq
      (by positivity : 0 ≤ 2 * r * E_arc * (2 * H_arc + E_arc) + R_arc)
    have h2 : X ^ (2 * η) * (2 * r * E_arc * (2 * H_arc + E_arc) + R_arc) =
        X ^ (2 * η) * (4 * r * E_arc * H_arc) +
        X ^ (2 * η) * (2 * r * E_arc ^ 2) +
        X ^ (2 * η) * R_arc := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinner hmass_nn
  linarith


end

end AlpogeWangLowFareyCancel
