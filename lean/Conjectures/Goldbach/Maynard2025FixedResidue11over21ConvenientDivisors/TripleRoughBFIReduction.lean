import Mathlib
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.VendorSwitchDispFourier
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBFICompletion


















namespace Conjectures.Goldbach.Maynard11over21.TripleRoughBFIReduction

open Finset MeasureTheory Set Filter
open DistributionSwitch DistributionSwitch.Additive DistributionSwitch.Double
open Erdos287 Erdos287.DIBilinear Erdos287.DIMellin
open Conjectures.Goldbach.Maynard11over21
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFICompletion
open scoped BigOperators Topology ComplexConjugate SchwartzMap FourierTransform

noncomputable section




def tripleE2Gt (a : ℤ) (Q E M K L Δ : ℝ) (H₂ : ℕ) (α : ℕ → ℂ) : ℂ :=
  ∑ e ∈ sqfreeDyadic E,
    ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
      ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
        ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
          ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
              Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
              ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
              Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
            α n₁ * star (α n₂) *
              ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
                SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
                  SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))

lemma star_eC (x : ℝ) : star (SwitchSqrt.eC x) = SwitchSqrt.eC (-x) := by
  rw [← phase_eq_eC, ← phase_eq_eC, star_phase]

lemma star_bumpHat (ξ : ℝ) : star (SwitchSqrt.bumpHat ξ) = SwitchSqrt.bumpHat (-ξ) := by
  rw [SwitchSqrt.bumpHat, SwitchSqrt.bumpHat,
    SwitchSqrt.fourier_real_eq_eC, SwitchSqrt.fourier_real_eq_eC,
    Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [map_mul, ← Complex.star_def, star_eC]
  have hb : star (SwitchSqrt.bumpC u) = SwitchSqrt.bumpC u := by
    unfold SwitchSqrt.bumpC; exact Complex.conj_ofReal _
  rw [hb]
  congr 2; ring

private lemma inner_h_sum_conj {q : ℕ} (a : ℤ) (M : ℝ) (H₂ n₁ n₂ : ℕ)
    (hdvd : ((q : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))) :
    (∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
        SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
          SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₂ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))) =
      star (∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
        SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
          SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))) := by
  have hmod : (n₂ : ZMod q) = (n₁ : ZMod q) := by
    have hsub : ((n₁ : ZMod q) - (n₂ : ZMod q)) = 0 := by
      obtain ⟨k, hk⟩ := hdvd
      have := congrArg (fun t : ℤ => (t : ZMod q)) hk
      simpa using this
    exact (sub_eq_zero.mp hsub).symm
  rw [hmod, star_sum]
  refine Finset.sum_bij (fun h _ => -h) ?_ ?_ ?_ ?_
  · intro h hh
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hh
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hmem
    exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hne, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  · intro h₁ _ h₂ _ heq; omega
  · intro h hh
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hh
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hmem
    exact ⟨-h, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hne, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, neg_neg h⟩
  · intro h _
    rw [star_mul', star_bumpHat, star_eC]
    push_cast
    exact congrArg₂ (· * ·) (congrArg SwitchSqrt.bumpHat (by ring)) (congrArg SwitchSqrt.eC (by ring))

theorem tripleE2_eq_add_star_gt (a : ℤ) (Q E M K L : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (H₂ : ℕ) (α : ℕ → ℂ) :
    tripleE2 a Q E M K L Δ H₂ α =
      tripleE2Gt a Q E M K L Δ H₂ α + star (tripleE2Gt a Q E M K L Δ H₂ α) := by
  unfold tripleE2 tripleE2Gt
  rw [star_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [star_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hreal : star (((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ)) =
      (((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ)) := Complex.conj_ofReal _
  rw [star_mul', hreal, ← mul_add]
  congr 1
  set I : Finset ℕ := Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊
  set P : ℕ → ℕ → Prop := fun n₁ n₂ =>
    Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
    ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|
  set T : ℕ → ℕ → ℂ := fun n₁ n₂ =>
    α n₁ * star (α n₂) *
      ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
        SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
          SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((n₁ : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))
  have hsplit : (∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
        ∑ n₂ ∈ I.filter (fun n₂ => P n₁ n₂), T n₁ n₂) =
      (∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
        ∑ n₂ ∈ I.filter (fun n₂ => P n₁ n₂ ∧ n₂ < n₁), T n₁ n₂) +
      (∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
        ∑ n₂ ∈ I.filter (fun n₂ => P n₁ n₂ ∧ n₁ < n₂), T n₁ n₂) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n₂
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro ⟨hI, hP⟩
        have hne : n₁ ≠ n₂ := by
          intro heq; subst heq; have := hP.2.2.2; simp at this; linarith
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨hI, hP, hlt⟩
        · exact Or.inl ⟨hI, hP, hgt⟩
      · rintro (⟨hI, hP, _⟩ | ⟨hI, hP, _⟩) <;> exact ⟨hI, hP⟩
    · rw [Finset.disjoint_left]
      intro n₂ h1 h2
      have := (Finset.mem_filter.mp h1).2.2
      have := (Finset.mem_filter.mp h2).2.2
      omega
  rw [hsplit]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n₂; simp [P, and_assoc]

  have hgt_eq : (∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
        ∑ n₂ ∈ I.filter (fun n₂ => n₂.Coprime (q * e) ∧ n₁.Coprime n₂ ∧
          ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁), T n₁ n₂) =
      ∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
        ∑ n₂ ∈ I.filter (fun n₂ => P n₁ n₂ ∧ n₂ < n₁), T n₁ n₂ := by
    refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n₂; simp [P, and_assoc]
  rw [hgt_eq, star_sum]
  have hswap : (∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
        ∑ n₂ ∈ I.filter (fun n₂ => P n₁ n₂ ∧ n₁ < n₂), T n₁ n₂) =
      ∑ p ∈ (I ×ˢ I).filter (fun p => Nat.Coprime p.1 (q * e) ∧ P p.1 p.2 ∧ p.1 < p.2), T p.1 p.2 := by
    conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    split_ifs with h1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n₂ _ => if_congr ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩ rfl rfl
    · simp [h1]
  have hswap2 : (∑ n₁ ∈ I.filter (fun n₁ => Nat.Coprime n₁ (q * e)),
        star (∑ n₂ ∈ I.filter (fun n₂ => P n₁ n₂ ∧ n₂ < n₁), T n₁ n₂)) =
      ∑ p ∈ (I ×ˢ I).filter (fun p => Nat.Coprime p.1 (q * e) ∧ P p.1 p.2 ∧ p.2 < p.1), star (T p.1 p.2) := by
    simp_rw [star_sum]
    conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    split_ifs with h1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n₂ _ => if_congr ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩ rfl rfl
    · simp [h1]
  rw [hswap, hswap2]
  refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hprod, hc1, ⟨hc2, hcop12, hdvd, hΔp⟩, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hc2, ⟨hc1, hcop12.symm, ?_, ?_⟩, hlt⟩
    · obtain ⟨k, hk⟩ := hdvd; exact ⟨-k, by linarith⟩
    · rwa [abs_sub_comm]
  · intro p₁ _ p₂ _ heq; ext <;> [exact congrArg Prod.snd heq; exact congrArg Prod.fst heq]
  · intro p hp
    obtain ⟨hprod, hc1, ⟨hc2, hcop12, hdvd, hΔp⟩, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
    refine ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hc2, ⟨hc1, hcop12.symm, ?_, ?_⟩, hlt⟩, rfl⟩
    · obtain ⟨k, hk⟩ := hdvd; exact ⟨-k, by linarith⟩
    · rwa [abs_sub_comm]
  · intro p hp
    obtain ⟨_, _, ⟨_, _, hdvd, _⟩, _⟩ := Finset.mem_filter.mp hp
    have hdvd_q : ((q : ℕ) : ℤ) ∣ ((p.2 : ℤ) - (p.1 : ℤ)) := by
      obtain ⟨k, hk⟩ := hdvd; exact ⟨-(e : ℤ) * k, by push_cast at hk ⊢; linarith⟩
    dsimp only [T]
    rw [inner_h_sum_conj a M H₂ p.2 p.1 hdvd_q]
    rw [star_mul', star_mul', star_star]
    ring

theorem norm_tripleE2_le_two_gt (a : ℤ) (Q E M K L : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (H₂ : ℕ) (α : ℕ → ℂ) :
    ‖tripleE2 a Q E M K L Δ H₂ α‖ ≤ 2 * ‖tripleE2Gt a Q E M K L Δ H₂ α‖ := by
  rw [tripleE2_eq_add_star_gt a Q E M K L hΔ H₂ α]
  calc ‖tripleE2Gt a Q E M K L Δ H₂ α + star (tripleE2Gt a Q E M K L Δ H₂ α)‖
      ≤ ‖tripleE2Gt a Q E M K L Δ H₂ α‖ + ‖star (tripleE2Gt a Q E M K L Δ H₂ α)‖ := norm_add_le _ _
    _ = 2 * ‖tripleE2Gt a Q E M K L Δ H₂ α‖ := by rw [norm_star]; ring





theorem bezout_reciprocity_phase {q c r e d ℓ : ℕ} (hq : 0 < q) (hc : 0 < c)
    (hcop : c.Coprime q) (hcop_dl : c.Coprime (d * ℓ))
    (heq : q * (r * e) + d * ℓ = c) (a h : ℤ) :
    letI : NeZero c := ⟨hc.ne'⟩
    SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * ((((c : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)) =
      SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((q : ℝ) * (c : ℝ))) *
        ZMod.stdAddChar ((((a * h : ℤ) : ZMod c) * ((r * e : ℕ) : ZMod c)) *
          ((d * ℓ : ℕ) : ZMod c)⁻¹) := by
  let : NeZero q := ⟨hq.ne'⟩
  let : NeZero c := ⟨hc.ne'⟩
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  set u_q : ℕ := ((c : ZMod q)⁻¹).val
  set u_c : ℕ := ((q : ZMod c)⁻¹).val
  have hmod_q : (q : ℤ) ∣ ((c : ℤ) * (u_q : ℤ) + (q : ℤ) * (u_c : ℤ) - 1) := by
    have hu : IsUnit (c : ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hcop
    have hmul : (c : ZMod q) * (u_q : ZMod q) = 1 := by
      dsimp only [u_q]; rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hu]
    have hz : (((c : ℤ) * (u_q : ℤ) + (q : ℤ) * (u_c : ℤ) - 1 : ℤ) : ZMod q) = 0 := by
      push_cast; simp [hmul]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz
  have hmod_c : (c : ℤ) ∣ ((c : ℤ) * (u_q : ℤ) + (q : ℤ) * (u_c : ℤ) - 1) := by
    have hu : IsUnit (q : ZMod c) := (ZMod.isUnit_iff_coprime q c).mpr hcop.symm
    have hmul : (q : ZMod c) * (u_c : ZMod c) = 1 := by
      dsimp only [u_c]; rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hu]
    have hz : (((c : ℤ) * (u_q : ℤ) + (q : ℤ) * (u_c : ℤ) - 1 : ℤ) : ZMod c) = 0 := by
      push_cast; simp [hmul]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ c).mp hz
  have hmod_qc : ((q * c : ℕ) : ℤ) ∣ ((c : ℤ) * (u_q : ℤ) + (q : ℤ) * (u_c : ℤ) - 1) := by
    have hcopZ : IsCoprime (q : ℤ) (c : ℤ) := by exact_mod_cast hcop.symm.isCoprime
    push_cast
    exact hcopZ.mul_dvd hmod_q hmod_c
  obtain ⟨k, hk⟩ := hmod_qc
  have hfrac : ((u_q : ℝ) / (q : ℝ)) + ((u_c : ℝ) / (c : ℝ)) =
      (1 : ℝ) / ((q : ℝ) * (c : ℝ)) + (k : ℝ) := by
    have hkR : (c : ℝ) * (u_q : ℝ) + (q : ℝ) * (u_c : ℝ) - 1 = (q : ℝ) * (c : ℝ) * (k : ℝ) := by
      exact_mod_cast hk
    field_simp [hqR.ne', hcR.ne']
    linarith
  have hrec_eC : SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * (u_q : ℝ)) / (q : ℝ)) =
      SwitchSqrt.eC (((a : ℝ) * (h : ℝ)) / ((q : ℝ) * (c : ℝ))) *
        SwitchSqrt.eC (-(((a : ℝ) * (h : ℝ) * (u_c : ℝ)) / (c : ℝ))) := by
    have harg : ((a : ℝ) * (h : ℝ) * (u_q : ℝ)) / (q : ℝ) =
        ((a : ℝ) * (h : ℝ)) / ((q : ℝ) * (c : ℝ)) +
          (-(((a : ℝ) * (h : ℝ) * (u_c : ℝ)) / (c : ℝ))) + ((a * h * k : ℤ) : ℝ) := by
      push_cast
      have := congrArg (fun t : ℝ => (a : ℝ) * (h : ℝ) * t) hfrac
      linarith [show (a : ℝ) * (h : ℝ) * ((u_q : ℝ) / (q : ℝ) + (u_c : ℝ) / (c : ℝ)) =
        (a : ℝ) * (h : ℝ) * (u_q : ℝ) / (q : ℝ) + (a : ℝ) * (h : ℝ) * (u_c : ℝ) / (c : ℝ) by ring,
        show (a : ℝ) * (h : ℝ) * (1 / ((q : ℝ) * (c : ℝ)) + (k : ℝ)) =
        (a : ℝ) * (h : ℝ) / ((q : ℝ) * (c : ℝ)) + (a : ℝ) * (h : ℝ) * (k : ℝ) by ring]
    rw [harg, ← phase_eq_eC, Additive.phase_add, Additive.phase_int, mul_one, Additive.phase_add,
      phase_eq_eC, phase_eq_eC]
  rw [hrec_eC]
  congr 1

  have hq_inv_eq : -((u_c : ℤ) : ZMod c) = ((r * e : ℕ) : ZMod c) * ((d * ℓ : ℕ) : ZMod c)⁻¹ := by
    have huc_eq : ((u_c : ℤ) : ZMod c) = (q : ZMod c)⁻¹ := by
      dsimp only [u_c]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [huc_eq]
    have hq_unit : IsUnit (q : ZMod c) := (ZMod.isUnit_iff_coprime q c).mpr hcop.symm
    have hdl_unit : IsUnit ((d * ℓ : ℕ) : ZMod c) := (ZMod.isUnit_iff_coprime (d * ℓ) c).mpr hcop_dl.symm
    have hmod_heq : (q : ZMod c) * ((r * e : ℕ) : ZMod c) = -((d * ℓ : ℕ) : ZMod c) := by
      have h1 : ((q * (r * e) + d * ℓ : ℕ) : ZMod c) = 0 := by rw [heq, ZMod.natCast_self]
      rw [Nat.cast_add, Nat.cast_mul] at h1
      exact eq_neg_of_add_eq_zero_left h1
    have h1 := congrArg (fun z : ZMod c => (q : ZMod c)⁻¹ * (z * ((d * ℓ : ℕ) : ZMod c)⁻¹)) hmod_heq
    have hmul_q : (q : ZMod c)⁻¹ * (q : ZMod c) = 1 := by
      rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hq_unit
    have hmul_dl : ((d * ℓ : ℕ) : ZMod c) * ((d * ℓ : ℕ) : ZMod c)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ hdl_unit
    calc -((q : ZMod c)⁻¹)
        = (q : ZMod c)⁻¹ * (-((d * ℓ : ℕ) : ZMod c) * ((d * ℓ : ℕ) : ZMod c)⁻¹) := by
            rw [neg_mul, hmul_dl, mul_neg, mul_one]
      _ = (q : ZMod c)⁻¹ * ((q : ZMod c) * ((r * e : ℕ) : ZMod c) * ((d * ℓ : ℕ) : ZMod c)⁻¹) := by
            exact h1.symm
      _ = ((q : ZMod c)⁻¹ * (q : ZMod c)) * (((r * e : ℕ) : ZMod c) * ((d * ℓ : ℕ) : ZMod c)⁻¹) := by ring
      _ = ((r * e : ℕ) : ZMod c) * ((d * ℓ : ℕ) : ZMod c)⁻¹ := by rw [hmul_q, one_mul]
  have harg_std : (-(((a : ℝ) * (h : ℝ) * (u_c : ℝ)) / (c : ℝ))) =
      ((-(a * h * (u_c : ℤ)) : ℤ) : ℝ) / (c : ℝ) := by push_cast; ring
  rw [harg_std, ← phase_eq_eC, ← stdAddChar_intCast_eq_phase]
  congr 1
  rw [show (((-(a * h * (u_c : ℤ)) : ℤ) : ZMod c)) =
      (((a * h : ℤ) : ZMod c)) * (-((u_c : ℤ) : ZMod c)) by push_cast; ring, hq_inv_eq]
  ring

private lemma hasDerivAt_eC_mul (c x : ℝ) :
    HasDerivAt (fun s : ℝ => SwitchSqrt.eC (s * c))
      ((2 * Real.pi * Complex.I * (c : ℂ)) * SwitchSqrt.eC (x * c)) x := by
  have h1 : HasDerivAt (fun s : ℝ => s * c) c x := by
    simpa only [one_mul] using (hasDerivAt_id' x).mul_const c
  have h2 : HasDerivAt (fun s : ℝ => (2 * Real.pi * Complex.I : ℂ) * ((s * c : ℝ) : ℂ))
      ((2 * Real.pi * Complex.I : ℂ) * (c : ℂ)) x :=
    h1.ofReal_comp.const_mul (2 * Real.pi * Complex.I)
  have h3 := h2.cexp
  have heq : (fun s : ℝ => Complex.exp ((2 * Real.pi * Complex.I : ℂ) * ((s * c : ℝ) : ℂ))) =
      fun s : ℝ => SwitchSqrt.eC (s * c) := by
    funext s; unfold SwitchSqrt.eC; congr 1; push_cast; ring
  rw [heq] at h3
  rw [← congrFun heq x]
  convert h3 using 1
  ring


lemma norm_eC_sub_one_le (t : ℝ) : ‖SwitchSqrt.eC t - 1‖ ≤ 2 * Real.pi * |t| := by
  have h1 : SwitchSqrt.eC t - 1 =
      ∫ s in (0 : ℝ)..1, (2 * Real.pi * Complex.I * (t : ℂ)) * SwitchSqrt.eC (s * t) := by
    have hcont : Continuous (fun s : ℝ => (2 * Real.pi * Complex.I * (t : ℂ)) * SwitchSqrt.eC (s * t)) := by
      unfold SwitchSqrt.eC; fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_eC_mul t s) (hcont.intervalIntegrable 0 1)
    have h1' : SwitchSqrt.eC (1 * t) = SwitchSqrt.eC t := by rw [one_mul]
    have h0' : SwitchSqrt.eC (0 * t) = 1 := by simp [SwitchSqrt.eC]
    rw [h1', h0'] at hftc
    exact hftc.symm
  rw [h1]
  have hbd : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖(2 * Real.pi * Complex.I * (t : ℂ)) * SwitchSqrt.eC (s * t)‖ ≤ 2 * Real.pi * |t| := by
    intro s _
    have he : ‖SwitchSqrt.eC (s * t)‖ = 1 := by
      rw [← phase_eq_eC]; unfold Additive.phase; rw [Complex.norm_exp_I_mul_ofReal]
    rw [norm_mul, he, mul_one, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
    ring_nf; exact le_rfl
  calc ‖∫ s in (0 : ℝ)..1, (2 * Real.pi * Complex.I * (t : ℂ)) * SwitchSqrt.eC (s * t)‖
      ≤ (2 * Real.pi * |t|) * |1 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
          rw [Set.uIoc_of_le zero_le_one] at hs; exact hbd s hs
    _ = 2 * Real.pi * |t| := by norm_num



theorem bumpFun_mul_bumpHat_div_q_eq_integral {q : ℕ} (hq : 0 < q) {Q M : ℝ}
    (hQ : 0 < Q) (h : ℤ) :
    ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
      (SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) / (q : ℂ)) =
      (1 / (Q : ℂ)) * ∫ u in Set.Icc ((1 : ℝ) / 5) 5,
        (SwitchSqrt.bumpC ((q : ℝ) / Q) * SwitchSqrt.bumpC (((q : ℝ) / Q) * u)) *
          SwitchSqrt.eC (-(h : ℝ) * M * u / Q) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  by_cases h0 : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0
  · simp [SwitchSqrt.bumpC, h0]
  · have hq_lo : (1 / 2 : ℝ) < (q : ℝ) / Q := by
      by_contra hle; exact h0 (SwitchSqrt.bumpFun_eq_zero_of_le (not_lt.mp hle))
    have hq_hi : (q : ℝ) / Q < 5 / 2 := by
      by_contra hge; exact h0 (SwitchSqrt.bumpFun_eq_zero_of_ge (not_lt.mp hge))
    have haff := bumpHat_affine hqR hQ ((h : ℝ) * M / (q : ℝ)) 0
    have he0 : SwitchSqrt.eC (0 * ((h : ℝ) * M / (q : ℝ))) = 1 := by simp [SwitchSqrt.eC]
    rw [he0, mul_one, Complex.ofReal_natCast] at haff
    simp only [add_zero] at haff
    rw [haff]
    have hsupp : ∀ u : ℝ, u ∉ Set.Icc ((1 : ℝ) / 5) 5 →
        SwitchSqrt.bumpC (((q : ℝ) / Q) * u) *
          SwitchSqrt.eC (-(((q : ℝ) / Q) * u * ((h : ℝ) * M / (q : ℝ)))) = 0 := by
      intro u hu
      have hb0 : SwitchSqrt.bumpFun (((q : ℝ) / Q) * u) = 0 := by
        rcases lt_or_ge u ((1 : ℝ) / 5) with hlt | hge
        · apply SwitchSqrt.bumpFun_eq_zero_of_le
          by_cases hu0 : u ≤ 0
          · exact (mul_nonpos_of_nonneg_of_nonpos (div_pos hqR hQ).le hu0).trans (by norm_num)
          · push Not at hu0
            calc ((q : ℝ) / Q) * u ≤ (5 / 2) * (1 / 5) :=
                  mul_le_mul hq_hi.le hlt.le hu0.le (by norm_num)
              _ = 1 / 2 := by norm_num
        · have hgt : 5 < u := lt_of_not_ge fun hle => hu ⟨hge, hle⟩
          apply SwitchSqrt.bumpFun_eq_zero_of_ge
          calc (5 / 2 : ℝ) = (1 / 2) * 5 := by norm_num
            _ ≤ ((q : ℝ) / Q) * u := mul_le_mul hq_lo.le hgt.le (by norm_num) (div_pos hqR hQ).le
      simp [SwitchSqrt.bumpC, hb0]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    rw [← mul_assoc, mul_comm ((SwitchSqrt.bumpFun _ : ℝ) : ℂ), mul_assoc,
      ← MeasureTheory.integral_const_mul]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
    have he : -(((q : ℝ) / Q) * u * ((h : ℝ) * M / (q : ℝ))) = -(h : ℝ) * M * u / Q := by
      field_simp [hqR.ne', hQ.ne']
    rw [he]
    unfold SwitchSqrt.bumpC
    ring





def trap (δ u : ℝ) : ℂ :=
  if u ≤ -δ then 0
  else if u ≤ δ then (((u + δ) / (2 * δ) : ℝ) : ℂ)
  else if u ≤ 10 then 1
  else if u ≤ 10 + 2 * δ then (((10 + 2 * δ - u) / (2 * δ) : ℝ) : ℂ)
  else 0

lemma trap_eq_one {δ u : ℝ} (hδ : 0 < δ) (h1 : δ ≤ u) (h2 : u ≤ 10) : trap δ u = 1 := by
  unfold trap
  have h1' : ¬ u ≤ -δ := by linarith
  by_cases heq : u = δ
  · rw [heq]
    have h1'' : ¬ δ ≤ -δ := by linarith
    simp only [h1'', le_refl, ↓reduceIte]
    have h2δ : (2 * δ : ℝ) ≠ 0 := by linarith
    have : (δ + δ) / (2 * δ) = 1 := by field_simp [h2δ]; ring
    rw [this, Complex.ofReal_one]
  · have h2' : ¬ u ≤ δ := fun h => heq (le_antisymm h h1)
    simp only [h1', h2', h2, ↓reduceIte]

lemma trap_eq_zero_of_le {δ u : ℝ} (h : u ≤ -δ) : trap δ u = 0 := by
  unfold trap; simp only [h, ↓reduceIte]

lemma trap_eq_zero_of_ge {δ u : ℝ} (hδ : 0 < δ) (h : 10 + 2 * δ ≤ u) : trap δ u = 0 := by
  unfold trap
  have h1 : ¬ u ≤ -δ := by linarith
  have h2 : ¬ u ≤ δ := by linarith
  have h3 : ¬ u ≤ 10 := by linarith
  by_cases heq : u = 10 + 2 * δ
  · subst heq; simp only [h1, h2, h3, le_refl, ↓reduceIte]
    have : (10 + 2 * δ - (10 + 2 * δ)) / (2 * δ) = 0 := by ring
    rw [this, Complex.ofReal_zero]
  · have h4 : ¬ u ≤ 10 + 2 * δ := fun hle => heq (le_antisymm hle h)
    simp only [h1, h2, h3, h4, ↓reduceIte]

lemma trap_continuous {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : Continuous (trap δ) := by
  have heq : trap δ = fun u : ℝ =>
      ((max 0 (min 1 (min ((u + δ) / (2 * δ)) ((10 + 2 * δ - u) / (2 * δ)))) : ℝ) : ℂ) := by
    funext u
    unfold trap
    have h2δ : 0 < 2 * δ := by linarith
    split_ifs with h1 h2 h3 h4
    · have ha : (u + δ) / (2 * δ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h2δ.le
      have hb : min ((u + δ) / (2 * δ)) ((10 + 2 * δ - u) / (2 * δ)) ≤ 0 := (min_le_left _ _).trans ha
      have hc : min 1 (min ((u + δ) / (2 * δ)) ((10 + 2 * δ - u) / (2 * δ))) ≤ 0 := (min_le_right _ _).trans hb
      rw [max_eq_left hc, Complex.ofReal_zero]
    · have ha0 : 0 ≤ (u + δ) / (2 * δ) := div_nonneg (by linarith) h2δ.le
      have ha1 : (u + δ) / (2 * δ) ≤ 1 := (div_le_one h2δ).mpr (by linarith)
      have hb1 : 1 ≤ (10 + 2 * δ - u) / (2 * δ) := (one_le_div h2δ).mpr (by linarith)
      rw [min_eq_left (ha1.trans hb1), min_eq_right ha1, max_eq_right ha0]
    · have ha1 : 1 ≤ (u + δ) / (2 * δ) := (one_le_div h2δ).mpr (by linarith)
      have hb1 : 1 ≤ (10 + 2 * δ - u) / (2 * δ) := (one_le_div h2δ).mpr (by linarith)
      rw [min_eq_left (le_min ha1 hb1), max_eq_right zero_le_one, Complex.ofReal_one]
    · have ha1 : 1 ≤ (u + δ) / (2 * δ) := (one_le_div h2δ).mpr (by linarith)
      have hb0 : 0 ≤ (10 + 2 * δ - u) / (2 * δ) := div_nonneg (by linarith) h2δ.le
      have hb1 : (10 + 2 * δ - u) / (2 * δ) ≤ 1 := (div_le_one h2δ).mpr (by linarith)
      rw [min_eq_right (hb1.trans ha1), min_eq_right hb1, max_eq_right hb0]
    · have hb : (10 + 2 * δ - u) / (2 * δ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h2δ.le
      have hc : min 1 (min ((u + δ) / (2 * δ)) ((10 + 2 * δ - u) / (2 * δ))) ≤ 0 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans hb)
      rw [max_eq_left hc, Complex.ofReal_zero]
  rw [heq]
  fun_prop

lemma trap_integrable {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : Integrable (trap δ) := by
  have hcs : HasCompactSupport (trap δ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -δ) (b := 10 + 2 * δ)) ?_
    intro u hu
    simp only [Function.mem_support, ne_eq] at hu
    refine ⟨?_, ?_⟩
    · by_contra hlt; exact hu (trap_eq_zero_of_le (le_of_not_ge hlt))
    · by_contra hgt; exact hu (trap_eq_zero_of_ge hδ (le_of_not_ge hgt))
  exact (trap_continuous hδ hδ1).integrable_of_hasCompactSupport hcs

private lemma intervalIntegral_eC_neg {a b ξ : ℝ} (hξ : ξ ≠ 0) :
    (∫ u in a..b, SwitchSqrt.eC (-(u * ξ))) =
      (SwitchSqrt.eC (-(b * ξ)) - SwitchSqrt.eC (-(a * ξ))) / (-(2 * Real.pi * Complex.I * (ξ : ℂ))) := by
  set α : ℂ := -(2 * Real.pi * Complex.I * (ξ : ℂ))
  have hne : α ≠ 0 := by
    refine neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_)
    · exact_mod_cast Real.pi_pos.ne'
    · exact_mod_cast hξ
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => SwitchSqrt.eC (-(x * ξ)) / α) (SwitchSqrt.eC (-(u * ξ))) u := by
    intro u _
    have h0 : (fun x : ℝ => SwitchSqrt.eC (-(x * ξ))) = fun x : ℝ => SwitchSqrt.eC (x * (-ξ)) := by
      funext x; congr 1; ring
    have h1 : HasDerivAt (fun x : ℝ => SwitchSqrt.eC (-(x * ξ))) (α * SwitchSqrt.eC (-(u * ξ))) u := by
      rw [h0]
      convert hasDerivAt_eC_mul (-ξ) u using 1
      dsimp only [α]; push_cast; ring
    simpa [mul_div_cancel_left₀ _ hne] using h1.div_const α
  have hcont : Continuous (fun u : ℝ => SwitchSqrt.eC (-(u * ξ))) := by unfold SwitchSqrt.eC; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b), sub_div]

private lemma intervalIntegral_linear_eC_neg {a b c₀ c₁ ξ : ℝ} (hξ : ξ ≠ 0) :
    (∫ u in a..b, ((c₀ + c₁ * u : ℝ) : ℂ) * SwitchSqrt.eC (-(u * ξ))) =
      (((c₀ + c₁ * b : ℝ) : ℂ) * SwitchSqrt.eC (-(b * ξ)) -
        ((c₀ + c₁ * a : ℝ) : ℂ) * SwitchSqrt.eC (-(a * ξ))) / (-(2 * Real.pi * Complex.I * (ξ : ℂ))) -
      (c₁ : ℂ) * (SwitchSqrt.eC (-(b * ξ)) - SwitchSqrt.eC (-(a * ξ))) /
        (-(2 * Real.pi * Complex.I * (ξ : ℂ))) ^ 2 := by
  set α : ℂ := -(2 * Real.pi * Complex.I * (ξ : ℂ))
  have hα : α ≠ 0 := by
    refine neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_)
    · exact_mod_cast Real.pi_pos.ne'
    · exact_mod_cast hξ
  let F (u : ℝ) : ℂ :=
    (((c₀ + c₁ * u : ℝ) : ℂ) / α - (c₁ : ℂ) / α ^ 2) * SwitchSqrt.eC (-(u * ξ))
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt F (((c₀ + c₁ * u : ℝ) : ℂ) * SwitchSqrt.eC (-(u * ξ))) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ => (((c₀ + c₁ * x : ℝ) : ℂ) / α - (c₁ : ℂ) / α ^ 2))
        ((c₁ : ℂ) / α) u := by
      have h1 : HasDerivAt (fun x : ℝ => c₀ + c₁ * x) c₁ u := by
        simpa only [mul_one] using ((hasDerivAt_id' u).const_mul c₁).const_add c₀
      simpa only [sub_zero] using (h1.ofReal_comp.div_const α).sub_const ((c₁ : ℂ) / α ^ 2)
    have h0 : (fun x : ℝ => SwitchSqrt.eC (-(x * ξ))) = fun x : ℝ => SwitchSqrt.eC (x * (-ξ)) := by
      funext x; congr 1; ring
    have hexp : HasDerivAt (fun x : ℝ => SwitchSqrt.eC (-(x * ξ))) (α * SwitchSqrt.eC (-(u * ξ))) u := by
      rw [h0]
      convert hasDerivAt_eC_mul (-ξ) u using 1
      dsimp only [α]; push_cast; ring
    have hprod := hlin.mul hexp
    convert hprod using 1
    field_simp [hα]
    ring
  have hcont : Continuous (fun u : ℝ => ((c₀ + c₁ * u : ℝ) : ℂ) * SwitchSqrt.eC (-(u * ξ))) := by
    unfold SwitchSqrt.eC; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  dsimp only [F]
  field_simp [hα]
  ring


theorem fourier_trap_eq {δ ξ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hξ : ξ ≠ 0) :
    𝓕 (trap δ) ξ =
      (SwitchSqrt.eC (δ * ξ) - SwitchSqrt.eC (-(δ * ξ))) *
        (1 - SwitchSqrt.eC (-((10 + δ) * ξ))) /
          ((2 * δ : ℂ) * (-(2 * Real.pi * Complex.I * (ξ : ℂ))) ^ 2) := by
  rw [SwitchSqrt.fourier_real_eq_eC]
  have hsupp : ∀ u : ℝ, u ∉ Set.Icc (-δ) (10 + 2 * δ) →
      SwitchSqrt.eC (-(u * ξ)) * trap δ u = 0 := by
    intro u hu
    rcases lt_or_ge u (-δ) with hlt | hge
    · rw [trap_eq_zero_of_le hlt.le, mul_zero]
    · have hgt : 10 + 2 * δ < u := lt_of_not_ge fun hle => hu ⟨hge, hle⟩
      rw [trap_eq_zero_of_ge hδ hgt.le, mul_zero]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hcont_all : Continuous (fun u : ℝ => SwitchSqrt.eC (-(u * ξ)) * trap δ u) :=
    (by unfold SwitchSqrt.eC; fun_prop : Continuous fun u : ℝ => SwitchSqrt.eC (-(u * ξ))).mul
      (trap_continuous hδ hδ1)
  have hsplit1 : (∫ u in (-δ)..(10 + 2 * δ), SwitchSqrt.eC (-(u * ξ)) * trap δ u) =
      (∫ u in (-δ)..δ, SwitchSqrt.eC (-(u * ξ)) * trap δ u) +
      (∫ u in δ..10, SwitchSqrt.eC (-(u * ξ)) * trap δ u) +
      (∫ u in (10 : ℝ)..(10 + 2 * δ), SwitchSqrt.eC (-(u * ξ)) * trap δ u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont_all.intervalIntegrable (-δ) 10) (hcont_all.intervalIntegrable 10 (10 + 2 * δ)),
      ← intervalIntegral.integral_add_adjacent_intervals (hcont_all.intervalIntegrable (-δ) δ) (hcont_all.intervalIntegrable δ 10)]
  rw [hsplit1]
  have hI1 : (∫ u in (-δ)..δ, SwitchSqrt.eC (-(u * ξ)) * trap δ u) =
      ∫ u in (-δ)..δ, (((1 / 2 : ℝ) + (1 / (2 * δ)) * u : ℝ) : ℂ) * SwitchSqrt.eC (-(u * ξ)) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le (by linarith)] at hu
    have hnot : ¬ u ≤ -δ := not_le.mpr hu.1
    rw [mul_comm]; congr 1
    unfold trap; simp only [hnot, hu.2, ↓reduceIte]
    congr 1; field_simp [hδ.ne']; ring
  have hI2 : (∫ u in δ..10, SwitchSqrt.eC (-(u * ξ)) * trap δ u) =
      ∫ u in δ..10, SwitchSqrt.eC (-(u * ξ)) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le (by linarith)] at hu
    rw [trap_eq_one hδ hu.1.le hu.2, mul_one]
  have hI3 : (∫ u in (10 : ℝ)..(10 + 2 * δ), SwitchSqrt.eC (-(u * ξ)) * trap δ u) =
      ∫ u in (10 : ℝ)..(10 + 2 * δ),
        ((((10 + 2 * δ) / (2 * δ)) + (-(1 / (2 * δ))) * u : ℝ) : ℂ) * SwitchSqrt.eC (-(u * ξ)) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le (by linarith)] at hu
    have h1 : ¬ u ≤ -δ := by linarith [hu.1]
    have h2 : ¬ u ≤ δ := by linarith [hu.1]
    have h3 : ¬ u ≤ 10 := not_le.mpr hu.1
    rw [mul_comm]; congr 1
    unfold trap; simp only [h1, h2, h3, hu.2, ↓reduceIte]
    congr 1; field_simp [hδ.ne']; ring
  rw [hI1, hI2, hI3, intervalIntegral_linear_eC_neg hξ, intervalIntegral_eC_neg hξ,
    intervalIntegral_linear_eC_neg hξ]
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  set α : ℂ := -(2 * Real.pi * Complex.I * (ξ : ℂ))
  have hα : α ≠ 0 := by
    refine neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_)
    · exact_mod_cast Real.pi_pos.ne'
    · exact_mod_cast hξ
  have he1 : SwitchSqrt.eC (-(δ * ξ)) * SwitchSqrt.eC (-((10 + δ) * ξ)) =
      SwitchSqrt.eC (-((10 + 2 * δ) * ξ)) := by
    rw [← phase_eq_eC, ← phase_eq_eC, ← phase_eq_eC, ← Additive.phase_add]; congr 1; ring
  have he2 : SwitchSqrt.eC (δ * ξ) * SwitchSqrt.eC (-((10 + δ) * ξ)) =
      SwitchSqrt.eC (-(10 * ξ)) := by
    rw [← phase_eq_eC, ← phase_eq_eC, ← phase_eq_eC, ← Additive.phase_add]; congr 1; ring
  have he3 : SwitchSqrt.eC (-(-δ * ξ)) = SwitchSqrt.eC (δ * ξ) := by congr 1; ring
  rw [he3]
  have hnum1 : ((1 / 2 + 1 / (2 * δ) * δ : ℝ) : ℂ) = 1 := by
    have : (1 / 2 : ℝ) + 1 / (2 * δ) * δ = 1 := by field_simp [hδ.ne']; ring
    rw [this, Complex.ofReal_one]
  have hnum2 : ((1 / 2 + 1 / (2 * δ) * -δ : ℝ) : ℂ) = 0 := by
    have : (1 / 2 : ℝ) + 1 / (2 * δ) * -δ = 0 := by field_simp [hδ.ne']; ring
    rw [this, Complex.ofReal_zero]
  have hnum3 : (((10 + 2 * δ) / (2 * δ) + -(1 / (2 * δ)) * (10 + 2 * δ) : ℝ) : ℂ) = 0 := by
    have : (10 + 2 * δ) / (2 * δ) + -(1 / (2 * δ)) * (10 + 2 * δ) = 0 := by field_simp [hδ.ne']; ring
    rw [this, Complex.ofReal_zero]
  have hnum4 : (((10 + 2 * δ) / (2 * δ) + -(1 / (2 * δ)) * 10 : ℝ) : ℂ) = 1 := by
    have : (10 + 2 * δ) / (2 * δ) + -(1 / (2 * δ)) * 10 = 1 := by field_simp [hδ.ne']; ring
    rw [this, Complex.ofReal_one]
  rw [hnum1, hnum2, hnum3, hnum4]
  have hrhs_exp : (SwitchSqrt.eC (δ * ξ) - SwitchSqrt.eC (-(δ * ξ))) *
      (1 - SwitchSqrt.eC (-((10 + δ) * ξ))) =
      SwitchSqrt.eC (δ * ξ) - SwitchSqrt.eC (-(δ * ξ)) - SwitchSqrt.eC (-(10 * ξ)) +
        SwitchSqrt.eC (-((10 + 2 * δ) * ξ)) := by
    calc _ = SwitchSqrt.eC (δ * ξ) - SwitchSqrt.eC (-(δ * ξ)) -
              SwitchSqrt.eC (δ * ξ) * SwitchSqrt.eC (-((10 + δ) * ξ)) +
              SwitchSqrt.eC (-(δ * ξ)) * SwitchSqrt.eC (-((10 + δ) * ξ)) := by ring
      _ = _ := by rw [he1, he2]
  rw [hrhs_exp]
  push_cast
  field_simp [hδc, hα]
  ring



lemma norm_fourier_trap_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : ℝ) :
    ‖𝓕 (trap δ) ξ‖ ≤ 13 ∧
      (ξ ≠ 0 → ‖𝓕 (trap δ) ξ‖ ≤ 1 / |ξ| ∧ ‖𝓕 (trap δ) ξ‖ ≤ 1 / (δ * ξ ^ 2)) := by
  have hbd_all : ‖𝓕 (trap δ) ξ‖ ≤ 13 := by
    rw [SwitchSqrt.fourier_real_eq_eC]
    have hsupp : ∀ u : ℝ, u ∉ Set.Icc (-δ) (10 + 2 * δ) →
        SwitchSqrt.eC (-(u * ξ)) * trap δ u = 0 := by
      intro u hu
      rcases lt_or_ge u (-δ) with hlt | hge
      · rw [trap_eq_zero_of_le hlt.le, mul_zero]
      · rw [trap_eq_zero_of_ge hδ (lt_of_not_ge fun hle => hu ⟨hge, hle⟩).le, mul_zero]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have h1 : ∀ u ∈ Set.uIoc (-δ) (10 + 2 * δ), ‖SwitchSqrt.eC (-(u * ξ)) * trap δ u‖ ≤ 1 := by
      intro u _
      have he : ‖SwitchSqrt.eC (-(u * ξ))‖ = 1 := by
        rw [← phase_eq_eC]; unfold Additive.phase; rw [Complex.norm_exp_I_mul_ofReal]
      rw [norm_mul, he, one_mul]
      unfold trap
      have h2δ : 0 < 2 * δ := by linarith
      split_ifs with h1 h2 h3 h4
      · simp
      · rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) h2δ.le)]
        exact (div_le_one h2δ).mpr (by linarith)
      · simp
      · rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) h2δ.le)]
        exact (div_le_one h2δ).mpr (by linarith)
      · simp
    calc ‖∫ u in (-δ)..(10 + 2 * δ), SwitchSqrt.eC (-(u * ξ)) * trap δ u‖
        ≤ 1 * |(10 + 2 * δ) - (-δ)| := intervalIntegral.norm_integral_le_of_norm_le_const h1
      _ = 10 + 3 * δ := by rw [one_mul, abs_of_nonneg (by linarith)]; ring
      _ ≤ 13 := by linarith
  refine ⟨hbd_all, fun hξ => ?_⟩
  rw [fourier_trap_eq hδ hδ1 hξ, norm_div, norm_mul, norm_mul, norm_pow]
  have hden : ‖(2 * δ : ℂ)‖ * ‖-(2 * Real.pi * Complex.I * (ξ : ℂ))‖ ^ 2 =
      8 * Real.pi ^ 2 * δ * ξ ^ 2 := by
    have h1 : ‖(2 * δ : ℂ)‖ = 2 * δ := by
      rw [show (2 * δ : ℂ) = ((2 * δ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have h2 : ‖-(2 * Real.pi * Complex.I * (ξ : ℂ))‖ = 2 * Real.pi * |ξ| := by
      rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
      ring
    rw [h1, h2, mul_pow, mul_pow, sq_abs]; ring
  rw [hden]
  have he_diff1 : ‖SwitchSqrt.eC (δ * ξ) - SwitchSqrt.eC (-(δ * ξ))‖ ≤ 4 * Real.pi * δ * |ξ| := by
    have hrew : SwitchSqrt.eC (δ * ξ) - SwitchSqrt.eC (-(δ * ξ)) =
        SwitchSqrt.eC (-(δ * ξ)) * (SwitchSqrt.eC (2 * δ * ξ) - 1) := by
      rw [mul_sub, mul_one, ← phase_eq_eC, ← phase_eq_eC, ← phase_eq_eC, ← Additive.phase_add]
      congr 2; ring
    have he1 : ‖SwitchSqrt.eC (-(δ * ξ))‖ = 1 := by
      rw [← phase_eq_eC]; unfold Additive.phase; rw [Complex.norm_exp_I_mul_ofReal]
    rw [hrew, norm_mul, he1, one_mul]
    calc ‖SwitchSqrt.eC (2 * δ * ξ) - 1‖ ≤ 2 * Real.pi * |2 * δ * ξ| := norm_eC_sub_one_le _
      _ = 4 * Real.pi * δ * |ξ| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hδ]; ring
  have he_diff2 : ‖SwitchSqrt.eC (δ * ξ) - SwitchSqrt.eC (-(δ * ξ))‖ ≤ 2 := by
    have h1 : ‖SwitchSqrt.eC (δ * ξ)‖ = 1 := by
      rw [← phase_eq_eC]; unfold Additive.phase; rw [Complex.norm_exp_I_mul_ofReal]
    have h2 : ‖SwitchSqrt.eC (-(δ * ξ))‖ = 1 := by
      rw [← phase_eq_eC]; unfold Additive.phase; rw [Complex.norm_exp_I_mul_ofReal]
    calc ‖SwitchSqrt.eC (δ * ξ) - SwitchSqrt.eC (-(δ * ξ))‖
        ≤ ‖SwitchSqrt.eC (δ * ξ)‖ + ‖SwitchSqrt.eC (-(δ * ξ))‖ := norm_sub_le _ _
      _ = 2 := by rw [h1, h2]; norm_num
  have h1_sub : ‖1 - SwitchSqrt.eC (-((10 + δ) * ξ))‖ ≤ 2 := by
    have h2 : ‖SwitchSqrt.eC (-((10 + δ) * ξ))‖ = 1 := by
      rw [← phase_eq_eC]; unfold Additive.phase; rw [Complex.norm_exp_I_mul_ofReal]
    calc ‖1 - SwitchSqrt.eC (-((10 + δ) * ξ))‖ ≤ ‖(1 : ℂ)‖ + ‖SwitchSqrt.eC (-((10 + δ) * ξ))‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, h2]; norm_num
  have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  have hden_pos : 0 < 8 * Real.pi ^ 2 * δ * ξ ^ 2 := by positivity
  constructor
  · calc _ ≤ (4 * Real.pi * δ * |ξ| * 2) / (8 * Real.pi ^ 2 * δ * ξ ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul he_diff1 h1_sub (norm_nonneg _) (by positivity)) hden_pos.le
      _ = 1 / (Real.pi * |ξ|) := by
          have habs : ξ ^ 2 = |ξ| ^ 2 := (sq_abs ξ).symm
          rw [habs]; field_simp [Real.pi_pos.ne', hδ.ne', (abs_pos.mpr hξ).ne']; ring
      _ ≤ 1 / |ξ| := div_le_div_of_nonneg_left zero_le_one (abs_pos.mpr hξ)
          (le_mul_of_one_le_left (abs_nonneg ξ) (by linarith))
  · calc _ ≤ (2 * 2) / (8 * Real.pi ^ 2 * δ * ξ ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul he_diff2 h1_sub (norm_nonneg _) (by norm_num)) hden_pos.le
      _ ≤ 1 / (δ * ξ ^ 2) := by
          rw [div_le_div_iff₀ hden_pos (by positivity)]
          nlinarith [sq_pos_of_ne_zero hξ, hδ, sq_nonneg (Real.pi - 3)]

private lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (hf : Integrable f)
    (heven : ∀ x : ℝ, f (-x) = f x) :
    (∫ x : ℝ, f x) = 2 * ∫ x in Set.Ioi (0 : ℝ), f x := by
  have hsplit : (∫ x : ℝ, f x) = (∫ x in Set.Iic (0 : ℝ), f x) + (∫ x in Set.Ioi (0 : ℝ), f x) := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn hf.integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ]
  have hneg : (∫ x in Set.Iic (0 : ℝ), f x) = ∫ x in Set.Ioi (0 : ℝ), f x := by
    rw [MeasureTheory.integral_Iic_eq_integral_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : 0 < x
    · have h1 : -x ∈ Set.Iio (0 : ℝ) := by simp [hx]
      have h2 : x ∈ Set.Ioi (0 : ℝ) := hx
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2, heven]
    · have h1 : -x ∉ Set.Iio (0 : ℝ) := by simp; linarith
      have h2 : x ∉ Set.Ioi (0 : ℝ) := hx
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  linarith


theorem fourier_trap_integrable_and_L1 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Integrable (𝓕 (trap δ)) ∧
      (∫ ξ : ℝ, ‖𝓕 (trap δ) ξ‖) ≤ 28 + 2 * Real.log (1 / δ) := by
  have hcont : Continuous (𝓕 (trap δ)) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (by fun_prop) (trap_integrable hδ hδ1)
  let env : ℝ → ℝ := fun ξ =>
    if |ξ| ≤ 1 then 13
    else if |ξ| ≤ 1 / δ then 1 / |ξ|
    else 1 / (δ * ξ ^ 2)
  have hpt : ∀ ξ : ℝ, ‖𝓕 (trap δ) ξ‖ ≤ env ξ := by
    intro ξ; dsimp only [env]
    have hbd := norm_fourier_trap_le hδ hδ1 ξ
    split_ifs with h1 h2
    · exact hbd.1
    · have hne : ξ ≠ 0 := by intro h0; simp [h0] at h1
      exact (hbd.2 hne).1
    · have hne : ξ ≠ 0 := by intro h0; simp [h0] at h1
      exact (hbd.2 hne).2
  have hdom : Integrable env := by
    have hdom2 : Integrable (fun ξ : ℝ => (26 / δ) * (1 + ξ ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul (26 / δ)
    refine hdom2.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · have hm1 : MeasurableSet {ξ : ℝ | |ξ| ≤ 1} := measurableSet_le measurable_norm measurable_const
      have hm2 : MeasurableSet {ξ : ℝ | |ξ| ≤ 1 / δ} := measurableSet_le measurable_norm measurable_const
      exact (Measurable.ite hm1 measurable_const
        (Measurable.ite hm2 (measurable_const.div measurable_norm)
          (measurable_const.div (measurable_const.mul (measurable_id.pow_const 2))))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by dsimp only [env]; split_ifs <;> positivity)]
      dsimp only [env]
      have h1sq : 0 < 1 + ξ ^ 2 := by positivity
      split_ifs with h1 h2
      · have hsq : ξ ^ 2 ≤ 1 := by nlinarith [abs_le.mp h1]
        rw [← div_eq_mul_inv, le_div_iff₀ h1sq]
        calc 13 * (1 + ξ ^ 2) ≤ 26 := by linarith
          _ ≤ 26 / δ := by rw [le_div_iff₀ hδ]; nlinarith
      · push Not at h1
        have hxi_pos : 0 < |ξ| := by linarith
        have hξ2_pos : 0 < ξ ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hxi_pos)
        have hsq : 1 + ξ ^ 2 ≤ 2 * ξ ^ 2 := by
          have : 1 ≤ |ξ| ^ 2 := by nlinarith
          rw [sq_abs] at this; linarith
        calc 1 / |ξ| ≤ (1 / δ) / ξ ^ 2 := by
              rw [div_le_div_iff₀ hxi_pos hξ2_pos, ← sq_abs ξ]
              nlinarith [mul_le_mul_of_nonneg_left h2 hxi_pos.le]
          _ ≤ (26 / δ) * (1 + ξ ^ 2)⁻¹ := by
              rw [← div_eq_mul_inv, div_le_div_iff₀ hξ2_pos h1sq]
              have h1' : (1 / δ) * (1 + ξ ^ 2) ≤ (2 / δ) * ξ ^ 2 := by
                calc (1 / δ) * (1 + ξ ^ 2) ≤ (1 / δ) * (2 * ξ ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
                  _ = (2 / δ) * ξ ^ 2 := by ring
              have h2' : (2 / δ) * ξ ^ 2 ≤ (26 / δ) * ξ ^ 2 :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hδ.le) (sq_nonneg ξ)
              linarith
      · push Not at h1 h2
        have hxi_pos : 0 < |ξ| := by linarith
        have hξ2_pos : 0 < ξ ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hxi_pos)
        have hsq : 1 + ξ ^ 2 ≤ 2 * ξ ^ 2 := by
          have : 1 ≤ |ξ| ^ 2 := by nlinarith
          rw [sq_abs] at this; linarith
        rw [← div_eq_mul_inv, div_le_div_iff₀ (mul_pos hδ hξ2_pos) h1sq]
        have h2' : 26 / δ * (δ * ξ ^ 2) = 26 * ξ ^ 2 := by field_simp [hδ.ne']
        nlinarith [sq_nonneg ξ]
  have hint : Integrable (𝓕 (trap δ)) :=
    hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall hpt)
  refine ⟨hint, ?_⟩
  have hmono : (∫ ξ : ℝ, ‖𝓕 (trap δ) ξ‖) ≤ ∫ ξ : ℝ, env ξ :=
    integral_mono hint.norm hdom hpt
  refine hmono.trans ?_
  have heven : ∀ ξ : ℝ, env (-ξ) = env ξ := fun ξ => by dsimp only [env]; simp
  rw [integral_even_eq_two_mul_Ioi hdom heven]
  have hinv_ge1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ).mpr hδ1
  have hsplit_pos : (∫ ξ in Set.Ioi (0 : ℝ), env ξ) =
      (∫ ξ in Set.Ioc (0 : ℝ) 1, env ξ) +
      (∫ ξ in Set.Ioc (1 : ℝ) (1 / δ), env ξ) +
      (∫ ξ in Set.Ioi (1 / δ), env ξ) := by
    have hu1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hu2 : Set.Ioi (1 : ℝ) = Set.Ioc 1 (1 / δ) ∪ Set.Ioi (1 / δ) := (Set.Ioc_union_Ioi_eq_Ioi hinv_ge1).symm
    rw [hu1, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi hdom.integrableOn hdom.integrableOn,
      hu2, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi hdom.integrableOn hdom.integrableOn]
    ring
  rw [hsplit_pos]
  have hJ1 : (∫ ξ in Set.Ioc (0 : ℝ) 1, env ξ) = 13 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hcon : ∀ ξ ∈ Set.uIoc (0 : ℝ) 1, env ξ = 13 := by
      intro ξ hξ; rw [Set.uIoc_of_le zero_le_one] at hξ
      dsimp only [env]; rw [abs_of_pos hξ.1]; simp [hξ.2]
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hcon),
      intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hJ2 : (∫ ξ in Set.Ioc (1 : ℝ) (1 / δ), env ξ) = Real.log (1 / δ) := by
    rw [← intervalIntegral.integral_of_le hinv_ge1]
    have hcon : ∀ ξ ∈ Set.uIoc (1 : ℝ) (1 / δ), env ξ = ξ⁻¹ := by
      intro ξ hξ; rw [Set.uIoc_of_le hinv_ge1] at hξ
      dsimp only [env]
      have hpos : 0 < ξ := lt_trans zero_lt_one hξ.1
      rw [abs_of_pos hpos]
      have hn1 : ¬ ξ ≤ 1 := not_le.mpr hξ.1
      simp only [hn1, hξ.2, ↓reduceIte]
      rw [one_div]
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hcon),
      integral_inv_of_pos zero_lt_one (by positivity), div_one]
  have hJ3 : (∫ ξ in Set.Ioi (1 / δ), env ξ) = 1 := by
    have hcon : Set.EqOn env (fun ξ => (1 / δ) * (ξ ^ (-2 : ℝ))) (Set.Ioi (1 / δ)) := by
      intro ξ hξ
      have hgt : 1 / δ < ξ := hξ
      have hpos : 0 < ξ := lt_trans (by positivity) hgt
      dsimp only [env]; rw [abs_of_pos hpos]
      have hn1 : ¬ ξ ≤ 1 := by linarith
      have hn2 : ¬ ξ ≤ 1 / δ := not_le.mpr hgt
      simp only [hn1, hn2, ↓reduceIte]
      rw [Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcon, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by positivity)]
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, one_div, inv_inv]
    field_simp [hδ.ne']
  rw [hJ1, hJ2, hJ3]
  linarith


theorem trap_eq_fourier_integral {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (u : ℝ) :
    trap δ u = ∫ ξ : ℝ, SwitchSqrt.eC (ξ * u) * 𝓕 (trap δ) ξ := by
  have hinv := (trap_continuous hδ hδ1).fourierInv_fourier_eq
    (trap_integrable hδ hδ1) (fourier_trap_integrable_and_L1 hδ hδ1).1
  exact (congrFun hinv u).symm.trans (SwitchSqrt.fourierInv_real_eq_eC (𝓕 (trap δ)) u)



theorem delta_indicator_eq_fourier {K L Δ : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hΔ0 : 0 ≤ Δ) (hΔ_hi : Δ ≤ K * L / 2)
    {c d ℓ : ℕ} (hc : c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊)
    (hd : d ∈ dyadicIoc K) (hℓ : ℓ ∈ dyadicIoc L) :
    let δ : ℝ := 1 / (32 * K * L)
    let X : ℝ := ((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ)
    (if Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ) then (1 : ℂ) else 0) =
      ∫ ξ : ℝ, 𝓕 (trap δ) ξ *
        (SwitchSqrt.eC (ξ * Real.log X) * SwitchSqrt.eC (-(ξ * Real.log (ℓ : ℝ)))) := by
  intro δ X
  have hKL1 : 1 ≤ K * L := by nlinarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; rw [div_le_one (by positivity)]; linarith
  have hc_lo : K * L < (c : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast (Finset.mem_Ioc.mp hc).1)
  have hc_hi : (c : ℝ) ≤ 4 * K * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hc).2).trans (Nat.floor_le (by positivity))
  have hd_lo : K < (d : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast (Finset.mem_Ioc.mp hd).1)
  have hd_hi : (d : ℝ) ≤ 2 * K := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le (by positivity))
  have hℓ_lo : L < (ℓ : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast (Finset.mem_Ioc.mp hℓ).1)
  have hℓ_hi : (ℓ : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hℓ).2).trans (Nat.floor_le (by positivity))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hdl_hi : ((d * ℓ : ℕ) : ℝ) ≤ 4 * K * L := by
    push_cast; nlinarith [mul_le_mul hd_hi hℓ_hi hℓ_pos.le (by positivity)]
  have hcΔ_pos : 0 ≤ (c : ℝ) - Δ := by linarith
  set N_c : ℕ := ⌊(c : ℝ) - Δ⌋₊
  have hNc_hi : (N_c : ℝ) ≤ 4 * K * L := (Nat.floor_le hcΔ_pos).trans (by linarith)
  have hNc_lo : K * L / 2 - 1 < (N_c : ℝ) := by linarith [Nat.lt_floor_add_one ((c : ℝ) - Δ)]
  have hX_pos : 0 < X := div_pos (by positivity) hd_pos
  set u : ℝ := Real.log (X / (ℓ : ℝ))
  have hu_eq : u = Real.log X - Real.log (ℓ : ℝ) := Real.log_div hX_pos.ne' hℓ_pos.ne'
  have hratio_eq : X / (ℓ : ℝ) = ((N_c : ℝ) + 1 / 2) / ((d * ℓ : ℕ) : ℝ) := by
    dsimp only [X]; push_cast; rw [div_div]

  have hiff : Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ) ↔ d * ℓ ≤ N_c := by
    constructor
    · intro hle; exact Nat.le_floor (by linarith)
    · intro hle; have h1 : ((d * ℓ : ℕ) : ℝ) ≤ (N_c : ℝ) := by exact_mod_cast hle
      linarith [Nat.floor_le hcΔ_pos]
  have hlog_ge : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t / 2 ≤ Real.log (1 + t) := by
    intro t ht0 ht1
    have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + t)
    have h2 : t / 2 ≤ 1 - (1 + t)⁻¹ := by
      have hpos : 0 < 1 + t := by linarith
      rw [← one_div, le_sub_iff_add_le,
        show t / 2 + 1 / (1 + t) = (t * (1 + t) + 2) / (2 * (1 + t)) by field_simp [hpos.ne'],
        div_le_one (by linarith)]
      nlinarith
    exact h2.trans h1
  have htrap_eq : (if Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ) then (1 : ℂ) else 0) = trap δ u := by
    split_ifs with hcond
    · have hle : d * ℓ ≤ N_c := hiff.mp hcond
      have hdl_pos : (0 : ℝ) < ((d * ℓ : ℕ) : ℝ) := by push_cast; positivity
      have h1 : 1 + 1 / (8 * K * L) ≤ X / (ℓ : ℝ) := by
        rw [hratio_eq, le_div_iff₀ hdl_pos]
        have hleR : ((d * ℓ : ℕ) : ℝ) ≤ (N_c : ℝ) := by exact_mod_cast hle
        have hdiv : ((d * ℓ : ℕ) : ℝ) / (8 * K * L) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith [show (1 + 1 / (8 * K * L)) * ((d * ℓ : ℕ) : ℝ) =
          ((d * ℓ : ℕ) : ℝ) + ((d * ℓ : ℕ) : ℝ) / (8 * K * L) by ring]
      have hu_lo : δ ≤ u := by
        have hlog1 : 1 / (16 * K * L) ≤ Real.log (1 + 1 / (8 * K * L)) := by
          have := hlog_ge (1 / (8 * K * L)) (by positivity) (by rw [div_le_one (by positivity)]; linarith)
          linarith [show (1 / (8 * K * L)) / 2 = 1 / (16 * K * L) by ring]
        have hlog2 : Real.log (1 + 1 / (8 * K * L)) ≤ u :=
          Real.log_le_log (by positivity) h1
        have hδle : δ ≤ 1 / (16 * K * L) := by
          dsimp only [δ]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        linarith
      have hu_hi : u ≤ 10 := by
        have hrat_hi : X / (ℓ : ℝ) ≤ 5 := by
          rw [hratio_eq, div_le_iff₀ hdl_pos]
          have hdl_lo : K * L < ((d * ℓ : ℕ) : ℝ) := by push_cast; nlinarith [mul_lt_mul hd_lo hℓ_lo.le (by positivity) (by positivity)]
          linarith
        have h5 : (5 : ℝ) ≤ Real.exp 10 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (5 : ℝ) ≤ 2 ^ (10 : ℕ) := by norm_num
            _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) he 10
            _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
        exact (Real.log_le_log (div_pos hX_pos hℓ_pos) (hrat_hi.trans h5)).trans_eq (Real.log_exp 10)
      exact (trap_eq_one hδ_pos hu_lo hu_hi).symm
    · have hgt : N_c + 1 ≤ d * ℓ := Nat.succ_le_of_lt (lt_of_not_ge (fun h => hcond (hiff.mpr h)))
      have hnum_pos : (0 : ℝ) < (N_c : ℝ) + 1 / 2 := by positivity
      have h1 : 1 + 1 / (16 * K * L) ≤ ((d * ℓ : ℕ) : ℝ) / ((N_c : ℝ) + 1 / 2) := by
        rw [le_div_iff₀ hnum_pos]
        have hgtR : (N_c : ℝ) + 1 ≤ ((d * ℓ : ℕ) : ℝ) := by exact_mod_cast hgt
        have hdiv : ((N_c : ℝ) + 1 / 2) / (16 * K * L) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith [show (1 + 1 / (16 * K * L)) * ((N_c : ℝ) + 1 / 2) =
          (N_c : ℝ) + 1 / 2 + ((N_c : ℝ) + 1 / 2) / (16 * K * L) by ring]
      have hnegu : δ ≤ -u := by
        have hneg_eq : -u = Real.log (((d * ℓ : ℕ) : ℝ) / ((N_c : ℝ) + 1 / 2)) := by
          dsimp only [u]; rw [hratio_eq, ← Real.log_inv, inv_div]
        rw [hneg_eq]
        have hlog1 : δ ≤ Real.log (1 + 1 / (16 * K * L)) := by
          have := hlog_ge (1 / (16 * K * L)) (by positivity) (by rw [div_le_one (by positivity)]; linarith)
          dsimp only [δ]
          linarith [show (1 / (16 * K * L)) / 2 = 1 / (32 * K * L) by ring]
        exact hlog1.trans (Real.log_le_log (by positivity) h1)
      exact (trap_eq_zero_of_le (by linarith)).symm
  rw [htrap_eq, trap_eq_fourier_integral hδ_pos hδ_le1 u]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [hu_eq, mul_sub, ← phase_eq_eC, ← phase_eq_eC, ← phase_eq_eC,
    sub_eq_add_neg, Additive.phase_add]
  ring





def peetreKernel (u A B_y ξ η : ℝ) : ℂ :=
  ∫ v₁ : ℝ, ∫ v₂ : ℝ,
    SwitchSqrt.bumpHat v₁ * SwitchSqrt.bumpHat v₂ *
      columnDensity (1 / 4) 1 (ξ - (v₁ + u * v₂) * A) *
      SwitchSqrt.bumpHat (η + (v₁ + u * v₂) * B_y)

private lemma norm_columnDensity_quarter_le (C₂ : ℝ)
    (hbd : ∀ w : ℝ, ‖SwitchSqrt.bumpHat w‖ ≤ C₂ / (1 + |w|) ^ 2) (w : ℝ) :
    ‖columnDensity (1 / 4) 1 w‖ ≤ 4 * C₂ / (1 + |w|) ^ 2 := by
  unfold columnDensity
  rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_mul]
  have he : ‖SwitchSqrt.eC (w * 1 / (1 / 4))‖ = 1 := by
    rw [← phase_eq_eC]; unfold Additive.phase; rw [Complex.norm_exp_I_mul_ofReal]
  rw [he, one_mul, show ((1 / 4 : ℝ)⁻¹) = 4 by norm_num]
  have h1 := hbd (w / (1 / 4))
  have h4 : (1 + |w|) ^ 2 ≤ (1 + |w / (1 / 4)|) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith [abs_nonneg w]
  calc 4 * ‖SwitchSqrt.bumpHat (w / (1 / 4))‖
      ≤ 4 * (C₂ / (1 + |w / (1 / 4)|) ^ 2) := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ 4 * (C₂ / (1 + |w|) ^ 2) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by have := (norm_nonneg (SwitchSqrt.bumpHat 0)).trans (hbd 0); simpa using this)
          (by positivity) h4) (by norm_num)
    _ = 4 * C₂ / (1 + |w|) ^ 2 := by ring

private lemma peetre_ineq {M A x v : ℝ} (hM : 1 ≤ M) (hA0 : 0 ≤ A) (hAM : A ≤ M) :
    1 + |x| / M ≤ (1 + |x - v * A|) * (1 + |v|) := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have htri : |x| ≤ |x - v * A| + |v| * A := by
    have := abs_add_le (x - v * A) (v * A)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg hA0] at this; exact this
  have h1 : |x| / M ≤ |x - v * A| / M + |v| * (A / M) := by
    calc |x| / M ≤ (|x - v * A| + |v| * A) / M := div_le_div_of_nonneg_right htri hMpos.le
      _ = |x - v * A| / M + |v| * (A / M) := by ring
  have h2 : |x - v * A| / M ≤ |x - v * A| := div_le_self (abs_nonneg _) hM
  have h3 : |v| * (A / M) ≤ |v| := mul_le_of_le_one_right (abs_nonneg v) ((div_le_one hMpos).mpr hAM)
  nlinarith [abs_nonneg (x - v * A), abs_nonneg v]

lemma integrable_inv_one_add_abs_sq :
    Integrable (fun x : ℝ => (1 + |x|) ^ (-2 : ℝ)) ∧ (∫ x : ℝ, (1 + |x|) ^ (-2 : ℝ)) = 2 := by
  have heq : (fun x : ℝ => (1 + |x|) ^ (-2 : ℝ)) = fun x : ℝ => 1 / (1 + |x|) ^ 2 := by
    funext x
    rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_div]
  rw [heq]
  have hpos_sq : ∀ x : ℝ, 0 < (1 + |x|) ^ 2 := fun x => by positivity
  have hcont : Continuous (fun x : ℝ => (1 : ℝ) / (1 + |x|) ^ 2) :=
    continuous_const.div ((continuous_const.add continuous_abs).pow 2) (fun x => (hpos_sq x).ne')
  have hint : Integrable (fun x : ℝ => (1 : ℝ) / (1 + |x|) ^ 2) := by
    refine (integrable_inv_one_add_sq.const_mul 2).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith [abs_nonneg x, hsq]
  refine ⟨hint, ?_⟩
  have heven : ∀ x : ℝ, (1 : ℝ) / (1 + |-x|) ^ 2 = 1 / (1 + |x|) ^ 2 := fun x => by simp
  rw [integral_even_eq_two_mul_Ioi hint heven]
  have hhalf : (∫ x in Set.Ioi (0 : ℝ), (1 : ℝ) / (1 + |x|) ^ 2) = 1 := by
    have hcon : Set.EqOn (fun x : ℝ => (1 : ℝ) / (1 + |x|) ^ 2)
        (fun x : ℝ => (x + 1) ^ (-2 : ℝ)) (Set.Ioi (0 : ℝ)) := by
      intro x hx
      dsimp only
      have hpos : 0 < x := hx
      rw [abs_of_pos hpos, Real.rpow_neg (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, one_div, add_comm]
    rw [setIntegral_congr_fun measurableSet_Ioi hcon,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    have hshift : (∫ x : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ => (x + 1) ^ (-2 : ℝ)) x) =
        ∫ y : ℝ, (Set.Ioi (1 : ℝ)).indicator (fun y : ℝ => y ^ (-2 : ℝ)) y := by
      rw [← MeasureTheory.integral_add_right_eq_self
        (fun y : ℝ => (Set.Ioi (1 : ℝ)).indicator (fun z : ℝ => z ^ (-2 : ℝ)) y) 1]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : 0 < x
      · have h1 : x ∈ Set.Ioi (0 : ℝ) := hx
        have h2 : x + 1 ∈ Set.Ioi (1 : ℝ) := by simp [Set.mem_Ioi]; linarith
        simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : x ∉ Set.Ioi (0 : ℝ) := hx
        have h2 : x + 1 ∉ Set.Ioi (1 : ℝ) := by simp [Set.mem_Ioi]; linarith
        simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [hshift, MeasureTheory.integral_indicator measurableSet_Ioi,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
    norm_num
  rw [hhalf]; ring

lemma continuous_columnDensity_quarter :
    Continuous (DistributionSwitch.columnDensity (1 / 4) 1) := by
  have hec : Continuous SwitchSqrt.eC := by unfold SwitchSqrt.eC; fun_prop
  have h1 : Continuous (fun v : ℝ => SwitchSqrt.eC (v * 1 / (1 / 4 : ℝ))) :=
    hec.comp ((continuous_id.mul continuous_const).div_const _)
  have h2 : Continuous (fun v : ℝ => SwitchSqrt.bumpHat (v / (1 / 4 : ℝ))) :=
    SwitchSqrt.bumpHatSchwartz.continuous.comp (continuous_id.div_const _)
  unfold DistributionSwitch.columnDensity
  simp only [Complex.real_smul]
  exact continuous_const.mul (h1.mul h2)



theorem peetreKernel_envelope :
    ∃ C_sep : ℝ, 0 < C_sep ∧
      ∀ {u A B_y M_A M_B : ℝ}, u ∈ Set.Icc ((1 : ℝ) / 5) 5 →
        1 ≤ M_A → 1 ≤ M_B → 0 ≤ A → A ≤ M_A → 0 ≤ B_y → B_y ≤ M_B →
        ∀ ξ η : ℝ,
          ‖peetreKernel u A B_y ξ η‖ ≤
            C_sep * (1 + |ξ| / M_A) ^ (-2 : ℝ) * (1 + |η| / M_B) ^ (-2 : ℝ) := by
  obtain ⟨C₆, hC₆, hbd6⟩ := SwitchSqrt.bumpHat_decay 6
  obtain ⟨C₂, hC₂, hbd2⟩ := SwitchSqrt.bumpHat_decay 2
  refine ⟨10000 * C₆ ^ 2 * C₂ ^ 2, by positivity, ?_⟩
  intro u A B_y M_A M_B hu hMA hMB hA0 hAM hB0 hBM ξ η
  have hcol : ∀ w : ℝ, ‖DistributionSwitch.columnDensity (1 / 4) 1 w‖ ≤ 4 * C₂ / (1 + |w|) ^ 2 :=
    norm_columnDensity_quarter_le C₂ hbd2
  have hu_abs : |u| ≤ 5 := by rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hu.1)]; exact hu.2
  have hinner_pt : ∀ v₁ v₂ : ℝ,
      ‖SwitchSqrt.bumpHat v₁ * SwitchSqrt.bumpHat v₂ *
        DistributionSwitch.columnDensity (1 / 4) 1 (ξ - (v₁ + u * v₂) * A) *
        SwitchSqrt.bumpHat (η + (v₁ + u * v₂) * B_y)‖ ≤
      (2500 * C₆ ^ 2 * C₂ ^ 2 * (1 + |ξ| / M_A) ^ (-2 : ℝ) * (1 + |η| / M_B) ^ (-2 : ℝ)) *
        ((1 + |v₁|) ^ (-2 : ℝ) * (1 + |v₂|) ^ (-2 : ℝ)) := by
    intro v₁ v₂
    set v : ℝ := v₁ + u * v₂
    have hv_pow : (1 + |v|) ^ 4 ≤ 625 * (1 + |v₁|) ^ 4 * (1 + |v₂|) ^ 4 := by
      have hv1 : 1 + |v| ≤ 5 * (1 + |v₁|) * (1 + |v₂|) := by
        have htri : |v| ≤ |v₁| + 5 * |v₂| := by
          calc |v₁ + u * v₂| ≤ |v₁| + |u * v₂| := abs_add_le _ _
            _ = |v₁| + |u| * |v₂| := by rw [abs_mul]
            _ ≤ |v₁| + 5 * |v₂| := by gcongr
        nlinarith [abs_nonneg v₁, abs_nonneg v₂]
      calc (1 + |v|) ^ 4 ≤ (5 * (1 + |v₁|) * (1 + |v₂|)) ^ 4 := pow_le_pow_left₀ (by positivity) hv1 4
        _ = 625 * (1 + |v₁|) ^ 4 * (1 + |v₂|) ^ 4 := by ring
    have hp1 : (1 + |ξ| / M_A) ^ 2 ≤ (1 + |ξ - v * A|) ^ 2 * (1 + |v|) ^ 2 := by
      have := peetre_ineq hMA hA0 hAM (x := ξ) (v := v)
      calc (1 + |ξ| / M_A) ^ 2 ≤ ((1 + |ξ - v * A|) * (1 + |v|)) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        _ = _ := by ring
    have hp2 : (1 + |η| / M_B) ^ 2 ≤ (1 + |η + v * B_y|) ^ 2 * (1 + |v|) ^ 2 := by
      have := peetre_ineq hMB hB0 hBM (x := η) (v := -v)
      rw [neg_mul, sub_neg_eq_add, abs_neg] at this
      calc (1 + |η| / M_B) ^ 2 ≤ ((1 + |η + v * B_y|) * (1 + |v|)) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        _ = _ := by ring
    have hprod_p : (1 + |ξ| / M_A) ^ 2 * (1 + |η| / M_B) ^ 2 ≤
        (1 + |ξ - v * A|) ^ 2 * (1 + |η + v * B_y|) ^ 2 * (1 + |v|) ^ 4 := by
      have := mul_le_mul hp1 hp2 (by positivity) (by positivity)
      linarith [show (1 + |ξ - v * A|) ^ 2 * (1 + |v|) ^ 2 * ((1 + |η + v * B_y|) ^ 2 * (1 + |v|) ^ 2) =
        (1 + |ξ - v * A|) ^ 2 * (1 + |η + v * B_y|) ^ 2 * (1 + |v|) ^ 4 by ring]
    have hinv_p : 1 / ((1 + |ξ - v * A|) ^ 2 * (1 + |η + v * B_y|) ^ 2) ≤
        (1 + |v|) ^ 4 / ((1 + |ξ| / M_A) ^ 2 * (1 + |η| / M_B) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖SwitchSqrt.bumpHat v₁‖ * ‖SwitchSqrt.bumpHat v₂‖ *
          ‖DistributionSwitch.columnDensity (1 / 4) 1 (ξ - v * A)‖ *
          ‖SwitchSqrt.bumpHat (η + v * B_y)‖
        ≤ (C₆ / (1 + |v₁|) ^ 6) * (C₆ / (1 + |v₂|) ^ 6) *
          (4 * C₂ / (1 + |ξ - v * A|) ^ 2) * (C₂ / (1 + |η + v * B_y|) ^ 2) := by
          gcongr
          · exact hbd6 v₁
          · exact hbd6 v₂
          · exact hcol (ξ - v * A)
          · exact hbd2 (η + v * B_y)
      _ = (4 * C₆ ^ 2 * C₂ ^ 2 / ((1 + |v₁|) ^ 6 * (1 + |v₂|) ^ 6)) *
          (1 / ((1 + |ξ - v * A|) ^ 2 * (1 + |η + v * B_y|) ^ 2)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (4 * C₆ ^ 2 * C₂ ^ 2 / ((1 + |v₁|) ^ 6 * (1 + |v₂|) ^ 6)) *
          ((1 + |v|) ^ 4 / ((1 + |ξ| / M_A) ^ 2 * (1 + |η| / M_B) ^ 2)) := by
          gcongr
      _ ≤ (4 * C₆ ^ 2 * C₂ ^ 2 / ((1 + |v₁|) ^ 6 * (1 + |v₂|) ^ 6)) *
          ((625 * (1 + |v₁|) ^ 4 * (1 + |v₂|) ^ 4) / ((1 + |ξ| / M_A) ^ 2 * (1 + |η| / M_B) ^ 2)) := by
          gcongr
      _ = (2500 * C₆ ^ 2 * C₂ ^ 2 * (1 + |ξ| / M_A) ^ (-2 : ℝ) * (1 + |η| / M_B) ^ (-2 : ℝ)) *
          ((1 + |v₁|) ^ (-2 : ℝ) * (1 + |v₂|) ^ (-2 : ℝ)) := by
          have hr1 : ∀ y : ℝ, 0 < y → y ^ (-2 : ℝ) = 1 / y ^ 2 := fun y hy => by
            rw [Real.rpow_neg hy.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
          rw [hr1 _ (by positivity), hr1 _ (by positivity), hr1 _ (by positivity), hr1 _ (by positivity)]
          field_simp [show (1 + |v₁|) ≠ 0 by positivity, show (1 + |v₂|) ≠ 0 by positivity,
            show (1 + |ξ| / M_A) ≠ 0 by positivity, show (1 + |η| / M_B) ≠ 0 by positivity]
          ring
  set K_xy : ℝ := 2500 * C₆ ^ 2 * C₂ ^ 2 * (1 + |ξ| / M_A) ^ (-2 : ℝ) * (1 + |η| / M_B) ^ (-2 : ℝ)
  have hKxy_nn : 0 ≤ K_xy := by dsimp only [K_xy]; positivity
  obtain ⟨hint_abs, heval_abs⟩ := integrable_inv_one_add_abs_sq
  have hcont_inner : ∀ v₁ : ℝ, Continuous (fun v₂ : ℝ =>
      SwitchSqrt.bumpHat v₁ * SwitchSqrt.bumpHat v₂ *
        DistributionSwitch.columnDensity (1 / 4) 1 (ξ - (v₁ + u * v₂) * A) *
        SwitchSqrt.bumpHat (η + (v₁ + u * v₂) * B_y)) := by
    intro v₁
    have hbh : Continuous SwitchSqrt.bumpHat := SwitchSqrt.bumpHatSchwartz.continuous
    have hcd : Continuous (DistributionSwitch.columnDensity (1 / 4) 1) :=
      continuous_columnDensity_quarter
    exact ((continuous_const.mul hbh).mul (hcd.comp (by fun_prop))).mul (hbh.comp (by fun_prop))
  have hinner_bd : ∀ v₁ : ℝ,
      ‖∫ v₂ : ℝ, SwitchSqrt.bumpHat v₁ * SwitchSqrt.bumpHat v₂ *
          DistributionSwitch.columnDensity (1 / 4) 1 (ξ - (v₁ + u * v₂) * A) *
          SwitchSqrt.bumpHat (η + (v₁ + u * v₂) * B_y)‖ ≤
        (2 * K_xy) * (1 + |v₁|) ^ (-2 : ℝ) := by
    intro v₁
    have hdom2 : Integrable (fun v₂ : ℝ => (K_xy * (1 + |v₁|) ^ (-2 : ℝ)) * (1 + |v₂|) ^ (-2 : ℝ)) :=
      hint_abs.const_mul _
    have hint2 : Integrable (fun v₂ : ℝ =>
        SwitchSqrt.bumpHat v₁ * SwitchSqrt.bumpHat v₂ *
          DistributionSwitch.columnDensity (1 / 4) 1 (ξ - (v₁ + u * v₂) * A) *
          SwitchSqrt.bumpHat (η + (v₁ + u * v₂) * B_y)) :=
      hdom2.mono' (hcont_inner v₁).aestronglyMeasurable
        (Eventually.of_forall fun v₂ => (hinner_pt v₁ v₂).trans_eq (by ring))
    calc ‖∫ v₂ : ℝ, _‖
        ≤ ∫ v₂ : ℝ, ‖SwitchSqrt.bumpHat v₁ * SwitchSqrt.bumpHat v₂ *
            DistributionSwitch.columnDensity (1 / 4) 1 (ξ - (v₁ + u * v₂) * A) *
            SwitchSqrt.bumpHat (η + (v₁ + u * v₂) * B_y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v₂ : ℝ, (K_xy * (1 + |v₁|) ^ (-2 : ℝ)) * (1 + |v₂|) ^ (-2 : ℝ) :=
          integral_mono hint2.norm hdom2 fun v₂ => (hinner_pt v₁ v₂).trans_eq (by ring)
      _ = (2 * K_xy) * (1 + |v₁|) ^ (-2 : ℝ) := by
          rw [integral_const_mul, heval_abs]; ring
  have hdom1 : Integrable (fun v₁ : ℝ => (2 * K_xy) * (1 + |v₁|) ^ (-2 : ℝ)) :=
    hint_abs.const_mul _
  have hmeas_outer : AEStronglyMeasurable (fun v₁ : ℝ =>
      ∫ v₂ : ℝ, SwitchSqrt.bumpHat v₁ * SwitchSqrt.bumpHat v₂ *
        DistributionSwitch.columnDensity (1 / 4) 1 (ξ - (v₁ + u * v₂) * A) *
        SwitchSqrt.bumpHat (η + (v₁ + u * v₂) * B_y)) := by
    have hjoint : Continuous (fun p : ℝ × ℝ =>
        SwitchSqrt.bumpHat p.1 * SwitchSqrt.bumpHat p.2 *
          DistributionSwitch.columnDensity (1 / 4) 1 (ξ - (p.1 + u * p.2) * A) *
          SwitchSqrt.bumpHat (η + (p.1 + u * p.2) * B_y)) := by
      have hbh : Continuous SwitchSqrt.bumpHat := SwitchSqrt.bumpHatSchwartz.continuous
      have hcd : Continuous (DistributionSwitch.columnDensity (1 / 4) 1) :=
        continuous_columnDensity_quarter
      exact (((hbh.comp continuous_fst).mul (hbh.comp continuous_snd)).mul (hcd.comp (by fun_prop))).mul
        (hbh.comp (by fun_prop))
    exact hjoint.aestronglyMeasurable.integral_prod_right'
  have hint1 : Integrable (fun v₁ : ℝ =>
      ∫ v₂ : ℝ, SwitchSqrt.bumpHat v₁ * SwitchSqrt.bumpHat v₂ *
        DistributionSwitch.columnDensity (1 / 4) 1 (ξ - (v₁ + u * v₂) * A) *
        SwitchSqrt.bumpHat (η + (v₁ + u * v₂) * B_y)) :=
    hdom1.mono' hmeas_outer (Eventually.of_forall hinner_bd)
  unfold peetreKernel
  calc ‖∫ v₁ : ℝ, ∫ v₂ : ℝ, _‖
      ≤ ∫ v₁ : ℝ, ‖∫ v₂ : ℝ, _‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v₁ : ℝ, (2 * K_xy) * (1 + |v₁|) ^ (-2 : ℝ) := integral_mono hint1.norm hdom1 hinner_bd
    _ = 4 * K_xy := by rw [integral_const_mul, heval_abs]; ring
    _ = 10000 * C₆ ^ 2 * C₂ ^ 2 * (1 + |ξ| / M_A) ^ (-2 : ℝ) * (1 + |η| / M_B) ^ (-2 : ℝ) := by
        dsimp only [K_xy]; ring



theorem peetre_2d_separation {u A B_y t_c t_d : ℝ}
    (htc : t_c ∈ Set.Icc (1 : ℝ) 4) (htd : t_d ∈ Set.Icc (1 : ℝ) 2) :
    SwitchSqrt.bumpC (A * t_c - B_y * t_d) * SwitchSqrt.bumpC (u * (A * t_c - B_y * t_d)) =
      ∫ ξ : ℝ, ∫ η : ℝ,
        peetreKernel u A B_y ξ η * (SwitchSqrt.eC (ξ * t_c) * SwitchSqrt.eC (η * t_d)) := by
  have hχ1 : SwitchSqrt.bumpC ((1 / 4 : ℝ) * t_c + 1) = 1 := by
    unfold SwitchSqrt.bumpC
    rw [SwitchSqrt.bumpFun_eq_one (by linarith [htc.1]) (by linarith [htc.2]), Complex.ofReal_one]
  have hχ2 : SwitchSqrt.bumpC t_d = 1 := by
    unfold SwitchSqrt.bumpC
    rw [SwitchSqrt.bumpFun_eq_one htd.1 htd.2, Complex.ofReal_one]
  have hF1 := DistributionSwitch.bumpFourier_inverse (A * t_c - B_y * t_d)
  have hF2 := DistributionSwitch.bumpFourier_inverse (u * (A * t_c - B_y * t_d))

  have hshift1 : ∀ v : ℝ, SwitchSqrt.eC (v * A * t_c) =
      ∫ ξ : ℝ, DistributionSwitch.columnDensity (1 / 4) 1 (ξ - v * A) * SwitchSqrt.eC (ξ * t_c) := by
    intro v
    have h1 := DistributionSwitch.bumpFourier_affine (by norm_num : (0 : ℝ) < 1 / 4) 1 t_c
    rw [hχ1] at h1
    have h2 : SwitchSqrt.eC (v * A * t_c) =
        ∫ w : ℝ, DistributionSwitch.columnDensity (1 / 4) 1 w * SwitchSqrt.eC ((w + v * A) * t_c) := by
      conv_lhs => rw [← one_mul (SwitchSqrt.eC (v * A * t_c)), h1]
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      rw [mul_assoc, ← phase_eq_eC, ← phase_eq_eC, ← phase_eq_eC, ← Additive.phase_add]
      congr 2; ring
    rw [h2]
    simpa [sub_add_cancel] using (MeasureTheory.integral_sub_right_eq_self
      (fun ξ : ℝ => DistributionSwitch.columnDensity (1 / 4) 1 ξ * SwitchSqrt.eC ((ξ + v * A) * t_c)) (v * A)).symm
  have hshift2 : ∀ v : ℝ, SwitchSqrt.eC (-(v * B_y * t_d)) =
      ∫ η : ℝ, SwitchSqrt.bumpHat (η + v * B_y) * SwitchSqrt.eC (η * t_d) := by
    intro v
    have h1 := DistributionSwitch.bumpFourier_inverse t_d
    rw [hχ2] at h1
    have h2 : SwitchSqrt.eC (-(v * B_y * t_d)) =
        ∫ w : ℝ, SwitchSqrt.bumpHat w * SwitchSqrt.eC ((w - v * B_y) * t_d) := by
      conv_lhs => rw [← one_mul (SwitchSqrt.eC (-(v * B_y * t_d))), h1]
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      rw [mul_comm (SwitchSqrt.eC (w * t_d)), mul_assoc, ← phase_eq_eC, ← phase_eq_eC,
        ← phase_eq_eC, ← Additive.phase_add]
      congr 2; ring
    rw [h2]
    simpa [add_sub_cancel_right] using (MeasureTheory.integral_add_right_eq_self
      (fun η : ℝ => SwitchSqrt.bumpHat η * SwitchSqrt.eC ((η - v * B_y) * t_d)) (v * B_y)).symm

  obtain ⟨C₂, hC₂, hbd2⟩ := SwitchSqrt.bumpHat_decay 2
  obtain ⟨hint_abs, _⟩ := integrable_inv_one_add_abs_sq
  have hcol := norm_columnDensity_quarter_le C₂ hbd2
  have hbh_int : Integrable SwitchSqrt.bumpHat := SwitchSqrt.bumpHatSchwartz.integrable
  have hbh_norm_int : Integrable (fun w : ℝ => ‖SwitchSqrt.bumpHat w‖) := hbh_int.norm
  have hcd_int : Integrable (DistributionSwitch.columnDensity (1 / 4) 1) := by
    have hcont : Continuous (DistributionSwitch.columnDensity (1 / 4) 1) :=
      continuous_columnDensity_quarter
    refine (hint_abs.const_mul (4 * C₂)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    have := hcol w
    rwa [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← div_eq_mul_inv]
  have hcd_norm_int : Integrable (fun w : ℝ => ‖DistributionSwitch.columnDensity (1 / 4) 1 w‖) := hcd_int.norm

  let G (p : ℝ × ℝ) (q : ℝ × ℝ) : ℂ :=
    SwitchSqrt.bumpHat p.1 * SwitchSqrt.bumpHat p.2 *
      DistributionSwitch.columnDensity (1 / 4) 1 (q.1 - (p.1 + u * p.2) * A) *
      SwitchSqrt.bumpHat (q.2 + (p.1 + u * p.2) * B_y) *
      (SwitchSqrt.eC (q.1 * t_c) * SwitchSqrt.eC (q.2 * t_d))
  have hG_int : Integrable (Function.uncurry G) (volume.prod volume) := by
    have hcont : Continuous (Function.uncurry G) := by
      have hbh := SwitchSqrt.bumpHatSchwartz.continuous
      have hcd : Continuous (DistributionSwitch.columnDensity (1 / 4) 1) :=
        continuous_columnDensity_quarter
      have hec : Continuous SwitchSqrt.eC := by unfold SwitchSqrt.eC; fun_prop
      unfold Function.uncurry G
      exact ((((hbh.comp (continuous_fst.comp continuous_fst)).mul
        (hbh.comp (continuous_snd.comp continuous_fst))).mul
        (hcd.comp (by fun_prop))).mul (hbh.comp (by fun_prop))).mul
        ((hec.comp (by fun_prop)).mul (hec.comp (by fun_prop)))
    refine (integrable_prod_iff hcont.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Eventually.of_forall fun p => ?_
      have h1 : Integrable (fun ξ : ℝ => ‖DistributionSwitch.columnDensity (1 / 4) 1 (ξ - (p.1 + u * p.2) * A)‖) :=
        hcd_norm_int.comp_sub_right _
      have h2 : Integrable (fun η : ℝ => ‖SwitchSqrt.bumpHat (η + (p.1 + u * p.2) * B_y)‖) :=
        hbh_norm_int.comp_add_right _
      have hprod := (h1.mul_prod h2).const_mul (‖SwitchSqrt.bumpHat p.1‖ * ‖SwitchSqrt.bumpHat p.2‖)
      refine hprod.mono' (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun q => ?_)
      dsimp only [Function.uncurry, G]
      have he1 : ‖SwitchSqrt.eC (q.1 * t_c)‖ = 1 := by
        rw [← phase_eq_eC]; unfold Additive.phase; rw [Complex.norm_exp_I_mul_ofReal]
      have he2 : ‖SwitchSqrt.eC (q.2 * t_d)‖ = 1 := by
        rw [← phase_eq_eC]; unfold Additive.phase; rw [Complex.norm_exp_I_mul_ofReal]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, he1, he2, mul_one, mul_one]; ring_nf; exact le_rfl
    · have hinner_val : ∀ p : ℝ × ℝ,
          (∫ q : ℝ × ℝ, ‖G p q‖) =
            (‖SwitchSqrt.bumpHat p.1‖ * ‖SwitchSqrt.bumpHat p.2‖) *
              ((∫ w : ℝ, ‖DistributionSwitch.columnDensity (1 / 4) 1 w‖) *
                (∫ w : ℝ, ‖SwitchSqrt.bumpHat w‖)) := by
        intro p
        have hpt : (fun q : ℝ × ℝ => ‖G p q‖) = fun q =>
            (‖SwitchSqrt.bumpHat p.1‖ * ‖SwitchSqrt.bumpHat p.2‖) *
              (‖DistributionSwitch.columnDensity (1 / 4) 1 (q.1 - (p.1 + u * p.2) * A)‖ *
                ‖SwitchSqrt.bumpHat (q.2 + (p.1 + u * p.2) * B_y)‖) := by
          funext q; dsimp only [G]
          have he1 : ‖SwitchSqrt.eC (q.1 * t_c)‖ = 1 := by
            rw [← phase_eq_eC]; unfold Additive.phase; rw [Complex.norm_exp_I_mul_ofReal]
          have he2 : ‖SwitchSqrt.eC (q.2 * t_d)‖ = 1 := by
            rw [← phase_eq_eC]; unfold Additive.phase; rw [Complex.norm_exp_I_mul_ofReal]
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, he1, he2, mul_one, mul_one]; ring
        rw [hpt, integral_const_mul, Measure.volume_eq_prod]
        rw [integral_prod_mul
          (f := fun x : ℝ => ‖DistributionSwitch.columnDensity (1 / 4) 1 (x - (p.1 + u * p.2) * A)‖)
          (g := fun y : ℝ => ‖SwitchSqrt.bumpHat (y + (p.1 + u * p.2) * B_y)‖),
          MeasureTheory.integral_sub_right_eq_self (fun w => ‖DistributionSwitch.columnDensity (1 / 4) 1 w‖),
          MeasureTheory.integral_add_right_eq_self (fun w => ‖SwitchSqrt.bumpHat w‖)]
      simp_rw [Function.uncurry_apply_pair, hinner_val]
      exact (hbh_norm_int.mul_prod hbh_norm_int).mul_const _
  have hLHS : SwitchSqrt.bumpC (A * t_c - B_y * t_d) * SwitchSqrt.bumpC (u * (A * t_c - B_y * t_d)) =
      ∫ p : ℝ × ℝ, ∫ q : ℝ × ℝ, G p q := by
    rw [hF1, hF2, ← integral_prod_mul, ← Measure.volume_eq_prod]
    rw [show (∫ p : ℝ × ℝ, (SwitchSqrt.eC (p.1 * (A * t_c - B_y * t_d)) * SwitchSqrt.bumpHat p.1) *
          (SwitchSqrt.eC (p.2 * (u * (A * t_c - B_y * t_d))) * SwitchSqrt.bumpHat p.2)) =
        ∫ p : ℝ × ℝ, ∫ q : ℝ × ℝ, G p q from by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      have hphase_split : SwitchSqrt.eC (p.1 * (A * t_c - B_y * t_d)) *
          SwitchSqrt.eC (p.2 * (u * (A * t_c - B_y * t_d))) =
          SwitchSqrt.eC ((p.1 + u * p.2) * A * t_c) * SwitchSqrt.eC (-((p.1 + u * p.2) * B_y * t_d)) := by
        simp only [← phase_eq_eC, ← Additive.phase_add]; congr 1; ring
      have hlhs : (SwitchSqrt.eC (p.1 * (A * t_c - B_y * t_d)) * SwitchSqrt.bumpHat p.1) *
            (SwitchSqrt.eC (p.2 * (u * (A * t_c - B_y * t_d))) * SwitchSqrt.bumpHat p.2) =
          (SwitchSqrt.bumpHat p.1 * SwitchSqrt.bumpHat p.2) *
            (SwitchSqrt.eC ((p.1 + u * p.2) * A * t_c) * SwitchSqrt.eC (-((p.1 + u * p.2) * B_y * t_d))) := by
        rw [← hphase_split]; ring
      rw [hlhs, hshift1 (p.1 + u * p.2), hshift2 (p.1 + u * p.2), ← integral_prod_mul, ← Measure.volume_eq_prod,
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      dsimp only [G]; ring]
  have hRHS : (∫ ξ : ℝ, ∫ η : ℝ,
        peetreKernel u A B_y ξ η * (SwitchSqrt.eC (ξ * t_c) * SwitchSqrt.eC (η * t_d))) =
      ∫ q : ℝ × ℝ, ∫ p : ℝ × ℝ, G p q := by
    have hprod_q : Integrable (fun q : ℝ × ℝ => ∫ p : ℝ × ℝ, G p q) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hG_int.swap.integral_prod_left
    rw [show (∫ q : ℝ × ℝ, ∫ p : ℝ × ℝ, G p q) =
        ∫ q : ℝ × ℝ, (∫ p : ℝ × ℝ, G p q) ∂(volume.prod volume) from by rw [Measure.volume_eq_prod],
      MeasureTheory.integral_prod (fun q : ℝ × ℝ => ∫ p : ℝ × ℝ, G p q) hprod_q]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    dsimp only
    set q : ℝ × ℝ := (ξ, η)
    have hGp : Integrable (fun p : ℝ × ℝ => G p q) (volume.prod volume) := by
      have hbh_n : Integrable (fun p : ℝ × ℝ => ‖SwitchSqrt.bumpHat p.1‖ * ‖SwitchSqrt.bumpHat p.2‖) (volume.prod volume) :=
        hbh_norm_int.mul_prod hbh_norm_int
      have hcd_b : ∀ w, ‖DistributionSwitch.columnDensity (1 / 4) 1 w‖ ≤ 4 * C₂ := fun w =>
        (hcol w).trans (div_le_self (by positivity) (one_le_pow₀ (by linarith [abs_nonneg w])))
      have hbh_b : ∀ w, ‖SwitchSqrt.bumpHat w‖ ≤ C₂ := fun w =>
        (hbd2 w).trans (div_le_self hC₂.le (one_le_pow₀ (by linarith [abs_nonneg w])))
      have hcont_p : Continuous (fun p : ℝ × ℝ => G p q) := by
        have hbh := SwitchSqrt.bumpHatSchwartz.continuous
        have hcd : Continuous (DistributionSwitch.columnDensity (1 / 4) 1) :=
          continuous_columnDensity_quarter
        unfold G
        exact ((((hbh.comp continuous_fst).mul (hbh.comp continuous_snd)).mul
          (hcd.comp (by fun_prop))).mul (hbh.comp (by fun_prop))).mul continuous_const
      refine (hbh_n.mul_const (4 * C₂ * C₂)).mono' hcont_p.aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      dsimp only [G]
      have he1 : ‖SwitchSqrt.eC (q.1 * t_c)‖ = 1 := by
        rw [← phase_eq_eC]; unfold Additive.phase; rw [Complex.norm_exp_I_mul_ofReal]
      have he2 : ‖SwitchSqrt.eC (q.2 * t_d)‖ = 1 := by
        rw [← phase_eq_eC]; unfold Additive.phase; rw [Complex.norm_exp_I_mul_ofReal]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, he1, he2, mul_one, mul_one]
      have hc := hcd_b (q.1 - (p.1 + u * p.2) * A)
      have hb := hbh_b (q.2 + (p.1 + u * p.2) * B_y)
      have h1 := mul_le_mul hc hb (norm_nonneg _) (by positivity)
      calc ‖SwitchSqrt.bumpHat p.1‖ * ‖SwitchSqrt.bumpHat p.2‖ *
            ‖DistributionSwitch.columnDensity (1 / 4) 1 (q.1 - (p.1 + u * p.2) * A)‖ *
            ‖SwitchSqrt.bumpHat (q.2 + (p.1 + u * p.2) * B_y)‖
          = (‖SwitchSqrt.bumpHat p.1‖ * ‖SwitchSqrt.bumpHat p.2‖) *
            (‖DistributionSwitch.columnDensity (1 / 4) 1 (q.1 - (p.1 + u * p.2) * A)‖ *
              ‖SwitchSqrt.bumpHat (q.2 + (p.1 + u * p.2) * B_y)‖) := by ring
        _ ≤ (‖SwitchSqrt.bumpHat p.1‖ * ‖SwitchSqrt.bumpHat p.2‖) * (4 * C₂ * C₂) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [show (∫ p : ℝ × ℝ, G p q) = ∫ p : ℝ × ℝ, G p q ∂(volume.prod volume) from by rw [Measure.volume_eq_prod],
      MeasureTheory.integral_prod (fun p : ℝ × ℝ => G p q) hGp]
    unfold peetreKernel
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun v₁ => ?_)
    dsimp only
    rw [← integral_mul_const]
  rw [hLHS, hRHS]
  simpa only [Measure.volume_eq_prod] using MeasureTheory.integral_integral_swap hG_int




def recipPhase (c : ℕ) (a h : ℤ) (r e d ℓ : ℕ) : ℂ :=
  if hc : 0 < c then
    letI : NeZero c := ⟨hc.ne'⟩
    ZMod.stdAddChar ((((a * h : ℤ) : ZMod c) * ((r * e : ℕ) : ZMod c)) *
      ((d * ℓ : ℕ) : ZMod c)⁻¹)
  else 0


def reducedOuterSq (a : ℤ) (E K L : ℝ) (R_cur H_cur : ℕ) (ω : ℝ)
    (w_rel : ℕ → ℕ → ℕ → ℂ) : ℝ :=
  ∑ r ∈ Finset.Ioc R_cur (2 * R_cur),
    ∑ c ∈ Finset.Icc 1 ⌊5 * (K * L)⌋₊,
      cWeight ((c : ℝ) / (K * L)) *
        ∑ d ∈ Finset.Icc 1 ⌊5 * K⌋₊,
          DICutoff.phi DICutoff.order ((d : ℝ) / K) *
            ‖∑ e ∈ sqfreeDyadic E,
              ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
                c.Coprime (r * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r * e) ∧
                ((r * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ))),
                w_rel r e ℓ *
                  ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                    DistributionSwitch.positiveFreqWeight H_cur ω h *
                      recipPhase c a h r e d ℓ‖ ^ 2



def reducedDiag (a : ℤ) (E K L : ℝ) (R_cur H_cur : ℕ) (ω : ℝ)
    (w_rel : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ r ∈ Finset.Ioc R_cur (2 * R_cur),
    ∑ e₁ ∈ sqfreeDyadic E, ∑ e₂ ∈ sqfreeDyadic E,
      ∑ ℓ₁ ∈ dyadicIoc L, ∑ ℓ₂ ∈ dyadicIoc L,
        w_rel r e₁ ℓ₁ * star (w_rel r e₂ ℓ₂) *
          ∑ h₁ ∈ DistributionSwitch.positiveFreq H_cur,
            ∑ h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) = h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)),
              DistributionSwitch.positiveFreqWeight H_cur ω h₁ *
                star (DistributionSwitch.positiveFreqWeight H_cur ω h₂) *
                ∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c =>
                    c.Coprime (r * e₁) ∧ c.Coprime (r * e₂)),
                  (cWeight ((c : ℝ) / (K * L)) : ℂ) *
                    ∑ d ∈ (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d =>
                        c.Coprime (d * ℓ₁) ∧ (d * ℓ₁).Coprime (r * e₁) ∧
                        ((r * e₁ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ)) ∧
                        c.Coprime (d * ℓ₂) ∧ (d * ℓ₂).Coprime (r * e₂) ∧
                        ((r * e₂ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ))),
                      (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
                        (recipPhase c a h₁ r e₁ d ℓ₁ * star (recipPhase c a h₂ r e₂ d ℓ₂))


def reducedOffDiag (a : ℤ) (E K L : ℝ) (R_cur H_cur : ℕ) (ω : ℝ)
    (w_rel : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ r ∈ Finset.Ioc R_cur (2 * R_cur),
    ∑ e₁ ∈ sqfreeDyadic E, ∑ e₂ ∈ sqfreeDyadic E,
      ∑ ℓ₁ ∈ dyadicIoc L, ∑ ℓ₂ ∈ dyadicIoc L,
        w_rel r e₁ ℓ₁ * star (w_rel r e₂ ℓ₂) *
          ∑ h₁ ∈ DistributionSwitch.positiveFreq H_cur,
            ∑ h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) ≠ h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)),
              DistributionSwitch.positiveFreqWeight H_cur ω h₁ *
                star (DistributionSwitch.positiveFreqWeight H_cur ω h₂) *
                ∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c =>
                    c.Coprime (r * e₁) ∧ c.Coprime (r * e₂)),
                  (cWeight ((c : ℝ) / (K * L)) : ℂ) *
                    ∑ d ∈ (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d =>
                        c.Coprime (d * ℓ₁) ∧ (d * ℓ₁).Coprime (r * e₁) ∧
                        ((r * e₁ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ)) ∧
                        c.Coprime (d * ℓ₂) ∧ (d * ℓ₂).Coprime (r * e₂) ∧
                        ((r * e₂ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ))),
                      (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
                        (recipPhase c a h₁ r e₁ d ℓ₁ * star (recipPhase c a h₂ r e₂ d ℓ₂))


theorem reducedOuterSq_eq_diag_add_offDiag (a : ℤ) (E K L : ℝ) (R_cur H_cur : ℕ) (ω : ℝ)
    (w_rel : ℕ → ℕ → ℕ → ℂ) :
    ((reducedOuterSq a E K L R_cur H_cur ω w_rel : ℝ) : ℂ) =
      reducedDiag a E K L R_cur H_cur ω w_rel + reducedOffDiag a E K L R_cur H_cur ω w_rel := by
  unfold reducedOuterSq reducedDiag reducedOffDiag
  rw [Complex.ofReal_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]

  set Cbox := Finset.Icc 1 ⌊5 * (K * L)⌋₊
  set Dbox := Finset.Icc 1 ⌊5 * K⌋₊
  set Ebox := sqfreeDyadic E
  set Lbox := dyadicIoc L
  set Hbox := DistributionSwitch.positiveFreq H_cur
  let cond (c d e ℓ : ℕ) : Prop :=
    c.Coprime (r * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r * e) ∧
    ((r * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ))

  have hrhs : (∑ e₁ ∈ Ebox, ∑ e₂ ∈ Ebox, ∑ ℓ₁ ∈ Lbox, ∑ ℓ₂ ∈ Lbox,
        w_rel r e₁ ℓ₁ * star (w_rel r e₂ ℓ₂) *
          ∑ h₁ ∈ Hbox, ∑ h₂ ∈ Hbox.filter (fun h₂ => h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) = h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)),
            DistributionSwitch.positiveFreqWeight H_cur ω h₁ *
              star (DistributionSwitch.positiveFreqWeight H_cur ω h₂) *
              ∑ c ∈ Cbox.filter (fun c => c.Coprime (r * e₁) ∧ c.Coprime (r * e₂)),
                (cWeight ((c : ℝ) / (K * L)) : ℂ) *
                  ∑ d ∈ Dbox.filter (fun d =>
                      c.Coprime (d * ℓ₁) ∧ (d * ℓ₁).Coprime (r * e₁) ∧
                      ((r * e₁ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ)) ∧
                      c.Coprime (d * ℓ₂) ∧ (d * ℓ₂).Coprime (r * e₂) ∧
                      ((r * e₂ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ))),
                    (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
                      (recipPhase c a h₁ r e₁ d ℓ₁ * star (recipPhase c a h₂ r e₂ d ℓ₂))) +
      (∑ e₁ ∈ Ebox, ∑ e₂ ∈ Ebox, ∑ ℓ₁ ∈ Lbox, ∑ ℓ₂ ∈ Lbox,
        w_rel r e₁ ℓ₁ * star (w_rel r e₂ ℓ₂) *
          ∑ h₁ ∈ Hbox, ∑ h₂ ∈ Hbox.filter (fun h₂ => h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) ≠ h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)),
            DistributionSwitch.positiveFreqWeight H_cur ω h₁ *
              star (DistributionSwitch.positiveFreqWeight H_cur ω h₂) *
              ∑ c ∈ Cbox.filter (fun c => c.Coprime (r * e₁) ∧ c.Coprime (r * e₂)),
                (cWeight ((c : ℝ) / (K * L)) : ℂ) *
                  ∑ d ∈ Dbox.filter (fun d =>
                      c.Coprime (d * ℓ₁) ∧ (d * ℓ₁).Coprime (r * e₁) ∧
                      ((r * e₁ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ)) ∧
                      c.Coprime (d * ℓ₂) ∧ (d * ℓ₂).Coprime (r * e₂) ∧
                      ((r * e₂ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ))),
                    (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
                      (recipPhase c a h₁ r e₁ d ℓ₁ * star (recipPhase c a h₂ r e₂ d ℓ₂))) =
      ∑ e₁ ∈ Ebox, ∑ e₂ ∈ Ebox, ∑ ℓ₁ ∈ Lbox, ∑ ℓ₂ ∈ Lbox,
        ∑ h₁ ∈ Hbox, ∑ h₂ ∈ Hbox,
          ∑ c ∈ Cbox, ∑ d ∈ Dbox,
            if cond c d e₁ ℓ₁ ∧ cond c d e₂ ℓ₂ then
              (cWeight ((c : ℝ) / (K * L)) : ℂ) * (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
                (w_rel r e₁ ℓ₁ * DistributionSwitch.positiveFreqWeight H_cur ω h₁ * recipPhase c a h₁ r e₁ d ℓ₁) *
                star (w_rel r e₂ ℓ₂ * DistributionSwitch.positiveFreqWeight H_cur ω h₂ * recipPhase c a h₂ r e₂ d ℓ₂)
            else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    simp_rw [Finset.sum_filter_add_sum_filter_not, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hiff : (c.Coprime (d * ℓ₁) ∧ (d * ℓ₁).Coprime (r * e₁) ∧
            ((r * e₁ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ)) ∧
            c.Coprime (d * ℓ₂) ∧ (d * ℓ₂).Coprime (r * e₂) ∧
            ((r * e₂ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ))) ↔
          (cond c d e₁ ℓ₁ ∧ cond c d e₂ ℓ₂) := by
        dsimp only [cond]; tauto
      split_ifs with h1 h2 h3
      · simp only [star_mul']; ring
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h3) h1
      · rfl
    · symm; refine Finset.sum_eq_zero fun d _ => ?_
      have hnot : ¬ (cond c d e₁ ℓ₁ ∧ cond c d e₂ ℓ₂) := by
        rintro ⟨h1, h2⟩; exact hc ⟨h1.1, h2.1⟩
      simp only [hnot, ↓reduceIte]
  rw [hrhs]

  have hlhs : (∑ c ∈ Cbox, (cWeight ((c : ℝ) / (K * L)) : ℂ) *
        ∑ d ∈ Dbox, (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
          ((‖∑ e ∈ Ebox, ∑ ℓ ∈ Lbox.filter (fun ℓ => cond c d e ℓ),
              w_rel r e ℓ * ∑ h ∈ Hbox,
                DistributionSwitch.positiveFreqWeight H_cur ω h * recipPhase c a h r e d ℓ‖ ^ 2 : ℝ) : ℂ)) =
      ∑ c ∈ Cbox, ∑ d ∈ Dbox, ∑ e₁ ∈ Ebox, ∑ e₂ ∈ Ebox, ∑ ℓ₁ ∈ Lbox, ∑ ℓ₂ ∈ Lbox,
        ∑ h₁ ∈ Hbox, ∑ h₂ ∈ Hbox,
          if cond c d e₁ ℓ₁ ∧ cond c d e₂ ℓ₂ then
            (cWeight ((c : ℝ) / (K * L)) : ℂ) * (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
              (w_rel r e₁ ℓ₁ * DistributionSwitch.positiveFreqWeight H_cur ω h₁ * recipPhase c a h₁ r e₁ d ℓ₁) *
              star (w_rel r e₂ ℓ₂ * DistributionSwitch.positiveFreqWeight H_cur ω h₂ * recipPhase c a h₂ r e₂ d ℓ₂)
          else 0 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
    set z : ℂ := ∑ e ∈ Ebox, ∑ ℓ ∈ Lbox.filter (fun ℓ => cond c d e ℓ),
      w_rel r e ℓ * ∑ h ∈ Hbox,
        DistributionSwitch.positiveFreqWeight H_cur ω h * recipPhase c a h r e d ℓ
    have hzsq : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hzsq]
    have hz_eq : z = ∑ e ∈ Ebox, ∑ ℓ ∈ Lbox, ∑ h ∈ Hbox,
        if cond c d e ℓ then
          w_rel r e ℓ * DistributionSwitch.positiveFreqWeight H_cur ω h * recipPhase c a h r e d ℓ
        else 0 := by
      dsimp only [z]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      split_ifs with h
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₁ _ => by ring
      · simp
    rw [hz_eq, star_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [star_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
    rw [star_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    by_cases hc1 : cond c d e₁ ℓ₁ <;> by_cases hc2 : cond c d e₂ ℓ₂ <;> simp [hc1, hc2, mul_assoc]
  rw [hlhs]

  let F (c d e₁ e₂ ℓ₁ ℓ₂ : ℕ) (h₁ h₂ : ℤ) : ℂ :=
    if cond c d e₁ ℓ₁ ∧ cond c d e₂ ℓ₂ then
      (cWeight ((c : ℝ) / (K * L)) : ℂ) * (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
        (w_rel r e₁ ℓ₁ * DistributionSwitch.positiveFreqWeight H_cur ω h₁ * recipPhase c a h₁ r e₁ d ℓ₁) *
        star (w_rel r e₂ ℓ₂ * DistributionSwitch.positiveFreqWeight H_cur ω h₂ * recipPhase c a h₂ r e₂ d ℓ₂)
    else 0
  change (∑ c ∈ Cbox, ∑ d ∈ Dbox, ∑ e₁ ∈ Ebox, ∑ e₂ ∈ Ebox, ∑ ℓ₁ ∈ Lbox, ∑ ℓ₂ ∈ Lbox,
        ∑ h₁ ∈ Hbox, ∑ h₂ ∈ Hbox, F c d e₁ e₂ ℓ₁ ℓ₂ h₁ h₂) =
      ∑ e₁ ∈ Ebox, ∑ e₂ ∈ Ebox, ∑ ℓ₁ ∈ Lbox, ∑ ℓ₂ ∈ Lbox, ∑ h₁ ∈ Hbox, ∑ h₂ ∈ Hbox,
        ∑ c ∈ Cbox, ∑ d ∈ Dbox, F c d e₁ e₂ ℓ₁ ℓ₂ h₁ h₂

  have hswap_d : ∀ c : ℕ,
      (∑ d ∈ Dbox, ∑ e₁ ∈ Ebox, ∑ e₂ ∈ Ebox, ∑ ℓ₁ ∈ Lbox, ∑ ℓ₂ ∈ Lbox,
          ∑ h₁ ∈ Hbox, ∑ h₂ ∈ Hbox, F c d e₁ e₂ ℓ₁ ℓ₂ h₁ h₂) =
      ∑ e₁ ∈ Ebox, ∑ e₂ ∈ Ebox, ∑ ℓ₁ ∈ Lbox, ∑ ℓ₂ ∈ Lbox,
        ∑ h₁ ∈ Hbox, ∑ h₂ ∈ Hbox, ∑ d ∈ Dbox, F c d e₁ e₂ ℓ₁ ℓ₂ h₁ h₂ := by
    intro c
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_comm]
  simp_rw [hswap_d]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e₂ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Finset.sum_comm]


lemma card_cong_Icc_le (N M : ℕ) (_hM : 0 < M) (b : ℤ) :
    (((Finset.Icc 1 N).filter (fun c : ℕ => ((M : ℤ) ∣ (c : ℤ) - b))).card : ℝ) ≤
      1 + (N : ℝ) / (M : ℝ) := by
  set S := (Finset.Icc 1 N).filter (fun c : ℕ => ((M : ℤ) ∣ (c : ℤ) - b))
  have hinj : Set.InjOn (fun c : ℕ => c / M) (S : Set ℕ) := by
    intro c₁ hc₁ c₂ hc₂ heq
    have h1 := (Finset.mem_filter.mp hc₁).2
    have h2 := (Finset.mem_filter.mp hc₂).2
    have hdvd : (M : ℤ) ∣ (c₁ : ℤ) - (c₂ : ℤ) := by
      have := dvd_sub h1 h2
      simpa [sub_sub_sub_cancel_right] using this
    have hmod : c₁ % M = c₂ % M := by
      have hz : ((c₁ : ZMod M) - (c₂ : ZMod M)) = 0 := by
        obtain ⟨k, hk⟩ := hdvd
        have := congrArg (fun t : ℤ => (t : ZMod M)) hk
        simpa using this
      have heqZ : (c₁ : ZMod M) = (c₂ : ZMod M) := sub_eq_zero.mp hz
      exact (ZMod.natCast_eq_natCast_iff' c₁ c₂ M).mp heqZ
    have hdiv1 := Nat.div_add_mod c₁ M
    have hdiv2 := Nat.div_add_mod c₂ M
    dsimp only at heq
    rw [← hdiv1, ← hdiv2, heq, hmod]
  have hmaps : S.image (fun c : ℕ => c / M) ⊆ Finset.range (N / M + 1) := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
    have hcN : c ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hcN))
  have hcard : S.card ≤ N / M + 1 := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hmaps).trans (by simp)
  have hdiv : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := Nat.cast_div_le
  calc (S.card : ℝ) ≤ ((N / M + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = 1 + ((N / M : ℕ) : ℝ) := by push_cast; ring
    _ ≤ 1 + (N : ℝ) / (M : ℝ) := by linarith



theorem reducedDiag_bound {a : ℤ} {E K L M_w T : ℝ}
    (hE : 1 ≤ E) (hK : 1 ≤ K) (hL : 1 ≤ L) (hMw : 0 ≤ M_w) (hT : 1 ≤ T)
    {R_cur H_cur : ℕ} (hR : 1 ≤ R_cur) (hH : 1 ≤ H_cur) (ω : ℝ)
    (w_rel : ℕ → ℕ → ℕ → ℂ)
    (hw : ∀ r e ℓ, ‖w_rel r e ℓ‖ ≤ M_w)
    (htau : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 8 * (H_cur : ℝ) * E * L → (n.divisors.card : ℝ) ≤ T) :
    ‖reducedDiag a E K L R_cur H_cur ω w_rel‖ ≤
      6400 * M_w ^ 2 * T ^ 2 *
        ((R_cur : ℝ) * (H_cur : ℝ) * E * L * K + (K * L) * K * (H_cur : ℝ) * L) := by
  unfold reducedDiag
  have hEpos : 0 < E := by linarith
  have hKpos : 0 < K := by linarith
  have hLpos : 0 < L := by linarith
  have hRpos : (0 : ℝ) < (R_cur : ℝ) := by exact_mod_cast hR
  have hHpos : (0 : ℝ) < (H_cur : ℝ) := by exact_mod_cast hH
  have hpfw : ∀ h : ℤ, ‖DistributionSwitch.positiveFreqWeight H_cur ω h‖ ≤ 2 := by
    intro h; unfold DistributionSwitch.positiveFreqWeight
    have he : ‖SwitchSqrt.eC ((h : ℝ) * ω)‖ = 1 := by
      rw [← phase_eq_eC]; unfold Additive.phase; rw [Complex.norm_exp_I_mul_ofReal]
    rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs]
    unfold DistributionSwitch.dyadPhi
    calc |DistributionSwitch.freqCutoff ((h : ℝ) / (H_cur : ℝ)) -
            DistributionSwitch.freqCutoff (2 * ((h : ℝ) / (H_cur : ℝ)))|
        ≤ |DistributionSwitch.freqCutoff ((h : ℝ) / (H_cur : ℝ))| +
            |DistributionSwitch.freqCutoff (2 * ((h : ℝ) / (H_cur : ℝ)))| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (DistributionSwitch.abs_freqCutoff_le_one _)
            (DistributionSwitch.abs_freqCutoff_le_one _)
      _ = 2 := by norm_num
  have hrp : ∀ c h r e d ℓ, ‖recipPhase c a h r e d ℓ‖ ≤ 1 := by
    intro c h r e d ℓ; unfold recipPhase
    split_ifs with hc
    · let : NeZero c := ⟨hc.ne'⟩

      have hval : ‖ZMod.stdAddChar ((((a * h : ℤ) : ZMod c) * ((r * e : ℕ) : ZMod c)) *
          ((d * ℓ : ℕ) : ZMod c)⁻¹)‖ = 1 := by
        set z : ZMod c := (((a * h : ℤ) : ZMod c) * ((r * e : ℕ) : ZMod c)) * ((d * ℓ : ℕ) : ZMod c)⁻¹
        rw [show z = ((z.val : ℤ) : ZMod c) by simp, stdAddChar_intCast_eq_phase]
        unfold Additive.phase; exact Complex.norm_exp_I_mul_ofReal _
      exact hval.le
    · simp

  have hcd_bd : ∀ r ∈ Finset.Ioc R_cur (2 * R_cur), ∀ e₁ ∈ sqfreeDyadic E,
      ∀ e₂ ∈ sqfreeDyadic E, ∀ ℓ₁ ∈ dyadicIoc L, ∀ ℓ₂ ∈ dyadicIoc L,
      ∀ h₁ h₂ : ℤ,
      ‖∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c => c.Coprime (r * e₁) ∧ c.Coprime (r * e₂)),
          (cWeight ((c : ℝ) / (K * L)) : ℂ) *
            ∑ d ∈ (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d =>
                c.Coprime (d * ℓ₁) ∧ (d * ℓ₁).Coprime (r * e₁) ∧
                ((r * e₁ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ)) ∧
                c.Coprime (d * ℓ₂) ∧ (d * ℓ₂).Coprime (r * e₂) ∧
                ((r * e₂ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ))),
              (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
                (recipPhase c a h₁ r e₁ d ℓ₁ * star (recipPhase c a h₂ r e₂ d ℓ₂))‖ ≤
        40 * K * (1 + 5 * (K * L) / ((R_cur : ℝ) * E)) := by
    intro r hr e₁ he₁ e₂ _ ℓ₁ _ ℓ₂ _ h₁ h₂
    have hr_gt : R_cur < r := (Finset.mem_Ioc.mp hr).1
    have he1_gt : E < (e₁ : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _)
      (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he₁).1).1)
    have hre1_pos : 0 < r * e₁ := Nat.mul_pos (by omega) (by exact_mod_cast (show (0 : ℝ) < (e₁ : ℝ) by linarith))
    have hre1_ge : (R_cur : ℝ) * E ≤ ((r * e₁ : ℕ) : ℝ) := by
      push_cast; exact mul_le_mul (by exact_mod_cast hr_gt.le) he1_gt.le hEpos.le (by positivity)
    calc ‖∑ c ∈ _, _‖
        ≤ ∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c => c.Coprime (r * e₁) ∧ c.Coprime (r * e₂)),
            8 * ∑ d ∈ (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d =>
                ((r * e₁ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ))), (1 : ℝ) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cWeight_nonneg _)]
          refine mul_le_mul (cWeight_le_eight _) ?_ (norm_nonneg _) (by norm_num)
          refine (norm_sum_le _ _).trans ?_
          have hsub : (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d =>
                c.Coprime (d * ℓ₁) ∧ (d * ℓ₁).Coprime (r * e₁) ∧
                ((r * e₁ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ)) ∧
                c.Coprime (d * ℓ₂) ∧ (d * ℓ₂).Coprime (r * e₂) ∧
                ((r * e₂ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ))) ⊆
              (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d =>
                ((r * e₁ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ))) := by
            intro d hd; obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hd
            exact Finset.mem_filter.mpr ⟨h1, h2.2.2.1⟩
          refine (Finset.sum_le_sum fun d _ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => zero_le_one))
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (DICutoff.phi_bounds _ _).1,
            norm_mul, norm_star]
          have h1 := (DICutoff.phi_bounds DICutoff.order ((d : ℝ) / K)).2
          have h2 := mul_le_mul (hrp c h₁ r e₁ d ℓ₁) (hrp c h₂ r e₂ d ℓ₂) (norm_nonneg _) zero_le_one
          exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (by norm_num)
      _ ≤ 8 * ∑ d ∈ Finset.Icc 1 ⌊5 * K⌋₊,
            (((Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c : ℕ =>
                ((r * e₁ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ)))).card : ℝ) := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => zero_le_one)).trans_eq ?_
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => by simp [Finset.sum_boole]
      _ ≤ 8 * ∑ _d ∈ Finset.Icc 1 ⌊5 * K⌋₊, (1 + 5 * (K * L) / ((R_cur : ℝ) * E)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => ?_) (by norm_num)
          refine (card_cong_Icc_le ⌊5 * (K * L)⌋₊ (r * e₁) hre1_pos ((d * ℓ₁ : ℕ) : ℤ)).trans ?_
          have hfl : (⌊5 * (K * L)⌋₊ : ℝ) ≤ 5 * (K * L) := Nat.floor_le (by positivity)
          exact add_le_add le_rfl (div_le_div₀ (by positivity) hfl (by positivity) hre1_ge)
      _ ≤ 40 * K * (1 + 5 * (K * L) / ((R_cur : ℝ) * E)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.Icc 1 ⌊5 * K⌋₊).card : ℝ) ≤ 5 * K := by
            have : (Finset.Icc 1 ⌊5 * K⌋₊).card ≤ ⌊5 * K⌋₊ := by simp
            exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
          have hpos2 : 0 ≤ 1 + 5 * (K * L) / ((R_cur : ℝ) * E) := by positivity
          nlinarith

  have hcount : ∀ h₁ ∈ DistributionSwitch.positiveFreq H_cur, ∀ e₁ ∈ sqfreeDyadic E,
      ∀ ℓ₂ ∈ dyadicIoc L,
      (∑ e₂ ∈ sqfreeDyadic E, ∑ ℓ₁ ∈ dyadicIoc L,
        ∑ _h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
          h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) = h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)), (1 : ℝ)) ≤ T ^ 2 := by
    intro h₁ hh₁ e₁ he₁ ℓ₂ hℓ₂
    have hh1_pos : 1 ≤ h₁ := (Finset.mem_Icc.mp hh₁).1
    have hh1_hi : h₁ ≤ 2 * (H_cur : ℤ) := (Finset.mem_Icc.mp hh₁).2
    have he1_pos : 1 ≤ e₁ := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he₁).1).1
      have : 1 ≤ ⌊E⌋₊ := Nat.le_floor (by exact_mod_cast hE)
      omega
    have he1_hi : (e₁ : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he₁).1).2).trans
      (Nat.floor_le (by positivity))
    have hℓ2_pos : 1 ≤ ℓ₂ := by
      have := (Finset.mem_Ioc.mp hℓ₂).1
      have : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by exact_mod_cast hL)
      omega
    have hℓ2_hi : (ℓ₂ : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hℓ₂).2).trans (Nat.floor_le (by positivity))
    set N_nat : ℕ := h₁.toNat * e₁ * ℓ₂
    have hN_pos : 1 ≤ N_nat := Nat.mul_pos (Nat.mul_pos (by omega) he1_pos) hℓ2_pos
    have hN_cast : (N_nat : ℤ) = h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) := by
      dsimp only [N_nat]; push_cast; rw [Int.toNat_of_nonneg (by omega)]
    have hN_hi : (N_nat : ℝ) ≤ 8 * (H_cur : ℝ) * E * L := by
      have hh1R : (h₁.toNat : ℝ) ≤ 2 * (H_cur : ℝ) := by
        have : (h₁.toNat : ℤ) ≤ 2 * (H_cur : ℤ) := by omega
        exact_mod_cast this
      dsimp only [N_nat]; push_cast
      calc (h₁.toNat : ℝ) * (e₁ : ℝ) * (ℓ₂ : ℝ)
          ≤ (2 * (H_cur : ℝ)) * (2 * E) * (2 * L) :=
            mul_le_mul (mul_le_mul hh1R he1_hi (Nat.cast_nonneg _) (by positivity)) hℓ2_hi (Nat.cast_nonneg _) (by positivity)
        _ = 8 * (H_cur : ℝ) * E * L := by ring
    have hN_tau : (N_nat.divisors.card : ℝ) ≤ T := htau N_nat hN_pos hN_hi

    have hsum_le : (∑ e₂ ∈ sqfreeDyadic E, ∑ ℓ₁ ∈ dyadicIoc L,
          ∑ _h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
            h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) = h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)), (1 : ℝ)) ≤
        ∑ e₂ ∈ N_nat.divisors, ∑ _ℓ₁ ∈ N_nat.divisors, (1 : ℝ) := by
      have hinner : ∀ e₂ ∈ sqfreeDyadic E, ∀ ℓ₁ ∈ dyadicIoc L,
          (∑ _h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
            h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) = h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)), (1 : ℝ)) ≤
            if e₂ ∈ N_nat.divisors ∧ ℓ₁ ∈ N_nat.divisors then 1 else 0 := by
        intro e₂ he₂ ℓ₁ hℓ₁
        set S_h := (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
          h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) = h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ))
        by_cases hne : S_h.Nonempty
        · obtain ⟨h₂, hh₂⟩ := hne
          have heq := (Finset.mem_filter.mp hh₂).2
          have hh2_pos : 1 ≤ h₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh₂).1).1
          have he2_pos : 1 ≤ e₂ := by
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he₂).1).1
            have : 1 ≤ ⌊E⌋₊ := Nat.le_floor (by exact_mod_cast hE); omega
          have hℓ1_pos : 1 ≤ ℓ₁ := by
            have := (Finset.mem_Ioc.mp hℓ₁).1
            have : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by exact_mod_cast hL); omega
          have hN_eq : N_nat = h₂.toNat * e₂ * ℓ₁ := by
            have h1 : (N_nat : ℤ) = ((h₂.toNat * e₂ * ℓ₁ : ℕ) : ℤ) := by
              rw [hN_cast, heq]; push_cast; rw [Int.toNat_of_nonneg (by omega)]
            exact_mod_cast h1
          have hdvd1 : e₂ ∈ N_nat.divisors := Nat.mem_divisors.mpr ⟨⟨h₂.toNat * ℓ₁, by linarith [hN_eq]⟩, by omega⟩
          have hdvd2 : ℓ₁ ∈ N_nat.divisors := Nat.mem_divisors.mpr ⟨⟨h₂.toNat * e₂, by linarith [hN_eq]⟩, by omega⟩
          have hcard1 : S_h.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
            have hx' := (Finset.mem_filter.mp hx).2
            have hy' := (Finset.mem_filter.mp hy).2
            have hmul : x * ((e₂ : ℤ) * (ℓ₁ : ℤ)) = y * ((e₂ : ℤ) * (ℓ₁ : ℤ)) := by linarith
            exact mul_right_cancel₀ (by positivity) hmul
          simp only [hdvd1, hdvd2, and_self, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hcard1
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          split_ifs <;> norm_num
      calc _ ≤ ∑ e₂ ∈ sqfreeDyadic E, ∑ ℓ₁ ∈ dyadicIoc L,
              if e₂ ∈ N_nat.divisors ∧ ℓ₁ ∈ N_nat.divisors then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun e₂ he₂ => Finset.sum_le_sum fun ℓ₁ hℓ₁ => hinner e₂ he₂ ℓ₁ hℓ₁
        _ ≤ ∑ e₂ ∈ sqfreeDyadic E ∪ N_nat.divisors, ∑ ℓ₁ ∈ dyadicIoc L ∪ N_nat.divisors,
              if e₂ ∈ N_nat.divisors ∧ ℓ₁ ∈ N_nat.divisors then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) |>.trans
              (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => by split_ifs <;> norm_num))
        _ = ∑ e₂ ∈ N_nat.divisors, ∑ _ℓ₁ ∈ N_nat.divisors, (1 : ℝ) := by
            rw [← Finset.sum_subset Finset.subset_union_right (fun e₂ _ hne => Finset.sum_eq_zero fun _ _ => by simp [hne])]
            refine Finset.sum_congr rfl fun e₂ he₂ => ?_
            rw [← Finset.sum_subset Finset.subset_union_right (fun ℓ₁ _ hne => by simp [hne])]
            refine Finset.sum_congr rfl fun ℓ₁ hℓ₁ => by simp [he₂, hℓ₁]
    refine hsum_le.trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hN_tau 2

  have hterm_all : ∀ r ∈ Finset.Ioc R_cur (2 * R_cur),
      ‖∑ e₁ ∈ sqfreeDyadic E, ∑ e₂ ∈ sqfreeDyadic E,
        ∑ ℓ₁ ∈ dyadicIoc L, ∑ ℓ₂ ∈ dyadicIoc L,
          w_rel r e₁ ℓ₁ * star (w_rel r e₂ ℓ₂) *
            ∑ h₁ ∈ DistributionSwitch.positiveFreq H_cur,
              ∑ h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
                  h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) = h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)),
                DistributionSwitch.positiveFreqWeight H_cur ω h₁ *
                  star (DistributionSwitch.positiveFreqWeight H_cur ω h₂) *
                  ∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c => c.Coprime (r * e₁) ∧ c.Coprime (r * e₂)),
                    (cWeight ((c : ℝ) / (K * L)) : ℂ) *
                      ∑ d ∈ (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d =>
                          c.Coprime (d * ℓ₁) ∧ (d * ℓ₁).Coprime (r * e₁) ∧
                          ((r * e₁ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ)) ∧
                          c.Coprime (d * ℓ₂) ∧ (d * ℓ₂).Coprime (r * e₂) ∧
                          ((r * e₂ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ))),
                        (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
                          (recipPhase c a h₁ r e₁ d ℓ₁ * star (recipPhase c a h₂ r e₂ d ℓ₂))‖ ≤
        (160 * M_w ^ 2 * K * (1 + 5 * (K * L) / ((R_cur : ℝ) * E))) *
          ((2 * (H_cur : ℝ)) * (2 * E) * (2 * L) * T ^ 2) := by
    intro r hr
    set B_cd : ℝ := 160 * M_w ^ 2 * K * (1 + 5 * (K * L) / ((R_cur : ℝ) * E))
    have hBcd_nn : 0 ≤ B_cd := by dsimp only [B_cd]; positivity
    refine le_trans (b := ∑ e₁ ∈ sqfreeDyadic E, ∑ e₂ ∈ sqfreeDyadic E, ∑ ℓ₁ ∈ dyadicIoc L, ∑ ℓ₂ ∈ dyadicIoc L,
          ∑ h₁ ∈ DistributionSwitch.positiveFreq H_cur,
            ∑ _h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) = h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)), B_cd) ?_ ?_
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e₁ he₁ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e₂ he₂ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ₁ hℓ₁ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ₂ hℓ₂ => ?_)
      rw [norm_mul, norm_mul, norm_star]
      have hww : ‖w_rel r e₁ ℓ₁‖ * ‖w_rel r e₂ ℓ₂‖ ≤ M_w ^ 2 := by
        rw [sq]; exact mul_le_mul (hw r e₁ ℓ₁) (hw r e₂ ℓ₂) (norm_nonneg _) hMw
      have hinner : ‖∑ h₁ ∈ DistributionSwitch.positiveFreq H_cur,
          ∑ h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) = h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)),
            DistributionSwitch.positiveFreqWeight H_cur ω h₁ *
              star (DistributionSwitch.positiveFreqWeight H_cur ω h₂) *
              ∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c => c.Coprime (r * e₁) ∧ c.Coprime (r * e₂)),
                (cWeight ((c : ℝ) / (K * L)) : ℂ) *
                  ∑ d ∈ (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d =>
                      c.Coprime (d * ℓ₁) ∧ (d * ℓ₁).Coprime (r * e₁) ∧
                      ((r * e₁ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ)) ∧
                      c.Coprime (d * ℓ₂) ∧ (d * ℓ₂).Coprime (r * e₂) ∧
                      ((r * e₂ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ))),
                    (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
                      (recipPhase c a h₁ r e₁ d ℓ₁ * star (recipPhase c a h₂ r e₂ d ℓ₂))‖ ≤
          ∑ h₁ ∈ DistributionSwitch.positiveFreq H_cur,
            ∑ _h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) = h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)),
              4 * (40 * K * (1 + 5 * (K * L) / ((R_cur : ℝ) * E))) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₁ _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₂ _ => ?_))
        rw [norm_mul, norm_mul, norm_star]
        have h2 : ‖DistributionSwitch.positiveFreqWeight H_cur ω h₁‖ *
            ‖DistributionSwitch.positiveFreqWeight H_cur ω h₂‖ ≤ 4 := by
          calc _ ≤ 2 * 2 := mul_le_mul (hpfw h₁) (hpfw h₂) (norm_nonneg _) (by norm_num)
            _ = 4 := by norm_num
        exact mul_le_mul h2 (hcd_bd r hr e₁ he₁ e₂ he₂ ℓ₁ hℓ₁ ℓ₂ hℓ₂ h₁ h₂) (norm_nonneg _) (by norm_num)
      refine (mul_le_mul hww hinner (norm_nonneg _) (sq_nonneg M_w)).trans_eq ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ _ => ?_
      dsimp only [B_cd]; ring

    have hcomm : (∑ e₁ ∈ sqfreeDyadic E, ∑ e₂ ∈ sqfreeDyadic E, ∑ ℓ₁ ∈ dyadicIoc L, ∑ ℓ₂ ∈ dyadicIoc L,
          ∑ h₁ ∈ DistributionSwitch.positiveFreq H_cur,
            ∑ _h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) = h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)), B_cd) =
        B_cd * ∑ e₁ ∈ sqfreeDyadic E, ∑ ℓ₂ ∈ dyadicIoc L, ∑ h₁ ∈ DistributionSwitch.positiveFreq H_cur,
          ∑ e₂ ∈ sqfreeDyadic E, ∑ ℓ₁ ∈ dyadicIoc L,
            ∑ _h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) = h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)), (1 : ℝ) := by
      have hpull : ∀ (β : ℝ), (∑ e₁ ∈ sqfreeDyadic E, ∑ e₂ ∈ sqfreeDyadic E, ∑ ℓ₁ ∈ dyadicIoc L, ∑ ℓ₂ ∈ dyadicIoc L,
            ∑ h₁ ∈ DistributionSwitch.positiveFreq H_cur,
              ∑ _h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
                  h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) = h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)), β) =
          β * ∑ e₁ ∈ sqfreeDyadic E, ∑ e₂ ∈ sqfreeDyadic E, ∑ ℓ₁ ∈ dyadicIoc L, ∑ ℓ₂ ∈ dyadicIoc L,
            ∑ h₁ ∈ DistributionSwitch.positiveFreq H_cur,
              ∑ _h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
                  h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) = h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)), (1 : ℝ) := by
        intro β
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e₂ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ _ => by ring
      rw [hpull B_cd]; congr 1
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      have h_l2 : ∀ e₂, (∑ ℓ₁ ∈ dyadicIoc L, ∑ ℓ₂ ∈ dyadicIoc L, ∑ h₁ ∈ DistributionSwitch.positiveFreq H_cur,
            ∑ _h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) = h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)), (1 : ℝ)) =
          ∑ ℓ₂ ∈ dyadicIoc L, ∑ h₁ ∈ DistributionSwitch.positiveFreq H_cur, ∑ ℓ₁ ∈ dyadicIoc L,
            ∑ _h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) = h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)), (1 : ℝ) := by
        intro e₂
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ₂ _ => Finset.sum_comm
      simp_rw [h_l2]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ₂ _ => Finset.sum_comm
    rw [hcomm]
    refine mul_le_mul_of_nonneg_left ?_ hBcd_nn
    have hEcard : ((sqfreeDyadic E).card : ℝ) ≤ 2 * E := by
      have hsub : sqfreeDyadic E ⊆ Finset.Icc 1 ⌊2 * E⌋₊ := fun e he => by
        have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1
        have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).2
        have hfl1 : 1 ≤ ⌊E⌋₊ := Nat.le_floor (by exact_mod_cast hE)
        exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by simp))).trans (Nat.floor_le (by positivity))
    have hLcard : ((dyadicIoc L).card : ℝ) ≤ 2 * L := by
      have hsub : dyadicIoc L ⊆ Finset.Icc 1 ⌊2 * L⌋₊ := fun ℓ hℓ => by
        have h1 := (Finset.mem_Ioc.mp hℓ).1
        have h2 := (Finset.mem_Ioc.mp hℓ).2
        have hfl1 : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by exact_mod_cast hL)
        exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by simp))).trans (Nat.floor_le (by positivity))
    have hHcard : ((DistributionSwitch.positiveFreq H_cur).card : ℝ) ≤ 2 * (H_cur : ℝ) := by
      unfold DistributionSwitch.positiveFreq
      have : (Finset.Icc (1 : ℤ) (2 * (H_cur : ℤ))).card = 2 * H_cur := by
        rw [Int.card_Icc]; omega
      rw [this]; push_cast; exact le_rfl
    calc _ ≤ ∑ e₁ ∈ sqfreeDyadic E, ∑ ℓ₂ ∈ dyadicIoc L, ∑ _h₁ ∈ DistributionSwitch.positiveFreq H_cur, T ^ 2 :=
          Finset.sum_le_sum fun e₁ he₁ => Finset.sum_le_sum fun ℓ₂ hℓ₂ =>
            Finset.sum_le_sum fun h₁ hh₁ => hcount h₁ hh₁ e₁ he₁ ℓ₂ hℓ₂
      _ = ((sqfreeDyadic E).card : ℝ) * ((dyadicIoc L).card : ℝ) *
            ((DistributionSwitch.positiveFreq H_cur).card : ℝ) * T ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 * E) * (2 * L) * (2 * (H_cur : ℝ)) * T ^ 2 := by gcongr
      _ = (2 * (H_cur : ℝ)) * (2 * E) * (2 * L) * T ^ 2 := by ring
  have hRcard : ((Finset.Ioc R_cur (2 * R_cur)).card : ℝ) = (R_cur : ℝ) := by
    rw [Nat.card_Ioc]; have : 2 * R_cur - R_cur = R_cur := by omega
    rw [this]
  calc ‖∑ r ∈ Finset.Ioc R_cur (2 * R_cur), _‖
      ≤ ∑ r ∈ Finset.Ioc R_cur (2 * R_cur),
          (160 * M_w ^ 2 * K * (1 + 5 * (K * L) / ((R_cur : ℝ) * E))) *
            ((2 * (H_cur : ℝ)) * (2 * E) * (2 * L) * T ^ 2) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_all)
    _ = (R_cur : ℝ) * (160 * M_w ^ 2 * K * (1 + 5 * (K * L) / ((R_cur : ℝ) * E))) *
          ((2 * (H_cur : ℝ)) * (2 * E) * (2 * L) * T ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, hRcard]; ring
    _ = 1280 * M_w ^ 2 * T ^ 2 * ((R_cur : ℝ) * (H_cur : ℝ) * E * L * K +
          5 * (K * L) * K * (H_cur : ℝ) * L) := by
        field_simp [hRpos.ne', hEpos.ne']; ring
    _ ≤ 6400 * M_w ^ 2 * T ^ 2 *
          ((R_cur : ℝ) * (H_cur : ℝ) * E * L * K + (K * L) * K * (H_cur : ℝ) * L) := by
        have hpos1 : 0 ≤ M_w ^ 2 * T ^ 2 * ((R_cur : ℝ) * (H_cur : ℝ) * E * L * K) := by positivity
        nlinarith


lemma norm_recipPhase_le_one (c : ℕ) (a h : ℤ) (r e d ℓ : ℕ) :
    ‖recipPhase c a h r e d ℓ‖ ≤ 1 := by
  unfold recipPhase
  split_ifs with hc
  · let : NeZero c := ⟨hc.ne'⟩
    set z : ZMod c := (((a * h : ℤ) : ZMod c) * ((r * e : ℕ) : ZMod c)) * ((d * ℓ : ℕ) : ZMod c)⁻¹
    have hval : ‖ZMod.stdAddChar z‖ = 1 := by
      rw [show z = ((z.val : ℤ) : ZMod c) by simp, stdAddChar_intCast_eq_phase]
      unfold Additive.phase; exact Complex.norm_exp_I_mul_ofReal _
    exact hval.le
  · simp

end

end Conjectures.Goldbach.Maynard11over21.TripleRoughBFIReduction
