import Mathlib
import Conjectures.Goldbach.Voronoi1904DirichletDivisorOneThirdBound
import Conjectures.Goldbach.DivisorApSelbergHooleyPointwise.ArithHelpers
import Conjectures.Goldbach.DivisorApSelbergHooleyPointwise.HyperbolaAndFourier
import Conjectures.Goldbach.DivisorApSelbergHooleyPointwise.ExpSums

noncomputable section
open Finset
open scoped BigOperators Classical

namespace DivisorApSelbergHooley

private lemma phase_add_eq (x y : ℝ) :
    VoronoiDivisorProof.phase (x + y) =
      VoronoiDivisorProof.phase x * VoronoiDivisorProof.phase y := by
  simp only [VoronoiDivisorProof.phase, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma norm_phase_eq_one (x : ℝ) : ‖VoronoiDivisorProof.phase x‖ = 1 := by
  rw [VoronoiDivisorProof.phase]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma inv_mul_sqrt_eq_inv_sqrt {x : ℝ} (hx : 0 < x) :
    x⁻¹ * Real.sqrt x = (Real.sqrt x)⁻¹ := by
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  apply mul_right_cancel₀ hs
  rw [inv_mul_cancel₀ hs, mul_assoc, Real.mul_self_sqrt hx.le, inv_mul_cancel₀ hx.ne']

private lemma inv_sqrt_mul_self_eq_sqrt {x : ℝ} (_hx : 0 < x) :
    (1 / Real.sqrt x) * x = Real.sqrt x := by
  rw [one_div, inv_mul_eq_div, Real.div_sqrt]

private lemma sqrt_div_self_eq_one_div_sqrt {x : ℝ} (hx : 0 < x) :
    Real.sqrt x / x = 1 / Real.sqrt x := by
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  rw [div_eq_div_iff hx.ne' hs, one_mul, Real.mul_self_sqrt hx.le]

private lemma sum_inv_abs_symFreqs_le {q : ℕ} (hq : 2 ≤ q) :
    ∑ k ∈ (symFreqs q).filter (fun k : ℤ => k ≠ 0), (1 : ℝ) / |(k : ℝ)| ≤
      2 * (1 + Real.log (q : ℝ)) := by
  let P := (symFreqs q).filter (fun k : ℤ => 0 < k)
  let N := (symFreqs q).filter (fun k : ℤ => k < 0)
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro k hkP hkN
    have h1 := (Finset.mem_filter.mp hkP).2
    have h2 := (Finset.mem_filter.mp hkN).2
    omega
  have hunion : (symFreqs q).filter (fun k : ℤ => k ≠ 0) = P ∪ N := by
    ext k
    simp only [P, N, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hk, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hk, hlt⟩
      · exact Or.inl ⟨hk, hgt⟩
    · rintro (⟨hk, hgt⟩ | ⟨hk, hlt⟩)
      · exact ⟨hk, by omega⟩
      · exact ⟨hk, by omega⟩
  rw [hunion, Finset.sum_union hdisj]
  have hP : ∑ k ∈ P, (1 : ℝ) / |(k : ℝ)| ≤ 1 + Real.log (q : ℝ) := by
    have hsub : P.image Int.toNat ⊆ Finset.Icc 1 q := by
      intro m hm
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      have hk' := Finset.mem_filter.mp hk
      have habs := symFreqs_abs_le (by omega : 1 ≤ q) hk'.1
      rw [abs_of_pos hk'.2] at habs
      rw [Finset.mem_Icc]
      omega
    have hinj : Set.InjOn Int.toNat (P : Set ℤ) := by
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      omega
    have hrew : ∑ k ∈ P, (1 : ℝ) / |(k : ℝ)| =
        ∑ m ∈ P.image Int.toNat, (1 : ℝ) / (m : ℝ) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkpos : 0 < k := (Finset.mem_filter.mp hk).2
      have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hkpos.le
      rw [hcast, abs_of_pos (by exact_mod_cast hkpos)]
    rw [hrew]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (sum_inv_Icc_le q (by omega))
  have hN : ∑ k ∈ N, (1 : ℝ) / |(k : ℝ)| ≤ 1 + Real.log (q : ℝ) := by
    let f : ℤ → ℕ := fun k => (-k).toNat
    have hsub : N.image f ⊆ Finset.Icc 1 q := by
      intro m hm
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      have hk' := Finset.mem_filter.mp hk
      have habs := symFreqs_abs_le (by omega : 1 ≤ q) hk'.1
      rw [abs_of_neg hk'.2] at habs
      rw [Finset.mem_Icc]
      dsimp only [f]
      omega
    have hinj : Set.InjOn f (N : Set ℤ) := by
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      dsimp only [f] at hxy
      omega
    have hrew : ∑ k ∈ N, (1 : ℝ) / |(k : ℝ)| =
        ∑ m ∈ N.image f, (1 : ℝ) / (m : ℝ) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkneg : k < 0 := (Finset.mem_filter.mp hk).2
      have hcast : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -k)
      dsimp only [f]
      rw [hcast, abs_of_neg (by exact_mod_cast hkneg)]
    rw [hrew]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (sum_inv_Icc_le q (by omega))
  linarith

private lemma symFreqs_card_eq {q : ℕ} (hq : 1 ≤ q) : (symFreqs q).card = q := by
  unfold symFreqs
  rw [Int.card_Icc]
  omega

private lemma card_stat_le {q h X a : ℕ} :
    (((symFreqs q).filter (fun k : ℤ => |(k : ℝ)| ≤ 4 * (h : ℝ) * (X : ℝ) / (a : ℝ) ^ 2)).card : ℝ) ≤
      8 * (h : ℝ) * (X : ℝ) / (a : ℝ) ^ 2 + 1 := by
  let T : ℕ := Nat.floor (4 * (h : ℝ) * (X : ℝ) / (a : ℝ) ^ 2)
  have hsub : (symFreqs q).filter (fun k : ℤ => |(k : ℝ)| ≤ 4 * (h : ℝ) * (X : ℝ) / (a : ℝ) ^ 2) ⊆
      Finset.Icc (-(T : ℤ)) (T : ℤ) := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    rw [Finset.mem_Icc]
    have hnat : k.natAbs ≤ T := by
      rw [Nat.le_floor_iff (by positivity)]
      have hcast : (k.natAbs : ℝ) = |(k : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      linarith
    omega
  have hcard : (Finset.Icc (-(T : ℤ)) (T : ℤ)).card = 2 * T + 1 := by
    rw [Int.card_Icc]
    omega
  have h1 : (((symFreqs q).filter (fun k : ℤ => |(k : ℝ)| ≤ 4 * (h : ℝ) * (X : ℝ) / (a : ℝ) ^ 2)).card : ℝ) ≤
      (2 * T + 1 : ℕ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans_eq hcard
  have hT : (T : ℝ) ≤ 4 * (h : ℝ) * (X : ℝ) / (a : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have h8 : 8 * (h : ℝ) * (X : ℝ) / (a : ℝ) ^ 2 = 2 * (4 * (h : ℝ) * (X : ℝ) / (a : ℝ) ^ 2) := by ring
  push_cast at h1
  linarith

private lemma sqrt_cube_div_le_cbrt {X a : ℕ} (hX : 2 ≤ X) (ha : a ≤ X.sqrt) :
    Real.sqrt ((a : ℝ) ^ 3 / (X : ℝ)) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have ha2 : (a : ℝ) ^ 2 ≤ (X : ℝ) := by
    have hnat : a * a ≤ X := (Nat.mul_le_mul ha ha).trans (Nat.sqrt_le X)
    rw [sq]
    exact_mod_cast hnat
  have haR : (a : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg a)]
    exact Real.sqrt_le_sqrt ha2
  have ha3 : (a : ℝ) ^ 3 / (X : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [div_le_iff₀ hXpos]
    calc (a : ℝ) ^ 3 = (a : ℝ) ^ 2 * (a : ℝ) := by ring
      _ ≤ (X : ℝ) * Real.sqrt (X : ℝ) := mul_le_mul ha2 haR (Nat.cast_nonneg a) hXpos.le
      _ = Real.sqrt (X : ℝ) * (X : ℝ) := by ring
  calc Real.sqrt ((a : ℝ) ^ 3 / (X : ℝ))
      ≤ Real.sqrt (Real.sqrt (X : ℝ)) := Real.sqrt_le_sqrt ha3
    _ = (X : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]
        norm_num
    _ ≤ (X : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)

private lemma fourier_weil_norm_le {q h : ℕ} [NeZero q] {a : ℤ} (hq : 1 ≤ q)
    (ha : Nat.Coprime a.natAbs q) (J : ℤ → ℂ) :
    ‖(1 / (q : ℂ)) * ∑ k ∈ symFreqs q, KSum q k (-(h : ℤ) * a) * J k‖ ≤
      ((Nat.divisors q).card : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / Real.sqrt (q : ℝ) *
        ∑ k ∈ symFreqs q, ‖J k‖ := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
  have htri : ‖∑ k ∈ symFreqs q, KSum q k (-(h : ℤ) * a) * J k‖ ≤
      ∑ k ∈ symFreqs q, (((Nat.divisors q).card : ℝ) * Real.sqrt ((Nat.gcd h q : ℝ) * (q : ℝ))) * ‖J k‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_KSum_le_weil hq k h ha) (norm_nonneg _)
  calc (q : ℝ)⁻¹ * ‖∑ k ∈ symFreqs q, KSum q k (-(h : ℤ) * a) * J k‖
      ≤ (q : ℝ)⁻¹ * ∑ k ∈ symFreqs q,
          (((Nat.divisors q).card : ℝ) * Real.sqrt ((Nat.gcd h q : ℝ) * (q : ℝ))) * ‖J k‖ :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (q : ℝ)⁻¹ * (((Nat.divisors q).card : ℝ) * Real.sqrt ((Nat.gcd h q : ℝ) * (q : ℝ))) *
          ∑ k ∈ symFreqs q, ‖J k‖ := by
        rw [← Finset.mul_sum]; ring
    _ = ((Nat.divisors q).card : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / Real.sqrt (q : ℝ) *
          ∑ k ∈ symFreqs q, ‖J k‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]
        have hqinv := inv_mul_sqrt_eq_inv_sqrt hqpos
        congr 1
        calc (q : ℝ)⁻¹ * (((Nat.divisors q).card : ℝ) * (Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (q : ℝ)))
            = ((Nat.divisors q).card : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) * ((q : ℝ)⁻¹ * Real.sqrt (q : ℝ)) := by ring
          _ = ((Nat.divisors q).card : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) * (Real.sqrt (q : ℝ))⁻¹ := by rw [hqinv]
          _ = ((Nat.divisors q).card : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / Real.sqrt (q : ℝ) := by rw [div_eq_mul_inv]

private lemma S1_exp_block_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X q h u₁ u₂ : ℕ} [NeZero q] {a : ℤ},
        2 ≤ X → 2 ≤ q → 1 ≤ h → 1 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ 2 * u₁ → u₁ ≤ X.sqrt →
        Nat.Coprime a.natAbs q →
        ‖∑ u ∈ (Finset.Ioc u₁ u₂).filter (fun u => Nat.Coprime u q),
            VoronoiDivisorProof.phase
              ((h : ℝ) * ((X : ℝ) / ((q : ℝ) * (u : ℝ)) - (resInv q a u : ℝ) / (q : ℝ)))‖ ≤
          C * ((Nat.divisors q).card : ℝ) *
            (Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) +
              Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ)) +
              (X : ℝ) ^ (1 / 3 : ℝ)) := by
  obtain ⟨Cv, hCv, hvdc⟩ := vdc_recip_linear_Ioc
  refine ⟨8 + 20 * Cv, by positivity, ?_⟩
  intro X q h u₁ u₂ _ a hX hq hh hu₁ hu₁₂ hu₂ hu₁sq ha
  have hq1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hsqpos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqpos
  have hu₁pos : (0 : ℝ) < u₁ := by exact_mod_cast hu₁
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh
  have hrew : ∑ u ∈ (Finset.Ioc u₁ u₂).filter (fun u => Nat.Coprime u q),
        VoronoiDivisorProof.phase
          ((h : ℝ) * ((X : ℝ) / ((q : ℝ) * (u : ℝ)) - (resInv q a u : ℝ) / (q : ℝ))) =
      ∑ u ∈ (Finset.Ioc u₁ u₂).filter (fun u => Nat.Coprime u q),
        VoronoiDivisorProof.phase ((h : ℝ) * (X : ℝ) / ((q : ℝ) * (u : ℝ))) *
          VoronoiDivisorProof.phase (-(h : ℝ) * (resInv q a u : ℝ) / (q : ℝ)) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← phase_add_eq]
    congr 1
    ring
  rw [hrew, fourier_inv_exp_identity hq1 h ha]
  let I (k : ℤ) : ℂ := ∑ u ∈ Finset.Ioc u₁ u₂,
    VoronoiDivisorProof.phase ((h : ℝ) * (X : ℝ) / ((q : ℝ) * (u : ℝ)) - (k : ℝ) * (u : ℝ) / (q : ℝ))
  have hIeq (k : ℤ) :
      ∑ u ∈ Finset.Ioc u₁ u₂,
        VoronoiDivisorProof.phase ((h : ℝ) * (X : ℝ) / ((q : ℝ) * (u : ℝ))) *
          VoronoiDivisorProof.phase (-(k : ℝ) * (u : ℝ) / (q : ℝ)) = I k := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← phase_add_eq]
    congr 1
    ring
  simp_rw [hIeq]
  have hnorm1 := fourier_weil_norm_le (h := h) hq1 ha I
  let Sstat := (symFreqs q).filter (fun k : ℤ => |(k : ℝ)| ≤ 4 * (h : ℝ) * (X : ℝ) / (u₁ : ℝ) ^ 2)
  let Snon := (symFreqs q).filter (fun k : ℤ => 4 * (h : ℝ) * (X : ℝ) / (u₁ : ℝ) ^ 2 < |(k : ℝ)|)
  have hsplit : ∑ k ∈ symFreqs q, ‖I k‖ = (∑ k ∈ Sstat, ‖I k‖) + ∑ k ∈ Snon, ‖I k‖ := by
    have h0 := (Finset.sum_filter_add_sum_filter_not (symFreqs q)
      (fun k : ℤ => |(k : ℝ)| ≤ 4 * (h : ℝ) * (X : ℝ) / (u₁ : ℝ) ^ 2) (fun k => ‖I k‖)).symm
    rw [h0]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Snon, Finset.mem_filter, not_le]
  have hstat_each (k : ℤ) :
      ‖I k‖ ≤ Cv * (4 * Real.sqrt ((h : ℝ) * (X : ℝ) / ((q : ℝ) * (u₁ : ℝ))) +
        2 * Real.sqrt ((q : ℝ) * (u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ)))) := by
    have hA : 0 < (h : ℝ) * (X : ℝ) / (q : ℝ) := by positivity
    have hv := hvdc hA ((k : ℝ) / (q : ℝ)) hu₁ hu₁₂ hu₂
    have hIeq2 : I k = ∑ u ∈ Finset.Ioc u₁ u₂,
        VoronoiDivisorProof.phase (((h : ℝ) * (X : ℝ) / (q : ℝ)) / (u : ℝ) - ((k : ℝ) / (q : ℝ)) * (u : ℝ)) := by
      refine Finset.sum_congr rfl fun u _ => by congr 1; ring
    rw [hIeq2]
    refine hv.trans_eq ?_
    congr 1
    have h1 : 8 * (u₁ : ℝ) * Real.sqrt ((h : ℝ) * (X : ℝ) / (q : ℝ) / (4 * (u₁ : ℝ) ^ 3)) =
        4 * Real.sqrt ((h : ℝ) * (X : ℝ) / ((q : ℝ) * (u₁ : ℝ))) := by
      have harg : (h : ℝ) * (X : ℝ) / (q : ℝ) / (4 * (u₁ : ℝ) ^ 3) =
          (1 / (2 * (u₁ : ℝ))) ^ 2 * ((h : ℝ) * (X : ℝ) / ((q : ℝ) * (u₁ : ℝ))) := by
        field_simp [hqpos.ne', hu₁pos.ne']
        ring
      rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      field_simp [hu₁pos.ne']
      ring
    have h2 : (Real.sqrt ((h : ℝ) * (X : ℝ) / (q : ℝ) / (4 * (u₁ : ℝ) ^ 3)))⁻¹ =
        2 * Real.sqrt ((q : ℝ) * (u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ))) := by
      rw [← Real.sqrt_inv]
      have harg : ((h : ℝ) * (X : ℝ) / (q : ℝ) / (4 * (u₁ : ℝ) ^ 3))⁻¹ =
          (2 : ℝ) ^ 2 * ((q : ℝ) * (u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ))) := by
        field_simp [hqpos.ne', hu₁pos.ne', hhpos.ne', hXpos.ne']
        ring
      rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    rw [h1, h2]
  have hstat_sum :
      (1 / Real.sqrt (q : ℝ)) * ∑ k ∈ Sstat, ‖I k‖ ≤
        Cv * (20 * Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ)) +
          2 * Real.sqrt ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ)))) := by
    have hsum1 : ∑ k ∈ Sstat, ‖I k‖ ≤
        (Sstat.card : ℝ) * (Cv * (4 * Real.sqrt ((h : ℝ) * (X : ℝ) / ((q : ℝ) * (u₁ : ℝ))) +
          2 * Real.sqrt ((q : ℝ) * (u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ))))) := by
      calc ∑ k ∈ Sstat, ‖I k‖
          ≤ ∑ _k ∈ Sstat, Cv * (4 * Real.sqrt ((h : ℝ) * (X : ℝ) / ((q : ℝ) * (u₁ : ℝ))) +
              2 * Real.sqrt ((q : ℝ) * (u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ)))) :=
            Finset.sum_le_sum fun k _ => hstat_each k
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_q : (Sstat.card : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (symFreqs_card_eq hq1)
    have hcard_t : (Sstat.card : ℝ) ≤ 8 * (h : ℝ) * (X : ℝ) / (u₁ : ℝ) ^ 2 + 1 := card_stat_le
    have htermA : (1 / Real.sqrt (q : ℝ)) * ((Sstat.card : ℝ) * (4 * Real.sqrt ((h : ℝ) * (X : ℝ) / ((q : ℝ) * (u₁ : ℝ))))) ≤
        4 * Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ)) := by
      have hsr : Real.sqrt ((h : ℝ) * (X : ℝ) / ((q : ℝ) * (u₁ : ℝ))) =
          Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ)) / Real.sqrt (q : ℝ) := by
        rw [show (h : ℝ) * (X : ℝ) / ((q : ℝ) * (u₁ : ℝ)) = ((h : ℝ) * (X : ℝ) / (u₁ : ℝ)) / (q : ℝ) by ring,
          Real.sqrt_div (by positivity)]
      rw [hsr]
      have hqq : (1 / Real.sqrt (q : ℝ)) * ((q : ℝ) / Real.sqrt (q : ℝ)) = 1 := by
        rw [Real.div_sqrt, one_div_mul_cancel hsqpos.ne']
      calc (1 / Real.sqrt (q : ℝ)) * ((Sstat.card : ℝ) * (4 * (Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ)) / Real.sqrt (q : ℝ))))
          ≤ (1 / Real.sqrt (q : ℝ)) * ((q : ℝ) * (4 * (Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ)) / Real.sqrt (q : ℝ)))) := by
            gcongr
        _ = ((1 / Real.sqrt (q : ℝ)) * ((q : ℝ) / Real.sqrt (q : ℝ))) * (4 * Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ))) := by ring
        _ = 4 * Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ)) := by rw [hqq, one_mul]
    have htermB : (1 / Real.sqrt (q : ℝ)) * ((Sstat.card : ℝ) * (2 * Real.sqrt ((q : ℝ) * (u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ))))) ≤
        16 * Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ)) + 2 * Real.sqrt ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ))) := by
      have hsr : Real.sqrt ((q : ℝ) * (u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ))) =
          Real.sqrt (q : ℝ) * Real.sqrt ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ))) := by
        rw [show (q : ℝ) * (u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ)) = (q : ℝ) * ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ))) by ring,
          Real.sqrt_mul hqpos.le]
      rw [hsr]
      have hcancel : (1 / Real.sqrt (q : ℝ)) * ((Sstat.card : ℝ) *
          (2 * (Real.sqrt (q : ℝ) * Real.sqrt ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ)))))) =
          (Sstat.card : ℝ) * (2 * Real.sqrt ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ)))) := by
        field_simp [hsqpos.ne']
      rw [hcancel]
      have hmul_id : (8 * (h : ℝ) * (X : ℝ) / (u₁ : ℝ) ^ 2) * (2 * Real.sqrt ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ)))) =
          16 * Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ)) := by
        have hpos1 : 0 ≤ (h : ℝ) * (X : ℝ) / (u₁ : ℝ) ^ 2 := by positivity
        have hprod_sr : Real.sqrt (((h : ℝ) * (X : ℝ) / (u₁ : ℝ) ^ 2) ^ 2 * ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ)))) =
            Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ)) := by
          congr 1
          field_simp [hhpos.ne', hXpos.ne', hu₁pos.ne']
        rw [← hprod_sr, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos1]
        ring
      calc (Sstat.card : ℝ) * (2 * Real.sqrt ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ))))
          ≤ (8 * (h : ℝ) * (X : ℝ) / (u₁ : ℝ) ^ 2 + 1) * (2 * Real.sqrt ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ)))) := by
            gcongr
        _ = (8 * (h : ℝ) * (X : ℝ) / (u₁ : ℝ) ^ 2) * (2 * Real.sqrt ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ)))) +
              2 * Real.sqrt ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ))) := by ring
        _ = 16 * Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ)) + 2 * Real.sqrt ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ))) := by
            rw [hmul_id]
    calc (1 / Real.sqrt (q : ℝ)) * ∑ k ∈ Sstat, ‖I k‖
        ≤ (1 / Real.sqrt (q : ℝ)) * ((Sstat.card : ℝ) *
            (Cv * (4 * Real.sqrt ((h : ℝ) * (X : ℝ) / ((q : ℝ) * (u₁ : ℝ))) +
              2 * Real.sqrt ((q : ℝ) * (u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ)))))) :=
          mul_le_mul_of_nonneg_left hsum1 (by positivity)
      _ = Cv * ((1 / Real.sqrt (q : ℝ)) * ((Sstat.card : ℝ) * (4 * Real.sqrt ((h : ℝ) * (X : ℝ) / ((q : ℝ) * (u₁ : ℝ))))) +
            (1 / Real.sqrt (q : ℝ)) * ((Sstat.card : ℝ) * (2 * Real.sqrt ((q : ℝ) * (u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ)))))) := by
          ring
      _ ≤ Cv * (4 * Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ)) +
            (16 * Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ)) + 2 * Real.sqrt ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ))))) :=
          mul_le_mul_of_nonneg_left (add_le_add htermA htermB) hCv.le
      _ = _ := by ring
  have hnon_sum :
      (1 / Real.sqrt (q : ℝ)) * ∑ k ∈ Snon, ‖I k‖ ≤
        8 * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hsub : Snon ⊆ (symFreqs q).filter (fun k : ℤ => k ≠ 0) := by
      intro k hk
      have hk' := Finset.mem_filter.mp hk
      refine Finset.mem_filter.mpr ⟨hk'.1, ?_⟩
      intro hk0
      subst hk0
      have hpos : (0 : ℝ) ≤ 4 * (h : ℝ) * (X : ℝ) / (u₁ : ℝ) ^ 2 := by positivity
      simp only [Int.cast_zero, abs_zero] at hk'
      linarith [hk'.2]
    have hsum1 : ∑ k ∈ Snon, ‖I k‖ ≤ 4 * (q : ℝ) * ∑ k ∈ (symFreqs q).filter (fun k : ℤ => k ≠ 0), (1 : ℝ) / |(k : ℝ)| := by
      calc ∑ k ∈ Snon, ‖I k‖
          ≤ ∑ k ∈ Snon, 4 * (q : ℝ) / |(k : ℝ)| := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk' := Finset.mem_filter.mp hk
            exact recip_linear_kusmin_landau hu₁ hu₁₂ hq (symFreqs_abs_le hq1 hk'.1) hk'.2
        _ = 4 * (q : ℝ) * ∑ k ∈ Snon, (1 : ℝ) / |(k : ℝ)| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ 4 * (q : ℝ) * ∑ k ∈ (symFreqs q).filter (fun k : ℤ => k ≠ 0), (1 : ℝ) / |(k : ℝ)| := by
            gcongr
    calc (1 / Real.sqrt (q : ℝ)) * ∑ k ∈ Snon, ‖I k‖
        ≤ (1 / Real.sqrt (q : ℝ)) * (4 * (q : ℝ) * (2 * (1 + Real.log (q : ℝ)))) := by
          gcongr
          exact hsum1.trans (mul_le_mul_of_nonneg_left (sum_inv_abs_symFreqs_le hq) (by positivity))
      _ = 8 * ((1 / Real.sqrt (q : ℝ)) * (q : ℝ)) * (1 + Real.log (q : ℝ)) := by ring
      _ = 8 * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) := by rw [inv_sqrt_mul_self_eq_sqrt hqpos]
  have hgcd_cbrt : Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ))) ≤
      (X : ℝ) ^ (1 / 3 : ℝ) := by
    have hgle : (Nat.gcd h q : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.gcd_le_left q hh
    have hsr : Real.sqrt ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ))) =
        Real.sqrt ((u₁ : ℝ) ^ 3 / (X : ℝ)) / Real.sqrt (h : ℝ) := by
      rw [show (u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ)) = ((u₁ : ℝ) ^ 3 / (X : ℝ)) / (h : ℝ) by ring,
        Real.sqrt_div (by positivity)]
    rw [hsr]
    have hratio : Real.sqrt (Nat.gcd h q : ℝ) / Real.sqrt (h : ℝ) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr hhpos)]
      exact Real.sqrt_le_sqrt hgle
    calc Real.sqrt (Nat.gcd h q : ℝ) * (Real.sqrt ((u₁ : ℝ) ^ 3 / (X : ℝ)) / Real.sqrt (h : ℝ))
        = (Real.sqrt (Nat.gcd h q : ℝ) / Real.sqrt (h : ℝ)) * Real.sqrt ((u₁ : ℝ) ^ 3 / (X : ℝ)) := by ring
      _ ≤ 1 * Real.sqrt ((u₁ : ℝ) ^ 3 / (X : ℝ)) :=
          mul_le_mul_of_nonneg_right hratio (Real.sqrt_nonneg _)
      _ = Real.sqrt ((u₁ : ℝ) ^ 3 / (X : ℝ)) := one_mul _
      _ ≤ (X : ℝ) ^ (1 / 3 : ℝ) := sqrt_cube_div_le_cbrt hX hu₁sq
  have hcombine :
      ((Nat.divisors q).card : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / Real.sqrt (q : ℝ) *
        ∑ k ∈ symFreqs q, ‖I k‖ ≤
      (8 + 20 * Cv) * ((Nat.divisors q).card : ℝ) *
        (Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) +
          Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ)) +
          (X : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [hsplit]
    have hstep1 :
        ((Nat.divisors q).card : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / Real.sqrt (q : ℝ) *
          ((∑ k ∈ Sstat, ‖I k‖) + ∑ k ∈ Snon, ‖I k‖) =
        ((Nat.divisors q).card : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) *
          ((1 / Real.sqrt (q : ℝ)) * ∑ k ∈ Sstat, ‖I k‖ +
            (1 / Real.sqrt (q : ℝ)) * ∑ k ∈ Snon, ‖I k‖) := by ring
    rw [hstep1]
    have hstep2 := add_le_add hstat_sum hnon_sum
    have hstep3 := mul_le_mul_of_nonneg_left hstep2
      (by positivity : 0 ≤ ((Nat.divisors q).card : ℝ) * Real.sqrt (Nat.gcd h q : ℝ))
    refine hstep3.trans ?_
    have hd_nn : 0 ≤ ((Nat.divisors q).card : ℝ) := Nat.cast_nonneg _
    have hterm1_nn : 0 ≤ Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) := by
      have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
      positivity
    have hterm2_nn : 0 ≤ Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ)) := by positivity
    have hterm3_nn : 0 ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have hexpand :
        ((Nat.divisors q).card : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) *
          (Cv * (20 * Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ)) +
            2 * Real.sqrt ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ)))) +
            8 * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) =
        ((Nat.divisors q).card : ℝ) *
          (8 * (Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) +
            (20 * Cv) * (Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ))) +
            (2 * Cv) * (Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ))))) := by ring
    rw [hexpand]
    have hinner :
        8 * (Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) +
          (20 * Cv) * (Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ))) +
          (2 * Cv) * (Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ)))) ≤
        (8 + 20 * Cv) *
          (Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) +
            Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ)) +
            (X : ℝ) ^ (1 / 3 : ℝ)) := by
      have h3 : (2 * Cv) * (Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt ((u₁ : ℝ) ^ 3 / ((h : ℝ) * (X : ℝ)))) ≤
          (2 * Cv) * (X : ℝ) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hgcd_cbrt (by positivity)
      nlinarith
    calc ((Nat.divisors q).card : ℝ) * _
        ≤ ((Nat.divisors q).card : ℝ) * ((8 + 20 * Cv) * _) :=
          mul_le_mul_of_nonneg_left hinner hd_nn
      _ = _ := by ring
  exact hnorm1.trans hcombine

private lemma saw_weight_le_Icc {K h : ℕ} (hK : 2 ≤ K) (hh : 1 ≤ h) :
    (K : ℝ) * min 2 (2 * Real.pi * (h : ℝ) / (K : ℝ)) / ((h : ℝ) ^ 2) / (2 * Real.pi ^ 2) ≤
      1 / (h : ℝ) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hmin : min (2 : ℝ) (2 * Real.pi * (h : ℝ) / (K : ℝ)) ≤ 2 * Real.pi * (h : ℝ) / (K : ℝ) :=
    min_le_right _ _
  calc (K : ℝ) * min 2 (2 * Real.pi * (h : ℝ) / (K : ℝ)) / ((h : ℝ) ^ 2) / (2 * Real.pi ^ 2)
      ≤ (K : ℝ) * (2 * Real.pi * (h : ℝ) / (K : ℝ)) / ((h : ℝ) ^ 2) / (2 * Real.pi ^ 2) := by gcongr
    _ = 1 / (Real.pi * (h : ℝ)) := by
        field_simp [hKpos.ne', hhpos.ne', Real.pi_ne_zero]
    _ ≤ 1 / (h : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hhpos]
        nlinarith

private lemma saw_weight_le_Ioc {K h : ℕ} (hh : 1 ≤ h) :
    (K : ℝ) * min 2 (2 * Real.pi * (h : ℝ) / (K : ℝ)) / ((h : ℝ) ^ 2) / (2 * Real.pi ^ 2) ≤
      (K : ℝ) / ((h : ℝ) ^ 2) := by
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hmin : min (2 : ℝ) (2 * Real.pi * (h : ℝ) / (K : ℝ)) ≤ 2 := min_le_left _ _
  calc (K : ℝ) * min 2 (2 * Real.pi * (h : ℝ) / (K : ℝ)) / ((h : ℝ) ^ 2) / (2 * Real.pi ^ 2)
      ≤ (K : ℝ) * 2 / ((h : ℝ) ^ 2) / (2 * Real.pi ^ 2) := by gcongr
    _ = (K : ℝ) / (Real.pi ^ 2 * (h : ℝ) ^ 2) := by
        field_simp [hhpos.ne', Real.pi_ne_zero]
    _ ≤ (K : ℝ) / ((h : ℝ) ^ 2) := by
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg K) (by positivity)
        nlinarith [sq_pos_of_pos hhpos]

private lemma saw_err_coef_le {K : ℕ} (hK : 2 ≤ K) :
    (K : ℝ) / ((K ^ 2 : ℕ) : ℝ) / Real.pi ^ 2 + 1 / (2 * (K : ℝ)) ≤ 1 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h1 : (K : ℝ) / ((K ^ 2 : ℕ) : ℝ) / Real.pi ^ 2 = 1 / (Real.pi ^ 2 * (K : ℝ)) := by
    push_cast
    field_simp [hKpos.ne', Real.pi_ne_zero]
  rw [h1]
  have h2 : 1 / (Real.pi ^ 2 * (K : ℝ)) ≤ 1 / (2 * (K : ℝ)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  linarith [show 1 / (2 * (K : ℝ)) + 1 / (2 * (K : ℝ)) = 1 / (K : ℝ) by ring]

private lemma saw_sum_split_Icc_Ioc {K : ℕ} (hK : 2 ≤ K) (E : ℕ → ℝ) (hE : ∀ h, 0 ≤ E h) :
    (∑ h ∈ Finset.Icc 1 (K ^ 2), (K : ℝ) * min 2 (2 * Real.pi * (h : ℝ) / (K : ℝ)) * E h / ((h : ℝ) ^ 2)) /
      (2 * Real.pi ^ 2) ≤
    (∑ h ∈ Finset.Icc 1 K, E h / (h : ℝ)) +
      ∑ h ∈ Finset.Ioc K (K ^ 2), (K : ℝ) * E h / ((h : ℝ) ^ 2) := by
  have hsplitH : Finset.Icc 1 (K ^ 2) = Finset.Icc 1 K ∪ Finset.Ioc K (K ^ 2) := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    have hKsq : K ≤ K ^ 2 := by nlinarith
    omega
  have hdisjH : Disjoint (Finset.Icc 1 K) (Finset.Ioc K (K ^ 2)) := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    rw [Finset.mem_Icc] at h1
    rw [Finset.mem_Ioc] at h2
    omega
  rw [Finset.sum_div, hsplitH, Finset.sum_union hdisjH]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun h hh => ?_
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hw := saw_weight_le_Icc hK hh1
    calc (K : ℝ) * min 2 (2 * Real.pi * (h : ℝ) / (K : ℝ)) * E h / ((h : ℝ) ^ 2) / (2 * Real.pi ^ 2)
        = ((K : ℝ) * min 2 (2 * Real.pi * (h : ℝ) / (K : ℝ)) / ((h : ℝ) ^ 2) / (2 * Real.pi ^ 2)) * E h := by ring
      _ ≤ (1 / (h : ℝ)) * E h := mul_le_mul_of_nonneg_right hw (hE h)
      _ = E h / (h : ℝ) := by ring
  · refine Finset.sum_le_sum fun h hh => ?_
    have hh1 : 1 ≤ h := by have := (Finset.mem_Ioc.mp hh).1; omega
    have hw := saw_weight_le_Ioc (K := K) hh1
    calc (K : ℝ) * min 2 (2 * Real.pi * (h : ℝ) / (K : ℝ)) * E h / ((h : ℝ) ^ 2) / (2 * Real.pi ^ 2)
        = ((K : ℝ) * min 2 (2 * Real.pi * (h : ℝ) / (K : ℝ)) / ((h : ℝ) ^ 2) / (2 * Real.pi ^ 2)) * E h := by ring
      _ ≤ ((K : ℝ) / ((h : ℝ) ^ 2)) * E h := mul_le_mul_of_nonneg_right hw (hE h)
      _ = (K : ℝ) * E h / ((h : ℝ) ^ 2) := by ring

private lemma S1_block_Icc_part {X q u₁ K : ℕ} {M0 : ℝ} {E : ℕ → ℝ}
    (hq1 : 1 ≤ q) (hK1 : 1 ≤ K) (hM0 : 0 ≤ M0)
    (hlogq : 1 + Real.log (q : ℝ) ≤ 1 + Real.log (X : ℝ))
    (hlogK : 1 + Real.log (K : ℝ) ≤ 1 + Real.log (X : ℝ))
    (hKX_le : Real.sqrt ((K : ℝ) * (X : ℝ) / (u₁ : ℝ)) ≤ (X : ℝ) ^ (1 / 3 : ℝ))
    (hE_bound : ∀ h : ℕ, 1 ≤ h →
      E h ≤ M0 * (Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) +
        Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (h : ℝ) * Real.sqrt ((X : ℝ) / (u₁ : ℝ)) +
        (X : ℝ) ^ (1 / 3 : ℝ))) :
    ∑ h ∈ Finset.Icc 1 K, E h / (h : ℝ) ≤
      M0 * (((Nat.divisors q).card : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 * Real.sqrt (q : ℝ) +
        2 * ((Nat.divisors q).card : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) +
        (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (1 / 3 : ℝ)) := by
  have h1 : ∑ h ∈ Finset.Icc 1 K, E h / (h : ℝ) ≤
      M0 * ((Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) *
          (∑ h ∈ Finset.Icc 1 K, Real.sqrt (Nat.gcd h q : ℝ) / (h : ℝ)) +
        Real.sqrt ((X : ℝ) / (u₁ : ℝ)) *
          (∑ h ∈ Finset.Icc 1 K, Real.sqrt (Nat.gcd h q : ℝ) / Real.sqrt (h : ℝ)) +
        (X : ℝ) ^ (1 / 3 : ℝ) * (∑ h ∈ Finset.Icc 1 K, (1 : ℝ) / (h : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hhpos : (0 : ℝ) < h := by exact_mod_cast hh1
    have hdiv := sqrt_div_self_eq_one_div_sqrt hhpos
    calc E h / (h : ℝ)
        ≤ M0 * (Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) +
            Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (h : ℝ) * Real.sqrt ((X : ℝ) / (u₁ : ℝ)) +
            (X : ℝ) ^ (1 / 3 : ℝ)) / (h : ℝ) :=
          div_le_div_of_nonneg_right (hE_bound h hh1) hhpos.le
      _ = M0 * ((Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) * (Real.sqrt (Nat.gcd h q : ℝ) / (h : ℝ)) +
            Real.sqrt ((X : ℝ) / (u₁ : ℝ)) * (Real.sqrt (Nat.gcd h q : ℝ) * (Real.sqrt (h : ℝ) / (h : ℝ))) +
            (X : ℝ) ^ (1 / 3 : ℝ) * (1 / (h : ℝ))) := by ring
      _ = _ := by rw [hdiv]; ring
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hM0)
  have hlogq0 : 0 ≤ 1 + Real.log (q : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hq1 : (1 : ℝ) ≤ q)]
  have ha1 : (Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) *
        (∑ h ∈ Finset.Icc 1 K, Real.sqrt (Nat.gcd h q : ℝ) / (h : ℝ)) ≤
      ((Nat.divisors q).card : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 * Real.sqrt (q : ℝ) := by
    calc (Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) *
          (∑ h ∈ Finset.Icc 1 K, Real.sqrt (Nat.gcd h q : ℝ) / (h : ℝ))
        ≤ (Real.sqrt (q : ℝ) * (1 + Real.log (X : ℝ))) *
            (((Nat.divisors q).card : ℝ) * (1 + Real.log (K : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlogq (Real.sqrt_nonneg _))
            (gcd_harmonic_sum_Icc_le hq1 hK1) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ ≤ (Real.sqrt (q : ℝ) * (1 + Real.log (X : ℝ))) *
            (((Nat.divisors q).card : ℝ) * (1 + Real.log (X : ℝ))) := by gcongr
      _ = ((Nat.divisors q).card : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 * Real.sqrt (q : ℝ) := by ring
  have ha2 : Real.sqrt ((X : ℝ) / (u₁ : ℝ)) *
        (∑ h ∈ Finset.Icc 1 K, Real.sqrt (Nat.gcd h q : ℝ) / Real.sqrt (h : ℝ)) ≤
      2 * ((Nat.divisors q).card : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) := by
    calc Real.sqrt ((X : ℝ) / (u₁ : ℝ)) *
          (∑ h ∈ Finset.Icc 1 K, Real.sqrt (Nat.gcd h q : ℝ) / Real.sqrt (h : ℝ))
        ≤ Real.sqrt ((X : ℝ) / (u₁ : ℝ)) * (2 * ((Nat.divisors q).card : ℝ) * Real.sqrt (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (gcd_inv_sqrt_sum_Icc_le hq1) (Real.sqrt_nonneg _)
      _ = 2 * ((Nat.divisors q).card : ℝ) * Real.sqrt ((K : ℝ) * (X : ℝ) / (u₁ : ℝ)) := by
          rw [show (K : ℝ) * (X : ℝ) / (u₁ : ℝ) = (K : ℝ) * ((X : ℝ) / (u₁ : ℝ)) by ring,
            Real.sqrt_mul (Nat.cast_nonneg K)]
          ring
      _ ≤ 2 * ((Nat.divisors q).card : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) := by gcongr
  have ha3 : (X : ℝ) ^ (1 / 3 : ℝ) * (∑ h ∈ Finset.Icc 1 K, (1 : ℝ) / (h : ℝ)) ≤
      (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (1 / 3 : ℝ) := by
    calc (X : ℝ) ^ (1 / 3 : ℝ) * (∑ h ∈ Finset.Icc 1 K, (1 : ℝ) / (h : ℝ))
        ≤ (X : ℝ) ^ (1 / 3 : ℝ) * (1 + Real.log (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le K hK1) (by positivity)
      _ ≤ (X : ℝ) ^ (1 / 3 : ℝ) * (1 + Real.log (X : ℝ)) := by gcongr
      _ = _ := by ring
  linarith

private lemma S1_block_Ioc_part {X q u₁ K : ℕ} {M0 : ℝ} {E : ℕ → ℝ}
    (hq1 : 1 ≤ q) (hK1 : 1 ≤ K) (hM0 : 0 ≤ M0)
    (hlogq : 1 + Real.log (q : ℝ) ≤ 1 + Real.log (X : ℝ))
    (hKX_le : Real.sqrt ((K : ℝ) * (X : ℝ) / (u₁ : ℝ)) ≤ (X : ℝ) ^ (1 / 3 : ℝ))
    (hE_bound : ∀ h : ℕ, 1 ≤ h →
      E h ≤ M0 * (Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) +
        Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (h : ℝ) * Real.sqrt ((X : ℝ) / (u₁ : ℝ)) +
        (X : ℝ) ^ (1 / 3 : ℝ))) :
    ∑ h ∈ Finset.Ioc K (K ^ 2), (K : ℝ) * E h / ((h : ℝ) ^ 2) ≤
      M0 * (4 * ((Nat.divisors q).card : ℝ) * (1 + Real.log (X : ℝ)) * Real.sqrt (q : ℝ) +
        4 * ((Nat.divisors q).card : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) +
        2 * (X : ℝ) ^ (1 / 3 : ℝ)) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have h1 : ∑ h ∈ Finset.Ioc K (K ^ 2), (K : ℝ) * E h / ((h : ℝ) ^ 2) ≤
      M0 * ((Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) *
          (∑ h ∈ Finset.Ioc K (K ^ 2), (K : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / ((h : ℝ) ^ 2)) +
        Real.sqrt ((X : ℝ) / (u₁ : ℝ)) *
          (∑ h ∈ Finset.Ioc K (K ^ 2), (K : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / ((h : ℝ) * Real.sqrt (h : ℝ))) +
        (X : ℝ) ^ (1 / 3 : ℝ) * ((K : ℝ) * ∑ h ∈ Finset.Ioc K (K ^ 2), (1 : ℝ) / ((h : ℝ) ^ 2))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    have hh1 : 1 ≤ h := by have := (Finset.mem_Ioc.mp hh).1; omega
    have hhpos : (0 : ℝ) < h := by exact_mod_cast hh1
    have hdiv : Real.sqrt (h : ℝ) / ((h : ℝ) ^ 2) = 1 / ((h : ℝ) * Real.sqrt (h : ℝ)) := by
      rw [sq, ← div_div, sqrt_div_self_eq_one_div_sqrt hhpos]
      ring
    calc (K : ℝ) * E h / ((h : ℝ) ^ 2)
        ≤ (K : ℝ) * (M0 * (Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) +
            Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (h : ℝ) * Real.sqrt ((X : ℝ) / (u₁ : ℝ)) +
            (X : ℝ) ^ (1 / 3 : ℝ))) / ((h : ℝ) ^ 2) := by gcongr; exact hE_bound h hh1
      _ = M0 * ((Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) * ((K : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / ((h : ℝ) ^ 2)) +
            Real.sqrt ((X : ℝ) / (u₁ : ℝ)) * ((K : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) * (Real.sqrt (h : ℝ) / ((h : ℝ) ^ 2))) +
            (X : ℝ) ^ (1 / 3 : ℝ) * ((K : ℝ) * (1 / ((h : ℝ) ^ 2)))) := by ring
      _ = _ := by rw [hdiv]; ring
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hM0)
  have hb1 : (Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) *
        (∑ h ∈ Finset.Ioc K (K ^ 2), (K : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / ((h : ℝ) ^ 2)) ≤
      4 * ((Nat.divisors q).card : ℝ) * (1 + Real.log (X : ℝ)) * Real.sqrt (q : ℝ) := by
    calc (Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) *
          (∑ h ∈ Finset.Ioc K (K ^ 2), (K : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / ((h : ℝ) ^ 2))
        ≤ (Real.sqrt (q : ℝ) * (1 + Real.log (X : ℝ))) * (4 * ((Nat.divisors q).card : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlogq (Real.sqrt_nonneg _))
            (gcd_sq_tail_sum_Ioc_le hq1 hK1) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = _ := by ring
  have hb2 : Real.sqrt ((X : ℝ) / (u₁ : ℝ)) *
        (∑ h ∈ Finset.Ioc K (K ^ 2), (K : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / ((h : ℝ) * Real.sqrt (h : ℝ))) ≤
      4 * ((Nat.divisors q).card : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) := by
    calc Real.sqrt ((X : ℝ) / (u₁ : ℝ)) *
          (∑ h ∈ Finset.Ioc K (K ^ 2), (K : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / ((h : ℝ) * Real.sqrt (h : ℝ)))
        ≤ Real.sqrt ((X : ℝ) / (u₁ : ℝ)) * (4 * ((Nat.divisors q).card : ℝ) * Real.sqrt (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (gcd_three_halves_tail_Ioc_le hq1 hK1) (Real.sqrt_nonneg _)
      _ = 4 * ((Nat.divisors q).card : ℝ) * Real.sqrt ((K : ℝ) * (X : ℝ) / (u₁ : ℝ)) := by
          rw [show (K : ℝ) * (X : ℝ) / (u₁ : ℝ) = (K : ℝ) * ((X : ℝ) / (u₁ : ℝ)) by ring,
            Real.sqrt_mul (Nat.cast_nonneg K)]
          ring
      _ ≤ 4 * ((Nat.divisors q).card : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) := by gcongr
  have hb3 : (X : ℝ) ^ (1 / 3 : ℝ) * ((K : ℝ) * ∑ h ∈ Finset.Ioc K (K ^ 2), (1 : ℝ) / ((h : ℝ) ^ 2)) ≤
      2 * (X : ℝ) ^ (1 / 3 : ℝ) := by
    have ht := sum_inv_sq_Ioc_le K (K ^ 2)
    have hKne : K ≠ 0 := by omega
    simp only [hKne, ite_false] at ht
    have hKmul : (K : ℝ) * ∑ h ∈ Finset.Ioc K (K ^ 2), (1 : ℝ) / ((h : ℝ) ^ 2) ≤ 2 := by
      calc (K : ℝ) * ∑ h ∈ Finset.Ioc K (K ^ 2), (1 : ℝ) / ((h : ℝ) ^ 2)
          ≤ (K : ℝ) * (2 / (K : ℝ)) := mul_le_mul_of_nonneg_left ht hKpos.le
        _ = 2 := by field_simp [hKpos.ne']
    calc (X : ℝ) ^ (1 / 3 : ℝ) * ((K : ℝ) * ∑ h ∈ Finset.Ioc K (K ^ 2), (1 : ℝ) / ((h : ℝ) ^ 2))
        ≤ (X : ℝ) ^ (1 / 3 : ℝ) * 2 := mul_le_mul_of_nonneg_left hKmul (by positivity)
      _ = 2 * (X : ℝ) ^ (1 / 3 : ℝ) := by ring
  linarith

private lemma S1_dyadic_block_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X q u₁ u₂ : ℕ} [NeZero q] {a : ℤ},
        2 ≤ X → 2 ≤ q → q ≤ X → 1 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ 2 * u₁ → u₁ ≤ X.sqrt →
        Nat.Coprime a.natAbs q →
        |∑ u ∈ (Finset.Ioc u₁ u₂).filter (fun u => Nat.Coprime u q),
            VoronoiDivisorProof.saw ((X : ℝ) / ((q : ℝ) * (u : ℝ)) - (resInv q a u : ℝ) / (q : ℝ))| ≤
          C * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 2 *
            (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) := by
  obtain ⟨Ce, hCe, hexp⟩ := S1_exp_block_bound
  refine ⟨4 + 16 * Ce, by positivity, ?_⟩
  intro X q u₁ u₂ _ a hX hq hqX hu₁ hu₁₂ hu₂ hu₁sq ha
  let s := (Finset.Ioc u₁ u₂).filter (fun u => Nat.Coprime u q)
  have hscard : (s.card : ℝ) ≤ (u₁ : ℝ) := by
    have hsub : s.card ≤ (Finset.Ioc u₁ u₂).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Ioc] at hsub
    have hle : u₂ - u₁ ≤ u₁ := by omega
    exact_mod_cast hsub.trans hle
  have hq1 : 1 ≤ q := by omega
  have hd1 : (1 : ℝ) ≤ ((Nat.divisors q).card : ℝ) := by
    have : 1 ≤ (Nat.divisors q).card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    exact_mod_cast this
  have hlogX0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hlogX1 : 1 ≤ 1 + Real.log (X : ℝ) := by linarith
  have hlogq : 1 + Real.log (q : ℝ) ≤ 1 + Real.log (X : ℝ) := by
    linarith [Real.log_le_log (by exact_mod_cast hq1 : (0 : ℝ) < q) (by exact_mod_cast hqX : (q : ℝ) ≤ X)]
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hcbrt_pos : 0 < (X : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hprod1 : (1 : ℝ) ≤ (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) (one_le_pow₀ hlogX1)
  by_cases hsmall : (u₁ : ℝ) < 2 * (X : ℝ) ^ (1 / 3 : ℝ)
  · have hu₁nn : (0 : ℝ) ≤ (u₁ : ℝ) := Nat.cast_nonneg u₁
    have htriv : |∑ u ∈ s, VoronoiDivisorProof.saw ((X : ℝ) / ((q : ℝ) * (u : ℝ)) - (resInv q a u : ℝ) / (q : ℝ))| ≤
        (u₁ : ℝ) := by
      calc |∑ u ∈ s, VoronoiDivisorProof.saw _|
          ≤ ∑ u ∈ s, |VoronoiDivisorProof.saw _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u ∈ s, (1 / 2 : ℝ) := Finset.sum_le_sum fun _ _ => VoronoiDivisorProof.saw_abs _
        _ = (s.card : ℝ) * (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (u₁ : ℝ) := by linarith [hscard, hu₁nn]
    have hsum_ge : (X : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ) :=
      le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have h1 : (u₁ : ℝ) ≤ 2 * (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) := by linarith
    have h2 : 2 ≤ (4 + 16 * Ce) * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 2 := by
      have : 4 + 16 * Ce ≤ (4 + 16 * Ce) * ((((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 2) :=
        le_mul_of_one_le_right (by positivity) hprod1
      linarith
    exact htriv.trans (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity)))
  · push Not at hsmall
    let K : ℕ := Nat.floor ((u₁ : ℝ) / (X : ℝ) ^ (1 / 3 : ℝ))
    have hK2 : 2 ≤ K := by
      rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hcbrt_pos]
      exact hsmall
    have hK1 : 1 ≤ K := by omega
    have hH1 : 1 ≤ K ^ 2 := by nlinarith
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
    have hKle : (K : ℝ) ≤ (u₁ : ℝ) / (X : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hKge : (u₁ : ℝ) / (2 * (X : ℝ) ^ (1 / 3 : ℝ)) ≤ (K : ℝ) := by
      have hlt : (u₁ : ℝ) / (X : ℝ) ^ (1 / 3 : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2K : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by
        have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
        linarith
      rw [div_le_iff₀ (by positivity)]
      have h3 := (div_le_iff₀ hcbrt_pos).mp (hlt.le.trans h2K)
      linarith
    have hKX_le : Real.sqrt ((K : ℝ) * (X : ℝ) / (u₁ : ℝ)) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
      have hu₁pos : (0 : ℝ) < u₁ := by exact_mod_cast hu₁
      have h1 : (K : ℝ) * (X : ℝ) / (u₁ : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ) := by
        have hku : (K : ℝ) / (u₁ : ℝ) ≤ 1 / (X : ℝ) ^ (1 / 3 : ℝ) := by
          rw [div_le_div_iff₀ hu₁pos hcbrt_pos, one_mul]
          exact (le_div_iff₀ hcbrt_pos).mp hKle
        calc (K : ℝ) * (X : ℝ) / (u₁ : ℝ) = ((K : ℝ) / (u₁ : ℝ)) * (X : ℝ) := by ring
          _ ≤ (1 / (X : ℝ) ^ (1 / 3 : ℝ)) * (X : ℝ) := mul_le_mul_of_nonneg_right hku hXpos.le
          _ = (X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]; ring
          _ = (X : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_sub hXpos]; norm_num
      calc Real.sqrt ((K : ℝ) * (X : ℝ) / (u₁ : ℝ))
          ≤ Real.sqrt ((X : ℝ) ^ (2 / 3 : ℝ)) := Real.sqrt_le_sqrt h1
        _ = (X : ℝ) ^ (1 / 3 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]; norm_num
    have hK_le_X : (K : ℝ) ≤ (X : ℝ) := by
      have h1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      have huX : (u₁ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hu₁sq.trans (Nat.sqrt_le_self X)
      calc (K : ℝ) ≤ (u₁ : ℝ) / (X : ℝ) ^ (1 / 3 : ℝ) := hKle
        _ ≤ (u₁ : ℝ) / 1 := div_le_div_of_nonneg_left (Nat.cast_nonneg u₁) zero_lt_one h1
        _ = (u₁ : ℝ) := div_one _
        _ ≤ (X : ℝ) := huX
    have hlogK : 1 + Real.log (K : ℝ) ≤ 1 + Real.log (X : ℝ) := by
      linarith [Real.log_le_log hKpos hK_le_X]
    have hsaw := VoronoiDivisorProof.saw_sum_bound s
      (fun u => (X : ℝ) / ((q : ℝ) * (u : ℝ)) - (resInv q a u : ℝ) / (q : ℝ)) hK2 hH1
    have hfirst : (s.card : ℝ) * ((K : ℝ) / ((K ^ 2 : ℕ) : ℝ) / Real.pi ^ 2 + 1 / (2 * (K : ℝ))) ≤
        2 * (X : ℝ) ^ (1 / 3 : ℝ) := by
      calc (s.card : ℝ) * ((K : ℝ) / ((K ^ 2 : ℕ) : ℝ) / Real.pi ^ 2 + 1 / (2 * (K : ℝ)))
          ≤ (u₁ : ℝ) * (1 / (K : ℝ)) :=
            mul_le_mul hscard (saw_err_coef_le hK2) (by positivity) (Nat.cast_nonneg u₁)
        _ = (u₁ : ℝ) / (K : ℝ) := by ring
        _ ≤ 2 * (X : ℝ) ^ (1 / 3 : ℝ) := by
            rw [div_le_iff₀ hKpos]
            have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (X : ℝ) ^ (1 / 3 : ℝ))).mp hKge
            linarith
    let E (h : ℕ) : ℝ := ‖∑ u ∈ s, VoronoiDivisorProof.phase
      ((h : ℝ) * ((X : ℝ) / ((q : ℝ) * (u : ℝ)) - (resInv q a u : ℝ) / (q : ℝ)))‖
    let M0 : ℝ := Ce * ((Nat.divisors q).card : ℝ)
    have hE_bound (h : ℕ) (hh : 1 ≤ h) :
        E h ≤ M0 * (Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) +
          Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (h : ℝ) * Real.sqrt ((X : ℝ) / (u₁ : ℝ)) +
          (X : ℝ) ^ (1 / 3 : ℝ)) := by
      have hb := hexp hX hq hh hu₁ hu₁₂ hu₂ hu₁sq ha
      refine hb.trans_eq ?_
      dsimp only [M0]
      congr 1
      have hsr : Real.sqrt ((h : ℝ) * (X : ℝ) / (u₁ : ℝ)) = Real.sqrt (h : ℝ) * Real.sqrt ((X : ℝ) / (u₁ : ℝ)) := by
        rw [show (h : ℝ) * (X : ℝ) / (u₁ : ℝ) = (h : ℝ) * ((X : ℝ) / (u₁ : ℝ)) by ring,
          Real.sqrt_mul (Nat.cast_nonneg h)]
      rw [hsr]
      ring
    have hpart1 := S1_block_Icc_part hq1 hK1 (by positivity : 0 ≤ M0) hlogq hlogK hKX_le hE_bound
    have hpart2 := S1_block_Ioc_part hq1 hK1 (by positivity : 0 ≤ M0) hlogq hKX_le hE_bound
    have hsumH_le := saw_sum_split_Icc_Ioc hK2 E (fun _ => norm_nonneg _)
    have hinner_tot :
        (((Nat.divisors q).card : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 * Real.sqrt (q : ℝ) +
          2 * ((Nat.divisors q).card : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) +
          (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (1 / 3 : ℝ)) +
        (4 * ((Nat.divisors q).card : ℝ) * (1 + Real.log (X : ℝ)) * Real.sqrt (q : ℝ) +
          4 * ((Nat.divisors q).card : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) +
          2 * (X : ℝ) ^ (1 / 3 : ℝ)) ≤
        16 * ((Nat.divisors q).card : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 *
          (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) := by
      have hlog_sq : 1 + Real.log (X : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 2 := by nlinarith
      have hlog_ge1 : (1 : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 2 := one_le_pow₀ hlogX1
      have h1 : (1 : ℝ) ≤ ((Nat.divisors q).card : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 :=
        one_le_mul_of_one_le_of_one_le hd1 hlog_ge1
      have h2 : ((Nat.divisors q).card : ℝ) ≤ ((Nat.divisors q).card : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 :=
        le_mul_of_one_le_right (by positivity) hlog_ge1
      have h3 : (1 + Real.log (X : ℝ)) ≤ ((Nat.divisors q).card : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 :=
        hlog_sq.trans (le_mul_of_one_le_left (by positivity) hd1)
      have h4 : ((Nat.divisors q).card : ℝ) * (1 + Real.log (X : ℝ)) ≤
          ((Nat.divisors q).card : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      have hqR : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
      nlinarith
    have htot1 :
        M0 * (((Nat.divisors q).card : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 * Real.sqrt (q : ℝ) +
          2 * ((Nat.divisors q).card : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) +
          (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (1 / 3 : ℝ)) +
        M0 * (4 * ((Nat.divisors q).card : ℝ) * (1 + Real.log (X : ℝ)) * Real.sqrt (q : ℝ) +
          4 * ((Nat.divisors q).card : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) +
          2 * (X : ℝ) ^ (1 / 3 : ℝ)) ≤
        (16 * Ce) * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 2 *
          (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) := by
      rw [← mul_add]
      calc M0 * _ ≤ M0 * (16 * ((Nat.divisors q).card : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 *
            (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left hinner_tot (by positivity)
        _ = (16 * Ce) * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 2 *
            (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) := by dsimp only [M0]; ring
    have hfirst2 : 2 * (X : ℝ) ^ (1 / 3 : ℝ) ≤
        4 * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 2 *
          (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) := by
      have hsum_ge : (X : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ) :=
        le_add_of_nonneg_left (Real.sqrt_nonneg _)
      have hmul4 : 2 ≤ 4 * ((((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 2) := by linarith
      calc 2 * (X : ℝ) ^ (1 / 3 : ℝ)
          ≤ (4 * ((((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 2)) *
              (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) :=
            mul_le_mul hmul4 hsum_ge hcbrt_pos.le (by positivity)
        _ = _ := by ring
    calc |∑ u ∈ s, VoronoiDivisorProof.saw _|
        ≤ (s.card : ℝ) * ((K : ℝ) / ((K ^ 2 : ℕ) : ℝ) / Real.pi ^ 2 + 1 / (2 * (K : ℝ))) +
          (∑ h ∈ Finset.Icc 1 (K ^ 2), (K : ℝ) * min 2 (2 * Real.pi * (h : ℝ) / (K : ℝ)) * E h / ((h : ℝ) ^ 2)) /
            (2 * Real.pi ^ 2) := hsaw
      _ ≤ 2 * (X : ℝ) ^ (1 / 3 : ℝ) + ((∑ h ∈ Finset.Icc 1 K, E h / (h : ℝ)) +
            ∑ h ∈ Finset.Ioc K (K ^ 2), (K : ℝ) * E h / ((h : ℝ) ^ 2)) := by
          exact add_le_add hfirst hsumH_le
      _ ≤ 4 * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 2 *
            (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) +
          (16 * Ce) * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 2 *
            (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) := by linarith
      _ = _ := by ring

private lemma dyadic_partition_Icc (f : ℕ → ℝ) {M k : ℕ} (hM : 1 ≤ M) (hk : M ≤ 2 ^ k) :
    ∑ n ∈ Finset.Icc 1 M, f n =
      f 1 + ∑ j ∈ Finset.range k, ∑ n ∈ Finset.Ioc (2 ^ j) (min M (2 ^ (j + 1))), f n := by
  induction k generalizing M with
  | zero =>
    have hM1 : M = 1 := by omega
    subst hM1
    simp
  | succ k ih =>
    by_cases hle : M ≤ 2 ^ k
    · rw [Finset.sum_range_succ, ih hM hle]
      have hempty : Finset.Ioc (2 ^ k) (min M (2 ^ (k + 1))) = ∅ := by
        rw [Finset.Ioc_eq_empty]
        omega
      rw [hempty, Finset.sum_empty, add_zero]
    · have hlt : 2 ^ k < M := by omega
      have hsplit : Finset.Icc 1 M = Finset.Icc 1 (2 ^ k) ∪ Finset.Ioc (2 ^ k) M := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        omega
      have hdisj : Disjoint (Finset.Icc 1 (2 ^ k)) (Finset.Ioc (2 ^ k) M) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        rw [Finset.mem_Icc] at h1
        rw [Finset.mem_Ioc] at h2
        omega
      rw [hsplit, Finset.sum_union hdisj, ih Nat.one_le_two_pow le_rfl, Finset.sum_range_succ]
      have hmin : min M (2 ^ (k + 1)) = M := min_eq_left hk
      rw [hmin]
      have hcongr : ∑ j ∈ Finset.range k, ∑ n ∈ Finset.Ioc (2 ^ j) (min (2 ^ k) (2 ^ (j + 1))), f n =
          ∑ j ∈ Finset.range k, ∑ n ∈ Finset.Ioc (2 ^ j) (min M (2 ^ (j + 1))), f n := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < k := Finset.mem_range.mp hj
        have hpow : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [min_eq_right hpow, min_eq_right (hpow.trans hlt.le)]
      rw [hcongr]
      ring

lemma S1_uniform_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X q : ℕ} [NeZero q] {a : ℤ},
        2 ≤ X → 2 ≤ q → q ≤ X → Nat.Coprime a.natAbs q →
        |S1 X q a| ≤
          C * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 3 *
            (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) := by
  obtain ⟨Cb, hCb, hblk⟩ := S1_dyadic_block_bound
  refine ⟨1 + 2 * Cb, by positivity, ?_⟩
  intro X q _ a hX hq hqX ha
  let M := X.sqrt
  have hM1 : 1 ≤ M := Nat.sqrt_pos.mpr (by omega)
  let k := M.log2 + 1
  have hMk : M ≤ 2 ^ k := (Nat.lt_log2_self (n := M)).le
  let g (u : ℕ) : ℝ :=
    if Nat.Coprime u q then
      VoronoiDivisorProof.saw ((X : ℝ) / ((q : ℝ) * (u : ℝ)) - (resInv q a u : ℝ) / (q : ℝ))
    else 0
  have hS1 : S1 X q a = ∑ u ∈ Finset.Icc 1 M, g u := by
    unfold S1
    rw [Finset.sum_filter]
  rw [hS1, dyadic_partition_Icc g hM1 hMk]
  have hblock (j : ℕ) :
      |∑ u ∈ Finset.Ioc (2 ^ j) (min M (2 ^ (j + 1))), g u| ≤
        Cb * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 2 *
          (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) := by
    by_cases hj : 2 ^ j ≤ min M (2 ^ (j + 1))
    · have hrew : ∑ u ∈ Finset.Ioc (2 ^ j) (min M (2 ^ (j + 1))), g u =
          ∑ u ∈ (Finset.Ioc (2 ^ j) (min M (2 ^ (j + 1)))).filter (fun u => Nat.Coprime u q),
            VoronoiDivisorProof.saw ((X : ℝ) / ((q : ℝ) * (u : ℝ)) - (resInv q a u : ℝ) / (q : ℝ)) := by
        rw [Finset.sum_filter]
      rw [hrew]
      exact hblk hX hq hqX Nat.one_le_two_pow hj
        ((min_le_right M (2 ^ (j + 1))).trans_eq (by rw [pow_succ, mul_comm]))
        (hj.trans (min_le_left M _)) ha
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, abs_zero]
      positivity
  have hsum_j : |∑ j ∈ Finset.range k, ∑ u ∈ Finset.Ioc (2 ^ j) (min M (2 ^ (j + 1))), g u| ≤
      (k : ℝ) * (Cb * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 2 *
        (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ))) := by
    calc |∑ j ∈ Finset.range k, _|
        ≤ ∑ j ∈ Finset.range k, |∑ u ∈ Finset.Ioc (2 ^ j) (min M (2 ^ (j + 1))), g u| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range k, _ := Finset.sum_le_sum fun j _ => hblock j
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hk_le : (k : ℝ) ≤ 2 * (1 + Real.log (X : ℝ)) := by
    have hpow : (2 : ℝ) ^ M.log2 ≤ (X : ℝ) := by
      have hnat : 2 ^ M.log2 ≤ X := (Nat.log2_self_le (by omega : M ≠ 0)).trans (Nat.sqrt_le_self X)
      exact_mod_cast hnat
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ M.log2) hpow
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hMlog : (M.log2 : ℝ) ≤ 2 * Real.log (X : ℝ) := by nlinarith
    dsimp only [k]
    push_cast
    linarith
  have hg1 : |g 1| ≤ 1 := by
    dsimp only [g]
    split_ifs
    · exact (VoronoiDivisorProof.saw_abs _).trans (by norm_num)
    · simp
  have hd1 : (1 : ℝ) ≤ ((Nat.divisors q).card : ℝ) := by
    have : 1 ≤ (Nat.divisors q).card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    exact_mod_cast this
  have hlogX1 : 1 ≤ 1 + Real.log (X : ℝ) := by
    linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X) : (1 : ℝ) ≤ X)]
  have hX1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
  have h1le : (1 : ℝ) ≤ (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 3 *
      (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) := by
    have h12 : 1 ≤ (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 3 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) (one_le_pow₀ hlogX1)
    have hsum1 : 1 ≤ Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ) := by linarith [Real.sqrt_nonneg (q : ℝ)]
    exact one_le_mul_of_one_le_of_one_le h12 hsum1
  calc |g 1 + ∑ j ∈ Finset.range k, ∑ u ∈ Finset.Ioc (2 ^ j) (min M (2 ^ (j + 1))), g u|
      ≤ |g 1| + |∑ j ∈ Finset.range k, ∑ u ∈ Finset.Ioc (2 ^ j) (min M (2 ^ (j + 1))), g u| :=
        abs_add_le _ _
    _ ≤ 1 + (2 * (1 + Real.log (X : ℝ))) *
          (Cb * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 2 *
            (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ))) := by
        refine add_le_add hg1 (hsum_j.trans ?_)
        exact mul_le_mul_of_nonneg_right hk_le (by positivity)
    _ ≤ (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 3 *
          (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) +
        (2 * Cb) * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 3 *
          (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) := by
        have : (2 * (1 + Real.log (X : ℝ))) *
            (Cb * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 2 *
              (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ))) =
          (2 * Cb) * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 3 *
            (Real.sqrt (q : ℝ) + (X : ℝ) ^ (1 / 3 : ℝ)) := by ring
        linarith
    _ = _ := by ring

private lemma tail_exp_bound {X q h : ℕ} [NeZero q] {a : ℤ} (hq : 2 ≤ q) (hh : 1 ≤ h)
    (ha : Nat.Coprime a.natAbs q) (θ : ℝ) :
    ‖∑ u ∈ (Finset.Ioc (q * (X.sqrt / q)) X.sqrt).filter (fun u => Nat.Coprime u q),
        VoronoiDivisorProof.phase ((h : ℝ) * (θ - (resInv q a u : ℝ) / (q : ℝ)))‖ ≤
      2 * ((Nat.divisors q).card : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (q : ℝ) *
        (1 + Real.log (q : ℝ)) := by
  let L := q * (X.sqrt / q)
  let R := X.sqrt
  let s := (Finset.Ioc L R).filter (fun u => Nat.Coprime u q)
  have hq1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hrem_nat : R - L < q := by
    dsimp only [L, R]
    have hdiv := Nat.div_add_mod X.sqrt q
    have hmod := Nat.mod_lt X.sqrt hq1
    omega
  have hlogq1 : 1 ≤ 1 + Real.log (q : ℝ) := by
    linarith [Real.log_nonneg (by exact_mod_cast hq1 : (1 : ℝ) ≤ q)]
  have hpull : ∑ u ∈ s, VoronoiDivisorProof.phase ((h : ℝ) * (θ - (resInv q a u : ℝ) / (q : ℝ))) =
      VoronoiDivisorProof.phase ((h : ℝ) * θ) *
        ∑ u ∈ s, (1 : ℂ) * VoronoiDivisorProof.phase (-(h : ℝ) * (resInv q a u : ℝ) / (q : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [one_mul, ← phase_add_eq]
    congr 1
    ring
  rw [hpull, norm_mul, norm_phase_eq_one, one_mul, fourier_inv_exp_identity hq1 h ha]
  let J (k : ℤ) : ℂ := ∑ u ∈ Finset.Ioc L R, VoronoiDivisorProof.phase (-(k : ℝ) * (u : ℝ) / (q : ℝ))
  have hJeq (k : ℤ) : ∑ u ∈ Finset.Ioc L R, (1 : ℂ) * VoronoiDivisorProof.phase (-(k : ℝ) * (u : ℝ) / (q : ℝ)) = J k := by
    simp [J]
  simp_rw [hJeq]
  have hnorm1 := fourier_weil_norm_le (h := h) hq1 ha J
  have h0mem : (0 : ℤ) ∈ symFreqs q := by
    unfold symFreqs
    rw [Finset.mem_Icc]
    omega
  have hJsum : ∑ k ∈ symFreqs q, ‖J k‖ ≤ 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hsplit0 : ∑ k ∈ symFreqs q, ‖J k‖ = ‖J 0‖ + ∑ k ∈ (symFreqs q).filter (fun k : ℤ => k ≠ 0), ‖J k‖ := by
      rw [← Finset.add_sum_erase _ _ h0mem]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_erase, Finset.mem_filter, and_comm]
    rw [hsplit0]
    have hJ0 : ‖J 0‖ ≤ (q : ℝ) := by
      calc ‖J 0‖ ≤ ∑ _u ∈ Finset.Ioc L R, (1 : ℝ) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
            rw [norm_phase_eq_one]
        _ = ((Finset.Ioc L R).card : ℝ) := by simp
        _ ≤ (q : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast hrem_nat.le
    have hJnz : ∑ k ∈ (symFreqs q).filter (fun k : ℤ => k ≠ 0), ‖J k‖ ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by
      calc ∑ k ∈ (symFreqs q).filter (fun k : ℤ => k ≠ 0), ‖J k‖
          ≤ ∑ k ∈ (symFreqs q).filter (fun k : ℤ => k ≠ 0), (q : ℝ) / (2 * |(k : ℝ)|) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk' := Finset.mem_filter.mp hk
            exact geom_phase_sum_le L R q hq k hk'.2 (symFreqs_abs_le hq1 hk'.1)
        _ = ((q : ℝ) / 2) * ∑ k ∈ (symFreqs q).filter (fun k : ℤ => k ≠ 0), (1 : ℝ) / |(k : ℝ)| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ((q : ℝ) / 2) * (2 * (1 + Real.log (q : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_inv_abs_symFreqs_le hq) (by positivity)
        _ = (q : ℝ) * (1 + Real.log (q : ℝ)) := by ring
    nlinarith
  calc ‖(1 / (q : ℂ)) * ∑ k ∈ symFreqs q, KSum q k (-(h : ℤ) * a) * J k‖
      ≤ ((Nat.divisors q).card : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / Real.sqrt (q : ℝ) *
          (2 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        hnorm1.trans (mul_le_mul_of_nonneg_left hJsum (by positivity))
    _ = 2 * ((Nat.divisors q).card : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) *
          ((1 / Real.sqrt (q : ℝ)) * (q : ℝ)) * (1 + Real.log (q : ℝ)) := by ring
    _ = 2 * ((Nat.divisors q).card : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (q : ℝ) *
          (1 + Real.log (q : ℝ)) := by rw [inv_sqrt_mul_self_eq_sqrt hqpos]

lemma tail_saw_uniform_bound {X q : ℕ} [NeZero q] {a : ℤ} (hq : 2 ≤ q)
    (ha : Nat.Coprime a.natAbs q) (θ : ℝ) :
    |∑ u ∈ (Finset.Ioc (q * (X.sqrt / q)) X.sqrt).filter (fun u => Nat.Coprime u q),
        VoronoiDivisorProof.saw (θ - (resInv q a u : ℝ) / (q : ℝ))| ≤
      20 * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (q : ℝ)) ^ 2 * Real.sqrt (q : ℝ) := by
  let L := q * (X.sqrt / q)
  let R := X.sqrt
  let s := (Finset.Ioc L R).filter (fun u => Nat.Coprime u q)
  have hq1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hsqpos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqpos
  have hrem_nat : R - L < q := by
    dsimp only [L, R]
    have hdiv := Nat.div_add_mod X.sqrt q
    have hmod := Nat.mod_lt X.sqrt hq1
    omega
  have hscard : (s.card : ℝ) ≤ (q : ℝ) := by
    have h1 : s.card ≤ (Finset.Ioc L R).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Ioc] at h1
    exact_mod_cast h1.trans hrem_nat.le
  have hd1 : (1 : ℝ) ≤ ((Nat.divisors q).card : ℝ) := by
    have : 1 ≤ (Nat.divisors q).card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    exact_mod_cast this
  have hlogq1 : 1 ≤ 1 + Real.log (q : ℝ) := by
    linarith [Real.log_nonneg (by exact_mod_cast hq1 : (1 : ℝ) ≤ q)]
  have hprod1 : (1 : ℝ) ≤ (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (q : ℝ)) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) (one_le_pow₀ hlogq1)
  by_cases hq4 : q < 4
  · have htriv : |∑ u ∈ s, VoronoiDivisorProof.saw (θ - (resInv q a u : ℝ) / (q : ℝ))| ≤ (q : ℝ) := by
      calc |∑ u ∈ s, VoronoiDivisorProof.saw _|
          ≤ ∑ u ∈ s, |VoronoiDivisorProof.saw _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u ∈ s, (1 / 2 : ℝ) := Finset.sum_le_sum fun _ _ => VoronoiDivisorProof.saw_abs _
        _ = (s.card : ℝ) * (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (q : ℝ) := by linarith [hscard, hqpos]
    have hq_sq : (q : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
      have hq3 : (q : ℝ) ≤ 4 := by exact_mod_cast (by omega : q ≤ 4)
      have hsq : Real.sqrt (q : ℝ) ≤ 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
        exact Real.sqrt_le_sqrt hq3
      have hmul : (q : ℝ) = Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) := (Real.mul_self_sqrt hqpos.le).symm
      nlinarith
    have h20 : 2 ≤ 20 * ((((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (q : ℝ)) ^ 2) := by linarith
    calc |∑ u ∈ s, VoronoiDivisorProof.saw _| ≤ (q : ℝ) := htriv
      _ ≤ 2 * Real.sqrt (q : ℝ) := hq_sq
      _ ≤ (20 * ((((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (q : ℝ)) ^ 2)) * Real.sqrt (q : ℝ) :=
          mul_le_mul_of_nonneg_right h20 hsqpos.le
      _ = _ := by ring
  · push Not at hq4
    let K := q.sqrt
    have hK2 : 2 ≤ K := Nat.le_sqrt.mpr (by omega)
    have hK1 : 1 ≤ K := by omega
    have hH1 : 1 ≤ K ^ 2 := by nlinarith
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
    have hKge : Real.sqrt (q : ℝ) ≤ 2 * (K : ℝ) := by
      have hlt : q < (K + 1) * (K + 1) := Nat.lt_succ_sqrt q
      have hle : q ≤ (2 * K) * (2 * K) := by nlinarith
      have hleR : (q : ℝ) ≤ (2 * (K : ℝ)) ^ 2 := by
        rw [sq]
        exact_mod_cast hle
      calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((2 * (K : ℝ)) ^ 2) := Real.sqrt_le_sqrt hleR
        _ = 2 * (K : ℝ) := Real.sqrt_sq (by positivity)
    have hK_le_q : (K : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sqrt_le_self q
    have hlogK : 1 + Real.log (K : ℝ) ≤ 1 + Real.log (q : ℝ) := by
      linarith [Real.log_le_log hKpos hK_le_q]
    have hsaw := VoronoiDivisorProof.saw_sum_bound s
      (fun u => θ - (resInv q a u : ℝ) / (q : ℝ)) hK2 hH1
    have hfirst : (s.card : ℝ) * ((K : ℝ) / ((K ^ 2 : ℕ) : ℝ) / Real.pi ^ 2 + 1 / (2 * (K : ℝ))) ≤
        2 * Real.sqrt (q : ℝ) := by
      calc (s.card : ℝ) * ((K : ℝ) / ((K ^ 2 : ℕ) : ℝ) / Real.pi ^ 2 + 1 / (2 * (K : ℝ)))
          ≤ (q : ℝ) * (1 / (K : ℝ)) :=
            mul_le_mul hscard (saw_err_coef_le hK2) (by positivity) hqpos.le
        _ = (q : ℝ) / (K : ℝ) := by ring
        _ ≤ 2 * Real.sqrt (q : ℝ) := by
            rw [div_le_iff₀ hKpos]
            have hmul : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) ≤ Real.sqrt (q : ℝ) * (2 * (K : ℝ)) :=
              mul_le_mul_of_nonneg_left hKge hsqpos.le
            rw [Real.mul_self_sqrt hqpos.le] at hmul
            linarith
    let E (h : ℕ) : ℝ := ‖∑ u ∈ s, VoronoiDivisorProof.phase
      ((h : ℝ) * (θ - (resInv q a u : ℝ) / (q : ℝ)))‖
    have hsumH_le := saw_sum_split_Icc_Ioc hK2 E (fun _ => norm_nonneg _)
    let P0 : ℝ := 2 * ((Nat.divisors q).card : ℝ) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))
    have hp1 : ∑ h ∈ Finset.Icc 1 K, E h / (h : ℝ) ≤
        2 * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (q : ℝ)) ^ 2 * Real.sqrt (q : ℝ) := by
      calc ∑ h ∈ Finset.Icc 1 K, E h / (h : ℝ)
          ≤ ∑ h ∈ Finset.Icc 1 K, P0 * (Real.sqrt (Nat.gcd h q : ℝ) / (h : ℝ)) := by
            refine Finset.sum_le_sum fun h hh => ?_
            have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
            have hhpos : (0 : ℝ) < h := by exact_mod_cast hh1
            calc E h / (h : ℝ)
                ≤ (2 * ((Nat.divisors q).card : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (q : ℝ) *
                    (1 + Real.log (q : ℝ))) / (h : ℝ) :=
                  div_le_div_of_nonneg_right (tail_exp_bound hq hh1 ha θ) hhpos.le
              _ = P0 * (Real.sqrt (Nat.gcd h q : ℝ) / (h : ℝ)) := by dsimp only [P0]; ring
        _ = P0 * ∑ h ∈ Finset.Icc 1 K, Real.sqrt (Nat.gcd h q : ℝ) / (h : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ P0 * (((Nat.divisors q).card : ℝ) * (1 + Real.log (K : ℝ))) :=
            mul_le_mul_of_nonneg_left (gcd_harmonic_sum_Icc_le hq1 hK1) (by positivity)
        _ ≤ P0 * (((Nat.divisors q).card : ℝ) * (1 + Real.log (q : ℝ))) := by gcongr
        _ = 2 * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (q : ℝ)) ^ 2 * Real.sqrt (q : ℝ) := by
            dsimp only [P0]; ring
    have hp2 : ∑ h ∈ Finset.Ioc K (K ^ 2), (K : ℝ) * E h / ((h : ℝ) ^ 2) ≤
        8 * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (q : ℝ)) ^ 2 * Real.sqrt (q : ℝ) := by
      calc ∑ h ∈ Finset.Ioc K (K ^ 2), (K : ℝ) * E h / ((h : ℝ) ^ 2)
          ≤ ∑ h ∈ Finset.Ioc K (K ^ 2), P0 * ((K : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / ((h : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun h hh => ?_
            have hh1 : 1 ≤ h := by have := (Finset.mem_Ioc.mp hh).1; omega
            calc (K : ℝ) * E h / ((h : ℝ) ^ 2)
                ≤ (K : ℝ) * (2 * ((Nat.divisors q).card : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) * Real.sqrt (q : ℝ) *
                    (1 + Real.log (q : ℝ))) / ((h : ℝ) ^ 2) := by gcongr; exact tail_exp_bound hq hh1 ha θ
              _ = P0 * ((K : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / ((h : ℝ) ^ 2)) := by dsimp only [P0]; ring
        _ = P0 * ∑ h ∈ Finset.Ioc K (K ^ 2), (K : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / ((h : ℝ) ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ P0 * (4 * ((Nat.divisors q).card : ℝ)) :=
            mul_le_mul_of_nonneg_left (gcd_sq_tail_sum_Ioc_le hq1 hK1) (by positivity)
        _ = (8 * (((Nat.divisors q).card : ℝ) ^ 2) * Real.sqrt (q : ℝ)) * (1 + Real.log (q : ℝ)) := by
            dsimp only [P0]; ring
        _ ≤ (8 * (((Nat.divisors q).card : ℝ) ^ 2) * Real.sqrt (q : ℝ)) * (1 + Real.log (q : ℝ)) ^ 2 := by
            apply mul_le_mul_of_nonneg_left (by nlinarith : 1 + Real.log (q : ℝ) ≤ (1 + Real.log (q : ℝ)) ^ 2)
            positivity
        _ = 8 * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (q : ℝ)) ^ 2 * Real.sqrt (q : ℝ) := by ring
    have hfirst2 : 2 * Real.sqrt (q : ℝ) ≤
        10 * (((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (q : ℝ)) ^ 2 * Real.sqrt (q : ℝ) := by
      have h10 : 2 ≤ 10 * ((((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (q : ℝ)) ^ 2) := by linarith
      calc 2 * Real.sqrt (q : ℝ)
          ≤ (10 * ((((Nat.divisors q).card : ℝ) ^ 2) * (1 + Real.log (q : ℝ)) ^ 2)) * Real.sqrt (q : ℝ) :=
            mul_le_mul_of_nonneg_right h10 hsqpos.le
        _ = _ := by ring
    calc |∑ u ∈ s, VoronoiDivisorProof.saw _|
        ≤ (s.card : ℝ) * ((K : ℝ) / ((K ^ 2 : ℕ) : ℝ) / Real.pi ^ 2 + 1 / (2 * (K : ℝ))) +
          (∑ h ∈ Finset.Icc 1 (K ^ 2), (K : ℝ) * min 2 (2 * Real.pi * (h : ℝ) / (K : ℝ)) * E h / ((h : ℝ) ^ 2)) /
            (2 * Real.pi ^ 2) := hsaw
      _ ≤ 2 * Real.sqrt (q : ℝ) + ((∑ h ∈ Finset.Icc 1 K, E h / (h : ℝ)) +
            ∑ h ∈ Finset.Ioc K (K ^ 2), (K : ℝ) * E h / ((h : ℝ) ^ 2)) := by
          exact add_le_add hfirst hsumH_le
      _ ≤ _ := by linarith

end DivisorApSelbergHooley
