import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleMainTail
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoScale
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoMaskLemmas
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrbitControl

/- TwoCoprimeMass -/
section

/-!
Removing a fixed squarefree modulus from the squarefree totient mass.
The unrestricted asymptotic is GoldbachLiLiuStableTotientProof in
Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8, as used by the #2753 team
in BlueLinnikSubpowerTripleVariance.DyadicCore. We use their divisor identity
from BlueLinnikSubpowerTripleVariance.OrbitControl.
-/

namespace Lin2.Pole
open Finset Filter GoldbachLiLiuStableTotientProof
open scoped Classical Topology
noncomputable section

private def fullMass (R : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 R).filter Squarefree, 1 / (d.totient:ℝ)

private def pairs (H R : ℕ) : Finset (ℕ × ℕ) :=
  H.divisors ×ˢ (Icc 1 R).filter (fun d => d.Coprime H ∧ Squarefree d)

private def products (H R : ℕ) : Finset ℕ :=
  (pairs H R).image fun p => p.1 * p.2

private theorem gcd_product {H R : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs H R) :
    (p.1 * p.2).gcd H = p.1 := by
  obtain ⟨he, hd⟩ := mem_product.mp hp
  rw [((mem_filter.mp hd).2.1).gcd_mul_right_cancel, Nat.gcd_eq_left
    (Nat.dvd_of_mem_divisors he)]

private theorem products_sum {H : ℕ} (hs : Squarefree H) (R : ℕ) :
    (∑ n ∈ products H R, 1 / (n.totient:ℝ)) = (H:ℝ) / H.totient * auxMass H R := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(pairs H R) := by
    intro x hx y hy he
    have hxy : x.1 = y.1 :=
      (gcd_product hx).symm.trans ((congrArg (fun n : ℕ => n.gcd H) he).trans (gcd_product hy))
    change x.1 * x.2 = y.1 * y.2 at he
    rw [← hxy] at he
    exact Prod.ext hxy (Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_mem_divisors (mem_product.mp hx).1) he)
  rw [products, sum_image hinj, pairs, sum_product, ← GBLin.Alias.divisor_inverse_phi hs,
    auxMass, sum_mul_sum]
  refine sum_congr rfl fun e he => sum_congr rfl fun d hd => ?_
  have h : e.Coprime d :=
    (Nat.Coprime.of_dvd_right (Nat.dvd_of_mem_divisors he) (mem_filter.mp hd).2.1).symm
  rw [Nat.totient_mul h, Nat.cast_mul, div_mul_div_comm, one_mul]

private theorem products_in {H : ℕ} (hs : Squarefree H) (R : ℕ) :
    products H R ⊆ (Icc 1 (H*R)).filter Squarefree := by
  intro n hn
  obtain ⟨⟨e, d⟩, he, rfl⟩ := mem_image.mp hn
  obtain ⟨he, hd⟩ := mem_product.mp he
  obtain ⟨hr, hcop, hsq⟩ := mem_filter.mp hd
  have hev := Nat.dvd_of_mem_divisors he
  have hep := Nat.pos_of_mem_divisors he
  have hd1 := (mem_Icc.mp hr).1
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hep hd1, ?_⟩, ?_⟩
  · exact Nat.mul_le_mul (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hev) (mem_Icc.mp hr).2
  · exact Nat.squarefree_mul_iff.mpr
      ⟨(Nat.Coprime.of_dvd_right hev hcop).symm, hs.squarefree_of_dvd hev, hsq⟩

private theorem products_cover {H : ℕ} (hs : Squarefree H) (R : ℕ) :
    (Icc 1 R).filter Squarefree ⊆ products H R := by
  intro n hn
  obtain ⟨hR, hsq⟩ := mem_filter.mp hn
  obtain ⟨hn1, hnR⟩ := mem_Icc.mp hR
  let e := n.gcd H
  have he : 0 < e := Nat.gcd_pos_of_pos_left _ hn1
  have hen : e ∣ n := Nat.gcd_dvd_left _ _
  have heH : e ∣ H := Nat.gcd_dvd_right _ _
  have hsq' : Squarefree (e * (n/e)) := by rwa [Nat.mul_div_cancel' hen]
  obtain ⟨hc, _, hd⟩ := Nat.squarefree_mul_iff.mp hsq'
  have hcop : (n/e).Coprime H := by
    have h' : (n/e).Coprime (e * (H/e)) :=
      Nat.coprime_mul_iff_right.mpr ⟨hc.symm, Nat.coprime_div_gcd_div_gcd he⟩
    rwa [Nat.mul_div_cancel' heH] at h'
  refine mem_image.mpr ⟨(e,n/e), ?_, Nat.mul_div_cancel' hen⟩
  exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨heH, hs.ne_zero⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hen) he,
      (Nat.div_le_self n e).trans hnR⟩, hcop, hd⟩⟩

private theorem aux_sandwich {H : ℕ} (hs : Squarefree H) (R : ℕ) :
    fullMass R ≤ (H:ℝ) / H.totient * auxMass H R ∧
      (H:ℝ) / H.totient * auxMass H R ≤ fullMass (H*R) := by
  rw [← products_sum hs]
  exact ⟨sum_le_sum_of_subset_of_nonneg (products_cover hs R) (fun _ _ _ => by positivity),
    sum_le_sum_of_subset_of_nonneg (products_in hs R) (fun _ _ _ => by positivity)⟩

private theorem fullMass_eq (R : ℕ) :
    fullMass R = ∑ d ∈ Icc 1 R, squarefreeTotientMass d := by
  rw [fullMass, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  rw [squarefreeTotientMass_apply]
  by_cases h : Squarefree d
  · rw [ite_eq_left h, show (ArithmeticFunction.moebius d : ℝ) ^ 2 = 1 by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree h]
  · rw [ite_eq_right h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    norm_num

private theorem power_grows : Tendsto (fun N : ℕ => (N:ℝ)^expo) atTop atTop :=
  (tendsto_rpow_atTop (show 0 < expo by unfold expo; norm_num)).comp
    tendsto_natCast_atTop_atTop

private theorem double_len_grows :
    Tendsto (fun N : ℕ => 2 * (len N:ℝ)) atTop atTop :=
  (tendsto_natCast_atTop_atTop.comp len_grows).const_mul_atTop (by norm_num : (0:ℝ) < 2)

private theorem full_limit {A : ℝ} (hA : 0 < A) :
    Tendsto (fun N : ℕ => fullMass ⌊A * (N:ℝ)^expo⌋₊ / (2 * (len N:ℝ)))
      atTop (𝓝 (expo * factor)) := by
  have hg := power_grows.const_mul_atTop hA
  have hm := squarefreeTotientMass_sum_div_log_tendsto.comp hg
  have hl : Tendsto (fun N : ℕ => Real.log (A * (N:ℝ)^expo) / (2 * (len N:ℝ)))
      atTop (𝓝 (expo * factor)) := by
    have h := (double_len_grows.const_div_atTop (Real.log A)).add (len_scale.const_mul expo)
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    rw [Real.log_mul hA.ne' (by positivity), Real.log_rpow (by positivity), add_div,
      mul_div_assoc]
  have h := hm.mul hl
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hg.eventually_gt_atTop 1] with N hN
  simp only [Function.comp_apply, fullMass_eq]
  exact div_mul_div_cancel₀ (Real.log_pos hN).ne'

private theorem scaled_limit {H : ℕ} (hs : Squarefree H) :
    Tendsto (fun N : ℕ => (H:ℝ) / H.totient * auxMass H (cutoff N) / (2 * (len N:ℝ)))
      atTop (𝓝 (expo * factor)) := by
  have hH : 0 < (H:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs.ne_zero
  have hlow : Tendsto (fun N : ℕ => fullMass (cutoff N) / (2 * (len N:ℝ)))
      atTop (𝓝 (expo * factor)) := by
    simpa only [one_mul, cutoff] using full_limit (A := 1) zero_lt_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow (full_limit hH) ?_ ?_
  · exact fun N => div_le_div_of_nonneg_right (aux_sandwich hs _).1 (by positivity)
  · intro N
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (aux_sandwich hs _).2.trans ?_
    have hb : H * cutoff N ≤ ⌊(H:ℝ) * (N:ℝ)^expo⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hH.le
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Icc_subset_Icc_right hb))
      (fun _ _ _ => by positivity)

theorem aux_limit {H : ℕ} (hs : Squarefree H) :
    Tendsto (fun N : ℕ => auxMass H (cutoff N) / (2 * (len N:ℝ))) atTop
      (𝓝 (H.totient / (H:ℝ) * expo * factor)) := by
  have hH : 0 < H := Nat.pos_of_ne_zero hs.ne_zero
  have hphi := Nat.totient_pos.mpr hH
  have h := (scaled_limit hs).const_mul (H.totient / (H:ℝ))
  rw [← mul_assoc] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  rw [← mul_div_assoc, ← mul_assoc, div_mul_div_cancel₀ (by positivity : (H:ℝ) ≠ 0),
    div_self (by positivity), one_mul]

theorem aux_short {H T : ℕ} :
    Tendsto (fun N : ℕ => auxMass H (min T (cutoff N)) / (2 * (len N:ℝ))) atTop (𝓝 0) := by
  have hg : Tendsto cutoff atTop atTop := tendsto_nat_floor_atTop.comp power_grows
  refine (double_len_grows.const_div_atTop (auxMass H T)).congr' ?_
  filter_upwards [hg.eventually_ge_atTop T] with N hN
  rw [min_eq_left hN]

end
end Lin2.Pole

end
