import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P04
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P11
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P23
import Conjectures.Erdos.P1162.P24
import Conjectures.Erdos.P1162.P26
import Conjectures.Erdos.P1162.P30
import Conjectures.Erdos.P1162.P31
import Mathlib.Data.SetLike.Fintype
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M671
open Equiv Filter
open scoped BigOperators Topology

namespace Erdos1162

private theorem familyRatio_true_eq (n : ℕ) :
    subgroupFamilyRatio n (fun _ => True) =
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n := by
  let e : {H : Subgroup (Perm (Fin n)) // True} ≃ Subgroup (Perm (Fin n)) :=
    ⟨Subtype.val,fun H => ⟨H,trivial⟩,fun _ => rfl,fun _ => rfl⟩
  rw [subgroupFamilyRatio,Nat.card_congr e]

theorem ordinary_coarse_count_of_large_orbit_row (T : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hLarge : ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc T n, HasTransitiveOrbit w H) ≤
        C*(2:ℝ)^(-(n:ℝ)/256)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True))
    (hBounded : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (Nat.card {H : Subgroup (Perm (Fin n)) // HasOrbitCutoff T H}:ℝ) ≤
        (2:ℝ)^((1/16+ε)*(n:ℝ)^2))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤
      (2:ℝ)^((1/16+δ)*(n:ℝ)^2) := by
  let ε := δ/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  let a (n : ℕ) := subgroupFamilyRatio n (fun _ => True)
  let E (n : ℕ) := (2:ℝ)^((2*ε)*(n:ℝ)^2)
  let c (n : ℕ) := C*(2:ℝ)^(-(n:ℝ)/256)
  let L (n : ℕ) (H : Subgroup (Perm (Fin n))) :=
    ∃ w ∈ Finset.Icc T n, HasTransitiveOrbit w H
  have ha (n : ℕ) : 0 ≤ a n := familyRatio_nonneg ..
  have hcLim : Tendsto c atTop (𝓝 0) := by
    have h := ((tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by norm_num : (-(1/256):ℝ) < 0))).const_mul C
    simpa only [c,Function.comp_apply,mul_zero,
      show ∀ n : ℕ, -(n:ℝ)/256 = -(1/256:ℝ)*n from fun n => by ring] using h
  have hc : ∀ᶠ n : ℕ in atTop, c n ≤ 1/2 := (hcLim.eventually_lt_const (by norm_num)).mono
    fun _ h => h.le
  have hbounded : ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (fun H => ¬L n H) ≤ E n := by
    filter_upwards [subgroupCountBenchmark_eventually_ge_quadratic hε,hBounded ε hε] with n hbench hbound
    apply (familyRatio_mono n (fun H hH => orbitCutoff_of_no_large_transitiveOrbit H hH)).trans
    rw [subgroupFamilyRatio]
    apply (div_le_iff₀ (subgroupCountBenchmark_pos n)).mpr
    calc
      _ ≤ (2:ℝ)^((1/16+ε)*(n:ℝ)^2) := hbound
      _ = E n*(2:ℝ)^((1/16-ε)*(n:ℝ)^2) := by
        dsimp only [E]
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 1
        ring
      _ ≤ E n*subgroupCountBenchmark n := mul_le_mul_of_nonneg_left hbench (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hLarge.and (hc.and (hbounded.and (eventually_ge_atTop 1))))
  let K := 2 + ∑ m ∈ Finset.range N, a m
  have hK : 2 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg (fun m _ => ha m))
  have hK0 : 0 ≤ K := (by norm_num : (0:ℝ) ≤ 2).trans hK
  have hE (n : ℕ) : 1 ≤ E n := Real.one_le_rpow (by norm_num) (by positivity)
  have hEmono {m n : ℕ} (hm : m ≤ n) : E m ≤ E n := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    gcongr
  have hR (n : ℕ) : a n ≤ K*E n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : N ≤ n
      · obtain ⟨hbig,hhalf,hsmall,hpos⟩ := hN n hn
        have hsum : (∑ m ∈ Finset.range n, a m) ≤ (n:ℝ)*(K*E n) := by
          calc
            _ ≤ ∑ _ ∈ Finset.range n, K*E n := Finset.sum_le_sum fun m hm =>
              (ih m (Finset.mem_range.mp hm)).trans (mul_le_mul_of_nonneg_left
                (hEmono (Finset.mem_range.mp hm).le) hK0)
            _ = _ := by simp
        have hbig' : subgroupFamilyRatio n (L n) ≤ c n*(K*E n) := by
          apply hbig.trans
          have hnreal : (n:ℝ) ≠ 0 := by positivity
          have hnonneg : 0 ≤ c n/n := by dsimp [c]; positivity
          calc
            _ ≤ c n/n*((n:ℝ)*(K*E n)) := mul_le_mul_of_nonneg_left hsum hnonneg
            _ = _ := by field_simp
        have hp := familyRatio_split n (fun _ => True) (L n)
        simp only [true_and] at hp
        change a n ≤ _
        rw [show a n = _ from hp.symm]
        have hE0 : 0 ≤ E n := zero_le_one.trans (hE n)
        have hhalf' := mul_le_mul_of_nonneg_right hhalf (mul_nonneg hK0 hE0)
        have hrest := mul_le_mul_of_nonneg_right hK hE0
        linarith only [hbig',hhalf',hsmall,hrest]
      · have hsum := Finset.single_le_sum (f := a)
          (fun m _ => ha m) (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
        exact hsum.trans ((le_add_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num)).trans
          (le_mul_of_one_le_right hK0 (hE n)))
  let M := max 1 ⌈Real.logb 2 K/ε⌉₊
  filter_upwards [subgroupCountBenchmark_eventually_le_quadratic hε,eventually_ge_atTop M] with n hb hn
  have hKpos : 0 < K := by linarith
  have hKn : K ≤ (2:ℝ)^(ε*(n:ℝ)^2) := by
    have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
    have hlog : Real.logb 2 K/ε ≤ n := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right _ _).trans hn)
    have hn' : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_right hn₁ (Nat.cast_nonneg n)]
    rw [← Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≠ 1) hKpos]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h := (div_le_iff₀ hε).mp hlog
    nlinarith only [h,mul_le_mul_of_nonneg_left hn' hε.le]
  have ht : (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ K*E n*subgroupCountBenchmark n := by
    apply (div_le_iff₀ (subgroupCountBenchmark_pos n)).mp
    simpa only [a,familyRatio_true_eq] using hR n
  calc
    _ ≤ K*E n*subgroupCountBenchmark n := ht
    _ ≤ (2:ℝ)^(ε*(n:ℝ)^2)*E n*(2:ℝ)^((1/16+ε)*(n:ℝ)^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hKn (by positivity)) hb
        (subgroupCountBenchmark_pos n).le (by positivity)
    _ = _ := by
      dsimp only [E]
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      congr 1
      dsimp [ε]
      ring

end Erdos1162
end M671

section M681
open Filter
open scoped Topology

namespace Erdos1162

noncomputable def configurationRealization (n : ℕ) (x : DegreeConfiguration n) :
    Subgroup (Equiv.Perm (Fin n)) :=
  subgroupDegreeEquiv (degree_from_rank_parity n) (realizeProfileConfiguration profileBlock x)

theorem configurationEmbedding_eq_realization (n : ℕ) (x : {x : DegreeConfiguration n // ConfigurationFull x}) :
    configurationEmbedding n x = configurationRealization n x.val := rfl

theorem nonfull_realized_subgroup_ratio_tendsto :
    Tendsto (fun n => subgroupFamilyRatio n (fun H => H ∈ Set.range (configurationRealization n) ∧
      H ∉ Set.range (configurationEmbedding n))) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => by rw [subgroupFamilyRatio, ← card_configuration_eq_benchmark]; positivity)
    _ configurationFull_failure_tendsto_degree
  intro n
  classical
  let A := {H : Subgroup (Equiv.Perm (Fin n)) // H ∈ Set.range (configurationRealization n) ∧
    H ∉ Set.range (configurationEmbedding n)}
  let witness (H : A) := Classical.choose H.property.1
  have hw (H : A) : configurationRealization n (witness H) = H.val := Classical.choose_spec H.property.1
  have hf (H : A) : ¬ConfigurationFull (witness H) := fun h =>
    H.property.2 ⟨⟨witness H, h⟩, hw H⟩
  let f (H : A) : {x : DegreeConfiguration n // ¬ConfigurationFull x} := ⟨witness H, hf H⟩
  have hi : Function.Injective f := by
    intro H K h
    apply Subtype.ext
    rw [← hw H, ← hw K]
    exact congrArg (configurationRealization n)
      (congrArg (fun x : {x : DegreeConfiguration n // ¬ConfigurationFull x} => x.val) h)
  rw [subgroupFamilyRatio, ← card_configuration_eq_benchmark, uniformFraction]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.card_le_card_of_injective f hi) (by positivity)

theorem subgroupCountingAsymptotic_iff_outside_realizations
    (P : (n : ℕ) → Subgroup (Equiv.Perm (Fin n)) → Prop)
    (hP : Tendsto (fun n => subgroupFamilyRatio n (P n)) atTop (𝓝 0)) :
    SubgroupCountingAsymptotic ↔ Tendsto (fun n => subgroupFamilyRatio n
      (fun H => H ∉ Set.range (configurationRealization n) ∧ ¬P n H)) atTop (𝓝 0) := by
  let F (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) := H ∈ Set.range (configurationEmbedding n)
  let R (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) := H ∈ Set.range (configurationRealization n)
  have hFR (n H) : F n H → R n H := by
    rintro ⟨x, rfl⟩
    exact ⟨x.val, rfl⟩
  have heq (n : ℕ) : (fun H => ¬F n H ∧ ¬((R n H ∧ ¬F n H) ∨ P n H)) =
      (fun H => ¬R n H ∧ ¬P n H) := by
    funext H
    exact propext (by specialize hFR n H; tauto)
  have he := subgroupCountingAsymptotic_iff_outside _
    (subgroupFamilyRatio_union_tendsto nonfull_realized_subgroup_ratio_tendsto hP)
  change SubgroupCountingAsymptotic ↔ Tendsto (fun n => subgroupFamilyRatio n
    (fun H => ¬F n H ∧ ¬((R n H ∧ ¬F n H) ∨ P n H))) atTop (𝓝 0) at he
  simpa only [heq] using he

end Erdos1162
end M681

section M705
open Equiv Filter
open scoped BigOperators Topology

namespace Erdos1162

def HasCommonFixedPoint {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ x, ∀ g ∈ H, g x = x

private theorem marked_fixed_point_benchmark_ratio_even {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    (n : ℝ) * subgroupCountBenchmark (n - 1) / subgroupCountBenchmark n ≤
      64 * ((n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (-(1 / 8 : ℝ) * n) := by
  let b := n - 1
  have hbn : b + 1 = n := by dsimp [b]; omega
  have hk : b / 2 + 1 ≤ (b + 1) / 2 := by
    obtain ⟨r, hr⟩ := he
    dsimp [b]
    omega
  have hpoint : (n : ℝ) * subgroupCountBenchmark b / subgroupCountBenchmark n ≤
      (4 * (2 : ℝ) ^ (((1 : ℝ) + 1) / 4)) * (2 * ((n : ℝ) + 1)) ^ 3 *
        (2 : ℝ) ^ (-((1 : ℝ) / 4) * b) := by
    have h := benchmark_pointing_le_of_half_difference b 1 1 hk
    rw [Nat.descFactorial_one, hbn] at h
    simpa only [Nat.reduceAdd, Nat.cast_one] using h
  have hconst : (2 : ℝ) ^ (((1 : ℝ) + 1) / 4) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  have hexp : (2 : ℝ) ^ (-((1 : ℝ) / 4) * b) ≤ (2 : ℝ) ^ (-(1 / 8 : ℝ) * n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hb : n ≤ 2 * b := by dsimp [b]; omega
    linarith only [show (n : ℝ) ≤ 2 * (b : ℝ) by exact_mod_cast hb]
  calc
    _ ≤ _ := hpoint
    _ ≤ (4 * 2) * (2 * ((n : ℝ) + 1)) ^ 3 * (2 : ℝ) ^ (-(1 / 8 : ℝ) * n) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hconst (by norm_num)) (by positivity))
        hexp (by positivity) (by positivity)
    _ = _ := by rw [Nat.cast_add, Nat.cast_one]; ring

theorem common_fixed_point_even_predecessor {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    subgroupFamilyRatio n HasCommonFixedPoint ≤
      64 * ((n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (-(1 / 8 : ℝ) * n) *
        subgroupFamilyRatio (n - 1) (fun _ => True) := by
  let b := n - 1
  have hbn : b + 1 = n := by dsimp [b]; omega
  have hmark := card_subgroups_with_fixed_point_le b
  rw [hbn] at hmark
  have hc : (Nat.card {H : Subgroup (Perm (Fin n)) // HasCommonFixedPoint H} : ℝ) ≤
      (n : ℝ) * Nat.card (Subgroup (Perm (Fin b))) := by
    unfold HasCommonFixedPoint
    exact_mod_cast hmark
  have htotal : subgroupFamilyRatio b (fun _ => True) =
      (Nat.card (Subgroup (Perm (Fin b))) : ℝ) / subgroupCountBenchmark b := by
    simp [subgroupFamilyRatio]
  calc
    _ ≤ ((n : ℝ) * Nat.card (Subgroup (Perm (Fin b)))) / subgroupCountBenchmark n := by
      rw [subgroupFamilyRatio]
      exact div_le_div_of_nonneg_right hc (subgroupCountBenchmark_pos n).le
    _ = ((n : ℝ) * subgroupCountBenchmark b / subgroupCountBenchmark n) *
          subgroupFamilyRatio b (fun _ => True) := by
      rw [htotal]
      field_simp [(subgroupCountBenchmark_pos b).ne', (subgroupCountBenchmark_pos n).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (marked_fixed_point_benchmark_ratio_even hn he)
      (familyRatio_nonneg b _)

theorem even_common_fixed_point_polynomial (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n HasCommonFixedPoint ≤
        K / ((n + 1 : ℕ) : ℝ) ^ k *
          (1 + ∑ m ∈ Finset.range (n + 1), subgroupFamilyRatio m (fun _ => True)) := by
  refine ⟨64 * (2 : ℝ) ^ (k + 3), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2,
    eventually_shifted_pow_le_mul_two_rpow 1 (k + 3) (c := 1 / 8) (by norm_num)]
    with n hn hpoly he
  replace hpoly : ((n + 1 : ℕ) : ℝ) ^ (k + 3) * (2 : ℝ) ^ (-(1 / 8 : ℝ) * n) ≤
      ((1 + 1 : ℕ) : ℝ) ^ (k + 3) * (2 : ℝ) ^ (-((1 / 8 : ℝ) / 2) * n) := by
    have h := mul_le_mul_of_nonneg_right hpoly
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 8 : ℝ) * n))
    rwa [mul_assoc, ← Real.rpow_add (by norm_num),
      show (1 / 8 : ℝ) * n / 2 + -(1 / 8) * n = -((1 / 8) / 2) * n by ring] at h
  let t : ℝ := ((n + 1 : ℕ) : ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hsmall : (2 : ℝ) ^ (-((1 / 8 : ℝ) / 2) * n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hp : t ^ (k + 3) * (2 : ℝ) ^ (-(1 / 8 : ℝ) * n) ≤ (2 : ℝ) ^ (k + 3) := by
    apply le_trans _ (mul_le_of_le_one_right (by positivity) hsmall)
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using hpoly
  have hcoeff : 64 * t ^ 3 * (2 : ℝ) ^ (-(1 / 8 : ℝ) * n) ≤
      (64 * (2 : ℝ) ^ (k + 3)) / t ^ k := by
    apply (le_div_iff₀ (pow_pos ht k)).mpr
    calc
      _ = 64 * (t ^ (k + 3) * (2 : ℝ) ^ (-(1 / 8 : ℝ) * n)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)
  have hsum : subgroupFamilyRatio (n - 1) (fun _ => True) ≤
      1 + ∑ m ∈ Finset.range (n + 1), subgroupFamilyRatio m (fun _ => True) := by
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    exact Finset.single_le_sum (f := fun m => subgroupFamilyRatio m (fun _ => True))
      (fun m _ => familyRatio_nonneg m _) (Finset.mem_range.mpr (by omega))
  exact (common_fixed_point_even_predecessor hn he).trans
    (mul_le_mul hcoeff hsum (familyRatio_nonneg _ _) (by positivity))

end Erdos1162
end M705

section M713
open Equiv Filter
open scoped BigOperators Topology

namespace Erdos1162

theorem eventually_mixed_packet_log_square (D : ℕ) :
    ∀ᶠ w : ℕ in atTop, D * (Nat.log 2 w + 1)^2 ≤ w := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp ((tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num : (1:ℝ) < 2)).eventually_lt_const (show (0:ℝ) < 1/(4*(D+1)) by positivity))
  filter_upwards [eventually_ge_atTop (2^(j+1) : ℕ)] with w hw
  have hwpos : 0 < w := lt_of_lt_of_le (Nat.two_pow_pos _) hw
  let l := Nat.log 2 w
  have hl : j+1 ≤ l := (Nat.le_log_iff_pow_le (by decide) hwpos.ne').mpr hw
  have h := hj l (by omega)
  change (l:ℝ)^2 / 2^l < 1 / (4*((D:ℝ)+1)) at h
  have he := (div_lt_div_iff₀ (by positivity : (0:ℝ)<2^l) (by positivity)).mp h
  have hnat : 4*(D+1)*l^2 ≤ 2^l := by exact_mod_cast (by linarith : (4*((D:ℝ)+1))*(l:ℝ)^2 ≤ 2^l)
  apply le_trans _ (Nat.pow_log_le_self 2 hwpos.ne')
  change D * (l+1)^2 ≤ 2^l
  apply le_trans _ hnat
  have hsq : (l+1)^2 ≤ 4*l^2 := by nlinarith only [hl, Nat.mul_le_mul hl hl, Nat.zero_le j, Nat.zero_le (j*j)]
  nlinarith only [Nat.mul_le_mul_left D hsq, Nat.zero_le (l*l)]

private theorem mixedPacketBound_le_exponent (c t : ℕ) :
    (mixedPacketBound c t : ℝ) ≤ (2:ℝ)^((2/5:ℝ)*(c+t+1)^2+(t:ℝ)^2/2+2*(3*c+4*t)) := by
  let s := c+t
  let w := 3*c+4*t
  let a := (s+1)^2/4
  let d := t^2/4
  have h3 := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<3^5)
    (by norm_num : (3:ℝ)^5 ≤ 2^8)
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at h3
  norm_num at h3
  have ha : 4*a ≤ (s+1)^2 := by dsimp [a]; omega
  have hd : 4*d ≤ t^2 := by dsimp [d]; omega
  have hfac : (3^c * 12^t)*(s+1)*2^t ≤ 2^(2*w) := by
    have h1 : 3^c ≤ 2^(2*c) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    have h2 : 12^t ≤ 2^(4*t) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    have h := Nat.mul_le_mul_right (2^t) (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (s.lt_two_pow_self))
    apply h.trans
    rw [← pow_add,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    dsimp [s,w]
    omega
  have hpow : mixedPacketBound c t ≤ 2^(2*w+2*d)*3^a := by
    unfold mixedPacketBound
    change (3^c * 12^t)*((s+1)*3^a)*(2^t*4^d) ≤ _
    calc
      _ = ((3^c * 12^t)*(s+1)*2^t) * (4^d*3^a) := by ring
      _ ≤ 2^(2*w) * (4^d*3^a) := Nat.mul_le_mul_right _ hfac
      _ = _ := by rw [pow_add,pow_mul 2 2 d]; ring
  have he : (mixedPacketBound c t:ℝ) ≤ (2:ℝ)^(2*w+2*d)*(3:ℝ)^a := by exact_mod_cast hpow
  have rt : (3:ℝ)^a = (2:ℝ)^(Real.logb 2 3*(a:ℝ)) := by
    rw [Real.rpow_mul (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),Real.rpow_natCast]
  rw [rt,← Real.rpow_natCast (2:ℝ) (2*w+2*d),← Real.rpow_add (by norm_num : (0:ℝ)<2)] at he
  apply he.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have ha' : 4*(a:ℝ) ≤ ((c:ℝ)+t+1)^2 := by exact_mod_cast ha
  have hd' : 4*(d:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast hd
  dsimp only [w]
  push_cast
  nlinarith only [ha',hd',mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) a)]

theorem mixed_packet_deletion_over (P : (b : ℕ) → Subgroup (Perm (Fin b)) → Prop)
    (hexterior : ∀ b J, P b J → BinaryTripleExterior J) :
    ∀ᶠ n : ℕ in atTop, ∀ b c t : ℕ, b+(3*c+4*t) = n → 0 < 3*c+4*t →
      subgroupFamilyRatio (b+(3*c+4*t)) (HasMixedPacketOver b c t (P b)) ≤
        4 * (2:ℝ)^(-((3*c+4*t:ℕ):ℝ)*n/320) * subgroupFamilyRatio b (P b) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_mixed_packet_log_square 8192)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro b c t hdeg hwidth
  let w := 3*c+4*t
  let k := w/2
  let l := Nat.log 2 (n+1)+1
  have hl : 1 ≤ l := Nat.succ_pos _
  have hlog : 8192*l^2 ≤ n+1 := hN (n+1) (by omega)
  have hloglin : 640*(l+3) ≤ n := by
    have hs := Nat.mul_le_mul_right l hl
    nlinarith only [hlog, hs, hl]
  have hw : 3 ≤ w := by dsimp [w] at *; by_cases hc : c = 0 <;> omega
  have hk1 : w ≤ 2*k+1 := by dsimp [k]; omega
  have hk2 : w ≤ 3*k := by dsimp [k]; omega
  have hkw : k+1 ≤ w := by dsimp [k]; omega
  have hpoint := benchmark_pointing_le_with_half_square b w k (by dsimp [k]; omega)
  have hbase : 2*(n+1) ≤ 2^(l+1) := by
    rw [pow_succ]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left 2
      (Nat.lt_pow_succ_log_self (by decide : (1:ℕ)<2) (n+1)).le
  have hpoly : (2*(((b+w:ℕ):ℝ)+1))^(w+2) ≤ (2:ℝ)^(((l:ℝ)+1)*(w+2)) := by
    have he := Nat.pow_le_pow_left hbase (w+2)
    rw [← pow_mul] at he
    have he' : ((2*(n+1):ℕ):ℝ)^(w+2) ≤ (2:ℝ)^((l+1)*(w+2)) := by exact_mod_cast he
    rw [← Real.rpow_natCast (2:ℝ) ((l+1)*(w+2))] at he'
    push_cast at he'
    change b+w = n at hdeg
    simpa only [hdeg] using he'
  let q : ℝ := (2/5:ℝ)*((c:ℝ)+t+1)^2+(t:ℝ)^2/2+2*(w:ℝ)
  have hq : (mixedPacketBound c t:ℝ) ≤ (2:ℝ)^q := by simpa [q,w] using mixedPacketBound_le_exponent c t
  have hq' : q ≤ 9*(w:ℝ)^2/160+3*w := by
    have he : (w:ℝ) = 3*c+4*t := by dsimp [w]; push_cast; rfl
    have hct : (c:ℝ)+t ≤ w := by
      rw [he]
      linarith [Nat.cast_nonneg (α := ℝ) c, Nat.cast_nonneg (α := ℝ) t]
    have hwr : (3:ℝ) ≤ w := by exact_mod_cast hw
    have hquad : (2/5:ℝ)*((c:ℝ)+t)^2+(t:ℝ)^2/2 ≤ 9*(w:ℝ)^2/160 := by
      rw [he]
      nlinarith only [sq_nonneg (c:ℝ), mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (Nat.cast_nonneg (α := ℝ) t)]
    dsimp only [q]
    nlinarith only [hquad,hct,hwr]
  have margin : ((k:ℝ)+1)/4+((l:ℝ)+1)*(w+2)-((k:ℝ)/4)*b-(k:ℝ)^2/4+q ≤
      -(w:ℝ)*n/320 := by
    have hw' : (3:ℝ) ≤ w := by exact_mod_cast hw
    have hk1' : (w:ℝ) ≤ 2*k+1 := by exact_mod_cast hk1
    have hk2' : (w:ℝ) ≤ 3*k := by exact_mod_cast hk2
    have hkw' : (k:ℝ)+1 ≤ w := by exact_mod_cast hkw
    have hdeg' : (b:ℝ)+w = n := by exact_mod_cast (show b+w=n from hdeg)
    have hlog' : (640:ℝ)*((l:ℝ)+3) ≤ n := by exact_mod_cast hloglin
    have hpoly' : ((l:ℝ)+1)*(w+2) ≤ 2*((l:ℝ)+1)*w := by
      nlinarith only [mul_le_mul_of_nonneg_left (show (w:ℝ)+2 ≤ 2*w by linarith)
        (show 0 ≤ (l:ℝ)+1 by positivity)]
    have hlin : ((w:ℝ)*b)/12 ≤ (k:ℝ)*b/4 := by
      nlinarith only [mul_le_mul_of_nonneg_right hk2' (Nat.cast_nonneg (α := ℝ) b)]
    have hquad : (w:ℝ)^2/16-(w:ℝ)/8 ≤ (k:ℝ)^2/4 := by
      have hs := pow_le_pow_left₀ (show 0 ≤ (w:ℝ)-1 by linarith)
        (show (w:ℝ)-1 ≤ 2*k by linarith) 2
      nlinarith only [hs]
    have hcharge : (2*(l:ℝ)+6)*(w:ℝ) ≤ (w:ℝ)*n/320 := by
      nlinarith only [mul_le_mul_of_nonneg_right hlog' (Nat.cast_nonneg (α := ℝ) w)]
    nlinarith only [hq',hkw',hpoly',hlin,hquad,hcharge,Nat.cast_nonneg (α := ℝ) w,
      congrArg (fun r : ℝ => (w:ℝ)*r) hdeg',
      mul_nonneg (Nat.cast_nonneg (α := ℝ) w) (Nat.cast_nonneg (α := ℝ) b)]
  have hcoeff : ((b+w).descFactorial w:ℝ)*subgroupCountBenchmark b/subgroupCountBenchmark (b+w)*
      (mixedPacketBound c t:ℝ) ≤ 4 * (2:ℝ)^(-(w:ℝ)*n/320) := by
    apply (mul_le_mul hpoint hq (Nat.cast_nonneg _) (by positivity)).trans
    calc
      _ ≤ (4*(2:ℝ)^(((k:ℝ)+1)/4)) * (2:ℝ)^(((l:ℝ)+1)*(w+2)) *
          (2:ℝ)^(-((k:ℝ)/4)*b-(k:ℝ)^2/4) * (2:ℝ)^q := by gcongr
      _ = 4 * (2:ℝ)^(((k:ℝ)+1)/4+((l:ℝ)+1)*(w+2)-((k:ℝ)/4)*b-(k:ℝ)^2/4+q) := by
        rw [mul_assoc (4:ℝ),← Real.rpow_add (by norm_num : (0:ℝ)<2),
          mul_assoc (4:ℝ),← Real.rpow_add (by norm_num : (0:ℝ)<2),
          mul_assoc (4:ℝ),← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) margin) (by norm_num)
  have hraw := card_hasMixedPacketOver_le b c t (P b) (hexterior b)
  change subgroupFamilyRatio (b+w) _ ≤ _
  calc
    _ ≤ ((b+w).descFactorial w:ℝ) * (Nat.card {J // P b J}:ℝ) * (mixedPacketBound c t:ℝ) /
        subgroupCountBenchmark (b+w) := by
      rw [subgroupFamilyRatio]
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      exact_mod_cast hraw
    _ = (((b+w).descFactorial w:ℝ)*subgroupCountBenchmark b/subgroupCountBenchmark (b+w)*
        (mixedPacketBound c t:ℝ))*subgroupFamilyRatio b (P b) := by
      rw [subgroupFamilyRatio]
      field_simp [(subgroupCountBenchmark_pos b).ne', (subgroupCountBenchmark_pos (b+w)).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (familyRatio_nonneg ..)

def MixedPacketAtOver (P : (b : ℕ) → Subgroup (Perm (Fin b)) → Prop)
    (n c t : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (b : ℕ) (e : b+(3*c+4*t) = n), 0 < 3*c+4*t ∧ (e ▸ HasMixedPacketOver b c t (P b)) H

def HasMixedPacketOrbitsOver (P : (b : ℕ) → Subgroup (Perm (Fin b)) → Prop)
    {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop := ∃ c t, MixedPacketAtOver P n c t H

private theorem card_mixedPacketAtOver_le (P : (b : ℕ) → Subgroup (Perm (Fin b)) → Prop)
    (b c t n : ℕ) (e : b+(3*c+4*t)=n) :
    Nat.card {H // MixedPacketAtOver P n c t H} ≤ Nat.card {H // HasMixedPacketOver b c t (P b) H} := by
  subst n
  let f (H : {H // MixedPacketAtOver P (b+(3*c+4*t)) c t H}) : {H // HasMixedPacketOver b c t (P b) H} := ⟨H.val,by
    obtain ⟨b',e,_,h'⟩ := H.property
    obtain rfl : b' = b := by omega
    exact h'⟩
  exact Nat.card_le_card_of_injective f (fun _ _ he => Subtype.ext (congrArg (fun z : {H // HasMixedPacketOver b c t (P b) H} => z.val) he))

private theorem mixed_packet_ratio_le_of_width_bound (P : (b : ℕ) → Subgroup (Perm (Fin b)) → Prop)
    (n : ℕ) (B : ℝ) (hh : ∀ c t : Fin n,
      subgroupFamilyRatio n (MixedPacketAtOver P n c.val t.val) ≤ B) :
    subgroupFamilyRatio n (HasMixedPacketOrbitsOver P) ≤ (n:ℝ)*(n:ℝ)*B := by
  classical
  let X := {H : Subgroup (Perm (Fin n)) // (HasMixedPacketOrbitsOver P) H}
  let A (p : Fin n × Fin n) := {H : Subgroup (Perm (Fin n)) // MixedPacketAtOver P n p.1.val p.2.val H}
  have mark (H : X) : ∃ p : Fin n × Fin n, MixedPacketAtOver P n p.1.val p.2.val H.val := by
    obtain ⟨c,t,b,e,hpos,hH⟩ := H.property
    exact ⟨(⟨c,by omega⟩,⟨t,by omega⟩),b,e,hpos,hH⟩
  let enc (H : X) : Σ p, A p := ⟨(mark H).choose,H.val,(mark H).choose_spec⟩
  have hi : Function.Injective enc := fun _ _ h => Subtype.ext (congrArg (fun z : Σ p, A p => z.2.val) h)
  have hc : (Nat.card X:ℝ) ≤ ∑ p : Fin n × Fin n, (Nat.card (A p):ℝ) := by
    have h := Nat.card_le_card_of_injective enc hi
    rw [Nat.card_sigma] at h
    exact_mod_cast h
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hc (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  apply (Finset.sum_le_sum (fun p _ => hh p.1 p.2)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]

theorem mixed_packet_recurrence_over (P : (b : ℕ) → Subgroup (Perm (Fin b)) → Prop)
    (hexterior : ∀ b J, P b J → BinaryTripleExterior J) :
    ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (HasMixedPacketOrbitsOver P) ≤
      4 * (2:ℝ)^(-(n:ℝ)/320) / n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (P m) := by
  classical
  filter_upwards [mixed_packet_deletion_over P hexterior,eventually_ge_atTop 1,
    eventually_shifted_pow_le_mul_two_rpow 0 3 (by norm_num : (0:ℝ)<1/320)] with n hrow hn hdec
  replace hdec : ((n+0:ℕ):ℝ)^3*(2:ℝ)^(-(1/320:ℝ)*n) ≤ ((0+1:ℕ):ℝ)^3*(2:ℝ)^(-((1/320:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdec (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/320:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/320:ℝ)*n/2+-(1/320)*n = -((1/320)/2)*n by ring] at h
  let A (p : Fin n × Fin n) := {H : Subgroup (Perm (Fin n)) // MixedPacketAtOver P n p.1.val p.2.val H}
  let S := ∑ m ∈ Finset.range n, subgroupFamilyRatio m (P m)
  let C := 4 * (2:ℝ)^(-(n:ℝ)/320) / (n:ℝ)^3
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsum : 0 ≤ S := Finset.sum_nonneg (fun _ _ => familyRatio_nonneg ..)
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hdec' : (2:ℝ)^(-(n:ℝ)/320) ≤ 1/(n:ℝ)^3 := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm, show -(n:ℝ)/320 = -(1/320:ℝ)*n by ring]
    apply (by simpa using hdec : _ ≤ (2:ℝ)^(-((1/320:ℝ)/2)*n)).trans
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have each (p : Fin n × Fin n) : (Nat.card (A p):ℝ)/subgroupCountBenchmark n ≤ C*S := by
    by_cases h : Nonempty (A p)
    · obtain ⟨b,e,hpos,_⟩ := h.some.property
      let w := 3*p.1.val+4*p.2.val
      have raw := hrow b p.1.val p.2.val e hpos
      have hs : (Nat.card (A p):ℝ) ≤ Nat.card {H // HasMixedPacketOver b p.1.val p.2.val (P b) H} := by
        exact_mod_cast card_mixedPacketAtOver_le P b p.1.val p.2.val n e
      have ht := div_le_div_of_nonneg_right hs (subgroupCountBenchmark_pos n).le
      change (Nat.card {H // HasMixedPacketOver b p.1.val p.2.val (P b) H}:ℝ) /
        subgroupCountBenchmark (b+w) ≤ _ at raw
      rw [congrArg subgroupCountBenchmark (show b+w=n from e)] at raw
      apply ht.trans (raw.trans ?_)
      have hsmall : b < n := by omega
      have hwb : 2 ≤ w := by dsimp [w]; by_cases hp : p.1.val=0 <;> omega
      have hw' : (2:ℝ) ≤ w := by exact_mod_cast hwb
      have hrate : (2:ℝ)^(-(w:ℝ)*n/320) ≤ (2:ℝ)^(-(n:ℝ)/320)/(n:ℝ)^3 := by
        calc
          _ ≤ (2:ℝ)^(-(n:ℝ)/320 + -(n:ℝ)/320) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by nlinarith only [mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg (α := ℝ) n)])
          _ ≤ _ := by
            rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
            exact (mul_le_mul_of_nonneg_left hdec' (by positivity)).trans_eq (by rw [mul_one_div])
      apply mul_le_mul _ (Finset.single_le_sum (fun m _ => familyRatio_nonneg m (P m)) (Finset.mem_range.mpr hsmall))
        (familyRatio_nonneg b (P b)) hC
      simpa only [C,mul_div_assoc] using mul_le_mul_of_nonneg_left hrate (by norm_num : (0:ℝ)≤4)
    · have : IsEmpty (A p) := not_nonempty_iff.mp h
      rw [Nat.card_of_isEmpty,Nat.cast_zero,zero_div]
      exact mul_nonneg hC hsum
  apply (mixed_packet_ratio_le_of_width_bound P n (C*S) (fun c t => each (c,t))).trans_eq
  dsimp only [C,S]
  field_simp [hn'.ne']

theorem mixed_packet_recurrence :
    ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n HasDirectMixedPacketOrbits ≤
      4 * (2:ℝ)^(-(n:ℝ)/320) / n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  filter_upwards [mixed_packet_recurrence_over (fun _ J => BinaryTripleExterior J) (fun _ _ h => h)] with n hn
  have hcover : subgroupFamilyRatio n HasDirectMixedPacketOrbits ≤
      subgroupFamilyRatio n (HasMixedPacketOrbitsOver (fun _ J => BinaryTripleExterior J)) := by
    apply familyRatio_mono n
    rintro H ⟨b,c,t,e,hwidth,hH⟩
    exact ⟨c,t,b,e,hwidth,hH⟩
  exact hcover.trans (hn.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun m _ => familyRatio_mono m (fun _ _ => trivial)))
    (by positivity)))

end Erdos1162
end M713

section M719
open Equiv Filter
open scoped BigOperators Topology

namespace Erdos1162

theorem InducesLocalAction.trans_support {n v t : ℕ}
    {H : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin v))}
    {T : Subgroup (Perm (Fin t))} {u : Fin v ↪ Fin n} {j : Fin t ↪ Fin v}
    (h : InducesLocalAction H u L) (hj : InducesLocalAction L j T) :
    InducesLocalAction H (j.trans u) T := by
  constructor
  · intro g hg
    obtain ⟨l, hl⟩ := h.1 g hg
    obtain ⟨a, ha⟩ := hj.1 l.val l.property
    exact ⟨a, fun x => (hl (j x)).trans (congrArg u (ha x))⟩
  · intro a
    obtain ⟨l, hl, hla⟩ := hj.2 a
    obtain ⟨g, hg, hgl⟩ := h.2 ⟨l, hl⟩
    exact ⟨g, hg, fun x => (hgl (j x)).trans (congrArg u (hla x))⟩

theorem card_compared_local_action_le_marked {b w v D : ℕ}
    (U : Subgroup (Perm (Fin w))) (L : Subgroup (Perm (Fin v)))
    (u : Fin v ↪ Fin (b + v))
    (P : Subgroup (Perm (Fin (b + v))) → Prop)
    (hmark : ∀ H, InducesLocalAction H u L → P H)
    (hcomp : ∀ J : Subgroup (Perm (Fin b)),
      Nat.card (OrbitQuotientMap J U) ≤ D * Nat.card (OrbitQuotientMap J L)) :
    Nat.card {H : Subgroup (Perm (Fin (b+w))) // ∃ i, InducesLocalAction H i U} ≤
      (b+w).descFactorial w * (D * Nat.card {H // P H}) := by
  classical
  apply (card_subgroups_with_local_action_le_sum b w U).trans
  apply Nat.mul_le_mul_left
  apply (Finset.sum_le_sum (fun J _ => hcomp J)).trans
  rw [← Finset.mul_sum, ← card_inducesLocalAction u L]
  apply Nat.mul_le_mul_left
  let mark : {H // InducesLocalAction H u L} → {H // P H} :=
    fun H => ⟨H.val, hmark H.val H.property⟩
  exact Nat.card_le_card_of_injective mark
    (fun _ _ h => Subtype.ext (congrArg (fun x : {H // P H} => x.val) h))

theorem benchmark_predecessor_div_le_parity (m : ℕ) :
    subgroupCountBenchmark m / subgroupCountBenchmark (m+1) ≤
      64*((m:ℝ)+2)^3*(2:ℝ)^(-((m %2:ℕ):ℝ)/4*m) := by
  let q : ℕ := m %2
  let E : ℝ := (2:ℝ)^(-(q:ℝ)/4*m)
  have hq : q ≤ 1 := by dsimp [q]; omega
  have hb : ((m:ℝ)+1)*subgroupCountBenchmark m / subgroupCountBenchmark (m+1) ≤
      (4*(2:ℝ)^(((q:ℝ)+1)/4))*(2*((m:ℝ)+2))^3*E := by
    simpa [E, Nat.descFactorial_one, add_assoc, neg_mul, neg_div,
      show (1:ℝ)+1 = 2 by norm_num]
      using benchmark_pointing_le_of_half_difference m 1 q (by dsimp [q]; omega)
  have hpow : (2:ℝ)^(((q:ℝ)+1)/4) ≤ 2 := by
    calc
      _ ≤ (2:ℝ)^(1:ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hq' : (q:ℝ) ≤ 1 := by exact_mod_cast hq
        linarith
      _ = 2 := Real.rpow_one _
  calc
    _ ≤ ((m:ℝ)+1)*subgroupCountBenchmark m / subgroupCountBenchmark (m+1) := by
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      apply le_mul_of_one_le_left (subgroupCountBenchmark_pos _).le
      linarith only [Nat.cast_nonneg (α := ℝ) m]
    _ ≤ (4*(2:ℝ)^(((q:ℝ)+1)/4))*(2*((m:ℝ)+2))^3*E := hb
    _ ≤ (4*2)*(2*((m:ℝ)+2))^3*E := by
      gcongr
    _ = _ := by
      change (4*2)*(2*((m:ℝ)+2))^3*E = 64*((m:ℝ)+2)^3*E
      ring

theorem subgroupFamilyRatio_le_marked_predecessor_parity {w D d : ℕ}
    (hw : 0 < w) (U : Subgroup (Perm (Fin w)))
    (L : Subgroup (Perm (Fin (w - 1))))
    (P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop)
    (hmark : ∀ n H, (∃ i, InducesLocalAction H i L) → P n H)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤
        (D * (b + 1) ^ d) * Nat.card (OrbitQuotientMap J L)) :
    ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ i, InducesLocalAction H i U) ≤
        (64*(D : ℝ)) * ((n+1:ℕ):ℝ) ^ (w+d+3) *
          (2:ℝ)^(-(((n-1)%2:ℕ):ℝ)/4*((n-1:ℕ):ℝ)) *
          subgroupFamilyRatio (n - 1) (P (n - 1)) := by
  filter_upwards [eventually_ge_atTop w] with n hn
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, n = b+w := ⟨n-w, by omega⟩
  let m := b + (w-1)
  have hm : m+1 = b+w := by dsimp [m]; omega
  have hm' : b+w-1 = m := by omega
  have hu : Fin (w-1) ↪ Fin m := Fin.castLEEmb (Nat.le_add_left _ _)
  have hc := card_compared_local_action_le_marked U L hu (P m)
    (fun H h => hmark m H ⟨hu,h⟩) (hcomp b)
  have hbench : subgroupCountBenchmark m / subgroupCountBenchmark (b+w) ≤
      64*(((b+w+1:ℕ):ℝ)^3)*(2:ℝ)^(-((m %2:ℕ):ℝ)/4*m) := by
    have hcast : (m:ℝ)+2 = ((b+w+1:ℕ):ℝ) := by
      rw [← hm]
      push_cast
      ring
    simpa only [hm,hcast] using benchmark_predecessor_div_le_parity m
  have hcost : (b+w).descFactorial w * (D * (b+1)^d) ≤ D * (b+w)^(w+d) := by
    calc
      _ ≤ (b+w)^w * (D * (b+w)^d) :=
        Nat.mul_le_mul (Nat.descFactorial_le_pow _ _)
          (Nat.mul_le_mul_left D (Nat.pow_le_pow_left (by omega : b+1 ≤ b+w) d))
      _ = _ := by rw [pow_add]; ring
  have hpow : ((b+w:ℕ):ℝ)^(w+d) ≤ ((b+w+1:ℕ):ℝ)^(w+d) := by
    exact_mod_cast Nat.pow_le_pow_left (by omega : b+w ≤ b+w+1) (w+d)
  have hratio : 0 ≤ subgroupFamilyRatio m (P m) := familyRatio_nonneg ..
  rw [hm']
  calc
    _ ≤ ((D : ℝ) * ((b+w:ℕ):ℝ)^(w+d) *
          Nat.card {H : Subgroup (Perm (Fin m)) // P m H}) / subgroupCountBenchmark (b+w) := by
      rw [subgroupFamilyRatio]
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      exact_mod_cast hc.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hcost)
    _ = ((D : ℝ) * ((b+w:ℕ):ℝ)^(w+d)) *
          (subgroupCountBenchmark m / subgroupCountBenchmark (b+w)) * subgroupFamilyRatio m (P m) := by
      rw [subgroupFamilyRatio]
      field_simp [(subgroupCountBenchmark_pos m).ne', (subgroupCountBenchmark_pos (b+w)).ne']
    _ ≤ ((D : ℝ) * ((b+w+1:ℕ):ℝ)^(w+d)) *
          (64*(((b+w+1:ℕ):ℝ)^3)*(2:ℝ)^(-((m %2:ℕ):ℝ)/4*m)) * subgroupFamilyRatio m (P m) := by
      apply mul_le_mul_of_nonneg_right _ hratio
      apply mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hbench
      · exact div_nonneg (subgroupCountBenchmark_pos _).le (subgroupCountBenchmark_pos _).le
      · positivity
    _ = _ := by rw [pow_add]; ring

theorem subgroupFamilyRatio_le_marked_predecessor {w D d : ℕ}
    (hw : 0 < w) (U : Subgroup (Perm (Fin w)))
    (L : Subgroup (Perm (Fin (w - 1))))
    (P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop)
    (hmark : ∀ n H, (∃ i, InducesLocalAction H i L) → P n H)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤
        (D * (b + 1) ^ d) * Nat.card (OrbitQuotientMap J L)) :
    ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ i, InducesLocalAction H i U) ≤
        (64*(D : ℝ)) * ((n+1:ℕ):ℝ) ^ (w+d+3) *
          subgroupFamilyRatio (n - 1) (P (n - 1)) := by
  filter_upwards [subgroupFamilyRatio_le_marked_predecessor_parity hw U L P hmark hcomp]
    with n hn
  have hexp : (2:ℝ)^(-(((n-1)%2:ℕ):ℝ)/4*((n-1:ℕ):ℝ)) ≤ 1 := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by
        linarith [Nat.cast_nonneg (α := ℝ) ((n-1)%2)]) (Nat.cast_nonneg _))
  refine hn.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hexp)
    (familyRatio_nonneg ..)

theorem subgroupFamilyRatio_forward_of_predecessor
    (P Q : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop)
    (p : ℕ) (D C c : ℝ) (hD : 0 ≤ D) (hC : 0 ≤ C) (hc : 0 < c)
    (hcmp : ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (Q n) ≤
        D*((n+1:ℕ):ℝ)^p*subgroupFamilyRatio (n-1) (P (n-1)))
    (hrow : ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P n) ≤
        C*(2:ℝ)^(-c*(n:ℝ))/n * ∑ m ∈ Finset.range n, (fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))) : ℝ) / subgroupCountBenchmark n) m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (Q n) ≤
        K*(2:ℝ)^(-(c/2)*(n:ℝ))/n * ∑ m ∈ Finset.range n, (fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))) : ℝ) / subgroupCountBenchmark n) m := by
  let Z := D*C*(2:ℝ)^c
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  refine ⟨2*Z*(2:ℝ)^p, by positivity, ?_⟩
  have hshift : Tendsto (fun n : ℕ => n-1) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun a => ⟨a+1, fun n hn => by omega⟩)
  filter_upwards [hcmp,hshift.eventually hrow,eventually_shifted_pow_le_mul_two_rpow 1 p hc,
    eventually_ge_atTop 2] with n hcmp hprev hpoly hn
  replace hpoly : ((n+1:ℕ):ℝ)^p*(2:ℝ)^(-c*n) ≤ ((1+1:ℕ):ℝ)^p*(2:ℝ)^(-(c/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-c*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),show c*n/2+-c*n = -(c/2)*n by ring] at h
  let S (i : ℕ) := ∑ m ∈ Finset.range i, (fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))) : ℝ) / subgroupCountBenchmark n) m
  have htot (m : ℕ) : 0 ≤ (fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))) : ℝ) / subgroupCountBenchmark n) m :=
    div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le
  have hS (i : ℕ) : 0 ≤ S i := Finset.sum_nonneg (fun m _ => htot m)
  have hSle : S (n-1) ≤ S n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le ..)) (fun m _ _ => htot m)
  let t := (n:ℝ)
  let u := ((n-1:ℕ):ℝ)
  have ht : 0 < t := by dsimp [t]; exact_mod_cast (show 0 < n by omega)
  have hu : 0 < u := by dsimp [u]; exact_mod_cast (show 0 < n-1 by omega)
  have ht₂ : t ≤ 2*u := by dsimp [t,u]; exact_mod_cast (show n ≤ 2*(n-1) by omega)
  have hInv : 1/u ≤ 2/t := by
    apply (div_le_div_iff₀ hu ht).mpr
    simpa using ht₂
  have hshiftPow : (2:ℝ)^(-c*u) = (2:ℝ)^c * (2:ℝ)^(-c*t) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    dsimp [u,t]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  change subgroupFamilyRatio (n-1) (P (n-1)) ≤ C*(2:ℝ)^(-c*u)/u * S (n-1) at hprev
  rw [hshiftPow] at hprev
  calc
    _ ≤ D*((n+1:ℕ):ℝ)^p*subgroupFamilyRatio (n-1) (P (n-1)) := hcmp
    _ ≤ D*((n+1:ℕ):ℝ)^p*(C*((2:ℝ)^c*(2:ℝ)^(-c*t))/u*S (n-1)) :=
      mul_le_mul_of_nonneg_left hprev (by positivity)
    _ = Z*(((n+1:ℕ):ℝ)^p*(2:ℝ)^(-c*t))*(1/u)*S (n-1) := by
      dsimp [Z]
      ring
    _ ≤ Z*((2:ℝ)^p*(2:ℝ)^(-(c/2)*t))*(2/t)*S n := by
      apply mul_le_mul _ hSle (hS (n-1)) (by positivity)
      apply mul_le_mul (mul_le_mul_of_nonneg_left _ hZ) hInv (by positivity) (by positivity)
      simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using hpoly
    _ = _ := by dsimp [S,t]; ring

end Erdos1162
end M719

section M732
open Equiv

namespace Erdos1162

theorem exists_regularCyclicFourPacket_complete_charts {X : Type*} [Finite X]
    (H : Subgroup (Perm X)) :
    ∃ u : Fin (Nat.card (regularCyclicFourSupports H)) × MulZMod4 ↪ X,
      (∀ S, S ∈ regularCyclicFourSupports H ↔ ∃ i, Set.range (fun z => u (i,z)) = S) ∧
      (∀ g ∈ H, ∀ i, ∃ t : MulZMod4, ∀ z, g (u (i,z)) = u (i,t*z)) ∧
      (∀ i t, ∃ g ∈ H, ∀ z, g (u (i,z)) = u (i,t*z)) := by
  let S := regularCyclicFourSupports H
  obtain ⟨u,hu,hact,hfull⟩ := exists_regularCyclicFourPacket_charts H S Set.Subset.rfl
    (a := Nat.card S) le_rfl
  let indexedSupport (i : Fin (Nat.card S)) : S := ⟨Set.range (fun z => u (i,z)),hu i⟩
  have hInjective : Function.Injective indexedSupport := by
    intro i j hij
    have he : Set.range (fun z => u (i,z)) = Set.range (fun z => u (j,z)) :=
      congrArg Subtype.val hij
    have hx : u (i,1) ∈ Set.range (fun z => u (j,z)) := by
      rw [← he]
      exact ⟨1,rfl⟩
    obtain ⟨z,hz⟩ := hx
    exact congrArg Prod.fst (u.injective hz.symm)
  have hSurjective : Function.Surjective indexedSupport :=
    ((Nat.bijective_iff_injective_and_card indexedSupport).2
      ⟨hInjective,Nat.card_fin _⟩).2
  refine ⟨u,fun B => ⟨?_,?_⟩,hact,hfull⟩
  · intro hB
    obtain ⟨i,hi⟩ := hSurjective ⟨B,hB⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact hu i

theorem range_eq_sUnion_regularCyclicFourSupports {X : Type*}
    {H : Subgroup (Perm X)} {a : ℕ} (u : Fin a × MulZMod4 ↪ X)
    (hu : ∀ S, S ∈ regularCyclicFourSupports H ↔ ∃ i, Set.range (fun z => u (i,z)) = S) :
    Set.range u = ⋃₀ regularCyclicFourSupports H := by
  ext x
  constructor
  · rintro ⟨⟨i,z⟩,rfl⟩
    exact ⟨_,(hu _).mpr ⟨i,rfl⟩,⟨z,rfl⟩⟩
  · rintro ⟨S,hS,hx⟩
    obtain ⟨i,rfl⟩ := (hu S).mp hS
    obtain ⟨z,rfl⟩ := hx
    exact ⟨(i,z),rfl⟩

theorem regularCyclicFourSupports_degree_le {n : ℕ} (H : Subgroup (Perm (Fin n))) :
    4*Nat.card (regularCyclicFourSupports H) ≤ n := by
  obtain ⟨u,_,_,_⟩ := exists_regularCyclicFourPacket_complete_charts H
  simpa only [Nat.card_prod,Nat.card_fin,natCard_mulZMod4,Nat.mul_comm] using
    Nat.card_le_card_of_injective u u.injective

theorem regularCyclicFourSupports_even_degree {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (hn : Even n) :
    n = 2*(n/2 - 2*Nat.card (regularCyclicFourSupports H)) +
      4*Nat.card (regularCyclicFourSupports H) := by
  have hle := regularCyclicFourSupports_degree_le H
  obtain ⟨k,hk⟩ := hn
  omega

end Erdos1162
end M732

section M745
open Equiv
open scoped BigOperators

namespace Erdos1162

private theorem cyclic_four_packet_price_le (b a : ℕ)
    (ha : 64*(Nat.log 2 (b+4*a)+1) ≤ a) :
    (((b+4*a).descFactorial (4*a) : ℝ) *
        subgroupCountBenchmark b / subgroupCountBenchmark (b+4*a)) *
        (16*((a:ℝ)+1)^2*(2:ℝ)^((a:ℝ)^2/2+(a:ℝ)*b/2)) ≤
      64*(2:ℝ)^(-(a:ℝ)^2/4) := by
  let n := b+4*a
  let l := Nat.log 2 n+2
  let z := 2*((n:ℝ)+1)
  have ha' : 64*(Nat.log 2 n+1) ≤ a := ha
  have ha64 : (64:ℝ) ≤ a := by
    exact_mod_cast (show 64 ≤ a by omega)
  have hl : (32:ℝ)*l ≤ a := by
    exact_mod_cast (show 32*l ≤ a by dsimp [l]; omega)
  have hb : (n+1:ℕ) ≤ 2^(Nat.log 2 n+1) :=
    Nat.succ_le_iff.mpr (Nat.lt_pow_succ_log_self (by decide) n)
  have hzN : 2*(n+1) ≤ 2^l := by
    dsimp [l]
    rw [show Nat.log 2 n+2 = (Nat.log 2 n+1)+1 by omega,pow_succ,mul_comm]
    exact Nat.mul_le_mul_right 2 hb
  have hz : z ≤ (2:ℝ)^l := by dsimp [z]; exact_mod_cast hzN
  have haz : (a:ℝ)+1 ≤ z := by
    dsimp [z,n]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) b]
  have hpower : ((a:ℝ)+1)^2*z^(4*a+2) ≤ (2:ℝ)^((l:ℝ)*((4:ℝ)*a+4)) := calc
    _ ≤ z^2*z^(4*a+2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) haz _) (by positivity)
    _ = z^(4*a+4) := by rw [← pow_add,show 2+(4*a+2) = 4*a+4 by omega]
    _ ≤ ((2:ℝ)^l)^(4*a+4) := pow_le_pow_left₀ (by positivity) hz _
    _ = _ := by rw [← pow_mul,← Real.rpow_natCast]; congr 1; push_cast; ring
  have hExp : (l:ℝ)*((4:ℝ)*a+4)-(a:ℝ)^2/2+(a:ℝ)/2+1/4 ≤ -(a:ℝ)^2/4 := by
    have h := mul_le_mul_of_nonneg_right hl (show 0≤(a:ℝ)+1 by positivity)
    nlinarith only [h,ha64,sq_nonneg ((a:ℝ)-64)]
  have hpoint := benchmark_pointing_le_with_half_square b (4*a) (2*a) (by omega)
  have hpoint' : (((b+4*a).descFactorial (4*a) : ℝ) *
      subgroupCountBenchmark b / subgroupCountBenchmark (b+4*a)) ≤
        4*z^(4*a+2)*(2:ℝ)^(-(a:ℝ)*b/2-(a:ℝ)^2+(a:ℝ)/2+1/4) := by
    apply hpoint.trans_eq
    let u : ℝ := (((2*a:ℕ):ℝ)+1)/4
    let v : ℝ := -(((2*a:ℕ):ℝ)/4)*(b:ℝ)-(((2*a:ℕ):ℝ)^2)/4
    have he : u+v = -(a:ℝ)*b/2-(a:ℝ)^2+(a:ℝ)/2+1/4 := by
      dsimp [u,v]
      push_cast
      ring
    change 4*(2:ℝ)^u*z^(4*a+2)*(2:ℝ)^v = _
    rw [← he,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    ring
  apply (mul_le_mul_of_nonneg_right hpoint' (by positivity)).trans
  calc
    _ = 64*(((a:ℝ)+1)^2*z^(4*a+2))*(2:ℝ)^(-(a:ℝ)^2/2+(a:ℝ)/2+1/4) := by
      have he : (2:ℝ)^(-(a:ℝ)*b/2-(a:ℝ)^2+(a:ℝ)/2+1/4) *
          (2:ℝ)^((a:ℝ)^2/2+(a:ℝ)*b/2) =
          (2:ℝ)^(-(a:ℝ)^2/2+(a:ℝ)/2+1/4) := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 1
        ring
      rw [← he]
      ring
    _ ≤ 64*(2:ℝ)^((l:ℝ)*((4:ℝ)*a+4))*(2:ℝ)^(-(a:ℝ)^2/2+(a:ℝ)/2+1/4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower (by norm_num)) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) _) (by norm_num)
      linarith only [hExp]

theorem cyclic_four_packet_ratio_le (b a : ℕ) (ha : 64*(Nat.log 2 (b+4*a)+1) ≤ a) :
    subgroupFamilyRatio (b+4*a) (HasCyclicFourPacket b a) ≤
      64*(2:ℝ)^(-(a:ℝ)^2/4)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b := by
  let n := b+4*a
  let D : ℝ := (n.descFactorial (4*a):ℝ)
  let S : ℝ := Nat.card (Subgroup (Perm (Fin b)))
  let A : ℝ := Nat.card (Subgroup (MulZMod4Pow a))
  let C : ℝ := (2:ℝ)^((b/2:ℕ)*a)
  let F : ℝ := 16*((a:ℝ)+1)^2*(2:ℝ)^((a:ℝ)^2/2+(a:ℝ)*b/2)
  have hcount : (Nat.card {H // HasCyclicFourPacket b a H}:ℝ) ≤ D*(S*A*C) := by
    dsimp [D,S,A,C,n]
    have h := card_cyclic_four_packet_le b a
    rw [← pow_mul] at h
    exact_mod_cast h
  have hA : A ≤ 16*((a:ℝ)+1)^2*(2:ℝ)^((a:ℝ)^2/2) :=
    card_subgroups_cyclicFourPower_le a
  have hC : C ≤ (2:ℝ)^((a:ℝ)*b/2) := by
    change (2:ℝ)^(((b/2:ℕ)*a):ℕ) ≤ _
    rw [← Real.rpow_natCast,Nat.cast_mul]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    have hf : ((b/2:ℕ):ℝ) ≤ (b:ℝ)/2 := Nat.cast_div_le
    nlinarith only [mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α := ℝ) a)]
  have hF : A*C ≤ F := by
    apply (mul_le_mul hA hC (by dsimp [C]; positivity)
      (by positivity : 0 ≤ 16*((a:ℝ)+1)^2*(2:ℝ)^((a:ℝ)^2/2))).trans_eq
    dsimp [F]
    rw [mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  have hBpos := subgroupCountBenchmark_pos n
  have hpos := subgroupCountBenchmark_pos b
  rw [subgroupFamilyRatio]
  calc
    _ ≤ D*(S*(A*C))/subgroupCountBenchmark n :=
      div_le_div_of_nonneg_right (hcount.trans_eq (by rw [mul_assoc S A C])) hBpos.le
    _ ≤ D*(S*F)/subgroupCountBenchmark n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hF (by dsimp [S]; positivity)) (by dsimp [D]; positivity)) hBpos.le
    _ = (D*subgroupCountBenchmark b/subgroupCountBenchmark n*F)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b := by
      have hT : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b = S/subgroupCountBenchmark b := by simp [subgroupFamilyRatio,S]
      rw [hT]
      field_simp [hpos.ne',hBpos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (cyclic_four_packet_price_le b a ha) (familyRatio_nonneg b _)

theorem cyclic_four_packet_ratio_polynomial (k b a : ℕ)
    (ha : 64*(Nat.log 2 (b+4*a)+1) ≤ a) (hn : 2^k ≤ b+4*a) :
    subgroupFamilyRatio (b+4*a) (HasCyclicFourPacket b a) ≤
      64/((b+4*a+1:ℕ):ℝ)^k*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b := by
  let n := b+4*a
  let l := Nat.log 2 n+1
  have hka : k ≤ a := (Nat.le_log_of_pow_le (by decide) hn).trans (by omega)
  have hla : (64:ℝ)*l ≤ a := by exact_mod_cast ha
  have hkr : (k:ℝ) ≤ a := by exact_mod_cast hka
  have hlp : ((n+1:ℕ):ℝ) ≤ (2:ℝ)^l := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.lt_pow_succ_log_self (by decide) n))
  have hpow : (((n+1:ℕ):ℝ)^k) ≤ (2:ℝ)^((a:ℝ)^2/4) := calc
    _ ≤ ((2:ℝ)^l)^k := pow_le_pow_left₀ (by positivity) hlp k
    _ = (2:ℝ)^((l:ℝ)*k) := by rw [← pow_mul,← Real.rpow_natCast,Nat.cast_mul]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h := mul_le_mul hkr (show (l:ℝ) ≤ (a:ℝ)/4 by linarith only [hla,Nat.cast_nonneg (α := ℝ) l])
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      nlinarith only [h]
  have hdecay : (2:ℝ)^(-(a:ℝ)^2/4) ≤ 1/(((n+1:ℕ):ℝ)^k) := by
    rw [show -(a:ℝ)^2/4 = -((a:ℝ)^2/4) by ring,Real.rpow_neg (by norm_num),one_div]
    exact inv_anti₀ (by positivity) hpow
  exact (cyclic_four_packet_ratio_le b a ha).trans
    (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hdecay (by norm_num)).trans_eq (by dsimp [n]; ring))
      (familyRatio_nonneg b _))

end Erdos1162
end M745

section M827
open Equiv

namespace Erdos1162

def tripleSignScalar (v : Multiplicative (Fin 1 → ZMod 2)) : ZMod 3 :=
  if v = 1 then 1 else -1

theorem tripleSignScalar_eq_one_or_neg_one (v : Multiplicative (Fin 1 → ZMod 2)) :
    tripleSignScalar v = 1 ∨ tripleSignScalar v = -1 := by
  by_cases h : v = 1 <;> simp [tripleSignScalar, h]

private theorem signBit_eq_one (u : ℤˣ) : signBit u = 1 ↔ u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

theorem tripleSignScalar_signBit (u : ℤˣ) :
    tripleSignScalar (signBit u) = (quartetTernaryScalar u).val := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

theorem tripleSignScalar_injective : Function.Injective tripleSignScalar := by
  intro v w h
  obtain ⟨g, rfl⟩ := symmetricBlockSign_surjective 3 v
  obtain ⟨k, rfl⟩ := symmetricBlockSign_surjective 3 w
  change tripleSignScalar (signBit (Perm.sign g.val)) =
    tripleSignScalar (signBit (Perm.sign k.val)) at h
  change signBit (Perm.sign g.val) = signBit (Perm.sign k.val)
  rcases Int.units_eq_one_or (Perm.sign g.val) with hg | hg <;>
    rcases Int.units_eq_one_or (Perm.sign k.val) with hk | hk <;> rw [hg, hk] at h ⊢
  · exact False.elim ((by decide : tripleSignScalar (signBit 1) ≠ tripleSignScalar (signBit (-1))) h)
  · exact False.elim ((by decide : tripleSignScalar (signBit (-1)) ≠ tripleSignScalar (signBit 1)) h)

private theorem tripleKernel_eq_signKernel :
    (symmetricBlockSign 3).ker = (Perm.sign.comp (symmetricBlock 3).subtype).ker := by
  ext g
  exact signBit_eq_one (Perm.sign g.val)

private theorem three_dvd_card_symmetricBlock_three : 3 ∣ Nat.card (symmetricBlock 3) := by
  rw [Subgroup.card_top, Nat.card_perm, Nat.card_fin]
  decide

private noncomputable def localTripleKernel :
    (symmetricBlockSign 3).ker ≃* Multiplicative (ZMod 3) :=
  (MulEquiv.subgroupCongr tripleKernel_eq_signKernel).trans
    (quartetTernaryKernelEquiv (symmetricBlock 3) three_dvd_card_symmetricBlock_three)

private theorem localTripleKernel_conj (g : symmetricBlock 3)
    (k : (symmetricBlockSign 3).ker) :
    (localTripleKernel (MulAut.conjNormal g k)).toAdd =
      tripleSignScalar (symmetricBlockSign 3 g) * (localTripleKernel k).toAdd := by
  let e := MulEquiv.subgroupCongr tripleKernel_eq_signKernel
  have he : e (MulAut.conjNormal g k) = MulAut.conjNormal g (e k) := Subtype.ext rfl
  simp only [localTripleKernel, MulEquiv.trans_apply]
  change (quartetTernaryKernelEquiv _ _ (e (MulAut.conjNormal g k))).toAdd =
    tripleSignScalar (signBit (Perm.sign g.val)) * (quartetTernaryKernelEquiv _ _ (e k)).toAdd
  rw [he, quartetTernaryKernelEquiv_conj, quartetTernaryRepresentation_apply,
    tripleSignScalar_signBit]

private def tripleKernelCoord {b t : ℕ} (g : (tripleSignMap b t).ker) (i : Fin t) :
    (symmetricBlockSign 3).ker :=
  ⟨g.val.2 i, congrFun (congrArg Prod.snd (MonoidHom.mem_ker.mp g.property)) i⟩

noncomputable def ternaryTripleKernelEquiv (b t : ℕ) :
    (tripleSignMap b t).ker ≃* Multiplicative (Fin t → ZMod 3) where
  toFun g := Multiplicative.ofAdd (fun i => (localTripleKernel (tripleKernelCoord g i)).toAdd)
  invFun v :=
    let x (i : Fin t) := localTripleKernel.symm (Multiplicative.ofAdd (v.toAdd i))
    ⟨(1, fun i => (x i).val), Prod.ext rfl (funext fun i => (x i).property)⟩
  left_inv g := by
    apply Subtype.ext
    apply Prod.ext
    · exact (congrArg Prod.fst (MonoidHom.mem_ker.mp g.property)).symm
    · funext i
      change (localTripleKernel.symm (localTripleKernel (tripleKernelCoord g i))).val = _
      rw [MulEquiv.symm_apply_apply]
      rfl
  right_inv v := by
    apply Multiplicative.toAdd.injective
    funext i
    change (localTripleKernel (localTripleKernel.symm (Multiplicative.ofAdd (v.toAdd i)))).toAdd = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  map_mul' g k := by
    apply Multiplicative.toAdd.injective
    funext i
    change (localTripleKernel (tripleKernelCoord g i * tripleKernelCoord k i)).toAdd = _
    rw [map_mul]
    rfl

theorem ternaryTripleKernelEquiv_conj {b t : ℕ} (g : SymmetricTripleProduct b t)
    (k : (tripleSignMap b t).ker) (i : Fin t) :
    (ternaryTripleKernelEquiv b t (MulAut.conjNormal g k)).toAdd i =
      tripleSignScalar ((tripleSignMap b t g).2 i) * (ternaryTripleKernelEquiv b t k).toAdd i :=
  localTripleKernel_conj (g.2 i) (tripleKernelCoord k i)

end Erdos1162
end M827

section M850
open Filter
open scoped Topology

namespace Erdos1162

noncomputable def abelianSubgroupCount (n : ℕ) : ℕ :=
  Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // IsMulCommutative H}

private theorem scaled_sum_le {I : Type*} [Fintype I] (cost : I → ℕ) (s k U : ℕ)
    (hcard : Nat.card I ≤ k) (h : ∀ i, s * k * cost i ≤ U) : s * ∑ i, cost i ≤ U := by
  classical
  cases isEmpty_or_nonempty I with
  | inl he => simp
  | inr hne =>
    obtain ⟨j, hj⟩ := Finite.exists_max cost
    have hsum : ∑ i, cost i ≤ Nat.card I * cost j := calc
      _ ≤ ∑ _i : I, cost j := Finset.sum_le_sum (fun i _ => hj i)
      _ = _ := by simp [Nat.card_eq_fintype_card]
    exact (Nat.mul_le_mul_left _ (hsum.trans (Nat.mul_le_mul_right _ hcard))).trans (by
      simpa only [Nat.mul_assoc] using h j)

open AbelianOrbit in
theorem abelianSubgroupCount_le_orbit_budget {n U : ℕ} (hn : 0 < n)
    (budget : ∀ b ≤ n, ∀ a : ℕ, 16*a+b ≤ 8*n →
      (n+1) * (2^n * n^(n-(n-b)/4)) *
      (2^(24*n) * n^(b * Nat.log 2 n)) *
      (((a+1) * 2^((a+1)^2/4)) *
       (((n-2*a)/3+2)*3^(((n-2*a)/3+2)^2/4))) ≤ U) :
    abelianSubgroupCount n ≤ U := by
  classical
  let Label (b : Fin (n+1)) := {f : Fin n → Fin n // IsOrbitLabel f ∧ badPointCount f = b.val}
  let Valid (f : Fin n → Fin n) := {c : ComponentChoices f //
    IsMulCommutative (ImageProduct c) ∧ ∀ i, Nat.card (c i).val ≤ max 1 (Nat.card (Fiber f i))}
  let T (b : Fin (n+1)) (f : Label b) (c : Valid f.val) := Subgroup (ImageProduct c.val)
  let C := (b : Fin (n+1)) × (f : Label b) × (c : Valid f.val) × T b f c
  let A := {H : Subgroup (Equiv.Perm (Fin n)) // IsMulCommutative H}
  have hcov (x : A) : ∃ (b : Fin (n+1)) (f : Label b) (c : Valid f.val), x.val ≤ (imageRealize c.val).range := by
    let := x.property
    obtain ⟨f, c, hf, hc, hi, hh⟩ := exists_abelian_images hn x.val
    exact ⟨⟨badPointCount f, Nat.lt_succ_of_le (badPointCount_le f)⟩, ⟨f,hf,rfl⟩, ⟨c,hc,hi⟩, hh⟩
  choose b f c hc using hcov
  let e (x : A) : C := ⟨b x, f x, c x, x.val.comap (imageRealize (c x).val)⟩
  let d (y : C) := y.2.2.2.map (imageRealize y.2.2.1.val)
  have hd (x : A) : d (e x) = x.val := Subgroup.map_comap_eq_self (hc x)
  have hinj : Function.Injective e := fun x y h =>
    Subtype.ext ((hd x).symm.trans ((congrArg d h).trans (hd y)))
  apply (Nat.card_le_card_of_injective e hinj).trans
  change Nat.card ((b : Fin (n+1)) × (f : Label b) × (c : Valid f.val) × T b f c) ≤ U
  simp only [Nat.card_sigma]
  have hh (i : Fin (n+1)) : (n+1) * (∑ f : Label i, ∑ c : Valid f.val, Nat.card (T i f c)) ≤ U := by
    apply scaled_sum_le _ _ (2^n * n^(n-(n-i.val)/4)) _ (card_idempotent_labels_with_bad_count hn i.val)
    intro f
    have hf : Nat.card (Valid f.val) ≤ 2^(24*n) * n^(i.val * Nat.log 2 n) := by
      apply (Finite.card_subtype_le _).trans
      simpa only [f.property.2] using componentChoices_card_bound f.val
    apply scaled_sum_le _ _ _ _ hf
    intro c
    let _ := c.property.1
    obtain ⟨a,u,he,ho,hA,hU⟩ := exists_mixed_orbit_parameters f.val (fun j => (c.val j).val) c.property.2
    have hK := card_subgroups_abelian_le a ((n-2*a)/3+1) u he ho hU
    have ha : 16*a+i.val ≤ 8*n := by simpa only [f.property.2] using hA
    exact (Nat.mul_le_mul_left _ hK).trans (budget i.val (Nat.le_of_lt_succ i.isLt) a ha)
  simpa only [Nat.one_mul] using (scaled_sum_le
    (fun i : Fin (n+1) => ∑ f : Label i, ∑ c : Valid f.val, Nat.card (T i f c))
    1 (n+1) U (by simp) (fun i => by simpa only [Nat.one_mul] using hh i))

theorem abelianSubgroupCount_div_benchmark_tendsto :
    Tendsto (fun n => (abelianSubgroupCount n : ℝ) / subgroupCountBenchmark n) atTop (𝓝 0) := by
  apply subgroupCount_tendsto_of_octet_profile 40
  filter_upwards [eventually_ge_atTop 1, eventually_mixedAbelian_orbit_budget] with n hn hb
  apply abelianSubgroupCount_le_orbit_budget hn
  intro B hB a ha
  simpa only [Nat.mul_assoc] using hb a B hB ha

theorem abelian_subgroup_fraction_tendsto_zero :
    Tendsto (fun n => fraction n (fun H => IsMulCommutative H)) atTop (𝓝 0) :=
  fraction_tendsto_zero_of_subgroupFamilyRatio _ abelianSubgroupCount_div_benchmark_tendsto

end Erdos1162
end M850

section M856
open Filter
open scoped Topology

namespace Erdos1162

theorem card_subgroups_index_le (n M : ℕ) :
    Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // H.index ≤ M} ≤
      (M + 1) * M.factorial^2 := by
  let G := Equiv.Perm (Fin n)
  let A (m : Fin (M+1)) := {H : Subgroup G // H.index = m.val}
  let B := {H : Subgroup G // H.index ≤ M}
  let f (x : Σ m, A m) : B := ⟨x.2.1, x.2.2.trans_le (by have := x.1.isLt; omega)⟩
  have hs : Function.Surjective f := by
    rintro ⟨H, hH⟩
    exact ⟨⟨⟨H.index, by omega⟩, H, rfl⟩, rfl⟩
  calc
    _ ≤ Nat.card (Σ m, A m) := Nat.card_le_card_of_surjective f hs
    _ = ∑ m, Nat.card (A m) := Nat.card_sigma
    _ ≤ ∑ _m : Fin (M+1), M.factorial^2 := by
      apply Finset.sum_le_sum
      intro m _
      have hm : m.val ≤ M := by omega
      calc
        _ ≤ Nat.card (G →* Equiv.Perm (Fin m.val)) :=
          card_subgroups_index_eq_le_hom (G := G) m.val
        _ ≤ m.val.factorial^2 := card_monoidHom_perm_le_factorial_sq n m.val
        _ ≤ M.factorial^2 := Nat.pow_le_pow_left (Nat.factorial_le hm) 2
    _ = _ := by simp

private theorem lowIndex_ratio_tendsto_of_eventually_le (bound : ℕ → ℕ)
    (hbound : ∀ᶠ n : ℕ in atTop, bound n ≤ lowIndexCutoff n) :
    Tendsto (fun n => subgroupFamilyRatio n (fun H => H.index ≤ bound n)) atTop (𝓝 0) := by
  apply subgroupCount_div_benchmark_tendsto_of_mul_two_pow_le
  filter_upwards [hbound, eventually_lowIndex_budget] with n hn hbudget
  calc
    _ ≤ ((bound n + 1) * (bound n).factorial^2) * 2^n :=
      Nat.mul_le_mul_right _ (card_subgroups_index_le n (bound n))
    _ ≤ ((lowIndexCutoff n + 1)^2 * (lowIndexCutoff n).factorial^2) * 2^n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul ((Nat.succ_le_succ hn).trans (by nlinarith))
        (Nat.pow_le_pow_left (Nat.factorial_le hn) 2))
    _ ≤ 2^((n/4)^2) := hbudget
    _ ≤ _ := by simpa only [Nat.div_div_eq_div_mul] using
                  pow_le_configuration_card (n/2) (decide (n %2=1))

theorem lowIndex_subgroupFamilyRatio_tendsto_zero :
    Tendsto (fun n => subgroupFamilyRatio n (fun H => H.index ≤ lowIndexCutoff n)) atTop (𝓝 0) :=
  lowIndex_ratio_tendsto_of_eventually_le _ (.of_forall fun _ => le_rfl)

theorem lowIndex_fraction_tendsto_zero :
    Tendsto (fun n => fraction n (fun H => H.index ≤ lowIndexCutoff n)) atTop (𝓝 0) :=
  fraction_tendsto_zero_of_subgroupFamilyRatio _ lowIndex_subgroupFamilyRatio_tendsto_zero

theorem index_le_degree_fraction_tendsto_zero :
    Tendsto (fun n => fraction n (fun H => H.index ≤ n)) atTop (𝓝 0) :=
  fraction_tendsto_zero_of_subgroupFamilyRatio _
    (lowIndex_ratio_tendsto_of_eventually_le _ eventually_le_lowIndexCutoff)

theorem highOrder_fraction_tendsto_zero :
    Tendsto (fun n => fraction n (fun H => n.factorial ≤ lowIndexCutoff n * Nat.card H)) atTop (𝓝 0) := by
  apply lowIndex_fraction_tendsto_zero.congr
  intro n
  apply congrArg (fraction n)
  funext H
  apply propext
  have hi : H.index * Nat.card H = n.factorial := by
    simpa only [Nat.card_perm, Nat.card_fin] using H.index_mul_card
  rw [← hi]
  exact (Nat.mul_le_mul_right_iff (Nat.card_pos (α := H))).symm

end Erdos1162
end M856

section M891
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

private theorem six_quartet_placement_le :
    ∀ᶠ b : ℕ in atTop,
      ((b+24).descFactorial 24:ℝ)*(2:ℝ)^((16/15:ℝ)*b) ≤
        ((b+24).descFactorial 12:ℝ)*(13:ℝ)^12*(2:ℝ)^((4/3:ℝ)*((b+12:ℕ):ℝ)) := by
  filter_upwards [eventually_shifted_pow_le_mul_two_rpow 12 12
    (c := 4/15) (by norm_num)] with b hpoly
  replace hpoly : ((b+12:ℕ):ℝ)^12*(2:ℝ)^(-(4/15:ℝ)*b) ≤
      ((12+1:ℕ):ℝ)^12*(2:ℝ)^(-((4/15:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(4/15:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (4/15:ℝ)*b/2+-(4/15)*b = -((4/15)/2)*b by ring] at h
  have hdesc : ((b+12).descFactorial 12:ℝ) ≤ ((b+12:ℕ):ℝ)^12 := by
    exact_mod_cast Nat.descFactorial_le_pow (b+12) 12
  have hscale : (2:ℝ)^(-((4/15:ℝ)/2)*b) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg b))
  have hplacement : ((b+12).descFactorial 12:ℝ)*(2:ℝ)^(-(4/15:ℝ)*b) ≤ (13:ℝ)^12 := by
    apply (mul_le_mul_of_nonneg_right hdesc (by positivity)).trans
    rw [show (((12+1:ℕ):ℝ)) = 13 by norm_num] at hpoly
    apply hpoly.trans
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ (13:ℝ)^12)
  have hfactor := Nat.descFactorial_mul_descFactorial (n := b+24) (show 12 ≤ 24 by decide)
  rw [show b+24-12 = b+12 by omega, show (24:ℕ)-12 = 12 by decide] at hfactor
  have hshift : (2:ℝ)^((4/3:ℝ)*b) ≤ (2:ℝ)^((4/3:ℝ)*((b+12:ℕ):ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    gcongr
    exact_mod_cast Nat.le_add_right b 12
  have hsplit : (2:ℝ)^((16/15:ℝ)*b) =
      (2:ℝ)^(-(4/15:ℝ)*b)*(2:ℝ)^((4/3:ℝ)*b) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  calc
    _ = ((b+24).descFactorial 12:ℝ)*
        (((b+12).descFactorial 12:ℝ)*(2:ℝ)^(-(4/15:ℝ)*b))*(2:ℝ)^((4/3:ℝ)*b) := by
      rw [← hfactor, Nat.cast_mul, hsplit]
      ac_rfl
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hplacement (by positivity))
      hshift (by positivity) (by positivity)

theorem six_quartet_marked_comparison (U : Subgroup (Perm (Fin 24)))
    (V : Subgroup (Perm (Fin 12))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*(2:ℝ)^((16/15:ℝ)*b)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+24) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) (b+12) := by
  classical
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 12 ((D:ℝ)*(13:ℝ)^12) (4/3)
    (by positivity) (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [six_quartet_placement_le, (tendsto_add_atTop_nat 12).eventually hbudget]
    with b hplacement hbudget
  let : Fintype (Subgroup (Perm (Fin b))) := SetLike.instFintype
  have htail : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J V):ℝ)) ≤
      Nat.card (Subgroup (Perm (Fin (b+12)))) := by
    have h : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V)) ≤
        Nat.card (Subgroup (Perm (Fin (b+12)))) := by
      simpa using orbitQuotientMap_tail_le b 12 0 0 V
    exact_mod_cast h
  have htotal : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J U):ℝ)) ≤
      (D:ℝ)*(2:ℝ)^((16/15:ℝ)*b)*Nat.card (Subgroup (Perm (Fin (b+12)))) := by
    calc
      _ ≤ ∑ J : Subgroup (Perm (Fin b)), (D:ℝ)*(2:ℝ)^((16/15:ℝ)*b)*
          Nat.card (OrbitQuotientMap J V) := Finset.sum_le_sum (fun J _ => hcomp b J)
      _ = (D:ℝ)*(2:ℝ)^((16/15:ℝ)*b)*∑ J : Subgroup (Perm (Fin b)),
          (Nat.card (OrbitQuotientMap J V):ℝ) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)
  have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+24))) // ∃ u, InducesLocalAction H u U}:ℝ) ≤
      ((b+24).descFactorial 24:ℝ)*((D:ℝ)*(2:ℝ)^((16/15:ℝ)*b)*
        Nat.card (Subgroup (Perm (Fin (b+12))))) := by
    have hpointed : (Nat.card {H : Subgroup (Perm (Fin (b+24))) // ∃ u, InducesLocalAction H u U}:ℝ) ≤
        ((b+24).descFactorial 24:ℝ)*∑ J : Subgroup (Perm (Fin b)),
          (Nat.card (OrbitQuotientMap J U):ℝ) := by
      exact_mod_cast card_subgroups_with_local_action_le_sum b 24 U
    exact hpointed.trans (mul_le_mul_of_nonneg_left htotal (by positivity))
  have hexp : (2:ℝ)^(-(1/12:ℝ)*((b+12:ℕ):ℝ)) ≤ (2:ℝ)^(-(1/64:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) b]
  have hbudget' : ((b+24).descFactorial 12:ℝ)*((D:ℝ)*(13:ℝ)^12*
        (2:ℝ)^((4/3:ℝ)*((b+12:ℕ):ℝ)))*Nat.card (Subgroup (Perm (Fin (b+12)))) /
        subgroupCountBenchmark (b+24) ≤
      K*(2:ℝ)^(-(1/12:ℝ)*((b+12:ℕ):ℝ))*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) (b+12) := by
    simpa only [show b+12+12 = b+24 by omega,
      show ((((12/2:ℕ):ℝ)/4-4/3)/2) = 1/12 by norm_num] using hbudget
  have hn : 0 < subgroupCountBenchmark (b+24) := subgroupCountBenchmark_pos _
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hmark hn.le).trans
  calc
    _ = ((((b+24).descFactorial 24:ℝ)*(2:ℝ)^((16/15:ℝ)*b))*D)*
        Nat.card (Subgroup (Perm (Fin (b+12)))) / subgroupCountBenchmark (b+24) := by ring
    _ ≤ ((((b+24).descFactorial 12:ℝ)*(13:ℝ)^12*(2:ℝ)^((4/3:ℝ)*((b+12:ℕ):ℝ)))*D)*
        Nat.card (Subgroup (Perm (Fin (b+12)))) / subgroupCountBenchmark (b+24) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hplacement (by positivity))
          (by positivity)) hn.le
    _ = ((b+24).descFactorial 12:ℝ)*((D:ℝ)*(13:ℝ)^12*
        (2:ℝ)^((4/3:ℝ)*((b+12:ℕ):ℝ)))*Nat.card (Subgroup (Perm (Fin (b+12)))) /
        subgroupCountBenchmark (b+24) := by ring
    _ ≤ _ := hbudget'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp hK)
      (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le))

def SixQuartetLocalAction (U : Subgroup (Perm (Fin 24))) : Prop :=
  ∃ (h : IsPretransitive U (Fin 24)) (x : Fin 24),
    letI := h
    ∃ B : Set (Fin 24), IsMinimalBlock U x B ∧ Nat.card B = 4 ∧ Nat.card (blockSystem U B) = 6

def HasSixQuartetOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, SixQuartetLocalAction U ∧ ∃ u, InducesLocalAction H u U

private theorem fixed_six_quartet_row (U : Subgroup (Perm (Fin 24)))
    (hcomp : ∃ V : Subgroup (Perm (Fin 12)), ∃ D : ℕ,
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
        (Nat.card (OrbitQuotientMap J U):ℝ) ≤
          D*(2:ℝ)^((16/15:ℝ)*b)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨V,D,hcomp⟩ := hcomp
  obtain ⟨K,hK,hrow⟩ := six_quartet_marked_comparison U V D hcomp
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 24).eventually hrow, eventually_ge_atTop 48,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (show (0 : ℝ) < 1/128 by norm_num)]
    with n hn hsize hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-24
  have hnb : b+24 = n := by dsimp [b]; omega
  have hbn : b+12 < n := by omega
  have hb : n ≤ 2*b := by omega
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+12) ≤ ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m :=
    Finset.single_le_sum (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True))) (fun m _ => familyRatio_nonneg m _)
      (Finset.mem_range.mpr hbn)
  have hexp : (2:ℝ)^(-(1/64:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+24) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  have hsimp : (Nat.card (Subgroup (Perm (Fin (b+12)))):ℝ)/subgroupCountBenchmark (b+12) =
      (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+12) := by simp [subgroupFamilyRatio]
  rw [hsimp] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hsum
    (familyRatio_nonneg ..) (by positivity)

theorem six_quartet_recurrence_of_comparison
    (hcomp : ∀ U : Subgroup (Perm (Fin 24)), SixQuartetLocalAction U →
      ∃ V : Subgroup (Perm (Fin 12)), ∃ D : ℕ,
        ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
          (Nat.card (OrbitQuotientMap J U):ℝ) ≤
            D*(2:ℝ)^((16/15:ℝ)*b)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n HasSixQuartetOrbit ≤
      K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := {U : Subgroup (Perm (Fin 24)) // SixQuartetLocalAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  choose K hK hrow using fun t : T => fixed_six_quartet_row t.val (hcomp t.val t.property)
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasSixQuartetOrbit H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨U,hU,u,hu⟩ := H.property
    exact ⟨⟨U,hU⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ he =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) he)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos _).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

end Erdos1162
end M891

section M895
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

private theorem three_quartet_binary_separates (hs : Nat.card (blockSystem U B) = 3) :
    OrbitFibre.SeparatesKernelQuotients (QuotientGroup.mk' (quartetTranslationKernel U hB hsize))
      (Multiplicative (ZMod 2)) 1 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := quartetTranslationKernel U hB hsize
  let R := U ⧸ K
  let π : U →* R := QuotientGroup.mk' K
  let e₀ := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)
  let e := e₀.trans (quartetTranslationKernelEquiv U hB hsize)
  let S := quartetTranslationSubrepresentation U hB hsize
  let lift (g : R) := (QuotientGroup.mk'_surjective K g).choose
  apply separates_of_dual_generators 2 π e S.toRepresentation lift _
    (three_quartet_translation_dual_uniform U hB hsize hs)
  intro g k
  apply Subtype.ext
  funext i
  have h := quartet_original_kernel_coordinate_conj U hB hsize (lift g) i (e₀ k)
  have he : π (lift g) = g := (QuotientGroup.mk'_surjective K g).choose_spec
  change (quartetTranslationCoordinates U hB hsize (MulAut.conjNormal (lift g) (e₀ k))).toAdd i =
    quartetPairingCoordinateRepresentation U hB hsize g (quartetTranslationCoordinates U hB hsize (e₀ k)).toAdd i
  calc
    _ = quartetPairingCoordinateRepresentation U hB hsize (π (lift g))
        (quartetTranslationCoordinates U hB hsize (e₀ k)).toAdd i := h
    _ = _ := by rw [he]

set_option maxHeartbeats 600000 in
include hB in

theorem three_quartet_character_count (hsize : Nat.card B = 4) (hs : Nat.card (blockSystem U B) = 3) :
    ∃ V : Subgroup (Perm (Fin 6)), ∃ D : ℕ, ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧ Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂*M₃*Nat.card (OrbitQuotientMap J V) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let K := quartetTranslationKernel U hB hsize
  let R := U ⧸ K
  let π : U →* R := QuotientGroup.mk' K
  let ρ := quartetPairingWreath U hB hsize
  let L := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let σ := Perm.sign.comp L.subtype
  let N := ((WreathProduct.map σ).comp ρ).ker
  let T := R ⧸ N
  let q : R →* T := QuotientGroup.mk' N
  let hL : 3 ∣ Nat.card L := quartet_pairing_range_three_dvd (inducedGroup (stabilizer U B) B) hsize
  let e₂ := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)).trans
    (quartetTranslationKernelEquiv U hB hsize)
  let e₃ := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)).trans
    (elementaryWreathKernelEquiv ρ σ (quartetTernaryKernelEquiv L hL)
      quartetTernaryRepresentation (quartetTernaryKernelEquiv_conj L hL)
      (quartetPairingWreath_injective U hB hsize))
  let : IsMulCommutative π.ker := isMulCommutative_iff.mpr fun a b =>
    e₂.injective ((map_mul e₂ a b).trans ((mul_comm _ _).trans (map_mul e₂ b a).symm))
  let : IsMulCommutative q.ker := isMulCommutative_iff.mpr fun a b =>
    e₃.injective ((map_mul e₃ a b).trans ((mul_comm _ _).trans (map_mul e₃ b a).symm))
  have h₂ := three_quartet_binary_separates U hB hsize hs
  have h₃ := elementary_wreath_separates_of_ambient_dual ρ σ (quartetTernaryKernelEquiv L hL)
    quartetTernaryRepresentation (quartetTernaryKernelEquiv_conj L hL)
    (quartetPairingWreath_injective U hB hsize) (three_quartet_ternary_ambient_dual_uniform U hB hsize hs)
  let D₂ := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank R
  let D₃ := Nat.card (OrbitFibre.InvariantKernelSubgroups q) * Nat.card q.ker ^ Group.rank T
  let f : T →* Perm (Fin 6) := threeQuartetSignPermutation U hB hsize hs
  have hf : Function.Injective f := threeQuartetSignPermutation_injective U hB hsize hs
  have hR : Nat.card R ≤ Nat.card U := Nat.card_le_card_of_surjective π (QuotientGroup.mk'_surjective K)
  have hT : Nat.card T ≤ Nat.card U :=
    (Nat.card_le_card_of_surjective q (QuotientGroup.mk'_surjective N)).trans hR
  refine ⟨f.range,D₂*D₃,fun b M₂ M₃ J hc => ?_⟩
  have hcount₂ : Nat.card (OrbitQuotientMap J U) ≤ D₂*M₂*Nat.card (OrbitQuotientMap J R) := by
    simpa only [pow_one] using quotient_maps_le_of_exterior_character_bound π
      (QuotientGroup.mk'_surjective K) J h₂ (fun F => by
        obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
        exact (hc _ hle (hi.trans hR)).1)
  have hcount₃ : Nat.card (OrbitQuotientMap J R) ≤ D₃*M₃*Nat.card (OrbitQuotientMap J T) := by
    simpa only [pow_one] using quotient_maps_le_of_exterior_character_bound q
      (QuotientGroup.mk'_surjective N) J h₃ (fun F => by
        obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
        exact (hc _ hle (hi.trans hT)).2)
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at hcount₃
  apply (hcount₂.trans (Nat.mul_le_mul_left _ hcount₃)).trans_eq
  ac_rfl

end Erdos1162
end M895

section M896
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

private theorem three_quartet_pointing_ratio_le (b : ℕ) :
    ((b+12).descFactorial 12:ℝ)*subgroupCountBenchmark (b+6)/subgroupCountBenchmark (b+12) ≤
      2048*((b+13:ℕ):ℝ)^14*(2:ℝ)^(-(3/4:ℝ)*b) := by
  have hf := Nat.descFactorial_mul_descFactorial (n := b+12) (show 6 ≤ 12 by decide)
  rw [show b+12-6 = b+6 by omega, show (12:ℕ)-6 = 6 by decide] at hf
  rw [← hf, Nat.cast_mul, mul_assoc, mul_div_assoc]
  have hp := benchmark_pointing_le (b+6) 6
  rw [show b+6+6 = b+12 by omega] at hp
  have hx : ((b+12:ℕ):ℝ)+1 = ((b+13:ℕ):ℝ) := by push_cast; ring
  have hd : ((b+6).descFactorial 6:ℝ) ≤ ((b+13:ℕ):ℝ)^6 := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+6) 6).trans
      (Nat.pow_le_pow_left (show b+6 ≤ b+13 by omega) 6)
  have hpow : (2:ℝ)^(-(3/4:ℝ)*((b+6:ℕ):ℝ)) ≤ (2:ℝ)^(-(3/4:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have hp' : ((b+12).descFactorial 6:ℝ)*subgroupCountBenchmark (b+6)/subgroupCountBenchmark (b+12) ≤
      2048*((b+13:ℕ):ℝ)^8*(2:ℝ)^(-(3/4:ℝ)*((b+6:ℕ):ℝ)) := by
    rw [hx, mul_pow] at hp
    norm_num at hp ⊢
    convert hp using 1
    ring
  have hr : 0 ≤ ((b+12).descFactorial 6:ℝ)*subgroupCountBenchmark (b+6)/subgroupCountBenchmark (b+12) :=
    div_nonneg (mul_nonneg (by positivity) (subgroupCountBenchmark_pos _).le) (subgroupCountBenchmark_pos _).le
  calc
    _ ≤ ((b+13:ℕ):ℝ)^6*(2048*((b+13:ℕ):ℝ)^8*(2:ℝ)^(-(3/4:ℝ)*b)) :=
      mul_le_mul hd (hp'.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) hr (by positivity)
    _ = _ := by ring

theorem three_quartet_marked_comparison (U : Subgroup (Perm (Fin 12)))
    (V : Subgroup (Perm (Fin 6))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*(2:ℝ)^((8/15:ℝ)*b)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+12) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) (b+6) := by
  classical
  let K : ℝ := 2048*(D:ℝ)*(14:ℝ)^14
  refine ⟨K,by positivity,?_⟩
  filter_upwards [eventually_shifted_pow_le_mul_two_rpow 13 14
    (c := 13/60) (by norm_num)] with b hb
  replace hb : ((b+13:ℕ):ℝ)^14*(2:ℝ)^(-(13/60:ℝ)*b) ≤
      ((13+1:ℕ):ℝ)^14*(2:ℝ)^(-((13/60:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(13/60:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (13/60:ℝ)*b/2+-(13/60)*b = -((13/60)/2)*b by ring] at h
  let : Fintype (Subgroup (Perm (Fin b))) := SetLike.instFintype
  have htail := orbitQuotientMap_tail_le b 6 0 0 V
  have hsum : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V)) ≤
      Nat.card (Subgroup (Perm (Fin (b+6)))) := by simpa using htail
  have htotal : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J U):ℝ)) ≤
      (D:ℝ)*(2:ℝ)^((8/15:ℝ)*b)*Nat.card (Subgroup (Perm (Fin (b+6)))) := by
    calc
      _ ≤ ∑ J : Subgroup (Perm (Fin b)), (D:ℝ)*(2:ℝ)^((8/15:ℝ)*b)*Nat.card (OrbitQuotientMap J V) :=
        Finset.sum_le_sum (fun J _ => hcomp b J)
      _ = (D:ℝ)*(2:ℝ)^((8/15:ℝ)*b)*∑ J : Subgroup (Perm (Fin b)),
          (Nat.card (OrbitQuotientMap J V):ℝ) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) (by positivity)
  have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+12))) // ∃ u, InducesLocalAction H u U}:ℝ) ≤
      ((b+12).descFactorial 12:ℝ)*((D:ℝ)*(2:ℝ)^((8/15:ℝ)*b)*
        Nat.card (Subgroup (Perm (Fin (b+6))))) := by
    have hpointed : (Nat.card {H : Subgroup (Perm (Fin (b+12))) // ∃ u, InducesLocalAction H u U}:ℝ) ≤
        ((b+12).descFactorial 12:ℝ)*∑ J : Subgroup (Perm (Fin b)),
          (Nat.card (OrbitQuotientMap J U):ℝ) := by
      exact_mod_cast card_subgroups_with_local_action_le_sum b 12 U
    exact hpointed.trans (mul_le_mul_of_nonneg_left htotal (by positivity))
  have hn : 0 < subgroupCountBenchmark (b+12) := subgroupCountBenchmark_pos _
  have hp : 0 < subgroupCountBenchmark (b+6) := subgroupCountBenchmark_pos _
  have hx : (2:ℝ)^(-(13/120:ℝ)*b) ≤ (2:ℝ)^(-(1/64:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [Nat.cast_nonneg (α := ℝ) b]
  rw [subgroupFamilyRatio]
  calc
    _ ≤ ((b+12).descFactorial 12:ℝ)*((D:ℝ)*(2:ℝ)^((8/15:ℝ)*b)*
        Nat.card (Subgroup (Perm (Fin (b+6)))))/subgroupCountBenchmark (b+12) :=
      div_le_div_of_nonneg_right hmark hn.le
    _ = (((b+12).descFactorial 12:ℝ)*subgroupCountBenchmark (b+6)/subgroupCountBenchmark (b+12))*
        ((D:ℝ)*(2:ℝ)^((8/15:ℝ)*b))*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) (b+6) := by
      field_simp [hp.ne']
    _ ≤ (2048*((b+13:ℕ):ℝ)^14*(2:ℝ)^(-(3/4:ℝ)*b))*
        ((D:ℝ)*(2:ℝ)^((8/15:ℝ)*b))*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) (b+6) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (three_quartet_pointing_ratio_le b)
        (by positivity)) (by positivity)
    _ = (2048*(D:ℝ))*(((b+13:ℕ):ℝ)^14*(2:ℝ)^(-(13/60:ℝ)*b))*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) (b+6) := by
      rw [show -(13/60:ℝ)*b = -(3/4:ℝ)*b+(8/15:ℝ)*b by ring, Real.rpow_add (by norm_num)]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have H : ((b+13:ℕ):ℝ)^14*(2:ℝ)^(-(13/60:ℝ)*b) ≤
          (14:ℝ)^14*(2:ℝ)^(-(1/64:ℝ)*b) := by
        apply (show _ ≤ (14:ℝ)^14*(2:ℝ)^(-(13/120:ℝ)*b) from by
          convert hb using 1
          norm_num).trans
        exact mul_le_mul_of_nonneg_left hx (by positivity)
      simpa only [K,mul_assoc] using mul_le_mul_of_nonneg_left H
        (show 0 ≤ 2048*(D:ℝ) by positivity)

end Erdos1162
end M896

section M913
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

theorem quartet_binary_separates {r₂ : ℕ}
    (hbinary : SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual r₂) :
    OrbitFibre.SeparatesKernelQuotients (QuotientGroup.mk' (quartetTranslationKernel U hB hsize))
      (Multiplicative (ZMod 2)) r₂ := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := quartetTranslationKernel U hB hsize
  let R := U ⧸ K
  let π : U →* R := QuotientGroup.mk' K
  let e₀ := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)
  let e := e₀.trans (quartetTranslationKernelEquiv U hB hsize)
  let S := quartetTranslationSubrepresentation U hB hsize
  let lift (g : R) := (QuotientGroup.mk'_surjective K g).choose
  apply separates_of_dual_generators 2 π e S.toRepresentation lift _ hbinary
  intro g k
  apply Subtype.ext
  funext i
  have h := quartet_original_kernel_coordinate_conj U hB hsize (lift g) i (e₀ k)
  have he : π (lift g) = g := (QuotientGroup.mk'_surjective K g).choose_spec
  change (quartetTranslationCoordinates U hB hsize (MulAut.conjNormal (lift g) (e₀ k))).toAdd i =
    quartetPairingCoordinateRepresentation U hB hsize g (quartetTranslationCoordinates U hB hsize (e₀ k)).toAdd i
  calc
    _ = quartetPairingCoordinateRepresentation U hB hsize (π (lift g))
        (quartetTranslationCoordinates U hB hsize (e₀ k)).toAdd i := h
    _ = _ := by rw [he]

noncomputable def quartetSignPermutation {v : ℕ} (hlabels : 2 * Nat.card (blockSystem U B) = v) :
    ((U ⧸ quartetTranslationKernel U hB hsize) ⧸ ((WreathProduct.map
      (Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).comp
        (quartetPairingWreath U hB hsize)).ker) →* Perm (Fin v) := by
  let e : ℤˣ × blockSystem U B ≃ Fin v := Finite.equivFinOfCardEq (by
    rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int,hlabels])
  exact e.permCongrHom.toMonoidHom.comp
    ((WreathProduct.toPerm ℤˣ (inducedGroup U (blockSystem U B)) (blockSystem U B) ℤˣ).comp
      (quartetSignWreath U hB hsize))

theorem quartetSignPermutation_injective {v : ℕ} (hlabels : 2 * Nat.card (blockSystem U B) = v) :
    Function.Injective (quartetSignPermutation U hB hsize hlabels) :=
  let e : ℤˣ × blockSystem U B ≃ Fin v := Finite.equivFinOfCardEq (by
    rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int,hlabels])
  e.permCongrHom.injective.comp
    (WreathProduct.toPerm_injective.comp (QuotientGroup.kerLift_injective _))

set_option maxHeartbeats 600000 in

theorem quartet_character_count_of_dual_bounds_of_embedding {v r₂ r₃ : ℕ}
    (hsize : Nat.card B = 4)
    (f : ((U ⧸ quartetTranslationKernel U hB hsize) ⧸ ((WreathProduct.map
      (Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).comp
        (quartetPairingWreath U hB hsize)).ker) →* Perm (Fin v))
    (hf : Function.Injective f)
    (hbinary : SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual r₂)
    (hternary : SubrepresentationsGeneratedByAtMost
      (wreathCoordinateRepresentation (quartetSignWreath U hB hsize) quartetTernaryRepresentation).dual r₃) :
    ∃ V : Subgroup (Perm (Fin v)), ∃ D : ℕ, ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧ Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^r₂*M₃^r₃*Nat.card (OrbitQuotientMap J V) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let K := quartetTranslationKernel U hB hsize
  let R := U ⧸ K
  let π : U →* R := QuotientGroup.mk' K
  let ρ := quartetPairingWreath U hB hsize
  let L := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let σ := Perm.sign.comp L.subtype
  let N := ((WreathProduct.map σ).comp ρ).ker
  let T := R ⧸ N
  let q : R →* T := QuotientGroup.mk' N
  let hL : 3 ∣ Nat.card L := quartet_pairing_range_three_dvd (inducedGroup (stabilizer U B) B) hsize
  let e₂ := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)).trans
    (quartetTranslationKernelEquiv U hB hsize)
  let e₃ := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)).trans
    (elementaryWreathKernelEquiv ρ σ (quartetTernaryKernelEquiv L hL)
      quartetTernaryRepresentation (quartetTernaryKernelEquiv_conj L hL)
      (quartetPairingWreath_injective U hB hsize))
  let : IsMulCommutative π.ker := isMulCommutative_iff.mpr fun a b =>
    e₂.injective ((map_mul e₂ a b).trans ((mul_comm _ _).trans (map_mul e₂ b a).symm))
  let : IsMulCommutative q.ker := isMulCommutative_iff.mpr fun a b =>
    e₃.injective ((map_mul e₃ a b).trans ((mul_comm _ _).trans (map_mul e₃ b a).symm))
  have h₂ := quartet_binary_separates U hB hsize hbinary
  have h₃ := elementary_wreath_separates_of_ambient_dual ρ σ (quartetTernaryKernelEquiv L hL)
    quartetTernaryRepresentation (quartetTernaryKernelEquiv_conj L hL)
    (quartetPairingWreath_injective U hB hsize) hternary
  let D₂ := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank R
  let D₃ := Nat.card (OrbitFibre.InvariantKernelSubgroups q) * Nat.card q.ker ^ Group.rank T
  have hR : Nat.card R ≤ Nat.card U := Nat.card_le_card_of_surjective π (QuotientGroup.mk'_surjective K)
  have hT : Nat.card T ≤ Nat.card U :=
    (Nat.card_le_card_of_surjective q (QuotientGroup.mk'_surjective N)).trans hR
  refine ⟨f.range,D₂*D₃,fun b M₂ M₃ J hc => ?_⟩
  have hcount₂ : Nat.card (OrbitQuotientMap J U) ≤ D₂*M₂^r₂*Nat.card (OrbitQuotientMap J R) := by
    exact quotient_maps_le_of_exterior_character_bound π
      (QuotientGroup.mk'_surjective K) J h₂ (fun F => by
        obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
        exact (hc _ hle (hi.trans hR)).1)
  have hcount₃ : Nat.card (OrbitQuotientMap J R) ≤ D₃*M₃^r₃*Nat.card (OrbitQuotientMap J T) := by
    exact quotient_maps_le_of_exterior_character_bound q
      (QuotientGroup.mk'_surjective N) J h₃ (fun F => by
        obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
        exact (hc _ hle (hi.trans hT)).2)
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at hcount₃
  apply (hcount₂.trans (Nat.mul_le_mul_left _ hcount₃)).trans_eq
  ac_rfl

theorem quartet_character_count_of_dual_bounds {v r₂ r₃ : ℕ}
    (hsize : Nat.card B = 4) (hlabels : 2 * Nat.card (blockSystem U B) = v)
    (hbinary : SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual r₂)
    (hternary : SubrepresentationsGeneratedByAtMost
      (wreathCoordinateRepresentation (quartetSignWreath U hB hsize) quartetTernaryRepresentation).dual r₃) :
    ∃ V : Subgroup (Perm (Fin v)), ∃ D : ℕ, ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧ Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^r₂*M₃^r₃*Nat.card (OrbitQuotientMap J V) := by
  exact quartet_character_count_of_dual_bounds_of_embedding U hB hsize
    (quartetSignPermutation U hB hsize hlabels) (quartetSignPermutation_injective U hB hsize hlabels)
    hbinary hternary

end Erdos1162
end M913

section M919
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

theorem four_quartet_ternary_ambient_dual_uniform (hs : Nat.card (blockSystem U B) = 4) :
    SubrepresentationsGeneratedByAtMost
      (wreathCoordinateRepresentation (quartetSignWreath U hB hsize) quartetTernaryRepresentation).dual 1 := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ := quartetPairingWreath U hB hsize
  let σ := Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  let N := ((WreathProduct.map σ).comp ρ).ker
  let T := R ⧸ N
  let φ := quartetSignWreath U hB hsize
  let : MulAction T (blockSystem U B) := MulAction.compHom (blockSystem U B) (wreathTopHom φ)
  let : IsPretransitive T (blockSystem U B) := ⟨fun i j => by
    obtain ⟨a,ha⟩ := quartetPairingWreath_top_transitive U hB hsize i j
    exact ⟨QuotientGroup.mk' N a,ha⟩⟩
  let P : Sylow 2 T := Classical.choice inferInstance
  let S : Subgroup T := P
  let ℓ := quartetTernaryRepresentation
  let D := Module.Dual (ZMod 3) (ZMod 3)
  let θ : Representation (ZMod 3) T (blockSystem U B → D) := wreathCoordinateRepresentation φ ℓ.dual
  let basis : Module.Basis (Fin 1) (ZMod 3) D :=
    Module.finBasisOfFinrankEq _ _ (by rw [Subspace.dual_finrank_eq,CommSemiring.finrank_self])
  have hd : 2^2 ∣ Nat.card (blockSystem U B) := hs ▸ (by decide : 2^2 ∣ 4)
  have hcount : Nat.card (orbitRel.Quotient P (blockSystem U B)) ≤ 1 := by
    simpa only [hs,Nat.reducePow,Nat.reduceDiv] using card_orbitRel_quotient_le_div_of_sylow P hd
  have hgen : GeneratedByAtMost (θ.comp S.subtype) 1 :=
    wreath_coordinate_generatedBy_of_orbit_basis (φ.comp S.subtype) ℓ.dual basis (by
      change Nat.card (orbitRel.Quotient P (blockSystem U B)) * Fintype.card (Fin 1) ≤ 1
      simpa only [Fintype.card_fin,mul_one] using hcount)
  obtain ⟨a,ha⟩ := P.isPGroup'.exists_card_eq
  let : NeZero (Nat.card S : ZMod 3) := ⟨by
    change (Nat.card P : ZMod 3) ≠ 0
    rw [ha,Nat.cast_pow]
    exact pow_ne_zero a (by decide : ((2:ℕ) : ZMod 3) ≠ 0)⟩
  have h : SubrepresentationsGeneratedByAtMost θ 1 :=
    SubrepresentationsGeneratedByAtMost.of_precomp (ρ := θ) S.subtype
      (GeneratedByAtMost.subrepresentations_of_natCard_ne_zero (θ.comp S.subtype) hgen)
  let e := (wreathCoordinateDualEquiv φ ℓ).symm
  exact SubrepresentationsGeneratedByAtMost.of_surjective_intertwining h e.toIntertwiningMap e.toLinearEquiv.surjective

end Erdos1162
end M919

section M941
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

private theorem seven_count_ratio_eq_total (n : ℕ) :
    ((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) n:ℝ) / subgroupCountBenchmark n = (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) n := by
  simp [subgroupFamilyRatio]

private theorem seven_power_floor_le (b : ℕ) :
    (7:ℝ)^(b/7) ≤ (2:ℝ)^((1/2:ℝ)*b) := by
  calc
    _ ≤ ((2:ℝ)^3)^(b/7) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (2:ℝ)^((3*(b/7):ℕ):ℝ) := by rw [← pow_mul, Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hNat : 2*(3*(b/7)) ≤ b := by omega
      have hReal : (2:ℝ)*((3*(b/7):ℕ):ℝ) ≤ b := by exact_mod_cast hNat
      linarith

private theorem card_seven_additive_quotient_comparison (b : ℕ)
    (U : Subgroup (Perm (Fin 7))) (V : Subgroup (Perm (Fin 5))) (D : ℕ)
    (hcomp : ∀ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J U) ≤
      D*7^(b/7)+Nat.card (OrbitQuotientMap J V)) :
    Nat.card {H : Subgroup (Perm (Fin (b+7))) // ∃ u, InducesLocalAction H u U} ≤
      (b+7).descFactorial 7 * (D*7^(b/7)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b+(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+5)) := by
  classical
  apply (card_subgroups_with_local_action_le_sum b 7 U).trans
  apply Nat.mul_le_mul_left
  apply (Finset.sum_le_sum (fun J _ => hcomp J)).trans
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  simp only [Nat.cast_id]
  rw [mul_comm ((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b) (D*7^(b/7))]
  exact Nat.add_le_add_left (by simpa using orbitQuotientMap_tail_le b 5 0 0 V) _

private theorem seven_affine_pointing_budget (D : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+7).descFactorial 7:ℝ)*((D:ℝ)*(7:ℝ)^(b/7))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b /
          subgroupCountBenchmark (b+7) ≤ K*(2:ℝ)^(-(1/16:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b := by
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 7 D (1/2) (Nat.cast_nonneg D) (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbudget] with b hb
  calc
    _ ≤ ((b+7).descFactorial 7:ℝ)*((D:ℝ)*(2:ℝ)^((1/2:ℝ)*b))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b /
        subgroupCountBenchmark (b+7) := by
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (seven_power_floor_le b)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ ≤ K*(2:ℝ)^(-(1/8:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b := by
      rw [← seven_count_ratio_eq_total]
      norm_num at hb ⊢
      exact hb
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (familyRatio_nonneg ..)
      apply mul_le_mul_of_nonneg_left _ hK
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [Nat.cast_nonneg (α := ℝ) b]

private theorem seven_comparator_pointing_budget :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+7).descFactorial 7:ℝ)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+5) /
          subgroupCountBenchmark (b+7) ≤ K*(2:ℝ)^(-(1/16:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+5) := by
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 2 1 0 (by norm_num) (by norm_num)
  have hshift : Tendsto (fun b : ℕ => b+5) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n,fun b hb => by omega⟩
  refine ⟨K*(6:ℝ)^5,by positivity,?_⟩
  filter_upwards [hshift.eventually hbudget,
    eventually_shifted_pow_le_mul_two_rpow 5 5 (c := 1/8) (by norm_num)] with b hb hp
  replace hp : ((b+5:ℕ):ℝ)^5*(2:ℝ)^(-(1/8:ℝ)*b) ≤ ((5+1:ℕ):ℝ)^5*(2:ℝ)^(-((1/8:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*b/2+-(1/8)*b = -((1/8)/2)*b by ring] at h
  have hfactor : ((b+7).descFactorial 7:ℝ) =
      ((b+5).descFactorial 5:ℝ)*((b+7).descFactorial 2:ℝ) := by
    have h := (Nat.descFactorial_mul_descFactorial (n := b+7) (show 2 ≤ 7 by decide)).symm
    rw [show b+7-2=b+5 by omega, show (7:ℕ)-2=5 by decide] at h
    exact_mod_cast h
  have hsmall : ((b+7).descFactorial 2:ℝ)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+5) /
      subgroupCountBenchmark (b+7) ≤ K*(2:ℝ)^(-(1/8:ℝ)*((b+5:ℕ):ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+5) := by
    rw [← seven_count_ratio_eq_total]
    rw [show b+5+2=b+7 by omega] at hb
    norm_num at hb ⊢
    exact hb
  have hexp : (2:ℝ)^(-(1/8:ℝ)*((b+5:ℕ):ℝ)) ≤ (2:ℝ)^(-(1/8:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have hdesc : ((b+5).descFactorial 5:ℝ) ≤ ((b+5:ℕ):ℝ)^5 := by
    exact_mod_cast Nat.descFactorial_le_pow (b+5) 5
  calc
    _ = ((b+5).descFactorial 5:ℝ)*
        (((b+7).descFactorial 2:ℝ)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+5)/subgroupCountBenchmark (b+7)) := by
      rw [hfactor]
      ring
    _ ≤ ((b+5).descFactorial 5:ℝ)*
        (K*(2:ℝ)^(-(1/8:ℝ)*((b+5:ℕ):ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+5)) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ ≤ K*(((b+5:ℕ):ℝ)^5*(2:ℝ)^(-(1/8:ℝ)*b))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+5) := by
      rw [show ((b+5).descFactorial 5:ℝ)*
        (K*(2:ℝ)^(-(1/8:ℝ)*((b+5:ℕ):ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+5)) =
        K*(((b+5).descFactorial 5:ℝ)*(2:ℝ)^(-(1/8:ℝ)*((b+5:ℕ):ℝ)))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+5) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hdesc hexp (by positivity) (by positivity)) hK) (familyRatio_nonneg ..)
    _ ≤ _ := by
      have hp' : ((b+5:ℕ):ℝ)^5*(2:ℝ)^(-(1/8:ℝ)*b) ≤
          (6:ℝ)^5*(2:ℝ)^(-(1/16:ℝ)*b) := by
        simpa only [Nat.reduceAdd, Nat.cast_ofNat, show (1/8:ℝ)/2=1/16 by norm_num] using hp
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' hK)
        (familyRatio_nonneg ..)).trans_eq (by ring)

theorem seven_additive_quotient_comparison_deletion
    (U : Subgroup (Perm (Fin 7))) (V : Subgroup (Perm (Fin 5))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*7^(b/7)+Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+7) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/16:ℝ)*b)*((fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b+(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+5)) := by
  obtain ⟨A,hA,hleft⟩ := seven_affine_pointing_budget D
  obtain ⟨B,hB,hright⟩ := seven_comparator_pointing_budget
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [hleft,hright] with b ha hb
  have hcount := card_seven_additive_quotient_comparison b U V D (hcomp b)
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) (subgroupCountBenchmark_pos _).le).trans
  push_cast
  rw [mul_add, add_div]
  have ha' : ((b+7).descFactorial 7:ℝ)*((D:ℝ)*(7:ℝ)^(b/7)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b) /
        subgroupCountBenchmark (b+7) ≤ A*(2:ℝ)^(-(1/16:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b := by
    simpa only [mul_assoc] using ha
  apply (add_le_add ha' hb).trans
  rw [mul_add, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (familyRatio_nonneg ..))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (familyRatio_nonneg ..))

theorem seven_additive_quotient_comparison_forward_row
    (U : Subgroup (Perm (Fin 7))) (V : Subgroup (Perm (Fin 5))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*7^(b/7)+Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨K,hK,hrow⟩ := seven_additive_quotient_comparison_deletion U V D hcomp
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 7).eventually hrow, eventually_ge_atTop 14,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (c := 1/128) (by norm_num)]
    with n hn hnge hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-7
  have hnb : b+7 = n := by dsimp [b]; omega
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b+(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+5) ≤ ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
    have hsubset : ({b,b+5} : Finset ℕ) ⊆ Finset.range n := by
      intro m hm
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_range] at hm ⊢
      rcases hm with rfl | rfl <;> omega
    have hp := Finset.sum_le_sum_of_subset_of_nonneg hsubset (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)))
      (fun m _ _ => familyRatio_nonneg m _)
    simpa only [Finset.sum_pair (by omega : b ≠ b+5)] using hp
  have hexp : (2:ℝ)^(-(1/16:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hnb₂ : (n:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast (show n ≤ 2*b by omega)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+7) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hs
    (add_nonneg (familyRatio_nonneg ..) (familyRatio_nonneg ..)) (by positivity)

theorem seven_additive_quotient_comparison_family_forward_row
    (P : Subgroup (Perm (Fin 7)) → Prop)
    (hcomp : ∀ U, P U → ∃ (V : Subgroup (Perm (Fin 5))) (D : ℕ),
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
        D*7^(b/7)+Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ U, P U ∧ ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := {U : Subgroup (Perm (Fin 7)) // P U}
  let : Fintype T := Fintype.ofFinite _
  choose V D hcomp using fun U : T => hcomp U.val U.property
  choose K hK hrow using fun U : T =>
    seven_additive_quotient_comparison_forward_row U.val (V U) (D U) (hcomp U)
  refine ⟨∑ U, K U,Finset.sum_nonneg (fun U _ => hK U),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // ∃ U, P U ∧ ∃ u, InducesLocalAction H u U}
  let Rows (U : T) := {H : Subgroup (Perm (Fin n)) // ∃ u, InducesLocalAction H u U.val}
  let mark (H : Src) : Σ U : T, Rows U :=
    ⟨⟨H.property.choose,H.property.choose_spec.1⟩,H.val,H.property.choose_spec.2⟩
  have hi : Function.Injective mark := fun H J h =>
    Subtype.ext (congrArg (fun x : Σ U : T, Rows U => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ U, (Nat.card (Rows U):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun U _ => hn U)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

def HasNormalCycleSevenAction {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 7)), MulAction.IsPretransitive U (Fin 7) ∧
    (∃ P : Subgroup U, P.Normal ∧ Nat.card P = 7) ∧ ∃ u, InducesLocalAction H u U

theorem normal_cycle_seven_recurrence_of_comparison
    (hcomp : ∀ U : Subgroup (Perm (Fin 7)), MulAction.IsPretransitive U (Fin 7) →
      ∀ P : Subgroup U, P.Normal → Nat.card P = 7 →
      ∃ (V : Subgroup (Perm (Fin 5))) (D : ℕ),
        ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
          D*7^(b/7)+Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasNormalCycleSevenAction ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  let Q (U : Subgroup (Perm (Fin 7))) := MulAction.IsPretransitive U (Fin 7) ∧
    (∃ P : Subgroup U, P.Normal ∧ Nat.card P = 7)
  obtain ⟨K,hK,hrow⟩ := seven_additive_quotient_comparison_family_forward_row Q
    (fun U ⟨hU,P,hP,hs⟩ => hcomp U hU P hP hs)
  refine ⟨K,hK,?_⟩
  filter_upwards [hrow] with n hn
  have hPred : (@HasNormalCycleSevenAction n) =
      (fun H => ∃ U, Q U ∧ ∃ u, InducesLocalAction H u U) := by
    funext H
    apply propext
    simp only [HasNormalCycleSevenAction,Q,and_assoc]
  rwa [hPred]

end Erdos1162
end M941
