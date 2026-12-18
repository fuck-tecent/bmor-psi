import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.WeightedBanach
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section

namespace FullMoment.Affine

open Dwork Filter Topology

abbrev K := ℂ_[3]

def expCoeff (π : K) (n : ℕ) : K := (-π)^n / (n.factorial : K)

def kummerCoeff (π : K) (n : ℕ) : K :=
  expCoeff π n / expCoeff π (2*n) / 4^n

lemma norm_nat_three (n : ℕ) :
    ‖(n : K)‖ = ‖(n : ℚ_[3])‖ := by
  have h : (n : ℂ_[3]) = ((n : ℚ_[3]) : ℂ_[3]) := by
    change (n : ℂ_[3]) = algebraMap ℚ_[3] ℂ_[3] (n : ℚ_[3])
    rw [map_natCast]
  rw [h, PadicComplex.norm_extends']

lemma norm_factorial_three (n : ℕ) :
    ‖(n.factorial : K)‖ = ((3 : ℝ)^(multiplicity 3 n.factorial))⁻¹ := by
  rw [norm_nat_three, Padic.norm_eq_zpow_neg_valuation
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), Padic.valuation_natCast]
  simp

lemma digit_bound_three (n : ℕ) :
    3^((Nat.digits 3 n).sum) ≤ (3 * (n+1))^2 := by
  have hd : (Nat.digits 3 n).sum ≤ (Nat.digits 3 n).length * 2 := by
    simpa using List.sum_le_length_nsmul (Nat.digits 3 n) 2
      (fun _ ha => Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 3) ha))
  refine (Nat.pow_le_pow_right (by decide : 0 < 3) hd).trans ?_
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  by_cases hn : n = 0
  · simp [hn]
  exact (Nat.base_pow_length_digits_le 3 n (by decide) hn).trans
    (Nat.mul_le_mul_left _ (Nat.le_succ _))

variable {π : K}

lemma pi_ne (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) : π ≠ 0 := by
  intro h
  norm_num [h] at hπ

lemma expCoeff_ne (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (n : ℕ) : expCoeff π n ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (pi_ne hπ)))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

lemma expCoeff_inv_sq (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (n : ℕ) :
    ‖(expCoeff π n)⁻¹‖^2 =
      (3 : ℝ)^(n - 2 * multiplicity 3 n.factorial) := by
  have ht : 2 * multiplicity 3 n.factorial ≤ n := by
    have := Nat.Prime.sub_one_mul_multiplicity_factorial (n := n) (by decide : Nat.Prime 3)
    omega
  rw [expCoeff, norm_inv, norm_div, norm_pow, norm_neg, norm_factorial_three,
    inv_div, div_pow, ← pow_mul, Nat.mul_comm n, pow_mul, hπ]
  rw [inv_pow, inv_pow, inv_div_inv, ← pow_mul, Nat.mul_comm _ 2,
    pow_sub₀ _ (by norm_num) ht, div_eq_mul_inv]

lemma expCoeff_norm_le (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (n : ℕ) :
    ‖expCoeff π n‖ ≤ 1 := by
  have h : 1 ≤ ‖(expCoeff π n)⁻¹‖^2 := by
    rw [expCoeff_inv_sq hπ]
    exact one_le_pow₀ (by norm_num)
  have h' : 1 ≤ ‖(expCoeff π n)⁻¹‖ := by nlinarith [norm_nonneg ((expCoeff π n)⁻¹)]
  rw [norm_inv] at h'
  exact (one_le_inv₀ (norm_pos_iff.mpr (expCoeff_ne hπ n))).mp h'

lemma expCoeff_inv_norm_le (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (n : ℕ) :
    ‖(expCoeff π n)⁻¹‖ ≤ 3 * ((n:ℝ)+1) := by
  have ht : n - 2 * multiplicity 3 n.factorial ≤ (Nat.digits 3 n).sum := by
    have := Nat.Prime.sub_one_mul_multiplicity_factorial (n := n) (by decide : Nat.Prime 3)
    omega
  apply le_of_sq_le_sq _ (by positivity)
  rw [expCoeff_inv_sq hπ]
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 3) ht).trans (digit_bound_three n)

lemma norm_four : ‖(4 : K)‖ = 1 := by
  rw [← Nat.cast_ofNat (n:=4), norm_nat_three]
  exact Padic.norm_natCast_eq_one_iff.mpr (by decide)

lemma kummerCoeff_ne (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (n : ℕ) : kummerCoeff π n ≠ 0 :=
  div_ne_zero (div_ne_zero (expCoeff_ne hπ n) (expCoeff_ne hπ _)) (pow_ne_zero _ (by norm_num))

lemma kummerCoeff_norm_le (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (n : ℕ) :
    ‖kummerCoeff π n‖ ≤ 6 * ((n:ℝ)+1) := by
  rw [kummerCoeff, norm_div, norm_pow, norm_four, one_pow, div_one,
    div_eq_mul_inv, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (expCoeff_norm_le hπ n)).trans ?_
  refine (expCoeff_inv_norm_le hπ _).trans ?_
  push_cast
  linarith

lemma kummerCoeff_inv_norm_le (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (n : ℕ) :
    ‖(kummerCoeff π n)⁻¹‖ ≤ 3 * ((n:ℝ)+1) := by
  rw [kummerCoeff, norm_inv, norm_div, norm_pow, norm_four, one_pow, div_one,
    norm_div, inv_div, div_eq_mul_inv, ← norm_inv]
  exact (mul_le_of_le_one_left (norm_nonneg _) (expCoeff_norm_le hπ _)).trans
    (expCoeff_inv_norm_le hπ n)

lemma expCoeff_succ (π : K) (n : ℕ) :
    expCoeff π (n+1) = -π * expCoeff π n / ((n+1 : ℕ) : K) := by
  simp only [expCoeff, pow_succ, Nat.factorial_succ, Nat.cast_mul]
  ring

lemma kummerCoeff_succ (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (n : ℕ) :
    π * kummerCoeff π (n+1) = -(n + (1:K)/2) * kummerCoeff π n := by
  have hp := pi_ne hπ
  have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hn' : ((2*n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hn'' : ((2*n + 1 + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hc := expCoeff_ne hπ (2*n)
  rw [kummerCoeff, kummerCoeff, expCoeff_succ, show 2*(n+1) = 2*n+1+1 by omega,
    expCoeff_succ, expCoeff_succ, pow_succ]
  field_simp
  push_cast
  <;> ring

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Dwork Filter Topology

variable {I : Type} {d : I → ℕ} {f g : I → K}

def OC (d : I → ℕ) (f : I → K) : Prop :=
  ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 ≤ C ∧ ∀ i, ‖f i‖ ≤ C * ρ^(d i)

lemma OC.of_weighted {R : ℝ} (hR : 1 < R)
    (x : WeightedC0 3 I (fun i => ⟨R^(d i), pow_pos (by linarith : 0 < R) _⟩)) :
    OC d x := by
  have hR' : 0 < R := by linarith
  refine ⟨R⁻¹, ‖x‖, by positivity, inv_lt_one_of_one_lt₀ hR, norm_nonneg _, fun i => ?_⟩
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact WeightedC0.term_le_norm x i

lemma OC.to_weighted (hf : OC d f) (hd : Tendsto d cofinite atTop) :
    ∃ R : ℝ, ∃ hR : 1 < R,
      ∃ x : WeightedC0 3 I (fun i => ⟨R^(d i), pow_pos (by linarith : 0 < R) _⟩),
        ∀ i, x i = f i := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  obtain ⟨R,hR,hRρ⟩ := exists_between ((one_lt_inv₀ hρ).mpr hρ1)
  have hR' : 0 < R := by linarith
  have hρR : ρ * R < 1 := by
    rw [mul_comm]
    rw [← one_div] at hRρ
    exact (lt_div_iff₀ hρ).mp hRρ
  refine ⟨R,hR,⟨f,?_⟩,fun _ => rfl⟩
  have he := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hρR).comp hd).const_mul C
  rw [mul_zero] at he
  refine squeeze_zero (fun i => by dsimp; positivity) ?_ he
  intro i
  change ‖f i‖ * R^(d i) ≤ C * (ρ * R)^(d i)
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf i) (by positivity)

lemma OC.add (hf : OC d f) (hg : OC d g) : OC d (fun i => f i + g i) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  obtain ⟨σ,D,hσ,hσ1,hD,hg⟩ := hg
  refine ⟨max ρ σ,C+D,lt_max_of_lt_left hρ,max_lt hρ1 hσ1,by positivity,fun i => ?_⟩
  rw [add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((hf i).trans ?_) ((hg i).trans ?_))
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

lemma OC.neg (hf : OC d f) : OC d (fun i => -f i) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  exact ⟨ρ,C,hρ,hρ1,hC,fun i => by rw [norm_neg]; exact hf i⟩

lemma OC.sub (hf : OC d f) (hg : OC d g) : OC d (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma OC.diag (hf : OC d f) (a : I → K) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ i, ‖a i‖ ≤ B * ((d i : ℝ) + 1)) : OC d (fun i => a i * f i) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  obtain ⟨σ,hρσ,hσ1⟩ := exists_between hρ1
  have hσ := hρ.trans hρσ
  let q := ρ/σ
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q < 1 := (div_lt_one hσ).mpr hρσ
  have hu : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * q^n) atTop (𝓝 0) := by
    simp_rw [add_mul, one_mul]
    simpa using (tendsto_self_mul_const_pow_of_lt_one hq.le hq1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1)
  obtain ⟨D,hup⟩ := hu.bddAbove_range
  have hD (n : ℕ) : ((n : ℝ) + 1) * q^n ≤ D := hup (Set.mem_range_self n)
  have hD' : 0 ≤ D := zero_le_one.trans (by simpa using hD 0)
  refine ⟨σ,B*C*D,hσ,hσ1,by positivity,fun i => ?_⟩
  rw [norm_mul]
  refine (mul_le_mul (ha i) (hf i) (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = B*C*(((d i:ℝ)+1)*q^(d i)) * σ^(d i) := by
      unfold q
      rw [div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD _) (by positivity))
      (by positivity)

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Dwork Filter Topology

variable {I : Type}

abbrev Pair (I : Type) := I × ℕ × ℕ
abbrev Row (I : Type) := Pair I → K

def pairDeg (d : I → ℕ) (z : Pair I) := d z.1 + z.2.1 + z.2.2

def along (z : Pair I) (k : ℕ) : Pair I := (z.1, z.2.1 + k, z.2.2 + k)
def tailD (g : Row I) : Row I := fun z => ∑' k, g (along z k)

variable {d : I → ℕ} {f g : Row I}

lemma pairDeg_along (d : I → ℕ) (z : Pair I) (k : ℕ) :
    pairDeg d (along z k) = pairDeg d z + 2*k := by
  simp only [pairDeg, along]
  omega

lemma OC.along_sum (hg : OC (pairDeg d) g) (z : Pair I) :
    Summable (fun k => g (along z k)) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hg⟩ := hg
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ.le hρ1).mul_left C)
  intro k
  refine (hg _).trans ?_
  rw [pairDeg_along]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hρ.le hρ1.le (by omega)) hC

lemma OC.tailD (hg : OC (pairDeg d) g) : OC (pairDeg d) (tailD g) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hg⟩ := hg
  refine ⟨ρ,C,hρ,hρ1,hC,fun z => ?_⟩
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
  intro k
  refine (hg _).trans ?_
  rw [pairDeg_along]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ1.le (by omega)) hC

lemma tailD_succ (hg : OC (pairDeg d) g) (i : I) (a b : ℕ) :
    tailD g (i,a,b) = g (i,a,b) + tailD g (i,a+1,b+1) := by
  unfold tailD
  rw [(hg.along_sum _).tsum_eq_zero_add]
  congr 1
  refine tsum_congr fun n => ?_
  simp [along, add_comm, add_left_comm]

lemma OC.select {f' : I → K} (hf : OC d f') {J : Type} {e : J → ℕ} (u : J → I)
    (k : ℕ) (h : ∀ j, e j ≤ d (u j) + k) :
    OC e (fun j => f' (u j)) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  refine ⟨ρ,C / ρ^k,hρ,hρ1,by positivity,fun j => (hf _).trans ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ1.le (h j)) hC

lemma OC.zero_if {J : Type} {e : J → ℕ} {a : J → K} (ha : OC e a)
    (P : J → Prop) [DecidablePred P] : OC e (fun i => if P i then 0 else a i) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,ha⟩ := ha
  refine ⟨ρ,C,hρ,hρ1,hC,fun j => ?_⟩
  dsimp only
  split
  · rw [norm_zero]
    positivity
  exact ha j

def vd (f : Row I) : Row I := fun z =>
  (if z.2.1 = 0 then 0 else f (z.1,z.2.1-1,z.2.2)) - f (z.1,z.2.1,z.2.2+1)

def yd (f : Row I) : Row I := fun z =>
  f z - (if z.2.1 = 0 ∨ z.2.2 = 0 then 0 else f (z.1,z.2.1-1,z.2.2-1))

def vsol (g : Row I) : Row I := fun z => tailD g (z.1,z.2.1+1,z.2.2)
def ysol (g : Row I) : Row I := fun z => -tailD g (z.1,z.2.1+1,z.2.2+1)

lemma OC.vd (hf : OC (pairDeg d) f) : OC (pairDeg d) (vd f) := by
  exact ((hf.select (e := pairDeg d) (fun z => (z.1,z.2.1-1,z.2.2)) 1
    (by intro z; simp only [pairDeg]; omega)).zero_if (fun z => z.2.1 = 0)).sub
    (hf.select (e := pairDeg d) (fun z => (z.1,z.2.1,z.2.2+1)) 0
      (by intro z; simp only [pairDeg]; omega))

lemma OC.yd (hf : OC (pairDeg d) f) : OC (pairDeg d) (yd f) := by
  exact hf.sub ((hf.select (e := pairDeg d) (fun z => (z.1,z.2.1-1,z.2.2-1)) 2
    (by intro z; simp only [pairDeg]; omega)).zero_if (fun z => z.2.1 = 0 ∨ z.2.2 = 0))

lemma OC.vsol (hg : OC (pairDeg d) g) : OC (pairDeg d) (vsol g) :=
  hg.tailD.select (e := pairDeg d) (fun z => (z.1,z.2.1+1,z.2.2)) 0 (by intro z; simp only [pairDeg]; omega)

lemma OC.ysol (hg : OC (pairDeg d) g) : OC (pairDeg d) (ysol g) :=
  (hg.tailD.select (e := pairDeg d) (fun z => (z.1,z.2.1+1,z.2.2+1)) 0
    (by intro z; simp only [pairDeg]; omega)).neg

lemma vsol_vd (hf : OC (pairDeg d) f) : vsol (vd f) = f := by
  funext z
  obtain ⟨i,a,b⟩ := z
  have he (k : ℕ) : vd f (along (i,a+1,b) k) =
      f (along (i,a,b) k) - f (along (i,a+1,b+1) k) := by
    unfold along vd
    dsimp only
    rw [ite_eq_right (by omega : ¬ (a+1+k = 0)), show a+1+k-1 = a+k by omega,
      show b+k+1 = b+1+k by omega]
  change (∑' k, vd f (along (i,a+1,b) k)) = f (i,a,b)
  simp_rw [he]
  rw [Summable.tsum_sub (hf.along_sum _) (hf.along_sum _)]
  exact sub_eq_of_eq_add (tailD_succ hf i a b)

lemma ysol_yd (hf : OC (pairDeg d) f) : ysol (yd f) = f := by
  funext z
  obtain ⟨i,a,b⟩ := z
  have he (k : ℕ) : yd f (along (i,a+1,b+1) k) =
      f (along (i,a+1,b+1) k) - f (along (i,a,b) k) := by
    unfold along yd
    dsimp only
    rw [ite_eq_right (by omega : ¬ (a+1+k = 0 ∨ b+1+k = 0)), show a+1+k-1 = a+k by omega, show b+1+k-1 = b+k by omega]
  change -(∑' k, yd f (along (i,a+1,b+1) k)) = f (i,a,b)
  simp_rw [he]
  rw [Summable.tsum_sub (hf.along_sum _) (hf.along_sum _), neg_sub]
  exact sub_eq_of_eq_add (tailD_succ hf i a b)

lemma vd_zero (hf : OC (pairDeg d) f) (i : I) (b : ℕ) :
    tailD (vd f) (i,0,b) = 0 := by
  rw [tailD_succ hf.vd]
  have hv : tailD (vd f) (i,1,b+1) = f (i,0,b+1) :=
    congrFun (vsol_vd hf) (i,0,b+1)
  rw [hv]
  simp [vd]

lemma yd_zero (hf : OC (pairDeg d) f) (i : I) (a b : ℕ) (h : a = 0 ∨ b = 0) :
    tailD (yd f) (i,a,b) = 0 := by
  rw [tailD_succ hf.yd]
  have hv : -tailD (yd f) (i,a+1,b+1) = f (i,a,b) :=
    congrFun (ysol_yd hf) (i,a,b)
  rw [neg_eq_iff_eq_neg.mp hv]
  simp [yd, h]

lemma vd_vsol (hg : OC (pairDeg d) g) (h : ∀ i b, tailD g (i,0,b) = 0) :
    vd (vsol g) = g := by
  funext z
  obtain ⟨i,a,b⟩ := z
  have he := tailD_succ hg i a b
  simp only [vd, vsol]
  cases a with
  | zero => rw [ite_eq_left rfl, ← h i b]; exact sub_eq_of_eq_add he
  | succ a =>
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
    exact sub_eq_of_eq_add he

lemma yd_ysol (hg : OC (pairDeg d) g)
    (h : ∀ i a b, a = 0 ∨ b = 0 → tailD g (i,a,b) = 0) :
    yd (ysol g) = g := by
  funext z
  obtain ⟨i,a,b⟩ := z
  have he := tailD_succ hg i a b
  simp only [yd, ysol]
  by_cases hab : a = 0 ∨ b = 0
  · rw [ite_eq_left hab, sub_zero, neg_eq_iff_add_eq_zero]
    rw [add_comm, ← he, h i a b hab]
  · rw [ite_eq_right hab, Nat.sub_add_cancel (by omega : 1 ≤ a),
      Nat.sub_add_cancel (by omega : 1 ≤ b), neg_sub_neg]
    exact sub_eq_of_eq_add he

theorem vd_exact (hg : OC (pairDeg d) g) :
    (∃ f, OC (pairDeg d) f ∧ vd f = g) ↔ ∀ i b, tailD g (i,0,b) = 0 := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact vd_zero hf
  exact fun h => ⟨vsol g,hg.vsol,vd_vsol hg h⟩

theorem yd_exact (hg : OC (pairDeg d) g) :
    (∃ f, OC (pairDeg d) f ∧ yd f = g) ↔
      ∀ i a b, a = 0 ∨ b = 0 → tailD g (i,a,b) = 0 := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact yd_zero hf
  exact fun h => ⟨ysol g,hg.ysol,yd_ysol hg h⟩

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Dwork Filter Topology

variable {I : Type} {d e : I → ℕ} {f g : I → K}

def LinearBound (c : ℕ → K) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖c n‖ ≤ B * ((n:ℝ)+1)

lemma LinearBound.shift {c : ℕ → K} (hc : LinearBound c) (x : K) (m : ℕ) :
    LinearBound (fun n => x * c (n+m)) := by
  obtain ⟨B,hB,hc⟩ := hc
  refine ⟨‖x‖ * B * ((m:ℝ)+1), by positivity, fun n => ?_⟩
  rw [norm_mul, mul_assoc (‖x‖*B), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hc _).trans ?_) (norm_nonneg _)
  gcongr
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) m]

def Scale (e : I → ℕ) (c : ℕ → K) (f : I → K) : I → K := fun i => c (e i) * f i

lemma OC.scale (hf : OC d f) {c : ℕ → K} (hc : LinearBound c)
    (he : ∀ i, e i ≤ d i) : OC d (Scale e c f) := by
  obtain ⟨B,hB,hc⟩ := hc
  refine hf.diag (fun i => c (e i)) hB (fun i => (hc _).trans ?_)
  gcongr
  exact he _

structure Regular (c : ℕ → K) : Prop where
  ne : ∀ n, c n ≠ 0
  bound : LinearBound c
  inv : LinearBound (fun n => (c n)⁻¹)

namespace Regular
variable {c : ℕ → K}

lemma flip (hc : Regular c) : Regular (fun n => (c n)⁻¹) :=
  ⟨fun n => inv_ne_zero (hc.ne n),hc.inv,by simpa using hc.bound⟩

lemma shift (hc : Regular c) {x : K} (hx : x ≠ 0) (m : ℕ) :
    Regular (fun n => x * c (n+m)) :=
  ⟨fun n => mul_ne_zero hx (hc.ne _),hc.bound.shift x m,by
    simpa only [mul_inv] using hc.inv.shift x⁻¹ m⟩

lemma scale_inj (hc : Regular c) (eq : Scale e c f = Scale e c g) : f = g :=
  funext fun i => mul_left_cancel₀ (hc.ne (e i)) (congrFun eq i)

lemma scale_iff (hc : Regular c) (he : ∀ i, e i ≤ d i) :
    OC d (Scale e c f) ↔ OC d f := by
  refine ⟨fun h => ?_, fun h => h.scale hc.bound he⟩
  have h' := h.scale hc.inv he
  have hh : Scale e (fun n => (c n)⁻¹) (Scale e c f) = f :=
    funext fun i => inv_mul_cancel_left₀ (hc.ne (e i)) (f i)
  exact hh ▸ h'

lemma exists_scale (hc : Regular c) (he : ∀ i, e i ≤ d i) (hg : OC d g) :
    ∃ f, OC d f ∧ Scale e c f = g := by
  refine ⟨_,hg.scale hc.inv he,?_⟩
  funext i
  exact mul_inv_cancel_left₀ (hc.ne _) _

end Regular

variable {π : K}

lemma exp_regular (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) : Regular (expCoeff π) := by
  refine ⟨expCoeff_ne hπ,⟨1,zero_le_one,fun n => (expCoeff_norm_le hπ n).trans ?_⟩,
    ⟨3,by norm_num,expCoeff_inv_norm_le hπ⟩⟩
  rw [one_mul]
  exact le_add_of_nonneg_left (by positivity)

lemma kummer_regular (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) : Regular (kummerCoeff π) :=
  ⟨kummerCoeff_ne hπ,⟨6,by norm_num,kummerCoeff_norm_le hπ⟩,
    ⟨3,by norm_num,kummerCoeff_inv_norm_le hπ⟩⟩

section Conjugation
variable {c b : ℕ → K}
variable {A T : (I → K) → (I → K)}
variable {P : (I → K) → Prop}

lemma conj_preserve (hc : Regular c) (hb : Regular b) (he : ∀ i, e i ≤ d i)
    (h : ∀ f, Scale e c (A f) = T (Scale e b f))
    (ht : ∀ {f}, OC d f → OC d (T f))
    (hf : OC d f) : OC d (A f) := by
  rw [← hc.scale_iff he,h]
  exact ht (hf.scale hb.bound he)

lemma conj_inj (_hc : Regular c) (hb : Regular b) (he : ∀ i, e i ≤ d i)
    (h : ∀ f, Scale e c (A f) = T (Scale e b f))
    (ht : ∀ {f g}, OC d f → OC d g → T f = T g → f = g)
    (hf : OC d f) (hg : OC d g) (eq : A f = A g) : f = g := by
  apply hb.scale_inj (e := e)
  apply ht (hf.scale hb.bound he) (hg.scale hb.bound he)
  rw [← h, ← h, eq]

lemma conj_exact (hc : Regular c) (hb : Regular b) (he : ∀ i, e i ≤ d i)
    (h : ∀ f, Scale e c (A f) = T (Scale e b f))
    (ht : ∀ {g}, OC d g → ((∃ f, OC d f ∧ T f = g) ↔ P g))
    (hg : OC d g) : (∃ f, OC d f ∧ A f = g) ↔ P (Scale e c g) := by
  rw [← ht (hg.scale hc.bound he)]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_,hf.scale hb.bound he,(h f).symm⟩
  rintro ⟨u,hu,eu⟩
  obtain ⟨f,hf,rfl⟩ := hb.exists_scale he hu
  exact ⟨f,hf,hc.scale_inj ((h f).trans eu)⟩

end Conjugation

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

variable {I : Type} {d : I → ℕ} {f g : Row I} {π : K}

def lastIdx (z : Pair I) : ℕ := z.2.2

lemma lastIdx_le (d : I → ℕ) (z : Pair I) : lastIdx z ≤ pairDeg d z := by
  simp [pairDeg, lastIdx]

def rawY (π : K) (f : Row I) : Row I := fun z =>
  ((z.2.2 : K) + 1/2) * f z +
    if z.2.1 = 0 ∨ z.2.2 = 0 then 0 else π * f (z.1,z.2.1-1,z.2.2-1)

def rawV (π : K) (f : Row I) : Row I := fun z =>
  ((z.2.2 + 1 : ℕ) : K) * f (z.1,z.2.1,z.2.2+1) +
    if z.2.1 = 0 then 0 else π * f (z.1,z.2.1-1,z.2.2)

def yIn (π : K) (n : ℕ) := -π * kummerCoeff π (n+1)
def vIn (π : K) (n : ℕ) := (expCoeff π n)⁻¹
def vOut (π : K) (n : ℕ) := (π * expCoeff π n)⁻¹

lemma yIn_regular (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) : Regular (yIn π) :=
  (kummer_regular hπ).shift (neg_ne_zero.mpr (pi_ne hπ)) 1

lemma vIn_regular (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) : Regular (vIn π) :=
  (exp_regular hπ).flip

lemma vOut_regular (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) : Regular (vOut π) :=
  ((exp_regular hπ).shift (pi_ne hπ) 0).flip

lemma yIn_eq (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (n : ℕ) :
    yIn π n = ((n:K)+1/2) * kummerCoeff π n := by
  rw [yIn,neg_mul,kummerCoeff_succ hπ,neg_mul,neg_neg]

lemma rawY_conj (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (f : Row I) :
    Scale lastIdx (kummerCoeff π) (rawY π f) = yd (Scale lastIdx (yIn π) f) := by
  funext z
  obtain ⟨i,a,b⟩ := z
  simp only [Scale, lastIdx, rawY, yd, yIn_eq hπ b]
  by_cases hab : a = 0 ∨ b = 0
  · rw [ite_eq_left hab,ite_eq_left hab]
    ring
  rw [ite_eq_right hab,ite_eq_right hab,yIn,Nat.sub_add_cancel (by omega : 1 ≤ b)]
  ring

lemma rawV_conj (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (f : Row I) :
    Scale lastIdx (vOut π) (rawV π f) = vd (Scale lastIdx (vIn π) f) := by
  funext z
  obtain ⟨i,a,b⟩ := z
  have hp := pi_ne hπ
  have hc := expCoeff_ne hπ b
  have hn : ((b+1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  simp only [Scale, lastIdx, rawV, vd, vOut, vIn, expCoeff_succ]
  by_cases ha : a = 0
  · rw [ite_eq_left ha,ite_eq_left ha]
    field_simp
    ring
  rw [ite_eq_right ha,ite_eq_right ha]
  field_simp
  ring

lemma vd_inj (hf : OC (pairDeg d) f) (hg : OC (pairDeg d) g) (he : vd f = vd g) :
    f = g := by
  rw [← vsol_vd hf,← vsol_vd hg,he]

lemma yd_inj (hf : OC (pairDeg d) f) (hg : OC (pairDeg d) g) (he : yd f = yd g) :
    f = g := by
  rw [← ysol_yd hf,← ysol_yd hg,he]

lemma OC.rawY (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hf : OC (pairDeg d) f) :
    OC (pairDeg d) (rawY π f) :=
  conj_preserve (kummer_regular hπ) (yIn_regular hπ) (lastIdx_le d)
    (rawY_conj hπ) OC.yd hf

lemma OC.rawV (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hf : OC (pairDeg d) f) :
    OC (pairDeg d) (rawV π f) :=
  conj_preserve (vOut_regular hπ) (vIn_regular hπ) (lastIdx_le d)
    (rawV_conj hπ) OC.vd hf

theorem rawY_inj (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hf : OC (pairDeg d) f)
    (hg : OC (pairDeg d) g) (he : rawY π f = rawY π g) : f = g :=
  conj_inj (kummer_regular hπ) (yIn_regular hπ) (lastIdx_le d)
    (rawY_conj hπ) yd_inj hf hg he

theorem rawV_inj (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hf : OC (pairDeg d) f)
    (hg : OC (pairDeg d) g) (he : rawV π f = rawV π g) : f = g :=
  conj_inj (vOut_regular hπ) (vIn_regular hπ) (lastIdx_le d)
    (rawV_conj hπ) vd_inj hf hg he

theorem rawY_exact (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hg : OC (pairDeg d) g) :
    (∃ f, OC (pairDeg d) f ∧ rawY π f = g) ↔
      ∀ i a b, a = 0 ∨ b = 0 → tailD (Scale lastIdx (kummerCoeff π) g) (i,a,b) = 0 :=
  conj_exact (P := fun u => ∀ i a b, a = 0 ∨ b = 0 → tailD u (i,a,b) = 0)
    (kummer_regular hπ) (yIn_regular hπ) (lastIdx_le d)
    (rawY_conj hπ) yd_exact hg

theorem rawV_exact (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hg : OC (pairDeg d) g) :
    (∃ f, OC (pairDeg d) f ∧ rawV π f = g) ↔
      ∀ i b, tailD (Scale lastIdx (vOut π) g) (i,0,b) = 0 :=
  conj_exact (P := fun u => ∀ i b, tailD u (i,0,b) = 0)
    (vOut_regular hπ) (vIn_regular hπ) (lastIdx_le d)
    (rawV_conj hπ) vd_exact hg

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

abbrev Line (I : Type) := I × ℕ → K

variable {I : Type} {d : I → ℕ} {f g : Line I} {π : K}

def lineDeg (d : I → ℕ) (z : I × ℕ) := d z.1 + z.2

lemma lineDeg_le (d : I → ℕ) (z : I × ℕ) : z.2 ≤ lineDeg d z :=
  Nat.le_add_left _ _

def tailL (g : Line I) : Line I := fun z => ∑' k : ℕ, g (z.1,z.2+k)

lemma OC.line_sum (hg : OC (lineDeg d) g) (i : I) (n : ℕ) :
    Summable (fun k : ℕ => g (i,n+k)) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hg⟩ := hg
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ.le hρ1).mul_left C)
  intro k
  refine (hg _).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hρ.le hρ1.le (by simp only [lineDeg]; omega)) hC

lemma OC.tailL (hg : OC (lineDeg d) g) : OC (lineDeg d) (tailL g) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hg⟩ := hg
  refine ⟨ρ,C,hρ,hρ1,hC,fun z => ?_⟩
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
  intro k
  refine (hg _).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hρ.le hρ1.le (by simp only [lineDeg]; omega)) hC

lemma tailL_succ (hg : OC (lineDeg d) g) (i : I) (n : ℕ) :
    tailL g (i,n) = g (i,n) + tailL g (i,n+1) := by
  unfold tailL
  rw [(hg.line_sum _ _).tsum_eq_zero_add]
  congr 1
  refine tsum_congr fun k => ?_
  rw [show n+(k+1) = n+1+k by omega]

def zd (f : Line I) : Line I := fun z =>
  f z - (if z.2 = 0 then 0 else f (z.1,z.2-1))

def zsol (g : Line I) : Line I := fun z => -tailL g (z.1,z.2+1)

lemma OC.zd (hf : OC (lineDeg d) f) : OC (lineDeg d) (zd f) := by
  exact hf.sub ((hf.select (e := lineDeg d) (fun z => (z.1,z.2-1)) 1
    (by intro z; simp only [lineDeg]; omega)).zero_if (fun z => z.2 = 0))

lemma OC.zsol (hg : OC (lineDeg d) g) : OC (lineDeg d) (zsol g) :=
  (hg.tailL.select (e := lineDeg d) (fun z => (z.1,z.2+1)) 0
    (by intro z; simp only [lineDeg]; omega)).neg

lemma zsol_zd (hf : OC (lineDeg d) f) : zsol (zd f) = f := by
  funext z
  obtain ⟨i,n⟩ := z
  have he (k : ℕ) : zd f (i,n+1+k) = f (i,n+1+k) - f (i,n+k) := by
    simp only [zd]
    rw [ite_eq_right (by omega : ¬ (n+1+k = 0)),show n+1+k-1 = n+k by omega]
  change -(∑' k, zd f (i,n+1+k)) = f (i,n)
  simp_rw [he]
  rw [Summable.tsum_sub (hf.line_sum _ _) (hf.line_sum _ _), neg_sub]
  exact sub_eq_of_eq_add (tailL_succ hf i n)

lemma zd_inj (hf : OC (lineDeg d) f) (hg : OC (lineDeg d) g) (he : zd f = zd g) :
    f = g := by
  rw [← zsol_zd hf,← zsol_zd hg,he]

lemma zd_zero (hf : OC (lineDeg d) f) (i : I) :
    tailL (zd f) (i,0) = 0 := by
  rw [tailL_succ hf.zd]
  have hv : -tailL (zd f) (i,1) = f (i,0) :=
    congrFun (zsol_zd hf) (i,0)
  rw [neg_eq_iff_eq_neg.mp hv]
  simp [zd]

lemma zd_zsol (hg : OC (lineDeg d) g)
    (h : ∀ i, tailL g (i,0) = 0) : zd (zsol g) = g := by
  funext z
  obtain ⟨i,n⟩ := z
  have he := tailL_succ hg i n
  simp only [zd,zsol]
  by_cases hn : n = 0
  · rw [ite_eq_left hn, sub_zero, neg_eq_iff_add_eq_zero]
    rw [add_comm, ← he, hn, h i]
  · rw [ite_eq_right hn, Nat.sub_add_cancel (by omega : 1 ≤ n),neg_sub_neg]
    exact sub_eq_of_eq_add he

theorem zd_exact (hg : OC (lineDeg d) g) :
    (∃ f, OC (lineDeg d) f ∧ zd f = g) ↔ ∀ i, tailL g (i,0) = 0 := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact zd_zero hf
  exact fun h => ⟨zsol g,hg.zsol,zd_zsol hg h⟩

def rawZ (π : K) (f : Line I) : Line I := fun z =>
  ((z.2:K) + 1/2) * f z + (if z.2 = 0 then 0 else π * f (z.1,z.2-1))

lemma rawZ_conj (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (f : Line I) :
    Scale Prod.snd (kummerCoeff π) (rawZ π f) = zd (Scale Prod.snd (yIn π) f) := by
  funext z
  obtain ⟨i,b⟩ := z
  simp only [Scale, rawZ, zd, yIn_eq hπ b]
  by_cases hb : b = 0
  · rw [ite_eq_left hb,ite_eq_left hb]
    ring
  rw [ite_eq_right hb,ite_eq_right hb,yIn,Nat.sub_add_cancel (by omega : 1 ≤ b)]
  ring

lemma OC.rawZ (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hf : OC (lineDeg d) f) :
    OC (lineDeg d) (rawZ π f) :=
  conj_preserve (kummer_regular hπ) (yIn_regular hπ) (lineDeg_le d)
    (rawZ_conj hπ) OC.zd hf

theorem rawZ_inj (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hf : OC (lineDeg d) f)
    (hg : OC (lineDeg d) g) (he : rawZ π f = rawZ π g) : f = g :=
  conj_inj (kummer_regular hπ) (yIn_regular hπ) (lineDeg_le d)
    (rawZ_conj hπ) zd_inj hf hg he

theorem rawZ_exact (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hg : OC (lineDeg d) g) :
    (∃ f, OC (lineDeg d) f ∧ rawZ π f = g) ↔
      ∀ i, tailL (Scale Prod.snd (kummerCoeff π) g) (i,0) = 0 :=
  conj_exact (P := fun u => ∀ i, tailL u (i,0) = 0)
    (kummer_regular hπ) (yIn_regular hπ) (lineDeg_le d)
    (rawZ_conj hπ) zd_exact hg

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

variable {I : Type} {d : I → ℕ} {f g : Line I}

lemma norm_nat_inv (n : ℕ) :
    ‖((n : K)⁻¹)‖ ≤ (n:ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  rw [norm_inv,norm_nat_three,
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn),Padic.valuation_natCast]
  have hm := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (pow_multiplicity_dvd 3 n)
  simp
  exact_mod_cast hm

lemma regular_succ : Regular (fun n : ℕ => -((n+1:ℕ) : K)) := by
  refine ⟨fun n => neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)),
    ⟨1,zero_le_one,fun n => ?_⟩,⟨1,zero_le_one,fun n => ?_⟩⟩
  · rw [one_mul,norm_neg]
    exact (IsUltrametricDist.norm_natCast_le_one K (n+1)).trans
      (le_add_of_nonneg_left (by positivity))
  dsimp only
  rw [one_mul,inv_neg,norm_neg]
  simpa only [Nat.cast_add,Nat.cast_one] using norm_nat_inv (n+1)

def ppDer (f : Line I) : Line I := fun z =>
  -(z.2 : K) * f (z.1,z.2-1)

def ppSol (g : Line I) : Line I := fun z =>
  (-((z.2+1:ℕ) : K))⁻¹ * g (z.1,z.2+1)

lemma OC.ppDer (hf : OC (lineDeg d) f) : OC (lineDeg d) (ppDer f) := by
  have hc : LinearBound (fun n : ℕ => -(n : K)) := by
    refine ⟨1,zero_le_one,fun n => ?_⟩
    rw [one_mul,norm_neg]
    exact (IsUltrametricDist.norm_natCast_le_one K n).trans
      (le_add_of_nonneg_left (by positivity))
  change OC (lineDeg d) (Scale Prod.snd (fun n : ℕ => -(n : K)) (fun z => f (z.1,z.2-1)))
  exact (hf.select (e := lineDeg d) (fun z => (z.1,z.2-1)) 1
    (by intro z; simp only [lineDeg]; omega)).scale (e := Prod.snd) hc (lineDeg_le d)

lemma OC.ppSol (hg : OC (lineDeg d) g) : OC (lineDeg d) (ppSol g) := by
  change OC (lineDeg d) (Scale Prod.snd (fun n : ℕ => (-((n+1:ℕ):K))⁻¹) (fun z => g (z.1,z.2+1)))
  exact (hg.select (e := lineDeg d) (fun z => (z.1,z.2+1)) 0
    (by intro z; simp only [lineDeg]; omega)).scale (e := Prod.snd) regular_succ.inv (lineDeg_le d)

lemma ppSol_der (f : Line I) : ppSol (ppDer f) = f := by
  funext z
  obtain ⟨i,n⟩ := z
  exact inv_mul_cancel_left₀ (regular_succ.ne n) (f (i,n))

lemma ppDer_inj (he : ppDer f = ppDer g) : f = g := by
  rw [← ppSol_der f,← ppSol_der g,he]

lemma ppDer_sol (h : ∀ i, g (i,0) = 0) : ppDer (ppSol g) = g := by
  funext z
  obtain ⟨i,n⟩ := z
  cases n with
  | zero => simp [ppDer,h]
  | succ n => exact mul_inv_cancel_left₀ (regular_succ.ne n) (g (i,n+1))

theorem ppDer_exact (hg : OC (lineDeg d) g) :
    (∃ f, OC (lineDeg d) f ∧ ppDer f = g) ↔ ∀ i, g (i,0) = 0 := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    simp [ppDer]
  exact fun h => ⟨ppSol g,hg.ppSol,ppDer_sol h⟩

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

variable {I : Type} {d : I → ℕ} {π : K}

lemma OC.support {J : Type} {e : J → ℕ} {f : I → K} (hf : OC d f)
    (u : J → I) (P : J → Prop) [DecidablePred P] (he : ∀ z, P z → e z ≤ d (u z)) :
    OC e (fun z => if P z then f (u z) else 0) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  refine ⟨ρ,C,hρ,hρ1,hC,fun z => ?_⟩
  dsimp only
  split
  · rename_i h
    exact (hf _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ1.le (he z h)) hC)
  rw [norm_zero]
  positivity

def res0 (g : Line I) (i : I) : K := g (i,0)

def incl0 (f : I → K) : Line I := fun z => if z.2 = 0 then f z.1 else 0

lemma OC.res0 {g : Line I} (hg : OC (lineDeg d) g) : OC d (res0 g) :=
  hg.select (e := d) (fun i => (i,0)) 0 (by simp [lineDeg])

lemma OC.incl0 {f : I → K} (hf : OC d f) : OC (lineDeg d) (incl0 f) :=
  hf.support Prod.fst (fun z => z.2 = 0) (by intro z hz; simp [lineDeg,hz])

lemma res0_incl0 (f : I → K) : res0 (incl0 f) = f := by
  funext i
  simp [res0,incl0]

def zProj (π : K) (g : Line I) : I → K := res0 (tailL (Scale Prod.snd (kummerCoeff π) g))

lemma OC.zProj {g : Line I} (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hg : OC (lineDeg d) g) :
    OC d (zProj π g) :=
  (hg.scale (kummer_regular hπ).bound (lineDeg_le d)).tailL.res0

lemma zProj_incl0 (π : K) (f : I → K) : zProj π (incl0 f) = f := by
  funext i
  simp [zProj,res0,tailL,Scale,incl0,kummerCoeff,expCoeff]

theorem zProj_exact {g : Line I} (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hg : OC (lineDeg d) g) :
    (∃ f, OC (lineDeg d) f ∧ rawZ π f = g) ↔ zProj π g = 0 := by
  rw [rawZ_exact hπ hg,funext_iff]
  rfl

def vProj (π : K) (g : Row I) : Line I := fun z =>
  tailD (Scale lastIdx (vOut π) g) (z.1,0,z.2)

lemma OC.vProj {g : Row I} (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hg : OC (pairDeg d) g) :
    OC (lineDeg d) (vProj π g) :=
  (hg.scale (vOut_regular hπ).bound (lastIdx_le d)).tailD.select (e := lineDeg d)
    (fun z => (z.1,0,z.2)) 0 (by simp [pairDeg,lineDeg])

def vAxis (f : Line I) : Row I := fun z => if z.2.1 = 0 then f (z.1,z.2.2) else 0

lemma OC.vAxis {f : Line I} (hf : OC (lineDeg d) f) : OC (pairDeg d) (vAxis f) :=
  hf.support (e := pairDeg d) (fun z => (z.1,z.2.2)) (fun z => z.2.1 = 0)
    (by intro z hz; simp [lineDeg,pairDeg,hz])

theorem vProj_surj {f : Line I} (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hf : OC (lineDeg d) f) :
    ∃ g, OC (pairDeg d) g ∧ vProj π g = f := by
  obtain ⟨g,hg,he⟩ := (vOut_regular hπ).exists_scale (lastIdx_le d) hf.vAxis
  refine ⟨g,hg,?_⟩
  funext z
  simp [vProj,he,tailD,along,vAxis]

theorem vProj_exact {g : Row I} (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hg : OC (pairDeg d) g) :
    (∃ f, OC (pairDeg d) f ∧ rawV π f = g) ↔ vProj π g = 0 := by
  rw [rawV_exact hπ hg,funext_iff]
  exact ⟨fun h z => h z.1 z.2,fun h i b => h (i,b)⟩

abbrev Laurent (I : Type) := I × ℤ → K

def laurentDeg (d : I → ℕ) (z : I × ℤ) := d z.1 + z.2.natAbs

def toAxis (z : I × ℤ) : Pair I := (z.1,z.2.toNat,(-z.2).toNat)

def fromAxis (z : Pair I) : I × ℤ := (z.1,(z.2.1:ℤ) - z.2.2)

lemma fromAxis_toAxis (z : I × ℤ) : fromAxis (toAxis z) = z := by
  simp only [toAxis,fromAxis]
  congr 1
  omega

lemma toAxis_fromAxis (z : Pair I) (h : z.2.1 = 0 ∨ z.2.2 = 0) :
    toAxis (fromAxis z) = z := by
  obtain ⟨i,a,b⟩ := z
  simp only [toAxis,fromAxis] at *
  congr 2 <;> omega

def yProj (π : K) (g : Row I) : Laurent I := fun z =>
  tailD (Scale lastIdx (kummerCoeff π) g) (toAxis z)

lemma OC.yProj {g : Row I} (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hg : OC (pairDeg d) g) :
    OC (laurentDeg d) (yProj π g) :=
  (hg.scale (kummer_regular hπ).bound (lastIdx_le d)).tailD.select (e := laurentDeg d)
    toAxis 0 (by intro z; simp only [toAxis,pairDeg,laurentDeg]; omega)

def yAxis (f : Laurent I) : Row I := fun z =>
  if z.2.1 = 0 ∨ z.2.2 = 0 then f (fromAxis z) else 0

lemma OC.yAxis {f : Laurent I} (hf : OC (laurentDeg d) f) : OC (pairDeg d) (yAxis f) :=
  hf.support fromAxis (fun z => z.2.1 = 0 ∨ z.2.2 = 0)
    (by intro z hz; simp only [laurentDeg,fromAxis,pairDeg]; omega)

theorem yProj_surj {f : Laurent I} (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hf : OC (laurentDeg d) f) :
    ∃ g, OC (pairDeg d) g ∧ yProj π g = f := by
  obtain ⟨g,hg,he⟩ := (kummer_regular hπ).exists_scale (lastIdx_le d) hf.yAxis
  refine ⟨g,hg,?_⟩
  funext z
  change tailD (Scale lastIdx (kummerCoeff π) g) (toAxis z) = f z
  rw [he,tailD,tsum_eq_single 0]
  · have h₀ : along (toAxis z) 0 = toAxis z := rfl
    rw [h₀,yAxis,ite_eq_left (by simp only [toAxis]; omega : (toAxis z).2.1 = 0 ∨ (toAxis z).2.2 = 0),
      fromAxis_toAxis]
  intro k hk
  simp only [yAxis,along]
  exact ite_eq_right (by omega)

theorem yProj_exact {g : Row I} (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hg : OC (pairDeg d) g) :
    (∃ f, OC (pairDeg d) f ∧ rawY π f = g) ↔ yProj π g = 0 := by
  rw [rawY_exact hπ hg,funext_iff]
  constructor
  · intro h z
    exact h z.1 z.2.toNat (-z.2).toNat (by omega)
  intro h i a b hab
  have he := h (fromAxis (i,a,b))
  unfold yProj at he
  rw [toAxis_fromAxis _ hab] at he
  exact he

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

variable {I : Type} {d : I → ℕ} {f g : Row I} {π : K}

def headTerm (f : Row I) : Row I := fun z => ((z.2.1 : K)+1) * f (z.1,z.2.1+1,z.2.2)

def footTerm (β : K) (f : Row I) : Row I := fun z =>
  if z.2.2 = 0 then 0 else ((z.2.2:K)-β) * f (z.1,z.2.1,z.2.2-1)

def cross (β : K) (f : Row I) : Row I := fun z => headTerm f z - footTerm β f z

def shapeTerm (f : Row I) : Row I := fun z => (z.2.1:K) * f z

lemma OC.headTerm (hf : OC (pairDeg d) f) : OC (pairDeg d) (headTerm f) := by
  have hs := hf.select (e := pairDeg d) (fun z => (z.1,z.2.1+1,z.2.2)) 0
    (by intro z; simp only [pairDeg]; omega)
  refine hs.diag (fun z => (z.2.1:K)+1) (B := 1) zero_le_one (fun z => ?_)
  rw [one_mul,← Nat.cast_succ]
  exact (IsUltrametricDist.norm_natCast_le_one K (z.2.1+1)).trans
    (le_add_of_nonneg_left (by positivity))

lemma OC.footTerm (hf : OC (pairDeg d) f) (β : K) :
    OC (pairDeg d) (footTerm β f) := by
  have hs := hf.select (e := pairDeg d) (fun z => (z.1,z.2.1,z.2.2-1)) 1
    (by intro z; simp only [pairDeg]; omega)
  have he (z : Pair I) : ‖(z.2.2:K)-β‖ ≤ (1+‖β‖) * ((pairDeg d z : ℝ)+1) := by
    refine (norm_sub_le _ _).trans ((add_le_add_left
      (IsUltrametricDist.norm_natCast_le_one K z.2.2) ‖β‖).trans ?_)
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))
  exact (hs.diag (fun z => (z.2.2:K)-β) (by positivity) he).zero_if (fun z => z.2.2 = 0)

lemma OC.cross (hf : OC (pairDeg d) f) (β : K) : OC (pairDeg d) (cross β f) :=
  hf.headTerm.sub (hf.footTerm β)

lemma OC.shapeTerm (hf : OC (pairDeg d) f) : OC (pairDeg d) (shapeTerm f) := by
  refine hf.diag (fun z => (z.2.1:K)) (B := 1) zero_le_one (fun z => ?_)
  rw [one_mul]
  exact (IsUltrametricDist.norm_natCast_le_one K z.2.1).trans
    (le_add_of_nonneg_left (by positivity))

lemma tailD_sub (hf : OC (pairDeg d) f) (hg : OC (pairDeg d) g) (z : Pair I) :
    tailD (fun t => f t - g t) z = tailD f z - tailD g z :=
  Summable.tsum_sub (hf.along_sum z) (hg.along_sum z)

lemma tailD_cross_pos (hf : OC (pairDeg d) f) (β : K) (i : I) (a : ℕ) :
    tailD (cross β f) (i,a,0) = ((a:K)+β) * tailD f (i,a+1,0) := by
  unfold cross
  rw [ tailD_sub hf.headTerm (hf.footTerm β), tailD_succ (hf.footTerm β)]
  have hz : footTerm β f (i,a,0) = 0 := by simp [footTerm]
  rw [hz,zero_add,tailD,tailD,tailD,← tsum_mul_left]
  rw [← Summable.tsum_sub (hf.headTerm.along_sum _) ((hf.footTerm β).along_sum _)]
  refine tsum_congr fun k => ?_
  unfold along headTerm footTerm
  dsimp only
  rw [ite_eq_right (by omega : ¬ (0+1+k=0)),show 0+1+k-1 = 0+k by omega,
    show a+k+1 = a+1+k by omega]
  push_cast
  ring

lemma tailD_cross_neg (hf : OC (pairDeg d) f) (β : K) (i : I) (b : ℕ) :
    tailD (cross β f) (i,0,b+1) = (β-((b+1:ℕ):K)) * tailD f (i,0,b) := by
  have hshape : tailD (headTerm f) (i,0,b+1) = tailD (shapeTerm f) (i,0,b) := by
    rw [tailD_succ hf.shapeTerm]
    have hz : shapeTerm f (i,0,b) = 0 := by simp [shapeTerm]
    rw [hz,zero_add,tailD,tailD]
    refine tsum_congr fun k => ?_
    simp only [shapeTerm,headTerm,along]
    rw [← Nat.cast_succ,Nat.succ_eq_add_one]
    rw [show 0+k+1 = 0+1+k by omega]
  unfold cross
  rw [tailD_sub hf.headTerm (hf.footTerm β), hshape,tailD,tailD,tailD,← tsum_mul_left]
  rw [← Summable.tsum_sub (hf.shapeTerm.along_sum _) ((hf.footTerm β).along_sum _)]
  refine tsum_congr fun k => ?_
  unfold along shapeTerm footTerm
  dsimp only
  rw [ite_eq_right (by omega : ¬ (b+1+k=0)),show b+1+k-1 = b+k by omega]
  push_cast
  ring

def rawCross (π : K) (f : Row I) : Row I := fun z =>
  headTerm f z + (if z.2.2 = 0 then 0 else π * f (z.1,z.2.1,z.2.2-1))

lemma cross_conj {c : ℕ → K} {β : K}
    (h : ∀ n : ℕ, π * c (n+1) = -(((n+1:ℕ):K)-β) * c n) (f : Row I) :
    Scale lastIdx c (rawCross π f) = cross β (Scale lastIdx c f) := by
  funext z
  obtain ⟨i,a,b⟩ := z
  cases b with
  | zero => simp [Scale,lastIdx,rawCross,cross,headTerm,footTerm]; ring
  | succ b =>
    simp only [Scale,lastIdx,rawCross,cross,headTerm,footTerm,Nat.succ_ne_zero,ite_false,
      Nat.add_sub_cancel]
    rw [mul_add,← mul_assoc (c (b+1)) π,mul_comm (c (b+1)) π,h]
    ring

lemma vOut_succ (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (n : ℕ) :
    π * vOut π (n+1) = -(((n+1:ℕ):K)-0) * vOut π n := by
  have hp := pi_ne hπ
  have hc := expCoeff_ne hπ n
  have hn : ((n+1:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [vOut,vOut,expCoeff_succ,sub_zero]
  field_simp

lemma kummer_succ (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (n : ℕ) :
    π * kummerCoeff π (n+1) = -(((n+1:ℕ):K)-1/2) * kummerCoeff π n := by
  rw [kummerCoeff_succ hπ,Nat.cast_succ]
  ring

lemma OC.rawCross (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hf : OC (pairDeg d) f) :
    OC (pairDeg d) (rawCross π f) := by
  rw [← (vOut_regular hπ).scale_iff (lastIdx_le d), cross_conj (vOut_succ hπ)]
  exact (hf.scale (vOut_regular hπ).bound (lastIdx_le d)).cross _

theorem vProj_cross (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hf : OC (pairDeg d) f) :
    vProj π (rawCross π f) = ppDer (vProj π f) := by
  have ht := hf.scale (vOut_regular hπ).bound (lastIdx_le d)
  funext z
  obtain ⟨i,b⟩ := z
  unfold vProj ppDer
  rw [cross_conj (vOut_succ hπ)]
  cases b with
  | zero => simp [tailD_cross_pos ht]
  | succ b => simp [tailD_cross_neg ht]

def laurentConn (f : Laurent I) : Laurent I := fun z =>
  ((z.2:K)+1/2) * f (z.1,z.2+1)

theorem yProj_cross (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hf : OC (pairDeg d) f) :
    yProj π (rawCross π f) = laurentConn (yProj π f) := by
  have ht := hf.scale (kummer_regular hπ).bound (lastIdx_le d)
  funext z
  obtain ⟨i,ℓ⟩ := z
  unfold yProj laurentConn
  rw [cross_conj (kummer_succ hπ)]
  dsimp only [toAxis]
  by_cases hℓ : 0 ≤ ℓ
  · rw [show (-ℓ).toNat = 0 by omega,show (-(ℓ+1)).toNat = 0 by omega,
        show (ℓ+1).toNat = ℓ.toNat+1 by omega,tailD_cross_pos ht]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hℓ]
  let b := (-(ℓ+1)).toNat
  have he : ℓ = -((b+1:ℕ):ℤ) := by unfold b; omega
  rw [show ℓ.toNat = 0 by omega,show (ℓ+1).toNat = 0 by omega,
      show (-ℓ).toNat = b+1 by unfold b; omega,tailD_cross_neg ht]
  congr 1
  rw [he, Int.cast_neg,Int.cast_natCast]
  ring

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Filter Topology

variable {I J H : Type} {d : I → ℕ} {e : J → ℕ} {r : H → ℕ}

lemma OC.summable {f : I → K} (hf : OC d f) (hd : Tendsto d cofinite atTop) :
    Summable f := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,tendsto_zero_iff_norm_tendsto_zero]
  have he := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1).comp hd).const_mul C
  rw [mul_zero] at he
  exact squeeze_zero (fun i => norm_nonneg _) hf he

lemma deg_prod (hd : Tendsto d cofinite atTop) (he : Tendsto e cofinite atTop) :
    Tendsto (fun p : I × J => d p.1 + e p.2) cofinite atTop := by
  rw [tendsto_atTop] at *
  intro n
  apply eventually_cofinite.mpr
  refine ((eventually_cofinite.mp (hd n)).prod (eventually_cofinite.mp (he n))).subset ?_
  rintro ⟨i,j⟩ hij
  simp only [Set.mem_setOf_eq,Set.mem_prod] at *
  omega

lemma shrink_exp {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {L : ℕ} (hL : 0 < L) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ σ^L = ρ := by
  refine ⟨ρ^((L:ℝ)⁻¹), by positivity, Real.rpow_lt_one hρ.le hρ1 (by positivity), ?_⟩
  rw [← Real.rpow_mul_natCast hρ.le,inv_mul_cancel₀ (by positivity),Real.rpow_one]

def act (A : J → I → K) (f : I → K) : J → K :=
  fun j => ∑' i, A j i * f i

structure Columns (d : I → ℕ) (e : J → ℕ) (A : J → I → K) : Prop where
  norm : ∃ B : ℝ, 0 ≤ B ∧ ∀ j i, ‖A j i‖ ≤ B
  deg : ∃ L : ℕ, 0 < L ∧ ∀ j i, A j i ≠ 0 → e j ≤ L * (d i + 1)

namespace Columns

variable {A : J → I → K} {B : H → J → K} {f : I → K}

lemma bound (ha : Columns d e A) (hf : OC d f) :
    ∃ σ C : ℝ, 0 < σ ∧ σ < 1 ∧ 0 ≤ C ∧
      ∀ j i, ‖A j i * f i‖ ≤ C * σ^(e j + d i) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  obtain ⟨U,hU,hu⟩ := ha.norm
  obtain ⟨L,hL,hl⟩ := ha.deg
  obtain ⟨σ,hσ,hσ1,heq⟩ := shrink_exp hρ hρ1 (Nat.succ_pos L)
  refine ⟨σ,U*C/σ^L,hσ,hσ1,by positivity,fun j i => ?_⟩
  by_cases hai : A j i = 0
  · rw [hai,zero_mul,norm_zero]
    positivity
  have hji : e j + d i ≤ (L+1)*d i+L := by
    have hh := hl j i hai
    rw [Nat.mul_add,Nat.mul_one] at hh
    rw [Nat.add_mul,Nat.one_mul]
    omega
  rw [norm_mul]
  refine (mul_le_mul (hu j i) (hf i) (norm_nonneg _) hU).trans ?_
  rw [← mul_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc,← heq,← pow_mul,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hσ.le hσ1.le hji) (by positivity)

lemma apply_oc (ha : Columns d e A) (hf : OC d f) : OC e (act A f) := by
  obtain ⟨σ,C,hσ,hσ1,hC,hb⟩ := ha.bound hf
  refine ⟨σ,C,hσ,hσ1,hC,fun j => ?_⟩
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
  intro i
  exact (hb j i).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hσ.le hσ1.le (by omega)) hC)

lemma row_oc (ha : Columns d e A) (hf : OC d f) (j : J) :
    OC d (fun i => A j i * f i) := by
  obtain ⟨σ,C,hσ,hσ1,hC,hb⟩ := ha.bound hf
  refine ⟨σ,C,hσ,hσ1,hC,fun i => (hb j i).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hσ.le hσ1.le (by omega)) hC

lemma pair_oc (ha : Columns d e A) (hb : Columns e r B) (hf : OC d f) (h : H) :
    OC (fun p : J × I => e p.1 + d p.2)
      (fun p => B h p.1 * (A p.1 p.2 * f p.2)) := by
  obtain ⟨σ,C,hσ,hσ1,hC,ht⟩ := ha.bound hf
  obtain ⟨U,hU,hu⟩ := hb.norm
  refine ⟨σ,U*C,hσ,hσ1,by positivity,fun p => ?_⟩
  rw [norm_mul,mul_assoc]
  exact mul_le_mul (hu h p.1) (ht p.1 p.2) (norm_nonneg _) hU

def comp (B : H → J → K) (A : J → I → K) (h : H) (i : I) : K :=
  ∑' j, B h j * A j i

lemma act_comp (ha : Columns d e A) (hb : Columns e r B) (hf : OC d f)
    (hd : Tendsto d cofinite atTop) (he : Tendsto e cofinite atTop) :
    act B (act A f) = act (comp B A) f := by
  funext h
  have hs := (ha.pair_oc hb hf h).summable (deg_prod he hd)
  unfold act comp
  simp_rw [← tsum_mul_left,← tsum_mul_right,mul_assoc]
  exact (Summable.tsum_comm (f := fun (j : J) (i : I) => B h j * (A j i * f i)) hs).symm

end Columns

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Filter Topology

variable {I : Type} {d : I → ℕ}

def shiftM (u : K) (k n : ℕ) := (n.choose k : K) * u^(n-k)

lemma shiftM_zero {k n : ℕ} (u : K) (h : n < k) : shiftM u k n = 0 := by
  simp [shiftM,Nat.choose_eq_zero_of_lt h]

lemma shiftM_cols {u : K} (hu : ‖u‖ ≤ 1) : Columns id id (shiftM u) := by
  refine ⟨⟨1,zero_le_one,fun k n => ?_⟩,⟨1,by decide,fun k n hkn => ?_⟩⟩
  · rw [shiftM,norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (by positivity)
      (IsUltrametricDist.norm_natCast_le_one K _)).trans (pow_le_one₀ (norm_nonneg _) hu)
  simp only [id,one_mul]
  by_contra hh
  exact hkn (shiftM_zero u (by omega))

lemma shiftM_comp (u v : K) :
    Columns.comp (shiftM v) (shiftM u) = shiftM (v+u) := by
  funext k n
  unfold Columns.comp
  rw [tsum_eq_sum (s := Finset.Ico k (n+1))]
  · rw [Finset.sum_Ico_eq_sum_range]
    by_cases hkn : k ≤ n
    · conv_rhs => unfold shiftM
      rw [show n+1-k = n-k+1 by omega,add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hc : (n.choose (k+j):K) * ((k+j).choose k:K) =
          (n.choose k:K) * ((n-k).choose j:K) := by
        exact_mod_cast (by simpa using
          (Nat.choose_mul (n:=n) (k:=k+j) (s:=k) (by omega)))
      rw [shiftM,shiftM,show n-(k+j) = n-k-j by omega,Nat.add_sub_cancel_left]
      calc
        _ = (n.choose (k+j):K) * ((k+j).choose k:K) * (v^j * u^(n-k-j)) := by ring
        _ = _ := by rw [hc]; ring
    rw [show n+1-k = 0 by omega,shiftM_zero _ (by omega : n < k)]
    simp
  intro j hj
  rw [Finset.mem_Ico] at hj
  by_cases hjk : k ≤ j
  · rw [shiftM_zero u (by omega : n < j),mul_zero]
  rw [shiftM_zero v (by omega : j < k),zero_mul]

lemma act_shiftM_zero (f : ℕ → K) : act (shiftM 0) f = f := by
  funext k
  unfold act
  rw [tsum_eq_single k]
  · simp [shiftM]
  intro n hn
  by_cases hnk : n < k
  · rw [shiftM_zero 0 hnk,zero_mul]
  simp [shiftM,zero_pow (by omega : n-k ≠ 0)]

def translate (u : K) (f : Line I) : Line I :=
  fun z => act (shiftM u) (fun n => f (z.1,n)) z.2

lemma OC.line_fiber {f : Line I} (hf : OC (lineDeg d) f) (i : I) :
    OC id (fun n => f (i,n)) :=
  hf.select (e := id) (fun n => (i,n)) 0 (by simp [lineDeg])

lemma OC.translate {f : Line I} (hf : OC (lineDeg d) f) {u : K} (hu : ‖u‖ ≤ 1) :
    OC (lineDeg d) (translate u f) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  obtain ⟨B,hB,hb⟩ := (shiftM_cols hu).norm
  refine ⟨ρ,B*C,hρ,hρ1,by positivity,fun z => ?_⟩
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
  intro n
  by_cases hn : n < z.2
  · rw [shiftM_zero u hn,zero_mul,norm_zero]
    positivity
  rw [norm_mul]
  refine (mul_le_mul (hb _ _) (hf _) (norm_nonneg _) hB).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hρ.le hρ1.le (by simp only [lineDeg]; omega)) (by positivity)

lemma translate_add {f : Line I} (hf : OC (lineDeg d) f) {u v : K}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    translate v (translate u f) = translate (v+u) f := by
  have hd : Tendsto (id : ℕ → ℕ) cofinite atTop := by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_id
  funext z
  have h := (shiftM_cols hu).act_comp (shiftM_cols hv) (hf.line_fiber z.1) hd hd
  rw [shiftM_comp] at h
  exact congrFun h z.2

theorem translate_inv {f : Line I} (hf : OC (lineDeg d) f) {u : K} (hu : ‖u‖ ≤ 1) :
    translate (-u) (translate u f) = f := by
  rw [translate_add hf hu (by rwa [norm_neg]),neg_add_cancel]
  funext z
  exact congrFun (act_shiftM_zero (fun n => f (z.1,n))) z.2

def mulL (f : Line I) : Line I := fun z => if z.2 = 0 then 0 else f (z.1,z.2-1)

lemma OC.mulL {f : Line I} (hf : OC (lineDeg d) f) : OC (lineDeg d) (mulL f) :=
  (hf.select (e := lineDeg d) (fun z => (z.1,z.2-1)) 1
    (by intro z; simp only [lineDeg]; omega)).zero_if (fun z => z.2 = 0)

lemma shiftM_succ (u : K) (k n : ℕ) :
    shiftM u k (n+1) =
      u * shiftM u k n + (if k = 0 then 0 else shiftM u (k-1) n) := by
  cases k with
  | zero => simp [shiftM,pow_succ,mul_comm]
  | succ k =>
    by_cases hk : k+1 ≤ n
    · simp only [shiftM,Nat.choose_succ_succ,Nat.cast_add,Nat.succ_ne_zero,ite_false,
        Nat.add_sub_cancel,Nat.add_sub_add_right]
      rw [show n-k = n-(k+1)+1 by omega,pow_succ]
      ring
    rw [shiftM_zero u (by omega : n < k+1)]
    simp [shiftM,Nat.choose_succ_succ,Nat.choose_eq_zero_of_lt (by omega : n < k+1)]

lemma translate_mul {f : Line I} (hf : OC (lineDeg d) f) {u : K} (hu : ‖u‖ ≤ 1) :
    translate u (mulL f) = fun z => u * translate u f z + mulL (translate u f) z := by
  funext z
  obtain ⟨i,k⟩ := z
  have hd : Tendsto (id : ℕ → ℕ) cofinite atTop := by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_id
  have hs := fun m => ((shiftM_cols hu).row_oc (hf.line_fiber i) m).summable hd
  have hsm := ((shiftM_cols hu).row_oc (hf.mulL.line_fiber i) k).summable hd
  change (∑' n, shiftM u k n * mulL f (i,n)) = _
  rw [hsm.tsum_eq_zero_add]
  have he (n : ℕ) : mulL f (i,n+1) = f (i,n) := by simp [mulL]
  have hz : mulL f (i,0) = 0 := by simp [mulL]
  rw [hz,mul_zero,zero_add]
  simp_rw [he,shiftM_succ]
  cases k with
  | zero =>
    simp only [mulL,translate,act,ite_true,add_zero,mul_assoc,tsum_mul_left]
  | succ k =>
    simp only [mulL,translate,act,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,add_mul,
      mul_assoc]
    rw [Summable.tsum_add ((hs _).mul_left u) (hs _),tsum_mul_left]

def derL (f : Line I) : Line I := fun z => ((z.2+1 : ℕ):K) * f (z.1,z.2+1)

lemma OC.derL {f : Line I} (hf : OC (lineDeg d) f) : OC (lineDeg d) (derL f) := by
  have hs := hf.select (e := lineDeg d) (fun z => (z.1,z.2+1)) 0
    (by intro z; simp only [lineDeg]; omega)
  refine hs.diag (fun z => ((z.2+1:ℕ):K)) (B := 1) zero_le_one (fun z => ?_)
  rw [one_mul]
  exact (IsUltrametricDist.norm_natCast_le_one K _).trans
    (le_add_of_nonneg_left (by positivity))

lemma translate_der {f : Line I} (hf : OC (lineDeg d) f) {u : K} (hu : ‖u‖ ≤ 1) :
    translate u (derL f) = derL (translate u f) := by
  funext z
  obtain ⟨i,k⟩ := z
  have hd : Tendsto (id : ℕ → ℕ) cofinite atTop := by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_id
  have hs := ((shiftM_cols hu).row_oc (hf.line_fiber i) (k+1)).summable hd
  change (∑' n, shiftM u k n * derL f (i,n)) = ((k+1:ℕ):K) *
    (∑' n, shiftM u (k+1) n * f (i,n))
  rw [hs.tsum_eq_zero_add,shiftM_zero u (by omega : 0 < k+1),zero_mul,zero_add,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hc : ((n+1:ℕ):K) * (n.choose k : K) =
      ((n+1).choose (k+1) : K) * ((k+1:ℕ):K) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  simp only [derL,shiftM,Nat.add_sub_add_right]
  calc
    _ = ((n+1:ℕ):K) * (n.choose k : K) * (u^(n-k) * f (i,n+1)) := by ring
    _ = _ := by rw [hc]; ring

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

variable {I : Type} {d : I → ℕ}

lemma OC.dilate {J : Type} {e : J → ℕ} {f : I → K} (hf : OC d f)
    (u : J → I) {M : ℕ} (hM : 0 < M) (h : ∀ z, e z ≤ M*d (u z)) :
    OC e (fun z => f (u z)) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  obtain ⟨σ,hσ,hσ1,he⟩ := shrink_exp hρ hρ1 hM
  refine ⟨σ,C,hσ,hσ1,hC,fun z => (hf _).trans ?_⟩
  rw [← he,← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hσ.le hσ1.le (h z)) hC

def coord (z : (I × ℤ) × ℕ) := along (toAxis z.1) z.2

def uncoord (z : Pair I) := (fromAxis z,min z.2.1 z.2.2)

lemma coord_uncoord (z : Pair I) : coord (uncoord z) = z := by
  obtain ⟨i,a,b⟩ := z
  simp only [coord,uncoord,fromAxis,toAxis,along]
  congr 2 <;> omega

lemma uncoord_coord (z : (I × ℤ) × ℕ) : uncoord (coord z) = z := by
  obtain ⟨⟨i,n⟩,m⟩ := z
  simp only [coord,uncoord,fromAxis,toAxis,along]
  congr 2 <;> omega

def collect (f : Row I) : Line (I × ℤ) := fun z => f (coord z)
def restore (g : Line (I × ℤ)) : Row I := fun z => g (uncoord z)

lemma collect_restore (g : Line (I × ℤ)) : collect (restore g) = g := by
  funext z
  rw [collect,restore,uncoord_coord]

lemma restore_collect (f : Row I) : restore (collect f) = f := by
  funext z
  rw [restore,collect,coord_uncoord]

lemma OC.collect {f : Row I} (hf : OC (pairDeg d) f) :
    OC (lineDeg (laurentDeg d)) (collect f) := by
  refine hf.select (e := lineDeg (laurentDeg d)) coord 0 (fun z => ?_)
  simp only [coord,toAxis,along,lineDeg,laurentDeg,pairDeg]
  omega

lemma OC.restore {g : Line (I × ℤ)} (hg : OC (lineDeg (laurentDeg d)) g) :
    OC (pairDeg d) (restore g) := by
  refine hg.dilate (e := pairDeg d) uncoord (M := 2) (by decide) (fun z => ?_)
  simp only [uncoord,fromAxis,lineDeg,laurentDeg,pairDeg]
  omega

def toS (f : Row I) : Line (I × ℤ) := translate 1 (collect f)
def fromS (g : Line (I × ℤ)) : Row I := restore (translate (-1) g)

lemma OC.toS {f : Row I} (hf : OC (pairDeg d) f) :
    OC (lineDeg (laurentDeg d)) (toS f) :=
  hf.collect.translate (by simp)

lemma OC.fromS {g : Line (I × ℤ)} (hg : OC (lineDeg (laurentDeg d)) g) :
    OC (pairDeg d) (fromS g) :=
  (hg.translate (u := -1) (by simp)).restore

lemma fromS_toS {f : Row I} (hf : OC (pairDeg d) f) : fromS (toS f) = f := by
  unfold fromS toS
  rw [translate_inv hf.collect (by simp),restore_collect]

lemma toS_fromS {g : Line (I × ℤ)} (hg : OC (lineDeg (laurentDeg d)) g) :
    toS (fromS g) = g := by
  unfold fromS toS
  rw [collect_restore]
  simpa using translate_inv hg (u := -1) (by simp)

def mulUW (f : Row I) : Row I := fun z =>
  if z.2.1 = 0 ∨ z.2.2 = 0 then 0 else f (z.1,z.2.1-1,z.2.2-1)

lemma collect_mulUW (f : Row I) : collect (mulUW f) = mulL (collect f) := by
  funext z
  obtain ⟨⟨i,ℓ⟩,n⟩ := z
  unfold mulL collect mulUW coord along toAxis
  dsimp only
  cases n with
  | zero =>
    rw [ite_eq_left (by omega : ℓ.toNat+0 = 0 ∨ (-ℓ).toNat+0 = 0),ite_eq_left rfl]
  | succ n =>
    rw [ite_eq_right (by omega : ¬ (ℓ.toNat+n.succ = 0 ∨ (-ℓ).toNat+n.succ = 0)),
      ite_eq_right (Nat.succ_ne_zero n)]
    simp only [Nat.add_succ, Nat.succ_sub_one]

lemma toS_mulUW {f : Row I} (hf : OC (pairDeg d) f) :
    toS (mulUW f) = fun z => toS f z + mulL (toS f) z := by
  unfold toS
  rw [collect_mulUW,translate_mul hf.collect (by simp)]
  simp

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Function

abbrev Seq := ℕ → K

def tailBound (P : Seq → Seq) : Prop :=
  ∀ (f : Seq) (n : ℕ) (C : ℝ), 0 ≤ C → (∀ k, n ≤ k → ‖f k‖ ≤ C) → ‖P f n‖ ≤ C

lemma tailBound.iter {P : Seq → Seq} (hp : tailBound P) (m : ℕ) : tailBound (P^[m]) := by
  induction m with
  | zero => exact fun f n C hC h => h n le_rfl
  | succ m ih =>
    intro f n C hC h
    rw [iterate_succ_apply']
    exact hp _ n C hC (fun k hk => ih f k C hC (fun j hj => h j (hk.trans hj)))

variable {I : Type} {d : I → ℕ} {f : Line I}

def fiberIter (P : Seq → Seq) (m : I → ℕ) (f : Line I) : Line I :=
  fun z => P^[m z.1] (fun n => f (z.1,n)) z.2

lemma tailBound.lift {P : Seq → Seq} (hp : tailBound P) (m : I → ℕ)
    (hf : OC (lineDeg d) f) : OC (lineDeg d) (fiberIter P m f) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  refine ⟨ρ,C,hρ,hρ1,hC,fun z => ?_⟩
  refine hp.iter (m z.1) (fun n => f (z.1,n)) z.2 _ (by positivity) (fun k hk => ?_)
  refine (hf _).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ1.le
    (by simp only [lineDeg]; omega)) hC

lemma tailBound.oc {P : Seq → Seq} (hp : tailBound P) {x : Seq} (hx : OC id x) :
    OC id (P x) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hx⟩ := hx
  refine ⟨ρ,C,hρ,hρ1,hC,fun n => hp x n _ (by positivity) (fun k hk => ?_)⟩
  exact (hx _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ1.le hk) hC)

def plus (x : Seq) : Seq := fun n => x n + x (n+1)
def minus (x : Seq) : Seq := fun n => ∑' k : ℕ, (-1:K)^k * x (n+k)

lemma plus_bound : tailBound plus := by
  intro x n C hC h
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (h n le_rfl) (h (n+1) (by omega)))

lemma minus_bound : tailBound minus := by
  intro x n C hC h
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC
  intro k
  simpa using h (n+k) (by omega)

variable {x : Seq}

lemma minus_summable (hx : OC id x) (n : ℕ) :
    Summable (fun k : ℕ => (-1:K)^k * x (n+k)) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hx⟩ := hx
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ.le hρ1).mul_left C)
  intro k
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact (hx _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hρ.le hρ1.le (by simp)) hC)

lemma plus_minus (hx : OC id x) : plus (minus x) = x := by
  funext n
  unfold plus minus
  rw [(minus_summable hx n).tsum_eq_zero_add]
  have he (k : ℕ) : (-1:K)^(k+1) * x (n+(k+1)) =
      -((-1:K)^k * x (n+1+k)) := by
    rw [show n+(k+1) = n+1+k by omega,pow_succ]
    ring
  simp_rw [he]
  rw [tsum_neg]
  simp

lemma minus_plus (hx : OC id x) : minus (plus x) = x := by
  funext n
  have he (k : ℕ) : (-1:K)^k * plus x (n+k) =
      (-1:K)^k * x (n+k) + (-1:K)^k * x (n+1+k) := by
    rw [plus,mul_add,show n+k+1 = n+1+k by omega]
  unfold minus
  simp_rw [he]
  rw [Summable.tsum_add (minus_summable hx n) (minus_summable hx (n+1))]
  exact congrFun (plus_minus hx) n

lemma cancel_iter {P Q : Seq → Seq} (hq : tailBound Q)
    (hpq : ∀ {x}, OC id x → P (Q x) = x)
    (hx : OC id x) (m : ℕ) : P^[m] (Q^[m] x) = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply, iterate_succ_apply' Q, hpq ((hq.iter _).oc hx),ih]

theorem ppUnit_left (m : I → ℕ) (hf : OC (lineDeg d) f) :
    fiberIter minus m (fiberIter plus m f) = f := by
  funext z
  exact congrFun (cancel_iter plus_bound minus_plus (hf.line_fiber z.1) (m z.1)) z.2

theorem ppUnit_right (m : I → ℕ) (hf : OC (lineDeg d) f) :
    fiberIter plus m (fiberIter minus m f) = f := by
  funext z
  exact congrFun (cancel_iter minus_bound plus_minus (hf.line_fiber z.1) (m z.1)) z.2

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Function

def seqDer (x : Seq) : Seq := fun n => -(n:K) * x (n-1)

def seqW (m : ℕ) (x : Seq) : Seq :=
  if m = 0 then seqDer x else plus (seqDer x) + (m:K) • x

lemma plus_add (x y : Seq) : plus (x+y) = plus x + plus y := by
  funext n
  simp only [plus,Pi.add_apply]
  ring

lemma iter_plus_add (m : ℕ) (x y : Seq) :
    plus^[m] (x+y) = plus^[m] x + plus^[m] y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply',iterate_succ_apply',iterate_succ_apply',ih,plus_add]

lemma seqDer_plus (x : Seq) : seqDer (plus x) = plus (seqDer x) + x := by
  funext n
  cases n with
  | zero => simp [seqDer,plus]
  | succ n =>
    simp only [seqDer,plus,Pi.add_apply,Nat.add_sub_cancel,Nat.cast_succ]
    ring

lemma seqDer_iter (m : ℕ) (x : Seq) :
    seqDer (plus^[m+1] x) = plus^[m] (plus (seqDer x) + ((m+1:ℕ):K) • x) := by
  induction m with
  | zero => simp [seqDer_plus]
  | succ m ih =>
    rw [iterate_succ_apply' plus (m+1),seqDer_plus,ih,← iterate_succ_apply' plus m,
      ← iter_plus_add]
    rw [Nat.cast_succ (m+1),add_smul,one_smul,add_assoc]

lemma seqW_conj (m : ℕ) (x : Seq) :
    plus^[m-1] (seqW m x) = seqDer (plus^[m] x) := by
  cases m with
  | zero => simp [seqW]
  | succ m =>
    rw [seqW,ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one]
    exact (seqDer_iter _ _).symm

variable {I : Type} {d : I → ℕ} {f g : Line I}

def ppW (m : I → ℕ) (f : Line I) : Line I :=
  fun z => seqW (m z.1) (fun k => f (z.1,k)) z.2

lemma ppW_conj (m : I → ℕ) (f : Line I) :
    fiberIter plus (fun i => m i - 1) (ppW m f) = ppDer (fiberIter plus m f) := by
  funext z
  exact congrFun (seqW_conj (m z.1) (fun k => f (z.1,k))) z.2

lemma OC.ppW (m : I → ℕ) (hf : OC (lineDeg d) f) : OC (lineDeg d) (ppW m f) := by
  have hs := hf.ppDer.select (e := lineDeg d) (fun z => (z.1,z.2+1)) 0
    (by intro z; simp only [lineDeg]; omega)
  have hm := hf.diag (fun z => (m z.1:K)) (B := 1) zero_le_one (fun z => by
    rw [one_mul]
    exact (IsUltrametricDist.norm_natCast_le_one K _).trans
      (le_add_of_nonneg_left (by positivity)))
  have hh := hf.ppDer.add ((hs.add hm).zero_if (fun z => m z.1 = 0))
  convert hh using 1
  funext z
  unfold FullMoment.Affine.ppW seqW
  by_cases h : m z.1 = 0
  · rw [ite_eq_left h,ite_eq_left h,add_zero]
    rfl
  rw [ite_eq_right h,ite_eq_right h,Pi.add_apply,Pi.smul_apply,smul_eq_mul,plus,add_assoc]
  rfl

theorem ppW_inj (m : I → ℕ) (hf : OC (lineDeg d) f) (hg : OC (lineDeg d) g)
    (he : ppW m f = ppW m g) : f = g := by
  have h : fiberIter plus m f = fiberIter plus m g := by
    apply ppDer_inj
    rw [← ppW_conj,← ppW_conj,he]
  rw [← ppUnit_left m hf,← ppUnit_left m hg,h]

theorem ppW_exact (m : I → ℕ) (hg : OC (lineDeg d) g) :
    (∃ f, OC (lineDeg d) f ∧ ppW m f = g) ↔
      ∀ i, fiberIter plus (fun i => m i - 1) g (i,0) = 0 := by
  let l := fun i => m i - 1
  rw [← ppDer_exact (plus_bound.lift l hg)]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_,plus_bound.lift m hf,(ppW_conj m f).symm⟩
  rintro ⟨v,hv,h⟩
  let f := fiberIter minus m v
  have hf : OC (lineDeg d) f := minus_bound.lift m hv
  refine ⟨f,hf,?_⟩
  have he : fiberIter plus l (ppW m f) = fiberIter plus l g := by
    rw [ppW_conj,ppUnit_right m hv,h]
  rw [← ppUnit_left l (hf.ppW m),← ppUnit_left l hg,he]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

variable {I : Type} {d : I → ℕ} {f g : Row I} {π : K}

lemma vProj_add (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (pairDeg d) f) (hg : OC (pairDeg d) g) :
    vProj π (f+g) = vProj π f + vProj π g := by
  funext z
  have hs := (hf.scale (vOut_regular hπ).bound (lastIdx_le d)).along_sum (z.1,0,z.2)
  have ht := (hg.scale (vOut_regular hπ).bound (lastIdx_le d)).along_sum (z.1,0,z.2)
  simp only [vProj,Pi.add_apply,tailD,Scale,mul_add]
  exact hs.tsum_add ht

lemma vProj_sub (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (pairDeg d) f) (hg : OC (pairDeg d) g) :
    vProj π (f-g) = vProj π f - vProj π g := by
  funext z
  have hs := (hf.scale (vOut_regular hπ).bound (lastIdx_le d)).along_sum (z.1,0,z.2)
  have ht := (hg.scale (vOut_regular hπ).bound (lastIdx_le d)).along_sum (z.1,0,z.2)
  simp only [vProj,Pi.sub_apply,tailD,Scale,mul_sub]
  exact hs.tsum_sub ht

def mulS (f : Row I) : Row I := fun z =>
  if z.2.1 = 0 then 0 else f (z.1,z.2.1-1,z.2.2)

lemma OC.mulS (hf : OC (pairDeg d) f) : OC (pairDeg d) (mulS f) :=
  (hf.select (e := pairDeg d) (fun z => (z.1,z.2.1-1,z.2.2)) 1
    (by intro z; simp only [pairDeg]; omega)).zero_if (fun z => z.2.1 = 0)

lemma vProj_mulS (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hf : OC (pairDeg d) f) (i : I) (b : ℕ) :
    vProj π (mulS f) (i,b) = vProj π f (i,b+1) := by
  have hs := hf.mulS.scale (vOut_regular hπ).bound (lastIdx_le d)
  unfold vProj
  rw [tailD_succ hs]
  have he : Scale lastIdx (vOut π) (mulS f) (i,0,b) = 0 := by simp [Scale,mulS]
  rw [he,zero_add,tailD,tailD]
  refine tsum_congr fun k => ?_
  unfold Scale lastIdx along mulS
  dsimp only
  rw [ite_eq_right (by omega : ¬(0+1+k=0)),show 0+1+k-1 = 0+k by omega]

def rawW (π : K) (m : I → ℕ) (f : Row I) : Row I := rawCross π f +
  fun z => if m z.1 = 0 then 0 else mulS (rawCross π f) z + (m z.1:K) * f z

lemma OC.times (m : I → ℕ) (hf : OC (pairDeg d) f) :
    OC (pairDeg d) (fun z => (m z.1:K)*f z) := by
  refine hf.diag (fun z => (m z.1:K)) (B := 1) zero_le_one (fun z => ?_)
  rw [one_mul]
  exact (IsUltrametricDist.norm_natCast_le_one K _).trans
    (le_add_of_nonneg_left (by positivity))

lemma OC.rawW (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (m : I → ℕ) (hf : OC (pairDeg d) f) :
    OC (pairDeg d) (rawW π m f) :=
  (hf.rawCross hπ).add ((((hf.rawCross hπ).mulS).add (hf.times m)).zero_if
    (fun z => m z.1 = 0))

theorem vProj_w (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (m : I → ℕ) (hf : OC (pairDeg d) f) :
    vProj π (rawW π m f) = ppW m (vProj π f) := by
  have hv := hf.rawCross hπ
  unfold rawW
  rw [vProj_add hπ hv ((hv.mulS.add (hf.times m)).zero_if (fun z => m z.1 = 0))]
  funext z
  obtain ⟨i,b⟩ := z
  simp only [Pi.add_apply,ppW,seqW]
  by_cases hm : m i = 0
  · rw [ite_eq_left hm,vProj_cross hπ hf]
    simp [vProj,tailD,Scale,along,hm,seqDer,ppDer]
  rw [ite_eq_right hm,Pi.add_apply,Pi.smul_apply,smul_eq_mul,plus]
  have ht : vProj π (fun z => if m z.1 = 0 then 0 else
      mulS (rawCross π f) z + (m z.1:K) * f z) (i,b) =
      vProj π (mulS (rawCross π f) + fun z => (m z.1:K) * f z) (i,b) := by
    simp only [vProj,tailD,Scale,along,hm,ite_false,Pi.add_apply]
  have hm' : vProj π (fun z => (m z.1:K)*f z) (i,b) = (m i:K)*vProj π f (i,b) := by
    simp only [vProj,tailD,Scale,along]
    rw [← tsum_mul_left]
    exact tsum_congr fun k => mul_left_comm _ _ _
  rw [ht,vProj_add hπ hv.mulS (hf.times m),Pi.add_apply,hm',vProj_mulS hπ hv,
    vProj_cross hπ hf,← add_assoc]
  rfl

def vwProj (π : K) (m : I → ℕ) (f : Row I) : I → K :=
  res0 (fiberIter plus (fun i => m i - 1) (vProj π f))

lemma OC.vwProj (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (m : I → ℕ) (hf : OC (pairDeg d) f) :
    OC d (vwProj π m f) :=
  (plus_bound.lift (fun i => m i - 1) (hf.vProj hπ)).res0

theorem vwProj_surj (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (m : I → ℕ) {h : I → K} (hh : OC d h) :
    ∃ f, OC (pairDeg d) f ∧ vwProj π m f = h := by
  obtain ⟨f,hf,he⟩ := vProj_surj hπ (minus_bound.lift (fun i => m i - 1) hh.incl0)
  exact ⟨f,hf,by rw [vwProj,he,ppUnit_right _ hh.incl0,res0_incl0]⟩

theorem vwProj_exact (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (m : I → ℕ) (hf : OC (pairDeg d) f) :
    (∃ a b, OC (pairDeg d) a ∧ OC (pairDeg d) b ∧ rawV π a + rawW π m b = f) ↔
      vwProj π m f = 0 := by
  rw [vwProj,funext_iff]
  change _ ↔ ∀ i, fiberIter plus (fun i => m i - 1) (vProj π f) (i,0) = 0
  rw [← ppW_exact m (hf.vProj hπ)]
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    have he := (vProj_exact hπ (ha.rawV hπ)).mp ⟨a,ha,rfl⟩
    rw [vProj_add hπ (ha.rawV hπ) (hb.rawW hπ m),he,zero_add,vProj_w hπ m hb]
    exact ⟨_,hb.vProj hπ,rfl⟩
  rintro ⟨v,hv,h⟩
  obtain ⟨b,hb,eb⟩ := vProj_surj hπ hv
  have he : vProj π (f-rawW π m b) = 0 := by
    rw [vProj_sub hπ hf (hb.rawW hπ m),vProj_w hπ m hb,eb,h,sub_self]
  obtain ⟨a,ha,ea⟩ := (vProj_exact hπ (hf.sub (hb.rawW hπ m))).mpr he
  exact ⟨a,b,ha,hb,by rw [ea]; exact sub_add_cancel f _⟩

lemma rawV_add (π : K) (f g : Row I) :
    rawV π (f+g) = rawV π f + rawV π g := by
  funext z
  simp only [rawV,Pi.add_apply]
  split <;> ring

lemma rawV_neg (π : K) (f : Row I) : rawV π (-f) = - rawV π f := by
  funext z
  simp only [rawV,Pi.neg_apply]
  split <;> ring

lemma rawV_mulS (π : K) (f : Row I) : rawV π (mulS f) = mulS (rawV π f) := by
  funext z
  obtain ⟨i,a,b⟩ := z
  cases a with
  | zero => simp [rawV,mulS]
  | succ a =>
    simp only [rawV,mulS,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    split <;> ring

lemma rawV_cross (π : K) (f : Row I) :
    rawV π (rawCross π f) = rawCross π (rawV π f) := by
  funext z
  obtain ⟨i,a,b⟩ := z
  cases a <;> cases b <;> simp [rawV,rawCross,headTerm] <;> ring

lemma rawV_w (π : K) (m : I → ℕ) (f : Row I) :
    rawV π (rawW π m f) = rawW π m (rawV π f) := by
  have h (a b : Row I) :
      rawV π (fun z => if m z.1 = 0 then 0 else a z + (m z.1:K)*b z) =
      fun z => if m z.1 = 0 then 0 else rawV π a z + (m z.1:K)*rawV π b z := by
    funext z
    simp only [rawV]
    split_ifs <;> ring
  unfold rawW
  rw [rawV_add,rawV_cross,h,rawV_mulS,rawV_cross]

lemma OC.zero (e : I → ℕ) : OC e 0 := by
  refine ⟨1/2,0,by norm_num,by norm_num,le_rfl,fun i => ?_⟩
  simp

theorem vw_closed (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (m : I → ℕ)
    (hf : OC (pairDeg d) f) (hg : OC (pairDeg d) g)
    (h : rawV π f + rawW π m g = 0) :
    ∃ c, OC (pairDeg d) c ∧ f = - rawW π m c ∧ g = rawV π c := by
  have hv := (vProj_exact hπ (hf.rawV hπ)).mp ⟨f,hf,rfl⟩
  have hs := congrArg (vProj π) h
  rw [vProj_add hπ (hf.rawV hπ) (hg.rawW hπ m),hv,zero_add,vProj_w hπ m hg] at hs
  have hz : ppW m (vProj π g) = ppW m 0 := by
    rw [hs]
    funext z
    by_cases hz : m z.1 = 0
    · simp [vProj,tailD,Scale,ppW,seqW,seqDer,hz]
    simp [vProj,tailD,Scale,ppW,seqW,seqDer,plus,hz]
  have he := ppW_inj m (hg.vProj hπ) (OC.zero _) hz
  obtain ⟨c,hc,rfl⟩ := (vProj_exact hπ hg).mpr he
  refine ⟨c,hc,?_,rfl⟩
  apply rawV_inj (g := -rawW π m c) hπ hf (hc.rawW hπ m).neg
  rw [rawV_neg,rawV_w]
  exact add_eq_zero_iff_eq_neg.mp h

end FullMoment.Affine
end
