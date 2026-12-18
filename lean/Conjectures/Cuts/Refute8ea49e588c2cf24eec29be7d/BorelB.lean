import Conjectures.Cuts.Refute8ea49e588c2cf24eec29be7d.BorelA

namespace JacobsonRefute.Borel

open scoped BigOperators
open PowerSeries
open Finset.HasAntidiagonal

/-- The subspace E_r of PowerSeries ℂ. -/
def ErSub (r : ℝ) (hr : 0 ≤ r) : Submodule ℂ (PowerSeries ℂ) :=
  { carrier := { h : PowerSeries ℂ | InEr r h }
    zero_mem' := inEr_zero r
    , add_mem' := fun hu hv => inEr_add hr hu hv
    smul_mem' := fun c _ hu => inEr_smul c hu }

/-- The subspace z^N E_r of ErSub r. -/
def zNSub (r : ℝ) (hr : 0 ≤ r) (N : ℕ) : Submodule ℂ (ErSub r hr) :=
  { carrier := { h : ErSub r hr | ∀ k < N, PowerSeries.coeff k h.1 = 0 }
    zero_mem' := fun _ _ => map_zero _
    , add_mem' := fun hu hv k hk => by rw [Submodule.coe_add, map_add, hu k hk, hv k hk, add_zero]
    smul_mem' := fun c _ hu k hk => by rw [Submodule.coe_smul, map_smul, hu k hk, smul_zero] }

/-- Tail projection discarding terms of degree < N. -/
noncomputable def projTail (N : ℕ) (h : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun k => if k < N then 0 else PowerSeries.coeff k h)

@[simp]
lemma coeff_projTail (N : ℕ) (h : PowerSeries ℂ) (k : ℕ) :
    PowerSeries.coeff k (projTail N h) = if k < N then 0 else PowerSeries.coeff k h :=
  PowerSeries.coeff_mk k _

lemma projTail_inEr {r : ℝ} (hr : 0 ≤ r) (N : ℕ) {h : PowerSeries ℂ} (hh : InEr r h) :
    InEr r (projTail N h) ∧ erNorm r (projTail N h) ≤ erNorm r h := by
  have hle : ∀ k : ℕ, ‖PowerSeries.coeff k (projTail N h)‖ * r ^ k ≤
      ‖PowerSeries.coeff k h‖ * r ^ k := by
    intro k
    rw [coeff_projTail]
    split_ifs
    · simp [erNorm_term_nonneg hr h k]
    · exact le_rfl
  have hin : InEr r (projTail N h) :=
    hh.of_nonneg_of_le (erNorm_term_nonneg hr (projTail N h)) hle
  exact ⟨hin, hin.tsum_le_tsum hle hh⟩

/-- The projection P_N : ErSub r → z^N E_r. -/
noncomputable def projTailLin (r : ℝ) (hr : 0 ≤ r) (N : ℕ) :
    ErSub r hr →ₗ[ℂ] zNSub r hr N where
  toFun h := ⟨⟨projTail N h.1, (projTail_inEr hr N h.2).1⟩, fun k hk => by simp [hk]⟩
  map_add' u v := by
    ext k
    change PowerSeries.coeff k (projTail N (u.1 + v.1)) =
      PowerSeries.coeff k (projTail N u.1) + PowerSeries.coeff k (projTail N v.1)
    simp only [coeff_projTail, map_add]
    split_ifs <;> simp
  map_smul' c u := by
    ext k
    change PowerSeries.coeff k (projTail N (c • u.1)) =
      c * PowerSeries.coeff k (projTail N u.1)
    simp only [coeff_projTail, map_smul, smul_eq_mul]
    split_ifs <;> simp

lemma projTailLin_apply_self {r : ℝ} (hr : 0 ≤ r) (N : ℕ) (h : zNSub r hr N) :
    projTailLin r hr N h.1 = h := by
  ext k
  change PowerSeries.coeff k (projTail N h.1.1) = PowerSeries.coeff k h.1.1
  rw [coeff_projTail]
  split_ifs with hk
  · exact (h.2 k hk).symm
  · rfl

lemma projTailLin_surjective (r : ℝ) (hr : 0 ≤ r) (N : ℕ) :
    Function.Surjective (projTailLin r hr N) :=
  fun h => ⟨h.1, projTailLin_apply_self hr N h⟩

/-- Finite-dimensional truncation map ErSub r → (Fin N → ℂ). -/
noncomputable def erTruncLin (r : ℝ) (hr : 0 ≤ r) (N : ℕ) :
    ErSub r hr →ₗ[ℂ] (Fin N → ℂ) where
  toFun h i := PowerSeries.coeff i.1 h.1
  map_add' u v := by ext i; exact map_add _ _ _
  map_smul' c u := by ext i; exact map_smul _ _ _

lemma erTruncLin_surjective (r : ℝ) (hr : 0 ≤ r) (N : ℕ) :
    Function.Surjective (erTruncLin r hr N) := by
  intro v
  let p : PowerSeries ℂ := PowerSeries.mk (fun k => if hk : k < N then v ⟨k, hk⟩ else 0)
  have hp : InEr r p := by
    refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk => ?_
    have hnot : ¬ k < N := by simpa [Finset.mem_range] using hk
    simp [p, hnot]
  refine ⟨⟨p, hp⟩, ?_⟩
  ext ⟨k, hk⟩
  simp [erTruncLin, p, hk]

lemma finrank_ker_projTailLin (r : ℝ) (hr : 0 ≤ r) (N : ℕ) :
    Module.Finite ℂ (LinearMap.ker (projTailLin r hr N)) ∧
    Module.finrank ℂ (LinearMap.ker (projTailLin r hr N)) = N := by
  let e : LinearMap.ker (projTailLin r hr N) ≃ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun h i => PowerSeries.coeff i.1 h.1.1
      map_add' := fun u v => by ext i; exact map_add _ _ _
      map_smul' := fun c u => by ext i; exact map_smul _ _ _
      invFun := fun v =>
        let p : PowerSeries ℂ := PowerSeries.mk (fun k => if hk : k < N then v ⟨k, hk⟩ else 0)
        ⟨⟨p, summable_of_ne_finset_zero (s := Finset.range N) fun k hk => by
          have hnot : ¬ k < N := by simpa [Finset.mem_range] using hk
          simp [p, hnot]⟩, by
          rw [LinearMap.mem_ker]
          ext k
          change PowerSeries.coeff k (projTail N p) = 0
          rw [coeff_projTail]
          split_ifs with hk
          · rfl
          · simp [p, hk]⟩
      left_inv := fun h => by
        ext k
        dsimp only
        rw [PowerSeries.coeff_mk]
        split_ifs with hk
        · rfl
        · have hker : projTailLin r hr N h.1 = 0 := h.2
          have hc := congrArg (fun x : zNSub r hr N => PowerSeries.coeff k x.1.1) hker
          change PowerSeries.coeff k (projTail N h.1.1) = 0 at hc
          rw [coeff_projTail] at hc
          simp only [hk, ↓reduceIte] at hc
          exact hc.symm
      right_inv := fun v => by
        ext ⟨k, hk⟩
        simp [hk] }
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi]
  simp

lemma finrank_quot_zNSub (r : ℝ) (hr : 0 ≤ r) (N : ℕ) :
    Module.Finite ℂ (ErSub r hr ⧸ zNSub r hr N) ∧
    Module.finrank ℂ (ErSub r hr ⧸ zNSub r hr N) = N := by
  have hker : LinearMap.ker (erTruncLin r hr N) = zNSub r hr N := by
    ext h
    simp only [LinearMap.mem_ker]
    constructor
    · intro hh k hk
      exact congrFun hh ⟨k, hk⟩
    · intro hh
      ext ⟨k, hk⟩
      exact hh k hk
  let e : (ErSub r hr ⧸ zNSub r hr N) ≃ₗ[ℂ] (Fin N → ℂ) :=
    (Submodule.quotEquivOfEq (zNSub r hr N) (LinearMap.ker (erTruncLin r hr N)) hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective (erTruncLin r hr N) (erTruncLin_surjective r hr N))
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi]
  simp

/-- Evaluation of a power series in E_r at α with ‖α‖ < r. -/
noncomputable def evalEr (α : ℂ) (h : PowerSeries ℂ) : ℂ :=
  ∑' m : ℕ, PowerSeries.coeff m h * α ^ m

/-- The shift operator S_α(h)(z) = (h(z) - h(α)) / (z - α) defined directly on coefficients. -/
noncomputable def shiftAlpha (α : ℂ) (h : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun k => ∑' m : ℕ, PowerSeries.coeff (k + m + 1) h * α ^ m)

@[simp]
lemma coeff_shiftAlpha (α : ℂ) (h : PowerSeries ℂ) (k : ℕ) :
    PowerSeries.coeff k (shiftAlpha α h) =
      ∑' m : ℕ, PowerSeries.coeff (k + m + 1) h * α ^ m :=
  PowerSeries.coeff_mk k _

lemma shiftAlpha_term_summable {r : ℝ} (hr : 0 < r) {α : ℂ} (hα : ‖α‖ < r)
    {h : PowerSeries ℂ} (hh : InEr r h) (k : ℕ) :
    Summable (fun m : ℕ => ‖PowerSeries.coeff (k + m + 1) h * α ^ m‖) := by
  have hshift : Summable (fun m : ℕ => ‖PowerSeries.coeff (m + (k + 1)) h‖ * r ^ (m + (k + 1))) :=
    (summable_nat_add_iff (k + 1)).mpr hh
  have hscaled : Summable (fun m : ℕ => (r ^ (k + 1))⁻¹ * (‖PowerSeries.coeff (m + (k + 1)) h‖ * r ^ (m + (k + 1)))) :=
    hshift.mul_left _
  refine hscaled.of_nonneg_of_le (fun m => norm_nonneg _) fun m => ?_
  have hidx : k + m + 1 = m + (k + 1) := by omega
  rw [hidx, norm_mul, norm_pow]
  have hpow : r ^ (m + (k + 1)) = r ^ m * r ^ (k + 1) := pow_add r m (k + 1)
  have hrp : r ^ (k + 1) ≠ 0 := pow_ne_zero _ hr.ne'
  calc
    ‖PowerSeries.coeff (m + (k + 1)) h‖ * ‖α‖ ^ m
      ≤ ‖PowerSeries.coeff (m + (k + 1)) h‖ * r ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hα.le m) (norm_nonneg _)
    _ = (r ^ (k + 1))⁻¹ * (‖PowerSeries.coeff (m + (k + 1)) h‖ * r ^ (m + (k + 1))) := by
        rw [hpow]
        field_simp [hrp]

lemma evalEr_term_summable {r : ℝ} (_hr : 0 < r) {α : ℂ} (hα : ‖α‖ < r)
    {h : PowerSeries ℂ} (hh : InEr r h) :
    Summable (fun m : ℕ => PowerSeries.coeff m h * α ^ m) := by
  have hnorm : Summable (fun m : ℕ => ‖PowerSeries.coeff m h * α ^ m‖) := by
    refine hh.of_nonneg_of_le (fun m => norm_nonneg _) fun m => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hα.le m) (norm_nonneg _)
  exact hnorm.of_norm

lemma shiftAlpha_inEr {r : ℝ} (hr : 0 < r) {α : ℂ} (hα : ‖α‖ < r)
    {h : PowerSeries ℂ} (hh : InEr r h) :
    InEr r (shiftAlpha α h) ∧ erNorm r (shiftAlpha α h) ≤ erNorm r h / (r - ‖α‖) := by
  let q : ℝ := ‖α‖ / r
  have hq0 : 0 ≤ q := div_nonneg (norm_nonneg _) hr.le
  have hq1 : q < 1 := (div_lt_one hr).mpr hα
  let F : ℕ → ℕ → ℝ := fun m k =>
    (‖PowerSeries.coeff (k + m + 1) h‖ * r ^ (k + m + 1)) * (q ^ m / r)
  have hF0 : ∀ m k, 0 ≤ F m k := fun m k => by
    dsimp [F]
    have := erNorm_term_nonneg hr.le h (k + m + 1)
    positivity
  have hF_row : ∀ m, Summable (F m) := by
    intro m
    have hshift : Summable (fun k : ℕ => ‖PowerSeries.coeff (k + (m + 1)) h‖ * r ^ (k + (m + 1))) :=
      (summable_nat_add_iff (m + 1)).mpr hh
    convert hshift.mul_right (q ^ m / r) using 1
  have hF_row_le : ∀ m, ∑' k : ℕ, F m k ≤ erNorm r h * (q ^ m / r) := by
    intro m
    have hshift : Summable (fun k : ℕ => ‖PowerSeries.coeff (k + (m + 1)) h‖ * r ^ (k + (m + 1))) :=
      (summable_nat_add_iff (m + 1)).mpr hh
    have heq : ∑' k : ℕ, F m k = (∑' k : ℕ, ‖PowerSeries.coeff (k + (m + 1)) h‖ * r ^ (k + (m + 1))) * (q ^ m / r) :=
      tsum_mul_right
    rw [heq]
    have hle_er : ∑' k : ℕ, ‖PowerSeries.coeff (k + (m + 1)) h‖ * r ^ (k + (m + 1)) ≤ erNorm r h := by
      have hsplit := hh.sum_add_tsum_nat_add (m + 1)
      have hfin_nonneg : 0 ≤ ∑ k ∈ Finset.range (m + 1), ‖PowerSeries.coeff k h‖ * r ^ k :=
        Finset.sum_nonneg fun k _ => erNorm_term_nonneg hr.le h k
      change ∑' k : ℕ, ‖PowerSeries.coeff (k + (m + 1)) h‖ * r ^ (k + (m + 1)) ≤
        ∑' k : ℕ, ‖PowerSeries.coeff k h‖ * r ^ k
      linarith
    exact mul_le_mul_of_nonneg_right hle_er (by positivity)
  have hgeom : Summable (fun m : ℕ => erNorm r h * (q ^ m / r)) := by
    have : (fun m : ℕ => erNorm r h * (q ^ m / r)) = fun m : ℕ => (erNorm r h / r) * q ^ m := by
      ext m; ring
    rw [this]
    exact (summable_geometric_of_lt_one hq0 hq1).mul_left (erNorm r h / r)
  have hF_sum : Summable (fun m : ℕ => ∑' k : ℕ, F m k) :=
    hgeom.of_nonneg_of_le (fun m => tsum_nonneg (hF0 m)) hF_row_le
  have hton := tonelli_nonneg hF0 hF_row hF_sum
  have hterm : ∀ k : ℕ, ‖PowerSeries.coeff k (shiftAlpha α h)‖ * r ^ k ≤ ∑' m : ℕ, F m k := by
    intro k
    rw [coeff_shiftAlpha]
    have hnsum := shiftAlpha_term_summable hr hα hh k
    calc
      ‖∑' m : ℕ, PowerSeries.coeff (k + m + 1) h * α ^ m‖ * r ^ k
        ≤ (∑' m : ℕ, ‖PowerSeries.coeff (k + m + 1) h * α ^ m‖) * r ^ k :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hnsum) (pow_nonneg hr.le k)
      _ = ∑' m : ℕ, ‖PowerSeries.coeff (k + m + 1) h * α ^ m‖ * r ^ k := tsum_mul_right.symm
      _ = ∑' m : ℕ, F m k := by
          congr 1; ext m
          dsimp [F, q]
          rw [norm_mul, norm_pow, div_pow, pow_succ, pow_add]
          field_simp [hr.ne']
  have hinEr : InEr r (shiftAlpha α h) :=
    hton.2.1.of_nonneg_of_le (erNorm_term_nonneg hr.le (shiftAlpha α h)) hterm
  refine ⟨hinEr, ?_⟩
  calc
    erNorm r (shiftAlpha α h)
      ≤ ∑' k : ℕ, ∑' m : ℕ, F m k := hinEr.tsum_le_tsum hterm hton.2.1
    _ = ∑' m : ℕ, ∑' k : ℕ, F m k := hton.2.2
    _ ≤ ∑' m : ℕ, erNorm r h * (q ^ m / r) := hF_sum.tsum_le_tsum hF_row_le hgeom
    _ = (erNorm r h / r) * ∑' m : ℕ, q ^ m := by
        rw [← tsum_mul_left]
        congr 1; ext m; ring
    _ = (erNorm r h / r) * (1 - q)⁻¹ := by
        rw [tsum_geometric_of_lt_one hq0 hq1]
    _ = erNorm r h / (r - ‖α‖) := by
        have hsub : r - ‖α‖ ≠ 0 := sub_ne_zero.mpr hα.ne'
        dsimp [q]
        field_simp [hr.ne', hsub]

lemma coeff_X_sub_C_mul (α : ℂ) (h : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.X - PowerSeries.C α) * h) =
      match n with
      | 0 => -α * PowerSeries.coeff 0 h
      | k + 1 => PowerSeries.coeff k h - α * PowerSeries.coeff (k + 1) h := by
  rw [sub_mul, map_sub, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul]
    ring
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]

lemma shiftAlpha_left_inv {r : ℝ} (hr : 0 < r) {α : ℂ} (hα : ‖α‖ < r)
    {h : PowerSeries ℂ} (hh : InEr r h) :
    shiftAlpha α ((PowerSeries.X - PowerSeries.C α) * h) = h := by
  ext k
  rw [coeff_shiftAlpha]
  let a : ℕ → ℂ := fun m => PowerSeries.coeff (k + m) h * α ^ m
  have ha_sum : Summable a := by
    have hnorm : Summable (fun m : ℕ => ‖a m‖) := by
      have hshift : Summable (fun m : ℕ => ‖PowerSeries.coeff (m + k) h‖ * r ^ (m + k)) :=
        (summable_nat_add_iff k).mpr hh
      have hscaled : Summable (fun m : ℕ => (r ^ k)⁻¹ * (‖PowerSeries.coeff (m + k) h‖ * r ^ (m + k))) :=
        hshift.mul_left _
      refine hscaled.of_nonneg_of_le (fun m => norm_nonneg _) fun m => ?_
      dsimp [a]
      rw [add_comm k m, norm_mul, norm_pow, pow_add]
      have hrk : r ^ k ≠ 0 := pow_ne_zero k hr.ne'
      calc
        ‖PowerSeries.coeff (m + k) h‖ * ‖α‖ ^ m
          ≤ ‖PowerSeries.coeff (m + k) h‖ * r ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hα.le m) (norm_nonneg _)
        _ = (r ^ k)⁻¹ * (‖PowerSeries.coeff (m + k) h‖ * (r ^ m * r ^ k)) := by
            field_simp [hrk]
    exact hnorm.of_norm
  have ha1_sum : Summable (fun m : ℕ => a (m + 1)) := (summable_nat_add_iff 1).mpr ha_sum
  have hfun : (fun m : ℕ => PowerSeries.coeff (k + m + 1) ((PowerSeries.X - PowerSeries.C α) * h) * α ^ m) =
      fun m : ℕ => a m - a (m + 1) := by
    ext m
    rw [coeff_X_sub_C_mul]
    dsimp [a]
    rw [show k + (m + 1) = k + m + 1 by omega, pow_succ']
    ring
  rw [hfun, ha_sum.tsum_sub ha1_sum]
  rw [ha_sum.tsum_eq_zero_add]
  simp [a]

lemma shiftAlpha_right_rel {r : ℝ} (hr : 0 < r) {α : ℂ} (hα : ‖α‖ < r)
    {h : PowerSeries ℂ} (hh : InEr r h) :
    (PowerSeries.X - PowerSeries.C α) * shiftAlpha α h = h - PowerSeries.C (evalEr α h) := by
  ext n
  rw [coeff_X_sub_C_mul, map_sub, PowerSeries.coeff_C]
  cases n with
  | zero =>
    simp only [↓reduceIte, coeff_shiftAlpha, zero_add]
    have heval := evalEr_term_summable hr hα hh
    rw [evalEr, heval.tsum_eq_zero_add]
    simp only [pow_zero, mul_one]
    rw [← tsum_mul_left]
    have hfun : (fun m : ℕ => -α * (PowerSeries.coeff (m + 1) h * α ^ m)) =
        fun m : ℕ => -(PowerSeries.coeff (m + 1) h * α ^ (m + 1)) := by
      ext m
      rw [pow_succ']
      ring
    rw [hfun, tsum_neg]
    ring
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero, coeff_shiftAlpha]
    have hsum : Summable (fun m : ℕ => PowerSeries.coeff (k + m + 1) h * α ^ m) :=
      (shiftAlpha_term_summable hr hα hh k).of_norm
    rw [hsum.tsum_eq_zero_add]
    simp only [add_zero, pow_zero, mul_one]
    rw [← tsum_mul_left]
    have hfun : (fun m : ℕ => α * (PowerSeries.coeff (k + 1 + m + 1) h * α ^ m)) =
        fun m : ℕ => PowerSeries.coeff (k + (m + 1) + 1) h * α ^ (m + 1) := by
      ext m
      have hidx : k + 1 + m + 1 = k + (m + 1) + 1 := by omega
      rw [hidx, pow_succ']
      ring
    rw [hfun]
    ring

/-- The linear shift operator S_α : ErSub r → ErSub r. -/
noncomputable def shiftAlphaLin {r : ℝ} (hr : 0 < r) (α : ℂ) (hα : ‖α‖ < r) :
    ErSub r hr.le →ₗ[ℂ] ErSub r hr.le where
  toFun h := ⟨shiftAlpha α h.1, (shiftAlpha_inEr hr hα h.2).1⟩
  map_add' u v := by
    ext k
    dsimp only
    rw [Submodule.coe_add, Submodule.coe_add, map_add, coeff_shiftAlpha, coeff_shiftAlpha,
      coeff_shiftAlpha]
    have hu := (shiftAlpha_term_summable hr hα u.2 k).of_norm
    have hv := (shiftAlpha_term_summable hr hα v.2 k).of_norm
    rw [← hu.tsum_add hv]
    congr 1; ext m
    rw [map_add, add_mul]
  map_smul' c u := by
    ext k
    dsimp only
    rw [Submodule.coe_smul, Submodule.coe_smul, map_smul, smul_eq_mul, coeff_shiftAlpha,
      coeff_shiftAlpha]
    rw [← tsum_mul_left]
    congr 1; ext m
    simp [map_smul, smul_eq_mul, mul_assoc]

lemma shiftAlphaLin_surjective {r : ℝ} (hr : 0 < r) (α : ℂ) (hα : ‖α‖ < r) :
    Function.Surjective (shiftAlphaLin hr α hα) := by
  intro w
  have hmul_in : InEr r ((PowerSeries.X - PowerSeries.C α) * w.1) :=
    inEr_mul hr.le (inEr_sub hr.le (inEr_X r) (inEr_C r α)) w.2
  refine ⟨⟨(PowerSeries.X - PowerSeries.C α) * w.1, hmul_in⟩, ?_⟩
  ext : 1
  exact shiftAlpha_left_inv hr hα w.2

lemma finrank_ker_shiftAlphaLin {r : ℝ} (hr : 0 < r) (α : ℂ) (hα : ‖α‖ < r) :
    Module.Finite ℂ (LinearMap.ker (shiftAlphaLin hr α hα)) ∧
    Module.finrank ℂ (LinearMap.ker (shiftAlphaLin hr α hα)) = 1 := by
  let oneEr : ErSub r hr.le := ⟨1, inEr_one r⟩
  let e : ℂ ≃ₗ[ℂ] LinearMap.ker (shiftAlphaLin hr α hα) :=
    { toFun := fun a => ⟨a • oneEr, by
        rw [LinearMap.mem_ker]
        ext k
        change PowerSeries.coeff k (shiftAlpha α (a • (1 : PowerSeries ℂ))) = 0
        rw [coeff_shiftAlpha]
        have hzero : ∀ m : ℕ, PowerSeries.coeff (k + m + 1) (a • (1 : PowerSeries ℂ)) * α ^ m = 0 := by
          intro m
          rw [map_smul, smul_eq_mul, PowerSeries.coeff_one]
          simp
        simp⟩
      map_add' := fun a b => by ext : 1; simp [add_smul]
      map_smul' := fun c a => by ext : 1; simp [mul_smul]
      invFun := fun h => evalEr α h.1.1
      left_inv := fun a => by
        dsimp only
        rw [evalEr, Submodule.coe_smul]
        have hts : ∑' m : ℕ, PowerSeries.coeff m (a • (1 : PowerSeries ℂ)) * α ^ m =
            PowerSeries.coeff 0 (a • (1 : PowerSeries ℂ)) * α ^ 0 := by
          refine tsum_eq_single 0 fun m hm => ?_
          simp only [map_smul, smul_eq_mul, PowerSeries.coeff_one, hm, ↓reduceIte, mul_zero,
            zero_mul]
        change ∑' m : ℕ, PowerSeries.coeff m (a • (1 : PowerSeries ℂ)) * α ^ m = a
        rw [hts]
        simp
      right_inv := fun h => by
        ext : 2
        have hker : shiftAlpha α h.1.1 = 0 := congrArg Subtype.val h.2
        have hrel := shiftAlpha_right_rel hr hα h.1.2
        rw [hker, mul_zero] at hrel
        have heq : h.1.1 = PowerSeries.C (evalEr α h.1.1) := eq_of_sub_eq_zero hrel.symm
        dsimp only
        rw [Submodule.coe_smul]
        change evalEr α h.1.1 • (1 : PowerSeries ℂ) = h.1.1
        calc
          evalEr α h.1.1 • (1 : PowerSeries ℂ) = PowerSeries.C (evalEr α h.1.1) := by
            rw [Algebra.smul_def, mul_one]; rfl
          _ = h.1.1 := heq.symm }
  refine ⟨Module.Finite.equiv e, ?_⟩
  rw [← e.finrank_eq, Module.finrank_self]

/-- Kernel dimension formula for composition of linear maps when the first map is surjective. -/
lemma finrank_ker_comp_surjective {V W U : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    (f : V →ₗ[ℂ] W) (g : W →ₗ[ℂ] U) (hf : Function.Surjective f)
    (hfk : Module.Finite ℂ (LinearMap.ker f)) (hgk : Module.Finite ℂ (LinearMap.ker g)) :
    Module.Finite ℂ (LinearMap.ker (g.comp f)) ∧
    Module.finrank ℂ (LinearMap.ker (g.comp f)) =
      Module.finrank ℂ (LinearMap.ker f) + Module.finrank ℂ (LinearMap.ker g) := by
  let φ : LinearMap.ker (g.comp f) →ₗ[ℂ] LinearMap.ker g :=
    { toFun := fun x => ⟨f x.1, x.2⟩
      map_add' := fun x y => by ext; exact map_add f x.1 y.1
      map_smul' := fun c x => by ext; exact map_smul f c x.1 }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    obtain ⟨v, rfl⟩ := hf w
    exact ⟨⟨v, hw⟩, rfl⟩
  let eKer : LinearMap.ker φ ≃ₗ[ℂ] LinearMap.ker f :=
    { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨⟨x.1, by simp⟩, by ext; exact x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hker_fin : Module.Finite ℂ (LinearMap.ker φ) := Module.Finite.equiv eKer.symm
  have hquot_equiv : (LinearMap.ker (g.comp f) ⧸ LinearMap.ker φ) ≃ₗ[ℂ] LinearMap.ker g :=
    LinearMap.quotKerEquivOfSurjective φ hφ_surj
  have hquot_fin : Module.Finite ℂ (LinearMap.ker (g.comp f) ⧸ LinearMap.ker φ) :=
    Module.Finite.equiv hquot_equiv.symm
  have hfin : Module.Finite ℂ (LinearMap.ker (g.comp f)) :=
    Module.Finite.of_submodule_quotient (LinearMap.ker φ)
  refine ⟨hfin, ?_⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, eKer.finrank_eq] at hrn
  omega

/-- Composition of shift operators S_{α_q} ∘ ... ∘ S_{α_1} over a list of roots inside ball 0 r. -/
noncomputable def SList {r : ℝ} (hr : 0 < r) :
    (l : List ℂ) → (∀ α ∈ l, ‖α‖ < r) → (ErSub r hr.le →ₗ[ℂ] ErSub r hr.le)
  | [], _ => LinearMap.id
  | α :: l', h =>
    (SList hr l' (fun β hβ => h β (List.mem_cons_of_mem α hβ))).comp
      (shiftAlphaLin hr α (h α List.mem_cons_self))

lemma SList_props {r : ℝ} (hr : 0 < r) (l : List ℂ) (hl : ∀ α ∈ l, ‖α‖ < r) :
    Function.Surjective (SList hr l hl) ∧
    Module.Finite ℂ (LinearMap.ker (SList hr l hl)) ∧
    Module.finrank ℂ (LinearMap.ker (SList hr l hl)) = l.length ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ h : ErSub r hr.le, erNorm r (SList hr l hl h).1 ≤ C * erNorm r h.1) ∧
    (∀ h : ErSub r hr.le,
      (SList hr l hl ⟨(l.map (fun α => PowerSeries.X - PowerSeries.C α)).prod * h.1,
        inEr_mul hr.le (by
          clear hl
          induction l with
          | nil => exact inEr_one r
          | cons α l' ih =>
            simp only [List.map_cons, List.prod_cons]
            exact inEr_mul hr.le (inEr_sub hr.le (inEr_X r) (inEr_C r α)) ih) h.2⟩).1 = h.1) := by
  induction l with
  | nil =>
    refine ⟨Function.surjective_id, ?_, ?_, ⟨1, zero_le_one, fun h => by simp [SList]⟩,
      fun h => by simp [SList]⟩
    · have hker : LinearMap.ker (LinearMap.id : ErSub r hr.le →ₗ[ℂ] ErSub r hr.le) = ⊥ :=
        LinearMap.ker_id
      rw [SList, hker]
      infer_instance
    · have hker : LinearMap.ker (LinearMap.id : ErSub r hr.le →ₗ[ℂ] ErSub r hr.le) = ⊥ :=
        LinearMap.ker_id
      rw [SList, hker]
      simp
  | cons α l' ih =>
    have hα : ‖α‖ < r := hl α List.mem_cons_self
    have hl' : ∀ β ∈ l', ‖β‖ < r := fun β hβ => hl β (List.mem_cons_of_mem α hβ)
    obtain ⟨hsurj', hfin', hrank', ⟨C', hC'0, hC'bd⟩, hlinv'⟩ := ih hl'
    have hsurjα := shiftAlphaLin_surjective hr α hα
    have ⟨hfinα, hrankα⟩ := finrank_ker_shiftAlphaLin hr α hα
    have ⟨hfin, hrank⟩ := finrank_ker_comp_surjective
      (shiftAlphaLin hr α hα) (SList hr l' hl') hsurjα hfinα hfin'
    refine ⟨hsurj'.comp hsurjα, hfin, ?_, ?_, ?_⟩
    · change Module.finrank ℂ (LinearMap.ker ((SList hr l' hl').comp (shiftAlphaLin hr α hα))) = _
      rw [hrank, hrankα, hrank']
      simp only [List.length_cons]
      omega
    · have hpos : 0 < r - ‖α‖ := sub_pos.mpr hα
      refine ⟨C' / (r - ‖α‖), div_nonneg hC'0 hpos.le, fun h => ?_⟩
      change erNorm r (SList hr l' hl' (shiftAlphaLin hr α hα h)).1 ≤ _
      calc
        erNorm r (SList hr l' hl' (shiftAlphaLin hr α hα h)).1
          ≤ C' * erNorm r (shiftAlphaLin hr α hα h).1 := hC'bd _
        _ ≤ C' * (erNorm r h.1 / (r - ‖α‖)) :=
            mul_le_mul_of_nonneg_left (shiftAlpha_inEr hr hα h.2).2 hC'0
        _ = (C' / (r - ‖α‖)) * erNorm r h.1 := by ring
    · intro h
      have hprod_in : InEr r ((l'.map (fun β => PowerSeries.X - PowerSeries.C β)).prod * h.1) :=
        inEr_mul hr.le (by
          clear hl hl' ih hsurj' hfin' hrank' hC'bd hlinv' hfin hrank
          induction l' with
          | nil => exact inEr_one r
          | cons β l'' ih'' =>
            simp only [List.map_cons, List.prod_cons]
            exact inEr_mul hr.le (inEr_sub hr.le (inEr_X r) (inEr_C r β)) ih'') h.2
      have hstep : shiftAlphaLin hr α hα
          ⟨((α :: l').map (fun β => PowerSeries.X - PowerSeries.C β)).prod * h.1,
            by
              simp only [List.map_cons, List.prod_cons, mul_assoc]
              exact inEr_mul hr.le (inEr_sub hr.le (inEr_X r) (inEr_C r α)) hprod_in⟩ =
          ⟨(l'.map (fun β => PowerSeries.X - PowerSeries.C β)).prod * h.1, hprod_in⟩ := by
        ext : 1
        change shiftAlpha α (((PowerSeries.X - PowerSeries.C α) *
          (l'.map (fun β => PowerSeries.X - PowerSeries.C β)).prod) * h.1) = _
        rw [mul_assoc]
        exact shiftAlpha_left_inv hr hα hprod_in
      change (SList hr l' hl' (shiftAlphaLin hr α hα _)).1 = h.1
      rw [hstep]
      exact hlinv' h

/-- Neumann series invertibility of (id + Ψ) on z^N E_r when Ψ is a strict contraction. -/
lemma neumann_bijective {r : ℝ} (hr : 0 < r) (N : ℕ)
    (Ψ : zNSub r hr.le N →ₗ[ℂ] zNSub r hr.le N)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hΨ : ∀ h : zNSub r hr.le N, erNorm r (Ψ h).1.1 ≤ θ * erNorm r h.1.1) :
    Function.Bijective (LinearMap.id (R := ℂ) (M := zNSub r hr.le N) + Ψ) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro h hh
    rw [LinearMap.add_apply, LinearMap.id_apply] at hh
    have hneg : (Ψ h).1.1 = -h.1.1 := by
      have h0 : h.1.1 + (Ψ h).1.1 = 0 := congrArg (fun x : zNSub r hr.le N => x.1.1) hh
      exact eq_neg_of_add_eq_zero_right h0
    have hle : erNorm r h.1.1 ≤ θ * erNorm r h.1.1 := by
      calc
        erNorm r h.1.1 = erNorm r (-h.1.1) := (erNorm_neg _).symm
        _ = erNorm r (Ψ h).1.1 := by rw [hneg]
        _ ≤ θ * erNorm r h.1.1 := hΨ h
    have hn0 : 0 ≤ erNorm r h.1.1 := erNorm_nonneg hr.le h.1.1
    have heq0 : erNorm r h.1.1 = 0 := by nlinarith
    have hps0 : h.1.1 = 0 := (erNorm_eq_zero_iff hr h.1.2).mp heq0
    ext : 2
    exact hps0
  · intro w
    let u : ℕ → zNSub r hr.le N := fun j => (-1 : ℂ) ^ j • (Ψ^[j] w)
    have hu_succ : ∀ j : ℕ, u (j + 1) = -Ψ (u j) := by
      intro j
      ext : 2
      change (((-1 : ℂ) ^ (j + 1)) • (Ψ^[j + 1] w)).1.1 = (-Ψ (((-1 : ℂ) ^ j) • (Ψ^[j] w))).1.1
      rw [Function.iterate_succ_apply', map_smul]
      simp only [Submodule.coe_neg, Submodule.coe_smul]
      rw [pow_succ', neg_one_mul, neg_smul]
    have hu_norm : ∀ j : ℕ, erNorm r (u j).1.1 ≤ θ ^ j * erNorm r w.1.1 := by
      intro j
      induction j with
      | zero => simp [u]
      | succ j ih =>
        rw [hu_succ j]
        change erNorm r (-(Ψ (u j)).1.1) ≤ _
        rw [erNorm_neg]
        calc
          erNorm r (Ψ (u j)).1.1 ≤ θ * erNorm r (u j).1.1 := hΨ (u j)
          _ ≤ θ * (θ ^ j * erNorm r w.1.1) := mul_le_mul_of_nonneg_left ih hθ0
          _ = θ ^ (j + 1) * erNorm r w.1.1 := by rw [pow_succ']; ring
    have hu_sum : Summable (fun j : ℕ => erNorm r (u j).1.1) :=
      ((summable_geometric_of_lt_one hθ0 hθ1).mul_right (erNorm r w.1.1)).of_nonneg_of_le
        (fun j => erNorm_nonneg hr.le _) hu_norm
    let yPS : PowerSeries ℂ := tsumPS (fun j => (u j).1.1)
    have hy_inEr : InEr r yPS := (tsumPS_inEr hr (fun j => (u j).1.2) hu_sum).1
    have hy_van : ∀ k < N, PowerSeries.coeff k yPS = 0 := by
      intro k hk
      rw [coeff_tsumPS]
      have hz : ∀ j : ℕ, PowerSeries.coeff k (u j).1.1 = 0 := fun j => (u j).2 k hk
      simp [hz]
    let y : zNSub r hr.le N := ⟨⟨yPS, hy_inEr⟩, hy_van⟩
    refine ⟨y, ?_⟩
    ext n
    change PowerSeries.coeff n y.1.1 + PowerSeries.coeff n (Ψ y).1.1 = PowerSeries.coeff n w.1.1
    have hcoeff_y : Filter.Tendsto (fun M : ℕ => ∑ j ∈ Finset.range M, PowerSeries.coeff n (u j).1.1)
        Filter.atTop (nhds (PowerSeries.coeff n y.1.1)) := by
      simpa only [y, yPS, coeff_tsumPS] using
        (tsumPS_coeff_summable hr (fun j => (u j).1.2) hu_sum n).hasSum.tendsto_sum_nat
    have htail_zero : Filter.Tendsto (fun M : ℕ => ∑' j : ℕ, erNorm r (u (j + M)).1.1)
        Filter.atTop (nhds 0) := by
      have heq : (fun M : ℕ => ∑' j : ℕ, erNorm r (u (j + M)).1.1) =
          fun M : ℕ => (∑' j : ℕ, erNorm r (u j).1.1) - ∑ j ∈ Finset.range M, erNorm r (u j).1.1 := by
        ext M
        exact eq_sub_of_add_eq' (hu_sum.sum_add_tsum_nat_add M)
      rw [heq]
      simpa using (tendsto_const_nhds (x := ∑' j : ℕ, erNorm r (u j).1.1)).sub
        hu_sum.hasSum.tendsto_sum_nat
    have hcoeff_Psi : Filter.Tendsto
        (fun M : ℕ => ∑ j ∈ Finset.range M, PowerSeries.coeff n (Ψ (u j)).1.1)
        Filter.atTop (nhds (PowerSeries.coeff n (Ψ y).1.1)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hrn : 0 < r ^ n := pow_pos hr n
      have hscale : Filter.Tendsto (fun M : ℕ => (θ / r ^ n) * ∑' j : ℕ, erNorm r (u (j + M)).1.1)
          Filter.atTop (nhds 0) := by
        simpa using htail_zero.const_mul (θ / r ^ n)
      obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hscale) ε hε
      refine ⟨M₀, fun M hM => ?_⟩
      let SM : zNSub r hr.le N := ∑ j ∈ Finset.range M, u j
      have hdiff_eq : PowerSeries.coeff n (Ψ y).1.1 -
          ∑ j ∈ Finset.range M, PowerSeries.coeff n (Ψ (u j)).1.1 =
          PowerSeries.coeff n (Ψ (y - SM)).1.1 := by
        dsimp only [SM]
        rw [map_sub Ψ, map_sum Ψ]
        simp only [Submodule.coe_sub, Submodule.coe_sum, map_sub, map_sum]
      rw [dist_eq_norm, norm_sub_rev, hdiff_eq]
      have hterm_le : ‖PowerSeries.coeff n (Ψ (y - SM)).1.1‖ * r ^ n ≤
          erNorm r (Ψ (y - SM)).1.1 :=
        (Ψ (y - SM)).1.2.le_tsum n (fun m _ => erNorm_term_nonneg hr.le _ m)
      have hPsi_le : erNorm r (Ψ (y - SM)).1.1 ≤ θ * erNorm r (y - SM).1.1 := hΨ (y - SM)
      have hsub_le : erNorm r (y - SM).1.1 ≤ ∑' j : ℕ, erNorm r (u (j + M)).1.1 := by
        have hcoe : (y - SM).1.1 = yPS - ∑ j ∈ Finset.range M, (u j).1.1 := by
          simp [SM, y]
        rw [hcoe]
        exact tsumPS_sub_finset_sum_bound hr (fun j => (u j).1.2) hu_sum M
      have hbound : ‖PowerSeries.coeff n (Ψ (y - SM)).1.1‖ ≤
          (θ / r ^ n) * ∑' j : ℕ, erNorm r (u (j + M)).1.1 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hrn]
        exact hterm_le.trans (hPsi_le.trans (mul_le_mul_of_nonneg_left hsub_le hθ0))
      have hlt := hM₀ M hM
      rw [dist_zero_right, Real.norm_of_nonneg (by
        have hts : 0 ≤ ∑' j : ℕ, erNorm r (u (j + M)).1.1 := tsum_nonneg fun j => erNorm_nonneg hr.le _
        positivity)] at hlt
      exact hbound.trans_lt hlt
    have hsum_tend := hcoeff_y.add hcoeff_Psi
    have htelesc : ∀ M : ℕ,
        (∑ j ∈ Finset.range M, PowerSeries.coeff n (u j).1.1) +
        (∑ j ∈ Finset.range M, PowerSeries.coeff n (Ψ (u j)).1.1) =
        PowerSeries.coeff n w.1.1 - PowerSeries.coeff n (u M).1.1 := by
      intro M
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : ℕ,
          PowerSeries.coeff n (u j).1.1 + PowerSeries.coeff n (Ψ (u j)).1.1 =
          PowerSeries.coeff n (u j).1.1 - PowerSeries.coeff n (u (j + 1)).1.1 := by
        intro j
        rw [hu_succ j]
        simp [sub_eq_add_neg]
      simp_rw [hterm]
      rw [Finset.sum_range_sub' (fun j => PowerSeries.coeff n (u j).1.1) M]
      simp [u]
    have huM_zero : Filter.Tendsto (fun M : ℕ => PowerSeries.coeff n (u M).1.1) Filter.atTop (nhds 0) :=
      (tsumPS_coeff_summable hr (fun j => (u j).1.2) hu_sum n).tendsto_atTop_zero
    have hw_tend : Filter.Tendsto
        (fun M : ℕ =>
          (∑ j ∈ Finset.range M, PowerSeries.coeff n (u j).1.1) +
          (∑ j ∈ Finset.range M, PowerSeries.coeff n (Ψ (u j)).1.1))
        Filter.atTop (nhds (PowerSeries.coeff n w.1.1)) := by
      simp_rw [htelesc]
      simpa using tendsto_const_nhds.sub huM_zero
    exact tendsto_nhds_unique hsum_tend hw_tend

/-! ### Section 4b: Lemma 3.2 (Difference operator on B) -/

/-- The C-linear difference operator L = ∑ j, b_j * sigmaB (c_j) on B. -/
noncomputable def diffOpLin {s : ℕ} (c : Fin s → ℂ) (b : Fin s → B) : B →ₗ[ℂ] B where
  toFun f := ∑ j : Fin s, b j * sigmaB (c j) f
  map_add' f g := by
    simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [map_smul, Algebra.mul_smul_comm, Finset.smul_sum, RingHom.id_apply]

/-- The subspace O(D) of PowerSeries ℂ. -/
def ODSub : Submodule ℂ (PowerSeries ℂ) :=
  { carrier := { h : PowerSeries ℂ | InOD h }
    zero_mem' := inOD_zero
    , add_mem' := fun hu hv => inOD_add hu hv
    smul_mem' := fun c _ hu => inOD_smul c hu }

/-- The exponential polynomial gPS = ∑ j, d_j exp(c_j z) as a formal power series. -/
noncomputable def diffG {s : ℕ} (c : Fin s → ℂ) (b : Fin s → B) : PowerSeries ℂ :=
  ∑ j : Fin s, (PowerSeries.coeff 0 (b j).1) • expPS (c j)

/-- The entire function g(z) = ∑ j, d_j exp(c_j z). -/
noncomputable def diffGFun {s : ℕ} (c : Fin s → ℂ) (b : Fin s → B) (z : ℂ) : ℂ :=
  ∑ j : Fin s, PowerSeries.coeff 0 (b j).1 * Complex.exp (c j * z)

lemma diffGFun_differentiable {s : ℕ} (c : Fin s → ℂ) (b : Fin s → B) :
    Differentiable ℂ (diffGFun c b) := by
  unfold diffGFun
  exact Differentiable.fun_sum fun j _ =>
    (differentiable_const _).mul ((differentiable_const _).mul differentiable_id).cexp

lemma taylorPS_diffGFun {s : ℕ} (c : Fin s → ℂ) (b : Fin s → B) :
    taylorPS (diffGFun c b) = diffG c b := by
  unfold diffGFun diffG
  rw [taylorPS_sum Finset.univ]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [taylorPS_const_mul, taylorPS_exp_mul]
  · intro j _
    exact contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).cexp)

lemma diffG_inEr {s : ℕ} (c : Fin s → ℂ) (b : Fin s → B) {r : ℝ} (hr : 0 ≤ r) :
    InEr r (diffG c b) :=
  inEr_sum hr Finset.univ _ fun j _ => inEr_smul _ (expPS_inEr (c j) r hr)

/-- The convolution perturbation U(h) = ∑ j, bor(b_j) * (exp(c_j z) * h). -/
noncomputable def diffUPS {s : ℕ} (c : Fin s → ℂ) (b : Fin s → B) :
    PowerSeries ℂ →ₗ[ℂ] PowerSeries ℂ where
  toFun h := ∑ j : Fin s, convPS (bor (b j).1) (expPS (c j) * h)
  map_add' u v := by
    simp only [mul_add, convPS_add_right, Finset.sum_add_distrib]
  map_smul' a u := by
    simp only [Algebra.mul_smul_comm, convPS_smul_right, Finset.smul_sum, RingHom.id_apply]

/-- The Borel-conjugated operator Phi(h) = gPS * h + U(h). -/
noncomputable def diffPhiPS {s : ℕ} (c : Fin s → ℂ) (b : Fin s → B) :
    PowerSeries ℂ →ₗ[ℂ] PowerSeries ℂ where
  toFun h := diffG c b * h + diffUPS c b h
  map_add' u v := by
    simp only [mul_add, map_add]
    abel
  map_smul' a u := by
    simp only [Algebra.mul_smul_comm, map_smul, smul_add, RingHom.id_apply]

lemma coeff_mul_vanish_of_vanish {u h : PowerSeries ℂ} {N : ℕ}
    (hvan : ∀ k < N, PowerSeries.coeff k h = 0) :
    ∀ k < N, PowerSeries.coeff k (u * h) = 0 := by
  intro k hk
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [mem_antidiagonal] at hp
  have hlt : p.2 < N := by omega
  rw [hvan p.2 hlt, mul_zero]

lemma diffUPS_bound {s : ℕ} (c : Fin s → ℂ) (b : Fin s → B) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C_r : ℝ, 0 ≤ C_r ∧ ∀ (N : ℕ) (h : PowerSeries ℂ), InEr r h →
      (∀ k < N, PowerSeries.coeff k h = 0) →
      InEr r (diffUPS c b h) ∧ erNorm r (diffUPS c b h) ≤ (C_r / (N + 1 : ℝ)) * erNorm r h := by
  let C_r : ℝ := r * ∑ j : Fin s, erNorm r (bor (b j).1) * erNorm r (expPS (c j))
  have hCr0 : 0 ≤ C_r := by
    refine mul_nonneg hr0.le (Finset.sum_nonneg fun j _ => ?_)
    exact mul_nonneg (erNorm_nonneg hr0.le _) (erNorm_nonneg hr0.le _)
  refine ⟨C_r, hCr0, fun N h hh hvan => ?_⟩
  have hterm : ∀ j : Fin s,
      InEr r (convPS (bor (b j).1) (expPS (c j) * h)) ∧
      erNorm r (convPS (bor (b j).1) (expPS (c j) * h)) ≤
        (r / (N + 1 : ℝ)) * erNorm r (bor (b j).1) * (erNorm r (expPS (c j)) * erNorm r h) := by
    intro j
    have hbj : InEr r (bor (b j).1) := (b j).2 r hr0 hr1
    have hexp : InEr r (expPS (c j)) := expPS_inEr (c j) r hr0.le
    have hmul : InEr r (expPS (c j) * h) := inEr_mul hr0.le hexp hh
    have hcb := convPS_bound hr0 N hbj hmul (coeff_mul_vanish_of_vanish hvan)
    refine ⟨hcb.1, ?_⟩
    have hcoeff_nn : 0 ≤ (r / (N + 1 : ℝ)) * erNorm r (bor (b j).1) := by
      have := erNorm_nonneg hr0.le (bor (b j).1)
      positivity
    exact hcb.2.trans (mul_le_mul_of_nonneg_left (erNorm_mul_le hr0.le hexp hh) hcoeff_nn)
  have hinEr : InEr r (diffUPS c b h) :=
    inEr_sum hr0.le Finset.univ _ (fun j _ => (hterm j).1)
  refine ⟨hinEr, ?_⟩
  calc
    erNorm r (diffUPS c b h)
      ≤ ∑ j : Fin s, erNorm r (convPS (bor (b j).1) (expPS (c j) * h)) :=
        erNorm_sum_le hr0.le Finset.univ _ (fun j _ => (hterm j).1)
    _ ≤ ∑ j : Fin s,
          (r / (N + 1 : ℝ)) * erNorm r (bor (b j).1) * (erNorm r (expPS (c j)) * erNorm r h) :=
        Finset.sum_le_sum fun j _ => (hterm j).2
    _ = (C_r / (N + 1 : ℝ)) * erNorm r h := by
        dsimp [C_r]
        rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring

lemma diffUPS_inEr {s : ℕ} (c : Fin s → ℂ) (b : Fin s → B) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {h : PowerSeries ℂ} (hh : InEr r h) : InEr r (diffUPS c b h) := by
  obtain ⟨_, _, hbd⟩ := diffUPS_bound c b hr0 hr1
  exact (hbd 0 h hh (fun k hk => absurd hk (Nat.not_lt_zero k))).1

lemma diffPhiPS_inEr {s : ℕ} (c : Fin s → ℂ) (b : Fin s → B) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {h : PowerSeries ℂ} (hh : InEr r h) : InEr r (diffPhiPS c b h) :=
  inEr_add hr0.le (inEr_mul hr0.le (diffG_inEr c b hr0.le) hh) (diffUPS_inEr c b hr0 hr1 hh)

lemma diffPhiPS_inOD {s : ℕ} (c : Fin s → ℂ) (b : Fin s → B) {h : PowerSeries ℂ}
    (hh : InOD h) : InOD (diffPhiPS c b h) :=
  fun r hr0 hr1 => diffPhiPS_inEr c b hr0 hr1 (hh r hr0 hr1)

/-- Restriction of diffUPS to ErSub r. -/
noncomputable def diffUEr {s : ℕ} (c : Fin s → ℂ) (b : Fin s → B)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : ErSub r hr0.le →ₗ[ℂ] ErSub r hr0.le where
  toFun h := ⟨diffUPS c b h.1, diffUPS_inEr c b hr0 hr1 h.2⟩
  map_add' u v := by ext : 1; exact map_add (diffUPS c b) u.1 v.1
  map_smul' a u := by ext : 1; exact map_smul (diffUPS c b) a u.1

/-- Restriction of diffPhiPS to ErSub r. -/
noncomputable def diffPhiEr {s : ℕ} (c : Fin s → ℂ) (b : Fin s → B)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : ErSub r hr0.le →ₗ[ℂ] ErSub r hr0.le where
  toFun h := ⟨diffPhiPS c b h.1, diffPhiPS_inEr c b hr0 hr1 h.2⟩
  map_add' u v := by ext : 1; exact map_add (diffPhiPS c b) u.1 v.1
  map_smul' a u := by ext : 1; exact map_smul (diffPhiPS c b) a u.1

/-- Restriction of diffPhiPS to ODSub. -/
noncomputable def diffPhiOD {s : ℕ} (c : Fin s → ℂ) (b : Fin s → B) :
    ODSub →ₗ[ℂ] ODSub where
  toFun h := ⟨diffPhiPS c b h.1, diffPhiPS_inOD c b h.2⟩
  map_add' u v := by ext : 1; exact map_add (diffPhiPS c b) u.1 v.1
  map_smul' a u := by ext : 1; exact map_smul (diffPhiPS c b) a u.1

lemma bor_diffOpLin {s : ℕ} (c : Fin s → ℂ) (b : Fin s → B) {f : B}
    (hf : PowerSeries.coeff 0 (f : PowerSeries ℂ) = 0) :
    PowerSeries.coeff 0 ((diffOpLin c b f : B) : PowerSeries ℂ) = 0 ∧
    bor ((diffOpLin c b f : B) : PowerSeries ℂ) = diffPhiPS c b (bor (f : PowerSeries ℂ)) := by
  have hval : ((diffOpLin c b f : B) : PowerSeries ℂ) =
      ∑ j : Fin s, (b j : PowerSeries ℂ) * sigmaPS (c j) (f : PowerSeries ℂ) := by
    simp [diffOpLin]
  constructor
  · rw [hval, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_sigmaPS]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hf, mul_zero]
  · rw [hval]
    have hbor_sum : ∀ (t : Finset (Fin s)) (F : Fin s → PowerSeries ℂ),
        bor (∑ j ∈ t, F j) = ∑ j ∈ t, bor (F j) := by
      intro t F
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih => rw [Finset.sum_insert ha, bor_add, ih, Finset.sum_insert ha]
    rw [hbor_sum]
    have hterm : ∀ j : Fin s,
        bor ((b j : PowerSeries ℂ) * sigmaPS (c j) (f : PowerSeries ℂ)) =
        ((PowerSeries.coeff 0 (b j).1) • expPS (c j)) * bor (f : PowerSeries ℂ) +
        convPS (bor (b j).1) (expPS (c j) * bor (f : PowerSeries ℂ)) := by
      intro j
      rw [bor_mul_general, coeff_zero_sigmaPS, hf, zero_smul, add_zero, bor_sigmaPS,
        Algebra.smul_mul_assoc]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    rfl

lemma list_prod_X_sub_C_inEr {r : ℝ} (hr : 0 ≤ r) (l : List ℂ) :
    InEr r (l.map (fun α => PowerSeries.X - PowerSeries.C α)).prod := by
  induction l with
  | nil => exact inEr_one r
  | cons α l' ih =>
    simp only [List.map_cons, List.prod_cons]
    exact inEr_mul hr (inEr_sub hr (inEr_X r) (inEr_C r α)) ih

/-- Abstract rank-nullity splitting lemma for Equation (4). -/
lemma rank_nullity_split {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Z : Submodule ℂ V) (Φ : V →ₗ[ℂ] V) (A : V →ₗ[ℂ] Z) (N q : ℕ)
    (hZ_fin : Module.Finite ℂ (V ⧸ Z)) (hZ_rank : Module.finrank ℂ (V ⧸ Z) = N)
    (hA_fin : Module.Finite ℂ (LinearMap.ker A)) (hA_rank : Module.finrank ℂ (LinearMap.ker A) = q + N)
    (hbij : Function.Bijective (A.comp (Φ.comp Z.subtype))) :
    Module.Finite ℂ (LinearMap.ker Φ) ∧
    Module.Finite ℂ (V ⧸ LinearMap.range Φ) ∧
    Module.finrank ℂ (V ⧸ LinearMap.range Φ) = q + Module.finrank ℂ (LinearMap.ker Φ) := by
  let eInv : Z ≃ₗ[ℂ] Z := LinearEquiv.ofBijective (A.comp (Φ.comp Z.subtype)) hbij
  have heInv_apply : ∀ z : Z, eInv z = A (Φ z.1) := fun _ => rfl
  let W : Submodule ℂ V := Z.map Φ
  let projKerA : V →ₗ[ℂ] LinearMap.ker A :=
    { toFun := fun x =>
        ⟨x - Φ (eInv.symm (A x)).1, by
          rw [LinearMap.mem_ker, map_sub, ← heInv_apply, eInv.apply_symm_apply, sub_self]⟩
      map_add' := fun x y => by
        ext
        simp only [Submodule.coe_add, map_add]
        abel
      map_smul' := fun a x => by
        ext
        simp only [Submodule.coe_smul, map_smul, RingHom.id_apply, smul_sub] }
  have hproj_W : W ≤ LinearMap.ker projKerA := by
    rintro y ⟨z, hz, rfl⟩
    rw [LinearMap.mem_ker]
    ext
    change Φ z - Φ (eInv.symm (A (Φ z))).1 = 0
    have heq : A (Φ z) = eInv ⟨z, hz⟩ := rfl
    rw [heq, eInv.symm_apply_apply, sub_self]
  let eQW : LinearMap.ker A ≃ₗ[ℂ] (V ⧸ W) :=
    { toFun := fun x => W.mkQ x.1
      map_add' := fun x y => map_add W.mkQ x.1 y.1
      map_smul' := fun a x => map_smul W.mkQ a x.1
      invFun := Submodule.liftQ W projKerA hproj_W
      left_inv := fun x => by
        dsimp only
        rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
        ext
        have hAx : A x.1 = 0 := x.2
        change x.1 - Φ (eInv.symm (A x.1)).1 = x.1
        rw [hAx, map_zero]
        simp
      right_inv := fun s => by
        induction s using Submodule.Quotient.induction_on with
        | _ x =>
          dsimp only
          change W.mkQ (Submodule.liftQ W projKerA hproj_W (Submodule.Quotient.mk x)).1 =
            Submodule.Quotient.mk x
          rw [Submodule.liftQ_apply]
          change W.mkQ (x - Φ (eInv.symm (A x)).1) = W.mkQ x
          rw [map_sub, sub_eq_self]
          exact (Submodule.Quotient.mk_eq_zero W).mpr ⟨(eInv.symm (A x)).1, (eInv.symm (A x)).2, rfl⟩ }
  have hQW_fin : Module.Finite ℂ (V ⧸ W) := Module.Finite.equiv eQW
  have hQW_rank : Module.finrank ℂ (V ⧸ W) = q + N := by
    rw [← eQW.finrank_eq, hA_rank]
  have hmapQ : Z ≤ W.comap Φ := fun z hz => ⟨z, hz, rfl⟩
  let Φbar : (V ⧸ Z) →ₗ[ℂ] (V ⧸ W) := Submodule.mapQ Z W Φ hmapQ
  have hker_to : ∀ x : LinearMap.ker Φ, Z.mkQ x.1 ∈ LinearMap.ker Φbar := by
    intro x
    rw [LinearMap.mem_ker]
    change W.mkQ (Φ x.1) = 0
    have h0 : Φ x.1 = 0 := x.2
    rw [h0, map_zero]
  let kerMap : LinearMap.ker Φ →ₗ[ℂ] LinearMap.ker Φbar :=
    { toFun := fun x => ⟨Z.mkQ x.1, hker_to x⟩
      map_add' := fun x y => by ext; exact map_add _ _ _
      map_smul' := fun a x => by ext; exact map_smul _ _ _ }
  have hkerMap_bij : Function.Bijective kerMap := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hmk : Z.mkQ x.1 = 0 := congrArg Subtype.val hx
      have hmem : x.1 ∈ Z := (Submodule.Quotient.mk_eq_zero Z).mp hmk
      have h0 : Φ x.1 = 0 := x.2
      have he0 : eInv ⟨x.1, hmem⟩ = 0 := by
        rw [heInv_apply, h0, map_zero]
      have hz0 : (⟨x.1, hmem⟩ : Z) = 0 := eInv.injective (by simpa using he0)
      exact Subtype.ext (congrArg (Subtype.val : Z → V) hz0)
    · rintro ⟨s, hs⟩
      induction s using Submodule.Quotient.induction_on with
      | _ x =>
        rw [LinearMap.mem_ker] at hs
        change W.mkQ (Φ x) = 0 at hs
        have hW : Φ x ∈ W := (Submodule.Quotient.mk_eq_zero W).mp hs
        rcases hW with ⟨z, hz, hzx⟩
        refine ⟨⟨x - z, by rw [LinearMap.mem_ker, map_sub, hzx, sub_self]⟩, ?_⟩
        ext
        change Z.mkQ (x - z) = Z.mkQ x
        rw [map_sub]
        simp only [Submodule.mkQ_apply]
        rw [(Submodule.Quotient.mk_eq_zero Z).mpr hz, sub_zero]
  let eKer : LinearMap.ker Φ ≃ₗ[ℂ] LinearMap.ker Φbar :=
    LinearEquiv.ofBijective kerMap hkerMap_bij
  have hkerΦ_fin : Module.Finite ℂ (LinearMap.ker Φ) := Module.Finite.equiv eKer.symm
  have hW_le_range : W ≤ LinearMap.range Φ := by
    rintro y ⟨z, _, rfl⟩
    exact ⟨z, rfl⟩
  have hrangeΦbar : LinearMap.range Φbar = (LinearMap.range Φ).map W.mkQ := by
    ext s
    induction s using Submodule.Quotient.induction_on with
    | _ y =>
      constructor
      · rintro ⟨p, hp⟩
        induction p using Submodule.Quotient.induction_on with
        | _ x =>
          change W.mkQ (Φ x) = W.mkQ y at hp
          exact ⟨Φ x, ⟨x, rfl⟩, hp⟩
      · rintro ⟨_, ⟨x, rfl⟩, hxy⟩
        exact ⟨Z.mkQ x, hxy⟩
  let eCoker : ((V ⧸ W) ⧸ LinearMap.range Φbar) ≃ₗ[ℂ] (V ⧸ LinearMap.range Φ) :=
    (Submodule.quotEquivOfEq (LinearMap.range Φbar) ((LinearMap.range Φ).map W.mkQ) hrangeΦbar).trans
      (Submodule.quotientQuotientEquivQuotient W (LinearMap.range Φ) hW_le_range)
  have hcoker_fin : Module.Finite ℂ (V ⧸ LinearMap.range Φ) := Module.Finite.equiv eCoker
  have hrn1 := LinearMap.finrank_range_add_finrank_ker Φbar
  have hrn2 := Submodule.finrank_quotient_add_finrank (LinearMap.range Φbar)
  rw [hZ_rank, ← eKer.finrank_eq] at hrn1
  rw [hQW_rank, eCoker.finrank_eq] at hrn2
  refine ⟨hkerΦ_fin, hcoker_fin, ?_⟩
  omega

/-- Bounded surjective left inverse S to multiplication by diffG c b on E_r. -/
lemma diffPhiEr_left_inv {s : ℕ} (c : Fin s → ℂ) (b : Fin s → B)
    {r : ℝ} (hr0 : 0 < r)
    (l_in : List ℂ) (hl_in : ∀ α ∈ l_in, ‖α‖ < r)
    (aPS aInvPS : PowerSeries ℂ) (ha_in : InEr r aPS) (haInv_in : InEr r aInvPS)
    (ha_mul : aPS * aInvPS = 1)
    (hg_fac : diffG c b = aPS * (l_in.map (fun α => PowerSeries.X - PowerSeries.C α)).prod) :
    ∃ (S : ErSub r hr0.le →ₗ[ℂ] ErSub r hr0.le) (C_S : ℝ),
      Function.Surjective S ∧
      Module.Finite ℂ (LinearMap.ker S) ∧
      Module.finrank ℂ (LinearMap.ker S) = l_in.length ∧
      0 ≤ C_S ∧
      (∀ h : ErSub r hr0.le, erNorm r (S h).1 ≤ C_S * erNorm r h.1) ∧
      (∀ h : ErSub r hr0.le,
        (S ⟨diffG c b * h.1, inEr_mul hr0.le (diffG_inEr c b hr0.le) h.2⟩).1 = h.1) := by
  let mulAInv : ErSub r hr0.le →ₗ[ℂ] ErSub r hr0.le :=
    { toFun := fun h => ⟨aInvPS * h.1, inEr_mul hr0.le haInv_in h.2⟩
      map_add' := fun u v => by ext : 1; exact mul_add _ _ _
      map_smul' := fun x u => by ext : 1; exact Algebra.mul_smul_comm _ _ _ }
  have hmulAInv_surj : Function.Surjective mulAInv := by
    intro w
    refine ⟨⟨aPS * w.1, inEr_mul hr0.le ha_in w.2⟩, ?_⟩
    ext : 1
    change aInvPS * (aPS * w.1) = w.1
    rw [← mul_assoc, mul_comm aInvPS aPS, ha_mul, one_mul]
  have hmulAInv_ker : LinearMap.ker mulAInv = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro h hh
    have h0 : aInvPS * h.1 = 0 := congrArg Subtype.val hh
    ext : 1
    calc
      h.1 = 1 * h.1 := (one_mul _).symm
      _ = (aPS * aInvPS) * h.1 := by rw [ha_mul]
      _ = aPS * (aInvPS * h.1) := mul_assoc _ _ _
      _ = aPS * 0 := by rw [h0]
      _ = 0 := mul_zero _
  have hmulAInv_fin : Module.Finite ℂ (LinearMap.ker mulAInv) := by
    rw [hmulAInv_ker]; infer_instance
  have hmulAInv_rank : Module.finrank ℂ (LinearMap.ker mulAInv) = 0 := by
    rw [hmulAInv_ker]; simp
  obtain ⟨hSL_surj, hSL_fin, hSL_rank, ⟨C_L, hCL0, hCLbd⟩, hSL_linv⟩ := SList_props hr0 l_in hl_in
  let S : ErSub r hr0.le →ₗ[ℂ] ErSub r hr0.le := (SList hr0 l_in hl_in).comp mulAInv
  have hS_surj : Function.Surjective S := hSL_surj.comp hmulAInv_surj
  have ⟨hS_fin, hS_rank'⟩ := finrank_ker_comp_surjective mulAInv (SList hr0 l_in hl_in)
    hmulAInv_surj hmulAInv_fin hSL_fin
  have hS_rank : Module.finrank ℂ (LinearMap.ker S) = l_in.length := by
    rw [hS_rank', hmulAInv_rank, hSL_rank, zero_add]
  let C_S : ℝ := C_L * erNorm r aInvPS
  have hCS0 : 0 ≤ C_S := mul_nonneg hCL0 (erNorm_nonneg hr0.le _)
  refine ⟨S, C_S, hS_surj, hS_fin, hS_rank, hCS0, ?_, ?_⟩
  · intro h
    calc
      erNorm r (S h).1 = erNorm r (SList hr0 l_in hl_in (mulAInv h)).1 := rfl
      _ ≤ C_L * erNorm r (mulAInv h).1 := hCLbd (mulAInv h)
      _ ≤ C_L * (erNorm r aInvPS * erNorm r h.1) :=
          mul_le_mul_of_nonneg_left (erNorm_mul_le hr0.le haInv_in h.2) hCL0
      _ = C_S * erNorm r h.1 := by dsimp [C_S]; ring
  · intro h
    have hstep : mulAInv ⟨diffG c b * h.1, inEr_mul hr0.le (diffG_inEr c b hr0.le) h.2⟩ =
        ⟨(l_in.map (fun α => PowerSeries.X - PowerSeries.C α)).prod * h.1,
          inEr_mul hr0.le (list_prod_X_sub_C_inEr hr0.le l_in) h.2⟩ := by
      ext : 1
      change aInvPS * (diffG c b * h.1) = _
      rw [hg_fac]
      calc
        aInvPS * (aPS * (l_in.map (fun α => PowerSeries.X - PowerSeries.C α)).prod * h.1)
          = (aPS * aInvPS) * ((l_in.map (fun α => PowerSeries.X - PowerSeries.C α)).prod * h.1) := by
              ring
        _ = (l_in.map (fun α => PowerSeries.X - PowerSeries.C α)).prod * h.1 := by
              rw [ha_mul, one_mul]
    change (SList hr0 l_in hl_in (mulAInv _)).1 = h.1
    rw [hstep]
    exact hSL_linv h

/-- Abstract Neumann-series + rank-nullity step on ErSub r. -/
lemma diffPhiEr_neumann_step {r : ℝ} (hr0 : 0 < r) (N q : ℕ)
    (Φ U S : ErSub r hr0.le →ₗ[ℂ] ErSub r hr0.le)
    (C_S C_r : ℝ) (hCS0 : 0 ≤ C_S)
    (hS_surj : Function.Surjective S)
    (hS_fin : Module.Finite ℂ (LinearMap.ker S))
    (hS_rank : Module.finrank ℂ (LinearMap.ker S) = q)
    (hS_bd : ∀ h : ErSub r hr0.le, erNorm r (S h).1 ≤ C_S * erNorm r h.1)
    (hS_Phi : ∀ h : ErSub r hr0.le, S (Φ h) = h + S (U h))
    (hU_bd : ∀ h : zNSub r hr0.le N, erNorm r (U h.1).1 ≤ (C_r / (N + 1 : ℝ)) * erNorm r h.1.1)
    (hN_ineq : C_S * (C_r / (N + 1 : ℝ)) ≤ 1 / 2) :
    Module.Finite ℂ (LinearMap.ker Φ) ∧
    Module.Finite ℂ (ErSub r hr0.le ⧸ LinearMap.range Φ) ∧
    Module.finrank ℂ (ErSub r hr0.le ⧸ LinearMap.range Φ) =
      q + Module.finrank ℂ (LinearMap.ker Φ) := by
  let A : ErSub r hr0.le →ₗ[ℂ] zNSub r hr0.le N := (projTailLin r hr0.le N).comp S
  let PEndo : ErSub r hr0.le →ₗ[ℂ] ErSub r hr0.le :=
    (zNSub r hr0.le N).subtype.comp (projTailLin r hr0.le N)
  have hkerP_eq : LinearMap.ker PEndo = LinearMap.ker (projTailLin r hr0.le N) := by
    ext x
    simp only [PEndo, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hkerA_eq : LinearMap.ker A = LinearMap.ker (PEndo.comp S) := by
    ext x
    simp only [A, PEndo, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have ⟨hP_fin0, hP_rank0⟩ := finrank_ker_projTailLin r hr0.le N
  have hP_fin : Module.Finite ℂ (LinearMap.ker PEndo) := by rwa [hkerP_eq]
  have hP_rank : Module.finrank ℂ (LinearMap.ker PEndo) = N := by rwa [hkerP_eq]
  have ⟨hA_fin0, hA_rank0⟩ := finrank_ker_comp_surjective S PEndo hS_surj hS_fin hP_fin
  have hA_fin : Module.Finite ℂ (LinearMap.ker A) := by rwa [hkerA_eq]
  have hA_rank : Module.finrank ℂ (LinearMap.ker A) = q + N := by
    rw [hkerA_eq, hA_rank0, hS_rank, hP_rank]
  let Ψ : zNSub r hr0.le N →ₗ[ℂ] zNSub r hr0.le N :=
    A.comp (U.comp (zNSub r hr0.le N).subtype)
  have hA_Phi : A.comp (Φ.comp (zNSub r hr0.le N).subtype) =
      LinearMap.id (R := ℂ) (M := zNSub r hr0.le N) + Ψ := by
    apply LinearMap.ext
    intro h
    simp only [A, Ψ, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.add_apply,
      LinearMap.id_apply]
    rw [hS_Phi h.1, map_add, projTailLin_apply_self]
  have hΨ_bd : ∀ h : zNSub r hr0.le N, erNorm r (Ψ h).1.1 ≤ (1 / 2 : ℝ) * erNorm r h.1.1 := by
    intro h
    have hU_le := hU_bd h
    have hproj : erNorm r (Ψ h).1.1 ≤ erNorm r (S (U h.1)).1 :=
      (projTail_inEr hr0.le N (S (U h.1)).2).2
    calc
      erNorm r (Ψ h).1.1 ≤ erNorm r (S (U h.1)).1 := hproj
      _ ≤ C_S * erNorm r (U h.1).1 := hS_bd (U h.1)
      _ ≤ C_S * ((C_r / (N + 1 : ℝ)) * erNorm r h.1.1) := mul_le_mul_of_nonneg_left hU_le hCS0
      _ = (C_S * (C_r / (N + 1 : ℝ))) * erNorm r h.1.1 := by ring
      _ ≤ (1 / 2 : ℝ) * erNorm r h.1.1 :=
          mul_le_mul_of_nonneg_right hN_ineq (erNorm_nonneg hr0.le h.1.1)
  have hbij : Function.Bijective (A.comp (Φ.comp (zNSub r hr0.le N).subtype)) := by
    rw [hA_Phi]
    exact neumann_bijective hr0 N Ψ (by norm_num) (by norm_num) hΨ_bd
  have ⟨hQzN_fin, hQzN_rank⟩ := finrank_quot_zNSub r hr0.le N
  exact rank_nullity_split (zNSub r hr0.le N) Φ A N q hQzN_fin hQzN_rank hA_fin hA_rank hbij

/-- Equation (4) in the paper: dimension formula for diffPhiEr on E_r. -/
lemma diffPhiEr_dim_formula {s : ℕ} (c : Fin s → ℂ) (b : Fin s → B)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (l_in : List ℂ) (hl_in : ∀ α ∈ l_in, ‖α‖ < r)
    (aPS aInvPS : PowerSeries ℂ) (ha_in : InEr r aPS) (haInv_in : InEr r aInvPS)
    (ha_mul : aPS * aInvPS = 1)
    (hg_fac : diffG c b = aPS * (l_in.map (fun α => PowerSeries.X - PowerSeries.C α)).prod) :
    Module.Finite ℂ (LinearMap.ker (diffPhiEr c b hr0 hr1)) ∧
    Module.Finite ℂ (ErSub r hr0.le ⧸ LinearMap.range (diffPhiEr c b hr0 hr1)) ∧
    Module.finrank ℂ (ErSub r hr0.le ⧸ LinearMap.range (diffPhiEr c b hr0 hr1)) =
      l_in.length + Module.finrank ℂ (LinearMap.ker (diffPhiEr c b hr0 hr1)) := by
  obtain ⟨S, C_S, hS_surj, hS_fin, hS_rank, hCS0, hS_bd, hS_g⟩ :=
    diffPhiEr_left_inv c b hr0 l_in hl_in aPS aInvPS ha_in haInv_in ha_mul hg_fac
  obtain ⟨C_r, _, hU_bd⟩ := diffUPS_bound c b hr0 hr1
  obtain ⟨N, hN_ineq⟩ : ∃ N : ℕ, C_S * (C_r / (N + 1 : ℝ)) ≤ 1 / 2 := by
    refine ⟨Nat.ceil (2 * C_S * C_r), ?_⟩
    have hceil : 2 * C_S * C_r ≤ ((Nat.ceil (2 * C_S * C_r) : ℕ) : ℝ) := Nat.le_ceil _
    have hpos : (0 : ℝ) < ((Nat.ceil (2 * C_S * C_r) : ℕ) : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    linarith
  have hS_Phi : ∀ h : ErSub r hr0.le,
      S (diffPhiEr c b hr0 hr1 h) = h + S (diffUEr c b hr0 hr1 h) := by
    intro h
    have hPhi_eq : diffPhiEr c b hr0 hr1 h =
        ⟨diffG c b * h.1, inEr_mul hr0.le (diffG_inEr c b hr0.le) h.2⟩ +
          diffUEr c b hr0 hr1 h := by
      apply Subtype.ext
      rw [Submodule.coe_add]
      rfl
    rw [hPhi_eq, map_add]
    congr 1
    exact Subtype.ext (hS_g h)
  exact diffPhiEr_neumann_step hr0 N l_in.length (diffPhiEr c b hr0 hr1) (diffUEr c b hr0 hr1)
    S C_S C_r hCS0 hS_surj hS_fin hS_rank hS_bd hS_Phi
    (fun h => (hU_bd N h.1.1 h.1.2 h.2).2) hN_ineq

/-- Existence of an increasing sequence of radii in (0, 1) converging to 1 avoiding the norms of l. -/
lemma exists_good_radii (l : List ℂ) :
    ∃ rseq : ℕ → ℝ,
      (∀ n, 0 < rseq n) ∧
      (∀ n, rseq n < 1) ∧
      Monotone rseq ∧
      Filter.Tendsto rseq Filter.atTop (nhds 1) ∧
      (∀ n, ∀ α ∈ l, ‖α‖ ≠ rseq n) := by
  classical
  let E : Set ℝ := ((l.map (fun α => ‖α‖)).toFinset : Set ℝ)
  have hE_fin : E.Finite := Finset.finite_toSet _
  have hex_r : ∀ n : ℕ, ∃ r : ℝ,
      r ∈ Set.Ioo (1 - 1 / ((n : ℝ) + 2)) (1 - 1 / ((n : ℝ) + 3)) \ E := by
    intro n
    have hlt : (1 : ℝ) - 1 / ((n : ℝ) + 2) < 1 - 1 / ((n : ℝ) + 3) := by
      have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle : (n : ℝ) + 2 < (n : ℝ) + 3 := by linarith
      have hdiv : 1 / ((n : ℝ) + 3) < 1 / ((n : ℝ) + 2) :=
        one_div_lt_one_div_of_lt hpos2 hle
      linarith
    exact ((Set.Ioo_infinite hlt).sdiff hE_fin).nonempty
  choose rseq hrseq_mem using hex_r
  refine ⟨rseq, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have h1 := (hrseq_mem n).1.1
    have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  · intro n
    have h2 := (hrseq_mem n).1.2
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
    linarith
  · refine monotone_nat_of_le_succ fun n => ?_
    have h1 := (hrseq_mem n).1.2
    have h2 := (hrseq_mem (n + 1)).1.1
    have heq : (1 : ℝ) - 1 / (((n + 1 : ℕ) : ℝ) + 2) = 1 - 1 / ((n : ℝ) + 3) := by
      push_cast; ring
    linarith
  · have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have hbase := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Filter.tendsto_add_atTop_nat 1)
      refine hbase.congr fun n => ?_
      dsimp only [Function.comp_apply]
      push_cast; ring
    have h2 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 3)) Filter.atTop (nhds 0) := by
      have hbase := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Filter.tendsto_add_atTop_nat 2)
      refine hbase.congr fun n => ?_
      dsimp only [Function.comp_apply]
      push_cast; ring
    have hlow : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    have hhigh : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 3)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
      (fun n => (hrseq_mem n).1.1.le) (fun n => (hrseq_mem n).1.2.le)
  · intro n α hα heq
    have hmemE : rseq n ∈ E := by
      rw [← heq]
      simp only [E, Finset.mem_coe, List.mem_toFinset, List.mem_map]
      exact ⟨α, hα, rfl⟩
    exact (hrseq_mem n).2 hmemE

/-- Dimension formula at any radius r ∈ (0, 1) avoiding the norms of the roots l of diffGFun. -/
lemma diffPhiEr_dim_at_good_radius {s : ℕ} (c : Fin s → ℂ) (b : Fin s → B)
    (l : List ℂ) (h₀ : ℂ → ℂ) (hh₀_diff : Differentiable ℂ h₀)
    (hh₀_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, h₀ z ≠ 0)
    (hg_fac : ∀ z : ℂ, diffGFun c b z = h₀ z * (l.map (fun α => z - α)).prod)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (havoid : ∀ α ∈ l, ‖α‖ ≠ r) :
    Module.Finite ℂ (LinearMap.ker (diffPhiEr c b hr0 hr1)) ∧
    Module.Finite ℂ (ErSub r hr0.le ⧸ LinearMap.range (diffPhiEr c b hr0 hr1)) ∧
    Module.finrank ℂ (ErSub r hr0.le ⧸ LinearMap.range (diffPhiEr c b hr0 hr1)) =
      (l.filter (fun α => decide (‖α‖ < r))).length +
        Module.finrank ℂ (LinearMap.ker (diffPhiEr c b hr0 hr1)) := by
  let p : ℂ → Bool := fun α => decide (‖α‖ < r)
  let l_in := l.filter p
  let l_out := l.filter (fun α => !p α)
  have hl_in : ∀ α ∈ l_in, ‖α‖ < r := by
    intro α hα
    rw [List.mem_filter] at hα
    exact of_decide_eq_true hα.2
  have hl_out : ∀ α ∈ l_out, r < ‖α‖ := by
    intro α hα
    rw [List.mem_filter] at hα
    have hnot : ¬ ‖α‖ < r := of_decide_eq_false (by simpa [p] using hα.2)
    have hne : ‖α‖ ≠ r := havoid α hα.1
    exact lt_of_le_of_ne (le_of_not_gt hnot) hne.symm
  let aFun : ℂ → ℂ := fun z => h₀ z * (l_out.map (fun α => z - α)).prod
  have hprod_diff : ∀ m : List ℂ, Differentiable ℂ (fun z : ℂ => (m.map (fun α => z - α)).prod) := by
    intro m
    induction m with
    | nil => exact differentiable_const 1
    | cons α m' ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (differentiable_id.sub (differentiable_const α)).mul ih
  have ha_diff : Differentiable ℂ aFun := hh₀_diff.mul (hprod_diff l_out)
  have ha_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) r, aFun z ≠ 0 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hz1 : z ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hz.trans hr1.le
    refine mul_ne_zero (hh₀_ne z hz1) ?_
    have hprod_ne : ∀ m : List ℂ, (∀ α ∈ m, r < ‖α‖) → (m.map (fun α => z - α)).prod ≠ 0 := by
      intro m hm
      induction m with
      | nil => simp
      | cons α m' ih =>
        simp only [List.map_cons, List.prod_cons]
        refine mul_ne_zero (sub_ne_zero.mpr ?_) (ih fun β hβ => hm β (List.mem_cons_of_mem α hβ))
        intro heq
        subst heq
        have hlt := hm z List.mem_cons_self
        linarith
    exact hprod_ne l_out hl_out
  obtain ⟨R, hrR, ha_ball⟩ := exists_ball_ne_zero_of_closedBall ha_diff.continuous hr0 ha_ne
  have haInv_diff : DifferentiableOn ℂ (fun z => (aFun z)⁻¹) (Metric.ball (0 : ℂ) R) :=
    fun z hz => (ha_diff z).differentiableWithinAt.inv (ha_ball z hz)
  have ha_inEr : InEr r (taylorPS aFun) := taylorPS_inEr hr0 hrR ha_diff.differentiableOn
  have haInv_inEr : InEr r (taylorPS (fun z => (aFun z)⁻¹)) := taylorPS_inEr hr0 hrR haInv_diff
  have ha_cont : ContDiffAt ℂ ⊤ aFun 0 :=
    (ha_diff.differentiableOn.contDiffOn isOpen_univ).contDiffAt Filter.univ_mem
  have haInv_cont : ContDiffAt ℂ ⊤ (fun z => (aFun z)⁻¹) 0 :=
    (haInv_diff.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.ball_mem_nhds 0 (hr0.trans hrR))
  have ha_mul : taylorPS aFun * taylorPS (fun z => (aFun z)⁻¹) = 1 := by
    rw [← taylorPS_mul ha_cont haInv_cont, ← taylorPS_one]
    apply taylorPS_congr_nhds
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (hr0.trans hrR)] with z hz
    exact mul_inv_cancel₀ (ha_ball z hz)
  have hlin_cont : ContDiffAt ℂ ⊤ (fun z : ℂ => (l_in.map (fun α => z - α)).prod) 0 :=
    ((hprod_diff l_in).differentiableOn.contDiffOn isOpen_univ).contDiffAt Filter.univ_mem
  have hg_facPS : diffG c b =
      taylorPS aFun * (l_in.map (fun α => PowerSeries.X - PowerSeries.C α)).prod := by
    rw [← taylorPS_diffGFun, ← taylorPS_list_prod, ← taylorPS_mul ha_cont hlin_cont]
    congr 1
    ext z
    rw [hg_fac z, list_prod_split_filter l p (fun α => z - α)]
    dsimp [aFun, l_in, l_out]
    ring
  exact diffPhiEr_dim_formula c b hr0 hr1 l_in hl_in
    (taylorPS aFun) (taylorPS (fun z => (aFun z)⁻¹)) ha_inEr haInv_inEr ha_mul hg_facPS

/-- Helper: if P ≤ Q inside a ℂ-vector space, Q is finite-dimensional, and finrank P = finrank Q, then P = Q. -/
lemma submodule_eq_of_le_of_finrank_eq {M : Type*} [AddCommGroup M] [Module ℂ M]
    {P Q : Submodule ℂ M} (hle : P ≤ Q) [Module.Finite ℂ Q]
    (hrank : Module.finrank ℂ P = Module.finrank ℂ Q) : P = Q := by
  let P' : Submodule ℂ Q := P.comap Q.subtype
  let e : P' ≃ₗ[ℂ] P :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP'_top : P' = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [e.finrank_eq, hrank])
  refine le_antisymm hle fun x hx => ?_
  have hmem : (⟨x, hx⟩ : Q) ∈ P' := by rw [hP'_top]; trivial
  exact hmem

/-- Core analytic theorem on ODSub: finite kernel/cokernel, and bijectivity when g never vanishes and Phi is injective. -/
lemma diffPhiOD_finite_and_bijective {s : ℕ} (c : Fin s → ℂ) (hc : Function.Injective c)
    (b : Fin s → B) (hd : ∃ j, PowerSeries.coeff 0 (b j).1 ≠ 0) :
    Module.Finite ℂ (LinearMap.ker (diffPhiOD c b)) ∧
    Module.Finite ℂ (ODSub ⧸ LinearMap.range (diffPhiOD c b)) ∧
    ((∀ z : ℂ, diffGFun c b z ≠ 0) → LinearMap.ker (diffPhiPS c b) = ⊥ →
      Function.Bijective (diffPhiOD c b)) := by
  classical
  have hg_diff : Differentiable ℂ (diffGFun c b) := diffGFun_differentiable c b
  have hg_ne : ∃ z, diffGFun c b z ≠ 0 := exp_lin_comb_ne_zero hc hd
  obtain ⟨l, h₀, hh₀_diff, _, hh₀_ne, hg_fac⟩ := entire_factor_closedBall hg_diff hg_ne
  obtain ⟨rseq, hr0, hr1, hr_mono, hr_tend, hr_avoid⟩ := exists_good_radii l
  have hdim : ∀ n : ℕ,
      Module.Finite ℂ (LinearMap.ker (diffPhiEr c b (hr0 n) (hr1 n))) ∧
      Module.Finite ℂ (ErSub (rseq n) (hr0 n).le ⧸ LinearMap.range (diffPhiEr c b (hr0 n) (hr1 n))) ∧
      Module.finrank ℂ (ErSub (rseq n) (hr0 n).le ⧸ LinearMap.range (diffPhiEr c b (hr0 n) (hr1 n))) =
        (l.filter (fun α => decide (‖α‖ < rseq n))).length +
          Module.finrank ℂ (LinearMap.ker (diffPhiEr c b (hr0 n) (hr1 n))) :=
    fun n => diffPhiEr_dim_at_good_radius c b l h₀ hh₀_diff hh₀_ne hg_fac (hr0 n) (hr1 n) (hr_avoid n)
  let V : ℕ → Submodule ℂ (PowerSeries ℂ) := fun n =>
    ErSub (rseq n) (hr0 n).le ⊓ LinearMap.ker (diffPhiPS c b)
  let eV : ∀ n : ℕ, V n ≃ₗ[ℂ] LinearMap.ker (diffPhiEr c b (hr0 n) (hr1 n)) := fun n =>
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, by ext : 1; exact x.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨x.1.1, ⟨x.1.2, congrArg Subtype.val x.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hV_fin : ∀ n : ℕ, Module.Finite ℂ (V n) := fun n =>
    have := (hdim n).1
    Module.Finite.equiv (eV n).symm
  have hV_anti : ∀ {m n : ℕ}, m ≤ n → V n ≤ V m := by
    intro m n hmn x hx
    exact ⟨inEr_mono (hr0 m).le (hr_mono hmn) hx.1, hx.2⟩
  have hV_rank_anti : ∀ {m n : ℕ}, m ≤ n → Module.finrank ℂ (V n) ≤ Module.finrank ℂ (V m) := by
    intro m n hmn
    have := hV_fin m
    let inc : V n →ₗ[ℂ] V m :=
      { toFun := fun x => ⟨x.1, hV_anti hmn x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective inc := fun x y hxy =>
      Subtype.ext (congrArg (Subtype.val : V m → PowerSeries ℂ) hxy)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hV_min_ex : ∃ d : ℕ, ∃ n : ℕ, Module.finrank ℂ (V n) = d :=
    ⟨Module.finrank ℂ (V 0), 0, rfl⟩
  let dV_min := Nat.find hV_min_ex
  obtain ⟨n₀, hn₀⟩ := Nat.find_spec hV_min_ex
  have hV_stab : ∀ n ≥ n₀, V n = V n₀ := by
    intro n hn
    have := hV_fin n₀
    have hle : Module.finrank ℂ (V n) ≤ Module.finrank ℂ (V n₀) := hV_rank_anti hn
    have hge : dV_min ≤ Module.finrank ℂ (V n) := Nat.find_min' hV_min_ex ⟨n, rfl⟩
    have heq : Module.finrank ℂ (V n) = Module.finrank ℂ (V n₀) := le_antisymm hle (hn₀ ▸ hge)
    exact submodule_eq_of_le_of_finrank_eq (hV_anti hn) heq
  let Y : ℕ → Submodule ℂ ODSub := fun n =>
    ((ErSub (rseq n) (hr0 n).le).map (diffPhiPS c b)).comap ODSub.subtype
  have hY_anti : ∀ {m n : ℕ}, m ≤ n → Y n ≤ Y m := by
    intro m n hmn x hx
    rcases hx with ⟨f, hf, hfx⟩
    exact ⟨f, inEr_mono (hr0 m).le (hr_mono hmn) hf, hfx⟩
  have hY_codim : ∀ n : ℕ,
      Module.Finite ℂ (ODSub ⧸ Y n) ∧
      Module.finrank ℂ (ODSub ⧸ Y n) ≤
        (l.filter (fun α => decide (‖α‖ < rseq n))).length + Module.finrank ℂ (V n) := by
    intro n
    let incOD : ODSub →ₗ[ℂ] ErSub (rseq n) (hr0 n).le :=
      { toFun := fun h => ⟨h.1, h.2 (rseq n) (hr0 n) (hr1 n)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let compMap : ODSub →ₗ[ℂ]
        (ErSub (rseq n) (hr0 n).le ⧸ LinearMap.range (diffPhiEr c b (hr0 n) (hr1 n))) :=
      (LinearMap.range (diffPhiEr c b (hr0 n) (hr1 n))).mkQ.comp incOD
    have hker : LinearMap.ker compMap = Y n := by
      ext h
      change (LinearMap.range (diffPhiEr c b (hr0 n) (hr1 n))).mkQ (incOD h) = 0 ↔
        h.1 ∈ (ErSub (rseq n) (hr0 n).le).map (diffPhiPS c b)
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range,
        Submodule.mem_map]
      constructor
      · rintro ⟨f, hf⟩
        exact ⟨f.1, f.2, congrArg Subtype.val hf⟩
      · rintro ⟨f, hf, hfh⟩
        exact ⟨⟨f, hf⟩, Subtype.ext hfh⟩
    let emb : (ODSub ⧸ Y n) →ₗ[ℂ]
        (ErSub (rseq n) (hr0 n).le ⧸ LinearMap.range (diffPhiEr c b (hr0 n) (hr1 n))) :=
      Submodule.liftQ (Y n) compMap (le_of_eq hker.symm)
    have hemb_inj : Function.Injective emb := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot]
      exact le_of_eq hker
    have := (hdim n).2.1
    refine ⟨Module.Finite.of_injective emb hemb_inj, ?_⟩
    have hle1 := LinearMap.finrank_le_finrank_of_injective hemb_inj
    rw [(hdim n).2.2, ← (eV n).finrank_eq] at hle1
    exact hle1
  let M : ℕ := l.length + Module.finrank ℂ (V 0)
  have hY_le_M : ∀ n : ℕ, Module.finrank ℂ (ODSub ⧸ Y n) ≤ M := by
    intro n
    have h1 := (hY_codim n).2
    have h2 : (l.filter (fun α => decide (‖α‖ < rseq n))).length ≤ l.length :=
      List.length_filter_le _ _
    have h3 : Module.finrank ℂ (V n) ≤ Module.finrank ℂ (V 0) := hV_rank_anti (Nat.zero_le n)
    omega
  have hY_rank_mono : ∀ {m n : ℕ}, m ≤ n →
      Module.finrank ℂ (ODSub ⧸ Y m) ≤ Module.finrank ℂ (ODSub ⧸ Y n) := by
    intro m n hmn
    have := (hY_codim n).1
    let qmap : (ODSub ⧸ Y n) →ₗ[ℂ] (ODSub ⧸ Y m) := Submodule.factor (hY_anti hmn)
    have hsurj : Function.Surjective qmap := Submodule.factor_surjective (hY_anti hmn)
    have hrn := LinearMap.finrank_range_add_finrank_ker qmap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
    omega
  have hgap_ex : ∃ d : ℕ, ∃ k : ℕ, M - Module.finrank ℂ (ODSub ⧸ Y (k + n₀)) = d :=
    ⟨M - Module.finrank ℂ (ODSub ⧸ Y n₀), 0, by rw [zero_add]⟩
  let dGap := Nat.find hgap_ex
  obtain ⟨k₁, hk₁⟩ := Nat.find_spec hgap_ex
  let n₁ : ℕ := k₁ + n₀
  have hn₀_le_n₁ : n₀ ≤ n₁ := Nat.le_add_left n₀ k₁
  have hY_stab : ∀ m ≥ n₁, Y m = Y n₁ := by
    intro m hm
    have := (hY_codim m).1
    have hle_sub : Y m ≤ Y n₁ := hY_anti hm
    have hle_rank : Module.finrank ℂ (ODSub ⧸ Y n₁) ≤ Module.finrank ℂ (ODSub ⧸ Y m) :=
      hY_rank_mono hm
    have hm_ge : n₀ ≤ m := hn₀_le_n₁.trans hm
    have hgap_ge : dGap ≤ M - Module.finrank ℂ (ODSub ⧸ Y m) := by
      have hm_eq : m - n₀ + n₀ = m := Nat.sub_add_cancel hm_ge
      exact Nat.find_min' hgap_ex ⟨m - n₀, by rw [hm_eq]⟩
    have hbm := hY_le_M m
    have hbn1 := hY_le_M n₁
    have hrank_eq : Module.finrank ℂ (ODSub ⧸ Y m) = Module.finrank ℂ (ODSub ⧸ Y n₁) := by
      dsimp only [n₁, dGap] at hk₁ hgap_ge hle_rank hbn1 ⊢
      omega
    let qmap : (ODSub ⧸ Y m) →ₗ[ℂ] (ODSub ⧸ Y n₁) := Submodule.factor hle_sub
    have hsurj : Function.Surjective qmap := Submodule.factor_surjective hle_sub
    have hrn := LinearMap.finrank_range_add_finrank_ker qmap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hrank_eq] at hrn
    have hker0 : Module.finrank ℂ (LinearMap.ker qmap) = 0 := by omega
    have hker_bot : LinearMap.ker qmap = ⊥ := Submodule.finrank_eq_zero.mp hker0
    refine le_antisymm hle_sub fun x hx => ?_
    have hq0 : qmap ((Y m).mkQ x) = 0 := by
      change (Y n₁).mkQ x = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx
    have hmem_ker : (Y m).mkQ x ∈ LinearMap.ker qmap := hq0
    rw [hker_bot, Submodule.mem_bot] at hmem_ker
    exact (Submodule.Quotient.mk_eq_zero _).mp hmem_ker
  have hY_eq_range : Y n₁ = LinearMap.range (diffPhiOD c b) := by
    apply le_antisymm
    · intro h hh
      rcases hh with ⟨f₀, hf₀, hPhi_f₀⟩
      have hf₀_OD : InOD f₀ := by
        intro r hr0' hr1'
        have hev : ∀ᶠ m : ℕ in Filter.atTop, r < rseq m :=
          hr_tend.eventually (Ioi_mem_nhds hr1')
        rw [Filter.eventually_atTop] at hev
        obtain ⟨M₀, hM₀⟩ := hev
        let m := max M₀ n₁
        have hm1 : n₁ ≤ m := le_max_right M₀ n₁
        have hmr : r ≤ rseq m := (hM₀ m (le_max_left M₀ n₁)).le
        have hhm : h ∈ Y m := by rw [hY_stab m hm1]; exact ⟨f₀, hf₀, hPhi_f₀⟩
        rcases hhm with ⟨fm, hfm, hPhi_fm⟩
        have hdiff_V : f₀ - fm ∈ V n₁ := by
          refine ⟨inEr_sub (hr0 n₁).le hf₀ (inEr_mono (hr0 n₁).le (hr_mono hm1) hfm), ?_⟩
          change diffPhiPS c b (f₀ - fm) = 0
          rw [map_sub, hPhi_f₀, hPhi_fm, sub_self]
        have hdiff_Vm : f₀ - fm ∈ V m := by
          rw [hV_stab m (hn₀_le_n₁.trans hm1), ← hV_stab n₁ hn₀_le_n₁]
          exact hdiff_V
        have hf₀_m : InEr (rseq m) f₀ := by
          have : f₀ = (f₀ - fm) + fm := by abel
          rw [this]
          exact inEr_add (hr0 m).le hdiff_Vm.1 hfm
        exact inEr_mono hr0'.le hmr hf₀_m
      exact ⟨⟨f₀, hf₀_OD⟩, by ext : 1; exact hPhi_f₀⟩
    · rintro h ⟨f, rfl⟩
      exact ⟨f.1, f.2 (rseq n₁) (hr0 n₁) (hr1 n₁), rfl⟩
  have hkerOD_fin : Module.Finite ℂ (LinearMap.ker (diffPhiOD c b)) := by
    have := hV_fin 0
    let emb : LinearMap.ker (diffPhiOD c b) →ₗ[ℂ] V 0 :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1.2 (rseq 0) (hr0 0) (hr1 0), congrArg Subtype.val x.2⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective emb := fun x y hxy =>
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : V 0 → PowerSeries ℂ) hxy))
    exact Module.Finite.of_injective emb hinj
  have hcokerOD_fin : Module.Finite ℂ (ODSub ⧸ LinearMap.range (diffPhiOD c b)) := by
    rw [← hY_eq_range]
    exact (hY_codim n₁).1
  refine ⟨hkerOD_fin, hcokerOD_fin, fun hgnz hkerPS => ?_⟩
  have hl_nil : l = [] := by
    cases l with
    | nil => rfl
    | cons α l' =>
      exfalso
      have h0 := hg_fac α
      simp at h0
      exact hgnz α h0
  have hVn1 : V n₁ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hmem : x ∈ LinearMap.ker (diffPhiPS c b) := hx.2
    rw [hkerPS, Submodule.mem_bot] at hmem
    exact hmem
  have hcodim0 : Module.finrank ℂ (ODSub ⧸ Y n₁) = 0 := by
    have hle := (hY_codim n₁).2
    rw [hl_nil, hVn1] at hle
    simp at hle
    exact hle
  have := (hY_codim n₁).1
  have hYn1_top : Y n₁ = ⊤ := by
    have hsub : Subsingleton (ODSub ⧸ Y n₁) := Module.finrank_zero_iff.mp hcodim0
    rw [Submodule.eq_top_iff']
    intro x
    exact (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ 0)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro h hh
    have h0 : diffPhiPS c b h.1 = 0 := congrArg Subtype.val hh
    have hmem : h.1 ∈ LinearMap.ker (diffPhiPS c b) := h0
    rw [hkerPS, Submodule.mem_bot] at hmem
    ext : 1
    exact hmem
  · rw [← LinearMap.range_eq_top, ← hY_eq_range]
    exact hYn1_top

/-- Direct-sum decomposition B ≃ₗ[ℂ] ℂ × ODSub via constant term and Borel transform. -/
noncomputable def B_equiv_prod : B ≃ₗ[ℂ] (ℂ × ODSub) where
  toFun f := (PowerSeries.coeff 0 f.1, ⟨bor f.1, f.2⟩)
  map_add' f g := Prod.ext (map_add _ _ _) (Subtype.ext (bor_add f.1 g.1))
  map_smul' a f := Prod.ext (map_smul _ _ _) (Subtype.ext (bor_smul a f.1))
  invFun p :=
    ⟨PowerSeries.C p.1 + borInv p.2.1, by
      change InOD (bor (PowerSeries.C p.1 + borInv p.2.1))
      rw [bor_add, bor_C, zero_add, bor_borInv]
      exact p.2.2⟩
  left_inv f := Subtype.ext (C_coeff_zero_add_borInv_bor f.1)
  right_inv p := Prod.ext
    (by change PowerSeries.coeff 0 (PowerSeries.C p.1 + borInv p.2.1) = p.1; simp)
    (Subtype.ext (by
      change bor (PowerSeries.C p.1 + borInv p.2.1) = p.2.1
      rw [bor_add, bor_C, zero_add, bor_borInv]))

/-- Abstract block-triangular lifting from W to ℂ × W for finite kernel and cokernel. -/
lemma finite_ker_coker_of_block_prod {W : Type*} [AddCommGroup W] [Module ℂ W]
    (L : (ℂ × W) →ₗ[ℂ] (ℂ × W)) (g : W →ₗ[ℂ] W)
    (hblock : ∀ w : W, L (0, w) = (0, g w))
    (hkerg : Module.Finite ℂ (LinearMap.ker g))
    (hcokerg : Module.Finite ℂ (W ⧸ LinearMap.range g)) :
    Module.Finite ℂ (LinearMap.ker L) ∧ Module.Finite ℂ ((ℂ × W) ⧸ LinearMap.range L) := by
  constructor
  · let π : LinearMap.ker L →ₗ[ℂ] ℂ := (LinearMap.fst ℂ ℂ W).comp (LinearMap.ker L).subtype
    let eKer : LinearMap.ker π ≃ₗ[ℂ] LinearMap.ker g :=
      { toFun := fun x => ⟨x.1.1.2, by
          have ha : x.1.1.1 = 0 := x.2
          have hL0 : L x.1.1 = 0 := x.1.2
          have hpair : x.1.1 = (0, x.1.1.2) := Prod.ext ha rfl
          rw [hpair, hblock] at hL0
          exact congrArg Prod.snd hL0⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun w => ⟨⟨(0, w.1), by
          rw [LinearMap.mem_ker, hblock, w.2]; rfl⟩, rfl⟩
        left_inv := fun x => by
          ext
          · exact x.2.symm
          · rfl
        right_inv := fun _ => rfl }
    have : Module.Finite ℂ (LinearMap.ker π) := Module.Finite.equiv eKer.symm
    have : Module.Finite ℂ (LinearMap.ker L ⧸ LinearMap.ker π) :=
      Module.Finite.equiv (LinearMap.quotKerEquivRange π).symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker π)
  · let q : (ℂ × W) →ₗ[ℂ] (ℂ × (W ⧸ LinearMap.range g)) :=
      LinearMap.prodMap LinearMap.id (LinearMap.range g).mkQ
    have hq_surj : Function.Surjective q := by
      rintro ⟨a, s⟩
      induction s using Submodule.Quotient.induction_on with
      | _ w => exact ⟨(a, w), rfl⟩
    have hker_le : LinearMap.ker q ≤ LinearMap.range L := by
      rintro ⟨a, w⟩ hmem
      rw [LinearMap.mem_ker] at hmem
      have ha : a = 0 := congrArg Prod.fst hmem
      have hw : (LinearMap.range g).mkQ w = 0 := congrArg Prod.snd hmem
      obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp hw
      refine ⟨(0, u), ?_⟩
      rw [hblock, hu, ha]
    have : Module.Finite ℂ ((ℂ × W) ⧸ LinearMap.ker q) :=
      Module.Finite.equiv (LinearMap.quotKerEquivOfSurjective q hq_surj).symm
    exact Module.Finite.of_surjective (Submodule.factor hker_le) (Submodule.factor_surjective hker_le)

lemma diffOp_finite_of_exists_unit {s : ℕ} (c : Fin s → ℂ) (hc : Function.Injective c)
    (b : Fin s → B) (hu : ∃ j, IsUnit (b j)) :
    Module.Finite ℂ (LinearMap.ker (diffOpLin c b)) ∧
    Module.Finite ℂ (B ⧸ LinearMap.range (diffOpLin c b)) := by
  have hd : ∃ j, PowerSeries.coeff 0 (b j).1 ≠ 0 := by
    rcases hu with ⟨j, hj⟩
    exact ⟨j, (B_isUnit_iff (b j)).mp hj⟩
  have ⟨hkerOD, hcokerOD, _⟩ := diffPhiOD_finite_and_bijective c hc b hd
  let Lprod : (ℂ × ODSub) →ₗ[ℂ] (ℂ × ODSub) :=
    (B_equiv_prod : B →ₗ[ℂ] (ℂ × ODSub)).comp
      ((diffOpLin c b).comp (B_equiv_prod.symm : (ℂ × ODSub) →ₗ[ℂ] B))
  have hblock : ∀ w : ODSub, Lprod (0, w) = (0, diffPhiOD c b w) := by
    intro w
    have h0 : PowerSeries.coeff 0 (B_equiv_prod.symm (0, w) : B).1 = 0 := by
      change PowerSeries.coeff 0 (PowerSeries.C 0 + borInv w.1) = 0
      simp
    have hbor_w : bor (B_equiv_prod.symm (0, w) : B).1 = w.1 := by
      change bor (PowerSeries.C 0 + borInv w.1) = w.1
      rw [bor_add, bor_C, zero_add, bor_borInv]
    have ⟨hc0, hborL⟩ := bor_diffOpLin c b h0
    rw [hbor_w] at hborL
    exact Prod.ext hc0 (Subtype.ext hborL)
  have ⟨hkerP, hcokerP⟩ := finite_ker_coker_of_block_prod Lprod (diffPhiOD c b) hblock hkerOD hcokerOD
  constructor
  · let eKer : LinearMap.ker (diffOpLin c b) ≃ₗ[ℂ] LinearMap.ker Lprod :=
      { toFun := fun x => ⟨B_equiv_prod x.1, by
          rw [LinearMap.mem_ker]
          change B_equiv_prod (diffOpLin c b (B_equiv_prod.symm (B_equiv_prod x.1))) = 0
          rw [B_equiv_prod.symm_apply_apply, x.2, map_zero]⟩
        map_add' := fun x y => by ext : 1; exact map_add B_equiv_prod x.1 y.1
        map_smul' := fun a x => by ext : 1; exact map_smul B_equiv_prod a x.1
        invFun := fun y => ⟨B_equiv_prod.symm y.1, by
          rw [LinearMap.mem_ker]
          apply B_equiv_prod.injective
          rw [map_zero]
          exact y.2⟩
        left_inv := fun x => by ext : 1; exact B_equiv_prod.symm_apply_apply x.1
        right_inv := fun y => by ext : 1; exact B_equiv_prod.apply_symm_apply y.1 }
    exact Module.Finite.equiv eKer.symm
  · have hmap_range : (LinearMap.range (diffOpLin c b)).map (B_equiv_prod : B →ₗ[ℂ] (ℂ × ODSub)) =
        LinearMap.range Lprod := by
      ext y
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨B_equiv_prod x, by
          change B_equiv_prod (diffOpLin c b (B_equiv_prod.symm (B_equiv_prod x))) =
            B_equiv_prod (diffOpLin c b x)
          rw [B_equiv_prod.symm_apply_apply]⟩
      · rintro ⟨p, rfl⟩
        exact ⟨diffOpLin c b (B_equiv_prod.symm p), ⟨B_equiv_prod.symm p, rfl⟩, rfl⟩
    let eCoker : (B ⧸ LinearMap.range (diffOpLin c b)) ≃ₗ[ℂ]
        ((ℂ × ODSub) ⧸ LinearMap.range Lprod) :=
      Submodule.Quotient.equiv (LinearMap.range (diffOpLin c b)) (LinearMap.range Lprod)
        B_equiv_prod hmap_range
    exact Module.Finite.equiv eCoker.symm

/-- Lemma 3.2 (general form requiring at least one b_j ≠ 0). -/
theorem diffOp_finite_ker_coker_exists {s : ℕ} (c : Fin s → ℂ) (hc : Function.Injective c)
    (b : Fin s → B) (hb : ∃ j, b j ≠ 0) :
    Module.Finite ℂ (LinearMap.ker (diffOpLin c b)) ∧
    Module.Finite ℂ (B ⧸ LinearMap.range (diffOpLin c b)) := by
  classical
  let S : Finset (Fin s) := Finset.univ.filter (fun j => b j ≠ 0)
  have hS_ne : S.Nonempty := by
    rcases hb with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hval : ∀ j : Fin s, ∃ n : ℕ, (b j ≠ 0 → ∃ u : Bˣ, b j = tB ^ n * (u : B)) := by
    intro j
    by_cases hj : b j = 0
    · exact ⟨0, fun h => absurd hj h⟩
    · obtain ⟨n, u, hu⟩ := B_eq_tB_pow_mul_unit hj
      exact ⟨n, fun _ => ⟨u, hu⟩⟩
  choose v hv using hval
  obtain ⟨j₀, hj₀S, hj₀min⟩ := Finset.exists_min_image S v hS_ne
  let m : ℕ := v j₀
  have hdiv : ∀ j : Fin s, ∃ b' : B, b j = tB ^ m * b' := by
    intro j
    by_cases hj : b j = 0
    · exact ⟨0, by simp [hj]⟩
    · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hle : m ≤ v j := hj₀min j hjS
      obtain ⟨u, hu⟩ := hv j hj
      refine ⟨tB ^ (v j - m) * (u : B), ?_⟩
      rw [hu, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
  choose b' hb' using hdiv
  have htB_ne : (tB ^ m : B) ≠ 0 := by
    intro h0
    have hc := congrArg (fun x : B => PowerSeries.coeff m (x : PowerSeries ℂ)) h0
    change PowerSeries.coeff m (PowerSeries.X ^ m) = 0 at hc
    rw [PowerSeries.coeff_X_pow_self] at hc
    exact one_ne_zero hc
  have hb'_unit : IsUnit (b' j₀) := by
    have hj₀_ne : b j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
    obtain ⟨u, hu⟩ := hv j₀ hj₀_ne
    have heq : tB ^ m * b' j₀ = tB ^ m * (u : B) := (hb' j₀).symm.trans hu
    have hmul_eq : b' j₀ = (u : B) := mul_left_cancel₀ htB_ne heq
    rw [hmul_eq]
    exact u.isUnit
  have hcomp : diffOpLin c b = (LinearMap.mulLeft ℂ (tB ^ m)).comp (diffOpLin c b') := by
    ext f : 1
    simp only [diffOpLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb' j, mul_assoc]
  have hmul_inj : Function.Injective (LinearMap.mulLeft ℂ (tB ^ m)) :=
    fun x y hxy => mul_left_cancel₀ htB_ne hxy
  have ⟨hker', hcoker'⟩ := diffOp_finite_of_exists_unit c hc b' ⟨j₀, hb'_unit⟩
  rw [hcomp]
  constructor
  · have hker_eq : LinearMap.ker ((LinearMap.mulLeft ℂ (tB ^ m)).comp (diffOpLin c b')) =
        LinearMap.ker (diffOpLin c b') := by
      ext x
      simp only [LinearMap.mem_ker, LinearMap.comp_apply]
      exact ⟨fun h => hmul_inj (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩
    rw [hker_eq]
    exact hker'
  · let J : Ideal B := Ideal.span {tB ^ m}
    have hJ_ne : J ≠ ⊥ := by
      intro hbot
      have hmem : tB ^ m ∈ J := Ideal.subset_span (Set.mem_singleton _)
      rw [hbot, Submodule.mem_bot] at hmem
      exact htB_ne hmem
    have : Module.Finite ℂ (B ⧸ J.restrictScalars ℂ) := B_ideal_finite_codim J hJ_ne
    let R := LinearMap.range ((LinearMap.mulLeft ℂ (tB ^ m)).comp (diffOpLin c b'))
    have hR_le_J : R ≤ J.restrictScalars ℂ := by
      rintro y ⟨f, rfl⟩
      exact Ideal.mem_span_singleton.mpr ⟨diffOpLin c b' f, rfl⟩
    let Msub : Submodule ℂ (B ⧸ R) := (J.restrictScalars ℂ).map R.mkQ
    have : Module.Finite ℂ ((B ⧸ R) ⧸ Msub) :=
      Module.Finite.equiv (Submodule.quotientQuotientEquivQuotient R (J.restrictScalars ℂ) hR_le_J).symm
    let surjMap : (B ⧸ LinearMap.range (diffOpLin c b')) →ₗ[ℂ] Msub :=
      Submodule.liftQ (LinearMap.range (diffOpLin c b'))
        (LinearMap.codRestrict Msub (R.mkQ.comp (LinearMap.mulLeft ℂ (tB ^ m)))
          (fun x => ⟨tB ^ m * x, Ideal.mem_span_singleton.mpr ⟨x, rfl⟩, rfl⟩))
        (by
          rintro y ⟨f, rfl⟩
          rw [LinearMap.mem_ker]
          ext
          exact (Submodule.Quotient.mk_eq_zero R).mpr ⟨f, rfl⟩)
    have hsurj : Function.Surjective surjMap := by
      rintro ⟨q, hq⟩
      rcases hq with ⟨y, hy, rfl⟩
      have hyJ : y ∈ J := hy
      rw [Ideal.mem_span_singleton] at hyJ
      rcases hyJ with ⟨x, rfl⟩
      exact ⟨(LinearMap.range (diffOpLin c b')).mkQ x, rfl⟩
    have : Module.Finite ℂ Msub := Module.Finite.of_surjective surjMap hsurj
    exact Module.Finite.of_submodule_quotient Msub

/-- Lemma 3.2 (finiteness of kernel and cokernel of difference operators on B, for s > 0). -/
theorem diffOp_finite_ker_coker {s : ℕ} (hs : 0 < s) (c : Fin s → ℂ) (hc : Function.Injective c)
    (b : Fin s → B) (hb : ∀ j, b j ≠ 0) :
    Module.Finite ℂ (LinearMap.ker (diffOpLin c b)) ∧
    Module.Finite ℂ (B ⧸ LinearMap.range (diffOpLin c b)) :=
  diffOp_finite_ker_coker_exists c hc b ⟨⟨0, hs⟩, hb ⟨0, hs⟩⟩

/-- Lemma 3.2 (bijectivity when uniquely b_{j₀} is a unit and c_{j₀} = 0). -/
theorem diffOp_bijective {s : ℕ} (c : Fin s → ℂ) (hc : Function.Injective c)
    (b : Fin s → B) (j₀ : Fin s) (hc0 : c j₀ = 0) (hu0 : IsUnit (b j₀))
    (hnu : ∀ j, j ≠ j₀ → ¬ IsUnit (b j)) :
    Function.Bijective (diffOpLin c b) := by
  have hd0 : PowerSeries.coeff 0 (b j₀).1 ≠ 0 := (B_isUnit_iff (b j₀)).mp hu0
  have hd_other : ∀ j : Fin s, j ≠ j₀ → PowerSeries.coeff 0 (b j).1 = 0 := by
    intro j hj
    by_contra hne
    exact hnu j hj ((B_isUnit_iff (b j)).mpr hne)
  have hgFun_eq : ∀ z : ℂ, diffGFun c b z = PowerSeries.coeff 0 (b j₀).1 := by
    intro z
    unfold diffGFun
    rw [Finset.sum_eq_single j₀]
    · simp [hc0]
    · intro j _ hj
      rw [hd_other j hj, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ j₀) hnot
  have hgPS_eq : diffG c b = PowerSeries.C (PowerSeries.coeff 0 (b j₀).1) := by
    unfold diffG
    rw [Finset.sum_eq_single j₀]
    · rw [hc0, expPS_zero, Algebra.smul_def, mul_one]
      rfl
    · intro j _ hj
      rw [hd_other j hj, zero_smul]
    · intro hnot
      exact absurd (Finset.mem_univ j₀) hnot
  have hkerPS : LinearMap.ker (diffPhiPS c b) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro h hh
    by_contra hne
    have hex : ∃ n : ℕ, PowerSeries.coeff n h ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (PowerSeries.ext fun n => by simpa using hall n)
    classical
    let k := Nat.find hex
    have hk : PowerSeries.coeff k h ≠ 0 := Nat.find_spec hex
    have hlt : ∀ m < k, PowerSeries.coeff m h = 0 := fun m hm =>
      Classical.not_not.mp (Nat.find_min hex hm)
    have hUk : PowerSeries.coeff k (diffUPS c b h) = 0 := by
      change PowerSeries.coeff k (∑ j : Fin s, convPS (bor (b j).1) (expPS (c j) * h)) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      cases hk_eq : k with
      | zero => exact coeff_zero_convPS _ _
      | succ m =>
        rw [coeff_succ_convPS]
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [mem_antidiagonal] at hp
        have hlt' : p.2 < k := by omega
        rw [coeff_mul_vanish_of_vanish hlt p.2 hlt', mul_zero]
    have h0 : PowerSeries.coeff k (diffPhiPS c b h) = 0 := by
      rw [LinearMap.mem_ker] at hh
      rw [hh, map_zero]
    change PowerSeries.coeff k (diffG c b * h + diffUPS c b h) = 0 at h0
    rw [map_add, hgPS_eq, PowerSeries.coeff_C_mul, hUk, add_zero] at h0
    exact (mul_ne_zero hd0 hk) h0
  have hbijOD : Function.Bijective (diffPhiOD c b) :=
    (diffPhiOD_finite_and_bijective c hc b ⟨j₀, hd0⟩).2.2
      (fun z => by rw [hgFun_eq z]; exact hd0) hkerPS
  have hcoeff0_L : ∀ f : B,
      PowerSeries.coeff 0 ((diffOpLin c b f : B) : PowerSeries ℂ) =
        PowerSeries.coeff 0 (b j₀).1 * PowerSeries.coeff 0 f.1 := by
    intro f
    have hval : ((diffOpLin c b f : B) : PowerSeries ℂ) =
        ∑ j : Fin s, (b j : PowerSeries ℂ) * sigmaPS (c j) f.1 := by
      simp [diffOpLin]
    rw [hval, map_sum, Finset.sum_eq_single j₀]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_sigmaPS]
    · intro j _ hj
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff, hd_other j hj, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ j₀) hnot
  constructor
  · rw [injective_iff_map_eq_zero]
    intro f hf
    have hc0_f : PowerSeries.coeff 0 f.1 = 0 := by
      have h0 := hcoeff0_L f
      rw [hf, Subalgebra.coe_zero, map_zero] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left hd0
    have hPhi0 : diffPhiOD c b ⟨bor f.1, f.2⟩ = 0 := by
      ext : 1
      change diffPhiPS c b (bor f.1) = 0
      rw [← (bor_diffOpLin c b hc0_f).2, hf, Subalgebra.coe_zero, bor_zero]
    have hbor0 : (⟨bor f.1, f.2⟩ : ODSub) = 0 :=
      hbijOD.1 (hPhi0.trans (map_zero (diffPhiOD c b)).symm)
    ext : 1
    apply eq_of_coeff_zero_and_bor
    · simpa using hc0_f
    · simpa using congrArg Subtype.val hbor0
  · intro w
    let a : ℂ := (PowerSeries.coeff 0 (b j₀).1)⁻¹ * PowerSeries.coeff 0 w.1
    let rem : B := w - diffOpLin c b (algebraMap ℂ B a)
    have hrem0 : PowerSeries.coeff 0 rem.1 = 0 := by
      change PowerSeries.coeff 0 (w.1 - ((diffOpLin c b (algebraMap ℂ B a) : B) : PowerSeries ℂ)) = 0
      rw [map_sub, hcoeff0_L]
      have halg : PowerSeries.coeff 0 ((algebraMap ℂ B a : B) : PowerSeries ℂ) = a := by
        change PowerSeries.coeff 0 (PowerSeries.C a) = a
        simp
      rw [halg]
      dsimp [a]
      rw [← mul_assoc, mul_inv_cancel₀ hd0, one_mul, sub_self]
    obtain ⟨h₀, hh₀⟩ := hbijOD.2 ⟨bor rem.1, rem.2⟩
    let f₀ : B := ⟨borInv h₀.1, by change InOD (bor (borInv h₀.1)); rw [bor_borInv]; exact h₀.2⟩
    have hf₀_0 : PowerSeries.coeff 0 f₀.1 = 0 := coeff_zero_borInv h₀.1
    have hLf₀ : diffOpLin c b f₀ = rem := by
      ext : 1
      apply eq_of_coeff_zero_and_bor
      · rw [(bor_diffOpLin c b hf₀_0).1, hrem0]
      · rw [(bor_diffOpLin c b hf₀_0).2]
        have hb : bor f₀.1 = h₀.1 := bor_borInv h₀.1
        rw [hb]
        exact congrArg Subtype.val hh₀
    refine ⟨algebraMap ℂ B a + f₀, ?_⟩
    rw [map_add, hLf₀]
    dsimp [rem]
    abel

/-! ### Section 5: Section 7 series G and difference operators Delta -/

/-- The formal power series G = -∑_{n ≥ 1} 4^n n! t^{n+1} with Borel transform z / (z - 1/4). -/
noncomputable def G_series : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    match n with
    | 0 => 0
    | 1 => 0
    | k + 2 => -((4 : ℂ) ^ (k + 1) * (Nat.factorial (k + 1) : ℂ))

theorem G_series_coeff_zero : PowerSeries.coeff 0 G_series = 0 :=
  PowerSeries.coeff_mk 0 _

theorem G_series_coeff_one : PowerSeries.coeff 1 G_series = 0 :=
  PowerSeries.coeff_mk 1 _

lemma coeff_bor_G_series (n : ℕ) :
    PowerSeries.coeff n (bor G_series) =
      match n with
      | 0 => 0
      | k + 1 => -(4 : ℂ) ^ (k + 1) := by
  cases n with
  | zero =>
    rw [coeff_bor, G_series_coeff_one, zero_div]
  | succ k =>
    rw [coeff_bor, G_series, PowerSeries.coeff_mk]
    have hfac : (Nat.factorial (k + 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
    field_simp [hfac]

theorem G_series_not_mem_B : G_series ∉ B := by
  intro hmem
  have hin : InEr (1 / 2 : ℝ) (bor G_series) := hmem (1 / 2) (by norm_num) (by norm_num)
  have htend : Filter.Tendsto
      (fun n : ℕ => ‖PowerSeries.coeff n (bor G_series)‖ * (1 / 2 : ℝ) ^ n)
      Filter.atTop (nhds 0) :=
    hin.tendsto_atTop_zero
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ‖PowerSeries.coeff n (bor G_series)‖ * (1 / 2 : ℝ) ^ n < 1 := by
    have hball : Metric.ball (0 : ℝ) 1 ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
    filter_upwards [htend.eventually hball] with n hn
    rw [dist_zero_right, Real.norm_of_nonneg (erNorm_term_nonneg (by norm_num) _ n)] at hn
    exact hn
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hlt := hN (N + 1) (Nat.le_succ N)
  rw [coeff_bor_G_series, norm_neg, norm_pow] at hlt
  have h4 : ‖(4 : ℂ)‖ = (4 : ℝ) := by norm_num
  rw [h4, ← mul_pow] at hlt
  have h2 : ((4 : ℝ) * (1 / 2)) ^ (N + 1) = (2 : ℝ) ^ (N + 1) := by norm_num
  rw [h2] at hlt
  have hge : (1 : ℝ) ≤ (2 : ℝ) ^ (N + 1) := one_le_pow₀ (by norm_num)
  linarith

lemma X_sub_quarter_mul_bor_G_series :
    (PowerSeries.X - PowerSeries.C ((4 : ℂ)⁻¹)) * bor G_series = PowerSeries.X := by
  ext n
  rw [coeff_X_sub_C_mul, PowerSeries.coeff_X]
  cases n with
  | zero =>
    simp [G_series_coeff_one]
  | succ n =>
    cases n with
    | zero =>
      simp only [coeff_bor_G_series, zero_add, pow_one, mul_neg, sub_neg_eq_add, zero_add,
        ↓reduceIte]
      norm_num
    | succ k =>
      simp only [coeff_bor_G_series]
      have hne : k + 1 + 1 ≠ 1 := by omega
      simp only [hne, ↓reduceIte]
      rw [pow_succ']
      ring

theorem delta_G_mem_tB (a : ℂ) :
    ∃ f : B, sigmaPS a G_series - Complex.exp (a / 4) • G_series =
      PowerSeries.X * (f : PowerSeries ℂ) := by
  let α : ℂ := (4 : ℂ)⁻¹
  have hα_lt : ‖α‖ < (2 : ℝ) := by
    have hnorm : ‖α‖ = (1 / 4 : ℝ) := by dsimp [α]; norm_num
    rw [hnorm]
    norm_num
  have hexp2 : InEr (2 : ℝ) (expPS a) := expPS_inEr a 2 (by norm_num)
  let q : PowerSeries ℂ := shiftAlpha α (expPS a)
  have hq2 : InEr (2 : ℝ) q := (shiftAlpha_inEr (by norm_num : (0 : ℝ) < 2) hα_lt hexp2).1
  have hqOD : InOD q := fun r hr0 hr1 => inEr_mono hr0.le (by linarith) hq2
  have heval : evalEr α (expPS a) = Complex.exp (a / 4) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, evalEr]
    congr 1
    ext m
    dsimp [α]
    rw [coeff_expPS, div_pow, inv_pow]
    ring
  have hrel : (PowerSeries.X - PowerSeries.C α) * q =
      expPS a - PowerSeries.C (Complex.exp (a / 4)) := by
    rw [← heval]
    exact shiftAlpha_right_rel (by norm_num : (0 : ℝ) < 2) hα_lt hexp2
  let δG : PowerSeries ℂ := sigmaPS a G_series - Complex.exp (a / 4) • G_series
  have hbor_δG : bor δG = q * PowerSeries.X := by
    calc
      bor δG = expPS a * bor G_series - Complex.exp (a / 4) • bor G_series := by
          dsimp [δG]
          rw [bor_sub, bor_sigmaPS, bor_smul]
      _ = (expPS a - PowerSeries.C (Complex.exp (a / 4))) * bor G_series := by
          rw [sub_mul, Algebra.smul_def]
          rfl
      _ = ((PowerSeries.X - PowerSeries.C α) * q) * bor G_series := by rw [← hrel]
      _ = q * ((PowerSeries.X - PowerSeries.C α) * bor G_series) := by ring
      _ = q * PowerSeries.X := by rw [X_sub_quarter_mul_bor_G_series]
  have hδG_mem : δG ∈ B := by
    change InOD (bor δG)
    rw [hbor_δG]
    exact inOD_mul hqOD inOD_X
  have hδG_zero : PowerSeries.coeff 0 δG = 0 := by
    dsimp [δG]
    rw [map_sub, coeff_zero_sigmaPS, map_smul, G_series_coeff_zero, smul_zero, sub_zero]
  obtain ⟨f, hf⟩ := B_div_tB (f := ⟨δG, hδG_mem⟩) hδG_zero
  exact ⟨f, congrArg Subtype.val hf⟩

theorem delta_preserves_order (a lam : ℂ) (f : PowerSeries ℂ) (N : ℕ)
    (hf : ∀ k < N, PowerSeries.coeff k f = 0) :
    ∀ k < N, PowerSeries.coeff k (sigmaPS a f - lam • f) = 0 := by
  intro k hk
  rw [map_sub, map_smul, hf k hk, smul_zero, sub_zero]
  cases k with
  | zero =>
    rw [coeff_zero_sigmaPS, hf 0 hk]
  | succ m =>
    have hbor_van : ∀ j ≤ m, PowerSeries.coeff j (bor f) = 0 := by
      intro j hj
      rw [coeff_bor, hf (j + 1) (by omega), zero_div]
    have hcoeff_m : PowerSeries.coeff m (bor (sigmaPS a f)) = 0 := by
      rw [bor_sigmaPS, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [mem_antidiagonal] at hp
      rw [hbor_van p.2 (by omega), mul_zero]
    rw [coeff_bor] at hcoeff_m
    have hfac : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    exact (div_eq_zero_iff.mp hcoeff_m).resolve_right hfac

theorem delta_injective (a lam : ℂ) (hlam : lam ≠ 1) (f : PowerSeries ℂ)
    (hf : sigmaPS a f - lam • f = 0) : f = 0 := by
  by_contra hne
  have hex : ∃ n : ℕ, PowerSeries.coeff n f ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (PowerSeries.ext fun n => by simpa using hall n)
  classical
  let k := Nat.find hex
  have hk : PowerSeries.coeff k f ≠ 0 := Nat.find_spec hex
  have hlt : ∀ j < k, PowerSeries.coeff j f = 0 := fun j hj =>
    Classical.not_not.mp (Nat.find_min hex hj)
  have hck := congrArg (PowerSeries.coeff k) hf
  rw [map_sub, map_smul, smul_eq_mul, map_zero] at hck
  have hsigma_k : PowerSeries.coeff k (sigmaPS a f) = PowerSeries.coeff k f := by
    cases hk_eq : k with
    | zero => exact coeff_zero_sigmaPS a f
    | succ m =>
      have hbor_lt : ∀ j < m, PowerSeries.coeff j (bor f) = 0 := by
        intro j hj
        rw [coeff_bor, hlt (j + 1) (by omega), zero_div]
      have hbor_m : PowerSeries.coeff m (bor (sigmaPS a f)) = PowerSeries.coeff m (bor f) := by
        rw [bor_sigmaPS, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i (expPS a) * PowerSeries.coeff j (bor f))]
        rw [Finset.sum_range_succ']
        have hzeros : ∑ i ∈ Finset.range m,
            PowerSeries.coeff (i + 1) (expPS a) * PowerSeries.coeff (m - (i + 1)) (bor f) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hlt' : m - (i + 1) < m := by
            have := Finset.mem_range.mp hi
            omega
          rw [hbor_lt _ hlt', mul_zero]
        rw [hzeros, zero_add]
        simp [coeff_expPS]
      rw [coeff_bor, coeff_bor] at hbor_m
      have hfac : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have := congrArg (fun x : ℂ => x * (Nat.factorial m : ℂ)) hbor_m
      simpa [div_mul_cancel₀ _ hfac] using this
  rw [hsigma_k] at hck
  have hprod : (1 - lam) * PowerSeries.coeff k f = 0 := by linear_combination hck
  have h1lam : (1 : ℂ) - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  exact (mul_ne_zero h1lam hk) hprod

end JacobsonRefute.Borel
