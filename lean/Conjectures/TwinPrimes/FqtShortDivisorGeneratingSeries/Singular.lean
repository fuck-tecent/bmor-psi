import Conjectures.TwinPrimes.FqtShortDivisorGeneratingSeries.Bounds

noncomputable section
open Finset Polynomial Filter
open scoped Classical Topology

namespace FqtShort

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev Atom (F : Type) [Field F] := {p : F[X] // p.Monic ∧ Irreducible p}

def factor (h : F[X]) (p : Atom F) : ℝ :=
  @ite ℝ (p.val ∣ h) (Classical.propDecidable _)
    (1 - (normP p.val)⁻¹)⁻¹ (1 - 1 / (normP p.val - 1) ^ 2)

def raw (s : Finset (Atom F)) : Finset F[X] := s.image Subtype.val

theorem good_raw (s : Finset (Atom F)) : Good (raw s) := by
  intro p hp
  obtain ⟨r, _, rfl⟩ := mem_image.mp hp
  exact r.property

theorem factor_eq (h : F[X]) (p : Atom F) :
    factor h p = euler (beta h) (radius F * radius F) p.val := by
  have hn := norm_gt p.property
  have hpos : 0 < normP p.val := zero_lt_one.trans hn
  have hsub := sub_pos.mpr hn
  have hinv := sub_pos.mpr (inv_lt_one_of_one_lt₀ hn)
  rw [euler, radius_sq, inv_pow]
  change factor h p = 1 + (normP p.val)⁻¹ * beta h p.val / (1 - (normP p.val)⁻¹)
  by_cases hd : p.val ∣ h
  · rw [factor, beta, if_pos hd, if_pos hd]
    field_simp
    <;> ring
  · rw [factor, beta, if_neg hd, if_neg hd]
    field_simp
    <;> ring

theorem finite_factor (s : Finset (Atom F)) (h : F[X]) :
    (∑' n, shell (cut (raw s) (beta h)) (orderF F)⁻¹ n) = ∏ p ∈ s, factor h p := by
  rw [← radius_sq, finite_euler (good_raw s) _ radius_pos.le radius_lt, raw,
    prod_image Subtype.val_injective.injOn]
  exact prod_congr rfl fun p _ => (factor_eq h p).symm

theorem shell_eventually (n : ℕ) (h : F[X]) :
    ∀ᶠ s : Finset (Atom F) in atTop, shell (cut (raw s) (beta h)) (orderF F)⁻¹ n =
      shell (beta h) (orderF F)⁻¹ n := by
  let base := (pool F n).subtype fun p => p.Monic ∧ Irreducible p
  filter_upwards [eventually_ge_atTop base] with s hs
  apply shell_complete
  intro p hp
  exact mem_image.mpr ⟨⟨p, pool_good n p hp⟩, hs (mem_subtype.mpr hp), rfl⟩

theorem prod_shell {h : F[X]} (hh : h ≠ 0) :
    HasProd (factor h) (∑' n, shell (beta h) (orderF F)⁻¹ n) := by
  let pieces := fun s : Finset (Atom F) => shell (cut (raw s) (beta h)) (orderF F)⁻¹
  have hgeo := (summable_geometric_of_lt_one (radius_pos (F := F)).le radius_lt).mul_left
    (bound (radius F) h)
  have hlim : Tendsto (fun s => ∑' n, pieces s n) atTop (𝓝 (∑' n, shell (beta h) (orderF F)⁻¹ n)) := by
    refine tendsto_tsum_of_dominated_convergence (f := pieces) hgeo ?_ ?_
    · intro n
      apply tendsto_const_nhds.congr'
      filter_upwards [shell_eventually n h] with s hs
      exact hs.symm
    · exact Eventually.of_forall fun s => shell_bound_cut (good_raw s) hh
  exact hlim.congr' (Eventually.of_forall fun s => finite_factor s h)

theorem prod_ok {h : F[X]} (hh : h ≠ 0) : HasProd (factor h) (∏' p, factor h p) :=
  (prod_shell hh).multipliable.hasProd

theorem atom_not_dvd_one (p : Atom F) : ¬p.val ∣ 1 :=
  fun hd => p.property.2.not_isUnit (isUnit_iff_dvd_one.mpr hd)

theorem factor_pos (ho : Odd (Fintype.card F)) (p : Atom F) : 0 < factor 1 p := by
  have ht : 2 < orderF F := by
    have hn : 1 < Fintype.card F := Fintype.one_lt_card
    obtain ⟨k, hk⟩ := ho
    unfold orderF
    exact_mod_cast (show 2 < Fintype.card F by omega)
  have hp : 1 < normP p.val - 1 := by linarith [norm_ge p.property]
  rw [factor, if_neg (atom_not_dvd_one p), one_div]
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp (by decide)))

theorem factor_le (h : F[X]) (p : Atom F) : factor 1 p ≤ factor h p := by
  rw [factor, if_neg (atom_not_dvd_one p), factor]
  split
  · have hn := norm_gt p.property
    have hpos := zero_lt_one.trans hn
    exact (sub_le_self _ (by positivity)).trans ((one_le_inv₀
      (sub_pos.mpr (inv_lt_one_of_one_lt₀ hn))).mpr (sub_le_self _ (by positivity)))
  · exact le_rfl

theorem factor_dev (p : Atom F) : ‖factor 1 p - 1‖ ≤ major (radius F) p.val := by
  have ht : 0 ≤ radius F := radius_pos.le
  have ht1 : radius F < 1 := radius_lt
  have hx := mul_nonneg ht ht
  have hxt := mul_le_of_le_one_right ht ht1.le
  have hden := sub_pos.mpr (pow_deg_lt hx (hxt.trans_lt ht1) p.property)
  have hn := sub_pos.mpr (norm_gt p.property)
  rw [factor_eq, euler, beta, if_neg (atom_not_dvd_one p), add_sub_cancel_left,
    Real.norm_eq_abs, mul_neg, neg_div, abs_neg, abs_of_nonneg (by positivity)]
  exact small_local p.property hx hxt ht1

theorem prod_pos (ho : Odd (Fintype.card F)) : 0 < ∏' p : Atom F, factor 1 p := by
  let dev := fun p : Atom F => factor 1 p - 1
  have hsum : Summable (fun p => ‖dev p‖) := by
    refine summable_of_sum_le (c := mass (radius F)) (fun _ => norm_nonneg _) fun s => ?_
    have hle := sum_major (t := radius F) radius_pos.le radius_lt (good_raw s)
    rw [raw, sum_image Subtype.val_injective.injOn] at hle
    exact (sum_le_sum fun p _ => factor_dev p).trans hle
  have he : (fun p => 1 + dev p) = factor (1 : F[X]) := by
    funext p
    unfold dev
    ring
  have hne := tprod_one_add_ne_zero_of_summable (f := dev) (fun p => by
    change (fun p => 1 + dev p) p ≠ 0
    rw [he]
    exact (factor_pos ho p).ne') hsum
  rw [he] at hne
  exact lt_of_le_of_ne ((prod_ok (one_ne_zero (α := F[X]))).nonneg
    (fun p => (factor_pos ho p).le)) (Ne.symm hne)

theorem prod_le (ho : Odd (Fintype.card F)) {h : F[X]} (hh : h ≠ 0) :
    (∏' p, factor (1 : F[X]) p) ≤ ∏' p, factor h p := by
  refine le_of_tendsto_of_tendsto' (prod_ok one_ne_zero) (prod_ok hh) fun s => ?_
  exact prod_le_prod₀ (fun p _ => (factor_pos ho p).le) (fun p _ => factor_le h p)

end FqtShort
