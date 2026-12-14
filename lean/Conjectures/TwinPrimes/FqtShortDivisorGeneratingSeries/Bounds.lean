import Conjectures.TwinPrimes.FqtShortDivisorGeneratingSeries.Euler

noncomputable section
open Finset Polynomial Filter
open scoped Classical Topology

namespace FqtShort

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def radius (F : Type) [Fintype F] := orderF F ^ ((-1 : ℝ) / 2)

theorem radius_pos : 0 < radius F := Real.rpow_pos_of_pos order_pos _

theorem radius_lt : radius F < 1 := Real.rpow_lt_one_of_one_lt_of_neg order_gt (by norm_num)

theorem radius_sq : radius F * radius F = (orderF F)⁻¹ := by
  rw [radius, ← Real.rpow_add order_pos, show (-1 : ℝ) / 2 + -1 / 2 = -1 by norm_num,
    Real.rpow_neg_one]

theorem radius_pow (n : ℕ) : radius F ^ n = orderF F ^ (-(n : ℝ) / 2) := by
  rw [radius, ← Real.rpow_mul_natCast order_pos.le, show (-1 : ℝ) / 2 * n = -(n : ℝ) / 2 by ring]

def major (t : ℝ) (p : F[X]) := (2 / (1 - t)) * t ^ p.natDegree / normP p

def mass (t : ℝ) := (2 / (1 - t)) * (1 - t)⁻¹

def bound (t : ℝ) (h : F[X]) := Real.exp (mass t) * ((1 - t)⁻¹) ^ (pr h).card

theorem major_nonneg {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (p : F[X]) : 0 ≤ major t p := by
  have ho : 0 < orderF F := order_pos
  have := sub_pos.mpr ht1
  unfold major normP
  positivity

theorem sum_major {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) {s : Finset F[X]} (hs : Good s) :
    ∑ p ∈ s, major t p ≤ mass t := by
  let n := s.sup natDegree
  have hsub : s ⊆ upto F n := fun p hp => mem_upto.mpr ⟨(hs p hp).1, le_sup hp⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => major_nonneg ht ht1 p)).trans ?_
  rw [sum_upto]
  have he (j : ℕ) : (∑ p ∈ mon F j, major t p) = (2 / (1 - t)) * t ^ j := by
    calc
      _ = ∑ _p ∈ mon F j, (2 / (1 - t)) * t ^ j / orderF F ^ j := by
        exact sum_congr rfl fun p hp => by rw [major, normP, (mem_mon.mp hp).2]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_mon, Nat.cast_pow]
        exact mul_div_cancel₀ _ (pow_ne_zero j (order_pos (F := F)).ne')
  simp_rw [he]
  rw [← mul_sum, mass]
  have hgeo := (summable_geometric_of_lt_one ht ht1).sum_le_tsum (range (n + 1))
    (fun j _ => pow_nonneg ht j)
  rw [tsum_geometric_of_lt_one ht ht1] at hgeo
  exact mul_le_mul_of_nonneg_left hgeo (div_nonneg (by norm_num) (sub_pos.mpr ht1).le)

theorem norm_ge {p : F[X]} (hp : p.Monic ∧ Irreducible p) : orderF F ≤ normP p :=
  le_self_pow₀ order_gt.le (hp.1.natDegree_pos_of_not_isUnit hp.2.not_isUnit).ne'

theorem small_local {p : F[X]} (hp : p.Monic ∧ Irreducible p) {t x : ℝ}
    (hx : 0 ≤ x) (hxt : x ≤ t) (ht1 : t < 1) :
    x ^ p.natDegree * (normP p - 1)⁻¹ / (1 - x ^ p.natDegree) ≤ major t p := by
  have ht := hx.trans hxt
  have hd := (hp.1.natDegree_pos_of_not_isUnit hp.2.not_isUnit).ne'
  have hpow := pow_le_pow_left₀ hx hxt p.natDegree
  have hle := hpow.trans (pow_le_of_le_one ht ht1.le hd)
  have htwo : 2 ≤ orderF F := by
    unfold orderF
    exact_mod_cast (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
  have hnorm := htwo.trans (norm_ge hp)
  have hpos : 0 < normP p := by linarith
  have hpos' : 0 < normP p - 1 := by linarith
  have hden := sub_pos.mpr ht1
  have hinv : (normP p - 1)⁻¹ ≤ 2 / normP p := by
    rw [← one_div, div_le_div_iff₀ hpos' hpos]
    linarith
  calc
    _ ≤ t ^ p.natDegree * (2 / normP p) / (1 - t) :=
      div_le_div₀ (by positivity) (mul_le_mul hpow hinv (by positivity) (by positivity))
        hden (sub_le_sub_left hle _)
    _ = _ := by unfold major; ring

theorem local_bound {p h : F[X]} (hp : p.Monic ∧ Irreducible p) (hh : h ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    euler (fun p => |beta h p|) t p ≤
      (1 + major t p) * (if p ∈ pr h then (1 - t)⁻¹ else 1) := by
  have hden := sub_pos.mpr ht1
  have hdp := sub_pos.mpr (pow_deg_lt ht ht1 hp)
  by_cases hd : p ∣ h
  · rw [euler, beta, if_pos hd, abs_one, mul_one, if_pos ((mem_pr hh).mpr ⟨hp, hd⟩)]
    have hle := pow_le_of_le_one ht ht1.le (hp.1.natDegree_pos_of_not_isUnit hp.2.not_isUnit).ne'
    calc
      _ = (1 - t ^ p.natDegree)⁻¹ := by field_simp; ring
      _ ≤ (1 - t)⁻¹ := inv_anti₀ hden (sub_le_sub_left hle _)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (major_nonneg ht ht1 p))
  · have hn : p ∉ pr h := fun hm => hd ((mem_pr hh).mp hm).2
    have hp1 := sub_pos.mpr (norm_gt hp)
    rw [euler, beta, if_neg hd, abs_neg, abs_of_pos (inv_pos.mpr hp1), if_neg hn, mul_one]
    exact add_le_add_right (small_local hp ht le_rfl ht1) _

theorem euler_bound {s : Finset F[X]} (hs : Good s) {h : F[X]} (hh : h ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    (∏ p ∈ s, euler (fun p => |beta h p|) t p) ≤ bound t h := by
  have hden := sub_pos.mpr ht1
  have hpos : ∀ p ∈ s, 0 ≤ euler (fun p => |beta h p|) t p := by
    intro p hps
    have := sub_pos.mpr (pow_deg_lt ht ht1 (hs p hps))
    unfold euler
    positivity
  refine (prod_le_prod₀ hpos (fun p hps => local_bound (hs p hps) hh ht ht1)).trans ?_
  rw [prod_mul_distrib, ← prod_filter, prod_const, bound]
  have hprod := (Real.prod_one_add_le_exp_sum s (major_nonneg ht ht1)).trans
    (Real.exp_le_exp.mpr (sum_major ht ht1 hs))
  have hsub : s.filter (fun p => p ∈ pr h) ⊆ pr h := fun _ hp => (mem_filter.mp hp).2
  have hinv := (one_le_inv₀ hden).mpr (sub_le_self 1 ht)
  exact mul_le_mul hprod (pow_le_pow_right₀ hinv (card_le_card hsub))
    (by positivity) (Real.exp_pos _).le

theorem shell_bound_cut {s : Finset F[X]} (hs : Good s) {h : F[X]} (hh : h ≠ 0) (n : ℕ) :
    ‖shell (cut s (beta h)) (orderF F)⁻¹ n‖ ≤ bound (radius F) h * radius F ^ n := by
  have ht : 0 ≤ radius F := radius_pos.le
  rw [← radius_sq]
  exact (shell_le_prod hs _ ht radius_lt n).trans
    (mul_le_mul_of_nonneg_right (euler_bound hs hh ht radius_lt) (pow_nonneg ht n))

def pool (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :=
  (mon F n).biUnion pr

theorem pool_good (n : ℕ) : Good (pool F n) := by
  intro p hp
  obtain ⟨f, _, hpf⟩ := mem_biUnion.mp hp
  exact good_pr f p hpf

theorem shell_complete {n : ℕ} {s : Finset F[X]} (hs : pool F n ⊆ s) (h : F[X]) :
    shell (cut s (beta h)) (orderF F)⁻¹ n = shell (beta h) (orderF F)⁻¹ n := by
  refine sum_congr rfl fun f hf => ?_
  have hsub : pr f ⊆ s := fun _ hp => hs (mem_biUnion.mpr ⟨f, hf, hp⟩)
  rw [cut_full _ hsub]

theorem shell_bound {h : F[X]} (hh : h ≠ 0) (n : ℕ) :
    ‖shell (beta h) (orderF F)⁻¹ n‖ ≤ bound (radius F) h * radius F ^ n := by
  rw [← shell_complete (s := pool F n) (Subset.refl _) h]
  exact shell_bound_cut (pool_good n) hh n

end FqtShort
