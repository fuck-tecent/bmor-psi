import Mathlib
import Conjectures.Goldbach.KcTargetThm18SupIntervals.Defs
import Conjectures.Goldbach.KcTargetThm18SupIntervals.WeightedPerron
import Conjectures.Goldbach.KcTargetThm16Interval.Cor106
import Conjectures.Goldbach.KcTargetThm16Interval.Sieve
import Conjectures.Goldbach.KcTargetThm16Interval.Inputs.Vaughan
import Conjectures.Goldbach.KcTargetThm16Interval.Inputs.MainTerm
import Conjectures.Goldbach.KcTargetThm16Interval.TypeI.Prop83Single
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Red.Marks

/-!
Deduction of Theorem 1.8 (first assertion, supremum over multiplier-dependent intervals)
under `k > 6 + 4 * (D + γ)` from `WeightedPerron.prop103_ii_weighted_intervals`,
`TypeI.prop83_single_a`, `Cor106`, `Sieve`, and `Inputs.lem105_main_term`.
-/

noncomputable section

open Finset Filter Topology ArithmeticFunction KcThm16 KcThm16.MinRed KcThm16.TypeI
open scoped BigOperators Classical ArithmeticFunction.Moebius

namespace KcThm18

/-! ### Section 1: Elementary upper bound `Sval N ≤ 4 * log N + 2` -/

private lemma prod_list_telescoping (r : ℕ) :
    ∏ j ∈ Finset.range r, (((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) = ((r + 1 : ℕ) : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih]
    have hne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]

/-- Elementary linear-in-`log N` upper bound on the singular series `KcThm16.Sval N`. -/
lemma Sval_le_linear_log {N : ℕ} (hN : 3 ≤ N) :
    KcThm16.Sval N ≤ 4 * Real.log (N : ℝ) + 2 := by
  have htwin : (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) ≤ 1 := by
    have h1 : ∀ p : ℕ, (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) ≤ 1 := by
      intro p; split_ifs with h
      · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
        linarith
      · exact le_rfl
    have h0 : ∀ p : ℕ, 0 ≤ (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
      intro p; split_ifs with h
      · have hp : (2 : ℝ) ≤ (p : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
          linarith
        have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        linarith
      · norm_num
    by_cases hm : Multipliable (fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)
    · exact le_of_tendsto hm.hasProd (Filter.Eventually.of_forall fun s =>
        (Finset.prod_le_prod₀ (fun p _ => h0 p) (fun p _ => h1 p)).trans_eq Finset.prod_const_one)
    · rw [tprod_eq_one_of_not_multipliable hm]
  let S : Finset ℕ := N.primeFactors.filter (fun p => 2 < p)
  have hprod_eq : (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) =
      ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    dsimp [S]; rw [Finset.prod_filter]
  let l : List ℕ := S.sort (· ≤ ·)
  have hlen : l.length = S.card := Finset.length_sort _
  have hS_prod : ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ ((S.card + 1 : ℕ) : ℝ) := by
    have hlist_prod : ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) =
        (l.map (fun p : ℕ => ((p : ℝ) - 1) / ((p : ℝ) - 2))).prod := by
      rw [← Finset.prod_map_toList]
      have hperm : S.toList.Perm l := (Finset.sort_perm_toList S (· ≤ ·)).symm
      exact (hperm.map _).prod_eq
    have hnodup : l.Nodup := S.sort_nodup (· ≤ ·)
    have hle_pw : l.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
    have hlt_pw : l.Pairwise (· < ·) :=
      (List.pairwise_and_iff.mpr ⟨hle_pw, hnodup⟩).imp fun h => lt_of_le_of_ne h.1 h.2
    have hind : ∀ (xs : List ℕ) (m : ℕ), 1 ≤ m → xs.Pairwise (· < ·) →
        (∀ x ∈ xs, m + 2 ≤ x) →
        (xs.map (fun p : ℕ => ((p : ℝ) - 1) / ((p : ℝ) - 2))).prod ≤
          ((xs.length + m : ℕ) : ℝ) / (m : ℝ) := by
      intro xs; induction xs with
      | nil => intro m hm _ _; simp [show (m : ℝ) ≠ 0 by positivity]
      | cons a tl ih =>
        intro m hm hpw hall
        rw [List.pairwise_cons] at hpw
        have ha : m + 2 ≤ a := hall a List.mem_cons_self
        have htl_all : ∀ x ∈ tl, (m + 1) + 2 ≤ x := fun x hx => by
          have := hpw.1 x hx; omega
        have hih := ih (m + 1) (by omega) hpw.2 htl_all
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        have ha_le : ((a : ℝ) - 1) / ((a : ℝ) - 2) ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
          have har : (m : ℝ) + 2 ≤ (a : ℝ) := by exact_mod_cast ha
          have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          push_cast; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
        have htl_nn : 0 ≤ (tl.map (fun p : ℕ => ((p : ℝ) - 1) / ((p : ℝ) - 2))).prod := by
          refine List.prod_nonneg fun y hy => ?_
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          have hxr : (3 : ℝ) ≤ (x : ℝ) := by have := htl_all x hx; exact_mod_cast (show 3 ≤ x by omega)
          exact div_nonneg (by linarith) (by linarith)
        calc (((a : ℝ) - 1) / ((a : ℝ) - 2)) * (tl.map _).prod
            ≤ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (((tl.length + (m + 1) : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
              mul_le_mul ha_le hih htl_nn (by positivity)
          _ = ((tl.length + 1 + m : ℕ) : ℝ) / (m : ℝ) := by
              have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              push_cast; field_simp [hm1]; ring
    have h1 := hind l 1 le_rfl hlt_pw (fun x hx => by
      have := (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hx)).2; omega)
    rw [hlist_prod]
    rw [hlen] at h1
    simpa using h1
  have hScard : (S.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h1 : S.card ≤ N.primeFactors.card := Finset.card_filter_le _ _
    exact (by exact_mod_cast h1 : (S.card : ℝ) ≤ _).trans (primeFactors_card_le_two_log hN)
  have hS_nn : 0 ≤ ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  unfold KcThm16.Sval
  rw [hprod_eq]
  have h2t : 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) ≤ 2 := by
    linarith
  calc 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2)
      ≤ 2 * ((S.card + 1 : ℕ) : ℝ) := by
        have h1 : 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
              ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
            2 * ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
          mul_le_mul_of_nonneg_right h2t hS_nn
        linarith [hS_prod]
    _ ≤ 4 * Real.log (N : ℝ) + 2 := by push_cast; linarith

/-! ### Section 2: Weighted Corollary 10.6 for multiplier-dependent intervals -/

private lemma GextWInt_cLog_eq_Flog {N k : ℕ} {lam : ℕ → ℝ} {u v : ℕ → ℕ} {ε : ℕ → ℝ}
    (hN : 3 ≤ N) (huv_bound : ∀ a ∈ (Finset.Icc 1 N).filter (InA N k lam), 1 ≤ u a ∧ v a < N)
    (p : ℕ) :
    ((Real.log (N : ℝ) : ℝ) : ℂ) *
      GextWInt N k lam u v ε (cLog N) ((N : ℤ) - (p : ℤ)) p =
    (((Vmass N k lam)⁻¹ * ∑ a ∈ (Finset.Icc 1 N).filter (InA N k lam),
      ε a * Fa N a (u a) (v a) p : ℝ) : ℂ) := by
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hLne : ((Real.log (N : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLpos.ne'
  unfold GextWInt
  by_cases hpN : p < N
  · have hpos : 0 < (N : ℤ) - (p : ℤ) := by omega
    have hto : ((N : ℤ) - (p : ℤ)).toNat = N - p := by omega
    rw [ite_eq_left hpos, hto]
    have hfil : (Finset.Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ (N - p)) =
        ((Finset.Icc 1 N).filter (InA N k lam)).filter (fun a => a ∣ (N - p)) := by
      ext a; simp only [Finset.mem_filter]; tauto
    rw [hfil, mul_left_comm, Finset.mul_sum, Finset.sum_filter, Complex.ofReal_mul,
      Complex.ofReal_inv, one_div, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨hua1, hvaN⟩ := huv_bound a ha
    unfold Fa cLog
    by_cases hd : a ∣ (N - p)
    · by_cases hr : u a ≤ p ∧ p ≤ v a
      · rw [ite_eq_left hd, ite_eq_left hr]
        by_cases hq : ((N - p) / a).Prime
        · have hqle : (N - p) / a ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
          rw [ite_eq_left ⟨hq, hqle⟩, ite_eq_left ⟨hr.1, hr.2, hpN, hd, hq⟩]
          rw [Complex.ofReal_div, Complex.ofReal_mul]; field_simp [hLne]
        · rw [ite_eq_right (fun h => hq h.1), ite_eq_right (fun h => hq h.2.2.2.2)]; simp
      · rw [ite_eq_left hd, ite_eq_right hr, ite_eq_right (fun h => hr ⟨h.1, h.2.1⟩)]; simp
    · rw [ite_eq_right hd, ite_eq_right (fun h => hd h.2.2.2.1)]; simp
  · have hnp : ¬ 0 < (N : ℤ) - (p : ℤ) := by omega
    rw [ite_eq_right hnp, mul_zero]
    symm
    have h0 : ∑ a ∈ (Finset.Icc 1 N).filter (InA N k lam), ε a * Fa N a (u a) (v a) p = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      unfold Fa
      rw [ite_eq_right (fun h => hpN h.2.2.1), mul_zero]
    rw [h0, mul_zero, Complex.ofReal_zero]

private lemma noncoprime_typeII_weighted_bound {N k U₁ : ℕ} {lam : ℕ → ℝ} {z : ℝ}
    {u v : ℕ → ℕ} {ε : ℕ → ℝ}
    (hN : 3 ≤ N) (hU₁ : 1 ≤ U₁)
    (_huv_bound : ∀ a ∈ (Finset.Icc 1 N).filter (InA N k lam), 1 ≤ u a ∧ v a < N)
    (hε : ∀ a, |ε a| ≤ 1)
    (hV_pos : 0 < Vmass N k lam)
    (hFam_cop : ∀ a ∈ (Finset.Icc 1 N).filter (InA N k lam), Nat.Coprime a N) :
    let Fam := (Finset.Icc 1 N).filter (InA N k lam)
    let Rz : ℕ → ℂ := fun n => if ∀ p ∈ n.primeFactors, z < (p : ℝ) then 1 else 0
    let ν : ℕ → ℂ := fun n => ((μ n : ℤ) : ℂ) * Rz n
    let cV : ℕ → ℂ := fun r => ∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)),
      ((Λ ℓ : ℝ) : ℂ)
    let F : ℕ → ℂ := fun p => GextWInt N k lam u v ε (cLog N) ((N : ℤ) - (p : ℤ)) p
    ‖∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
        if ¬ (Nat.Coprime d N ∧ Nat.Coprime r N) then ν d * cV r * Rz r * F (d * r) else 0‖ ≤
      (Vmass N k lam)⁻¹ * (Fam.card : ℝ) * (4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  dsimp only
  set Fam := (Finset.Icc 1 N).filter (InA N k lam)
  set L := Real.log (N : ℝ)
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  -- If ¬ (Coprime d N ∧ Coprime r N), then some prime p | gcd(d*r, N) divides N - d*r = a*q.
  -- Since Coprime a N, p | q, and q is prime, so q = p | N! Hence for each a ∈ Fam and p | N,
  -- d * r = N - a * p is uniquely determined!
  have hF_bd : ∀ d r : ℕ, d ∈ Finset.Icc (U₁ + 1) N → r ∈ Finset.Icc (U₁ + 1) N →
      ¬ (Nat.Coprime d N ∧ Nat.Coprime r N) →
      ‖GextWInt N k lam u v ε (cLog N) ((N : ℤ) - ((d * r : ℕ) : ℤ)) (d * r)‖ ≤
        (Vmass N k lam)⁻¹ * ∑ a ∈ Fam,
          if d * r < N ∧ a ∣ (N - d * r) ∧ ((N - d * r) / a).Prime ∧ ((N - d * r) / a) ∣ N then
            (1 : ℝ) else 0 := by
    intro d r _ _ hnc
    unfold GextWInt
    by_cases hlt : d * r < N
    · have hpos : 0 < (N : ℤ) - ((d * r : ℕ) : ℤ) := by omega
      have hto : ((N : ℤ) - ((d * r : ℕ) : ℤ)).toNat = N - d * r := by omega
      rw [ite_eq_left hpos, hto, norm_mul, norm_div, norm_one, Complex.norm_real,
        Real.norm_of_nonneg hV_pos.le, one_div]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hV_pos.le)
      have hfil : (Finset.Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ (N - d * r)) =
          Fam.filter (fun a => a ∣ (N - d * r)) := by
        ext a; simp only [Fam, Finset.mem_filter]; tauto
      rw [hfil, Finset.sum_filter]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
      by_cases hdvd : a ∣ (N - d * r)
      · rw [ite_eq_left hdvd]
        by_cases hq : ((N - d * r) / a).Prime
        · have hqdvdN : ((N - d * r) / a) ∣ N := by
            have hnotcop : ¬ Nat.Coprime (d * r) N := fun hc =>
              hnc (Nat.coprime_mul_iff_left.mp hc)
            have hgcd_ne : Nat.gcd (d * r) N ≠ 1 := fun h => hnotcop h
            set g := (Nat.gcd (d * r) N).minFac
            have hg_pr : g.Prime := Nat.minFac_prime hgcd_ne
            have hg_dr : g ∣ d * r := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
            have hg_N : g ∣ N := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
            have hg_sub : g ∣ (N - d * r) := Nat.dvd_sub hg_N hg_dr
            have haq : a * ((N - d * r) / a) = N - d * r := Nat.mul_div_cancel' hdvd
            rw [← haq] at hg_sub
            rcases hg_pr.dvd_mul.mp hg_sub with hga | hgq
            · exfalso
              have hcop_a : Nat.Coprime a N := hFam_cop a ha
              have : g ∣ Nat.gcd a N := Nat.dvd_gcd hga hg_N
              rw [hcop_a] at this
              exact hg_pr.not_dvd_one this
            · have heq : g = (N - d * r) / a := (hq.dvd_iff_eq hg_pr.ne_one).mp hgq |>.symm
              rw [← heq]; exact hg_N
          by_cases hr : u a ≤ d * r ∧ d * r ≤ v a
          · rw [ite_eq_left hr, ite_eq_left ⟨hlt, hdvd, hq, hqdvdN⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc |ε a| * ‖cLog N ((N - d * r) / a)‖ ≤ 1 * 1 :=
                  mul_le_mul (hε a) (cLog_norm_le_one hN _) (norm_nonneg _) zero_le_one
              _ = 1 := mul_one 1
          · rw [ite_eq_right hr, ite_eq_left ⟨hlt, hdvd, hq, hqdvdN⟩, norm_zero]
            exact zero_le_one
        · by_cases hr : u a ≤ d * r ∧ d * r ≤ v a
          · rw [ite_eq_left hr, ite_eq_right (fun h => hq h.2.2.1)]
            unfold cLog; rw [ite_eq_right (fun h => hq h.1), mul_zero, norm_zero]
          · rw [ite_eq_right hr, ite_eq_right (fun h => hq h.2.2.1), norm_zero]
      · rw [ite_eq_right hdvd, norm_zero, ite_eq_right (fun h => hdvd h.2.1)]
    · have hnp : ¬ 0 < (N : ℤ) - ((d * r : ℕ) : ℤ) := by omega
      rw [ite_eq_right hnp, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hV_pos.le) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  -- Norm of ν d * cV r * Rz r ≤ L
  have hcoef_le : ∀ d r : ℕ, r ∈ Finset.Icc (U₁ + 1) N →
      ‖(((μ d : ℤ) : ℂ) * (if ∀ p ∈ d.primeFactors, z < (p : ℝ) then (1 : ℂ) else 0)) *
        (∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)), ((Λ ℓ : ℝ) : ℂ)) *
        (if ∀ p ∈ r.primeFactors, z < (p : ℝ) then (1 : ℂ) else 0)‖ ≤ L := by
    intro d r hr
    have hrI := Finset.mem_Icc.mp hr
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast]
    have hμ : |((μ d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hrz1 : ‖if ∀ p ∈ d.primeFactors, z < (p : ℝ) then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
    have hrz2 : ‖if ∀ p ∈ r.primeFactors, z < (p : ℝ) then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
    have hcV : ‖∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)), ((Λ ℓ : ℝ) : ℂ)‖ ≤ L := by
      calc _ ≤ ∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)), ‖((Λ ℓ : ℝ) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ ℓ ∈ r.divisors, Λ ℓ := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => norm_nonneg _)).trans_eq ?_
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        _ = Real.log (r : ℝ) := ArithmeticFunction.vonMangoldt_sum
        _ ≤ L := Real.log_le_log (by exact_mod_cast (by omega : 0 < r)) (by exact_mod_cast hrI.2)
    calc |((μ d : ℤ) : ℝ)| * ‖if ∀ p ∈ d.primeFactors, z < (p : ℝ) then (1 : ℂ) else 0‖ *
            ‖∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)), ((Λ ℓ : ℝ) : ℂ)‖ *
            ‖if ∀ p ∈ r.primeFactors, z < (p : ℝ) then (1 : ℂ) else 0‖
        ≤ 1 * 1 * L * 1 := by gcongr
      _ = L := by ring
  -- For each a ∈ Fam, count triples (d, r) with d*r = N - a*q, q ∈ N.primeFactors:
  -- at most N.primeFactors.card * (2 * √N) ≤ (2 * L) * (2 * √N) = 4 * √N * L!
  have hper_a : ∀ a ∈ Fam,
      ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
        (if d * r < N ∧ a ∣ (N - d * r) ∧ ((N - d * r) / a).Prime ∧ ((N - d * r) / a) ∣ N then (1 : ℝ) else 0) ≤
      4 * Real.sqrt (N : ℝ) * L := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have hsub :
        (∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
          if d * r < N ∧ a ∣ (N - d * r) ∧ ((N - d * r) / a).Prime ∧ ((N - d * r) / a) ∣ N then (1 : ℝ) else 0) ≤
        ∑ q ∈ N.primeFactors,
          if a * q < N then ((N - a * q).divisors.card : ℝ) else 0 := by
      let S := (Finset.Icc (U₁ + 1) N ×ˢ Finset.Icc (U₁ + 1) N).filter
        (fun x => x.1 * x.2 < N ∧ a ∣ (N - x.1 * x.2) ∧
          ((N - x.1 * x.2) / a).Prime ∧ ((N - x.1 * x.2) / a) ∣ N)
      have hlhs : (∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
            if d * r < N ∧ a ∣ (N - d * r) ∧ ((N - d * r) / a).Prime ∧ ((N - d * r) / a) ∣ N then (1 : ℝ) else 0) =
          (S.card : ℝ) := by
        rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hlhs]
      let T := N.primeFactors.biUnion (fun q =>
        if a * q < N then (N - a * q).divisors.image (fun d => (d, (N - a * q) / d)) else ∅)
      have hST : S ⊆ T := by
        intro x hx
        obtain ⟨hxP, hlt, hdvd, hqpr, hqdvd⟩ := Finset.mem_filter.mp hx
        have hqmem : (N - x.1 * x.2) / a ∈ N.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hqpr, hqdvd, by omega⟩
        have haq : a * ((N - x.1 * x.2) / a) = N - x.1 * x.2 := Nat.mul_div_cancel' hdvd
        have haq_lt : a * ((N - x.1 * x.2) / a) < N := by
          have hx1 : 1 ≤ x.1 := by have := (Finset.mem_Icc.mp (Finset.mem_product.mp hxP).1).1; omega
          have hx2 : 1 ≤ x.2 := by have := (Finset.mem_Icc.mp (Finset.mem_product.mp hxP).2).1; omega
          have : 0 < x.1 * x.2 := Nat.mul_pos hx1 hx2
          omega
        have heq_dr : N - a * ((N - x.1 * x.2) / a) = x.1 * x.2 := by omega
        refine Finset.mem_biUnion.mpr ⟨(N - x.1 * x.2) / a, hqmem, ?_⟩
        rw [ite_eq_left haq_lt]
        refine Finset.mem_image.mpr ⟨x.1, Nat.mem_divisors.mpr ⟨by rw [heq_dr]; exact dvd_mul_right x.1 x.2, by omega⟩, ?_⟩
        have hx1 : 0 < x.1 := by have := (Finset.mem_Icc.mp (Finset.mem_product.mp hxP).1).1; omega
        rw [heq_dr, Nat.mul_div_cancel_left x.2 hx1]
      have hcard_le : S.card ≤ ∑ q ∈ N.primeFactors,
          if a * q < N then (N - a * q).divisors.card else 0 := by
        refine (Finset.card_le_card hST).trans ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun q _ => ?_))
        split_ifs
        · exact Finset.card_image_le
        · simp
      have hcast : (S.card : ℝ) ≤ ((∑ q ∈ N.primeFactors, if a * q < N then (N - a * q).divisors.card else 0 : ℕ) : ℝ) := by
        exact_mod_cast hcard_le
      refine hcast.trans_eq ?_
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
    refine hsub.trans ?_
    calc ∑ q ∈ N.primeFactors, (if a * q < N then ((N - a * q).divisors.card : ℝ) else 0)
        ≤ ∑ _q ∈ N.primeFactors, (2 * Real.sqrt (N : ℝ)) := by
          refine Finset.sum_le_sum fun q _ => ?_
          split_ifs with hlt
          · exact (divisors_card_le_two_sqrt (N - a * q)).trans
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le N (a * q))) (by norm_num))
          · positivity
      _ = (N.primeFactors.card : ℝ) * (2 * Real.sqrt (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * L) * (2 * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (primeFactors_card_le_two_log hN) (by positivity)
      _ = 4 * Real.sqrt (N : ℝ) * L := by ring
  calc _
      ≤ ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
          L * ((Vmass N k lam)⁻¹ * ∑ a ∈ Fam,
            if d * r < N ∧ a ∣ (N - d * r) ∧ ((N - d * r) / a).Prime ∧ ((N - d * r) / a) ∣ N then (1 : ℝ) else 0) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
        by_cases hnc : ¬ (Nat.Coprime d N ∧ Nat.Coprime r N)
        · rw [ite_eq_left hnc, norm_mul]
          exact mul_le_mul (hcoef_le d r hr) (hF_bd d r hd hr hnc) (norm_nonneg _) hLpos.le
        · rw [ite_eq_right hnc, norm_zero]
          exact mul_nonneg hLpos.le (mul_nonneg (inv_nonneg.mpr hV_pos.le)
            (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
    _ = (Vmass N k lam)⁻¹ * L * ∑ a ∈ Fam, ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
          if d * r < N ∧ a ∣ (N - d * r) ∧ ((N - d * r) / a).Prime ∧ ((N - d * r) / a) ∣ N then (1 : ℝ) else 0 := by
        simp_rw [← Finset.mul_sum]
        rw [show (∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N, ∑ a ∈ Fam,
              if d * r < N ∧ a ∣ (N - d * r) ∧ ((N - d * r) / a).Prime ∧ ((N - d * r) / a) ∣ N then (1 : ℝ) else 0) =
            ∑ a ∈ Fam, ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
              if d * r < N ∧ a ∣ (N - d * r) ∧ ((N - d * r) / a).Prime ∧ ((N - d * r) / a) ∣ N then (1 : ℝ) else 0 by
          trans ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ a ∈ Fam, ∑ r ∈ Finset.Icc (U₁ + 1) N,
            if d * r < N ∧ a ∣ (N - d * r) ∧ ((N - d * r) / a).Prime ∧ ((N - d * r) / a) ∣ N then (1 : ℝ) else 0
          · refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · exact Finset.sum_comm]
        ring
    _ ≤ (Vmass N k lam)⁻¹ * L * ∑ _a ∈ Fam, (4 * Real.sqrt (N : ℝ) * L) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_a) (by positivity)
    _ = (Vmass N k lam)⁻¹ * (Fam.card : ℝ) * (4 * Real.sqrt (N : ℝ) * L ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

set_option maxHeartbeats 5000000 in
/-- Weighted Corollary 10.6(ii) for arbitrary signs `|ε a| ≤ 1` and multiplier-dependent
interior intervals `[u a, v a] ⊆ [L ^ (-γ₀) * N, (1 - L ^ (-γ₀)) * N]`. -/
theorem weighted_cor106_intervals
    (hGRH : GRHHyp) (h103w : Prop103iWeightedStmt) (h109 : Lem109Stmt) (hZF : ZeroFree)
    {θ₂ ζ ϱ ι C E γ₀ : ℝ} {k : ℕ}
    (hθ₂0 : 0 < θ₂) (hθ₂half : θ₂ < 1 / 2) (hθζ : θ₂ < ζ) (hζ1 : ζ < 1)
    (hι0 : 0 < ι) (hθιϱ : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1 - θ₂)
    (hC0 : 0 < C) (hE0 : 0 < E) (hECζ : 0 < E + 4 * C - 2 * ζ) (hγ₀ : 1 ≤ γ₀)
    (hk : 1 ≤ k)
    (hk1 : 2 * (E + 4 * C - 2 * ζ) < ι * (k : ℝ))
    (hk2 : (E + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ)) :
    ∃ B₀' K : ℝ, 2 ≤ B₀' ∧ 0 < K ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → Even N →
        let L := Real.log (N : ℝ)
        ∀ (lam : ℕ → ℝ), Family N k lam B₀' θ₂ →
        ∀ (u v : ℕ → ℕ) (ε : ℕ → ℝ),
          (∀ a ∈ (Finset.Icc 1 N).filter (InA N k lam),
            L ^ (-γ₀) * (N : ℝ) ≤ (u a : ℝ) ∧ u a ≤ v a ∧ (v a : ℝ) ≤ (1 - L ^ (-γ₀)) * (N : ℝ)) →
          (∀ a, |ε a| ≤ 1) →
          let Fam := (Finset.Icc 1 N).filter (InA N k lam)
          let Λsum := ∑ i : Fin k, lam ((i : ℕ) + 1)
          |(Vmass N k lam)⁻¹ * ∑ a ∈ Fam, ε a *
              ((∑ p ∈ (Finset.Icc (u a) (v a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
                Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) -
               KcThm16.Sa N a * ((v a - u a : ℕ) : ℝ) / (a : ℝ))| ≤
            K * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 := by
  have hQ7f : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := q7f_of_grh hGRH
  have hRH : RHHyp := rh_of_grh hGRH
  set A : ℝ := E / 2 + C + 10
  have hA : 0 < A := by positivity
  obtain ⟨B₀', K₁, hB₀', hK₁, N₁, h103⟩ :=
    prop103_ii_weighted_intervals hGRH h103w h109 hZF θ₂ ζ ϱ ι (1 / 11 : ℝ) C E γ₀ k
      hθ₂0 hθ₂half hθζ hζ1 hι0 hθιϱ hϱ1 (by norm_num) (by norm_num) hC0 hE0 hECζ hγ₀ hk hk1 hk2
  obtain ⟨N₂, hP83⟩ := prop83_single_a hGRH hQ7f hθ₂0 hθζ hζ1 (by linarith : 0 < γ₀) hA
  obtain ⟨C_θ, hC_θ, hθ⟩ := theta_interval_grh hGRH
  obtain ⟨N₃, _, hvarsig⟩ := Sieve.varsigma_primes_le hRH
  have hL_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_base : ∀ᶠ N : ℕ in atTop,
      max (max N₁ N₂) (max N₃ 1024) ≤ N ∧ Real.exp 20 ≤ Real.log (N : ℝ) :=
    (eventually_ge_atTop _).and (hL_tend.eventually_ge_atTop (Real.exp 20))
  have hev_u1 : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ ((1 : ℝ) / 11) ≤ (⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ∧
      2 ≤ ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊ ∧
      (N : ℝ) ^ ((1 : ℝ) / 10) < Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) ∧
      Real.exp (Real.log (N : ℝ) ^ ζ) < Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) ∧
      (1 : ℝ) ≤ Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) := by
    have hpow1 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 11) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := by
      have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 110)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 110)).comp tendsto_natCast_atTop_atTop
      filter_upwards [eventually_ge_atTop 2, ht.eventually_ge_atTop 2] with N hN h2
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hmul : (N : ℝ) ^ ((1 : ℝ) / 11) * (N : ℝ) ^ ((1 : ℝ) / 110) = (N : ℝ) ^ ((1 : ℝ) / 10) := by
        rw [← Real.rpow_add hNpos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 11)]
    have hpow2 : ∀ᶠ N : ℕ in atTop, (3 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3
    have hpow3 : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ γ₀ < (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h := (isLittleO_log_rpow_rpow_atTop γ₀ (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1 / 2)
      filter_upwards [eventually_ge_atTop 4, tendsto_natCast_atTop_atTop.eventually h] with N hN h1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _)] at h1
      linarith [Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 2)]
    have hpow4 : ∀ᶠ N : ℕ in atTop, Real.exp (Real.log (N : ℝ) ^ ζ) < (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h := ((tendsto_rpow_atTop (sub_pos.mpr hζ1)).comp hL_tend).eventually_gt_atTop (2 : ℝ)
      filter_upwards [eventually_ge_atTop 4, h] with N hN h1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hm := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hLpos ζ)
      dsimp only [Function.comp] at hm
      rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at hm
      rw [Real.rpow_def_of_pos hNpos]
      exact Real.exp_lt_exp.mpr (by linarith)
    filter_upwards [eventually_ge_atTop 4, hpow1, hpow2, hpow3, hpow4] with N hN h1 h2 h3 h4
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hfl : (N : ℝ) ^ ((1 : ℝ) / 10) - 1 < (⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 10))]
    have h11 : (N : ℝ) ^ ((1 : ℝ) / 11) ≤ (⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 11) := Real.one_le_rpow (by exact_mod_cast show 1 ≤ N by omega) (by norm_num)
      linarith
    have h2' : 2 ≤ ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊ := by
      have : (2 : ℝ) ≤ (⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) := by linarith
      exact_mod_cast this
    have hsqrt_le : (N : ℝ) ^ ((1 : ℝ) / 2) < Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) := by
      rw [Real.rpow_neg hLpos.le, inv_mul_eq_div, lt_div_iff₀ (Real.rpow_pos_of_pos hLpos γ₀)]
      have hmul : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 2)]
    have h10_lt : (N : ℝ) ^ ((1 : ℝ) / 10) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast show 1 ≤ N by omega) (by norm_num)
    have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow (by exact_mod_cast show 1 ≤ N by omega) (by norm_num)
    exact ⟨h11, h2', lt_of_le_of_lt h10_lt hsqrt_le, lt_trans h4 hsqrt_le, le_of_lt (lt_of_le_of_lt h1_le hsqrt_le)⟩
  have hev_err : ∀ᶠ N : ℕ in atTop,
      ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) *
        (N : ℝ) ^ ((9 : ℝ) / 10) * Real.log (N : ℝ) ^ 4 ≤ (N : ℝ) * Real.log (N : ℝ) ^ (-A) := by
    have h1 := ((tendsto_rpow_atTop (sub_pos.mpr (by linarith : θ₂ < 1))).comp hL_tend).eventually_ge_atTop (120 : ℝ)
    have h2 := (isLittleO_log_rpow_rpow_atTop (A + 4) (by norm_num : (0 : ℝ) < 1 / 20)).bound
      (show (0 : ℝ) < 1 / (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1)) by positivity)
    filter_upwards [eventually_ge_atTop 4, h1, tendsto_natCast_atTop_atTop.eventually h2] with N hN h1' h2'
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have h1'' : 3 * Real.log (N : ℝ) ^ θ₂ ≤ (1 / 40 : ℝ) * Real.log (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hLpos.le θ₂)
      dsimp only [Function.comp] at hmul
      rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at hmul
      linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _)] at h2'
    have hexp : Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 40) := by
      rw [Real.rpow_def_of_pos hNpos]; exact Real.exp_le_exp.mpr (by linarith)
    have hLA : ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) * Real.log (N : ℝ) ^ (A + 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := by
      have hpos : (0 : ℝ) < ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) := by positivity
      have := mul_le_mul_of_nonneg_left h2' hpos.le
      calc _ ≤ (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1)) * (1 / (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1)) * (N : ℝ) ^ ((1 : ℝ) / 20)) := this
        _ = (N : ℝ) ^ ((1 : ℝ) / 20) := by field_simp [hpos.ne']
    have hLA_pos : 0 < Real.log (N : ℝ) ^ A := Real.rpow_pos_of_pos hLpos A
    rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, le_div_iff₀ hLA_pos]
    have hL4 : Real.log (N : ℝ) ^ 4 * Real.log (N : ℝ) ^ A = Real.log (N : ℝ) ^ (A + 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hLpos]; congr 1; push_cast; ring
    have hNpow : (N : ℝ) ^ ((1 : ℝ) / 40) * (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((9 : ℝ) / 10) ≤ (N : ℝ) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      nth_rw 2 [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast show 1 ≤ N by omega) (by norm_num)
    calc ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) *
            (N : ℝ) ^ ((9 : ℝ) / 10) * Real.log (N : ℝ) ^ 4 * Real.log (N : ℝ) ^ A
        = Real.exp (3 * Real.log (N : ℝ) ^ θ₂) *
            (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) * (Real.log (N : ℝ) ^ 4 * Real.log (N : ℝ) ^ A)) *
            (N : ℝ) ^ ((9 : ℝ) / 10) := by ring
      _ = Real.exp (3 * Real.log (N : ℝ) ^ θ₂) *
            (((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) * Real.log (N : ℝ) ^ (A + 4)) *
            (N : ℝ) ^ ((9 : ℝ) / 10) := by rw [hL4]
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 40) * (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((9 : ℝ) / 10) := by gcongr
      _ ≤ (N : ℝ) := hNpow
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_base.and (hev_u1.and hev_err))
  refine ⟨B₀', 12 * (γ₀ + 3) * K₁ + 6, hB₀', by positivity, N₀, ?_⟩
  intro N hN hEven
  obtain ⟨⟨hNmax, hL20⟩, ⟨⟨hU11, hU2, hV0_lt, hz_lt, hu1_ge1⟩, herr_abs⟩⟩ := hN₀ N hN
  dsimp only
  set L := Real.log (N : ℝ)
  set z := Real.exp (L ^ ζ)
  set U₁ := ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNmax
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNmax
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNmax
  have hN1024 : 1024 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNmax
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos 20) hL20
  have hL1 : 1 ≤ L := by linarith [Real.add_one_le_exp (20 : ℝ)]
  have hL_ge_e2 : Real.exp 2 ≤ L := le_trans (Real.exp_le_exp.mpr (by norm_num)) hL20
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 20) hL20
    rw [Real.log_exp] at this; linarith
  intro lam hF u v ε huv hε
  set Fam := (Finset.Icc 1 N).filter (InA N k lam)
  set V := Vmass N k lam
  set Λsum := ∑ i : Fin k, lam ((i : ℕ) + 1)
  have huv_nat : ∀ a ∈ Fam, 1 ≤ u a ∧ v a < N := fun a ha => by
    obtain ⟨hu_lo, _, hv_hi⟩ := huv a ha
    have h1 : 1 ≤ u a := by exact_mod_cast (hu1_ge1.trans hu_lo)
    have h2 : v a < N := by
      have : (1 - L ^ (-γ₀)) * (N : ℝ) < (N : ℝ) := by
        have : 0 < L ^ (-γ₀) * (N : ℝ) := by positivity
        linarith
      exact_mod_cast lt_of_le_of_lt hv_hi this
    exact ⟨h1, h2⟩
  -- Family bounds via Marks
  have hfl := family_large hF hB₀' hθ₂half hL20
  have hVi := Vi_bounds hF (by linarith) (by omega) hfl.1 hfl.2.1 hfl.2.2
  have hV_lo : ((1 : ℝ) / 30) ^ k ≤ V := hVi.2.1
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  have hV_inv_le : V⁻¹ ≤ (30 : ℝ) ^ k := by
    have h1 : (1 / 30 : ℝ) ^ k = ((30 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
    rw [h1] at hV_lo; exact inv_le_of_inv_le₀ (by positivity) hV_lo
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j) :=
    fun i j hij => markSet_disjoint hF (by linarith) (by omega) hij
  have ha_props : ∀ a ∈ Fam, 1 ≤ a ∧ (a : ℝ) ≤ Real.exp (3 * L ^ θ₂) ∧
      Nat.Coprime a N ∧ (∀ p ∈ a.primeFactors, (p : ℝ) ≤ Real.exp (2 * L ^ θ₂)) ∧
      a.primeFactors.card = k := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have hInA := (Finset.mem_filter.mp ha).2
    obtain ⟨f, hf, hfa⟩ := (inA_iff_prod hdisj a).mp hInA
    have hp_le : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Real.exp (2 * L ^ θ₂) := by
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      rw [hfa] at hp_dvd
      obtain ⟨i, _, hi⟩ := hp_pr.prime.exists_mem_finset_dvd hp_dvd
      have hfi := mem_markSet.mp (hf i)
      have heq : p = f i := (Nat.prime_dvd_prime_iff_eq hp_pr hfi.2.1).mp hi
      rw [heq]
      have hlam_i := lam_mono hF (by linarith) (by omega) ((i : ℕ) + 1) k (by omega) (by have := i.isLt; omega) le_rfl
      exact hfi.2.2.2.2.trans (Real.exp_le_exp.mpr (by linarith [hF.2.1]))
    have hcop : Nat.Coprime a N := by
      rw [hfa]; apply Nat.coprime_prod_left_iff.mpr; intro i _
      have hfi := mem_markSet.mp (hf i)
      exact hfi.2.1.coprime_iff_not_dvd.mpr hfi.2.2.1
    have ha_le : (a : ℝ) ≤ Real.exp (3 * L ^ θ₂) := by
      rw [hfa, Nat.cast_prod]
      have hsum_lam : ∑ i : Fin k, 2 * lam ((i : ℕ) + 1) ≤ 3 * L ^ θ₂ := by
        have hgeom : ∀ i : Fin k, lam ((i : ℕ) + 1) ≤ (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) * lam k := by
          intro i
          have hstep : ∀ d : ℕ, (i : ℕ) + 1 + d ≤ k →
              (7 : ℝ) ^ d * lam ((i : ℕ) + 1) ≤ lam ((i : ℕ) + 1 + d) := by
            intro d; induction d with
            | zero => intro _; simp
            | succ d ih =>
              intro hd
              have h1 := ih (by omega)
              have h2 := hF.2.2 ((i : ℕ) + 1 + d) (by omega) (by omega)
              rw [pow_succ', mul_assoc, ← Nat.add_assoc]
              linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 7)]
          have h := hstep (k - 1 - (i : ℕ)) (by omega)
          rw [show (i : ℕ) + 1 + (k - 1 - (i : ℕ)) = k by omega] at h
          rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
          linarith
        have hsum_pow : ∑ i : Fin k, (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) ≤ 3 / 2 := by
          have hrew : ∑ i : Fin k, (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) = ∑ j ∈ Finset.range k, (1 / 7 : ℝ) ^ j := by
            refine Finset.sum_bij (fun i _ => k - 1 - (i : ℕ)) (fun i _ => Finset.mem_range.mpr (by omega))
              (fun i₁ _ i₂ _ h => Fin.ext (by omega))
              (fun j hj => ⟨⟨k - 1 - j, by have := Finset.mem_range.mp hj; omega⟩, Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hj; omega⟩)
              (fun _ _ => rfl)
          rw [hrew, geom_sum_eq (by norm_num : (1 / 7 : ℝ) ≠ 1)]
          have hge : 0 ≤ (1 / 7 : ℝ) ^ k := by positivity
          have heq : ((1 / 7 : ℝ) ^ k - 1) / (1 / 7 - 1) = (1 - (1 / 7 : ℝ) ^ k) * (7 / 6) := by ring
          linarith
        have hlamk_nn : 0 ≤ lam k := by
          have := lam_one_pos hF (by linarith) (by omega)
          have := lam_one_le hF (by linarith) (by omega) k (by omega) le_rfl
          linarith
        calc ∑ i : Fin k, 2 * lam ((i : ℕ) + 1)
            ≤ ∑ i : Fin k, 2 * ((1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) * lam k) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hgeom i) (by norm_num)
          _ = 2 * lam k * ∑ i : Fin k, (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ 2 * lam k * (3 / 2) := mul_le_mul_of_nonneg_left hsum_pow (by positivity)
          _ = 3 * lam k := by ring
          _ ≤ 3 * L ^ θ₂ := mul_le_mul_of_nonneg_left hF.2.1 (by norm_num)
      calc ∏ i : Fin k, (f i : ℝ) ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => (mem_markSet.mp (hf i)).2.2.2.2
        _ = Real.exp (∑ i : Fin k, 2 * lam ((i : ℕ) + 1)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (3 * L ^ θ₂) := Real.exp_le_exp.mpr hsum_lam
    exact ⟨ha1, ha_le, hcop, hp_le, hInA.2.1⟩
  have hcard_Fam : (Fam.card : ℝ) ≤ Real.exp (3 * L ^ θ₂) := by
    have hsub : Fam ⊆ Finset.Icc 1 ⌊Real.exp (3 * L ^ θ₂)⌋₊ := fun a ha =>
      Finset.mem_Icc.mpr ⟨(ha_props a ha).1, Nat.le_floor (ha_props a ha).2.1⟩
    have hc : Fam.card ≤ ⌊Real.exp (3 * L ^ θ₂)⌋₊ := by
      have := (Finset.card_le_card hsub).trans_eq (Nat.card_Icc 1 _)
      omega
    exact (by exact_mod_cast hc : (Fam.card : ℝ) ≤ _).trans (Nat.floor_le (Real.exp_pos _).le)
  have hsum_inv : ∑ a ∈ Fam, (1 : ℝ) / (a : ℝ) ≤ V := by
    let Phi : (Fin k → ℕ) → ℕ := fun f => ∏ i : Fin k, f i
    let Box := Fintype.piFinset (fun i : Fin k => markSet N k lam i)
    have hsub : Fam ⊆ Box.image Phi := fun a ha => by
      obtain ⟨f, hf, hfa⟩ := (inA_iff_prod hdisj a).mp (Finset.mem_filter.mp ha).2
      exact Finset.mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr hf, hfa.symm⟩
    have hprod_eq : ∑ f ∈ Box, (1 : ℝ) / (Phi f : ℝ) = V := by
      symm; dsimp only [Box, Phi, V, Vmass]; rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ => one_div _
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      ((Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)).trans_eq hprod_eq)
  have hΛ_ge3 : (3 : ℝ) ≤ Λsum / Real.log 2 + 3 := by
    have : 0 ≤ Λsum / Real.log 2 := div_nonneg (Finset.sum_nonneg fun i _ => by
      have h1 := lam_one_pos hF (by linarith) (by omega : 3 ≤ N)
      have h2 := lam_one_le hF (by linarith) (by omega : 3 ≤ N) ((i : ℕ) + 1) (by omega) (by omega)
      linarith) (Real.log_pos (by norm_num)).le
    linarith
  have hLA_le_main : (N : ℝ) * L ^ (-A) ≤
      (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 := by
    have hexp_le : L ^ (-A) ≤ L ^ (5 / 2 - C - E / 2) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp only [A]; linarith)
    have hlogsq : (1 : ℝ) ≤ (Real.log L) ^ 2 := one_le_pow₀ hlogL_ge1
    have hX_nn : 0 ≤ (N : ℝ) * L ^ (5 / 2 - C - E / 2) := by positivity
    have h1 : (N : ℝ) * L ^ (-A) ≤ (N : ℝ) * L ^ (5 / 2 - C - E / 2) :=
      mul_le_mul_of_nonneg_left hexp_le hNpos.le
    have h2 : 1 * ((N : ℝ) * L ^ (5 / 2 - C - E / 2)) * 1 ≤
        (Λsum / Real.log 2 + 3) * ((N : ℝ) * L ^ (5 / 2 - C - E / 2)) * (Real.log L) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hX_nn) hlogsq zero_le_one (by positivity)
    linarith
  -- Apply Vaughan's identity to F(p) = GextWInt N k lam u v ε (cLog N) (N - p) p
  let F : ℕ → ℂ := fun p => GextWInt N k lam u v ε (cLog N) ((N : ℤ) - (p : ℤ)) p
  let Flog : ℕ → ℝ := fun p => V⁻¹ * ∑ a ∈ Fam, ε a * Fa N a (u a) (v a) p
  have hF_supp : ∀ p : ℕ, F p ≠ 0 → (N : ℝ) ^ ((1 : ℝ) / 10) < (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) := by
    intro p hp
    unfold F GextWInt at hp
    by_cases hpos : 0 < (N : ℤ) - (p : ℤ)
    · rw [ite_eq_left hpos] at hp
      have hsum_ne : ∑ a ∈ (Finset.Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ ((N : ℤ) - (p : ℤ)).toNat),
          (if u a ≤ p ∧ p ≤ v a then (ε a : ℂ) * cLog N (((N : ℤ) - (p : ℤ)).toNat / a) else 0) ≠ 0 := by
        intro h0; exact hp (by rw [h0, mul_zero])
      obtain ⟨a, ha_mem, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have haFam : a ∈ Fam := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha_mem).1, (Finset.mem_filter.mp ha_mem).2.1⟩
      have hr : u a ≤ p ∧ p ≤ v a := by
        by_contra hnot; exact ha_ne (ite_eq_right hnot)
      obtain ⟨hu_lo, _, _⟩ := huv a haFam
      exact ⟨lt_of_lt_of_le (lt_of_lt_of_le hV0_lt hu_lo) (by exact_mod_cast hr.1),
             by exact_mod_cast (show p ≤ N by omega)⟩
    · exact absurd (ite_eq_right hpos) hp
  have hvaugh := KcThm16.Inputs.vaughan_tenth ζ (lt_trans hθ₂0 hθζ) hζ1 N (by omega) hEven F hF_supp
  dsimp only at hvaugh
  have hLF : ∀ p : ℕ, ((L : ℝ) : ℂ) * F p = (Flog p : ℂ) :=
    fun p => GextWInt_cLog_eq_Flog (by omega) huv_nat p
  set Rz : ℕ → ℂ := fun n => if ∀ p ∈ n.primeFactors, z < (p : ℝ) then 1 else 0
  set ν : ℕ → ℂ := fun n => ((μ n : ℤ) : ℂ) * Rz n
  set cV : ℕ → ℂ := fun r => ∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)),
    ((Λ ℓ : ℝ) : ℂ)
  have hRz_cast : ∀ n : ℕ, Rz n = ((RzR z n : ℝ) : ℂ) := fun n => by
    dsimp only [Rz]; unfold RzR; split_ifs <;> simp
  set LHS_R := ∑ p ∈ Finset.Icc 1 N, Λ p * RzR z p * Flog p
  set T1_R := ∑ d ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N,
      ((μ d : ℤ) : ℝ) * RzR z d * RzR z g * Real.log (g : ℝ) * Flog (d * g)
  set T2_R := ∑ d ∈ Finset.Icc 1 U₁, ∑ ℓ ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N,
      ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) * RzR z g * Flog (d * ℓ * g)
  set T3_C := ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
      ν d * cV r * Rz r * F (d * r)
  have hLHS_sub_T12 : |LHS_R - (T1_R - T2_R)| = L * ‖T3_C‖ := by
    have hmul := congrArg (fun x : ℂ => ((L : ℝ) : ℂ) * x) hvaugh
    have hLHS_eq : ((L : ℝ) : ℂ) * (∑ p ∈ Finset.Icc 1 N, ((Λ p : ℝ) : ℂ) * Rz p * F p) = (LHS_R : ℂ) := by
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [show ((L : ℝ) : ℂ) * (((Λ p : ℝ) : ℂ) * Rz p * F p) =
          ((Λ p : ℝ) : ℂ) * Rz p * (((L : ℝ) : ℂ) * F p) by ring, hLF p, hRz_cast p]
      push_cast; ring
    have hT1_eq : ((L : ℝ) : ℂ) * (∑ d ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N,
        ν d * Rz g * ((Real.log (g : ℝ)) : ℂ) * F (d * g)) = (T1_R : ℂ) := by
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp only [ν]
      rw [show ((L : ℝ) : ℂ) * (((μ d : ℤ) : ℂ) * Rz d * Rz g * ((Real.log (g : ℝ)) : ℂ) * F (d * g)) =
          ((μ d : ℤ) : ℂ) * Rz d * Rz g * ((Real.log (g : ℝ)) : ℂ) * (((L : ℝ) : ℂ) * F (d * g)) by ring,
        hLF (d * g), hRz_cast d, hRz_cast g]
      push_cast; ring
    have hT2_eq : ((L : ℝ) : ℂ) * (∑ d ∈ Finset.Icc 1 U₁, ∑ ℓ ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N,
        ((μ d : ℤ) : ℂ) * ((Λ ℓ : ℝ) : ℂ) * Rz (d * ℓ) * Rz g * F (d * ℓ * g)) = (T2_R : ℂ) := by
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [show ((L : ℝ) : ℂ) * (((μ d : ℤ) : ℂ) * ((Λ ℓ : ℝ) : ℂ) * Rz (d * ℓ) * Rz g * F (d * ℓ * g)) =
          ((μ d : ℤ) : ℂ) * ((Λ ℓ : ℝ) : ℂ) * Rz (d * ℓ) * Rz g * (((L : ℝ) : ℂ) * F (d * ℓ * g)) by ring,
        hLF (d * ℓ * g), hRz_cast (d * ℓ), hRz_cast g]
      push_cast; ring
    rw [mul_add, mul_sub, hLHS_eq, hT1_eq, hT2_eq] at hmul
    have hveq : ((LHS_R - (T1_R - T2_R) : ℝ) : ℂ) = ((L : ℝ) : ℂ) * T3_C := by
      rw [Complex.ofReal_sub, Complex.ofReal_sub]; linear_combination hmul
    have h := congrArg norm hveq
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hLpos] at h
    exact h
  -- Step 1: Type II bound L * ‖T3_C‖ via dyadic boxes + prop103_ii_weighted_intervals
  have hT3_bound : L * ‖T3_C‖ ≤
      12 * (γ₀ + 3) * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 +
        (N : ℝ) * L ^ (-A) := by
    set T3_cop := ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
        if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0
    set T3_nc := ∑ d ∈ Finset.Icc (U₁ + 1) N, ∑ r ∈ Finset.Icc (U₁ + 1) N,
        if ¬ (Nat.Coprime d N ∧ Nat.Coprime r N) then ν d * cV r * Rz r * F (d * r) else 0
    have hsplit_T3 : T3_C = T3_cop + T3_nc := by
      dsimp only [T3_C, T3_cop, T3_nc]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by by_cases hc : Nat.Coprime d N ∧ Nat.Coprime r N <;> simp [hc]
    have hnc_le : L * ‖T3_nc‖ ≤ (N : ℝ) * L ^ (-A) := by
      have hnc0 := noncoprime_typeII_weighted_bound (N := N) (k := k) (U₁ := U₁) (lam := lam)
        (z := z) (u := u) (v := v) (ε := ε) (by omega) (by omega) huv_nat hε hV_pos (fun a ha => (ha_props a ha).2.2.1)
      have h1 : L * ‖T3_nc‖ ≤ (30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * (4 * Real.sqrt (N : ℝ) * L ^ 3) := by
        calc L * ‖T3_nc‖ ≤ L * (V⁻¹ * (Fam.card : ℝ) * (4 * Real.sqrt (N : ℝ) * L ^ 2)) :=
              mul_le_mul_of_nonneg_left hnc0 hLpos.le
          _ ≤ L * ((30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * (4 * Real.sqrt (N : ℝ) * L ^ 2)) := by gcongr
          _ = (30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * (4 * Real.sqrt (N : ℝ) * L ^ 3) := by ring
      have hsq : Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 10) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast show 1 ≤ N by omega) (by norm_num)
      have hL34 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
      have h2k : (30 : ℝ) ^ k * 4 ≤ ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) := by
        have hp : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have hC1 : (1 : ℝ) ≤ C_θ + 1 := by linarith [hC_θ]
        calc (30 : ℝ) ^ k * 4
            = ((30 : ℝ) ^ k * 1 * 4) * 1 := by ring
          _ ≤ ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) := by gcongr; norm_num
      calc L * ‖T3_nc‖ ≤ (30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * (4 * Real.sqrt (N : ℝ) * L ^ 3) := h1
        _ ≤ ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) * Real.exp (3 * L ^ θ₂) *
            (N : ℝ) ^ ((9 : ℝ) / 10) * L ^ 4 := by
          have : (30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * (4 * Real.sqrt (N : ℝ) * L ^ 3) =
              ((30 : ℝ) ^ k * 4) * Real.exp (3 * L ^ θ₂) * Real.sqrt (N : ℝ) * L ^ 3 := by ring
          rw [this]; gcongr
        _ ≤ (N : ℝ) * L ^ (-A) := herr_abs
    -- Dyadic decomposition of T3_cop using active_dyadic_boxes_card_le at u_min = ⌈L^(-γ₀)*N⌉
    let u_min : ℕ := Nat.ceil (L ^ (-γ₀) * (N : ℝ))
    have hu_min_lo : L ^ (-γ₀) * (N : ℝ) ≤ (u_min : ℝ) := Nat.le_ceil _
    let J := Nat.log 2 N + 1
    let g_box : ℕ → ℕ → ℂ := fun d r =>
      if Nat.Coprime d N ∧ Nat.Coprime r N then ν d * cV r * Rz r * F (d * r) else 0
    have hF_zero_hi : ∀ d r, N < d * r → F (d * r) = 0 := fun d r hdr => by
      unfold F GextWInt; rw [ite_eq_right (by omega)]
    have hT3_dyad : T3_cop = ∑ i ∈ Finset.range J, ∑ j ∈ Finset.range J,
        ∑ d ∈ Finset.Ioc (U₁ * 2 ^ i) (2 * (U₁ * 2 ^ i)),
        ∑ r ∈ Finset.Ioc (U₁ * 2 ^ j) (2 * (U₁ * 2 ^ j)), g_box d r := by
      dsimp only [T3_cop, g_box]
      rw [dyadic_partition_sum (by omega : 1 ≤ U₁) (fun d => ∑ r ∈ Finset.Icc (U₁ + 1) N, g_box d r) (fun d hd => by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
        have hdr : N < d * r := lt_of_lt_of_le hd (Nat.le_mul_of_pos_right d hr1)
        simp only [g_box, hF_zero_hi d r hdr, mul_zero, ite_self])]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hinner : ∀ d ∈ Finset.Ioc (U₁ * 2 ^ i) (2 * (U₁ * 2 ^ i)),
          (∑ r ∈ Finset.Icc (U₁ + 1) N, g_box d r) =
          ∑ j ∈ Finset.range J, ∑ r ∈ Finset.Ioc (U₁ * 2 ^ j) (2 * (U₁ * 2 ^ j)), g_box d r := fun d hd => by
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        exact dyadic_partition_sum (by omega : 1 ≤ U₁) (g_box d) (fun r hr => by
          have hdr : N < d * r := lt_of_lt_of_le hr (Nat.le_mul_of_pos_left r hd1)
          simp only [g_box, hF_zero_hi d r hdr, mul_zero, ite_self])
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    let Act := (Finset.range J ×ˢ Finset.range J).filter (fun ij =>
      u_min ≤ 4 * (U₁ * 2 ^ ij.1) * (U₁ * 2 ^ ij.2) ∧ (U₁ * 2 ^ ij.1) * (U₁ * 2 ^ ij.2) < N)
    have hAct_card : (Act.card : ℝ) ≤ 4 * (γ₀ + 3) * L * Real.log L :=
      active_dyadic_boxes_card_le (by omega) (by omega) hγ₀ hL_ge_e2 hu_min_lo
    have hcop_eq_Act : T3_cop = ∑ ij ∈ Act,
        ∑ d ∈ Finset.Ioc (U₁ * 2 ^ ij.1) (2 * (U₁ * 2 ^ ij.1)),
        ∑ r ∈ Finset.Ioc (U₁ * 2 ^ ij.2) (2 * (U₁ * 2 ^ ij.2)), g_box d r := by
      rw [hT3_dyad, ← Finset.sum_product']
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ij hij hnot => ?_
      have hfail : ¬ (u_min ≤ 4 * (U₁ * 2 ^ ij.1) * (U₁ * 2 ^ ij.2) ∧ (U₁ * 2 ^ ij.1) * (U₁ * 2 ^ ij.2) < N) :=
        fun h => hnot (Finset.mem_filter.mpr ⟨hij, h⟩)
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
      have hdI := Finset.mem_Ioc.mp hd; have hrI := Finset.mem_Ioc.mp hr
      have hF0 : F (d * r) = 0 := by
        rcases not_and_or.mp hfail with hlo | hhi
        · push Not at hlo
          have hdr_lt : d * r < u_min := by
            have h1 : d * r ≤ (2 * (U₁ * 2 ^ ij.1)) * (2 * (U₁ * 2 ^ ij.2)) := Nat.mul_le_mul hdI.2 hrI.2
            linarith
          by_contra hne
          unfold F GextWInt at hne
          by_cases hpos : 0 < (N : ℤ) - ((d * r : ℕ) : ℤ)
          · rw [ite_eq_left hpos] at hne
            have hsum_ne : ∑ a ∈ (Finset.Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ ((N : ℤ) - ((d * r : ℕ) : ℤ)).toNat),
                (if u a ≤ d * r ∧ d * r ≤ v a then (ε a : ℂ) * cLog N (((N : ℤ) - ((d * r : ℕ) : ℤ)).toNat / a) else 0) ≠ 0 := by
              intro h0; exact hne (by rw [h0, mul_zero])
            obtain ⟨a, ha_mem, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
            have haFam : a ∈ Fam := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha_mem).1, (Finset.mem_filter.mp ha_mem).2.1⟩
            have hr' : u a ≤ d * r ∧ d * r ≤ v a := by by_contra h'; exact ha_ne (ite_eq_right h')
            have hu_ge : u_min ≤ u a := Nat.ceil_le.mpr (huv a haFam).1
            omega
          · exact hne (ite_eq_right hpos)
        · push Not at hhi
          have hdr_gt : N < d * r := lt_of_le_of_lt hhi (Nat.mul_lt_mul'' hdI.1 hrI.1)
          exact hF_zero_hi d r hdr_gt
      simp only [g_box, hF0, mul_zero, ite_self]
    have hvarsig_bd : varsigma N (cLog N) + L ^ (-1 : ℝ) ≤ 3 * L ^ (-(1 : ℝ) / 2) := by
      have h1 := hvarsig N hN3 (cLog N) (cLog_norm_le_one (by omega)) (cLog_eq_zero_of_not_prime N)
      have h2 : L ^ (-1 : ℝ) ≤ L ^ (-(1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      linarith
    have hbox_bd : ∀ ij ∈ Act,
        ‖∑ d ∈ Finset.Ioc (U₁ * 2 ^ ij.1) (2 * (U₁ * 2 ^ ij.1)),
         ∑ r ∈ Finset.Ioc (U₁ * 2 ^ ij.2) (2 * (U₁ * 2 ^ ij.2)), g_box d r‖ ≤
        3 * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (1 / 2 - C - E / 2) * Real.log L := by
      intro ij hij
      have hact := (Finset.mem_filter.mp hij).2
      set M₁ := U₁ * 2 ^ ij.1
      set M₂ := U₁ * 2 ^ ij.2
      have hM₁_ge : (N : ℝ) ^ ((1 : ℝ) / 11) ≤ (M₁ : ℝ) :=
        hU11.trans (by exact_mod_cast Nat.le_mul_of_pos_right U₁ (pow_pos (by norm_num) _))
      have hM₂_ge : (N : ℝ) ^ ((1 : ℝ) / 11) ≤ (M₂ : ℝ) :=
        hU11.trans (by exact_mod_cast Nat.le_mul_of_pos_right U₁ (pow_pos (by norm_num) _))
      have hM₁M₂_lo : (N : ℝ) * L ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by
        have h1 : L ^ (-γ₀) * (N : ℝ) ≤ 4 * ((M₁ : ℝ) * (M₂ : ℝ)) :=
          hu_min_lo.trans (by exact_mod_cast (by linarith : u_min ≤ 4 * (M₁ * M₂)))
        have h4L : (4 : ℝ) ≤ L := by
          have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have he2 : (4 : ℝ) ≤ Real.exp 2 := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
          linarith [hL_ge_e2]
        have hpow : L ^ (-γ₀ - 1) = L ^ (-γ₀) / L := by
          rw [sub_eq_add_neg, Real.rpow_add hLpos, Real.rpow_neg_one, div_eq_mul_inv]
        calc (N : ℝ) * L ^ (-γ₀ - 1)
            = (L ^ (-γ₀) * (N : ℝ)) / L := by rw [hpow]; ring
          _ ≤ (L ^ (-γ₀) * (N : ℝ)) / 4 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) h4L
          _ ≤ (M₁ : ℝ) * (M₂ : ℝ) := by linarith
      have hM₁M₂_hi : (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hact.2.le
      have h2M₂_le_N : 2 * M₂ ≤ N := by
        have hM₁_ge2 : 2 ≤ M₁ := le_trans hU2 (Nat.le_mul_of_pos_right U₁ (pow_pos (by norm_num) _))
        have : 2 * M₂ ≤ M₁ * M₂ := Nat.mul_le_mul_right M₂ hM₁_ge2
        omega
      have hrng : Ranges103 N (1 / 11 : ℝ) γ₀ M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂) :=
        ⟨hM₁_ge, hM₂_ge, hM₁M₂_lo, hM₁M₂_hi, le_rfl, by omega, le_rfl, le_rfl, by omega, le_rfl⟩
      let β : ℕ → ℂ := fun n =>
        if M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ) then
          ((L ^ (C - 1) : ℝ) : ℂ) * cV n
        else 0
      have hβ_supp : ∀ n, β n ≠ 0 → M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ) := by
        intro n hn; by_contra h; exact hn (ite_eq_right h)
      have hβ_norm : ∀ n, ‖β n‖ ≤ L ^ C := by
        intro n; dsimp only [β]
        split_ifs with h
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLpos _)]
          have hn1 : 1 ≤ n := by omega
          have hnN : n ≤ N := h.2.1.trans h2M₂_le_N
          have hcVn : ‖cV n‖ ≤ L := by
            dsimp only [cV]
            calc ‖∑ ℓ ∈ n.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)), ((Λ ℓ : ℝ) : ℂ)‖
                ≤ ∑ ℓ ∈ n.divisors.filter (fun ℓ : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10) < (ℓ : ℝ)), ‖((Λ ℓ : ℝ) : ℂ)‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ ℓ ∈ n.divisors, Λ ℓ := by
                  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun _ _ _ => norm_nonneg _)).trans_eq ?_
                  refine Finset.sum_congr rfl fun ℓ _ => ?_
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              _ = Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_sum
              _ ≤ L := Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnN)
          calc L ^ (C - 1) * ‖cV n‖ ≤ L ^ (C - 1) * L := mul_le_mul_of_nonneg_left hcVn (by positivity)
            _ = L ^ C := by
                conv_lhs => arg 2; rw [← Real.rpow_one L]
                rw [← Real.rpow_add hLpos]; congr 1; ring
        · rw [norm_zero]; positivity
      have h103_box := h103 N hN1 hEven lam hF M₁ M₂ hrng β hβ_supp hβ_norm u v ε huv hε
        (cLog N) (cLog_norm_le_one (by omega))
      dsimp only at h103_box
      have hscale :
          (∑ d ∈ Finset.Ioc M₁ (2 * M₁), ∑ r ∈ Finset.Ioc M₂ (2 * M₂), g_box d r) =
          ((L ^ (1 - C) : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
            (if M₁ < m ∧ m ≤ 2 * M₁ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ) then
              ((μ m : ℤ) : ℂ) else 0) * β n *
              GextWInt N k lam u v ε (cLog N) ((N : ℤ) - (m : ℤ) * (n : ℤ)) (m * n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hdI := Finset.mem_Ioc.mp hd; have hrI := Finset.mem_Ioc.mp hr
        have hLcancel : ((L ^ (1 - C) : ℝ) : ℂ) * ((L ^ (C - 1) : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.rpow_add hLpos, show (1 - C) + (C - 1) = 0 by ring,
            Real.rpow_zero, Complex.ofReal_one]
        dsimp only [g_box, ν, Rz, F, β]
        by_cases hcd : Nat.Coprime d N
        · by_cases hcr : Nat.Coprime r N
          · by_cases hzd : ∀ p ∈ d.primeFactors, z < (p : ℝ)
            · by_cases hzr : ∀ p ∈ r.primeFactors, z < (p : ℝ)
              · simp only [ite_eq_left (And.intro hcd hcr), ite_eq_left hzd, ite_eq_left hzr,
                  ite_eq_left (show M₁ < d ∧ d ≤ 2 * M₁ ∧ Nat.Coprime d N ∧ ∀ p ∈ d.primeFactors, z < (p : ℝ)
                    from ⟨hdI.1, hdI.2, hcd, hzd⟩),
                  ite_eq_left (show M₂ < r ∧ r ≤ 2 * M₂ ∧ Nat.Coprime r N ∧ ∀ p ∈ r.primeFactors, z < (p : ℝ)
                    from ⟨hrI.1, hrI.2, hcr, hzr⟩),
                  mul_one, Nat.cast_mul]
                linear_combination (-(((μ d : ℤ) : ℂ) * cV r *
                  GextWInt N k lam u v ε (cLog N) ((N : ℤ) - (d : ℤ) * (r : ℤ)) (d * r))) * hLcancel
              · simp only [ite_eq_left (And.intro hcd hcr), ite_eq_left hzd, ite_eq_right hzr,
                  ite_eq_right (show ¬ (M₂ < r ∧ r ≤ 2 * M₂ ∧ Nat.Coprime r N ∧
                    ∀ p ∈ r.primeFactors, z < (p : ℝ)) from fun h => hzr h.2.2.2),
                  mul_zero, zero_mul]
            · simp only [ite_eq_left (And.intro hcd hcr), ite_eq_right hzd,
                ite_eq_right (show ¬ (M₁ < d ∧ d ≤ 2 * M₁ ∧ Nat.Coprime d N ∧
                  ∀ p ∈ d.primeFactors, z < (p : ℝ)) from fun h => hzd h.2.2.2),
                mul_zero, zero_mul]
          · simp only [ite_eq_right (fun h : Nat.Coprime d N ∧ Nat.Coprime r N => hcr h.2),
              ite_eq_right (show ¬ (M₂ < r ∧ r ≤ 2 * M₂ ∧ Nat.Coprime r N ∧
                ∀ p ∈ r.primeFactors, z < (p : ℝ)) from fun h => hcr h.2.2.1),
              mul_zero, zero_mul]
        · simp only [ite_eq_right (fun h : Nat.Coprime d N ∧ Nat.Coprime r N => hcd h.1),
            ite_eq_right (show ¬ (M₁ < d ∧ d ≤ 2 * M₁ ∧ Nat.Coprime d N ∧
              ∀ p ∈ d.primeFactors, z < (p : ℝ)) from fun h => hcd h.2.2.1),
            mul_zero, zero_mul]
      rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _)]
      have hpow : L ^ (1 - C) * L ^ (-E / 2) * L ^ (-(1 : ℝ) / 2) = L ^ (1 / 2 - C - E / 2) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      calc L ^ (1 - C) * ‖_‖
          ≤ L ^ (1 - C) * (K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (-E / 2) *
              (varsigma N (cLog N) + L ^ (-1 : ℝ)) * Real.log L) :=
            mul_le_mul_of_nonneg_left h103_box (Real.rpow_nonneg hLpos.le _)
        _ ≤ L ^ (1 - C) * (K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (-E / 2) *
              (3 * L ^ (-(1 : ℝ) / 2)) * Real.log L) := by gcongr
        _ = 3 * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) *
              (L ^ (1 - C) * L ^ (-E / 2) * L ^ (-(1 : ℝ) / 2)) * Real.log L := by ring
        _ = 3 * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (1 / 2 - C - E / 2) * Real.log L := by rw [hpow]
    have hcop_le : L * ‖T3_cop‖ ≤
        12 * (γ₀ + 3) * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 := by
      rw [hcop_eq_Act]
      have hsum_bd := (norm_sum_le _ _).trans (Finset.sum_le_sum hbox_bd)
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_bd
      have hLpow : L * L * L ^ (1 / 2 - C - E / 2) = L ^ (5 / 2 - C - E / 2) := by
        nth_rw 1 [← Real.rpow_one L]; nth_rw 2 [← Real.rpow_one L]
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      calc L * ‖_‖ ≤ L * ((Act.card : ℝ) * (3 * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) *
              L ^ (1 / 2 - C - E / 2) * Real.log L)) := mul_le_mul_of_nonneg_left hsum_bd hLpos.le
        _ ≤ L * ((4 * (γ₀ + 3) * L * Real.log L) * (3 * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) *
              L ^ (1 / 2 - C - E / 2) * Real.log L)) := by gcongr
        _ = 12 * (γ₀ + 3) * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) *
              (L * L * L ^ (1 / 2 - C - E / 2)) * (Real.log L) ^ 2 := by ring
        _ = 12 * (γ₀ + 3) * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) *
              L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 := by rw [hLpow]
    rw [hsplit_T3]
    calc L * ‖T3_cop + T3_nc‖ ≤ L * (‖T3_cop‖ + ‖T3_nc‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hLpos.le
      _ = L * ‖T3_cop‖ + L * ‖T3_nc‖ := by ring
      _ ≤ _ := add_le_add hcop_le hnc_le
  -- Step 2: Type I bound using Prop83Single + theta_interval_grh per a ∈ Fam!
  set M_main := V⁻¹ * ∑ a ∈ Fam, ε a * (KcThm16.Sa N a * ((v a - u a : ℕ) : ℝ) / (a : ℝ))
  have hTypeI_bd : |(T1_R - T2_R) - M_main| ≤ 2 * (N : ℝ) * L ^ (-A) := by
    have hT1_eq : T1_R = V⁻¹ * ∑ a ∈ Fam, ε a * T1a N a (u a) (v a) U₁ z := by
      dsimp only [T1_R, Flog, T1a]
      calc ∑ d ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N,
              ((μ d : ℤ) : ℝ) * RzR z d * RzR z g * Real.log (g : ℝ) *
                (V⁻¹ * ∑ a ∈ Fam, ε a * Fa N a (u a) (v a) (d * g))
          = V⁻¹ * ∑ d ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N, ∑ a ∈ Fam,
              ε a * (((μ d : ℤ) : ℝ) * RzR z d * RzR z g * Real.log (g : ℝ) * Fa N a (u a) (v a) (d * g)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ = V⁻¹ * ∑ a ∈ Fam, ε a * ∑ d ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N,
              ((μ d : ℤ) : ℝ) * RzR z d * RzR z g * Real.log (g : ℝ) * Fa N a (u a) (v a) (d * g) := by
            congr 1
            trans ∑ d ∈ Finset.Icc 1 U₁, ∑ a ∈ Fam, ∑ g ∈ Finset.Icc 1 N,
                ε a * (((μ d : ℤ) : ℝ) * RzR z d * RzR z g * Real.log (g : ℝ) * Fa N a (u a) (v a) (d * g))
            · refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => by simp_rw [← Finset.mul_sum]
    have hT2_eq : T2_R = V⁻¹ * ∑ a ∈ Fam, ε a * T2a N a (u a) (v a) U₁ z := by
      dsimp only [T2_R, Flog, T2a]
      calc ∑ d ∈ Finset.Icc 1 U₁, ∑ ℓ ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N,
              ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) * RzR z g *
                (V⁻¹ * ∑ a ∈ Fam, ε a * Fa N a (u a) (v a) (d * ℓ * g))
          = V⁻¹ * ∑ d ∈ Finset.Icc 1 U₁, ∑ ℓ ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N, ∑ a ∈ Fam,
              ε a * (((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) * RzR z g * Fa N a (u a) (v a) (d * ℓ * g)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ = V⁻¹ * ∑ a ∈ Fam, ε a * ∑ d ∈ Finset.Icc 1 U₁, ∑ ℓ ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N,
              ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) * RzR z g * Fa N a (u a) (v a) (d * ℓ * g) := by
            congr 1
            have hswap3 : ∀ f : ℕ → ℕ → ℕ → ℕ → ℝ,
                (∑ d ∈ Finset.Icc 1 U₁, ∑ ℓ ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N, ∑ a ∈ Fam, f d ℓ g a) =
                ∑ a ∈ Fam, ∑ d ∈ Finset.Icc 1 U₁, ∑ ℓ ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N, f d ℓ g a := by
              intro f
              trans ∑ d ∈ Finset.Icc 1 U₁, ∑ a ∈ Fam, ∑ ℓ ∈ Finset.Icc 1 U₁, ∑ g ∈ Finset.Icc 1 N, f d ℓ g a
              · refine Finset.sum_congr rfl fun d _ => ?_
                trans ∑ ℓ ∈ Finset.Icc 1 U₁, ∑ a ∈ Fam, ∑ g ∈ Finset.Icc 1 N, f d ℓ g a
                · refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_comm
                · exact Finset.sum_comm
              · exact Finset.sum_comm
            rw [hswap3]
            refine Finset.sum_congr rfl fun a _ => by simp_rw [← Finset.mul_sum]
    have hdiff_eq : (T1_R - T2_R) - M_main =
        V⁻¹ * ∑ a ∈ Fam, ε a *
          ((T1a N a (u a) (v a) U₁ z - T2a N a (u a) (v a) U₁ z) -
            KcThm16.Sa N a * ((v a - u a : ℕ) : ℝ) / (a : ℝ)) := by
      rw [hT1_eq, hT2_eq]; dsimp only [M_main]
      rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hV_pos.le)]
    have hper_a : ∀ a ∈ Fam,
        |ε a * ((T1a N a (u a) (v a) U₁ z - T2a N a (u a) (v a) U₁ z) -
          KcThm16.Sa N a * ((v a - u a : ℕ) : ℝ) / (a : ℝ))| ≤
        ((N : ℝ) / (a : ℝ)) * L ^ (-(A + 1)) +
          ((N : ℝ) ^ ((9 : ℝ) / 10) + 4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4) *
            (4 * C_θ * Real.sqrt (N : ℝ) * L ^ 2 + 6 * L)) := by
      intro a ha
      rw [abs_mul]
      have h1 : |ε a| ≤ 1 := hε a
      refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans ?_
      rw [one_mul]
      obtain ⟨ha1, hale, hcop, hple, hcard⟩ := ha_props a ha
      obtain ⟨hu_lo, huv_a, hv_hi⟩ := huv a ha
      obtain ⟨hua1, hvaN⟩ := huv_nat a ha
      have h83 := hP83 N hN2 hEven a (u a) (v a) ha1 hale hcop hple hu_lo huv_a hv_hi
      have hth := hθ N a (u a) (v a) (by omega) ha1 hua1 huv_a hvaN
      dsimp only at h83 hth
      have hSa_nn : 0 ≤ KcThm16.Sa N a := by
        unfold KcThm16.Sa
        refine mul_nonneg (by linarith [Sval_ge_half N]) (Finset.prod_nonneg fun p hp => ?_)
        have hp2 : 2 < p := by
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hnd : ¬ (p ∣ N) := fun hd => by
            have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd
            rw [hcop] at this; exact hpr.not_dvd_one this
          have h2N : 2 ∣ N := even_iff_two_dvd.mp hEven
          have hne2 : p ≠ 2 := fun h => hnd (h ▸ h2N)
          have := hpr.two_le; omega
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        exact div_nonneg (by linarith) (by linarith)
      have hSa_le := Sa_le_bound (by omega : 1 ≤ N) hEven hcop hcard
      have hsqrt_le : Real.sqrt ((N : ℝ) / (a : ℝ)) ≤ Real.sqrt (N : ℝ) :=
        Real.sqrt_le_sqrt (div_le_self hNpos.le (by exact_mod_cast ha1))
      have hlog2N_sq : Real.log (2 * (N : ℝ)) ^ 2 ≤ 4 * L ^ 2 := by
        have h2leN : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
        have hlog2N : Real.log (2 * (N : ℝ)) ≤ 2 * L := by
          rw [Real.log_mul (by norm_num) hNpos.ne']
          have hlog2_le : Real.log 2 ≤ L := Real.log_le_log (by norm_num) h2leN
          linarith
        have hnn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
        calc Real.log (2 * (N : ℝ)) ^ 2 ≤ (2 * L) ^ 2 := by gcongr
          _ = 4 * L ^ 2 := by ring
      have hth' : |∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u a ≤ N - a * q ∧ N - a * q ≤ v a)).filter Nat.Prime,
              Real.log (q : ℝ) - ((v a - u a : ℕ) : ℝ) / (a : ℝ)| ≤
            4 * C_θ * Real.sqrt (N : ℝ) * L ^ 2 + 6 * L := by
        calc _ ≤ C_θ * Real.sqrt ((N : ℝ) / (a : ℝ)) * Real.log (2 * (N : ℝ)) ^ 2 + 6 * Real.log (N : ℝ) := hth
          _ ≤ C_θ * Real.sqrt (N : ℝ) * (4 * L ^ 2) + 6 * L := by gcongr
          _ = 4 * C_θ * Real.sqrt (N : ℝ) * L ^ 2 + 6 * L := by ring
      have htri := abs_sub_le (T1a N a (u a) (v a) U₁ z - T2a N a (u a) (v a) U₁ z)
        (KcThm16.Sa N a * ∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u a ≤ N - a * q ∧ N - a * q ≤ v a)).filter Nat.Prime, Real.log (q : ℝ))
        (KcThm16.Sa N a * ((v a - u a : ℕ) : ℝ) / (a : ℝ))
      have hterm2 : |KcThm16.Sa N a * (∑ q ∈ ((Finset.Icc 1 N).filter (fun q => a * q < N ∧ u a ≤ N - a * q ∧ N - a * q ≤ v a)).filter Nat.Prime, Real.log (q : ℝ)) -
          KcThm16.Sa N a * ((v a - u a : ℕ) : ℝ) / (a : ℝ)| ≤
          4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4) * (4 * C_θ * Real.sqrt (N : ℝ) * L ^ 2 + 6 * L) := by
        rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg hSa_nn]
        exact mul_le_mul hSa_le hth' (abs_nonneg _) (by positivity)
      linarith
    have hsum1 : V⁻¹ * ∑ a ∈ Fam, ((N : ℝ) / (a : ℝ)) * L ^ (-(A + 1)) ≤ (N : ℝ) * L ^ (-A) := by
      have heq : V⁻¹ * ∑ a ∈ Fam, ((N : ℝ) / (a : ℝ)) * L ^ (-(A + 1)) =
          (V⁻¹ * ∑ a ∈ Fam, (1 : ℝ) / (a : ℝ)) * ((N : ℝ) * L ^ (-(A + 1))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [heq]
      have hV1 : V⁻¹ * ∑ a ∈ Fam, (1 : ℝ) / (a : ℝ) ≤ 1 := by
        rw [← div_eq_inv_mul, div_le_one hV_pos]; exact hsum_inv
      have hLA1 : L ^ (-(A + 1)) ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      calc _ ≤ 1 * ((N : ℝ) * L ^ (-A)) := mul_le_mul hV1 (mul_le_mul_of_nonneg_left hLA1 hNpos.le) (by positivity) zero_le_one
        _ = (N : ℝ) * L ^ (-A) := one_mul _
    have hsum2 : V⁻¹ * ∑ _a ∈ Fam,
        ((N : ℝ) ^ ((9 : ℝ) / 10) + 4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4) *
          (4 * C_θ * Real.sqrt (N : ℝ) * L ^ 2 + 6 * L)) ≤ (N : ℝ) * L ^ (-A) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hpart : (N : ℝ) ^ ((9 : ℝ) / 10) + 4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4) *
            (4 * C_θ * Real.sqrt (N : ℝ) * L ^ 2 + 6 * L) ≤
          (2 : ℝ) ^ k * 256 * (C_θ + 1) * (N : ℝ) ^ ((9 : ℝ) / 10) * L ^ 4 := by
        have hN34 : (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 10) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast show 1 ≤ N by omega) (by norm_num)
        have hN14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((9 : ℝ) / 10) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast show 1 ≤ N by omega) (by norm_num)
        have hL14 : L ≤ L ^ 4 := by
          nth_rw 1 [← pow_one L]; exact pow_le_pow_right₀ hL1 (by norm_num)
        have hL24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
        have hL04 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ hL1
        have h2k1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have t1 : (N : ℝ) ^ ((9 : ℝ) / 10) ≤ (2 : ℝ) ^ k * (N : ℝ) ^ ((9 : ℝ) / 10) * L ^ 4 := by
          calc (N : ℝ) ^ ((9 : ℝ) / 10)
              = 1 * (N : ℝ) ^ ((9 : ℝ) / 10) * 1 := by ring
            _ ≤ (2 : ℝ) ^ k * (N : ℝ) ^ ((9 : ℝ) / 10) * L ^ 4 := by gcongr
        have t2 : 4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4) * (4 * C_θ * Real.sqrt (N : ℝ) * L ^ 2) ≤
            16 * (2 : ℝ) ^ k * C_θ * (N : ℝ) ^ ((9 : ℝ) / 10) * L ^ 4 := by
          calc _ = 16 * (2 : ℝ) ^ k * C_θ * ((N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (N : ℝ)) * L ^ 2 := by ring
            _ ≤ 16 * (2 : ℝ) ^ k * C_θ * (N : ℝ) ^ ((9 : ℝ) / 10) * L ^ 4 := by gcongr
        have t3 : 4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4) * (6 * L) ≤
            24 * (2 : ℝ) ^ k * (N : ℝ) ^ ((9 : ℝ) / 10) * L ^ 4 := by
          calc _ = 24 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4) * L := by ring
            _ ≤ 24 * (2 : ℝ) ^ k * (N : ℝ) ^ ((9 : ℝ) / 10) * L ^ 4 := by gcongr
        have hcoef : (1 + 16 * C_θ + 24 : ℝ) ≤ 256 * (C_θ + 1) := by linarith [hC_θ]
        calc (N : ℝ) ^ ((9 : ℝ) / 10) + 4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4) *
              (4 * C_θ * Real.sqrt (N : ℝ) * L ^ 2 + 6 * L)
            = (N : ℝ) ^ ((9 : ℝ) / 10) +
                4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4) * (4 * C_θ * Real.sqrt (N : ℝ) * L ^ 2) +
                4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4) * (6 * L) := by ring
          _ ≤ (2 : ℝ) ^ k * (N : ℝ) ^ ((9 : ℝ) / 10) * L ^ 4 +
                16 * (2 : ℝ) ^ k * C_θ * (N : ℝ) ^ ((9 : ℝ) / 10) * L ^ 4 +
                24 * (2 : ℝ) ^ k * (N : ℝ) ^ ((9 : ℝ) / 10) * L ^ 4 := by linarith [t1, t2, t3]
          _ = (1 + 16 * C_θ + 24) * ((2 : ℝ) ^ k * (N : ℝ) ^ ((9 : ℝ) / 10) * L ^ 4) := by ring
          _ ≤ (256 * (C_θ + 1)) * ((2 : ℝ) ^ k * (N : ℝ) ^ ((9 : ℝ) / 10) * L ^ 4) := by gcongr
          _ = (2 : ℝ) ^ k * 256 * (C_θ + 1) * (N : ℝ) ^ ((9 : ℝ) / 10) * L ^ 4 := by ring
      calc V⁻¹ * ((Fam.card : ℝ) * _)
          ≤ (30 : ℝ) ^ k * (Real.exp (3 * L ^ θ₂) *
              ((2 : ℝ) ^ k * 256 * (C_θ + 1) * (N : ℝ) ^ ((9 : ℝ) / 10) * L ^ 4)) := by gcongr
        _ = ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) * Real.exp (3 * L ^ θ₂) *
              (N : ℝ) ^ ((9 : ℝ) / 10) * L ^ 4 := by ring
        _ ≤ (N : ℝ) * L ^ (-A) := herr_abs
    calc V⁻¹ * |∑ a ∈ Fam, _|
        ≤ V⁻¹ * ∑ a ∈ Fam, |ε a * _| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hV_pos.le)
      _ ≤ V⁻¹ * ∑ a ∈ Fam, (((N : ℝ) / (a : ℝ)) * L ^ (-(A + 1)) +
            ((N : ℝ) ^ ((9 : ℝ) / 10) + 4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4) *
              (4 * C_θ * Real.sqrt (N : ℝ) * L ^ 2 + 6 * L))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_a) (inv_nonneg.mpr hV_pos.le)
      _ = V⁻¹ * ∑ a ∈ Fam, ((N : ℝ) / (a : ℝ)) * L ^ (-(A + 1)) +
          V⁻¹ * ∑ _a ∈ Fam, ((N : ℝ) ^ ((9 : ℝ) / 10) + 4 * (2 : ℝ) ^ k * (N : ℝ) ^ ((1 : ℝ) / 4) *
            (4 * C_θ * Real.sqrt (N : ℝ) * L ^ 2 + 6 * L)) := by rw [Finset.sum_add_distrib, mul_add]
      _ ≤ 2 * (N : ℝ) * L ^ (-A) := by linarith
  -- Step 3: Prime-power difference |LHS_R - S_prime| ≤ N * L ^ (-A)
  set S_prime := V⁻¹ * ∑ a ∈ Fam, ε a *
    ∑ p ∈ (Finset.Icc (u a) (v a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
      Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
  have hLHS_sub_Sprime : |LHS_R - S_prime| ≤ (N : ℝ) * L ^ (-A) := by
    have hS_prime_eq : S_prime = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) * Flog p := by
      dsimp only [S_prime, Flog]
      trans V⁻¹ * ∑ a ∈ Fam, ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          Real.log (p : ℝ) * (ε a * Fa N a (u a) (v a) p)
      · congr 1
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mul_sum]
        have hsub : (Finset.Icc (u a) (v a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime) ⊆
            (Finset.Icc 1 N).filter Nat.Prime := fun p hp => by
          obtain ⟨hpI, hpr, _, _⟩ := Finset.mem_filter.mp hp
          obtain ⟨hua1, hvaN⟩ := huv_nat a ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hua1.trans (Finset.mem_Icc.mp hpI).1,
            (Finset.mem_Icc.mp hpI).2.trans hvaN.le⟩, hpr⟩
        refine (Finset.sum_congr rfl fun p hp => ?_).trans (Finset.sum_subset hsub fun p hp hnot => ?_)
        · obtain ⟨hpI, _, hdvd, hq⟩ := Finset.mem_filter.mp hp
          obtain ⟨_, hvaN⟩ := huv_nat a ha
          unfold Fa
          rw [ite_eq_left ⟨(Finset.mem_Icc.mp hpI).1, (Finset.mem_Icc.mp hpI).2, lt_of_le_of_lt (Finset.mem_Icc.mp hpI).2 hvaN, hdvd, hq⟩]
          ring
        · obtain ⟨_, hpr⟩ := Finset.mem_filter.mp hp
          unfold Fa
          rw [ite_eq_right (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩, hpr, h.2.2.2.1, h.2.2.2.2⟩))]
          ring
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    -- For every prime p ∈ Icc 1 N with Flog p ≠ 0, p ≥ u a > z so RzR z p = 1 and Λ p = log p!
    have hsplit_LHS : LHS_R - S_prime =
        ∑ p ∈ (Finset.Icc 1 N).filter (fun p => ¬ p.Prime), Λ p * RzR z p * Flog p := by
      dsimp only [LHS_R]; rw [hS_prime_eq]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime]
      have hpr_eq : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Λ p * RzR z p * Flog p =
          ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) * Flog p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
        by_cases hFp : Flog p = 0
        · rw [hFp, mul_zero, mul_zero]
        · have hne : F p ≠ 0 := fun h0 => by
            have := hLF p; rw [h0, mul_zero] at this
            exact hFp (Complex.ofReal_eq_zero.mp this.symm)
          have hp_gt_z : z < (p : ℝ) := by
            unfold F GextWInt at hne
            by_cases hpos : 0 < (N : ℤ) - (p : ℤ)
            · rw [ite_eq_left hpos] at hne
              have hsum_ne : ∑ a ∈ (Finset.Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ ((N : ℤ) - (p : ℤ)).toNat),
                  (if u a ≤ p ∧ p ≤ v a then (ε a : ℂ) * cLog N (((N : ℤ) - (p : ℤ)).toNat / a) else 0) ≠ 0 := by
                intro h0; exact hne (by rw [h0, mul_zero])
              obtain ⟨a, ha_mem, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
              have haFam : a ∈ Fam := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha_mem).1, (Finset.mem_filter.mp ha_mem).2.1⟩
              have hr : u a ≤ p ∧ p ≤ v a := by by_contra h'; exact ha_ne (ite_eq_right h')
              exact lt_of_lt_of_le (lt_of_lt_of_le hz_lt (huv a haFam).1) (by exact_mod_cast hr.1)
            · exact absurd (ite_eq_right hpos) hne
          have hRz1 : RzR z p = 1 := by
            unfold RzR; refine ite_eq_left fun q hq => ?_
            rw [hpr.primeFactors, Finset.mem_singleton] at hq; subst hq; exact hp_gt_z
          rw [hRz1, mul_one]
      rw [hpr_eq]; ring
    rw [hsplit_LHS]
    have hFlog_abs : ∀ p : ℕ, |Flog p| ≤ (30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * L := by
      intro p; dsimp only [Flog]
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hV_pos.le)]
      have hterm : ∀ a ∈ Fam, |ε a * Fa N a (u a) (v a) p| ≤ L := fun a ha => by
        rw [abs_mul]
        have h1 : |ε a| ≤ 1 := hε a
        have h2 : |Fa N a (u a) (v a) p| ≤ L := by
          unfold Fa; split_ifs with h
          · have hqN : (N - p) / a ≤ N := (Nat.div_le_self (N - p) a).trans (Nat.sub_le N p)
            rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast h.2.2.2.2.one_le))]
            exact Real.log_le_log (by exact_mod_cast h.2.2.2.2.pos) (by exact_mod_cast hqN)
          · rw [abs_zero]; exact hLpos.le
        calc |ε a| * |Fa N a (u a) (v a) p| ≤ 1 * L := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = L := one_mul L
      calc V⁻¹ * |∑ a ∈ Fam, ε a * Fa N a (u a) (v a) p|
          ≤ (30 : ℝ) ^ k * ∑ _a ∈ Fam, L :=
            mul_le_mul hV_inv_le ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm))
              (abs_nonneg _) (by positivity)
        _ = (30 : ℝ) ^ k * (Fam.card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * L := by gcongr
    have hpp_count : ∑ p ∈ (Finset.Icc 1 N).filter (fun p => ¬ p.Prime), Λ p ≤ 2 * Real.sqrt (N : ℝ) * L ^ 2 := by
      have h1 : ∑ p ∈ (Finset.Icc 1 N).filter (fun p => ¬ p.Prime), Λ p =
          (∑ p ∈ Finset.Icc 1 N, Λ p * (1 : ℝ)) -
            (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) * (1 : ℝ)) := by
        simp only [mul_one]
        have := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime (fun p => Λ p)).symm
        have hpr : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Λ p =
            ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) :=
          Finset.sum_congr rfl fun p hp => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
        linarith
      rw [h1]
      have hpp := vonMangoldt_sub_primes_Icc_le 1 N (fun _ => (1 : ℝ)) 1 (fun _ => ⟨zero_le_one, le_rfl⟩) (by omega)
      have hpp' : (∑ p ∈ Finset.Icc 1 N, Λ p * (1 : ℝ)) -
            (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) * (1 : ℝ)) ≤
          2 * 1 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 :=
        (le_abs_self _).trans hpp
      calc (∑ p ∈ Finset.Icc 1 N, Λ p * (1 : ℝ)) -
            (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) * (1 : ℝ))
          ≤ 2 * 1 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := hpp'
        _ = 2 * Real.sqrt (N : ℝ) * L ^ 2 := by change 2 * 1 * Real.sqrt (N : ℝ) * L ^ 2 = _; ring
    have hsq : Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 10) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast show 1 ≤ N by omega) (by norm_num)
    have hL34 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    have h2k : 2 * (30 : ℝ) ^ k ≤ ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) := by
      have hp : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hC1 : (1 : ℝ) ≤ C_θ + 1 := by linarith [hC_θ]
      calc 2 * (30 : ℝ) ^ k
          = ((30 : ℝ) ^ k * 1 * 2) * 1 := by ring
        _ ≤ ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) := by gcongr; norm_num
    calc |∑ p ∈ (Finset.Icc 1 N).filter (fun p => ¬ p.Prime), Λ p * RzR z p * Flog p|
        ≤ ∑ p ∈ (Finset.Icc 1 N).filter (fun p => ¬ p.Prime), |Λ p * RzR z p * Flog p| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ (Finset.Icc 1 N).filter (fun p => ¬ p.Prime),
            Λ p * ((30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * L) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hRz : |RzR z p| ≤ 1 := by unfold RzR; split_ifs <;> norm_num
          calc Λ p * |RzR z p| * |Flog p|
              ≤ Λ p * 1 * ((30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * L) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hRz ArithmeticFunction.vonMangoldt_nonneg)
                  (hFlog_abs p) (abs_nonneg _) (by positivity)
            _ = _ := by ring
      _ = (∑ p ∈ (Finset.Icc 1 N).filter (fun p => ¬ p.Prime), Λ p) *
            ((30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * L) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * Real.sqrt (N : ℝ) * L ^ 2) * ((30 : ℝ) ^ k * Real.exp (3 * L ^ θ₂) * L) :=
          mul_le_mul_of_nonneg_right hpp_count (by positivity)
      _ = (2 * (30 : ℝ) ^ k) * Real.exp (3 * L ^ θ₂) * Real.sqrt (N : ℝ) * L ^ 3 := by ring
      _ ≤ ((30 : ℝ) ^ k * (2 : ℝ) ^ k * 256) * (C_θ + 1) * Real.exp (3 * L ^ θ₂) *
            (N : ℝ) ^ ((9 : ℝ) / 10) * L ^ 4 := by gcongr
      _ ≤ (N : ℝ) * L ^ (-A) := herr_abs
  -- Final triangle inequality combining Steps 1, 2, 3
  have hS_eq : V⁻¹ * ∑ a ∈ Fam, ε a *
        ((∑ p ∈ (Finset.Icc (u a) (v a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
          Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) -
         KcThm16.Sa N a * ((v a - u a : ℕ) : ℝ) / (a : ℝ)) = S_prime - M_main := by
    dsimp only [S_prime, M_main]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun a _ => by ring
  rw [hS_eq]
  have htri1 := abs_sub_le S_prime LHS_R M_main
  have htri2 := abs_sub_le LHS_R (T1_R - T2_R) M_main
  rw [abs_sub_comm S_prime LHS_R] at htri1
  have hcomb : |S_prime - M_main| ≤
      12 * (γ₀ + 3) * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 +
        4 * ((N : ℝ) * L ^ (-A)) := by
    linarith [hLHS_sub_T12, hT3_bound, hTypeI_bd, hLHS_sub_Sprime]
  have hX_nn : 0 ≤ (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 := by
    positivity
  calc |S_prime - M_main|
      ≤ 12 * (γ₀ + 3) * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 +
          4 * ((N : ℝ) * L ^ (-A)) := hcomb
    _ ≤ 12 * (γ₀ + 3) * K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 +
          4 * ((Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2) := by
        gcongr
    _ ≤ (12 * (γ₀ + 3) * K₁ + 6) * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2 := by
        have h2 : 0 ≤ 2 * ((Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (5 / 2 - C - E / 2) * (Real.log L) ^ 2) := by
          linarith
        linarith

end KcThm18
