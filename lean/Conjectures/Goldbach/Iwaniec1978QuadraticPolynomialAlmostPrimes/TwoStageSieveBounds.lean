import Mathlib
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.TwoStageSieveMain

/-!
# Final Two-Stage Sieve Bounds (`quad_lower_sieve_bound` and `quad_richert_prime_upper_sieve_bound`)

Combines the `< z₀` fundamental lemma (`D₀ = X^{10/10000}`, `u₀ = 20`) with the `[z₀, z)`
box-dissected well-factorable sieve (`D₁ = X^{1081/1000}`, `u = 9/2`, `v = 109/100`) to obtain:
1. `quad_lower_sieve_bound`: lower bound on `#{k ≤ X : ∀ p < z prime, ¬(p ∣ g(k))}`,
2. `quad_richert_prime_upper_sieve_bound`: upper bound on the Richert prime sum over `q ∈ [z, y)`.
-/

noncomputable section

open Finset Real
open scoped BigOperators Classical

namespace Iwaniec1978

/-- Multiplicativity of `d ↦ (g.rho d : ℝ) / (d : ℝ)` on coprime pairs. -/
lemma rho_div_mul_coprime (g : QuadPoly) {a b : ℕ} (hcop : Nat.Coprime a b) :
    (g.rho (a * b) : ℝ) / ((a * b : ℕ) : ℝ) =
      ((g.rho a : ℝ) / (a : ℝ)) * ((g.rho b : ℝ) / (b : ℝ)) := by
  rw [g.rho_mul_coprime hcop, Nat.cast_mul, Nat.cast_mul]
  ring

/-- `wfSum P_box (fun d => (g.rho d : ℝ) / d) b D a L` factors out `(g.rho a / a) * wfG P_box (omegaQuad g) b D L`
whenever `a` is coprime to every prime in `L` and `L` consists of primes not dividing `g.badMod`. -/
lemma wfSum_rho_div_eq_mul_wfG (g : QuadPoly) (P_box : ℕ → ℕ) (b : Bool) (D : ℝ) (a : ℕ) (L : List ℕ)
    (hL : ∀ p ∈ L, p.Prime ∧ ¬(p ∣ g.badMod))
    (hnd : L.Nodup)
    (hcop : ∀ p ∈ L, Nat.Coprime a p) :
    wfSum P_box (fun d => (g.rho d : ℝ) / (d : ℝ)) b D a L =
      ((g.rho a : ℝ) / (a : ℝ)) * wfG P_box (omegaQuad g) b D L := by
  induction L generalizing b D a with
  | nil => simp [wfSum, wfG]
  | cons p L ih =>
    have ⟨hpL, hLnd⟩ := List.nodup_cons.mp hnd
    have hp := hL p (List.mem_cons_self ..)
    have hL' : ∀ q ∈ L, q.Prime ∧ ¬(q ∣ g.badMod) := fun q hq => hL q (List.mem_cons_of_mem p hq)
    have hcop_ap : Nat.Coprime a p := hcop p (List.mem_cons_self ..)
    have hcop_aL : ∀ q ∈ L, Nat.Coprime a q := fun q hq => hcop q (List.mem_cons_of_mem p hq)
    have hcop_apL : ∀ q ∈ L, Nat.Coprime (a * p) q := by
      intro q hq
      have hqpr := (hL' q hq).1
      have hne : p ≠ q := fun h => hpL (h ▸ hq)
      exact (hcop_aL q hq).mul_left ((Nat.coprime_primes hp.1 hqpr).mpr hne)
    have hom : omegaQuad g p = (g.rho p : ℝ) / (p : ℝ) := by
      unfold omegaQuad; rw [if_pos ⟨hp.1, hp.2⟩]
    cases b
    · simp only [wfSum, wfG]
      split_ifs
      · rw [ih false D a hL' hLnd hcop_aL, ih true (D / (P_box p : ℝ)) (a * p) hL' hLnd hcop_apL,
          rho_div_mul_coprime g hcop_ap, hom]
        ring
      · ring
    · simp only [wfSum, wfG]
      split_ifs
      · rw [ih true D a hL' hLnd hcop_aL, ih false (D / (P_box p : ℝ)) (a * p) hL' hLnd hcop_apL,
          rho_div_mul_coprime g hcop_ap, hom]
        ring
      · exact ih true D a hL' hLnd hcop_aL

/-- Product over a `Nodup` list of all splitting primes in `Ico A B` equals `VQuad g` ratio. -/
lemma wfV_splitting_Ico_eq (g : QuadPoly) {A B : ℕ} (hAB : A ≤ B) (L : List ℕ) (hnd : L.Nodup)
    (hmem : ∀ p : ℕ, p ∈ L ↔ p ∈ Finset.Ico A B ∧ p.Prime ∧ ¬(p ∣ g.badMod) ∧ g.rho p = 2) :
    wfV (omegaQuad g) L = ∏ p ∈ (Finset.Ico A B).filter Nat.Prime, (1 - omegaQuad g p) := by
  rw [wfV_eq_prod, ← List.prod_toFinset _ hnd]
  have hsub : L.toFinset ⊆ (Finset.Ico A B).filter Nat.Prime := by
    intro p hp
    have h := (hmem p).mp (List.mem_toFinset.mp hp)
    exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
  refine Finset.prod_subset hsub fun p hp hnot => ?_
  have hpm := Finset.mem_filter.mp hp
  have h0 : omegaQuad g p = 0 := by
    unfold omegaQuad
    by_cases hbad : ¬(p ∣ g.badMod)
    · rw [if_pos ⟨hpm.2, hbad⟩]
      rcases rho_prime_zero_or_two g hpm.2 hbad with hr0 | hr2
      · rw [hr0]; simp
      · exfalso; exact hnot (List.mem_toFinset.mpr ((hmem p).mpr ⟨hpm.1, hpm.2, hbad, hr2⟩))
    · rw [if_neg (fun h => hbad h.2)]
  rw [h0, sub_zero]

/-- Two-stage pointwise sieve inequalities:
for `I₀, I₁ ∈ {0, 1}` with `λ₀⁻ ≤ I₀ ≤ λ₀⁺` and `λ₁⁻ ≤ I₁ ≤ λ₁⁺`:
(1) lower: `λ₀⁺ * λ₁⁻ - (λ₀⁺ - λ₀⁻) ≤ I₀ * I₁`,
(2) upper: `I₀ * I₁ ≤ λ₀⁺ * λ₁⁺`. -/
lemma two_stage_pointwise_bounds {I₀ I₁ l₀m l₀p l₁m l₁p : ℝ}
    (hI0_nn : 0 ≤ I₀) (hI1_nn : 0 ≤ I₁) (hI1_le1 : I₁ ≤ 1)
    (h0m : l₀m ≤ I₀) (h0p : I₀ ≤ l₀p) (h1m : l₁m ≤ I₁) (h1p : I₁ ≤ l₁p) :
    l₀p * l₁m - (l₀p - l₀m) ≤ I₀ * I₁ ∧ I₀ * I₁ ≤ l₀p * l₁p := by
  constructor
  · have h1 : I₀ * l₁m ≤ I₀ * I₁ := mul_le_mul_of_nonneg_left h1m hI0_nn
    have h2 : (l₀p - I₀) * l₁m ≤ (l₀p - I₀) * 1 := mul_le_mul_of_nonneg_left (h1m.trans hI1_le1) (by linarith)
    nlinarith
  · exact mul_le_mul h0p h1p hI1_nn (by linarith)

/-- Expanding a sum over `k ∈ Icc 1 X` of `wfSum id ind_k b₀ D₀ 1 L₀ * wfSum P_box ind_k b₁ D₁ q L₁`
into active divisors `d₀` of `L₀` (each `≤ D₀`, squarefree, coprime to `g.badMod`, with weight `±1`),
assuming every prime in `L₀` is `< z₀` and every prime in `L₁` is `≥ z₀`, and `q` is coprime to `L₀` and `L₁`. -/
lemma sum_two_stage_wfSum_eq (g : QuadPoly) (X q : ℕ) (P_box : ℕ → ℕ) (b₀ b₁ : Bool) (D₀ D₁ : ℝ)
    (L₀ L₁ : List ℕ)
    (hnd₀ : L₀.Nodup) (hsort₀ : L₀.Pairwise (fun a b => b ≤ a))
    (hL₀ : ∀ p ∈ L₀, p.Prime ∧ ¬(p ∣ g.badMod))
    (hhead₀ : b₀ = false → ∀ p ∈ L₀, (p : ℝ) ^ 2 < D₀)
    (hL₁ : ∀ p ∈ L₁, p.Prime)
    (hdisj₀₁ : ∀ p ∈ L₀, ∀ r ∈ L₁, p ≠ r)
    (hcop_q₀ : ∀ p ∈ L₀, ¬(p ∣ q)) (hcop_q₁ : ∀ p ∈ L₁, ¬(p ∣ q))
    (hq_pos : 1 ≤ q) :
    let ind : ℕ → ℕ → ℝ := fun k d => if (d : ℤ) ∣ g.eval (k : ℤ) then 1 else 0
    let Act₀ := L₀.toFinset.powerset.filter (fun T => wfActive b₀ D₀ (T.val.sort (· ≥ ·)))
    let A₀ := Act₀.image (fun T => q * ∏ p ∈ T, p)
    let w₀ : ℕ → ℝ := fun a =>
      if h : ∃ T ∈ Act₀, q * ∏ p ∈ T, p = a then (-1 : ℝ) ^ h.choose.card else 0
    (∀ a ∈ A₀, 1 ≤ a ∧ Squarefree (a / q) ∧ (∀ p ∈ L₁, ¬(p ∣ a)) ∧ |w₀ a| ≤ 1 ∧
      (∀ T ∈ Act₀, q * ∏ p ∈ T, p = a → (∏ p ∈ T, p : ℝ) ≤ max 1 D₀)) ∧
    (∑ k ∈ Finset.Icc 1 X,
      wfSum id (ind k) b₀ D₀ 1 L₀ * wfSum P_box (ind k) b₁ D₁ q L₁) =
    ∑ a ∈ A₀, w₀ a * wfSum P_box (fun d => (quadCount g X d : ℝ)) b₁ D₁ a L₁ := by
  intro ind Act₀ A₀ w₀
  have hP0_pos : ∀ p ∈ L₀, 1 ≤ id p := fun p hp => (hL₀ p hp).1.pos
  have hinj₀ : Set.InjOn (fun T : Finset ℕ => q * ∏ p ∈ T, p) ↑Act₀ := by
    intro T₁ h1 T₂ h2 heq
    have h := prod_disjoint_primes_inj (U := L₀.toFinset)
      (fun p hp => (hL₀ p (List.mem_toFinset.mp hp)).1) hq_pos hq_pos
      (fun p hp => hcop_q₀ p (List.mem_toFinset.mp hp))
      (fun p hp => hcop_q₀ p (List.mem_toFinset.mp hp))
      (Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1) heq
    exact h.2
  have hw₀_val : ∀ T ∈ Act₀, w₀ (q * ∏ p ∈ T, p) = (-1 : ℝ) ^ T.card := by
    intro T hT
    have hex : ∃ T' ∈ Act₀, q * ∏ p ∈ T', p = q * ∏ p ∈ T, p := ⟨T, hT, rfl⟩
    dsimp only [w₀]; rw [dif_pos hex]
    have heq := hinj₀ hex.choose_spec.1 hT hex.choose_spec.2
    rw [heq]
  have hT_prod_le : ∀ T ∈ Act₀, ((∏ p ∈ T, p : ℕ) : ℝ) ≤ max 1 D₀ := by
    intro T hT
    have hTL := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hact := (Finset.mem_filter.mp hT).2
    let xs := T.val.sort (· ≥ ·)
    have hxs_perm : Multiset.ofList xs = T.val := Multiset.sort_eq T.val (· ≥ ·)
    have hxs_prod : xs.prod = ∏ p ∈ T, p := by
      have := congrArg Multiset.prod hxs_perm
      simpa [Multiset.prod_coe] using this
    rw [← hxs_prod]
    by_cases hxs : xs = []
    · rw [hxs]; simp
    · have hpos_len : 0 < xs.length := List.length_pos_iff.mpr hxs
      have hi : xs.length - 1 < xs.length := by omega
      have hxs_pos : ∀ p ∈ xs, 1 ≤ p := fun p hp => by
        have hpT : p ∈ T := by change p ∈ T.val; rw [← hxs_perm]; exact Multiset.mem_coe.mpr hp
        exact (hL₀ p (List.mem_toFinset.mp (hTL hpT))).1.pos
      have hcond := wfActive_greedy_cond b₀ D₀ xs hxs_pos hact (xs.length - 1) hi
      have hdo_map : ∀ l : List ℕ,
          (List.map (fun (P : ℝ) => P) (do let a ← l; pure (a : ℝ))) = l.map (fun (P : ℕ) => (P : ℝ)) := by
        intro l; induction l with
        | nil => rfl
        | cons a l ih =>
          change ((a : ℝ) :: List.map (fun (P : ℝ) => P) (do let x ← l; pure (x : ℝ))) =
            (a : ℝ) :: l.map (fun (P : ℕ) => (P : ℝ))
          rw [ih]
      rw [hdo_map] at hcond
      have hlast1 : (1 : ℝ) ≤ (xs.get ⟨xs.length - 1, hi⟩ : ℝ) := by exact_mod_cast hxs_pos _ (List.get_mem ..)
      have hdrop : xs.take (xs.length - 1) ++ [xs.get ⟨xs.length - 1, hi⟩] = xs := by
        have h1 := List.take_append_drop (xs.length - 1) xs
        have h2 : xs.drop (xs.length - 1) = [xs.get ⟨xs.length - 1, hi⟩] := by
          apply List.ext_getElem
          · simp; omega
          · intro k hk1 hk2; have hk0 : k = 0 := by simp at hk2; omega
            subst hk0; simp
        rwa [h2] at h1
      have hcast : ∀ l : List ℕ, (l.map (fun (P : ℕ) => (P : ℝ))).prod = (l.prod : ℝ) := by
        intro l; induction l with
        | nil => simp
        | cons a l ih => simp only [List.map_cons, List.prod_cons, Nat.cast_mul, ih]
      have hprod_eq : ((xs.take (xs.length - 1)).map (fun (P : ℕ) => (P : ℝ))).prod * (xs.get ⟨xs.length - 1, hi⟩ : ℝ) = (xs.prod : ℝ) := by
        conv_rhs => rw [← hdrop]
        rw [List.prod_append, List.prod_singleton, Nat.cast_mul, hcast]
      rw [← hprod_eq]
      have hsq : (xs.get ⟨xs.length - 1, hi⟩ : ℝ) ≤ (xs.get ⟨xs.length - 1, hi⟩ : ℝ) ^ 2 := by nlinarith
      have hnn : 0 ≤ ((xs.take (xs.length - 1)).map (fun (P : ℕ) => (P : ℝ))).prod :=
        List.prod_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨P, _, rfl⟩; exact Nat.cast_nonneg P
      exact ((mul_le_mul_of_nonneg_left hsq hnn).trans hcond).trans (le_max_right _ _)
  constructor
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨T, hT, rfl⟩
    have hTL := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hTpos : 1 ≤ ∏ p ∈ T, p := Finset.one_le_prod fun p hp => (hL₀ p (List.mem_toFinset.mp (hTL hp))).1.pos
    have hTsf : Squarefree (∏ p ∈ T, p) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro r hr hr2
      have hrpr : r.Prime := Nat.prime_iff.mpr (Nat.irreducible_iff_prime.mp hr)
      obtain ⟨p, hp, hrp⟩ := prime_dvd_finset_prod hrpr T (dvd_of_mul_left_dvd hr2)
      have heq := (Nat.prime_dvd_prime_iff_eq hrpr (hL₀ p (List.mem_toFinset.mp (hTL hp))).1).mp hrp
      subst heq
      rw [← Finset.mul_prod_erase _ _ hp] at hr2
      obtain ⟨p', hp', hrr'⟩ := prime_dvd_finset_prod hrpr (T.erase r) ((mul_dvd_mul_iff_left hrpr.ne_zero).mp hr2)
      have heq' := (Nat.prime_dvd_prime_iff_eq hrpr (hL₀ p' (List.mem_toFinset.mp (hTL (Finset.mem_of_mem_erase hp')))).1).mp hrr'
      exact (Finset.ne_of_mem_erase hp') heq'.symm
    refine ⟨Nat.mul_pos hq_pos hTpos, ?_, ?_, ?_, ?_⟩
    · rw [Nat.mul_div_cancel_left _ hq_pos]; exact hTsf
    · intro r hr hdvd
      have hrpr := hL₁ r hr
      rcases hrpr.dvd_mul.mp hdvd with hq | hprod
      · exact hcop_q₁ r hr hq
      · obtain ⟨p, hp, hrp⟩ := prime_dvd_finset_prod hrpr T hprod
        have hpL₀ := List.mem_toFinset.mp (hTL hp)
        have heq := (Nat.prime_dvd_prime_iff_eq hrpr (hL₀ p hpL₀).1).mp hrp
        exact hdisj₀₁ p hpL₀ r hr heq.symm
    · rw [hw₀_val T hT, abs_pow, abs_neg, abs_one, one_pow]
    · intro T' hT' heq
      have hTeq := hinj₀ hT' hT heq; rw [hTeq, ← Nat.cast_prod]; exact hT_prod_le T hT
  · -- Expand wfSum id (ind k) b₀ D₀ 1 L₀ over Act₀ and swap sums
    have hexp_k : ∀ k : ℕ,
        wfSum id (ind k) b₀ D₀ 1 L₀ * wfSum P_box (ind k) b₁ D₁ q L₁ =
        ∑ T ∈ Act₀, (-1 : ℝ) ^ T.card * wfSum P_box (ind k) b₁ D₁ (q * ∏ p ∈ T, p) L₁ := by
      intro k
      have h0 := wfSum_eq_sum_active_profiles id (ind k) b₀ D₀ 1 L₀ hnd₀ hP0_pos hsort₀ hhead₀
      dsimp only at h0
      have h0' : wfSum id (ind k) b₀ D₀ 1 L₀ = ∑ T ∈ Act₀, (-1 : ℝ) ^ T.card * ind k (∏ p ∈ T, p) := by
        rw [h0]
        have hbi : ∑ J ∈ (L₀.toFinset.powerset.image (fun T => T.val.map id)).filter
            (fun J => wfActive b₀ D₀ (J.sort (· ≥ ·))),
            (-1 : ℝ) ^ J.card * ∑ T ∈ L₀.toFinset.powerset.filter (fun T => T.val.map id = J),
              ind k (1 * ∏ p ∈ T, p) =
            ∑ T ∈ Act₀, (-1 : ℝ) ^ T.card * ind k (∏ p ∈ T, p) := by
          refine Finset.sum_bij (fun J hJ => ⟨J, by
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hJ).1 with ⟨T, _, rfl⟩
            simpa using T.nodup⟩) ?_ ?_ ?_ ?_
          · intro J hJ
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hJ).1 with ⟨T, hT, hTJ⟩
            have hTval : T.val = J := by simpa using hTJ
            have hJnd : J.Nodup := hTval ▸ T.nodup
            have hTeq : (⟨J, hJnd⟩ : Finset ℕ) = T := Finset.val_injective hTval.symm
            change (⟨J, hJnd⟩ : Finset ℕ) ∈ Act₀
            rw [hTeq]; exact Finset.mem_filter.mpr ⟨hT, by simpa [← hTval] using (Finset.mem_filter.mp hJ).2⟩
          · intro J₁ _ J₂ _ heq; exact congrArg Finset.val heq
          · intro T hT
            refine ⟨T.val, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨T, (Finset.mem_filter.mp hT).1, by simp⟩,
              (Finset.mem_filter.mp hT).2⟩, rfl⟩
          · intro J hJ
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hJ).1 with ⟨T, hT, hTJ⟩
            have hTval : T.val = J := by simpa using hTJ
            have hfilt : L₀.toFinset.powerset.filter (fun T' => T'.val.map id = J) = {T} := by
              ext T'; simp only [Finset.mem_filter, Finset.mem_singleton, Multiset.map_id]
              constructor
              · intro h; exact Finset.val_injective (h.2.trans hTval.symm)
              · rintro rfl; exact ⟨hT, hTval⟩
            rw [hfilt, Finset.sum_singleton, one_mul]
            have hJnd : J.Nodup := hTval ▸ T.nodup
            have hTeq : (⟨J, hJnd⟩ : Finset ℕ) = T := Finset.val_injective hTval.symm
            change (-1 : ℝ) ^ J.card * _ = (-1 : ℝ) ^ (⟨J, hJnd⟩ : Finset ℕ).card * _
            rw [hTeq, ← hTval]; rfl
        exact hbi
      rw [h0', Finset.sum_mul]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [mul_assoc]; congr 1
      -- ind k (∏ T) * wfSum P_box (ind k) b₁ D₁ q L₁ = wfSum P_box (ind k) b₁ D₁ (q * ∏ T) L₁
      have hTL := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hcop_T : ∀ r ∈ L₁, Nat.Coprime (∏ p ∈ T, p) r := by
        intro r hr
        refine Nat.Coprime.prod_left fun p hp => ?_
        have hpL₀ := List.mem_toFinset.mp (hTL hp)
        exact (Nat.coprime_primes (hL₀ p hpL₀).1 (hL₁ r hr)).mpr (hdisj₀₁ p hpL₀ r hr)
      have hcop_Tq : Nat.Coprime (∏ p ∈ T, p) q := by
        refine Nat.Coprime.prod_left fun p hp => ?_
        have hpL₀ := List.mem_toFinset.mp (hTL hp)
        exact (hL₀ p hpL₀).1.coprime_iff_not_dvd.mpr (hcop_q₀ p hpL₀)
      have hmul_wf : ∀ (b : Bool) (D : ℝ) (d : ℕ) (L : List ℕ),
          Nat.Coprime (∏ p ∈ T, p) d → (∀ r ∈ L, Nat.Coprime (∏ p ∈ T, p) r) →
          ind k (∏ p ∈ T, p) * wfSum P_box (ind k) b D d L =
          wfSum P_box (ind k) b D (d * ∏ p ∈ T, p) L := by
        intro b D d L
        induction L generalizing b D d with
        | nil =>
          intro hcd _
          simp only [wfSum, ind]
          have hiff : (((d * ∏ p ∈ T, p : ℕ) : ℤ) ∣ g.eval (k : ℤ)) ↔
              (((∏ p ∈ T, p : ℕ) : ℤ) ∣ g.eval (k : ℤ)) ∧ ((d : ℤ) ∣ g.eval (k : ℤ)) := by
            rw [Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd]
            exact ⟨fun h => ⟨dvd_trans (dvd_mul_left ..) h, dvd_trans (dvd_mul_right ..) h⟩,
              fun ⟨h1, h2⟩ => hcd.symm.mul_dvd_of_dvd_of_dvd h2 h1⟩
          by_cases h1 : ((∏ p ∈ T, p : ℕ) : ℤ) ∣ g.eval (k : ℤ) <;>
          by_cases h2 : ((d : ℤ) ∣ g.eval (k : ℤ))
          · rw [if_pos h1, if_pos h2, if_pos (hiff.mpr ⟨h1, h2⟩)]; ring
          · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hiff.mp h).2)]; ring
          · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 (hiff.mp h).1)]; ring
          · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 (hiff.mp h).1)]; ring
        | cons r L ihr =>
          intro hcd hcL
          have hcr := hcL r (List.mem_cons_self ..)
          have hcL' : ∀ s ∈ L, Nat.Coprime (∏ p ∈ T, p) s := fun s hs => hcL s (List.mem_cons_of_mem r hs)
          cases b
          · simp only [wfSum]
            split_ifs
            · rw [mul_sub, ihr false D d hcd hcL', ihr true (D / (P_box r : ℝ)) (d * r) (hcd.mul_right hcr) hcL']
              congr 2; ring
            · ring
          · simp only [wfSum]
            split_ifs
            · rw [mul_sub, ihr true D d hcd hcL', ihr false (D / (P_box r : ℝ)) (d * r) (hcd.mul_right hcr) hcL']
              congr 2; ring
            · exact ihr true D d hcd hcL'
      exact hmul_wf b₁ D₁ q L₁ hcop_Tq hcop_T
    simp_rw [hexp_k]
    rw [Finset.sum_comm]
    -- Swap ∑ k inside wfSum P_box (ind k) to get wfSum P_box quadCount
    have hsum_wf : ∀ (b : Bool) (D : ℝ) (a : ℕ) (L : List ℕ),
        ∑ k ∈ Finset.Icc 1 X, wfSum P_box (ind k) b D a L =
        wfSum P_box (fun d => (quadCount g X d : ℝ)) b D a L := by
      intro b D a L
      induction L generalizing b D a with
      | nil =>
        simp only [wfSum, ind, quadCount]
        rw [Finset.sum_boole]
      | cons r L ihr =>
        cases b
        · simp only [wfSum]
          split_ifs
          · rw [Finset.sum_sub_distrib, ihr false D a, ihr true (D / (P_box r : ℝ)) (a * r)]
          · simp
        · simp only [wfSum]
          split_ifs
          · rw [Finset.sum_sub_distrib, ihr true D a, ihr false (D / (P_box r : ℝ)) (a * r)]
          · exact ihr true D a
    have hT_eq : ∀ T ∈ Act₀,
        ∑ k ∈ Finset.Icc 1 X, (-1 : ℝ) ^ T.card * wfSum P_box (ind k) b₁ D₁ (q * ∏ p ∈ T, p) L₁ =
        w₀ (q * ∏ p ∈ T, p) * wfSum P_box (fun d => (quadCount g X d : ℝ)) b₁ D₁ (q * ∏ p ∈ T, p) L₁ := by
      intro T hT
      rw [← Finset.mul_sum, hsum_wf, hw₀_val T hT]
    rw [Finset.sum_congr rfl hT_eq]
    exact (Finset.sum_image (f := fun a => w₀ a * wfSum P_box (fun d => (quadCount g X d : ℝ)) b₁ D₁ a L₁) hinj₀).symm

/-- Comparator sorting natural numbers in non-increasing order of `P_box`, breaking ties by `≤`. -/
def boxDescRel (P_box : ℕ → ℕ) (a b : ℕ) : Prop :=
  P_box b < P_box a ∨ (P_box b = P_box a ∧ b ≤ a)

instance instDecidableBoxDescRel (P_box : ℕ → ℕ) : DecidableRel (boxDescRel P_box) := by
  intro a b; unfold boxDescRel; infer_instance

instance instIsTransBoxDescRel (P_box : ℕ → ℕ) : IsTrans ℕ (boxDescRel P_box) where
  trans a b c h1 h2 := by
    unfold boxDescRel at h1 h2 ⊢
    rcases h1 with h1 | ⟨h1e, h1l⟩ <;> rcases h2 with h2 | ⟨h2e, h2l⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (h2e ▸ h1)
    · exact Or.inl (h1e ▸ h2)
    · exact Or.inr ⟨h2e.trans h1e, le_trans h2l h1l⟩

instance instAntisymmBoxDescRel (P_box : ℕ → ℕ) : Std.Antisymm (boxDescRel P_box) where
  antisymm a b h1 h2 := by
    unfold boxDescRel at h1 h2
    rcases h1 with h1 | ⟨h1e, h1l⟩ <;> rcases h2 with h2 | ⟨h2e, h2l⟩
    · omega
    · omega
    · omega
    · exact le_antisymm h2l h1l

instance instTotalBoxDescRel (P_box : ℕ → ℕ) : Std.Total (boxDescRel P_box) where
  total a b := by
    unfold boxDescRel
    by_cases h1 : P_box b < P_box a
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : P_box a < P_box b
      · exact Or.inr (Or.inl h2)
      · have heq : P_box a = P_box b := by omega
        rcases le_total b a with hba | hab
        · exact Or.inl (Or.inr ⟨heq.symm, hba⟩)
        · exact Or.inr (Or.inr ⟨heq, hab⟩)

/-- Splitting primes `p ∈ [A, B)` with `p ∤ g.badMod` and `g.rho p = 2`, sorted in non-increasing order of `P_box`. -/
def splittingList (g : QuadPoly) (A B : ℕ) (P_box : ℕ → ℕ) : List ℕ :=
  ((Finset.Ico A B).filter (fun p => p.Prime ∧ ¬(p ∣ g.badMod) ∧ g.rho p = 2)).sort (boxDescRel P_box)

lemma splittingList_nodup (g : QuadPoly) (A B : ℕ) (P_box : ℕ → ℕ) :
    (splittingList g A B P_box).Nodup :=
  Finset.sort_nodup _ (boxDescRel P_box)

lemma splittingList_mem (g : QuadPoly) (A B : ℕ) (P_box : ℕ → ℕ) (p : ℕ) :
    p ∈ splittingList g A B P_box ↔ p ∈ Finset.Ico A B ∧ p.Prime ∧ ¬(p ∣ g.badMod) ∧ g.rho p = 2 := by
  unfold splittingList
  rw [Finset.mem_sort, Finset.mem_filter]

lemma splittingList_pairwise (g : QuadPoly) (A B : ℕ) (P_box : ℕ → ℕ) :
    (splittingList g A B P_box).Pairwise (fun a b => P_box b ≤ P_box a) := by
  unfold splittingList
  exact (Finset.pairwise_sort _ (boxDescRel P_box)).imp fun h => by
    unfold boxDescRel at h; omega

lemma splittingList_prime_ge_three (g : QuadPoly) (A B : ℕ) (P_box : ℕ → ℕ)
    {p : ℕ} (hp : p ∈ splittingList g A B P_box) : 3 ≤ p := by
  have h := (splittingList_mem g A B P_box p).mp hp
  have h2 : p ≠ 2 := by
    intro h2; subst h2
    apply h.2.2.1
    unfold QuadPoly.badMod
    exact dvd_mul_of_dvd_left (dvd_mul_right 2 g.a) g.disc.natAbs
  have := h.2.1.two_le; omega

/-- Under the coprime-shift hypothesis `∀ k, Nat.Coprime (g.eval k).natAbs g.badMod`, sifting out
all primes `< z` is equivalent to sifting out the splitting lists on `[0, ⌈z₀⌉₊)` and `[⌈z₀⌉₊, ⌈z⌉₊)`. -/
lemma sift_splitting_iff (g : QuadPoly) (hcop : ∀ k : ℤ, Nat.Coprime (g.eval k).natAbs g.badMod)
    (P_box : ℕ → ℕ) {z₀ z : ℝ} (hz0 : 0 ≤ z₀) (hz0z : z₀ ≤ z) (k : ℕ) :
    (∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ))) ↔
      (∀ p ∈ splittingList g 0 ⌈z₀⌉₊ id, ¬(p ∣ (g.eval (k : ℤ)).natAbs)) ∧
      (∀ p ∈ splittingList g ⌈z₀⌉₊ ⌈z⌉₊ P_box, ¬(p ∣ (g.eval (k : ℤ)).natAbs)) := by
  constructor
  · intro h
    constructor
    · intro p hp hdvd
      have hm := (splittingList_mem g 0 ⌈z₀⌉₊ id p).mp hp
      have hpz : (p : ℝ) < z := lt_of_lt_of_le ((Nat.lt_ceil.mp (Finset.mem_Ico.mp hm.1).2)) hz0z
      exact h p hm.2.1 hpz (Int.natCast_dvd.mpr hdvd)
    · intro p hp hdvd
      have hm := (splittingList_mem g ⌈z₀⌉₊ ⌈z⌉₊ P_box p).mp hp
      have hpz : (p : ℝ) < z := Nat.lt_ceil.mp (Finset.mem_Ico.mp hm.1).2
      exact h p hm.2.1 hpz (Int.natCast_dvd.mpr hdvd)
  · rintro ⟨h0, h1⟩ p hp hpz hdvd
    have hnat : p ∣ (g.eval (k : ℤ)).natAbs := Int.natCast_dvd.mp hdvd
    have hnbad : ¬(p ∣ g.badMod) := fun hbad =>
      hp.not_dvd_one ((hcop (k : ℤ)).gcd_eq_one ▸ Nat.dvd_gcd hnat hbad)
    have hrho2 : g.rho p = 2 := by
      rcases rho_prime_zero_or_two g hp hnbad with h0r | h2r
      · exact absurd h0r (rho_ne_zero_of_dvd_eval g hp hdvd)
      · exact h2r
    have hp_lt : p < ⌈z⌉₊ := Nat.lt_ceil.mpr hpz
    by_cases hlt0 : p < ⌈z₀⌉₊
    · exact h0 p ((splittingList_mem g 0 ⌈z₀⌉₊ id p).mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le p, hlt0⟩, hp, hnbad, hrho2⟩) hnat
    · exact h1 p ((splittingList_mem g ⌈z₀⌉₊ ⌈z⌉₊ P_box p).mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hp_lt⟩, hp, hnbad, hrho2⟩) hnat

lemma wfG_congr_ω (P_box : ℕ → ℕ) {ω₁ ω₂ : ℕ → ℝ} (b : Bool) (D : ℝ) (L : List ℕ)
    (h : ∀ p ∈ L, ω₁ p = ω₂ p) :
    wfG P_box ω₁ b D L = wfG P_box ω₂ b D L := by
  induction L generalizing b D with
  | nil => simp [wfG]
  | cons p L ih =>
    have hp := h p (List.mem_cons_self ..)
    have hL : ∀ q ∈ L, ω₁ q = ω₂ q := fun q hq => h q (List.mem_cons_of_mem p hq)
    cases b <;> simp only [wfG] <;> split_ifs
    · rw [ih false D hL, ih true (D / (P_box p : ℝ)) hL, hp]
    · rfl
    · rw [ih true D hL, ih false (D / (P_box p : ℝ)) hL, hp]
    · exact ih true D hL

lemma wfV_congr_ω {ω₁ ω₂ : ℕ → ℝ} (L : List ℕ) (h : ∀ p ∈ L, ω₁ p = ω₂ p) :
    wfV ω₁ L = wfV ω₂ L := by
  induction L with
  | nil => simp [wfV]
  | cons p L ih =>
    simp only [wfV, h p (List.mem_cons_self ..), ih fun q hq => h q (List.mem_cons_of_mem p hq)]

lemma sieveHPlus_le_one {s : ℝ} (hs : 1 ≤ s) : GaussianChen.sieveHPlus s ≤ 1 := by
  unfold GaussianChen.sieveHPlus
  split_ifs
  · have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he3 : (3 : ℝ) ≤ Real.exp 3 := by
      have hcube : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hcube]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he1 3)
    have hinv : Real.exp (-3) ≤ 1 / 3 := by
      rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) he3
    have hdiv : 3 / s ≤ 3 := div_le_self (by norm_num) hs
    have hnn : 0 ≤ Real.exp (-3) := (Real.exp_pos _).le
    nlinarith
  · exact Real.exp_le_one_iff.mpr (by linarith)

lemma sieveHMinus_le_one {s : ℝ} (hs : 1 ≤ s) : GaussianChen.sieveHMinus s ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

/-- Stage 1 fundamental lemma bounds on `L₀ = splittingList g 0 ⌈z₀⌉₊ id` at `log D₀ / log z₀ = 20`. -/
lemma wfG_L0_bounds (g : QuadPoly) {L_g C_lin : ℝ} (hLg : 1 ≤ L_g) (hC_lin : 0 ≤ C_lin)
    (hmert : ∀ w z : ℝ, 2 ≤ w → w ≤ z → VQuad g w / VQuad g z ≤ (Real.log z / Real.log w) * (1 + L_g / Real.log w))
    (hmain : ∀ (ω : GaussianInt → ℝ) (L : List GaussianInt),
      (∀ p ∈ L, 2 ≤ GaussianChen.gnorm p) → (∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1) →
      L.Pairwise (fun a b => GaussianChen.gnorm b ≤ GaussianChen.gnorm a) →
      (∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
        ((L.filter (fun p => decide (w₁ ≤ (GaussianChen.gnorm p : ℝ) ∧ (GaussianChen.gnorm p : ℝ) ≤ z₁))).map
          (fun p => (1 - ω p)⁻¹)).prod ≤ (Real.log z₁ / Real.log w₁) * (1 + (80 * L_g + 20) / Real.log w₁)) →
      ∀ (D z : ℝ), 2 ≤ z → z ≤ D → (∀ p ∈ L, (GaussianChen.gnorm p : ℝ) ≤ z) →
        GaussianChen.sieveAPlus ω D L ≤ GaussianChen.sieveV ω L * (GaussianChen.sievePhi (Real.log D / Real.log z) +
          C_lin * (Real.log D) ^ (-(1 / 10 : ℝ)) * GaussianChen.sieveHPlus (Real.log D / Real.log z)) ∧
        GaussianChen.sieveAMinus ω D L ≤ GaussianChen.sieveV ω L * (GaussianChen.sievePsi (Real.log D / Real.log z) +
          C_lin * (Real.log D) ^ (-(1 / 10 : ℝ)) * GaussianChen.sieveHMinus (Real.log D / Real.log z)))
    {z₀ D₀ : ℝ} (hz0 : 2 ≤ z₀) (hz0D0 : z₀ ≤ D₀) (hlog_ratio : Real.log D₀ / Real.log z₀ = 20)
    (hC_err : C_lin * (Real.log (D₀ ^ 2)) ^ (-(1 / 10 : ℝ)) ≤ 1 / (10 ^ 12 : ℝ)) :
    let L₀ := splittingList g 0 ⌈z₀⌉₊ id
    wfV (omegaQuad g) L₀ = VQuad g z₀ ∧
    VQuad g z₀ ≤ wfG id (omegaQuad g) true D₀ L₀ ∧
    wfG id (omegaQuad g) true D₀ L₀ ≤ VQuad g z₀ * (1 + 2 / (10 ^ 12 : ℝ)) ∧
    VQuad g z₀ * (1 - 2 / (10 ^ 12 : ℝ)) ≤ wfG id (omegaQuad g) false D₀ L₀ ∧
    wfG id (omegaQuad g) false D₀ L₀ ≤ VQuad g z₀ := by
  intro L₀
  have hV_eq : wfV (omegaQuad g) L₀ = VQuad g z₀ := by
    rw [wfV_splitting_Ico_eq g (Nat.zero_le _) L₀ (splittingList_nodup ..) (splittingList_mem g 0 ⌈z₀⌉₊ id)]
    unfold VQuad; rw [Nat.Ico_zero_eq_range]
  have hsand := wfV_wfG_sandwich id (omegaQuad g) D₀ L₀ fun p _ => ⟨omegaQuad_nonneg g p, (omegaQuad_lt_one g p).le⟩
  have hL₀_prop : ∀ p ∈ L₀, p.Prime ∧ ¬(p ∣ g.badMod) ∧ g.rho p = 2 ∧
      3 ≤ p ∧ p ≤ id p ∧ ((id p : ℕ) : ℝ) ≤ (1 + 2 * (0 : ℝ)) * (p : ℝ) := by
    intro p hp
    have hm := (splittingList_mem g 0 ⌈z₀⌉₊ id p).mp hp
    refine ⟨hm.2.1, hm.2.2.1, hm.2.2.2, splittingList_prime_ge_three g 0 ⌈z₀⌉₊ id hp, le_rfl, by simp⟩
  have hL₀_z : ∀ p ∈ L₀, ((id p : ℕ) : ℝ) ≤ z₀ := by
    intro p hp
    have hm := (splittingList_mem g 0 ⌈z₀⌉₊ id p).mp hp
    exact (Nat.lt_ceil.mp (Finset.mem_Ico.mp hm.1).2).le
  have hlin := wfG_box_linear_sieve_bounds g hLg le_rfl (by norm_num) hmert hmain id L₀
    (splittingList_nodup ..) (splittingList_pairwise ..) hL₀_prop hz0 hz0D0 hL₀_z
  dsimp only at hlin
  have hω_eq : ∀ p ∈ L₀, omegaQuad g p = 2 / ((id p : ℕ) : ℝ) := by
    intro p hp; have hm := (splittingList_mem g 0 ⌈z₀⌉₊ id p).mp hp
    unfold omegaQuad; rw [if_pos ⟨hm.2.1, hm.2.2.1⟩, hm.2.2.2]; norm_num
  rw [← wfG_congr_ω id true D₀ L₀ hω_eq, ← wfG_congr_ω id false D₀ L₀ hω_eq, ← wfV_congr_ω L₀ hω_eq,
    hV_eq, hlog_ratio] at hlin
  have hfac15 : (4 * 10 ^ 12 : ℝ) ≤ (Nat.factorial ⌊(20 : ℝ)⌋₊ : ℝ) := by
    have h16 : 16 ≤ ⌊(20 : ℝ)⌋₊ := by
      have : ((16 : ℕ) : ℝ) ≤ (20 : ℝ) := by norm_num
      exact Nat.le_floor this
    have hfl : (Nat.factorial 16 : ℝ) ≤ (Nat.factorial ⌊(20 : ℝ)⌋₊ : ℝ) := by
      exact_mod_cast Nat.factorial_le h16
    have hvalN : 4 * 10 ^ 12 ≤ Nat.factorial 16 := by decide
    have hval : (4 * 10 ^ 12 : ℝ) ≤ (Nat.factorial 16 : ℝ) := by exact_mod_cast hvalN
    linarith
  have hphi_le : GaussianChen.sievePhi 20 ≤ 1 / (10 ^ 12 : ℝ) := by
    have h1 := (abs_le.mp (GaussianChen.abs_sievePhi_le (s := 20) (by norm_num))).2
    have h2 : 4 / (Nat.factorial ⌊(20 : ℝ)⌋₊ : ℝ) ≤ 1 / (10 ^ 12 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hpsi_le : GaussianChen.sievePsi 20 ≤ 1 / (10 ^ 12 : ℝ) := by
    have h1 := (abs_le.mp (GaussianChen.abs_sievePsi_le (s := 20) (by norm_num))).2
    have h2 : 4 / (Nat.factorial ⌊(20 : ℝ)⌋₊ : ℝ) ≤ 1 / (10 ^ 12 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hF20 : GaussianChen.sieveF 20 ≤ 1 + 1 / (10 ^ 12 : ℝ) := by
    unfold GaussianChen.sievePhi at hphi_le; linarith
  have hf20 : 1 - 1 / (10 ^ 12 : ℝ) ≤ GaussianChen.sievef 20 := by
    unfold GaussianChen.sievePsi at hpsi_le; linarith
  have hlogD0_nn : 0 ≤ Real.log (D₀ ^ 2) := Real.log_nonneg (by nlinarith)
  have hH_err1 : C_lin * (Real.log (D₀ ^ 2)) ^ (-(1 / 10 : ℝ)) * GaussianChen.sieveHPlus 20 ≤ 1 / (10 ^ 12 : ℝ) :=
    (mul_le_of_le_one_right (mul_nonneg hC_lin (Real.rpow_nonneg hlogD0_nn _)) (sieveHPlus_le_one (by norm_num))).trans hC_err
  have hH_err2 : C_lin * (Real.log (D₀ ^ 2)) ^ (-(1 / 10 : ℝ)) * GaussianChen.sieveHMinus 20 ≤ 1 / (10 ^ 12 : ℝ) :=
    (mul_le_of_le_one_right (mul_nonneg hC_lin (Real.rpow_nonneg hlogD0_nn _)) (sieveHMinus_le_one (by norm_num))).trans hC_err
  have hV_nn : 0 ≤ VQuad g z₀ := (VQuad_pos g z₀).le
  refine ⟨hV_eq, hV_eq ▸ hsand.1, ?_, ?_, hV_eq ▸ hsand.2⟩
  · exact hlin.1.trans (mul_le_mul_of_nonneg_left (by linarith) hV_nn)
  · exact (mul_le_mul_of_nonneg_left (by linarith) hV_nn).trans hlin.2

/-- Stage 2 box-perturbation + linear-sieve bounds on any sublist `L₁` of splitting primes in `[z₀, z)`. -/
lemma wfG_L1_box_bounds (g : QuadPoly) {L_g C_lin : ℝ} (hLg : 1 ≤ L_g) (hC_lin : 0 ≤ C_lin)
    (hmert : ∀ w z : ℝ, 2 ≤ w → w ≤ z → VQuad g w / VQuad g z ≤ (Real.log z / Real.log w) * (1 + L_g / Real.log w))
    (hmain : ∀ (ω : GaussianInt → ℝ) (L : List GaussianInt),
      (∀ p ∈ L, 2 ≤ GaussianChen.gnorm p) → (∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1) →
      L.Pairwise (fun a b => GaussianChen.gnorm b ≤ GaussianChen.gnorm a) →
      (∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
        ((L.filter (fun p => decide (w₁ ≤ (GaussianChen.gnorm p : ℝ) ∧ (GaussianChen.gnorm p : ℝ) ≤ z₁))).map
          (fun p => (1 - ω p)⁻¹)).prod ≤ (Real.log z₁ / Real.log w₁) * (1 + (80 * L_g + 20) / Real.log w₁)) →
      ∀ (D z : ℝ), 2 ≤ z → z ≤ D → (∀ p ∈ L, (GaussianChen.gnorm p : ℝ) ≤ z) →
        GaussianChen.sieveAPlus ω D L ≤ GaussianChen.sieveV ω L * (GaussianChen.sievePhi (Real.log D / Real.log z) +
          C_lin * (Real.log D) ^ (-(1 / 10 : ℝ)) * GaussianChen.sieveHPlus (Real.log D / Real.log z)) ∧
        GaussianChen.sieveAMinus ω D L ≤ GaussianChen.sieveV ω L * (GaussianChen.sievePsi (Real.log D / Real.log z) +
          C_lin * (Real.log D) ^ (-(1 / 10 : ℝ)) * GaussianChen.sieveHMinus (Real.log D / Real.log z)))
    {z₀ z D_eff z_box : ℝ} (hz0 : (10 ^ 20 : ℝ) ≤ z₀) (hz0z : z₀ ≤ z) (hz_box : 2 ≤ z_box) (hzD : z_box ≤ D_eff)
    (L₁ : List ℕ) (hnd : L₁.Nodup)
    (hsort : L₁.Pairwise (fun a b => boxRoundUp (1 / (10 ^ 20 : ℝ)) b ≤ boxRoundUp (1 / (10 ^ 20 : ℝ)) a))
    (hL₁ : ∀ p ∈ L₁, p ∈ Finset.Ico ⌈z₀⌉₊ ⌈z⌉₊ ∧ p.Prime ∧ ¬(p ∣ g.badMod) ∧ g.rho p = 2 ∧
      (boxRoundUp (1 / (10 ^ 20 : ℝ)) p : ℝ) ≤ z_box)
    (hsum10 : ∑ p ∈ (Finset.Ico ⌈z₀⌉₊ ⌈z⌉₊).filter Nat.Prime, omegaQuad g p ≤ 10)
    (hrat10000 : VQuad g z₀ / VQuad g z ≤ 10000)
    (hC_err : C_lin * (Real.log (D_eff ^ 2)) ^ (-(1 / 10 : ℝ)) ≤ 1 / (10 ^ 7 : ℝ)) :
    let P_box := boxRoundUp (1 / (10 ^ 20 : ℝ))
    wfG P_box (omegaQuad g) true D_eff L₁ ≤
      wfV (omegaQuad g) L₁ * (GaussianChen.sieveF (Real.log D_eff / Real.log z_box) + 1 / (10 ^ 6 : ℝ)) ∧
    wfV (omegaQuad g) L₁ * (GaussianChen.sievef (Real.log D_eff / Real.log z_box) - 1 / (10 ^ 6 : ℝ)) ≤
      wfG P_box (omegaQuad g) false D_eff L₁ := by
  intro P_box
  set η : ℝ := 1 / (10 ^ 20 : ℝ)
  have hη0 : 0 < η := by positivity
  let ω_box : ℕ → ℝ := fun p => 2 / (P_box p : ℝ)
  have hL₁_box : ∀ p ∈ L₁, p.Prime ∧ ¬(p ∣ g.badMod) ∧ g.rho p = 2 ∧
      4 ≤ p ∧ p ≤ P_box p ∧ (P_box p : ℝ) ≤ (1 + 2 * η) * (p : ℝ) := by
    intro p hp
    have hm := hL₁ p hp
    have hp_ge_z0 : z₀ ≤ (p : ℝ) := (Nat.le_ceil z₀).trans (by exact_mod_cast (Finset.mem_Ico.mp hm.1).1)
    have hp_ge4 : 4 ≤ p := by
      have : (4 : ℝ) ≤ (p : ℝ) := by linarith
      exact_mod_cast this
    have hηp : 1 ≤ η * (p : ℝ) := by dsimp only [η]; rw [one_div_mul_eq_div, one_le_div (by positivity)]; linarith
    exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hp_ge4,
      boxRoundUp_ge hη0 (by omega : 2 ≤ p), (boxRoundUp_lt hη0 (by omega : 2 ≤ p) hηp).le⟩
  have hlin := wfG_box_linear_sieve_bounds g hLg hη0.le (by dsimp only [η]; norm_num) hmert hmain P_box L₁
    hnd hsort (fun p hp => let h := hL₁_box p hp; ⟨h.1, h.2.1, h.2.2.1, by omega, h.2.2.2.2.1, h.2.2.2.2.2⟩)
    hz_box hzD (fun p hp => (hL₁ p hp).2.2.2.2)
  have hV_cmp := wfV_omegaQuad_vs_box g hη0.le P_box L₁ hL₁_box
  have hsub_Ico : L₁.toFinset ⊆ (Finset.Ico ⌈z₀⌉₊ ⌈z⌉₊).filter Nat.Prime := by
    intro p hp; have hm := hL₁ p (List.mem_toFinset.mp hp)
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1⟩
  have hL1_sum : (L₁.map (omegaQuad g)).sum ≤ 10 := by
    rw [← List.sum_toFinset _ hnd]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_Ico fun _ _ _ => omegaQuad_nonneg g _).trans hsum10
  have hinv_prod_le : (L₁.map (fun p => (1 - omegaQuad g p)⁻¹)).prod ≤ 10000 := by
    have h1 := prod_inv_one_sub_omegaQuad_le_VQuad_ratio g (by linarith : 2 ≤ z₀) hz0z L₁ hnd fun p hp => by
      have hm := hL₁ p hp
      exact ⟨hm.2.1, (Nat.le_ceil z₀).trans (by exact_mod_cast (Finset.mem_Ico.mp hm.1).1),
        Nat.lt_ceil.mp (Finset.mem_Ico.mp hm.1).2⟩
    exact h1.trans hrat10000
  have hV_pos : 0 < wfV (omegaQuad g) L₁ := by
    rw [wfV_eq_prod]
    exact List.prod_pos fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; exact sub_pos.mpr (omegaQuad_lt_one g p)
  have hV_ge : (1 / 10000 : ℝ) ≤ wfV (omegaQuad g) L₁ := by
    have hinv_eq : (wfV (omegaQuad g) L₁)⁻¹ = (L₁.map (fun p => (1 - omegaQuad g p)⁻¹)).prod := by
      rw [wfV_eq_prod]
      have haux : ∀ l : List ℕ, (l.map (fun p => 1 - omegaQuad g p)).prod⁻¹ =
          (l.map (fun p => (1 - omegaQuad g p)⁻¹)).prod := by
        intro l; induction l with
        | nil => simp
        | cons p l ihl => rw [List.map_cons, List.prod_cons, mul_inv, ihl, List.map_cons, List.prod_cons]
      exact haux L₁
    rw [one_div, inv_le_iff_one_le_mul₀' (by norm_num : (0 : ℝ) < 10000)]
    have h1 : (wfV (omegaQuad g) L₁)⁻¹ ≤ 10000 := hinv_eq ▸ hinv_prod_le
    have h2 := mul_le_mul_of_nonneg_right h1 hV_pos.le
    rwa [inv_mul_cancel₀ hV_pos.ne'] at h2
  have hdiff_G : ∀ b : Bool, |wfG P_box (omegaQuad g) b D_eff L₁ - wfG P_box ω_box b D_eff L₁| ≤
      wfV (omegaQuad g) L₁ * (1 / (10 ^ 7 : ℝ)) := by
    intro b
    have h1 := abs_wfG_sub_le P_box (omegaQuad g) ω_box b D_eff L₁
      (fun p _ => omegaQuad_nonneg g p) (fun p _ => by dsimp only [ω_box]; positivity)
    have hsum_diff : (L₁.map (fun p => |omegaQuad g p - ω_box p|)).sum ≤ 2 * η * 10 := by
      have hle_pt : ∀ p ∈ L₁, |omegaQuad g p - ω_box p| ≤ 2 * η * omegaQuad g p := by
        intro p hp
        have hb := hL₁_box p hp
        have hom : omegaQuad g p = 2 / (p : ℝ) := by
          unfold omegaQuad; rw [if_pos ⟨hb.1, hb.2.1⟩, hb.2.2.1]; norm_num
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hb.1.pos
        have hPp_ge : (p : ℝ) ≤ (P_box p : ℝ) := by exact_mod_cast hb.2.2.2.2.1
        have hPp_pos : (0 : ℝ) < (P_box p : ℝ) := lt_of_lt_of_le hp_pos hPp_ge
        have hge0 : ω_box p ≤ omegaQuad g p := by
          dsimp only [ω_box]; rw [hom]; exact div_le_div_of_nonneg_left (by norm_num) hp_pos hPp_ge
        rw [abs_of_nonneg (sub_nonneg.mpr hge0)]
        dsimp only [ω_box]; rw [hom]
        have hrew : 2 / (p : ℝ) - 2 / (P_box p : ℝ) = (2 / (p : ℝ)) * (1 - (p : ℝ) / (P_box p : ℝ)) := by
          field_simp [hp_pos.ne', hPp_pos.ne']
        rw [hrew]
        have hrat : 1 - (p : ℝ) / (P_box p : ℝ) ≤ 2 * η := by
          have h1p : 1 / (1 + 2 * η) ≤ (p : ℝ) / (P_box p : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hPp_pos]; linarith [hb.2.2.2.2.2]
          have h2p : 1 - 1 / (1 + 2 * η) ≤ 2 * η := by
            have : 1 - 1 / (1 + 2 * η) = 2 * η / (1 + 2 * η) := by field_simp [show 1 + 2 * η ≠ 0 by positivity]; ring
            rw [this]; exact div_le_self (by positivity) (by linarith)
          linarith
        nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp_pos.le]
      have hlist : (L₁.map (fun p => |omegaQuad g p - ω_box p|)).sum ≤
          (L₁.map (fun p => 2 * η * omegaQuad g p)).sum := by
        have haux : ∀ l : List ℕ, (∀ p ∈ l, |omegaQuad g p - ω_box p| ≤ 2 * η * omegaQuad g p) →
            (l.map (fun p => |omegaQuad g p - ω_box p|)).sum ≤ (l.map (fun p => 2 * η * omegaQuad g p)).sum := by
          intro l; induction l with
          | nil => intro _; simp
          | cons p l ihl =>
            intro hl; simp only [List.map_cons, List.sum_cons]
            exact add_le_add (hl p (List.mem_cons_self ..)) (ihl fun q hq => hl q (List.mem_cons_of_mem p hq))
        exact haux L₁ hle_pt
      have hmul_sum : (L₁.map (fun p => 2 * η * omegaQuad g p)).sum = 2 * η * (L₁.map (omegaQuad g)).sum := by
        have haux : ∀ l : List ℕ, (l.map (fun p => 2 * η * omegaQuad g p)).sum = 2 * η * (l.map (omegaQuad g)).sum := by
          intro l; induction l with
          | nil => simp
          | cons p l ihl => simp [ihl, mul_add]
        exact haux L₁
      rw [hmul_sum] at hlist
      exact hlist.trans (mul_le_mul_of_nonneg_left hL1_sum (by positivity))
    have hprod_max : (L₁.map (fun p => 1 + max (omegaQuad g p) (ω_box p))).prod ≤ 10000 := by
      have hle_pt : ∀ p ∈ L₁, 1 + max (omegaQuad g p) (ω_box p) ≤ (1 - omegaQuad g p)⁻¹ := by
        intro p hp
        have hb := hL₁_box p hp
        have hom : omegaQuad g p = 2 / (p : ℝ) := by
          unfold omegaQuad; rw [if_pos ⟨hb.1, hb.2.1⟩, hb.2.2.1]; norm_num
        have hge0 : ω_box p ≤ omegaQuad g p := by
          dsimp only [ω_box]; rw [hom]
          exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hb.1.pos) (by exact_mod_cast hb.2.2.2.2.1)
        rw [max_eq_left hge0]
        have h1mx := sub_pos.mpr (omegaQuad_lt_one g p)
        rw [← one_div, le_div_iff₀ h1mx]
        nlinarith [sq_nonneg (omegaQuad g p)]
      have hlist : (L₁.map (fun p => 1 + max (omegaQuad g p) (ω_box p))).prod ≤
          (L₁.map (fun p => (1 - omegaQuad g p)⁻¹)).prod := by
        have haux : ∀ l : List ℕ, (∀ p ∈ l, 1 + max (omegaQuad g p) (ω_box p) ≤ (1 - omegaQuad g p)⁻¹) →
            (l.map (fun p => 1 + max (omegaQuad g p) (ω_box p))).prod ≤
            (l.map (fun p => (1 - omegaQuad g p)⁻¹)).prod := by
          intro l; induction l with
          | nil => intro _; simp
          | cons p l ihl =>
            intro hl; simp only [List.map_cons, List.prod_cons]
            have hnn : 0 ≤ (l.map (fun p => 1 + max (omegaQuad g p) (ω_box p))).prod :=
              List.prod_nonneg fun x hx => by
                rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
                linarith [omegaQuad_nonneg g q, le_max_left (omegaQuad g q) (ω_box q)]
            exact mul_le_mul (hl p (List.mem_cons_self ..))
              (ihl fun q hq => hl q (List.mem_cons_of_mem p hq))
              hnn (inv_nonneg.mpr (sub_pos.mpr (omegaQuad_lt_one g p)).le)
        exact haux L₁ hle_pt
      exact hlist.trans hinv_prod_le
    refine h1.trans ?_
    have hnn_p : 0 ≤ (L₁.map (fun p => 1 + max (omegaQuad g p) (ω_box p))).prod :=
      List.prod_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
        linarith [omegaQuad_nonneg g q, le_max_left (omegaQuad g q) (ω_box q)]
    have hmul := mul_le_mul hsum_diff hprod_max hnn_p (by positivity)
    have hnum : 2 * η * 10 * 10000 ≤ (1 / 10000 : ℝ) * (1 / (10 ^ 7 : ℝ)) := by
      dsimp only [η]; norm_num
    exact hmul.trans (hnum.trans (mul_le_mul_of_nonneg_right hV_ge (by positivity)))
  have hs_ge1 : 1 ≤ Real.log D_eff / Real.log z_box :=
    (one_le_div (Real.log_pos (by linarith))).mpr (Real.log_le_log (by linarith) hzD)
  have hV_box_le : wfV ω_box L₁ ≤ wfV (omegaQuad g) L₁ * (1 + 1 / (10 ^ 7 : ℝ)) := by
    have hexp : Real.exp (4 * η * (L₁.map (omegaQuad g)).sum) ≤ 1 + 1 / (10 ^ 7 : ℝ) := by
      have harg : 4 * η * (L₁.map (omegaQuad g)).sum ≤ 4 * η * 10 :=
        mul_le_mul_of_nonneg_left hL1_sum (by positivity)
      have h1 : Real.exp (4 * η * 10) ≤ 1 + 8 * η * 10 := by
        set t : ℝ := 4 * η * 10
        have ht_nn : 0 ≤ t := by dsimp only [t, η]; norm_num
        have ht_half : t ≤ 1 / 2 := by dsimp only [t, η]; norm_num
        have h1mt_pos : 0 < 1 - t := sub_pos.mpr (ht_half.trans_lt (by norm_num))
        have hinv : 1 - t ≤ (Real.exp t)⁻¹ := by
          have h := Real.add_one_le_exp (-t)
          rw [Real.exp_neg] at h
          simpa [sub_eq_add_neg, add_comm] using h
        have h3 : Real.exp t ≤ (1 - t)⁻¹ := (le_inv_comm₀ (Real.exp_pos t) h1mt_pos).mpr hinv
        have h4 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
          rw [inv_le_iff_one_le_mul₀ h1mt_pos]
          have hid : (1 + 2 * t) * (1 - t) = 1 + t * (1 - 2 * t) := by ring
          rw [hid]
          exact le_add_of_nonneg_right (mul_nonneg ht_nn (sub_nonneg.mpr (by dsimp only [t, η]; norm_num)))
        exact (h3.trans h4).trans_eq (by dsimp only [t]; ring)
      have h2 : 1 + 8 * η * 10 ≤ 1 + 1 / (10 ^ 7 : ℝ) := by dsimp only [η]; norm_num
      exact (Real.exp_le_exp.mpr harg).trans (h1.trans h2)
    exact hV_cmp.2.trans (mul_le_mul_of_nonneg_left hexp hV_pos.le)
  have hF_le4 : GaussianChen.sieveF (Real.log D_eff / Real.log z_box) ≤ 4 := by
    have hanti := GaussianChen.sieveF_antitone_and_sievef_monotone.1
      (by norm_num : (1 : ℝ) ≤ 1) hs_ge1 hs_ge1
    rw [GaussianChen.sieveF_Icc_one_three le_rfl (by norm_num), div_one] at hanti
    exact hanti.trans GaussianChen.sieveConst_bounds.2
  have hf_nn : 0 ≤ GaussianChen.sievef (Real.log D_eff / Real.log z_box) := by
    have hmono := GaussianChen.sieveF_antitone_and_sievef_monotone.2
      (by norm_num : (1 : ℝ) ≤ 1) hs_ge1 hs_ge1
    rw [GaussianChen.sievef_Icc_one_two le_rfl (by norm_num)] at hmono
    exact hmono
  have hlogD_nn : 0 ≤ Real.log (D_eff ^ 2) := Real.log_nonneg (by nlinarith)
  have hH_err1 : C_lin * (Real.log (D_eff ^ 2)) ^ (-(1 / 10 : ℝ)) *
      GaussianChen.sieveHPlus (Real.log D_eff / Real.log z_box) ≤ 1 / (10 ^ 7 : ℝ) :=
    (mul_le_of_le_one_right (mul_nonneg hC_lin (Real.rpow_nonneg hlogD_nn _)) (sieveHPlus_le_one hs_ge1)).trans hC_err
  have hH_err2 : C_lin * (Real.log (D_eff ^ 2)) ^ (-(1 / 10 : ℝ)) *
      GaussianChen.sieveHMinus (Real.log D_eff / Real.log z_box) ≤ 1 / (10 ^ 7 : ℝ) :=
    (mul_le_of_le_one_right (mul_nonneg hC_lin (Real.rpow_nonneg hlogD_nn _)) (sieveHMinus_le_one hs_ge1)).trans hC_err
  constructor
  · have h1 := (abs_le.mp (hdiff_G true)).2
    have h2 : wfG P_box ω_box true D_eff L₁ ≤
        wfV ω_box L₁ * (GaussianChen.sieveF (Real.log D_eff / Real.log z_box) + 1 / (10 ^ 7 : ℝ)) :=
      hlin.1.trans (mul_le_mul_of_nonneg_left (by linarith) (le_trans hV_pos.le hV_cmp.1))
    have hF_nn : 0 ≤ GaussianChen.sieveF (Real.log D_eff / Real.log z_box) + 1 / (10 ^ 7 : ℝ) := by
      set s_val := Real.log D_eff / Real.log z_box
      have h3 := sieveF_ge_const_div (le_max_right s_val 3)
      have ha := GaussianChen.sieveF_antitone_and_sievef_monotone.1 hs_ge1 (le_trans hs_ge1 (le_max_left s_val 3)) (le_max_left s_val 3)
      have hpos : 0 < GaussianChen.sieveConst / max s_val 3 :=
        div_pos GaussianChen.sieveConst_pos (lt_of_lt_of_le (by norm_num) (le_max_right s_val 3))
      linarith
    have h3 : wfV ω_box L₁ * (GaussianChen.sieveF (Real.log D_eff / Real.log z_box) + 1 / (10 ^ 7 : ℝ)) ≤
        wfV (omegaQuad g) L₁ * ((1 + 1 / (10 ^ 7 : ℝ)) * (GaussianChen.sieveF (Real.log D_eff / Real.log z_box) + 1 / (10 ^ 7 : ℝ))) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hV_box_le hF_nn
    have h4 : (1 + 1 / (10 ^ 7 : ℝ)) * (GaussianChen.sieveF (Real.log D_eff / Real.log z_box) + 1 / (10 ^ 7 : ℝ)) +
        1 / (10 ^ 7 : ℝ) ≤ GaussianChen.sieveF (Real.log D_eff / Real.log z_box) + 1 / (10 ^ 6 : ℝ) := by
      nlinarith
    nlinarith
  · have h1 := (abs_le.mp (hdiff_G false)).1
    have h2 : wfV ω_box L₁ * (GaussianChen.sievef (Real.log D_eff / Real.log z_box) - 1 / (10 ^ 7 : ℝ)) ≤
        wfG P_box ω_box false D_eff L₁ :=
      (mul_le_mul_of_nonneg_left (by linarith) (le_trans hV_pos.le hV_cmp.1)).trans hlin.2
    have h3 : wfV (omegaQuad g) L₁ * GaussianChen.sievef (Real.log D_eff / Real.log z_box) -
        wfV (omegaQuad g) L₁ * ((1 + 1 / (10 ^ 7 : ℝ)) * (1 / (10 ^ 7 : ℝ))) ≤
        wfV ω_box L₁ * (GaussianChen.sievef (Real.log D_eff / Real.log z_box) - 1 / (10 ^ 7 : ℝ)) := by
      have ha : wfV (omegaQuad g) L₁ * GaussianChen.sievef (Real.log D_eff / Real.log z_box) ≤
          wfV ω_box L₁ * GaussianChen.sievef (Real.log D_eff / Real.log z_box) :=
        mul_le_mul_of_nonneg_right hV_cmp.1 hf_nn
      have hb : wfV ω_box L₁ * (1 / (10 ^ 7 : ℝ)) ≤
          wfV (omegaQuad g) L₁ * (1 + 1 / (10 ^ 7 : ℝ)) * (1 / (10 ^ 7 : ℝ)) :=
        mul_le_mul_of_nonneg_right hV_box_le (by positivity)
      linarith
    have h4 : (1 + 1 / (10 ^ 7 : ℝ)) * (1 / (10 ^ 7 : ℝ)) + 1 / (10 ^ 7 : ℝ) ≤ 1 / (10 ^ 6 : ℝ) := by norm_num
    nlinarith

/-- Reindexing an active-profile sum over `A₀ = {q * ∏ T : T ∈ Act₀}` back to `wfSum id f b₀ D₀ q L₀`. -/
lemma sum_A0_w0_eq_wfSum (q : ℕ) (f : ℕ → ℝ) (b₀ : Bool) (D₀ : ℝ) (L₀ : List ℕ)
    (hnd₀ : L₀.Nodup) (hsort₀ : L₀.Pairwise (fun a b => b ≤ a))
    (hL₀ : ∀ p ∈ L₀, p.Prime) (hhead₀ : b₀ = false → ∀ p ∈ L₀, (p : ℝ) ^ 2 < D₀)
    (hcop_q₀ : ∀ p ∈ L₀, ¬(p ∣ q)) (hq_pos : 1 ≤ q) :
    let Act₀ := L₀.toFinset.powerset.filter (fun T => wfActive b₀ D₀ (T.val.sort (· ≥ ·)))
    let A₀ := Act₀.image (fun T => q * ∏ p ∈ T, p)
    let w₀ : ℕ → ℝ := fun a =>
      if h : ∃ T ∈ Act₀, q * ∏ p ∈ T, p = a then (-1 : ℝ) ^ h.choose.card else 0
    ∑ a ∈ A₀, w₀ a * f a = wfSum id f b₀ D₀ q L₀ := by
  intro Act₀ A₀ w₀
  have hP0_pos : ∀ p ∈ L₀, 1 ≤ id p := fun p hp => (hL₀ p hp).pos
  have hinj₀ : Set.InjOn (fun T : Finset ℕ => q * ∏ p ∈ T, p) ↑Act₀ := by
    intro T₁ h1 T₂ h2 heq
    exact (prod_disjoint_primes_inj (U := L₀.toFinset)
      (fun p hp => hL₀ p (List.mem_toFinset.mp hp)) hq_pos hq_pos
      (fun p hp => hcop_q₀ p (List.mem_toFinset.mp hp))
      (fun p hp => hcop_q₀ p (List.mem_toFinset.mp hp))
      (Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1) heq).2
  have hw₀_val : ∀ T ∈ Act₀, w₀ (q * ∏ p ∈ T, p) = (-1 : ℝ) ^ T.card := by
    intro T hT
    have hex : ∃ T' ∈ Act₀, q * ∏ p ∈ T', p = q * ∏ p ∈ T, p := ⟨T, hT, rfl⟩
    dsimp only [w₀]; rw [dif_pos hex, hinj₀ hex.choose_spec.1 hT hex.choose_spec.2]
  rw [Finset.sum_image hinj₀]
  have hrew : ∑ T ∈ Act₀, w₀ (q * ∏ p ∈ T, p) * f (q * ∏ p ∈ T, p) =
      ∑ T ∈ Act₀, (-1 : ℝ) ^ T.card * f (q * ∏ p ∈ T, p) :=
    Finset.sum_congr rfl fun T hT => by rw [hw₀_val T hT]
  rw [hrew, wfSum_eq_sum_active_profiles id f b₀ D₀ q L₀ hnd₀ hP0_pos hsort₀ hhead₀]
  symm
  refine Finset.sum_bij (fun J hJ => ⟨J, by
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hJ).1 with ⟨T, _, rfl⟩
    simpa using T.nodup⟩) ?_ ?_ ?_ ?_
  · intro J hJ
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hJ).1 with ⟨T, hT, hTJ⟩
    have hTval : T.val = J := by simpa using hTJ
    have hJnd : J.Nodup := hTval ▸ T.nodup
    have hTeq : (⟨J, hJnd⟩ : Finset ℕ) = T := Finset.val_injective hTval.symm
    change (⟨J, _⟩ : Finset ℕ) ∈ Act₀
    rw [hTeq]; exact Finset.mem_filter.mpr ⟨hT, by simpa [← hTval] using (Finset.mem_filter.mp hJ).2⟩
  · intro J₁ _ J₂ _ heq; exact congrArg Finset.val heq
  · intro T hT
    exact ⟨T.val, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨T, (Finset.mem_filter.mp hT).1, by simp⟩,
      (Finset.mem_filter.mp hT).2⟩, rfl⟩
  · intro J hJ
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hJ).1 with ⟨T, hT, hTJ⟩
    have hTval : T.val = J := by simpa using hTJ
    have hJnd : J.Nodup := hTval ▸ T.nodup
    have hfilt : L₀.toFinset.powerset.filter (fun T' => T'.val.map id = J) = {T} := by
      ext T'; simp only [Finset.mem_filter, Finset.mem_singleton, Multiset.map_id]
      exact ⟨fun h => Finset.val_injective (h.2.trans hTval.symm), fun h => h ▸ ⟨hT, hTval⟩⟩
    rw [hfilt, Finset.sum_singleton]
    have hTeq : (⟨J, hJnd⟩ : Finset ℕ) = T := Finset.val_injective hTval.symm
    change (-1 : ℝ) ^ J.card * _ = (-1 : ℝ) ^ (⟨J, hJnd⟩ : Finset ℕ).card * _
    rw [hTeq, ← hTval]; rfl

set_option maxHeartbeats 800000 in
/-- Two-stage well-factorable lower sieve bound for `#{k ∈ [1, X] : ∀ p < z prime, ¬(p ∣ g(k))}`
at `D₁ = X^{1081/1000}`, `z = X^{1081/4500}` (`u = 9/2`). -/
theorem quad_lower_sieve_bound (g : QuadPoly) (hb : Even g.b)
    (hcop : ∀ k : ℤ, Nat.Coprime (g.eval k).natAbs g.badMod) :
    ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z : ℝ := (X : ℝ) ^ (1081 / 4500 : ℝ)
      (X : ℝ) * VQuad g z * (GaussianChen.sieveConst * Real.log (7 / 2 : ℝ) / (9 / 2 : ℝ) - 1 / 50000) ≤
        (((Finset.Icc 1 X).filter (fun (k : ℕ) =>
          ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)))).card : ℝ) := by
  obtain ⟨X₀_err, C_err, hX₀_err, hCerr_pos, herr⟩ := wfSum_bilinear_error_bound g hb
  obtain ⟨Cm, hCm, hmert_sum⟩ := quad_mertens_sum_Ico g
  obtain ⟨L_g, hLg, hmert_V⟩ := quad_mertens_V_ratio g
  obtain ⟨C_lin, hClin, hmain⟩ := GaussianChen.linear_sieve_main_bounds (80 * L_g + 20) (by linarith)
  obtain ⟨c_V, hcV_pos, hV_low⟩ := quad_mertens_V_lower g
  -- Choose X₀ large enough for all asymptotic inequalities simultaneously
  set B_log : ℝ := max (max (20000 * (Cm + L_g + 100)) (1000 * (10 ^ 12 * C_lin) ^ (10 : ℕ)))
    (40000 * Real.log (max 2 (3 * 40000 * 10 ^ 6 * C_err / c_V)))
  obtain ⟨X₀_nat, hX₀_nat⟩ := exists_nat_gt (max (Real.exp B_log) (Real.exp (20000 * 50)))
  refine ⟨max (max X₀_nat X₀_err) (10 ^ 8), by omega, ?_⟩
  intro X hX z
  have hX_err : X₀_err ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX_ge8 : (10 ^ 8 : ℕ) ≤ X := le_trans (le_max_right _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2 ≤ X)
  have hX_gt_exp : Real.exp B_log < (X : ℝ) ∧ Real.exp (20000 * 50) < (X : ℝ) := by
    have h1 : (X₀_nat : ℝ) ≤ (X : ℝ) := by exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX)
    exact ⟨lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hX₀_nat h1),
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hX₀_nat h1)⟩
  have hlogX_big : B_log ≤ Real.log (X : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hX_gt_exp.1; rw [Real.log_exp] at this; exact this.le
  have hlogX_50 : 20000 * 50 ≤ Real.log (X : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hX_gt_exp.2; rw [Real.log_exp] at this; exact this.le
  set η : ℝ := 1 / (10 ^ 20 : ℝ)
  set P_box := boxRoundUp η
  set z₀ : ℝ := (X : ℝ) ^ (1 / 20000 : ℝ)
  set D₀ : ℝ := (X : ℝ) ^ (10 / 10000 : ℝ)
  set D₁ : ℝ := (X : ℝ) ^ (1081 / 1000 : ℝ)
  set z_box : ℝ := (1 + 2 * η) * z
  have hη0 : 0 < η := by positivity
  have hz0_pos : 0 < z₀ := by dsimp only [z₀]; positivity
  have hz_pos : 0 < z := by dsimp only [z]; positivity
  have hD0_pos : 0 < D₀ := by dsimp only [D₀]; positivity
  have hD1_pos : 0 < D₁ := by dsimp only [D₁]; positivity
  have hlogz0 : Real.log z₀ = (1 / 20000 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hX_pos _
  have hlogD0 : Real.log D₀ = (10 / 10000 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hX_pos _
  have hlogz : Real.log z = (1081 / 4500 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hX_pos _
  have hlogD1 : Real.log D₁ = (1081 / 1000 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hX_pos _
  have hlogz0_ge50 : 50 ≤ Real.log z₀ := by rw [hlogz0]; linarith
  have hz0_ge20 : (10 ^ 20 : ℝ) ≤ z₀ := by
    have h1 : (20 : ℝ) * Real.log 10 ≤ Real.log z₀ := by
      have hlog10 : Real.log 10 ≤ 5 / 2 := by
        have h1 : Real.log (10 : ℝ) = Real.log (10 / 4) + 2 * Real.log 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, ← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have h2a : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
        have h2b : Real.log (10 / 4 : ℝ) ≤ 1 := by
          have : (10 / 4 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at h
        linarith
      nlinarith
    have h2 : Real.exp ((20 : ℝ) * Real.log 10) ≤ z₀ := by
      rw [← Real.exp_log hz0_pos]; exact Real.exp_le_exp.mpr h1
    have h3 : Real.exp ((20 : ℝ) * Real.log 10) = (10 ^ 20 : ℝ) := by
      rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.exp_log (by positivity)]
    linarith
  have hz0_le_z : z₀ ≤ z := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hz0_le_D0 : z₀ ≤ D₀ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hlog_D0z0 : Real.log D₀ / Real.log z₀ = 20 := by
    rw [hlogD0, hlogz0]; field_simp [show Real.log (X : ℝ) ≠ 0 by linarith]; ring
  have hzbox_le_D1 : z_box ≤ D₁ := by
    have hzD1 : z * 2 ≤ D₁ := by
      have h2_le : (2 : ℝ) ≤ (X : ℝ) ^ (1081 / 1000 - 1081 / 4500 : ℝ) := by
        have h1 : (1 : ℝ) ≤ (1081 / 1000 - 1081 / 4500 : ℝ) * Real.log (X : ℝ) := by linarith
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (2 : ℝ) ≤ Real.exp 1 := h2
          _ ≤ Real.exp ((1081 / 1000 - 1081 / 4500 : ℝ) * Real.log (X : ℝ)) := Real.exp_le_exp.mpr h1
          _ = (X : ℝ) ^ (1081 / 1000 - 1081 / 4500 : ℝ) := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]
      calc z * 2 ≤ z * (X : ℝ) ^ (1081 / 1000 - 1081 / 4500 : ℝ) := mul_le_mul_of_nonneg_left h2_le hz_pos.le
        _ = D₁ := by dsimp only [z, D₁]; rw [← Real.rpow_add hX_pos]; norm_num
    dsimp only [z_box, η]; nlinarith
  have hC_err0 : C_lin * (Real.log (D₀ ^ 2)) ^ (-(1 / 10 : ℝ)) ≤ 1 / (10 ^ 12 : ℝ) := by
    have hlogD0_sq : 1000 * (10 ^ 12 * C_lin) ^ (10 : ℕ) * (2 / 1000 : ℝ) ≤ Real.log (D₀ ^ 2) := by
      rw [Real.log_pow, hlogD0]; push_cast
      have h1 : 1000 * (10 ^ 12 * C_lin) ^ (10 : ℕ) ≤ Real.log (X : ℝ) :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogX_big
      nlinarith
    have hge : (10 ^ 12 * C_lin) ^ (10 : ℕ) ≤ Real.log (D₀ ^ 2) := by
      have : (0 : ℝ) ≤ (10 ^ 12 * C_lin) ^ (10 : ℕ) := by positivity
      linarith
    have hlog_pos : 0 < Real.log (D₀ ^ 2) := by
      rw [Real.log_pow, hlogD0]; push_cast; linarith
    have hrpow : (10 ^ 12 * C_lin) ≤ (Real.log (D₀ ^ 2)) ^ (1 / 10 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 1 / 10)
      have h10 : ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 := by norm_num
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), h10, Real.rpow_one] at h1
      exact h1
    rw [Real.rpow_neg hlog_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hlog_pos _)]
    have hrew : 1 / (10 ^ 12 : ℝ) * (Real.log (D₀ ^ 2)) ^ (1 / 10 : ℝ) = (Real.log (D₀ ^ 2)) ^ (1 / 10 : ℝ) / 10 ^ 12 := by ring
    rw [hrew, le_div_iff₀ (by positivity)]; linarith
  have hC_err1 : C_lin * (Real.log (D₁ ^ 2)) ^ (-(1 / 10 : ℝ)) ≤ 1 / (10 ^ 7 : ℝ) := by
    have hD0_le_D1 : D₀ ^ 2 ≤ D₁ ^ 2 := pow_le_pow_left₀ hD0_pos.le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) 2
    have hlog0_pos : 0 < Real.log (D₀ ^ 2) := by rw [Real.log_pow, hlogD0]; push_cast; linarith
    have hlog_le : Real.log (D₀ ^ 2) ≤ Real.log (D₁ ^ 2) := Real.log_le_log (by positivity) hD0_le_D1
    have hrpow : (Real.log (D₁ ^ 2)) ^ (-(1 / 10 : ℝ)) ≤ (Real.log (D₀ ^ 2)) ^ (-(1 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hlog0_pos hlog_le (by norm_num)
    exact (mul_le_mul_of_nonneg_left hrpow (by linarith)).trans (hC_err0.trans (by norm_num))
  have hsum10 : ∑ p ∈ (Finset.Ico ⌈z₀⌉₊ ⌈z⌉₊).filter Nat.Prime, omegaQuad g p ≤ 10 := by
    have hm := (abs_le.mp (hmert_sum z₀ z (by linarith) hz0_le_z)).2
    have hlog_rat : Real.log (Real.log z / Real.log z₀) ≤ 9 := by
      have hrat : Real.log z / Real.log z₀ = 43240 / 9 := by
        rw [hlogz, hlogz0]; field_simp [show Real.log (X : ℝ) ≠ 0 by linarith]; ring
      rw [hrat]
      have h1 : (43240 / 9 : ℝ) ≤ Real.exp 9 := by
        have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he3 : (19 : ℝ) ≤ Real.exp 3 := by
          have hcube : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          rw [hcube]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he1 3)
        have he9 : (19 : ℝ) ^ 3 ≤ Real.exp 9 := by
          have hcube : Real.exp 9 = (Real.exp 3) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          rw [hcube]; exact pow_le_pow_left₀ (by norm_num) he3 3
        linarith [show (43240 / 9 : ℝ) ≤ (19 : ℝ) ^ 3 by norm_num]
      have h2 := Real.log_le_log (by norm_num) h1; rwa [Real.log_exp] at h2
    have hcm_le1 : Cm / Real.log z₀ ≤ 1 := by
      rw [div_le_one (by linarith), hlogz0]
      have h1 : 20000 * (Cm + L_g + 100) ≤ Real.log (X : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogX_big
      linarith
    linarith
  have hrat10000 : VQuad g z₀ / VQuad g z ≤ 10000 := by
    have hm := hmert_V z₀ z (by linarith) hz0_le_z
    have hrat : Real.log z / Real.log z₀ = 43240 / 9 := by
      rw [hlogz, hlogz0]; field_simp [show Real.log (X : ℝ) ≠ 0 by linarith]; ring
    have hlg_le1 : L_g / Real.log z₀ ≤ 1 := by
      rw [div_le_one (by linarith), hlogz0]
      have h1 : 20000 * (Cm + L_g + 100) ≤ Real.log (X : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogX_big
      linarith
    rw [hrat] at hm; nlinarith
  -- Construct L₀ and L₁ and apply two-stage pointwise sieve
  let L₀ := splittingList g 0 ⌈z₀⌉₊ id
  let L₁ := splittingList g ⌈z₀⌉₊ ⌈z⌉₊ P_box
  let ind : ℕ → ℕ → ℝ := fun k d => if (d : ℤ) ∣ g.eval (k : ℤ) then 1 else 0
  have hL0_pr : ∀ p ∈ L₀, p.Prime := fun p hp => ((splittingList_mem g 0 ⌈z₀⌉₊ id p).mp hp).2.1
  have hL1_pr : ∀ p ∈ L₁, p.Prime := fun p hp => ((splittingList_mem g ⌈z₀⌉₊ ⌈z⌉₊ P_box p).mp hp).2.1
  have hL0_nbad : ∀ p ∈ L₀, p.Prime ∧ ¬(p ∣ g.badMod) := fun p hp =>
    let hm := (splittingList_mem g 0 ⌈z₀⌉₊ id p).mp hp; ⟨hm.2.1, hm.2.2.1⟩
  have hL1_nbad : ∀ p ∈ L₁, p.Prime ∧ ¬(p ∣ g.badMod) := fun p hp =>
    let hm := (splittingList_mem g ⌈z₀⌉₊ ⌈z⌉₊ P_box p).mp hp; ⟨hm.2.1, hm.2.2.1⟩
  have hdisj₀₁ : ∀ p ∈ L₀, ∀ r ∈ L₁, p ≠ r := by
    intro p hp r hr heq; subst heq
    have h1 := (Finset.mem_Ico.mp ((splittingList_mem g 0 ⌈z₀⌉₊ id p).mp hp).1).2
    have h2 := (Finset.mem_Ico.mp ((splittingList_mem g ⌈z₀⌉₊ ⌈z⌉₊ P_box p).mp hr).1).1; omega
  have hhead0 : ∀ p ∈ L₀, (p : ℝ) ^ 2 < D₀ := by
    intro p hp
    have hlt : (p : ℝ) < z₀ := Nat.lt_ceil.mp (Finset.mem_Ico.mp ((splittingList_mem g 0 ⌈z₀⌉₊ id p).mp hp).1).2
    calc (p : ℝ) ^ 2 < z₀ ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) p]
      _ = (X : ℝ) ^ (2 / 20000 : ℝ) := by
          dsimp only [z₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      _ < D₀ := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
  have hhead1 : ∀ p ∈ L₁, (P_box p : ℝ) ^ 2 < D₁ := by
    intro p hp
    have hm := (splittingList_mem g ⌈z₀⌉₊ ⌈z⌉₊ P_box p).mp hp
    have hp_ge : z₀ ≤ (p : ℝ) := (Nat.le_ceil z₀).trans (by exact_mod_cast (Finset.mem_Ico.mp hm.1).1)
    have hp_lt : (p : ℝ) < z := Nat.lt_ceil.mp (Finset.mem_Ico.mp hm.1).2
    have hηp : 1 ≤ η * (p : ℝ) := by dsimp only [η]; rw [one_div_mul_eq_div, one_le_div (by positivity)]; linarith
    have hP_lt : (P_box p : ℝ) < z_box := (boxRoundUp_lt hη0 hm.2.1.two_le hηp).trans (mul_lt_mul_of_pos_left hp_lt (by positivity))
    have hzb2 : z_box ^ 2 ≤ 4 * z ^ 2 := by dsimp only [z_box, η]; nlinarith
    have h4z2 : 4 * z ^ 2 < D₁ := by
      have h4 : (4 : ℝ) < (X : ℝ) ^ (1081 / 1000 - 2162 / 4500 : ℝ) := by
        have h1 : (2 : ℝ) < (1081 / 1000 - 2162 / 4500 : ℝ) * Real.log (X : ℝ) := by linarith
        have h4e : (4 : ℝ) ≤ Real.exp 2 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [hsq]; nlinarith
        calc (4 : ℝ) ≤ Real.exp 2 := h4e
          _ < Real.exp ((1081 / 1000 - 2162 / 4500 : ℝ) * Real.log (X : ℝ)) := Real.exp_lt_exp.mpr h1
          _ = (X : ℝ) ^ (1081 / 1000 - 2162 / 4500 : ℝ) := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]
      have hz2 : z ^ 2 = (X : ℝ) ^ (2162 / 4500 : ℝ) := by
        dsimp only [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      calc 4 * z ^ 2 < (X : ℝ) ^ (1081 / 1000 - 2162 / 4500 : ℝ) * z ^ 2 :=
            mul_lt_mul_of_pos_right h4 (by positivity)
        _ = D₁ := by rw [hz2, ← Real.rpow_add hX_pos]; dsimp only [D₁]; norm_num
    have hP_sq : (P_box p : ℝ) ^ 2 < z_box ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (P_box p)]
    linarith
  -- Pointwise lower bound at each k ∈ Icc 1 X
  have hpt_k : ∀ k ∈ Finset.Icc 1 X,
      wfSum id (ind k) true D₀ 1 L₀ * wfSum P_box (ind k) false D₁ 1 L₁ -
        (wfSum id (ind k) true D₀ 1 L₀ - wfSum id (ind k) false D₀ 1 L₀) ≤
      if ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)) then (1 : ℝ) else 0 := by
    intro k _
    let I₀ : ℝ := if ∀ p ∈ L₀, ¬(p ∣ (g.eval (k : ℤ)).natAbs) then 1 else 0
    let I₁ : ℝ := if ∀ p ∈ L₁, ¬(p ∣ (g.eval (k : ℤ)).natAbs) then 1 else 0
    have hsing : ∀ (Pb : ℕ → ℕ) (D : ℝ) (L : List ℕ), (∀ p ∈ L, p.Prime) → L.Nodup →
        wfSum Pb (ind k) false D 1 L ≤ (if ∀ p ∈ L, ¬(p ∣ (g.eval (k : ℤ)).natAbs) then (1 : ℝ) else 0) ∧
        (if ∀ p ∈ L, ¬(p ∣ (g.eval (k : ℤ)).natAbs) then (1 : ℝ) else 0) ≤ wfSum Pb (ind k) true D 1 L := by
      intro Pb D L hLp hLnd
      have hs := wfSum_sift_bounds Pb ({k} : Finset ℕ) (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
        (fun (x : ℕ) => (g.eval (x : ℤ)).natAbs) D 1 L hLp hLnd (fun p hp => (hLp p hp).not_dvd_one)
      have hA : (fun d => ∑ _x ∈ ({k} : Finset ℕ).filter (fun (x : ℕ) => d ∣ (g.eval (x : ℤ)).natAbs), (1 : ℝ)) = ind k := by
        ext d; rw [Finset.sum_filter, Finset.sum_singleton]; dsimp only [ind]; simp only [Int.natCast_dvd]
      have hS : (∑ _x ∈ ({k} : Finset ℕ).filter (fun (x : ℕ) => 1 ∣ (g.eval (x : ℤ)).natAbs ∧ ∀ p ∈ L, ¬p ∣ (g.eval (x : ℤ)).natAbs), (1 : ℝ)) =
          if ∀ p ∈ L, ¬(p ∣ (g.eval (k : ℤ)).natAbs) then 1 else 0 := by
        rw [Finset.sum_filter, Finset.sum_singleton]; simp only [one_dvd, true_and]
      have hs' := hs; dsimp only at hs'; rwa [hA, hS] at hs'
    have hs0 := hsing id D₀ L₀ hL0_pr (splittingList_nodup ..)
    have hs1 := hsing P_box D₁ L₁ hL1_pr (splittingList_nodup ..)
    have hI01 : I₀ * I₁ = if ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)) then (1 : ℝ) else 0 := by
      dsimp only [I₀, I₁, L₀, L₁]
      rw [sift_splitting_iff g hcop P_box hz0_pos.le hz0_le_z k]
      by_cases h0 : ∀ p ∈ splittingList g 0 ⌈z₀⌉₊ id, ¬(p ∣ (g.eval (k : ℤ)).natAbs)
      · by_cases h1 : ∀ p ∈ splittingList g ⌈z₀⌉₊ ⌈z⌉₊ P_box, ¬(p ∣ (g.eval (k : ℤ)).natAbs)
        · rw [if_pos h0, if_pos h1, if_pos ⟨h0, h1⟩, mul_one]
        · rw [if_pos h0, if_neg h1, mul_zero, if_neg (fun h : _ ∧ _ => h1 h.2)]
      · rw [if_neg h0, zero_mul, if_neg (fun h : _ ∧ _ => h0 h.1)]
    rw [← hI01]
    exact (two_stage_pointwise_bounds (by change 0 ≤ if _ then (1 : ℝ) else 0; split_ifs <;> norm_num)
      (by change 0 ≤ if _ then (1 : ℝ) else 0; split_ifs <;> norm_num)
      (by change (if _ then (1 : ℝ) else 0) ≤ 1; split_ifs <;> norm_num)
      hs0.1 hs0.2 hs1.1 hs1.2).1
  -- Sum over k ∈ Icc 1 X
  have hsum_card : ∑ k ∈ Finset.Icc 1 X,
      (if ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)) then (1 : ℝ) else 0) =
      (((Finset.Icc 1 X).filter (fun (k : ℕ) =>
        ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)))).card : ℝ) := by
    rw [Finset.sum_boole]
  have hsum_ge : (∑ k ∈ Finset.Icc 1 X, wfSum id (ind k) true D₀ 1 L₀ * wfSum P_box (ind k) false D₁ 1 L₁) -
      (∑ k ∈ Finset.Icc 1 X, wfSum id (ind k) true D₀ 1 L₀ - ∑ k ∈ Finset.Icc 1 X, wfSum id (ind k) false D₀ 1 L₀) ≤
      (((Finset.Icc 1 X).filter (fun (k : ℕ) =>
        ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)))).card : ℝ) := by
    rw [← hsum_card, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hpt_k
  -- Evaluate Term 1 via sum_two_stage_wfSum_eq + wfSum_bilinear_error_bound
  have htwo1 := sum_two_stage_wfSum_eq g X 1 P_box true false D₀ D₁ L₀ L₁
    (splittingList_nodup ..) (splittingList_pairwise ..) hL0_nbad (fun h => by cases h)
    hL1_pr hdisj₀₁ (fun p hp => (hL0_pr p hp).not_dvd_one) (fun p hp => (hL1_pr p hp).not_dvd_one) le_rfl
  dsimp only at htwo1
  set Act₀ := L₀.toFinset.powerset.filter (fun T => wfActive true D₀ (T.val.sort (· ≥ ·)))
  set A₀ := Act₀.image (fun T => 1 * ∏ p ∈ T, p)
  set w₀ : ℕ → ℝ := fun a => if h : ∃ T ∈ Act₀, 1 * ∏ p ∈ T, p = a then (-1 : ℝ) ^ h.choose.card else 0
  have hA0_props : ∀ a ∈ A₀, 1 ≤ a ∧ Squarefree a ∧ Nat.Coprime a g.badMod ∧
      (a : ℝ) ≤ 1 * (X : ℝ) ^ (10 / 10000 : ℝ) ∧ (∀ p ∈ L₁, ¬(p ∣ a)) ∧ |w₀ a| ≤ 1 := by
    intro a ha
    have hp := htwo1.1 a ha
    rcases Finset.mem_image.mp ha with ⟨T, hT, rfl⟩
    have hTL := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hcop_a : Nat.Coprime (1 * ∏ p ∈ T, p) g.badMod := by
      rw [one_mul]; refine Nat.Coprime.prod_left fun p hp => ?_
      have hm := hL0_nbad p (List.mem_toFinset.mp (hTL hp))
      exact hm.1.coprime_iff_not_dvd.mpr hm.2
    have hle_D0 : ((1 * ∏ p ∈ T, p : ℕ) : ℝ) ≤ 1 * D₀ := by
      rw [one_mul, one_mul, Nat.cast_prod]
      exact (hp.2.2.2.2 T hT rfl).trans (max_le (by linarith) le_rfl)
    exact ⟨hp.1, by simpa using hp.2.1, hcop_a, hle_D0, hp.2.2.1, hp.2.2.2.1⟩
  have hqc_split : (fun d => (quadCount g X d : ℝ)) = fun d => (X : ℝ) * ((g.rho d : ℝ) / (d : ℝ)) + quadRem g X d := by
    ext d; unfold quadRem; ring
  have hT1_split : ∑ k ∈ Finset.Icc 1 X, wfSum id (ind k) true D₀ 1 L₀ * wfSum P_box (ind k) false D₁ 1 L₁ =
      (X : ℝ) * (wfG id (omegaQuad g) true D₀ L₀ * wfG P_box (omegaQuad g) false D₁ L₁) +
      ∑ a ∈ A₀, w₀ a * wfSum P_box (quadRem g X) false D₁ a L₁ := by
    rw [htwo1.2, hqc_split]
    have hlin : ∀ a ∈ A₀, w₀ a * wfSum P_box (fun d => (X : ℝ) * ((g.rho d : ℝ) / (d : ℝ)) + quadRem g X d) false D₁ a L₁ =
        (X : ℝ) * (w₀ a * ((g.rho a : ℝ) / (a : ℝ))) * wfG P_box (omegaQuad g) false D₁ L₁ +
        w₀ a * wfSum P_box (quadRem g X) false D₁ a L₁ := by
      intro a ha
      rw [wfSum_linear, wfSum_rho_div_eq_mul_wfG g P_box false D₁ a L₁ hL1_nbad (splittingList_nodup ..)
        (fun p hp => ((hL1_pr p hp).coprime_iff_not_dvd.mpr ((hA0_props a ha).2.2.2.2.1 p hp)).symm)]
      ring
    rw [Finset.sum_congr rfl hlin, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hA0_G : ∑ a ∈ A₀, w₀ a * ((g.rho a : ℝ) / (a : ℝ)) = wfG id (omegaQuad g) true D₀ L₀ := by
      rw [sum_A0_w0_eq_wfSum 1 (fun d => (g.rho d : ℝ) / (d : ℝ)) true D₀ L₀ (splittingList_nodup ..)
        (splittingList_pairwise ..) hL0_pr (fun h => by cases h) (fun p hp => (hL0_pr p hp).not_dvd_one) le_rfl,
        wfSum_rho_div_eq_mul_wfG g id true D₀ 1 L₀ hL0_nbad (splittingList_nodup ..) (fun _ _ => Nat.coprime_one_left _)]
      have hrho1 : g.rho 1 = 1 := g.rho_one
      rw [hrho1]; norm_num
    rw [hA0_G, mul_assoc]
  have hrem1 : |∑ a ∈ A₀, w₀ a * wfSum P_box (quadRem g X) false D₁ a L₁| ≤ C_err * (X : ℝ) ^ (19999 / 20000 : ℝ) := by
    have hL1_spec : ∀ p ∈ L₁, p.Prime ∧ Nat.Coprime p g.badMod ∧ z₀ ≤ (p : ℝ) ∧ (p : ℝ) < z := by
      intro p hp
      have hm := (splittingList_mem g ⌈z₀⌉₊ ⌈z⌉₊ P_box p).mp hp
      exact ⟨hm.2.1, hm.2.1.coprime_iff_not_dvd.mpr hm.2.2.1,
        (Nat.le_ceil z₀).trans (by exact_mod_cast (Finset.mem_Ico.mp hm.1).1), Nat.lt_ceil.mp (Finset.mem_Ico.mp hm.1).2⟩
    have h := herr X false 1 A₀ w₀ L₁ hX_err le_rfl (Real.one_le_rpow (by linarith) (by norm_num))
      (splittingList_nodup ..) (splittingList_pairwise ..) hL1_spec (fun _ p hp => by rw [div_one]; exact hhead1 p hp) hA0_props
    simpa only [div_one] using h
  -- Evaluate Term 2 (L₀ difference) via sum_two_stage_wfSum_eq with L₁ = []
  have hT2_eval : ∀ b₀ : Bool, (b₀ = false → ∀ p ∈ L₀, (p : ℝ) ^ 2 < D₀) →
      ∑ k ∈ Finset.Icc 1 X, wfSum id (ind k) b₀ D₀ 1 L₀ =
        (X : ℝ) * wfG id (omegaQuad g) b₀ D₀ L₀ + wfSum id (quadRem g X) b₀ D₀ 1 L₀ ∧
      |wfSum id (quadRem g X) b₀ D₀ 1 L₀| ≤ C_err * (X : ℝ) ^ (19999 / 20000 : ℝ) := by
    intro b₀ hb0
    have hsum_wf : ∑ k ∈ Finset.Icc 1 X, wfSum id (ind k) b₀ D₀ 1 L₀ =
        wfSum id (fun d => (quadCount g X d : ℝ)) b₀ D₀ 1 L₀ := by
      have h := (sum_two_stage_wfSum_eq g X 1 P_box b₀ true D₀ D₁ L₀ []
        (splittingList_nodup ..) (splittingList_pairwise ..) hL0_nbad hb0
        (fun _ hp => by simp at hp) (fun _ _ _ hr => by simp at hr)
        (fun p hp => (hL0_pr p hp).not_dvd_one) (fun _ hp => by simp at hp) le_rfl).2
      have h1 : ∀ k : ℕ, wfSum id (ind k) b₀ D₀ 1 L₀ * wfSum P_box (ind k) true D₁ 1 [] = wfSum id (ind k) b₀ D₀ 1 L₀ := by
        intro k; simp only [wfSum, ind, Nat.cast_one, one_dvd, ↓reduceIte, mul_one]
      have h' : ∑ k ∈ Finset.Icc 1 X, wfSum id (ind k) b₀ D₀ 1 L₀ * wfSum P_box (ind k) true D₁ 1 [] =
          ∑ a ∈ (L₀.toFinset.powerset.filter (fun T => wfActive b₀ D₀ (T.val.sort (· ≥ ·)))).image (fun T => 1 * ∏ p ∈ T, p),
            (if h : ∃ T ∈ L₀.toFinset.powerset.filter (fun T => wfActive b₀ D₀ (T.val.sort (· ≥ ·))), 1 * ∏ p ∈ T, p = a
              then (-1 : ℝ) ^ h.choose.card else 0) * wfSum P_box (fun d => (quadCount g X d : ℝ)) true D₁ a [] := h
      simp_rw [h1] at h'
      rw [h']
      simp only [wfSum]
      exact sum_A0_w0_eq_wfSum 1 (fun d => (quadCount g X d : ℝ)) b₀ D₀ L₀ (splittingList_nodup ..)
        (splittingList_pairwise ..) hL0_pr hb0 (fun p hp => (hL0_pr p hp).not_dvd_one) le_rfl
    constructor
    · rw [hsum_wf, hqc_split, wfSum_linear,
        wfSum_rho_div_eq_mul_wfG g id b₀ D₀ 1 L₀ hL0_nbad (splittingList_nodup ..) (fun _ _ => Nat.coprime_one_left _),
        g.rho_one]
      norm_num
    · have ht := sum_two_stage_wfSum_eq g X 1 P_box b₀ true D₀ D₁ L₀ []
        (splittingList_nodup ..) (splittingList_pairwise ..) hL0_nbad hb0
        (fun _ hp => by simp at hp) (fun _ _ _ hr => by simp at hr)
        (fun p hp => (hL0_pr p hp).not_dvd_one) (fun _ hp => by simp at hp) le_rfl
      dsimp only at ht
      set Actb := L₀.toFinset.powerset.filter (fun T => wfActive b₀ D₀ (T.val.sort (· ≥ ·)))
      set Ab := Actb.image (fun T => 1 * ∏ p ∈ T, p)
      set wb : ℕ → ℝ := fun a => if h : ∃ T ∈ Actb, 1 * ∏ p ∈ T, p = a then (-1 : ℝ) ^ h.choose.card else 0
      rw [← sum_A0_w0_eq_wfSum 1 (quadRem g X) b₀ D₀ L₀ (splittingList_nodup ..)
        (splittingList_pairwise ..) hL0_pr hb0 (fun p hp => (hL0_pr p hp).not_dvd_one) le_rfl]
      have hAb : ∀ a ∈ Ab, 1 ≤ a ∧ Squarefree a ∧ Nat.Coprime a g.badMod ∧
          (a : ℝ) ≤ 1 * (X : ℝ) ^ (10 / 10000 : ℝ) ∧ (∀ p ∈ ([] : List ℕ), ¬(p ∣ a)) ∧ |wb a| ≤ 1 := by
        intro a ha
        have hp := ht.1 a ha
        rcases Finset.mem_image.mp ha with ⟨T, hT, rfl⟩
        have hTL := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        have hcop_a : Nat.Coprime (1 * ∏ p ∈ T, p) g.badMod := by
          rw [one_mul]; refine Nat.Coprime.prod_left fun p hp => ?_
          have hm := hL0_nbad p (List.mem_toFinset.mp (hTL hp))
          exact hm.1.coprime_iff_not_dvd.mpr hm.2
        have hle_D0 : ((1 * ∏ p ∈ T, p : ℕ) : ℝ) ≤ 1 * D₀ := by
          rw [one_mul, one_mul, Nat.cast_prod]; exact (hp.2.2.2.2 T hT rfl).trans (max_le (by linarith) le_rfl)
        exact ⟨hp.1, by simpa using hp.2.1, hcop_a, hle_D0, fun _ h => by simp at h, hp.2.2.2.1⟩
      have h := herr X true 1 Ab wb [] hX_err le_rfl (Real.one_le_rpow (by linarith) (by norm_num))
        List.nodup_nil List.Pairwise.nil (fun _ h => by simp at h) (fun h => by cases h) hAb
      simpa only [wfSum, div_one] using h
  have hT2_t := hT2_eval true (fun h => by cases h)
  have hT2_f := hT2_eval false (fun _ => hhead0)
  -- Apply wfG_L0_bounds and wfG_L1_box_bounds
  have hG0 := wfG_L0_bounds g hLg (by linarith) hmert_V hmain (by linarith) hz0_le_D0 hlog_D0z0 hC_err0
  have hG1 := wfG_L1_box_bounds g hLg (by linarith) hmert_V hmain hz0_ge20 hz0_le_z (by dsimp only [z_box]; nlinarith)
    hzbox_le_D1 L₁ (splittingList_nodup ..) (splittingList_pairwise ..) (fun p hp => by
      have hm := (splittingList_mem g ⌈z₀⌉₊ ⌈z⌉₊ P_box p).mp hp
      have hp_ge : z₀ ≤ (p : ℝ) := (Nat.le_ceil z₀).trans (by exact_mod_cast (Finset.mem_Ico.mp hm.1).1)
      have hp_lt : (p : ℝ) < z := Nat.lt_ceil.mp (Finset.mem_Ico.mp hm.1).2
      have hηp : 1 ≤ η * (p : ℝ) := by dsimp only [η]; rw [one_div_mul_eq_div, one_le_div (by positivity)]; linarith
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, ((boxRoundUp_lt hη0 hm.2.1.two_le hηp).trans (mul_lt_mul_of_pos_left hp_lt (by positivity))).le⟩)
    hsum10 hrat10000 hC_err1
  -- Product of V factors: VQuad g z₀ * wfV (omegaQuad g) L₁ = VQuad g z
  have hV_prod : VQuad g z₀ * wfV (omegaQuad g) L₁ = VQuad g z := by
    rw [wfV_splitting_Ico_eq g (Nat.ceil_mono hz0_le_z) L₁ (splittingList_nodup ..) (splittingList_mem g ⌈z₀⌉₊ ⌈z⌉₊ P_box)]
    unfold VQuad
    have hunion : (Finset.range ⌈z⌉₊).filter Nat.Prime =
        (Finset.range ⌈z₀⌉₊).filter Nat.Prime ∪ (Finset.Ico ⌈z₀⌉₊ ⌈z⌉₊).filter Nat.Prime := by
      have hle := Nat.ceil_mono hz0_le_z
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Finset.mem_union]
      constructor
      · rintro ⟨hpz, hpr⟩
        by_cases hp0 : p < ⌈z₀⌉₊
        · exact Or.inl ⟨hp0, hpr⟩
        · exact Or.inr ⟨⟨by omega, hpz⟩, hpr⟩
      · rintro (⟨hp0, hpr⟩ | ⟨⟨_, hpz⟩, hpr⟩)
        · exact ⟨lt_of_lt_of_le hp0 hle, hpr⟩
        · exact ⟨hpz, hpr⟩
    have hdisj : Disjoint ((Finset.range ⌈z₀⌉₊).filter Nat.Prime) ((Finset.Ico ⌈z₀⌉₊ ⌈z⌉₊).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1; omega
    rw [hunion, Finset.prod_union hdisj]
  -- Lower bound sievef (log D₁ / log z_box) ≥ sieveConst * log (7/2) / (9/2) - 1 / 200000
  have hu'_ge : (449999 / 100000 : ℝ) ≤ Real.log D₁ / Real.log z_box := by
    have hlogzb_pos : 0 < Real.log z_box := Real.log_pos (by dsimp only [z_box]; nlinarith)
    have hlogzb_le : Real.log z_box ≤ Real.log z + 2 * η := by
      dsimp only [z_box]; rw [Real.log_mul (by positivity) hz_pos.ne']
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * η)]
    rw [le_div_iff₀ hlogzb_pos]
    have hD1z : Real.log D₁ = (9 / 2 : ℝ) * Real.log z := by rw [hlogD1, hlogz]; ring
    have hlogz_ge : 100 ≤ Real.log z := by rw [hlogz]; linarith
    have h2η : 2 * η ≤ 1 / 1000000 := by dsimp only [η]; norm_num
    have hlogzb_le' : Real.log z_box ≤ Real.log z + 1 / 1000000 := hlogzb_le.trans (add_le_add le_rfl h2η)
    rw [hD1z]
    linarith only [hlogzb_le', hlogz_ge]
  have hf_low : GaussianChen.sieveConst * Real.log (7 / 2 : ℝ) / (9 / 2 : ℝ) - 1 / 200000 ≤
      GaussianChen.sievef (Real.log D₁ / Real.log z_box) := by
    have hmono := GaussianChen.sieveF_antitone_and_sievef_monotone.2
      (by norm_num : (1 : ℝ) ≤ 449999 / 100000) (by linarith only [hu'_ge] : (1 : ℝ) ≤ Real.log D₁ / Real.log z_box) hu'_ge
    have h1 := sievef_ge_const_mul_log_sub_one_div (u := 449999 / 100000) (by norm_num)
    have hlog_diff : Real.log (7 / 2 : ℝ) - Real.log (349999 / 100000 : ℝ) ≤ 1 / 349999 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (7 / 2 : ℝ) / (349999 / 100000))
      norm_num at h ⊢; linarith
    have hlog_nn : 0 ≤ Real.log (349999 / 100000 : ℝ) := Real.log_nonneg (by norm_num)
    have hdiv_ge : Real.log (349999 / 100000 : ℝ) / (9 / 2 : ℝ) ≤
        Real.log (349999 / 100000 : ℝ) / (449999 / 100000 : ℝ) :=
      div_le_div_of_nonneg_left hlog_nn (by norm_num) (by norm_num)
    have hsc := GaussianChen.sieveConst_bounds
    have hsc_pos : (0 : ℝ) ≤ GaussianChen.sieveConst := by linarith only [hsc.1]
    have hsc_le4 : GaussianChen.sieveConst ≤ 4 := by linarith only [hsc.2]
    have h2 : GaussianChen.sieveConst * Real.log (349999 / 100000 : ℝ) / (9 / 2 : ℝ) ≤
        GaussianChen.sieveConst * Real.log (349999 / 100000 : ℝ) / (449999 / 100000 : ℝ) := by
      have ha : GaussianChen.sieveConst * Real.log (349999 / 100000 : ℝ) / (9 / 2 : ℝ) =
          GaussianChen.sieveConst * (Real.log (349999 / 100000 : ℝ) / (9 / 2 : ℝ)) := by ring
      have hb : GaussianChen.sieveConst * Real.log (349999 / 100000 : ℝ) / (449999 / 100000 : ℝ) =
          GaussianChen.sieveConst * (Real.log (349999 / 100000 : ℝ) / (449999 / 100000 : ℝ)) := by ring
      rw [ha, hb]; exact mul_le_mul_of_nonneg_left hdiv_ge hsc_pos
    have hdiff_nn : 0 ≤ Real.log (7 / 2 : ℝ) - Real.log (349999 / 100000 : ℝ) :=
      sub_nonneg.mpr (Real.log_le_log (by norm_num) (by norm_num))
    have hdiff_mul : GaussianChen.sieveConst * (Real.log (7 / 2 : ℝ) - Real.log (349999 / 100000 : ℝ)) ≤ 4 * (1 / 349999) :=
      mul_le_mul hsc_le4 hlog_diff hdiff_nn (by norm_num)
    have h1' : GaussianChen.sieveConst * Real.log (349999 / 100000 : ℝ) / (449999 / 100000 : ℝ) ≤
        GaussianChen.sievef (449999 / 100000 : ℝ) := by
      have hsub : (449999 / 100000 : ℝ) - 1 = 349999 / 100000 := by norm_num
      rwa [hsub] at h1
    linarith only [hmono, h1', h2, hdiff_mul]
  have hf_pos_margin : 0 ≤ GaussianChen.sievef (Real.log D₁ / Real.log z_box) - 1 / (10 ^ 6 : ℝ) := by
    have hlog72 : (1 : ℝ) ≤ Real.log (7 / 2 : ℝ) := by
      have : Real.exp 1 ≤ (7 / 2 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have h := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at h
    have hsc := GaussianChen.sieveConst_bounds
    have hmul : GaussianChen.sieveConst * 1 ≤ GaussianChen.sieveConst * Real.log (7 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog72 (by linarith only [hsc.1])
    linarith only [hf_low, hmul, hsc.1]
  -- Error comparison: 3 * C_err * X^{19999/20000} ≤ X * VQuad g z * (1 / 10^6)
  have herr_small : 3 * C_err * (X : ℝ) ^ (19999 / 20000 : ℝ) ≤ (X : ℝ) * VQuad g z * (1 / (10 ^ 6 : ℝ)) := by
    have hVz_low := hV_low z (by linarith)
    have hlogX_rpow : Real.log (X : ℝ) ≤ 40000 * (X : ℝ) ^ (1 / 40000 : ℝ) := by
      have h1 : Real.log ((X : ℝ) ^ (1 / 40000 : ℝ)) ≤ (X : ℝ) ^ (1 / 40000 : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 40000 : ℝ))]
      rw [Real.log_rpow hX_pos] at h1; linarith
    have hlogz_le : Real.log z ≤ Real.log (X : ℝ) := by rw [hlogz]; linarith
    have hX40 : 3 * 40000 * 10 ^ 6 * C_err / c_V ≤ (X : ℝ) ^ (1 / 40000 : ℝ) := by
      have h1 : 40000 * Real.log (max 2 (3 * 40000 * 10 ^ 6 * C_err / c_V)) ≤ Real.log (X : ℝ) :=
        le_trans (le_max_right _ _) hlogX_big
      have h2 : Real.log (max 2 (3 * 40000 * 10 ^ 6 * C_err / c_V)) ≤ Real.log ((X : ℝ) ^ (1 / 40000 : ℝ)) := by
        rw [Real.log_rpow hX_pos]; linarith
      have h3 := Real.exp_le_exp.mpr h2
      rw [Real.exp_log (by positivity), Real.exp_log (Real.rpow_pos_of_pos hX_pos _)] at h3
      exact (le_max_right _ _).trans h3
    have hVz_ge : c_V / (40000 * (X : ℝ) ^ (1 / 40000 : ℝ)) ≤ VQuad g z :=
      (div_le_div_of_nonneg_left hcV_pos.le (by rw [hlogz]; linarith) (hlogz_le.trans hlogX_rpow)).trans hVz_low
    have hprod : (X : ℝ) ^ (19999 / 20000 : ℝ) * (X : ℝ) ^ (1 / 40000 : ℝ) * (X : ℝ) ^ (1 / 40000 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
    have hstep1 : 3 * C_err * (X : ℝ) ^ (19999 / 20000 : ℝ) ≤
        (X : ℝ) * (c_V / (40000 * (X : ℝ) ^ (1 / 40000 : ℝ))) * (1 / (10 ^ 6 : ℝ)) := by
      have hpos40 : 0 < (X : ℝ) ^ (1 / 40000 : ℝ) := Real.rpow_pos_of_pos hX_pos _
      have hpos19 : 0 < (X : ℝ) ^ (19999 / 20000 : ℝ) := Real.rpow_pos_of_pos hX_pos _
      rw [div_le_iff₀ hcV_pos] at hX40
      have hrew : (X : ℝ) * (c_V / (40000 * (X : ℝ) ^ (1 / 40000 : ℝ))) * (1 / (10 ^ 6 : ℝ)) =
          (X : ℝ) ^ (19999 / 20000 : ℝ) * (((X : ℝ) ^ (1 / 40000 : ℝ) * c_V) / (40000 * 10 ^ 6)) := by
        calc (X : ℝ) * (c_V / (40000 * (X : ℝ) ^ (1 / 40000 : ℝ))) * (1 / (10 ^ 6 : ℝ))
            = ((X : ℝ) ^ (19999 / 20000 : ℝ) * (X : ℝ) ^ (1 / 40000 : ℝ) * (X : ℝ) ^ (1 / 40000 : ℝ)) *
                (c_V / (40000 * (X : ℝ) ^ (1 / 40000 : ℝ))) * (1 / (10 ^ 6 : ℝ)) := by rw [hprod]
          _ = (X : ℝ) ^ (19999 / 20000 : ℝ) * (((X : ℝ) ^ (1 / 40000 : ℝ) * c_V) / (40000 * 10 ^ 6)) := by
                field_simp [hpos40.ne']
      rw [hrew, mul_comm (3 * C_err)]
      refine mul_le_mul_of_nonneg_left ?_ hpos19.le
      rw [le_div_iff₀ (by positivity)]; linarith only [hX40]
    exact hstep1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVz_ge hX_pos.le) (by positivity))
  -- Assemble all pieces!
  have hVz_pos : 0 < VQuad g z := VQuad_pos g z
  have hmain1 : (X : ℝ) * VQuad g z * (GaussianChen.sievef (Real.log D₁ / Real.log z_box) - 1 / (10 ^ 6 : ℝ)) ≤
      (X : ℝ) * (wfG id (omegaQuad g) true D₀ L₀ * wfG P_box (omegaQuad g) false D₁ L₁) := by
    have hV1_nn : 0 ≤ wfV (omegaQuad g) L₁ := by
      rw [wfV_eq_prod]; exact List.prod_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; linarith [omegaQuad_lt_one g p]
    have hmul := mul_le_mul hG0.2.1 hG1.2 (mul_nonneg hV1_nn hf_pos_margin) (le_trans (VQuad_pos g z₀).le hG0.2.1)
    rw [← mul_assoc, hV_prod] at hmul
    have hmulX := mul_le_mul_of_nonneg_left hmul hX_pos.le
    dsimp only [L₀, P_box]
    exact (by ring : _ = _).trans_le hmulX
  have hmain2 : (X : ℝ) * (wfG id (omegaQuad g) true D₀ L₀ - wfG id (omegaQuad g) false D₀ L₀) ≤
      (X : ℝ) * VQuad g z * (4 / (10 ^ 8 : ℝ)) := by
    have hd : wfG id (omegaQuad g) true D₀ L₀ - wfG id (omegaQuad g) false D₀ L₀ ≤ VQuad g z₀ * (4 / (10 ^ 12 : ℝ)) := by
      linarith [hG0.2.2.1, hG0.2.2.2.1]
    have hVz0_le : VQuad g z₀ ≤ 10000 * VQuad g z := by
      rwa [div_le_iff₀ hVz_pos] at hrat10000
    have h1 : wfG id (omegaQuad g) true D₀ L₀ - wfG id (omegaQuad g) false D₀ L₀ ≤ VQuad g z * (4 / (10 ^ 8 : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hVz0_le (by norm_num : (0 : ℝ) ≤ 4 / (10 ^ 12 : ℝ))
      linarith only [hd, hmul]
    have h2 := mul_le_mul_of_nonneg_left h1 hX_pos.le
    linarith
  have hr1 := (abs_le.mp hrem1).1
  have hr2t := (abs_le.mp hT2_t.2).2
  have hr2f := (abs_le.mp hT2_f.2).1
  have hcomb : (X : ℝ) * VQuad g z * (GaussianChen.sieveConst * Real.log (7 / 2 : ℝ) / (9 / 2 : ℝ) - 1 / 50000) ≤
      (X : ℝ) * VQuad g z * (GaussianChen.sievef (Real.log D₁ / Real.log z_box) - 1 / (10 ^ 6 : ℝ)) -
        (X : ℝ) * VQuad g z * (4 / (10 ^ 8 : ℝ)) - (X : ℝ) * VQuad g z * (1 / (10 ^ 6 : ℝ)) := by
    have h1 : GaussianChen.sieveConst * Real.log (7 / 2 : ℝ) / (9 / 2 : ℝ) - 1 / 50000 ≤
        (GaussianChen.sievef (Real.log D₁ / Real.log z_box) - 1 / (10 ^ 6 : ℝ)) - 4 / (10 ^ 8 : ℝ) - 1 / (10 ^ 6 : ℝ) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hX_pos hVz_pos).le
    linarith
  linarith [hsum_ge, hT1_split, hT2_t.1, hT2_f.1, hmain1, hmain2, hr1, hr2t, hr2f, herr_small, hcomb]

end Iwaniec1978
