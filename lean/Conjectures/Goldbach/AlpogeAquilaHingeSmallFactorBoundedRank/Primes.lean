import Mathlib

namespace AlpogeAquilaHingeAux

open Finset

/-! ## Section 1: Singular series S(N) lower bound and multiplicativity -/

noncomputable def twinFactor (p : Nat.Primes) : ℝ :=
  if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1

noncomputable def twinConst : ℝ :=
  ∏' p : Nat.Primes, twinFactor p

noncomputable def oddEuler (M : ℕ) : ℝ :=
  ∏ p ∈ M.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

noncomputable def Sfun (N : ℕ) : ℝ :=
  2 * twinConst * oddEuler N

private lemma prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, (0 : ℝ) ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  simpa using Finset.prod_le_prod₀ h0 h1

private lemma sum_biUnion_le_real {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ i ∈ s, ∀ a ∈ t i, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i u hiu ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hiu]
    have h1 : ∑ a ∈ t i ∪ u.biUnion t, f a ≤ ∑ a ∈ t i, f a + ∑ a ∈ u.biUnion t, f a := by
      rw [← Finset.sum_union_inter]
      have hinter : 0 ≤ ∑ a ∈ t i ∩ u.biUnion t, f a :=
        Finset.sum_nonneg fun a ha => hf i (Finset.mem_insert_self i u) a (Finset.mem_inter.mp ha).1
      linarith
    have hih := ih (fun j hj a ha => hf j (Finset.mem_insert_of_mem hj) a ha)
    linarith

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, (1 : ℝ) ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha : (1 : ℝ) ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht : (1 : ℝ) ≤ ∏ i ∈ t, f i := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma prod_le_prod_of_subset_one_le_real {ι : Type*} [DecidableEq ι]
    {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℝ)
    (hf : ∀ i ∈ t, (1 : ℝ) ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have hs : (0 : ℝ) ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg (fun i hi => le_trans zero_le_one (hf i (hst hi)))
  have hd : (1 : ℝ) ≤ ∏ i ∈ t \ s, f i :=
    one_le_prod_real _ _ (fun i hi => hf i (Finset.mem_sdiff.mp hi).1)
  nlinarith

private lemma telescope_one_sub_inv_sq (m : ℕ) :
    ∏ k ∈ Finset.Ico 2 (m + 2), (1 - 1 / (k : ℝ) ^ 2) = ((m : ℝ) + 2) / (2 * ((m : ℝ) + 1)) := by
  induction m with
  | zero =>
    norm_num
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, Finset.prod_Ico_succ_top (by omega : 2 ≤ m + 2), ih]
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma twinFactor_pos (p : Nat.Primes) : 0 < twinFactor p := by
  unfold twinFactor
  split_ifs with h
  · have hp : (2 : ℝ) ≤ (p.1 : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h
      linarith
    have hsq : (4 : ℝ) ≤ ((p.1 : ℝ) - 1) ^ 2 := by nlinarith
    have hinv : 1 / ((p.1 : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  · norm_num

private lemma twinFactor_le_one (p : Nat.Primes) : twinFactor p ≤ 1 := by
  unfold twinFactor
  split_ifs with h
  · have : 0 ≤ 1 / ((p.1 : ℝ) - 1) ^ 2 := by positivity
    linarith
  · exact le_rfl

private lemma finset_prod_twinFactor_ge_half (F : Finset Nat.Primes) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ F, twinFactor p := by
  classical
  let F' := F.filter (fun p => 2 < p.1)
  have hEq : ∏ p ∈ F, twinFactor p = ∏ p ∈ F', (1 - 1 / ((p.1 : ℝ) - 1) ^ 2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not F (fun p => 2 < p.1)]
    have h1 : ∏ p ∈ F.filter (fun p => ¬ 2 < p.1), twinFactor p = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hnp := (Finset.mem_filter.mp hp).2
      simp [twinFactor, hnp]
    rw [h1, mul_one]
    refine Finset.prod_congr rfl fun p hp => ?_
    simp [twinFactor, (Finset.mem_filter.mp hp).2]
  rw [hEq]
  let img : Finset ℕ := F'.image (fun p => p.1 - 1)
  have hinj : Set.InjOn (fun p : Nat.Primes => p.1 - 1) (↑F' : Set Nat.Primes) := by
    intro p hp q hq heq
    have hp2 : 2 < p.1 := (Finset.mem_filter.mp hp).2
    have hq2 : 2 < q.1 := (Finset.mem_filter.mp hq).2
    have heq' : p.1 - 1 = q.1 - 1 := heq
    exact Subtype.ext (by omega)
  have hprod_img : ∏ p ∈ F', (1 - 1 / ((p.1 : ℝ) - 1) ^ 2) =
      ∏ k ∈ img, (1 - 1 / (k : ℝ) ^ 2) := by
    rw [Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p.1 := by have := (Finset.mem_filter.mp hp).2; omega
    have hcast : ((p.1 - 1 : ℕ) : ℝ) = (p.1 : ℝ) - 1 := Nat.cast_sub hp1
    rw [hcast]
  rw [hprod_img]
  set M : ℕ := img.sup id
  have hsub : img ⊆ Finset.Ico 2 (M + 2) := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    have hp2 : 2 < p.1 := (Finset.mem_filter.mp hp).2
    have hle : p.1 - 1 ≤ M := Finset.le_sup (f := id) hk
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hterm_le1 : ∀ k ∈ Finset.Ico 2 (M + 2), 1 - 1 / (k : ℝ) ^ 2 ≤ 1 := by
    intro k _
    have : 0 ≤ 1 / (k : ℝ) ^ 2 := by positivity
    linarith
  have hterm_nn : ∀ k ∈ Finset.Ico 2 (M + 2), 0 ≤ 1 - 1 / (k : ℝ) ^ 2 := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have hsq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hinv : 1 / (k : ℝ) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hprod_le : ∏ k ∈ Finset.Ico 2 (M + 2), (1 - 1 / (k : ℝ) ^ 2) ≤
      ∏ k ∈ img, (1 - 1 / (k : ℝ) ^ 2) := by
    rw [← Finset.prod_sdiff hsub]
    have hsdiff_le1 : ∏ k ∈ Finset.Ico 2 (M + 2) \ img, (1 - 1 / (k : ℝ) ^ 2) ≤ 1 :=
      prod_le_one_real _ _ (fun k hk => hterm_nn k (Finset.mem_sdiff.mp hk).1)
        (fun k hk => hterm_le1 k (Finset.mem_sdiff.mp hk).1)
    have himg_nn : 0 ≤ ∏ k ∈ img, (1 - 1 / (k : ℝ) ^ 2) :=
      Finset.prod_nonneg (fun k hk => hterm_nn k (hsub hk))
    nlinarith
  have htel := telescope_one_sub_inv_sq M
  have hhalf : (1 / 2 : ℝ) ≤ ((M : ℝ) + 2) / (2 * ((M : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

private lemma summable_twin_diff :
    Summable (fun p : Nat.Primes => |twinFactor p - 1|) := by
  have hsum_nat : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) - 1) ^ 2) := by
    have h2 : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) := by
      simp
    have hshift : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr h2
    refine (summable_nat_add_iff 2).mp ?_
    refine hshift.congr fun n => ?_
    push_cast
    ring_nf
  have hcomp : Summable (fun p : Nat.Primes => (1 : ℝ) / ((p.1 : ℝ) - 1) ^ 2) :=
    hsum_nat.comp_injective Subtype.val_injective
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => ?_) hcomp
  unfold twinFactor
  split_ifs with h
  · rw [show 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 - 1 = -(1 / ((p.1 : ℝ) - 1) ^ 2) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  · simp; positivity

private lemma twinConst_ge_half : (1 / 2 : ℝ) ≤ twinConst := by
  have hlog_sum : Summable (fun p : Nat.Primes => Real.log (twinFactor p)) := by
    have hdom : ∀ p : Nat.Primes, ‖Real.log (twinFactor p)‖ ≤ 2 * |twinFactor p - 1| := by
      intro p
      have hpos : 0 < twinFactor p := twinFactor_pos p
      have hle1 : twinFactor p ≤ 1 := twinFactor_le_one p
      have hge : (1 / 2 : ℝ) ≤ twinFactor p := by
        simpa using finset_prod_twinFactor_ge_half {p}
      rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hpos.le hle1),
        abs_of_nonpos (by linarith : twinFactor p - 1 ≤ 0)]
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at h1
      have h2 : (twinFactor p)⁻¹ - 1 ≤ 2 * (1 - twinFactor p) := by
        have : (twinFactor p)⁻¹ - 1 = (1 - twinFactor p) / twinFactor p := by
          field_simp
        rw [this, div_le_iff₀ hpos]
        nlinarith
      linarith
    exact Summable.of_norm_bounded (summable_twin_diff.mul_left 2) hdom
  have hhasProd : HasProd twinFactor (Real.exp (∑' p : Nat.Primes, Real.log (twinFactor p))) := by
    have h1 := hlog_sum.hasSum.rexp
    refine h1.congr ?_
    intro F
    refine Finset.prod_congr rfl fun p _ => Real.exp_log (twinFactor_pos p)
  have htsum_eq : twinConst = Real.exp (∑' p : Nat.Primes, Real.log (twinFactor p)) :=
    hhasProd.tprod_eq
  rw [htsum_eq]
  have hle : Real.log (1 / 2 : ℝ) ≤ ∑' p : Nat.Primes, Real.log (twinFactor p) := by
    refine ge_of_tendsto hlog_sum.hasSum (Filter.Eventually.of_forall fun F => ?_)
    have hprod := finset_prod_twinFactor_ge_half F
    have hlog_prod : Real.log (1 / 2 : ℝ) ≤ Real.log (∏ p ∈ F, twinFactor p) :=
      Real.log_le_log (by norm_num) hprod
    rwa [Real.log_prod (fun p _ => (twinFactor_pos p).ne')] at hlog_prod
  calc
    (1 / 2 : ℝ) = Real.exp (Real.log (1 / 2 : ℝ)) := (Real.exp_log (by norm_num)).symm
    _ ≤ Real.exp (∑' p : Nat.Primes, Real.log (twinFactor p)) := Real.exp_le_exp.mpr hle

lemma oddEuler_ge_one (M : ℕ) : 1 ≤ oddEuler M := by
  unfold oddEuler
  refine one_le_prod_real _ _ fun p hp => ?_
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  rw [one_le_div (by linarith)]
  linarith

lemma oddEuler_pos (M : ℕ) : 0 < oddEuler M :=
  lt_of_lt_of_le zero_lt_one (oddEuler_ge_one M)

lemma oddEuler_le_mul (N r : ℕ) (hN : N ≠ 0) (hr : r ≠ 0) :
    oddEuler (N * r) ≤ oddEuler N * oddEuler r := by
  classical
  unfold oddEuler
  let sN := N.primeFactors.filter (fun p => 2 < p)
  let sr := r.primeFactors.filter (fun p => 2 < p)
  have hsub : (N * r).primeFactors.filter (fun p => 2 < p) ⊆ sN ∪ sr := by
    intro p hp
    rw [Finset.mem_filter, Nat.primeFactors_mul hN hr, Finset.mem_union] at hp
    rw [Finset.mem_union]
    rcases hp.1 with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨h1, hp.2⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨h2, hp.2⟩)
  have hge1 : ∀ p ∈ sN ∪ sr, (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    intro p hp
    have hp2 : (2 : ℝ) < (p : ℝ) := by
      rcases Finset.mem_union.mp hp with h | h <;> exact_mod_cast (Finset.mem_filter.mp h).2
    rw [one_le_div (by linarith)]
    linarith
  have h1 : ∏ p ∈ (N * r).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
      ∏ p ∈ sN ∪ sr, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    prod_le_prod_of_subset_one_le_real hsub _ hge1
  have h2 : ∏ p ∈ sN ∪ sr, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
      (∏ p ∈ sN, ((p : ℝ) - 1) / ((p : ℝ) - 2)) * (∏ p ∈ sr, ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    have hmul := Finset.prod_union_inter (s₁ := sN) (s₂ := sr)
      (f := fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2))
    have hinter : (1 : ℝ) ≤ ∏ p ∈ sN ∩ sr, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
      one_le_prod_real _ _ (fun p hp => hge1 p (Finset.mem_union_left _ (Finset.mem_inter.mp hp).1))
    have hunion_nn : (0 : ℝ) ≤ ∏ p ∈ sN ∪ sr, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
      Finset.prod_nonneg (fun p hp => le_trans zero_le_one (hge1 p hp))
    nlinarith
  exact h1.trans h2

lemma card_primeFactors_le_length (r : ℕ) :
    r.primeFactors.card ≤ r.primeFactorsList.length := by
  classical
  have hsub : r.primeFactors ⊆ r.primeFactorsList.toFinset := by
    intro p hp
    rw [List.mem_toFinset]
    have h1 := Nat.mem_primeFactors.mp hp
    exact (Nat.mem_primeFactorsList h1.2.2).mpr ⟨h1.1, h1.2.1⟩
  exact (Finset.card_le_card hsub).trans (List.toFinset_card_le _)

lemma oddEuler_le_two_pow (r : ℕ) :
    oddEuler r ≤ (2 : ℝ) ^ r.primeFactorsList.length := by
  unfold oddEuler
  have hcard : (r.primeFactors.filter (fun p => 2 < p)).card ≤ r.primeFactorsList.length :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_primeFactors_le_length r)
  calc
    ∏ p ∈ r.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        ≤ ∏ _p ∈ r.primeFactors.filter (fun p => 2 < p), (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
          · have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
            exact div_nonneg (by linarith) (by linarith)
          · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
              have : 3 ≤ p := (Finset.mem_filter.mp hp).2
              exact_mod_cast this
            rw [div_le_iff₀ (by linarith)]
            linarith
    _ = (2 : ℝ) ^ (r.primeFactors.filter (fun p => 2 < p)).card := by rw [Finset.prod_const]
    _ ≤ (2 : ℝ) ^ r.primeFactorsList.length := pow_le_pow_right₀ (by norm_num) hcard

lemma oddEuler_le_Sfun (N : ℕ) : oddEuler N ≤ Sfun N := by
  unfold Sfun
  have h1 : (1 : ℝ) ≤ 2 * twinConst := by linarith [twinConst_ge_half]
  have h2 : 0 ≤ oddEuler N := (oddEuler_pos N).le
  nlinarith

lemma one_le_Sfun (N : ℕ) : 1 ≤ Sfun N :=
  (oddEuler_ge_one N).trans (oddEuler_le_Sfun N)

/-! ## Section 2: Moebius hinge pairing bound -/

noncomputable def Dfun (N n : ℕ) (z : ℝ) : ℝ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
    max 0 (z - Real.log d / Real.log N)

private lemma abs_max_zero_sub_le {u h : ℝ} (hh : 0 ≤ h) :
    |max 0 u - max 0 (u - h)| ≤ h := by
  rw [abs_le]
  constructor
  · have : max 0 (u - h) ≤ max 0 u := max_le_max_left 0 (by linarith)
    linarith
  · rcases le_total u 0 with hu | hu
    · rw [max_eq_left hu, max_eq_left (by linarith : u - h ≤ 0)]
      linarith
    · rw [max_eq_right hu]
      have : u - h ≤ max 0 (u - h) := le_max_right _ _
      linarith

lemma prime_dvd_finset_prod {p : ℕ} (hp : Nat.Prime p) (s : Finset ℕ) :
    p ∣ ∏ q ∈ s, q → ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro h
    simp only [Finset.prod_empty] at h
    exact absurd (Nat.le_of_dvd (by norm_num) h) (by have := hp.two_le; omega)
  | insert a t hat ih =>
    intro h
    rw [Finset.prod_insert hat] at h
    rcases hp.dvd_mul.mp h with ha | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · rcases ih ht with ⟨q, hqt, hpq⟩
      exact ⟨q, Finset.mem_insert_of_mem hqt, hpq⟩

lemma prod_primes_dvd_of_all_dvd {m : ℕ} (s : Finset ℕ)
    (hpr : ∀ p ∈ s, Nat.Prime p) (hdvd : ∀ p ∈ s, p ∣ m) :
    (∏ p ∈ s, p) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha_pr := hpr a (Finset.mem_insert_self a t)
    have hcop : Nat.Coprime a (∏ p ∈ t, p) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes ha_pr (hpr q (Finset.mem_insert_of_mem hq))).mpr (fun heq => hat (heq ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a t))
      (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

lemma squarefree_and_moebius_prod_primes (A : Finset ℕ)
    (hpr : ∀ p ∈ A, Nat.Prime p) :
    Squarefree (∏ p ∈ A, p) ∧ (ArithmeticFunction.moebius (∏ p ∈ A, p) : ℝ) = (-1 : ℝ) ^ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp
  | insert a t hat ih =>
    have ha_pr := hpr a (Finset.mem_insert_self a t)
    have ht := ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ t, p) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes ha_pr (hpr q (Finset.mem_insert_of_mem hq))).mpr (fun heq => hat (heq ▸ hq))
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨ha_pr.squarefree, ht.1⟩, ?_⟩
    have hmul := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    rw [hmul, Int.cast_mul, ht.2, ArithmeticFunction.moebius_apply_prime ha_pr]
    push_cast
    ring

private lemma Dfun_eq_sum_powerset (N n : ℕ) (hn : n ≠ 0) (z : ℝ) :
    Dfun N n z = ∑ A ∈ n.primeFactors.powerset,
      ((-1 : ℝ) ^ A.card) * max 0 (z - Real.log ((∏ p ∈ A, p : ℕ) : ℝ) / Real.log N) := by
  classical
  unfold Dfun
  have hfilt : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        max 0 (z - Real.log d / Real.log N) =
      ∑ d ∈ n.divisors.filter Squarefree, (ArithmeticFunction.moebius d : ℝ) *
        max 0 (z - Real.log d / Real.log N) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro d hd hnd
    have hnsq : ¬ Squarefree d := fun hs => hnd (Finset.mem_filter.mpr ⟨hd, hs⟩)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    simp
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun A _ => ∏ p ∈ A, p) ?_ ?_ ?_ ?_
  · intro A hA
    have hsub : A ⊆ n.primeFactors := Finset.mem_powerset.mp hA
    have hpr : ∀ p ∈ A, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    have hdvd : (∏ p ∈ A, p) ∣ n :=
      prod_primes_dvd_of_all_dvd A hpr (fun p hp => Nat.dvd_of_mem_primeFactors (hsub hp))
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn⟩,
      (squarefree_and_moebius_prod_primes A hpr).1⟩
  · intro A hA B hB hEq
    have hsubA : A ⊆ n.primeFactors := Finset.mem_powerset.mp hA
    have hsubB : B ⊆ n.primeFactors := Finset.mem_powerset.mp hB
    have hprA : ∀ p ∈ A, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsubA hp)
    have hprB : ∀ p ∈ B, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsubB hp)
    ext p
    constructor
    · intro hp
      have hd : p ∣ ∏ q ∈ B, q := hEq ▸ Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod (hprA p hp) B hd
      exact ((Nat.prime_dvd_prime_iff_eq (hprA p hp) (hprB q hq)).mp hpq) ▸ hq
    · intro hp
      have hd : p ∣ ∏ q ∈ A, q := hEq.symm ▸ Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod (hprB p hp) A hd
      exact ((Nat.prime_dvd_prime_iff_eq (hprB p hp) (hprA q hq)).mp hpq) ▸ hq
  · intro d hd
    obtain ⟨hdv, hsq⟩ := Finset.mem_filter.mp hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hdv).1
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdn hn), ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hsq
  · intro A hA
    have hsub : A ⊆ n.primeFactors := Finset.mem_powerset.mp hA
    have hpr : ∀ p ∈ A, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    rw [(squarefree_and_moebius_prod_primes A hpr).2]

lemma abs_Dfun_le {N n K : ℕ} (hN : 2 ≤ N) (hn : 2 ≤ n) (hK : n.primeFactorsList.length ≤ K)
    (z : ℝ) :
    |Dfun N n z| ≤ (2 : ℝ) ^ (K - 1) * (Real.log (n.minFac : ℝ) / Real.log (N : ℝ)) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hNpos : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let s : ℕ := n.minFac
  have hs_pr : Nat.Prime s := Nat.minFac_prime (by omega)
  have hs_mem : s ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hs_pr, Nat.minFac_dvd n, hn0⟩
  let P' : Finset ℕ := n.primeFactors.erase s
  have hs_not : s ∉ P' := Finset.notMem_erase s n.primeFactors
  have hP_eq : n.primeFactors = insert s P' := (Finset.insert_erase hs_mem).symm
  rw [Dfun_eq_sum_powerset N n hn0 z, hP_eq, Finset.powerset_insert]
  have hdisj : Disjoint P'.powerset (P'.powerset.image (insert s)) := by
    rw [Finset.disjoint_left]
    intro A hA hA'
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA'
    exact hs_not (Finset.mem_powerset.mp hA (Finset.mem_insert_self s B))
  rw [Finset.sum_union hdisj]
  have hinj_ins : Set.InjOn (insert s) (↑P'.powerset : Set (Finset ℕ)) := by
    intro A hA B hB hEq
    have hsA : s ∉ A := fun h => hs_not (Finset.mem_powerset.mp hA h)
    have hsB : s ∉ B := fun h => hs_not (Finset.mem_powerset.mp hB h)
    have := congrArg (fun X => Finset.erase X s) hEq
    simpa [Finset.erase_insert hsA, Finset.erase_insert hsB] using this
  rw [Finset.sum_image hinj_ins, ← Finset.sum_add_distrib]
  have hpair_le : ∀ A ∈ P'.powerset,
      |((-1 : ℝ) ^ A.card) * max 0 (z - Real.log ((∏ p ∈ A, p : ℕ) : ℝ) / Real.log N) +
        ((-1 : ℝ) ^ (insert s A).card) * max 0 (z - Real.log ((∏ p ∈ insert s A, p : ℕ) : ℝ) / Real.log N)| ≤
        Real.log (s : ℝ) / Real.log (N : ℝ) := by
    intro A hA
    have hsA : s ∉ A := fun h => hs_not (Finset.mem_powerset.mp hA h)
    have hprA : ∀ p ∈ A, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_powerset.mp hA hp))
    have hd0_pos : (0 : ℝ) < ((∏ p ∈ A, p : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos (fun p hp => (hprA p hp).pos)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pr.pos
    rw [Finset.card_insert_of_notMem hsA, Finset.prod_insert hsA, Nat.cast_mul,
      Real.log_mul hs_pos.ne' hd0_pos.ne']
    have hsign : (-1 : ℝ) ^ (A.card + 1) = -((-1 : ℝ) ^ A.card) := by ring
    rw [hsign]
    have hcomb : ((-1 : ℝ) ^ A.card) * max 0 (z - Real.log ((∏ p ∈ A, p : ℕ) : ℝ) / Real.log N) +
        -((-1 : ℝ) ^ A.card) * max 0 (z - (Real.log (s : ℝ) + Real.log ((∏ p ∈ A, p : ℕ) : ℝ)) / Real.log N) =
        ((-1 : ℝ) ^ A.card) * (max 0 (z - Real.log ((∏ p ∈ A, p : ℕ) : ℝ) / Real.log N) -
          max 0 ((z - Real.log ((∏ p ∈ A, p : ℕ) : ℝ) / Real.log N) - Real.log (s : ℝ) / Real.log N)) := by
      ring
    rw [hcomb, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hh_nn : 0 ≤ Real.log (s : ℝ) / Real.log (N : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hs_pr.one_lt.le)) hNpos.le
    exact abs_max_zero_sub_le hh_nn
  have hcardP' : P'.card ≤ K - 1 := by
    have h1 : P'.card + 1 = n.primeFactors.card := by
      rw [hP_eq, Finset.card_insert_of_notMem hs_not]
    have h2 : n.primeFactors.card ≤ K := (card_primeFactors_le_length n).trans hK
    omega
  calc
    |∑ A ∈ P'.powerset, _| ≤ ∑ A ∈ P'.powerset, (Real.log (s : ℝ) / Real.log (N : ℝ)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpair_le)
    _ = (P'.powerset.card : ℝ) * (Real.log (s : ℝ) / Real.log (N : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 : ℝ) ^ P'.card * (Real.log (s : ℝ) / Real.log (N : ℝ)) := by
      rw [Finset.card_powerset]; push_cast; rfl
    _ ≤ (2 : ℝ) ^ (K - 1) * (Real.log (s : ℝ) / Real.log (N : ℝ)) := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcardP') ?_
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hs_pr.one_lt.le)) hNpos.le

/-! ## Section 3: Elementary Chebyshev and Mertens upper bounds -/

private lemma prime_pow_div_dvd_factorial {p : ℕ} (_hp : Nat.Prime p) (n : ℕ) :
    p ^ (n / p) ∣ n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.succ_div]
    split_ifs with hd
    · rw [pow_succ, mul_comm (n + 1)]
      exact mul_dvd_mul ih hd
    · rw [add_zero]
      exact dvd_mul_of_dvd_right ih (n + 1)

private lemma prod_prime_pow_dvd_of_all_dvd {m : ℕ} (s : Finset ℕ) (e : ℕ → ℕ)
    (hpr : ∀ p ∈ s, Nat.Prime p) (hdvd : ∀ p ∈ s, p ^ e p ∣ m) :
    (∏ p ∈ s, p ^ e p) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha_pr := hpr a (Finset.mem_insert_self a t)
    have hcop : Nat.Coprime (a ^ e a) (∏ p ∈ t, p ^ e p) :=
      Nat.Coprime.prod_right fun q hq =>
        ((Nat.coprime_primes ha_pr (hpr q (Finset.mem_insert_of_mem hq))).mpr
          (fun heq => hat (heq ▸ hq))).pow _ _
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a t))
      (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

lemma sum_log_div_prime_le (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  classical
  let P := (Finset.Icc 1 n).filter Nat.Prime
  have hprP : ∀ p ∈ P, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have hdiv_prod : (∏ p ∈ P, p ^ (n / p)) ∣ n.factorial :=
    prod_prime_pow_dvd_of_all_dvd P (fun p => n / p) hprP
      (fun p hp => prime_pow_div_dvd_factorial (hprP p hp) n)
  have hle_fac : ∏ p ∈ P, p ^ (n / p) ≤ n ^ n :=
    (Nat.le_of_dvd (Nat.factorial_pos n) hdiv_prod).trans (Nat.factorial_le_pow n)
  have hle_facR : ((∏ p ∈ P, p ^ (n / p) : ℕ) : ℝ) ≤ ((n ^ n : ℕ) : ℝ) := by exact_mod_cast hle_fac
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ P, p ^ (n / p) : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => pow_pos (hprP p hp).pos _)
  have hlog := Real.log_le_log hprod_pos hle_facR
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
    exact_mod_cast (pow_pos (hprP p hp).pos _).ne')] at hlog
  simp only [Nat.cast_pow, Real.log_pow] at hlog
  have hstep : ((n : ℝ) / 2) * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤
      ∑ p ∈ P, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp := hprP p hp
    have hpn : p ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hq1 : 1 ≤ n / p := Nat.div_pos hpn hpp.pos
    have hlt : n < (n / p + 1) * p := by
      have := Nat.mod_lt n hpp.pos
      have := Nat.div_add_mod n p
      nlinarith
    have hle2 : n ≤ 2 * (n / p) * p := by nlinarith
    have hle2R : (n : ℝ) ≤ 2 * ((n / p : ℕ) : ℝ) * (p : ℝ) := by exact_mod_cast hle2
    have hqR : (n : ℝ) / (2 * (p : ℝ)) ≤ ((n / p : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    calc
      (n : ℝ) / 2 * (Real.log (p : ℝ) / (p : ℝ))
          = ((n : ℝ) / (2 * (p : ℝ))) * Real.log (p : ℝ) := by ring
      _ ≤ ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hqR hlog_nn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  nlinarith

lemma sum_log_div_prime_le_real (x : ℝ) (hx : 1 ≤ x) :
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log x := by
  by_cases h2 : 2 ≤ ⌊x⌋₊
  · have h1 := sum_log_div_prime_le ⌊x⌋₊ h2
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hlog : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊x⌋₊)) hfl
    linarith
  · have hemp : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hle⟩, hpr⟩
      have := hpr.two_le
      omega
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (Real.log_nonneg hx)

lemma sum_inv_prime_Icc_le {s N : ℕ} (hs : 2 ≤ s) (hsN : s ≤ N) :
    ∑ p ∈ (Finset.Icc s N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      4 + 8 * Real.log (Real.log (N : ℝ) / Real.log (s : ℝ)) := by
  classical
  have hs_pos : (0 : ℝ) < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s))
  have hN_pos : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hratio_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log (s : ℝ) := by
    rw [one_le_div hs_pos]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < s)) (by exact_mod_cast hsN)
  set T : ℕ := ⌊Real.log (Real.log (N : ℝ) / Real.log (s : ℝ)) / Real.log 2⌋₊ + 1
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2T_gt : Real.log (N : ℝ) / Real.log (s : ℝ) < (2 : ℝ) ^ T := by
    have hlt : Real.log (Real.log (N : ℝ) / Real.log (s : ℝ)) / Real.log 2 < (T : ℝ) := by
      dsimp only [T]
      push_cast
      exact Nat.lt_floor_add_one _
    have hmul : Real.log (Real.log (N : ℝ) / Real.log (s : ℝ)) < (T : ℝ) * Real.log 2 :=
      (div_lt_iff₀ hlog2_pos).mp hlt
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one hratio_ge1)] at hexp
    have hpow : Real.exp ((T : ℝ) * Real.log 2) = (2 : ℝ) ^ T := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
    rwa [hpow] at hexp
  have hN_lt_pow : N < s ^ (2 ^ T) := by
    have h1 : Real.log (N : ℝ) < ((2 : ℝ) ^ T) * Real.log (s : ℝ) :=
      (div_lt_iff₀ hs_pos).mp h2T_gt
    have h2 : Real.log (N : ℝ) < Real.log ((s ^ (2 ^ T) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      exact h1
    have h3 : (N : ℝ) < ((s ^ (2 ^ T) : ℕ) : ℝ) :=
      (Real.log_lt_log_iff (by exact_mod_cast (by omega : 0 < N))
        (by exact_mod_cast pow_pos (by omega : 0 < s) _)).mp h2
    exact_mod_cast h3
  let B : ℕ → Finset ℕ := fun i => (Finset.Ico (s ^ (2 ^ i)) (s ^ (2 ^ (i + 1)))).filter Nat.Prime
  have hcover : (Finset.Icc s N).filter Nat.Prime ⊆ (Finset.range T).biUnion B := by
    intro p hp
    obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hps, hpN⟩ := Finset.mem_Icc.mp hpI
    have hex : ∃ i < T, p < s ^ (2 ^ (i + 1)) := by
      refine ⟨T - 1, by omega, ?_⟩
      rw [show T - 1 + 1 = T by omega]
      exact lt_of_le_of_lt hpN hN_lt_pow
    set i := Nat.find hex with hi_def
    have hi_spec : i < T ∧ p < s ^ (2 ^ (i + 1)) := Nat.find_spec hex
    have hi_low : s ^ (2 ^ i) ≤ p := by
      rcases eq_or_ne i 0 with hi0 | hi0
      · rw [hi0]; simpa using hps
      · have hjlt : i - 1 < Nat.find hex := by omega
        have hnot := Nat.find_min hex hjlt
        have hjT : i - 1 < T := by omega
        have hge : ¬ p < s ^ (2 ^ (i - 1 + 1)) := fun hlt => hnot ⟨hjT, hlt⟩
        rw [show i - 1 + 1 = i by omega] at hge
        omega
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi_spec.1,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi_low, hi_spec.2⟩, hpr⟩⟩
  have hblock : ∀ i ∈ Finset.range T, ∑ p ∈ B i, (1 : ℝ) / (p : ℝ) ≤ 4 := by
    intro i _
    have hbound1 : ∑ p ∈ B i, (1 : ℝ) / (p : ℝ) ≤
        (1 / (((2 : ℝ) ^ i) * Real.log (s : ℝ))) * ∑ p ∈ B i, Real.log (p : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hge : s ^ (2 ^ i) ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
      have hlog_ge : ((2 : ℝ) ^ i) * Real.log (s : ℝ) ≤ Real.log (p : ℝ) := by
        have h1 : Real.log ((s ^ (2 ^ i) : ℕ) : ℝ) ≤ Real.log (p : ℝ) :=
          Real.log_le_log (by exact_mod_cast pow_pos (by omega : 0 < s) _) (by exact_mod_cast hge)
        rw [Nat.cast_pow, Real.log_pow] at h1
        simpa using h1
      have hden_pos : (0 : ℝ) < ((2 : ℝ) ^ i) * Real.log (s : ℝ) := by positivity
      calc
        (1 : ℝ) / (p : ℝ)
            = (1 / (((2 : ℝ) ^ i) * Real.log (s : ℝ))) * ((((2 : ℝ) ^ i) * Real.log (s : ℝ)) / (p : ℝ)) := by
              field_simp
        _ ≤ (1 / (((2 : ℝ) ^ i) * Real.log (s : ℝ))) * (Real.log (p : ℝ) / (p : ℝ)) := by
              gcongr
    have hsub_i : B i ⊆ (Finset.Icc 1 (s ^ (2 ^ (i + 1)))).filter Nat.Prime := by
      intro p hp
      obtain ⟨hI, hpr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, (Finset.mem_Ico.mp hI).2.le⟩, hpr⟩
    have hge2 : 2 ≤ s ^ (2 ^ (i + 1)) := by
      calc 2 ≤ s := hs
        _ = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ (2 ^ (i + 1)) := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by norm_num))
    have hcheb : ∑ p ∈ B i, Real.log (p : ℝ) / (p : ℝ) ≤
        2 * Real.log ((s ^ (2 ^ (i + 1)) : ℕ) : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_i fun p hp _ => ?_).trans
        (sum_log_div_prime_le _ hge2)
      have hpr := (Finset.mem_filter.mp hp).2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))
        (by exact_mod_cast hpr.pos.le)
    have hlog_pow : Real.log ((s ^ (2 ^ (i + 1)) : ℕ) : ℝ) =
        2 * ((2 : ℝ) ^ i) * Real.log (s : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow, pow_succ]
      push_cast
      ring
    have hden_pos : (0 : ℝ) < ((2 : ℝ) ^ i) * Real.log (s : ℝ) := by positivity
    calc
      ∑ p ∈ B i, (1 : ℝ) / (p : ℝ)
          ≤ (1 / (((2 : ℝ) ^ i) * Real.log (s : ℝ))) * (2 * Real.log ((s ^ (2 ^ (i + 1)) : ℕ) : ℝ)) :=
            hbound1.trans (mul_le_mul_of_nonneg_left hcheb (by positivity))
      _ = 4 := by
            rw [hlog_pow]
            field_simp
            ring
  have hsum_bi : ∑ p ∈ (Finset.Icc s N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ i ∈ Finset.range T, ∑ p ∈ B i, (1 : ℝ) / (p : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcover fun p _ _ => by positivity).trans ?_
    exact sum_biUnion_le_real _ _ _ (fun _ _ _ _ => by positivity)
  have hsum_4T : ∑ i ∈ Finset.range T, ∑ p ∈ B i, (1 : ℝ) / (p : ℝ) ≤ 4 * (T : ℝ) := by
    calc
      ∑ i ∈ Finset.range T, ∑ p ∈ B i, (1 : ℝ) / (p : ℝ)
          ≤ ∑ _i ∈ Finset.range T, (4 : ℝ) := Finset.sum_le_sum hblock
      _ = 4 * (T : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hT_le : (T : ℝ) ≤ 1 + 2 * Real.log (Real.log (N : ℝ) / Real.log (s : ℝ)) := by
    dsimp only [T]
    push_cast
    have hfl : (⌊Real.log (Real.log (N : ℝ) / Real.log (s : ℝ)) / Real.log 2⌋₊ : ℝ) ≤
        Real.log (Real.log (N : ℝ) / Real.log (s : ℝ)) / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hratio_ge1) hlog2_pos.le)
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hdiv : Real.log (Real.log (N : ℝ) / Real.log (s : ℝ)) / Real.log 2 ≤
        2 * Real.log (Real.log (N : ℝ) / Real.log (s : ℝ)) := by
      rw [div_le_iff₀ hlog2_pos]
      have hnn := Real.log_nonneg hratio_ge1
      nlinarith
    linarith
  linarith

private lemma sum_poly_div_two_pow_le (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ J : ℕ, ∑ j ∈ Finset.range J, ((j : ℝ) + 2) ^ m / (2 : ℝ) ^ j ≤ B := by
  have hsumm : Summable (fun j : ℕ => ((j : ℝ) + 2) ^ m / (2 : ℝ) ^ j) := by
    have h1 : Summable (fun k : ℕ => (k : ℝ) ^ m * ((1 / 2 : ℝ) ^ k)) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one m (r := (1 / 2 : ℝ)) (by norm_num)
    have h2 : Summable (fun j : ℕ => ((j + 2 : ℕ) : ℝ) ^ m * ((1 / 2 : ℝ) ^ (j + 2))) :=
      (summable_nat_add_iff 2).mpr h1
    have h3 : Summable (fun j : ℕ => 4 * (((j + 2 : ℕ) : ℝ) ^ m * ((1 / 2 : ℝ) ^ (j + 2)))) :=
      h2.mul_left 4
    refine h3.congr fun j => ?_
    push_cast
    rw [pow_add, one_div_pow, one_div_pow]
    field_simp
    ring
  refine ⟨(∑' j : ℕ, ((j : ℝ) + 2) ^ m / (2 : ℝ) ^ j) + 1, ?_, ?_⟩
  · have hnn : 0 ≤ ∑' j : ℕ, ((j : ℝ) + 2) ^ m / (2 : ℝ) ^ j :=
      tsum_nonneg fun j => by positivity
    linarith
  · intro J
    have hle := hsumm.sum_le_tsum (Finset.range J) (fun j _ => by positivity)
    linarith

private lemma sum_inv_fixed_omega_le (s N m : ℕ) :
    ∑ u ∈ (Finset.Icc 1 N).filter (fun u => u.primeFactorsList.length = m ∧ ∀ p ∈ u.primeFactors, s ≤ p),
      (1 : ℝ) / (u : ℝ) ≤
      (∑ p ∈ (Finset.Icc s N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ m := by
  classical
  let P := (Finset.Icc s N).filter Nat.Prime
  induction m with
  | zero =>
    rw [pow_zero]
    have hsub : (Finset.Icc 1 N).filter
        (fun u => u.primeFactorsList.length = 0 ∧ ∀ p ∈ u.primeFactors, s ≤ p) ⊆ {1} := by
      intro u hu
      rw [Finset.mem_singleton]
      obtain ⟨hI, hlen, _⟩ := Finset.mem_filter.mp hu
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hI).1
      have hnil : u.primeFactorsList = [] := List.eq_nil_of_length_eq_zero hlen
      have hprod := Nat.prod_primeFactorsList (by omega : u ≠ 0)
      rw [hnil, List.prod_nil] at hprod
      exact hprod.symm
    calc
      ∑ u ∈ (Finset.Icc 1 N).filter
          (fun u => u.primeFactorsList.length = 0 ∧ ∀ p ∈ u.primeFactors, s ≤ p), (1 : ℝ) / (u : ℝ)
          ≤ ∑ u ∈ ({1} : Finset ℕ), (1 : ℝ) / (u : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | succ m ih =>
    let Um := (Finset.Icc 1 N).filter
      (fun u => u.primeFactorsList.length = m ∧ ∀ p ∈ u.primeFactors, s ≤ p)
    let Um1 := (Finset.Icc 1 N).filter
      (fun u => u.primeFactorsList.length = m + 1 ∧ ∀ p ∈ u.primeFactors, s ≤ p)
    let split : ℕ → ℕ × ℕ := fun u => (u.minFac, u / u.minFac)
    have hmaps : ∀ u ∈ Um1, split u ∈ P ×ˢ Um := by
      intro u hu
      obtain ⟨hI, hlen, hge⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu1, huN⟩ := Finset.mem_Icc.mp hI
      have hu2 : 2 ≤ u := by
        by_contra hlt
        have hu_eq1 : u = 1 := by omega
        subst hu_eq1
        simp at hlen
      have hp_pr : Nat.Prime u.minFac := Nat.minFac_prime (by omega)
      have hp_dvd : u.minFac ∣ u := Nat.minFac_dvd u
      have hp_mem : u.minFac ∈ u.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩
      have hp_ge_s : s ≤ u.minFac := hge u.minFac hp_mem
      have hp_le_N : u.minFac ≤ N := (Nat.le_of_dvd (by omega) hp_dvd).trans huN
      have hq_mul : u.minFac * (u / u.minFac) = u := Nat.mul_div_cancel' hp_dvd
      have hq_pos : 1 ≤ u / u.minFac := by
        exact Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_pr.pos
      have hq_le_N : u / u.minFac ≤ N := (Nat.div_le_self u u.minFac).trans huN
      have hq_len : (u / u.minFac).primeFactorsList.length = m := by
        have hperm := Nat.perm_primeFactorsList_mul hp_pr.ne_zero (by omega : u / u.minFac ≠ 0)
        rw [hq_mul] at hperm
        have hlen_eq := hperm.length_eq
        rw [List.length_append, Nat.primeFactorsList_prime hp_pr, List.length_singleton] at hlen_eq
        omega
      have hq_ge : ∀ q ∈ (u / u.minFac).primeFactors, s ≤ q := by
        intro q hq
        refine hge q (Nat.primeFactors_mono ?_ (by omega : u ≠ 0) hq)
        exact ⟨u.minFac, by rw [mul_comm, hq_mul]⟩
      exact Finset.mem_product.mpr ⟨
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_ge_s, hp_le_N⟩, hp_pr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pos, hq_le_N⟩, hq_len, hq_ge⟩⟩
    have hinj : Set.InjOn split (↑Um1 : Set ℕ) := by
      intro u hu v hv heq
      have h1 : u.minFac = v.minFac := congrArg Prod.fst heq
      have h2 : u / u.minFac = v / v.minFac := congrArg Prod.snd heq
      calc
        u = u.minFac * (u / u.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd u)).symm
        _ = v.minFac * (v / v.minFac) := by rw [h2, h1]
        _ = v := Nat.mul_div_cancel' (Nat.minFac_dvd v)
    have hsum_img : ∑ u ∈ Um1, (1 : ℝ) / (u : ℝ) =
        ∑ x ∈ Um1.image split, (1 : ℝ) / (x.1 : ℝ) * ((1 : ℝ) / (x.2 : ℝ)) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hmul : (u : ℝ) = (u.minFac : ℝ) * ((u / u.minFac : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.minFac_dvd u)).symm
      rw [hmul]
      ring
    have hsub_img : Um1.image split ⊆ P ×ˢ Um := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact hmaps u hu
    calc
      ∑ u ∈ Um1, (1 : ℝ) / (u : ℝ)
          = ∑ x ∈ Um1.image split, (1 : ℝ) / (x.1 : ℝ) * ((1 : ℝ) / (x.2 : ℝ)) := hsum_img
      _ ≤ ∑ x ∈ P ×ˢ Um, (1 : ℝ) / (x.1 : ℝ) * ((1 : ℝ) / (x.2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity)
      _ = (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ u ∈ Um, (1 : ℝ) / (u : ℝ)) := by
            rw [Finset.sum_product, Finset.sum_comm]
            simp only [Finset.sum_mul, Finset.mul_sum]
      _ ≤ (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ m := by
            exact mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => by positivity)
      _ = (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (m + 1) := by rw [pow_succ']

lemma sum_r_weight_le (K : ℕ) (hK : 2 ≤ K) :
    ∃ Cr : ℝ, 0 < Cr ∧ ∀ (N : ℕ) (ρ : ℝ), 4 ≤ N → 0 < ρ → ρ ≤ (1 / 100 : ℝ) →
      ∑ r ∈ (Finset.Icc 2 N).filter
          (fun r => r.primeFactorsList.length ≤ K - 1 ∧ (r.minFac : ℝ) ≤ (N : ℝ) ^ ρ),
        Real.log (r.minFac : ℝ) / (r : ℝ) ≤
        Cr * ρ * Real.log (N : ℝ) * (1 + Real.log (1 / ρ)) ^ (K - 2) := by
  classical
  obtain ⟨B, hBpos, hB⟩ := sum_poly_div_two_pow_le (K - 2)
  refine ⟨2 * ((K : ℝ) - 1) * (8 : ℝ) ^ (K - 2) * B, by
    have : (1 : ℝ) ≤ (K : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    positivity, ?_⟩
  intro N ρ hN hρpos hρle
  have hLpos : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have h1ρ : (1 : ℝ) ≤ 1 + Real.log (1 / ρ) := by
    have hge1 : (1 : ℝ) ≤ 1 / ρ := by rw [one_le_div hρpos]; linarith
    linarith [Real.log_nonneg hge1]
  let R := (Finset.Icc 2 N).filter
    (fun r => r.primeFactorsList.length ≤ K - 1 ∧ (r.minFac : ℝ) ≤ (N : ℝ) ^ ρ)
  let Sset := (Finset.Icc 1 ⌊(N : ℝ) ^ ρ⌋₊).filter Nat.Prime
  have hR_maps : ∀ r ∈ R, r.minFac ∈ Sset := by
    intro r hr
    obtain ⟨hI, _, hmin⟩ := Finset.mem_filter.mp hr
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hI).1
    have hpr : Nat.Prime r.minFac := Nat.minFac_prime (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, Nat.le_floor hmin⟩, hpr⟩
  have hNρ_le_N : (N : ℝ) ^ ρ ≤ (N : ℝ) := by
    calc (N : ℝ) ^ ρ ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
      _ = (N : ℝ) := Real.rpow_one _
  have hfiber_le : ∀ s ∈ Sset,
      ∑ r ∈ R.filter (fun r => r.minFac = s), Real.log (r.minFac : ℝ) / (r : ℝ) ≤
        ((K : ℝ) - 1) * (8 : ℝ) ^ (K - 2) * (Real.log (s : ℝ) / (s : ℝ)) *
          (1 + Real.log (Real.log (N : ℝ) / Real.log (s : ℝ))) ^ (K - 2) := by
    intro s hs
    have hs_pr : Nat.Prime s := (Finset.mem_filter.mp hs).2
    have hs2 : 2 ≤ s := hs_pr.two_le
    have hsN : s ≤ N := by
      have h1 : s ≤ ⌊(N : ℝ) ^ ρ⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
      have h2 : (s : ℝ) ≤ (N : ℝ) ^ ρ := (Nat.le_floor_iff (by positivity)).mp h1
      exact_mod_cast h2.trans hNρ_le_N
    have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pr.pos
    have hlogs_nn : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg (by exact_mod_cast hs_pr.one_lt.le)
    let Uall := (Finset.Icc 1 N).filter
      (fun u => u.primeFactorsList.length ≤ K - 2 ∧ ∀ p ∈ u.primeFactors, s ≤ p)
    have hdiv_maps : ∀ r ∈ R.filter (fun r => r.minFac = s), r / s ∈ Uall := by
      intro r hr
      obtain ⟨hrR, hmin⟩ := Finset.mem_filter.mp hr
      obtain ⟨hI, hlen, _⟩ := Finset.mem_filter.mp hrR
      obtain ⟨hr2, hrN⟩ := Finset.mem_Icc.mp hI
      have hsdvd : s ∣ r := hmin ▸ Nat.minFac_dvd r
      have hmul : s * (r / s) = r := Nat.mul_div_cancel' hsdvd
      have hqpos : 1 ≤ r / s :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hsdvd) hs_pr.pos
      have hqN : r / s ≤ N := (Nat.div_le_self r s).trans hrN
      have hqlen : (r / s).primeFactorsList.length ≤ K - 2 := by
        have hperm := Nat.perm_primeFactorsList_mul hs_pr.ne_zero (by omega : r / s ≠ 0)
        rw [hmul] at hperm
        have hle := hperm.length_eq
        rw [List.length_append, Nat.primeFactorsList_prime hs_pr, List.length_singleton] at hle
        omega
      have hqge : ∀ p ∈ (r / s).primeFactors, s ≤ p := by
        intro p hp
        have hp_r : p ∈ r.primeFactors :=
          Nat.primeFactors_mono ⟨s, by rw [mul_comm, hmul]⟩ (by omega) hp
        have hp_pr := Nat.prime_of_mem_primeFactors hp_r
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp_r
        exact hmin ▸ Nat.minFac_le_of_dvd hp_pr.two_le hp_dvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqpos, hqN⟩, hqlen, hqge⟩
    have hinj : Set.InjOn (fun r => r / s) (↑(R.filter (fun r => r.minFac = s)) : Set ℕ) := by
      intro r1 hr1 r2 hr2 heq
      have h1 : s ∣ r1 := (Finset.mem_filter.mp hr1).2 ▸ Nat.minFac_dvd r1
      have h2 : s ∣ r2 := (Finset.mem_filter.mp hr2).2 ▸ Nat.minFac_dvd r2
      have heq' : r1 / s = r2 / s := heq
      calc r1 = s * (r1 / s) := (Nat.mul_div_cancel' h1).symm
        _ = s * (r2 / s) := by rw [heq']
        _ = r2 := Nat.mul_div_cancel' h2
    have hstep1 : ∑ r ∈ R.filter (fun r => r.minFac = s), Real.log (r.minFac : ℝ) / (r : ℝ) ≤
        (Real.log (s : ℝ) / (s : ℝ)) * ∑ u ∈ Uall, (1 : ℝ) / (u : ℝ) := by
      have hrew : ∑ r ∈ R.filter (fun r => r.minFac = s), Real.log (r.minFac : ℝ) / (r : ℝ) =
          (Real.log (s : ℝ) / (s : ℝ)) *
            ∑ u ∈ (R.filter (fun r => r.minFac = s)).image (fun r => r / s), (1 : ℝ) / (u : ℝ) := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hmin : r.minFac = s := (Finset.mem_filter.mp hr).2
        have hsdvd : s ∣ r := hmin ▸ Nat.minFac_dvd r
        have hmul : (r : ℝ) = (s : ℝ) * ((r / s : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hsdvd).symm
        rw [hmin, hmul]
        ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hlogs_nn hspos.le)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro u hu
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
      exact hdiv_maps r hr
    have hUall_le : ∑ u ∈ Uall, (1 : ℝ) / (u : ℝ) ≤
        ((K : ℝ) - 1) * (8 : ℝ) ^ (K - 2) *
          (1 + Real.log (Real.log (N : ℝ) / Real.log (s : ℝ))) ^ (K - 2) := by
      let A : ℝ := ∑ p ∈ (Finset.Icc s N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      have hAnn : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
      have hUcover : Uall ⊆ (Finset.range (K - 1)).biUnion (fun m =>
          (Finset.Icc 1 N).filter (fun u => u.primeFactorsList.length = m ∧ ∀ p ∈ u.primeFactors, s ≤ p)) := by
        intro u hu
        obtain ⟨hI, hlen, hge⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_biUnion.mpr ⟨u.primeFactorsList.length, Finset.mem_range.mpr (by omega),
          Finset.mem_filter.mpr ⟨hI, rfl, hge⟩⟩
      have hsum_m : ∑ u ∈ Uall, (1 : ℝ) / (u : ℝ) ≤ ∑ m ∈ Finset.range (K - 1), A ^ m := by
        calc
          ∑ u ∈ Uall, (1 : ℝ) / (u : ℝ)
              ≤ ∑ m ∈ Finset.range (K - 1), ∑ u ∈ (Finset.Icc 1 N).filter
                  (fun u => u.primeFactorsList.length = m ∧ ∀ p ∈ u.primeFactors, s ≤ p),
                  (1 : ℝ) / (u : ℝ) :=
                (Finset.sum_le_sum_of_subset_of_nonneg hUcover fun _ _ _ => by positivity).trans
                  (sum_biUnion_le_real _ _ _ (fun _ _ _ _ => by positivity))
          _ ≤ ∑ m ∈ Finset.range (K - 1), A ^ m :=
                Finset.sum_le_sum fun m _ => sum_inv_fixed_omega_le s N m
      have hAm : ∑ m ∈ Finset.range (K - 1), A ^ m ≤ ((K : ℝ) - 1) * (1 + A) ^ (K - 2) := by
        calc
          ∑ m ∈ Finset.range (K - 1), A ^ m
              ≤ ∑ _m ∈ Finset.range (K - 1), (1 + A) ^ (K - 2) := by
                refine Finset.sum_le_sum fun m hm => ?_
                have hmle : m ≤ K - 2 := by have := Finset.mem_range.mp hm; omega
                calc A ^ m ≤ (1 + A) ^ m := pow_le_pow_left₀ hAnn (by linarith) m
                  _ ≤ (1 + A) ^ (K - 2) := pow_le_pow_right₀ (by linarith) hmle
          _ = ((K - 1 : ℕ) : ℝ) * (1 + A) ^ (K - 2) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = ((K : ℝ) - 1) * (1 + A) ^ (K - 2) := by
                rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      have hA_mert : 1 + A ≤ 8 * (1 + Real.log (Real.log (N : ℝ) / Real.log (s : ℝ))) := by
        have hmert := sum_inv_prime_Icc_le hs2 hsN
        have hratio_nn : 0 ≤ Real.log (Real.log (N : ℝ) / Real.log (s : ℝ)) := by
          refine Real.log_nonneg ?_
          rw [one_le_div (Real.log_pos (by exact_mod_cast (by omega : 1 < s)))]
          exact Real.log_le_log (by exact_mod_cast (by omega : 0 < s)) (by exact_mod_cast hsN)
        linarith
      have hpowA : (1 + A) ^ (K - 2) ≤ (8 : ℝ) ^ (K - 2) *
          (1 + Real.log (Real.log (N : ℝ) / Real.log (s : ℝ))) ^ (K - 2) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by linarith) hA_mert _
      have hK1_nn : (0 : ℝ) ≤ (K : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        linarith
      calc
        ∑ u ∈ Uall, (1 : ℝ) / (u : ℝ) ≤ ((K : ℝ) - 1) * (1 + A) ^ (K - 2) := hsum_m.trans hAm
        _ ≤ ((K : ℝ) - 1) * ((8 : ℝ) ^ (K - 2) *
              (1 + Real.log (Real.log (N : ℝ) / Real.log (s : ℝ))) ^ (K - 2)) :=
            mul_le_mul_of_nonneg_left hpowA hK1_nn
        _ = _ := by ring
    calc
      ∑ r ∈ R.filter (fun r => r.minFac = s), Real.log (r.minFac : ℝ) / (r : ℝ)
          ≤ (Real.log (s : ℝ) / (s : ℝ)) * (((K : ℝ) - 1) * (8 : ℝ) ^ (K - 2) *
              (1 + Real.log (Real.log (N : ℝ) / Real.log (s : ℝ))) ^ (K - 2)) :=
            hstep1.trans (mul_le_mul_of_nonneg_left hUall_le (div_nonneg hlogs_nn hspos.le))
      _ = _ := by ring
  have hsum_R : ∑ r ∈ R, Real.log (r.minFac : ℝ) / (r : ℝ) ≤
      ((K : ℝ) - 1) * (8 : ℝ) ^ (K - 2) *
        ∑ s ∈ Sset, (Real.log (s : ℝ) / (s : ℝ)) *
          (1 + Real.log (Real.log (N : ℝ) / Real.log (s : ℝ))) ^ (K - 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to hR_maps, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    have := hfiber_le s hs
    linarith
  -- Dyadic decomposition on s in Sset: N^(rho / 2^(j+1)) < s <= N^(rho / 2^j)
  set J : ℕ := ⌊Real.log (ρ * Real.log (N : ℝ) / Real.log 2) / Real.log 2⌋₊ + 2
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2J_gt : ρ * Real.log (N : ℝ) / Real.log 2 < (2 : ℝ) ^ J := by
    by_cases hpos : ρ * Real.log (N : ℝ) / Real.log 2 ≤ 1
    · have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ J := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · have hgt1 : 1 < ρ * Real.log (N : ℝ) / Real.log 2 := lt_of_not_ge hpos
      have hlt : Real.log (ρ * Real.log (N : ℝ) / Real.log 2) / Real.log 2 < (J : ℝ) := by
        dsimp only [J]
        push_cast
        have := Nat.lt_floor_add_one (Real.log (ρ * Real.log (N : ℝ) / Real.log 2) / Real.log 2)
        linarith
      have hmul : Real.log (ρ * Real.log (N : ℝ) / Real.log 2) < (J : ℝ) * Real.log 2 :=
        (div_lt_iff₀ hlog2_pos).mp hlt
      have hexp := Real.exp_lt_exp.mpr hmul
      rw [Real.exp_log (by linarith)] at hexp
      have hpow : Real.exp ((J : ℝ) * Real.log 2) = (2 : ℝ) ^ J := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
      rwa [hpow] at hexp
  let Shell : ℕ → Finset ℕ := fun j =>
    Sset.filter (fun s => (N : ℝ) ^ (ρ / (2 : ℝ) ^ (j + 1)) < (s : ℝ) ∧
      (s : ℝ) ≤ (N : ℝ) ^ (ρ / (2 : ℝ) ^ j))
  have hScover : Sset ⊆ (Finset.range J).biUnion Shell := by
    intro s hs
    have hs_pr : Nat.Prime s := (Finset.mem_filter.mp hs).2
    have hs_le : (s : ℝ) ≤ (N : ℝ) ^ ρ :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
    have hlog2_le_logs : Real.log 2 ≤ Real.log (s : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hs_pr.two_le)
    have hex : ∃ j < J, (N : ℝ) ^ (ρ / (2 : ℝ) ^ (j + 1)) < (s : ℝ) := by
      refine ⟨J - 1, by omega, ?_⟩
      rw [show J - 1 + 1 = J by omega]
      have h1 : ρ / (2 : ℝ) ^ J * Real.log (N : ℝ) < Real.log 2 := by
        have h2 := (div_lt_iff₀ hlog2_pos).mp h2J_gt
        have h2J_pos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ h2J_pos]
        linarith
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hlog_lt : Real.log ((N : ℝ) ^ (ρ / (2 : ℝ) ^ J)) < Real.log (s : ℝ) := by
        rw [Real.log_rpow hNpos]
        linarith
      exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos hNpos _) (by exact_mod_cast hs_pr.pos)).mp hlog_lt
    set j := Nat.find hex with hj_def
    have hj_spec : j < J ∧ (N : ℝ) ^ (ρ / (2 : ℝ) ^ (j + 1)) < (s : ℝ) := Nat.find_spec hex
    have hj_up : (s : ℝ) ≤ (N : ℝ) ^ (ρ / (2 : ℝ) ^ j) := by
      rcases eq_or_ne j 0 with hj0 | hj0
      · rw [hj0]; simpa using hs_le
      · have hnot := Nat.find_min hex (show j - 1 < Nat.find hex by omega)
        have hle : ¬ (N : ℝ) ^ (ρ / (2 : ℝ) ^ (j - 1 + 1)) < (s : ℝ) :=
          fun hlt => hnot ⟨by omega, hlt⟩
        rw [show j - 1 + 1 = j by omega] at hle
        exact le_of_not_gt hle
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_spec.1,
      Finset.mem_filter.mpr ⟨hs, hj_spec.2, hj_up⟩⟩
  have hshell_le : ∀ j ∈ Finset.range J,
      ∑ s ∈ Shell j, (Real.log (s : ℝ) / (s : ℝ)) *
          (1 + Real.log (Real.log (N : ℝ) / Real.log (s : ℝ))) ^ (K - 2) ≤
        2 * ρ * Real.log (N : ℝ) * (1 + Real.log (1 / ρ)) ^ (K - 2) *
          (((j : ℝ) + 2) ^ (K - 2) / (2 : ℝ) ^ j) := by
    intro j _
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hterm_bd : ∀ s ∈ Shell j,
        (Real.log (s : ℝ) / (s : ℝ)) *
          (1 + Real.log (Real.log (N : ℝ) / Real.log (s : ℝ))) ^ (K - 2) ≤
        (Real.log (s : ℝ) / (s : ℝ)) *
          (((j : ℝ) + 2) * (1 + Real.log (1 / ρ))) ^ (K - 2) := by
      intro s hs
      obtain ⟨hsS, hlow, _⟩ := Finset.mem_filter.mp hs
      have hs_pr : Nat.Prime s := (Finset.mem_filter.mp hsS).2
      have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast hs_pr.one_lt)
      have hlogs_gt : ρ / (2 : ℝ) ^ (j + 1) * Real.log (N : ℝ) < Real.log (s : ℝ) := by
        have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hNpos _) hlow
        rwa [Real.log_rpow hNpos] at h1
      have hratio_lt : Real.log (N : ℝ) / Real.log (s : ℝ) < (2 : ℝ) ^ (j + 1) / ρ := by
        rw [div_lt_div_iff₀ hlogs_pos hρpos]
        have h2j : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
        have hmul : ρ * Real.log (N : ℝ) / (2 : ℝ) ^ (j + 1) < Real.log (s : ℝ) := by
          simpa [div_mul_eq_mul_div] using hlogs_gt
        have hlt := (div_lt_iff₀ h2j).mp hmul
        linarith
      have hlog_ratio : 1 + Real.log (Real.log (N : ℝ) / Real.log (s : ℝ)) ≤
          ((j : ℝ) + 2) * (1 + Real.log (1 / ρ)) := by
        have h1 : Real.log (Real.log (N : ℝ) / Real.log (s : ℝ)) ≤
            Real.log ((2 : ℝ) ^ (j + 1) / ρ) :=
          (Real.log_lt_log (div_pos hLpos hlogs_pos) hratio_lt).le
        have h2 : Real.log ((2 : ℝ) ^ (j + 1) / ρ) =
            ((j : ℝ) + 1) * Real.log 2 + Real.log (1 / ρ) := by
          rw [show (2 : ℝ) ^ (j + 1) / ρ = (2 : ℝ) ^ (j + 1) * (1 / ρ) by ring,
            Real.log_mul (by positivity) (by positivity), Real.log_pow]
          push_cast
          ring
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          have := Real.log_two_lt_d9
          linarith
        have hj1_nn : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
        have hlog1ρ_nn : 0 ≤ Real.log (1 / ρ) := by
          refine Real.log_nonneg ?_
          rw [one_le_div hρpos]
          linarith
        have h3 : ((j : ℝ) + 1) * Real.log 2 ≤ (j : ℝ) + 1 := by nlinarith
        nlinarith
      have hbase_nn : 0 ≤ 1 + Real.log (Real.log (N : ℝ) / Real.log (s : ℝ)) := by
        have hhs : s ≤ N := by
          have h1 := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hsS).1).2
          exact_mod_cast h1.trans hNρ_le_N
        have hge1 : 1 ≤ Real.log (N : ℝ) / Real.log (s : ℝ) := by
          rw [one_le_div hlogs_pos]
          exact Real.log_le_log (by exact_mod_cast hs_pr.pos) (by exact_mod_cast hhs)
        linarith [Real.log_nonneg hge1]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nn hlog_ratio _) ?_
      exact div_nonneg hlogs_pos.le (by exact_mod_cast hs_pr.pos.le)
    have hsub_cheb : Shell j ⊆ (Finset.Icc 1 ⌊(N : ℝ) ^ (ρ / (2 : ℝ) ^ j)⌋₊).filter Nat.Prime := by
      intro s hs
      obtain ⟨hsS, _, hup⟩ := Finset.mem_filter.mp hs
      have hs_pr : Nat.Prime s := (Finset.mem_filter.mp hsS).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs_pr.pos, Nat.le_floor hup⟩, hs_pr⟩
    have hcheb_j : ∑ s ∈ Shell j, Real.log (s : ℝ) / (s : ℝ) ≤
        2 * (ρ / (2 : ℝ) ^ j * Real.log (N : ℝ)) := by
      have hx1 : (1 : ℝ) ≤ (N : ℝ) ^ (ρ / (2 : ℝ) ^ j) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by positivity)
      have h1 := sum_log_div_prime_le_real ((N : ℝ) ^ (ρ / (2 : ℝ) ^ j)) hx1
      rw [Real.log_rpow hNpos] at h1
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_cheb fun p hp _ => ?_).trans h1
      have hpr := (Finset.mem_filter.mp hp).2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)) (by exact_mod_cast hpr.pos.le)
    calc
      ∑ s ∈ Shell j, (Real.log (s : ℝ) / (s : ℝ)) *
            (1 + Real.log (Real.log (N : ℝ) / Real.log (s : ℝ))) ^ (K - 2)
          ≤ ∑ s ∈ Shell j, (Real.log (s : ℝ) / (s : ℝ)) *
              (((j : ℝ) + 2) * (1 + Real.log (1 / ρ))) ^ (K - 2) :=
            Finset.sum_le_sum hterm_bd
      _ = (∑ s ∈ Shell j, Real.log (s : ℝ) / (s : ℝ)) *
            (((j : ℝ) + 2) * (1 + Real.log (1 / ρ))) ^ (K - 2) := by rw [← Finset.sum_mul]
      _ ≤ (2 * (ρ / (2 : ℝ) ^ j * Real.log (N : ℝ))) *
            (((j : ℝ) + 2) * (1 + Real.log (1 / ρ))) ^ (K - 2) :=
            mul_le_mul_of_nonneg_right hcheb_j (by positivity)
      _ = 2 * ρ * Real.log (N : ℝ) * (1 + Real.log (1 / ρ)) ^ (K - 2) *
            (((j : ℝ) + 2) ^ (K - 2) / (2 : ℝ) ^ j) := by
            rw [mul_pow]; ring
  have hsum_S : ∑ s ∈ Sset, (Real.log (s : ℝ) / (s : ℝ)) *
        (1 + Real.log (Real.log (N : ℝ) / Real.log (s : ℝ))) ^ (K - 2) ≤
      2 * ρ * Real.log (N : ℝ) * (1 + Real.log (1 / ρ)) ^ (K - 2) * B := by
    have hnn_S : ∀ s ∈ Sset, 0 ≤ (Real.log (s : ℝ) / (s : ℝ)) *
        (1 + Real.log (Real.log (N : ℝ) / Real.log (s : ℝ))) ^ (K - 2) := by
      intro s hs
      have hs_pr : Nat.Prime s := (Finset.mem_filter.mp hs).2
      have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast hs_pr.one_lt)
      have hsN : s ≤ N := by
        have h1 := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
        exact_mod_cast h1.trans hNρ_le_N
      have hge1 : 1 ≤ Real.log (N : ℝ) / Real.log (s : ℝ) := by
        rw [one_le_div hlogs_pos]
        exact Real.log_le_log (by exact_mod_cast hs_pr.pos) (by exact_mod_cast hsN)
      have h1_nn : 0 ≤ 1 + Real.log (Real.log (N : ℝ) / Real.log (s : ℝ)) := by
        linarith [Real.log_nonneg hge1]
      exact mul_nonneg (div_nonneg hlogs_pos.le (by exact_mod_cast hs_pr.pos.le))
        (pow_nonneg h1_nn _)
    calc
      ∑ s ∈ Sset, (Real.log (s : ℝ) / (s : ℝ)) *
            (1 + Real.log (Real.log (N : ℝ) / Real.log (s : ℝ))) ^ (K - 2)
          ≤ ∑ j ∈ Finset.range J, ∑ s ∈ Shell j, (Real.log (s : ℝ) / (s : ℝ)) *
              (1 + Real.log (Real.log (N : ℝ) / Real.log (s : ℝ))) ^ (K - 2) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hScover fun s hs _ => ?_).trans
              (sum_biUnion_le_real _ _ _ fun j _ s hs => hnn_S s (Finset.mem_filter.mp hs).1)
            obtain ⟨j, _, hsj⟩ := Finset.mem_biUnion.mp hs
            exact hnn_S s (Finset.mem_filter.mp hsj).1
      _ ≤ ∑ j ∈ Finset.range J, 2 * ρ * Real.log (N : ℝ) * (1 + Real.log (1 / ρ)) ^ (K - 2) *
            (((j : ℝ) + 2) ^ (K - 2) / (2 : ℝ) ^ j) := Finset.sum_le_sum hshell_le
      _ = 2 * ρ * Real.log (N : ℝ) * (1 + Real.log (1 / ρ)) ^ (K - 2) *
            ∑ j ∈ Finset.range J, ((j : ℝ) + 2) ^ (K - 2) / (2 : ℝ) ^ j := by
            rw [← Finset.mul_sum]
      _ ≤ 2 * ρ * Real.log (N : ℝ) * (1 + Real.log (1 / ρ)) ^ (K - 2) * B :=
            mul_le_mul_of_nonneg_left (hB J) (by positivity)
  have hK1_nn : (0 : ℝ) ≤ ((K : ℝ) - 1) * (8 : ℝ) ^ (K - 2) := by
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    exact mul_nonneg (by linarith) (by positivity)
  calc
    ∑ r ∈ R, Real.log (r.minFac : ℝ) / (r : ℝ)
        ≤ ((K : ℝ) - 1) * (8 : ℝ) ^ (K - 2) *
            (2 * ρ * Real.log (N : ℝ) * (1 + Real.log (1 / ρ)) ^ (K - 2) * B) :=
          hsum_R.trans (mul_le_mul_of_nonneg_left hsum_S hK1_nn)
    _ = _ := by ring

end AlpogeAquilaHingeAux
