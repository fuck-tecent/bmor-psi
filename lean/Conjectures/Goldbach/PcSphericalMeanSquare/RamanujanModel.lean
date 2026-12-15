import Conjectures.Goldbach.PcSphericalMeanSquare.LowDigitFourier

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.MinorArcs
open PCMom PCFourier PCDist
open scoped Classical

namespace PCSphere

def S_sing (N : ℤ) : ℝ :=
  if N = 0 then 0
  else ∏ p ∈ N.natAbs.primeFactors.filter (fun p => 2 < p), (p : ℝ) / ((p : ℝ) - 1)

def LambdaQZ (Q : ℕ) (n : ℤ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ((moebius q : ℤ) : ℝ) / (q.totient : ℝ) * ramR q n

def units0 (q : ℕ) : Finset ℕ :=
  (range q).filter (fun a => a.Coprime q)

def rad_divs (b : ℕ) : Finset ℕ :=
  b.divisors.filter Squarefree

theorem S_sing_ge_one {N : ℤ} (hN : N ≠ 0) : 1 ≤ S_sing N := by
  unfold S_sing
  rw [ite_eq_right_iff.mpr fun h => (hN h).elim]
  refine one_le_prod₀ fun p hp => ?_
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
  rw [one_le_div (by linarith)]
  linarith

theorem LambdaQZ_nat (Q x : ℕ) : LambdaQZ Q (x : ℤ) = LambdaQR Q x := rfl

theorem ramR_neg (q : ℕ) (n : ℤ) : ramR q (-n) = ramR q n := by
  unfold ramR
  refine sum_congr rfl fun d _ => ?_
  simp only [dvd_neg]

theorem units0_card {q : ℕ} (hq : 1 ≤ q) : (units0 q).card = q.totient := by
  have _ := hq
  unfold units0
  rw [Nat.totient_eq_card_coprime]
  exact congrArg Finset.card (filter_congr fun a _ => Nat.coprime_comm)

theorem ram_units0_eq {q : ℕ} (hq : 1 ≤ q) (n : ℤ) :
    ∑ a ∈ units0 q, ee ((a : ℝ) * (n : ℝ) / (q : ℝ)) = ((ramR q n : ℝ) : ℂ) := by
  rw [← ram_eq_ramR hq n, ram_units_eq_range hq n, ← sum_filter]
  unfold units0
  refine sum_congr rfl fun a _ => ?_
  congr 1
  ring

theorem ramR_mod_eq {q : ℕ} (n₁ n₂ : ℤ) (hmod : Int.ModEq (q : ℤ) n₁ n₂) :
    ramR q n₁ = ramR q n₂ := by
  unfold ramR
  refine sum_congr rfl fun d hd => ?_
  have hdq : (d : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_divisors hd)
  have hdvd_iff : ((d : ℤ) ∣ n₁) ↔ ((d : ℤ) ∣ n₂) := by
    have hdiff : (d : ℤ) ∣ (n₂ - n₁) := dvd_trans hdq (Int.modEq_iff_dvd.mp hmod)
    exact ⟨fun h1 => by have := dvd_add h1 hdiff; simpa using this,
      fun h2 => by have := dvd_sub h2 hdiff; simpa using this⟩
  by_cases h1 : (d : ℤ) ∣ n₁
  · have h2 := hdvd_iff.mp h1
    rw [ite_eq_left_iff.mpr fun hc => (hc h1).elim, ite_eq_left_iff.mpr fun hc => (hc h2).elim]
  · have h2 : ¬ ((d : ℤ) ∣ n₂) := fun hc => h1 (hdvd_iff.mpr hc)
    rw [ite_eq_right_iff.mpr fun hc => (h1 hc).elim, ite_eq_right_iff.mpr fun hc => (h2 hc).elim]

theorem squarefree_div_totient_le_tau {g : ℕ} (hsq : Squarefree g) :
    (g : ℝ) / (g.totient : ℝ) ≤ (g.divisors.card : ℝ) := by
  have hg_pos : 0 < g := Nat.pos_of_ne_zero hsq.ne_zero
  rw [totient_squarefree_eq hsq]
  have hg_eq : (g : ℝ) = ∏ p ∈ g.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.cast_prod]
  have htau_eq : (g.divisors.card : ℝ) = ∏ _p ∈ g.primeFactors, (2 : ℝ) := by
    rw [Nat.card_divisors hsq.ne_zero, Nat.cast_prod]
    refine prod_congr rfl fun p hp => ?_
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hle1 : g.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ g.factorization p := by omega
      have hdvd : p * p ∣ g := by
        rw [← sq]
        exact dvd_trans (pow_dvd_pow p h2) (Nat.ordProj_dvd g p)
      exact hp_pr.not_isUnit (hsq p hdvd)
    have hge1 : 1 ≤ g.factorization p :=
      (hp_pr.dvd_iff_one_le_factorization hsq.ne_zero).mp (Nat.dvd_of_mem_primeFactors hp)
    have heq1 : g.factorization p = 1 := by omega
    rw [heq1]
    norm_num
  rw [hg_eq, htau_eq, ← prod_div_distrib]
  refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact div_nonneg (by linarith) (by linarith)
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [div_le_iff₀ (by linarith)]
    linarith

theorem squarefree_coprime_sum_bound {Q : ℕ} {T₁ : ℤ} (hT : T₁ ≠ 0) :
    ∑ r ∈ (Icc 1 Q).filter Squarefree, |ramR r T₁| / ((r.totient : ℝ) ^ 2) ≤
      16 * S_sing T₁ := by
  let P_all := (range (Q + 1)).filter Nat.Prime
  have hsub_pow : ((Icc 1 Q).filter Squarefree) ⊆ P_all.powerset.image (fun s => ∏ p ∈ s, p) := by
    intro r hr
    obtain ⟨hrI, hsq⟩ := mem_filter.mp hr
    obtain ⟨_, hrQ⟩ := mem_Icc.mp hrI
    refine mem_image.mpr ⟨r.primeFactors, mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hrQ)),
      Nat.prime_of_mem_primeFactors hp⟩
  have hterm_eq : ∀ s ∈ P_all.powerset,
      let r := ∏ p ∈ s, p
      |ramR r T₁| / ((r.totient : ℝ) ^ 2) =
        ∏ p ∈ s, ((if (p : ℤ) ∣ T₁ then (p : ℝ) - 1 else 1) / ((p : ℝ) - 1) ^ 2) := by
    intro s hs r
    have hsp : ∀ p ∈ s, Nat.Prime p := fun p hp => (mem_filter.mp (mem_powerset.mp hs hp)).2
    have hpf : r.primeFactors = s := Nat.primeFactors_prod hsp
    have hsq : Squarefree r := by
      have h := Nat.squarefree_prod_primeFactors r
      rwa [hpf] at h
    rw [ramR_squarefree_eq hsq T₁, totient_squarefree_eq hsq, hpf, ← prod_pow, ← prod_div_distrib]
  calc
    ∑ r ∈ (Icc 1 Q).filter Squarefree, |ramR r T₁| / ((r.totient : ℝ) ^ 2)
      ≤ ∑ r ∈ P_all.powerset.image (fun s => ∏ p ∈ s, p), |ramR r T₁| / ((r.totient : ℝ) ^ 2) :=
        sum_le_sum_of_subset_of_nonneg hsub_pow (fun _ _ _ => by positivity)
    _ ≤ ∑ s ∈ P_all.powerset, |ramR (∏ p ∈ s, p) T₁| / (((∏ p ∈ s, p).totient : ℝ) ^ 2) :=
        sum_image_le_of_nonneg fun _ _ => by positivity
    _ = ∑ s ∈ P_all.powerset,
          ∏ p ∈ s, ((if (p : ℤ) ∣ T₁ then (p : ℝ) - 1 else 1) / ((p : ℝ) - 1) ^ 2) :=
        sum_congr rfl hterm_eq
    _ = ∏ p ∈ P_all, (1 + (if (p : ℤ) ∣ T₁ then (p : ℝ) - 1 else 1) / ((p : ℝ) - 1) ^ 2) :=
        (prod_one_add _).symm
    _ ≤ 16 * S_sing T₁ := by
        let P_dvd : Finset ℕ := P_all.filter (fun p : ℕ => (p : ℤ) ∣ T₁)
        let P_ndvd : Finset ℕ := P_all.filter (fun p : ℕ => ¬ (p : ℤ) ∣ T₁)
        rw [← prod_filter_mul_prod_filter_not P_all (fun p : ℕ => (p : ℤ) ∣ T₁)]
        have hndvd_le : ∏ p ∈ P_ndvd,
            (1 + (if (p : ℤ) ∣ T₁ then (p : ℝ) - 1 else 1) / ((p : ℝ) - 1) ^ 2) ≤ 8 := by
          have h1 : ∏ p ∈ P_ndvd,
              (1 + (if (p : ℤ) ∣ T₁ then (p : ℝ) - 1 else 1) / ((p : ℝ) - 1) ^ 2) ≤
              Real.exp (∑ p ∈ P_ndvd, 1 / ((p : ℝ) - 1) ^ 2) := by
            rw [Real.exp_sum]
            refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
            · have hnot := (mem_filter.mp hp).2
              rw [ite_eq_right_iff.mpr fun h => (hnot h).elim]
              positivity
            · have hnot := (mem_filter.mp hp).2
              rw [ite_eq_right_iff.mpr fun h => (hnot h).elim, add_comm]
              exact Real.add_one_le_exp _
          have hsum_le2 : ∑ p ∈ P_ndvd, 1 / ((p : ℝ) - 1) ^ 2 ≤ 2 := by
            have hsub_p : P_ndvd ⊆ (range Q).image (fun n : ℕ => n + 2) := by
              intro p hp
              obtain ⟨hpP, _⟩ := mem_filter.mp hp
              obtain ⟨hpr_lt, hp_pr⟩ := mem_filter.mp hpP
              have hp2 := hp_pr.two_le
              have hpQ : p ≤ Q := Nat.lt_succ_iff.mp (mem_range.mp hpr_lt)
              exact mem_image.mpr ⟨p - 2, mem_range.mpr (by omega), by omega⟩
            have hinj2 : Set.InjOn (fun n : ℕ => n + 2) ((range Q : Finset ℕ) : Set ℕ) :=
              fun a _ c _ (h : a + 2 = c + 2) => by omega
            have h1_sub : ∑ p ∈ P_ndvd, 1 / ((p : ℝ) - 1) ^ 2 ≤
                ∑ p ∈ (range Q).image (fun n : ℕ => n + 2), 1 / ((p : ℝ) - 1) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg hsub_p (fun _ _ _ => by positivity)
            have h2_img : ∑ p ∈ (range Q).image (fun n : ℕ => n + 2), 1 / ((p : ℝ) - 1) ^ 2 =
                ∑ n ∈ range Q, 1 / ((n : ℝ) + 1) ^ 2 := by
              rw [sum_image hinj2]
              refine sum_congr rfl fun n _ => ?_
              push_cast
              ring
            have h3_tele : ∑ n ∈ range Q, 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 := by
              have htail : ∀ K : ℕ, ∑ m ∈ range K, 1 / ((m : ℝ) + 2) ^ 2 ≤ 1 - 1 / ((K : ℝ) + 1) := by
                intro K
                induction K with
                | zero => simp
                | succ K ih =>
                  rw [sum_range_succ]
                  have hpos1 : 0 < (K : ℝ) + 1 := by positivity
                  have hpos2 : 0 < (K : ℝ) + 2 := by positivity
                  have hstep : 1 / ((K : ℝ) + 2) ^ 2 ≤ 1 / ((K : ℝ) + 1) - 1 / (((K + 1 : ℕ) : ℝ) + 1) := by
                    have heq2 : ((K + 1 : ℕ) : ℝ) + 1 = (K : ℝ) + 2 := by push_cast; ring
                    rw [heq2, div_sub_div _ _ hpos1.ne' hpos2.ne',
                      div_le_div_iff₀ (sq_pos_of_pos hpos2) (mul_pos hpos1 hpos2)]
                    nlinarith
                  linarith
              rcases Q with _ | K
              · simp
              · rw [sum_range_succ']
                have h0_eq : 1 / (((0 : ℕ) : ℝ) + 1) ^ 2 = (1 : ℝ) := by norm_num
                have hsh : (∑ m ∈ range K, 1 / (((m + 1 : ℕ) : ℝ) + 1) ^ 2) =
                    ∑ m ∈ range K, 1 / ((m : ℝ) + 2) ^ 2 := by
                  refine sum_congr rfl fun m _ => ?_
                  push_cast
                  ring
                rw [h0_eq, hsh]
                have hk := htail K
                have hinv_nn : 0 ≤ 1 / ((K : ℝ) + 1) := by positivity
                linarith
            exact h1_sub.trans (h2_img.le.trans h3_tele)
          have hexp2_le8 : Real.exp 2 ≤ 8 := by
            have he1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
            calc
              Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
              _ ≤ (272 / 100) * (272 / 100) := mul_le_mul he1 he1 (Real.exp_pos _).le (by norm_num)
              _ ≤ 8 := by norm_num
          exact h1.trans ((Real.exp_le_exp.mpr hsum_le2).trans hexp2_le8)
        have hdvd_le : ∏ p ∈ P_dvd,
            (1 + (if (p : ℤ) ∣ T₁ then (p : ℝ) - 1 else 1) / ((p : ℝ) - 1) ^ 2) ≤ 2 * S_sing T₁ := by
          unfold S_sing
          rw [ite_eq_right_iff.mpr fun h => (hT h).elim]
          let P_odd : Finset ℕ := T₁.natAbs.primeFactors.filter (fun p : ℕ => 2 < p)
          have hsplit2 : ∏ p ∈ P_dvd,
              (1 + (if (p : ℤ) ∣ T₁ then (p : ℝ) - 1 else 1) / ((p : ℝ) - 1) ^ 2) =
              (∏ p ∈ P_dvd.filter (fun p : ℕ => p ≤ 2),
                (1 + (if (p : ℤ) ∣ T₁ then (p : ℝ) - 1 else 1) / ((p : ℝ) - 1) ^ 2)) *
              (∏ p ∈ P_dvd.filter (fun p : ℕ => ¬ p ≤ 2),
                (1 + (if (p : ℤ) ∣ T₁ then (p : ℝ) - 1 else 1) / ((p : ℝ) - 1) ^ 2)) :=
            (prod_filter_mul_prod_filter_not P_dvd (fun p : ℕ => p ≤ 2) _).symm
          rw [hsplit2]
          have hle2 : ∏ p ∈ P_dvd.filter (fun p : ℕ => p ≤ 2),
              (1 + (if (p : ℤ) ∣ T₁ then (p : ℝ) - 1 else 1) / ((p : ℝ) - 1) ^ 2) ≤ 2 := by
            have hsub2 : P_dvd.filter (fun p : ℕ => p ≤ 2) ⊆ {2} := by
              intro p hp
              obtain ⟨hpD, hple2⟩ := mem_filter.mp hp
              have hp_pr : Nat.Prime p := (mem_filter.mp (mem_filter.mp hpD).1).2
              have hp_ge2 := hp_pr.two_le
              exact mem_singleton.mpr (by omega)
            have hf2 : ∏ p ∈ ({2} : Finset ℕ),
                (1 + (if (p : ℤ) ∣ T₁ then (p : ℝ) - 1 else 1) / ((p : ℝ) - 1) ^ 2) ≤ 2 := by
              rw [prod_singleton]
              split_ifs <;> norm_num
            rw [← prod_sdiff hsub2] at hf2
            have hge1 : 1 ≤ ∏ p ∈ ({2} : Finset ℕ) \ P_dvd.filter (fun p : ℕ => p ≤ 2),
                (1 + (if (p : ℤ) ∣ T₁ then (p : ℝ) - 1 else 1) / ((p : ℝ) - 1) ^ 2) := by
              refine one_le_prod₀ fun p hp => ?_
              rw [mem_singleton.mp (mem_sdiff.mp hp).1]
              split_ifs <;> norm_num
            have hnn_f : 0 ≤ ∏ p ∈ P_dvd.filter (fun p : ℕ => p ≤ 2),
                (1 + (if (p : ℤ) ∣ T₁ then (p : ℝ) - 1 else 1) / ((p : ℝ) - 1) ^ 2) := by
              refine prod_nonneg fun p hp => ?_
              rw [mem_singleton.mp (hsub2 hp)]
              split_ifs <;> norm_num
            exact (le_mul_of_one_le_left hnn_f hge1).trans hf2
          have hgt2 : ∏ p ∈ P_dvd.filter (fun p : ℕ => ¬ p ≤ 2),
              (1 + (if (p : ℤ) ∣ T₁ then (p : ℝ) - 1 else 1) / ((p : ℝ) - 1) ^ 2) ≤
              ∏ p ∈ P_odd, (p : ℝ) / ((p : ℝ) - 1) := by
            have hsub_odd : P_dvd.filter (fun p : ℕ => ¬ p ≤ 2) ⊆ P_odd := by
              intro p hp
              obtain ⟨hpD, hnot2⟩ := mem_filter.mp hp
              obtain ⟨hpP, hpdvd⟩ := mem_filter.mp hpD
              have hp_pr : Nat.Prime p := (mem_filter.mp hpP).2
              exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
                ⟨hp_pr, Int.natCast_dvd.mp hpdvd, Int.natAbs_ne_zero.mpr hT⟩, by omega⟩
            have heq_fac : ∏ p ∈ P_dvd.filter (fun p : ℕ => ¬ p ≤ 2),
                (1 + (if (p : ℤ) ∣ T₁ then (p : ℝ) - 1 else 1) / ((p : ℝ) - 1) ^ 2) =
                ∏ p ∈ P_dvd.filter (fun p : ℕ => ¬ p ≤ 2), (p : ℝ) / ((p : ℝ) - 1) := by
              refine prod_congr rfl fun p hp => ?_
              obtain ⟨hpD, hnot2⟩ := mem_filter.mp hp
              have hpdvd := (mem_filter.mp hpD).2
              rw [ite_eq_left_iff.mpr fun h => (h hpdvd).elim]
              have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
              have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
              field_simp
              ring
            rw [heq_fac, ← prod_sdiff hsub_odd]
            have hge1 : 1 ≤ ∏ p ∈ P_odd \ P_dvd.filter (fun p : ℕ => ¬ p ≤ 2),
                (p : ℝ) / ((p : ℝ) - 1) := by
              refine one_le_prod₀ fun p hp => ?_
              have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp (mem_sdiff.mp hp).1).2
              rw [one_le_div (by linarith)]
              linarith
            have hnn_f : 0 ≤ ∏ p ∈ P_dvd.filter (fun p : ℕ => ¬ p ≤ 2), (p : ℝ) / ((p : ℝ) - 1) := by
              refine prod_nonneg fun p hp => ?_
              have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp (hsub_odd hp)).2
              exact div_nonneg (by linarith) (by linarith)
            exact le_mul_of_one_le_left hnn_f hge1
          have hnn1 : 0 ≤ ∏ p ∈ P_dvd.filter (fun p : ℕ => ¬ p ≤ 2),
              (1 + (if (p : ℤ) ∣ T₁ then (p : ℝ) - 1 else 1) / ((p : ℝ) - 1) ^ 2) := by
            refine prod_nonneg fun p hp => ?_
            have hnot2 := (mem_filter.mp hp).2
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
            split_ifs
            · exact add_nonneg zero_le_one (div_nonneg (by linarith) (sq_nonneg _))
            · positivity
          exact mul_le_mul hle2 hgt2 hnn1 (by norm_num)
        have hnn_ndvd : 0 ≤ ∏ p ∈ P_ndvd,
            (1 + (if (p : ℤ) ∣ T₁ then (p : ℝ) - 1 else 1) / ((p : ℝ) - 1) ^ 2) := by
          refine prod_nonneg fun p hp => ?_
          have hnot := (mem_filter.mp hp).2
          rw [ite_eq_right_iff.mpr fun h => (hnot h).elim]
          positivity
        exact (mul_le_mul hdvd_le hndvd_le hnn_ndvd
          (mul_nonneg (by norm_num) (le_trans zero_le_one (S_sing_ge_one hT)))).trans_eq (by ring)

def c_rad (u : ℕ) (m : ℤ) : ℝ :=
  ((moebius u : ℤ) : ℝ) / (u.totient : ℝ) * ramR u m

def LambdaCop (b M : ℕ) (n : ℤ) : ℝ :=
  ∑ r ∈ (Icc 1 M).filter (fun r => Squarefree r ∧ r.Coprime b), c_rad r n

theorem c_rad_abs_le_one {u : ℕ} (hsq : Squarefree u) (m : ℤ) :
    |c_rad u m| ≤ 1 := by
  unfold c_rad
  rw [abs_mul, abs_div]
  have hmu : |((moebius u : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := u)
  have htot_nn : 0 ≤ (u.totient : ℝ) := Nat.cast_nonneg _
  rw [abs_of_nonneg htot_nn, div_mul_eq_mul_div]
  have h1 : |((moebius u : ℤ) : ℝ)| * |ramR u m| / (u.totient : ℝ) ≤
      |ramR u m| / (u.totient : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hmu) htot_nn
  refine h1.trans ?_
  rw [ramR_squarefree_eq hsq m, totient_squarefree_eq hsq, ← prod_div_distrib]
  refine prod_le_one₀ (fun p hp => ?_) (fun p hp => ?_)
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs <;> exact div_nonneg (by linarith) (by linarith)
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [div_le_one (by linarith)]
    split_ifs <;> linarith

theorem rad_divs_prime {b : ℕ} (hp : Nat.Prime b) :
    (rad_divs b).card ≤ 2 := by
  have hsub : rad_divs b ⊆ b.divisors := filter_subset _ _
  exact (card_le_card hsub).trans (by rw [hp.divisors]; exact card_pair hp.one_lt.ne |>.le)

theorem rad_divs_card_le {b : ℕ} (hb : 1 ≤ b) :
    (rad_divs b).card ≤ b := by
  have hsub : rad_divs b ⊆ Icc 1 b := by
    intro u hu
    have hd := (mem_filter.mp hu).1
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hb (Nat.dvd_of_mem_divisors hd)⟩
  exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

theorem totient_div_self_prod {b : ℕ} (hb : 1 ≤ b) :
    (b : ℝ) / (b.totient : ℝ) = ∏ p ∈ b.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hb_ne : b ≠ 0 := by omega
  have htot := Nat.totient_eq_div_primeFactors_mul b
  have hdvd_p : (∏ p ∈ b.primeFactors, p) ∣ b := Nat.prod_primeFactors_dvd b
  have hp_pos : (0 : ℝ) < ∏ p ∈ b.primeFactors, (p : ℝ) :=
    prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hp1_pos : (0 : ℝ) < ∏ p ∈ b.primeFactors, ((p : ℝ) - 1) :=
    prod_pos fun p hp => by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      linarith
  have hcast : (b.totient : ℝ) =
      ((b : ℝ) / ∏ p ∈ b.primeFactors, (p : ℝ)) * ∏ p ∈ b.primeFactors, ((p : ℝ) - 1) := by
    have hprod_cast : ((∏ p ∈ b.primeFactors, p : ℕ) : ℝ) ≠ 0 := by
      rw [Nat.cast_prod]
      exact hp_pos.ne'
    rw [htot, Nat.cast_mul, Nat.cast_div hdvd_p hprod_cast, Nat.cast_prod, Nat.cast_prod]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  rw [hcast, prod_div_distrib]
  field_simp

theorem rad_divs_sum_coprime {b : ℕ} (hb : 1 ≤ b) (m : ℤ) :
    ∑ u ∈ rad_divs b, c_rad u m =
      if Int.gcd m (b : ℤ) = 1 then (b : ℝ) / (b.totient : ℝ) else 0 := by
  have hb_ne : b ≠ 0 := by omega
  have hbij_pow : rad_divs b = b.primeFactors.powerset.image (fun s => ∏ p ∈ s, p) := by
    ext u
    simp only [rad_divs, mem_filter, Nat.mem_divisors, mem_image, mem_powerset]
    constructor
    · rintro ⟨⟨hub, _⟩, hsq⟩
      refine ⟨u.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        dvd_trans (Nat.dvd_of_mem_primeFactors hp) hub, hb_ne⟩
    · rintro ⟨s, hsb, rfl⟩
      have hsp : ∀ p ∈ s, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsb hp)
      have hpf : (∏ p ∈ s, p).primeFactors = s := Nat.primeFactors_prod hsp
      have hsq : Squarefree (∏ p ∈ s, p) := by
        have := Nat.squarefree_prod_primeFactors (∏ p ∈ s, p)
        rwa [hpf] at this
      exact ⟨⟨(prod_dvd_prod_of_subset _ _ _ hsb).trans (Nat.prod_primeFactors_dvd b), hb_ne⟩, hsq⟩
  have hinj_pow : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p)
      ((b.primeFactors.powerset : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro s₁ h₁ s₂ h₂ heq
    dsimp only at heq
    have p₁ : ∀ p ∈ s₁, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp h₁ hp)
    have p₂ : ∀ p ∈ s₂, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp h₂ hp)
    rw [← Nat.primeFactors_prod p₁, ← Nat.primeFactors_prod p₂, heq]
  rw [hbij_pow, sum_image hinj_pow]
  have hterm : ∀ s ∈ b.primeFactors.powerset,
      c_rad (∏ p ∈ s, p) m = ∏ p ∈ s, (-ramR p m / ((p : ℝ) - 1)) := by
    intro s hs
    have hsp : ∀ p ∈ s, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
    induction s using Finset.induction_on with
    | empty =>
      simp [c_rad, ramR]
    | insert p s hps ih =>
      have hp := hsp p (mem_insert_self p s)
      have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hsp q (mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ s, q) :=
        Nat.coprime_prod_right_iff.mpr fun q hq =>
          (Nat.coprime_primes hp (hs' q hq)).mpr fun he => hps (he ▸ hq)
      have hpos_s : 1 ≤ ∏ q ∈ s, q := prod_pos fun q hq => (hs' q hq).pos
      rw [prod_insert hps, prod_insert hps,
        ← ih (mem_powerset.mpr fun q hq => mem_powerset.mp hs (mem_insert_of_mem hq)) hs']
      unfold c_rad
      have hmu : ((moebius (p * ∏ q ∈ s, q) : ℤ) : ℝ) = -((moebius (∏ q ∈ s, q) : ℤ) : ℝ) := by
        have hm := isMultiplicative_moebius.map_mul_of_coprime hcop
        rw [moebius_apply_prime hp] at hm
        have hm_r : ((moebius (p * ∏ q ∈ s, q) : ℤ) : ℝ) =
            ((-1 : ℤ) : ℝ) * ((moebius (∏ q ∈ s, q) : ℤ) : ℝ) := by
          exact_mod_cast hm
        push_cast at hm_r
        linarith
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      have htot_ne : ((∏ q ∈ s, q).totient : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr hpos_s).ne'
      rw [hmu, Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul,
        Nat.cast_sub hp.one_le, Nat.cast_one, ramR_mul_coprime hp.one_le hpos_s hcop]
      field_simp
  rw [sum_congr rfl hterm, ← prod_one_add]
  by_cases hgcd : Int.gcd m (b : ℤ) = 1
  · rw [ite_eq_left_iff.mpr fun h => (h hgcd).elim, totient_div_self_prod hb]
    refine prod_congr rfl fun p hp => ?_
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hndvd : ¬ ((p : ℤ) ∣ m) := by
      intro hd
      have hpb : (p : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)
      have hpg : p ∣ Int.gcd m (b : ℤ) := Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hd hpb)
      rw [hgcd] at hpg
      exact hp_pr.not_dvd_one hpg
    rw [ramR_prime hp_pr, ite_eq_right_iff.mpr fun h => (hndvd h).elim]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  · rw [ite_eq_right_iff.mpr fun h => (hgcd h).elim]
    obtain ⟨p, hp_pr, hpg⟩ := Nat.exists_prime_and_dvd hgcd
    have hpb : p ∣ b := dvd_trans hpg (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right m (b : ℤ)))
    have hpm : (p : ℤ) ∣ m := dvd_trans (Int.natCast_dvd_natCast.mpr hpg) (Int.gcd_dvd_left m (b : ℤ))
    have hp_mem : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hpb, hb_ne⟩
    refine prod_eq_zero hp_mem ?_
    rw [ramR_prime hp_pr, ite_eq_left_iff.mpr fun h => (h hpm).elim]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring

theorem LambdaQZ_split_rad {b Q : ℕ} (hb : 1 ≤ b) (n n₀ : ℤ)
    (hmod : Int.ModEq (b : ℤ) n n₀) :
    LambdaQZ Q n = ∑ u ∈ rad_divs b, c_rad u n₀ * LambdaCop b (Q / u) n := by
  have hb_ne : b ≠ 0 := by omega
  unfold LambdaQZ LambdaCop
  have hsq_only : ∑ q ∈ Icc 1 Q, ((moebius q : ℤ) : ℝ) / (q.totient : ℝ) * ramR q n =
      ∑ q ∈ (Icc 1 Q).filter Squarefree, c_rad q n := by
    rw [sum_filter]
    refine sum_congr rfl fun q _ => ?_
    by_cases hsq : Squarefree q
    · rw [ite_eq_left_iff.mpr fun h => (h hsq).elim]; rfl
    · rw [ite_eq_right_iff.mpr fun h => (hsq h).elim,
        moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, zero_div, zero_mul]
  rw [hsq_only]
  let Sigma_set := (rad_divs b).sigma (fun u => (Icc 1 (Q / u)).filter (fun r => Squarefree r ∧ r.Coprime b))
  have hsum_sig : (∑ u ∈ rad_divs b, c_rad u n₀ *
      ∑ r ∈ (Icc 1 (Q / u)).filter (fun r => Squarefree r ∧ r.Coprime b), c_rad r n) =
      ∑ p ∈ Sigma_set, c_rad p.1 n₀ * c_rad p.2 n := by
    simp only [Sigma_set, sum_sigma, mul_sum]
  rw [hsum_sig]
  symm
  refine sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨u, r⟩ hp
    obtain ⟨hu, hr⟩ := mem_sigma.mp hp
    obtain ⟨hub_div, hsq_u⟩ := mem_filter.mp hu
    obtain ⟨hrI, hsq_r, hcop_rb⟩ := mem_filter.mp hr
    obtain ⟨hr1, hrQu⟩ := mem_Icc.mp hrI
    have hu_pos : 1 ≤ u := Nat.pos_of_mem_divisors hub_div
    have hcop_ur : u.Coprime r :=
      hcop_rb.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors hub_div)
    have hsq_ur : Squarefree (u * r) :=
      (Nat.squarefree_mul hcop_ur).mpr ⟨hsq_u, hsq_r⟩
    have hur_le : u * r ≤ Q :=
      (Nat.mul_le_mul_left u hrQu).trans (Nat.mul_div_le Q u)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hu_pos hr1, hur_le⟩, hsq_ur⟩
  · rintro ⟨u₁, r₁⟩ hp₁ ⟨u₂, r₂⟩ hp₂ (heq : u₁ * r₁ = u₂ * r₂)
    obtain ⟨hu₁, hr₁⟩ := mem_sigma.mp hp₁
    obtain ⟨hu₂, hr₂⟩ := mem_sigma.mp hp₂
    have hd₁ : u₁ ∣ b := Nat.dvd_of_mem_divisors (mem_filter.mp hu₁).1
    have hd₂ : u₂ ∣ b := Nat.dvd_of_mem_divisors (mem_filter.mp hu₂).1
    have hc₁ : r₁.Coprime b := (mem_filter.mp hr₁).2.2
    have hc₂ : r₂.Coprime b := (mem_filter.mp hr₂).2.2
    have hu_eq : u₁ = u₂ := Nat.dvd_antisymm
      ((hc₂.symm.coprime_dvd_left hd₁).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right u₁ r₁))
      ((hc₁.symm.coprime_dvd_left hd₂).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right u₂ r₂))
    subst u₂
    have hu_pos : 0 < u₁ := Nat.pos_of_mem_divisors (mem_filter.mp hu₁).1
    have hr_eq : r₁ = r₂ := Nat.eq_of_mul_eq_mul_left hu_pos heq
    subst r₂
    rfl
  · intro q hq
    obtain ⟨hqI, hsq_q⟩ := mem_filter.mp hq
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hqI
    let u := ∏ p ∈ q.primeFactors.filter (· ∣ b), p
    let r := ∏ p ∈ q.primeFactors.filter (¬ · ∣ b), p
    have hur_eq : u * r = q := by
      dsimp only [u, r]
      rw [prod_filter_mul_prod_filter_not]
      exact Nat.prod_primeFactors_of_squarefree hsq_q
    have hu_dvd_q : u ∣ q := ⟨r, hur_eq.symm⟩
    have hr_dvd_q : r ∣ q := ⟨u, hur_eq.symm.trans (mul_comm u r)⟩
    have hsq_u : Squarefree u := hsq_q.squarefree_of_dvd hu_dvd_q
    have hsq_r : Squarefree r := hsq_q.squarefree_of_dvd hr_dvd_q
    have hu_dvd_b : u ∣ b := by
      dsimp only [u]
      have hsub : q.primeFactors.filter (· ∣ b) ⊆ b.primeFactors := by
        intro p hp
        obtain ⟨hpq, hpb⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpq, hpb, hb_ne⟩
      exact (prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd b)
    have hcop_rb : r.Coprime b := by
      dsimp only [r]
      refine Nat.coprime_prod_left_iff.mpr fun p hp => ?_
      obtain ⟨hpq, hnpb⟩ := mem_filter.mp hp
      exact (Nat.prime_of_mem_primeFactors hpq).coprime_iff_not_dvd.mpr hnpb
    have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero hsq_u.ne_zero
    have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hsq_r.ne_zero
    have hr_le : r ≤ Q / u := (Nat.le_div_iff_mul_le hu_pos).mpr (by rw [mul_comm]; exact hur_eq ▸ hqQ)
    refine ⟨⟨u, r⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hu_dvd_b, hb_ne⟩, hsq_u⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hr_pos, hr_le⟩, hsq_r, hcop_rb⟩⟩, hur_eq⟩
  · rintro ⟨u, r⟩ hp
    obtain ⟨hu, hr⟩ := mem_sigma.mp hp
    have hub_div := (mem_filter.mp hu).1
    have hu_dvd_b := Nat.dvd_of_mem_divisors hub_div
    have hu_pos : 1 ≤ u := Nat.pos_of_mem_divisors hub_div
    have hr_pos : 1 ≤ r := (mem_Icc.mp (mem_filter.mp hr).1).1
    have hcop_rb : r.Coprime b := (mem_filter.mp hr).2.2
    have hcop_ur : u.Coprime r := hcop_rb.symm.coprime_dvd_left hu_dvd_b
    unfold c_rad
    have hmu : ((moebius (u * r) : ℤ) : ℝ) = ((moebius u : ℤ) : ℝ) * ((moebius r : ℤ) : ℝ) := by
      have hm := isMultiplicative_moebius.map_mul_of_coprime hcop_ur
      exact_mod_cast hm
    have hmod_u : Int.ModEq (u : ℤ) n n₀ :=
      hmod.of_dvd (Int.natCast_dvd_natCast.mpr hu_dvd_b)
    rw [hmu, Nat.totient_mul hcop_ur, Nat.cast_mul,
      ramR_mul_coprime hu_pos hr_pos hcop_ur n, ramR_mod_eq n n₀ hmod_u]
    ring

end PCSphere
end
end SphMS
