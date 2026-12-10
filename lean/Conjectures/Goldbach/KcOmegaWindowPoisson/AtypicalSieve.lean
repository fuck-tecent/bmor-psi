import Mathlib
import Main
import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift
import Conjectures.Goldbach.KcOmegaWindowPoisson.Common

namespace KcOmegaWindowPoisson

open Real Filter Finset Topology ArithmeticFunction
open scoped BigOperators Classical

noncomputable section

/-! ### 1. GRH arithmetic progression bound for signed shifts `|n - b|` -/

private lemma grh_q7f_half : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := by
  intro Q _ χ z _ hre0 hre1 hz
  exact (LFunction_eq_zero_re Q χ z hre0 hre1 hz).le

private lemma grh_ap_shift_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℤ) (x d : ℕ), Int.natAbs b < x → 2 ≤ x → 1 ≤ d →
      Nat.Coprime d (Int.natAbs b) →
      |(∑ n ∈ Finset.Ioc x (2 * x),
          if d ∣ shiftNat b n then ArithmeticFunction.vonMangoldt n else 0) -
        (x : ℝ) / (Nat.totient d : ℝ)| ≤
        C * ((2 * x : ℕ) : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ)) *
          (Real.log (4 * (d : ℝ) * (x : ℝ))) ^ 2 := by
  obtain ⟨Cap, hCap, hqbb⟩ :=
    GoldbachQuasiRh.qbb (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) grh_q7f_half
  refine ⟨2 * Cap, by linarith, fun b x d hbx hx2 hd1 hcop => ?_⟩
  set h : ℕ := Int.natAbs b
  let a : ℕ := if b < 0 then d - h % d else h % d
  have ha_cop : Nat.Coprime a d := by
    by_cases hneg : b < 0
    · dsimp only [a]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hneg), Nat.coprime_iff_gcd_eq_one]
      have hg1 : Nat.gcd (d - h % d) d ∣ d - h % d := Nat.gcd_dvd_left _ _
      have hg2 : Nat.gcd (d - h % d) d ∣ d := Nat.gcd_dvd_right _ _
      have hmod_le : h % d ≤ d := (Nat.mod_lt h (by omega)).le
      have hsub_eq : h % d = d - (d - h % d) := by omega
      have hg3 : Nat.gcd (d - h % d) d ∣ h % d := by
        conv_rhs => rw [hsub_eq]
        exact Nat.dvd_sub hg2 hg1
      have hg4 : Nat.gcd (d - h % d) d ∣ h := by
        conv_rhs => rw [← Nat.div_add_mod h d]
        exact dvd_add (dvd_mul_of_dvd_left hg2 _) hg3
      have hg5 : Nat.gcd (d - h % d) d ∣ Nat.gcd d h := Nat.dvd_gcd hg2 hg4
      rw [hcop.gcd_eq_one] at hg5
      exact Nat.eq_one_of_dvd_one hg5
    · dsimp only [a]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hneg), Nat.coprime_iff_gcd_eq_one]
      have hg1 : Nat.gcd (h % d) d ∣ h % d := Nat.gcd_dvd_left _ _
      have hg2 : Nat.gcd (h % d) d ∣ d := Nat.gcd_dvd_right _ _
      have hg3 : Nat.gcd (h % d) d ∣ h := by
        conv_rhs => rw [← Nat.div_add_mod h d]
        exact dvd_add (dvd_mul_of_dvd_left hg2 _) hg1
      have hg4 : Nat.gcd (h % d) d ∣ Nat.gcd d h := Nat.dvd_gcd hg2 hg3
      rw [hcop.gcd_eq_one] at hg4
      exact Nat.eq_one_of_dvd_one hg4
  have hdvd_iff : ∀ n ∈ Finset.Ioc x (2 * x), d ∣ shiftNat b n ↔ n % d = a % d := by
    intro n hn
    have hn_gt : h < n := lt_trans hbx (Finset.mem_Ioc.mp hn).1
    by_cases hd_eq1 : d = 1
    · subst hd_eq1; simp [Nat.mod_one]
    · by_cases hneg : b < 0
      · rw [shiftNat_of_neg hneg n]
        dsimp only [a]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hneg)]
        have hmod_pos : 0 < h % d := by
          by_contra h0
          have hm0 : h % d = 0 := by omega
          have hd_h : d ∣ h := Nat.dvd_of_mod_eq_zero hm0
          have hg := Nat.dvd_gcd (dvd_refl d) hd_h
          rw [hcop.gcd_eq_one] at hg
          exact hd_eq1 (Nat.eq_one_of_dvd_one hg)
        have ha_lt : d - h % d < d := by omega
        rw [Nat.mod_eq_of_lt ha_lt, Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
        have hn_lt : n % d < d := Nat.mod_lt n (by omega)
        have hh_lt : h % d < d := Nat.mod_lt h (by omega)
        constructor
        · intro hz
          have hsum_dvd : d ∣ n % d + h % d := Nat.dvd_of_mod_eq_zero hz
          rcases hsum_dvd with ⟨t, ht⟩
          have ht1 : t = 1 := by
            by_cases ht0 : t = 0
            · subst ht0; simp at ht; omega
            · have hle1 : t ≤ 1 := by nlinarith
              omega
          subst ht1; omega
        · intro heq
          have hsum : n % d + h % d = d := by omega
          rw [hsum, Nat.mod_self]
      · have hpos_or0 : 0 < b ∨ b = 0 := by omega
        rcases hpos_or0 with hpos | rfl
        · rw [shiftNat_of_pos hpos (le_of_lt hn_gt)]
          dsimp only [a]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hneg), Nat.mod_mod]
          have hsub_add : n - h + h = n := Nat.sub_add_cancel (le_of_lt hn_gt)
          constructor
          · intro hdvd
            rcases hdvd with ⟨q, hq⟩
            have hnq : n = d * q + h := by omega
            rw [hnq, Nat.mul_add_mod]
          · intro heq
            have h1 : (n - h) % d = 0 := by
              have h2 := congrArg (· % d) hsub_add
              rw [Nat.add_mod, heq] at h2
              have hlt1 : (n - h) % d < d := Nat.mod_lt _ (by omega)
              have hlt2 : h % d < d := Nat.mod_lt _ (by omega)
              by_cases hlt : (n - h) % d + h % d < d
              · rw [Nat.mod_eq_of_lt hlt] at h2; omega
              · have hge : (n - h) % d + h % d - d < d := by omega
                have hmod_sub : ((n - h) % d + h % d) % d = (n - h) % d + h % d - d := by
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hge]
                rw [hmod_sub] at h2; omega
            exact Nat.dvd_of_mod_eq_zero h1
        · dsimp only [h] at hcop
          simp at hcop
          exact absurd hcop hd_eq1
  have hsum_eq :
      (∑ n ∈ Finset.Ioc x (2 * x),
          if d ∣ shiftNat b n then ArithmeticFunction.vonMangoldt n else 0) =
        (∑ k ∈ (Finset.range (2 * x + 1)).filter (fun k => k % d = a % d),
          ArithmeticFunction.vonMangoldt k) -
        (∑ k ∈ (Finset.range (x + 1)).filter (fun k => k % d = a % d),
          ArithmeticFunction.vonMangoldt k) := by
    have hsplit : Finset.range (2 * x + 1) = Finset.range (x + 1) ∪ Finset.Ioc x (2 * x) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range (x + 1)) (Finset.Ioc x (2 * x)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.filter_union,
      Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), add_sub_cancel_left,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [hdvd_iff n hn]
  have hu := hqbb d a (2 * x) (by omega) ha_cop (by omega)
  have hv := hqbb d a x (by omega) ha_cop hx2
  have hq11_pos : 0 ≤ GoldbachQuasiRh.q11 (1 / 2 : ℝ) := by
    unfold GoldbachQuasiRh.q11; norm_num
  have hpow_le : (x : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ)) ≤
      ((2 * x : ℕ) : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg x) (by exact_mod_cast (show x ≤ 2 * x by omega)) hq11_pos
  have h2dx_eq : 2 * (d : ℝ) * ((2 * x : ℕ) : ℝ) = 4 * (d : ℝ) * (x : ℝ) := by push_cast; ring
  have hlog_le : Real.log (2 * (d : ℝ) * (x : ℝ)) ≤ Real.log (4 * (d : ℝ) * (x : ℝ)) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ) * (x : ℝ)) := by
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hx2R : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
    exact Real.log_nonneg (by nlinarith)
  rw [h2dx_eq] at hu
  have hv' : |(∑ k ∈ (Finset.range (x + 1)).filter (fun k => k % d = a % d),
        ArithmeticFunction.vonMangoldt k) - (x : ℝ) / (Nat.totient d : ℝ)| ≤
      Cap * ((2 * x : ℕ) : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ)) *
        (Real.log (4 * (d : ℝ) * (x : ℝ))) ^ 2 := by
    refine hv.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hCap.le)
      (pow_le_pow_left₀ hlog_nn hlog_le 2) (sq_nonneg _) (by positivity)
  rw [hsum_eq]
  have hdiff : ((2 * x : ℕ) : ℝ) / (Nat.totient d : ℝ) - (x : ℝ) / (Nat.totient d : ℝ) =
      (x : ℝ) / (Nat.totient d : ℝ) := by push_cast; ring
  set S2 := ∑ k ∈ (Finset.range (2 * x + 1)).filter (fun k => k % d = a % d), ArithmeticFunction.vonMangoldt k
  set S1 := ∑ k ∈ (Finset.range (x + 1)).filter (fun k => k % d = a % d), ArithmeticFunction.vonMangoldt k
  have hre : (S2 - S1) - (x : ℝ) / (Nat.totient d : ℝ) =
      (S2 - ((2 * x : ℕ) : ℝ) / (Nat.totient d : ℝ)) - (S1 - (x : ℝ) / (Nat.totient d : ℝ)) := by
    push_cast; ring
  rw [hre]
  have htri := abs_sub (S2 - ((2 * x : ℕ) : ℝ) / (Nat.totient d : ℝ)) (S1 - (x : ℝ) / (Nat.totient d : ℝ))
  have h2eq : 2 * Cap * ((2 * x : ℕ) : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ)) *
      (Real.log (4 * (d : ℝ) * (x : ℝ))) ^ 2 =
      Cap * ((2 * x : ℕ) : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ)) * (Real.log (4 * (d : ℝ) * (x : ℝ))) ^ 2 +
      Cap * ((2 * x : ℕ) : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ)) * (Real.log (4 * (d : ℝ) * (x : ℝ))) ^ 2 := by ring
  linarith only [htri, hu, hv', h2eq]

/-! ### 2. Unified Bonferroni atypical sieve core -/

private lemma prod_le_prod_nonneg_atyp {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    refine mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma atypical_bonferroni_core
    {x h k : ℕ} (hx16 : 16 ≤ x) (hk1 : 1 ≤ k)
    (hBbig : 6 * k + 16 ≤ GoldbachTypeI.q6j x)
    (hrec : ∀ j < GoldbachTypeI.q6j x,
      (1 / 8 : ℝ) ≤ (∑ p ∈ GoldbachTypeI.q02 x h j, (1 / (p : ℝ))) ∧
        (∑ p ∈ GoldbachTypeI.q02 x h j, (1 / (p : ℝ))) ≤ 3)
    {I : Finset ℕ} {w : ℕ → ℝ} (hw_nn : ∀ n ∈ I, 0 ≤ w n)
    (g : ℕ → ℕ) {f : ℕ → ℝ}
    (hf_lo : ∀ p : ℕ, Nat.Prime p → 1 / (p : ℝ) ≤ f p)
    (hf_hi : ∀ p : ℕ, Nat.Prime p → f p ≤ 2 / (p : ℝ))
    {E0 : ℝ} (hE0_nn : 0 ≤ E0)
    (hAP : ∀ T : Finset ℕ,
      (∀ p ∈ T, Nat.Prime p ∧ Nat.Coprime p h ∧ p ≤ GoldbachTypeI.q1n x) →
      T.card ≤ 40 * GoldbachTypeI.q6j x →
      |(∑ n ∈ I, if (∏ p ∈ T, p) ∣ g n then w n else 0) - (x : ℝ) * ∏ p ∈ T, f p| ≤ E0) :
    (∑ n ∈ I, if ¬ GoldbachTypeI.qhl x h k (g n) then w n else 0) ≤
      (x : ℝ) * (3 * ((GoldbachTypeI.q6j x : ℝ) ^ (3 * k) * Real.exp (-(GoldbachTypeI.q6j x : ℝ) / 16))) +
      (GoldbachTypeI.q6j x : ℝ) ^ (3 * k) * (40 * (GoldbachTypeI.q6j x : ℝ) + 1) *
        ((GoldbachTypeI.q1n x : ℝ) ^ (40 * GoldbachTypeI.q6j x)) * E0 := by
  let B : ℕ := GoldbachTypeI.q6j x
  let m : ℕ := 20 * B
  let A_of (S : Finset ℕ) : Finset ℕ := (Finset.range B \ S).biUnion (fun j => GoldbachTypeI.q02 x h j)
  have hxPos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hZ1 : 1 ≤ GoldbachTypeI.q1n x := Nat.le_floor (Real.one_le_exp (Real.rpow_nonneg hLpos.le _))
  have hCover : ∀ n ∈ I, (if ¬ GoldbachTypeI.qhl x h k (g n) then w n else 0) ≤
      ∑ S ∈ (Finset.range B).powersetCard (3 * k - 1),
        (if ((A_of S).filter (fun p => p ∣ g n)).card = 0 then w n else 0) := by
    intro n hn
    by_cases hExc : ¬ GoldbachTypeI.qhl x h k (g n)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hExc)]
      have hHitSub : GoldbachTypeI.q9h x h (g n) ⊆ Finset.range B := Finset.filter_subset _ _
      have hHitCard : (GoldbachTypeI.q9h x h (g n)).card ≤ 3 * k - 1 := by
        unfold GoldbachTypeI.qhl at hExc; omega
      have hRemCard : (3 * k - 1) - (GoldbachTypeI.q9h x h (g n)).card ≤
          (Finset.range B \ GoldbachTypeI.q9h x h (g n)).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hHitSub, Finset.card_range]; omega
      obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hRemCard
      let S0 : Finset ℕ := GoldbachTypeI.q9h x h (g n) ∪ U
      have hDisj : Disjoint (GoldbachTypeI.q9h x h (g n)) U :=
        Finset.disjoint_of_subset_right hUsub Finset.sdiff_disjoint.symm
      have hS0mem : S0 ∈ (Finset.range B).powersetCard (3 * k - 1) := by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.union_subset hHitSub (hUsub.trans Finset.sdiff_subset), ?_⟩
        rw [Finset.card_union_of_disjoint hDisj, hUcard]; omega
      have hNoHit : ((A_of S0).filter (fun p => p ∣ g n)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hpd
        obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
        have hjNotS0 : j ∉ S0 := (Finset.mem_sdiff.mp hj).2
        have hjB : j ∈ Finset.range B := (Finset.mem_sdiff.mp hj).1
        apply hjNotS0
        apply Finset.mem_union_left
        rw [GoldbachTypeI.q9h, Finset.mem_filter]
        refine ⟨hjB, ?_⟩
        dsimp only [GoldbachTypeI.q3m]
        exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpj, hpd⟩⟩
      have hSingle := Finset.single_le_sum
        (f := fun S => if ((A_of S).filter (fun p => p ∣ g n)).card = 0 then w n else 0)
        (fun _ _ => by split_ifs; exact hw_nn n hn; exact le_rfl) hS0mem
      rwa [ite_eq_left_of_eq_true _ _ (eq_true hNoHit)] at hSingle
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hExc)]
      exact Finset.sum_nonneg fun _ _ => by split_ifs; exact hw_nn n hn; exact le_rfl
  have hSingleS : ∀ S ∈ (Finset.range B).powersetCard (3 * k - 1),
      (∑ n ∈ I, if ((A_of S).filter (fun p => p ∣ g n)).card = 0 then w n else 0) ≤
        3 * (x : ℝ) * Real.exp (-(B : ℝ) / 16) +
        (40 * (B : ℝ) + 1) * ((GoldbachTypeI.q1n x : ℝ) ^ (40 * B)) * E0 := by
    intro S hS
    have hSsub : S ⊆ Finset.range B := (Finset.mem_powersetCard.mp hS).1
    have hScard : S.card = 3 * k - 1 := (Finset.mem_powersetCard.mp hS).2
    let A := A_of S
    have hAprime : ∀ p ∈ A, Nat.Prime p := fun p hp => by
      obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp; exact GoldbachTypeI.q1z hpj
    have hAcop : ∀ p ∈ A, Nat.Coprime p h := fun p hp => by
      obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp; exact GoldbachTypeI.q5k hpj
    have hAleZ : ∀ p ∈ A, p ≤ GoldbachTypeI.q1n x := fun p hp => by
      obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
      exact GoldbachTypeI.q9q hx16 (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1) hpj
    have hAcardLeZ : A.card ≤ GoldbachTypeI.q1n x := by
      have hSubZ : A ⊆ Finset.Icc 1 (GoldbachTypeI.q1n x) := fun p hp =>
        Finset.mem_Icc.mpr ⟨(hAprime p hp).one_lt.le, hAleZ p hp⟩
      exact (Finset.card_le_card hSubZ).trans (by simp)
    have hBonfSum : (∑ n ∈ I, if (A.filter (fun p => p ∣ g n)).card = 0 then w n else 0) ≤
        ∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r *
          ∑ T ∈ A.powersetCard r, ∑ n ∈ I, if (∏ p ∈ T, p) ∣ g n then w n else 0 := by
      have hPoint : ∀ n ∈ I, (if (A.filter (fun p => p ∣ g n)).card = 0 then w n else 0) ≤
          (∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r *
            ∑ T ∈ A.powersetCard r, if (∏ p ∈ T, p) ∣ g n then (1 : ℝ) else 0) * w n := by
        intro n hn
        have hEq1 : (if (A.filter (fun p => p ∣ g n)).card = 0 then w n else 0) =
            (if (A.filter (fun p => p ∣ g n)).card = 0 then (1 : ℝ) else 0) * w n := by
          split_ifs <;> ring
        rw [hEq1]
        refine mul_le_mul_of_nonneg_right ?_ (hw_nn n hn)
        have hB := GoldbachTypeI.qkg (A.filter (fun p => p ∣ g n)).card m
        refine hB.trans_eq ?_
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [GoldbachTypeI.q3r hAprime r (g n)]
      calc (∑ n ∈ I, if (A.filter (fun p => p ∣ g n)).card = 0 then w n else 0)
          ≤ ∑ n ∈ I, (∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r *
              ∑ T ∈ A.powersetCard r, if (∏ p ∈ T, p) ∣ g n then (1 : ℝ) else 0) * w n :=
            Finset.sum_le_sum hPoint
        _ = ∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r *
              ∑ T ∈ A.powersetCard r, ∑ n ∈ I, if (∏ p ∈ T, p) ∣ g n then w n else 0 := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp_rw [mul_assoc, ← Finset.mul_sum]
            congr 1
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
    have hMainErrSplit :
        (∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r *
          ∑ T ∈ A.powersetCard r, ∑ n ∈ I, if (∏ p ∈ T, p) ∣ g n then w n else 0) ≤
        (x : ℝ) * (∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r *
          ∑ T ∈ A.powersetCard r, ∏ p ∈ T, f p) +
        (40 * (B : ℝ) + 1) * ((GoldbachTypeI.q1n x : ℝ) ^ (40 * B)) * E0 := by
      have hRewrite :
          (∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r *
            ∑ T ∈ A.powersetCard r, ∑ n ∈ I, if (∏ p ∈ T, p) ∣ g n then w n else 0) -
          (x : ℝ) * (∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r *
            ∑ T ∈ A.powersetCard r, ∏ p ∈ T, f p) =
          ∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r *
            ∑ T ∈ A.powersetCard r,
              ((∑ n ∈ I, if (∏ p ∈ T, p) ∣ g n then w n else 0) - (x : ℝ) * ∏ p ∈ T, f p) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← mul_assoc, mul_comm (x : ℝ), mul_assoc, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hAbsErr :
          |∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r *
            ∑ T ∈ A.powersetCard r,
              ((∑ n ∈ I, if (∏ p ∈ T, p) ∣ g n then w n else 0) - (x : ℝ) * ∏ p ∈ T, f p)| ≤
          (40 * (B : ℝ) + 1) * ((GoldbachTypeI.q1n x : ℝ) ^ (40 * B)) * E0 := by
        calc _ ≤ ∑ r ∈ Finset.range (2 * m + 1),
                |(-1 : ℝ) ^ r * ∑ T ∈ A.powersetCard r,
                  ((∑ n ∈ I, if (∏ p ∈ T, p) ∣ g n then w n else 0) - (x : ℝ) * ∏ p ∈ T, f p)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r ∈ Finset.range (2 * m + 1), ((GoldbachTypeI.q1n x : ℝ) ^ (40 * B)) * E0 := by
              refine Finset.sum_le_sum fun r hr => ?_
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
              have hrLe : r ≤ 40 * B := by rw [Finset.mem_range] at hr; dsimp only [m] at hr; omega
              have hCardLe : ((A.powersetCard r).card : ℝ) ≤ (GoldbachTypeI.q1n x : ℝ) ^ (40 * B) := by
                have h1 : (A.powersetCard r).card ≤ A.card ^ r := by
                  rw [Finset.card_powersetCard]; exact Nat.choose_le_pow A.card r
                have h2 : A.card ^ r ≤ (GoldbachTypeI.q1n x) ^ (40 * B) :=
                  (Nat.pow_le_pow_left hAcardLeZ r).trans (Nat.pow_le_pow_right hZ1 hrLe)
                exact_mod_cast h1.trans h2
              calc _ ≤ ∑ T ∈ A.powersetCard r,
                      |(∑ n ∈ I, if (∏ p ∈ T, p) ∣ g n then w n else 0) - (x : ℝ) * ∏ p ∈ T, f p| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _T ∈ A.powersetCard r, E0 := by
                    refine Finset.sum_le_sum fun T hT => ?_
                    have hTsub := (Finset.mem_powersetCard.mp hT).1
                    have hTcard := (Finset.mem_powersetCard.mp hT).2
                    exact hAP T (fun p hp => ⟨hAprime p (hTsub hp), hAcop p (hTsub hp), hAleZ p (hTsub hp)⟩)
                      (by omega)
                _ = ((A.powersetCard r).card : ℝ) * E0 := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ((GoldbachTypeI.q1n x : ℝ) ^ (40 * B)) * E0 := mul_le_mul_of_nonneg_right hCardLe hE0_nn
          _ = ((2 * m + 1 : ℕ) : ℝ) * (((GoldbachTypeI.q1n x : ℝ) ^ (40 * B)) * E0) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = (40 * (B : ℝ) + 1) * ((GoldbachTypeI.q1n x : ℝ) ^ (40 * B)) * E0 := by
              dsimp only [m]; push_cast; ring
      have h1 := (abs_le.mp (hRewrite ▸ hAbsErr)).2
      linarith only [h1]
    have hf0 : ∀ p ∈ A, 0 ≤ f p := fun p hp =>
      le_trans (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ)) (hf_lo p (hAprime p hp))
    have hSumFbounds : (B : ℝ) / 16 ≤ (∑ p ∈ A, f p) ∧ (∑ p ∈ A, f p) ≤ 6 * (B : ℝ) := by
      have hSumDisj : (∑ p ∈ A, (1 / (p : ℝ))) =
          ∑ j ∈ Finset.range B \ S, ∑ p ∈ GoldbachTypeI.q02 x h j, (1 / (p : ℝ)) := by
        dsimp only [A, A_of]
        exact Finset.sum_biUnion fun j1 _ j2 _ hne => GoldbachTypeI.q3c (by omega) hne
      have hCardDiff : (Finset.range B \ S).card = B - (3 * k - 1) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, Finset.card_range, hScard]
      have hRecLo : (B : ℝ) / 16 ≤ ∑ p ∈ A, (1 / (p : ℝ)) := by
        rw [hSumDisj]
        have h1 : ∑ _j ∈ Finset.range B \ S, (1 / 8 : ℝ) ≤
            ∑ j ∈ Finset.range B \ S, ∑ p ∈ GoldbachTypeI.q02 x h j, (1 / (p : ℝ)) :=
          Finset.sum_le_sum fun j hj => (hrec j (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)).1
        rw [Finset.sum_const, hCardDiff, nsmul_eq_mul] at h1
        have hBhalf : (B : ℝ) / 2 ≤ ((B - (3 * k - 1) : ℕ) : ℝ) := by
          have hNat : B ≤ 2 * (B - (3 * k - 1)) := by omega
          have hR : (B : ℝ) ≤ 2 * ((B - (3 * k - 1) : ℕ) : ℝ) := by exact_mod_cast hNat
          linarith
        linarith
      have hRecHi : (∑ p ∈ A, (1 / (p : ℝ))) ≤ 3 * (B : ℝ) := by
        rw [hSumDisj]
        have h1 : (∑ j ∈ Finset.range B \ S, ∑ p ∈ GoldbachTypeI.q02 x h j, (1 / (p : ℝ))) ≤
            ∑ _j ∈ Finset.range B \ S, (3 : ℝ) :=
          Finset.sum_le_sum fun j hj => (hrec j (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)).2
        rw [Finset.sum_const, hCardDiff, nsmul_eq_mul] at h1
        have hLeB : ((B - (3 * k - 1) : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.sub_le B (3 * k - 1)
        linarith
      have hCompLo : (∑ p ∈ A, (1 / (p : ℝ))) ≤ ∑ p ∈ A, f p :=
        Finset.sum_le_sum fun p hp => hf_lo p (hAprime p hp)
      have hCompHi : (∑ p ∈ A, f p) ≤ 2 * ∑ p ∈ A, (1 / (p : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have h := hf_hi p (hAprime p hp)
        linarith only [h, show 2 * (1 / (p : ℝ)) = 2 / (p : ℝ) by ring]
      exact ⟨hRecLo.trans hCompLo, hCompHi.trans (by linarith)⟩
    have hMainEuler :
        (∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r * ∑ T ∈ A.powersetCard r, ∏ p ∈ T, f p) ≤
          3 * Real.exp (-(B : ℝ) / 16) := by
      have hSmall : 2 * (∑ p ∈ A, f p) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
        dsimp only [m]; push_cast; linarith [hSumFbounds.2]
      have hBonf := GoldbachTypeI.qhf hf0 m hSmall
      have hProdLe : (∏ p ∈ A, (1 - f p)) ≤ Real.exp (-(B : ℝ) / 16) := by
        have hEach : ∀ p ∈ A, 1 - f p ≤ Real.exp (-f p) := fun p _ => by
          have := Real.add_one_le_exp (-f p); linarith
        have hNn : ∀ p ∈ A, 0 ≤ 1 - f p := fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hAprime p hp).two_le
          have hfp := hf_hi p (hAprime p hp)
          have hle1 : 2 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hp2
          linarith
        calc (∏ p ∈ A, (1 - f p)) ≤ ∏ p ∈ A, Real.exp (-f p) := prod_le_prod_nonneg_atyp hNn hEach
          _ = Real.exp (∑ p ∈ A, -f p) := (Real.exp_sum A (fun p => -f p)).symm
          _ = Real.exp (-(∑ p ∈ A, f p)) := by rw [Finset.sum_neg_distrib]
          _ ≤ Real.exp (-(B : ℝ) / 16) := Real.exp_le_exp.mpr (by linarith [hSumFbounds.1])
      have hTailLe : 2 * (∑ p ∈ A, f p) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) ≤
          2 * Real.exp (-(B : ℝ) / 16) := by
        have hSnn : 0 ≤ ∑ p ∈ A, f p := Finset.sum_nonneg hf0
        have hFac := GoldbachTypeI.q8t hSnn (by omega : 1 ≤ 2 * m + 1)
        have hRatioHalf : Real.exp 1 * (∑ p ∈ A, f p) / ((2 * m + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          have he3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
          have h1 : Real.exp 1 * (∑ p ∈ A, f p) ≤ 3 * (6 * (B : ℝ)) :=
            mul_le_mul he3 hSumFbounds.2 hSnn (by norm_num)
          have h2 : ((2 * m + 1 : ℕ) : ℝ) = 40 * (B : ℝ) + 1 := by dsimp only [m]; push_cast; ring
          have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
          linarith only [h1, h2, hBnn]
        have hHalfPow : (1 / 2 : ℝ) ^ (2 * m + 1) ≤ Real.exp (-(B : ℝ) / 16) := by
          have hHalfLeExp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 16 : ℝ)) := by
            have := Real.add_one_le_exp (-(1 / 16 : ℝ)); linarith only [this]
          have h1 : (1 / 2 : ℝ) ^ (2 * m + 1) ≤ (1 / 2 : ℝ) ^ B :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp only [m]; omega)
          calc (1 / 2 : ℝ) ^ (2 * m + 1) ≤ (1 / 2 : ℝ) ^ B := h1
            _ ≤ (Real.exp (-(1 / 16 : ℝ))) ^ B := pow_le_pow_left₀ (by norm_num) hHalfLeExp B
            _ = Real.exp ((B : ℝ) * (-(1 / 16 : ℝ))) := (Real.exp_nat_mul _ B).symm
            _ = Real.exp (-(B : ℝ) / 16) := by ring_nf
        calc 2 * (∑ p ∈ A, f p) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)
            = 2 * ((∑ p ∈ A, f p) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) := by ring
          _ ≤ 2 * (Real.exp 1 * (∑ p ∈ A, f p) / ((2 * m + 1 : ℕ) : ℝ)) ^ (2 * m + 1) :=
              mul_le_mul_of_nonneg_left hFac (by norm_num)
          _ ≤ 2 * (1 / 2 : ℝ) ^ (2 * m + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRatioHalf _) (by norm_num)
          _ ≤ 2 * Real.exp (-(B : ℝ) / 16) := mul_le_mul_of_nonneg_left hHalfPow (by norm_num)
      linarith only [hBonf, hProdLe, hTailLe]
    have hFinal := hBonfSum.trans hMainErrSplit
    have hMul := mul_le_mul_of_nonneg_left hMainEuler hxPos.le
    linarith only [hFinal, hMul]
  have hNumS : (((Finset.range B).powersetCard (3 * k - 1)).card : ℝ) ≤ (B : ℝ) ^ (3 * k) := by
    have h1 : ((Finset.range B).powersetCard (3 * k - 1)).card ≤ B ^ (3 * k - 1) := by
      rw [Finset.card_powersetCard, Finset.card_range]; exact Nat.choose_le_pow B (3 * k - 1)
    have h2 : B ^ (3 * k - 1) ≤ B ^ (3 * k) := Nat.pow_le_pow_right (by dsimp only [B]; omega) (by omega)
    exact_mod_cast h1.trans h2
  calc (∑ n ∈ I, if ¬ GoldbachTypeI.qhl x h k (g n) then w n else 0)
      ≤ ∑ n ∈ I, ∑ S ∈ (Finset.range B).powersetCard (3 * k - 1),
          if ((A_of S).filter (fun p => p ∣ g n)).card = 0 then w n else 0 := Finset.sum_le_sum hCover
    _ = ∑ S ∈ (Finset.range B).powersetCard (3 * k - 1),
          ∑ n ∈ I, if ((A_of S).filter (fun p => p ∣ g n)).card = 0 then w n else 0 := Finset.sum_comm
    _ ≤ ∑ _S ∈ (Finset.range B).powersetCard (3 * k - 1),
          (3 * (x : ℝ) * Real.exp (-(B : ℝ) / 16) +
            (40 * (B : ℝ) + 1) * ((GoldbachTypeI.q1n x : ℝ) ^ (40 * B)) * E0) := Finset.sum_le_sum hSingleS
    _ = (((Finset.range B).powersetCard (3 * k - 1)).card : ℝ) *
          (3 * (x : ℝ) * Real.exp (-(B : ℝ) / 16) +
            (40 * (B : ℝ) + 1) * ((GoldbachTypeI.q1n x : ℝ) ^ (40 * B)) * E0) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (B : ℝ) ^ (3 * k) *
          (3 * (x : ℝ) * Real.exp (-(B : ℝ) / 16) +
            (40 * (B : ℝ) + 1) * ((GoldbachTypeI.q1n x : ℝ) ^ (40 * B)) * E0) :=
        mul_le_mul_of_nonneg_right hNumS (by positivity)
    _ = (x : ℝ) * (3 * ((B : ℝ) ^ (3 * k) * Real.exp (-(B : ℝ) / 16))) +
          (B : ℝ) ^ (3 * k) * (40 * (B : ℝ) + 1) * ((GoldbachTypeI.q1n x : ℝ) ^ (40 * B)) * E0 := by ring

/-! ### 3. Super-polylogarithmic decay of the Bonferroni main factor -/

private lemma q6j_main_factor_decay (k : ℕ) (c_mult : ℝ) (hc : 0 < c_mult) :
    ∀ᶠ x : ℕ in Filter.atTop,
      c_mult * ((GoldbachTypeI.q6j x : ℝ) ^ (3 * k) * Real.exp (-(GoldbachTypeI.q6j x : ℝ) / 16)) ≤
        1 / (2 * (Real.log (Real.log (x : ℝ))) ^ 4) := by
  have hlim_y : Filter.Tendsto (fun y : ℝ => (Real.log y) ^ (3 * k + 4) / y ^ (1 / 128 : ℝ))
      Filter.atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop ((3 * k + 4 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1 / 128)).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with y _
    rw [Real.rpow_natCast]
  have hlim_x : Filter.Tendsto
      (fun x : ℕ => (Real.log (Real.log (x : ℝ))) ^ (3 * k + 4) / (Real.log (x : ℝ)) ^ (1 / 128 : ℝ))
      Filter.atTop (nhds 0) :=
    (hlim_y.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have hC_pos : 0 < 2 * c_mult * Real.exp 1 := by positivity
  have hev_lim := hlim_x.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * c_mult * Real.exp 1)))
  have hev_big := Filter.eventually_ge_atTop (Nat.ceil (Real.exp (Real.exp 200)) + 1)
  filter_upwards [hev_lim, hev_big] with x hlt hxbig
  have hx16 : 16 ≤ x := by
    have h1 : Real.exp 200 ≤ (x : ℝ) := by
      have h2 : Real.exp (Real.exp 200) ≤ (x : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hxbig)
      linarith [Real.add_one_le_exp (Real.exp 200), h2]
    have h2 : (16 : ℝ) ≤ Real.exp 200 := by
      have : (16 : ℝ) ≤ 200 + 1 := by norm_num
      exact this.trans (Real.add_one_le_exp 200)
    exact_mod_cast h2.trans h1
  have hL2_ge200 : 200 ≤ Real.log (Real.log (x : ℝ)) := by
    have h1 : Real.exp (Real.exp 200) ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hxbig)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h3
  have hL2_pos : 0 < Real.log (Real.log (x : ℝ)) := by linarith
  have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hB_le : (GoldbachTypeI.q6j x : ℝ) ≤ Real.log (Real.log (x : ℝ)) := by
    have h1 := GoldbachTypeI.q8b hx16
    linarith
  have hB_ge : (1 / 8 : ℝ) * Real.log (Real.log (x : ℝ)) - 1 ≤ (GoldbachTypeI.q6j x : ℝ) := by
    unfold GoldbachTypeI.q6j
    have hlog2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : (1 / 8 : ℝ) * Real.log (Real.log (x : ℝ)) ≤
        (1 / 10 : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      nlinarith
    have hfl := Nat.lt_floor_add_one ((1 / 10 : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log 2)
    linarith
  have hexp_le : Real.exp (-(GoldbachTypeI.q6j x : ℝ) / 16) ≤
      Real.exp 1 / (Real.log (x : ℝ)) ^ (1 / 128 : ℝ) := by
    have h1 : -(GoldbachTypeI.q6j x : ℝ) / 16 ≤ 1 - (1 / 128 : ℝ) * Real.log (Real.log (x : ℝ)) := by linarith
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_sub] at h2
    rw [Real.rpow_def_of_pos hLpos, mul_comm (Real.log (Real.log (x : ℝ))) (1 / 128 : ℝ)]
    exact h2
  have hpow_le : (GoldbachTypeI.q6j x : ℝ) ^ (3 * k) ≤ (Real.log (Real.log (x : ℝ))) ^ (3 * k) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le (3 * k)
  have hstep1 : c_mult * ((GoldbachTypeI.q6j x : ℝ) ^ (3 * k) * Real.exp (-(GoldbachTypeI.q6j x : ℝ) / 16)) *
      (Real.log (Real.log (x : ℝ))) ^ 4 ≤
      c_mult * Real.exp 1 *
        ((Real.log (Real.log (x : ℝ))) ^ (3 * k + 4) / (Real.log (x : ℝ)) ^ (1 / 128 : ℝ)) := by
    have hm1 : (GoldbachTypeI.q6j x : ℝ) ^ (3 * k) * Real.exp (-(GoldbachTypeI.q6j x : ℝ) / 16) ≤
        (Real.log (Real.log (x : ℝ))) ^ (3 * k) * (Real.exp 1 / (Real.log (x : ℝ)) ^ (1 / 128 : ℝ)) :=
      mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (by positivity)
    have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 hc.le) (pow_nonneg hL2_pos.le 4)
    have heq : c_mult * ((Real.log (Real.log (x : ℝ))) ^ (3 * k) *
          (Real.exp 1 / (Real.log (x : ℝ)) ^ (1 / 128 : ℝ))) * (Real.log (Real.log (x : ℝ))) ^ 4 =
        c_mult * Real.exp 1 *
          ((Real.log (Real.log (x : ℝ))) ^ (3 * k + 4) / (Real.log (x : ℝ)) ^ (1 / 128 : ℝ)) := by
      rw [pow_add]; ring
    exact hm2.trans_eq heq
  have hstep2 : c_mult * Real.exp 1 *
      ((Real.log (Real.log (x : ℝ))) ^ (3 * k + 4) / (Real.log (x : ℝ)) ^ (1 / 128 : ℝ)) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlt.le (show 0 ≤ c_mult * Real.exp 1 by positivity)
    have hne : c_mult * Real.exp 1 ≠ 0 := by positivity
    have heq : c_mult * Real.exp 1 * (1 / (2 * c_mult * Real.exp 1)) = 1 / 2 := by
      field_simp [hne]
    linarith only [h1, heq]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Real.log (Real.log (x : ℝ))) ^ 4)]
  have hcomb := hstep1.trans hstep2
  linarith only [hcomb]

private lemma q1n_pow_40B_le (x : ℕ) (hx16 : 16 ≤ x) :
    ((GoldbachTypeI.q1n x : ℝ) ^ (40 * GoldbachTypeI.q6j x)) ≤
      Real.exp (80 * (Real.log (x : ℝ)) ^ (2 / 5 : ℝ)) := by
  have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hZle : (GoldbachTypeI.q1n x : ℝ) ≤ Real.exp ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ)) :=
    Nat.floor_le (Real.exp_pos _).le
  have hBle : (GoldbachTypeI.q6j x : ℝ) ≤ (1 / 5 : ℝ) * Real.log (Real.log (x : ℝ)) :=
    GoldbachTypeI.q8b hx16
  have hLL : Real.log (Real.log (x : ℝ)) ≤ 10 * (Real.log (x : ℝ)) ^ (1 / 10 : ℝ) := by
    have h1 : (1 / 10 : ℝ) * Real.log (Real.log (x : ℝ)) ≤ (Real.log (x : ℝ)) ^ (1 / 10 : ℝ) := by
      have hr : Real.log ((Real.log (x : ℝ)) ^ (1 / 10 : ℝ)) = (1 / 10 : ℝ) * Real.log (Real.log (x : ℝ)) :=
        Real.log_rpow hLpos (1 / 10 : ℝ)
      rw [← hr]
      exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos _)).trans (by linarith)
    linarith
  have hProd : ((40 * GoldbachTypeI.q6j x : ℕ) : ℝ) * (Real.log (x : ℝ)) ^ (3 / 10 : ℝ) ≤
      80 * (Real.log (x : ℝ)) ^ (2 / 5 : ℝ) := by
    push_cast
    calc 40 * (GoldbachTypeI.q6j x : ℝ) * (Real.log (x : ℝ)) ^ (3 / 10 : ℝ)
        ≤ 40 * ((1 / 5 : ℝ) * (10 * (Real.log (x : ℝ)) ^ (1 / 10 : ℝ))) * (Real.log (x : ℝ)) ^ (3 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (by positivity)
      _ = 80 * ((Real.log (x : ℝ)) ^ (1 / 10 : ℝ) * (Real.log (x : ℝ)) ^ (3 / 10 : ℝ)) := by ring
      _ = 80 * (Real.log (x : ℝ)) ^ ((1 / 10 : ℝ) + (3 / 10 : ℝ)) := by rw [← Real.rpow_add hLpos]
      _ = 80 * (Real.log (x : ℝ)) ^ (2 / 5 : ℝ) := by congr 2; norm_num
  calc (GoldbachTypeI.q1n x : ℝ) ^ (40 * GoldbachTypeI.q6j x)
      ≤ (Real.exp ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ))) ^ (40 * GoldbachTypeI.q6j x) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hZle _
    _ = Real.exp (((40 * GoldbachTypeI.q6j x : ℕ) : ℝ) * (Real.log (x : ℝ)) ^ (3 / 10 : ℝ)) := by
        rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (80 * (Real.log (x : ℝ)) ^ (2 / 5 : ℝ)) := Real.exp_le_exp.mpr hProd

/-! ### 4. Atypical dyadic bound for primes (`vonMangoldt`) -/

theorem atypical_prime_dyadic_bound (b : ℤ) (hb : b ≠ 0) (k : ℕ) :
    ∃ x0 : ℕ, 16 ≤ x0 ∧ Int.natAbs b < x0 ∧
      ∀ x : ℕ, x0 ≤ x →
        (∑ n ∈ Finset.Ioc x (2 * x),
          if ¬ GoldbachTypeI.qhl x (Int.natAbs b) k (shiftNat b n) then
            ArithmeticFunction.vonMangoldt n else 0) ≤
          (x : ℝ) / (Real.log (Real.log (x : ℝ))) ^ 2 := by
  set h : ℕ := Int.natAbs b
  have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hb)
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨max 16 (h + 1), le_max_left _ _, by omega, fun x hx => ?_⟩
    have hZ : (∑ n ∈ Finset.Ioc x (2 * x),
        if ¬ GoldbachTypeI.qhl x h 0 (shiftNat b n) then ArithmeticFunction.vonMangoldt n else 0) = 0 := by
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by unfold GoldbachTypeI.qhl; simp))]
    rw [hZ]; positivity
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  obtain ⟨xRec, _, hRec⟩ :=
    GoldbachTypeI.q56 (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) grh_q7f_half
  obtain ⟨Cap, hCap, hAP_raw⟩ := grh_ap_shift_bound
  have hPsiLt : GoldbachQuasiRh.q11 (1 / 2 : ℝ) < 1 := GoldbachQuasiRh.qbn (by norm_num)
  let γ : ℝ := (1 - GoldbachQuasiRh.q11 (1 / 2 : ℝ)) / 4
  have hγPos : 0 < γ := by dsimp only [γ]; linarith
  have hEvMain := q6j_main_factor_decay k 3 (by norm_num)
  have hEvB : ∀ᶠ x : ℕ in Filter.atTop, 6 * k + 16 ≤ GoldbachTypeI.q6j x :=
    GoldbachTypeI.qhd.eventually_ge_atTop (6 * k + 16)
  have hEvZ1 : ∀ᶠ x : ℕ in Filter.atTop, Real.exp (80 * (Real.log (x : ℝ)) ^ (2 / 5 : ℝ)) ≤ (x : ℝ) ^ γ :=
    GoldbachTypeI.q4n (by norm_num) hγPos
  have hEvZ2 : ∀ᶠ x : ℕ in Filter.atTop, Real.exp (80 * (Real.log (x : ℝ)) ^ (2 / 5 : ℝ)) ≤ (x : ℝ) ^ (1 / 2 : ℝ) :=
    GoldbachTypeI.q4n (by norm_num) (by norm_num)
  have hErrLim : Filter.Tendsto
      (fun x : ℕ => (32 * Cap * (41 : ℝ) ^ (3 * k + 1)) * ((x : ℝ) ^ (-(3 * γ)) * (Real.log (x : ℝ)) ^ (3 * k + 7)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul (GoldbachTypeI.q4x (by linarith : -(3 * γ) < 0) (3 * k + 7)))
  have hEvErr : ∀ᶠ x : ℕ in Filter.atTop,
      (32 * Cap * (41 : ℝ) ^ (3 * k + 1)) * ((x : ℝ) ^ (-(3 * γ)) * (Real.log (x : ℝ)) ^ (3 * k + 7)) ≤ 1 / 2 := by
    filter_upwards [hErrLim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx using hx.le
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.mp
    (hEvMain.and (hEvB.and (hEvZ1.and (hEvZ2.and (hEvErr.and
      (Filter.eventually_ge_atTop (max (max xRec (h + 1)) (Nat.ceil (Real.exp (Real.exp 4)) + 1))))))))
  refine ⟨max 16 x1, le_max_left _ _, ?_, fun x hx => ?_⟩
  · have hx1_ge := (hx1 x1 le_rfl).2.2.2.2.2
    have hh_lt : h + 1 ≤ x1 := ((le_max_right xRec (h + 1)).trans (le_max_left _ _)).trans hx1_ge
    omega
  · obtain ⟨hMainSmall, hBbig, hZ1, hZ2, hErrSmall, hx_ge_base⟩ := hx1 x ((le_max_right 16 x1).trans hx)
    have hx16 : 16 ≤ x := (le_max_left 16 x1).trans hx
    have hxRec_le : xRec ≤ x := ((le_max_left xRec (h + 1)).trans (le_max_left _ _)).trans hx_ge_base
    have hh_lt : h < x := by
      have : h + 1 ≤ x := ((le_max_right xRec (h + 1)).trans (le_max_left _ _)).trans hx_ge_base
      omega
    have hh2 : h ≤ x ^ 2 := by nlinarith
    have hL2_ge4 : 4 ≤ Real.log (Real.log (x : ℝ)) := by
      have h1 : Real.exp (Real.exp 4) ≤ (x : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le ((le_max_right _ _).trans hx_ge_base))
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at h3
    have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have hxPos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hZpowB := q1n_pow_40B_le x hx16
    let E0 : ℝ := Cap * ((2 * x : ℕ) : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ)) * (4 * Real.log (x : ℝ)) ^ 2
    have hAP_inst : ∀ T : Finset ℕ,
        (∀ p ∈ T, Nat.Prime p ∧ Nat.Coprime p h ∧ p ≤ GoldbachTypeI.q1n x) →
        T.card ≤ 40 * GoldbachTypeI.q6j x →
        |(∑ n ∈ Finset.Ioc x (2 * x), if (∏ p ∈ T, p) ∣ shiftNat b n then ArithmeticFunction.vonMangoldt n else 0) -
          (x : ℝ) * ∏ p ∈ T, (1 / ((p : ℝ) - 1))| ≤ E0 := by
      intro T hT hTcard
      set d : ℕ := ∏ p ∈ T, p
      have hd1 : 1 ≤ d := Finset.one_le_prod fun p hp => (hT p hp).1.one_le
      have hd_cop : Nat.Coprime d h := Nat.Coprime.prod_left fun p hp => (hT p hp).2.1
      have htot_eq : (Nat.totient d : ℝ) = ∏ p ∈ T, ((p : ℝ) - 1) := by
        have hnat : Nat.totient d = ∏ p ∈ T, (p - 1) := by
          dsimp only [d]
          clear hTcard hd1 hd_cop
          induction T using Finset.induction_on with
          | empty => simp
          | insert q s hqs ih =>
            have hqpr := (hT q (Finset.mem_insert_self q s)).1
            have hcop_qs : Nat.Coprime q (∏ p ∈ s, p) :=
              Nat.Coprime.prod_right fun p hp =>
                (Nat.coprime_primes hqpr (hT p (Finset.mem_insert_of_mem hp)).1).mpr
                  (fun heq => hqs (heq ▸ hp))
            rw [Finset.prod_insert hqs, Finset.prod_insert hqs,
              Nat.totient_mul hcop_qs, Nat.totient_prime hqpr,
              ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))]
        rw [hnat, Nat.cast_prod]
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [Nat.cast_sub (hT p hp).1.one_le, Nat.cast_one]
      have hprod_eq : (x : ℝ) * ∏ p ∈ T, (1 / ((p : ℝ) - 1)) = (x : ℝ) / (Nat.totient d : ℝ) := by
        rw [htot_eq, Finset.prod_div_distrib, Finset.prod_const_one, mul_one_div]
      rw [hprod_eq]
      have hraw := hAP_raw b x d hh_lt (by omega) hd1 hd_cop
      have hZ1 : 1 ≤ GoldbachTypeI.q1n x := Nat.le_floor (Real.one_le_exp (Real.rpow_nonneg hLpos.le _))
      have hd_le_half : (d : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : d ≤ (GoldbachTypeI.q1n x) ^ T.card := by
          calc d ≤ ∏ _p ∈ T, GoldbachTypeI.q1n x := Finset.prod_le_prod (fun p hp => (hT p hp).2.2)
            _ = (GoldbachTypeI.q1n x) ^ T.card := by rw [Finset.prod_const]
        have h2 : (GoldbachTypeI.q1n x) ^ T.card ≤ (GoldbachTypeI.q1n x) ^ (40 * GoldbachTypeI.q6j x) :=
          Nat.pow_le_pow_right hZ1 hTcard
        have h3 : (d : ℝ) ≤ (GoldbachTypeI.q1n x : ℝ) ^ (40 * GoldbachTypeI.q6j x) := by
          exact_mod_cast h1.trans h2
        exact h3.trans (hZpowB.trans hZ2)
      have hlog_le : Real.log (4 * (d : ℝ) * (x : ℝ)) ≤ 4 * Real.log (x : ℝ) := by
        have hdx : (d : ℝ) ≤ (x : ℝ) := hd_le_half.trans (by
          have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ x by omega) : (1 : ℝ) ≤ (x : ℝ))
            (by norm_num : (1 / 2 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at this)
        have h4x : 4 * (d : ℝ) * (x : ℝ) ≤ (x : ℝ) ^ (4 : ℕ) := by
          have hx16R : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx16
          have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          nlinarith [sq_nonneg ((x : ℝ) - 4)]
        have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        calc Real.log (4 * (d : ℝ) * (x : ℝ)) ≤ Real.log ((x : ℝ) ^ (4 : ℕ)) :=
              Real.log_le_log (by positivity) h4x
          _ = 4 * Real.log (x : ℝ) := by rw [Real.log_pow]; norm_num
      have hlog_nn : 0 ≤ Real.log (4 * (d : ℝ) * (x : ℝ)) := by
        have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have hx2R : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 2 ≤ x by omega)
        exact Real.log_nonneg (by nlinarith)
      refine hraw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le 2) (by positivity))
    have hcore := atypical_bonferroni_core hx16 hk1 hBbig (fun j hj => hRec x h hxRec_le hh1 hh2 j hj)
      (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) (shiftNat b)
      (fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        exact one_div_le_one_div_of_le (by linarith) (by linarith))
      (fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith)
      (by dsimp only [E0]; positivity) hAP_inst
    set B := GoldbachTypeI.q6j x
    have hBleL : (B : ℝ) ≤ Real.log (x : ℝ) :=
      (GoldbachTypeI.q8b hx16).trans (by
        have h1 : Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) :=
          (Real.log_le_sub_one_of_pos hLpos).trans (by linarith)
        linarith)
    have hL2_le_L : Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) :=
      (Real.log_le_sub_one_of_pos hLpos).trans (by linarith)
    have hErr_part :
        (B : ℝ) ^ (3 * k) * (40 * (B : ℝ) + 1) * ((GoldbachTypeI.q1n x : ℝ) ^ (40 * B)) * E0 ≤
          (x : ℝ) / (2 * (Real.log (Real.log (x : ℝ))) ^ 4) := by
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
      have h41 : 40 * (B : ℝ) + 1 ≤ 41 * Real.log (x : ℝ) := by linarith
      have hPowB : (B : ℝ) ^ (3 * k) * (40 * (B : ℝ) + 1) ≤ (41 : ℝ) ^ (3 * k + 1) * (Real.log (x : ℝ)) ^ (3 * k + 1) := by
        calc (B : ℝ) ^ (3 * k) * (40 * (B : ℝ) + 1)
            ≤ (Real.log (x : ℝ)) ^ (3 * k) * (41 * Real.log (x : ℝ)) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hBleL _) h41 (by positivity) (by positivity)
          _ = 41 * (Real.log (x : ℝ)) ^ (3 * k + 1) := by rw [pow_succ]; ring
          _ ≤ (41 : ℝ) ^ (3 * k + 1) * (Real.log (x : ℝ)) ^ (3 * k + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc (41 : ℝ) = (41 : ℝ) ^ 1 := (pow_one 41).symm
                _ ≤ (41 : ℝ) ^ (3 * k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2xPow : ((2 * x : ℕ) : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ)) ≤
          2 * (x : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hxPos.le]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (2 : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hPsiLt.le
          _ = 2 := Real.rpow_one 2
      have hXexp : (x : ℝ) ^ γ * (x : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ)) = (x : ℝ) * (x : ℝ) ^ (-(3 * γ)) := by
        rw [← Real.rpow_add hxPos, show (x : ℝ) * (x : ℝ) ^ (-(3 * γ)) = (x : ℝ) ^ (1 : ℝ) * (x : ℝ) ^ (-(3 * γ)) by
          rw [Real.rpow_one], ← Real.rpow_add hxPos]
        congr 1; dsimp only [γ]; ring
      have hL2_4_le : (Real.log (Real.log (x : ℝ))) ^ 4 ≤ (Real.log (x : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by linarith) hL2_le_L 4
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Real.log (Real.log (x : ℝ))) ^ 4)]
      have hmul_L4 :
          (B : ℝ) ^ (3 * k) * (40 * (B : ℝ) + 1) * ((GoldbachTypeI.q1n x : ℝ) ^ (40 * B)) * E0 *
            (Real.log (Real.log (x : ℝ))) ^ 4 ≤
          (x : ℝ) * ((32 * Cap * (41 : ℝ) ^ (3 * k + 1)) *
            ((x : ℝ) ^ (-(3 * γ)) * (Real.log (x : ℝ)) ^ (3 * k + 7))) := by
        dsimp only [E0]
        calc _ ≤ ((41 : ℝ) ^ (3 * k + 1) * (Real.log (x : ℝ)) ^ (3 * k + 1)) * ((x : ℝ) ^ γ) *
                (Cap * (2 * (x : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ))) * (4 * Real.log (x : ℝ)) ^ 2) *
                (Real.log (x : ℝ)) ^ 4 := by
              refine mul_le_mul ?_ hL2_4_le (by positivity) (by positivity)
              exact mul_le_mul (mul_le_mul hPowB (hZpowB.trans hZ1) (by positivity) (by positivity))
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2xPow hCap.le) (by positivity))
                (by positivity) (by positivity)
          _ = (32 * Cap * (41 : ℝ) ^ (3 * k + 1)) *
                (((x : ℝ) ^ γ * (x : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ))) * (Real.log (x : ℝ)) ^ (3 * k + 7)) := by
              rw [show 3 * k + 7 = (3 * k + 1) + 2 + 4 by omega, pow_add, pow_add]; ring
          _ = (x : ℝ) * ((32 * Cap * (41 : ℝ) ^ (3 * k + 1)) *
                ((x : ℝ) ^ (-(3 * γ)) * (Real.log (x : ℝ)) ^ (3 * k + 7))) := by rw [hXexp]; ring
      have hbd := hmul_L4.trans (mul_le_mul_of_nonneg_left hErrSmall hxPos.le)
      linarith only [hbd]
    have hMain_part : (x : ℝ) * (3 * ((B : ℝ) ^ (3 * k) * Real.exp (-(B : ℝ) / 16))) ≤
        (x : ℝ) / (2 * (Real.log (Real.log (x : ℝ))) ^ 4) := by
      have hm := mul_le_mul_of_nonneg_left hMainSmall hxPos.le
      have heq : (x : ℝ) * (1 / (2 * (Real.log (Real.log (x : ℝ))) ^ 4)) =
          (x : ℝ) / (2 * (Real.log (Real.log (x : ℝ))) ^ 4) := by ring
      linarith only [hm, heq]
    have hsum_bd : (x : ℝ) / (2 * (Real.log (Real.log (x : ℝ))) ^ 4) +
        (x : ℝ) / (2 * (Real.log (Real.log (x : ℝ))) ^ 4) ≤
        (x : ℝ) / (Real.log (Real.log (x : ℝ))) ^ 2 := by
      have heq : (x : ℝ) / (2 * (Real.log (Real.log (x : ℝ))) ^ 4) +
          (x : ℝ) / (2 * (Real.log (Real.log (x : ℝ))) ^ 4) =
          (x : ℝ) / (Real.log (Real.log (x : ℝ))) ^ 4 := by ring
      rw [heq]
      refine div_le_div_of_nonneg_left hxPos.le (by positivity) ?_
      exact pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 4)
    linarith only [hcore, hMain_part, hErr_part, hsum_bd]

/-! ### 5. Second moment of `rho` and atypical dyadic bound for integers -/

private lemma sum_rho_sq_Icc_le (y : ℕ) :
    (∑ m ∈ Finset.Icc 1 y, (rho m) ^ 2) ≤ 32 * (y : ℝ) := by
  let v : ℕ → ℝ := fun p => (2 * (p : ℝ) - 3) / ((p : ℝ) - 2) ^ 2
  let w2 : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), v p
  have hv_nn : ∀ p : ℕ, 2 < p → 0 ≤ v p := fun p hp => by
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    dsimp only [v]; exact div_nonneg (by linarith) (by positivity)
  have hrho_sq_le : ∀ m ∈ Finset.Icc 1 y,
      (rho m) ^ 2 ≤ ∑ d ∈ m.divisors.filter (fun d => Squarefree d ∧ Odd d), w2 d := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hrho_eq : (rho m) ^ 2 = ∑ s ∈ (m.primeFactors.filter (fun p => 2 < p)).powerset, ∏ p ∈ s, v p := by
      unfold rho
      rw [← Finset.prod_pow]
      have hstep : ∀ p ∈ m.primeFactors.filter (fun p => 2 < p),
          (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 = v p + 1 := fun p hp => by
        have hgt : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
        have hne : (p : ℝ) - 2 ≠ 0 := by linarith
        dsimp only [v]; field_simp [hne]; ring
      rw [Finset.prod_congr rfl hstep]
      have hpa := Finset.prod_add v (fun _ : ℕ => (1 : ℝ)) (m.primeFactors.filter (fun p => 2 < p))
      simpa only [Finset.prod_const_one, mul_one] using hpa
    rw [hrho_eq]
    have hsq_gen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 2 < p) → Squarefree (∏ p ∈ s, p) := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert p t hpt ih =>
        intro hpr_t; rw [Finset.prod_insert hpt]
        have hp_pr := (hpr_t p (Finset.mem_insert_self p t)).1
        have hcop : Nat.Coprime p (∏ q ∈ t, q) := Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hp_pr (hpr_t q (Finset.mem_insert_of_mem hq)).1).mpr (fun heq => hpt (heq ▸ hq))
        exact (Nat.squarefree_mul hcop).mpr ⟨hp_pr.squarefree, ih (fun q hq => hpr_t q (Finset.mem_insert_of_mem hq))⟩
    have hodd_gen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 2 < p) → Odd (∏ p ∈ s, p) := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; exact odd_one
      | insert p t hpt ih =>
        intro hpr_t; rw [Finset.prod_insert hpt]
        have hp_info := hpr_t p (Finset.mem_insert_self p t)
        exact (hp_info.1.odd_of_ne_two (by omega)).mul (ih (fun q hq => hpr_t q (Finset.mem_insert_of_mem hq)))
    have hpf_eq : ∀ s ∈ (m.primeFactors.filter (fun p => 2 < p)).powerset,
        (∏ p ∈ s, p).primeFactors.filter (fun p => 2 < p) = s := by
      intro s hs
      have hs_sub := Finset.mem_powerset.mp hs
      have hpr_s : ∀ p ∈ s, p.Prime ∧ 2 < p := fun p hp =>
        ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hs_sub hp)).1, (Finset.mem_filter.mp (hs_sub hp)).2⟩
      ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨⟨hp, hdvd, _⟩, _⟩
        obtain ⟨q, hqs, hpq⟩ := hp.prime.exists_mem_finset_dvd hdvd
        exact ((Nat.prime_dvd_prime_iff_eq hp (hpr_s q hqs).1).mp hpq) ▸ hqs
      · intro hps
        have hne : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hpr_s q hq).1.ne_zero
        exact ⟨⟨(hpr_s p hps).1, Finset.dvd_prod_of_mem _ hps, hne⟩, (hpr_s p hps).2⟩
    have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p)
        ((m.primeFactors.filter (fun p => 2 < p)).powerset : Set (Finset ℕ)) := fun s1 hs1 s2 hs2 heq => by
      dsimp only at heq; rw [← hpf_eq s1 hs1, heq, hpf_eq s2 hs2]
    have himg_eq : (∑ s ∈ (m.primeFactors.filter (fun p => 2 < p)).powerset, ∏ p ∈ s, v p) =
        ∑ d ∈ (m.primeFactors.filter (fun p => 2 < p)).powerset.image (fun s => ∏ p ∈ s, p), w2 d := by
      rw [Finset.sum_image (fun s1 hs1 s2 hs2 heq => hinj hs1 hs2 heq)]
      refine Finset.sum_congr rfl fun s hs => by dsimp only [w2]; rw [hpf_eq s hs]
    rw [himg_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun d _ _ => ?_)
    · rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
      have hs_sub := Finset.mem_powerset.mp hs
      have hpr_s : ∀ p ∈ s, p.Prime ∧ 2 < p := fun p hp =>
        ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hs_sub hp)).1, (Finset.mem_filter.mp (hs_sub hp)).2⟩
      have hdvd : (∏ p ∈ s, p) ∣ m :=
        dvd_trans (Finset.prod_dvd_prod_of_subset s m.primeFactors id
          (hs_sub.trans (Finset.filter_subset _ _))) (Nat.prod_primeFactors_dvd m)
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, hsq_gen s hpr_s, hodd_gen s hpr_s⟩
    · exact Finset.prod_nonneg fun p hp => hv_nn p (Finset.mem_filter.mp hp).2
  have hswap : (∑ m ∈ Finset.Icc 1 y, ∑ d ∈ m.divisors.filter (fun d => Squarefree d ∧ Odd d), w2 d) ≤
      (y : ℝ) * ∑ d ∈ (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ Odd d), w2 d / (d : ℝ) := by
    have hstep1 :
        (∑ m ∈ Finset.Icc 1 y, ∑ d ∈ m.divisors.filter (fun d => Squarefree d ∧ Odd d), w2 d) =
        ∑ d ∈ (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ Odd d),
          (((Finset.Icc 1 y).filter (fun m => d ∣ m)).card : ℝ) * w2 d := by
      have hl : (∑ m ∈ Finset.Icc 1 y, ∑ d ∈ m.divisors.filter (fun d => Squarefree d ∧ Odd d), w2 d) =
          ∑ m ∈ Finset.Icc 1 y, ∑ d ∈ (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ Odd d),
            if d ∣ m then w2 d else 0 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmI := Finset.mem_Icc.mp hm
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hd, _⟩, hsq, hodd⟩
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hmI.2⟩, hsq, hodd⟩, hd⟩
        · rintro ⟨⟨_, hsq, hodd⟩, hd⟩
          exact ⟨⟨hd, by omega⟩, hsq, hodd⟩
      rw [hl, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hstep1, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hcard_le : ((Finset.Icc 1 y).filter (fun m => d ∣ m)).card ≤ y / d := by
      have hinj : Set.InjOn (fun m => m / d) (((Finset.Icc 1 y).filter (fun m => d ∣ m)) : Set ℕ) :=
        fun m1 hm1 m2 hm2 heq => by
          dsimp only at heq
          calc m1 = d * (m1 / d) := (Nat.mul_div_cancel' (Finset.mem_filter.mp hm1).2).symm
            _ = d * (m2 / d) := by rw [heq]
            _ = m2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm2).2
      have hmaps : Set.MapsTo (fun m => m / d)
          (((Finset.Icc 1 y).filter (fun m => d ∣ m)) : Set ℕ) ((Finset.Icc 1 (y / d)) : Set ℕ) := fun m hm => by
        have hm' := Finset.mem_filter.mp hm
        have hmI := Finset.mem_Icc.mp hm'.1
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hm'.2) hd1, Nat.div_le_div_right hmI.2⟩)
      exact (Finset.card_le_card_of_injOn (fun m => m / d) hmaps hinj).trans (by simp)
    have hcard_real : (((Finset.Icc 1 y).filter (fun m => d ∣ m)).card : ℝ) ≤ (y : ℝ) / (d : ℝ) :=
      (by exact_mod_cast hcard_le : _ ≤ ((y / d : ℕ) : ℝ)).trans Nat.cast_div_le
    have hw_nn : 0 ≤ w2 d := Finset.prod_nonneg fun p hp => hv_nn p (Finset.mem_filter.mp hp).2
    calc (((Finset.Icc 1 y).filter (fun m => d ∣ m)).card : ℝ) * w2 d
        ≤ ((y : ℝ) / (d : ℝ)) * w2 d := mul_le_mul_of_nonneg_right hcard_real hw_nn
      _ = (y : ℝ) * (w2 d / (d : ℝ)) := by ring
  have hprod_bd :
      (∑ d ∈ (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ Odd d), w2 d / (d : ℝ)) ≤ 32 := by
    let P : Finset ℕ := (Finset.Icc 3 y).filter Nat.Prime
    let gP : Finset ℕ → ℝ := fun s => ∏ p ∈ s, (v p / (p : ℝ))
    have hsub :
        (∑ d ∈ (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ Odd d), w2 d / (d : ℝ)) ≤
        ∑ s ∈ P.powerset, gP s := by
      have hpf_odd : ∀ d : ℕ, Odd d → d.primeFactors.filter (fun p => 2 < p) = d.primeFactors := fun d hodd =>
        Finset.filter_true_of_mem fun p hp => by
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hne2 : p ≠ 2 := fun h => by
            subst h; have h2d := Nat.dvd_of_mem_primeFactors hp; rw [Nat.odd_iff] at hodd; omega
          have := hpr.two_le; omega
      have hterm : ∀ d ∈ (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ Odd d),
          w2 d / (d : ℝ) = gP (d.primeFactors.filter (fun p => 2 < p)) := fun d hd => by
        have hd' := Finset.mem_filter.mp hd
        have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd'.2.1]
        dsimp only [w2, gP]
        rw [hpf_odd d hd'.2.2, hd_eq, ← Finset.prod_div_distrib]
      rw [Finset.sum_congr rfl hterm]
      have hinj : Set.InjOn (fun d : ℕ => d.primeFactors.filter (fun p => 2 < p))
          (((Finset.Icc 1 y).filter (fun d => Squarefree d ∧ Odd d)) : Set ℕ) := fun d1 hd1 d2 hd2 heq => by
        dsimp only at heq
        have h1 := Finset.mem_filter.mp hd1; have h2 := Finset.mem_filter.mp hd2
        rw [hpf_odd d1 h1.2.2, hpf_odd d2 h2.2.2] at heq
        rw [← Nat.prod_primeFactors_of_squarefree h1.2.1, heq, Nat.prod_primeFactors_of_squarefree h2.2.1]
      rw [← Finset.sum_image (f := gP) (fun d1 hd1 d2 hd2 h => hinj hd1 hd2 h)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) (fun s hs _ => ?_)
      · rcases Finset.mem_image.mp hs with ⟨d, hd, rfl⟩
        have hd' := Finset.mem_filter.mp hd; have hdI := Finset.mem_Icc.mp hd'.1
        refine Finset.mem_powerset.mpr fun p hp => ?_
        have hp' := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
          (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp'.1)).trans hdI.2⟩,
          Nat.prime_of_mem_primeFactors hp'.1⟩
      · exact Finset.prod_nonneg fun p hp =>
          div_nonneg (hv_nn p (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)).1).1; omega))
            (Nat.cast_nonneg p)
    have hpow_eq : (∑ s ∈ P.powerset, gP s) = ∏ p ∈ P, (1 + v p / (p : ℝ)) := by
      have hpa := Finset.prod_add (fun p : ℕ => v p / (p : ℝ)) (fun _ : ℕ => (1 : ℝ)) P
      simp only [Finset.prod_const_one, mul_one] at hpa
      dsimp only [gP]; rw [← hpa]
      exact Finset.prod_congr rfl fun _ _ => by ring
    have hexp_le : (∏ p ∈ P, (1 + v p / (p : ℝ))) ≤ Real.exp (∑ p ∈ P, (v p / (p : ℝ))) := by
      rw [Real.exp_sum]
      refine prod_le_prod_nonneg_atyp (fun p hp => ?_) (fun p _ => ?_)
      · have hnn : 0 ≤ v p / (p : ℝ) := div_nonneg (hv_nn p (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega)) (Nat.cast_nonneg p)
        linarith
      · linarith [Real.add_one_le_exp (v p / (p : ℝ))]
    have hsum_le3 : (∑ p ∈ P, (v p / (p : ℝ))) ≤ 3 := by
      let P5 : Finset ℕ := P.filter (fun p => 5 ≤ p)
      have hP_split : (∑ p ∈ P, (v p / (p : ℝ))) ≤ 1 + ∑ p ∈ P5, (v p / (p : ℝ)) := by
        have hsub3 : P ⊆ insert 3 P5 := fun p hp => by
          have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          have hpr := (Finset.mem_filter.mp hp).2
          by_cases hp3 : p = 3
          · exact Finset.mem_insert.mpr (Or.inl hp3)
          · have hne4 : p ≠ 4 := fun h => by subst h; norm_num at hpr
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp, by omega⟩))
        have hnn : ∀ p ∈ insert 3 P5, 0 ≤ v p / (p : ℝ) := fun p hp => by
          rcases Finset.mem_insert.mp hp with rfl | hp5
          · dsimp only [v]; norm_num
          · have h5 := (Finset.mem_filter.mp hp5).2
            exact div_nonneg (hv_nn p (by omega)) (Nat.cast_nonneg p)
        have h3nmem : 3 ∉ P5 := fun h => by have := (Finset.mem_filter.mp h).2; omega
        calc (∑ p ∈ P, (v p / (p : ℝ))) ≤ ∑ p ∈ insert 3 P5, (v p / (p : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub3 (fun p hp _ => hnn p hp)
          _ = v 3 / (3 : ℝ) + ∑ p ∈ P5, (v p / (p : ℝ)) := Finset.sum_insert h3nmem
          _ = 1 + ∑ p ∈ P5, (v p / (p : ℝ)) := by dsimp only [v]; norm_num
      have hP5_le : (∑ p ∈ P5, (v p / (p : ℝ))) ≤ 2 := by
        have hsub_Icc : (∑ p ∈ P5, (v p / (p : ℝ))) ≤ ∑ n ∈ Finset.Icc 5 (max y 5), (v n / (n : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun n hn _ => ?_)
          · have hp' := Finset.mem_filter.mp hp
            have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp'.1).1
            exact Finset.mem_Icc.mpr ⟨hp'.2, hpI.2.trans (le_max_left y 5)⟩
          · exact div_nonneg (hv_nn n (by have := (Finset.mem_Icc.mp hn).1; omega)) (Nat.cast_nonneg n)
        have htele : ∀ N : ℕ, 5 ≤ N → (∑ n ∈ Finset.Icc 5 N, (v n / (n : ℝ))) ≤ 2 := fun N hN => by
          have hstep : ∀ n ∈ Finset.Icc 5 N, v n / (n : ℝ) ≤ 2 * (1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2)) :=
            fun n hn => by
              have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
              have h1 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
              have h2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
              have heq : 2 * (1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2)) = 2 / (((n : ℝ) - 3) * ((n : ℝ) - 2)) := by
                field_simp [h1.ne', h2.ne']; ring
              dsimp only [v]
              rw [heq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
          have hsum1 := Finset.sum_le_sum hstep
          rw [← Finset.mul_sum] at hsum1
          have hIco : Finset.Icc 5 N = Finset.Ico 5 (N + 1) := by ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
          have hts : (∑ n ∈ Finset.Icc 5 N, (1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2))) = 1 / 2 - 1 / ((N : ℝ) - 2) := by
            rw [hIco]
            have hsub_eq : ∀ n : ℕ, 1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2) =
                -(1 / (((n + 1 : ℕ) : ℝ) - 3)) - -(1 / ((n : ℝ) - 3)) := fun n => by push_cast; ring
            simp_rw [hsub_eq]
            rw [Finset.sum_Ico_sub (f := fun n : ℕ => -(1 / ((n : ℝ) - 3))) (by omega : 5 ≤ N + 1)]
            push_cast; ring
          rw [hts] at hsum1
          have hN5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have hinv_nn : 0 ≤ 1 / ((N : ℝ) - 2) := div_nonneg zero_le_one (by linarith)
          linarith
        exact hsub_Icc.trans (htele (max y 5) (le_max_right y 5))
      linarith
    have hexp3 : Real.exp 3 ≤ 32 := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
        _ ≤ 3 * 3 * 3 := mul_le_mul (mul_le_mul he1 he1 (Real.exp_pos 1).le (by norm_num)) he1 (Real.exp_pos 1).le (by norm_num)
        _ ≤ 32 := by norm_num
    exact hsub.trans (hpow_eq.le.trans (hexp_le.trans ((Real.exp_le_exp.mpr hsum_le3).trans hexp3)))
  calc (∑ m ∈ Finset.Icc 1 y, (rho m) ^ 2)
      ≤ ∑ m ∈ Finset.Icc 1 y, ∑ d ∈ m.divisors.filter (fun d => Squarefree d ∧ Odd d), w2 d :=
        Finset.sum_le_sum hrho_sq_le
    _ ≤ (y : ℝ) * ∑ d ∈ (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ Odd d), w2 d / (d : ℝ) := hswap
    _ ≤ (y : ℝ) * 32 := mul_le_mul_of_nonneg_left hprod_bd (Nat.cast_nonneg y)
    _ = 32 * (y : ℝ) := by ring

private lemma count_dvd_Ioc_sub_div_le (a x d : ℕ) (hd : 1 ≤ d) :
    |(((Finset.Ioc a (a + x)).filter (fun m => d ∣ m)).card : ℝ) - (x : ℝ) / (d : ℝ)| ≤ 1 := by
  have hd_pos : 0 < d := by omega
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hcard_eq : ((Finset.Ioc a (a + x)).filter (fun m => d ∣ m)).card = (a + x) / d - a / d := by
    have hbij : ((Finset.Ioc a (a + x)).filter (fun m => d ∣ m)).card =
        (Finset.Ioc (a / d) ((a + x) / d)).card := by
      refine Finset.card_bij (fun m _ => m / d) (fun m hm => ?_) (fun m1 hm1 m2 hm2 heq => ?_) (fun q hq => ?_)
      · have hm' := Finset.mem_filter.mp hm
        have hmI := Finset.mem_Ioc.mp hm'.1
        rw [Finset.mem_Ioc]
        have hmul := Nat.mul_div_cancel' hm'.2
        constructor
        · by_contra hle; have h1 := Nat.mul_le_mul_left d (Nat.le_of_not_lt hle)
          have h2 := Nat.mul_div_le a d; omega
        · exact Nat.div_le_div_right hmI.2
      · have h1 := (Finset.mem_filter.mp hm1).2
        have h2 := (Finset.mem_filter.mp hm2).2
        calc m1 = d * (m1 / d) := (Nat.mul_div_cancel' h1).symm
          _ = d * (m2 / d) := by rw [heq]
          _ = m2 := Nat.mul_div_cancel' h2
      · rw [Finset.mem_Ioc] at hq
        refine ⟨d * q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right d q⟩,
          Nat.mul_div_cancel_left q hd_pos⟩
        · have h1 := Nat.lt_mul_div_succ a hd_pos
          have h2 : a / d + 1 ≤ q := hq.1
          nlinarith
        · exact (Nat.mul_le_mul_left d hq.2).trans (Nat.mul_div_le (a + x) d)
    rw [hbij, Nat.card_Ioc]
  rw [hcard_eq, Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right a x))]
  have h1_lo : ((a + x : ℕ) : ℝ) / (d : ℝ) - 1 ≤ (((a + x) / d : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hdR_pos]
    have hlt : a + x < d * ((a + x) / d + 1) := Nat.lt_mul_div_succ (a + x) hd_pos
    have hR : ((a + x : ℕ) : ℝ) < (d : ℝ) * ((((a + x) / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    linarith
  have h1_hi : (((a + x) / d : ℕ) : ℝ) ≤ ((a + x : ℕ) : ℝ) / (d : ℝ) := Nat.cast_div_le
  have h2_lo : (a : ℝ) / (d : ℝ) - 1 ≤ ((a / d : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hdR_pos]
    have hlt : a < d * (a / d + 1) := Nat.lt_mul_div_succ a hd_pos
    have hR : (a : ℝ) < (d : ℝ) * (((a / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    linarith
  have h2_hi : ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := Nat.cast_div_le
  have hadd_div : ((a + x : ℕ) : ℝ) / (d : ℝ) - (a : ℝ) / (d : ℝ) = (x : ℝ) / (d : ℝ) := by
    push_cast; ring
  rw [abs_le]
  constructor <;> linarith

theorem atypical_int_dyadic_bound (b : ℤ) (hb : b ≠ 0) (k : ℕ) :
    ∃ x0 : ℕ, 16 ≤ x0 ∧ Int.natAbs b < x0 ∧
      ∀ x : ℕ, x0 ≤ x →
        (∑ m ∈ shiftIoc b x,
          if ¬ GoldbachTypeI.qhl x (Int.natAbs b) k m then rfun b m else 0) ≤
          (x : ℝ) / (Real.log (Real.log (x : ℝ))) ^ 2 := by
  set h : ℕ := Int.natAbs b
  have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hb)
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨max 16 (h + 1), le_max_left _ _, by omega, fun x hx => ?_⟩
    have hZ : (∑ m ∈ shiftIoc b x,
        if ¬ GoldbachTypeI.qhl x h 0 m then rfun b m else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by unfold GoldbachTypeI.qhl; simp))]
    rw [hZ]; positivity
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  obtain ⟨xRec, _, hRec⟩ :=
    GoldbachTypeI.q56 (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) grh_q7f_half
  have hEvMain := q6j_main_factor_decay k 384 (by norm_num)
  have hEvB : ∀ᶠ x : ℕ in Filter.atTop, 6 * k + 16 ≤ GoldbachTypeI.q6j x :=
    GoldbachTypeI.qhd.eventually_ge_atTop (6 * k + 16)
  have hEvZ : ∀ᶠ x : ℕ in Filter.atTop, Real.exp (80 * (Real.log (x : ℝ)) ^ (2 / 5 : ℝ)) ≤ (x : ℝ) ^ (1 / 4 : ℝ) :=
    GoldbachTypeI.q4n (by norm_num) (by norm_num)
  have hErrLim : Filter.Tendsto
      (fun x : ℕ => (128 * (41 : ℝ) ^ (3 * k + 1)) * ((x : ℝ) ^ (-(3 / 4 : ℝ)) * (Real.log (x : ℝ)) ^ (3 * k + 5)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul (GoldbachTypeI.q4x (by norm_num : -(3 / 4 : ℝ) < 0) (3 * k + 5)))
  have hEvErr : ∀ᶠ x : ℕ in Filter.atTop,
      (128 * (41 : ℝ) ^ (3 * k + 1)) * ((x : ℝ) ^ (-(3 / 4 : ℝ)) * (Real.log (x : ℝ)) ^ (3 * k + 5)) ≤ 1 / 2 := by
    filter_upwards [hErrLim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx using hx.le
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.mp
    (hEvMain.and (hEvB.and (hEvZ.and (hEvErr.and
      (Filter.eventually_ge_atTop (max (max xRec (h + 1)) (Nat.ceil (Real.exp (Real.exp 4)) + 1)))))))
  refine ⟨max 16 x1, le_max_left _ _, ?_, fun x hx => ?_⟩
  · have hx1_ge := (hx1 x1 le_rfl).2.2.2.2
    have hh_lt : h + 1 ≤ x1 := ((le_max_right xRec (h + 1)).trans (le_max_left _ _)).trans hx1_ge
    omega
  · obtain ⟨hMainSmall, hBbig, hZ4, hErrSmall, hx_ge_base⟩ := hx1 x ((le_max_right 16 x1).trans hx)
    have hx16 : 16 ≤ x := (le_max_left 16 x1).trans hx
    have hxRec_le : xRec ≤ x := ((le_max_left xRec (h + 1)).trans (le_max_left _ _)).trans hx_ge_base
    have hh_lt : h < x := by
      have : h + 1 ≤ x := ((le_max_right xRec (h + 1)).trans (le_max_left _ _)).trans hx_ge_base
      omega
    have hh2 : h ≤ x ^ 2 := by nlinarith
    have hL2_ge4 : 4 ≤ Real.log (Real.log (x : ℝ)) := by
      have h1 : Real.exp (Real.exp 4) ≤ (x : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le ((le_max_right _ _).trans hx_ge_base))
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at h3
    have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have hxPos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hIoc_eq : shiftIoc b x = Finset.Ioc (shiftNat b x) (shiftNat b x + x) := by
      unfold shiftIoc
      have h1 := shiftNat_cast_of_gt (b := b) (n := x) (by omega)
      have h2 := shiftNat_cast_of_gt (b := b) (n := 2 * x) (by omega)
      have heq : shiftNat b (2 * x) = shiftNat b x + x := by omega
      rw [heq]
    have hAP_int : ∀ T : Finset ℕ,
        (∀ p ∈ T, Nat.Prime p ∧ Nat.Coprime p h ∧ p ≤ GoldbachTypeI.q1n x) →
        T.card ≤ 40 * GoldbachTypeI.q6j x →
        |(∑ m ∈ shiftIoc b x, if (∏ p ∈ T, p) ∣ m then (1 : ℝ) else 0) -
          (x : ℝ) * ∏ p ∈ T, (1 / (p : ℝ))| ≤ 1 := by
      intro T hT _
      set d : ℕ := ∏ p ∈ T, p
      have hd1 : 1 ≤ d := Finset.one_le_prod fun p hp => (hT p hp).1.one_le
      have hprod : (x : ℝ) * ∏ p ∈ T, (1 / (p : ℝ)) = (x : ℝ) / (d : ℝ) := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one, mul_one_div, Nat.cast_prod]
      rw [hIoc_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hprod]
      exact count_dvd_Ioc_sub_div_le (shiftNat b x) x d hd1
    have hcore := atypical_bonferroni_core hx16 hk1 hBbig (fun j hj => hRec x h hxRec_le hh1 hh2 j hj)
      (fun _ _ => zero_le_one) id
      (fun _ _ => le_rfl)
      (fun p hp => by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        exact div_le_div_of_nonneg_right (by norm_num) hp_pos.le)
      zero_le_one hAP_int
    set B := GoldbachTypeI.q6j x
    have hZpowB := q1n_pow_40B_le x hx16
    have hBleL : (B : ℝ) ≤ Real.log (x : ℝ) :=
      (GoldbachTypeI.q8b hx16).trans (by
        have h1 : Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) :=
          (Real.log_le_sub_one_of_pos hLpos).trans (by linarith)
        linarith)
    have hL2_le_L : Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) :=
      (Real.log_le_sub_one_of_pos hLpos).trans (by linarith)
    have hcard_bd :
        (((shiftIoc b x).filter (fun m => ¬ GoldbachTypeI.qhl x h k m)).card : ℝ) ≤
          (x : ℝ) / (128 * (Real.log (Real.log (x : ℝ))) ^ 4) := by
      have hcard_eq : (((shiftIoc b x).filter (fun m => ¬ GoldbachTypeI.qhl x h k m)).card : ℝ) =
          ∑ m ∈ shiftIoc b x, if ¬ GoldbachTypeI.qhl x h k m then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard_eq]
      dsimp only [id] at hcore
      have hMain_part : (x : ℝ) * (3 * ((B : ℝ) ^ (3 * k) * Real.exp (-(B : ℝ) / 16))) ≤
          (x : ℝ) / (256 * (Real.log (Real.log (x : ℝ))) ^ 4) := by
        have h1 : 3 * ((B : ℝ) ^ (3 * k) * Real.exp (-(B : ℝ) / 16)) ≤
            1 / (256 * (Real.log (Real.log (x : ℝ))) ^ 4) := by
          have heq1 : 384 * ((B : ℝ) ^ (3 * k) * Real.exp (-(B : ℝ) / 16)) =
              128 * (3 * ((B : ℝ) ^ (3 * k) * Real.exp (-(B : ℝ) / 16))) := by ring
          have heq2 : (1 / (2 * (Real.log (Real.log (x : ℝ))) ^ 4)) / 128 =
              1 / (256 * (Real.log (Real.log (x : ℝ))) ^ 4) := by ring
          linarith only [hMainSmall, heq1, heq2]
        have hm := mul_le_mul_of_nonneg_left h1 hxPos.le
        have heq : (x : ℝ) * (1 / (256 * (Real.log (Real.log (x : ℝ))) ^ 4)) =
            (x : ℝ) / (256 * (Real.log (Real.log (x : ℝ))) ^ 4) := by ring
        linarith only [hm, heq]
      have hErr_part :
          (B : ℝ) ^ (3 * k) * (40 * (B : ℝ) + 1) * ((GoldbachTypeI.q1n x : ℝ) ^ (40 * B)) * 1 ≤
            (x : ℝ) / (256 * (Real.log (Real.log (x : ℝ))) ^ 4) := by
        have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
        have h41 : 40 * (B : ℝ) + 1 ≤ 41 * Real.log (x : ℝ) := by linarith
        have hPowB : (B : ℝ) ^ (3 * k) * (40 * (B : ℝ) + 1) ≤ (41 : ℝ) ^ (3 * k + 1) * (Real.log (x : ℝ)) ^ (3 * k + 1) := by
          calc (B : ℝ) ^ (3 * k) * (40 * (B : ℝ) + 1)
              ≤ (Real.log (x : ℝ)) ^ (3 * k) * (41 * Real.log (x : ℝ)) :=
                mul_le_mul (pow_le_pow_left₀ (by positivity) hBleL _) h41 (by positivity) (by positivity)
            _ = 41 * (Real.log (x : ℝ)) ^ (3 * k + 1) := by rw [pow_succ]; ring
            _ ≤ (41 : ℝ) ^ (3 * k + 1) * (Real.log (x : ℝ)) ^ (3 * k + 1) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                calc (41 : ℝ) = (41 : ℝ) ^ 1 := (pow_one 41).symm
                  _ ≤ (41 : ℝ) ^ (3 * k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hL2_4_le : (Real.log (Real.log (x : ℝ))) ^ 4 ≤ (Real.log (x : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by linarith) hL2_le_L 4
        have hXexp : (x : ℝ) ^ (1 / 4 : ℝ) = (x : ℝ) * (x : ℝ) ^ (-(3 / 4 : ℝ)) := by
          rw [show (x : ℝ) * (x : ℝ) ^ (-(3 / 4 : ℝ)) = (x : ℝ) ^ (1 : ℝ) * (x : ℝ) ^ (-(3 / 4 : ℝ)) by
            rw [Real.rpow_one], ← Real.rpow_add hxPos]
          congr 1; norm_num
        rw [mul_one, le_div_iff₀ (by positivity : (0 : ℝ) < 256 * (Real.log (Real.log (x : ℝ))) ^ 4)]
        have hstep : (B : ℝ) ^ (3 * k) * (40 * (B : ℝ) + 1) * ((GoldbachTypeI.q1n x : ℝ) ^ (40 * B)) *
              (Real.log (Real.log (x : ℝ))) ^ 4 ≤
            (x : ℝ) * ((41 : ℝ) ^ (3 * k + 1) * ((x : ℝ) ^ (-(3 / 4 : ℝ)) * (Real.log (x : ℝ)) ^ (3 * k + 5))) := by
          calc _ ≤ ((41 : ℝ) ^ (3 * k + 1) * (Real.log (x : ℝ)) ^ (3 * k + 1)) * ((x : ℝ) ^ (1 / 4 : ℝ)) *
                  (Real.log (x : ℝ)) ^ 4 :=
                mul_le_mul (mul_le_mul hPowB (hZpowB.trans hZ4) (by positivity) (by positivity))
                  hL2_4_le (by positivity) (by positivity)
            _ = (x : ℝ) * ((41 : ℝ) ^ (3 * k + 1) * ((x : ℝ) ^ (-(3 / 4 : ℝ)) * (Real.log (x : ℝ)) ^ (3 * k + 5))) := by
                rw [hXexp, show 3 * k + 5 = (3 * k + 1) + 4 by omega, pow_add]; ring
        have hmul := mul_le_mul_of_nonneg_left hstep (by norm_num : (0 : ℝ) ≤ 128)
        have hbd := mul_le_mul_of_nonneg_left hErrSmall hxPos.le
        have heq1 : 128 * ((x : ℝ) * ((41 : ℝ) ^ (3 * k + 1) *
              ((x : ℝ) ^ (-(3 / 4 : ℝ)) * (Real.log (x : ℝ)) ^ (3 * k + 5)))) =
            (x : ℝ) * ((128 * (41 : ℝ) ^ (3 * k + 1)) *
              ((x : ℝ) ^ (-(3 / 4 : ℝ)) * (Real.log (x : ℝ)) ^ (3 * k + 5))) := by ring
        linarith only [hmul, hbd, heq1]
      have hsum_eq : (x : ℝ) / (256 * (Real.log (Real.log (x : ℝ))) ^ 4) +
          (x : ℝ) / (256 * (Real.log (Real.log (x : ℝ))) ^ 4) =
          (x : ℝ) / (128 * (Real.log (Real.log (x : ℝ))) ^ 4) := by ring
      linarith only [hcore, hMain_part, hErr_part, hsum_eq]
    set S_bad : Finset ℕ := (shiftIoc b x).filter (fun m => ¬ GoldbachTypeI.qhl x h k m)
    have hrfun_le : (∑ m ∈ shiftIoc b x, if ¬ GoldbachTypeI.qhl x h k m then rfun b m else 0) ≤
        ∑ m ∈ S_bad, rho m := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum fun m _ => ?_
      unfold rfun; split_ifs; exact le_rfl; exact rho_nonneg m
    have hrho_sq_bd : (∑ m ∈ S_bad, (rho m) ^ 2) ≤ 96 * (x : ℝ) := by
      have hsub : S_bad ⊆ Finset.Icc 1 (3 * x) := fun m hm => by
        have hmI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
        have h1 : 1 ≤ shiftNat b x := shiftNat_pos_of_gt hh_lt
        have h2 : shiftNat b (2 * x) ≤ 3 * x := (shiftNat_le_add (2 * x)).trans (by omega)
        exact Finset.mem_Icc.mpr ⟨by omega, hmI.2.trans h2⟩
      calc (∑ m ∈ S_bad, (rho m) ^ 2)
          ≤ ∑ m ∈ Finset.Icc 1 (3 * x), (rho m) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
        _ ≤ 32 * ((3 * x : ℕ) : ℝ) := sum_rho_sq_Icc_le (3 * x)
        _ = 96 * (x : ℝ) := by push_cast; ring
    have hCS : (∑ m ∈ S_bad, rho m) ^ 2 ≤ (∑ m ∈ S_bad, (rho m) ^ 2) * (S_bad.card : ℝ) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq S_bad rho (fun _ => (1 : ℝ))
      simpa only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] using h1
    have hsq_le : (∑ m ∈ S_bad, rho m) ^ 2 ≤ ((x : ℝ) / (Real.log (Real.log (x : ℝ))) ^ 2) ^ 2 := by
      have hmul : (∑ m ∈ S_bad, (rho m) ^ 2) * (S_bad.card : ℝ) ≤
          (96 * (x : ℝ)) * ((x : ℝ) / (128 * (Real.log (Real.log (x : ℝ))) ^ 4)) :=
        mul_le_mul hrho_sq_bd hcard_bd (Nat.cast_nonneg _) (by positivity)
      have hnum : (96 * (x : ℝ)) * ((x : ℝ) / (128 * (Real.log (Real.log (x : ℝ))) ^ 4)) ≤
          ((x : ℝ) / (Real.log (Real.log (x : ℝ))) ^ 2) ^ 2 := by
        have heq1 : (96 * (x : ℝ)) * ((x : ℝ) / (128 * (Real.log (Real.log (x : ℝ))) ^ 4)) =
            (96 / 128 : ℝ) * (((x : ℝ) / (Real.log (Real.log (x : ℝ))) ^ 2) ^ 2) := by ring
        rw [heq1]
        have hnn : 0 ≤ ((x : ℝ) / (Real.log (Real.log (x : ℝ))) ^ 2) ^ 2 := sq_nonneg _
        nlinarith
      exact hCS.trans (hmul.trans hnum)
    have hsum_nn : 0 ≤ ∑ m ∈ S_bad, rho m := Finset.sum_nonneg fun m _ => rho_nonneg m
    have hrhs_nn : 0 ≤ (x : ℝ) / (Real.log (Real.log (x : ℝ))) ^ 2 := by positivity
    have hle_abs : ∑ m ∈ S_bad, rho m ≤ (x : ℝ) / (Real.log (Real.log (x : ℝ))) ^ 2 := by
      nlinarith [sq_nonneg ((∑ m ∈ S_bad, rho m) - (x : ℝ) / (Real.log (Real.log (x : ℝ))) ^ 2)]
    exact hrfun_le.trans hle_abs

end

end KcOmegaWindowPoisson
