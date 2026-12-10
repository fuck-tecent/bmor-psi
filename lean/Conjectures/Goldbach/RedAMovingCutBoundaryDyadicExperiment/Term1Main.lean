import Mathlib
import Conjectures.Goldbach.RedAMovingCutBoundaryDyadicExperiment.Helper
import Conjectures.Goldbach.RedAMovingCutBoundaryDyadicExperiment.Term1Reduction

namespace RedAMovingCut

open Finset ArithmeticFunction

noncomputable section

/-- Euler totient of a square: `φ(d^2) = d * φ(d)` for `d ≥ 1`. -/
lemma totient_sq_eq (d : ℕ) (hd : 1 ≤ d) :
    Nat.totient (d ^ 2) = d * Nat.totient d := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      let k := n.factorization p
      have hk1 : 1 ≤ k := by
        have := hp.factorization_pos_of_dvd (by omega) hpdvd
        omega
      let pk := p ^ k
      let m := n / pk
      have hpk_dvd : pk ∣ n := Nat.ordProj_dvd n p
      have hm_eq : pk * m = n := Nat.mul_div_cancel' hpk_dvd
      have hcop : Nat.Coprime pk m := (Nat.coprime_ordCompl hp (by omega)).pow_left k
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by
        rw [hm0, mul_zero] at hm_eq
        omega
      have hpk_ge2 : 2 ≤ pk := by
        have h1 : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk1
        rw [pow_one] at h1
        exact hp.two_le.trans h1
      have hm_lt : m < n := by nlinarith
      have ihm := ih m hm_lt hm1
      have hsq_eq : n ^ 2 = pk ^ 2 * m ^ 2 := by rw [← hm_eq]; ring
      have hcop_sq : Nat.Coprime (pk ^ 2) (m ^ 2) := (hcop.pow_left 2).pow_right 2
      have hpk_sq : pk ^ 2 = p ^ (2 * k) := by
        dsimp [pk]; rw [← pow_mul]; ring_nf
      have hphi_pk_sq : Nat.totient (pk ^ 2) = pk * Nat.totient pk := by
        rw [hpk_sq, Nat.totient_prime_pow hp (by omega)]
        dsimp [pk]
        rw [Nat.totient_prime_pow hp (by omega)]
        have hpow : p ^ (2 * k - 1) = p ^ k * p ^ (k - 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; ring
      rw [hsq_eq, Nat.totient_mul hcop_sq, hphi_pk_sq, ihm, ← hm_eq, Nat.totient_mul hcop]
      ring

/-- For squarefree `r` and `g ∣ r`, `φ(g * r) = g * φ(r)`. -/
lemma totient_mul_dvd_of_squarefree {r g : ℕ} (hr : Squarefree r) (hg : g ∣ r) :
    Nat.totient (g * r) = g * Nat.totient r := by
  rcases hg with ⟨r', rfl⟩
  have hcop : Nat.Coprime g r' := (Nat.squarefree_mul_iff.mp hr).1
  have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (left_ne_zero_of_mul hr.ne_zero)
  have heq : g * (g * r') = g ^ 2 * r' := by ring
  rw [heq, Nat.totient_mul (hcop.pow_left 2), totient_sq_eq g hg1, Nat.totient_mul hcop]
  ring

/-- Totient of `d^2 * g * r` when `Squarefree r`, `1 ≤ d`, `Coprime d r`, `g ∣ r`. -/
lemma totient_d2_g_r {r d g : ℕ} (hr : Squarefree r) (hd : 1 ≤ d)
    (hdr : Nat.Coprime d r) (hg : g ∣ r) :
    Nat.totient (d ^ 2 * g * r) = d * Nat.totient d * g * Nat.totient r := by
  have hcop_dg : Nat.Coprime (d ^ 2) g := (hdr.pow_left 2).coprime_dvd_right hg
  have hcop_dr : Nat.Coprime (d ^ 2) r := hdr.pow_left 2
  have hcop : Nat.Coprime (d ^ 2) (g * r) := hcop_dg.mul_right hcop_dr
  rw [mul_assoc, Nat.totient_mul hcop, totient_sq_eq d hd, totient_mul_dvd_of_squarefree hr hg]
  ring

/-- Möbius divisor identity: for squarefree `r`, `∑_{g ∣ r} μ(g) / g = φ(r) / r`. -/
lemma sum_moebius_div_eq_totient_div (r : ℕ) (hr : Squarefree r) :
    ∑ g ∈ r.divisors, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) =
      (Nat.totient r : ℝ) / (r : ℝ) := by
  induction r using Nat.strong_induction_on with
  | ind n ih =>
    have hn0 : n ≠ 0 := hr.ne_zero
    by_cases hn1 : n = 1
    · subst hn1; simp
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      let m := n / p
      have hm_eq : p * m = n := Nat.mul_div_cancel' hpdvd
      have hnotp : ¬ (p ∣ m) := by
        intro hpm
        have hpp : p * p ∣ n := by
          rw [← hm_eq]; exact mul_dvd_mul_left p hpm
        exact hp.not_isUnit (hr p hpp)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnotp
      have hsq_m : Squarefree m := Squarefree.of_mul_right (hm_eq.symm ▸ hr)
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hsq_m.ne_zero
      have hm_lt : m < n := by
        have hp2 := hp.two_le
        nlinarith
      have ihm := ih m hm_lt hsq_m
      have hdiv_eq : n.divisors = (m.divisors).disjUnion
          (m.divisors.image (fun d => p * d)) (by
            rw [Finset.disjoint_left]
            intro x hxm hxim
            rcases Finset.mem_image.mp hxim with ⟨d, _, rfl⟩
            have hxdvd : p * d ∣ m := (Nat.mem_divisors.mp hxm).1
            exact hnotp (dvd_trans (dvd_mul_right p d) hxdvd)) := by
        ext x
        simp only [Finset.mem_disjUnion, Finset.mem_image, Nat.mem_divisors]
        constructor
        · rintro ⟨hxn, _⟩
          by_cases hpx : p ∣ x
          · right
            rcases hpx with ⟨d, rfl⟩
            refine ⟨d, ⟨?_, hm_pos.ne'⟩, rfl⟩
            rw [← hm_eq] at hxn
            exact (mul_dvd_mul_iff_left hp.ne_zero).mp hxn
          · left
            rw [← hm_eq] at hxn
            exact ⟨(hp.coprime_iff_not_dvd.mpr hpx).symm.dvd_of_dvd_mul_left hxn, hm_pos.ne'⟩
        · rintro (⟨hxm, _⟩ | ⟨d, ⟨hdm, _⟩, rfl⟩)
          · exact ⟨hxm.trans (hm_eq.symm ▸ dvd_mul_left m p), hn0⟩
          · exact ⟨hm_eq.symm ▸ mul_dvd_mul_left p hdm, hn0⟩
      rw [hdiv_eq, Finset.sum_disjUnion, Finset.sum_image (fun a _ b _ hab =>
        mul_left_cancel₀ hp.ne_zero hab)]
      have hmu_p : ArithmeticFunction.moebius p = -1 := ArithmeticFunction.moebius_apply_prime hp
      have himg_sum :
          ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius (p * d) : ℤ) : ℝ) / ((p * d : ℕ) : ℝ) =
            (-(1 : ℝ) / (p : ℝ)) *
              ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
        have hcop_pd : Nat.Coprime p d := Nat.Coprime.coprime_dvd_right hdm hcop
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pd, hmu_p]
        push_cast; ring
      rw [himg_sum, ihm, ← hm_eq, Nat.totient_mul hcop, Nat.totient_prime hp]
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      push_cast
      have hpsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp.one_lt.le]; simp
      rw [hpsub]
      field_simp [hp0.ne', hm0.ne']
      ring

/-- Average of `n / φ(n)` over squarefree `n ≤ X` is at most `4 * X`. -/
lemma sum_squarefree_div_totient_le (X : ℕ) :
    ∑ n ∈ (Finset.Icc 1 X).filter Squarefree, (n : ℝ) / (Nat.totient n : ℝ) ≤ 4 * (X : ℝ) := by
  calc
    ∑ n ∈ (Finset.Icc 1 X).filter Squarefree, (n : ℝ) / (Nat.totient n : ℝ)
      = ∑ n ∈ (Finset.Icc 1 X).filter Squarefree, ∑ a ∈ n.divisors, (1 : ℝ) / (Nat.totient a : ℝ) :=
        Finset.sum_congr rfl fun n hn => squarefree_div_totient_eq_sum n (Finset.mem_filter.mp hn).2
    _ ≤ ∑ n ∈ Finset.Icc 1 X, ∑ a ∈ n.divisors, (1 : ℝ) / (Nat.totient a : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => by positivity
    _ = ∑ a ∈ Finset.Icc 1 X, (((Finset.Icc 1 X).filter (fun n => a ∣ n)).card : ℝ) *
          ((1 : ℝ) / (Nat.totient a : ℝ)) := by
        have hswap : ∑ n ∈ Finset.Icc 1 X, ∑ a ∈ n.divisors, (1 : ℝ) / (Nat.totient a : ℝ) =
            ∑ n ∈ Finset.Icc 1 X, ∑ a ∈ Finset.Icc 1 X,
              if a ∣ n then (1 : ℝ) / (Nat.totient a : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext a
          have hnI := Finset.mem_Icc.mp hn
          simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨han, hn0⟩
            have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos han (by omega)
            exact ⟨⟨ha1, (Nat.le_of_dvd (by omega) han).trans hnI.2⟩, han⟩
          · rintro ⟨_, han⟩
            exact ⟨han, by omega⟩
        rw [hswap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ Finset.Icc 1 X, ((X : ℝ) / (a : ℝ)) * ((1 : ℝ) / (Nat.totient a : ℝ)) := by
        refine Finset.sum_le_sum fun a ha => ?_
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have hsub_m : (Finset.Icc 1 X).filter (fun n => a ∣ n) ⊆
            (Finset.Icc 1 (X / a)).image (fun k => a * k) := by
          intro n hn
          obtain ⟨hnI, han⟩ := Finset.mem_filter.mp hn
          rcases han with ⟨k, rfl⟩
          have hn1 := (Finset.mem_Icc.mp hnI).1
          have hn2 := (Finset.mem_Icc.mp hnI).2
          refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
          · by_contra h0
            have hk0 : k = 0 := by omega
            rw [hk0, mul_zero] at hn1
            omega
          · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hn2)
        have hc : ((Finset.Icc 1 X).filter (fun n => a ∣ n)).card ≤ X / a := by
          calc
            _ ≤ ((Finset.Icc 1 (X / a)).image (fun k => a * k)).card := Finset.card_le_card hsub_m
            _ ≤ (Finset.Icc 1 (X / a)).card := Finset.card_image_le
            _ = X / a := by rw [Nat.card_Icc, Nat.add_sub_cancel]
        have h1 : (((Finset.Icc 1 X).filter (fun n => a ∣ n)).card : ℝ) ≤ ((X / a : ℕ) : ℝ) := by
          exact_mod_cast hc
        exact h1.trans Nat.cast_div_le
    _ = (X : ℝ) * ∑ a ∈ Finset.Icc 1 X, (1 : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (X : ℝ) * 4 := mul_le_mul_of_nonneg_left (sum_inv_mul_totient_Icc_le X) (Nat.cast_nonneg _)
    _ = 4 * (X : ℝ) := by ring

/-- Threshold `N1 ≥ 1000` above which `(log N)^24 ≤ N^{1/2}`. -/
lemma exists_N1_log24 :
    ∃ N1 : ℕ, 1000 ≤ N1 ∧ ∀ N : ℕ, N1 ≤ N →
      (Real.log (N : ℝ)) ^ (24 : ℕ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
  refine ⟨60 ^ 240 + 1000, Nat.le_add_left 1000 _, fun N hN => ?_⟩
  have hN1000 : 1000 ≤ N := (Nat.le_add_left 1000 _).trans hN
  have hN60 : 60 ^ 240 ≤ N := (Nat.le_add_right _ 1000).trans hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog_le : Real.log (N : ℝ) ≤ 60 * (N : ℝ) ^ (1 / 60 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN0 (1 / 60 : ℝ))
    rw [Real.log_rpow hN0] at h1
    linarith
  have h60 : (60 : ℝ) ^ (24 : ℕ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    have h1 : ((60 : ℝ) ^ (240 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN60
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 10 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((240 : ℕ) : ℝ) * (1 / 10 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
    exact h2
  calc
    (Real.log (N : ℝ)) ^ (24 : ℕ)
      ≤ (60 * (N : ℝ) ^ (1 / 60 : ℝ)) ^ (24 : ℕ) :=
        pow_le_pow_left₀ (Real.log_nonneg hN1) hlog_le 24
    _ = (60 : ℝ) ^ (24 : ℕ) * ((N : ℝ) ^ (1 / 60 : ℝ)) ^ (24 : ℕ) := by ring
    _ = (60 : ℝ) ^ (24 : ℕ) * (N : ℝ) ^ (4 / 10 : ℝ) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 60 : ℝ)), ← Real.rpow_mul hN0.le,
          show (1 / 60 : ℝ) * ((24 : ℕ) : ℝ) = (4 / 10 : ℝ) by norm_num]
    _ ≤ (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (4 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right h60 (Real.rpow_nonneg hN0.le _)
    _ = (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hN0]; norm_num

/-- GRH arithmetic progression bound on intervals `Finset.Ioc X_lo X_hi`, stated with `Nat.mod`. -/
lemma grh_ap_Ioc_bound
    (hGRH_full : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N M a X_lo X_hi : ℕ), 1000 ≤ N → 1 ≤ M → M ≤ N ^ 2 →
      Nat.Coprime a M → X_lo ≤ X_hi → X_hi ≤ N →
      |(∑ k ∈ (Finset.Ioc X_lo X_hi).filter (fun k => Nat.mod k M = Nat.mod a M),
          ArithmeticFunction.vonMangoldt k) -
        ((X_hi : ℝ) - (X_lo : ℝ)) / (Nat.totient M : ℝ)| ≤
        C * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨C0, hC0, hprog⟩ := Conjectures.Goldbach.GrhProgressionError hGRH_full
  refine ⟨32 * C0 + 2, by linarith, fun N M a X_lo X_hi hN hM1 hMN hcop hlo_hi hhiN => ?_⟩
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN1 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    have he2 : Real.exp 2 ≤ (N : ℝ) := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have := Real.log_le_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at this
  have hprefix : ∀ X : ℕ, X ≤ N →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => Nat.mod k M = Nat.mod a M),
          ArithmeticFunction.vonMangoldt k) -
        (X : ℝ) / (Nat.totient M : ℝ)| ≤
        (16 * C0 + 1) * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    intro X hXN
    by_cases hX2 : 2 ≤ X
    · have hp := hprog M a X (by omega) hcop hX2
      have hsame :
          (∑ k ∈ (Finset.range (X + 1)).filter (fun k => Nat.mod k M = Nat.mod a M),
            ArithmeticFunction.vonMangoldt k) =
          Finset.sum ((Finset.range (X + 1)).filter (fun k => Nat.mod k M = Nat.mod a M))
            (fun k => ArithmeticFunction.vonMangoldt k) := rfl
      have hbound : |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => Nat.mod k M = Nat.mod a M),
            ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient M : ℝ)| ≤
          C0 * Real.sqrt (X : ℝ) * (Real.log (2 * (M : ℝ) * (X : ℝ))) ^ 2 := hp
      refine hbound.trans ?_
      have hsqrt : Real.sqrt (X : ℝ) ≤ Real.sqrt (N : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hXN)
      have harg : 2 * (M : ℝ) * (X : ℝ) ≤ (N : ℝ) ^ (4 : ℕ) := by
        have hMR : (M : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by exact_mod_cast hMN
        have hXR : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast hXN
        have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
        calc
          2 * (M : ℝ) * (X : ℝ) ≤ (N : ℝ) * (N : ℝ) ^ (2 : ℕ) * (N : ℝ) := by gcongr
          _ = (N : ℝ) ^ (4 : ℕ) := by ring
      have hlog_pos : 0 ≤ Real.log (2 * (M : ℝ) * (X : ℝ)) := by
        apply Real.log_nonneg
        have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
        have hX2r : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
        nlinarith
      have hlog_le : Real.log (2 * (M : ℝ) * (X : ℝ)) ≤ 4 * Real.log (N : ℝ) := by
        have h1 := Real.log_le_log (by positivity) harg
        rw [Real.log_pow] at h1
        simpa using h1
      have hlog_sq : (Real.log (2 * (M : ℝ) * (X : ℝ))) ^ 2 ≤ 16 * (Real.log (N : ℝ)) ^ 2 := by
        have h1 := pow_le_pow_left₀ hlog_pos hlog_le 2
        nlinarith
      have hnn1 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
      have hnn2 : 0 ≤ (Real.log (N : ℝ)) ^ 2 := sq_nonneg _
      calc
        C0 * Real.sqrt (X : ℝ) * (Real.log (2 * (M : ℝ) * (X : ℝ))) ^ 2
          ≤ C0 * Real.sqrt (N : ℝ) * (16 * (Real.log (N : ℝ)) ^ 2) := by gcongr
        _ = 16 * C0 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
        _ ≤ (16 * C0 + 1) * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
            nlinarith [mul_nonneg hnn1 hnn2]
    · have hsum0 : ∑ k ∈ (Finset.range (X + 1)).filter (fun k => Nat.mod k M = Nat.mod a M),
          ArithmeticFunction.vonMangoldt k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hklt : k < X + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        have hcases : k = 0 ∨ k = 1 := by omega
        rcases hcases with rfl | rfl
        · exact ArithmeticFunction.map_zero
        · exact ArithmeticFunction.vonMangoldt_apply_one
      rw [hsum0, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have hphi1 : (1 : ℝ) ≤ (Nat.totient M : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hX1 : (X : ℝ) ≤ 1 := by exact_mod_cast (show X ≤ 1 by omega)
      have hdiv1 : (X : ℝ) / (Nat.totient M : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have hsqrt1 : 1 ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hN0.le]; exact_mod_cast (show 1 ≤ N by omega)
      have hlogsq1 : 1 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
      have hprod1 : 1 ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by nlinarith
      nlinarith
  have hsplit_Ioc :
      (∑ k ∈ (Finset.Ioc X_lo X_hi).filter (fun k => Nat.mod k M = Nat.mod a M),
          ArithmeticFunction.vonMangoldt k) =
      (∑ k ∈ (Finset.range (X_hi + 1)).filter (fun k => Nat.mod k M = Nat.mod a M),
          ArithmeticFunction.vonMangoldt k) -
      (∑ k ∈ (Finset.range (X_lo + 1)).filter (fun k => Nat.mod k M = Nat.mod a M),
          ArithmeticFunction.vonMangoldt k) := by
    have hunion : (Finset.range (X_hi + 1)).filter (fun k => Nat.mod k M = Nat.mod a M) =
        (Finset.range (X_lo + 1)).filter (fun k => Nat.mod k M = Nat.mod a M) ∪
        (Finset.Ioc X_lo X_hi).filter (fun k => Nat.mod k M = Nat.mod a M) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint
        ((Finset.range (X_lo + 1)).filter (fun k => Nat.mod k M = Nat.mod a M))
        ((Finset.Ioc X_lo X_hi).filter (fun k => Nat.mod k M = Nat.mod a M)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hk1).1
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk2).1).1
      omega
    rw [hunion, Finset.sum_union hdisj]
    ring
  rw [hsplit_Ioc]
  have hhi := hprefix X_hi hhiN
  have hlo := hprefix X_lo (hlo_hi.trans hhiN)
  have hrew :
      ((∑ k ∈ (Finset.range (X_hi + 1)).filter (fun k => Nat.mod k M = Nat.mod a M),
          ArithmeticFunction.vonMangoldt k) -
        ∑ k ∈ (Finset.range (X_lo + 1)).filter (fun k => Nat.mod k M = Nat.mod a M),
          ArithmeticFunction.vonMangoldt k) -
      ((X_hi : ℝ) - (X_lo : ℝ)) / (Nat.totient M : ℝ) =
      ((∑ k ∈ (Finset.range (X_hi + 1)).filter (fun k => Nat.mod k M = Nat.mod a M),
          ArithmeticFunction.vonMangoldt k) - (X_hi : ℝ) / (Nat.totient M : ℝ)) -
      ((∑ k ∈ (Finset.range (X_lo + 1)).filter (fun k => Nat.mod k M = Nat.mod a M),
          ArithmeticFunction.vonMangoldt k) - (X_lo : ℝ) / (Nat.totient M : ℝ)) := by ring
  rw [hrew]
  exact (abs_sub _ _).trans (by linarith)

/-- Bijection rewriting the `q`-sum of `Λ(N - q * r)` as an arithmetic progression sum on `Ioc`. -/
lemma inner_q_sum_eq_Ioc {N j r d g : ℕ} (hr1 : 1 ≤ r) (hd1 : 1 ≤ d) (hg1 : 1 ≤ g)
    (hlt : 2 ^ j * r < N) :
    ∑ q ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
        ArithmeticFunction.vonMangoldt (N - q * r) =
      ∑ k ∈ (Finset.Ioc (N - min N (2 ^ (j + 1) * r)) (N - 2 ^ j * r)).filter
          (fun k => Nat.mod k (d ^ 2 * g * r) = Nat.mod N (d ^ 2 * g * r)),
        ArithmeticFunction.vonMangoldt k := by
  let M := d ^ 2 * g * r
  let X_lo := N - min N (2 ^ (j + 1) * r)
  let X_hi := N - 2 ^ j * r
  refine Finset.sum_bij (fun q _ => N - q * r) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hqI, hqr, hdg⟩ := Finset.mem_filter.mp hq
    obtain ⟨h2j, h2j'⟩ := Finset.mem_Ico.mp hqI
    rw [Finset.mem_filter, Finset.mem_Ioc]
    have hqr_lt_min : q * r < min N (2 ^ (j + 1) * r) := by
      rw [lt_min_iff]
      exact ⟨hqr, Nat.mul_lt_mul_of_pos_right h2j' (by omega)⟩
    have hle_hi : N - q * r ≤ X_hi := by
      dsimp [X_hi]
      have : 2 ^ j * r ≤ q * r := Nat.mul_le_mul_right r h2j
      omega
    have hgt_lo : X_lo < N - q * r := by
      dsimp [X_lo]
      have hmin_le : min N (2 ^ (j + 1) * r) ≤ N := min_le_left _ _
      omega
    have hsub : N - (N - q * r) = q * r := by omega
    have hmod : Nat.mod (N - q * r) M = Nat.mod N M := by
      rw [mod_eq_iff_dvd_sub (Nat.sub_le N (q * r)), hsub]
      dsimp [M]
      exact mul_dvd_mul_right hdg r
    exact ⟨⟨hgt_lo, hle_hi⟩, hmod⟩
  · intro q1 hq1 q2 hq2 heq
    have hqr1 := (Finset.mem_filter.mp hq1).2.1
    have hqr2 := (Finset.mem_filter.mp hq2).2.1
    have hmul : q1 * r = q2 * r := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  · intro k hk
    obtain ⟨hkI, hmod⟩ := Finset.mem_filter.mp hk
    obtain ⟨hlo_k, hk_hi⟩ := Finset.mem_Ioc.mp hkI
    have hkN : k < N := by
      have h2j1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have hpos : 1 ≤ 2 ^ j * r := by nlinarith
      omega
    have hk1 : 1 ≤ k := by omega
    have hdvd : M ∣ (N - k) := (mod_eq_iff_dvd_sub hkN.le).mp hmod
    rcases hdvd with ⟨t, ht⟩
    let q := d ^ 2 * g * t
    have hqr_eq : q * r = N - k := by
      dsimp [q, M] at ht ⊢; linarith
    have h2j_le_q : 2 ^ j ≤ q := by
      have h1 : 2 ^ j * r ≤ N - k := by omega
      have h2 : 2 ^ j * r ≤ q * r := by omega
      exact Nat.le_of_mul_le_mul_right h2 (by omega)
    have hq_lt_2j : q < 2 ^ (j + 1) := by
      have h1 : N - k < min N (2 ^ (j + 1) * r) := by
        have hmin_le : min N (2 ^ (j + 1) * r) ≤ N := min_le_left _ _
        omega
      have h2 : q * r < 2 ^ (j + 1) * r := lt_of_lt_of_le (hqr_eq.symm ▸ h1) (min_le_right _ _)
      exact (Nat.mul_lt_mul_right (by omega)).mp h2
    refine ⟨q, ?_, by rw [hqr_eq]; omega⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨h2j_le_q, hq_lt_2j⟩, by rw [hqr_eq]; omega, dvd_mul_right _ _⟩
  · intro _ _; rfl

/-- Elementary bounds on `r ∈ rSet N` when `1000 ≤ N`. -/
lemma rSet_bounds {N r : ℕ} (hN : 1000 ≤ N) (hr : r ∈ rSet N) :
    3 ≤ r ∧ (N : ℝ) ^ (49 / 100 : ℝ) < (r : ℝ) ∧ (r : ℝ) ≤ (N : ℝ) ^ (495 / 1000 : ℝ) := by
  obtain ⟨hrI, hlo, hhi⟩ := Finset.mem_filter.mp hr
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hr_gt : (N : ℝ) ^ (49 / 100 : ℝ) < (r : ℝ) := by
    have hcast : ((N ^ (98 : ℕ) : ℕ) : ℝ) < ((r ^ (200 : ℕ) : ℕ) : ℝ) := Nat.cast_lt.mpr hlo
    rw [Nat.cast_pow (m := N), Nat.cast_pow (m := r)] at hcast
    have h1 : (N : ℝ) ^ ((98 : ℕ) : ℝ) < (r : ℝ) ^ ((200 : ℕ) : ℝ) := by
      rwa [Real.rpow_natCast, Real.rpow_natCast]
    have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hN0.le _) h1 (show (0 : ℝ) < 1 / 200 by norm_num)
    rw [← Real.rpow_mul hN0.le, ← Real.rpow_mul (Nat.cast_nonneg r),
      show ((98 : ℕ) : ℝ) * (1 / 200 : ℝ) = (49 / 100 : ℝ) by norm_num,
      show ((200 : ℕ) : ℝ) * (1 / 200 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    exact h2
  have hr_le : (r : ℝ) ≤ (N : ℝ) ^ (495 / 1000 : ℝ) := by
    have hcast : ((r ^ (200 : ℕ) : ℕ) : ℝ) ≤ ((N ^ (99 : ℕ) : ℕ) : ℝ) := Nat.cast_le.mpr hhi
    rw [Nat.cast_pow (m := r), Nat.cast_pow (m := N)] at hcast
    have h1 : (r : ℝ) ^ ((200 : ℕ) : ℝ) ≤ (N : ℝ) ^ ((99 : ℕ) : ℝ) := by
      rwa [Real.rpow_natCast, Real.rpow_natCast]
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg r) _) h1
      (show (0 : ℝ) ≤ 1 / 200 by norm_num)
    rw [← Real.rpow_mul (Nat.cast_nonneg r), ← Real.rpow_mul hN0.le,
      show ((200 : ℕ) : ℝ) * (1 / 200 : ℝ) = 1 by norm_num, Real.rpow_one,
      show ((99 : ℕ) : ℝ) * (1 / 200 : ℝ) = (495 / 1000 : ℝ) by norm_num] at h2
    exact h2
  have hr3 : 3 ≤ r := by
    have h3 : (3 : ℝ) < (N : ℝ) ^ (49 / 100 : ℝ) := by
      have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hpow : (1000 : ℝ) ^ (49 / 100 : ℝ) ≤ (N : ℝ) ^ (49 / 100 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hN1000 (by norm_num)
      have h3lt : (3 : ℝ) < (1000 : ℝ) ^ (49 / 100 : ℝ) := by
        have h10 : (10 : ℝ) = (1000 : ℝ) ^ (1 / 3 : ℝ) := by
          rw [show (1000 : ℝ) = (10 : ℝ) ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast]; norm_num,
            ← Real.rpow_mul (by norm_num),
            show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
        have hle : (1000 : ℝ) ^ (1 / 3 : ℝ) ≤ (1000 : ℝ) ^ (49 / 100 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        linarith
      linarith
    have hr3r : (3 : ℝ) < (r : ℝ) := lt_trans h3 hr_gt
    have : (3 : ℕ) < r := by exact_mod_cast hr3r
    omega
  exact ⟨hr3, hr_gt, hr_le⟩

/-- Upper bound `2 ^ j ≤ N ^ (51 / 100)` when `N ^ 98 * (2 ^ j) ^ 200 < N ^ 200`. -/
lemma pow_2j_upper_of_mid {N j : ℕ} (hN : 1 ≤ N)
    (hhi : N ^ (98 : ℕ) * (2 ^ j) ^ (200 : ℕ) < N ^ (200 : ℕ)) :
    ((2 ^ j : ℕ) : ℝ) ≤ (N : ℝ) ^ (51 / 100 : ℝ) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcancel : (2 ^ j) ^ (200 : ℕ) < N ^ (102 : ℕ) := by
    have hsplit : N ^ (200 : ℕ) = N ^ (98 : ℕ) * N ^ (102 : ℕ) := by rw [← pow_add]
    rw [hsplit] at hhi
    exact (Nat.mul_lt_mul_left (pow_pos hN 98)).mp hhi
  have hcast : (((2 ^ j) ^ (200 : ℕ) : ℕ) : ℝ) ≤ ((N ^ (102 : ℕ) : ℕ) : ℝ) := Nat.cast_le.mpr hcancel.le
  rw [Nat.cast_pow (m := 2 ^ j), Nat.cast_pow (m := N)] at hcast
  have h1 : (((2 ^ j : ℕ) : ℝ) ^ ((200 : ℕ) : ℝ)) ≤ (N : ℝ) ^ ((102 : ℕ) : ℝ) := by
    rwa [Real.rpow_natCast, Real.rpow_natCast]
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1
    (show (0 : ℝ) ≤ 1 / 200 by norm_num)
  rw [← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul hN0.le,
    show ((200 : ℕ) : ℝ) * (1 / 200 : ℝ) = 1 by norm_num, Real.rpow_one,
    show ((102 : ℕ) : ℝ) * (1 / 200 : ℝ) = (51 / 100 : ℝ) by norm_num] at h2
  exact h2

/-- Main term helper: `Δ(N, j, r) = min N (2^(j+1)*r) - min N (2^j*r)`. -/
def deltaR (N j r : ℕ) : ℝ :=
  ((min N (2 ^ (j + 1) * r) : ℕ) : ℝ) - ((min N (2 ^ j * r) : ℕ) : ℝ)

lemma deltaR_nonneg (N j r : ℕ) : 0 ≤ deltaR N j r := by
  unfold deltaR
  have hle : min N (2 ^ j * r) ≤ min N (2 ^ (j + 1) * r) := by
    apply min_le_min_left N
    apply Nat.mul_le_mul_right r
    exact Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)
  have : ((min N (2 ^ j * r) : ℕ) : ℝ) ≤ ((min N (2 ^ (j + 1) * r) : ℕ) : ℝ) := by
    exact_mod_cast hle
  linarith

lemma deltaR_eq_zero_of_ge {N j r : ℕ} (h : N ≤ 2 ^ j * r) : deltaR N j r = 0 := by
  unfold deltaR
  have h2 : N ≤ 2 ^ (j + 1) * r := h.trans (Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)))
  rw [min_eq_left h, min_eq_left h2, sub_self]

lemma deltaR_le_mul {N j r : ℕ} (h : 2 ^ j * r < N) :
    deltaR N j r ≤ ((2 ^ j : ℕ) : ℝ) * (r : ℝ) := by
  unfold deltaR
  rw [min_eq_right h.le]
  have hle : min N (2 ^ (j + 1) * r) ≤ 2 ^ (j + 1) * r := min_le_right _ _
  have hcast : ((min N (2 ^ (j + 1) * r) : ℕ) : ℝ) ≤ ((2 ^ (j + 1) * r : ℕ) : ℝ) := by
    exact_mod_cast hle
  have h2 : ((2 ^ (j + 1) * r : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) * (r : ℝ) := by
    rw [pow_succ]; push_cast; ring
  rw [Nat.cast_mul]
  linarith

/-- Truncated main term arising after applying GRH to each `(r, d, g)`. -/
def mtTrunc (N j : ℕ) : ℝ :=
  - ∑ r ∈ (rSet N).filter (fun r => Nat.Coprime r N),
    ((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
      ∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        ∑ g ∈ r.divisors.filter (fun g => g ≤ cutD N),
          ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
            (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ))

/-- Full main term obtained by restoring `g > cutD N` into `mtTrunc`. -/
def mtFull (N j : ℕ) : ℝ :=
  - ∑ r ∈ (rSet N).filter (fun r => Nat.Coprime r N),
    ((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
      ∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        ∑ g ∈ r.divisors,
          ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
            (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ))

/-- Step A: GRH progression error between `term1TruncAll` and `mtTrunc`. -/
lemma abs_truncAll_sub_mtTrunc_le
    (hGRH_full : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N1 : ℕ, 1000 ≤ N1 ∧ ∀ N j : ℕ, N1 ≤ N →
      |term1TruncAll N j - mtTrunc N j| ≤
        C * (N : ℝ) ^ (995 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 19 := by
  obtain ⟨Cgrh, hCgrh, hap⟩ := grh_ap_Ioc_bound hGRH_full
  obtain ⟨N1, hN1, hlog24⟩ := exists_N1_log24
  refine ⟨Cgrh, hCgrh, N1, hN1, fun N j hN => ?_⟩
  have hN1000 : 1000 ≤ N := hN1.trans hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1r
  have hD_le : (cutD N : ℝ) ≤ (Real.log (N : ℝ)) ^ (8 : ℕ) := Nat.floor_le (by positivity)
  unfold term1TruncAll mtTrunc
  rw [show ∀ a b : ℝ, -a - -b = -(a - b) by intros; ring, abs_neg, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hr_each : ∀ r ∈ (rSet N).filter (fun r => Nat.Coprime r N),
      |((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
          (∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ g ∈ r.divisors.filter (fun g => g ≤ cutD N),
              ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
              ∑ q ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
                ArithmeticFunction.vonMangoldt (N - q * r)) -
        ((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
          (∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ g ∈ r.divisors.filter (fun g => g ≤ cutD N),
              ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ)))| ≤
      Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 19 := by
    intro r hr
    obtain ⟨hrS, hrN⟩ := Finset.mem_filter.mp hr
    have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hrS).1
    have hr1 : 1 ≤ r := hrI.1
    have hr_le : (r : ℝ) ≤ (N : ℝ) ^ (495 / 1000 : ℝ) := (rSet_bounds hN1000 hrS).2.2
    have hlogr0 : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr1)
    have hlogrN : Real.log (r : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast hr1) (by exact_mod_cast hrI.2)
    rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg hlogr0, ← Finset.sum_sub_distrib]
    have hd_sum :
        |∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N),
          ((((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ g ∈ r.divisors.filter (fun g => g ≤ cutD N),
              ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
              ∑ q ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
                ArithmeticFunction.vonMangoldt (N - q * r)) -
          (((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ g ∈ r.divisors.filter (fun g => g ≤ cutD N),
              ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ))))| ≤
        (cutD N : ℝ) * (cutD N : ℝ) * (Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hd_each : ∀ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N),
          |(((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ g ∈ r.divisors.filter (fun g => g ≤ cutD N),
                ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                ∑ q ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
                  ArithmeticFunction.vonMangoldt (N - q * r)) -
            (((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ g ∈ r.divisors.filter (fun g => g ≤ cutD N),
                ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                  (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ)))| ≤
          (cutD N : ℝ) * (Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
        intro d hd
        obtain ⟨hdI, hdr, hdN⟩ := Finset.mem_filter.mp hd
        obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hdI
        rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
        have hg_sum :
            |∑ g ∈ r.divisors.filter (fun g => g ≤ cutD N),
              ((((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                ∑ q ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
                  ArithmeticFunction.vonMangoldt (N - q * r)) -
              (((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ))))| ≤
            (cutD N : ℝ) * (Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hg_each : ∀ g ∈ r.divisors.filter (fun g => g ≤ cutD N),
              |(((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                  ∑ q ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
                    ArithmeticFunction.vonMangoldt (N - q * r)) -
                (((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                  (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ)))| ≤
              Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
            intro g hg
            obtain ⟨hgd, hgD⟩ := Finset.mem_filter.mp hg
            have hgr : g ∣ r := (Nat.mem_divisors.mp hgd).1
            have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgr (by omega)
            rw [← mul_sub, abs_mul]
            have hq_err :
                |(∑ q ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q),
                    ArithmeticFunction.vonMangoldt (N - q * r)) -
                  deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ)| ≤
                Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
              by_cases hlt : 2 ^ j * r < N
              · rw [inner_q_sum_eq_Ioc hr1 hd1 hg1 hlt]
                have hM1 : 1 ≤ d ^ 2 * g * r :=
                  Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow 2 d (by omega)) (by omega)) (by omega)
                have hMN : d ^ 2 * g * r ≤ N ^ 2 := by
                  have hd_r : (d : ℝ) ≤ (Real.log (N : ℝ)) ^ (8 : ℕ) :=
                    (show (d : ℝ) ≤ (cutD N : ℝ) by exact_mod_cast hdD).trans hD_le
                  have hg_r : (g : ℝ) ≤ (Real.log (N : ℝ)) ^ (8 : ℕ) :=
                    (show (g : ℝ) ≤ (cutD N : ℝ) by exact_mod_cast hgD).trans hD_le
                  have hM_r : ((d ^ 2 * g * r : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by
                    push_cast
                    have hlog24_N := hlog24 N hN
                    have hr_half : (r : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
                      hr_le.trans (Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num))
                    have hprod : (d : ℝ) ^ 2 * (g : ℝ) ≤ (Real.log (N : ℝ)) ^ (24 : ℕ) := by
                      have h1 : (d : ℝ) ^ 2 ≤ ((Real.log (N : ℝ)) ^ (8 : ℕ)) ^ 2 :=
                        pow_le_pow_left₀ (Nat.cast_nonneg d) hd_r 2
                      have h2 : (d : ℝ) ^ 2 * (g : ℝ) ≤
                          ((Real.log (N : ℝ)) ^ (8 : ℕ)) ^ 2 * (Real.log (N : ℝ)) ^ (8 : ℕ) :=
                        mul_le_mul h1 hg_r (Nat.cast_nonneg g) (by positivity)
                      calc
                        (d : ℝ) ^ 2 * (g : ℝ) ≤ ((Real.log (N : ℝ)) ^ (8 : ℕ)) ^ 2 * (Real.log (N : ℝ)) ^ (8 : ℕ) := h2
                        _ = (Real.log (N : ℝ)) ^ (24 : ℕ) := by ring
                    calc
                      (d : ℝ) ^ 2 * (g : ℝ) * (r : ℝ)
                        ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
                          mul_le_mul (hprod.trans hlog24_N) hr_half (Nat.cast_nonneg r) (by positivity)
                      _ = (N : ℝ) := by
                          rw [← Real.rpow_add hN0]; norm_num
                      _ ≤ (N : ℝ) ^ (2 : ℕ) := by nlinarith
                  exact_mod_cast hM_r
                have hcop_NM : Nat.Coprime N (d ^ 2 * g * r) := by
                  have hgN : Nat.Coprime g N := Nat.Coprime.coprime_dvd_left hgr hrN
                  exact (((hdN.pow_left 2).mul_left hgN).mul_left hrN).symm
                have hlo_hi : N - min N (2 ^ (j + 1) * r) ≤ N - 2 ^ j * r := by
                  have h1 : 2 ^ j * r ≤ min N (2 ^ (j + 1) * r) :=
                    le_min hlt.le (Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)))
                  omega
                have hhi_N : N - 2 ^ j * r ≤ N := Nat.sub_le N _
                have hdiff_eq :
                    ((N - 2 ^ j * r : ℕ) : ℝ) - ((N - min N (2 ^ (j + 1) * r) : ℕ) : ℝ) = deltaR N j r := by
                  unfold deltaR
                  have hmin_le : min N (2 ^ (j + 1) * r) ≤ N := min_le_left _ _
                  rw [min_eq_right hlt.le, Nat.cast_sub hlt.le, Nat.cast_sub hmin_le]
                  ring
                have hbound := hap N (d ^ 2 * g * r) N (N - min N (2 ^ (j + 1) * r)) (N - 2 ^ j * r)
                  hN1000 hM1 hMN hcop_NM hlo_hi hhi_N
                rwa [hdiff_eq] at hbound
              · push_neg at hlt
                have hemp : (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun q => q * r < N ∧ d ^ 2 * g ∣ q) = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]
                  intro q hq
                  have h2j := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
                  have hqr := (Finset.mem_filter.mp hq).2.1
                  have : 2 ^ j * r ≤ q * r := Nat.mul_le_mul_right r h2j
                  omega
                rw [hemp, Finset.sum_empty, deltaR_eq_zero_of_ge hlt, zero_div, sub_self, abs_zero]
                positivity
            calc
              |((ArithmeticFunction.moebius g : ℤ) : ℝ)| * |_|
                ≤ 1 * (Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
                  mul_le_mul (abs_moebius_real_le_one g) hq_err (abs_nonneg _) zero_le_one
              _ = Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := one_mul _
          calc
            ∑ g ∈ r.divisors.filter (fun g => g ≤ cutD N), _
              ≤ ∑ _g ∈ r.divisors.filter (fun g => g ≤ cutD N),
                  (Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := Finset.sum_le_sum hg_each
            _ = ((r.divisors.filter (fun g => g ≤ cutD N)).card : ℝ) *
                  (Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (cutD N : ℝ) * (Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                have hsub : r.divisors.filter (fun g => g ≤ cutD N) ⊆ Finset.Icc 1 (cutD N) := by
                  intro g hg
                  obtain ⟨hgd, hgD⟩ := Finset.mem_filter.mp hg
                  have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hgd).1 (by omega)
                  exact Finset.mem_Icc.mpr ⟨hg1, hgD⟩
                have hc : (r.divisors.filter (fun g => g ≤ cutD N)).card ≤ cutD N := by
                  have := Finset.card_le_card hsub
                  rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
                exact_mod_cast hc
        calc
          |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * |_|
            ≤ 1 * ((cutD N : ℝ) * (Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) :=
              mul_le_mul (abs_moebius_real_le_one d) hg_sum (abs_nonneg _) zero_le_one
          _ = (cutD N : ℝ) * (Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := one_mul _
      calc
        ∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N), _
          ≤ ∑ _d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N),
              ((cutD N : ℝ) * (Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) :=
            Finset.sum_le_sum hd_each
        _ = (((Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N)).card : ℝ) *
              ((cutD N : ℝ) * (Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (cutD N : ℝ) * ((cutD N : ℝ) * (Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hc : ((Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N)).card ≤ cutD N := by
              have := Finset.card_le_card (Finset.filter_subset (fun d => Nat.Coprime d r ∧ Nat.Coprime d N) (Finset.Icc 1 (cutD N)))
              rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
            exact_mod_cast hc
        _ = (cutD N : ℝ) * (cutD N : ℝ) * (Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by ring
    calc
      |((ArithmeticFunction.moebius r : ℤ) : ℝ)| * Real.log (r : ℝ) * |_|
        ≤ 1 * Real.log (N : ℝ) * ((cutD N : ℝ) * (cutD N : ℝ) * (Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
          have h1 := abs_moebius_real_le_one r
          gcongr
      _ ≤ 1 * Real.log (N : ℝ) * ((Real.log (N : ℝ)) ^ (8 : ℕ) * (Real.log (N : ℝ)) ^ (8 : ℕ) *
            (Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
          gcongr
      _ = Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 19 := by ring
  have hrcard : (((rSet N).filter (fun r => Nat.Coprime r N)).card : ℝ) ≤ (N : ℝ) ^ (495 / 1000 : ℝ) := by
    have hsub : (rSet N).filter (fun r => Nat.Coprime r N) ⊆
        Finset.Icc 1 (Nat.floor ((N : ℝ) ^ (495 / 1000 : ℝ))) := by
      intro r hr
      have hrS := (Finset.mem_filter.mp hr).1
      have hr1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrS).1).1
      exact Finset.mem_Icc.mpr ⟨hr1, Nat.le_floor (rSet_bounds hN1000 hrS).2.2⟩
    have hc : ((rSet N).filter (fun r => Nat.Coprime r N)).card ≤ Nat.floor ((N : ℝ) ^ (495 / 1000 : ℝ)) := by
      have := Finset.card_le_card hsub
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact (show (((rSet N).filter (fun r => Nat.Coprime r N)).card : ℝ) ≤
      (Nat.floor ((N : ℝ) ^ (495 / 1000 : ℝ)) : ℝ) by exact_mod_cast hc).trans (Nat.floor_le (by positivity))
  calc
    ∑ r ∈ (rSet N).filter (fun r => Nat.Coprime r N), _
      ≤ ∑ _r ∈ (rSet N).filter (fun r => Nat.Coprime r N),
          (Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 19) := Finset.sum_le_sum hr_each
    _ = (((rSet N).filter (fun r => Nat.Coprime r N)).card : ℝ) *
          (Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 19) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ (495 / 1000 : ℝ) * (Cgrh * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 19) :=
        mul_le_mul_of_nonneg_right hrcard (by positivity)
    _ = Cgrh * ((N : ℝ) ^ (495 / 1000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ 19 := by
        rw [Real.sqrt_eq_rpow]; ring
    _ = Cgrh * (N : ℝ) ^ (995 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 19 := by
        rw [← Real.rpow_add hN0]; norm_num

/-- Step B: Restoring `g > cutD N` in the main term costs at most `64 * N / (log N)^3`. -/
lemma abs_mtFull_sub_mtTrunc_le {N j : ℕ} (hN : 1000 ≤ N) :
    |mtFull N j - mtTrunc N j| ≤ 64 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN1 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    have he2 : Real.exp 2 ≤ (N : ℝ) := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have := Real.log_le_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at this
  have hD_ge : (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (8 : ℕ) ≤ (cutD N : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((Real.log (N : ℝ)) ^ (8 : ℕ))
    have h28 : (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (8 : ℕ) := by
      have : (2 : ℝ) ^ (8 : ℕ) ≤ (Real.log (N : ℝ)) ^ (8 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hlogN1 8
      norm_num at this; linarith
    dsimp [cutD]; linarith
  have hD1 : 1 ≤ cutD N := by
    have h28 : (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (8 : ℕ) := by
      have : (2 : ℝ) ^ (8 : ℕ) ≤ (Real.log (N : ℝ)) ^ (8 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hlogN1 8
      norm_num at this; linarith
    have : (1 : ℝ) ≤ (cutD N : ℝ) := by linarith
    exact_mod_cast this
  -- Rewrite mtFull - mtTrunc as a sum over Squarefree r with 2^j * r < N, d, and g > cutD N
  have hdiff :
      |mtFull N j - mtTrunc N j| ≤
        Real.log (N : ℝ) *
          (∑ d ∈ Finset.Icc 1 (cutD N), (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) *
          (∑ g ∈ Finset.Ioc (cutD N) N,
            (((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) *
              (∑ r' ∈ (Finset.Icc 1 (N / (2 ^ j * g))).filter Squarefree,
                (r' : ℝ) / (Nat.totient r' : ℝ))) := by
    unfold mtFull mtTrunc
    rw [show ∀ a b : ℝ, -a - -b = -(a - b) by intros; ring, abs_neg, ← Finset.sum_sub_distrib]
    have hr_rew :
        (∑ r ∈ (rSet N).filter (fun r => Nat.Coprime r N),
          ((((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
              ∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N),
                ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
                ∑ g ∈ r.divisors,
                  ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                    (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ))) -
          (((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
              ∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N),
                ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
                ∑ g ∈ r.divisors.filter (fun g => g ≤ cutD N),
                  ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                    (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ))))) =
        ∑ r ∈ ((rSet N).filter (fun r => Nat.Coprime r N)).filter (fun r => Squarefree r ∧ 2 ^ j * r < N),
          ((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
            ∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ g ∈ r.divisors.filter (fun g => cutD N < g),
                ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                  (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ)) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hd_sub : ∀ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N),
          (((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ g ∈ r.divisors, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
              (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ))) -
          (((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ g ∈ r.divisors.filter (fun g => g ≤ cutD N), ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
              (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ))) =
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ g ∈ r.divisors.filter (fun g => cutD N < g), ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
              (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ)) := by
        intro d _
        rw [← mul_sub]
        congr 1
        have hsplit : r.divisors =
            r.divisors.filter (fun g => g ≤ cutD N) ∪ r.divisors.filter (fun g => cutD N < g) := by
          ext g; simp only [Finset.mem_union, Finset.mem_filter]
          have : g ≤ cutD N ∨ cutD N < g := le_or_gt g (cutD N)
          tauto
        have hdisj : Disjoint (r.divisors.filter (fun g => g ≤ cutD N))
            (r.divisors.filter (fun g => cutD N < g)) := by
          rw [Finset.disjoint_left]
          intro g hg1 hg2
          have h1 := (Finset.mem_filter.mp hg1).2
          have h2 := (Finset.mem_filter.mp hg2).2
          omega
        have htot :
            (∑ g ∈ r.divisors, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
              (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ))) =
            (∑ g ∈ r.divisors.filter (fun g => g ≤ cutD N), ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
              (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ))) +
            (∑ g ∈ r.divisors.filter (fun g => cutD N < g), ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
              (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ))) := by
          conv_lhs => rw [hsplit]
          exact Finset.sum_union hdisj
        rw [htot, add_sub_cancel_left]
      rw [Finset.sum_congr rfl hd_sub]
      by_cases hcond : Squarefree r ∧ 2 ^ j * r < N
      · rw [if_pos hcond]
      · rw [if_neg hcond]
        rcases not_and_or.mp hcond with hnsq | hge
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
        · push_neg at hge
          simp only [deltaR_eq_zero_of_ge hge, zero_div, mul_zero, Finset.sum_const_zero]
    rw [hr_rew]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hr_each : ∀ r ∈ ((rSet N).filter (fun r => Nat.Coprime r N)).filter (fun r => Squarefree r ∧ 2 ^ j * r < N),
        |((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
          ∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ g ∈ r.divisors.filter (fun g => cutD N < g),
              ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ))| ≤
        Real.log (N : ℝ) *
          (∑ d ∈ Finset.Icc 1 (cutD N), (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) *
          (∑ g ∈ r.divisors.filter (fun g => cutD N < g),
            (((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) * (((r / g : ℕ) : ℝ) / (Nat.totient (r / g) : ℝ))) := by
      intro r hr
      obtain ⟨hr1f, hsq_r, hlt_r⟩ := Finset.mem_filter.mp hr
      have hrS := (Finset.mem_filter.mp hr1f).1
      have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hrS).1
      have hlogr0 : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hrI.1)
      have hlogrN : Real.log (r : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast hrI.1) (by exact_mod_cast hrI.2)
      rw [abs_mul, abs_mul, abs_of_nonneg hlogr0]
      have hd_abs :
          |∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ g ∈ r.divisors.filter (fun g => cutD N < g),
              ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ))| ≤
          (∑ d ∈ Finset.Icc 1 (cutD N), (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) *
            (∑ g ∈ r.divisors.filter (fun g => cutD N < g),
              (((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) * (((r / g : ℕ) : ℝ) / (Nat.totient (r / g) : ℝ))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hd_each : ∀ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N),
            |((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ g ∈ r.divisors.filter (fun g => cutD N < g),
                ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                  (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ))| ≤
            ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) *
              (∑ g ∈ r.divisors.filter (fun g => cutD N < g),
                (((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) * (((r / g : ℕ) : ℝ) / (Nat.totient (r / g) : ℝ))) := by
          intro d hd
          obtain ⟨hdI, hdr, _⟩ := Finset.mem_filter.mp hd
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
          rw [abs_mul]
          have hg_abs :
              |∑ g ∈ r.divisors.filter (fun g => cutD N < g),
                ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                  (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ))| ≤
              ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) *
                (∑ g ∈ r.divisors.filter (fun g => cutD N < g),
                  (((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) * (((r / g : ℕ) : ℝ) / (Nat.totient (r / g) : ℝ))) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun g hg => ?_
            have hgr : g ∣ r := (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1
            have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgr (by omega)
            have hg0 : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
            have hr_eq : g * (r / g) = r := Nat.mul_div_cancel' hgr
            have hcop_gr' : Nat.Coprime g (r / g) :=
              (Nat.squarefree_mul_iff.mp (hr_eq.symm ▸ hsq_r)).1
            have hphi_r : Nat.totient r = Nat.totient g * Nat.totient (r / g) := by
              conv_lhs => rw [← hr_eq]
              exact Nat.totient_mul hcop_gr'
            have hphi_M := totient_d2_g_r hsq_r hd1 hdr hgr
            rw [abs_mul, abs_div, abs_of_nonneg (deltaR_nonneg N j r),
              abs_of_nonneg (a := (Nat.totient (d ^ 2 * g * r) : ℝ)) (Nat.cast_nonneg _), hphi_M, hphi_r,
              Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
            have hdel := deltaR_le_mul hlt_r
            have hr_cast : (r : ℝ) = (g : ℝ) * ((r / g : ℕ) : ℝ) := by exact_mod_cast hr_eq.symm
            have hstep : deltaR N j r / ((d : ℝ) * (Nat.totient d : ℝ) * (g : ℝ) *
                  ((Nat.totient g : ℝ) * (Nat.totient (r / g) : ℝ))) ≤
                (1 / ((d : ℝ) * (Nat.totient d : ℝ))) *
                  ((((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) * (((r / g : ℕ) : ℝ) / (Nat.totient (r / g) : ℝ))) := by
              have hden_pos : (0 : ℝ) < (d : ℝ) * (Nat.totient d : ℝ) * (g : ℝ) *
                  ((Nat.totient g : ℝ) * (Nat.totient (r / g) : ℝ)) := by
                have hd_p : 0 < Nat.totient d := Nat.totient_pos.mpr (by omega)
                have hg_p : 0 < Nat.totient g := Nat.totient_pos.mpr (by omega)
                have hr'_pos : 0 < r / g := Nat.pos_of_ne_zero fun hr'0 => by
                  rw [hr'0, mul_zero] at hr_eq
                  omega
                have hr'_p : 0 < Nat.totient (r / g) := Nat.totient_pos.mpr hr'_pos
                positivity
              calc
                deltaR N j r / _
                  ≤ (((2 ^ j : ℕ) : ℝ) * (r : ℝ)) / _ :=
                    div_le_div_of_nonneg_right hdel hden_pos.le
                _ = (((2 ^ j : ℕ) : ℝ) * ((g : ℝ) * ((r / g : ℕ) : ℝ))) / _ := by rw [hr_cast]
                _ = (1 / ((d : ℝ) * (Nat.totient d : ℝ))) *
                      ((((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) * (((r / g : ℕ) : ℝ) / (Nat.totient (r / g) : ℝ))) := by
                    field_simp [hg0.ne']
            calc
              |((ArithmeticFunction.moebius g : ℤ) : ℝ)| * (deltaR N j r / _)
                ≤ 1 * ((1 / ((d : ℝ) * (Nat.totient d : ℝ))) *
                    ((((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) * (((r / g : ℕ) : ℝ) / (Nat.totient (r / g) : ℝ)))) :=
                  mul_le_mul (abs_moebius_real_le_one g) hstep (div_nonneg (deltaR_nonneg N j r) (by positivity)) zero_le_one
              _ = _ := one_mul _
          calc
            |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * |_|
              ≤ 1 * _ := mul_le_mul (abs_moebius_real_le_one d) hg_abs (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
        refine (Finset.sum_le_sum hd_each).trans ?_
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      calc
        |((ArithmeticFunction.moebius r : ℤ) : ℝ)| * Real.log (r : ℝ) * |_|
          ≤ 1 * Real.log (N : ℝ) * ((∑ d ∈ Finset.Icc 1 (cutD N), (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) *
              (∑ g ∈ r.divisors.filter (fun g => cutD N < g),
                (((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) * (((r / g : ℕ) : ℝ) / (Nat.totient (r / g) : ℝ)))) := by
            have h1 := abs_moebius_real_le_one r
            have hnn : 0 ≤ (∑ d ∈ Finset.Icc 1 (cutD N), (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) *
                (∑ g ∈ r.divisors.filter (fun g => cutD N < g),
                  (((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) * (((r / g : ℕ) : ℝ) / (Nat.totient (r / g) : ℝ))) :=
              mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
            gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum hr_each).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => by positivity))
    -- Swap ∑_r ∑_{g ∣ r, g > cutD N} into ∑_{g ∈ Ioc (cutD N) N} ∑_{r' ≤ N/(2^j*g), Squarefree r'}
    let R0 := ((rSet N).filter (fun r => Nat.Coprime r N)).filter (fun r => Squarefree r ∧ 2 ^ j * r < N)
    have hswap1 :
        (∑ r ∈ R0, ∑ g ∈ r.divisors.filter (fun g => cutD N < g),
            (((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) * (((r / g : ℕ) : ℝ) / (Nat.totient (r / g) : ℝ))) =
        ∑ r ∈ R0, ∑ g ∈ Finset.Ioc (cutD N) N,
          if g ∣ r then
            (((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) * (((r / g : ℕ) : ℝ) / (Nat.totient (r / g) : ℝ))
          else 0 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrN : r ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1).2
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1).1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext g
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hgr, _⟩, hgD⟩
        exact ⟨⟨hgD, (Nat.le_of_dvd (by omega) hgr).trans hrN⟩, hgr⟩
      · rintro ⟨⟨hgD, _⟩, hgr⟩
        exact ⟨⟨hgr, by omega⟩, hgD⟩
    rw [hswap1, Finset.sum_comm]
    refine Finset.sum_le_sum fun g hg => ?_
    have hgD : cutD N < g := (Finset.mem_Ioc.mp hg).1
    have hg1 : 1 ≤ g := by omega
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hbij :
        (∑ r ∈ R0.filter (fun r => g ∣ r),
            (((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) * (((r / g : ℕ) : ℝ) / (Nat.totient (r / g) : ℝ))) ≤
        ∑ r' ∈ (Finset.Icc 1 (N / (2 ^ j * g))).filter Squarefree,
          (((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) * ((r' : ℝ) / (Nat.totient r' : ℝ)) := by
      have hinj : (R0.filter (fun r => g ∣ r)).image (fun r => r / g) ⊆
          (Finset.Icc 1 (N / (2 ^ j * g))).filter Squarefree := by
        intro r' hr'
        rcases Finset.mem_image.mp hr' with ⟨r, hr, rfl⟩
        obtain ⟨hr0, hgr⟩ := Finset.mem_filter.mp hr
        obtain ⟨hr1f, hsq_r, hlt_r⟩ := Finset.mem_filter.mp hr0
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr1f).1).1).1
        have hr_eq : g * (r / g) = r := Nat.mul_div_cancel' hgr
        have hr'_1 : 1 ≤ r / g := Nat.pos_of_ne_zero fun hr'0 => by
          rw [hr'0, mul_zero] at hr_eq
          omega
        have hr'_sq : Squarefree (r / g) := Squarefree.of_mul_right (hr_eq.symm ▸ hsq_r)
        have hmul_lt : (2 ^ j * g) * (r / g) < N := by
          have : (2 ^ j * g) * (r / g) = 2 ^ j * (g * (r / g)) := by ring
          rw [this, hr_eq]; exact hlt_r
        have hr'_le : r / g ≤ N / (2 ^ j * g) :=
          (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.two_pow_pos j) (by omega))).mpr (by rw [mul_comm]; exact hmul_lt.le)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr'_1, hr'_le⟩, hr'_sq⟩
      have heq_img :
          (∑ r ∈ R0.filter (fun r => g ∣ r),
              (((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) * (((r / g : ℕ) : ℝ) / (Nat.totient (r / g) : ℝ))) =
          ∑ r' ∈ (R0.filter (fun r => g ∣ r)).image (fun r => r / g),
            (((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) * ((r' : ℝ) / (Nat.totient r' : ℝ)) := by
        symm
        refine Finset.sum_image fun r1 hr1 r2 hr2 heq => ?_
        have h1 := (Finset.mem_filter.mp hr1).2
        have h2 := (Finset.mem_filter.mp hr2).2
        calc
          r1 = g * (r1 / g) := (Nat.mul_div_cancel' h1).symm
          _ = g * (r2 / g) := by rw [heq]
          _ = r2 := Nat.mul_div_cancel' h2
      rw [heq_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg hinj fun _ _ _ => by positivity
    exact hbij
  refine hdiff.trans ?_
  have hg_sum :
      (∑ g ∈ Finset.Ioc (cutD N) N,
        (((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) *
          (∑ r' ∈ (Finset.Icc 1 (N / (2 ^ j * g))).filter Squarefree,
            (r' : ℝ) / (Nat.totient r' : ℝ))) ≤
      4 * (N : ℝ) * (2 * Real.sqrt 2 / Real.sqrt (cutD N : ℝ)) := by
    calc
      ∑ g ∈ Finset.Ioc (cutD N) N,
          (((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) *
            (∑ r' ∈ (Finset.Icc 1 (N / (2 ^ j * g))).filter Squarefree,
              (r' : ℝ) / (Nat.totient r' : ℝ))
        ≤ ∑ g ∈ Finset.Ioc (cutD N) N,
            (((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) * (4 * ((N / (2 ^ j * g) : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun g _ =>
            mul_le_mul_of_nonneg_left (sum_squarefree_div_totient_le _) (by positivity)
      _ ≤ ∑ g ∈ Finset.Ioc (cutD N) N,
            (((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) * (4 * ((N : ℝ) / (((2 ^ j : ℕ) : ℝ) * (g : ℝ)))) := by
          refine Finset.sum_le_sum fun g _ => ?_
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have hdiv := Nat.cast_div_le (m := N) (n := 2 ^ j * g) (α := ℝ)
          rw [Nat.cast_mul] at hdiv
          exact hdiv
      _ = 4 * (N : ℝ) * ∑ g ∈ Finset.Ioc (cutD N) N, (1 : ℝ) / ((g : ℝ) * (Nat.totient g : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          have h2j_ne : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [h2j_ne]
      _ ≤ 4 * (N : ℝ) * (2 * Real.sqrt 2 / Real.sqrt (cutD N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_mul_totient_Ioc_le (cutD N) N hD1) (by positivity)
  have hd_sum := sum_inv_mul_totient_Icc_le (cutD N)
  have hsqrtD : (1 / Real.sqrt 2) * (Real.log (N : ℝ)) ^ (4 : ℕ) ≤ Real.sqrt (cutD N : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hD_ge
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one] at h1
    have hsq : (Real.log (N : ℝ)) ^ (8 : ℕ) = ((Real.log (N : ℝ)) ^ (4 : ℕ)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)] at h1
    exact h1
  have hdivD : 2 * Real.sqrt 2 / Real.sqrt (cutD N : ℝ) ≤ 4 / (Real.log (N : ℝ)) ^ (4 : ℕ) := by
    have hpos1 : 0 < (1 / Real.sqrt 2) * (Real.log (N : ℝ)) ^ (4 : ℕ) := by positivity
    calc
      2 * Real.sqrt 2 / Real.sqrt (cutD N : ℝ)
        ≤ 2 * Real.sqrt 2 / ((1 / Real.sqrt 2) * (Real.log (N : ℝ)) ^ (4 : ℕ)) :=
          div_le_div_of_nonneg_left (by positivity) hpos1 hsqrtD
      _ = 4 / (Real.log (N : ℝ)) ^ (4 : ℕ) := by
          have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have hs2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hlne : (Real.log (N : ℝ)) ^ (4 : ℕ) ≠ 0 := by positivity
          field_simp [hs2ne, hlne]
          nlinarith [hs2]
  have hnn_d : 0 ≤ ∑ d ∈ Finset.Icc 1 (cutD N), (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hnn_g : 0 ≤ ∑ g ∈ Finset.Ioc (cutD N) N,
      (((2 ^ j : ℕ) : ℝ) / (Nat.totient g : ℝ)) *
        (∑ r' ∈ (Finset.Icc 1 (N / (2 ^ j * g))).filter Squarefree,
          (r' : ℝ) / (Nat.totient r' : ℝ)) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  calc
    Real.log (N : ℝ) * (∑ d ∈ Finset.Icc 1 (cutD N), (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) * _
      ≤ Real.log (N : ℝ) * 4 * (4 * (N : ℝ) * (4 / (Real.log (N : ℝ)) ^ (4 : ℕ))) := by
        have hg2 : _ ≤ 4 * (N : ℝ) * (4 / (Real.log (N : ℝ)) ^ (4 : ℕ)) :=
          hg_sum.trans (mul_le_mul_of_nonneg_left hdivD (by positivity))
        gcongr
    _ = 64 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by
        have hlne : Real.log (N : ℝ) ≠ 0 := by linarith
        field_simp [hlne]; ring

/-- Step C+D: Cancel `φ(r)` inside `mtFull` and apply coprime Möbius cancellation on `r`. -/
lemma abs_mtFull_mid_bound (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N1 : ℕ, 1000 ≤ N1 ∧ ∀ N j : ℕ, N1 ≤ N →
      N ^ (98 : ℕ) * (2 ^ j) ^ (200 : ℕ) < N ^ (200 : ℕ) →
      |mtFull N j| ≤ C * (N : ℝ) ^ (91 / 100 : ℝ) * Real.log (N : ℝ) := by
  obtain ⟨Cmu, hCmu, hmu⟩ := moebius_coprime_Icc_bound hGRH
  obtain ⟨N1, hN1, hlog24⟩ := exists_N1_log24
  refine ⟨20 * Cmu, by linarith, N1, hN1, fun N j hN h2j_hi => ?_⟩
  have hN1000 : 1000 ≤ N := hN1.trans hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1r
  have h2j_le : ((2 ^ j : ℕ) : ℝ) ≤ (N : ℝ) ^ (51 / 100 : ℝ) :=
    pow_2j_upper_of_mid (by omega) h2j_hi
  have hD_le_N : cutD N ≤ N := by
    have h1 : (cutD N : ℝ) ≤ (Real.log (N : ℝ)) ^ (8 : ℕ) := Nat.floor_le (by positivity)
    have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have he : Real.exp 1 ≤ (N : ℝ) := (Real.exp_one_lt_three.le).trans (by exact_mod_cast (show 3 ≤ N by omega))
      have := Real.log_le_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at this
    have h2 : (Real.log (N : ℝ)) ^ (8 : ℕ) ≤ (Real.log (N : ℝ)) ^ (24 : ℕ) :=
      pow_le_pow_right₀ hlog1 (by norm_num)
    have h3 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    have h4 : (cutD N : ℝ) ≤ (N : ℝ) := h1.trans (h2.trans ((hlog24 N hN).trans h3))
    exact_mod_cast h4
  -- Collapse g-sum and swap r and d
  have hcollapse : mtFull N j =
      - ∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d N),
        (((ArithmeticFunction.moebius d : ℤ) : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) *
          ∑ r ∈ rSet N,
            (if Nat.Coprime r (N * d) then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0) *
              (Real.log (r : ℝ) * (deltaR N j r / (r : ℝ))) := by
    unfold mtFull
    congr 1
    have hstep1 :
        (∑ r ∈ (rSet N).filter (fun r => Nat.Coprime r N),
          ((ArithmeticFunction.moebius r : ℤ) : ℝ) * Real.log (r : ℝ) *
            ∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ g ∈ r.divisors,
                ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                  (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ))) =
        ∑ r ∈ (rSet N).filter (fun r => Nat.Coprime r N),
          ∑ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d N),
            if Nat.Coprime d r then
              (((ArithmeticFunction.moebius d : ℤ) : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) *
                (((ArithmeticFunction.moebius r : ℤ) : ℝ) * (Real.log (r : ℝ) * (deltaR N j r / (r : ℝ))))
            else 0 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrS := (Finset.mem_filter.mp hr).1
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrS).1).1
      have hfeq : (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d r ∧ Nat.Coprime d N) =
          ((Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d N)).filter (fun d => Nat.Coprime d r) := by
        ext d; simp only [Finset.mem_filter]; tauto
      rw [hfeq, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      by_cases hdr : Nat.Coprime d r
      · rw [if_pos hdr, if_pos hdr]
        by_cases hsq : Squarefree r
        · have hphi_r_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by
            exact_mod_cast Nat.totient_pos.mpr (by omega)
          have hinner_g :
              (∑ g ∈ r.divisors, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                (deltaR N j r / (Nat.totient (d ^ 2 * g * r) : ℝ))) =
              (deltaR N j r / ((d : ℝ) * (Nat.totient d : ℝ) * (Nat.totient r : ℝ))) *
                ∑ g ∈ r.divisors, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g hg => ?_
            have hgr : g ∣ r := (Nat.mem_divisors.mp hg).1
            rw [totient_d2_g_r hsq hd1 hdr hgr]
            push_cast; ring
          rw [hinner_g, sum_moebius_div_eq_totient_div r hsq]
          field_simp [hphi_r_pos.ne']
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
      · rw [if_neg hdr, if_neg hdr]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcop_iff : Nat.Coprime r (N * d) ↔ Nat.Coprime r N ∧ Nat.Coprime d r := by
      rw [Nat.coprime_mul_iff_right, Nat.coprime_comm (m := d) (n := r)]
    by_cases h1 : Nat.Coprime r N
    · by_cases h2 : Nat.Coprime d r
      · rw [if_pos h1, if_pos h2, if_pos (hcop_iff.mpr ⟨h1, h2⟩)]
      · rw [if_pos h1, if_neg h2, if_neg (mt hcop_iff.mp (by tauto))]; ring
    · rw [if_neg h1, if_neg (mt hcop_iff.mp (by tauto))]; ring
  rw [hcollapse, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  -- Bound the inner r-sum for each fixed d ≤ cutD N
  have hd_inner : ∀ d ∈ (Finset.Icc 1 (cutD N)).filter (fun d => Nat.Coprime d N),
      |(((ArithmeticFunction.moebius d : ℤ) : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) *
        ∑ r ∈ rSet N,
          (if Nat.Coprime r (N * d) then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0) *
            (Real.log (r : ℝ) * (deltaR N j r / (r : ℝ)))| ≤
      ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) *
        (5 * Cmu * (N : ℝ) ^ (91 / 100 : ℝ) * Real.log (N : ℝ)) := by
    intro d hd
    have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hd1 : 1 ≤ d := hdI.1
    have hNd_le : ((N * d : ℕ) : ℝ) ^ (1 / 100 : ℝ) ≤ (N : ℝ) ^ (2 / 100 : ℝ) := by
      have h1 : ((N * d : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
        have h2 : N * d ≤ N * N := Nat.mul_le_mul_left N (hdI.2.trans hD_le_N)
        have h3 : ((N * d : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by
          have : N * d ≤ N ^ 2 := by simpa only [sq] using h2
          exact_mod_cast this
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact h3
      calc
        ((N * d : ℕ) : ℝ) ^ (1 / 100 : ℝ)
          ≤ ((N : ℝ) ^ (2 : ℝ)) ^ (1 / 100 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by norm_num)
        _ = (N : ℝ) ^ (2 / 100 : ℝ) := by
            rw [← Real.rpow_mul hN0.le]; norm_num
    rw [abs_mul, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (d : ℝ) * (Nat.totient d : ℝ) by positivity)]
    have hmu_d : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| / ((d : ℝ) * (Nat.totient d : ℝ)) ≤
        1 / ((d : ℝ) * (Nat.totient d : ℝ)) :=
      div_le_div_of_nonneg_right (abs_moebius_real_le_one d) (by positivity)
    -- Split rSet N into S1 (2^(j+1)*r ≤ N), S2 (2^j*r < N < 2^(j+1)*r), and rest (N ≤ 2^j*r, where deltaR = 0)
    let S1 := (rSet N).filter (fun r => 2 ^ (j + 1) * r ≤ N)
    let S2 := (rSet N).filter (fun r => 2 ^ j * r < N ∧ N < 2 ^ (j + 1) * r)
    have hsplit_r :
        (∑ r ∈ rSet N,
          (if Nat.Coprime r (N * d) then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0) *
            (Real.log (r : ℝ) * (deltaR N j r / (r : ℝ)))) =
        (∑ r ∈ S1,
          (if Nat.Coprime r (N * d) then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0) *
            (Real.log (r : ℝ) * (deltaR N j r / (r : ℝ)))) +
        (∑ r ∈ S2,
          (if Nat.Coprime r (N * d) then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0) *
            (Real.log (r : ℝ) * (deltaR N j r / (r : ℝ)))) := by
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        have h1 := (Finset.mem_filter.mp hr1).2
        have h2 := (Finset.mem_filter.mp hr2).2.2
        omega
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
      intro r hr hnot
      rw [Finset.mem_union] at hnot
      have hge : N ≤ 2 ^ j * r := by
        by_contra hlt
        push_neg at hlt
        by_cases h2 : 2 ^ (j + 1) * r ≤ N
        · exact hnot (Or.inl (Finset.mem_filter.mpr ⟨hr, h2⟩))
        · exact hnot (Or.inr (Finset.mem_filter.mpr ⟨hr, hlt, by omega⟩))
      simp [deltaR_eq_zero_of_ge hge]
    -- Helper bound for ∑_{r ∈ Icc a b} (if Coprime r (N*d) then μ r else 0) * log r when a, b ∈ rSet N
    have hlog_Icc_bound : ∀ a b : ℕ, a ∈ rSet N → b ∈ rSet N → a ≤ b →
        ((2 ^ j : ℕ) : ℝ) *
          |∑ r ∈ Finset.Icc a b,
            (if Nat.Coprime r (N * d) then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0) *
              Real.log (r : ℝ)| ≤
        2 * Cmu * (N : ℝ) ^ (91 / 100 : ℝ) * Real.log (N : ℝ) := by
      intro a b ha hb hab
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hbN : b ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
      have hb_le := (rSet_bounds hN1000 hb).2.2
      have hM0 : 0 ≤ Cmu * ((N * d : ℕ) : ℝ) ^ (1 / 100 : ℝ) * (b : ℝ) ^ (76 / 100 : ℝ) := by
        positivity
      have habel := abel_sum_Icc_monotone_nonneg (g := fun r : ℕ => Real.log (r : ℝ)) hab hM0
        (fun r hr => Real.log_nonneg (by exact_mod_cast (ha1.trans (Finset.mem_Icc.mp hr).1)))
        (fun r hr => by
          have hr1 : 1 ≤ r := ha1.trans (Finset.mem_Ico.mp hr).1
          have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
          exact Real.log_le_log hr0 (by push_cast; linarith))
        (fun u hu => by
          obtain ⟨hau, hub⟩ := Finset.mem_Icc.mp hu
          have h1 := hmu (N * d) a u (Nat.mul_pos (by omega) hd1) ha1 hau
          refine h1.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hub) (by norm_num)) (by positivity)))
      have hlogb : Real.log (b : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast (ha1.trans hab)) (by exact_mod_cast hbN)
      have hb_pow : (b : ℝ) ^ (76 / 100 : ℝ) ≤ (N : ℝ) ^ (3762 / 10000 : ℝ) := by
        calc
          (b : ℝ) ^ (76 / 100 : ℝ)
            ≤ ((N : ℝ) ^ (495 / 1000 : ℝ)) ^ (76 / 100 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hb_le (by norm_num)
          _ = (N : ℝ) ^ (3762 / 10000 : ℝ) := by
              rw [← Real.rpow_mul hN0.le]; norm_num
      have hexp : (N : ℝ) ^ (51 / 100 : ℝ) * ((N : ℝ) ^ (2 / 100 : ℝ) * (N : ℝ) ^ (3762 / 10000 : ℝ)) ≤
          (N : ℝ) ^ (91 / 100 : ℝ) := by
        rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
        exact Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
      calc
        ((2 ^ j : ℕ) : ℝ) * |_|
          ≤ (N : ℝ) ^ (51 / 100 : ℝ) *
              ((Cmu * ((N * d : ℕ) : ℝ) ^ (1 / 100 : ℝ) * (b : ℝ) ^ (76 / 100 : ℝ)) * (2 * Real.log (b : ℝ))) :=
            mul_le_mul h2j_le habel (abs_nonneg _) (by positivity)
        _ ≤ (N : ℝ) ^ (51 / 100 : ℝ) *
              ((Cmu * (N : ℝ) ^ (2 / 100 : ℝ) * (N : ℝ) ^ (3762 / 10000 : ℝ)) * (2 * Real.log (N : ℝ))) := by
            have hlogb0 : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (ha1.trans hab))
            gcongr
        _ = 2 * Cmu * ((N : ℝ) ^ (51 / 100 : ℝ) * ((N : ℝ) ^ (2 / 100 : ℝ) * (N : ℝ) ^ (3762 / 10000 : ℝ))) *
              Real.log (N : ℝ) := by ring
        _ ≤ 2 * Cmu * (N : ℝ) ^ (91 / 100 : ℝ) * Real.log (N : ℝ) := by
            gcongr
    -- Bound S1
    have hS1 :
        |∑ r ∈ S1,
          (if Nat.Coprime r (N * d) then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0) *
            (Real.log (r : ℝ) * (deltaR N j r / (r : ℝ)))| ≤
        2 * Cmu * (N : ℝ) ^ (91 / 100 : ℝ) * Real.log (N : ℝ) := by
      rcases S1.eq_empty_or_nonempty with hE | hne
      · rw [hE, Finset.sum_empty, abs_zero]; positivity
      · let R1 := S1.min' hne
        let R2 := S1.max' hne
        have hR1 : R1 ∈ S1 := S1.min'_mem hne
        have hR2 : R2 ∈ S1 := S1.max'_mem hne
        have hR12 : R1 ≤ R2 := S1.min'_le R2 hR2
        have hS1_eq : S1 = Finset.Icc R1 R2 := by
          ext r; simp only [Finset.mem_Icc]
          constructor
          · intro hr; exact ⟨S1.min'_le r hr, S1.le_max' r hr⟩
          · rintro ⟨hr1, hr2⟩
            have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hR1).1
            have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp hR2).1
            have hR2_cond := (Finset.mem_filter.mp hR2).2
            rw [Finset.mem_filter, rSet, Finset.mem_filter, Finset.mem_Icc]
            have hpow1 : R1 ^ (200 : ℕ) ≤ r ^ (200 : ℕ) := Nat.pow_le_pow_left hr1 200
            have hpow2 : r ^ (200 : ℕ) ≤ R2 ^ (200 : ℕ) := Nat.pow_le_pow_left hr2 200
            exact ⟨⟨⟨(Finset.mem_Icc.mp h1.1).1.trans hr1, hr2.trans (Finset.mem_Icc.mp h2.1).2⟩,
              lt_of_lt_of_le h1.2.1 hpow1, hpow2.trans h2.2.2⟩,
              (Nat.mul_le_mul_left _ hr2).trans hR2_cond⟩
        have hrew :
            (∑ r ∈ S1,
              (if Nat.Coprime r (N * d) then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0) *
                (Real.log (r : ℝ) * (deltaR N j r / (r : ℝ)))) =
            ((2 ^ j : ℕ) : ℝ) *
              ∑ r ∈ Finset.Icc R1 R2,
                (if Nat.Coprime r (N * d) then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0) *
                  Real.log (r : ℝ) := by
          rw [Finset.mul_sum]
          conv_lhs => rw [hS1_eq]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrS1 : r ∈ S1 := hS1_eq.symm ▸ hr
          have hr_cond := (Finset.mem_filter.mp hrS1).2
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hrS1).1).1).1
          have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
          have hdel : deltaR N j r = ((2 ^ j : ℕ) : ℝ) * (r : ℝ) := by
            unfold deltaR
            have h2j_r : 2 ^ j * r ≤ N :=
              (Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))).trans hr_cond
            rw [min_eq_right hr_cond, min_eq_right h2j_r, pow_succ]
            push_cast; ring
          rw [hdel]
          field_simp [hr0.ne']
        rw [hrew, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact hlog_Icc_bound R1 R2 (Finset.mem_filter.mp hR1).1 (Finset.mem_filter.mp hR2).1 hR12
    -- Bound S2
    have hS2 :
        |∑ r ∈ S2,
          (if Nat.Coprime r (N * d) then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0) *
            (Real.log (r : ℝ) * (deltaR N j r / (r : ℝ)))| ≤
        3 * Cmu * (N : ℝ) ^ (91 / 100 : ℝ) * Real.log (N : ℝ) := by
      rcases S2.eq_empty_or_nonempty with hE | hne
      · rw [hE, Finset.sum_empty, abs_zero]; positivity
      · let R3 := S2.min' hne
        let R4 := S2.max' hne
        have hR3 : R3 ∈ S2 := S2.min'_mem hne
        have hR4 : R4 ∈ S2 := S2.max'_mem hne
        have hR34 : R3 ≤ R4 := S2.min'_le R4 hR4
        have hS2_eq : S2 = Finset.Icc R3 R4 := by
          ext r; simp only [Finset.mem_Icc]
          constructor
          · intro hr; exact ⟨S2.min'_le r hr, S2.le_max' r hr⟩
          · rintro ⟨hr1, hr2⟩
            have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hR3).1
            have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp hR4).1
            have hR3_cond := (Finset.mem_filter.mp hR3).2
            have hR4_cond := (Finset.mem_filter.mp hR4).2
            rw [Finset.mem_filter, rSet, Finset.mem_filter, Finset.mem_Icc]
            have hpow1 : R3 ^ (200 : ℕ) ≤ r ^ (200 : ℕ) := Nat.pow_le_pow_left hr1 200
            have hpow2 : r ^ (200 : ℕ) ≤ R4 ^ (200 : ℕ) := Nat.pow_le_pow_left hr2 200
            exact ⟨⟨⟨(Finset.mem_Icc.mp h1.1).1.trans hr1, hr2.trans (Finset.mem_Icc.mp h2.1).2⟩,
              lt_of_lt_of_le h1.2.1 hpow1, hpow2.trans h2.2.2⟩,
              lt_of_le_of_lt (Nat.mul_le_mul_left _ hr2) hR4_cond.1,
              lt_of_lt_of_le hR3_cond.2 (Nat.mul_le_mul_left _ hr1)⟩
        have hrew :
            (∑ r ∈ S2,
              (if Nat.Coprime r (N * d) then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0) *
                (Real.log (r : ℝ) * (deltaR N j r / (r : ℝ)))) =
            (N : ℝ) *
              (∑ r ∈ Finset.Icc R3 R4,
                (if Nat.Coprime r (N * d) then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0) *
                  (Real.log (r : ℝ) / (r : ℝ))) -
            ((2 ^ j : ℕ) : ℝ) *
              (∑ r ∈ Finset.Icc R3 R4,
                (if Nat.Coprime r (N * d) then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0) *
                  Real.log (r : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          conv_lhs => rw [hS2_eq]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrS2 : r ∈ S2 := hS2_eq.symm ▸ hr
          have hr_cond := (Finset.mem_filter.mp hrS2).2
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hrS2).1).1).1
          have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
          have hdel : deltaR N j r = (N : ℝ) - ((2 ^ j : ℕ) : ℝ) * (r : ℝ) := by
            unfold deltaR
            rw [min_eq_left hr_cond.2.le, min_eq_right hr_cond.1.le, Nat.cast_mul]
          rw [hdel]
          field_simp [hr0.ne']
        rw [hrew]
        have hpartA :
            (N : ℝ) *
              |∑ r ∈ Finset.Icc R3 R4,
                (if Nat.Coprime r (N * d) then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0) *
                  (Real.log (r : ℝ) / (r : ℝ))| ≤
            Cmu * (N : ℝ) ^ (91 / 100 : ℝ) * Real.log (N : ℝ) := by
          have hR3S := (Finset.mem_filter.mp hR3).1
          have hR4S := (Finset.mem_filter.mp hR4).1
          obtain ⟨hR3_ge3, hR3_gt, _⟩ := rSet_bounds hN1000 hR3S
          have hR4_le := (rSet_bounds hN1000 hR4S).2.2
          have hR3_N : R3 ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hR3S).1).2
          have hM0 : 0 ≤ Cmu * ((N * d : ℕ) : ℝ) ^ (1 / 100 : ℝ) * (R4 : ℝ) ^ (76 / 100 : ℝ) := by
            positivity
          have habel := abel_sum_Icc_antitone_nonneg (g := fun r : ℕ => Real.log (r : ℝ) / (r : ℝ)) hR34 hM0
            (fun r hr => div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by have := (Finset.mem_Icc.mp hr).1; omega))) (Nat.cast_nonneg r))
            (fun r hr => log_div_antitone (hR3_ge3.trans (Finset.mem_Ico.mp hr).1))
            (fun u hu => by
              obtain ⟨h3u, hu4⟩ := Finset.mem_Icc.mp hu
              have h1 := hmu (N * d) R3 u (Nat.mul_pos (by omega) hd1) (by omega) h3u
              refine h1.trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hu4) (by norm_num)) (by positivity)))
          have hR4_pow : (R4 : ℝ) ^ (76 / 100 : ℝ) ≤ (N : ℝ) ^ (3762 / 10000 : ℝ) := by
            calc
              (R4 : ℝ) ^ (76 / 100 : ℝ)
                ≤ ((N : ℝ) ^ (495 / 1000 : ℝ)) ^ (76 / 100 : ℝ) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hR4_le (by norm_num)
              _ = (N : ℝ) ^ (3762 / 10000 : ℝ) := by
                  rw [← Real.rpow_mul hN0.le]; norm_num
          have hlogR3 : Real.log (R3 : ℝ) / (R3 : ℝ) ≤ Real.log (N : ℝ) / (N : ℝ) ^ (49 / 100 : ℝ) := by
            have hl1 : Real.log (R3 : ℝ) ≤ Real.log (N : ℝ) :=
              Real.log_le_log (by exact_mod_cast (show 0 < R3 by omega)) (by exact_mod_cast hR3_N)
            exact div_le_div₀ hlogN0 hl1 (Real.rpow_pos_of_pos hN0 _) hR3_gt.le
          have hexp : (N : ℝ) * ((N : ℝ) ^ (2 / 100 : ℝ) * (N : ℝ) ^ (3762 / 10000 : ℝ)) /
              (N : ℝ) ^ (49 / 100 : ℝ) ≤ (N : ℝ) ^ (91 / 100 : ℝ) := by
            rw [show (N : ℝ) * ((N : ℝ) ^ (2 / 100 : ℝ) * (N : ℝ) ^ (3762 / 10000 : ℝ)) /
                (N : ℝ) ^ (49 / 100 : ℝ) =
              (N : ℝ) ^ (1 : ℝ) * ((N : ℝ) ^ (2 / 100 : ℝ) * (N : ℝ) ^ (3762 / 10000 : ℝ)) /
                (N : ℝ) ^ (49 / 100 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_sub hN0]
            exact Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
          calc
            (N : ℝ) * |_|
              ≤ (N : ℝ) * ((Cmu * ((N * d : ℕ) : ℝ) ^ (1 / 100 : ℝ) * (R4 : ℝ) ^ (76 / 100 : ℝ)) *
                  (Real.log (R3 : ℝ) / (R3 : ℝ))) := mul_le_mul_of_nonneg_left habel hN0.le
            _ ≤ (N : ℝ) * ((Cmu * (N : ℝ) ^ (2 / 100 : ℝ) * (N : ℝ) ^ (3762 / 10000 : ℝ)) *
                  (Real.log (N : ℝ) / (N : ℝ) ^ (49 / 100 : ℝ))) := by
                have hlr0 : 0 ≤ Real.log (R3 : ℝ) / (R3 : ℝ) :=
                  div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ R3 by omega))) (Nat.cast_nonneg _)
                gcongr
            _ = Cmu * ((N : ℝ) * ((N : ℝ) ^ (2 / 100 : ℝ) * (N : ℝ) ^ (3762 / 10000 : ℝ)) /
                  (N : ℝ) ^ (49 / 100 : ℝ)) * Real.log (N : ℝ) := by ring
            _ ≤ Cmu * (N : ℝ) ^ (91 / 100 : ℝ) * Real.log (N : ℝ) := by gcongr
        have hpartB := hlog_Icc_bound R3 R4 (Finset.mem_filter.mp hR3).1 (Finset.mem_filter.mp hR4).1 hR34
        have htri := abs_sub
          ((N : ℝ) * ∑ r ∈ Finset.Icc R3 R4,
            (if Nat.Coprime r (N * d) then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0) *
              (Real.log (r : ℝ) / (r : ℝ)))
          (((2 ^ j : ℕ) : ℝ) * ∑ r ∈ Finset.Icc R3 R4,
            (if Nat.Coprime r (N * d) then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0) *
              Real.log (r : ℝ))
        rw [abs_mul, abs_mul, abs_of_nonneg hN0.le,
          abs_of_nonneg (a := ((2 ^ j : ℕ) : ℝ)) (Nat.cast_nonneg _)] at htri
        linarith
    have htotal_r :
        |∑ r ∈ rSet N,
          (if Nat.Coprime r (N * d) then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0) *
            (Real.log (r : ℝ) * (deltaR N j r / (r : ℝ)))| ≤
        5 * Cmu * (N : ℝ) ^ (91 / 100 : ℝ) * Real.log (N : ℝ) := by
      rw [hsplit_r]
      exact (abs_add_le _ _).trans (by linarith)
    exact mul_le_mul hmu_d htotal_r (abs_nonneg _) (by positivity)
  refine (Finset.sum_le_sum hd_inner).trans ?_
  rw [← Finset.sum_mul]
  have hd_sub := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun d => Nat.Coprime d N) (Finset.Icc 1 (cutD N)))
    (fun d _ _ => (by positivity : (0 : ℝ) ≤ 1 / ((d : ℝ) * (Nat.totient d : ℝ))))
  have hd4 := hd_sub.trans (sum_inv_mul_totient_Icc_le (cutD N))
  have hm := mul_le_mul_of_nonneg_right hd4 (show 0 ≤ 5 * Cmu * (N : ℝ) ^ (91 / 100 : ℝ) * Real.log (N : ℝ) by positivity)
  linarith

/-- Combined middle-range bound on `|term1 N j|`. -/
theorem term1_mid_bound
    (hGRH_full : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (hGRH_prim : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N1 : ℕ, 1000 ≤ N1 ∧ ∀ N j : ℕ, N1 ≤ N →
      N ^ (98 : ℕ) * (2 ^ j) ^ (200 : ℕ) < N ^ (200 : ℕ) →
      |term1 N j| ≤ 84 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 +
        C * (N : ℝ) ^ (995 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 20 := by
  obtain ⟨C1, hC1, N1a, hN1a, hA⟩ := abs_truncAll_sub_mtTrunc_le hGRH_full
  obtain ⟨C2, hC2, N1b, hN1b, hD⟩ := abs_mtFull_mid_bound hGRH_prim
  refine ⟨C1 + C2 + 4, by linarith, max N1a N1b, le_trans hN1a (le_max_left _ _), fun N j hN h2j_hi => ?_⟩
  have hNa : N1a ≤ N := (le_max_left _ _).trans hN
  have hNb : N1b ≤ N := (le_max_right _ _).trans hN
  have hN1000 : 1000 ≤ N := hN1a.trans hNa
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have he : Real.exp 1 ≤ (N : ℝ) := (Real.exp_one_lt_three.le).trans (by exact_mod_cast (show 3 ≤ N by omega))
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have h1 := abs_term1_sub_truncCop_le (j := j) hN1000
  have h2 := abs_truncCop_sub_truncAll_le (j := j) hN1000
  have h3 := hA N j hNa
  have h4 := abs_mtFull_sub_mtTrunc_le (j := j) hN1000
  have h5 := hD N j hNb h2j_hi
  have hdecomp : term1 N j =
      (term1 N j - term1TruncCop N j) + (term1TruncCop N j - term1TruncAll N j) +
      (term1TruncAll N j - mtTrunc N j) - (mtFull N j - mtTrunc N j) + mtFull N j := by ring
  have htri : |term1 N j| ≤
      |term1 N j - term1TruncCop N j| + |term1TruncCop N j - term1TruncAll N j| +
      |term1TruncAll N j - mtTrunc N j| + |mtFull N j - mtTrunc N j| + |mtFull N j| := by
    conv_lhs => rw [hdecomp]
    have t1 := abs_add_le
      ((term1 N j - term1TruncCop N j) + (term1TruncCop N j - term1TruncAll N j) +
        (term1TruncAll N j - mtTrunc N j) - (mtFull N j - mtTrunc N j)) (mtFull N j)
    have t2 := abs_sub
      ((term1 N j - term1TruncCop N j) + (term1TruncCop N j - term1TruncAll N j) +
        (term1TruncAll N j - mtTrunc N j)) (mtFull N j - mtTrunc N j)
    have t3 := abs_add_le
      ((term1 N j - term1TruncCop N j) + (term1TruncCop N j - term1TruncAll N j))
      (term1TruncAll N j - mtTrunc N j)
    have t4 := abs_add_le (term1 N j - term1TruncCop N j) (term1TruncCop N j - term1TruncAll N j)
    linarith
  -- Dominate all power-saving terms by (C1 + C2 + 4) * N^{995/1000} * (log N)^20
  have h2' : 4 * (N : ℝ) ^ (495 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 20 ≤
      4 * (N : ℝ) ^ (995 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 20 := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hN1r (show (495 / 1000 : ℝ) ≤ 995 / 1000 by norm_num)
    gcongr
  have h3' : C1 * (N : ℝ) ^ (995 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 19 ≤
      C1 * (N : ℝ) ^ (995 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 20 := by
    have hlp := pow_le_pow_right₀ hlogN1 (show (19 : ℕ) ≤ 20 by norm_num)
    gcongr
  have h5' : C2 * (N : ℝ) ^ (91 / 100 : ℝ) * Real.log (N : ℝ) ≤
      C2 * (N : ℝ) ^ (995 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 20 := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hN1r (show (91 / 100 : ℝ) ≤ 995 / 1000 by norm_num)
    have hlp : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ (20 : ℕ) := by
      simpa only [pow_one] using pow_le_pow_right₀ hlogN1 (show (1 : ℕ) ≤ 20 by norm_num)
    gcongr
  have hsum_eq :
      20 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 + 64 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 =
        84 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by ring
  have hpow_eq :
      C1 * (N : ℝ) ^ (995 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 20 +
        C2 * (N : ℝ) ^ (995 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 20 +
        4 * (N : ℝ) ^ (995 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 20 =
      (C1 + C2 + 4) * (N : ℝ) ^ (995 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 20 := by ring
  linarith

end
end RedAMovingCut
