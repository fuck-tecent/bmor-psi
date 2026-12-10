import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110A1
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110W

/-!
# Steps 2--3 of Proposition 11.10 (KOP): `BlkA2U`, the upper bound for `M`

Writing `π^λ_e(I)` as a sum over `n = e q`, the sum `M` becomes `Σ_n F(n)`, and
`F(n) ≤ [Q(n)] S(N; e_n) W(n)` with `q_n = P⁺(n)`, `e_n = n / q_n` (Lemma 11.9(ii)).
If `W(n) ≠ 0` then `Ω(n) = j` (Lemma 11.9, `Wfun_spec`). Unless `q_n ∣ N` or `n` is divisible by
the square of a prime `> e^{λ0}`, `S(N; e_n) ≤ S(N; n)` and `n` is counted by `Σ_{n ∈ I} r•(n)`.
The exceptional `n` number `O(L N^{1-λ} + N L^{-B*})`, and `ρ ≤ L` on `[1, N]`.
-/

namespace KcSatheTarget

noncomputable section

open Finset Filter
open scoped BigOperators Classical

namespace KOP2U

/-! ## The largest prime factor -/

lemma le_Pplus (n p : ℕ) (hp : p ∈ n.primeFactors) : p ≤ Pplus n := by
  unfold Pplus
  rw [dif_pos ⟨p, hp⟩]
  exact Finset.le_max' _ _ hp

lemma Pplus_prime_dvd (n : ℕ) (h : (Pplus n).Prime) : Pplus n ∣ n ∧ n ≠ 0 := by
  unfold Pplus at h ⊢
  split_ifs at h ⊢ with hne
  · have hm := Finset.max'_mem _ hne
    exact ⟨Nat.dvd_of_mem_primeFactors hm, (Nat.mem_primeFactors.mp hm).2.2⟩
  · exact absurd h Nat.not_prime_one

lemma Pplus_mul_prime (e q : ℕ) (he : e ≠ 0) (hq : q.Prime) (h : Pplus e ≤ q) :
    Pplus (e * q) = q := by
  have hqmem : q ∈ (e * q).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q e, mul_ne_zero he hq.ne_zero⟩
  apply le_antisymm _ (le_Pplus _ _ hqmem)
  unfold Pplus
  rw [dif_pos ⟨q, hqmem⟩]
  apply Finset.max'_le
  intro p hp
  rw [Nat.primeFactors_mul he hq.ne_zero, Finset.mem_union] at hp
  rcases hp with hp | hp
  · exact le_trans (le_Pplus _ _ hp) h
  · rw [hq.primeFactors, Finset.mem_singleton] at hp; omega

lemma Pplus_le_of_dvd (d e : ℕ) (he : e ≠ 0) (hd : d ∣ e) : Pplus d ≤ Pplus e := by
  have hd0 : d ≠ 0 := by rintro rfl; exact he (zero_dvd_iff.mp hd)
  by_cases hne : d.primeFactors.Nonempty
  · obtain ⟨p, hp⟩ := hne
    have hsub : d.primeFactors ⊆ e.primeFactors := Nat.primeFactors_mono hd he
    unfold Pplus
    rw [dif_pos ⟨p, hp⟩, dif_pos ⟨p, hsub hp⟩]
    exact Finset.max'_subset _ hsub
  · have h1 : Pplus d = 1 := by unfold Pplus; rw [dif_neg hne]
    rw [h1]
    unfold Pplus
    split_ifs with h2
    · exact (Nat.mem_primeFactors.mp (Finset.max'_mem _ h2)).1.one_lt.le
    · exact le_refl _

/-! ## `π^λ_e(I)` as a sum over `n = e q` -/

/-- the condition on `q` in `π^λ_e(I)` -/
def Qc (lam η : ℝ) (N e q : ℕ) : Prop :=
  Nat.Prime q ∧ e * q < N ∧
    η * (N:ℝ) ≤ ((N - e * q : ℕ) : ℝ) ∧ ((N - e * q : ℕ) : ℝ) ≤ (1 - η) * (N:ℝ) ∧
    (N:ℝ) ^ lam < (q:ℝ) ∧ Pplus e ≤ q

lemma piLam_eq (lam η : ℝ) (N e : ℕ) (he : 1 ≤ e) :
    (piLam lam η N e : ℝ) =
      ∑ n ∈ Finset.range (N + 1), if e ∣ n ∧ Qc lam η N e (n / e) then (1:ℝ) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  unfold piLam
  norm_cast
  apply Finset.card_nbij' (fun q => e * q) (fun n => n / e)
  · intro q hq
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range] at hq ⊢
    have he0 : 0 < e := he
    refine ⟨by omega, dvd_mul_right e q, ?_⟩
    rw [Nat.mul_div_cancel_left q he0]
    exact hq.2
  · intro n hn
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range] at hn ⊢
    refine ⟨?_, hn.2.2⟩
    have := Nat.div_le_self n e
    omega
  · intro q _
    simp only
    exact Nat.mul_div_cancel_left q he
  · intro n hn
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hn
    simp only
    exact Nat.mul_div_cancel' hn.2.1

/-! ## `ρ` and `S(N; e)` -/

lemma rhoFn_ge_one (e : ℕ) : 1 ≤ rhoFn e := by
  unfold rhoFn
  apply Finset.one_le_prod₀
  intro p hp
  have hp2 : (2:ℝ) < (p:ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  rw [le_div_iff₀ (by linarith)]; linarith

lemma rhoFn_mono (e n : ℕ) (hn : n ≠ 0) (hd : e ∣ n) : rhoFn e ≤ rhoFn n := by
  unfold rhoFn
  apply Finset.prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Nat.primeFactors_mono hd hn hp.1, hp.2⟩
  · intro p hp
    have hp2 : (2:ℝ) < (p:ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    apply div_nonneg <;> linarith
  · intro p hp _
    have hp2 : (2:ℝ) < (p:ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    rw [le_div_iff₀ (by linarith)]; linarith

lemma SNe_nonneg (N e : ℕ) : 0 ≤ SNe N e := by
  unfold SNe
  split_ifs
  · exact mul_nonneg (le_trans zero_le_one (le_trans (by
      have := KOP.Sstar_ge_one N; linarith) (le_refl _))) (le_trans zero_le_one (rhoFn_ge_one e))
  · exact le_refl _

/-- `ρ(e) ≤ exp(3 s_e)` -/
lemma rhoFn_le_exp (e : ℕ) : rhoFn e ≤ Real.exp (3 * sN e) := by
  unfold rhoFn sN
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p hp
    have hp2 : (2:ℝ) < (p:ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    apply div_nonneg <;> linarith
  · intro p hp
    have hp3 : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have hne : (p:ℝ) - 2 ≠ 0 := by linarith
    have h1 : ((p:ℝ) - 1) / ((p:ℝ) - 2) = 1 + 1 / ((p:ℝ) - 2) := by
      rw [one_add_div hne]; congr 1; ring
    rw [h1]
    refine le_trans (Real.add_one_le_exp _ |>.trans' (by rw [add_comm])) ?_
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by linarith), mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith

/-- `ρ(e) ≤ log N` for `1 ≤ e ≤ N`, `N` large -/
lemma rho_le_log : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ e : ℕ, 1 ≤ e → e ≤ N →
    rhoFn e ≤ Real.log (N:ℝ) := by
  obtain ⟨C, hC0, hC⟩ := Erdos12Proof.prime_reciprocal_error_bound
  set K : ℝ := Real.exp (3 * (C + 1 / Real.log 2)) with hK
  have hK0 : 0 < K := Real.exp_pos _
  have ho := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (c := 1 / K) (by positivity)
  have hlog := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hlog1 := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hev := (hlog1.eventually (ho.and (eventually_ge_atTop (3:ℝ)))).and
    (hlog.eventually (eventually_ge_atTop (1:ℝ)))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  refine ⟨N0, fun N hN e he1 heN => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hN0 N hN
  simp only [Function.comp, id] at h1 h2 h3
  set L := Real.log (N:ℝ) with hL
  have hL0 : 0 < L := by linarith
  have hsplit := sN_le_split e (by omega) L (by linarith)
  have hle : Real.log (e:ℝ) ≤ L := Real.log_le_log (by exact_mod_cast he1) (by exact_mod_cast heN)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htail : Real.log (e:ℝ) / (L * Real.log 2) ≤ 1 / Real.log 2 := by
    rw [div_le_div_iff₀ (by positivity) hl2]; nlinarith
  have hmer := (abs_le.mp (hC L (by linarith))).2
  have hs : sN e ≤ Real.log (Real.log L) + (C + 1 / Real.log 2) := by linarith
  have hL2pos : 0 < Real.log L := by linarith
  have hexp : Real.exp (3 * sN e) ≤ Real.log L ^ 3 * K := by
    calc Real.exp (3 * sN e) ≤ Real.exp (3 * Real.log (Real.log L) + 3 * (C + 1 / Real.log 2)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.log L ^ 3 * K := by
          rw [Real.exp_add, hK, ← Real.log_rpow hL2pos, Real.exp_log (by positivity)]
          norm_cast
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg hL0.le] at h1
  have : Real.log L ^ 3 * K ≤ L := by
    have := mul_le_mul_of_nonneg_right h1 hK0.le
    rwa [mul_assoc, mul_comm L K, ← mul_assoc, one_div_mul_cancel hK0.ne', one_mul] at this
  exact le_trans (rhoFn_le_exp e) (le_trans hexp this)

lemma Sstar_nonneg' (N : ℕ) : 0 ≤ Sstar N := le_trans zero_le_one (KOP.Sstar_ge_one N)

lemma SNe_le_rho (N e : ℕ) : SNe N e ≤ Sstar N * rhoFn e := by
  unfold SNe
  split_ifs
  · exact le_refl _
  · exact mul_nonneg (Sstar_nonneg' N) (le_trans zero_le_one (rhoFn_ge_one e))

lemma SNe_le (N e n : ℕ) (hn : n ≠ 0) (hd : e ∣ n) (hc : Nat.Coprime e N → Nat.Coprime n N) :
    SNe N e ≤ SNe N n := by
  unfold SNe
  by_cases h : Nat.Coprime e N ∧ Even (N * e)
  · have hev : Even (N * n) := by
      obtain ⟨c, rfl⟩ := hd
      rw [← mul_assoc]; exact h.2.mul_right c
    rw [if_pos h, if_pos ⟨hc h.1, hev⟩]
    exact mul_le_mul_of_nonneg_left (rhoFn_mono e n hn hd) (Sstar_nonneg' N)
  · rw [if_neg h]
    split_ifs
    · exact mul_nonneg (Sstar_nonneg' N) (le_trans zero_le_one (rhoFn_ge_one n))
    · exact le_refl _

lemma AJ_pos {lam0 : ℝ} {N : ℕ} {J : Finset ℕ} {a : ℕ} (ha : a ∈ AJ lam0 N J) : 1 ≤ a := by
  obtain ⟨f, hf, rfl⟩ := (Bridge.mem_AJ _ _ _ _).mp ha
  exact Bridge.pos_prod_marks f hf

/-! ## One term of `M` -/

/-- the summand of `M` (at `n`) for a chain, a multiplier `a` and a cofactor `d` -/
def Tm (lam η : ℝ) (N : ℕ) (cs : ℕ → ℝ) (a n d : ℕ) : ℝ :=
  cs d * SNe N (a * d) * (if a * d ∣ n ∧ Qc lam η N (a * d) (n / (a * d)) then (1:ℝ) else 0)

lemma Tm_spec (lam η : ℝ) (N : ℕ) (cs : ℕ → ℝ) (a n d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (h : Tm lam η N cs a n d ≠ 0) :
    Qc lam η N (n / Pplus n) (Pplus n) ∧ a ∣ n ∧ n / Pplus n = a * d ∧
      cLam lam N cs (n / a) = cs d := by
  unfold Tm at h
  by_cases hc : a * d ∣ n ∧ Qc lam η N (a * d) (n / (a * d))
  · obtain ⟨hdv, hQ⟩ := hc
    set q := n / (a * d) with hq
    have had0 : a * d ≠ 0 := by positivity
    have hn : n = a * d * q := (Nat.mul_div_cancel' hdv).symm
    have hqp : q.Prime := hQ.1
    have hPq : Pplus n = q := by rw [hn]; exact Pplus_mul_prime _ _ had0 hqp hQ.2.2.2.2.2
    have he : n / Pplus n = a * d := by rw [hPq, hn]; exact Nat.mul_div_cancel _ hqp.pos
    refine ⟨by rw [he, hPq]; exact hQ, ⟨d * q, by rw [hn]; ring⟩, he, ?_⟩
    have hna : n / a = d * q := by rw [hn, mul_assoc]; exact Nat.mul_div_cancel_left _ ha
    have hd0 : d ≠ 0 := by omega
    have hPd : Pplus d ≤ q :=
      le_trans (Pplus_le_of_dvd d (a * d) had0 (dvd_mul_left d a)) hQ.2.2.2.2.2
    have hPdq : Pplus (d * q) = q := Pplus_mul_prime d q hd0 hqp hPd
    unfold cLam
    rw [hna, hPdq, if_pos hQ.2.2.2.2.1, Nat.mul_div_cancel _ hqp.pos]
  · rw [if_neg hc, mul_zero] at h
    exact absurd rfl h

lemma sum_Tm_le (lam η : ℝ) (N : ℕ) (cs : ℕ → ℝ) (hcs : ∀ d, 0 ≤ cs d) (a n : ℕ) (ha : 1 ≤ a) :
    ∑ d ∈ Finset.Icc 1 N, Tm lam η N cs a n d ≤
      if Qc lam η N (n / Pplus n) (Pplus n) then
        (if a ∣ n then cLam lam N cs (n / a) else 0) * SNe N (n / Pplus n) else 0 := by
  have hR0 : 0 ≤ (if Qc lam η N (n / Pplus n) (Pplus n) then
        (if a ∣ n then cLam lam N cs (n / a) else 0) * SNe N (n / Pplus n) else 0) := by
    split_ifs
    · exact mul_nonneg (cLam_nonneg _ _ _ hcs _) (SNe_nonneg _ _)
    · simp
    · exact le_refl _
  set d0 := n / Pplus n / a with hd0
  have hsingle : ∑ d ∈ Finset.Icc 1 N, Tm lam η N cs a n d =
      if d0 ∈ Finset.Icc 1 N then Tm lam η N cs a n d0 else 0 := by
    split_ifs with hmem
    · apply Finset.sum_eq_single_of_mem d0 hmem
      intro d hd hne
      by_contra hT
      obtain ⟨-, -, he, -⟩ := Tm_spec lam η N cs a n d ha (Finset.mem_Icc.mp hd).1 hT
      apply hne
      rw [hd0, he]; exact (Nat.mul_div_cancel_left d ha).symm
    · apply Finset.sum_eq_zero
      intro d hd
      by_contra hT
      obtain ⟨-, -, he, -⟩ := Tm_spec lam η N cs a n d ha (Finset.mem_Icc.mp hd).1 hT
      apply hmem
      rw [hd0, he, Nat.mul_div_cancel_left d ha]; exact hd
  rw [hsingle]
  by_cases hmem : d0 ∈ Finset.Icc 1 N
  · rw [if_pos hmem]
    by_cases hT : Tm lam η N cs a n d0 = 0
    · rw [hT]; exact hR0
    · obtain ⟨hQ, han, he, hc⟩ := Tm_spec lam η N cs a n d0 ha (Finset.mem_Icc.mp hmem).1 hT
      rw [if_pos hQ, if_pos han, hc]
      unfold Tm
      rw [← he]
      have : (if n / Pplus n ∣ n ∧ Qc lam η N (n / Pplus n) (n / (n / Pplus n)) then (1:ℝ) else 0)
          ≤ 1 := by split_ifs <;> norm_num
      have h0 : 0 ≤ cs d0 * SNe N (n / Pplus n) := mul_nonneg (hcs _) (SNe_nonneg _ _)
      nlinarith
  · rw [if_neg hmem]; exact hR0

/-! ## `M` as a sum over `n` -/

lemma Mfun_eq (flat : Bool) (lam η Bs : ℝ) (N k j : ℕ) :
    Mfun flat lam η Bs N k j = ∑ n ∈ Finset.range (N + 1), ∑ J ∈ chains k (BOf Bs N),
      ∑ a ∈ AJ (lam0Of Bs N) N J, ∑ d ∈ Finset.Icc 1 N,
        Tm lam η N (cStar flat (lam0Of Bs N) N (BOf Bs N) k (j - 1) J) a n d := by
  unfold Mfun rhs118
  rw [← Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  set cs := cStar flat (lam0Of Bs N) N (BOf Bs N) k (j - 1) J
  calc ∑ a ∈ AJ (lam0Of Bs N) N J, ∑ d ∈ Finset.Icc 1 N,
          cs d * SNe N (a * d) * (piLam lam η N (a * d) : ℝ)
      = ∑ a ∈ AJ (lam0Of Bs N) N J, ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ Finset.range (N + 1),
          Tm lam η N cs a n d := by
        apply Finset.sum_congr rfl; intro a ha
        apply Finset.sum_congr rfl; intro d hd
        have had : 1 ≤ a * d := Nat.one_le_iff_ne_zero.mpr
          (mul_ne_zero (by have := AJ_pos ha; omega) (by have := (Finset.mem_Icc.mp hd).1; omega))
        rw [piLam_eq lam η N (a * d) had, Finset.mul_sum]
        rfl
    _ = ∑ a ∈ AJ (lam0Of Bs N) N J, ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.Icc 1 N,
          Tm lam η N cs a n d := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

lemma Fn_le (flat : Bool) (lam η Bs : ℝ) (N k j n : ℕ) :
    (∑ J ∈ chains k (BOf Bs N), ∑ a ∈ AJ (lam0Of Bs N) N J, ∑ d ∈ Finset.Icc 1 N,
        Tm lam η N (cStar flat (lam0Of Bs N) N (BOf Bs N) k (j - 1) J) a n d) ≤
      if Qc lam η N (n / Pplus n) (Pplus n) then
        SNe N (n / Pplus n) * Wfun flat lam (lam0Of Bs N) N (BOf Bs N) k (j - 1) n else 0 := by
  have hT := fun J a (ha : a ∈ AJ (lam0Of Bs N) N J) =>
    sum_Tm_le lam η N (cStar flat (lam0Of Bs N) N (BOf Bs N) k (j - 1) J)
      (fun d => cStar_nonneg _ _ _ _ _ _ _ d) a n (AJ_pos ha)
  by_cases hQ : Qc lam η N (n / Pplus n) (Pplus n)
  · rw [if_pos hQ]
    unfold Wfun
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro J _
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_le_sum; intro a ha
    refine le_trans (hT J a ha) (le_of_eq ?_)
    rw [if_pos hQ]; split_ifs <;> ring
  · rw [if_neg hQ]
    apply Finset.sum_nonpos; intro J _
    apply Finset.sum_nonpos; intro a ha
    refine le_trans (hT J a ha) (le_of_eq ?_)
    rw [if_neg hQ]

/-! ## The pointwise comparison -/

/-- the integers `n` of the bad kinds -/
def badP (lam lam0 : ℝ) (N n : ℕ) : Prop :=
  n ≠ 0 ∧ ∃ l : ℕ, l.Prime ∧ l ∣ n ∧
    (((N:ℝ) ^ lam < (l:ℝ) ∧ l ∣ N) ∨ (Real.exp lam0 < (l:ℝ) ∧ l ^ 2 ∣ n))

/-- the summand of `Sj` -/
def Gn (flat : Bool) (η : ℝ) (N j n : ℕ) : ℝ :=
  if η * (N:ℝ) ≤ (n:ℝ) ∧ (n:ℝ) ≤ (1 - η) * (N:ℝ) ∧ ArithmeticFunction.cardFactors n = j then
    rSel flat N n else 0

lemma rSel_nonneg (flat : Bool) (N n : ℕ) : 0 ≤ rSel flat N n := by
  unfold rSel
  cases flat
  · simp only [Bool.false_eq_true, if_false]; exact SNe_nonneg _ _
  · simp only [if_true]; exact mul_nonneg (by split_ifs <;> norm_num) (SNe_nonneg _ _)

lemma Gn_nonneg (flat : Bool) (η : ℝ) (N j n : ℕ) : 0 ≤ Gn flat η N j n := by
  unfold Gn; split_ifs
  · exact rSel_nonneg _ _ _
  · exact le_refl _

lemma sum_Gn (flat : Bool) (η : ℝ) (N j : ℕ) :
    ∑ n ∈ Finset.range (N + 1), Gn flat η N j n = Sj flat η N j := by
  unfold Sj Gn
  rw [Finset.sum_filter]

lemma pointwise (flat : Bool) (lam η lam0 L : ℝ) (N j n : ℕ) (Wn : ℝ)
    (hW0 : 0 ≤ Wn) (hW1 : Wn ≤ 1)
    (hWs : n ≠ 0 → Wn ≠ 0 → ArithmeticFunction.cardFactors n = j ∧
      (flat = true → Squarefree n ∨ ∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l:ℝ) ∧ l ^ 2 ∣ n))
    (hlam : Real.exp lam0 < (N:ℝ) ^ lam)
    (hrho : ∀ e : ℕ, 1 ≤ e → e ≤ N → rhoFn e ≤ L) (hL0 : 0 ≤ L) :
    (if Qc lam η N (n / Pplus n) (Pplus n) then SNe N (n / Pplus n) * Wn else 0) ≤
      Gn flat η N j n + (if badP lam lam0 N n then Sstar N * L else 0) := by
  have hG0 := Gn_nonneg flat η N j n
  have hB0 : 0 ≤ (if badP lam lam0 N n then Sstar N * L else 0) := by
    split_ifs
    · exact mul_nonneg (Sstar_nonneg' N) hL0
    · exact le_refl _
  by_cases hQ : Qc lam η N (n / Pplus n) (Pplus n)
  swap
  · rw [if_neg hQ]; linarith
  rw [if_pos hQ]
  obtain ⟨hq, hlt, hI1, hI2, hqlam, -⟩ := hQ
  set q := Pplus n with hqdef
  set e := n / q with hedef
  obtain ⟨hqn, hn0⟩ := Pplus_prime_dvd n hq
  have hn : n = e * q := (Nat.div_mul_cancel hqn).symm
  have he0 : e ≠ 0 := by rintro h; rw [h, zero_mul] at hn; exact hn0 hn
  have heN : e ≤ N := by
    have : e ≤ n := Nat.div_le_self n q
    rw [← hn] at hlt; omega
  have hSle : SNe N e * Wn ≤ SNe N e :=
    mul_le_of_le_one_right (SNe_nonneg _ _) hW1
  by_cases hWz : Wn = 0
  · rw [hWz, mul_zero]; linarith
  obtain ⟨hΩ, hflat⟩ := hWs hn0 hWz
  by_cases hbad : badP lam lam0 N n
  · rw [if_pos hbad]
    have h1 : SNe N e ≤ Sstar N * L :=
      le_trans (SNe_le_rho N e) (mul_le_mul_of_nonneg_left
        (hrho e (Nat.one_le_iff_ne_zero.mpr he0) heN) (Sstar_nonneg' N))
    linarith
  rw [if_neg hbad]
  have hqN : ¬ q ∣ N := fun h => hbad ⟨hn0, q, hq, hqn, Or.inl ⟨hqlam, h⟩⟩
  have hqe : ¬ q ∣ e := by
    intro h
    apply hbad
    refine ⟨hn0, q, hq, hqn, Or.inr ⟨lt_trans hlam hqlam, ?_⟩⟩
    rw [hn, sq]; exact Nat.mul_dvd_mul_right h q
  have hcop : Nat.Coprime e N → Nat.Coprime n N := by
    intro hc
    rw [hn]
    exact Nat.coprime_mul_iff_left.mpr ⟨hc, (Nat.Prime.coprime_iff_not_dvd hq).mpr hqN⟩
  have hSn : SNe N e ≤ SNe N n := SNe_le N e n hn0 ⟨q, hn⟩ hcop
  have heq : (N - e * q : ℕ) = N - n := by rw [← hn]
  have hnN : n < N := by rw [hn]; exact hlt
  have hcast : (((N - n : ℕ) : ℕ) : ℝ) = (N:ℝ) - (n:ℝ) := by
    rw [Nat.cast_sub hnN.le]
  rw [heq, hcast] at hI1 hI2
  have hGn : Gn flat η N j n = rSel flat N n := by
    unfold Gn
    rw [if_pos ⟨by linarith, by linarith, hΩ⟩]
  have hr : SNe N n ≤ rSel flat N n := by
    unfold rSel
    cases flat
    · simp
    · simp only [if_true]
      rcases hflat rfl with hsq | ⟨l, hl, hle, hl2⟩
      · rw [if_pos hsq, one_mul]
      · exfalso
        apply hbad
        exact ⟨hn0, l, hl, dvd_trans (dvd_pow_self l two_ne_zero) hl2, Or.inr ⟨hle, hl2⟩⟩
  linarith

/-! ## Counting the bad integers -/

lemma card_primeFactors_le (N : ℕ) (hN : 1 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N:ℝ) := by
  have h1 : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : ∏ p ∈ N.primeFactors, p ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  have h3 : ((2:ℝ) ^ N.primeFactors.card) ≤ (N:ℝ) := by exact_mod_cast le_trans h1 h2
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at h4
  have hl2 : (1/2:ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hc0 : (0:ℝ) ≤ N.primeFactors.card := Nat.cast_nonneg _
  nlinarith

lemma card_mult_le (N l : ℕ) (hl : 1 ≤ l) :
    ((((Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧ l ∣ n)).card : ℕ) : ℝ) ≤ (N:ℝ) / (l:ℝ) := by
  have hsub : (Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧ l ∣ n) ⊆
      (Finset.Ioc 0 N).filter (fun n => l ∣ n) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hn.2.2⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.Ioc_filter_dvd_card_eq_div] at h1
  calc ((((Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧ l ∣ n)).card : ℕ) : ℝ)
      ≤ ((N / l : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ (N:ℝ) / (l:ℝ) := Nat.cast_div_le

lemma card_bad (lam lam0 : ℝ) (N : ℕ) (hN : 1 ≤ N) (Y : ℕ) (hY1 : 1 ≤ Y)
    (hY : (Y:ℝ) ≤ Real.exp lam0) (hNl : 0 < (N:ℝ) ^ lam) :
    ((((Finset.range (N + 1)).filter (badP lam lam0 N)).card : ℕ) : ℝ) ≤
      2 * Real.log (N:ℝ) * ((N:ℝ) / (N:ℝ) ^ lam) + (N:ℝ) / (Y:ℝ) := by
  set P' := N.primeFactors.filter (fun l : ℕ => (N:ℝ) ^ lam < (l:ℝ)) with hP'
  set A := P'.biUnion (fun l : ℕ => (Finset.range (N + 1)).filter (fun n : ℕ => n ≠ 0 ∧ l ∣ n)) with hA
  set C := (Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧
      ∃ l : ℕ, Nat.Prime l ∧ Y < l ∧ l ^ 2 ∣ n) with hC
  have hsub : (Finset.range (N + 1)).filter (badP lam lam0 N) ⊆ A ∪ C := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnr, hn0, l, hl, hln, hcase⟩ := hn
    rw [Finset.mem_union]
    rcases hcase with ⟨hlN, hlN'⟩ | ⟨hle, hl2⟩
    · left
      rw [hA, Finset.mem_biUnion]
      refine ⟨l, ?_, Finset.mem_filter.mpr ⟨hnr, hn0, hln⟩⟩
      rw [hP', Finset.mem_filter]
      exact ⟨Nat.mem_primeFactors.mpr ⟨hl, hlN', by omega⟩, hlN⟩
    · right
      rw [hC, Finset.mem_filter]
      refine ⟨hnr, hn0, l, hl, ?_, hl2⟩
      have : (Y:ℝ) < (l:ℝ) := lt_of_le_of_lt hY hle
      exact_mod_cast this
  have hcard := Finset.card_le_card hsub
  have hAC := Finset.card_union_le A C
  have hAb : (A.card : ℝ) ≤ 2 * Real.log (N:ℝ) * ((N:ℝ) / (N:ℝ) ^ lam) := by
    have h1 : A.card ≤ ∑ l ∈ P', ((Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧ l ∣ n)).card :=
      Finset.card_biUnion_le
    have h2 : (A.card : ℝ) ≤ ∑ l ∈ P', ((N:ℝ) / (N:ℝ) ^ lam) := by
      have h1' : (A.card : ℝ) ≤ ∑ l ∈ P',
          (((Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧ l ∣ n)).card : ℝ) := by
        exact_mod_cast h1
      refine le_trans h1' ?_
      apply Finset.sum_le_sum
      intro l hl
      rw [hP', Finset.mem_filter] at hl
      have hl1 : 1 ≤ l := (Nat.prime_of_mem_primeFactors hl.1).one_lt.le
      refine le_trans (card_mult_le N l hl1) ?_
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hNl hl.2.le
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3' : P'.card ≤ N.primeFactors.card := Finset.card_filter_le _ _
    have h3 : (P'.card : ℝ) ≤ 2 * Real.log (N:ℝ) :=
      le_trans (by exact_mod_cast h3') (card_primeFactors_le N hN)
    have h4 : 0 ≤ (N:ℝ) / (N:ℝ) ^ lam := div_nonneg (Nat.cast_nonneg _) hNl.le
    nlinarith
  have hCb := bad_count N Y hY1
  calc ((((Finset.range (N + 1)).filter (badP lam lam0 N)).card : ℕ) : ℝ)
      ≤ ((A.card + C.card : ℕ) : ℝ) := by exact_mod_cast le_trans hcard hAC
    _ = (A.card : ℝ) + (C.card : ℝ) := by push_cast; ring
    _ ≤ _ := add_le_add hAb hCb

/-! ## The final inequality -/

lemma final_ineq {S L N P V Nl Y ε c : ℝ} (hS : 0 ≤ S) (hL : 0 < L) (hN : 0 ≤ N) (hV : 0 < V)
    (hPV : P * V = L ^ 3) (hNl : 4 * V / ε ≤ Nl) (hY : V / 2 ≤ Y) (hε : 0 < ε)
    (hLε : 4 / ε ≤ L) (hc : c ≤ 2 * L * (N / Nl) + N / Y) :
    S * L * c ≤ ε * (S * N * P / L) := by
  have hNl0 : 0 < Nl := lt_of_lt_of_le (by positivity) hNl
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hP : P = L ^ 3 / V := by rw [eq_div_iff hV.ne']; exact hPV
  have h1 : N / Nl ≤ N * ε / (4 * V) := by
    rw [div_le_div_iff₀ hNl0 (by positivity)]
    rw [div_le_iff₀ hε] at hNl
    nlinarith
  have h2 : N / Y ≤ 2 * N / V := by
    rw [div_le_div_iff₀ hY0 hV]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)] at hY
    nlinarith
  have hc' : c ≤ N / V * (L * ε / 2 + 2) := by
    have : 2 * L * (N * ε / (4 * V)) + 2 * N / V = N / V * (L * ε / 2 + 2) := by
      field_simp; ring
    nlinarith
  have hkey : L * ε / 2 + 2 ≤ L * ε := by
    rw [div_le_iff₀ hε] at hLε; nlinarith
  rw [hP]
  have hLNV : 0 ≤ N / V := by positivity
  calc S * L * c ≤ S * L * (N / V * (L * ε / 2 + 2)) :=
        mul_le_mul_of_nonneg_left hc' (by positivity)
    _ ≤ S * L * (N / V * (L * ε)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hkey hLNV
    _ = ε * (S * N * (L ^ 3 / V) / L) := by field_simp

lemma ev_rpow_le (A s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → c * Real.log (N:ℝ) ^ A ≤ (N:ℝ) ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop A hs).bound (by positivity : (0:ℝ) < 1 / c)
  have h' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (h.and ((eventually_ge_atTop (1:ℝ))))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp h'
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 N hN
  have hl0 : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl0 A),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) s)] at h1
  have := mul_le_mul_of_nonneg_left h1 hc.le
  rwa [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at this

/-- `H⋆ L ≥ S*(N) N L^(-κ) / L` -/
lemma HL_lower (R : ℝ) (hR : 0 < R) (N r : ℕ) (hL : 0 < Real.log (N:ℝ))
    (hr1 : 1 ≤ r) (hrR : (r:ℝ) ≤ R * Real.log (Real.log (N:ℝ)))
    (hm : Real.log (Real.log (N:ℝ)) / 2 ≤ mN N) :
    Sstar N * (N:ℝ) * Real.log (N:ℝ) ^ (-(R * Real.log (2 * R + 2))) / Real.log (N:ℝ) ≤ HL N r := by
  have hT := KOP.T_lower R hR r hr1 hrR hm
  have hexp : Real.exp (-(R * Real.log (2 * R + 2)) * Real.log (Real.log (N:ℝ))) =
      Real.log (N:ℝ) ^ (-(R * Real.log (2 * R + 2))) := by
    rw [Real.rpow_def_of_pos hL]; ring_nf
  rw [hexp] at hT
  have hfac0 : (0:ℝ) < Nat.factorial r := by exact_mod_cast Nat.factorial_pos r
  have heq : HL N r = Sstar N * (N:ℝ) * (mN N ^ r / (Nat.factorial r : ℝ)) / Real.log (N:ℝ) := by
    unfold HL Hstar
    field_simp
  rw [heq]
  apply div_le_div_of_nonneg_right _ hL.le
  exact mul_le_mul_of_nonneg_left hT (mul_nonneg (Sstar_nonneg' N) (Nat.cast_nonneg _))

end KOP2U

open KOP2U

/-! ## Steps 2--3 -/

theorem blkA2U_proof : BlkA2U := by
  intro R hR k hk η hη hη4 lam hl hl8
  set κ : ℝ := R * Real.log (2 * R + 2) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  refine ⟨max 4 (κ + 3), le_max_left _ _, fun Bs hBs ε hε => ?_⟩
  have hBs4 : 4 ≤ Bs := le_trans (le_max_left _ _) hBs
  have hBsκ : κ + 3 ≤ Bs := le_trans (le_max_right _ _) hBs
  obtain ⟨N1, hN1⟩ := sN_small (1/2) (by norm_num)
  obtain ⟨N2, hN2⟩ := rho_le_log
  obtain ⟨N3, hN3⟩ := KOP.ev_log_ge (max ((1 / lam + 1) ^ 2) (max 1 (4 / ε)))
  obtain ⟨N4, hN4⟩ := ev_rpow_le (κ + 3) lam (4 / ε) hl (by positivity)
  refine ⟨max (max N1 N2) (max N3 (max N4 1)), ?_⟩
  intro N hN flat hdiv j hj1 hj2
  have hN1' : N1 ≤ N := by omega
  have hN2' : N2 ≤ N := by omega
  have hN3' : N3 ≤ N := by omega
  have hN4' : N4 ≤ N := by omega
  have hNone : 1 ≤ N := by omega
  obtain ⟨hL2one, hsN, -⟩ := hN1 N hN1'
  have hLbig := hN3 N hN3'
  have hLl : (1 / lam + 1) ^ 2 ≤ Real.log (N:ℝ) := le_trans (le_max_left _ _) hLbig
  have hL1 : 1 ≤ Real.log (N:ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLbig
  have hLε : 4 / ε ≤ Real.log (N:ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLbig
  have hL0 : 0 < Real.log (N:ℝ) := by linarith
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlam0 : lam0Of Bs N = Bs * Real.log (Real.log (N:ℝ)) := rfl
  have hlam04 : 4 ≤ lam0Of Bs N := by rw [hlam0]; nlinarith
  -- the size of `H⋆ L`
  set r' := j - 1 - varpi N with hr'
  have hr1 : 1 ≤ r' := hj1
  have hr'R : (r' : ℝ) ≤ R * Real.log (Real.log (N:ℝ)) := by
    have := KOP.rp_cast j (varpi N) hj1
    rw [this]; exact hj2
  have hm : Real.log (Real.log (N:ℝ)) / 2 ≤ mN N := by unfold mN; linarith
  have hHL := HL_lower R hR N r' hL0 hr1 hr'R hm
  have hS0 := Sstar_nonneg' N
  set P : ℝ := Real.log (N:ℝ) ^ (-κ) with hP
  have hPpos : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hlow0 : 0 ≤ Sstar N * (N:ℝ) * P / Real.log (N:ℝ) := by positivity
  have hSj0 : 0 ≤ Sj flat η N j := Finset.sum_nonneg (fun n _ => rSel_nonneg _ _ _)
  by_cases hkB : BOf Bs N < k
  · have : Mfun flat lam η Bs N k j = 0 := by
      unfold Mfun; rw [chains_empty hkB, Finset.sum_empty]
    rw [this]
    have : 0 ≤ ε * HL N r' := mul_nonneg hε.le (le_trans hlow0 hHL)
    linarith
  push Not at hkB
  have hM : MarksBelow lam (lam0Of Bs N) N (BOf Bs N) :=
    marks_below lam Bs N (by linarith) hL0 hNpos (small_pow lam _ hl hL1 hLl)
  have hexp : Real.exp (lam0Of Bs N) < (N:ℝ) ^ lam := by
    have h1 := hM 1 le_rfl (by omega)
    refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) h1
    push_cast; linarith
  have hN1r : 1 ≤ (N:ℝ) ^ lam := Real.one_le_rpow (by exact_mod_cast hNone) hl.le
  set W := Wfun flat lam (lam0Of Bs N) N (BOf Bs N) k (j - 1) with hWdef
  have hj : j - 1 + 1 = j := by omega
  -- the chain of inequalities
  have hpt : ∀ n ∈ Finset.range (N + 1),
      (∑ J ∈ chains k (BOf Bs N), ∑ a ∈ AJ (lam0Of Bs N) N J, ∑ d ∈ Finset.Icc 1 N,
        Tm lam η N (cStar flat (lam0Of Bs N) N (BOf Bs N) k (j - 1) J) a n d) ≤
      Gn flat η N j n + (if badP lam (lam0Of Bs N) N n then Sstar N * Real.log (N:ℝ) else 0) := by
    intro n hn
    refine le_trans (Fn_le flat lam η Bs N k j n) ?_
    apply pointwise flat lam η (lam0Of Bs N) (Real.log (N:ℝ)) N j n (W n)
      (Wfun_nonneg _ _ _ _ _ _ _ _)
      (Wfun_le_one flat lam _ N _ k _ n hk (by omega) (by linarith) hN1r hM)
    · intro hn0 hW
      have := Wfun_spec flat lam _ N _ k (j - 1) n hn0 hk (by linarith) hN1r hM hW
      rw [hj] at this
      exact this
    · exact hexp
    · intro e he1 heN; exact hN2 N hN2' e he1 heN
    · exact hL0.le
  have hsum : Mfun flat lam η Bs N k j ≤ Sj flat η N j +
      Sstar N * Real.log (N:ℝ) *
        ((((Finset.range (N + 1)).filter (badP lam (lam0Of Bs N) N)).card : ℕ) : ℝ) := by
    rw [Mfun_eq]
    refine le_trans (Finset.sum_le_sum hpt) (le_of_eq ?_)
    rw [Finset.sum_add_distrib, sum_Gn, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  -- counting
  set Y : ℕ := Nat.floor (Real.exp (lam0Of Bs N)) with hYdef
  have hexp1 : 2 ≤ Real.exp (lam0Of Bs N) := by
    have := Real.add_one_le_exp (lam0Of Bs N); linarith
  have hY1 : 1 ≤ Y := Nat.le_floor (by push_cast; linarith)
  have hYle : (Y:ℝ) ≤ Real.exp (lam0Of Bs N) := Nat.floor_le (Real.exp_pos _).le
  have hYge : Real.exp (lam0Of Bs N) / 2 ≤ (Y:ℝ) := by
    have := Nat.sub_one_lt_floor (Real.exp (lam0Of Bs N)); linarith
  have hcnt := card_bad lam (lam0Of Bs N) N hNone Y hY1 hYle (by linarith)
  set V : ℝ := Real.log (N:ℝ) ^ (κ + 3) with hV
  have hV0 : 0 < V := Real.rpow_pos_of_pos hL0 _
  have hPV : P * V = Real.log (N:ℝ) ^ 3 := by
    rw [hP, hV, ← Real.rpow_add hL0, show -κ + (κ + 3) = ((3:ℕ):ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hexpV : V ≤ Real.exp (lam0Of Bs N) := by
    have h1 : Real.exp (lam0Of Bs N) = Real.log (N:ℝ) ^ Bs := by
      rw [Real.rpow_def_of_pos hL0, hlam0]; ring_nf
    rw [h1, hV]
    exact Real.rpow_le_rpow_of_exponent_le hL1 hBsκ
  have hNl : 4 * V / ε ≤ (N:ℝ) ^ lam := by
    have := hN4 N hN4'
    rw [hV]; rw [show 4 * Real.log (N:ℝ) ^ (κ + 3) / ε = 4 / ε * Real.log (N:ℝ) ^ (κ + 3) by ring]
    exact this
  have hfin := final_ineq hS0 hL0 hNpos.le hV0 hPV hNl (by linarith) hε hLε hcnt
  have h3 : ε * (Sstar N * (N:ℝ) * P / Real.log (N:ℝ)) ≤ ε * HL N r' :=
    mul_le_mul_of_nonneg_left hHL hε.le
  linarith

end

end KcSatheTarget
