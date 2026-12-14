import Mathlib

/-!
Proof of L-twin-primes-vaughan-rectangular-twist-uniform (trivial bound, constant C = 6).

Each term has modulus at most `log (2N) * sum_q |K q (a q) (m r)|`: the Moebius value is at most 1,
`beta V r <= log r <= log (2N)`, and the complex power has modulus `(m r)^(-1/log N) <= 1`.
For one modulus `q`, the pairs `(m, r)` with `m r` in the class of the unit `a q` number at most
`M (R/q + 2)` (and symmetrically `R (M/q + 2)`), since for each `m` the admissible `r` form one
residue class; the pairs with `m r` coprime to `q`, weighted by `1/phi(q)`, contribute at most
`(M/q + 1) R` (and symmetrically), because an interval of length `k q` holds `k phi(q)` residues
coprime to `q`. Summing over the `Q` moduli in `(Q, 2Q]` gives `2 M R + 3 Q min(M, R)`.
-/

namespace Conjectures.TwinPrimes.RectTwistAux


theorem card_class_le (q R r0 : ℕ) (hq : 0 < q) :
    ((Finset.Ioc R (2 * R)).filter (fun r => r % q = r0)).card ≤ R / q + 2 := by
  set S := (Finset.Ioc R (2 * R)).filter (fun r => r % q = r0) with hS
  have hmap : Set.MapsTo (fun r => r / q) (S : Set ℕ) (Finset.Icc (R / q) (2 * R / q) : Set ℕ) := by
    intro r hr
    obtain ⟨hr1, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hr1
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.div_le_div_right h1.le, Nat.div_le_div_right h2⟩)
  have hinj : Set.InjOn (fun r => r / q) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    have hxy' : x / q = y / q := hxy
    have e1 := Nat.div_add_mod x q
    have e2 := Nat.div_add_mod y q
    rw [hxy', hx'] at e1
    rw [hy'] at e2
    exact e1.symm.trans e2
  have hcard := Finset.card_le_card_of_injOn (fun r => r / q) hmap hinj
  rw [Nat.card_Icc] at hcard
  have hlt : 2 * R / q < 2 * (R / q) + 2 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    have := Nat.lt_mul_div_succ R hq
    nlinarith
  omega

theorem pair_res_le (q M R a : ℕ) (hq : 0 < q) (ha : a.Coprime q) :
    ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc R (2 * R),
      (if (m * r) % q = a % q then (1 : ℝ) else 0) ≤ (M : ℝ) * ((R : ℝ) / q + 2) := by
  have hinner : ∀ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc R (2 * R),
      (if (m * r) % q = a % q then (1 : ℝ) else 0) ≤ (R : ℝ) / q + 2 := by
    intro m _
    rw [Finset.sum_boole]
    have hc : ((Finset.Ioc R (2 * R)).filter (fun r => (m * r) % q = a % q)).card ≤ R / q + 2 := by
      by_cases hne : ((Finset.Ioc R (2 * R)).filter (fun r => (m * r) % q = a % q)).Nonempty
      · obtain ⟨r1, hr1⟩ := hne
        have hr1' : (m * r1) % q = a % q := (Finset.mem_filter.mp hr1).2
        have hcop : Nat.Coprime (m * r1) q := by
          unfold Nat.Coprime
          rw [Nat.gcd_comm, Nat.gcd_rec, hr1', ← Nat.gcd_rec, Nat.gcd_comm]
          exact ha
        have hm : Nat.Coprime m q := (Nat.coprime_mul_iff_left.mp hcop).1
        have hsub : (Finset.Ioc R (2 * R)).filter (fun r => (m * r) % q = a % q) ⊆
            (Finset.Ioc R (2 * R)).filter (fun r => r % q = r1 % q) := by
          intro r hr
          obtain ⟨hrI, hr'⟩ := Finset.mem_filter.mp hr
          refine Finset.mem_filter.mpr ⟨hrI, ?_⟩
          have h1 : m * r ≡ m * r1 [MOD q] := hr'.trans hr1'.symm
          exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hm) h1
        exact (Finset.card_le_card hsub).trans (card_class_le q R (r1 % q) hq)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp
    have h1 : ((R / q : ℕ) : ℝ) ≤ (R : ℝ) / q := Nat.cast_div_le
    have h2 : (((Finset.Ioc R (2 * R)).filter (fun r => (m * r) % q = a % q)).card : ℝ) ≤
        ((R / q + 2 : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at h2
    linarith
  calc _ ≤ ∑ m ∈ Finset.Ioc M (2 * M), ((R : ℝ) / q + 2) := Finset.sum_le_sum hinner
    _ = (M : ℝ) * ((R : ℝ) / q + 2) := by
      rw [Finset.sum_const, Nat.card_Ioc, show 2 * M - M = M by omega, nsmul_eq_mul]

theorem count_cop_Ico (q : ℕ) : ∀ k n : ℕ,
    ((Finset.Ico n (n + k * q)).filter (fun x => q.Coprime x)).card = k * q.totient := by
  intro k
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    have hu : Finset.Ico n (n + (k + 1) * q) =
        Finset.Ico n (n + k * q) ∪ Finset.Ico (n + k * q) (n + k * q + q) := by
      rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
      congr 1
      ring
    rw [hu, Finset.filter_union, Finset.card_union_of_disjoint, ih n,
      Nat.filter_coprime_Ico_eq_totient]
    · ring
    · exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

theorem card_cop_le (q M : ℕ) (hq : 0 < q) :
    ((Finset.Ioc M (2 * M)).filter (fun m => m.Coprime q)).card ≤ (M / q + 1) * q.totient := by
  rw [← count_cop_Ico q (M / q + 1) (M + 1)]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxI, hxc⟩ := Finset.mem_filter.mp hx
  obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hxI
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, ?_⟩, hxc.symm⟩
  have := Nat.lt_mul_div_succ M hq
  nlinarith

theorem pair_cop_le (q M R : ℕ) (hq : 0 < q) :
    ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc R (2 * R),
      (if (m * r).Coprime q then (1 : ℝ) / (q.totient : ℝ) else 0) ≤ ((M : ℝ) / q + 1) * R := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφ' : (q.totient : ℝ) ≠ 0 := hφ.ne'
  have hinner : ∀ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc R (2 * R),
      (if (m * r).Coprime q then (1 : ℝ) / (q.totient : ℝ) else 0) ≤
      if m.Coprime q then (R : ℝ) / q.totient else 0 := by
    intro m _
    split_ifs with hm
    · calc _ ≤ ∑ r ∈ Finset.Ioc R (2 * R), (1 : ℝ) / (q.totient : ℝ) := by
            apply Finset.sum_le_sum
            intro r _
            split_ifs
            · exact le_refl _
            · positivity
        _ = (R : ℝ) / q.totient := by
            rw [Finset.sum_const, Nat.card_Ioc, show 2 * R - R = R by omega, nsmul_eq_mul]
            ring
    · apply le_of_eq
      apply Finset.sum_eq_zero
      intro r _
      rw [if_neg]
      intro h
      exact hm (Nat.coprime_mul_iff_left.mp h).1
  calc _ ≤ ∑ m ∈ Finset.Ioc M (2 * M), (if m.Coprime q then (R : ℝ) / q.totient else 0) :=
        Finset.sum_le_sum hinner
    _ = (((Finset.Ioc M (2 * M)).filter (fun m => m.Coprime q)).card : ℝ) *
          ((R : ℝ) / q.totient) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((M / q + 1) * q.totient : ℕ) : ℝ) * ((R : ℝ) / q.totient) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_cop_le q M hq
    _ = (((M / q : ℕ) : ℝ) + 1) * R := by
        push_cast
        field_simp
    _ ≤ ((M : ℝ) / q + 1) * R := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / q := Nat.cast_div_le
        linarith

end Conjectures.TwinPrimes.RectTwistAux

open Conjectures.TwinPrimes.RectTwistAux in
theorem Conjectures.TwinPrimes.VaughanRectangularTwistUniform : (by
  classical
  exact
    let K := fun (q a n : ℕ) => (if n % q = a % q then (1 : ℝ) else 0) -
      (if n.Coprime q then (1 : ℝ)/(q.totient : ℝ) else 0)
    let β := fun V r : ℕ => ∑ d ∈ r.divisors.filter (fun d => V<d), ArithmeticFunction.vonMangoldt d
    ∃ C : ℝ, 0<C ∧ ∀ N M R Q U V : ℕ, 4≤N → 0<M → 0<R → 0<Q → M*R<N →
      ∀ (a : ℕ → ℕ) (c : ℕ → ℝ), (∀ q ∈ Finset.Ioc Q (2*Q), (a q).Coprime q ∧ |c q| ≤ 1) → ∀ t : ℝ,
      let F := ∑ m ∈ (Finset.Ioc M (2*M)).filter (fun m => U < m),
        ∑ r ∈ (Finset.Ioc R (2*R)).filter (fun r => V < r),
          (((ArithmeticFunction.moebius m : ℝ)*β V r : ℝ) : ℂ) *
          (((m*r : ℕ) : ℂ)^(-((1/Real.log (N : ℝ) : ℝ) : ℂ)-Complex.I*(t : ℂ))) *
          ((∑ q ∈ Finset.Ioc Q (2*Q), c q*K q (a q) (m*r) : ℝ) : ℂ)
      ‖F‖ ≤ C*Real.log (N : ℝ)*((M : ℝ)*(R : ℝ)+(Q : ℝ)*(min M R : ℝ))) := by
  classical
  intro K β
  refine ⟨6, by norm_num, ?_⟩
  intro N M R Q U V hN hM hR hQ hMR a c hac t F
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  set L := Real.log (2 * (N : ℝ)) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hL2 : L ≤ 2 * Real.log N := by
    rw [hL, Real.log_mul (by norm_num) (by positivity)]
    have : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
    linarith
  have hRN : R ≤ N := by
    have : 1 * R ≤ M * R := Nat.mul_le_mul_right R hM
    omega
  -- bound for a single term
  have hterm : ∀ m ∈ Finset.Ioc M (2 * M), ∀ r ∈ Finset.Ioc R (2 * R),
      ‖(((ArithmeticFunction.moebius m : ℝ) * β V r : ℝ) : ℂ) *
          (((m * r : ℕ) : ℂ) ^ (-((1 / Real.log (N : ℝ) : ℝ) : ℂ) - Complex.I * (t : ℂ))) *
          ((∑ q ∈ Finset.Ioc Q (2 * Q), c q * K q (a q) (m * r) : ℝ) : ℂ)‖ ≤
        L * ∑ q ∈ Finset.Ioc Q (2 * Q), |K q (a q) (m * r)| := by
    intro m hm r hr
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have h1 : |(ArithmeticFunction.moebius m : ℝ) * β V r| ≤ L := by
      rw [abs_mul]
      have hmu : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
        have := ArithmeticFunction.abs_moebius_le_one (n := m)
        exact_mod_cast this
      have hβ0 : 0 ≤ β V r := Finset.sum_nonneg (fun d _ => ArithmeticFunction.vonMangoldt_nonneg)
      have hβ : β V r ≤ Real.log r := by
        calc β V r ≤ ∑ d ∈ r.divisors, ArithmeticFunction.vonMangoldt d :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          _ = Real.log r := ArithmeticFunction.vonMangoldt_sum
      have hrN : (r : ℝ) ≤ 2 * N := by
        have : r ≤ 2 * R := (Finset.mem_Ioc.mp hr).2
        exact_mod_cast (by omega : r ≤ 2 * N)
      have hlogr : Real.log r ≤ L := Real.log_le_log (by exact_mod_cast hr1) hrN
      rw [abs_of_nonneg hβ0]
      calc |(ArithmeticFunction.moebius m : ℝ)| * β V r ≤ 1 * L :=
            mul_le_mul hmu (hβ.trans hlogr) hβ0 zero_le_one
        _ = L := one_mul L
    have h2 : ‖((m * r : ℕ) : ℂ) ^ (-((1 / Real.log (N : ℝ) : ℝ) : ℂ) - Complex.I * (t : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos (by positivity)]
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
      · simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub]
        have : 0 ≤ 1 / Real.log N := by positivity
        linarith
    have h3 : |∑ q ∈ Finset.Ioc Q (2 * Q), c q * K q (a q) (m * r)| ≤
        ∑ q ∈ Finset.Ioc Q (2 * Q), |K q (a q) (m * r)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
      rw [abs_mul]
      calc |c q| * |K q (a q) (m * r)| ≤ 1 * |K q (a q) (m * r)| :=
            mul_le_mul_of_nonneg_right (hac q hq).2 (abs_nonneg _)
        _ = _ := one_mul _
    calc |(ArithmeticFunction.moebius m : ℝ) * β V r| *
          ‖((m * r : ℕ) : ℂ) ^ (-((1 / Real.log (N : ℝ) : ℝ) : ℂ) - Complex.I * (t : ℂ))‖ *
          |∑ q ∈ Finset.Ioc Q (2 * Q), c q * K q (a q) (m * r)|
        ≤ L * 1 * ∑ q ∈ Finset.Ioc Q (2 * Q), |K q (a q) (m * r)| :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hL0) h3 (abs_nonneg _)
            (mul_nonneg hL0 zero_le_one)
      _ = L * ∑ q ∈ Finset.Ioc Q (2 * Q), |K q (a q) (m * r)| := by ring
  have hG0 : ∀ m r, 0 ≤ L * ∑ q ∈ Finset.Ioc Q (2 * Q), |K q (a q) (m * r)| :=
    fun m r => mul_nonneg hL0 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hF : ‖F‖ ≤ ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc R (2 * R),
      L * ∑ q ∈ Finset.Ioc Q (2 * Q), |K q (a q) (m * r)| := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun m hm => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun r hr => hterm m (Finset.mem_filter.mp hm).1 r
        (Finset.mem_filter.mp hr).1)).trans ?_
    refine (Finset.sum_le_sum fun m _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun r _ _ => hG0 m r)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun m _ _ => Finset.sum_nonneg fun r _ => hG0 m r)
  have hswap : ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc R (2 * R),
      L * ∑ q ∈ Finset.Ioc Q (2 * Q), |K q (a q) (m * r)| =
      L * ∑ q ∈ Finset.Ioc Q (2 * Q), ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc R (2 * R),
        |K q (a q) (m * r)| := by
    have e1 : ∀ m, ∑ r ∈ Finset.Ioc R (2 * R), L * ∑ q ∈ Finset.Ioc Q (2 * Q), |K q (a q) (m * r)| =
        L * ∑ q ∈ Finset.Ioc Q (2 * Q), ∑ r ∈ Finset.Ioc R (2 * R), |K q (a q) (m * r)| := by
      intro m
      rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [e1]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hqb : ∀ q ∈ Finset.Ioc Q (2 * Q),
      ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc R (2 * R), |K q (a q) (m * r)| ≤
        2 * ((M : ℝ) * R / Q) + 3 * (min M R : ℝ) := by
    intro q hq
    have hQq : Q < q := (Finset.mem_Ioc.mp hq).1
    have hqpos : 0 < q := by omega
    have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
    have hQqR : (Q : ℝ) ≤ q := by exact_mod_cast hQq.le
    have hK : ∀ n, |K q (a q) n| ≤ (if n % q = a q % q then (1 : ℝ) else 0) +
        (if n.Coprime q then (1 : ℝ) / (q.totient : ℝ) else 0) := by
      intro n
      refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_of_nonneg (by split_ifs <;> norm_num), abs_of_nonneg (by split_ifs <;> positivity)]
    have hsplit : ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc R (2 * R), |K q (a q) (m * r)| ≤
        ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc R (2 * R),
          (if (m * r) % q = a q % q then (1 : ℝ) else 0) +
        ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc R (2 * R),
          (if (m * r).Coprime q then (1 : ℝ) / (q.totient : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun r _ => hK _
    have A1 := pair_res_le q M R (a q) hqpos (hac q hq).1
    have A2 : ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc R (2 * R),
        (if (m * r) % q = a q % q then (1 : ℝ) else 0) ≤ (R : ℝ) * ((M : ℝ) / q + 2) := by
      rw [Finset.sum_comm]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => ?_)
        (pair_res_le q R M (a q) hqpos (hac q hq).1)
      rw [Nat.mul_comm]
    have B1 := pair_cop_le q M R hqpos
    have B2 : ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc R (2 * R),
        (if (m * r).Coprime q then (1 : ℝ) / (q.totient : ℝ) else 0) ≤ ((R : ℝ) / q + 1) * M := by
      rw [Finset.sum_comm]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => ?_)
        (pair_cop_le q R M hqpos)
      rw [Nat.mul_comm]
    have hMRq : (M : ℝ) * R / q ≤ (M : ℝ) * R / Q :=
      div_le_div_of_nonneg_left (by positivity) hQ0 hQqR
    have eA : (M : ℝ) * ((R : ℝ) / q + 2) = (M : ℝ) * R / q + 2 * M := by ring
    have eA2 : (R : ℝ) * ((M : ℝ) / q + 2) = (M : ℝ) * R / q + 2 * R := by ring
    have eB : ((M : ℝ) / q + 1) * R = (M : ℝ) * R / q + R := by ring
    have eB2 : ((R : ℝ) / q + 1) * M = (M : ℝ) * R / q + M := by ring
    rcases le_total M R with h | h
    · rw [min_eq_left (by exact_mod_cast h : (M : ℝ) ≤ R)]
      linarith
    · rw [min_eq_right (by exact_mod_cast h : (R : ℝ) ≤ M)]
      linarith
  have hsumq : ∑ q ∈ Finset.Ioc Q (2 * Q), ∑ m ∈ Finset.Ioc M (2 * M),
      ∑ r ∈ Finset.Ioc R (2 * R), |K q (a q) (m * r)| ≤
        (Q : ℝ) * (2 * ((M : ℝ) * R / Q) + 3 * (min M R : ℝ)) := by
    refine (Finset.sum_le_sum hqb).trans (le_of_eq ?_)
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    congr 1
    push_cast
    rw [show 2 * Q - Q = Q by omega]
  have hfin : (Q : ℝ) * (2 * ((M : ℝ) * R / Q) + 3 * (min M R : ℝ)) =
      2 * ((M : ℝ) * R) + 3 * ((Q : ℝ) * (min M R : ℝ)) := by
    field_simp
  have hpos : 0 ≤ (M : ℝ) * R + (Q : ℝ) * (min M R : ℝ) := by positivity
  calc ‖F‖ ≤ L * ∑ q ∈ Finset.Ioc Q (2 * Q), ∑ m ∈ Finset.Ioc M (2 * M),
        ∑ r ∈ Finset.Ioc R (2 * R), |K q (a q) (m * r)| := hswap ▸ hF
    _ ≤ L * (2 * ((M : ℝ) * R) + 3 * ((Q : ℝ) * (min M R : ℝ))) := by
        rw [← hfin]
        exact mul_le_mul_of_nonneg_left hsumq hL0
    _ ≤ (2 * Real.log N) * (3 * ((M : ℝ) * R + (Q : ℝ) * (min M R : ℝ))) := by
        apply mul_le_mul hL2 _ (by positivity) (by positivity)
        have : (0 : ℝ) ≤ (M : ℝ) * R := by positivity
        linarith
    _ = 6 * Real.log N * ((M : ℝ) * R + (Q : ℝ) * (min M R : ℝ)) := by ring
