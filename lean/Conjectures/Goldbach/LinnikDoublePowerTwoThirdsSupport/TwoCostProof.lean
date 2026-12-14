import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPeriod
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.FullRange
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostMoment

/- TwoCostPlain -/
section

/-! Unweighted uniform wheel comparison.
For an even squarefree wheel modulus `H = 2 * Q` with `Q` odd squarefree,
CRT splits off the 2-adic coordinate, cancelling the factor `1/2` in `pair`.
Averaging over a full multiplicative period of 2 modulo `Q` identifies the
mean of `pair H (fun _ => 1)` with the unit-averaged `GBLin.Alias.aliasD Q h 1`,
which is bounded by `1.27915` via `GBLin.Alias.baseWeight_mean`,
`GBLin.Alias.aliasD_mean_eq`, and `GBLin.Alias.k11` from
`Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.{AliasReduction, AliasRemainder, FullRange}`
(legacy #2753 sources `AliasKernelDefs`, `AliasInterpBaseDefs`, `AliasDMeanCore`,
and `AliasK11First`). -/

namespace Lin2.Wheel
open Finset Filter LinnikK3Outside.SteppedVariance
open scoped BigOperators
noncomputable section

private lemma model_two_mul_eq {Q : ℕ} [NeZero Q] [NeZero (2 * Q)]
    (ho : Odd Q) (x : ZMod (2 * Q)) :
    let e := ZMod.chineseRemainder (Nat.coprime_two_left.mpr ho)
    model (2 * Q) x.val =
      if IsUnit (e x).1 then 2 * GBLin.Alias.baseWeight Q (e x).2 else 0 := by
  intro e
  have hc2 : Nat.Coprime 2 Q := Nat.coprime_two_left.mpr ho
  have htot : (2 * Q).totient = Q.totient := by
    rw [Nat.totient_mul hc2, Nat.totient_two, one_mul]
  have hcop : Nat.Coprime x.val (2 * Q) ↔ IsUnit (e x).1 ∧ IsUnit (e x).2 := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val, ← Prod.isUnit_iff]
    exact ⟨fun hu => hu.map e.toRingHom, fun hu => by simpa using hu.map e.symm.toRingHom⟩
  unfold model GBLin.Alias.baseWeight
  simp only [hcop, htot, Nat.cast_mul, Nat.cast_ofNat]
  by_cases h1 : IsUnit (e x).1
  · by_cases h2 : IsUnit (e x).2
    · simp only [h1, h2, and_self, ↓reduceIte]
      ring
    · simp only [h1, h2, and_false, ↓reduceIte, mul_zero]
  · simp only [h1, false_and, ↓reduceIte]

private lemma pair_one_eq_expect {Q : ℕ} [NeZero Q] [NeZero (2 * Q)]
    (ho : Odd Q) (i j : ℕ) :
    pair (2 * Q) (fun _ => 1) i j =
      𝔼 r : ZMod Q, GBLin.Alias.baseWeight Q r *
        GBLin.Alias.baseWeight Q (r + (2 : ZMod Q) ^ (i + 1) - (2 : ZMod Q) ^ (j + 1)) := by
  let e : ZMod (2 * Q) ≃+* ZMod 2 × ZMod Q :=
    ZMod.chineseRemainder (Nat.coprime_two_left.mpr ho)
  have hj_map (k : ℕ) (x : ZMod (2 * Q)) :
      e (x - (jump k : ZMod (2 * Q))) = ((e x).1, (e x).2 - (2 : ZMod Q) ^ (k + 1)) := by
    have h20 : ((jump k : ℕ) : ZMod 2) = 0 := by
      unfold jump
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_pow (Nat.succ_ne_zero k)]
    have hq : ((jump k : ℕ) : ZMod Q) = (2 : ZMod Q) ^ (k + 1) := by
      unfold jump
      push_cast
      rfl
    ext
    · simp only [map_sub, map_natCast, Prod.fst_sub, Prod.fst_natCast, h20, sub_zero]
    · simp only [map_sub, map_natCast, Prod.snd_sub, Prod.snd_natCast, hq]
  have hsum :
      (∑ x : ZMod (2 * Q),
          model (2 * Q) (x - jump i).val * model (2 * Q) (x - jump j).val) =
        4 * ∑ y : ZMod Q,
          GBLin.Alias.baseWeight Q (y - (2 : ZMod Q) ^ (i + 1)) *
            GBLin.Alias.baseWeight Q (y - (2 : ZMod Q) ^ (j + 1)) := by
    have h1 :
        (∑ x : ZMod (2 * Q),
            model (2 * Q) (x - jump i).val * model (2 * Q) (x - jump j).val) =
          ∑ p : ZMod 2 × ZMod Q,
            (if IsUnit p.1 then 2 * GBLin.Alias.baseWeight Q (p.2 - (2 : ZMod Q) ^ (i + 1)) else 0) *
            (if IsUnit p.1 then 2 * GBLin.Alias.baseWeight Q (p.2 - (2 : ZMod Q) ^ (j + 1)) else 0) := by
      refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
      rw [model_two_mul_eq ho, model_two_mul_eq ho, hj_map i x, hj_map j x]
      rfl
    rw [h1, Fintype.sum_prod_type]
    have h0 : ¬ IsUnit (0 : ZMod 2) := not_isUnit_zero
    have h1u : IsUnit (1 : ZMod 2) := isUnit_one
    rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide,
      sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp only [h0, h1u, ↓reduceIte, mul_zero, sum_const_zero, zero_add]
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    ring
  have hshift :
      (∑ y : ZMod Q,
          GBLin.Alias.baseWeight Q (y - (2 : ZMod Q) ^ (i + 1)) *
            GBLin.Alias.baseWeight Q (y - (2 : ZMod Q) ^ (j + 1))) =
        ∑ r : ZMod Q,
          GBLin.Alias.baseWeight Q r *
            GBLin.Alias.baseWeight Q (r + (2 : ZMod Q) ^ (i + 1) - (2 : ZMod Q) ^ (j + 1)) := by
    refine (Fintype.sum_equiv (Equiv.addRight ((2 : ZMod Q) ^ (i + 1))) _ _ fun r => ?_).symm
    change _ =
      GBLin.Alias.baseWeight Q (r + (2 : ZMod Q) ^ (i + 1) - (2 : ZMod Q) ^ (i + 1)) *
        GBLin.Alias.baseWeight Q (r + (2 : ZMod Q) ^ (i + 1) - (2 : ZMod Q) ^ (j + 1))
    rw [add_sub_cancel_right]
  unfold pair
  simp only [one_pow, one_mul]
  rw [hsum, hshift, Fintype.expect_eq_sum_div_card, ZMod.card]
  push_cast
  have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  field_simp [hQ0]
  ring

private lemma pow_two_mod_eq {Q h : ℕ} (h2 : 2 ^ h ≡ 1 [MOD Q]) (n : ℕ) :
    (2 : ZMod Q) ^ n = (2 : ZMod Q) ^ (n % h) := by
  have hpow : (2 : ZMod Q) ^ h = 1 := by
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h2
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hcast
  conv_lhs => rw [← Nat.div_add_mod n h]
  rw [pow_add, pow_mul, hpow, one_pow, one_mul]

private lemma pair_one_periodic {Q h : ℕ} [NeZero Q] [NeZero (2 * Q)]
    (ho : Odd Q) (h2 : 2 ^ h ≡ 1 [MOD Q]) (i j : ℕ) :
    pair (2 * Q) (fun _ => 1) i j = pair (2 * Q) (fun _ => 1) (i % h) (j % h) := by
  rw [pair_one_eq_expect ho i j, pair_one_eq_expect ho (i % h) (j % h)]
  refine expect_congr rfl fun r _ => ?_
  have hi : (2 : ZMod Q) ^ (i + 1) = (2 : ZMod Q) ^ (i % h + 1) := by
    rw [pow_succ, pow_succ, pow_two_mod_eq h2 i]
  have hj : (2 : ZMod Q) ^ (j + 1) = (2 : ZMod Q) ^ (j % h + 1) := by
    rw [pow_succ, pow_succ, pow_two_mod_eq h2 j]
  rw [hi, hj]

private lemma pair_one_nonneg {H : ℕ} [NeZero H] (i j : ℕ) :
    0 ≤ pair H (fun _ => 1) i j := by
  have hmodel (n : ℕ) : 0 ≤ model H n := by
    unfold model
    split <;> positivity
  unfold pair
  refine mul_nonneg (by norm_num) (mul_nonneg (by positivity) ?_)
  exact sum_nonneg fun x _ => mul_nonneg (mul_nonneg (by norm_num) (hmodel _)) (hmodel _)

private lemma period_mean_eq_aliasD {Q h : ℕ} [NeZero Q] [NeZero (2 * Q)] [NeZero h]
    (ho : Odd Q) (h2 : 2 ^ h ≡ 1 [MOD Q]) :
    (𝔼 u : Fin h, 𝔼 v : Fin h, pair (2 * Q) (fun _ => 1) u.val v.val) =
      (∑ r ∈ GoldbachLiLiuCanonicalPrefix.openNumerators Q, GBLin.Alias.aliasD Q h 1 r) /
        (Q.totient : ℝ) := by
  have hshift_fin (f : Fin h → ℝ) :
      (𝔼 u : Fin h, f (u + 1)) = 𝔼 u : Fin h, f u := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight (1 : Fin h)) _ _ fun _ => rfl
  have hpow_succ (u : Fin h) :
      (2 : ZMod Q) ^ (u.val + 1) = (2 : ZMod Q) ^ (u + 1 : Fin h).val := by
    rw [pow_two_mod_eq h2 (u.val + 1), Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have halias (r : ZMod Q) :
      (𝔼 u : Fin h, 𝔼 v : Fin h,
          GBLin.Alias.baseWeight Q (r + (2 : ZMod Q) ^ u.val - (2 : ZMod Q) ^ v.val)) =
        GBLin.Alias.aliasD Q h 1 r.val := by
    unfold GBLin.Alias.aliasD GBLin.Alias.walk
    rw [ZMod.natCast_zmod_val]
    have hcard : Fintype.card (Fin 1 → Fin h) = Fintype.card (Fin h) :=
      Fintype.card_congr (Equiv.funUnique (Fin 1) (Fin h))
    have heq_fun (f : Fin h → ℝ) :
        (𝔼 u : Fin h, f u) = 𝔼 u : Fin 1 → Fin h, f (u 0) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hcard]
      congr 1
      exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin h)) _ _ fun _ => rfl).symm
    rw [heq_fun]
    refine expect_congr rfl fun u _ => ?_
    rw [heq_fun]
    refine expect_congr rfl fun v _ => ?_
    simp only [Fin.sum_univ_one]
  calc
    (𝔼 u : Fin h, 𝔼 v : Fin h, pair (2 * Q) (fun _ => 1) u.val v.val)
        = 𝔼 u : Fin h, 𝔼 v : Fin h, 𝔼 r : ZMod Q,
            GBLin.Alias.baseWeight Q r *
              GBLin.Alias.baseWeight Q
                (r + (2 : ZMod Q) ^ (u + 1 : Fin h).val - (2 : ZMod Q) ^ (v + 1 : Fin h).val) := by
          simp_rw [pair_one_eq_expect ho, hpow_succ]
    _ = 𝔼 u : Fin h, 𝔼 v : Fin h, 𝔼 r : ZMod Q,
          GBLin.Alias.baseWeight Q r *
            GBLin.Alias.baseWeight Q (r + (2 : ZMod Q) ^ u.val - (2 : ZMod Q) ^ v.val) := by
          rw [hshift_fin (fun u => 𝔼 v : Fin h, 𝔼 r : ZMod Q,
            GBLin.Alias.baseWeight Q r *
              GBLin.Alias.baseWeight Q
                (r + (2 : ZMod Q) ^ u.val - (2 : ZMod Q) ^ (v + 1 : Fin h).val))]
          refine expect_congr rfl fun u _ => ?_
          exact hshift_fin (fun v => 𝔼 r : ZMod Q,
            GBLin.Alias.baseWeight Q r *
              GBLin.Alias.baseWeight Q (r + (2 : ZMod Q) ^ u.val - (2 : ZMod Q) ^ v.val))
    _ = 𝔼 r : ZMod Q, GBLin.Alias.baseWeight Q r *
          (𝔼 u : Fin h, 𝔼 v : Fin h,
            GBLin.Alias.baseWeight Q (r + (2 : ZMod Q) ^ u.val - (2 : ZMod Q) ^ v.val)) := by
          have hswap (u : Fin h) :
              (𝔼 v : Fin h, 𝔼 r : ZMod Q,
                  GBLin.Alias.baseWeight Q r *
                    GBLin.Alias.baseWeight Q
                      (r + (2 : ZMod Q) ^ u.val - (2 : ZMod Q) ^ v.val)) =
                𝔼 r : ZMod Q, 𝔼 v : Fin h,
                  GBLin.Alias.baseWeight Q r *
                    GBLin.Alias.baseWeight Q
                      (r + (2 : ZMod Q) ^ u.val - (2 : ZMod Q) ^ v.val) := by
            rw [expect_comm]
          simp_rw [hswap]
          rw [expect_comm]
          refine expect_congr rfl fun r _ => ?_
          simp_rw [← mul_expect]
    _ = 𝔼 r : ZMod Q, GBLin.Alias.baseWeight Q r * GBLin.Alias.aliasD Q h 1 r.val := by
          refine expect_congr rfl fun r _ => ?_
          rw [halias r]
    _ = (∑ r ∈ GoldbachLiLiuCanonicalPrefix.openNumerators Q, GBLin.Alias.aliasD Q h 1 r) /
          (Q.totient : ℝ) :=
          GBLin.Alias.baseWeight_mean (fun r => GBLin.Alias.aliasD Q h 1 r)

private lemma period_mean_le {Q h : ℕ} [NeZero Q] [NeZero (2 * Q)] [NeZero h]
    (ho : Odd Q) (hs : Squarefree Q) (h2 : 2 ^ h ≡ 1 [MOD Q]) :
    (𝔼 u : Fin h, 𝔼 v : Fin h, pair (2 * Q) (fun _ => 1) u.val v.val) ≤ 1.27915 := by
  rw [period_mean_eq_aliasD ho h2, GBLin.Alias.aliasD_mean_eq ho hs h2 1]
  refine GBLin.Alias.k11 Q.divisors fun q hq => ?_
  have hd : q ∣ Q := Nat.dvd_of_mem_divisors hq
  exact ⟨Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr ho).of_dvd_right hd),
    hs.squarefree_of_dvd hd⟩

private lemma sum_Icc_mul_periodic {h : ℕ} (hh : 0 < h) (g : ℕ → ℝ)
    (hg : ∀ n, g n = g (n % h)) (k : ℕ) :
    (∑ i ∈ Icc 1 (k * h), g i) = (k : ℝ) * ∑ r : Fin h, g r.val := by
  have hIcc (n : ℕ) : Icc 1 n = Ioc 0 n := by
    ext x
    simp only [mem_Icc, mem_Ioc]
    omega
  have hbase : (∑ i ∈ Ioc 0 h, g i) = ∑ r : Fin h, g r.val := by
    refine (sum_bij (fun (r : Fin h) _ => if r.val = 0 then h else r.val)
      (fun r _ => ?_) (fun r₁ _ r₂ _ heq => ?_) (fun b hb => ?_) (fun r _ => ?_)).symm
    · simp only [mem_Ioc]
      split_ifs with hr <;> omega
    · split_ifs at heq with h1 h2
      · exact Fin.ext (by omega)
      · exfalso; have := r₂.isLt; omega
      · exfalso; have := r₁.isLt; omega
      · exact Fin.ext heq
    · simp only [mem_Ioc] at hb
      by_cases hbh : b = h
      · refine ⟨⟨0, hh⟩, mem_univ _, ?_⟩
        simp [hbh]
      · refine ⟨⟨b, by omega⟩, mem_univ _, ?_⟩
        have hb0 : b ≠ 0 := by omega
        simp [hb0]
    · split_ifs with hr
      · rw [hr, hg h, Nat.mod_self]
      · rfl
  rw [hIcc, ← hbase]
  induction k with
  | zero => simp only [zero_mul, Ioc_self, sum_empty, Nat.cast_zero]
  | succ k ih =>
    have hle : k * h ≤ (k + 1) * h := Nat.mul_le_mul_right h (Nat.le_succ k)
    have hsplit : Ioc 0 ((k + 1) * h) = Ioc 0 (k * h) ∪ Ioc (k * h) ((k + 1) * h) :=
      (Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hle).symm
    have hdisj : Disjoint (Ioc 0 (k * h)) (Ioc (k * h) ((k + 1) * h)) :=
      Ioc_disjoint_Ioc_of_le le_rfl
    have htail : (∑ i ∈ Ioc (k * h) ((k + 1) * h), g i) = ∑ i ∈ Ioc 0 h, g i := by
      refine (sum_bij (fun i _ => k * h + i)
        (fun i hi => ?_) (fun i₁ _ i₂ _ heq => ?_) (fun b hb => ?_) (fun i _ => ?_)).symm
      · simp only [mem_Ioc] at hi ⊢
        rw [Nat.add_mul, one_mul]
        omega
      · omega
      · simp only [mem_Ioc] at hb
        rw [Nat.add_mul, one_mul] at hb
        exact ⟨b - k * h, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [hg i, hg (k * h + i), Nat.mul_add_mod_self_right]
    rw [hsplit, sum_union hdisj, ih, htail]
    push_cast
    ring

theorem plain_joint {H : ℕ} [NeZero H] (hs : Squarefree H) (he : 2 ∣ H)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, joint H (fun _ => 1) L ≤ 1.27915 + ε := by
  obtain ⟨Q, rfl⟩ := he
  obtain ⟨hc2, _, hsQ⟩ := Nat.squarefree_mul_iff.mp hs
  have ho : Odd Q := Nat.coprime_two_left.mp hc2
  have : NeZero Q := ⟨hsQ.ne_zero⟩
  let h : ℕ := Q.totient
  have hh : 0 < h := Nat.totient_pos.mpr (NeZero.pos Q)
  have : NeZero h := ⟨hh.ne'⟩
  have h2 : 2 ^ h ≡ 1 [MOD Q] := Nat.ModEq.pow_totient hc2
  have hM : (𝔼 u : Fin h, 𝔼 v : Fin h, pair (2 * Q) (fun _ => 1) u.val v.val) ≤ 1.27915 :=
    period_mean_le ho hsQ h2
  let L₀ : ℕ := max h (Nat.ceil (4 * (h : ℝ) / ε))
  rw [Filter.eventually_atTop]
  refine ⟨L₀, fun L hL => ?_⟩
  have hLh : h ≤ L := (le_max_left _ _).trans hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hh hLh)
  have hLε : 4 * (h : ℝ) / ε ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
  let k : ℕ := L / h + 1
  have hL_le_kh : L ≤ k * h := by
    dsimp only [k]
    rw [Nat.add_mul, one_mul]
    have hlt := Nat.mod_lt L hh
    have hdiv := Nat.div_add_mod L h
    rw [mul_comm] at hdiv
    omega
  have hkh_le : k * h ≤ L + h := by
    dsimp only [k]
    rw [Nat.add_mul, one_mul]
    have hdiv := Nat.div_add_mod L h
    rw [mul_comm] at hdiv
    omega
  have hsub : Icc 1 L ⊆ Icc 1 (k * h) := Icc_subset_Icc_right hL_le_kh
  have hsum_le :
      (∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, pair (2 * Q) (fun _ => 1) i j) ≤
        ∑ i ∈ Icc 1 (k * h), ∑ j ∈ Icc 1 (k * h), pair (2 * Q) (fun _ => 1) i j := by
    refine (sum_le_sum fun i _ =>
      sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => pair_one_nonneg i j).trans ?_
    exact sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
      sum_nonneg fun j _ => pair_one_nonneg i j
  have hperiod_sum :
      (∑ i ∈ Icc 1 (k * h), ∑ j ∈ Icc 1 (k * h), pair (2 * Q) (fun _ => 1) i j) =
        ((k * h : ℕ) : ℝ) ^ 2 *
          (𝔼 u : Fin h, 𝔼 v : Fin h, pair (2 * Q) (fun _ => 1) u.val v.val) := by
    have hinner (i : ℕ) :
        (∑ j ∈ Icc 1 (k * h), pair (2 * Q) (fun _ => 1) i j) =
          (k : ℝ) * ∑ v : Fin h, pair (2 * Q) (fun _ => 1) i v.val :=
      sum_Icc_mul_periodic hh (fun j => pair (2 * Q) (fun _ => 1) i j)
        (fun j => by
          rw [pair_one_periodic ho h2 i j, pair_one_periodic ho h2 i (j % h), Nat.mod_mod]) k
    simp_rw [hinner, ← mul_sum]
    rw [sum_Icc_mul_periodic hh (fun i => ∑ v : Fin h, pair (2 * Q) (fun _ => 1) i v.val)
      (fun i => sum_congr rfl fun v _ => by
        rw [pair_one_periodic ho h2 i v.val, pair_one_periodic ho h2 (i % h) v.val, Nat.mod_mod]) k]
    have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sum_div]
    push_cast
    field_simp [hh0]
  have hjoint_le : joint (2 * Q) (fun _ => 1) L ≤ (((k * h : ℕ) : ℝ) / (L : ℝ)) ^ 2 * 1.27915 := by
    unfold joint
    calc
      (L : ℝ)⁻¹ ^ 2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, pair (2 * Q) (fun _ => 1) i j
          ≤ (L : ℝ)⁻¹ ^ 2 * ∑ i ∈ Icc 1 (k * h), ∑ j ∈ Icc 1 (k * h),
              pair (2 * Q) (fun _ => 1) i j :=
            mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = (((k * h : ℕ) : ℝ) / (L : ℝ)) ^ 2 *
            (𝔼 u : Fin h, 𝔼 v : Fin h, pair (2 * Q) (fun _ => 1) u.val v.val) := by
            rw [hperiod_sum]
            ring
      _ ≤ (((k * h : ℕ) : ℝ) / (L : ℝ)) ^ 2 * 1.27915 :=
            mul_le_mul_of_nonneg_left hM (sq_nonneg _)
  have hratio : ((k * h : ℕ) : ℝ) / (L : ℝ) ≤ 1 + (h : ℝ) / (L : ℝ) := by
    have hkh_r : ((k * h : ℕ) : ℝ) ≤ (L : ℝ) + (h : ℝ) := by exact_mod_cast hkh_le
    calc
      ((k * h : ℕ) : ℝ) / (L : ℝ) ≤ ((L : ℝ) + (h : ℝ)) / (L : ℝ) :=
        div_le_div_of_nonneg_right hkh_r hLpos.le
      _ = 1 + (h : ℝ) / (L : ℝ) := by
        rw [add_div, div_self hLpos.ne']
  have hx0 : 0 ≤ (h : ℝ) / (L : ℝ) := by positivity
  have hx1 : (h : ℝ) / (L : ℝ) ≤ 1 := by
    rw [div_le_one hLpos]
    exact_mod_cast hLh
  have hxε : 4 * ((h : ℝ) / (L : ℝ)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hLpos]
    have h4 := (div_le_iff₀ hε).mp hLε
    linarith
  have hsq : (((k * h : ℕ) : ℝ) / (L : ℝ)) ^ 2 ≤ (1 + (h : ℝ) / (L : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hratio 2
  nlinarith

end
end Lin2.Wheel

end

/- TwoCostProof -/
section

/-! Averaging the comparison and applying the old unweighted upper bound. -/
namespace Lin2.Wheel
open Finset Filter
noncomputable section

def rebate (E : Finset ℕ) (L : ℕ) : ℝ :=
  (L:ℝ)⁻¹ ^ 2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
    lag ((Nat.dist i j).gcd 360) * ∏ p ∈ E, rawFactor p i j

theorem rebate_bound {E : Finset ℕ} [NeZero (ambient E)] (hE : Extras E) (L : ℕ) :
    joint (ambient E) W L + rebate E L ≤ 1.35 * joint (ambient E) (fun _ => 1) L := by
  unfold joint rebate
  rw [← mul_add, mul_left_comm 1.35]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun j _ => pair_bound hE i j

theorem fits_of_rebate {E : Finset ℕ} [NeZero (ambient E)] (hE : Extras E)
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, 0.99127 * 0.70587 - ε ≤ rebate E L) :
    Fits (ambient E) W := by
  have h2 := two_dvd_ambient E
  refine ⟨period_W E, hE.sq, h2, one_W hE, squared_W hE, ?_⟩
  intro ε hε
  filter_upwards [hr (ε/3) (by positivity),
    plain_joint hE.sq h2 (ε/3) (by positivity)] with L hl hu
  linarith only [rebate_bound hE L, hε, hl, hu]

theorem exists_of_rebate (hr : ∀ (Y : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ L : ℕ in atTop, 0.99127 * 0.70587 - ε ≤ rebate (farther Y) L) :
    ∃ W : ℕ → ℝ, ∀ Y : ℕ, ∃ H : ℕ, ∃ _ : NeZero H, full H Y ∧ Fits H W := by
  refine ⟨W, fun Y => ?_⟩
  let : NeZero (ambient (farther Y)) := ⟨(farther_extras Y).sq.ne_zero⟩
  exact ⟨_, inferInstanceAs (NeZero (ambient (farther Y))), farther_full Y,
    fits_of_rebate (farther_extras Y) (hr Y)⟩

end
end Lin2.Wheel

end
