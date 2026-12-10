import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtProgressionLaplaceSquareRootLimit

open Filter
open scoped Topology

noncomputable section

private theorem sum_sq_mul_pow_formula (q : ℝ) (n : ℕ) :
    (1 - q) ^ 3 * (∑ k ∈ Finset.range n, (k : ℝ) ^ 2 * q ^ k) =
      q * (1 + q) -
        ((n : ℝ) ^ 2 * (1 - q) ^ 2 + 2 * (n : ℝ) * q * (1 - q) + q * (1 + q)) * q ^ n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [pow_succ]
    ring

private theorem tendsto_sum_sq_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 * q ^ k)
      atTop (𝓝 (q * (1 + q) / (1 - q) ^ 3)) := by
  have h1q : (1 - q) ^ 3 ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr hq1.ne')
  have h0 : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ 1 * q ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 1 hq0 hq1
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * q ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 hq0 hq1
  have hrem : Tendsto
      (fun n : ℕ =>
        ((n : ℝ) ^ 2 * (1 - q) ^ 2 + 2 * (n : ℝ) * q * (1 - q) + q * (1 + q)) * q ^ n)
      atTop (𝓝 0) := by
    have hrem' :
        (fun n : ℕ =>
          ((n : ℝ) ^ 2 * (1 - q) ^ 2 + 2 * (n : ℝ) * q * (1 - q) + q * (1 + q)) * q ^ n) =
        (fun n : ℕ =>
          (1 - q) ^ 2 * ((n : ℝ) ^ 2 * q ^ n) +
            (2 * q * (1 - q)) * ((n : ℝ) ^ 1 * q ^ n) +
            (q * (1 + q)) * q ^ n) := by
      funext n
      ring
    rw [hrem']
    have ht := ((h2.const_mul ((1 - q) ^ 2)).add (h1.const_mul (2 * q * (1 - q)))).add
      (h0.const_mul (q * (1 + q)))
    simpa using ht
  have hnum : Tendsto
      (fun n : ℕ =>
        (q * (1 + q) -
          ((n : ℝ) ^ 2 * (1 - q) ^ 2 + 2 * (n : ℝ) * q * (1 - q) + q * (1 + q)) * q ^ n) /
          (1 - q) ^ 3)
      atTop (𝓝 (q * (1 + q) / (1 - q) ^ 3)) := by
    have ht := ((tendsto_const_nhds (x := q * (1 + q))).sub hrem).div_const ((1 - q) ^ 3)
    simpa using ht
  refine hnum.congr fun n => ?_
  rw [← sum_sq_mul_pow_formula q n, mul_div_cancel_left₀ _ h1q]

private theorem tendsto_one_sub_exp_neg_div :
    Tendsto (fun t : ℝ => (1 - Real.exp (-t)) / t) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1 using 1
    ring
  have hs := hd.tendsto_slope_zero
  refine hs.congr fun t => ?_
  simp [div_eq_inv_mul]

private theorem tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (tendsto_const_nhds (x := (0 : ℝ)) (f := l))
  | insert i s hi ih =>
    have h1 : Tendsto (f i) l (𝓝 (a i)) := h i (Finset.mem_insert_self i s)
    have h2 : Tendsto (fun x => ∑ j ∈ s, f j x) l (𝓝 (∑ j ∈ s, a j)) :=
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi]
    refine (h1.add h2).congr fun x => ?_
    rw [Finset.sum_insert hi]

private theorem tendsto_geom_second_moment {Q : ℕ} (hQ : 0 < Q) :
    Tendsto
      (fun x : ℝ =>
        (Q : ℝ) ^ 2 *
          (Real.exp (-(Q : ℝ) / x) * (1 + Real.exp (-(Q : ℝ) / x)) /
            (1 - Real.exp (-(Q : ℝ) / x)) ^ 3) /
          x ^ 3)
      atTop (𝓝 (2 / (Q : ℝ))) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hu0 : Tendsto (fun x : ℝ => (Q : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hu_nhdsWithin : Tendsto (fun x : ℝ => (Q : ℝ) / x) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hu0, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (div_pos hQpos hx).ne'
  have hq : Tendsto (fun x : ℝ => Real.exp (-((Q : ℝ) / x))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hu0.neg
  have hratio : Tendsto (fun x : ℝ => (1 - Real.exp (-((Q : ℝ) / x))) / ((Q : ℝ) / x))
      atTop (𝓝 1) :=
    tendsto_one_sub_exp_neg_div.comp hu_nhdsWithin
  have hlim : Tendsto
      (fun x : ℝ =>
        (1 / (Q : ℝ)) * Real.exp (-((Q : ℝ) / x)) * (1 + Real.exp (-((Q : ℝ) / x))) /
          ((1 - Real.exp (-((Q : ℝ) / x))) / ((Q : ℝ) / x)) ^ 3)
      atTop (𝓝 (2 / (Q : ℝ))) := by
    have ht :=
      (((tendsto_const_nhds (x := (1 / (Q : ℝ)))).mul hq).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).add hq)).div
        (hratio.pow 3) (by norm_num)
    convert ht using 2
    ring
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hneg : -((Q : ℝ) / x) = -(Q : ℝ) / x := (neg_div x (Q : ℝ)).symm
  rw [hneg]
  have hden : 1 - Real.exp (-(Q : ℝ) / x) ≠ 0 := by
    have hlt : Real.exp (-(Q : ℝ) / x) < 1 := Real.exp_lt_one_iff.mpr (by
      rw [neg_div]
      exact neg_lt_zero.mpr (div_pos hQpos hx))
    linarith
  field_simp [hQpos.ne', hx.ne', hden]

private theorem exists_unit_pair_of_coprime {Q k n : ℕ} (hQ : 0 < Q) (hn : n ≤ k * Q)
    (hcop : (k * Q).Coprime n) :
    ∃ r : (ZMod Q)ˣ, (n : ZMod Q) = (r : ZMod Q) ∧
      ((k * Q - n : ℕ) : ZMod Q) = ((-r : (ZMod Q)ˣ) : ZMod Q) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have hQn : n.Coprime Q := (hcop.coprime_dvd_left (dvd_mul_left Q k)).symm
  let r : (ZMod Q)ˣ := ZMod.unitOfCoprime n hQn
  refine ⟨r, ?_, ?_⟩
  · simp [r, ZMod.coe_unitOfCoprime]
  · have hsum : (n : ZMod Q) + ((k * Q - n : ℕ) : ZMod Q) = ((k * Q : ℕ) : ZMod Q) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hn]
    have hzero : ((k * Q : ℕ) : ZMod Q) = 0 :=
      (ZMod.natCast_eq_zero_iff (k * Q) Q).mpr (dvd_mul_left Q k)
    rw [hzero] at hsum
    have hneg : ((k * Q - n : ℕ) : ZMod Q) = -(n : ZMod Q) := eq_neg_of_add_eq_zero_right hsum
    rw [hneg]
    simp [r, ZMod.coe_unitOfCoprime]

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtFixedModulusGoldbachMassMean : (by
  classical
  exact
    let apLimit := fun Q : ℕ =>
      ∀ r : (ZMod Q)ˣ,
        Filter.Tendsto (fun x : ℝ =>
          (∑ n ∈ (Finset.range (⌊x⌋₊+1)).filter (fun n : ℕ => (n : ZMod Q) = (r : ZMod Q)),
             ArithmeticFunction.vonMangoldt n)/x)
          Filter.atTop (nhds (1/(Q.totient : ℝ)))
    let upperMass := fun N : ℕ =>
      ∑ n ∈ Finset.range (N+1),
        if N.Coprime n then
          Real.sqrt ((n : ℝ)*((N-n : ℕ) : ℝ))/(N : ℝ)^2 *
            ArithmeticFunction.vonMangoldt n*ArithmeticFunction.vonMangoldt (N-n)
        else 0
    ∀ Q : ℕ, 0 < Q → apLimit Q → ∀ B : ℕ,
      ∃ N : ℕ, B ≤ N ∧ 0 < N ∧ Q ∣ N ∧
        upperMass N ≤ (1/2 : ℝ)*(Q : ℝ)/(Q.totient : ℝ)) := by
  classical
  dsimp only
  intro Q hQ hAP B
  have : NeZero Q := ⟨hQ.ne'⟩
  let upperMass : ℕ → ℝ := fun N =>
    ∑ n ∈ Finset.range (N + 1),
      if N.Coprime n then
        Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) ^ 2 *
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n)
      else 0
  change ∃ N : ℕ, B ≤ N ∧ 0 < N ∧ Q ∣ N ∧
    upperMass N ≤ (1 / 2 : ℝ) * (Q : ℝ) / (Q.totient : ℝ)
  by_contra hnot
  have hgt : ∀ N : ℕ, B ≤ N → 0 < N → Q ∣ N →
      (1 / 2 : ℝ) * (Q : ℝ) / (Q.totient : ℝ) < upperMass N := by
    intro N hBN hNpos hQN
    exact lt_of_not_ge fun hle => hnot ⟨N, hBN, hNpos, hQN, hle⟩
  let c : ℝ := (1 / 2 : ℝ) * (Q : ℝ) / (Q.totient : ℝ)
  let f : (ZMod Q)ˣ → ℝ → ℕ → ℝ := fun r x n =>
    if (n : ZMod Q) = (r : ZMod Q) then
      Real.sqrt (n : ℝ) * ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / x)
    else 0
  have hf_lap := fun r : (ZMod Q)ˣ =>
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtProgressionLaplaceSquareRootLimit Q hQ hAP r
  have hf_sum : ∀ (r : (ZMod Q)ˣ) {x : ℝ}, 0 < x → Summable (f r x) :=
    fun r {x} hx => (hf_lap r).1 x hx
  have hf_lim : ∀ r : (ZMod Q)ˣ,
      Tendsto (fun x : ℝ => (∑' n : ℕ, f r x n) / x ^ (3 / 2 : ℝ))
        atTop (𝓝 (Real.sqrt Real.pi / (2 * (Q.totient : ℝ)))) :=
    fun r => (hf_lap r).2
  have hf_nonneg : ∀ (r : (ZMod Q)ˣ) (x : ℝ) (n : ℕ), 0 ≤ f r x n := by
    intro r x n
    dsimp only [f]
    split_ifs
    · exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)
        (Real.exp_nonneg _)
    · exact le_rfl
  let g : ℝ → ℕ → ℝ := fun x k =>
    ((k * Q : ℕ) : ℝ) ^ 2 * upperMass (k * Q) * Real.exp (-((k * Q : ℕ) : ℝ) / x)
  let U : ℝ → ℝ := fun x =>
    ∑ r : (ZMod Q)ˣ, (∑' n : ℕ, f r x n) * (∑' m : ℕ, f (-r) x m)
  have hg_nonneg : ∀ (x : ℝ) (k : ℕ), 0 ≤ g x k := by
    intro x k
    dsimp only [g, upperMass]
    refine mul_nonneg (mul_nonneg (sq_nonneg _) ?_) (Real.exp_nonneg _)
    refine Finset.sum_nonneg fun n _ => ?_
    split_ifs
    · exact mul_nonneg
        (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
          ArithmeticFunction.vonMangoldt_nonneg)
        ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl
  have hg_le_inner : ∀ (x : ℝ) (k : ℕ),
      g x k ≤ ∑ n ∈ Finset.range (k * Q + 1),
        ∑ r : (ZMod Q)ˣ, f r x n * f (-r) x (k * Q - n) := by
    intro x k
    by_cases hk : k = 0
    · subst hk
      have h0 : g x 0 = 0 := by simp [g]
      rw [h0]
      exact Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun r _ =>
        mul_nonneg (hf_nonneg r x n) (hf_nonneg (-r) x _)
    · have hkQ_pos : 0 < k * Q := Nat.mul_pos (Nat.pos_of_ne_zero hk) hQ
      have hkQ_ne : ((k * Q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkQ_pos.ne'
      dsimp only [g, upperMass]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn_le : n ≤ k * Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      split_ifs with hcop
      · obtain ⟨r, hr1, hr2⟩ := exists_unit_pair_of_coprime hQ hn_le hcop
        have hterm :
            ((k * Q : ℕ) : ℝ) ^ 2 *
                (Real.sqrt ((n : ℝ) * ((k * Q - n : ℕ) : ℝ)) / ((k * Q : ℕ) : ℝ) ^ 2 *
                  ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k * Q - n)) *
                Real.exp (-((k * Q : ℕ) : ℝ) / x) =
              f r x n * f (-r) x (k * Q - n) := by
          dsimp only [f]
          simp only [hr1, hr2, ↓reduceIte]
          rw [Real.sqrt_mul (Nat.cast_nonneg n)]
          have hadd : ((k * Q : ℕ) : ℝ) = (n : ℝ) + ((k * Q - n : ℕ) : ℝ) := by
            exact_mod_cast (Nat.add_sub_of_le hn_le).symm
          have hexp :
              Real.exp (-((k * Q : ℕ) : ℝ) / x) =
                Real.exp (-(n : ℝ) / x) * Real.exp (-((k * Q - n : ℕ) : ℝ) / x) := by
            rw [hadd, ← Real.exp_add]
            congr 1
            ring
          rw [hexp]
          field_simp [hkQ_ne]
        rw [hterm]
        exact Finset.single_le_sum (fun r' _ => mul_nonneg (hf_nonneg r' x n)
          (hf_nonneg (-r') x (k * Q - n))) (Finset.mem_univ r)
      · rw [mul_zero, zero_mul]
        exact Finset.sum_nonneg fun r _ =>
          mul_nonneg (hf_nonneg r x n) (hf_nonneg (-r) x (k * Q - n))
  have hpartial_upper : ∀ {x : ℝ}, 0 < x → ∀ K : ℕ,
      ∑ k ∈ Finset.range K, g x k ≤ U x := by
    intro x hx K
    have h1 :
        ∑ k ∈ Finset.range K, g x k ≤
          ∑ r : (ZMod Q)ˣ, ∑ k ∈ Finset.range K,
            ∑ n ∈ Finset.range (k * Q + 1), f r x n * f (-r) x (k * Q - n) := by
      calc
        ∑ k ∈ Finset.range K, g x k
            ≤ ∑ k ∈ Finset.range K, ∑ n ∈ Finset.range (k * Q + 1),
                ∑ r : (ZMod Q)ˣ, f r x n * f (-r) x (k * Q - n) :=
              Finset.sum_le_sum fun k _ => hg_le_inner x k
        _ = ∑ k ∈ Finset.range K, ∑ r : (ZMod Q)ˣ,
              ∑ n ∈ Finset.range (k * Q + 1), f r x n * f (-r) x (k * Q - n) := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    refine h1.trans (Finset.sum_le_sum fun r _ => ?_)
    let S : Finset (Σ _ : ℕ, ℕ) := (Finset.range K).sigma fun k => Finset.range (k * Q + 1)
    let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 * Q - p.2)
    let T : Finset (ℕ × ℕ) := Finset.range (K * Q + 1) ×ˢ Finset.range (K * Q + 1)
    have hφ_inj : Set.InjOn φ (S : Set (Σ _ : ℕ, ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ hpeq
      simp only [Finset.mem_coe, S, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := congrArg Prod.fst hpeq
      have hsub : p₁.1 * Q - p₁.2 = p₂.1 * Q - p₂.2 := congrArg Prod.snd hpeq
      have hmul : p₁.1 * Q = p₂.1 * Q := by
        have hp₁le : p₁.2 ≤ p₁.1 * Q := Nat.lt_succ_iff.mp hp₁.2
        have hp₂le : p₂.2 ≤ p₂.1 * Q := Nat.lt_succ_iff.mp hp₂.2
        calc
          p₁.1 * Q = p₁.2 + (p₁.1 * Q - p₁.2) := (Nat.add_sub_of_le hp₁le).symm
          _ = p₂.2 + (p₂.1 * Q - p₂.2) := by rw [hsub, h2]
          _ = p₂.1 * Q := Nat.add_sub_of_le hp₂le
      have h1' : p₁.1 = p₂.1 := Nat.eq_of_mul_eq_mul_right hQ hmul
      exact Sigma.ext h1' (heq_of_eq h2)
    have hsub : S.image φ ⊆ T := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      simp only [S, Finset.mem_sigma, Finset.mem_range] at hp
      have hp1 : p.1 * Q ≤ K * Q := Nat.mul_le_mul_right Q hp.1.le
      have hp2 : p.2 ≤ p.1 * Q := Nat.lt_succ_iff.mp hp.2
      simp only [T, φ, Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hp2.trans hp1), Nat.lt_succ_of_le ((Nat.sub_le _ _).trans hp1)⟩
    have hprod_le :
        ∑ k ∈ Finset.range K, ∑ n ∈ Finset.range (k * Q + 1), f r x n * f (-r) x (k * Q - n) ≤
          (∑ n ∈ Finset.range (K * Q + 1), f r x n) *
            (∑ m ∈ Finset.range (K * Q + 1), f (-r) x m) := by
      calc
        ∑ k ∈ Finset.range K, ∑ n ∈ Finset.range (k * Q + 1), f r x n * f (-r) x (k * Q - n)
            = ∑ p ∈ S, f r x (φ p).1 * f (-r) x (φ p).2 := by
              rw [Finset.sum_sigma]
        _ = ∑ q ∈ S.image φ, f r x q.1 * f (-r) x q.2 :=
              (Finset.sum_image (f := fun q : ℕ × ℕ => f r x q.1 * f (-r) x q.2) hφ_inj).symm
        _ ≤ ∑ q ∈ T, f r x q.1 * f (-r) x q.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
                mul_nonneg (hf_nonneg r x q.1) (hf_nonneg (-r) x q.2)
        _ = (∑ n ∈ Finset.range (K * Q + 1), f r x n) *
              (∑ m ∈ Finset.range (K * Q + 1), f (-r) x m) := by
              rw [Finset.sum_product, Finset.sum_mul]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [Finset.mul_sum]
    have hle1 : ∑ n ∈ Finset.range (K * Q + 1), f r x n ≤ ∑' n : ℕ, f r x n :=
      (hf_sum r hx).sum_le_tsum (Finset.range (K * Q + 1)) fun n _ => hf_nonneg r x n
    have hle2 : ∑ m ∈ Finset.range (K * Q + 1), f (-r) x m ≤ ∑' m : ℕ, f (-r) x m :=
      (hf_sum (-r) hx).sum_le_tsum (Finset.range (K * Q + 1)) fun m _ => hf_nonneg (-r) x m
    exact hprod_le.trans (mul_le_mul hle1 hle2
      (Finset.sum_nonneg fun m _ => hf_nonneg (-r) x m)
      (tsum_nonneg fun n => hf_nonneg r x n))
  let k₀ : ℕ := B + 1
  let head : ℝ → ℝ := fun x =>
    ∑ k ∈ Finset.range k₀,
      c * ((k * Q : ℕ) : ℝ) ^ 2 * Real.exp (-((k * Q : ℕ) : ℝ) / x)
  have hmain_le : ∀ {x : ℝ}, 0 < x →
      c * (Q : ℝ) ^ 2 *
          (Real.exp (-(Q : ℝ) / x) * (1 + Real.exp (-(Q : ℝ) / x)) /
            (1 - Real.exp (-(Q : ℝ) / x)) ^ 3) -
        head x ≤ U x := by
    intro x hx
    let q : ℝ := Real.exp (-(Q : ℝ) / x)
    have hq0 : 0 ≤ q := (Real.exp_pos _).le
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by
      rw [neg_div]
      exact neg_lt_zero.mpr (div_pos (Nat.cast_pos.mpr hQ) hx))
    have ht_lhs : Tendsto
        (fun K : ℕ => c * (Q : ℝ) ^ 2 * (∑ k ∈ Finset.range K, (k : ℝ) ^ 2 * q ^ k) - head x)
        atTop (𝓝 (c * (Q : ℝ) ^ 2 * (q * (1 + q) / (1 - q) ^ 3) - head x)) :=
      ((tendsto_sum_sq_mul_pow hq0 hq1).const_mul (c * (Q : ℝ) ^ 2)).sub tendsto_const_nhds
    refine le_of_tendsto ht_lhs ?_
    filter_upwards [eventually_ge_atTop k₀] with K hK
    have hsplit :
        c * (Q : ℝ) ^ 2 * (∑ k ∈ Finset.range K, (k : ℝ) ^ 2 * q ^ k) - head x =
          ∑ k ∈ Finset.range K,
            if k₀ ≤ k then c * ((k * Q : ℕ) : ℝ) ^ 2 * Real.exp (-((k * Q : ℕ) : ℝ) / x)
            else 0 := by
      have hterm : ∀ k : ℕ,
          c * (Q : ℝ) ^ 2 * ((k : ℝ) ^ 2 * q ^ k) =
            c * ((k * Q : ℕ) : ℝ) ^ 2 * Real.exp (-((k * Q : ℕ) : ℝ) / x) := by
        intro k
        have hqpow : q ^ k = Real.exp (-((k * Q : ℕ) : ℝ) / x) := by
          dsimp only [q]
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [hqpow]
        push_cast
        ring
      rw [Finset.mul_sum]
      have hall :
          ∑ k ∈ Finset.range K, c * (Q : ℝ) ^ 2 * ((k : ℝ) ^ 2 * q ^ k) =
            ∑ k ∈ Finset.range K,
              c * ((k * Q : ℕ) : ℝ) ^ 2 * Real.exp (-((k * Q : ℕ) : ℝ) / x) :=
        Finset.sum_congr rfl fun k _ => hterm k
      rw [hall]
      have hite :
          ∑ k ∈ Finset.range K,
              c * ((k * Q : ℕ) : ℝ) ^ 2 * Real.exp (-((k * Q : ℕ) : ℝ) / x) =
            head x +
              ∑ k ∈ Finset.range K,
                if k₀ ≤ k then c * ((k * Q : ℕ) : ℝ) ^ 2 * Real.exp (-((k * Q : ℕ) : ℝ) / x)
                else 0 := by
        have hsub : Finset.range k₀ ⊆ Finset.range K := Finset.range_mono hK
        rw [← Finset.sum_sdiff hsub, add_comm]
        congr 1
        rw [Finset.sum_ite]
        simp only [Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k
        simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter, not_lt]
      linarith
    rw [hsplit]
    refine (Finset.sum_le_sum fun k _ => ?_).trans (hpartial_upper hx K)
    split_ifs with hk
    · have hk_pos : 0 < k := lt_of_lt_of_le (Nat.succ_pos B) hk
      have hkQ_ge : B ≤ k * Q := by
        have hkB : B ≤ k := Nat.le_of_succ_le hk
        exact hkB.trans (Nat.le_mul_of_pos_right k hQ)
      have hmass : c ≤ upperMass (k * Q) :=
        (hgt (k * Q) hkQ_ge (Nat.mul_pos hk_pos hQ) (dvd_mul_left Q k)).le
      dsimp only [g]
      have hfac : 0 ≤ ((k * Q : ℕ) : ℝ) ^ 2 * Real.exp (-((k * Q : ℕ) : ℝ) / x) :=
        mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
      calc
        c * ((k * Q : ℕ) : ℝ) ^ 2 * Real.exp (-((k * Q : ℕ) : ℝ) / x)
            = c * (((k * Q : ℕ) : ℝ) ^ 2 * Real.exp (-((k * Q : ℕ) : ℝ) / x)) := by ring
        _ ≤ upperMass (k * Q) * (((k * Q : ℕ) : ℝ) ^ 2 * Real.exp (-((k * Q : ℕ) : ℝ) / x)) :=
              mul_le_mul_of_nonneg_right hmass hfac
        _ = ((k * Q : ℕ) : ℝ) ^ 2 * upperMass (k * Q) * Real.exp (-((k * Q : ℕ) : ℝ) / x) := by
              ring
    · exact hg_nonneg x k
  have hhead_lim : Tendsto (fun x : ℝ => head x / x ^ 3) atTop (𝓝 0) := by
    have hhead_const : Tendsto head atTop
        (𝓝 (∑ k ∈ Finset.range k₀, c * ((k * Q : ℕ) : ℝ) ^ 2 * 1)) := by
      refine tendsto_sum_finset (Finset.range k₀) fun k _ => ?_
      have hexp0 : Tendsto (fun x : ℝ => Real.exp (-((k * Q : ℕ) : ℝ) / x)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun x : ℝ => -((k * Q : ℕ) : ℝ) / x) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
      exact hexp0.const_mul (c * ((k * Q : ℕ) : ℝ) ^ 2)
    have hx3 : Tendsto (fun x : ℝ => x ^ 3) atTop atTop :=
      tendsto_pow_atTop (by norm_num)
    exact hhead_const.div_atTop hx3
  have hlhs_lim : Tendsto
      (fun x : ℝ =>
        (c * (Q : ℝ) ^ 2 *
            (Real.exp (-(Q : ℝ) / x) * (1 + Real.exp (-(Q : ℝ) / x)) /
              (1 - Real.exp (-(Q : ℝ) / x)) ^ 3) -
          head x) / x ^ 3)
      atTop (𝓝 (1 / (Q.totient : ℝ))) := by
    have h1 := ((tendsto_geom_second_moment hQ).const_mul c).sub hhead_lim
    have hval : c * (2 / (Q : ℝ)) - 0 = 1 / (Q.totient : ℝ) := by
      dsimp only [c]
      have hQne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
      field_simp [hQne]
      ring
    rw [hval] at h1
    refine h1.congr fun x => ?_
    ring
  have hrhs_lim : Tendsto (fun x : ℝ => U x / x ^ 3) atTop
      (𝓝 (Real.pi / (4 * (Q.totient : ℝ)))) := by
    have hterm_lim : ∀ r : (ZMod Q)ˣ,
        Tendsto
          (fun x : ℝ =>
            ((∑' n : ℕ, f r x n) / x ^ (3 / 2 : ℝ)) *
              ((∑' m : ℕ, f (-r) x m) / x ^ (3 / 2 : ℝ)))
          atTop (𝓝 (Real.pi / (4 * (Q.totient : ℝ) ^ 2))) := by
      intro r
      have hprod := (hf_lim r).mul (hf_lim (-r))
      convert hprod using 2
      have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      calc
        Real.pi / (4 * (Q.totient : ℝ) ^ 2)
            = (Real.sqrt Real.pi * Real.sqrt Real.pi) /
                ((2 * (Q.totient : ℝ)) * (2 * (Q.totient : ℝ))) := by
              rw [hsq]
              ring
        _ = (Real.sqrt Real.pi / (2 * (Q.totient : ℝ))) *
              (Real.sqrt Real.pi / (2 * (Q.totient : ℝ))) := by
              rw [div_mul_div_comm]
    have hsum_lim : Tendsto
        (fun x : ℝ =>
          ∑ r : (ZMod Q)ˣ,
            ((∑' n : ℕ, f r x n) / x ^ (3 / 2 : ℝ)) *
              ((∑' m : ℕ, f (-r) x m) / x ^ (3 / 2 : ℝ)))
        atTop (𝓝 (Real.pi / (4 * (Q.totient : ℝ)))) := by
      have hs := tendsto_sum_finset (Finset.univ : Finset (ZMod Q)ˣ) fun r _ => hterm_lim r
      have htot_pos : (0 : ℝ) < (Q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQ)
      have hcard : (Fintype.card (ZMod Q)ˣ : ℝ) = (Q.totient : ℝ) := by
        exact_mod_cast ZMod.card_units_eq_totient Q
      have hval :
          ∑ _r : (ZMod Q)ˣ, Real.pi / (4 * (Q.totient : ℝ) ^ 2) =
            Real.pi / (4 * (Q.totient : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        field_simp [htot_pos.ne']
      rwa [hval] at hs
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx3 : x ^ (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ) = x ^ 3 := by
      rw [← Real.rpow_add hx]
      norm_num
    dsimp only [U]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [div_mul_div_comm, hx3]
  have hcontra : 1 / (Q.totient : ℝ) ≤ Real.pi / (4 * (Q.totient : ℝ)) := by
    refine le_of_tendsto_of_tendsto hlhs_lim hrhs_lim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_le_div_of_nonneg_right (hmain_le hx) (pow_nonneg hx.le 3)
  have htot_pos : (0 : ℝ) < (Q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQ)
  have h4le : (4 : ℝ) ≤ Real.pi := by
    have hmul := mul_le_mul_of_nonneg_right hcontra (mul_pos (by norm_num : (0 : ℝ) < 4) htot_pos).le
    have h1 : 1 / (Q.totient : ℝ) * (4 * (Q.totient : ℝ)) = 4 := by
      field_simp [htot_pos.ne']
    have h2 : Real.pi / (4 * (Q.totient : ℝ)) * (4 * (Q.totient : ℝ)) = Real.pi := by
      field_simp [htot_pos.ne']
    linarith
  linarith [Real.pi_lt_four]
