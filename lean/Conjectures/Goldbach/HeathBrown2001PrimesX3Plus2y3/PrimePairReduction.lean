import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.Part2FromPart1
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.TypeIEquidistribution

/-!
# Module 6: Reduction of primePairCount N to the Weighted von Mangoldt Sum S_Lambda(N)

Proves the complete, unconditional asymptotic reduction from the frozen Part 1 target
  primePairCount N = (sigma_0 + o(1)) * N^2 / (3 * log N)
to the weighted von Mangoldt sum over coprime pairs:
  vonMangoldtCubicSum N := sum_{(a, b) in coprimeBox N} Lambda(a^3 + 2*b^3) = (sigma_0 + o(1)) * N^2.

Sections:
1. Coprime reduction: every prime pair (a, b) in [1, N]^2 with a^3 + 2*b^3 prime is coprime,
   so primePairCount N = #(coprimeBox N filtered by Prime (a^3 + 2*b^3)).
2. Chebyshev log-weighting bounds (completely non-circular):
     primeLogCubicSum N / (3 * log N + log 3)
       <= primePairCount N
       <= K^2 + primeLogCubicSum N / (3 * log K)
   for every 2 <= K <= N.
3. Hensel root-lift injectivity for p >= 5: #(cubicCongRoots (p^2)) <= 3.
4. Elementary prime-power tail bound using Module 4A's Minkowski bound latticeBoxSet_card_le_rpow:
     0 <= vonMangoldtCubicSum N - primeLogCubicSum N = o(N^2).
5. Main reduction theorem part1_of_vonMangoldt_asymptotic:
   vonMangoldtCubicSum N = (sigma_0 + o(1)) * N^2 implies Part 1 (and hence Part 2).
-/

namespace HeathBrown2001

open Finset ArithmeticFunction

/-! ## Section 1: Coprime Reduction & Weighted Sums -/

/-- Prime-indicator log-weighted sum S_P(N) over coprime pairs in [1, N]^2. -/
noncomputable def primeLogCubicSum (N : ℕ) : ℝ :=
  ∑ p ∈ (coprimeBox N).filter (fun p => (p.1 ^ 3 + 2 * p.2 ^ 3).Prime),
    Real.log ((p.1 ^ 3 + 2 * p.2 ^ 3 : ℕ) : ℝ)

/-- Weighted von Mangoldt sum S_Lambda(N) over coprime pairs in [1, N]^2. -/
noncomputable def vonMangoldtCubicSum (N : ℕ) : ℝ :=
  ∑ p ∈ coprimeBox N, ArithmeticFunction.vonMangoldt (p.1 ^ 3 + 2 * p.2 ^ 3)

/-- If a^3 + 2*b^3 is prime (with a, b >= 1), then gcd(a, b) = 1. -/
lemma coprime_of_cubic_prime {a b : ℕ} (ha : 1 ≤ a) (_hb : 1 ≤ b)
    (hp : (a ^ 3 + 2 * b ^ 3).Prime) : Nat.Coprime a b := by
  set g := Nat.gcd a b
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hg3 : g ^ 3 ∣ a ^ 3 + 2 * b ^ 3 :=
    dvd_add (pow_dvd_pow_of_dvd hga 3) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hgb 3) 2)
  rcases hp.eq_one_or_self_of_dvd (g ^ 3) hg3 with h1 | hself
  · change g = 1
    by_contra hne
    have hg2 : 2 ≤ g := by
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (by omega)
      omega
    have h8 : 8 ≤ g ^ 3 := Nat.pow_le_pow_left hg2 3
    omega
  · exfalso
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (by omega)
    have hgt1 : 1 < g := by
      by_contra hle
      have : g = 1 := by omega
      rw [this, one_pow] at hself
      exact hp.ne_one hself.symm
    have hdvd : g ∣ a ^ 3 + 2 * b ^ 3 := by rw [← hself]; exact dvd_pow_self g (by norm_num)
    rcases hp.eq_one_or_self_of_dvd g hdvd with hg1 | hgp
    · omega
    · rw [hgp] at hself
      have hbig : (a ^ 3 + 2 * b ^ 3) < (a ^ 3 + 2 * b ^ 3) ^ 3 := by
        set m := a ^ 3 + 2 * b ^ 3
        have hsq : m < m * m := lt_mul_of_one_lt_right hp.pos hp.one_lt
        have hcu : m * m ≤ m ^ 3 := by
          rw [pow_succ, sq]; exact Nat.le_mul_of_pos_right _ hp.pos
        omega
      omega

/-- Exact identity: primePairCount N equals the number of coprime pairs (a, b) in [1, N]^2
    with a^3 + 2*b^3 prime. -/
lemma primePairCount_eq_coprimeBox_card (N : ℕ) :
    primePairCount N =
      (((coprimeBox N).filter (fun p => (p.1 ^ 3 + 2 * p.2 ^ 3).Prime)).card : ℝ) := by
  unfold primePairCount
  have hcard :
      ∑ a ∈ Finset.Icc 1 N,
        ((Finset.Icc 1 N).filter (fun b : ℕ => (a ^ 3 + 2 * (b ^ 3)).Prime)).card =
      ((coprimeBox N).filter (fun p => (p.1 ^ 3 + 2 * p.2 ^ 3).Prime)).card := by
    have hbi : (coprimeBox N).filter (fun p => (p.1 ^ 3 + 2 * p.2 ^ 3).Prime) =
        (Finset.Icc 1 N).biUnion (fun a =>
          ((Finset.Icc 1 N).filter (fun b : ℕ => (a ^ 3 + 2 * (b ^ 3)).Prime)).image
            (fun b => (a, b))) := by
      ext ⟨a, b⟩
      simp only [coprimeBox, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, _⟩, hp⟩
        exact ⟨a, ha, b, ⟨hb, hp⟩, rfl⟩
      · rintro ⟨a', ha', b', ⟨hb', hp'⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨⟨ha', hb'⟩, coprime_of_cubic_prime ha'.1 hb'.1 hp'⟩, hp'⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) (fun a =>
        ((Finset.Icc 1 N).filter (fun b : ℕ => (a ^ 3 + 2 * (b ^ 3)).Prime)).image
          (fun b => (a, b))) := by
      intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, h2⟩
      exact hne (congrArg Prod.fst h2).symm
    rw [hbi, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  rw [← Nat.cast_sum]
  congr 1
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hcard
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-! ## Section 2: Non-Circular Chebyshev Log-Weighting Bounds -/

/-- Lower bound: primeLogCubicSum N / (3 * log N + log 3) <= primePairCount N for N >= 2. -/
lemma primePairCount_ge_div_log {N : ℕ} (hN : 2 ≤ N) :
    primeLogCubicSum N / (3 * Real.log (N : ℝ) + Real.log 3) ≤ primePairCount N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hden_pos : 0 < 3 * Real.log (N : ℝ) + Real.log 3 := by linarith
  rw [div_le_iff₀ hden_pos, primePairCount_eq_coprimeBox_card]
  unfold primeLogCubicSum
  let S := (coprimeBox N).filter (fun p => (p.1 ^ 3 + 2 * p.2 ^ 3).Prime)
  have hbound : ∑ p ∈ S, Real.log ((p.1 ^ 3 + 2 * p.2 ^ 3 : ℕ) : ℝ) ≤
      ∑ _p ∈ S, (3 * Real.log (N : ℝ) + Real.log 3) := by
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have hbox := Finset.mem_product.mp hmem
    have ha := Finset.mem_Icc.mp hbox.1
    have hb := Finset.mem_Icc.mp hbox.2
    have hpos : (0 : ℝ) < ((p.1 ^ 3 + 2 * p.2 ^ 3 : ℕ) : ℝ) := by
      have : 1 ≤ p.1 ^ 3 + 2 * p.2 ^ 3 := by have := Nat.one_le_pow 3 p.1 ha.1; omega
      exact_mod_cast this
    have hle : ((p.1 ^ 3 + 2 * p.2 ^ 3 : ℕ) : ℝ) ≤ 3 * (N : ℝ) ^ 3 := by
      have h1 : p.1 ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left ha.2 3
      have h2 : p.2 ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hb.2 3
      have hnat : p.1 ^ 3 + 2 * p.2 ^ 3 ≤ 3 * N ^ 3 := by omega
      exact_mod_cast hnat
    calc Real.log ((p.1 ^ 3 + 2 * p.2 ^ 3 : ℕ) : ℝ)
        ≤ Real.log (3 * (N : ℝ) ^ 3) := Real.log_le_log hpos hle
      _ = Real.log 3 + Real.log ((N : ℝ) ^ 3) := Real.log_mul (by norm_num) (pow_pos hN_pos 3).ne'
      _ = 3 * Real.log (N : ℝ) + Real.log 3 := by rw [Real.log_pow]; ring
  rw [Finset.sum_const, nsmul_eq_mul] at hbound
  exact hbound

/-- Upper bound: primePairCount N <= K^2 + primeLogCubicSum N / (3 * log K) for 2 <= K <= N. -/
lemma primePairCount_le_sq_add_div_log {N K : ℕ} (hK : 2 ≤ K) :
    primePairCount N ≤ (K : ℝ) ^ 2 + primeLogCubicSum N / (3 * Real.log (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  rw [primePairCount_eq_coprimeBox_card]
  let S := (coprimeBox N).filter (fun p => (p.1 ^ 3 + 2 * p.2 ^ 3).Prime)
  let S_small := S.filter (fun p => p.1 ≤ K ∧ p.2 ≤ K)
  let S_large := S.filter (fun p => ¬ (p.1 ≤ K ∧ p.2 ≤ K))
  have hcard_split : S.card = S_small.card + S_large.card := by
    have h := Finset.sum_filter_add_sum_filter_not S (fun p => p.1 ≤ K ∧ p.2 ≤ K) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
    exact h.symm
  have hsmall_le : S_small.card ≤ K ^ 2 := by
    have hsub : S_small ⊆ (Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K) := by
      intro p hp
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).1
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h2.1).1, h1.2.1⟩,
         Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h2.2).1, h1.2.2⟩⟩
    calc S_small.card ≤ ((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K)).card := Finset.card_le_card hsub
      _ = K ^ 2 := by simp [Finset.card_product, sq]
  have hlarge_le : (S_large.card : ℝ) * (3 * Real.log (K : ℝ)) ≤ primeLogCubicSum N := by
    unfold primeLogCubicSum
    calc (S_large.card : ℝ) * (3 * Real.log (K : ℝ))
        = ∑ _p ∈ S_large, (3 * Real.log (K : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S_large, Real.log ((p.1 ^ 3 + 2 * p.2 ^ 3 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hnot : ¬ (p.1 ≤ K ∧ p.2 ≤ K) := (Finset.mem_filter.mp hp).2
          have hge : K ^ 3 ≤ p.1 ^ 3 + 2 * p.2 ^ 3 := by
            by_cases h1 : K < p.1
            · have : K ^ 3 ≤ p.1 ^ 3 := Nat.pow_le_pow_left h1.le 3
              omega
            · have h2 : K < p.2 := by omega
              have : K ^ 3 ≤ p.2 ^ 3 := Nat.pow_le_pow_left h2.le 3
              omega
          have hgeR : (K : ℝ) ^ 3 ≤ ((p.1 ^ 3 + 2 * p.2 ^ 3 : ℕ) : ℝ) := by exact_mod_cast hge
          calc 3 * Real.log (K : ℝ) = Real.log ((K : ℝ) ^ 3) := by rw [Real.log_pow]; ring
            _ ≤ Real.log ((p.1 ^ 3 + 2 * p.2 ^ 3 : ℕ) : ℝ) :=
                Real.log_le_log (pow_pos hK_pos 3) hgeR
      _ ≤ ∑ p ∈ S, Real.log ((p.1 ^ 3 + 2 * p.2 ^ 3 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p hp _ => ?_)
          have hp_prime : (p.1 ^ 3 + 2 * p.2 ^ 3).Prime := (Finset.mem_filter.mp hp).2
          exact Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
  have hlarge_div : (S_large.card : ℝ) ≤ primeLogCubicSum N / (3 * Real.log (K : ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr hlarge_le
  have hsmallR : (S_small.card : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast hsmall_le
  have hsplitR : (S.card : ℝ) = (S_small.card : ℝ) + (S_large.card : ℝ) := by exact_mod_cast hcard_split
  linarith

/-! ## Section 3: Hensel Root-Lift Injectivity for p >= 5 (rhoCubic (p^2) <= 3) -/

/-- For every prime p >= 5, the reduction map ZMod (p^2) -> ZMod p is injective on
    cubicCongRoots (p^2), hence #(cubicCongRoots (p^2)) <= 3. -/
theorem card_cubicCongRoots_prime_sq_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    (cubicCongRoots (p ^ 2)).card ≤ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let proj : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p)
  have hinj : Set.InjOn proj (cubicCongRoots (p ^ 2) : Set (ZMod (p ^ 2))) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, cubicCongRoots, Finset.mem_filter] at hr₁ hr₂
    have h1 : r₁ ^ 3 + 2 = 0 := hr₁.2
    have h2 : r₂ ^ 3 + 2 = 0 := hr₂.2
    have hdiff : (r₁ - r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) = 0 := by
      have : r₁ ^ 3 - r₂ ^ 3 = 0 := by linear_combination h1 - h2
      linear_combination this
    -- Since proj r₁ = proj r₂, p | (r₁.val - r₂.val) in Z.
    have hp_dvd_diff : (p : ℤ) ∣ (r₁.val : ℤ) - (r₂.val : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      have hcast : ∀ r : ZMod (p ^ 2), ((r.val : ℕ) : ZMod p) = proj r := fun r => by
        rw [← map_natCast proj, ZMod.natCast_zmod_val]
      rw [hcast r₁, hcast r₂, heq, sub_self]
    -- Show proj (r₁^2 + r₁*r₂ + r₂^2) != 0 in ZMod p, so p does not divide it.
    have hquad_ne : proj (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) ≠ 0 := by
      have hproj_eq : proj (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) = 3 * (proj r₁) ^ 2 := by
        simp only [map_add, map_mul, map_pow, heq]
        ring
      rw [hproj_eq]
      have h3_ne : (3 : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
        have : p ≤ 3 := Nat.le_of_dvd (by norm_num) hd
        omega
      have hr1_ne : proj r₁ ≠ 0 := by
        intro h0
        have h2zero : (2 : ZMod p) = 0 := by
          have := congrArg proj h1
          simp only [map_add, map_pow, map_ofNat, RingHom.map_zero, h0, zero_pow (by norm_num : 3 ≠ 0),
            zero_add] at this
          exact this
        have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
        have : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
        omega
      exact mul_ne_zero h3_ne (pow_ne_zero 2 hr1_ne)
    -- Therefore (p^2 : ℤ) | (r₁.val - r₂.val) * (r₁.val^2 + r₁.val*r₂.val + r₂.val^2),
    -- and p ∤ the second factor, so p^2 | (r₁.val - r₂.val), giving r₁ = r₂!
    have hp2_dvd_prod : ((p ^ 2 : ℕ) : ℤ) ∣
        ((r₁.val : ℤ) - (r₂.val : ℤ)) *
        ((r₁.val : ℤ) ^ 2 + (r₁.val : ℤ) * (r₂.val : ℤ) + (r₂.val : ℤ) ^ 2) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp
      push_cast
      simp only [ZMod.natCast_zmod_val]
      exact hdiff
    have hp_ndvd_quad : ¬ ((p : ℤ) ∣
        (r₁.val : ℤ) ^ 2 + (r₁.val : ℤ) * (r₂.val : ℤ) + (r₂.val : ℤ) ^ 2) := by
      intro hd
      apply hquad_ne
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
      have hcast : ∀ r : ZMod (p ^ 2), ((r.val : ℕ) : ZMod p) = proj r := fun r => by
        rw [← map_natCast proj, ZMod.natCast_zmod_val]
      push_cast at h0
      rw [hcast r₁, hcast r₂] at h0
      simpa only [map_add, map_mul, map_pow] using h0
    have hp2_dvd_diff : ((p ^ 2 : ℕ) : ℤ) ∣ (r₁.val : ℤ) - (r₂.val : ℤ) := by
      rcases hp_dvd_diff with ⟨k, hk⟩
      rw [hk] at hp2_dvd_prod
      have hp_dvd_kquad : (p : ℤ) ∣ k * ((r₁.val : ℤ) ^ 2 + (r₁.val : ℤ) * (r₂.val : ℤ) + (r₂.val : ℤ) ^ 2) := by
        rcases hp2_dvd_prod with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        apply mul_left_cancel₀ hpZ
        push_cast at hm
        linear_combination hm
      have hp_dvd_k : (p : ℤ) ∣ k := by
        have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        exact (hprimeZ.dvd_or_dvd hp_dvd_kquad).resolve_right hp_ndvd_quad
      rcases hp_dvd_k with ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      push_cast; linarith
    have hzero : (((r₁.val : ℤ) - (r₂.val : ℤ) : ℤ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr hp2_dvd_diff
    push_cast at hzero
    simp only [ZMod.natCast_zmod_val] at hzero
    exact sub_eq_zero.mp hzero
  have himg : (cubicCongRoots (p ^ 2)).image proj ⊆ cubicCongRoots p := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
    rw [cubicCongRoots, Finset.mem_filter] at hr ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have := congrArg proj hr.2
    simpa only [map_add, map_pow, map_ofNat, RingHom.map_zero] using this
  calc (cubicCongRoots (p ^ 2)).card
      = ((cubicCongRoots (p ^ 2)).image proj).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (cubicCongRoots p).card := Finset.card_le_card himg
    _ ≤ 3 := by
        rw [← rhoCubic_eq_card]
        have h := rhoCubic_le_three_pow_of_squarefree hp.squarefree
        simpa [hp.primeFactors] using h

/-! ## Section 4: Prime-Power Tail Bound S_Lambda(N) - S_P(N) = o(N^2) -/

/-- Telescoping bound: sum_{m = L + 1}^M 1 / m^2 <= 1 / L for L >= 1. -/
private lemma sum_inv_sq_Icc_le_ppr (L M : ℕ) (hL : 1 ≤ L) :
    (∑ m ∈ Finset.Icc (L + 1) M, (1 : ℝ) / (m : ℝ) ^ 2) ≤ 1 / (L : ℝ) := by
  have hterm : ∀ m ∈ Finset.Icc (L + 1) M,
      (1 : ℝ) / (m : ℝ) ^ 2 ≤ (1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ) := by
    intro m hm
    have hm2 : 2 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have : 1 ≤ m := by omega
      rw [Nat.cast_sub this]; norm_num
    rw [hcast]
    have hdiff : (1 : ℝ) / ((m : ℝ) - 1) - (1 : ℝ) / (m : ℝ) = 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
      have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hm_pos.ne', hm1]; ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  have htele : ∀ n : ℕ,
      (∑ m ∈ Finset.Icc (L + 1) (L + n),
        ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ))) =
      (1 : ℝ) / (L : ℝ) - (1 : ℝ) / ((L + n : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc (L + 1) (L + (k + 1)) =
          insert (L + k + 1) (Finset.Icc (L + 1) (L + k)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : L + k + 1 ∉ Finset.Icc (L + 1) (L + k) := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      have hsub : L + k + 1 - 1 = L + k := by omega
      rw [hsub]
      have hadd : L + (k + 1) = L + k + 1 := by omega
      rw [hadd]
      ring
  by_cases hLM : M < L + 1
  · have hemp : Finset.Icc (L + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · push Not at hLM
    have hMeq : M = L + (M - L) := by omega
    calc ∑ m ∈ Finset.Icc (L + 1) M, (1 : ℝ) / (m : ℝ) ^ 2
        ≤ ∑ m ∈ Finset.Icc (L + 1) M,
            ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) / (L : ℝ) - (1 : ℝ) / (M : ℝ) := by
          conv_lhs => rw [hMeq]
          rw [htele (M - L), ← hMeq]
      _ ≤ (1 : ℝ) / (L : ℝ) := by linarith [show (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) by positivity]

/-- Telescoping bound: sum_{m = 1}^M 1 / m^(2/3) <= 3 * M^(1/3). -/
lemma sum_inv_rpow_two_thirds_le (M : ℕ) :
    (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) ^ ((2 : ℝ) / 3))) ≤
      3 * ((M : ℝ) ^ ((1 : ℝ) / 3)) := by
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      (1 : ℝ) / ((m : ℝ) ^ ((2 : ℝ) / 3)) ≤
      3 * (((m : ℝ) ^ ((1 : ℝ) / 3)) - (((m - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3))) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    set a : ℝ := (m : ℝ) ^ ((1 : ℝ) / 3)
    set b : ℝ := ((m - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hm_pos _
    have hb_nn : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hba : b ≤ a := Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.sub_le m 1) (by norm_num)
    have ha3 : a ^ 3 = (m : ℝ) := by
      dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
    have hb3 : b ^ 3 = ((m - 1 : ℕ) : ℝ) := by
      dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have ha2 : a ^ 2 = (m : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
    have hdiff1 : a ^ 3 - b ^ 3 = 1 := by
      rw [ha3, hb3, Nat.cast_sub hm1]; norm_num
    have hfact : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
    have hquad : a ^ 2 + a * b + b ^ 2 ≤ 3 * a ^ 2 := by nlinarith
    have hprod : 1 ≤ (a - b) * (3 * a ^ 2) := by
      rw [← hdiff1, hfact]
      exact mul_le_mul_of_nonneg_left hquad (by linarith)
    rw [← ha2, div_le_iff₀ (sq_pos_of_pos ha_pos)]
    linarith
  have htele : ∀ n : ℕ,
      (∑ m ∈ Finset.Icc 1 n,
        (3 * (((m : ℝ) ^ ((1 : ℝ) / 3)) - (((m - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3))))) =
      3 * ((n : ℝ) ^ ((1 : ℝ) / 3)) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      simp only [Nat.add_sub_cancel]
      ring
  exact le_trans (Finset.sum_le_sum hterm) (htele M).le

/-- Number of pairs (a, b) in [1, N]^2 with a^3 + 2*b^3 = m is at most N (since b determines a). -/
lemma card_cubic_eq_le (N m : ℕ) :
    (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = m)).card ≤ N := by
  have hinj : Set.InjOn Prod.snd
      ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = m)) : Set (ℕ × ℕ)) := by
    intro x hx y hy heq
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    have hcube : x.1 ^ 3 = y.1 ^ 3 := by rw [heq] at hx; omega
    have hx1 : x.1 = y.1 := by
      rcases lt_trichotomy x.1 y.1 with hlt | heq1 | hgt
      · exfalso; have : x.1 ^ 3 < y.1 ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num); omega
      · exact heq1
      · exfalso; have : y.1 ^ 3 < x.1 ^ 3 := Nat.pow_lt_pow_left hgt (by norm_num); omega
    exact Prod.ext hx1 heq
  have himg : (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
      (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = m)).image Prod.snd ⊆ Finset.Icc 1 N := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  calc (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = m)).card
      = ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
          (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = m)).image Prod.snd).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card himg
    _ = N := by simp

/-- Explicit prime-power tail bound for every N >= 3 and cutoff L >= 5:
      0 <= vonMangoldtCubicSum N - primeLogCubicSum N
        <= (3 * log N + log 3) * (L * (Nat.log 2 (3 * N^3) + 1) * N
            + 12 * N^2 / L + 72 * N * M^(1/3) + 3 * M)
    where M = Nat.sqrt (3 * N^3). -/
theorem vonMangoldtCubicSum_sub_primeLogCubicSum_bounds {N L : ℕ} (hN : 3 ≤ N) (hL : 5 ≤ L) :
    0 ≤ vonMangoldtCubicSum N - primeLogCubicSum N ∧
    vonMangoldtCubicSum N - primeLogCubicSum N ≤
      (3 * Real.log (N : ℝ) + Real.log 3) *
        ((L : ℝ) * ((Nat.log 2 (3 * N ^ 3) + 1 : ℕ) : ℝ) * (N : ℝ) +
         12 * (N : ℝ) ^ 2 / (L : ℝ) +
         72 * (N : ℝ) * ((Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3)) +
         3 * (Nat.sqrt (3 * N ^ 3) : ℝ)) := by
  set Pset := (coprimeBox N).filter (fun p => (p.1 ^ 3 + 2 * p.2 ^ 3).Prime)
  set Cset := (coprimeBox N).filter (fun p => ¬ (p.1 ^ 3 + 2 * p.2 ^ 3).Prime)
  have hdiff_eq : vonMangoldtCubicSum N - primeLogCubicSum N =
      ∑ p ∈ Cset, ArithmeticFunction.vonMangoldt (p.1 ^ 3 + 2 * p.2 ^ 3) := by
    unfold vonMangoldtCubicSum primeLogCubicSum
    have hsplit := Finset.sum_filter_add_sum_filter_not (coprimeBox N)
      (fun p => (p.1 ^ 3 + 2 * p.2 ^ 3).Prime)
      (fun p => ArithmeticFunction.vonMangoldt (p.1 ^ 3 + 2 * p.2 ^ 3))
    have hP_eq : ∑ p ∈ Pset, ArithmeticFunction.vonMangoldt (p.1 ^ 3 + 2 * p.2 ^ 3) =
        ∑ p ∈ Pset, Real.log ((p.1 ^ 3 + 2 * p.2 ^ 3 : ℕ) : ℝ) :=
      Finset.sum_congr rfl (fun p hp =>
        ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2)
    linarith
  constructor
  · rw [hdiff_eq]
    exact Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  · rw [hdiff_eq]
    classical
    set M : ℕ := Nat.sqrt (3 * N ^ 3)
    set Kmax : ℕ := Nat.log 2 (3 * N ^ 3)
    -- Only pairs in Cset with IsPrimePow (p.1^3 + 2*p.2^3) have nonzero vonMangoldt.
    let PP := Cset.filter (fun p => IsPrimePow (p.1 ^ 3 + 2 * p.2 ^ 3))
    have hsum_PP : ∑ p ∈ Cset, ArithmeticFunction.vonMangoldt (p.1 ^ 3 + 2 * p.2 ^ 3) =
        ∑ p ∈ PP, ArithmeticFunction.vonMangoldt (p.1 ^ 3 + 2 * p.2 ^ 3) := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      by_cases hpp : IsPrimePow (p.1 ^ 3 + 2 * p.2 ^ 3)
      · simp [hpp]
      · simp [hpp]
        exact (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp).symm
    rw [hsum_PP]
    have hlog_bound : ∀ p ∈ PP,
        ArithmeticFunction.vonMangoldt (p.1 ^ 3 + 2 * p.2 ^ 3) ≤
          3 * Real.log (N : ℝ) + Real.log 3 := by
      intro p hp
      have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      have hbox := Finset.mem_product.mp hmem
      have ha := Finset.mem_Icc.mp hbox.1
      have hb := Finset.mem_Icc.mp hbox.2
      have hpos : (0 : ℝ) < ((p.1 ^ 3 + 2 * p.2 ^ 3 : ℕ) : ℝ) := by
        have : 1 ≤ p.1 ^ 3 + 2 * p.2 ^ 3 := by have := Nat.one_le_pow 3 p.1 ha.1; omega
        exact_mod_cast this
      have hle : ((p.1 ^ 3 + 2 * p.2 ^ 3 : ℕ) : ℝ) ≤ 3 * (N : ℝ) ^ 3 := by
        have h1 : p.1 ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left ha.2 3
        have h2 : p.2 ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hb.2 3
        exact_mod_cast (by omega : p.1 ^ 3 + 2 * p.2 ^ 3 ≤ 3 * N ^ 3)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      calc ArithmeticFunction.vonMangoldt (p.1 ^ 3 + 2 * p.2 ^ 3)
          ≤ Real.log ((p.1 ^ 3 + 2 * p.2 ^ 3 : ℕ) : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log (3 * (N : ℝ) ^ 3) := Real.log_le_log hpos hle
        _ = 3 * Real.log (N : ℝ) + Real.log 3 := by
            rw [Real.log_mul (by norm_num) (pow_pos hN_pos 3).ne', Real.log_pow]; ring
    have hstep1 : ∑ p ∈ PP, ArithmeticFunction.vonMangoldt (p.1 ^ 3 + 2 * p.2 ^ 3) ≤
        (PP.card : ℝ) * (3 * Real.log (N : ℝ) + Real.log 3) := by
      calc ∑ p ∈ PP, ArithmeticFunction.vonMangoldt (p.1 ^ 3 + 2 * p.2 ^ 3)
          ≤ ∑ _p ∈ PP, (3 * Real.log (N : ℝ) + Real.log 3) := Finset.sum_le_sum hlog_bound
        _ = (PP.card : ℝ) * (3 * Real.log (N : ℝ) + Real.log 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    -- Cover PP by:
    -- (1) small primes q <= L, exponent k in [2, Kmax]: exact value q^k
    -- (2) large primes q in [L+1, M]: divisibility q^2 | a^3 + 2*b^3
    let SmallSet := ((Finset.Icc 1 L) ×ˢ (Finset.Icc 2 Kmax)).biUnion (fun qk =>
      ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = qk.1 ^ qk.2))
    let LargeSet := ((Finset.Icc (L + 1) M).filter Nat.Prime).biUnion (fun q =>
      coprimeCubicDivSet N (q ^ 2))
    have hcover : PP ⊆ SmallSet ∪ LargeSet := by
      intro p hp
      have hp_pp : IsPrimePow (p.1 ^ 3 + 2 * p.2 ^ 3) := (Finset.mem_filter.mp hp).2
      have hp_C := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      have hp_not_prime : ¬ (p.1 ^ 3 + 2 * p.2 ^ 3).Prime := hp_C.2
      have hp_cop := Finset.mem_filter.mp hp_C.1
      have hbox := Finset.mem_product.mp hp_cop.1
      have ha := Finset.mem_Icc.mp hbox.1
      have hb := Finset.mem_Icc.mp hbox.2
      have hval_le : p.1 ^ 3 + 2 * p.2 ^ 3 ≤ 3 * N ^ 3 := by
        have h1 : p.1 ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left ha.2 3
        have h2 : p.2 ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hb.2 3
        omega
      rcases (isPrimePow_nat_iff _).mp hp_pp with ⟨q, k, hq_prime, hk_pos, hqk⟩
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        rw [hk1, pow_one] at hqk
        exact hp_not_prime (hqk ▸ hq_prime)
      have hk_le : k ≤ Kmax := by
        have h2k : 2 ^ k ≤ 3 * N ^ 3 := by
          calc 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq_prime.two_le k
            _ = p.1 ^ 3 + 2 * p.2 ^ 3 := hqk
            _ ≤ 3 * N ^ 3 := hval_le
        exact Nat.le_log_of_pow_le (by norm_num) h2k
      by_cases hqL : q ≤ L
      · apply Finset.mem_union_left
        rw [Finset.mem_biUnion]
        refine ⟨(q, k), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq_prime.pos, hqL⟩,
          Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨hp_cop.1, hqk.symm⟩
      · apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        have hq2_le : q ^ 2 ≤ 3 * N ^ 3 := by
          calc q ^ 2 ≤ q ^ k := Nat.pow_le_pow_right hq_prime.pos hk2
            _ = p.1 ^ 3 + 2 * p.2 ^ 3 := hqk
            _ ≤ 3 * N ^ 3 := hval_le
        have hqM : q ≤ M := Nat.le_sqrt.mpr (by rwa [← sq])
        refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hqM⟩, hq_prime⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨hp_C.1, ?_⟩
        rw [← hqk]
        exact pow_dvd_pow q hk2
    have hSmall_card : (SmallSet.card : ℝ) ≤ (L : ℝ) * ((Kmax + 1 : ℕ) : ℝ) * (N : ℝ) := by
      have h1 : SmallSet.card ≤
          ∑ qk ∈ (Finset.Icc 1 L) ×ˢ (Finset.Icc 2 Kmax),
            (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
              (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = qk.1 ^ qk.2)).card :=
        Finset.card_biUnion_le
      have h2 : (∑ qk ∈ (Finset.Icc 1 L) ×ˢ (Finset.Icc 2 Kmax),
            (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
              (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = qk.1 ^ qk.2)).card) ≤
          ((Finset.Icc 1 L) ×ˢ (Finset.Icc 2 Kmax)).card * N := by
        calc _ ≤ ∑ _qk ∈ (Finset.Icc 1 L) ×ˢ (Finset.Icc 2 Kmax), N :=
              Finset.sum_le_sum (fun qk _ => card_cubic_eq_le N (qk.1 ^ qk.2))
          _ = ((Finset.Icc 1 L) ×ˢ (Finset.Icc 2 Kmax)).card * N := by
              rw [Finset.sum_const, smul_eq_mul]
      have h3 : ((Finset.Icc 1 L) ×ˢ (Finset.Icc 2 Kmax)).card ≤ L * (Kmax + 1) := by
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
        have : Kmax + 1 - 2 ≤ Kmax + 1 := Nat.sub_le _ _
        exact Nat.mul_le_mul (by omega) this
      have hnat : SmallSet.card ≤ L * (Kmax + 1) * N :=
        le_trans h1 (le_trans h2 (Nat.mul_le_mul_right N h3))
      exact_mod_cast hnat
    have hLarge_card : (LargeSet.card : ℝ) ≤
        12 * (N : ℝ) ^ 2 / (L : ℝ) +
        72 * (N : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 3)) + 3 * (M : ℝ) := by
      have h1 : (LargeSet.card : ℝ) ≤
          ∑ q ∈ (Finset.Icc (L + 1) M).filter Nat.Prime,
            ((coprimeCubicDivSet N (q ^ 2)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hper : ∀ q ∈ (Finset.Icc (L + 1) M).filter Nat.Prime,
          ((coprimeCubicDivSet N (q ^ 2)).card : ℝ) ≤
            12 * (N : ℝ) ^ 2 / (q : ℝ) ^ 2 +
            24 * (N : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) + 3 := by
        intro q hq
        have hq_mem := Finset.mem_filter.mp hq
        have hq_prime : q.Prime := hq_mem.2
        have hq5 : 5 ≤ q := by have := (Finset.mem_Icc.mp hq_mem.1).1; omega
        have : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq_prime.ne_zero⟩
        rw [coprimeCubicDivSet_card_eq_sum N (q ^ 2), Nat.cast_sum]
        have hsum_r : ∑ r ∈ cubicCongRoots (q ^ 2),
            ((coprimeLatticeBoxSet N (q ^ 2) (r.val : ℤ)).card : ℝ) ≤
            ∑ _r ∈ cubicCongRoots (q ^ 2),
              (4 * (N : ℝ) ^ 2 / ((q ^ 2 : ℕ) : ℝ) +
               8 * (N : ℝ) / (((q ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) + 1) := by
          refine Finset.sum_le_sum (fun r hr => ?_)
          have hr_zero : r ^ 3 + 2 = 0 := (Finset.mem_filter.mp hr).2
          have hr_dvd : ((q ^ 2 : ℕ) : ℤ) ∣ (r.val : ℤ) ^ 3 + 2 := by
            apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ 2)).mp
            push_cast; rw [ZMod.natCast_zmod_val]; exact hr_zero
          have hsub : ((coprimeLatticeBoxSet N (q ^ 2) (r.val : ℤ)).card : ℝ) ≤
              ((latticeBoxSet N (q ^ 2) (r.val : ℤ)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          exact le_trans hsub (latticeBoxSet_card_le_rpow (pow_pos hq_prime.pos 2) hr_dvd)
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_r
        have hcard3 : ((cubicCongRoots (q ^ 2)).card : ℝ) ≤ 3 := by
          exact_mod_cast card_cubicCongRoots_prime_sq_le hq_prime hq5
        have hq2_rpow : (((q ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) = (q : ℝ) ^ ((2 : ℝ) / 3) := by
          push_cast
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
          norm_num
        have hcast2 : ((q ^ 2 : ℕ) : ℝ) = (q : ℝ) ^ 2 := by push_cast; rfl
        rw [hq2_rpow, hcast2] at hsum_r
        have hnn : 0 ≤ 4 * (N : ℝ) ^ 2 / (q : ℝ) ^ 2 +
            8 * (N : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) + 1 := by positivity
        calc ∑ r ∈ cubicCongRoots (q ^ 2),
              ((coprimeLatticeBoxSet N (q ^ 2) (r.val : ℤ)).card : ℝ)
            ≤ ((cubicCongRoots (q ^ 2)).card : ℝ) *
                (4 * (N : ℝ) ^ 2 / (q : ℝ) ^ 2 +
                 8 * (N : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) + 1) := hsum_r
          _ ≤ 3 * (4 * (N : ℝ) ^ 2 / (q : ℝ) ^ 2 +
                 8 * (N : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) + 1) :=
              mul_le_mul_of_nonneg_right hcard3 hnn
          _ = 12 * (N : ℝ) ^ 2 / (q : ℝ) ^ 2 +
              24 * (N : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) + 3 := by ring
      have h2 := Finset.sum_le_sum hper
      have h3 : ∑ q ∈ (Finset.Icc (L + 1) M).filter Nat.Prime,
            (12 * (N : ℝ) ^ 2 / (q : ℝ) ^ 2 +
             24 * (N : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) + 3) ≤
          ∑ q ∈ Finset.Icc (L + 1) M,
            (12 * (N : ℝ) ^ 2 / (q : ℝ) ^ 2 +
             24 * (N : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) + 3) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      conv_rhs at h3 => rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hA : ∑ q ∈ Finset.Icc (L + 1) M, 12 * (N : ℝ) ^ 2 / (q : ℝ) ^ 2 ≤
          12 * (N : ℝ) ^ 2 / (L : ℝ) := by
        have hpull : ∑ q ∈ Finset.Icc (L + 1) M, 12 * (N : ℝ) ^ 2 / (q : ℝ) ^ 2 =
            12 * (N : ℝ) ^ 2 * ∑ q ∈ Finset.Icc (L + 1) M, (1 : ℝ) / (q : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [hpull]
        have := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_ppr L M (by omega))
          (by positivity : (0 : ℝ) ≤ 12 * (N : ℝ) ^ 2)
        linarith [show 12 * (N : ℝ) ^ 2 * (1 / (L : ℝ)) = 12 * (N : ℝ) ^ 2 / (L : ℝ) by ring]
      have hB : ∑ q ∈ Finset.Icc (L + 1) M, 24 * (N : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) ≤
          72 * (N : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 3)) := by
        have hsub : Finset.Icc (L + 1) M ⊆ Finset.Icc 1 M := by
          intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
        have hpull : ∑ q ∈ Finset.Icc (L + 1) M, 24 * (N : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) =
            24 * (N : ℝ) * ∑ q ∈ Finset.Icc (L + 1) M, (1 : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [hpull]
        have hle1 : ∑ q ∈ Finset.Icc (L + 1) M, (1 : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) ≤
            ∑ q ∈ Finset.Icc 1 M, (1 : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        have hle2 := le_trans hle1 (sum_inv_rpow_two_thirds_le M)
        have := mul_le_mul_of_nonneg_left hle2 (by positivity : (0 : ℝ) ≤ 24 * (N : ℝ))
        linarith
      have hC : ∑ _q ∈ Finset.Icc (L + 1) M, (3 : ℝ) ≤ 3 * (M : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
        have hle : M + 1 - (L + 1) ≤ M := by omega
        have hleR : ((M + 1 - (L + 1) : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
        linarith
      linarith
    have hPP_card : (PP.card : ℝ) ≤ (SmallSet.card : ℝ) + (LargeSet.card : ℝ) := by
      have hnat : PP.card ≤ SmallSet.card + LargeSet.card :=
        le_trans (Finset.card_le_card hcover) (Finset.card_union_le SmallSet LargeSet)
      exact_mod_cast hnat
    have hlog_nn : 0 ≤ 3 * Real.log (N : ℝ) + Real.log 3 := by
      have h1 : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have h2 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      linarith
    have hmul := mul_le_mul_of_nonneg_right (le_trans hPP_card (add_le_add hSmall_card hLarge_card)) hlog_nn
    linarith

/-! ## Section 5: Main Asymptotic Reduction to vonMangoldtCubicSum N -/

/-- Auxiliary elementary growth lemma: for any C > 0 and eps > 0, there exists N₀ >= 3 such that
    for all N >= N₀, (log N)^4 <= eps * N^(1/2) (used to absorb all o(N^2) tails). -/
lemma log_pow_le_eps_rpow {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      C * (Real.log (N : ℝ)) ^ 4 ≤ ε * ((N : ℝ) ^ ((1 : ℝ) / 2)) := by
  -- Use Real.log x <= x^(1/16) * 16, so (log x)^4 <= 16^4 * x^(1/4),
  -- and C * 16^4 * x^(1/4) <= eps * x^(1/2) once x^(1/4) >= C * 16^4 / eps.
  have hlog_le : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 16 * x ^ ((1 : ℝ) / 16) := by
    intro x hx
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < x) ((1 : ℝ) / 16))
    rw [Real.log_rpow (by linarith : 0 < x)] at h1
    linarith
  obtain ⟨B, hB⟩ := exists_nat_gt ((C * (16 : ℝ) ^ 4 / ε) ^ 4)
  refine ⟨max 3 B, le_max_left _ _, fun N hN => ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hNB : B ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hpow4 : (Real.log (N : ℝ)) ^ 4 ≤ (16 : ℝ) ^ 4 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 := pow_le_pow_left₀ hlog_nn (hlog_le (N : ℝ) hN1) 4
    have h2 : (16 * (N : ℝ) ^ ((1 : ℝ) / 16)) ^ 4 =
        (16 : ℝ) ^ 4 * ((N : ℝ) ^ ((1 : ℝ) / 16)) ^ 4 := by ring
    have h3 : ((N : ℝ) ^ ((1 : ℝ) / 16)) ^ 4 = (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
    linarith
  have hN14 : C * (16 : ℝ) ^ 4 / ε ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have hNR : ((C * (16 : ℝ) ^ 4 / ε) ^ 4) ≤ (N : ℝ) :=
      le_trans hB.le (by exact_mod_cast hNB)
    have hnn : 0 ≤ C * (16 : ℝ) ^ 4 / ε := by positivity
    calc C * (16 : ℝ) ^ 4 / ε = ((C * (16 : ℝ) ^ 4 / ε) ^ 4) ^ ((1 : ℝ) / 4) := by
          conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
          norm_num
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hNR (by norm_num)
  have hmul : C * (16 : ℝ) ^ 4 * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ ε * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : C * (16 : ℝ) ^ 4 ≤ ε * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have := mul_le_mul_of_nonneg_left hN14 hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at this
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 4))
    have hadd : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    linarith [show ε * (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) =
      ε * (N : ℝ) ^ ((1 : ℝ) / 2) by rw [mul_assoc, hadd]]
  linarith [mul_le_mul_of_nonneg_left hpow4 hC, hmul]

set_option maxHeartbeats 400000 in
/-- Corollary: vonMangoldtCubicSum N - primeLogCubicSum N = o(N^2). -/
theorem vonMangoldtCubicSum_sub_primeLogCubicSum_littleO :
    ∀ δ : ℝ, 0 < δ →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |vonMangoldtCubicSum N - primeLogCubicSum N| ≤ δ * (N : ℝ) ^ 2 := by
  intro δ hδ
  -- Choose L = max 5 (floor (log N)^2).
  -- Each of the 4 terms inside (3*log N + log 3) * (...) is <= (δ / 4) * N^2 for large N.
  obtain ⟨N₁, hN₁_3, hN₁⟩ := log_pow_le_eps_rpow (C := 200) (ε := δ / 4) (by norm_num) (by positivity)
  obtain ⟨N₂, hN₂_3, hN₂⟩ := log_pow_le_eps_rpow (C := 1) (ε := δ / 100) (by norm_num) (by positivity)
  obtain ⟨N₃, hN₃_gt⟩ := exists_nat_gt (Real.exp (max 10 (200 / δ)))
  refine ⟨max (max N₁ N₂) (max 100 N₃), le_trans (by norm_num) (le_trans (le_max_left 100 N₃) (le_max_right _ _)),
    fun N hN => ?_⟩
  have hN100 : 100 ≤ N := le_trans (le_trans (le_max_left 100 N₃) (le_max_right _ _)) hN
  have hN3 : 3 ≤ N := by omega
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hN
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hN
  have hNN₃ : N₃ ≤ N := le_trans (le_trans (le_max_right 100 N₃) (le_max_right _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge : max 10 (200 / δ) ≤ Real.log (N : ℝ) := by
    have hlt : Real.exp (max 10 (200 / δ)) < (N : ℝ) :=
      lt_of_lt_of_le hN₃_gt (by exact_mod_cast hNN₃)
    exact (Real.le_log_iff_exp_le hN_pos).mpr hlt.le
  have hlogN_ge10 : 10 ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlogN_ge
  have hlogN_ge_inv : 200 / δ ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hlogN_ge
  let L : ℕ := Nat.floor ((Real.log (N : ℝ)) ^ 2)
  have hL_ge5 : 5 ≤ L := by
    have h100 : (100 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have hfl : 100 ≤ L := Nat.le_floor h100
    omega
  have hL_le : (L : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := Nat.floor_le (sq_nonneg _)
  have hL_ge : (Real.log (N : ℝ)) ^ 2 / 2 ≤ (L : ℝ) := by
    have h1 : (Real.log (N : ℝ)) ^ 2 - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
    nlinarith
  obtain ⟨hnn, hup⟩ := vonMangoldtCubicSum_sub_primeLogCubicSum_bounds hN3 hL_ge5
  rw [abs_of_nonneg hnn]
  -- Bound prefactor 3 * log N + log 3 <= 4 * log N.
  have hlog3_le : Real.log 3 ≤ 2 := by
    have : (3 : ℝ) ≤ Real.exp 2 := by
      have h2 := Real.add_one_le_exp (1 : ℝ)
      have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      rw [← Real.exp_nat_mul] at hsq
      norm_num at hsq; linarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
  have hpref : 3 * Real.log (N : ℝ) + Real.log 3 ≤ 4 * Real.log (N : ℝ) := by linarith
  -- Bound Nat.log 2 (3 * N^3) + 1 <= 10 * log N.
  have hKmax : ((Nat.log 2 (3 * N ^ 3) + 1 : ℕ) : ℝ) ≤ 10 * Real.log (N : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 (3 * N ^ 3)) ≤ (3 * N ^ 3 : ℕ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by positivity : 3 * N ^ 3 ≠ 0)
    have hlog2 : (Nat.log 2 (3 * N ^ 3) : ℝ) * Real.log 2 ≤ Real.log ((3 * N ^ 3 : ℕ) : ℝ) := by
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at this
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h2 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
        have := Real.exp_bound (x := (1 : ℝ) / 2) (n := 2) (by norm_num) (by norm_num)
        -- Simpler: exp(1/2)^2 = exp(1) <= 3 < 4 = 2^2.
        have he1 : Real.exp 1 ≤ 3 := by
          have := Real.exp_one_lt_d9
          linarith
        have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 ≤ 2 ^ 2 := by
          rw [sq, ← Real.exp_add]; norm_num; linarith
        nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr h2
    have hlog3N3 : Real.log ((3 * N ^ 3 : ℕ) : ℝ) ≤ 4 * Real.log (N : ℝ) := by
      push_cast
      rw [Real.log_mul (by norm_num) (pow_pos hN_pos 3).ne', Real.log_pow]
      norm_num; linarith
    have hhalf : (Nat.log 2 (3 * N ^ 3) : ℝ) * ((1 : ℝ) / 2) ≤
        (Nat.log 2 (3 * N ^ 3) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg _)
    push_cast
    linarith
  -- Bound M = sqrt(3 * N^3) <= 2 * N^(3/2) and M^(1/3) <= 2 * N^(1/2).
  have hM_le : (Nat.sqrt (3 * N ^ 3) : ℝ) ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 2) := by
    have hsq : (Nat.sqrt (3 * N ^ 3) : ℝ) ^ 2 ≤ 3 * (N : ℝ) ^ 3 := by
      have hnat : Nat.sqrt (3 * N ^ 3) * Nat.sqrt (3 * N ^ 3) ≤ 3 * N ^ 3 := Nat.sqrt_le _
      have hR : (Nat.sqrt (3 * N ^ 3) : ℝ) * (Nat.sqrt (3 * N ^ 3) : ℝ) ≤ 3 * (N : ℝ) ^ 3 := by
        exact_mod_cast hnat
      linarith [sq (Nat.sqrt (3 * N ^ 3) : ℝ)]
    have hrhs_sq : (2 * (N : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 4 * (N : ℝ) ^ 3 := by
      have h1 : ((N : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (N : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
      rw [mul_pow, h1]; norm_num
    nlinarith [pow_pos hN_pos 3, Nat.cast_nonneg (α := ℝ) (Nat.sqrt (3 * N ^ 3)),
      Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 2)]
  have hM13_le : ((Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3)) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    calc ((Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3))
        ≤ (2 * (N : ℝ) ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hM_le (by norm_num)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * ((N : ℝ) ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 3) :=
          Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN_pos.le _)
      _ ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
          have h213 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
            calc (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          have hN12 : ((N : ℝ) ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 3) = (N : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_mul hN_pos.le]; norm_num
          rw [hN12]
          exact mul_le_mul_of_nonneg_right h213 (Real.rpow_nonneg hN_pos.le _)
  -- Now bound each of the 4 terms multiplied by 4 * log N:
  have hN_split : (N : ℝ) ^ ((3 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_add hN_pos]; norm_num
  have hN_sqrt_le : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) := by
    calc (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  -- Term 1: 4*log N * L * (Kmax+1) * N <= 40 * (log N)^4 * N <= (δ/4) * N^2.
  have hT1 : 4 * Real.log (N : ℝ) * ((L : ℝ) * ((Nat.log 2 (3 * N ^ 3) + 1 : ℕ) : ℝ) * (N : ℝ)) ≤
      (δ / 4) * (N : ℝ) ^ 2 := by
    have h1 : 4 * Real.log (N : ℝ) * ((L : ℝ) * ((Nat.log 2 (3 * N ^ 3) + 1 : ℕ) : ℝ) * (N : ℝ)) ≤
        40 * (Real.log (N : ℝ)) ^ 4 * (N : ℝ) := by
      have hLK : (L : ℝ) * ((Nat.log 2 (3 * N ^ 3) + 1 : ℕ) : ℝ) ≤ 10 * (Real.log (N : ℝ)) ^ 3 := by
        have := mul_le_mul hL_le hKmax (Nat.cast_nonneg _) (sq_nonneg _)
        linarith [show (Real.log (N : ℝ)) ^ 2 * (10 * Real.log (N : ℝ)) =
          10 * (Real.log (N : ℝ)) ^ 3 by ring]
      have hmul := mul_le_mul_of_nonneg_left hLK (by positivity : (0 : ℝ) ≤ 4 * Real.log (N : ℝ))
      have hmulN := mul_le_mul_of_nonneg_right hmul hN_pos.le
      linarith [show 4 * Real.log (N : ℝ) * (10 * (Real.log (N : ℝ)) ^ 3) * (N : ℝ) =
        40 * (Real.log (N : ℝ)) ^ 4 * (N : ℝ) by ring]
    have h2 : 40 * (Real.log (N : ℝ)) ^ 4 ≤ (δ / 4) * (N : ℝ) := by
      have h := hN₁ N hNN₁
      nlinarith [pow_nonneg (by linarith : 0 ≤ Real.log (N : ℝ)) 4]
    have h3 := mul_le_mul_of_nonneg_right h2 hN_pos.le
    linarith [sq (N : ℝ)]
  -- Term 2: 4*log N * (12 * N^2 / L) <= 96 * N^2 / log N <= (δ / 2) * N^2.
  have hT2 : 4 * Real.log (N : ℝ) * (12 * (N : ℝ) ^ 2 / (L : ℝ)) ≤ (δ / 2) * (N : ℝ) ^ 2 := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have h1 : 4 * Real.log (N : ℝ) * (12 * (N : ℝ) ^ 2 / (L : ℝ)) ≤
        96 * (N : ℝ) ^ 2 / Real.log (N : ℝ) := by
      rw [mul_div_assoc', div_le_div_iff₀ hL_pos (by linarith)]
      nlinarith [sq_nonneg (N : ℝ)]
    have h2 : 96 * (N : ℝ) ^ 2 / Real.log (N : ℝ) ≤ (δ / 2) * (N : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have hmul : 200 ≤ Real.log (N : ℝ) * δ := (div_le_iff₀ hδ).mp hlogN_ge_inv
      nlinarith [sq_nonneg (N : ℝ)]
    exact le_trans h1 h2
  -- Term 3 + Term 4: 4*log N * (72 * N * M^(1/3) + 3 * M) <= 600 * log N * N^(3/2) <= (δ/4) * N^2.
  have hT34 : 4 * Real.log (N : ℝ) *
      (72 * (N : ℝ) * ((Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3)) +
       3 * (Nat.sqrt (3 * N ^ 3) : ℝ)) ≤ (δ / 4) * (N : ℝ) ^ 2 := by
    have hN32 : (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) ^ ((3 : ℝ) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]; norm_num
    have h1 : 72 * (N : ℝ) * ((Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3)) +
        3 * (Nat.sqrt (3 * N ^ 3) : ℝ) ≤ 150 * (N : ℝ) ^ ((3 : ℝ) / 2) := by
      have ha : 72 * (N : ℝ) * ((Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3)) ≤
          144 * (N : ℝ) ^ ((3 : ℝ) / 2) := by
        have := mul_le_mul_of_nonneg_left hM13_le (by positivity : (0 : ℝ) ≤ 72 * (N : ℝ))
        linarith [show 72 * (N : ℝ) * (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) =
          144 * ((N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2)) by ring, hN32]
      linarith
    have h2 : 4 * Real.log (N : ℝ) * (150 * (N : ℝ) ^ ((3 : ℝ) / 2)) ≤ (δ / 4) * (N : ℝ) ^ 2 := by
      have h3 : 600 * Real.log (N : ℝ) ≤ (δ / 4) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
        have h2' := hN₂ N hNN₂
        have h1000 : 1000 * Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := by
          have hcub : (10 : ℝ) ^ 3 ≤ (Real.log (N : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by norm_num) hlogN_ge10 3
          have hmul := mul_le_mul_of_nonneg_right hcub (by linarith : 0 ≤ Real.log (N : ℝ))
          linarith [show (10 : ℝ) ^ 3 * Real.log (N : ℝ) = 1000 * Real.log (N : ℝ) by ring,
            show (Real.log (N : ℝ)) ^ 3 * Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ 4 by ring]
        linarith
      have hmul := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 2))
      linarith [show (δ / 4) * (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((3 : ℝ) / 2) =
        (δ / 4) * (N : ℝ) ^ 2 by rw [mul_assoc, mul_comm ((N : ℝ) ^ ((1 : ℝ) / 2)), hN_split],
        show 600 * Real.log (N : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 2) =
        4 * Real.log (N : ℝ) * (150 * (N : ℝ) ^ ((3 : ℝ) / 2)) by ring]
    exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
  have hcomb := mul_le_mul_of_nonneg_right hpref
    (by positivity : 0 ≤ (L : ℝ) * ((Nat.log 2 (3 * N ^ 3) + 1 : ℕ) : ℝ) * (N : ℝ) +
      12 * (N : ℝ) ^ 2 / (L : ℝ) +
      72 * (N : ℝ) * ((Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3)) +
      3 * (Nat.sqrt (3 * N ^ 3) : ℝ))
  linarith

set_option maxHeartbeats 400000 in
/-- Main Reduction Theorem: if vonMangoldtCubicSum N = (sigma_0 + o(1)) * N^2 with sigma_0 > 0,
    then primePairCount N = (sigma_0 + o(1)) * N^2 / (3 * log N) (Part 1 of Heath-Brown 2001). -/
theorem part1_of_vonMangoldt_asymptotic {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hasymp : ∀ δ : ℝ, 0 < δ →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |vonMangoldtCubicSum N - σ₀ * (N : ℝ) ^ 2| ≤ δ * (N : ℝ) ^ 2) :
    ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |primePairCount N - σ₀ * (N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))| ≤
          ε * (N : ℝ) ^ 2 / Real.log (N : ℝ) := by
  intro ε hε
  -- Set δ = min (ε / 2) (σ₀ / 2) so S_P(N) = (σ₀ ± ε) * N^2.
  set δ : ℝ := min (ε / 2) (σ₀ / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨N₁, _, hN₁⟩ := hasymp (δ / 2) (by positivity)
  obtain ⟨N₂, _, hN₂⟩ := vonMangoldtCubicSum_sub_primeLogCubicSum_littleO (δ / 2) (by positivity)
  -- Choose M_th = max 20 (40 * (σ₀ + ε + 1) / ε) and N₃ > exp(M_th^2) so
  -- log N >= M_th^2 >= M_th and log(2 * log N) <= 3 * (log N) / M_th.
  set M_th : ℝ := max 20 (40 * (σ₀ + ε + 1) / ε)
  have hM_ge20 : 20 ≤ M_th := le_max_left _ _
  have hM_ge_eps : 40 * (σ₀ + ε + 1) / ε ≤ M_th := le_max_right _ _
  have hM_pos : 0 < M_th := by linarith
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (Real.exp (M_th ^ 2))
  refine ⟨max (max N₁ N₂) (max 1000 N₃),
    le_trans (by norm_num) (le_trans (le_max_left 1000 N₃) (le_max_right _ _)), fun N hN => ?_⟩
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hN
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hN
  have hNN₃ : N₃ ≤ N := le_trans (le_trans (le_max_right 1000 N₃) (le_max_right _ _)) hN
  have hN1000 : 1000 ≤ N := le_trans (le_trans (le_max_left 1000 N₃) (le_max_right _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge_sq : M_th ^ 2 ≤ Real.log (N : ℝ) := by
    have hlt : Real.exp (M_th ^ 2) < (N : ℝ) :=
      lt_of_lt_of_le hN₃ (by exact_mod_cast hNN₃)
    exact (Real.le_log_iff_exp_le hN_pos).mpr hlt.le
  have hlogN_ge_M : M_th ≤ Real.log (N : ℝ) := by nlinarith
  have hlogN_ge20 : 20 ≤ Real.log (N : ℝ) := le_trans hM_ge20 hlogN_ge_M
  have hlogN_ge_eps : 40 * (σ₀ + ε + 1) / ε ≤ Real.log (N : ℝ) := le_trans hM_ge_eps hlogN_ge_M
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  -- Hence |primeLogCubicSum N - σ₀ * N^2| <= δ * N^2.
  have hSP : |primeLogCubicSum N - σ₀ * (N : ℝ) ^ 2| ≤ δ * (N : ℝ) ^ 2 := by
    have h1 := hN₁ N hNN₁
    have h2 := hN₂ N hNN₂
    have htri : |primeLogCubicSum N - σ₀ * (N : ℝ) ^ 2| ≤
        |vonMangoldtCubicSum N - σ₀ * (N : ℝ) ^ 2| +
        |vonMangoldtCubicSum N - primeLogCubicSum N| := by
      have heq : primeLogCubicSum N - σ₀ * (N : ℝ) ^ 2 =
          (vonMangoldtCubicSum N - σ₀ * (N : ℝ) ^ 2) -
          (vonMangoldtCubicSum N - primeLogCubicSum N) := by ring
      rw [heq]
      exact abs_sub _ _
    linarith
  have hSP_lo : (σ₀ - δ) * (N : ℝ) ^ 2 ≤ primeLogCubicSum N := by
    have := (abs_le.mp hSP).1; linarith
  have hSP_hi : primeLogCubicSum N ≤ (σ₀ + δ) * (N : ℝ) ^ 2 := by
    have := (abs_le.mp hSP).2; linarith
  have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le_sig : δ ≤ σ₀ / 2 := min_le_right _ _
  have hlog3_le2 : Real.log 3 ≤ 2 := by
    have : (3 : ℝ) ≤ Real.exp 2 := by
      have h2 := Real.add_one_le_exp (1 : ℝ)
      have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; linarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
  -- Lower bound on primePairCount N - σ₀ * N^2 / (3 * log N):
  have hlow : σ₀ * (N : ℝ) ^ 2 / (3 * Real.log (N : ℝ)) - ε * (N : ℝ) ^ 2 / Real.log (N : ℝ) ≤
      primePairCount N := by
    have h1 := primePairCount_ge_div_log (N := N) (by omega)
    have hden_pos : 0 < 3 * Real.log (N : ℝ) + Real.log 3 := by
      have : 0 < Real.log 3 := Real.log_pos (by norm_num)
      linarith
    have h2 : (σ₀ - δ) * (N : ℝ) ^ 2 / (3 * Real.log (N : ℝ) + Real.log 3) ≤
        primeLogCubicSum N / (3 * Real.log (N : ℝ) + Real.log 3) :=
      div_le_div_of_nonneg_right hSP_lo hden_pos.le
    -- Compare (σ₀ - δ) / (3*log N + log 3) >= (σ₀ - 3*ε) / (3*log N).
    have h3 : (σ₀ - 3 * ε) * (N : ℝ) ^ 2 / (3 * Real.log (N : ℝ)) ≤
        (σ₀ - δ) * (N : ℝ) ^ 2 / (3 * Real.log (N : ℝ) + Real.log 3) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have hlog_eps : 40 * (σ₀ + ε + 1) ≤ Real.log (N : ℝ) * ε := (div_le_iff₀ hε).mp hlogN_ge_eps
      have hcoeff : (σ₀ - 3 * ε) * (3 * Real.log (N : ℝ) + Real.log 3) ≤
          (σ₀ - δ) * (3 * Real.log (N : ℝ)) := by
        have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
        nlinarith
      have := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (N : ℝ))
      linarith
    have h4 : σ₀ * (N : ℝ) ^ 2 / (3 * Real.log (N : ℝ)) - ε * (N : ℝ) ^ 2 / Real.log (N : ℝ) =
        (σ₀ - 3 * ε) * (N : ℝ) ^ 2 / (3 * Real.log (N : ℝ)) := by
      field_simp [hlogN_pos.ne']
    linarith
  -- Upper bound on primePairCount N - σ₀ * N^2 / (3 * log N):
  -- Choose K = floor(N / log N).
  let K : ℕ := Nat.floor ((N : ℝ) / Real.log (N : ℝ))
  have hN_div_ge : 4 ≤ (N : ℝ) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlogN_pos]
    have hlog_le_N : Real.log (N : ℝ) ≤ (N : ℝ) / 4 := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (N : ℝ) / 100)
      rw [Real.log_div hN_pos.ne' (by norm_num)] at h1
      have hlog100 : Real.log 100 ≤ 5 := by
        have : (100 : ℝ) ≤ Real.exp 5 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h5 : (2 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he 5
          -- Wait: 2^5 = 32 < 100, use 2.5 <= exp 1: 1 + 1 + 1/2 = 2.5 <= exp 1, 2.5^5 = 97.65,
          -- even better: exp 1 >= 2.718 via Real.exp_one_gt_d9!
          have he1 : (27 : ℝ) / 10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h5' : ((27 : ℝ) / 10) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
          rw [← Real.exp_nat_mul] at h5'; norm_num at h5'; linarith
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
      have hN100R : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
      linarith
    linarith
  have hK2 : 2 ≤ K := by
    have : 4 ≤ K := Nat.le_floor hN_div_ge
    omega
  have hK_le : (K : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) := Nat.floor_le (by positivity)
  have hK_ge : (N : ℝ) / (2 * Real.log (N : ℝ)) ≤ (K : ℝ) := by
    have h1 : (N : ℝ) / Real.log (N : ℝ) - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (1 : ℝ) ≤ (N : ℝ) / (2 * Real.log (N : ℝ)) := by
      have := hN_div_ge; linarith [show (N : ℝ) / (2 * Real.log (N : ℝ)) =
        ((N : ℝ) / Real.log (N : ℝ)) / 2 by ring]
    linarith [show (N : ℝ) / Real.log (N : ℝ) = 2 * ((N : ℝ) / (2 * Real.log (N : ℝ))) by ring]
  have hlogK_ge : Real.log (N : ℝ) - Real.log (2 * Real.log (N : ℝ)) ≤ Real.log (K : ℝ) := by
    have hpos : 0 < (N : ℝ) / (2 * Real.log (N : ℝ)) := by positivity
    calc Real.log (N : ℝ) - Real.log (2 * Real.log (N : ℝ))
        = Real.log ((N : ℝ) / (2 * Real.log (N : ℝ))) :=
          (Real.log_div hN_pos.ne' (by positivity)).symm
      _ ≤ Real.log (K : ℝ) := Real.log_le_log hpos hK_ge
  -- Bound log(2 * log N) <= 3 * (log N) / M_th, hence log K >= (1 - 3 / M_th) * log N.
  have hlog2x_le : Real.log (2 * Real.log (N : ℝ)) ≤ 3 * Real.log (N : ℝ) / M_th := by
    set y : ℝ := Real.sqrt (2 * Real.log (N : ℝ))
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (by linarith)
    have hy_sq : y ^ 2 = 2 * Real.log (N : ℝ) := Real.sq_sqrt (by linarith)
    have hlogy : Real.log (2 * Real.log (N : ℝ)) ≤ 2 * y := by
      have h1 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
      have h2 : Real.log (2 * Real.log (N : ℝ)) = 2 * Real.log y := by
        rw [← hy_sq, Real.log_pow]; ring
      linarith
    have h2y_le : 2 * y ≤ 3 * Real.log (N : ℝ) / M_th := by
      rw [le_div_iff₀ hM_pos]
      have hsq_le : (2 * y * M_th) ^ 2 ≤ (3 * Real.log (N : ℝ)) ^ 2 := by
        have hlhs : (2 * y * M_th) ^ 2 = 4 * y ^ 2 * M_th ^ 2 := by ring
        rw [hlhs, hy_sq]
        nlinarith [hlogN_ge_sq, hlogN_pos]
      nlinarith [mul_pos hy_pos hM_pos, hlogN_pos]
    exact le_trans hlogy h2y_le
  have hhigh : primePairCount N ≤
      σ₀ * (N : ℝ) ^ 2 / (3 * Real.log (N : ℝ)) + ε * (N : ℝ) ^ 2 / Real.log (N : ℝ) := by
    have h1 := primePairCount_le_sq_add_div_log (N := N) hK2
    have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
    have hKsq : (K : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le 2
      rwa [div_pow] at this
    have hKsq_eps : (K : ℝ) ^ 2 ≤ (ε / 4) * (N : ℝ) ^ 2 / Real.log (N : ℝ) := by
      have hinv : 1 / Real.log (N : ℝ) ≤ ε / 4 := by
        rw [div_le_iff₀ hlogN_pos]
        have hmul : 40 * (σ₀ + ε + 1) ≤ Real.log (N : ℝ) * ε := (div_le_iff₀ hε).mp hlogN_ge_eps
        nlinarith
      calc (K : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := hKsq
        _ = (1 / Real.log (N : ℝ)) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) := by ring
        _ ≤ (ε / 4) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = (ε / 4) * (N : ℝ) ^ 2 / Real.log (N : ℝ) := by ring
    have hdiv_hi : primeLogCubicSum N / (3 * Real.log (K : ℝ)) ≤
        (σ₀ + δ) * (N : ℝ) ^ 2 / (3 * Real.log (K : ℝ)) :=
      div_le_div_of_nonneg_right hSP_hi (by positivity)
    have hdiv_cmp : (σ₀ + δ) * (N : ℝ) ^ 2 / (3 * Real.log (K : ℝ)) ≤
        (σ₀ + 9 * ε / 4) * (N : ℝ) ^ 2 / (3 * Real.log (N : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hlogK_low : Real.log (N : ℝ) * (1 - 3 / M_th) ≤ Real.log (K : ℝ) := by
        have : Real.log (N : ℝ) * (1 - 3 / M_th) =
            Real.log (N : ℝ) - 3 * Real.log (N : ℝ) / M_th := by ring
        linarith
      have hM_eps : 40 * (σ₀ + ε + 1) ≤ M_th * ε := (div_le_iff₀ hε).mp hM_ge_eps
      have h3M : 3 * (σ₀ + 9 * ε / 4) / M_th ≤ ε / 4 := by
        rw [div_le_iff₀ hM_pos]
        linarith
      have hcoeff : (σ₀ + δ) * Real.log (N : ℝ) ≤ (σ₀ + 9 * ε / 4) * Real.log (K : ℝ) := by
        have hstep1 : (σ₀ + δ) ≤ (σ₀ + 9 * ε / 4) * (1 - 3 / M_th) := by
          have : (σ₀ + 9 * ε / 4) * (1 - 3 / M_th) =
              σ₀ + 9 * ε / 4 - 3 * (σ₀ + 9 * ε / 4) / M_th := by ring
          linarith
        have hstep2 := mul_le_mul_of_nonneg_right hstep1 hlogN_pos.le
        have hstep3 := mul_le_mul_of_nonneg_left hlogK_low (by positivity : 0 ≤ σ₀ + 9 * ε / 4)
        linarith
      have h3coeff := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ 3 * (N : ℝ) ^ 2)
      linarith
    have hsum_eq : (ε / 4) * (N : ℝ) ^ 2 / Real.log (N : ℝ) +
        (σ₀ + 9 * ε / 4) * (N : ℝ) ^ 2 / (3 * Real.log (N : ℝ)) =
        σ₀ * (N : ℝ) ^ 2 / (3 * Real.log (N : ℝ)) + ε * (N : ℝ) ^ 2 / Real.log (N : ℝ) := by
      field_simp [hlogN_pos.ne']
      ring
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end HeathBrown2001
