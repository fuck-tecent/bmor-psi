import Conjectures.Goldbach.KcTargetThm13Polylog.Comparison
import Conjectures.Goldbach.KcTargetThm13Polylog.Mass

/- Counting, prime-power loss and seven-factor extraction are adapted from
   adnxuic’s KcTargetThm113Powers at ad2e3d36e3e9bc50a7807587162a6765911a4312. -/
namespace GoldbachPolylog
open GoldbachPowers113

private abbrev SevenPrimeRepresentation (N : ℕ) : Prop :=
  ∃ (p q : ℕ) (r : Fin 7 → ℕ),
    Nat.Prime p ∧ Nat.Prime q ∧ (∀ i : Fin 7, Nat.Prime (r i)) ∧ Function.Injective r ∧
    (∏ i : Fin 7, (r i : ℝ)) ≤ (Real.log (N : ℝ)) ^ (768639200 : ℝ) ∧
    N = p + (∏ i : Fin 7, r i) * q

private theorem seven_factors (a : ℕ) (hs : Squarefree a) (hc : a.primeFactors.card = 7) :
    ∃ r : Fin 7 → ℕ, (∀ i, Nat.Prime (r i)) ∧ Function.Injective r ∧
      (∏ i, r i) = a := by
  classical
  let e : Fin 7 ≃ ↥a.primeFactors := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
  refine ⟨fun i => (e i : ℕ), fun i => Nat.prime_of_mem_primeFactors (e i).property,
    Subtype.val_injective.comp e.injective, ?_⟩
  calc
    (∏ i, (e i : ℕ)) = ∏ u : ↥a.primeFactors, (u : ℕ) :=
      e.prod_comp fun u => (u : ℕ)
    _ = ∏ u ∈ a.primeFactors, u := Finset.prod_coe_sort a.primeFactors id
    _ = a := Nat.prod_primeFactors_of_squarefree hs

private theorem of_positive_weighted_count (N : ℕ) (A : Finset ℕ) (x y : ℝ)
    (hs : ∀ a ∈ A, Squarefree a) (hc : ∀ a ∈ A, a.primeFactors.card = 7)
    (hb : ∀ a ∈ A, (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (768639200 : ℝ))
    (hpos : 0 < ∑ a ∈ A, ∑ p ∈ (Finset.Icc 1 N).filter (fun p =>
      Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧
      Nat.Prime ((N - p) / a)), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) :
    ∃ (p q : ℕ) (r : Fin 7 → ℕ), Nat.Prime p ∧ Nat.Prime q ∧
      (∀ i, Nat.Prime (r i)) ∧ Function.Injective r ∧
      (∏ i, (r i : ℝ)) ≤ (Real.log (N : ℝ)) ^ (768639200 : ℝ) ∧
      N = p + (∏ i, r i) * q := by
  classical
  obtain ⟨a, ha, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  obtain ⟨p, hp, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨hpI, hp', _, _, hd, hq⟩ := Finset.mem_filter.mp hp
  obtain ⟨r, hr, hi, hprod⟩ := seven_factors a (hs a ha) (hc a ha)
  refine ⟨p, (N - p) / a, r, hp', hq, hr, hi, ?_, ?_⟩
  · rw [← Nat.cast_prod, hprod]
    exact hb a ha
  · rw [hprod, Nat.mul_div_cancel' hd, Nat.add_sub_of_le (Finset.mem_Icc.mp hpI).2]

-- Seven upper endpoints in the geometric sequence of prime ranges.
private theorem seven_range_exponent :
    (∑ i : Fin 7, 2 * (7 : ℝ) ^ (i : ℕ) * (2800 : ℝ)) ≤ 768639200 := by
  norm_num [Fin.sum_univ_succ, Fin.val_succ]

private theorem seven_range_product_bound {L B : ℝ} (hL : 1 ≤ L)
    (hB : B ≤ 2800) (r : Fin 7 → ℕ)
    (hr : ∀ i, (r i : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) :
    (∏ i, (r i : ℝ)) ≤ L ^ (768639200 : ℝ) := by
  calc
    _ ≤ ∏ i : Fin 7, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hr i)
    _ = L ^ (∑ i : Fin 7, 2 * (7 : ℝ) ^ (i : ℕ) * B) := by
      rw [Real.rpow_sum_of_pos (by linarith : 0 < L)]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hL
      refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) seven_range_exponent
      exact mul_le_mul_of_nonneg_left hB (by positivity)

private theorem range_lt_of_index_lt {L B : ℝ} (hL : 1 < L) (hB : 0 < B)
    {i j : Fin 7} (hij : i < j) :
    L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) < L ^ ((7 : ℝ) ^ (j : ℕ) * B) := by
  apply (Real.rpow_lt_rpow_left_iff hL).2
  apply mul_lt_mul_of_pos_right _ hB
  have hi : (i : ℕ) + 1 ≤ (j : ℕ) := hij
  calc
    2 * (7 : ℝ) ^ (i : ℕ) < (7 : ℝ) ^ ((i : ℕ) + 1) := by
      rw [pow_succ]
      linarith [show 0 < (7 : ℝ) ^ (i : ℕ) by positivity]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hi

-- Each marked band contributes one factor; no factor can occur in two bands.
private theorem multiplier_bound_of_marked_factors {N a : ℕ} {B : ℝ}
    (hL : 1 < Real.log (N : ℝ)) (hB : 0 < B) (hBmax : B ≤ 2800)
    (hs : Squarefree a) (hc : a.primeFactors.card = 7)
    (marks : ∀ i : Fin 7, ∃ p ∈ a.primeFactors,
      (Real.log (N : ℝ)) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (p : ℝ) ∧
      (p : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) :
    (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (768639200 : ℝ) := by
  classical
  choose r hmem hlo hhi using marks
  have hmono : StrictMono r := by
    intro i j hij
    exact_mod_cast (hhi i).trans_lt ((range_lt_of_index_lt hL hB hij).trans (hlo j))
  let e : Fin 7 ↪ ℕ := ⟨r, hmono.injective⟩
  have he : Finset.univ.map e = a.primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
      exact hmem i
    · simp [hc]
  have hprod : (∏ i : Fin 7, r i) = a := by
    have H := Nat.prod_primeFactors_of_squarefree hs
    rw [← he, Finset.prod_map] at H
    simpa [e] using H
  have bound := seven_range_product_bound hL.le hBmax r hhi
  rwa [← Nat.cast_prod, hprod] at bound

private noncomputable def twinFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

private theorem twinProduct_pos : 0 < ∏' p : ℕ, twinFactor p := by
  let f (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
  have hf : Summable f := by
    have major := (Real.summable_one_div_nat_add_rpow (-1) 2).2 (by norm_num)
    refine Summable.of_nonneg_of_le ?_ ?_ major
    · intro p
      unfold f
      split_ifs <;> positivity
    · intro p
      simp only [Real.rpow_two, sq_abs, ← sub_eq_add_neg]
      unfold f
      split_ifs <;> first | exact le_rfl | positivity
  have hfactor (p : ℕ) : twinFactor p = 1 + -f p := by
    simp only [twinFactor, f]
    split_ifs <;> ring
  have hpos (p : ℕ) : 0 < twinFactor p := by
    unfold twinFactor
    split_ifs with h
    · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h.2
      have hsq : 1 < ((p : ℝ) - 1) ^ 2 := by nlinarith
      exact sub_pos.mpr ((div_lt_one (by linarith)).2 hsq)
    · norm_num
  rw [← Real.rexp_tsum_eq_tprod hpos]
  · exact Real.exp_pos _
  · simpa only [hfactor] using Real.summable_log_one_add_of_summable hf.neg

private noncomputable def singularSeries (N : ℕ) : ℝ :=
  2 * (∏' p : ℕ, twinFactor p) *
    ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)

private theorem singularSeries_pos (N : ℕ) : 0 < singularSeries N := by
  unfold singularSeries
  refine mul_pos (mul_pos (by norm_num) twinProduct_pos) (Finset.prod_pos fun p hp => ?_)
  have h : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact div_pos (by linarith) (by linarith)

private def band (N : ℕ) (i : Fin 7) (p : ℕ) : Prop :=
  p.Prime ∧ ¬p ∣ N ∧
    (Real.log (N : ℝ)) ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * (2800 : ℝ)) < (p : ℝ) ∧
    (p : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * (2800 : ℝ))

private noncomputable def markedPrimes (N : ℕ) (i : Fin 7) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (band N i)

private noncomputable def family (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun a =>
    Squarefree a ∧ a.primeFactors.card = 7 ∧
    ∀ i : Fin 7, (a.primeFactors.filter (· ∈ markedPrimes N i)).card = 1

private noncomputable def count (N : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ family N, ∑ p ∈ (Finset.Icc 1 N).filter (fun p =>
    Nat.Prime p ∧ (N : ℝ) / 4 ≤ p ∧ (p : ℝ) ≤ 3 * N / 4 ∧ a ∣ (N - p) ∧
      Nat.Prime ((N - p) / a)),
      Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)

private theorem family_bound {N a : ℕ} (hL : 1 < Real.log (N : ℝ))
    (ha : a ∈ family N) : (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (768639200 : ℝ) := by
  classical
  obtain ⟨_, hs, hc, marks⟩ := Finset.mem_filter.mp ha
  apply multiplier_bound_of_marked_factors (B := (2800 : ℝ)) hL
    (by norm_num) le_rfl hs hc
  intro i
  have hcard := marks i
  obtain ⟨p, hp⟩ := Finset.card_pos.mp
    (show 0 < (a.primeFactors.filter (· ∈ markedPrimes N i)).card by omega)
  obtain ⟨hp, hm⟩ := Finset.mem_filter.mp hp
  have hb : band N i p := (Finset.mem_filter.mp hm).2
  exact ⟨p, hp, by simpa only [Real.rpow_natCast] using hb.2.2⟩

private theorem marked_eq {N : ℕ} (hL : 0<Real.log (N:ℝ)) (i : Fin 7) :
    markedPrimes N i = KcThm26.markSet N 7 (markLam2800 N) i := by
  classical
  let L := Real.log (N:ℝ)
  have lo : Real.exp (markLam2800 N (i.val+1)) = L^((7:ℝ)^((i.val:ℕ):ℝ)*(2800:ℝ)) := by
    rw [Real.rpow_natCast,Real.rpow_def_of_pos hL]
    simp only [markLam2800,Nat.add_sub_cancel]
    congr 1; ring
  have hi : Real.exp (2*markLam2800 N (i.val+1)) = L^(2*(7:ℝ)^((i.val:ℕ):ℝ)*(2800:ℝ)) := by
    rw [Real.rpow_natCast,Real.rpow_def_of_pos hL]
    simp only [markLam2800,Nat.add_sub_cancel]
    congr 1; ring
  ext p
  simp only [markedPrimes,Finset.mem_filter,band,KcThm26.markSet,lo,hi,L]

private theorem family_mem {N a : ℕ} (hL : 0<Real.log (N:ℝ)) :
    a ∈ family N ↔ (1≤a ∧ a≤N) ∧ KcThm26.InA N 7 (markLam2800 N) a := by
  classical
  simp only [family,Finset.mem_filter,Finset.mem_Icc,KcThm26.InA,marked_eq hL]

private theorem family_coprime {N a : ℕ} (hL : 1<Real.log (N:ℝ)) (ha : a∈family N) : a.Coprime N := by
  classical
  obtain ⟨ha0,_,hc,marks⟩ := Finset.mem_filter.mp ha
  have hall (i : Fin 7) : ∃ p ∈ a.primeFactors, band N i p := by
    have hi := marks i
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<(a.primeFactors.filter (· ∈ markedPrimes N i)).card by omega)
    have h := Finset.mem_filter.mp hp
    exact ⟨p,h.1,(Finset.mem_filter.mp h.2).2⟩
  choose r hmem hr using hall
  have rmono : StrictMono r := by
    intro i j hij
    have h := range_lt_of_index_lt hL (by norm_num : (0:ℝ)<2800) hij
    simp only [band,Real.rpow_natCast] at hr
    exact_mod_cast ((hr i).2.2.2.trans_lt (h.trans (hr j).2.2.1))
  let e : Fin 7 ↪ ℕ := ⟨r,rmono.injective⟩
  have he : Finset.univ.map e = a.primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
      exact hmem i
    · simp [hc]
  apply Nat.coprime_of_dvd
  intro p hp hpa hpN
  have he' : p∈a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpa,by have := (Finset.mem_Icc.mp ha0).1; omega⟩
  rw [←he] at he'
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he'
  exact (hr i).2.1 hpN

private theorem representation_of_count_pos (N : ℕ) (hL : 1 < Real.log (N : ℝ))
    (hcount : 0 < count N) : SevenPrimeRepresentation N := by
  classical
  apply of_positive_weighted_count N (family N) ((N : ℝ) / 4) (3 * (N : ℝ) / 4) _ _ _ hcount
  · intro a ha
    exact (Finset.mem_filter.mp ha).2.1
  · intro a ha
    exact (Finset.mem_filter.mp ha).2.2.1
  · exact fun a ha => family_bound hL ha


open Finset Filter

private noncomputable abbrev mang (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n

private noncomputable def badMang (n : ℕ) : ℝ :=
  if n.Prime then 0 else mang n

private theorem badMang_nonneg (n : ℕ) : 0 ≤ badMang n := by
  unfold badMang
  split_ifs <;> first | exact le_rfl | exact ArithmeticFunction.vonMangoldt_nonneg

private theorem badMang_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 0 N, badMang n ≤ 2 * Real.sqrt N * Real.log N := by
  have h1 := Chebyshev.psi_sub_theta_eq_sum_not_prime (N : ℝ)
  have h2 := Chebyshev.psi_sub_theta_le (x := (N : ℝ)) (by exact_mod_cast hN)
  rw [Nat.floor_natCast] at h1
  have hd : Icc 0 N = insert 0 (Ioc 0 N) := by ext n; simp
  rw [hd, Finset.sum_insert (by simp)]
  simp only [badMang, Nat.not_prime_zero, ↓reduceIte, ArithmeticFunction.map_zero, zero_add]
  simp_rw [← ite_not (Nat.Prime _) (mang _) 0]
  rw [← Finset.sum_filter]
  linarith

private theorem mang_le_log_of_le {n N : ℕ} (hne : n ≤ N) (hN : 1 ≤ N) :
    mang n ≤ Real.log N := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using Real.log_nonneg (by exact_mod_cast hN : 1 ≤ (N : ℝ))
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hne))

private theorem mang_pair_le {p q N : ℕ} (hN : 1 ≤ N) (hp : p ≤ N) (hq : q ≤ N) :
    mang p * mang q ≤
      (if p.Prime ∧ q.Prime then Real.log p * Real.log q else 0) +
      Real.log N * badMang p + Real.log N * badMang q := by
  have hl := Real.log_nonneg (by exact_mod_cast hN : 1 ≤ (N : ℝ))
  have h₁ := mul_le_mul_of_nonneg_left (mang_le_log_of_le hq hN)
    (ArithmeticFunction.vonMangoldt_nonneg (n := p))
  have h₂ := mul_le_mul_of_nonneg_right (mang_le_log_of_le hp hN)
    (ArithmeticFunction.vonMangoldt_nonneg (n := q))
  by_cases a : p.Prime <;> by_cases b : q.Prime
  · simp [a, b, badMang, mang, ArithmeticFunction.vonMangoldt_apply_prime]
  · simpa [a, b, badMang] using h₂
  · simpa [a, b, badMang, mul_comm] using h₁
  · have := mul_nonneg hl (ArithmeticFunction.vonMangoldt_nonneg (n := q))
    simp only [badMang, a, b, false_and, ↓reduceIte, zero_add]
    linarith [mul_comm (mang p) (Real.log N)]

private theorem prime_power_loss (N a : ℕ) (hN : 1 ≤ N) (I : Finset ℕ)
    (hI : ∀ p ∈ I, p ≤ N ∧ a ∣ (N-p)) :
    ∑ p ∈ I, mang p * mang ((N-p)/a) ≤
      (∑ p ∈ I.filter (fun p => p.Prime ∧ ((N-p)/a).Prime),
        Real.log p * Real.log ((N-p)/a : ℕ)) + 4 * Real.sqrt N * (Real.log N)^2 := by
  classical
  let q (p : ℕ) := (N-p)/a
  have hq (p : ℕ) : q p ≤ N := (Nat.div_le_self ..).trans (Nat.sub_le ..)
  have inj : Set.InjOn q ↑I := by
    intro p hp t ht he
    have hp' := hI p hp
    have ht' := hI t ht
    have he' := congrArg (fun x : ℕ => x * a) he
    simp only [q, Nat.div_mul_cancel hp'.2, Nat.div_mul_cancel ht'.2] at he'
    omega
  have sum_bound (J : Finset ℕ) (hJ : ∀ p ∈ J, p ≤ N) :
      ∑ p ∈ J, badMang p ≤ 2 * Real.sqrt N * Real.log N :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun p hp => Finset.mem_Icc.mpr ⟨Nat.zero_le _, hJ p hp⟩)
      (fun p _ _ => badMang_nonneg p)).trans (badMang_sum_le N hN)
  have hs := sum_bound I (fun p hp => (hI p hp).1)
  have ht := sum_bound (I.image q) (by
    intro t ht
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht
    exact hq p)
  rw [Finset.sum_image inj] at ht
  have H := Finset.sum_le_sum (s := I)
    (fun p hp => mang_pair_le hN (hI p hp).1 (hq p))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at H
  have hl := Real.log_nonneg (by exact_mod_cast hN : 1 ≤ (N : ℝ))
  change _ ≤ (∑ p ∈ I.filter (fun p => p.Prime ∧ (q p).Prime),
    Real.log p * Real.log (q p)) + _
  linarith [mul_le_mul_of_nonneg_left hs hl, mul_le_mul_of_nonneg_left ht hl]


private noncomputable def multiplierMass (N : ℕ) : ℝ :=
  ∑ a ∈ family N, singularSeries N *
    (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (a : ℝ)

private noncomputable def centered (N a : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (fun p => (N : ℝ)/4 ≤ p ∧ (p : ℝ) ≤ 3*N/4 ∧ a ∣ N-p)

private noncomputable def mangCount (N : ℕ) : ℝ :=
  ∑ a ∈ family N, ∑ p ∈ centered N a, mang p * mang ((N-p)/a)

private theorem total_prime_power_loss (N : ℕ) (hN : 1 ≤ N) :
    mangCount N ≤ count N + (family N).card * (4 * Real.sqrt N * (Real.log N)^2) := by
  classical
  have one (a : ℕ) := prime_power_loss N a hN (centered N a) (fun p hp =>
    ⟨(mem_Icc.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2.2.2⟩)
  have H := sum_le_sum (s := family N) (fun a _ => one a)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at H
  unfold mangCount count
  convert H using 2
  apply sum_congr rfl
  intro a _
  congr 1
  ext p
  simp [centered, and_comm, and_left_comm, and_assoc]

private theorem mass_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c ≤ multiplierMass N := by
  let C : ℝ := 2 * ∏' p : ℕ, twinFactor p
  have hC : 0 < C := mul_pos (by norm_num) twinProduct_pos
  have hS (N : ℕ) : C ≤ singularSeries N := by
    change C ≤ C * _
    apply le_mul_of_one_le_right hC.le
    have ones : (∏ _p ∈ N.primeFactors.filter (2 < ·), (1:ℝ)) = 1 := by simp
    apply ones.symm.le.trans
    refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun p hp => ?_)
    have h : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact (one_le_div (by linarith)).2 (by linarith)
  let k : ℝ := (7/8) * (Real.log 2)^7
  have hk : 0 < k := mul_pos (by norm_num) (pow_pos (Real.log_pos (by norm_num)) _)
  refine ⟨k*C, mul_pos hk hC, ?_⟩
  obtain ⟨T, hT⟩ := GoldbachPolylog.SevenMass.seven_mass_ratio
  filter_upwards [eventually_ge_atTop T] with N hN
  have h : 1 - 1 / 8 ≤ multiplierMass N / ((Real.log 2)^7 * singularSeries N) := by
    simpa [multiplierMass, family, markedPrimes, band] using (hT N hN _ (singularSeries_pos N)).1
  have hd := mul_pos (pow_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) 7) (singularSeries_pos N)
  have h' := (le_div_iff₀ hd).mp h
  calc k*C ≤ k*singularSeries N := mul_le_mul_of_nonneg_left (hS N) hk.le
       _ ≤ multiplierMass N := by dsimp [k]; linarith

private theorem negligible_prime_power_loss (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (family N).card * (4 * Real.sqrt N * (Real.log N)^2) ≤ ε*N := by
  have hε' : 0 < ε / 4 := by linarith
  have bound := (isLittleO_log_rpow_rpow_atTop (768639202 : ℝ)
    (show (0 : ℝ) < 1/2 by norm_num)).bound hε'
  have hlog : ∀ᶠ N : ℕ in atTop, 1 < Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually bound, hlog,
    eventually_ge_atTop (1:ℕ)] with N h hL hN
  have hV : (family N).card ≤ ⌊(Real.log (N:ℝ))^(768639200:ℝ)⌋₊ := by
    have hs : family N ⊆ Icc 1 ⌊(Real.log (N:ℝ))^(768639200:ℝ)⌋₊ := by
      intro a ha
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ha).1).1, Nat.le_floor (family_bound hL ha)⟩
    simpa using card_le_card hs
  have hc : ((family N).card : ℝ) ≤ (Real.log (N:ℝ))^(768639200:ℝ) :=
    (show ((family N).card : ℝ) ≤ (⌊_⌋₊ : ℕ) by exact_mod_cast hV).trans
      (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
  have hN0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hr := Real.sq_sqrt hN0
  have hm : (Real.log (N:ℝ))^(768639202:ℝ) ≤ (ε/4) * Real.sqrt N := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (N:ℝ)) _),
      abs_of_nonneg (Real.rpow_nonneg hN0 _), Real.sqrt_eq_rpow] using h
  have hsum : (Real.log (N:ℝ))^(768639200:ℝ) * (Real.log (N:ℝ))^2 =
      (Real.log (N:ℝ))^(768639202:ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_add (by linarith : 0 < Real.log (N:ℝ))]
    norm_num
  calc
    _ ≤ (Real.log (N:ℝ))^(768639200:ℝ) * (4 * Real.sqrt N * (Real.log N)^2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (4 * Real.sqrt N) * (Real.log (N:ℝ))^(768639202:ℝ) := by rw [← hsum]; ring
    _ ≤ (4 * Real.sqrt N) * ((ε/4) * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = ε*N := by linear_combination ε * hr

private theorem count_pos_of_mang_lower
    (H : ∃ T : ℕ, ∀ N ≥ T, Even N →
      (N:ℝ)/4 * multiplierMass N ≤ mangCount N) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      0 < count N := by
  obtain ⟨T, hT⟩ := H
  obtain ⟨c, hc, hmass⟩ := mass_lower
  have hLoss := negligible_prime_power_loss (c/8) (by linarith)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (1:ℕ), hmass, hLoss] with N hT' hN hm hl
  intro he
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ (N:ℝ)/4 by positivity)
  have H' := hT N hT' he
  nlinarith [total_prime_power_loss N hN, mul_pos hc hpos]

private noncomputable def localFactor (N a : ℕ) : ℝ :=
  singularSeries N * ∏ p ∈ a.primeFactors, ((p:ℝ)-1) / ((p:ℝ)-2)

private noncomputable def primeMain (N : ℕ) : ℝ :=
  ∑ a ∈ family N, localFactor N a *
    (Chebyshev.theta (3 * ((N:ℝ)/(4*a))) - Chebyshev.theta ((N:ℝ)/(4*a)))

/-- The undistorted prime sum in Proposition 10.4 is uniform in all seven marks. -/
private theorem primeMain_lower : ∀ᶠ N : ℕ in atTop,
    (3/8:ℝ) * N * multiplierMass N ≤ primeMain N := by
  classical
  have ht := Chebyshev.tendsto_theta_div_atTop
  have h₁ := ht.eventually (lt_mem_nhds (by norm_num : (7/8:ℝ) < 1))
  have h₂ := ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 9/8))
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (h₁.and h₂)
  have hpow := (isLittleO_log_rpow_rpow_atTop (768639200:ℝ)
    (show (0:ℝ) < 1/2 by norm_num)).bound zero_lt_one
  have hs := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (4 * max 1 Y)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hpow, hs, hlog] with N hp hs hL
  change 1 < Real.log (N:ℝ) at hL
  change 4 * max 1 Y ≤ Real.sqrt N at hs
  have hNN := Nat.cast_nonneg (α := ℝ) N
  have hsize : (Real.log (N:ℝ))^(768639200:ℝ) ≤ Real.sqrt N := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (N:ℝ)) _),
      abs_of_nonneg (Real.rpow_nonneg hNN _), one_mul, Real.sqrt_eq_rpow] using hp
  unfold primeMain multiplierMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have hapos : (0:ℝ) < a := by
    have := (mem_Icc.mp (mem_filter.mp ha).1).1
    exact_mod_cast (by omega : 0 < a)
  have ha' := (family_bound hL ha).trans hsize
  let x := (N:ℝ)/(4*a)
  have hx : max 1 Y ≤ x := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 4*a)).2
    have hmx : (0:ℝ) ≤ max 1 Y := le_trans zero_le_one (le_max_left ..)
    have h1 := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg N)
    have h2 := mul_le_mul_of_nonneg_left ha' hmx
    nlinarith [Real.sq_sqrt hNN]
  have hx' : Y ≤ x := (le_max_right ..).trans hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_left ..).trans hx)
  have h₃ := (lt_div_iff₀ (show 0 < 3*x by positivity)).mp (hY (3*x) (by linarith)).1
  have h₄ := (div_lt_iff₀ hxpos).mp (hY x hx').2
  have hdiff : 3 / 2 * x ≤ Chebyshev.theta (3*x) - Chebyshev.theta x := by linarith
  have hloc : 0 ≤ localFactor N a := by
    unfold localFactor
    refine mul_nonneg (singularSeries_pos N).le (prod_nonneg fun p hpp => ?_)
    have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpp).two_le
    exact div_nonneg (by linarith) (by linarith)
  calc _ = localFactor N a * (3/2*x) := by dsimp [localFactor, x]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hdiff hloc

private theorem mang_lower_of_comparison
    (H : ∃ T : ℕ, ∀ N ≥ T, Even N →
      primeMain N - mangCount N ≤ (N:ℝ)/8 * multiplierMass N) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      (N:ℝ)/4 * multiplierMass N ≤ mangCount N := by
  obtain ⟨T, hT⟩ := H
  apply eventually_atTop.mp
  filter_upwards [primeMain_lower, eventually_ge_atTop T] with N hm hN
  intro he
  linarith [hT N hN he]

private theorem repr_of_count_pos
    (H : ∃ T : ℕ, ∀ N ≥ T, Even N →
      0 < count N) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      SevenPrimeRepresentation N := by
  obtain ⟨T, hT⟩ := H
  refine ⟨max T (⌈Real.exp 2⌉₊ + 1), ?_⟩
  intro N hN he
  have hceil : ⌈Real.exp 2⌉₊ + 1 ≤ N := (le_max_right ..).trans hN
  have hpos : 0 < N := by omega
  have hlog : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    apply (Real.le_log_iff_exp_le (by exact_mod_cast hpos)).2
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp 2⌉₊ ≤ N))
  exact representation_of_count_pos N (by linarith)
    (hT N ((le_max_left ..).trans hN) he)

open GoldbachPreparation.VaughanClosure

private theorem powers_comparison_of_seven_moment (hmo : GoldbachPowers113.sevenMoment2800) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      primeMain N-mangCount N ≤ (N:ℝ)/8 * multiplierMass N := by
  classical
  have grows := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop 1
  have hmem : ∀ᶠ N : ℕ in atTop, ∀ a, a∈family N ↔
      (1≤a ∧ a≤N) ∧ KcThm26.InA N 7 (markLam2800 N) a := by
    filter_upwards [grows] with N hl
    exact fun _ => family_mem (lt_trans zero_lt_one hl)
  have hf : ∀ᶠ N : ℕ in atTop, ∀ a∈family N, 0<a ∧ a.Coprime N ∧
      (a:ℝ)≤(Real.log N)^(6300000000:ℝ) := by
    filter_upwards [grows] with N hl
    intro a hm
    exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1,family_coprime hl hm,
      (family_bound hl hm).trans (Real.rpow_le_rpow_of_exponent_le hl.le (by norm_num))⟩
  have identities : ∀ᶠ N : ℕ in atTop, Even N →
      finiteMain N (family N) = primeMain N ∧ massWeight N (family N) = multiplierMass N := by
    filter_upwards [hf,eventually_ge_atTop (2:ℕ)] with N hs hN
    intro he
    have eq a (hm : a∈family N) :
        KcOmegaTargetModmV2.PrincipalMuPhi.S0 (N*a) = localFactor N a :=
      KcOmegaTargetModmV2.PrincipalRoughBounds.S0_mul_coprime hN he (hs a hm).1 (hs a hm).2.1
    exact ⟨Finset.sum_congr rfl (fun a hm => by rw [eq a hm]),
      Finset.sum_congr rfl (fun a hm => by rw [eq a hm]; rfl)⟩
  obtain ⟨c,hc,hm⟩ := mass_lower
  have positive : ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop, Even N → c ≤ massWeight N (family N) := by
    refine ⟨c,hc,?_⟩
    filter_upwards [hm,identities] with N hN ei
    intro he; rw [(ei he).2]; exact hN
  obtain ⟨T,h⟩ := GoldbachPolylog.seven_comparison hmo family hmem hf positive
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop T,identities] with N hn ei
  intro he
  have e := h N hn he
  rw [(ei he).1,(ei he).2] at e
  exact e


theorem seven_repr : ∃ T : ℕ, ∀ N ≥ T, Even N →
    ∃ (p q : ℕ) (r : Fin 7 → ℕ),
    Nat.Prime p ∧ Nat.Prime q ∧ (∀ i : Fin 7, Nat.Prime (r i)) ∧ Function.Injective r ∧
    (∏ i : Fin 7, (r i : ℝ)) ≤ (Real.log (N : ℝ)) ^ (768639200 : ℝ) ∧
    N = p + (∏ i : Fin 7, r i) * q := by
  apply repr_of_count_pos
  apply count_pos_of_mang_lower
  apply mang_lower_of_comparison
  exact powers_comparison_of_seven_moment GoldbachAppendixC.seven_moment2800


end GoldbachPolylog

theorem Conjectures.Goldbach.KcTargetThm13Polylog : ((∃ β₀ : ℝ, β₀ ≤ 93 / 100 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
  ∃ (p q : ℕ) (r : Fin 7 → ℕ),
    Nat.Prime p ∧ Nat.Prime q ∧ (∀ i : Fin 7, Nat.Prime (r i)) ∧ Function.Injective r ∧
    (∏ i : Fin 7, (r i : ℝ)) ≤ (Real.log (N : ℝ)) ^ (768639200 : ℝ) ∧
    N = p + (∏ i : Fin 7, r i) * q) := by
  intro _
  exact GoldbachPolylog.seven_repr
