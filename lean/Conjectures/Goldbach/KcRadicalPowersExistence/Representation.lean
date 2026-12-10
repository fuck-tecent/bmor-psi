import Conjectures.Goldbach.KcRadicalPowersExistence.Mass
/- The seven marked prime bands, main term, and prime-power error estimates
are adapted from KcTargetThm113Powers (9d7c8165), Apache-2.0. -/
namespace GoldbachEight
open GoldbachPowers113 GoldbachPreparation.VaughanEndpoint
open Finset Filter
abbrev EightRep (N : ℕ) := ∃ p q a : ℕ, p.Prime ∧ q.Prime ∧
    (∃ ps : Finset ℕ, ps.card = 8 ∧ (∀ r ∈ ps, Nat.Prime r) ∧ a = ps.prod id) ∧
    (a:ℝ) ≤ (Real.log (N:ℝ))^(6300000001:ℝ) ∧ p+a*q=N

-- Seven upper endpoints in the geometric sequence of prime ranges.
private theorem seven_range_exponent :
    (∑ i : Fin 7, 2 * (7 : ℝ) ^ (i : ℕ) * (22776 + 1 / 4 : ℝ)) ≤ 6300000000 := by
  norm_num [Fin.sum_univ_succ, Fin.val_succ]

private theorem seven_range_product_bound {L B : ℝ} (hL : 1 ≤ L)
    (hB : B ≤ 22776 + 1 / 4) (r : Fin 7 → ℕ)
    (hr : ∀ i, (r i : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) :
    (∏ i, (r i : ℝ)) ≤ L ^ (6300000000 : ℝ) := by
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
    (hL : 1 < Real.log (N : ℝ)) (hB : 0 < B) (hBmax : B ≤ 22776 + 1 / 4)
    (hs : Squarefree a) (hc : a.primeFactors.card = 7)
    (marks : ∀ i : Fin 7, ∃ p ∈ a.primeFactors,
      (Real.log (N : ℝ)) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (p : ℝ) ∧
      (p : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) :
    (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ) := by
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
    (Real.log (N : ℝ)) ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * (22776 + 1 / 4 : ℝ)) < (p : ℝ) ∧
    (p : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * (22776 + 1 / 4 : ℝ))

private noncomputable def markedPrimes (N : ℕ) (i : Fin 7) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (band N i)

private noncomputable def family (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun a =>
    Squarefree a ∧ a.primeFactors.card = 7 ∧
    ∀ i : Fin 7, (a.primeFactors.filter (· ∈ markedPrimes N i)).card = 1

private theorem family_bound {N a : ℕ} (hL : 1 < Real.log (N : ℝ))
    (ha : a ∈ family N) : (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ) := by
  classical
  obtain ⟨_, hs, hc, marks⟩ := Finset.mem_filter.mp ha
  apply multiplier_bound_of_marked_factors (B := (22776 + 1 / 4 : ℝ)) hL
    (by norm_num) le_rfl hs hc
  intro i
  have hcard := marks i
  obtain ⟨p, hp⟩ := Finset.card_pos.mp
    (show 0 < (a.primeFactors.filter (· ∈ markedPrimes N i)).card by omega)
  obtain ⟨hp, hm⟩ := Finset.mem_filter.mp hp
  have hb : band N i p := (Finset.mem_filter.mp hm).2
  exact ⟨p, hp, by simpa only [Real.rpow_natCast] using hb.2.2⟩

private theorem marked_eq {N : ℕ} (hL : 0<Real.log (N:ℝ)) (i : Fin 7) :
    markedPrimes N i = KcThm26.markSet N 7 (markLam N) i := by
  classical
  let L := Real.log (N:ℝ)
  have lo : Real.exp (markLam N (i.val+1)) = L^((7:ℝ)^((i.val:ℕ):ℝ)*(22776+1/4:ℝ)) := by
    rw [Real.rpow_natCast,Real.rpow_def_of_pos hL]
    simp only [markLam,Nat.add_sub_cancel]
    congr 1; ring
  have hi : Real.exp (2*markLam N (i.val+1)) = L^(2*(7:ℝ)^((i.val:ℕ):ℝ)*(22776+1/4:ℝ)) := by
    rw [Real.rpow_natCast,Real.rpow_def_of_pos hL]
    simp only [markLam,Nat.add_sub_cancel]
    congr 1; ring
  ext p
  simp only [markedPrimes,Finset.mem_filter,band,KcThm26.markSet,lo,hi,L]

private theorem family_mem {N a : ℕ} (hL : 0<Real.log (N:ℝ)) :
    a ∈ family N ↔ (1≤a ∧ a≤N) ∧ KcThm26.InA N 7 (markLam N) a := by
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
    have h := range_lt_of_index_lt hL (by norm_num : (0:ℝ)<22776+1/4) hij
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


private noncomputable def sfam (N : ℕ) := scaledFamily (family N)

private theorem scaled_pos {a N : ℕ} (ha : a ∈ sfam N) : 0 < a := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  have := (mem_Icc.mp (mem_filter.mp hb).1).1
  change 0 < b*3
  omega

private theorem scaled_bound {a N : ℕ} (hl : 3 ≤ Real.log (N:ℝ)) (ha : a ∈ sfam N) :
    (a:ℝ) ≤ (Real.log (N:ℝ))^(6300000001:ℝ) := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  have hp : 0 < Real.log (N:ℝ) := by linarith
  change ((b*3:ℕ):ℝ) ≤ _
  push_cast
  rw [show (6300000001:ℝ)=6300000000+1 by norm_num,Real.rpow_add hp,Real.rpow_one]
  exact mul_le_mul (family_bound (by linarith) hb) hl (by norm_num) (Real.rpow_nonneg hp.le _)

private theorem scaled_coprime {a N : ℕ} (hl : 1 < Real.log (N:ℝ)) (h3 : Nat.Coprime 3 N)
    (ha : a ∈ sfam N) : a.Coprime N := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  exact (family_coprime hl hb).mul_left h3
private theorem no_three {N a : ℕ} (hL : 1<Real.log (N:ℝ)) (h3 : 3 ≤ Real.log (N:ℝ)) (ha : a∈family N) : ¬3 ∣ a := by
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
    have h := range_lt_of_index_lt hL (by norm_num : (0:ℝ)<22776+1/4) hij
    simp only [band,Real.rpow_natCast] at hr
    exact_mod_cast ((hr i).2.2.2.trans_lt (h.trans (hr j).2.2.1))
  let e : Fin 7 ↪ ℕ := ⟨r,rmono.injective⟩
  have he : Finset.univ.map e = a.primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
      exact hmem i
    · simp [hc]

  intro hd
  have hp : 3∈a.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,hd,by have := (Finset.mem_Icc.mp ha0).1; omega⟩
  rw [← he] at hp
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hp
  change r i = 3 at hi
  have hh := (hr i).2.2.1
  rw [hi] at hh
  have e₁ : (1:ℝ) ≤ (7:ℝ)^((i:ℕ):ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
  have e₂ : (1:ℝ) ≤ (7:ℝ)^((i:ℕ):ℝ)*(22776+1/4:ℝ) := by nlinarith
  have lower := Real.rpow_le_rpow_of_exponent_le hL.le e₂
  rw [Real.rpow_one] at lower
  exact (not_lt_of_ge h3) (lower.trans_lt hh)
private noncomputable def count (N : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ sfam N, ∑ p ∈ (Finset.Icc 1 N).filter (fun p =>
    Nat.Prime p ∧ (N : ℝ) / 4 ≤ p ∧ (p : ℝ) ≤ 3 * N / 4 ∧ a ∣ (N - p) ∧
      Nat.Prime ((N - p) / a)),
      Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)


private theorem representation_of_count_pos (N : ℕ) (hl : 3 ≤ Real.log (N:ℝ))
    (hc : 0 < count N) : EightRep N := by
  classical
  obtain ⟨a,ha,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc.ne'
  obtain ⟨p,hp,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  obtain ⟨hI,pr,_,_,hd,hq⟩ := mem_filter.mp hp
  have bound := scaled_bound hl ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  obtain ⟨hbI,hs,hcard,_⟩ := mem_filter.mp hb
  have h3 : 3 ∉ b.primeFactors := fun h => no_three (by linarith) hl hb (Nat.dvd_of_mem_primeFactors h)
  refine ⟨p,(N-p)/(b*3),b*3,pr,hq,⟨insert 3 b.primeFactors,by simp [h3,hcard],?_,?_⟩,bound,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|h
    · decide
    · exact Nat.prime_of_mem_primeFactors h
  · rw [prod_insert h3]
    simpa [Nat.prod_primeFactors_of_squarefree hs,mul_comm]
  · rw [Nat.mul_div_cancel' hd,Nat.add_sub_of_le (mem_Icc.mp hI).2]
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


private noncomputable def baseMass (N : ℕ) : ℝ :=
  ∑ a ∈ family N, singularSeries N *
    (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (a : ℝ)

private theorem base_mass_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c ≤ baseMass N := by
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
  obtain ⟨T, hT⟩ := SevenMass.seven_mass_ratio
  filter_upwards [eventually_ge_atTop T] with N hN
  have h : 1 - 1 / 8 ≤ baseMass N / ((Real.log 2)^7 * singularSeries N) := by
    simpa [baseMass, family, markedPrimes, band] using (hT N hN _ (singularSeries_pos N)).1
  have hd := mul_pos (pow_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) 7) (singularSeries_pos N)
  have h' := (le_div_iff₀ hd).mp h
  calc k*C ≤ k*singularSeries N := mul_le_mul_of_nonneg_left (hS N) hk.le
       _ ≤ baseMass N := by dsimp [k]; linarith

private noncomputable def multiplierMass (N : ℕ) : ℝ :=
  ∑ a ∈ sfam N, singularSeries N *
    (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (a : ℝ)


private theorem mass_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c ≤ multiplierMass N := by
  classical
  obtain ⟨c,hc,hbase⟩ := base_mass_lower
  refine ⟨(2/3:ℝ)*c,by positivity,?_⟩
  have gr := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 3
  filter_upwards [hbase,gr] with N hm hl
  change 3 ≤ Real.log (N:ℝ) at hl
  apply (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤2/3)).trans
  unfold baseMass multiplierMass sfam scaledFamily
  rw [Finset.mul_sum,Finset.sum_image (by intro x _ y _ h; change x*3=y*3 at h; omega)]
  apply Finset.sum_le_sum
  intro b hb
  have bp : b ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp hb).1).1; omega
  have hn : 3 ∉ b.primeFactors := fun h => no_three (by linarith) hl hb (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul bp (by decide : (3:ℕ)≠0),Nat.prime_three.primeFactors,
    Finset.union_comm,Finset.singleton_union,Finset.prod_insert hn]
  push_cast
  norm_num
  apply le_of_eq
  ring
private noncomputable def centered (N a : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (fun p => (N : ℝ)/4 ≤ p ∧ (p : ℝ) ≤ 3*N/4 ∧ a ∣ N-p)

private noncomputable def mangCount (N : ℕ) : ℝ :=
  ∑ a ∈ sfam N, ∑ p ∈ centered N a, mang p * mang ((N-p)/a)

private theorem total_prime_power_loss (N : ℕ) (hN : 1 ≤ N) :
    mangCount N ≤ count N + (sfam N).card * (4 * Real.sqrt N * (Real.log N)^2) := by
  classical
  have one (a : ℕ) := prime_power_loss N a hN (centered N a) (fun p hp =>
    ⟨(mem_Icc.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2.2.2⟩)
  have H := sum_le_sum (s := sfam N) (fun a _ => one a)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at H
  unfold mangCount count
  convert H using 2
  apply sum_congr rfl
  intro a _
  congr 1
  ext p
  simp [centered, and_comm, and_left_comm, and_assoc]

private theorem negligible_prime_power_loss (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (sfam N).card * (4 * Real.sqrt N * (Real.log N)^2) ≤ ε*N := by
  have hε' : 0 < ε / 4 := by linarith
  have bound := (isLittleO_log_rpow_rpow_atTop (6300000003 : ℝ)
    (show (0 : ℝ) < 1/2 by norm_num)).bound hε'
  have hlog : ∀ᶠ N : ℕ in atTop, 3 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3
  filter_upwards [tendsto_natCast_atTop_atTop.eventually bound, hlog,
    eventually_ge_atTop (1:ℕ)] with N h hL hN
  have hV : (sfam N).card ≤ ⌊(Real.log (N:ℝ))^(6300000001:ℝ)⌋₊ := by
    have hs : sfam N ⊆ Icc 1 ⌊(Real.log (N:ℝ))^(6300000001:ℝ)⌋₊ := by
      intro a ha
      exact mem_Icc.mpr ⟨scaled_pos ha, Nat.le_floor (scaled_bound hL ha)⟩
    simpa using card_le_card hs
  have hc : ((sfam N).card : ℝ) ≤ (Real.log (N:ℝ))^(6300000001:ℝ) :=
    (show ((sfam N).card : ℝ) ≤ (⌊_⌋₊ : ℕ) by exact_mod_cast hV).trans
      (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
  have hN0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hr := Real.sq_sqrt hN0
  have hm : (Real.log (N:ℝ))^(6300000003:ℝ) ≤ (ε/4) * Real.sqrt N := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (N:ℝ)) _),
      abs_of_nonneg (Real.rpow_nonneg hN0 _), Real.sqrt_eq_rpow] using h
  have hsum : (Real.log (N:ℝ))^(6300000001:ℝ) * (Real.log (N:ℝ))^2 =
      (Real.log (N:ℝ))^(6300000003:ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_add (by linarith : 0 < Real.log (N:ℝ))]
    norm_num
  calc
    _ ≤ (Real.log (N:ℝ))^(6300000001:ℝ) * (4 * Real.sqrt N * (Real.log N)^2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (4 * Real.sqrt N) * (Real.log (N:ℝ))^(6300000003:ℝ) := by rw [← hsum]; ring
    _ ≤ (4 * Real.sqrt N) * ((ε/4) * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = ε*N := by linear_combination ε * hr

private theorem count_pos_of_mang_lower
    (H : ∃ T : ℕ, ∀ N ≥ T, Even N →
      (Nat.Coprime 3 N ∧ ((N.primeFactors.prod id:ℕ):ℝ) ≤ Real.log N) →
      (N:ℝ)/4 * multiplierMass N ≤ mangCount N) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      (Nat.Coprime 3 N ∧ ((N.primeFactors.prod id:ℕ):ℝ) ≤ Real.log N) → 0 < count N := by
  obtain ⟨T, hT⟩ := H
  obtain ⟨c, hc, hmass⟩ := mass_lower
  have hLoss := negligible_prime_power_loss (c/8) (by linarith)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (1:ℕ), hmass, hLoss] with N hT' hN hm hl
  intro he hr
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ (N:ℝ)/4 by positivity)
  have H' := hT N hT' he hr
  nlinarith [total_prime_power_loss N hN, mul_pos hc hpos]

private noncomputable def localFactor (N a : ℕ) : ℝ :=
  singularSeries N * ∏ p ∈ a.primeFactors, ((p:ℝ)-1) / ((p:ℝ)-2)

private noncomputable def primeMain (N : ℕ) : ℝ :=
  ∑ a ∈ sfam N, localFactor N a *
    (Chebyshev.theta (3 * ((N:ℝ)/(4*a))) - Chebyshev.theta ((N:ℝ)/(4*a)))

/-- The undistorted prime sum in Proposition 10.4 is uniform in all seven marks. -/
private theorem primeMain_lower : ∀ᶠ N : ℕ in atTop,
    (3/8:ℝ) * N * multiplierMass N ≤ primeMain N := by
  classical
  have ht := Chebyshev.tendsto_theta_div_atTop
  have h₁ := ht.eventually (lt_mem_nhds (by norm_num : (7/8:ℝ) < 1))
  have h₂ := ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 9/8))
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (h₁.and h₂)
  have hpow := (isLittleO_log_rpow_rpow_atTop (6300000001:ℝ)
    (show (0:ℝ) < 1/2 by norm_num)).bound zero_lt_one
  have hs := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (4 * max 1 Y)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hpow, hs, hlog] with N hp hs hL
  change 3 ≤ Real.log (N:ℝ) at hL
  change 4 * max 1 Y ≤ Real.sqrt N at hs
  have hNN := Nat.cast_nonneg (α := ℝ) N
  have hsize : (Real.log (N:ℝ))^(6300000001:ℝ) ≤ Real.sqrt N := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (N:ℝ)) _),
      abs_of_nonneg (Real.rpow_nonneg hNN _), one_mul, Real.sqrt_eq_rpow] using hp
  unfold primeMain multiplierMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have hapos : (0:ℝ) < a := by
    have := scaled_pos ha
    exact_mod_cast (by omega : 0 < a)
  have ha' := (scaled_bound hL ha).trans hsize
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
      (Nat.Coprime 3 N ∧ ((N.primeFactors.prod id:ℕ):ℝ) ≤ Real.log N) →
      primeMain N - mangCount N ≤ (N:ℝ)/8 * multiplierMass N) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      (Nat.Coprime 3 N ∧ ((N.primeFactors.prod id:ℕ):ℝ) ≤ Real.log N) →
      (N:ℝ)/4 * multiplierMass N ≤ mangCount N := by
  obtain ⟨T, hT⟩ := H
  apply eventually_atTop.mp
  filter_upwards [primeMain_lower, eventually_ge_atTop T] with N hm hN
  intro he hr
  linarith [hT N hN he hr]

private theorem small_radical_of_count_pos
    (H : ∃ T : ℕ, ∀ N ≥ T, Even N →
      (Nat.Coprime 3 N ∧ ((N.primeFactors.prod id:ℕ):ℝ) ≤ Real.log N) →
      0 < count N) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      (Nat.Coprime 3 N ∧ ((N.primeFactors.prod id:ℕ):ℝ) ≤ Real.log N) →
      EightRep N := by
  obtain ⟨T, hT⟩ := H
  refine ⟨max T (⌈Real.exp 3⌉₊ + 1), ?_⟩
  intro N hN he hr
  have hceil : ⌈Real.exp 3⌉₊ + 1 ≤ N := (le_max_right ..).trans hN
  have hpos : 0 < N := by omega
  have hlog : (3 : ℝ) ≤ Real.log (N : ℝ) := by
    apply (Real.le_log_iff_exp_le (by exact_mod_cast hpos)).2
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp 3⌉₊ ≤ N))
  exact representation_of_count_pos N (by linarith)
    (hT N ((le_max_left ..).trans hN) he hr)

open GoldbachPreparation.VaughanClosure


private theorem comparison : ∃ T : ℕ, ∀ N ≥ T, Even N →
    (Nat.Coprime 3 N ∧ ((N.primeFactors.prod id:ℕ):ℝ) ≤ Real.log N) →
    primeMain N-mangCount N ≤ (N:ℝ)/8*multiplierMass N := by
  classical
  obtain ⟨c,hc,hmass⟩ := mass_lower
  have grow := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 3
  apply eventually_atTop.mp
  filter_upwards [grow,hmass,eventually_ge_atTop (2:ℕ),
    comparison_margin (99/100:ℝ) 6300000001 (1/16) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    remainder_small_scaled GoldbachAppendixC.seven_moment (c/16) (by positivity)] with N hl hm hN hcomp hrest
  change 3 ≤ Real.log (N:ℝ) at hl
  intro he h
  have hpos : 1 < Real.log (N:ℝ) := by linarith
  have hs : ∀ a ∈ sfam N, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤(Real.log N)^(6300000001:ℝ) :=
    fun a ha => ⟨scaled_pos ha,scaled_coprime hpos h.1 ha,scaled_bound hl ha⟩
  have eq a (ha : a ∈ sfam N) :
      KcOmegaTargetModmV2.PrincipalMuPhi.S0 (N*a) = localFactor N a :=
    KcOmegaTargetModmV2.PrincipalRoughBounds.S0_mul_coprime hN he (hs a ha).1 (hs a ha).2.1
  have ei : finiteMain N (sfam N) = primeMain N := Finset.sum_congr rfl (fun a ha => by rw [eq a ha])
  have em : massWeight N (sfam N) = multiplierMass N := Finset.sum_congr rfl (fun a ha => by rw [eq a ha]; rfl)
  have comp := hcomp (sfam N) he h.2 hs
  rw [ei,em] at comp
  have rest := hrest (family N) (fun _ => family_mem (by linarith)) hs h.2
  change |remaining N ⌊sharpCut N⌋₊ (sfam N)| ≤ _ at rest
  have hh := (abs_le.mp rest).1
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ (N:ℝ)/16 by positivity)
  change primeMain N - mangCount N ≤ _ - remaining N ⌊sharpCut N⌋₊ (sfam N) at comp
  linarith only [comp,hh,hm']

theorem small_base : ∃ T : ℕ, ∀ N ≥ T, Even N →
    (Nat.Coprime 3 N ∧ ((N.primeFactors.prod id:ℕ):ℝ) ≤ Real.log N) → EightRep N := by
  apply small_radical_of_count_pos
  apply count_pos_of_mang_lower
  apply mang_lower_of_comparison
  exact comparison
theorem powers
    :
    ∃ N₀ : ℕ, (∀ j : ℕ, N₀ ≤ 2 ^ j → EightRep (2 ^ j)) ∧
      (∀ j : ℕ, N₀ ≤ 10 ^ j → EightRep (10 ^ j)) := by
  obtain ⟨T, hT⟩ := small_base
  let N₀ : ℕ := max T (max 2 ⌈Real.exp 10⌉₊)
  have hT₀ : T ≤ N₀ := le_max_left ..
  have h2₀ : 2 ≤ N₀ := (le_max_left ..).trans (le_max_right ..)
  have hexp₀ : ⌈Real.exp 10⌉₊ ≤ N₀ := (le_max_right ..).trans (le_max_right ..)
  have for_base (b : ℕ) (hb : Even b) (hb3 : Nat.Coprime 3 b) (hrad : b.primeFactors.prod id ≤ 10)
      (j : ℕ) (hj : N₀ ≤ b ^ j) : EightRep (b ^ j) := by
    have h2N : 2 ≤ b ^ j := h2₀.trans hj
    have hjpos : j ≠ 0 := by
      rintro rfl
      simp at h2N
    have hNpos : (0 : ℝ) < (b ^ j : ℕ) := by exact_mod_cast (by omega : 0 < b ^ j)
    have hlog : (10 : ℝ) ≤ Real.log ((b ^ j : ℕ) : ℝ) := by
      apply (Real.le_log_iff_exp_le hNpos).2
      exact (Nat.le_ceil (Real.exp 10)).trans (by exact_mod_cast hexp₀.trans hj)
    apply hT _ (hT₀.trans hj) (hb.pow_of_ne_zero hjpos)
    refine ⟨hb3.pow_right _, ?_⟩
    rw [Nat.primeFactors_pow b hjpos]
    exact (by exact_mod_cast hrad : ((b.primeFactors.prod id : ℕ) : ℝ) ≤ 10).trans hlog
  refine ⟨N₀, for_base 2 (by decide) (by decide) ?_, for_base 10 (by decide) (by decide) ?_⟩
  · simp [Nat.prime_two.primeFactors]
  · have hfac : (10 : ℕ).primeFactors = {2, 5} := by
      change (2 * 5 : ℕ).primeFactors = _
      rw [Nat.primeFactors_mul (by decide) (by decide),
        Nat.prime_two.primeFactors, Nat.prime_five.primeFactors]
      rfl
    norm_num [hfac, Finset.prod_insert]



end GoldbachEight
