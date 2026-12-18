import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
import Conjectures.MathEncyclopedia.RudinSquareCount.GaussianQuartic

-- Proof of Rudin's O(sqrt N) conjecture from the verified abc theorem
-- Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul,
-- following the circle-reduction, Plucker quartic, weighted-cut, and quadratic-congruence
-- method of Alexey Kravatskiy (arXiv:2611.37753, 2026).

namespace RudinSquareCount

/-! ### Part D: Five representations on a circle and weighted cuts -/

private lemma five_circle_reps {N q a : ℕ}
    (hq : 1 ≤ q) (ha : 1 ≤ a) (hN : 1 ≤ N)
    (hm_gt : 5 * Real.sqrt (N : ℝ) < (Set.ncard {n : ℕ | n < N ∧ IsSquare (q * n + a)} : ℝ)) :
    ∃ (t : ℕ) (r : Fin 5 → CircleRep q a t (2 * a + q * t) N),
      StrictAnti (fun i => (r i).d) := by
  classical
  let Sfin : Finset ℕ := (Finset.range N).filter (fun n => IsSquare (q * n + a))
  have hSfin_coe : (Sfin : Set ℕ) = {n : ℕ | n < N ∧ IsSquare (q * n + a)} := by
    ext n; simp [Sfin]
  have hcard_eq : Sfin.card = Set.ncard {n : ℕ | n < N ∧ IsSquare (q * n + a)} := by
    rw [← hSfin_coe, Set.ncard_coe_finset]
  set m := Sfin.card
  rw [← hcard_eq] at hm_gt
  have hm_sq : 25 * N < m * m := by
    have h1 : (5 * Real.sqrt (N : ℝ)) ^ 2 < (m : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hm_gt (by positivity) (by norm_num)
    have h2 : (5 * Real.sqrt (N : ℝ)) ^ 2 = 25 * (N : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; norm_num
    rw [h2, sq] at h1
    exact_mod_cast h1
  have hm_ge6 : 6 ≤ m := by
    by_contra h
    have : m ≤ 5 := by omega
    have : m * m ≤ 25 := Nat.mul_le_mul this this
    nlinarith only [this, hm_sq, hN]
  -- Ordered pairs (u, v) with u < v in Sfin
  let pairs : Finset (ℕ × ℕ) := (Sfin ×ˢ Sfin).filter (fun p => p.1 < p.2)
  let pairsRev : Finset (ℕ × ℕ) := (Sfin ×ˢ Sfin).filter (fun p => p.2 < p.1)
  have hdisj : Disjoint pairs pairsRev := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [pairs, pairsRev, Finset.mem_filter] at hp1 hp2
    omega
  have hunion : pairs ∪ pairsRev = Sfin.offDiag := by
    ext ⟨u, v⟩
    simp only [pairs, pairsRev, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨hu, hv⟩, hlt⟩ | ⟨⟨hu, hv⟩, hlt⟩) <;> exact ⟨hu, hv, by omega⟩
    · rintro ⟨hu, hv, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨⟨hu, hv⟩, h⟩
      · exact Or.inr ⟨⟨hu, hv⟩, h⟩
  have hswap : pairsRev.card = pairs.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [pairs, pairsRev, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p1 _ p2 _ h
      ext
      · exact congr_arg Prod.snd h
      · exact congr_arg Prod.fst h
    · intro p hp
      refine ⟨(p.2, p.1), ?_, by ext <;> rfl⟩
      simp only [pairs, pairsRev, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have h2pairs : 2 * pairs.card = m * m - m := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Sfin.offDiag_card, hswap] at h1
    change 2 * pairs.card = Sfin.card * Sfin.card - Sfin.card
    omega
  have hpigeon_lt : (Finset.range (2 * N)).card * 4 < pairs.card := by
    rw [Finset.card_range]
    have hmul6 : 6 * (m * m - m) ≥ 5 * (m * m) := by
      have hm_le_sq : m ≤ m * m := Nat.le_mul_self m
      have h6m : 6 * m ≤ m * m := Nat.mul_le_mul_right m hm_ge6
      omega
    omega
  have hmaps : ∀ p ∈ pairs, p.1 + p.2 ∈ Finset.range (2 * N) := by
    intro p hp
    simp only [pairs, Sfin, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    omega
  obtain ⟨t, _, hfiber_gt⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hpigeon_lt
  set fiber := pairs.filter (fun p => p.1 + p.2 = t)
  have hfiber5 : 5 ≤ fiber.card := by omega
  let Dset : Finset ℕ := fiber.image (fun p => p.2 - p.1)
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (fiber : Set (ℕ × ℕ)) := by
    intro p1 hp1 p2 hp2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, fiber, pairs, Finset.mem_filter] at hp1 hp2
    ext <;> omega
  have hDcard : 5 ≤ Dset.card := by
    rw [Finset.card_image_of_injOn hinj]; exact hfiber5
  let emb := Dset.orderEmbOfFin rfl
  have hex_rep : ∀ d ∈ Dset, ∃ r : CircleRep q a t (2 * a + q * t) N, r.d = d := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := hd
    simp only [fiber, pairs, Sfin, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at huv
    obtain ⟨⟨⟨⟨huN, huSq⟩, ⟨hvN, hvSq⟩⟩, huv_lt⟩, huv_sum⟩ := huv
    rcases huSq with ⟨y, hy⟩
    rcases hvSq with ⟨x, hx⟩
    have hy_sq : y ^ 2 = q * u + a := by rw [sq]; exact hy.symm
    have hx_sq : x ^ 2 = q * v + a := by rw [sq]; exact hx.symm
    have hy_pos : 0 < y := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hy_sq; omega)
    have hx_pos : 0 < x := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hx_sq; omega)
    have hlt_sq : y ^ 2 < x ^ 2 := by
      rw [hy_sq, hx_sq]
      have := Nat.mul_lt_mul_of_pos_left huv_lt (by omega : 0 < q)
      omega
    have hy_lt_x : y < x := by
      by_contra h
      exact absurd (Nat.pow_le_pow_left (not_lt.mp h) 2) (not_le_of_gt hlt_sq)
    have hsum : x ^ 2 + y ^ 2 = 2 * a + q * t := by
      rw [hx_sq, hy_sq, ← huv_sum]; ring
    have hdiff : q * (v - u) = x ^ 2 - y ^ 2 := by
      rw [hx_sq, hy_sq, Nat.mul_sub_left_distrib]
      omega
    have hd_mod : (v - u) % 2 = t % 2 := by omega
    exact ⟨⟨x, y, v - u, hx_pos, hy_pos, hy_lt_x, hsum, hdiff, by omega, by omega, hd_mod⟩, rfl⟩
  let idx : Fin 5 → Fin Dset.card := fun i => ⟨4 - i.val, by omega⟩
  have hd_mem : ∀ i : Fin 5, emb (idx i) ∈ Dset := fun i => Dset.orderEmbOfFin_mem rfl (idx i)
  let r : Fin 5 → CircleRep q a t (2 * a + q * t) N :=
    fun i => Classical.choose (hex_rep (emb (idx i)) (hd_mem i))
  have hr_d : ∀ i : Fin 5, (r i).d = emb (idx i) :=
    fun i => Classical.choose_spec (hex_rep (emb (idx i)) (hd_mem i))
  refine ⟨t, r, ?_⟩
  intro i j hij
  dsimp only
  rw [hr_d i, hr_d j]
  have hidx_lt : idx j < idx i := by
    simp only [idx, Fin.lt_def]
    have hi : i.val < 5 := i.isLt
    have hj : j.val < 5 := j.isLt
    have hval : i.val < j.val := hij
    omega
  exact emb.strictMono hidx_lt

private def pairFinset5 : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter (fun ij => ij.1 < ij.2)

private lemma card_pairFinset5 : pairFinset5.card = 10 := by decide

private def isBalanced23 (f : Fin 5 → Bool) : Bool :=
  let c := (Finset.univ.filter (fun i : Fin 5 => f i = true)).card
  decide (c = 2 ∨ c = 3)

private lemma cut_count_le_aux :
    ∀ (b0 b1 b2 b3 b4 : Bool),
      let f : Fin 5 → Bool := ![b0, b1, b2, b3, b4]
      (pairFinset5.filter (fun ij => f ij.1 ≠ f ij.2)).card ≤
        4 + if isBalanced23 f then 2 else 0 := by
  decide

private lemma cut_count_le (f : Fin 5 → Bool) :
    (pairFinset5.filter (fun ij => f ij.1 ≠ f ij.2)).card ≤
      4 + if isBalanced23 f then 2 else 0 := by
  have hfeq : f = ![f 0, f 1, f 2, f 3, f 4] := by
    ext i; fin_cases i <;> rfl
  rw [hfeq]
  exact cut_count_le_aux (f 0) (f 1) (f 2) (f 3) (f 4)

private lemma balanced23_restrict_aux :
    ∀ (b0 b1 b2 b3 b4 : Bool),
      let f : Fin 5 → Bool := ![b0, b1, b2, b3, b4]
      isBalanced23 f = true →
      ∃ (drop : Fin 5) (ν : Fin 3), isSplit22 ν (fun k : Fin 4 => f (drop.succAbove k)) = true := by
  decide

private lemma balanced23_restrict (f : Fin 5 → Bool) (hf : isBalanced23 f = true) :
    ∃ (drop : Fin 5) (ν : Fin 3), isSplit22 ν (fun k : Fin 4 => f (drop.succAbove k)) = true := by
  have hfeq : f = ![f 0, f 1, f 2, f 3, f 4] := by
    ext i; fin_cases i <;> rfl
  rw [hfeq] at hf ⊢
  exact balanced23_restrict_aux (f 0) (f 1) (f 2) (f 3) (f 4) hf

private noncomputable def cutProd {q a t S N : ℕ}
    (r : Fin 5 → CircleRep q a t S N) (i j : Fin 5) : ℕ :=
  (S.primeFactors.filter (fun p => p % 4 = 1 ∧ repBeta (r i) p ≠ repBeta (r j) p)).prod
    (fun p => p ^ S.factorization p)

private lemma minorK_sq_dvd_cutProd {q a t S N : ℕ}
    (hcop : q.Coprime a) (hS_eq : S = 2 * a + q * t)
    (r : Fin 5 → CircleRep q a t S N) (i j : Fin 5) :
    (minorK (r i) (r j)) ^ 2 ∣ cutProd r i j ^ 2 * (r i).d * (r j).d := by
  have hSpos : 0 < S := (r 0).S_pos
  have hKpos : 0 < minorK (r i) (r j) := minorK_pos (r i) (r j)
  have hK'pos : 0 < minorK' (r i) (r j) := minorK'_pos (r i) (r j)
  have hcut_pos : 0 < cutProd r i j := prod_prime_pow_pos _ (Finset.filter_subset _ _)
  have hdi_pos : 0 < (r i).d := (r i).hd_pos
  have hdj_pos : 0 < (r j).d := (r j).hd_pos
  have hrhs_pos : 0 < cutProd r i j ^ 2 * (r i).d * (r j).d :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hcut_pos 2) hdi_pos) hdj_pos
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hKpos.ne') hrhs_pos.ne']
  intro p
  by_cases hp : p.Prime
  · have hK_val : (minorK (r i) (r j)).factorization p =
        S.factorization p - (minorK' (r i) (r j)).factorization p := by
      have hmul := minorK'_mul_K (r i) (r j)
      have h1 := congr_arg (fun n => n.factorization p) hmul
      rw [Nat.factorization_mul hK'pos.ne' hKpos.ne', Finsupp.add_apply] at h1
      omega
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hK_val]
    rw [Nat.factorization_mul (Nat.mul_pos (pow_pos hcut_pos 2) hdi_pos).ne' hdj_pos.ne',
      Nat.factorization_mul (pow_pos hcut_pos 2).ne' hdi_pos.ne',
      Nat.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hsplit : p ∈ S.primeFactors ∧ p % 4 = 1
    · obtain ⟨hpS, hp4⟩ := hsplit
      obtain ⟨hπ, hπs, hmul, hnotass, hnorm⟩ := splitPrime_spec hp hp4
      set e := S.factorization p
      have hK'v := gint_gcd_norm_factorization_split hp hπ hπs hmul hnotass hnorm
        hSpos.ne' (r i).z_norm_natAbs (r j).z_norm_natAbs
      have hαi := repAlpha_le (r i) hp hp4
      have hαj := repAlpha_le (r j) hp hp4
      have hdi := repAlpha_sub_roundVal hαi
      have hdj := repAlpha_sub_roundVal hαj
      have hd_i := two_mul_repDelta_le hcop hS_eq (r i) hp hp4
      have hd_j := two_mul_repDelta_le hcop hS_eq (r j) hp hp4
      have hcut_v : (cutProd r i j).factorization p =
          if repBeta (r i) p ≠ repBeta (r j) p then e else 0 := by
        rw [cutProd, factorization_prod_prime_pow _ (Finset.filter_subset _ _)]
        simp only [Finset.mem_filter, hpS, hp4, true_and]
        rfl
      have hround_diff : ((roundVal e (repBeta (r i) p) : ℤ) -
          (roundVal e (repBeta (r j) p) : ℤ)).natAbs =
          if repBeta (r i) p ≠ repBeta (r j) p then e else 0 := by
        cases hbi : repBeta (r i) p <;> cases hbj : repBeta (r j) p <;> simp [roundVal]
      have hK'v' : (minorK' (r i) (r j)).factorization p =
          e - ((repAlpha (r i) p : ℤ) - (repAlpha (r j) p : ℤ)).natAbs := hK'v
      have hKv_eq : e - (minorK' (r i) (r j)).factorization p =
          ((repAlpha (r i) p : ℤ) - (repAlpha (r j) p : ℤ)).natAbs := by
        rw [hK'v']
        have hle_e : ((repAlpha (r i) p : ℤ) - (repAlpha (r j) p : ℤ)).natAbs ≤ e := by omega
        omega
      rw [hKv_eq, hcut_v, ← hround_diff]
      have hdi' : ((repAlpha (r i) p : ℤ) - (roundVal e (repBeta (r i) p) : ℤ)).natAbs =
          repDelta (r i) p := hdi
      have hdj' : ((repAlpha (r j) p : ℤ) - (roundVal e (repBeta (r j) p) : ℤ)).natAbs =
          repDelta (r j) p := hdj
      omega
    · by_cases hpS : p ∈ S.primeFactors
      · have hp4 : p % 4 ≠ 1 := fun h4 => hsplit ⟨hpS, h4⟩
        have hK'v := gint_gcd_norm_factorization_non_split hp hp4 hSpos.ne'
          (r i).z_norm_natAbs (r j).z_norm_natAbs
        change 2 * (S.factorization p - (EuclideanDomain.gcd (r i).z (r j).z).norm.natAbs.factorization p) ≤ _
        rw [hK'v, Nat.sub_self, mul_zero]
        exact Nat.zero_le _
      · have hSv0 : S.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun hd => hpS (Nat.mem_primeFactors.mpr ⟨hp, hd, hSpos.ne'⟩))
        rw [hSv0, Nat.zero_sub, mul_zero]
        exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    s.prod f ≤ s.prod g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ s.prod f := Finset.prod_nonneg hfs
    exact mul_le_mul hfga (ih hfs hfgs) hprod_nn (le_trans hfa hfga)

private lemma cut_prod_le_S4_Tprod2 {q a t S N : ℕ}
    (r : Fin 5 → CircleRep q a t S N) :
    let balSet : Finset ℕ :=
      (S.primeFactors.filter (fun p => p % 4 = 1)).filter
        (fun p => isBalanced23 (fun i => repBeta (r i) p) = true)
    let Tprod : ℕ := balSet.prod (fun p => p ^ S.factorization p)
    pairFinset5.prod (fun ij => cutProd r ij.1 ij.2) ≤ S ^ 4 * Tprod ^ 2 := by
  classical
  intro balSet Tprod
  have hSpos : 0 < S := (r 0).S_pos
  let splitSet : Finset ℕ := S.primeFactors.filter (fun p => p % 4 = 1)
  have hsplit_sub : splitSet ⊆ S.primeFactors := Finset.filter_subset _ _
  have hsplit_le_S : splitSet.prod (fun p => p ^ S.factorization p) ≤ S := by
    have hdvd : splitSet.prod (fun p => p ^ S.factorization p) ∣ S := by
      rw [← Nat.factorization_le_iff_dvd (prod_prime_pow_pos splitSet hsplit_sub).ne' hSpos.ne']
      intro p
      rw [factorization_prod_prime_pow splitSet hsplit_sub]
      split_ifs <;> omega
    exact Nat.le_of_dvd hSpos hdvd
  have h1 : ∀ ij : Fin 5 × Fin 5, cutProd r ij.1 ij.2 =
      splitSet.prod (fun p => if repBeta (r ij.1) p ≠ repBeta (r ij.2) p then
        p ^ S.factorization p else 1) := by
    intro ij
    rw [cutProd, ← Finset.prod_filter]
    congr 1
    ext p
    simp only [splitSet, Finset.mem_filter]
    tauto
  have hrew : pairFinset5.prod (fun ij => cutProd r ij.1 ij.2) =
      splitSet.prod (fun p => (p ^ S.factorization p) ^
        (pairFinset5.filter (fun ij => repBeta (r ij.1) p ≠ repBeta (r ij.2) p)).card) := by
    calc pairFinset5.prod (fun ij => cutProd r ij.1 ij.2)
        = pairFinset5.prod (fun ij => splitSet.prod (fun p =>
            if repBeta (r ij.1) p ≠ repBeta (r ij.2) p then p ^ S.factorization p else 1)) :=
          Finset.prod_congr rfl fun ij _ => h1 ij
      _ = splitSet.prod (fun p => pairFinset5.prod (fun ij =>
            if repBeta (r ij.1) p ≠ repBeta (r ij.2) p then p ^ S.factorization p else 1)) :=
          Finset.prod_comm
      _ = splitSet.prod (fun p => (p ^ S.factorization p) ^
            (pairFinset5.filter (fun ij => repBeta (r ij.1) p ≠ repBeta (r ij.2) p)).card) :=
          Finset.prod_congr rfl fun p _ => by rw [← Finset.prod_filter, Finset.prod_const]
  rw [hrew]
  have hstep : splitSet.prod (fun p => (p ^ S.factorization p) ^
        (pairFinset5.filter (fun ij => repBeta (r ij.1) p ≠ repBeta (r ij.2) p)).card) ≤
      splitSet.prod (fun p => (p ^ S.factorization p) ^ 4 *
        (if isBalanced23 (fun i => repBeta (r i) p) = true then (p ^ S.factorization p) ^ 2 else 1)) := by
    refine Finset.prod_le_prod fun p hp => ?_
    have hpe_pos : 1 ≤ p ^ S.factorization p :=
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (hsplit_sub hp)).pos
    have hcnt := cut_count_le (fun i => repBeta (r i) p)
    have hpow_le : (p ^ S.factorization p) ^
        (pairFinset5.filter (fun ij => repBeta (r ij.1) p ≠ repBeta (r ij.2) p)).card ≤
        (p ^ S.factorization p) ^ (4 + if isBalanced23 (fun i => repBeta (r i) p) then 2 else 0) :=
      Nat.pow_le_pow_right hpe_pos hcnt
    rw [pow_add] at hpow_le
    cases hb : isBalanced23 (fun i => repBeta (r i) p) <;> simp_all
  rw [Finset.prod_mul_distrib, Finset.prod_pow] at hstep
  have hbal_eq : splitSet.prod (fun p => if isBalanced23 (fun i => repBeta (r i) p) = true then
      (p ^ S.factorization p) ^ 2 else 1) = Tprod ^ 2 := by
    rw [← Finset.prod_filter, ← Finset.prod_pow]
  rw [hbal_eq] at hstep
  exact le_trans hstep (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsplit_le_S 4))

private lemma q_poly_bound_from_five
    (K : ℝ) (hK : 1 ≤ K)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (5 / 4 : ℝ))
    {q a t S N : ℕ}
    (hq : 1 ≤ q) (hcop : q.Coprime a) (hS_eq : S = 2 * a + q * t)
    (r : Fin 5 → CircleRep q a t S N)
    (hanti : StrictAnti (fun i => (r i).d)) :
    (q : ℝ) ≤ K ^ 120 * (N : ℝ) ^ 13815 := by
  classical
  have hSpos : 0 < S := (r 0).S_pos
  have hpair_bound : ∀ ij ∈ pairFinset5, S ≤ N ^ 3 * cutProd r ij.1 ij.2 ^ 2 := by
    intro ij hij
    have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hS_le⟩ :=
      minor_factorization hq hcop hS_eq (r ij.1) (r ij.2) (hanti hlt)
    have hdvd := minorK_sq_dvd_cutProd hcop hS_eq r ij.1 ij.2
    have hcut_pos : 0 < cutProd r ij.1 ij.2 := prod_prime_pow_pos _ (Finset.filter_subset _ _)
    have hrhs_pos : 0 < cutProd r ij.1 ij.2 ^ 2 * (r ij.1).d * (r ij.2).d :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hcut_pos 2) (r ij.1).hd_pos) (r ij.2).hd_pos
    have hKsq_le : minorK (r ij.1) (r ij.2) ^ 2 ≤ cutProd r ij.1 ij.2 ^ 2 * N ^ 2 := by
      calc minorK (r ij.1) (r ij.2) ^ 2
          ≤ cutProd r ij.1 ij.2 ^ 2 * (r ij.1).d * (r ij.2).d := Nat.le_of_dvd hrhs_pos hdvd
        _ ≤ cutProd r ij.1 ij.2 ^ 2 * N * N :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (r ij.1).hd_lt.le) (r ij.2).hd_lt.le
        _ = cutProd r ij.1 ij.2 ^ 2 * N ^ 2 := by ring
    calc S ≤ N * minorK (r ij.1) (r ij.2) ^ 2 := hS_le
      _ ≤ N * (cutProd r ij.1 ij.2 ^ 2 * N ^ 2) := Nat.mul_le_mul_left N hKsq_le
      _ = N ^ 3 * cutProd r ij.1 ij.2 ^ 2 := by ring
  have hS10 : S ^ 10 ≤ N ^ 30 * (pairFinset5.prod (fun ij => cutProd r ij.1 ij.2)) ^ 2 := by
    have hprod := Finset.prod_le_prod hpair_bound
    rw [Finset.prod_const, card_pairFinset5, Finset.prod_mul_distrib, Finset.prod_const,
      card_pairFinset5, ← pow_mul, Finset.prod_pow] at hprod
    exact hprod
  let splitSet : Finset ℕ := S.primeFactors.filter (fun p => p % 4 = 1)
  let balSet : Finset ℕ := splitSet.filter (fun p => isBalanced23 (fun i => repBeta (r i) p) = true)
  let Tprod : ℕ := balSet.prod (fun p => p ^ S.factorization p)
  have hsplit_sub : splitSet ⊆ S.primeFactors := Finset.filter_subset _ _
  have hbal_sub : balSet ⊆ S.primeFactors := fun p hp => hsplit_sub (Finset.filter_subset _ _ hp)
  have hTprod_pos : 0 < Tprod := prod_prime_pow_pos balSet hbal_sub
  have hcut_prod_le : pairFinset5.prod (fun ij => cutProd r ij.1 ij.2) ≤ S ^ 4 * Tprod ^ 2 :=
    cut_prod_le_S4_Tprod2 r
  have hS2 : S ^ 2 ≤ N ^ 30 * Tprod ^ 4 := by
    have h1 : S ^ 8 * S ^ 2 ≤ S ^ 8 * (N ^ 30 * Tprod ^ 4) := by
      calc S ^ 8 * S ^ 2 = S ^ 10 := by ring
        _ ≤ N ^ 30 * (pairFinset5.prod (fun ij => cutProd r ij.1 ij.2)) ^ 2 := hS10
        _ ≤ N ^ 30 * (S ^ 4 * Tprod ^ 2) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcut_prod_le 2)
        _ = S ^ 8 * (N ^ 30 * Tprod ^ 4) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (pow_pos hSpos 8)
  let allQuadP : ℕ := (Finset.univ : Finset (Fin 5)).prod fun drop =>
    (Finset.univ : Finset (Fin 3)).prod fun ν => quadP (fun k => r (drop.succAbove k)) ν
  have hall_pos : 0 < allQuadP :=
    Finset.prod_pos fun drop _ => Finset.prod_pos fun ν _ => quadP_pos _ ν
  have hTprod_dvd : Tprod ∣ allQuadP := by
    rw [← Nat.factorization_le_iff_dvd hTprod_pos.ne' hall_pos.ne']
    intro p
    rw [factorization_prod_prime_pow balSet hbal_sub]
    split_ifs with hmem
    · have hp_split : p ∈ splitSet := (Finset.mem_filter.mp hmem).1
      have hp_bal : isBalanced23 (fun i => repBeta (r i) p) = true := (Finset.mem_filter.mp hmem).2
      obtain ⟨drop0, ν0, h22⟩ := balanced23_restrict (fun i => repBeta (r i) p) hp_bal
      have hP_dvd : quadP (fun k => r (drop0.succAbove k)) ν0 ∣ allQuadP := by
        have h1 : quadP (fun k => r (drop0.succAbove k)) ν0 ∣
            (Finset.univ : Finset (Fin 3)).prod (fun ν => quadP (fun k => r (drop0.succAbove k)) ν) :=
          Finset.dvd_prod_of_mem _ (Finset.mem_univ ν0)
        have h2 : (Finset.univ : Finset (Fin 3)).prod (fun ν => quadP (fun k => r (drop0.succAbove k)) ν) ∣
            allQuadP :=
          Finset.dvd_prod_of_mem _ (Finset.mem_univ drop0)
        exact dvd_trans h1 h2
      have hle := (Nat.factorization_le_iff_dvd (quadP_pos _ ν0).ne' hall_pos.ne').mpr hP_dvd p
      rw [quadP, factorization_prod_prime_pow _ (Finset.filter_subset _ _)] at hle
      have hp_in : p ∈ S.primeFactors.filter
          (fun p => p % 4 = 1 ∧ isSplit22 ν0 (fun k => repBeta (r (drop0.succAbove k)) p) = true) := by
        simp only [Finset.mem_filter]
        exact ⟨(Finset.mem_filter.mp hp_split).1, (Finset.mem_filter.mp hp_split).2, h22⟩
      simp only [hp_in, ite_true] at hle
      exact hle
    · exact Nat.zero_le _
  have hTprod_le_real : (Tprod : ℝ) ≤ K ^ 60 * (N : ℝ) ^ 6900 := by
    have h1 : (Tprod : ℝ) ≤ (allQuadP : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hall_pos hTprod_dvd
    have h2 : (allQuadP : ℝ) ≤ (K ^ 4 * (N : ℝ) ^ 460) ^ 15 := by
      have hcast : (allQuadP : ℝ) = (Finset.univ : Finset (Fin 5)).prod fun drop =>
          (Finset.univ : Finset (Fin 3)).prod fun ν => (quadP (fun k => r (drop.succAbove k)) ν : ℝ) := by
        simp only [allQuadP, Nat.cast_prod]
      rw [hcast]
      have hinner : ∀ drop : Fin 5,
          ((Finset.univ : Finset (Fin 3)).prod fun ν => (quadP (fun k => r (drop.succAbove k)) ν : ℝ)) ≤
            (K ^ 4 * (N : ℝ) ^ 460) ^ 3 := by
        intro drop
        have hanti_sub : StrictAnti (fun k : Fin 4 => (r (drop.succAbove k)).d) :=
          fun i j hij => hanti (Fin.strictMono_succAbove drop hij)
        have hbound := quadruple_P_bound K hK habc hq hcop hS_eq
          (fun k => r (drop.succAbove k)) hanti_sub
        calc ((Finset.univ : Finset (Fin 3)).prod fun ν =>
              (quadP (fun k => r (drop.succAbove k)) ν : ℝ))
            ≤ (Finset.univ : Finset (Fin 3)).prod fun _ => K ^ 4 * (N : ℝ) ^ 460 :=
              real_prod_le_prod _ _ _ (fun ν _ => Nat.cast_nonneg _) (fun ν _ => hbound ν)
          _ = (K ^ 4 * (N : ℝ) ^ 460) ^ 3 := by simp
      calc ((Finset.univ : Finset (Fin 5)).prod fun drop =>
              (Finset.univ : Finset (Fin 3)).prod fun ν => (quadP (fun k => r (drop.succAbove k)) ν : ℝ))
          ≤ (Finset.univ : Finset (Fin 5)).prod fun _ => (K ^ 4 * (N : ℝ) ^ 460) ^ 3 :=
            real_prod_le_prod _ _ _
              (fun drop _ => Finset.prod_nonneg fun ν _ => Nat.cast_nonneg _)
              (fun drop _ => hinner drop)
        _ = ((K ^ 4 * (N : ℝ) ^ 460) ^ 3) ^ 5 := by simp
        _ = (K ^ 4 * (N : ℝ) ^ 460) ^ 15 := by rw [← pow_mul]
    have h3 : (K ^ 4 * (N : ℝ) ^ 460) ^ 15 = K ^ 60 * (N : ℝ) ^ 6900 := by
      have hm1 : 4 * 15 = 60 := by norm_num
      have hm2 : 460 * 15 = 6900 := by norm_num
      rw [mul_pow, ← pow_mul, ← pow_mul, hm1, hm2]
    exact h3 ▸ le_trans h1 h2
  have hS_le_real : (S : ℝ) ≤ K ^ 120 * (N : ℝ) ^ 13815 := by
    have hKpos : (0 : ℝ) < K := lt_of_lt_of_le zero_lt_one hK
    have hS2R : (S : ℝ) ^ 2 ≤ (N : ℝ) ^ 30 * (Tprod : ℝ) ^ 4 := by exact_mod_cast hS2
    have hT4 : (Tprod : ℝ) ^ 4 ≤ (K ^ 60 * (N : ℝ) ^ 6900) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg Tprod) hTprod_le_real 4
    have hsq : (S : ℝ) ^ 2 ≤ (K ^ 120 * (N : ℝ) ^ 13815) ^ 2 := by
      have he1 : 60 * 4 = 120 * 2 := by norm_num
      have he2 : 30 + 6900 * 4 = 13815 * 2 := by norm_num
      have hrhs_eq : (N : ℝ) ^ 30 * (K ^ 60 * (N : ℝ) ^ 6900) ^ 4 =
          (K ^ 120 * (N : ℝ) ^ 13815) ^ 2 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_left_comm, ← pow_add, he1, he2,
          pow_mul, pow_mul, ← mul_pow]
      exact le_of_le_of_eq
        (le_trans hS2R (mul_le_mul_of_nonneg_left hT4 (pow_nonneg (Nat.cast_nonneg N) 30))) hrhs_eq
    exact le_of_pow_le_pow_left₀ (by norm_num)
      (mul_nonneg (pow_nonneg hKpos.le 120) (pow_nonneg (Nat.cast_nonneg N) 13815)) hsq
  have hq_le_S : q ≤ S := by
    have h1 : q ≤ q * (r 0).d := Nat.le_mul_of_pos_right q (r 0).hd_pos
    have h2 : q * (r 0).d = (r 0).x ^ 2 - (r 0).y ^ 2 := (r 0).hdiff
    have h3 : (r 0).x ^ 2 + (r 0).y ^ 2 = S := (r 0).hsum
    omega
  exact le_trans (by exact_mod_cast hq_le_S) hS_le_real

/-! ### Part E: Quadratic congruence and divisor bound -/

private def sqSolCount (q a : ℕ) [NeZero q] : ℕ :=
  ((Finset.univ : Finset (ZMod q)).filter (fun x => x ^ 2 = (a : ZMod q))).card

private lemma sqSolCount_odd_prime_pow {p k a : ℕ} [NeZero (p ^ k)]
    (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) (hcop : (p ^ k).Coprime a) :
    sqSolCount (p ^ k) a ≤ 2 := by
  classical
  set Sol := (Finset.univ : Finset (ZMod (p ^ k))).filter (fun x => x ^ 2 = (a : ZMod (p ^ k)))
  change Sol.card ≤ 2
  by_cases hne : Sol.Nonempty
  · obtain ⟨r0, hr0⟩ := hne
    have hr0_sq : r0 ^ 2 = (a : ZMod (p ^ k)) := (Finset.mem_filter.mp hr0).2
    have hsub : Sol ⊆ ({r0, -r0} : Finset (ZMod (p ^ k))) := by
      intro r hr
      have hr_sq : r ^ 2 = (a : ZMod (p ^ k)) := (Finset.mem_filter.mp hr).2
      have hdiff0 : ((r.val : ℤ) - (r0.val : ℤ)) * ((r.val : ℤ) + (r0.val : ℤ)) =
          ((r.val : ℤ) ^ 2 - (r0.val : ℤ) ^ 2) := by ring
      have hz0 : ((((r.val : ℤ) - (r0.val : ℤ)) * ((r.val : ℤ) + (r0.val : ℤ)) : ℤ) : ZMod (p ^ k)) = 0 := by
        rw [hdiff0]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hr_sq, hr0_sq, sub_self]
      have hdvdZ : ((p ^ k : ℕ) : ℤ) ∣ ((r.val : ℤ) - (r0.val : ℤ)) * ((r.val : ℤ) + (r0.val : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz0
      have hdvdN : p ^ k ∣ ((r.val : ℤ) - (r0.val : ℤ)).natAbs * ((r.val : ℤ) + (r0.val : ℤ)).natAbs := by
        rw [← Int.natAbs_mul]
        exact Int.natCast_dvd.mp hdvdZ
      have hnot_both : ¬ (p ∣ ((r.val : ℤ) - (r0.val : ℤ)).natAbs ∧
          p ∣ ((r.val : ℤ) + (r0.val : ℤ)).natAbs) := by
        rintro ⟨h1, h2⟩
        have h1Z : (p : ℤ) ∣ (r.val : ℤ) - (r0.val : ℤ) := Int.natCast_dvd.mpr h1
        have h2Z : (p : ℤ) ∣ (r.val : ℤ) + (r0.val : ℤ) := Int.natCast_dvd.mpr h2
        have h2r0 : (p : ℤ) ∣ 2 * (r0.val : ℤ) := by
          have : 2 * (r0.val : ℤ) = ((r.val : ℤ) + r0.val) - ((r.val : ℤ) - r0.val) := by ring
          rw [this]; exact dvd_sub h2Z h1Z
        have h2r0N : p ∣ 2 * r0.val := Int.natCast_dvd_natCast.mp (by simpa using h2r0)
        have hnot2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
        have hpr0 : p ∣ r0.val := (hp.dvd_mul.mp h2r0N).resolve_left hnot2
        have hpk_dvd : ((p ^ k : ℕ) : ℤ) ∣ (r0.val : ℤ) ^ 2 - (a : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [ZMod.natCast_zmod_val, hr0_sq, sub_self]
        have hp_dvd_pk : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
          exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
        have hp_sub : (p : ℤ) ∣ (r0.val : ℤ) ^ 2 - (a : ℤ) := dvd_trans hp_dvd_pk hpk_dvd
        have hp_sq : (p : ℤ) ∣ (r0.val : ℤ) ^ 2 := by
          exact_mod_cast dvd_pow hpr0 (by norm_num : 2 ≠ 0)
        have hp_aZ : (p : ℤ) ∣ (a : ℤ) := by
          have : (a : ℤ) = (r0.val : ℤ) ^ 2 - ((r0.val : ℤ) ^ 2 - (a : ℤ)) := by ring
          rw [this]; exact dvd_sub hp_sq hp_sub
        have hp_a : p ∣ a := Int.natCast_dvd_natCast.mp hp_aZ
        have hpg : p ∣ Nat.gcd (p ^ k) a := Nat.dvd_gcd (dvd_pow_self p (by omega)) hp_a
        rw [hcop.gcd_eq_one] at hpg
        exact hp.not_dvd_one hpg
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : p ∣ ((r.val : ℤ) - (r0.val : ℤ)).natAbs
      · have h2 : ¬ p ∣ ((r.val : ℤ) + (r0.val : ℤ)).natAbs := fun h => hnot_both ⟨h1, h⟩
        have hcop_pk : (p ^ k).Coprime ((r.val : ℤ) + (r0.val : ℤ)).natAbs :=
          (hp.coprime_iff_not_dvd.mpr h2).pow_left k
        have hd : p ^ k ∣ ((r.val : ℤ) - (r0.val : ℤ)).natAbs :=
          hcop_pk.dvd_of_dvd_mul_right hdvdN
        have hdZ : ((p ^ k : ℕ) : ℤ) ∣ (r.val : ℤ) - (r0.val : ℤ) := Int.natCast_dvd.mpr hd
        have hsub0 : (((r.val : ℤ) - (r0.val : ℤ) : ℤ) : ZMod (p ^ k)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdZ
        push_cast at hsub0
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hsub0
        exact Or.inl (sub_eq_zero.mp hsub0)
      · have hcop_pk : (p ^ k).Coprime ((r.val : ℤ) - (r0.val : ℤ)).natAbs :=
          (hp.coprime_iff_not_dvd.mpr h1).pow_left k
        have hd : p ^ k ∣ ((r.val : ℤ) + (r0.val : ℤ)).natAbs :=
          hcop_pk.dvd_of_dvd_mul_left hdvdN
        have hdZ : ((p ^ k : ℕ) : ℤ) ∣ (r.val : ℤ) + (r0.val : ℤ) := Int.natCast_dvd.mpr hd
        have hadd0 : (((r.val : ℤ) + (r0.val : ℤ) : ℤ) : ZMod (p ^ k)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdZ
        push_cast at hadd0
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hadd0
        exact Or.inr (eq_neg_of_add_eq_zero_left hadd0)
    calc Sol.card ≤ ({r0, -r0} : Finset (ZMod (p ^ k))).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le 2

private lemma sqSolCount_two_pow {k a : ℕ} [NeZero (2 ^ k)]
    (hk : 1 ≤ k) (hcop : (2 ^ k).Coprime a) :
    sqSolCount (2 ^ k) a ≤ 4 := by
  classical
  set Sol := (Finset.univ : Finset (ZMod (2 ^ k))).filter (fun x => x ^ 2 = (a : ZMod (2 ^ k)))
  change Sol.card ≤ 4
  by_cases hk1 : k = 1
  · subst hk1
    calc Sol.card ≤ (Finset.univ : Finset (ZMod (2 ^ 1))).card := Finset.card_filter_le _ _
      _ = 2 ^ 1 := ZMod.card (2 ^ 1)
      _ ≤ 4 := by norm_num
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  by_cases hne : Sol.Nonempty
  · obtain ⟨r0, hr0⟩ := hne
    have hr0_sq : r0 ^ 2 = (a : ZMod (2 ^ (m + 1))) := (Finset.mem_filter.mp hr0).2
    let half : ZMod (2 ^ (m + 1)) := ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))
    have hr0_odd : ¬ 2 ∣ r0.val := by
      intro h2r0
      have hpk_dvd : ((2 ^ (m + 1) : ℕ) : ℤ) ∣ (r0.val : ℤ) ^ 2 - (a : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [ZMod.natCast_zmod_val, hr0_sq, sub_self]
      have h2_dvd : (2 : ℤ) ∣ (r0.val : ℤ) ^ 2 - (a : ℤ) :=
        dvd_trans (by exact_mod_cast dvd_pow_self 2 (by omega : m + 1 ≠ 0)) hpk_dvd
      have h2_sq : (2 : ℤ) ∣ (r0.val : ℤ) ^ 2 := by
        exact_mod_cast dvd_pow h2r0 (by norm_num : 2 ≠ 0)
      have h2_a : 2 ∣ a := Int.natCast_dvd_natCast.mp (by
        have : (a : ℤ) = (r0.val : ℤ) ^ 2 - ((r0.val : ℤ) ^ 2 - (a : ℤ)) := by ring
        rw [this]; exact dvd_sub h2_sq h2_dvd)
      have h2g : 2 ∣ Nat.gcd (2 ^ (m + 1)) a := Nat.dvd_gcd (dvd_pow_self 2 (by omega)) h2_a
      rw [hcop.gcd_eq_one] at h2g
      exact Nat.prime_two.not_dvd_one h2g
    have hshift : ∀ z : ℤ, ((2 ^ m : ℕ) : ℤ) ∣ z →
        (z : ZMod (2 ^ (m + 1))) = 0 ∨ (z : ZMod (2 ^ (m + 1))) = half := by
      rintro z ⟨t, rfl⟩
      rcases Int.emod_two_eq_zero_or_one t with ht0 | ht1
      · left
        obtain ⟨s, rfl⟩ := Int.dvd_of_emod_eq_zero ht0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        refine ⟨s, ?_⟩
        rw [pow_succ]; push_cast; ring
      · right
        have ht_eq : t = 2 * (t / 2) + 1 := by omega
        rw [ht_eq]
        have h1 : (((2 ^ m : ℕ) : ℤ) * (2 * (t / 2) + 1) : ℤ) =
            ((2 ^ (m + 1) : ℕ) : ℤ) * (t / 2) + ((2 ^ m : ℕ) : ℤ) := by
          rw [pow_succ]; push_cast; ring
        rw [h1, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
          ZMod.natCast_self, zero_mul, zero_add]
    have hsub : Sol ⊆ ({r0, r0 + half, -r0, -r0 + half} : Finset (ZMod (2 ^ (m + 1)))) := by
      intro r hr
      have hr_sq : r ^ 2 = (a : ZMod (2 ^ (m + 1))) := (Finset.mem_filter.mp hr).2
      have hdiff0 : ((r.val : ℤ) - (r0.val : ℤ)) * ((r.val : ℤ) + (r0.val : ℤ)) =
          ((r.val : ℤ) ^ 2 - (r0.val : ℤ) ^ 2) := by ring
      have hz0 : ((((r.val : ℤ) - (r0.val : ℤ)) * ((r.val : ℤ) + (r0.val : ℤ)) : ℤ) :
          ZMod (2 ^ (m + 1))) = 0 := by
        rw [hdiff0]; push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hr_sq, hr0_sq, sub_self]
      have hdvdZ : ((2 ^ (m + 1) : ℕ) : ℤ) ∣ ((r.val : ℤ) - (r0.val : ℤ)) * ((r.val : ℤ) + (r0.val : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz0
      have hdvdN : 2 ^ (m + 1) ∣
          ((r.val : ℤ) - (r0.val : ℤ)).natAbs * ((r.val : ℤ) + (r0.val : ℤ)).natAbs := by
        rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hdvdZ
      have hnot4 : ¬ (4 ∣ ((r.val : ℤ) - (r0.val : ℤ)).natAbs ∧
          4 ∣ ((r.val : ℤ) + (r0.val : ℤ)).natAbs) := by
        rintro ⟨h1, h2⟩
        have h1Z : (4 : ℤ) ∣ (r.val : ℤ) - (r0.val : ℤ) := Int.natCast_dvd.mpr h1
        have h2Z : (4 : ℤ) ∣ (r.val : ℤ) + (r0.val : ℤ) := Int.natCast_dvd.mpr h2
        have h4 : (4 : ℤ) ∣ 2 * (r0.val : ℤ) := by
          have : 2 * (r0.val : ℤ) = ((r.val : ℤ) + r0.val) - ((r.val : ℤ) - r0.val) := by ring
          rw [this]; exact dvd_sub h2Z h1Z
        rcases h4 with ⟨s, hs⟩
        have hr0_2s : (r0.val : ℤ) = ((2 : ℕ) : ℤ) * s := by push_cast; linarith only [hs]
        exact hr0_odd (Int.natCast_dvd_natCast.mp ⟨s, hr0_2s⟩)
      have hor : ((2 ^ m : ℕ) : ℤ) ∣ (r.val : ℤ) - (r0.val : ℤ) ∨
          ((2 ^ m : ℕ) : ℤ) ∣ (r.val : ℤ) + (r0.val : ℤ) := by
        set u := ((r.val : ℤ) - (r0.val : ℤ)).natAbs
        set v := ((r.val : ℤ) + (r0.val : ℤ)).natAbs
        by_cases hu0 : u = 0
        · left; have : (r.val : ℤ) - (r0.val : ℤ) = 0 := Int.natAbs_eq_zero.mp hu0
          rw [this]; exact dvd_zero _
        by_cases hv0 : v = 0
        · right; have : (r.val : ℤ) + (r0.val : ℤ) = 0 := Int.natAbs_eq_zero.mp hv0
          rw [this]; exact dvd_zero _
        have hval_sum : m + 1 ≤ u.factorization 2 + v.factorization 2 := by
          have h1 := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero hu0 hv0)).mp hdvdN
          rw [Nat.factorization_mul hu0 hv0, Finsupp.add_apply] at h1
          exact h1
        have hnot_both2 : ¬ (2 ≤ u.factorization 2 ∧ 2 ≤ v.factorization 2) := by
          rintro ⟨h1, h2⟩
          exact hnot4 ⟨(Nat.prime_two.pow_dvd_iff_le_factorization hu0).mpr h1,
            (Nat.prime_two.pow_dvd_iff_le_factorization hv0).mpr h2⟩
        by_cases hu2 : 2 ≤ u.factorization 2
        · left
          have hv1 : v.factorization 2 ≤ 1 := by omega
          have hum : m ≤ u.factorization 2 := by omega
          exact Int.natCast_dvd.mpr ((Nat.prime_two.pow_dvd_iff_le_factorization hu0).mpr hum)
        · right
          have hu1 : u.factorization 2 ≤ 1 := by omega
          have hvm : m ≤ v.factorization 2 := by omega
          exact Int.natCast_dvd.mpr ((Nat.prime_two.pow_dvd_iff_le_factorization hv0).mpr hvm)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hor with hd_sub | hd_add
      · rcases hshift _ hd_sub with h0 | hhalf
        · push_cast at h0; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h0
          exact Or.inl (sub_eq_zero.mp h0)
        · push_cast at hhalf; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hhalf
          exact Or.inr (Or.inl (eq_add_of_sub_eq' hhalf))
      · rcases hshift _ hd_add with h0 | hhalf
        · push_cast at h0; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h0
          exact Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h0)))
        · push_cast at hhalf; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hhalf
          exact Or.inr (Or.inr (Or.inr (by
            calc r = half - r0 := eq_sub_of_add_eq hhalf
              _ = -r0 + half := by ring)))
    have hcard4 : ({r0, r0 + half, -r0, -r0 + half} : Finset (ZMod (2 ^ (m + 1)))).card ≤ 4 := by
      calc ({r0, r0 + half, -r0, -r0 + half} : Finset (ZMod (2 ^ (m + 1)))).card
          ≤ ({r0 + half, -r0, -r0 + half} : Finset (ZMod (2 ^ (m + 1)))).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ({-r0, -r0 + half} : Finset (ZMod (2 ^ (m + 1)))).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ 2 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_two 1) 1
        _ = 4 := by norm_num
    exact le_trans (Finset.card_le_card hsub) hcard4
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le 4

private lemma sqSolCount_mul {m n a : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (hcop : m.Coprime n) :
    sqSolCount (m * n) a = sqSolCount m a * sqSolCount n a := by
  classical
  let e := ZMod.chineseRemainder hcop
  set SolMN := (Finset.univ : Finset (ZMod (m * n))).filter (fun x => x ^ 2 = (a : ZMod (m * n)))
  set SolM := (Finset.univ : Finset (ZMod m)).filter (fun x => x ^ 2 = (a : ZMod m))
  set SolN := (Finset.univ : Finset (ZMod n)).filter (fun x => x ^ 2 = (a : ZMod n))
  change SolMN.card = SolM.card * SolN.card
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    have hsq : x ^ 2 = (a : ZMod (m * n)) := (Finset.mem_filter.mp hx).2
    have he := congr_arg e hsq
    rw [map_pow, map_natCast] at he
    simp only [SolM, SolN, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨congr_arg Prod.fst he, congr_arg Prod.snd he⟩
  · intro x _ y _ hxy
    exact e.injective hxy
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [SolM, SolN, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [SolMN, Finset.mem_filter, Finset.mem_univ, true_and]
    apply e.injective
    rw [map_pow, map_natCast, e.apply_symm_apply]
    ext
    · exact hy.1
    · exact hy.2

private lemma sqSolCount_le_aux :
    ∀ (q a : ℕ) [NeZero q], 1 ≤ q → q.Coprime a →
      sqSolCount q a ≤ (if 2 ∣ q then 2 else 1) * 2 ^ q.primeFactors.card := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro a _ hq hcop
    by_cases hq1 : q = 1
    · subst hq1
      have h1 : sqSolCount 1 a ≤ 1 := by
        calc sqSolCount 1 a ≤ (Finset.univ : Finset (ZMod 1)).card := Finset.card_filter_le _ _
          _ = 1 := ZMod.card 1
      have hnd2 : ¬ 2 ∣ 1 := by omega
      simp only [Nat.primeFactors_one, Finset.card_empty, pow_zero, mul_one, hnd2, ite_false]
      exact h1
    · set p := q.minFac
      have hp : p.Prime := Nat.minFac_prime hq1
      have hp_dvd_q : p ∣ q := Nat.minFac_dvd q
      set k := q.factorization p
      have hk1 : 1 ≤ k := (hp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa [pow_one] using hp_dvd_q)
      obtain ⟨m, hm⟩ := Nat.ordProj_dvd q p
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hm; omega)
      have hp_not_dvd_m : ¬ p ∣ m := by
        intro hd
        have hpk1 : p ^ (k + 1) ∣ q := by
          rcases hd with ⟨r, rfl⟩
          exact ⟨r, by rw [hm, pow_succ]; ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpk1
        omega
      have hcop_pm : (p ^ k).Coprime m := (hp.coprime_iff_not_dvd.mpr hp_not_dvd_m).pow_left k
      have hm_lt : m < q := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm_pos
          _ = q := hm.symm
      have hcop_pk_a : (p ^ k).Coprime a := hcop.coprime_dvd_left ⟨m, hm⟩
      have hcop_m_a : m.Coprime a := hcop.coprime_dvd_left ⟨p ^ k, by rw [mul_comm, hm]⟩
      have hpf : q.primeFactors = insert p m.primeFactors := by
        rw [hm, Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) (by omega),
          Nat.primeFactors_pow p (by omega), hp.primeFactors]
        simp
      have hp_not_mem : p ∉ m.primeFactors := fun h =>
        hp_not_dvd_m (Nat.dvd_of_mem_primeFactors h)
      have hcard_pf : q.primeFactors.card = m.primeFactors.card + 1 := by
        rw [hpf, Finset.card_insert_of_notMem hp_not_mem]
      have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
      have : NeZero m := ⟨by omega⟩
      have : NeZero (p ^ k * m) := ⟨(Nat.mul_pos (pow_pos hp.pos k) hm_pos).ne'⟩
      have hmul_eq : sqSolCount q a = sqSolCount (p ^ k) a * sqSolCount m a := by
        have heq : sqSolCount q a = sqSolCount (p ^ k * m) a := by congr 1
        rw [heq]
        exact sqSolCount_mul hcop_pm
      have ihm := ih m hm_lt a hm_pos hcop_m_a
      rw [hmul_eq, hcard_pf, pow_succ]
      by_cases hp2 : p = 2
      · have h2q : 2 ∣ q := hp2 ▸ hp_dvd_q
        have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
        have hcop2 : (2 ^ k).Coprime a := hp2 ▸ hcop_pk_a
        have hpk_eq : sqSolCount (p ^ k) a = sqSolCount (2 ^ k) a := by congr 1; rw [hp2]
        have hpk_le : sqSolCount (p ^ k) a ≤ 4 := hpk_eq ▸ sqSolCount_two_pow hk1 hcop2
        have hnd2m : ¬ 2 ∣ m := hp2 ▸ hp_not_dvd_m
        simp only [hnd2m, h2q, ite_false, ite_true] at ihm ⊢
        calc sqSolCount (p ^ k) a * sqSolCount m a
            ≤ 4 * (1 * 2 ^ m.primeFactors.card) := Nat.mul_le_mul hpk_le ihm
          _ = 2 * (2 ^ m.primeFactors.card * 2) := by ring
      · have hpk_le := sqSolCount_odd_prime_pow hp hp2 hk1 hcop_pk_a
        have h2iff : 2 ∣ q ↔ 2 ∣ m := by
          rw [hm, Nat.prime_two.dvd_mul]
          have hnd : ¬ 2 ∣ p ^ k := fun hd =>
            hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow hd)).symm
          tauto
        by_cases h2m : 2 ∣ m
        · have h2q : 2 ∣ q := h2iff.mpr h2m
          simp only [h2m, h2q, ite_true] at ihm ⊢
          calc sqSolCount (p ^ k) a * sqSolCount m a
              ≤ 2 * (2 * 2 ^ m.primeFactors.card) := Nat.mul_le_mul hpk_le ihm
            _ = 2 * (2 ^ m.primeFactors.card * 2) := by ring
        · have h2q : ¬ 2 ∣ q := fun h => h2m (h2iff.mp h)
          simp only [h2m, h2q, ite_false] at ihm ⊢
          calc sqSolCount (p ^ k) a * sqSolCount m a
              ≤ 2 * (1 * 2 ^ m.primeFactors.card) := Nat.mul_le_mul hpk_le ihm
            _ = 1 * (2 ^ m.primeFactors.card * 2) := by ring

private lemma sqSolCount_le {q a : ℕ} [NeZero q] (hq : 1 ≤ q) (hcop : q.Coprime a) :
    sqSolCount q a ≤ 2 * 2 ^ q.primeFactors.card := by
  have h := sqSolCount_le_aux q a hq hcop
  split_ifs at h
  · exact h
  · omega

private lemma square_count_le_sol_mul {N q a : ℕ} (hq : 1 ≤ q) (hcop : q.Coprime a) :
    (Set.ncard {n : ℕ | n < N ∧ IsSquare (q * n + a)} : ℝ) ≤
      (2 * (2 ^ q.primeFactors.card : ℝ)) * (Real.sqrt (N : ℝ) / Real.sqrt (q : ℝ) + 1) := by
  classical
  have : NeZero q := ⟨by omega⟩
  let Sfin : Finset ℕ := (Finset.range N).filter (fun n => IsSquare (q * n + a))
  have hSfin_coe : (Sfin : Set ℕ) = {n : ℕ | n < N ∧ IsSquare (q * n + a)} := by
    ext n; simp [Sfin]
  have hcard_eq : Sfin.card = Set.ncard {n : ℕ | n < N ∧ IsSquare (q * n + a)} := by
    rw [← hSfin_coe, Set.ncard_coe_finset]
  rw [← hcard_eq]
  by_cases hne : Sfin.Nonempty
  · let Xfin : Finset ℕ := Sfin.image (fun n => Nat.sqrt (q * n + a))
    have hsq_eq : ∀ n ∈ Sfin, Nat.sqrt (q * n + a) ^ 2 = q * n + a := by
      intro n hn
      rcases (Finset.mem_filter.mp hn).2 with ⟨k, hk⟩
      rw [hk, Nat.sqrt_eq, sq]
    have hinj : Set.InjOn (fun n => Nat.sqrt (q * n + a)) (Sfin : Set ℕ) := by
      intro n1 hn1 n2 hn2 heq
      dsimp only at heq
      have h1 := hsq_eq n1 hn1
      have h2 := hsq_eq n2 hn2
      rw [heq] at h1
      have hqeq : q * n1 = q * n2 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) hqeq
    have hXcard : Xfin.card = Sfin.card := Finset.card_image_of_injOn hinj
    have hXne : Xfin.Nonempty := hne.image _
    let xmin := Xfin.min' hXne
    let xmax := Xfin.max' hXne
    have hxmin_mem : xmin ∈ Xfin := Finset.min'_mem Xfin hXne
    have hxmax_mem : xmax ∈ Xfin := Finset.max'_mem Xfin hXne
    obtain ⟨nmin, hnmin_mem, hnmin_eq⟩ := Finset.mem_image.mp hxmin_mem
    obtain ⟨nmax, hnmax_mem, hnmax_eq⟩ := Finset.mem_image.mp hxmax_mem
    have hxmin_le_xmax : xmin ≤ xmax := Finset.min'_le Xfin xmax hxmax_mem
    let L := xmax - xmin
    have hL_sq : L ^ 2 ≤ q * N := by
      have hmin_sq : xmin ^ 2 = q * nmin + a := by rw [← hnmin_eq]; exact hsq_eq nmin hnmin_mem
      have hmax_sq : xmax ^ 2 = q * nmax + a := by rw [← hnmax_eq]; exact hsq_eq nmax hnmax_mem
      have hnmax_lt : nmax < N := Finset.mem_range.mp (Finset.mem_filter.mp hnmax_mem).1
      have h1 : L ^ 2 ≤ xmax ^ 2 - xmin ^ 2 := by
        have hZ : (L : ℤ) ^ 2 ≤ (xmax : ℤ) ^ 2 - (xmin : ℤ) ^ 2 := by
          have : (L : ℤ) = (xmax : ℤ) - (xmin : ℤ) := by
            simp only [L]; rw [Nat.cast_sub hxmin_le_xmax]
          rw [this]
          have hleZ : (xmin : ℤ) ≤ (xmax : ℤ) := by exact_mod_cast hxmin_le_xmax
          have hnn : (0 : ℤ) ≤ (xmin : ℤ) := Nat.cast_nonneg _
          nlinarith only [hleZ, hnn]
        have hsq_le : xmin ^ 2 ≤ xmax ^ 2 := Nat.pow_le_pow_left hxmin_le_xmax 2
        have hZ' : ((L ^ 2 : ℕ) : ℤ) ≤ ((xmax ^ 2 - xmin ^ 2 : ℕ) : ℤ) := by
          rw [Nat.cast_sub hsq_le]; push_cast; exact hZ
        exact_mod_cast hZ'
      have h2 : xmax ^ 2 - xmin ^ 2 ≤ q * N := by
        rw [hmax_sq, hmin_sq]
        have : q * nmax ≤ q * N := Nat.mul_le_mul_left q hnmax_lt.le
        omega
      exact le_trans h1 h2
    set Sol := (Finset.univ : Finset (ZMod q)).filter (fun r => r ^ 2 = (a : ZMod q))
    have hmaps : ∀ x ∈ Xfin, (x : ZMod q) ∈ Sol := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 := hsq_eq n hn
      have h2 : ((Nat.sqrt (q * n + a) ^ 2 : ℕ) : ZMod q) = ((q * n + a : ℕ) : ZMod q) :=
        congr_arg Nat.cast h1
      push_cast at h2
      rw [ZMod.natCast_self, zero_mul, zero_add] at h2
      exact h2
    have hfiber_le : ∀ r ∈ Sol, (Xfin.filter (fun (x : ℕ) => (x : ZMod q) = r)).card ≤ L / q + 1 := by
      intro r _
      let F : Finset ℕ := Xfin.filter (fun (x : ℕ) => (x : ZMod q) = r)
      have hmaps_F : ∀ x ∈ F, (x - xmin) / q ∈ Finset.range (L / q + 1) := by
        intro x hx
        have hxX : x ∈ Xfin := (Finset.mem_filter.mp hx).1
        have hle_max : x ≤ xmax := Finset.le_max' Xfin x hxX
        have hsub_le : x - xmin ≤ L := Nat.sub_le_sub_right hle_max xmin
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hsub_le)
      have hinj_F : Set.InjOn (fun x => (x - xmin) / q) (F : Set ℕ) := by
        intro x1 hx1 x2 hx2 hdiv
        dsimp only at hdiv
        simp only [Finset.mem_coe, F, Finset.mem_filter] at hx1 hx2
        have hx1_ge : xmin ≤ x1 := Finset.min'_le Xfin x1 hx1.1
        have hx2_ge : xmin ≤ x2 := Finset.min'_le Xfin x2 hx2.1
        have hsub_mod : (x1 - xmin) % q = (x2 - xmin) % q := by
          have hz : ((x1 - xmin : ℕ) : ZMod q) = ((x2 - xmin : ℕ) : ZMod q) := by
            rw [Nat.cast_sub hx1_ge, Nat.cast_sub hx2_ge, hx1.2, hx2.2]
          exact (ZMod.natCast_eq_natCast_iff' _ _ q).mp hz
        have hsub_eq : x1 - xmin = x2 - xmin := by
          rw [← Nat.div_add_mod (x1 - xmin) q, ← Nat.div_add_mod (x2 - xmin) q, hdiv, hsub_mod]
        omega
      calc F.card ≤ (Finset.range (L / q + 1)).card :=
            Finset.card_le_card_of_injOn _ hmaps_F hinj_F
        _ = L / q + 1 := Finset.card_range _
    have hcard_le : Sfin.card ≤ Sol.card * (L / q + 1) := by
      rw [← hXcard, Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ r ∈ Sol, (Xfin.filter (fun (x : ℕ) => (x : ZMod q) = r)).card
          ≤ ∑ _r ∈ Sol, (L / q + 1) := Finset.sum_le_sum hfiber_le
        _ = Sol.card * (L / q + 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hSol_le : Sol.card ≤ 2 * 2 ^ q.primeFactors.card := sqSolCount_le hq hcop
    have hL_real : (L : ℝ) ≤ Real.sqrt (q : ℝ) * Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg q)]
      have hLsqR : (L : ℝ) ^ 2 ≤ (q : ℝ) * (N : ℝ) := by exact_mod_cast hL_sq
      calc (L : ℝ) = Real.sqrt ((L : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg L)).symm
        _ ≤ Real.sqrt ((q : ℝ) * (N : ℝ)) := Real.sqrt_le_sqrt hLsqR
    have hdiv_real : ((L / q + 1 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) / Real.sqrt (q : ℝ) + 1 := by
      have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hsqrtq_pos : (0 : ℝ) < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqposR
      have h1 : ((L / q : ℕ) : ℝ) ≤ (L : ℝ) / (q : ℝ) := Nat.cast_div_le
      have h2 : (L : ℝ) / (q : ℝ) ≤ Real.sqrt (N : ℝ) / Real.sqrt (q : ℝ) := by
        rw [div_le_div_iff₀ hqposR hsqrtq_pos]
        calc (L : ℝ) * Real.sqrt (q : ℝ)
            ≤ (Real.sqrt (q : ℝ) * Real.sqrt (N : ℝ)) * Real.sqrt (q : ℝ) :=
              mul_le_mul_of_nonneg_right hL_real hsqrtq_pos.le
          _ = Real.sqrt (N : ℝ) * (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) := by ring
          _ = Real.sqrt (N : ℝ) * (q : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg q)]
      push_cast
      linarith only [h1, h2]
    have hcard_R : (Sfin.card : ℝ) ≤ (Sol.card : ℝ) * ((L / q + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    have hSol_R : (Sol.card : ℝ) ≤ 2 * (2 ^ q.primeFactors.card : ℝ) := by exact_mod_cast hSol_le
    exact le_trans hcard_R (mul_le_mul hSol_R hdiv_real (by positivity) (by positivity))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma two_pow_omega_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q → ((2 ^ q.primeFactors.card : ℝ) ^ d) ≤ C * (q : ℝ) := by
  classical
  let D : ℕ := 2 ^ d
  refine ⟨((D ^ D : ℕ) : ℝ), by positivity, ?_⟩
  intro q hq
  have hnat : (2 ^ q.primeFactors.card) ^ d ≤ D ^ D * q := by
    let Ssmall := q.primeFactors.filter (fun p => p < D)
    let Sbig := q.primeFactors.filter (fun p => ¬ p < D)
    have hpow_eq : (2 ^ q.primeFactors.card) ^ d = q.primeFactors.prod (fun _ => D) := by
      rw [Finset.prod_const, ← pow_mul, mul_comm, pow_mul]
    rw [hpow_eq, ← Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p < D)]
    have hsmall : Ssmall.prod (fun _ => D) ≤ D ^ D := by
      rw [Finset.prod_const]
      have hsub : Ssmall ⊆ Finset.range D := fun p hp =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      have hcard : Ssmall.card ≤ D := by
        calc Ssmall.card ≤ (Finset.range D).card := Finset.card_le_card hsub
          _ = D := Finset.card_range D
      exact Nat.pow_le_pow_right (pow_pos (by norm_num) d) hcard
    have hbig : Sbig.prod (fun _ => D) ≤ q := by
      have h1 : Sbig.prod (fun _ => D) ≤ Sbig.prod id :=
        Finset.prod_le_prod fun p hp => by
          have := (Finset.mem_filter.mp hp).2
          dsimp only [id]
          omega
      have h2 : Sbig.prod id ≤ q.primeFactors.prod id :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) fun p hp _ =>
          (Nat.prime_of_mem_primeFactors hp).one_le
      have h3 : q.primeFactors.prod id ≤ q :=
        Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
      exact le_trans (le_trans h1 h2) h3
    exact Nat.mul_le_mul hsmall hbig
  exact_mod_cast hnat

/-! ### Part F: Uniform O(sqrt N) bound and main theorem -/

private lemma rudin_uniform_bound_from_abc
    (K : ℝ) (hK : 1 ≤ K)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (5 / 4 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N q a : ℕ, 1 ≤ q → 1 ≤ a → q.Coprime a →
      (Set.ncard {n : ℕ | n < N ∧ IsSquare (q * n + a)} : ℝ) ≤ C * Real.sqrt (N : ℝ) := by
  let B : ℕ := 13815
  obtain ⟨Cdiv, hCdiv_pos, hdiv⟩ := two_pow_omega_bound (2 * B)
  let C2 : ℝ := max (Cdiv * K ^ 120) 1
  have hC2_ge1 : 1 ≤ C2 := le_max_right _ _
  refine ⟨max 64 (4 * C2), by positivity, ?_⟩
  intro N q a hq ha hcop
  set m := Set.ncard {n : ℕ | n < N ∧ IsSquare (q * n + a)}
  by_cases hN0 : N = 0
  · subst hN0
    have hm0 : m = 0 := by simp [m]
    rw [hm0]; simp
  have hN1 : 1 ≤ N := by omega
  by_cases hm_le5 : (m : ℝ) ≤ 5 * Real.sqrt (N : ℝ)
  · have h5 : (5 : ℝ) ≤ max 64 (4 * C2) := le_trans (by norm_num) (le_max_left _ _)
    exact le_trans hm_le5 (mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _))
  · have hm_gt5 : 5 * Real.sqrt (N : ℝ) < (m : ℝ) := not_le.mp hm_le5
    have hsol := square_count_le_sol_mul (N := N) hq hcop
    by_cases hqN : q ≤ N
    · -- Case q ≤ N: use 2^ω(q) ≤ 16 * √q
      have hdiv2 : (2 ^ q.primeFactors.card : ℝ) ≤ 16 * Real.sqrt (q : ℝ) := by
        have hnat : (2 ^ q.primeFactors.card) ^ 2 ≤ 256 * q := by
          let Ssmall := q.primeFactors.filter (fun p => p < 4)
          let Sbig := q.primeFactors.filter (fun p => ¬ p < 4)
          have hpow : (2 ^ q.primeFactors.card) ^ 2 = q.primeFactors.prod (fun _ => 4) := by
            rw [Finset.prod_const, ← pow_mul, mul_comm, pow_mul]; norm_num
          rw [hpow, ← Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p < 4)]
          have hsmall : Ssmall.prod (fun _ => 4) ≤ 256 := by
            rw [Finset.prod_const]
            have hcard : Ssmall.card ≤ 4 := by
              calc Ssmall.card ≤ (Finset.range 4).card := Finset.card_le_card fun p hp =>
                    Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
                _ = 4 := Finset.card_range 4
            calc 4 ^ Ssmall.card ≤ 4 ^ 4 := Nat.pow_le_pow_right (by norm_num) hcard
              _ = 256 := by norm_num
          have hbig : Sbig.prod (fun _ => 4) ≤ q := by
            have h1 : Sbig.prod (fun _ => 4) ≤ Sbig.prod id :=
              Finset.prod_le_prod fun p hp => by
                have := (Finset.mem_filter.mp hp).2
                dsimp only [id]
                omega
            have h2 : Sbig.prod id ≤ q.primeFactors.prod id :=
              Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) fun p hp _ =>
                (Nat.prime_of_mem_primeFactors hp).one_le
            exact le_trans (le_trans h1 h2) (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))
          exact Nat.mul_le_mul hsmall hbig
        have hR : (2 ^ q.primeFactors.card : ℝ) ^ 2 ≤ (16 * Real.sqrt (q : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
          have : (2 ^ q.primeFactors.card : ℝ) ^ 2 ≤ 256 * (q : ℝ) := by exact_mod_cast hnat
          linarith only [this]
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hR
      have hsqrt_q_pos : (0 : ℝ) < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
      have hsqrt_le : Real.sqrt (q : ℝ) ≤ Real.sqrt (N : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hqN)
      have hm_le64 : (m : ℝ) ≤ 64 * Real.sqrt (N : ℝ) := by
        calc (m : ℝ) ≤ 2 * (2 ^ q.primeFactors.card : ℝ) *
              (Real.sqrt (N : ℝ) / Real.sqrt (q : ℝ) + 1) := hsol
          _ ≤ 2 * (16 * Real.sqrt (q : ℝ)) *
              (Real.sqrt (N : ℝ) / Real.sqrt (q : ℝ) + 1) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv2 (by norm_num)) (by positivity)
          _ = 32 * (Real.sqrt (N : ℝ) + Real.sqrt (q : ℝ)) := by
            field_simp [hsqrt_q_pos.ne']
            ring
          _ ≤ 32 * (Real.sqrt (N : ℝ) + Real.sqrt (N : ℝ)) := by linarith only [hsqrt_le]
          _ = 64 * Real.sqrt (N : ℝ) := by ring
      exact le_trans hm_le64 (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    · -- Case N < q: use five_circle_reps + q_poly_bound_from_five + two_pow_omega_bound (2*B)
      obtain ⟨t, r, hanti⟩ := five_circle_reps hq ha hN1 hm_gt5
      have hq_poly : (q : ℝ) ≤ K ^ 120 * (N : ℝ) ^ B :=
        q_poly_bound_from_five K hK habc hq hcop rfl r hanti
      have hsqrt_le : Real.sqrt (N : ℝ) / Real.sqrt (q : ℝ) ≤ 1 := by
        have hsqrt_q_pos : (0 : ℝ) < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
        rw [div_le_one hsqrt_q_pos]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (not_le.mp hqN).le)
      have hm_le4 : (m : ℝ) ≤ 4 * (2 ^ q.primeFactors.card : ℝ) := by
        calc (m : ℝ) ≤ 2 * (2 ^ q.primeFactors.card : ℝ) *
              (Real.sqrt (N : ℝ) / Real.sqrt (q : ℝ) + 1) := hsol
          _ ≤ 2 * (2 ^ q.primeFactors.card : ℝ) * (1 + 1) :=
              mul_le_mul_of_nonneg_left (by linarith only [hsqrt_le]) (by positivity)
          _ = 4 * (2 ^ q.primeFactors.card : ℝ) := by ring
      have h2w_pow : (2 ^ q.primeFactors.card : ℝ) ^ (2 * B) ≤ (C2 * Real.sqrt (N : ℝ)) ^ (2 * B) := by
        have h1 := hdiv q hq
        have h2 : Cdiv * (q : ℝ) ≤ Cdiv * (K ^ 120 * (N : ℝ) ^ B) :=
          mul_le_mul_of_nonneg_left hq_poly hCdiv_pos.le
        have h3 : Cdiv * K ^ 120 ≤ C2 := le_max_left _ _
        have hC2_pow : C2 ≤ C2 ^ (2 * B) := le_self_pow₀ hC2_ge1 (by norm_num [B])
        have hNB : (N : ℝ) ^ B = (Real.sqrt (N : ℝ)) ^ (2 * B) := by
          rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg N)]
        calc (2 ^ q.primeFactors.card : ℝ) ^ (2 * B)
            ≤ Cdiv * (q : ℝ) := h1
          _ ≤ Cdiv * (K ^ 120 * (N : ℝ) ^ B) := h2
          _ = (Cdiv * K ^ 120) * (N : ℝ) ^ B := (mul_assoc _ _ _).symm
          _ ≤ C2 * (N : ℝ) ^ B := mul_le_mul_of_nonneg_right h3 (by positivity)
          _ ≤ C2 ^ (2 * B) * (Real.sqrt (N : ℝ)) ^ (2 * B) := by
              rw [hNB]; exact mul_le_mul_of_nonneg_right hC2_pow (by positivity)
          _ = (C2 * Real.sqrt (N : ℝ)) ^ (2 * B) := (mul_pow _ _ _).symm
      have h2w_le : (2 ^ q.primeFactors.card : ℝ) ≤ C2 * Real.sqrt (N : ℝ) :=
        le_of_pow_le_pow_left₀ (by norm_num [B]) (by positivity) h2w_pow
      have hm_le : (m : ℝ) ≤ 4 * C2 * Real.sqrt (N : ℝ) := by
        calc (m : ℝ) ≤ 4 * (2 ^ q.primeFactors.card : ℝ) := hm_le4
          _ ≤ 4 * (C2 * Real.sqrt (N : ℝ)) := mul_le_mul_of_nonneg_left h2w_le (by norm_num)
          _ = 4 * C2 * Real.sqrt (N : ℝ) := by ring
      exact le_trans hm_le (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

end RudinSquareCount

theorem Conjectures.MathEncyclopedia.RudinSquareCount : (by
  classical
  exact
    let Q := fun N q a : ℕ => Set.ncard {n : ℕ | n < N ∧ IsSquare (q*n+a)}
    let B := fun q a : ℕ => 1 ≤ q ∧ 1 ≤ a ∧ q.Coprime a ∧ (q,a) ≠ (1,1)
    let M := fun N : ℕ => sSup {m : ℕ | ∃ q a : ℕ, B q a ∧ Q N q a = m}
    Asymptotics.IsBigO Filter.atTop (fun N => (M N : ℝ)) (fun N => Real.sqrt N)) := by
  classical
  dsimp only
  obtain ⟨K0, hK0⟩ := Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul (1 / 4 : ℝ) (by norm_num)
  let K : ℝ := max K0 1
  have hK : 1 ≤ K := le_max_right K0 1
  have habc : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (5 / 4 : ℝ) := by
    intro a b c ha hb hc hpair hadd
    have h1 := hK0 a b c ha hb hc hpair hadd
    have hrad_pos : (0 : ℝ) < (((a * b * c).primeFactors.prod id : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have hexp : (1 : ℝ) + 1 / 4 = 5 / 4 := by norm_num
    rw [hexp] at h1
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right (le_max_left K0 1)
      (Real.rpow_nonneg hrad_pos.le _))
  obtain ⟨C, hC_pos, hC⟩ := RudinSquareCount.rudin_uniform_bound_from_abc K hK habc
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.Eventually.of_forall fun N => ?_⟩
  let S_N : Set ℕ := {m : ℕ | ∃ q a : ℕ,
    (1 ≤ q ∧ 1 ≤ a ∧ q.Coprime a ∧ (q, a) ≠ (1, 1)) ∧
    Set.ncard {n : ℕ | n < N ∧ IsSquare (q * n + a)} = m}
  have hne : S_N.Nonempty := by
    refine ⟨Set.ncard {n : ℕ | n < N ∧ IsSquare (2 * n + 1)}, 2, 1, ?_, rfl⟩
    refine ⟨by norm_num, by norm_num, Nat.coprime_one_right 2, by decide⟩
  have hbdd : BddAbove S_N := by
    refine ⟨N, ?_⟩
    rintro m ⟨q, a, _, rfl⟩
    have hsub : {n : ℕ | n < N ∧ IsSquare (q * n + a)} ⊆ (Finset.range N : Set ℕ) := by
      intro n hn; exact Finset.mem_range.mpr hn.1
    calc Set.ncard {n : ℕ | n < N ∧ IsSquare (q * n + a)}
        ≤ Set.ncard (Finset.range N : Set ℕ) := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = N := by rw [Set.ncard_coe_finset, Finset.card_range]
  have hmem : sSup S_N ∈ S_N := Nat.sSup_mem hne hbdd
  obtain ⟨q, a, ⟨hq, ha, hcop, _⟩, hmq⟩ := hmem
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change ((sSup S_N : ℕ) : ℝ) ≤ C * Real.sqrt (N : ℝ)
  rw [← hmq]
  exact hC N q a hq ha hcop
