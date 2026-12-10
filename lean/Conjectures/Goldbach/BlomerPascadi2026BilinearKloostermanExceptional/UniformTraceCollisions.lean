import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.CollisionCoordinates

section

open scoped BigOperators

namespace BlomerPascadiResearch

def orderedNeighbors (q d : ℕ) (s : Finset (Triple d)) (u : Triple d) : Finset (Triple d) :=
  s.filter (fun t => traceCoordinates q d t = traceCoordinates q d u ∧
    q.gcd (middle t).natAbs ≤ q.gcd (middle u).natAbs)

def collisionFactor (d q H K D : ℕ) : ℕ :=
  (4 * H * K / (d * q) + 1) * (2 * D) * (2 * H / q + 1) * 2 ^ q.primeFactors.card

/-- Count equal-coordinate triples on the side where the gcd at the middle shift
does not exceed that of the chosen base triple. -/
theorem ordered_neighbors_le (q d H K D : ℕ) (hq : Squarefree q) (hcop : d.Coprime q)
    (hD : ∀ n : ℕ, 0 < n → n ≤ 2 * H * K → n.divisors.card ≤ D)
    (γ : ZMod d) (s : Finset (Triple d)) (hs : ∀ t ∈ s, admissibleTriple d H K γ t)
    (u : Triple d) :
    (orderedNeighbors q d s u).card ≤ collisionFactor d q H K D * q.gcd (middle u).natAbs := by
  classical
  let T := orderedNeighbors q d s u
  let G := q.gcd (middle u).natAbs
  let P := T.image traceProduct
  let Y (v : ℤ) := (signedDivisors v).filter (fun y => q.gcd y.natAbs ≤ G)
  let X (v y : ℤ) : Finset ℤ := (symmetricInterval H).filter (fun x : ℤ =>
    quadraticValue (-y) (y * (v / y)) (-(v / y) - traceSlope u) (x : ZMod q) = 0)
  let target : Finset (Σ _ : ℤ, Σ _ : ℤ, ℤ) := P.sigma (fun v => (Y v).sigma (X v))
  let encode (t : Triple d) : Σ _ : ℤ, Σ _ : ℤ, ℤ := ⟨traceProduct t, ⟨middle t, t.1 0⟩⟩
  have hmem {t : Triple d} (ht : t ∈ T) :
      admissibleTriple d H K γ t ∧ traceCoordinates q d t = traceCoordinates q d u ∧
        q.gcd (middle t).natAbs ≤ G := by
    obtain ⟨hts, he, hg⟩ := Finset.mem_filter.mp ht
    exact ⟨hs t hts, he, hg⟩
  have hP {v : ℤ} (hv : v ∈ P) : v ≠ 0 ∧ v.natAbs ≤ 2 * H * K := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨traceProduct_ne_zero (hmem ht).1, traceProduct_size (hmem ht).1⟩
  have hPc : P.card ≤ 4 * H * K / (d * q) + 1 := by
    rw [show 4 * H * K = 2 * (2 * H * K) by ring]
    apply same_class_card (d * q) (2 * H * K) P (fun v hv => symmetricInterval_iff.mpr (hP hv).2)
    intro v hv w hw
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hw
    exact same_key_product_congruence hcop (hmem ht).1.2.2.2.1 (hmem ht').1.2.2.2.1
      ((hmem ht).2.1.trans (hmem ht').2.1.symm)
  have hY {v : ℤ} (hv : v ∈ P) : (Y v).card ≤ 2 * D := by
    refine (Finset.card_filter_le ..).trans ((card_signedDivisors v).trans ?_)
    exact Nat.mul_le_mul_left _ (hD _ (Int.natAbs_pos.mpr (hP hv).1) (hP hv).2)
  let E := (2 * H / q + 1) * 2 ^ q.primeFactors.card * G
  have hX (v y : ℤ) (hy : y ∈ Y v) : (X v y).card ≤ E := by
    have hroot := quadratic_roots_in_interval q H hq (-y) (y * (v / y)) (-(v / y) - traceSlope u)
      (X v y) (Finset.filter_subset ..) (fun x hx => (Finset.mem_filter.mp hx).2)
    rw [Int.natAbs_neg, ← Nat.mul_assoc] at hroot
    exact hroot.trans (Nat.mul_le_mul_left _ (Finset.mem_filter.mp hy).2)
  have hcard : T.card ≤ target.card := by
    apply Finset.card_le_card_of_injOn encode
    · intro t ht
      obtain ⟨had, he, hg⟩ := hmem ht
      have hy0 : middle t ≠ 0 := (Finset.mem_erase.mp had.2.1).1
      refine Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ ht, Finset.mem_sigma.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨mem_signedDivisors (traceProduct_ne_zero had) (dvd_mul_left _ _), hg⟩
      · exact Finset.mem_filter.mpr ⟨had.1, coordinate_quadratic hy0 he⟩
    · intro t ht t' ht' he
      have hp := congrArg (fun v : Σ _ : ℤ, Σ _ : ℤ, ℤ => v.1) he
      have hm := congrArg (fun v : Σ _ : ℤ, Σ _ : ℤ, ℤ => v.2.1) he
      have hx := congrArg (fun v : Σ _ : ℤ, Σ _ : ℤ, ℤ => v.2.2) he
      change traceProduct t = traceProduct t' at hp
      change middle t = middle t' at hm
      change t.1 0 = t'.1 0 at hx
      have hn : middle t' ≠ 0 := (Finset.mem_erase.mp (hmem ht').1.2.1).1
      unfold traceProduct at hp
      rw [hm] at hp
      have houter := mul_right_cancel₀ hn hp
      have hz : t.1 2 = t'.1 2 := by unfold outerSum at houter; rwa [hx, add_right_inj] at houter
      refine Prod.ext ?_ (congrArg Prod.fst ((hmem ht).2.1.trans (hmem ht').2.1.symm))
      funext i
      fin_cases i <;> first | exact hx | exact hm | exact hz
  calc
    _ ≤ target.card := hcard
    _ = ∑ v ∈ P, ∑ y ∈ Y v, (X v y).card := by simp [target, Finset.card_sigma]
    _ ≤ ∑ _v ∈ P, (2 * D) * E := by
      apply Finset.sum_le_sum
      intro v hv
      calc
        _ ≤ ∑ _y ∈ Y v, E := Finset.sum_le_sum (hX v)
        _ = (Y v).card * E := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (hY hv)
    _ = P.card * ((2 * D) * E) := by simp
    _ ≤ (4 * H * K / (d * q) + 1) * ((2 * D) * E) := Nat.mul_le_mul_right _ hPc
    _ = _ := by dsimp only [collisionFactor, E, G]; ring

end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

/-- Count all ordered collisions by orienting a pair toward the point with the larger weight. -/
theorem collision_le_twice_ordered {I U : Type*} [Fintype U] [DecidableEq U]
    (s : Finset I) (k : I → U) (g : I → ℕ) :
    (∑ y, (fiberCount s k y) ^ 2) ≤
      2 * ∑ u ∈ s, (s.filter (fun t => k t = k u ∧ g t ≤ g u)).card := by
  classical
  let A (u t : I) := if k t = k u then (1 : ℕ) else 0
  let O (u t : I) := if k t = k u ∧ g t ≤ g u then (1 : ℕ) else 0
  have hp (u t : I) : A u t ≤ O u t + O t u := by
    by_cases h : k t = k u
    · rcases le_total (g t) (g u) with hg | hg
      · simp [A, O, h, hg]
      · simp [A, O, h, hg]
    · simp [A, O, h]
  have hg : (∑ y, (fiberCount s k y) ^ 2) = ∑ u ∈ s, ∑ t ∈ s, A u t := by
    have h := Finset.sum_fiberwise_of_maps_to' (s := s) (t := Finset.univ) (g := k)
      (fun _ _ => Finset.mem_univ _) (fun y => fiberCount s k y)
    simpa only [A, Finset.sum_boole, fiberCount, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_id, sq] using h
  have hs : (∑ u ∈ s, ∑ t ∈ s, O t u) = ∑ u ∈ s, ∑ t ∈ s, O u t := Finset.sum_comm
  calc
    _ = _ := hg
    _ ≤ ∑ u ∈ s, ∑ t ∈ s, (O u t + O t u) := Finset.sum_le_sum fun u _ =>
      Finset.sum_le_sum fun t _ => hp u t
    _ = 2 * ∑ u ∈ s, ∑ t ∈ s, O u t := by
      simp_rw [Finset.sum_add_distrib]
      rw [hs, two_mul]
    _ = _ := by simp only [O, Finset.sum_boole, Nat.cast_id]

/-- Collision bound for the multiplier-one scalar triples in the nonzero-product case
of Blomer--Pascadi Proposition 4.2, with all divisor losses made explicit. -/
theorem scalar_trace_collision_count (q d H K D : ℕ) [NeZero q] [NeZero d]
    (hq : Squarefree q) (hcop : d.Coprime q) (hdH : d ≤ H)
    (hD : ∀ n : ℕ, 0 < n → n ≤ 2 * H * K → n.divisors.card ≤ D)
    (γ : ZMod d) (hγ : γ ^ 2 = 1) (s : Finset (Triple d)) (hs : ∀ t ∈ s, admissibleTriple d H K γ t) :
    (∑ y, (fiberCount s (traceCoordinates q d) y) ^ 2) * d ^ 2 ≤
      36 * collisionFactor d q H K D * (d * q).divisors.card * H ^ 2 * K := by
  classical
  let F := collisionFactor d q H K D
  let G (u : Triple d) := q.gcd (middle u).natAbs
  have h1 : (∑ y, (fiberCount s (traceCoordinates q d) y) ^ 2) ≤
      2 * ∑ u ∈ s, (orderedNeighbors q d s u).card :=
    collision_le_twice_ordered s (traceCoordinates q d) G
  have h2 : (∑ u ∈ s, (orderedNeighbors q d s u).card) ≤ F * ∑ u ∈ s, G u := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => ordered_neighbors_le q d H K D hq hcop hD γ s hs u
  have h3 : (∑ u ∈ s, G u) * d ^ 2 ≤ 18 * (d * q).divisors.card * H ^ 2 * K :=
    weighted_scalar_triple_count d q H K (Nat.pos_of_ne_zero (NeZero.ne d))
      (Nat.pos_of_ne_zero (NeZero.ne q)) hdH hcop γ hγ s (fun t ht =>
        ⟨(hs t ht).1, (hs t ht).2.1, (hs t ht).2.2.1, (hs t ht).2.2.2.1⟩)
  calc
    _ ≤ (2 * (F * ∑ u ∈ s, G u)) * d ^ 2 :=
      Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_left _ h2))
    _ = (2 * F) * ((∑ u ∈ s, G u) * d ^ 2) := by ring
    _ ≤ (2 * F) * (18 * (d * q).divisors.card * H ^ 2 * K) := Nat.mul_le_mul_left _ h3
    _ = _ := by dsimp only [F]; ring

end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

theorem prime_subsets_le_divisor_count {q : ℕ} (hq : q ≠ 0) :
    2 ^ q.primeFactors.card ≤ q.divisors.card := by
  rw [Nat.card_divisors hq, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun p hp => ?_)
  have h := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hq
    (Nat.dvd_of_mem_primeFactors hp)
  omega

/-- Proposition 4.2 at multiplier one, including composite squarefree q and uniform
subpolynomial losses. Here the modulus in the paper is c = d*q. -/
theorem scalar_trace_collision_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q d H K : ℕ) [NeZero q] [NeZero d], Squarefree q →
      d.Coprime q → d ≤ H → 1 ≤ K → ∀ (γ : ZMod d), γ ^ 2 = 1 →
      ∀ (s : Finset (Triple d)), (∀ t ∈ s, admissibleTriple d H K γ t) →
      (∑ y, (fiberCount s (traceCoordinates q d) y : ℝ) ^ 2) * (d : ℝ) ^ 2 ≤
        C * ((d : ℝ) * q * (2 * H * K)) ^ ε * (H : ℝ) ^ 2 * K *
        (1 + 4 * H * K / ((d : ℝ) * q)) * (1 + 2 * H / (q : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ :=
    Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside.LinnikK3Outside.MinorDivisorBounds.divisor_card_le_rpow
      (show 0 < ε / 3 by positivity)
  refine ⟨72 * C ^ 3, by positivity, ?_⟩
  intro q d H K _ _ hq hcop hdH hK γ hγ s hs
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hH : 0 < H := hd.trans_le hdH
  let X := (d * q) * (2 * H * K)
  let V : ℝ := C * (X : ℝ) ^ (ε / 3)
  let D := ⌊V⌋₊
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hN : 0 < 2 * H * K := by positivity
  have hM : 0 < d * q := Nat.mul_pos hd hq0
  have hleft : d * q ≤ X := Nat.le_mul_of_pos_right _ hN
  have hright : 2 * H * K ≤ X := Nat.le_mul_of_pos_left _ hM
  have hdiv (n : ℕ) (hn : 0 < n) (hnX : n ≤ X) : (n.divisors.card : ℝ) ≤ V :=
    (hbound n hn).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnX) (by positivity)) hC.le)
  have hD (n : ℕ) (hn : 0 < n) (hle : n ≤ 2 * H * K) : n.divisors.card ≤ D :=
    Nat.le_floor (hdiv n hn (hle.trans hright))
  have hD' : (D : ℝ) ≤ V := Nat.floor_le hV
  have hτ := hdiv (d * q) hM hleft
  have hqpow : ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤ V :=
    (show ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤ q.divisors.card by
      exact_mod_cast prime_subsets_le_divisor_count hq.ne_zero).trans
        (hdiv q hq0 ((Nat.le_mul_of_pos_left _ hd).trans hleft))
  let U := 4 * H * K / (d * q) + 1
  let W := 2 * H / q + 1
  have hU : (U : ℝ) ≤ 1 + 4 * H * K / ((d : ℝ) * q) := by
    have h := Nat.cast_div_le (m := 4 * H * K) (n := d * q) (α := ℝ)
    push_cast at h
    dsimp only [U]; push_cast; linarith
  have hW : (W : ℝ) ≤ 1 + 2 * H / (q : ℝ) := by
    have h := Nat.cast_div_le (m := 2 * H) (n := q) (α := ℝ)
    push_cast at h
    dsimp only [W]; push_cast; linarith
  have hcount := scalar_trace_collision_count q d H K D hq hcop hdH hD γ hγ s hs
  have hcast : (∑ y, (fiberCount s (traceCoordinates q d) y : ℝ) ^ 2) * (d : ℝ) ^ 2 ≤
      (36 : ℝ) * ((U : ℝ) * (2 * D) * W * ((2 ^ q.primeFactors.card : ℕ) : ℝ)) *
        ((d * q).divisors.card : ℝ) * (H : ℝ) ^ 2 * K := by
    exact_mod_cast hcount
  have hcube : V ^ 3 = C ^ 3 * (X : ℝ) ^ ε := by
    dsimp only [V]
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    have he : ε / 3 * ((3 : ℕ) : ℝ) = ε := by push_cast; ring
    rw [he]
  calc
    _ ≤ _ := hcast
    _ ≤ (36 : ℝ) * ((1 + 4 * H * K / ((d : ℝ) * q)) * (2 * V) *
        (1 + 2 * H / (q : ℝ)) * V) * V * (H : ℝ) ^ 2 * K := by
      gcongr
    _ = (72 : ℝ) * V ^ 3 * (H : ℝ) ^ 2 * K *
        (1 + 4 * H * K / ((d : ℝ) * q)) * (1 + 2 * H / (q : ℝ)) := by ring
    _ = _ := by rw [hcube]; dsimp only [X]; push_cast; ring

end BlomerPascadiResearch

end
