import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.AnchoredQuarticDivisors
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.ScalarTraceMatrix

section

open scoped BigOperators

namespace BlomerPascadiResearch

def quadraticValue {R : Type*} [CommRing R] (A B C : ℤ) (x : R) : R :=
  (A : R) * x ^ 2 + B * x + C

noncomputable def quadraticRootCount (q : ℕ) (A B C : ℤ) : ℕ :=
  if hq : q = 0 then 0 else
    have : NeZero q := ⟨hq⟩
    ∑ x : ZMod q, if quadraticValue A B C x = 0 then 1 else 0

private theorem rootCount_eq_sum (q : ℕ) [NeZero q] (A B C : ℤ) :
    quadraticRootCount q A B C = ∑ x : ZMod q, if quadraticValue A B C x = 0 then 1 else 0 :=
  dite_eq_right (NeZero.ne q)

private theorem rootCount_eq_card (q : ℕ) [NeZero q] (A B C : ℤ) :
    quadraticRootCount q A B C = (Finset.univ.filter (fun x : ZMod q => quadraticValue A B C x = 0)).card := by
  simp [rootCount_eq_sum, Finset.sum_boole]

private theorem rootCount_one (A B C : ℤ) : quadraticRootCount 1 A B C = 1 := by
  have hz (x : ZMod 1) : quadraticValue A B C x = 0 := Subsingleton.elim _ _
  rw [rootCount_eq_sum]
  simp_rw [hz]
  simp

theorem quadraticRootCount_mul {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) (A B C : ℤ) :
    quadraticRootCount (m * n) A B C = quadraticRootCount m A B C * quadraticRootCount n A B C := by
  classical
  let e := ZMod.chineseRemainder hc
  let w (q : ℕ) (x : ZMod q) : ℕ := if quadraticValue A B C x = 0 then 1 else 0
  have hw (x : ZMod (m * n)) : w (m * n) x = w m (e x).1 * w n (e x).2 := by
    have htest : quadraticValue A B C x = 0 ↔
        quadraticValue A B C (e x).1 = 0 ∧ quadraticValue A B C (e x).2 = 0 := by
      rw [← e.injective.eq_iff, map_zero, Prod.ext_iff]
      simp only [quadraticValue, map_add, map_mul, map_pow, map_intCast]
      rfl
    unfold w
    split_ifs <;> simp_all
  calc
    _ = ∑ x : ZMod (m * n), w m (e x).1 * w n (e x).2 :=
      (rootCount_eq_sum _ _ _ _).trans (Finset.sum_congr rfl fun x _ => hw x)
    _ = ∑ x : ZMod m × ZMod n, w m x.1 * w n x.2 := e.toEquiv.sum_comp (fun x => w m x.1 * w n x.2)
    _ = _ := by rw [Fintype.sum_prod_type, rootCount_eq_sum, rootCount_eq_sum, Finset.sum_mul_sum]

private theorem rootCount_prime (p : ℕ) (hp : p.Prime) (A B C : ℤ) :
    quadraticRootCount p A B C ≤ 2 * (if (p : ℤ) ∣ A then p else 1) := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  rw [rootCount_eq_card]
  let S := Finset.univ.filter (fun x : ZMod p => quadraticValue A B C x = 0)
  by_cases ha : (p : ℤ) ∣ A
  · rw [ite_eq_left ha]
    have h := Finset.card_le_univ S
    rw [ZMod.card] at h
    change S.card ≤ _
    omega
  · rw [ite_eq_right ha, mul_one]
    have hA : (A : ZMod p) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr ha
    by_cases hS : S.Nonempty
    · obtain ⟨x, hx⟩ := hS
      have hx0 := (Finset.mem_filter.mp hx).2
      change (A : ZMod p) * x ^ 2 + B * x + C = 0 at hx0
      let y := -(B : ZMod p) / (A : ZMod p) - x
      have hsubset : S ⊆ {x, y} := by
        intro z hz
        have hz0 := (Finset.mem_filter.mp hz).2
        change (A : ZMod p) * z ^ 2 + B * z + C = 0 at hz0
        have he : (z - x) * ((A : ZMod p) * (z + x) + B) = 0 := by
          linear_combination hz0 - hx0
        rcases mul_eq_zero.mp he with he | he
        · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp he))
        · apply Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
          apply (eq_sub_iff_add_eq).mpr
          apply (eq_div_iff hA).mpr
          linear_combination he
      exact (Finset.card_le_card hsubset).trans (Finset.card_le_two)
    · change S.card ≤ 2
      simp [Finset.not_nonempty_iff_eq_empty.mp hS]

private theorem rootCount_product (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (A B C : ℤ) :
    quadraticRootCount (∏ p ∈ s, p) A B C = ∏ p ∈ s, quadraticRootCount p A B C := by
  induction s using Finset.induction_on with
  | empty => simp [rootCount_one]
  | @insert a t hat ih =>
    have ha := hs a (Finset.mem_insert_self _ _)
    have ht (p : ℕ) (hp : p ∈ t) := hs p (Finset.mem_insert_of_mem hp)
    have : NeZero a := ⟨ha.ne_zero⟩
    have : NeZero (∏ p ∈ t, p) := ⟨Finset.prod_ne_zero_iff.mpr fun p hp => (ht p hp).ne_zero⟩
    have hcp : a.Coprime (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes ha (ht p hp)).mpr (fun he => hat (he ▸ hp))
    rw [Finset.prod_insert hat, Finset.prod_insert hat, quadraticRootCount_mul hcp, ih ht]

/-- The gcd loss in the squarefree quadratic congruence in Proposition 4.2. -/
theorem squarefree_quadratic_roots (q : ℕ) (hq : Squarefree q) (A B C : ℤ) :
    quadraticRootCount q A B C ≤ 2 ^ q.primeFactors.card * q.gcd A.natAbs := by
  classical
  let S : Finset ℕ := q.primeFactors.filter (fun p : ℕ => (p : ℤ) ∣ A)
  have hS : (∏ p ∈ S, p) ∣ q.gcd A.natAbs := by
    apply product_of_prime_divisors
    intro p hp
    obtain ⟨hpq, hpa⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hpq, Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpq)
      (Int.natCast_dvd.mp hpa)⟩
  calc
    _ = quadraticRootCount (∏ p ∈ q.primeFactors, p) A B C := by rw [Nat.prod_primeFactors_of_squarefree hq]
    _ = _ := rootCount_product _ (fun _ hp => Nat.prime_of_mem_primeFactors hp) A B C
    _ ≤ ∏ p ∈ q.primeFactors, 2 * (if (p : ℤ) ∣ A then p else 1) :=
      Finset.prod_le_prod fun p hp => rootCount_prime p (Nat.prime_of_mem_primeFactors hp) A B C
    _ = 2 ^ q.primeFactors.card * ∏ p ∈ S, p := by
      simp only [S, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_filter]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hq.ne_zero)) hS)

end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

/-- Average the gcd loss from the quadratic congruence against the middle coordinate. -/
theorem weighted_scalar_triple_count (d q H K : ℕ) (hd : 0 < d) (hq : 0 < q) (hdH : d ≤ H)
    (hcop : d.Coprime q) (γ : ZMod d) (hγ : γ ^ 2 = 1) (s : Finset ((Fin 3 → ℤ) × ZMod d))
    (hs : ∀ t ∈ s, t.1 0 ∈ symmetricInterval H ∧ t.1 1 ∈ (symmetricInterval K).erase 0 ∧
      t.1 2 ∈ symmetricInterval H ∧ scalarTriple d γ t) :
    (∑ t ∈ s, q.gcd (t.1 1).natAbs) * d ^ 2 ≤
      18 * (d * q).divisors.card * H ^ 2 * K := by
  classical
  let J := (symmetricInterval K).erase 0
  let f (t : (Fin 3 → ℤ) × ZMod d) := t.1 1
  let V (y : ℤ) := s.filter (fun t => f t = y)
  have hcount (y : ℤ) : (V y).card * d ^ 2 ≤ 9 * H ^ 2 * d.gcd y.natAbs := by
    have h := scalar_triple_count_from_middle d H {y} hd hdH γ hγ (V y) (by
      intro t ht
      obtain ⟨hts, he⟩ := Finset.mem_filter.mp ht
      obtain ⟨hx, _, hz, hsc⟩ := hs t hts
      exact ⟨hx, Finset.mem_singleton.mpr he, hz, hsc⟩)
    simpa using h
  have hg (y : ℤ) : (d.gcd y.natAbs) * (q.gcd y.natAbs) = (d * q).gcd y.natAbs := by
    simpa only [Nat.gcd_comm _ y.natAbs] using (hcop.gcd_mul y.natAbs).symm
  have hgroup : (∑ t ∈ s, q.gcd (t.1 1).natAbs) = ∑ y ∈ J, (V y).card * q.gcd y.natAbs := by
    simpa only [V, f, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using
      (Finset.sum_fiberwise_of_maps_to' (s := s) (t := J) (g := f)
        (fun t ht => (hs t ht).2.1) (fun y => q.gcd y.natAbs)).symm
  rw [hgroup, Finset.sum_mul]
  calc
    _ ≤ ∑ y ∈ J, 9 * H ^ 2 * (d * q).gcd y.natAbs := by
      apply Finset.sum_le_sum
      intro y _
      rw [← hg, ← Nat.mul_assoc]
      calc
        _ = ((V y).card * d ^ 2) * q.gcd y.natAbs := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (hcount y)
    _ = (9 * H ^ 2) * ∑ y ∈ J, (d * q).gcd y.natAbs := (Finset.mul_sum ..).symm
    _ ≤ (9 * H ^ 2) * (2 * (d * q).divisors.card * K) :=
      Nat.mul_le_mul_left _ (centered_nonzero_gcd_sum (d * q) K (Nat.mul_pos hd hq))
    _ = _ := by ring

/-- Transfer the complete squarefree bound to an arbitrary subset of a short integer interval. -/
theorem quadratic_roots_in_interval (q H : ℕ) (hq : Squarefree q) (A B C : ℤ) (s : Finset ℤ)
    (hs : s ⊆ symmetricInterval H) (hroot : ∀ x ∈ s, quadraticValue A B C (x : ZMod q) = 0) :
    s.card ≤ (2 * H / q + 1) * (2 ^ q.primeFactors.card * q.gcd A.natAbs) := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  let P := Finset.univ.filter (fun y : ZMod q => quadraticValue A B C y = 0)
  let f (x : ℤ) := (x : ZMod q)
  have hp : P.card = quadraticRootCount q A B C := by
    unfold quadraticRootCount P
    simp [hq.ne_zero, Finset.sum_boole]
  have hmaps (x : ℤ) (hx : x ∈ s) : f x ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot _ hx⟩
  have hfiber (y : ZMod q) : (s.filter (fun x => f x = y)).card ≤ 2 * H / q + 1 := by
    apply same_class_card q H _ ((Finset.filter_subset ..).trans hs)
    intro x hx x' hx'
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx').2.symm
  calc
    s.card = ∑ y ∈ P, (s.filter (fun x => f x = y)).card := by
      simpa only [Finset.sum_const, nsmul_one, Nat.cast_id] using
        (Finset.sum_fiberwise_of_maps_to' hmaps (fun _ => (1 : ℕ))).symm
    _ ≤ ∑ _y ∈ P, (2 * H / q + 1) := Finset.sum_le_sum fun y _ => hfiber y
    _ = (2 * H / q + 1) * quadraticRootCount q A B C := by simp [hp, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (squarefree_quadratic_roots q hq A B C)

end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

abbrev Triple (d : ℕ) := (Fin 3 → ℤ) × ZMod d

def middle {d : ℕ} (t : Triple d) : ℤ := t.1 1
def outerSum {d : ℕ} (t : Triple d) : ℤ := t.1 0 + t.1 2
def traceProduct {d : ℕ} (t : Triple d) : ℤ := outerSum t * middle t
def traceSlope {d : ℕ} (t : Triple d) : ℤ := t.1 0 * middle t * t.1 2 - outerSum t

def admissibleTriple (d H K : ℕ) (γ : ZMod d) (t : Triple d) : Prop :=
  t.1 0 ∈ symmetricInterval H ∧ t.1 1 ∈ (symmetricInterval K).erase 0 ∧
    t.1 2 ∈ symmetricInterval H ∧ scalarTriple d γ t ∧ outerSum t ≠ 0

theorem symmetricInterval_iff {H : ℕ} {t : ℤ} : t ∈ symmetricInterval H ↔ t.natAbs ≤ H := by
  rw [symmetricInterval, Finset.mem_Icc]
  obtain he | he := Int.natAbs_eq t <;> omega

theorem traceProduct_size {d H K : ℕ} {γ : ZMod d} {t : Triple d}
    (ht : admissibleTriple d H K γ t) : (traceProduct t).natAbs ≤ 2 * H * K := by
  have hx := symmetricInterval_iff.mp ht.1
  have hy := symmetricInterval_iff.mp (Finset.mem_erase.mp ht.2.1).2
  have hz := symmetricInterval_iff.mp ht.2.2.1
  rw [traceProduct, Int.natAbs_mul]
  apply Nat.mul_le_mul _ hy
  exact (Int.natAbs_add_le ..).trans (by omega)

theorem traceProduct_ne_zero {d H K : ℕ} {γ : ZMod d} {t : Triple d}
    (ht : admissibleTriple d H K γ t) : traceProduct t ≠ 0 :=
  mul_ne_zero ht.2.2.2.2 (Finset.mem_erase.mp ht.2.1).1

theorem same_key_slope {q d : ℕ} {t u : Triple d} (he : traceCoordinates q d t = traceCoordinates q d u) :
    (traceSlope t : ZMod q) = (traceSlope u : ZMod q) := by
  change ((t.1 0 * t.1 1 * t.1 2 - (t.1 0 + t.1 2) : ℤ) : ZMod q) = _
  simpa only [traceCoordinates, traceSlope, outerSum, middle, sub_sub] using
    congrArg (fun y : ZMod d × (ZMod q × ZMod q) => y.2.1) he

theorem same_key_product_congruence {q d : ℕ} {γ : ZMod d} (hcop : d.Coprime q)
    {t u : Triple d} (ht : scalarTriple d γ t) (hu : scalarTriple d γ u)
    (he : traceCoordinates q d t = traceCoordinates q d u) :
    traceProduct t ≡ traceProduct u [ZMOD ((d * q : ℕ) : ℤ)] := by
  have hd (v : Triple d) (hv : scalarTriple d γ v) : (traceProduct v : ZMod d) = 2 * (1 - γ) := by
    obtain ⟨hxy, hyz, _, _⟩ := hv
    unfold traceProduct outerSum middle
    push_cast
    linear_combination hxy + hyz
  have hq' : (traceProduct t : ZMod q) = (traceProduct u : ZMod q) := by
    have h := congrArg (fun y : ZMod d × (ZMod q × ZMod q) => y.2.2) he
    change ((2 - traceProduct t : ℤ) : ZMod q) = ((2 - traceProduct u : ℤ) : ZMod q) at h
    simpa only [Int.cast_sub, Int.cast_ofNat, sub_right_inj] using h
  rw [Nat.cast_mul]
  apply (Int.modEq_and_modEq_iff_modEq_mul (m := (d : ℤ)) (n := (q : ℤ)) (by simpa using hcop)).mp
  exact ⟨(ZMod.intCast_eq_intCast_iff ..).mp ((hd t ht).trans (hd u hu).symm),
    (ZMod.intCast_eq_intCast_iff ..).mp hq'⟩

theorem coordinate_quadratic {q d : ℕ} {u t : Triple d} (hmid : middle t ≠ 0)
    (he : traceCoordinates q d t = traceCoordinates q d u) :
    quadraticValue (-(middle t)) (middle t * (traceProduct t / middle t))
      (-(traceProduct t / middle t) - traceSlope u) (t.1 0 : ZMod q) = 0 := by
  have hdiv : traceProduct t / middle t = outerSum t := Int.mul_ediv_cancel _ hmid
  rw [hdiv]
  have hs := same_key_slope he
  unfold traceSlope outerSum middle at hs
  unfold quadraticValue traceSlope outerSum middle
  push_cast at hs ⊢
  linear_combination hs

def signedDivisors (v : ℤ) : Finset ℤ :=
  (v.natAbs.divisors.image (fun k : ℕ => (k : ℤ))) ∪
  (v.natAbs.divisors.image (fun k : ℕ => -(k : ℤ)))

theorem mem_signedDivisors {v t : ℤ} (hv : v ≠ 0) (ht : t ∣ v) : t ∈ signedDivisors v := by
  have h : t.natAbs ∈ v.natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr ht, Int.natAbs_ne_zero.mpr hv⟩
  obtain he | he := Int.natAbs_eq t
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, h, he.symm⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, he.symm⟩)

theorem card_signedDivisors (v : ℤ) : (signedDivisors v).card ≤ 2 * v.natAbs.divisors.card := by
  unfold signedDivisors
  refine (Finset.card_union_le ..).trans ?_
  rw [two_mul]
  exact Nat.add_le_add Finset.card_image_le Finset.card_image_le

end BlomerPascadiResearch

end
