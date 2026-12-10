import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.NumberTheory.Chebyshev
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordDivisorWindows

namespace Conjectures.Goldbach.Ford

open Finset

private noncomputable def nearPairs (a : ℕ) (s : ℝ) : Finset (ℕ × ℕ) :=
  (a.divisors ×ˢ a.divisors).filter (fun z =>
    |Real.log z.1 - Real.log z.2 + s| ≤ Real.log 2)

private theorem nearPairs_zero (a : ℕ) : (nearPairs a 0).card = closePairs a := by
  let row (d : ℕ) := a.divisors.filter (fun e : ℕ => |Real.log d - Real.log e| ≤ Real.log 2)
  have h : nearPairs a 0 = (a.divisors.sigma row).image (fun z => (z.1, z.2)) := by
    ext z
    obtain ⟨d,e⟩ := z
    simp [nearPairs, row, and_assoc]
  rw [h, card_image_of_injective _ (fun ⟨i, a⟩ ⟨j, b⟩ h => by
    obtain rfl : i = j := congrArg Prod.fst h
    obtain rfl : a = b := congrArg Prod.snd h
    rfl), card_sigma]
  rfl

private theorem divisor_prime_step {a p d : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hd : d ∈ (a*p).divisors) : ∃ e ∈ a.divisors, d = e ∨ d = e*p := by
  obtain ⟨e, f, he, hf, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hd)
  refine ⟨e, Nat.mem_divisors.mpr ⟨he, ha.ne'⟩, ?_⟩
  rcases (Nat.dvd_prime hp).mp hf with rfl | rfl <;> simp

private theorem closePairs_prime_step {a p : ℕ} (ha : 0 < a) (hp : p.Prime) :
    closePairs (a*p) ≤ 2 * closePairs a + 2 * (nearPairs a (Real.log p)).card := by
  classical
  let U := nearPairs a 0
  let V := nearPairs a (Real.log p)
  let both (z : ℕ × ℕ) := (z.1*p, z.2*p)
  let left (z : ℕ × ℕ) := (z.1*p, z.2)
  let right (z : ℕ × ℕ) := (z.2, z.1*p)
  have cover : nearPairs (a*p) 0 ⊆ (U ∪ U.image both) ∪ (V.image left ∪ V.image right) := by
    rintro ⟨m,n⟩ h
    obtain ⟨hmn, hlog⟩ := mem_filter.mp h
    obtain ⟨d, hd, hm⟩ := divisor_prime_step ha hp (mem_product.mp hmn).1
    obtain ⟨e, he, hn⟩ := divisor_prime_step ha hp (mem_product.mp hmn).2
    have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    have he' : (e:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors he).ne'
    have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    change m = d ∨ m = d*p at hm
    change n = e ∨ n = e*p at hn
    rcases hm with hm | hm <;> rcases hn with hn | hn <;> subst m <;> subst n
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hd, he⟩, hlog⟩))
    · apply mem_union_right
      apply mem_union_right
      apply mem_image.mpr
      refine ⟨(e, d), mem_filter.mpr ⟨mem_product.mpr ⟨he, hd⟩, ?_⟩, rfl⟩
      change |Real.log e - Real.log d + Real.log p| ≤ Real.log 2
      change |Real.log d - Real.log ((e*p:ℕ):ℝ) + 0| ≤ Real.log 2 at hlog
      rw [Nat.cast_mul, Real.log_mul he' hp', add_zero] at hlog
      rwa [show Real.log e - Real.log d + Real.log p = -(Real.log d - (Real.log e + Real.log p)) by ring, abs_neg]
    · apply mem_union_right
      apply mem_union_left
      apply mem_image.mpr
      refine ⟨(d, e), mem_filter.mpr ⟨mem_product.mpr ⟨hd, he⟩, ?_⟩, rfl⟩
      change |Real.log ((d*p:ℕ):ℝ) - Real.log e + 0| ≤ Real.log 2 at hlog
      rw [Nat.cast_mul, Real.log_mul hd' hp', add_zero] at hlog
      change |Real.log d - Real.log e + Real.log p| ≤ Real.log 2
      rwa [show Real.log d - Real.log e + Real.log p = Real.log d + Real.log p - Real.log e by ring]
    · apply mem_union_left
      apply mem_union_right
      apply mem_image.mpr
      refine ⟨(d, e), mem_filter.mpr ⟨mem_product.mpr ⟨hd, he⟩, ?_⟩, rfl⟩
      change |Real.log ((d*p:ℕ):ℝ) - Real.log ((e*p:ℕ):ℝ) + 0| ≤ Real.log 2 at hlog
      simpa only [Nat.cast_mul, Real.log_mul hd' hp', Real.log_mul he' hp', add_sub_add_right_eq_sub] using hlog
  rw [← nearPairs_zero, ← nearPairs_zero]
  have hc := card_le_card cover
  have hu := card_union_le U (U.image both)
  have hv := card_union_le (V.image left) (V.image right)
  change _ ≤ 2*U.card + 2*V.card
  have := card_union_le (U ∪ U.image both) (V.image left ∪ V.image right)
  have := card_image_le (s := U) (f := both)
  have := card_image_le (s := V) (f := left)
  have := card_image_le (s := V) (f := right)
  omega

/-- Harmonic mass and its local concentration for one finite block of primes. -/
def PrimeBlockBounds (P : Finset ℕ) (m u : ℝ) : Prop :=
  (∀ p ∈ P, p.Prime) ∧ (∑ p ∈ P, (p:ℝ)⁻¹) ≤ m ∧
    ∀ t : ℝ, (∑ p ∈ P with |Real.log (p : ℕ) - t| ≤ Real.log 2, (p:ℝ)⁻¹) ≤ u

/-- A logarithmic window restricts the candidate prime to an interval of ratio four. -/
theorem primeBlockBounds_of_support {P : Finset ℕ} {m Z : ℝ} (hZ : 1 < Z)
    (hP : ∀ p ∈ P, p.Prime ∧ Z ≤ p) (hm : (∑ p ∈ P, (p:ℝ)⁻¹) ≤ m) :
    PrimeBlockBounds P m (4 * Real.log 4 / Real.log Z) := by
  refine ⟨fun p hp => (hP p hp).1, hm, ?_⟩
  intro t
  let x := Real.exp t
  let S := P.filter (fun p : ℕ => |Real.log p - t| ≤ Real.log 2)
  have hx : 0 < x := Real.exp_pos t
  have hlog := Real.log_pos hZ
  have bounds (p : ℕ) (hp : p ∈ S) : x ≤ 2*p ∧ (p:ℝ) ≤ 2*x := by
    obtain ⟨hmem, habs⟩ := mem_filter.mp hp
    have hp' : (0:ℝ) < p := by exact_mod_cast (hP p hmem).1.pos
    obtain ⟨hl, hu⟩ := abs_le.mp habs
    have h₁ := Real.exp_le_exp.mpr (show t ≤ Real.log 2 + Real.log p by linarith)
    have h₂ := Real.exp_le_exp.mpr (show Real.log p ≤ Real.log 2 + t by linarith)
    simpa only [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2), Real.exp_log hp'] using And.intro h₁ h₂
  have hs : S ⊆ Nat.primesLE ⌊2*x⌋₊ := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by positivity)).mpr (bounds p hp).2,
      (hP p (mem_filter.mp hp).1).1⟩
  have htheta : (∑ p ∈ S, Real.log p) ≤ Real.log 4 * (2*x) := by
    apply le_trans _ (Chebyshev.theta_le_log4_mul_x (by positivity))
    rw [Chebyshev.theta_eq_sum_primesLE]
    exact sum_le_sum_of_subset_of_nonneg hs fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
  have hsum : (∑ p ∈ S, (p:ℝ)⁻¹) * (x * Real.log Z) ≤ 2 * (∑ p ∈ S, Real.log p) := by
    rw [sum_mul, mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hpr, hbig⟩ := hP p (mem_filter.mp hp).1
    have hpp : (0:ℝ) < p := by exact_mod_cast hpr.pos
    have hlogp := Real.log_le_log (by linarith : 0 < Z) hbig
    rw [inv_mul_eq_div, div_le_iff₀ hpp]
    nlinarith only [mul_le_mul_of_nonneg_right (bounds p hp).1 hlog.le,
      mul_le_mul_of_nonneg_right hlogp hpp.le]
  apply (le_div_iff₀ hlog).mpr
  apply le_of_mul_le_mul_right (a := x) _ hx
  change (∑ p ∈ S, (p:ℝ)⁻¹) * Real.log Z * x ≤ 4 * Real.log 4 * x
  linarith only [hsum, htheta]

private theorem crossed_block_sum (a : ℕ) (P : Finset ℕ) {m u : ℝ}
    (h : PrimeBlockBounds P m u) :
    ∑ p ∈ P, ((nearPairs a (Real.log p)).card : ℝ) * (p:ℝ)⁻¹ ≤ a.divisors.card^2 * u := by
  classical
  let pairs := a.divisors ×ˢ a.divisors
  let good (p : ℕ) (z : ℕ × ℕ) := |Real.log p - (Real.log z.2 - Real.log z.1)| ≤ Real.log 2
  have heq (p : ℕ) : nearPairs a (Real.log p) = pairs.filter (good p) := by
    unfold nearPairs pairs good
    congr 1
    funext z
    rw [show Real.log z.1 - Real.log z.2 + Real.log p = Real.log p - (Real.log z.2 - Real.log z.1) by ring]
  have expand (p : ℕ) : ((nearPairs a (Real.log p)).card : ℝ) * (p:ℝ)⁻¹ =
      ∑ z ∈ pairs, if good p z then (p:ℝ)⁻¹ else 0 := by
    rw [heq, ← sum_filter]
    simp
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ pairs, u := by
      apply sum_le_sum
      intro z _
      rw [← sum_filter]
      exact h.2.2 _
    _ = _ := by simp [pairs, card_product, pow_two]

/-- The one-prime recursion for the harmonic sum of ordered close-divisor pairs. -/
theorem closePairs_prime_block {a : ℕ} (ha : 0 < a) (P : Finset ℕ) {m u : ℝ}
    (h : PrimeBlockBounds P m u) :
    ∑ p ∈ P, (closePairs (a*p) : ℝ) * (p:ℝ)⁻¹ ≤
      2 * (closePairs a : ℝ) * m + 2 * a.divisors.card^2 * u := by
  have hsum := sum_le_sum (s := P) (fun p hp =>
    mul_le_mul_of_nonneg_right (show (closePairs (a*p):ℝ) ≤
      2*(closePairs a:ℝ) + 2*(nearPairs a (Real.log p)).card by
      exact_mod_cast closePairs_prime_step ha (h.1 p hp)) (by positivity : 0 ≤ (p:ℝ)⁻¹))
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum] at hsum
  have hmass := mul_le_mul_of_nonneg_left h.2.1 (by positivity : 0 ≤ 2*(closePairs a:ℝ))
  have hcross := crossed_block_sum a P h
  linarith only [hsum, hmass, hcross]

private theorem divisor_count_prime {a p : ℕ} (ha : 0 < a) (hp : p.Prime) :
    (a*p).divisors.card ≤ 2*a.divisors.card := by
  have hsub : (a*p).divisors ⊆ a.divisors ∪ a.divisors.image (fun d => d*p) := by
    intro z hz
    obtain ⟨d, hd, h | h⟩ := divisor_prime_step ha hp hz
    · exact mem_union_left _ (h ▸ hd)
    · exact mem_union_right _ (mem_image.mpr ⟨d, hd, h.symm⟩)
  have := card_le_card hsub
  have := card_union_le a.divisors (a.divisors.image (fun d => d*p))
  have := card_image_le (s := a.divisors) (f := fun d => d*p)
  omega

/-- Harmonic sum over ordered prime choices, allowing repetitions for an upper bound. -/
noncomputable def orderedCloseSum : List (Finset ℕ × ℝ) → ℕ → ℝ
  | [], a => closePairs a
  | (P, _) :: blocks, a => ∑ p ∈ P, orderedCloseSum blocks (a*p) * (p:ℝ)⁻¹

/-- Cost of the last differing prime, with coefficient one on the first block entry. -/
noncomputable def blockPenalty : List (Finset ℕ × ℝ) → ℝ
  | [] => 0
  | (_, u) :: blocks => u + 2 * blockPenalty blocks

private theorem blockPenalty_nonneg {m : ℝ} (B : List (Finset ℕ × ℝ))
    (hB : ∀ v ∈ B, PrimeBlockBounds v.1 m v.2) : 0 ≤ blockPenalty B := by
  induction B with
  | nil => exact le_rfl
  | cons v vs ih =>
    obtain ⟨P, u⟩ := v
    have hu := (hB (P,u) (by simp)).2.2 0
    have hu' := (sum_nonneg (fun i _ => by positivity)).trans hu
    exact add_nonneg hu' (mul_nonneg (by norm_num) (ih (fun v hv => hB v (by simp [hv]))))

/-- Ordered form of Ford's close-divisor estimate by prime blocks (Lemma 2.3).
The bound applies also when two selected primes coincide. -/
theorem ordered_prime_block_bound {m : ℝ} (hm : 0 < m) (B : List (Finset ℕ × ℝ))
    (hB : ∀ v ∈ B, PrimeBlockBounds v.1 m v.2) (a : ℕ) (ha : 0 < a) :
    m * orderedCloseSum B a ≤
      (2*m)^B.length * (m * (closePairs a : ℝ) + (a.divisors.card : ℝ)^2 * blockPenalty B) := by
  induction B generalizing a with
  | nil => simp [orderedCloseSum, blockPenalty]
  | cons v vs ih =>
    obtain ⟨P, u⟩ := v
    have hp := hB (P,u) (by simp)
    have htail : ∀ v ∈ vs, PrimeBlockBounds v.1 m v.2 := fun v hv => hB v (by simp [hv])
    let K := (2*m)^vs.length
    let E := blockPenalty vs
    let D : ℝ := a.divisors.card
    let W (p : ℕ) : ℝ := closePairs (a*p)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hE : 0 ≤ E := blockPenalty_nonneg vs htail
    have hD : 0 ≤ D := Nat.cast_nonneg _
    have estimate (p : ℕ) (h : p ∈ P) :
        m * orderedCloseSum vs (a*p) * (p:ℝ)⁻¹ ≤
          K * (m*W p + 4*D^2*E) * (p:ℝ)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans (ih htail _ (Nat.mul_pos ha (hp.1 p h).pos))
      apply mul_le_mul_of_nonneg_left _ hK
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right _ hE
      have hτ : (((a*p).divisors.card):ℝ) ≤ 2*D := by
        dsimp [D]
        exact_mod_cast divisor_count_prime ha (hp.1 p h)
      nlinarith only [mul_self_le_mul_self (Nat.cast_nonneg _) hτ]
    let M := ∑ p ∈ P, (p:ℝ)⁻¹
    let V := ∑ p ∈ P, W p * (p:ℝ)⁻¹
    have hs : m * orderedCloseSum ((P,u)::vs) a ≤ K * (m*V + 4*D^2*E*M) := by
      calc
        _ = ∑ p ∈ P, m * orderedCloseSum vs (a*p) * (p:ℝ)⁻¹ := by simp [orderedCloseSum, mul_sum, mul_assoc]
        _ ≤ _ := sum_le_sum estimate
        _ = _ := by
          dsimp [V, M]
          simp only [mul_sum, sum_add_distrib, add_mul, mul_add, mul_assoc]
    have hV : V ≤ 2 * (closePairs a : ℝ) * m + 2 * D^2*u := closePairs_prime_block ha P hp
    have hM : M ≤ m := hp.2.1
    have hinner : m*V + 4*D^2*E*M ≤ 2*m*(m*(closePairs a:ℝ) + D^2*(u + 2*E)) := by
      nlinarith only [mul_le_mul_of_nonneg_left hV hm.le,
        mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 4*D^2*E)]
    apply hs.trans
    calc
      _ ≤ K * (2*m*(m*(closePairs a:ℝ) + D^2*(u + 2*E))) := mul_le_mul_of_nonneg_left hinner hK
      _ = _ := by simp [K, D, E, blockPenalty, pow_succ, mul_assoc]

private theorem count_extensions {α : Type*} [DecidableEq α] (P : Finset α) (k : ℕ)
    (f : Finset α → ℝ) :
    (∑ S ∈ P.powersetCard k, ∑ p ∈ P \ S, f (insert p S)) =
      (k+1 : ℝ) * ∑ S ∈ P.powersetCard (k+1), f S := by
  classical
  have hdouble : (∑ S ∈ P.powersetCard k, ∑ p ∈ P \ S, f (insert p S)) =
      ∑ S ∈ P.powersetCard (k+1), ∑ _p ∈ S, f S := by
    rw [sum_sigma', sum_sigma']
    refine sum_bij' (fun z _ => ⟨insert z.2 z.1, z.2⟩) (fun z _ => ⟨z.1.erase z.2, z.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨s,p⟩ h
      obtain ⟨hs,hp⟩ := mem_sigma.mp h
      obtain ⟨hsP,hk⟩ := mem_powersetCard.mp hs
      obtain ⟨hpP,hps⟩ := mem_sdiff.mp hp
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset hpP hsP, by rw [card_insert_of_notMem hps, hk]⟩, mem_insert_self _ _⟩
    · rintro ⟨s,p⟩ h
      obtain ⟨hs,hp⟩ := mem_sigma.mp h
      obtain ⟨hsP,hk⟩ := mem_powersetCard.mp hs
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr
        ⟨(erase_subset _ _).trans hsP, by rw [card_erase_of_mem hp, hk]; omega⟩,
        mem_sdiff.mpr ⟨hsP hp, notMem_erase _ _⟩⟩
    · rintro ⟨s,p⟩ h
      simp only [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]
    · rintro ⟨s,p⟩ h
      simp only [insert_erase (mem_sigma.mp h).2]
    · intro _ _
      rfl
  rw [hdouble, mul_sum]
  apply sum_congr rfl
  intro s hs
  simp [(mem_powersetCard.mp hs).2]

/-- Lower bound for the reciprocal products of distinct primes chosen from a single block.
It also holds for arbitrary nonnegative weights with a uniform bound on individual weights. -/
theorem distinct_block_mass {α : Type*} [DecidableEq α] (P : Finset α) (w : α → ℝ)
    (k : ℕ) {v s : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ v)
    (hm : s + k*v ≤ ∑ p ∈ P, w p) :
    s^k ≤ (k.factorial : ℝ) * ∑ S ∈ P.powersetCard k, ∏ p ∈ S, w p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkv : (k : ℝ)*v ≤ (k+1:ℕ)*v := by push_cast; linarith
    have hprev := ih (by linarith)
    have hstep (S : Finset α) (hS : S ∈ P.powersetCard k) :
        (∏ p ∈ S, w p) * s ≤ ∑ p ∈ P \ S, ∏ i ∈ insert p S, w i := by
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS
      have hdrop : ∑ p ∈ S, w p ≤ k*v := by
        calc
          _ ≤ ∑ _ ∈ S, v := sum_le_sum (fun p hp => (hw p (hsub hp)).2)
          _ = _ := by simp [hcard]
      have hrem : s ≤ ∑ p ∈ P \ S, w p := by rw [sum_sdiff_eq_sub hsub]; linarith
      calc
        _ ≤ (∏ p ∈ S, w p) * ∑ p ∈ P \ S, w p :=
          mul_le_mul_of_nonneg_left hrem (prod_nonneg (fun p hp => (hw p (hsub hp)).1))
        _ = _ := by
          rw [mul_sum]
          exact sum_congr rfl (fun p hp => by rw [prod_insert (mem_sdiff.mp hp).2, mul_comm])
    have htotal := sum_le_sum hstep
    rw [← sum_mul, count_extensions P k (fun S => ∏ p ∈ S, w p)] at htotal
    calc
      s^(k+1) ≤ ((k.factorial:ℝ) * ∑ S ∈ P.powersetCard k, ∏ p ∈ S, w p) * s := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right hprev hs
      _ = _ := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left htotal (Nat.cast_nonneg (α := ℝ) k.factorial)
      _ = _ := by rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; ring

end Conjectures.Goldbach.Ford
