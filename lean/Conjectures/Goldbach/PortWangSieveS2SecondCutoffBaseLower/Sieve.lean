import Mathlib
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.SieveLayers
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.UpperWeights

section

/-!
From an odd von Mangoldt sum to the exact prime count in the S₁ target.
The inequalities also cover prime powers and primes dividing the target.
-/

noncomputable section
namespace WangSieve
open Finset
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
open scoped Classical

def defect (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1)^2 else 0

def universal : ℝ := ∏' p : ℕ, (1 - defect p)

def divisorFactor (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1) / ((p : ℝ)-2)

def sing (N : ℕ) : ℝ := universal * divisorFactor N

def H (N : ℕ) : ℝ := sing N * (N : ℝ) / Real.log (N : ℝ)^2

def primeInputs (N : ℕ) : Finset ℕ :=
  (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)

def allowed (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun q => q.Prime ∧ 2 < q ∧ ¬ q ∣ N)

def hasSurvived (N m : ℕ) : Prop :=
  ∀ q ∈ allowed N, (q : ℝ) < (N : ℝ) ^ (9 / 100 : ℝ) → ¬ q ∣ m

def primeFlag (N p : ℕ) : ℝ :=
  if p ∈ primeInputs N ∧ hasSurvived N (N-p) then 1 else 0

def count (N : ℕ) : ℝ := ∑ p ∈ range N, primeFlag N p

def normalizedSieve (N : ℕ) : ℝ := count N / H N

theorem divisorFactor_one (N : ℕ) : 1 ≤ divisorFactor N := by
  apply one_le_prod₀
  intro p hp
  have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  exact (one_le_div (by linarith : (0:ℝ) < p-2)).mpr (by linarith)

theorem prime_divisor_sum {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ Ico 1 N with Odd n, if n.Prime ∧ n ∣ N then Real.log n else 0) ≤
      Real.log N := by
  rw [← sum_filter]
  let S := ((Ico 1 N).filter Odd).filter (fun n => n.Prime ∧ n ∣ N)
  have hs : S ⊆ N.primeFactors := by
    intro n hn
    obtain ⟨hp, hd⟩ := (mem_filter.mp hn).2
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, hN.ne'⟩
  have hp (n : ℕ) (hn : n ∈ S) : 0 < (n:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (hs hn)).pos
  have hprod : (∏ n ∈ S, n) ≤ N :=
    le_trans (prod_le_prod_of_subset_of_one_le hs
      (fun n hn _ => (Nat.prime_of_mem_primeFactors hn).pos))
      (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))
  change (∑ n ∈ S, Real.log n) ≤ _
  rw [← Real.log_prod (fun n hn => (hp n hn).ne')]
  exact Real.log_le_log (prod_pos hp) (by rw [← Nat.cast_prod]; exact_mod_cast hprod)

theorem nonprime_sum {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ Ico 1 N with Odd n, if ¬n.Prime then vonMangoldt n else 0) ≤
      2 * Real.sqrt N * Real.log N := by
  have h := Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ N by exact_mod_cast hN)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  rw [← sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) h
  · intro n hn
    obtain ⟨hx,hp⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp hx).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,h₂.le⟩, hp⟩
  · exact fun _ _ _ => vonMangoldt_nonneg

private theorem term_bound {N n : ℕ} (hn : n ∈ Ico 1 N) {s : ℕ → ℝ}
    (hs : ∀ m ≠ 0, s m ≤ if hasSurvived N m then 1 else 0) :
    vonMangoldt n * s (N-n) ≤ Real.log N * primeFlag N n +
      (if n.Prime ∧ n ∣ N then Real.log n else 0) +
      (if ¬n.Prime then vonMangoldt n else 0) := by
  have hlt := (mem_Ico.mp hn).2
  have h := hs (N-n) (Nat.sub_ne_zero_of_lt hlt)
  have h1 : s (N-n) ≤ 1 := h.trans (by split <;> norm_num)
  by_cases hp : n.Prime
  · have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg _
    have hNn := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast hp.pos)
      (Nat.cast_le (α := ℝ) |>.mpr hlt.le)
    rw [vonMangoldt_apply_prime hp]
    by_cases hd : n ∣ N
    · simpa [primeFlag, primeInputs, hd, hp] using mul_le_of_le_one_right hl h1
    · by_cases hsur : hasSurvived N (N-n)
      · simpa [primeFlag, primeInputs, hd, hp, hlt, hsur] using
          (mul_le_of_le_one_right hl h1).trans hNn
      · rw [ite_eq_right hsur] at h
        simpa [primeFlag, hp, hd, hsur] using mul_nonpos_of_nonneg_of_nonpos hl h
  · simpa [primeFlag, primeInputs, hp] using mul_le_of_le_one_right vonMangoldt_nonneg h1

theorem count_comparison {N : ℕ} (hN : 0 < N) {s : ℕ → ℝ}
    (hs : ∀ m ≠ 0, s m ≤ if hasSurvived N m then 1 else 0) :
    (∑ n ∈ Ico 1 N with Odd n, vonMangoldt n * s (N-n)) ≤
      Real.log N * count N + Real.log N + 2 * Real.sqrt N * Real.log N := by
  have hsum := sum_le_sum (s := (Ico 1 N).filter Odd)
    (fun n hn => term_bound (mem_filter.mp hn).1 hs)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hsum
  refine hsum.trans (add_le_add (add_le_add ?_ (prime_divisor_sum hN)) (nonprime_sum hN))
  apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun n hn => mem_range.mpr (mem_Ico.mp (mem_filter.mp hn).1).2
  · intro n _ _
    unfold primeFlag
    split <;> norm_num

end WangSieve

end
end

section

/-!
Four odd prefixes at which the descending lower-sieve expansion is stopped.
Prime sizes are rounded up on a dyadic grid. On the sieve support the
cut at 9/100 still gives an upper bound and keeps the endpoint fixed.
-/

noncomputable section
namespace WangS1
open Finset

def bin (k p : ℕ) : ℝ :=
  min (9 / 100) (((Nat.log 2 p + 1 : ℕ) : ℝ) / (k : ℝ))

def badDepth (i : Fin 4) : ℕ :=
  if i.val < 2 then 7 else if i.val = 2 then 9 else 11

def finalPair (s : Finset ℕ) (p q : ℕ) : Prop :=
  p ∈ s ∧ q ∈ s.erase p ∧ (∀ r ∈ s, p ≤ r) ∧ ∀ r ∈ s.erase p, q ≤ r

def largeSeven (k : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, 5815/100000 ≤ bin k p ∧ 9994/10000 ≤ 2 * (∑ r ∈ s, bin k r) + bin k p

def leftBand (x : ℝ) : Prop :=
  (425/10000 ≤ x ∧ x ≤ 466/10000) ∨ (81/1000 ≤ x ∧ x ≤ 9/100)

def leftSeven (k : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, leftBand (bin k p)

def rightBand (lo x : ℝ) : Prop :=
  (lo ≤ x ∧ x ≤ 351/10000) ∨ (581/10000 ≤ x ∧ x ≤ 9/100)

def rightNine (k : ℕ) (s : Finset ℕ) : Prop :=
  ∃ p q : ℕ, finalPair s p q ∧
    4842/10000 ≤ (∑ r ∈ s.erase p, bin k r) ∧
    (∀ r ∈ (s.erase p).erase q, rightBand (29/1000) (bin k r)) ∧
    2905/100000 ≤ bin k q ∧ bin k q ≤ 3106/100000 ∧
    27/1000 ≤ bin k p ∧ 581/10000 ≤ bin k p + bin k q

def rightEleven (k : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, rightBand (27/1000) (bin k p)

def evenCut (k : ℕ) (s : Finset ℕ) : Prop :=
  ∃ p q : ℕ, finalPair s p q ∧
    (∑ r ∈ s.erase p, bin k r) + 2 * bin k q ≤ 54633/100000

def bad (k : ℕ) (i : Fin 4) (s : Finset ℕ) : Prop :=
  s.card = badDepth i ∧ (∀ p ∈ s, (p : ℝ) ≤ (2 ^ k : ℝ) ^ (9/100 : ℝ)) ∧
    evenCut k s ∧
    if i.val = 0 then largeSeven k s else if i.val = 1 then leftSeven k s
    else if i.val = 2 then rightNine k s else rightEleven k s

theorem bad_card {k : ℕ} {i : Fin 4} {s : Finset ℕ} (h : bad k i s) :
    s.card = badDepth i := h.1

theorem bad_odd (k : ℕ) (i : Fin 4) (s : Finset ℕ) (h : bad k i s) : Odd s.card := by
  rw [bad_card h]
  fin_cases i <;> norm_num [badDepth]

theorem finalPair_unique {s : Finset ℕ} {p q a b : ℕ}
    (h : finalPair s p q) (h' : finalPair s a b) : p = a ∧ q = b := by
  obtain ⟨hp,hq,hm,hn⟩ := h
  obtain ⟨ha,hb,hi,hj⟩ := h'
  have he := le_antisymm (hm a ha) (hi p hp)
  subst a
  exact ⟨rfl,le_antisymm (hn b hb) (hj q hq)⟩

end WangS1

end
end

section

/-!
An initial segment of a finite set of distinct primes is the set of elements
at least as large as a given one. The four exceptional families need
not be pairwise disjoint.
-/
noncomputable section
namespace WangSieve
open Finset
open scoped Classical

def Covered (bad : Fin 4 → Finset ℕ → Prop) (s : Finset ℕ) : Prop :=
  ∃ p ∈ s, ∃ i, bad i (s.filter (fun q => p ≤ q))

def badSets (bad : Fin 4 → Finset ℕ → Prop) (i : Fin 4) (Q : Finset ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (bad i)

theorem mem_badSets {bad : Fin 4 → Finset ℕ → Prop} {i : Fin 4} {Q s : Finset ℕ} :
    s ∈ badSets bad i Q ↔ s ⊆ Q ∧ bad i s := by
  simp [badSets]

def mark (d : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n = d ∧ n ≠ 0 then 1 else 0
  map_zero' := by simp

theorem mark_apply (d n : ℕ) : mark d n = if n = d ∧ n ≠ 0 then 1 else 0 := rfl

def marked (bad : Fin 4 → Finset ℕ → Prop) (i : Fin 4) (Q : Finset ℕ) :
    ArithmeticFunction ℝ :=
  ∑ s ∈ badSets bad i Q, mark (s.prod id)

def mask (bad : Fin 4 → Finset ℕ → Prop) (f : Finset ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  if Covered bad s then 0 else f s

end WangSieve

end
end

section

/-!
A factorial upper bound on sums over unordered sets with nonnegative weights.
-/

noncomputable section
namespace WangSieve

open Finset

private theorem pow_linear_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) :
    x^(j+1) + ((j:ℝ)+1) * y * x^j ≤ (x+y)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hn : 0 ≤ ((j:ℝ)+1)*y^2*x^j := by positivity
    refine le_trans ?_ (show (x^(j+1) + ((j:ℝ)+1)*y*x^j)*(x+y) ≤ (x+y)^(j+1+1)
      from (mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)).trans_eq (pow_succ _ _).symm)
    rw [Nat.cast_succ, pow_succ x (j+1), pow_succ x j]
    linarith only [hn]

theorem powersetCard_split {Q : Finset ℕ} {p : ℕ} (hp : p ∉ Q) (g : ℕ → ℝ) (j : ℕ) :
    (∑ s ∈ (insert p Q).powersetCard (j+1), ∏ r ∈ s, g r) =
      (∑ s ∈ Q.powersetCard (j+1), ∏ r ∈ s, g r) +
      g p * ∑ s ∈ Q.powersetCard j, ∏ r ∈ s, g r := by
  have hnot {s : Finset ℕ} {a : ℕ} (hs : s ∈ Q.powersetCard a) : p ∉ s :=
    fun h => hp ((mem_powersetCard.mp hs).1 h)
  have hd : Disjoint (Q.powersetCard (j+1)) ((Q.powersetCard j).image (insert p)) := by
    refine disjoint_left.mpr ?_
    intro s hs h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact hnot hs (mem_insert_self _ _)
  have hinj : Set.InjOn (fun s : Finset ℕ => insert p s) (Q.powersetCard j : Set (Finset ℕ)) := by
    intro s hs t ht h
    have h' := congrArg (fun u : Finset ℕ => u.erase p) h
    simpa only [erase_insert (hnot hs), erase_insert (hnot ht)] using h'
  rw [powersetCard_succ_insert hp, sum_union hd, sum_image hinj, mul_sum]
  congr 1
  apply sum_congr rfl
  intro s hs
  rw [prod_insert (hnot hs)]

private theorem powersetCard_mul_factorial (Q : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ Q, 0 ≤ g p) (j : ℕ) :
    (∑ s ∈ Q.powersetCard j, ∏ p ∈ s, g p) * (j.factorial:ℝ) ≤ (∑ p ∈ Q, g p)^j := by
  induction Q using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp
    | succ j =>
      rw [powersetCard_eq_empty.mpr (by simp : (∅ : Finset ℕ).card < j+1)]
      simp
  | @insert p Q hp ih =>
    have hp0 := hg p (mem_insert_self _ _)
    have hg' : ∀ q ∈ Q, 0 ≤ g q := fun q h => hg q (mem_insert_of_mem h)
    cases j with
    | zero => simp
    | succ j =>
      rw [powersetCard_split hp, sum_insert hp, add_comm (g p)]
      refine le_trans ?_ (pow_linear_le (sum_nonneg hg') hp0 j)
      rw [add_mul]
      refine add_le_add (ih hg' (j+1)) ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        (ih hg' j) (by positivity : 0 ≤ ((j:ℝ)+1)*g p))
      ring

theorem powersetCard_weight_le (Q : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ Q, 0 ≤ g p) (j : ℕ) :
    (∑ s ∈ Q.powersetCard j, ∏ p ∈ s, g p) ≤ (∑ p ∈ Q, g p)^j / (j.factorial:ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  exact powersetCard_mul_factorial Q g hg j

end WangSieve

end
end

section

/-! Normalization and explicit slack for S₁. -/

noncomputable section
namespace WangSieve

open Filter Finset
open ArithmeticFunction (vonMangoldt)
open scoped Classical

def base (N : ℕ) : ℝ := sing N * (N:ℝ) / Real.log N

theorem sing_lower (h : 1/2 ≤ universal) (N : ℕ) : 1/2 ≤ sing N := by
  exact h.trans (le_mul_of_one_le_right (by linarith) (divisorFactor_one N))

theorem base_pos {N : ℕ} (h : 1/2 ≤ universal) (hN : 1 < N) : 0 < base N := by
  have hs := sing_lower h N
  have hs' : 0 < sing N := by linarith
  have h0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  exact div_pos (mul_pos hs' h0) (Real.log_pos (by exact_mod_cast hN))

theorem base_eq {N : ℕ} (hN : 1 < N) : base N = Real.log N * H N := by
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  unfold base H
  field_simp

private theorem log_sq_small :
    ∀ᶠ N : ℕ in atTop,
      Real.log N ^ 2 ≤ (1/100000000 : ℝ) * Real.sqrt N := by
  have ho := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/100000000)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho] with N hn
  rw [Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ((1:ℝ)/2))] at hn
  exact (le_abs_self _).trans hn

theorem count_error (h : 1/2 ≤ universal) :
    ∀ᶠ N : ℕ in atTop,
      Real.log N + 2 * Real.sqrt N * Real.log N ≤ 1/10000000 * base N := by
  filter_upwards [log_sq_small, eventually_gt_atTop 1] with N hs hN
  have ho : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  have hr : 1 ≤ Real.sqrt N := by
    simpa using Real.sqrt_le_sqrt ho
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  rw [base, ← mul_div_assoc, le_div_iff₀ hl]
  calc
    _ = (1 + 2 * Real.sqrt N) * Real.log N ^ 2 := by ring
    _ ≤ 3 * Real.sqrt N * (1/100000000 * Real.sqrt N) :=
      mul_le_mul (by linarith) hs (sq_nonneg _) (by positivity)
    _ = (3/100000000) * N := by
      rw [show 3 * Real.sqrt N * (1/100000000 * Real.sqrt N) =
        (3/100000000)*Real.sqrt N ^ 2 by ring, Real.sq_sqrt (Nat.cast_nonneg _)]
    _ ≤ 1/10000000 * (sing N * N) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [sing_lower h N]) (by positivity)

theorem finish_count (h : 1/2 ≤ universal) :
    ∀ᶠ N : ℕ in atTop, ∀ s : ℕ → ℝ,
    (∀ m ≠ 0, s m ≤ if hasSurvived N m then 1 else 0) →
    (124757968 / 10000000 : ℝ) * base N ≤
      (∑ n ∈ Ico 1 N with Odd n, vonMangoldt n * s (N-n)) →
    (9356847524533 / 750000000000 : ℝ) ≤ normalizedSieve N := by
  filter_upwards [count_error h, eventually_gt_atTop 1] with N he hN s hs hsum
  have hv := hsum.trans (count_comparison (by omega : 0 < N) hs)
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hb := base_pos h hN
  have hH : 0 < H N := by
    have h0 := hb
    rw [base_eq hN] at h0
    exact pos_of_mul_pos_right h0 hl.le
  rw [normalizedSieve, le_div_iff₀ hH]
  apply le_of_mul_le_mul_left _ hl
  rw [← mul_assoc, mul_comm (Real.log _), mul_assoc, ← base_eq hN]
  linarith only [he, hv, hb]

end WangSieve

end
end

section

/-!
Squarefree divisors, finite subsets and densities with denominator φ(d).
The passage from squarefree divisors to the powerset uses the same Mathlib
identity as SieveLayers.lean in FouvryIwaniec1983GoldbachUpperBound34over9,
adapted there from logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangSieve
open Finset
open scoped Classical

theorem arith_sum_apply {ι : Type*} (S : Finset ι) (f : ι → ArithmeticFunction ℝ) (n : ℕ) :
    (∑ i ∈ S, f i) n = ∑ i ∈ S, f i n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi, add_apply, ih]

theorem sum_on_support {S T : Finset ℕ} {f : ℕ → ℝ}
    (hs : ∀ n ∈ S, f n ≠ 0 → n ∈ T) (ht : ∀ n ∈ T, f n ≠ 0 → n ∈ S) :
    ∑ n ∈ S, f n = ∑ n ∈ T, f n := by
  trans ∑ n ∈ S ∩ T, f n
  · symm
    apply sum_subset inter_subset_left
    exact fun n hn hnot => Classical.byContradiction fun h => hnot (mem_inter.mpr ⟨hn, hs n hn h⟩)
  · apply sum_subset inter_subset_right
    exact fun n hn hnot => Classical.byContradiction fun h => hnot (mem_inter.mpr ⟨ht n hn h, hn⟩)

theorem primeSet_prod_pos {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) :
    0 < Q.prod id := Finset.prod_pos (fun p hp => (hQ p hp).pos)

theorem primeSet_factors {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) :
    (Q.prod id).primeFactors = Q := Nat.primeFactors_prod hQ

theorem sum_divisors_primeSet {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (f : ℕ → ℝ) :
    ∑ d ∈ (Q.prod id).divisors, f d =
      ∑ s ∈ Q.powerset, f (s.prod id) := by
  have hsq : Squarefree (Q.prod id) := by
    have h := Nat.squarefree_prod_primeFactors (Q.prod id)
    rwa [primeSet_factors hQ] at h
  simpa only [Nat.divisors_filter_squarefree_of_squarefree hsq, Nat.factors_eq,
    List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val, primeSet_factors hQ] using
    (Nat.sum_divisors_filter_squarefree (f := f) hsq.ne_zero)

theorem primeSet_prod_dvd_iff {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {n : ℕ}
    (hn : n ≠ 0) : Q.prod id ∣ n ↔ ∀ p ∈ Q, p ∣ n := by
  constructor
  · exact fun h p hp => dvd_trans (dvd_prod_of_mem id hp) h
  · intro h
    have hs : Q ⊆ n.primeFactors :=
      fun p hp => Nat.mem_primeFactors.mpr ⟨hQ p hp, h p hp, hn⟩
    exact dvd_trans (prod_dvd_prod_of_subset Q n.primeFactors id hs)
      (Nat.prod_primeFactors_dvd n)

theorem sum_on_primeSet {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (f : ℕ → ℝ)
    (hf : ∀ n, f n ≠ 0 → n ∈ (Q.prod id).divisors) {m : ℕ} (hm : m ≠ 0) :
    ∑ n ∈ m.divisors, f n = ∑ s ∈ (Q ∩ m.primeFactors).powerset, f (s.prod id) := by
  let d := (Q.prod id).gcd m
  have hd1 : d ∣ Q.prod id := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ m := Nat.gcd_dvd_right _ _
  have hd : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd2 (Nat.pos_of_ne_zero hm)).ne'
  have hsq : Squarefree d := by
    have h := Nat.squarefree_prod_primeFactors (Q.prod id)
    rw [primeSet_factors hQ] at h
    exact h.squarefree_of_dvd hd1
  have hfac : d.primeFactors = Q ∩ m.primeFactors := by
    rw [Nat.primeFactors_gcd (primeSet_prod_pos hQ).ne' hm, primeSet_factors hQ]
  trans ∑ n ∈ d.divisors, f n
  · apply sum_on_support
    · exact fun n hn h => Nat.mem_divisors.mpr ⟨Nat.dvd_gcd
        (Nat.mem_divisors.mp (hf n h)).1 (Nat.mem_divisors.mp hn).1, hd⟩
    · exact fun _ hn _ => Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hn).1.trans hd2, hm⟩
  · simpa only [Nat.divisors_filter_squarefree_of_squarefree hsq, Nat.factors_eq,
      List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val, hfac] using
      (Nat.sum_divisors_filter_squarefree (f := f) hd)

def phiWeight (p : ℕ) : ℝ := 1 / ((p:ℝ)-1)

theorem phiWeight_bounds {p : ℕ} (hp : 2 < p) :
    0 ≤ phiWeight p ∧ phiWeight p ≤ 1 := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  have hp' : 0 < (p:ℝ)-1 := by linarith
  exact ⟨by unfold phiWeight; positivity, (div_le_one hp').mpr (by linarith)⟩

theorem phiWeight_prod {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, phiWeight p = 1 / ((s.prod id).totient : ℝ) := by
  have h := Nat.totient_mul_prod_primeFactors (s.prod id)
  rw [primeSet_factors hs, mul_comm (s.prod id).totient] at h
  have h' : (s.prod id).totient = ∏ p ∈ s, (p-1) :=
    Nat.eq_of_mul_eq_mul_left (primeSet_prod_pos hs) h
  unfold phiWeight
  rw [prod_div_distrib, prod_const_one, h', Nat.cast_prod]
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (hs p hp).pos, Nat.cast_one]

theorem marked_support {bad : Fin 4 → Finset ℕ → Prop} {i : Fin 4} {Q : Finset ℕ}
    {n : ℕ} (hn : marked bad i Q n ≠ 0) :
    ∃ s ∈ badSets bad i Q, n = s.prod id := by
  rw [marked, arith_sum_apply] at hn
  obtain ⟨s, hs, h⟩ := exists_ne_zero_of_sum_ne_zero hn
  rw [mark_apply] at h
  refine ⟨s, hs, ?_⟩
  by_contra he
  exact h (ite_eq_right (fun hc => he hc.1))

theorem marked_prod {bad : Fin 4 → Finset ℕ → Prop} {i : Fin 4} {Q s : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) (hs : s ⊆ Q) :
    marked bad i Q (s.prod id) = if bad i s then 1 else 0 := by
  have hps := fun p hp => hQ p (hs hp)
  rw [marked, arith_sum_apply]
  trans ∑ t ∈ badSets bad i Q, if t = s then (1:ℝ) else 0
  · apply sum_congr rfl
    intro t ht
    have hpt := fun p hp => hQ p ((mem_badSets.mp ht).1 hp)
    by_cases he : t = s
    · subst t
      rw [mark_apply, ite_eq_left ⟨rfl, (primeSet_prod_pos hps).ne'⟩, ite_eq_left rfl]
    · have hne : s.prod id ≠ t.prod id := by
        intro h
        apply he
        rw [← primeSet_factors hpt, ← h, primeSet_factors hps]
      rw [mark_apply, ite_eq_right (fun hc => hne hc.1), ite_eq_right he]
  · simp [mem_badSets, hs]

theorem sum_marked {bad : Fin 4 → Finset ℕ → Prop} {i : Fin 4} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) {m : ℕ} (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, marked bad i Q d) =
      ((badSets bad i (Q ∩ m.primeFactors)).card : ℝ) := by
  have hs (d) (hd : marked bad i Q d ≠ 0) : d ∈ (Q.prod id).divisors := by
    obtain ⟨s,h,he⟩ := marked_support hd
    rw [he]
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ id (mem_badSets.mp h).1,
      (primeSet_prod_pos hQ).ne'⟩
  rw [sum_on_primeSet hQ _ hs hm]
  trans ∑ s ∈ (Q ∩ m.primeFactors).powerset, if bad i s then (1:ℝ) else 0
  · exact sum_congr rfl (fun _ h => marked_prod hQ ((mem_powerset.mp h).trans inter_subset_left))
  · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, badSets]

end WangSieve

end
end

section

noncomputable section
namespace WangSieve

open Finset Dyadic2k.RI
open scoped Classical

def goodLower (bad : Fin 4 → Finset ℕ → Prop) (Q : Finset ℕ) (D : ℕ) :
    ArithmeticFunction ℝ where
  toFun d := if Covered bad d.primeFactors then 0 else rosserArithmeticWeight Q D false d
  map_zero' := by simp

theorem goodLower_apply (bad : Fin 4 → Finset ℕ → Prop) (Q : Finset ℕ) (D d : ℕ) :
    goodLower bad Q D d =
      if Covered bad d.primeFactors then 0 else rosserArithmeticWeight Q D false d :=
  rfl

theorem goodLower_ne_zero {bad : Fin 4 → Finset ℕ → Prop} {Q : Finset ℕ} {D d : ℕ}
    (h : goodLower bad Q D d ≠ 0) : rosserArithmeticWeight Q D false d ≠ 0 := by
  intro he
  simp [goodLower_apply, he] at h

theorem goodLower_abs_le_one (bad : Fin 4 → Finset ℕ → Prop) (Q : Finset ℕ) (D d : ℕ) :
    |goodLower bad Q D d| ≤ 1 := by
  rw [goodLower_apply]
  split
  · norm_num
  · apply rosserArithmeticWeight_abs_le_one

end WangSieve

end
end

section

/-!
When a lower Rosser inclusion-exclusion tree is pruned at odd prefixes,
all removed weights together have a nonpositive sum on every powerset.
Any increase in that sum is paid for by exceptional subsets containing
the least available prime. This proof permits overlapping exceptional families.
-/

noncomputable section
namespace WangSieve
open Finset
open scoped Classical

variable {bad : Fin 4 → Finset ℕ → Prop} {f : Finset ℕ → ℝ}

theorem covered_insert {q : ℕ} {s : Finset ℕ} (hq : ∀ p ∈ s, q < p) :
    Covered bad (insert q s) ↔ Covered bad s ∨ ∃ i, bad i (insert q s) := by
  have hmin : (insert q s).filter (fun p => q ≤ p) = insert q s := by
    refine filter_eq_self.mpr ?_
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact le_rfl
    · exact (hq p hp).le
  have hge (p) (hp : p ∈ s) :
      (insert q s).filter (fun r => p ≤ r) = s.filter (fun r => p ≤ r) := by
    simp [Finset.filter_insert, not_le.mpr (hq p hp)]
  constructor
  · rintro ⟨p, hp, i, hi⟩
    rcases mem_insert.mp hp with rfl | hp
    · rw [hmin] at hi
      exact Or.inr ⟨i, hi⟩
    · rw [hge p hp] at hi
      exact Or.inl ⟨p, hp, i, hi⟩
  · rintro (⟨p,hp,i,hi⟩ | ⟨i,hi⟩)
    · exact ⟨p, mem_insert_of_mem hp, i, by rwa [hge p hp]⟩
    · exact ⟨q, mem_insert_self _ _, i, by rwa [hmin]⟩

/-- The exceptional predicate may also depend on the large ambient set Q.
All assumptions are local to subsets of Q. -/
structure MaskData (bad : Fin 4 → Finset ℕ → Prop) (Q : Finset ℕ) (f : Finset ℕ → ℝ) :
    Prop where
  pair : ∀ q ∈ Q, ∀ s ⊆ Q, (∀ p ∈ s, q < p) → f s + f (insert q s) ≤ 0
  bad_nonpos : ∀ i s, s ⊆ Q → bad i s → f s ≤ 0
  le_one : ∀ s, s ⊆ Q → f s ≤ 1

namespace MaskData
variable {Q S : Finset ℕ} (h : MaskData bad Q f)

include h

theorem before_le_mask {q : ℕ} (hq : q ∈ Q) {s : Finset ℕ} (hs : s ⊆ Q)
    (hmin : ∀ p ∈ s, q < p) :
    f s + f (insert q s) ≤ mask bad f s + mask bad f (insert q s) := by
  have hp := h.pair q hq s hs hmin
  by_cases ha : Covered bad s
  · have hb := (covered_insert hmin).mpr (Or.inl ha)
    simpa [mask, ha, hb] using hp
  · by_cases hb : Covered bad (insert q s)
    · obtain ⟨i,hi⟩ := ((covered_insert hmin).mp hb).resolve_left ha
      simp only [mask, ite_eq_right ha, ite_eq_left hb]
      exact add_le_add le_rfl (h.bad_nonpos i _ (insert_subset hq hs) hi)
    · simp [mask, ha, hb]

theorem before_sum_le_mask (hS : S ⊆ Q) :
    ∑ s ∈ S.powerset, f s ≤ ∑ s ∈ S.powerset, mask bad f s := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [mask, Covered]
  let q := S.min' hne
  have hq : q ∈ S := S.min'_mem hne
  rw [← insert_erase hq, sum_powerset_insert (notMem_erase q S),
    sum_powerset_insert (notMem_erase q S), ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro s hs
  have hs' := mem_powerset.mp hs
  refine h.before_le_mask (hS hq) (hs'.trans ((erase_subset q S).trans hS)) ?_
  intro p hp
  obtain ⟨hne,hpS⟩ := mem_erase.mp (hs' hp)
  exact lt_of_le_of_ne (S.min'_le p hpS) hne.symm

theorem mask_sum_le (hS : S ⊆ Q) (C : Fin 4 → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hcover : ∀ q ∈ S, (∀ p ∈ S, q ≤ p) →
      ∀ i s, s ⊆ S → bad i s → q ∈ s → 1 ≤ C i) :
    ∑ s ∈ S.powerset, mask bad f s ≤ (if S = ∅ then (1:ℝ) else 0) +
      ∑ i, ((badSets bad i S).card : ℝ) * C i := by
  let loss := fun s : Finset ℕ => ∑ i, if bad i s then C i else 0
  have hl (s : Finset ℕ) : 0 ≤ loss s := by
    apply sum_nonneg
    intro i _
    split
    · exact hC i
    · exact le_rfl
  have heq : ∑ s ∈ S.powerset, loss s =
      ∑ i, ((badSets bad i S).card : ℝ) * C i := by
    unfold loss
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rw [← heq, ← sub_le_iff_le_add, ← sum_sub_distrib]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [powerset_empty, sum_singleton, ite_true]
    have h0 := h.le_one ∅ (empty_subset _)
    have h1 := hl ∅
    rw [mask, ite_eq_right (by simp [Covered])]
    linarith
  rw [ite_eq_right hne.ne_empty]
  let q := S.min' hne
  have hq : q ∈ S := S.min'_mem hne
  have hqmin : ∀ p ∈ S, q ≤ p := fun p hp => S.min'_le p hp
  rw [← insert_erase hq, sum_powerset_insert (notMem_erase q S), ← sum_add_distrib]
  apply sum_nonpos
  intro s hs
  have hs' := mem_powerset.mp hs
  have hsS := hs'.trans (erase_subset q S)
  have hsQ := hsS.trans hS
  have hmin : ∀ p ∈ s, q < p := by
    intro p hp
    obtain ⟨hnep,hpS⟩ := mem_erase.mp (hs' hp)
    exact lt_of_le_of_ne (hqmin p hpS) hnep.symm
  have ha := hl s
  have hb := hl (insert q s)
  by_cases h₁ : Covered bad s
  · have h₂ := (covered_insert hmin).mpr (Or.inl h₁)
    simp only [mask, ite_eq_left h₁, ite_eq_left h₂]
    linarith only [ha, hb]
  · by_cases h₂ : Covered bad (insert q s)
    · obtain ⟨i,hi⟩ := ((covered_insert hmin).mp h₂).resolve_left h₁
      have hi1 : 1 ≤ C i := hcover q hq hqmin i _ (insert_subset hq hsS) hi (mem_insert_self _ _)
      have hi2 : C i ≤ loss (insert q s) := by
        have ht : 0 ≤ (fun i => if bad i (insert q s) then C i else 0) := by
          intro i
          simp only [Pi.zero_apply]
          split
          · exact hC i
          · exact le_rfl
        simpa only [ite_eq_left hi] using single_le_sum
          (f := fun i => if bad i (insert q s) then C i else 0) (fun i _ => ht i) (mem_univ i)
      simp only [mask, ite_eq_right h₁, ite_eq_left h₂]
      linarith only [ha, hi1, hi2, h.le_one s hsQ]
    · simp only [mask, ite_eq_right h₁, ite_eq_right h₂]
      linarith only [ha, hb, h.pair q (hS hq) s hsQ hmin]

end MaskData

/-- Extension of a powerset inequality to independent selections of
each prime with its prescribed probability g p. -/
theorem weight_nonneg (Q : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ Q, 0 ≤ g p ∧ g p ≤ 1) (w : Finset ℕ → ℝ)
    (hw : ∀ S ⊆ Q, 0 ≤ ∑ s ∈ S.powerset, w s) :
    0 ≤ ∑ s ∈ Q.powerset, w s * ∏ p ∈ s, g p := by
  induction Q using Finset.induction_on generalizing w with
  | empty => simpa using hw ∅ (by simp)
  | @insert p Q hp ih =>
    have hQ : Q ⊆ insert p Q := subset_insert _ _
    have hgQ := fun q hq => hg q (hQ hq)
    have hg' := hg p (mem_insert_self _ _)
    have h₀ := ih hgQ w (fun _ hs => hw _ (hs.trans hQ))
    let w' := fun s : Finset ℕ => w s + w (insert p s)
    have hw' : ∀ S ⊆ Q, 0 ≤ ∑ s ∈ S.powerset, w' s := by
      intro S hS
      have h := hw (insert p S) (insert_subset_insert p hS)
      rw [sum_powerset_insert (show p ∉ S from fun he => hp (hS he)), ← sum_add_distrib] at h
      exact h
    have h₁ := ih hgQ w' hw'
    refine (add_nonneg (mul_nonneg (sub_nonneg.mpr hg'.2) h₀) (mul_nonneg hg'.1 h₁)).trans_eq ?_
    rw [sum_powerset_insert hp, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    rw [prod_insert (show p ∉ s from fun he => hp (mem_powerset.mp hs he))]
    unfold w'
    ring

theorem MaskData.weighted_le {Q : Finset ℕ} (h : MaskData bad Q f) (g : ℕ → ℝ)
    (hg : ∀ p ∈ Q, 0 ≤ g p ∧ g p ≤ 1) :
    (∑ s ∈ Q.powerset, f s * ∏ p ∈ s, g p) ≤
      ∑ s ∈ Q.powerset, mask bad f s * ∏ p ∈ s, g p := by
  have hw : ∀ S ⊆ Q, 0 ≤ ∑ s ∈ S.powerset, (mask bad f s - f s) := by
    intro S hS
    rw [sum_sub_distrib]
    exact sub_nonneg.mpr (h.before_sum_le_mask hS)
  have h' := weight_nonneg Q g hg (fun s => mask bad f s - f s) hw
  simpa only [sub_mul, sum_sub_distrib, sub_nonneg] using h'

end WangSieve

end
end

section

/-! Common parameters of the four repairs and the two Rosser levels. -/
noncomputable section
namespace WangSieve
open Finset Filter

def primeSet (a : ℝ) (N : ℕ) : Finset ℕ :=
  ((range (⌊(N:ℝ)^a⌋₊ + 1)).filter (fun p => p.Prime ∧ Odd p)).filter (fun p => ¬ p ∣ N)

def band (η a : ℝ) (N : ℕ) := primeSet a N \ primeSet η N

def largeQ (η : ℝ) (N : ℕ) := band η (9/100) N

def smallLevel (N : ℕ) := ⌊(N : ℝ) ^ (1/100000 : ℝ)⌋₊
def lowerLevel (N : ℕ) := ⌊(N : ℝ) ^ (54632/100000 : ℝ)⌋₊
def upperLevel (N : ℕ) := ⌊(N : ℝ) ^ (49/100 : ℝ)⌋₊
def totalLevel (k : ℕ) := ⌊((2^k : ℕ):ℝ) ^ (10927/20000 : ℝ)⌋₊

def repairExp (i : Fin 4) : ℝ :=
  if i.val = 0 then 135/10000 else if i.val = 1 then 47/10000
  else if i.val = 2 then 4/1000 else 34/10000

def repairLevel (i : Fin 4) (N : ℕ) :=
  ⌊(N:ℝ) ^ (3 * repairExp i + 1/10000)⌋₊

def repairQ (η : ℝ) (i : Fin 4) (N : ℕ) := band η (repairExp i) N

def badLimit (i : Fin 4) : ℝ :=
  if i.val = 0 then 105/1000000000 else if i.val = 1 then 24/10000000000
  else if i.val = 2 then 64/10000000000 else 6/10000000000

def markExp (i : Fin 4) : ℝ :=
  if i.val = 0 then 48818/100000 else if i.val = 1 then 50383/100000
  else if i.val = 2 then 51733/100000 else 51933/100000

def markLevel (i : Fin 4) (k : ℕ) := ⌊((2^k:ℕ):ℝ) ^ markExp i⌋₊

def MarkEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ i : Fin 4, ∀ Q : Finset ℕ,
    (∀ p ∈ Q, p.Prime ∧ Odd p) →
    (∑ s ∈ badSets (WangS1.bad k) i Q, ∏ p ∈ s, phiWeight p) ≤ badLimit i + ε

end WangSieve

end
end

section

/-!
Pruning and the odd totient mass. The Rosser pairing and its identification
on a squarefree product are supplied by SieveLayers.lean, adapted there
from logtrusoul's Dyadic2kLitRiNarrowStripSieve (Apache-2.0).
-/

noncomputable section
namespace WangSieve

open Finset Dyadic2k.RI
open scoped Classical
open private Dyadic2k.RI.lowerRosserSetWeight_pair_nonpos from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.SieveLayers
open private Dyadic2k.RI.lowerRosserWeight_prod_eq_setWeight from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.SieveLayers

variable {bad : Fin 4 → Finset ℕ → Prop} {Q : Finset ℕ} {D : ℕ}

theorem lower_mask_data (hQ : ∀ p ∈ Q, p.Prime) (hD : ∀ p ∈ Q, p < D)
    (hb : ∀ i s, bad i s → Odd s.card) :
    MaskData bad Q (lowerRosserSetWeight D) where
  pair q hq s _ hmin :=
    Dyadic2k.RI.lowerRosserSetWeight_pair_nonpos (fun h => (hmin q h).false)
      (hQ q hq) (hD q hq) (fun p hp => (hmin p hp).le)
  bad_nonpos i s _ h := by
    have hne : ¬Even s.card := Nat.not_even_iff_odd.mpr (hb i s h)
    unfold lowerRosserSetWeight
    split
    · norm_num
    · exact le_rfl
  le_one s _ := by
    unfold lowerRosserSetWeight
    split_ifs <;> norm_num

theorem lower_on_prod {s : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (hs : s ⊆ Q) :
    rosserArithmeticWeight Q D false (s.prod id) = lowerRosserSetWeight D s := by
  have hsq : Squarefree (Q.prod id) := by
    have h := Nat.squarefree_prod_primeFactors (Q.prod id)
    rwa [primeSet_factors hQ] at h
  exact Dyadic2k.RI.lowerRosserWeight_prod_eq_setWeight hsq (by rwa [primeSet_factors hQ])

theorem good_on_prod {s : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (hs : s ⊆ Q) :
    goodLower bad Q D (s.prod id) = mask bad (lowerRosserSetWeight D) s := by
  rw [goodLower_apply, primeSet_factors (fun p hp => hQ p (hs hp)), lower_on_prod hQ hs]
  rfl

theorem good_on_divisors (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p) {m : ℕ} (hm : m ≠ 0) :
    divisorSum (goodLower bad Q D) m =
      ∑ s ∈ (Q ∩ m.primeFactors).powerset, mask bad (lowerRosserSetWeight D) s := by
  have hp (p) (hq : p ∈ Q) := (hQ p hq).1
  have hs (d) (hd : goodLower bad Q D d ≠ 0) : d ∈ (Q.prod id).divisors :=
    (rosserArithmeticWeight_support _ _ _ hQ (goodLower_ne_zero hd)).1
  rw [divisorSum, sum_on_primeSet hp _ hs hm]
  exact sum_congr rfl (fun _ h => good_on_prod hp ((mem_powerset.mp h).trans inter_subset_left))

theorem oddMass_on_sets (hQ : ∀ p ∈ Q, p.Prime) (w : ArithmeticFunction ℝ)
    (hs : ∀ d, w d ≠ 0 → d ∈ (Q.prod id).divisors ∧ Odd d ∧ d ≤ D) :
    oddTotientMass D w = ∑ s ∈ Q.powerset, w (s.prod id) * ∏ p ∈ s, phiWeight p := by
  trans ∑ d ∈ (Q.prod id).divisors, w d / d.totient
  · apply sum_on_support
    · intro d _ h
      exact (hs d (fun he => h (by rw [he, zero_div]))).1
    · intro d _ h
      have hne : w d ≠ 0 := fun he => h (by rw [he, zero_div])
      obtain ⟨_, ho, hl⟩ := hs _ hne
      have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hne)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,hl⟩,ho⟩
  · rw [sum_divisors_primeSet hQ]
    apply sum_congr rfl
    intro s hs
    rw [phiWeight_prod (fun p hp => hQ p (mem_powerset.mp hs hp)), mul_one_div]

theorem goodLower_mass (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p) (hD : ∀ p ∈ Q, p < D)
    (hb : ∀ i s, bad i s → Odd s.card) :
    oddTotientMass D (rosserArithmeticWeight Q D false) ≤
      oddTotientMass D (goodLower bad Q D) := by
  have hp (p) (hq : p ∈ Q) := (hQ p hq).1
  have hg (p) (hq : p ∈ Q) : 0 ≤ phiWeight p ∧ phiWeight p ≤ 1 := by
    have h2 : 2 < p := lt_of_le_of_ne (hp p hq).two_le (by
      rintro rfl
      exact (by decide : ¬Odd (2:ℕ)) (hQ 2 hq).2)
    exact phiWeight_bounds h2
  have hs (n) (hn : rosserArithmeticWeight Q D false n ≠ 0) :
      n ∈ (Q.prod id).divisors ∧ Odd n ∧ n ≤ D := by
    obtain ⟨hd,ho,hl,_⟩ := rosserArithmeticWeight_support _ _ _ hQ hn
    exact ⟨hd,ho,hl.le⟩
  rw [oddMass_on_sets hp _ hs, oddMass_on_sets hp _ (fun n hn => hs n (goodLower_ne_zero hn))]
  refine le_trans ?_ ((lower_mask_data hp hD hb).weighted_le phiWeight hg |>.trans_eq ?_)
  · exact le_of_eq (sum_congr rfl (fun _ h => by rw [lower_on_prod hp (mem_powerset.mp h)]))
  · exact sum_congr rfl (fun _ h => by rw [good_on_prod hp (mem_powerset.mp h)])

end WangSieve

end
end

section

/-!
The ordinary lower sieve, the four short upper sieves at exceptional
prefixes, and the error estimate required of the distribution argument.
-/

noncomputable section
namespace WangSieve
open Finset Filter Dyadic2k.RI

def largeLower (η : ℝ) (k N : ℕ) : ArithmeticFunction ℝ :=
  goodLower (WangS1.bad k) (largeQ η N) (lowerLevel N)

def largeUpper (η : ℝ) (N : ℕ) : ArithmeticFunction ℝ :=
  rosserArithmeticWeight (largeQ η N) (upperLevel N) true

def repairUpper (η : ℝ) (i : Fin 4) (N : ℕ) : ArithmeticFunction ℝ :=
  rosserArithmeticWeight (repairQ η i N) (repairLevel i N) true

def repairMark (η : ℝ) (i : Fin 4) (k N : ℕ) : ArithmeticFunction ℝ :=
  marked (WangS1.bad k) i (largeQ η N)

def mainWeight (η : ℝ) (k N : ℕ) (aL aU : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  presievedLower aL aU (largeLower η k N) (largeUpper η N)

def repairWeight (η : ℝ) (i : Fin 4) (k N : ℕ) (aU : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ :=
  aU * (repairMark η i k N * repairUpper η i N)

def finalWeight (η : ℝ) (k N : ℕ) (aL aU : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  mainWeight η k N aL aU - ∑ i, repairWeight η i k N aU

structure Seed (η : ℝ) (N : ℕ) (s : ArithmeticFunction ℝ) : Prop where
  support : ∀ d, ¬(Odd d ∧ d ≤ smallLevel N) → s d = 0
  bounded : ∀ d, |s d| ≤ 1
  prime : HasPrimeSupport (primeSet η N) s

def Distribution : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/100000 →
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Even N → 2^k ≤ 2*N → N ≤ 2^k →
    ∀ aL aU : ArithmeticFunction ℝ, Seed η N aL → Seed η N aU →
      let w := finalWeight η k N aL aU
      (N:ℝ) * oddTotientMass (totalLevel k) w - (2/10000000) * base N ≤
        FIGold.upperSum N w

end WangSieve

end
end

section

/-! Facts about the target-dependent prime sets and fixed sieve exponents. -/
noncomputable section
namespace WangSieve

open Finset Filter

theorem primeSet_mem {a : ℝ} {N p : ℕ} :
    p ∈ primeSet a N ↔ p.Prime ∧ Odd p ∧ ¬p ∣ N ∧ (p:ℝ) ≤ (N:ℝ)^a := by
  simp only [primeSet, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff
    (by positivity : 0 ≤ (N:ℝ)^a)]
  tauto

theorem primeSet_mono {a b : ℝ} {N : ℕ} (hN : 1 ≤ N) (hab : a ≤ b) :
    primeSet a N ⊆ primeSet b N := by
  intro p hp
  obtain ⟨hp,ho,hn,ha⟩ := primeSet_mem.mp hp
  exact primeSet_mem.mpr ⟨hp,ho,hn,ha.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hN : (1:ℝ) ≤ N) hab)⟩

theorem band_mem {η a : ℝ} {N p : ℕ} :
    p ∈ band η a N ↔ p.Prime ∧ Odd p ∧ ¬p ∣ N ∧
      (N:ℝ)^η < p ∧ (p:ℝ) ≤ (N:ℝ)^a := by
  simp only [band, Finset.mem_sdiff, primeSet_mem]
  constructor
  · rintro ⟨⟨hp,ho,hn,ha⟩,h⟩
    exact ⟨hp,ho,hn,lt_of_not_ge fun he => h ⟨hp,ho,hn,he⟩,ha⟩
  · rintro ⟨hp,ho,hn,he,ha⟩
    exact ⟨⟨hp,ho,hn,ha⟩,fun h => he.not_ge h.2.2.2⟩

theorem band_info {η a : ℝ} {N p : ℕ} (hp : p ∈ band η a N) : p.Prime ∧ Odd p :=
  ⟨(band_mem.mp hp).1, (band_mem.mp hp).2.1⟩

theorem band_gt {η a : ℝ} {N p : ℕ} (hp : p ∈ band η a N) : p.Prime ∧ 2 < p := by
  obtain ⟨hpr,ho⟩ := band_info hp
  refine ⟨hpr, lt_of_le_of_ne hpr.two_le ?_⟩
  intro h
  subst p
  exact (by decide : ¬ Odd (2:ℕ)) ho

theorem band_disjoint (η a : ℝ) (N : ℕ) :
    Disjoint (primeSet η N) (band η a N) :=
  disjoint_left.mpr (fun _ hp hq => (mem_sdiff.mp hq).2 hp)

theorem band_union {η a : ℝ} {N : ℕ} (hN : 1 ≤ N) (hη : η ≤ a) :
    primeSet η N ∪ band η a N = primeSet a N := by
  ext p
  simp only [band, Finset.mem_union, Finset.mem_sdiff]
  exact ⟨fun h => h.elim (fun h => primeSet_mono hN hη h) And.left,
    fun h => or_iff_not_imp_left.mpr fun h' => ⟨h,h'⟩⟩

theorem primeSet_covers {N m : ℕ}
    (h : ∀ p ∈ primeSet (9/100) N, ¬p ∣ m) : hasSurvived N m := by
  intro p hp hb
  obtain ⟨_,hpr,h2,hN⟩ := mem_filter.mp hp
  exact h p (primeSet_mem.mpr ⟨hpr, hpr.odd_of_ne_two (by omega), hN,hb.le⟩)

theorem eventually_on_block {P : ℕ → Prop} (h : ∀ᶠ N : ℕ in atTop, P N) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2^k ≤ 2*N → P N := by
  obtain ⟨N₀, h₀⟩ := eventually_atTop.1 h
  have hd : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hd.eventually_ge_atTop (2*N₀)] with k hk N hn
  exact h₀ _ (by omega)

theorem eventually_of_block {P : ℕ → Prop}
    (h : ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2^k ≤ 2*N → N ≤ 2^k → P N) :
    ∀ᶠ N : ℕ in atTop, P N := by
  obtain ⟨k₀, h₀⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (2^k₀ : ℕ), eventually_gt_atTop 0] with N hn hN
  let k := Nat.log 2 N
  have h1 : 2^k ≤ N := Nat.pow_log_le_self 2 hN.ne'
  have h2 : N ≤ 2^(k+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  apply h₀ (k+1) _ N _ h2
  · exact le_trans (Nat.le_log_of_pow_le (by decide : 1 < 2) hn) (Nat.le_succ _)
  · rw [pow_succ]
    omega

theorem cut_level {a b s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hgap : a*s < b) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^a <
      (⌊(N:ℝ)^b⌋₊ : ℝ)^(1/s) := by
  have hlim := (tendsto_rpow_atTop (sub_pos.mpr hgap)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlim.eventually_ge_atTop 2, eventually_ge_atTop 1] with N h2 hN
  change 2 ≤ (N:ℝ)^(b-a*s) at h2
  have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have h0 := zero_lt_one.trans_le h1
  have hpow := Real.one_le_rpow h1 (mul_nonneg ha hs.le)
  have hh : (N:ℝ)^(a*s) < ⌊(N:ℝ)^b⌋₊ := by
    have hb : 2 * (N:ℝ)^(a*s) ≤ (N:ℝ)^b := by
      have h := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (N:ℝ)^(a*s))
      rwa [← Real.rpow_add h0, sub_add_cancel] at h
    linarith only [hb, hpow, Nat.lt_floor_add_one ((N:ℝ)^b)]
  have h := Real.rpow_lt_rpow (by positivity) hh (by positivity : (0:ℝ) < 1/s)
  rwa [← Real.rpow_mul h0.le, show a*s*(1/s) = a by field_simp] at h

theorem band_cut {a b s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hgap : a*s < b) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, ∀ p ∈ band η a N,
      p < ⌈(⌊(N:ℝ)^b⌋₊ : ℝ)^(1/s)⌉₊ := by
  filter_upwards [cut_level ha hs hgap] with N hn η p hp
  exact Nat.lt_ceil.mpr ((band_mem.mp hp).2.2.2.2.trans_lt hn)

end WangSieve

end
end

section

/-! Sizes and disjoint supports of the four exceptional initial products. -/
noncomputable section
namespace WangSieve
open Finset
open WangS1 (bad bin)

theorem repairExp_bounds (i : Fin 4) :
    1/100000 < repairExp i ∧ repairExp i < 26/1000 := by
  fin_cases i <;> norm_num [repairExp]

theorem repairBudget (i : Fin 4) :
    1/100000 + (markExp i + (3*repairExp i + 1/10000)) ≤ (5299/10000:ℝ) := by
  fin_cases i <;> norm_num [repairExp, markExp]

theorem bin_mono (k : ℕ) {p q : ℕ} (hpq : p ≤ q) : bin k p ≤ bin k q := by
  apply min_le_min le_rfl
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.log_mono_right hpq))) (Nat.cast_nonneg _)

theorem bad_bin_lower {k : ℕ} {i : Fin 4} {s : Finset ℕ} (hb : bad k i s)
    {r : ℕ} (hr : r ∈ s) :
    (if i.val = 2 then 27/1000 else 54633/100000 - markExp i) ≤ bin k r := by
  have h := hb.2.2.2
  fin_cases i
  · norm_num at h
    norm_num [markExp]
    linarith only [(h r hr).1]
  · norm_num at h
    rcases h r hr with h' | h' <;> norm_num [markExp] <;> linarith only [h'.1]
  · norm_num at h
    obtain ⟨p,q,_,_,hall,hl,_,hp,_⟩ := h
    norm_num [markExp]
    by_cases hrp : r = p
    · subst r
      linarith only [hp]
    by_cases hrq : r = q
    · subst r
      linarith only [hl]
    rcases hall r (mem_erase.mpr ⟨hrq, mem_erase.mpr ⟨hrp,hr⟩⟩) with h' | h' <;>
      linarith only [h'.1]
  · norm_num at h
    rcases h r hr with h' | h' <;> norm_num [markExp] <;> linarith only [h'.1]

theorem bad_bin_le {k : ℕ} {i : Fin 4} {s : Finset ℕ} (hb : bad k i s) :
    ∑ r ∈ s, bin k r ≤ markExp i := by
  obtain ⟨p,q,⟨hp,hq,hmin,hn⟩,hs⟩ := hb.2.2.1
  have hpq := bin_mono k (hmin q (mem_erase.mp hq).2)
  rw [← add_sum_erase _ _ hp]
  by_cases h2 : i.val = 2
  · have h9 : WangS1.rightNine k s := by
      simpa only [h2, show (2:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 1 by decide,
        ite_true, ite_false] using hb.2.2.2
    obtain ⟨p', q', hpr, _, _, hl, _⟩ := h9
    obtain ⟨_, he⟩ := WangS1.finalPair_unique
      (show WangS1.finalPair s p q from ⟨hp,hq,hmin,hn⟩) hpr
    subst q'
    norm_num [markExp, h2]
    linarith only [hpq, hl, hs]
  · have hl := bad_bin_lower hb hp
    rw [ite_eq_right h2] at hl
    linarith only [hpq, hl, hs]

theorem bad_bin_min {k : ℕ} {i : Fin 4} {s : Finset ℕ} (hb : bad k i s)
    {r : ℕ} (hr : r ∈ s) : 27/1000 ≤ bin k r := by
  refine le_trans ?_ (bad_bin_lower hb hr)
  fin_cases i <;> norm_num [markExp]

theorem cast_le_pow_bin {k p : ℕ} (hk : 0 < k)
    (h : (p:ℝ) ≤ (2^k:ℝ) ^ (9/100 : ℝ)) :
    (p:ℝ) ≤ ((2^k:ℕ):ℝ) ^ bin k p := by
  rw [Nat.cast_pow, Nat.cast_ofNat, bin]
  rcases min_choice ((9:ℝ)/100) (((Nat.log 2 p + 1:ℕ):ℝ) / k) with he | he
  · rw [he]; exact h
  · rw [he, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_div_cancel₀ _ (show (k:ℝ) ≠ 0 by positivity), Real.rpow_natCast]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le

theorem bad_prod_le {k : ℕ} {i : Fin 4} {s : Finset ℕ} (hk : 0 < k)
    (hb : bad k i s) : s.prod id ≤ markLevel i k := by
  have h1 : 1 ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast (Nat.one_le_pow k 2 (by decide))
  apply Nat.le_floor
  rw [Nat.cast_prod]
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    (fun p hp => cast_le_pow_bin hk (hb.2.1 p hp))) ?_
  rw [← Real.rpow_sum_of_pos (zero_lt_one.trans_le h1)]
  exact Real.rpow_le_rpow_of_exponent_le h1 (bad_bin_le hb)

theorem bad_prime_lower {k : ℕ} {i : Fin 4} {s : Finset ℕ} (hk : 1000 ≤ k)
    (hb : bad k i s) {p : ℕ} (hp : p ∈ s) (hp0 : p ≠ 0) :
    ((2^k:ℕ):ℝ) ^ (26/1000:ℝ) ≤ p := by
  have hkR : (1000:ℝ) ≤ k := by exact_mod_cast hk
  have hl := (bad_bin_min hb hp).trans (min_le_right _ _)
  rw [le_div_iff₀ (by linarith : (0:ℝ) < k), Nat.cast_add, Nat.cast_one] at hl
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ (2:ℝ)^((Nat.log 2 p : ℕ):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hkR, hl])
    _ ≤ p := by rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 hp0

end WangSieve

end
end

section

/-! Logarithmic normalization of a moving prime cutoff. -/
noncomputable section
namespace WangSieve
open Filter
open scoped Topology

theorem floor_power_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => ⌊(N:ℝ)^a⌋₊) atTop atTop := by
  have h := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [h.eventually_ge_atTop (b:ℝ)] with N hN
  exact Nat.le_floor hN

theorem log_floor_power {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => Real.log (⌊(N:ℝ)^a⌋₊ : ℝ) / Real.log N)
      atTop (𝓝 a) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    have hgap : max b 0 * 1 < a := by simpa using max_lt hb ha
    filter_upwards [cut_level (le_max_right b 0) zero_lt_one hgap,
      eventually_gt_atTop 1] with N hn hN
    rw [div_one, Real.rpow_one] at hn
    have h1 : 1 < (N:ℝ) := by exact_mod_cast hN
    have h0 := zero_lt_one.trans h1
    have hlog := Real.log_lt_log (by positivity) hn
    rw [Real.log_rpow h0] at hlog
    exact (lt_div_iff₀ (Real.log_pos h1)).mpr
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_pos h1).le).trans_lt hlog)
  · intro b hb
    filter_upwards [(floor_power_tendsto ha).eventually_ge_atTop 1,
      eventually_gt_atTop 1] with N hn hN
    have h1 : 1 < (N:ℝ) := by exact_mod_cast hN
    have h0 := zero_lt_one.trans h1
    have hp : (0:ℝ) < ⌊(N:ℝ)^a⌋₊ := by exact_mod_cast hn
    have hlog := Real.log_le_log hp (Nat.floor_le (by positivity))
    rw [Real.log_rpow h0] at hlog
    exact (div_lt_iff₀ (Real.log_pos h1)).mpr
      (hlog.trans_lt (mul_lt_mul_of_pos_right hb (Real.log_pos h1)))

theorem floor_power_above_log {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, max 3 ⌊Real.log N⌋₊ ≤ ⌊(N:ℝ)^a⌋₊ := by
  have h := (isLittleO_log_rpow_rpow_atTop 1 ha).bound zero_lt_one
  filter_upwards [(floor_power_tendsto ha).eventually_ge_atTop 3,
    tendsto_natCast_atTop_atTop.eventually h] with N hn hp
  refine max_le hn (Nat.floor_mono ?_)
  simpa only [Real.rpow_one, one_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_natCast_nonneg _), abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) a)]
    using hp

end WangSieve

end
end

section

/-! Uniform bounds on the supports of the ordinary and repair sieve weights. -/
noncomputable section
namespace WangSieve
open Finset

theorem dyadic_one (k : ℕ) : (1:ℝ) ≤ ((2^k:ℕ):ℝ) :=
  by exact_mod_cast (Nat.one_le_pow k 2 (by decide))

theorem lowerLevel_budget {k N : ℕ} (hu : N ≤ 2^k) :
    smallLevel N * lowerLevel N ≤ totalLevel k := by
  have h1 := dyadic_one k
  have h0 := zero_lt_one.trans_le h1
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ ((2^k:ℕ):ℝ)^(1/100000:ℝ) * ((2^k:ℕ):ℝ)^(54632/100000:ℝ) :=
      mul_le_mul ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn
        (by norm_num))) ((Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow (by positivity) hn (by norm_num))) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add h0]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

theorem upperLevel_le {N : ℕ} (hN : 1 ≤ N) : upperLevel N ≤ lowerLevel N :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hN : (1:ℝ) ≤ N) (by norm_num))

theorem repairLevel_budget {k N : ℕ} (hu : N ≤ 2^k) (i : Fin 4) :
    smallLevel N * (markLevel i k * repairLevel i N) ≤
      ⌊((2^k:ℕ):ℝ)^(5299/10000:ℝ)⌋₊ := by
  have h1 := dyadic_one k
  have h0 := zero_lt_one.trans_le h1
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  have hr : 0 ≤ 3 * repairExp i + 1/10000 := by linarith [(repairExp_bounds i).1]
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ ((2^k:ℕ):ℝ)^(1/100000:ℝ) *
        (((2^k:ℕ):ℝ)^markExp i * ((2^k:ℕ):ℝ)^(3*repairExp i + 1/10000)) :=
      mul_le_mul ((Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow (by positivity) hn (by norm_num)))
        (mul_le_mul (Nat.floor_le (by positivity))
          ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn hr))
          (by positivity) (by positivity)) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add h0, ← Real.rpow_add h0]
      exact Real.rpow_le_rpow_of_exponent_le h1 (repairBudget i)

theorem repairLevel_total {k N : ℕ} (hu : N ≤ 2^k) (i : Fin 4) :
    smallLevel N * (markLevel i k * repairLevel i N) ≤ totalLevel k :=
  (repairLevel_budget hu i).trans
    (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (dyadic_one k) (by norm_num)))

theorem repairQ_sub {η : ℝ} {N : ℕ} (hN : 1 ≤ N) (i : Fin 4) :
    repairQ η i N ⊆ largeQ η N := by
  intro p hp
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  exact mem_sdiff.mpr ⟨primeSet_mono hN
    (show repairExp i ≤ 9/100 by linarith [(repairExp_bounds i).2]) hp,hn⟩

theorem repairPrime_lt {η : ℝ} {k N : ℕ} (hk : 1000 ≤ k) (hu : N ≤ 2^k)
    {i : Fin 4} {s : Finset ℕ} (hs : s ∈ badSets (WangS1.bad k) i (largeQ η N))
    {q p : ℕ} (hq : q ∈ repairQ η i N) (hp : p ∈ s) :
    q < p := by
  have hpos : 1 < ((2^k:ℕ):ℝ) := by
    exact_mod_cast (Nat.one_lt_pow (by omega : k ≠ 0) (by decide : 1 < 2))
  have hr : 0 ≤ repairExp i := by linarith [(repairExp_bounds i).1]
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  obtain ⟨hsub,hb⟩ := mem_badSets.mp hs
  have hp0 := (band_info (hsub hp)).1.ne_zero
  refine (Nat.cast_lt (α := ℝ)).mp ?_
  calc
    (q:ℝ) ≤ (N:ℝ)^(repairExp i) := (band_mem.mp hq).2.2.2.2
    _ ≤ ((2^k:ℕ):ℝ)^repairExp i := Real.rpow_le_rpow (by positivity) hn hr
    _ < ((2^k:ℕ):ℝ)^(26/1000:ℝ) := Real.rpow_lt_rpow_of_exponent_lt hpos (repairExp_bounds i).2
    _ ≤ p := bad_prime_lower hk hb hp hp0

end WangSieve

end
end

section

/-! Continuity and exact arithmetic for the ordinary and exceptional sieve masses. -/

noncomputable section
namespace WangSieve
open Finset Filter
open scoped Topology

def densityLimit (a : ℝ) := 2 * Real.exp (-Real.eulerMascheroniConstant) / a

def upperThree : ℝ := 2 * Real.exp Real.eulerMascheroniConstant / 3

def cleanRate (f e : ℝ) :=
  f - e - (Real.exp e - 1 + e * Real.exp e) * (upperThree + e)

def repairRate (e : ℝ) (i : Fin 4) :=
  (densityLimit (repairExp i) + e) * (Real.exp e * ((badLimit i + e) * (upperThree + e)))

theorem upperThree_pos : 0 < upperThree := by unfold upperThree; positivity

theorem repairLimit_pos (i : Fin 4) : 0 < badLimit i := by
  fin_cases i <;> norm_num [badLimit]

theorem repairRate_zero (i : Fin 4) :
    repairRate 0 i = 4 * badLimit i / (3 * repairExp i) := by
  have h := (repairExp_bounds i).1
  have h' : 0 < repairExp i := by linarith
  have he := Real.exp_pos Real.eulerMascheroniConstant
  rw [repairRate, densityLimit, upperThree, Real.exp_zero, Real.exp_neg]
  field_simp
  ring

theorem repairLimit_total : (∑ i, repairRate 0 i) < (14/1000000 : ℝ) := by
  simp_rw [repairRate_zero]
  norm_num [Fin.sum_univ_succ, badLimit, repairExp]

structure Tolerance (f e : ℝ) : Prop where
  pos : 0 < e
  factor : 0 ≤ f - e
  rate : 0 ≤ cleanRate f e
  ordinary : 124758110 / 10000000 ≤ (densityLimit (9/100) - e) * cleanRate f e
  exceptional : (∑ i, repairRate e i) ≤ 14/1000000

theorem choose_tolerance {f : ℝ}
    (hm : 124758111 / 10000000 < densityLimit (9/100) * f) :
    ∃ e : ℝ, Tolerance f e := by
  have hd : 0 < densityLimit (9/100) := by unfold densityLimit; positivity
  have hf : 0 < f := pos_of_mul_pos_right (by linarith : 0 < densityLimit (9/100) * f) hd.le
  have hc : Continuous (cleanRate f) := by unfold cleanRate; fun_prop
  have hc0 : cleanRate f 0 = f := by simp [cleanRate]
  have ht : Continuous (fun e : ℝ => ∑ i, repairRate e i) := by unfold repairRate; fun_prop
  have ho : Continuous (fun e : ℝ => (densityLimit (9/100) - e) * cleanRate f e) := by fun_prop
  have h0 : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have h₁ : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e < f :=
    (gt_mem_nhds hf).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < cleanRate f e :=
    (hc.continuousAt.eventually (lt_mem_nhds (show 0 < cleanRate f 0 by rwa [hc0]))).filter_mono
      nhdsWithin_le_nhds
  have h₃ : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ),
      124758110 / 10000000 < (densityLimit (9/100) - e) * cleanRate f e := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    apply ho.continuousAt.eventually
    exact lt_mem_nhds (show 124758110 / 10000000 < (densityLimit (9/100) - 0) * cleanRate f 0 by
      rw [sub_zero, hc0]
      linarith)
  have h₄ : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), (∑ i, repairRate e i) < 14/1000000 :=
    (ht.continuousAt.eventually (gt_mem_nhds repairLimit_total)).filter_mono nhdsWithin_le_nhds
  obtain ⟨e, hpos, h₁, h₂, h₃, h₄⟩ := (h0.and (h₁.and (h₂.and (h₃.and h₄)))).exists
  exact ⟨e,hpos, sub_nonneg.mpr h₁.le, h₂.le, h₃.le, h₄.le⟩

end WangSieve

end
end

section

/-!
The lower and upper small-prime weights use the Brun construction
of FouvryIwaniec1983GoldbachUpperBound34over9/UpperBrun, adapted there
from logtrusoul's small prime sieve (Apache-2.0).
The tolerance is arbitrary and both weights are retained.
-/

noncomputable section
namespace WangSieve
open Filter Finset Dyadic2k.RI
open private FIGold.upper_brun_weights from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.UpperWeights

structure SeedPair (η e : ℝ) (N : ℕ) (aL aU : ArithmeticFunction ℝ) : Prop where
  lower : Seed η N aL
  upper : Seed η N aU
  pointwise : ∀ m ≠ 0, divisorSum aL m ≤ sieveSetIndicator (primeSet η N) m ∧
    sieveSetIndicator (primeSet η N) m ≤ divisorSum aU m
  massL : rosserDensityProduct (primeSet η N) * (1 - e * Real.exp e) ≤ oddTotientMass (smallLevel N) aL
  massU : oddTotientMass (smallLevel N) aU ≤ rosserDensityProduct (primeSet η N) * Real.exp e
  massV : rosserDensityProduct (primeSet η N) ≤ oddTotientMass (smallLevel N) aU
  massLU : oddTotientMass (smallLevel N) aL ≤ oddTotientMass (smallLevel N) aU

theorem exists_seed_pair {e : ℝ} (he : 0 < e) :
    ∃ η : ℝ, 0 < η ∧ η < 1/100000 ∧
      ∀ᶠ N : ℕ in atTop, ∃ aL aU, SeedPair η e N aL aU := by
  obtain ⟨M,hM,hsmall⟩ := FIGold.upper_brun_weights e he
  let η := (1/200000) / (M:ℝ)
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hm' : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1/100000 :=
    (div_le_self (by norm_num : (0:ℝ) ≤ 1/200000) hm').trans_lt (by norm_num)
  refine ⟨η,hη,hη',?_⟩
  filter_upwards [(floor_power_tendsto hη).eventually_ge_atTop 2,
    eventually_ge_atTop 1] with N hz hN
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hbudget : ⌊(N:ℝ)^η⌋₊ ^ M ≤ smallLevel N := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    calc
      _ ≤ ((N:ℝ)^η)^M := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
      _ = (N:ℝ)^(1/200000:ℝ) := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
        unfold η
        rw [div_mul_cancel₀ _ hm.ne']
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hp : primeSet η N ⊆ oddPrimesUpTo ⌊(N:ℝ)^η⌋₊ := filter_subset _ _
  obtain ⟨aL,aU,hs,hb,hpr,hpt,hL,hU,hV,hLU⟩ := hsmall _ _ hz hbudget _ hp
  refine ⟨aL,aU,⟨fun n hn => (hs n hn).1,fun n => (hb n).1,?_⟩,
    ⟨fun n hn => (hs n hn).2,fun n => (hb n).2,?_⟩,hpt,hL,hU,hV,hLU⟩
  · intro n hn p hp'
    exact Classical.byContradiction (fun h => hn (hpr n p hp' h).1)
  · intro n hn p hp'
    exact Classical.byContradiction (fun h => hn (hpr n p hp' h).2)

end WangSieve

end
end

section

/-! Support, size, and exact main term of the exceptional prime products. -/
noncomputable section
namespace WangSieve
open Finset Dyadic2k.RI
open scoped Classical

theorem marked_nonzero {bad : Fin 4 → Finset ℕ → Prop} {i : Fin 4} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p) {n : ℕ} (hn : marked bad i Q n ≠ 0) :
    n ∈ (Q.prod id).divisors ∧ Odd n ∧ n.primeFactors ⊆ Q ∧ bad i n.primeFactors ∧
      marked bad i Q n = 1 := by
  obtain ⟨s, hs, rfl⟩ := marked_support hn
  obtain ⟨hsQ,hb⟩ := mem_badSets.mp hs
  have hp (p) (h : p ∈ Q) := (hQ p h).1
  have hps := fun p h => hp p (hsQ h)
  rw [primeSet_factors hps, marked_prod hp hsQ, ite_eq_left hb]
  refine ⟨Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ id hsQ,
    (primeSet_prod_pos hp).ne'⟩, ?_, hsQ, hb, rfl⟩
  have ho : ∀ p ∈ s, Odd p := fun p h => (hQ p (hsQ h)).2
  clear * - ho
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp]
    exact (ho p (mem_insert_self _ _)).mul (ih (fun q hq => ho q (mem_insert_of_mem hq)))

theorem marked_bounded {bad : Fin 4 → Finset ℕ → Prop} {i : Fin 4} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p) (n : ℕ) : |marked bad i Q n| ≤ 1 := by
  by_cases hn : marked bad i Q n = 0
  · simp [hn]
  · rw [(marked_nonzero hQ hn).2.2.2.2, abs_one]

theorem bad_support {i : Fin 4} {k : ℕ} {Q : Finset ℕ}
    (hk : 0 < k) (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p)
    {n : ℕ} (hn : marked (WangS1.bad k) i Q n ≠ 0) :
    n ∈ (Q.prod id).divisors ∧ Odd n ∧ n ≤ markLevel i k := by
  obtain ⟨hd,ho,_⟩ := marked_nonzero hQ hn
  refine ⟨hd,ho,?_⟩
  obtain ⟨s,hs,rfl⟩ := marked_support hn
  exact bad_prod_le hk (mem_badSets.mp hs).2

theorem marked_mass {Q : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p) (i : Fin 4) :
    oddTotientMass (markLevel i k) (marked (WangS1.bad k) i Q) =
      ∑ s ∈ badSets (WangS1.bad k) i Q, ∏ p ∈ s, phiWeight p := by
  have hp (p) (h : p ∈ Q) := (hQ p h).1
  rw [oddMass_on_sets hp _ (fun _ h => bad_support hk hQ h), badSets, sum_filter]
  apply sum_congr rfl
  intro s hs
  rw [marked_prod hp (mem_powerset.mp hs)]
  split <;> simp

theorem marked_repair_coprime {k N : ℕ} (hk : 1000 ≤ k) (hu : N ≤ 2^k)
    {η : ℝ} {i : Fin 4} {n d : ℕ}
    (hn : marked (WangS1.bad k) i (largeQ η N) n ≠ 0)
    (hd : rosserArithmeticWeight (repairQ η i N) (repairLevel i N) true d ≠ 0) :
    Nat.Coprime n d := by
  obtain ⟨_,_,hsub,hb,_⟩ := marked_nonzero (fun _ hp => band_info hp) hn
  obtain ⟨_,_,_,hdsub⟩ := rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) hd
  apply Nat.coprime_of_dvd
  intro p hp hpn hpd
  have hp' := Nat.mem_primeFactors.mpr ⟨hp,hpn,show n ≠ 0 by rintro rfl; simp at hn⟩
  have hq' := Nat.mem_primeFactors.mpr ⟨hp,hpd,show d ≠ 0 by rintro rfl; simp at hd⟩
  exact (repairPrime_lt hk hu (mem_badSets.mpr ⟨hsub,hb⟩) (hdsub hq') hp').false

end WangSieve

end
end

section

/-!
Uniform normalization with the full singular factor of the target.
Uses the Euler product and the logarithmic tail estimate of
FouvryIwaniec1983GoldbachUpperBound34over9, with the Mertens and twin
factors supplied there by logtrusoul's development (Apache-2.0).
-/

noncomputable section
namespace WangSieve
open Finset Filter Dyadic2k.RI
open Dyadic2k.P3star (twinFactor twinConstant twinFactor_multipliable)
open scoped Topology
open private FIGold.twinPart from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.UpperWeights
open private FIGold.twinPart_lower from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.UpperWeights
open private FIGold.corrPrimes from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.UpperWeights
open private FIGold.corrPart from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.UpperWeights
open private FIGold.corrPart_one from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.UpperWeights
open private FIGold.corr_split from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.UpperWeights
open private FIGold.corr_product from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.UpperWeights

theorem universal_half : 1/2 ≤ universal := by
  have hr : Tendsto (fun n : ℕ => range (n+1)) atTop atTop :=
    tendsto_atTop_finset_of_monotone
      (fun _ _ h => range_mono (Nat.succ_le_succ h)) (fun p => ⟨p,mem_range.mpr (by omega)⟩)
  have ht : Tendsto FIGold.twinPart atTop (𝓝 universal) :=
    twinFactor_multipliable.hasProd.comp hr
  exact ge_of_tendsto ht (Eventually.of_forall FIGold.twinPart_lower)

theorem sing_half (N : ℕ) : 1/2 ≤ sing N := sing_lower universal_half N

private theorem divisorFactor_eq {N : ℕ} (hn : 0 < N) :
    divisorFactor N = FIGold.corrPart N N := by
  have h :
      N.primeFactors.filter (2 < ·) = FIGold.corrPrimes N N := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,h2⟩ := mem_filter.mp hp
      obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_of_dvd hn hd)),hpr,hpr.odd_of_ne_two (by omega)⟩, hd⟩
    · intro hp
      obtain ⟨hx,hd⟩ := mem_filter.mp hp
      obtain ⟨_,hpr,ho⟩ := mem_filter.mp hx
      have h2 : 2 < p := lt_of_le_of_ne hpr.two_le (by
        rintro rfl
        exact (by decide : ¬Odd (2:ℕ)) ho)
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,hd,hn.ne'⟩,h2⟩
  rw [divisorFactor,h]
  rfl

private def removed (a : ℝ) (N : ℕ) : Finset ℕ :=
  FIGold.corrPrimes N N \ FIGold.corrPrimes N ⌊(N:ℝ)^a⌋₊

private def tailFactor (a : ℝ) (N : ℕ) : ℝ :=
  ∏ p ∈ removed a N, ((p:ℝ)-1) / ((p:ℝ)-2)

private theorem tailFactor_one (a : ℝ) (N : ℕ) : 1 ≤ tailFactor a N := by
  apply one_le_prod₀
  intro p hp
  obtain ⟨_,hpr,ho⟩ := mem_filter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1
  have h2 : 2 < p := lt_of_le_of_ne hpr.two_le (by
    rintro rfl
    exact (by decide : ¬Odd (2:ℕ)) ho)
  have h : (2:ℝ) < p := by exact_mod_cast h2
  exact (one_le_div (by linarith)).mpr (by linarith)

private theorem tailFactor_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (tailFactor a) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun _ h => Eventually.of_forall (fun N =>
    h.trans_le (tailFactor_one _ N)),?_⟩
  intro b hb
  filter_upwards [FIGold.upper_large_divisor_product (half_pos (sub_pos.mpr hb)),
    floor_power_above_log ha, eventually_gt_atTop 0] with N hu hlog hN
  refine lt_of_le_of_lt (hu (removed a N) ?_ ?_) (by linarith)
  · intro p hp
    obtain ⟨hx,hd⟩ := mem_filter.mp (mem_sdiff.mp hp).1
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hx).2.1,hd,hN.ne'⟩
  · intro p hp
    obtain ⟨hp,hnot⟩ := mem_sdiff.mp hp
    obtain ⟨hx,hd⟩ := mem_filter.mp hp
    obtain ⟨_,hpr⟩ := mem_filter.mp hx
    exact lt_of_not_ge (fun hle => hnot (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hle.trans hlog)), hpr⟩, hd⟩))

def densityRatio (a : ℝ) (N : ℕ) : ℝ :=
  Real.log N * rosserDensityProduct (primeSet a N) / sing N

theorem densityRatio_tendsto {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Tendsto (densityRatio a) atTop (𝓝 (densityLimit a)) := by
  have hc : 0 < universal := by linarith [universal_half]
  have ht : Tendsto
      (fun N : ℕ => Real.log (⌊(N:ℝ)^a⌋₊ : ℝ) * goldbachEulerProduct ⌊(N:ℝ)^a⌋₊)
      atTop (𝓝 (2 * Real.exp (-Real.eulerMascheroniConstant) * universal)) :=
    goldbachEulerProduct_log_tendsto.comp (floor_power_tendsto ha)
  have h := ((((log_floor_power ha).inv₀ ha.ne').mul ht).div_const universal).div
    (tailFactor_tendsto ha) one_ne_zero
  rw [show (a⁻¹ * (2 * Real.exp (-Real.eulerMascheroniConstant) * universal) / universal) / 1 =
    densityLimit a by unfold densityLimit; field_simp] at h
  refine h.congr' ?_
  filter_upwards [(floor_power_tendsto ha).eventually_ge_atTop 2,
    eventually_gt_atTop 1] with N hz hN
  let z := ⌊(N:ℝ)^a⌋₊
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  have hz' : (1:ℝ) < z := by exact_mod_cast hz
  have hle : z ≤ N :=
    Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le hn.le ha').trans_eq (Real.rpow_one _))
  have hd : divisorFactor N = FIGold.corrPart N z * tailFactor a N :=
    (divisorFactor_eq (by omega)).trans (FIGold.corr_split hle)
  have he : rosserDensityProduct (primeSet a N) =
      goldbachEulerProduct z * FIGold.corrPart N z := FIGold.corr_product _ _
  have hl := Real.log_pos hn
  have ht' := Real.log_pos hz'
  have ht0 := zero_lt_one.trans_le (tailFactor_one a N)
  have hp0 := zero_lt_one.trans_le (FIGold.corrPart_one N z)
  change (Real.log z / Real.log N)⁻¹ * (Real.log z * goldbachEulerProduct z) /
      universal / tailFactor a N = densityRatio a N
  rw [densityRatio, sing, hd, he]
  field_simp

theorem densityRatio_bounds {a e : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, densityLimit a - e ≤ densityRatio a N ∧
      densityRatio a N ≤ densityLimit a + e := by
  have hd := densityRatio_tendsto ha ha'
  exact (hd.eventually_const_le (sub_lt_self _ he)).and
    (hd.eventually_le_const (lt_add_of_pos_right _ he))

theorem densityRatio_eq {a : ℝ} {N : ℕ} (hN : 1 < N) :
    densityRatio a N * base N = (N:ℝ) * rosserDensityProduct (primeSet a N) := by
  have h1 := sing_half N
  have hs : 0 < sing N := by linarith
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  unfold densityRatio base
  field_simp

end WangSieve

end
end

section

/-! Support and coprimality of the terms in the corrected lower sieve. -/
noncomputable section
namespace WangSieve
open Finset Dyadic2k.RI

abbrev Supported (D : ℕ) (w : ArithmeticFunction ℝ) : Prop :=
  ∀ n, ¬(Odd n ∧ n ≤ D) → w n = 0

theorem prime_support_le {S T : Finset ℕ} {a : ArithmeticFunction ℝ}
    (ha : HasPrimeSupport S a) (h : S ⊆ T) : HasPrimeSupport T a :=
  fun n hn => (ha n hn).trans h

theorem prime_support_mul {S : Finset ℕ} {a b : ArithmeticFunction ℝ}
    (ha : HasPrimeSupport S a) (hb : HasPrimeSupport S b) : HasPrimeSupport S (a*b) := by
  intro n hn
  rw [convolution_apply] at hn
  obtain ⟨d,hd,h⟩ := exists_ne_zero_of_sum_ne_zero hn
  have h₁ := left_ne_zero_of_mul h
  have h₂ := right_ne_zero_of_mul h
  have h₃ : d ≠ 0 := by rintro rfl; simp at h₁
  have h₄ : n/d ≠ 0 := fun he => h₂ (by rw [he]; simp)
  have h' : (d * (n/d)).primeFactors ⊆ S := by
    rw [Nat.primeFactors_mul h₃ h₄]
    exact union_subset (ha d h₁) (hb _ h₂)
  rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)] at h'

theorem prime_support_sub {S : Finset ℕ} {a b : ArithmeticFunction ℝ}
    (ha : HasPrimeSupport S a) (hb : HasPrimeSupport S b) : HasPrimeSupport S (a-b) := by
  intro n hn
  by_cases h : a n = 0
  · exact hb _ (fun h' => hn (by simp [h,h']))
  · exact ha _ h

theorem prime_support_sum {ι : Type*} {S : Finset ℕ} (I : Finset ι)
    (w : ι → ArithmeticFunction ℝ) (h : ∀ i ∈ I, HasPrimeSupport S (w i)) :
    HasPrimeSupport S (∑ i ∈ I, w i) := by
  intro n hn
  rw [arith_sum_apply] at hn
  obtain ⟨i,hi,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  exact h _ hi _ hne

theorem prime_support_coprime {S : Finset ℕ} {w : ArithmeticFunction ℝ} {N : ℕ}
    (hs : ∀ p ∈ S, ¬p ∣ N) (hw : HasPrimeSupport S w) {d : ℕ} (hd : w d ≠ 0) :
    Nat.Coprime N d := by
  apply Nat.coprime_of_dvd
  intro p hp hN hpd
  exact hs p (hw d hd (Nat.mem_primeFactors.mpr ⟨hp,hpd,fun h0 => hd (by simp [h0])⟩)) hN

theorem rosser_support {P : Finset ℕ} {R D : ℕ} {t : Bool}
    (hp : ∀ p ∈ P, p.Prime ∧ Odd p) (hr : R ≤ D) :
    Supported D (rosserArithmeticWeight P R t) := by
  intro d h
  by_contra hne
  obtain ⟨_,ho,hl,_⟩ := rosserArithmeticWeight_support _ _ _ hp hne
  exact h ⟨ho, hl.le.trans hr⟩

variable {η : ℝ} {k N : ℕ} {i : Fin 4} {aL aU : ArithmeticFunction ℝ}

theorem largeLower_support : Supported (lowerLevel N) (largeLower η k N) := by
  intro n h
  by_contra hn
  exact goodLower_ne_zero hn (rosser_support (fun _ hp => band_info hp) le_rfl n h)

theorem largeUpper_support (hN : 1 ≤ N) : Supported (lowerLevel N) (largeUpper η N) :=
  rosser_support (fun _ hp => band_info hp) (upperLevel_le hN)

theorem repairMark_support (hk : 0 < k) : Supported (markLevel i k) (repairMark η i k N) := by
  intro n h
  by_contra hn
  exact h (bad_support hk (fun _ hp => band_info hp) hn).2

theorem repairUpper_support : Supported (repairLevel i N) (repairUpper η i N) :=
  rosser_support (fun _ hp => band_info hp) le_rfl

theorem largeLower_prime : HasPrimeSupport (largeQ η N) (largeLower η k N) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp)
    (goodLower_ne_zero hn)).2.2.2

theorem largeUpper_prime : HasPrimeSupport (largeQ η N) (largeUpper η N) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) hn).2.2.2

theorem repairMark_prime : HasPrimeSupport (largeQ η N) (repairMark η i k N) :=
  fun _ hn => (marked_nonzero (fun _ hp => band_info hp) hn).2.2.1

theorem repairUpper_prime : HasPrimeSupport (repairQ η i N) (repairUpper η i N) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) hn).2.2.2

def residual (η : ℝ) (i : Fin 4) (k N : ℕ) : ArithmeticFunction ℝ :=
  repairMark η i k N * repairUpper η i N

def patched (η : ℝ) (k N : ℕ) : ArithmeticFunction ℝ :=
  largeLower η k N - ∑ i, residual η i k N

theorem residual_prime (hN : 1 ≤ N) : HasPrimeSupport (largeQ η N) (residual η i k N) :=
  prime_support_mul repairMark_prime (prime_support_le repairUpper_prime (repairQ_sub hN i))

theorem patched_prime (hN : 1 ≤ N) : HasPrimeSupport (largeQ η N) (patched η k N) :=
  prime_support_sub largeLower_prime
    (prime_support_sum _ _ (fun _ _ => residual_prime hN))

theorem finalWeight_eq :
    finalWeight η k N aL aU =
      presievedLower aL aU (patched η k N) (largeUpper η N) := by
  unfold finalWeight mainWeight presievedLower patched residual repairWeight
  rw [mul_sub, Finset.mul_sum]
  abel

theorem mainWeight_support (hN : 1 ≤ N) (hu : N ≤ 2^k)
    (hl : Seed η N aL) (hr : Seed η N aU) :
    Supported (totalLevel k) (mainWeight η k N aL aU) :=
  fun d hd => (presievedRosser_support _ _ _ _ (lowerLevel_budget hu)
    hl.support hr.support largeLower_support (largeUpper_support hN) d hd).1

theorem residual_support (hk : 0 < k) :
    Supported (markLevel i k * repairLevel i N) (residual η i k N) :=
  oddSupport_convolution le_rfl (repairMark_support hk) repairUpper_support

theorem repairWeight_support (hk : 0 < k) (hu : N ≤ 2^k) (hr : Seed η N aU) :
    Supported (totalLevel k) (repairWeight η i k N aU) :=
  oddSupport_convolution (repairLevel_total hu i) hr.support (residual_support hk)

theorem finalWeight_support (hk : 0 < k) (hN : 1 ≤ N) (hu : N ≤ 2^k)
    (hl : Seed η N aL) (hr : Seed η N aU) :
    ∀ d, finalWeight η k N aL aU d ≠ 0 → Odd d ∧ d ≤ totalLevel k := by
  intro d hd
  by_contra hn
  apply hd
  rw [finalWeight, sub_apply, mainWeight_support hN hu hl hr d hn, arith_sum_apply,
    sum_eq_zero (fun _ _ => repairWeight_support hk hu hr d hn), sub_zero]

theorem largeQ_avoids (p : ℕ) (hp : p ∈ largeQ η N) : ¬p ∣ N :=
  (band_mem.mp hp).2.2.1

theorem union_avoids (p : ℕ) (hp : p ∈ primeSet η N ∪ largeQ η N) : ¬p ∣ N :=
  (mem_union.mp hp).elim (fun h => (primeSet_mem.mp h).2.2.1) (largeQ_avoids p)

theorem repairWeight_prime (hN : 1 ≤ N) (hr : Seed η N aU) :
    HasPrimeSupport (primeSet η N ∪ largeQ η N) (repairWeight η i k N aU) :=
  prime_support_mul (prime_support_le hr.prime subset_union_left)
    (prime_support_le (residual_prime hN) subset_union_right)

theorem finalWeight_coprime (hN : 1 ≤ N) (hl : Seed η N aL) (hr : Seed η N aU)
    {d : ℕ} (hd : finalWeight η k N aL aU d ≠ 0) : Nat.Coprime N d := by
  refine prime_support_coprime (union_avoids (η := η)) ?_ hd
  rw [finalWeight_eq, presievedLower]
  intro n hn
  by_cases he : (aU * patched η k N) n = 0
  · rw [add_apply, he, zero_add] at hn
    exact prime_support_mul
      (prime_support_le (prime_support_sub hl.prime hr.prime) subset_union_left)
      (prime_support_le largeUpper_prime subset_union_right) n hn
  · exact prime_support_mul (prime_support_le hr.prime subset_union_left)
      (prime_support_le (patched_prime hN) subset_union_right) n he

end WangSieve

end
end

section

/-!
An interval estimate uniform in its two endpoints. The logarithm of the
Mertens product controls the sum of the local weights without a Taylor
error, using log(1-x) ≤ -x.
-/

noncomputable section
namespace WangSieve
open Finset Filter Dyadic2k.RI
open scoped Topology

theorem oddPrime_mem {p Z : ℕ} :
    p ∈ oddPrimesUpTo Z ↔ p ≤ Z ∧ p.Prime ∧ 2 < p := by
  simp only [oddPrimesUpTo, mem_filter, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hle,hp,ho⟩
    refine ⟨hle,hp,lt_of_le_of_ne hp.two_le ?_⟩
    rintro rfl
    exact (by decide : ¬Odd (2:ℕ)) ho
  · rintro ⟨hle,hp,ht⟩
    exact ⟨hle,hp,hp.odd_of_ne_two (by omega)⟩

private theorem factor_pos {p : ℕ} (hp : 2 < p) : 0 < 1-phiWeight p := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < p-1)).mpr (by linarith))

theorem full_density_pos (n : ℕ) : 0 < goldbachEulerProduct n :=
  prod_pos (fun _ hp => factor_pos (oddPrime_mem.mp hp).2.2)

private theorem log_product (n : ℕ) :
    Real.log (goldbachEulerProduct n) =
      ∑ p ∈ oddPrimesUpTo n, Real.log (1-phiWeight p) :=
  Real.log_prod (fun _ hp => (factor_pos (oddPrime_mem.mp hp).2.2).ne')

theorem sum_phiWeight_log {X Y : ℕ} (hXY : X ≤ Y) {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 2 < p) (hlo : ∀ p ∈ Q, X < p) (hhi : ∀ p ∈ Q, p ≤ Y) :
    (∑ p ∈ Q, phiWeight p) ≤
      Real.log (goldbachEulerProduct X) - Real.log (goldbachEulerProduct Y) := by
  have hsub : oddPrimesUpTo X ⊆ oddPrimesUpTo Y := by
    intro p hp
    obtain ⟨h1,h2⟩ := oddPrime_mem.mp hp
    exact oddPrime_mem.mpr ⟨h1.trans hXY,h2⟩
  have hs : Q ⊆ oddPrimesUpTo Y \ oddPrimesUpTo X := by
    intro p hp
    refine mem_sdiff.mpr ⟨oddPrime_mem.mpr ⟨hhi p hp,hQ p hp⟩,?_⟩
    exact fun h => (hlo p hp).not_ge (oddPrime_mem.mp h).1
  rw [log_product, log_product, ← sum_sdiff hsub]
  have he := sum_le_sum_of_subset_of_nonneg (f := phiWeight) hs
    (fun _ h _ => (phiWeight_bounds (oddPrime_mem.mp (mem_sdiff.mp h).1).2.2).1)
  refine he.trans ?_
  rw [show ∀ a b : ℝ, a-(b+a) = -b by intro a b; ring, ← sum_neg_distrib]
  apply sum_le_sum
  intro p hp
  have h := Real.log_le_sub_one_of_pos (factor_pos (oddPrime_mem.mp (mem_sdiff.mp hp).1).2.2)
  linarith only [h]

private def logMass (n : ℕ) := Real.log (Real.log n * goldbachEulerProduct n)

private theorem logMass_tendsto :
    Tendsto logMass atTop
      (𝓝 (Real.log (2 * Real.exp (-Real.eulerMascheroniConstant) * universal))) := by
  have hu : 0 < universal := by linarith [universal_half]
  exact goldbachEulerProduct_log_tendsto.log
    (by change 2 * Real.exp (-Real.eulerMascheroniConstant) * universal ≠ 0; positivity)

theorem phiWeight_gap {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ X Y : ℕ, M ≤ X → X ≤ Y → ∀ Q : Finset ℕ,
      (∀ p ∈ Q, p.Prime ∧ 2 < p) → (∀ p ∈ Q, X < p) → (∀ p ∈ Q, p ≤ Y) →
      (∑ p ∈ Q, phiWeight p) ≤ Real.log (Real.log Y / Real.log X) + 2 * δ := by
  let C := Real.log (2 * Real.exp (-Real.eulerMascheroniConstant) * universal)
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (((logMass_tendsto.eventually_const_le (sub_lt_self C hδ)).and
      (logMass_tendsto.eventually_le_const (lt_add_of_pos_right C hδ))).and
      (eventually_ge_atTop 2))
  refine ⟨M,(hM M le_rfl).2,?_⟩
  intro X Y hMX hXY Q hQ hlo hhi
  have hMY := hMX.trans hXY
  have hx : 0 < Real.log X := Real.log_pos (by exact_mod_cast (hM X hMX).2)
  have hy : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (hM Y hMY).2)
  have h₁ := (hM X hMX).1.2
  have h₂ := (hM Y hMY).1.1
  rw [logMass, Real.log_mul hx.ne' (full_density_pos X).ne'] at h₁
  rw [logMass, Real.log_mul hy.ne' (full_density_pos Y).ne'] at h₂
  rw [Real.log_div hy.ne' hx.ne']
  linarith only [h₁, h₂, sum_phiWeight_log hXY hQ hlo hhi]

end WangSieve

end
end

section

/-!
Uniform harmonic bounds on dyadic bins, including singleton intervals
and the endpoint at 9/100 where the bin label has been truncated.
-/

noncomputable section
namespace WangSieve
open Finset Filter
open WangS1 (bin)

private theorem bin_lower_log {k p : ℕ} {a : ℝ} (hk : 0 < k) (hp : 2 < p)
    (ha : a ≤ bin k p) :
    a * ((k:ℝ) * Real.log 2) ≤ Real.log ((p-1:ℕ):ℝ) + 2 * Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp0 : p ≠ 0 := by omega
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have he := ha.trans (min_le_right _ _)
  rw [le_div_iff₀ hk', Nat.cast_add, Nat.cast_one] at he
  have h₁ : (Nat.log 2 p : ℝ) * Real.log 2 ≤ Real.log p := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hp0)
  have h₀ : 0 < ((p-1:ℕ):ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  have h₂ : Real.log p ≤ Real.log 2 + Real.log ((p-1:ℕ):ℝ) := by
    rw [← Real.log_mul (by norm_num) h₀.ne']
    exact Real.log_le_log (by positivity) (by exact_mod_cast (show p ≤ 2*(p-1) by omega))
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right he h2.le]

private theorem bin_upper_log {k p : ℕ} {b : ℝ} (hk : 0 < k) (hp : 2 < p)
    (hb : bin k p ≤ b) (hc : (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)) :
    Real.log p ≤ b * ((k:ℝ) * Real.log 2) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h := Real.log_le_log hp0 (cast_le_pow_bin hk hc)
  rw [Real.log_rpow (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right hb (by positivity))

private theorem harmonic_ratio {X Y : ℕ} {a b δ t : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) (hx : 0 < Real.log X) (hy : 0 < Real.log Y)
    (hl : a*t ≤ Real.log X + 2 * Real.log 2) (hu : Real.log Y ≤ b*t)
    (he : 2 * Real.log 2 * (1+δ) ≤ δ * (a*t)) :
    Real.log (Real.log Y / Real.log X) ≤ Real.log (b/a) + δ := by
  have hb := ha.trans_le hab
  have hx' : a*t ≤ (1+δ)*Real.log X := by
    linarith only [he, mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1+δ)]
  have hratio : Real.log Y / Real.log X ≤ b / a * (1+δ) := by
    rw [div_le_iff₀ hx, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left hx' hb.le, mul_le_mul_of_nonneg_right hu ha.le]
  have h := Real.log_le_log (div_pos hy hx) hratio
  rw [Real.log_mul (by positivity) (by positivity)] at h
  linarith only [h, Real.log_le_sub_one_of_pos (show 0 < 1+δ by positivity)]

theorem prime_harmonic (ε a₀ : ℝ) (he : 0 < ε) (ha₀ : 0 < a₀) :
    ∀ᶠ k : ℕ in atTop, ∀ Q : Finset ℕ,
    (∀ p ∈ Q, p.Prime ∧ 2 < p) → ∀ a b : ℝ, a₀ ≤ a → a ≤ b → b ≤ 1 →
    (∀ p ∈ Q, a ≤ bin k p ∧ bin k p ≤ b ∧ (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)) →
    (∑ p ∈ Q, phiWeight p) ≤ Real.log (b/a) + ε := by
  let δ := ε/3
  have hδ : 0 < δ := by unfold δ; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M,hM,hgap⟩ := phiWeight_gap hδ
  let C := max (Real.log M + 2 * Real.log 2) (2 * Real.log 2 * (1+δ) / δ)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (C / (a₀*Real.log 2)), eventually_gt_atTop 0] with k hbig hk Q hp a b h₀ hab _ hb
  have ha := ha₀.trans_le h₀
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty]
    exact add_nonneg (Real.log_nonneg ((one_le_div ha).mpr hab)) he.le
  let p := Q.min' hne
  let Y := Q.max' hne
  let X := p-1
  have hmin : p ∈ Q := Q.min'_mem hne
  have hmax : Y ∈ Q := Q.max'_mem hne
  have hpx := (hp p hmin).2
  have hpy := (hp Y hmax).2
  have hx : 0 < Real.log X := Real.log_pos
    (by exact_mod_cast (show 1 < X by unfold X; omega))
  have hy : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  let t := (k:ℝ) * Real.log 2
  have hc : C ≤ a*t := by
    have h₁ := (div_le_iff₀ (by positivity : 0 < a₀ * Real.log 2)).mp hbig
    calc
      _ ≤ a₀ * t := h₁.trans_eq (by unfold t; ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right h₀ (by unfold t; positivity)
  have hlo := bin_lower_log hk hpx (hb p hmin).1
  have hhi := bin_upper_log hk hpy (hb Y hmax).2.1 (hb Y hmax).2.2
  have hMX : M ≤ X := by
    have h₁ : Real.log M + 2 * Real.log 2 ≤ a*t := (le_max_left _ _).trans hc
    have hM0 : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by unfold X; omega)
    refine (Nat.cast_le (α := ℝ)).mp ((Real.log_le_log_iff hM0 hX0).mp ?_)
    exact le_of_add_le_add_right (h₁.trans hlo)
  have hXY : X ≤ Y := (Nat.sub_le _ _).trans (Q.le_max' p hmin)
  have hlow (r) (hr : r ∈ Q) : X < r :=
    lt_of_lt_of_le (Nat.sub_lt (by omega : 0 < p) (by decide : 0 < 1)) (Q.min'_le r hr)
  have hratio : 2 * Real.log 2 * (1+δ) ≤ δ * (a*t) := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hc)
  have h₁ := harmonic_ratio ha hab hδ hx hy hlo hhi hratio
  have h₂ := hgap X Y hMX hXY Q hp hlow (fun r hr => Q.le_max' r hr)
  unfold δ at *
  linarith only [h₁,h₂]

end WangSieve

end
end
