import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagCost
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagDigit
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoSourceError

/- TwoTagOrderRange -/
section

/-! For a squarefree composite at least one lower bound on a prime is
strict. This excludes the equality case h * A = K. -/

namespace Lin2.Tag.Row
open Finset
open scoped Classical

variable {R : Row} {N n p : ℕ} {U : ℕ → Prop}

private theorem order_bin_rough (hR : R.Valid) (hN : 2 ≤ N) (hp : p.Prime)
    (hl : (N : ℝ)^R.alpha ≤ p) : R.inBin N (R.bin N p - R.A) p := by
  rw [inBin_iff hR hN hp.pos]
  refine ⟨hl, (Nat.add_sub_of_le ?_).symm⟩
  have hk : 0 < (R.K : ℝ) := by exact_mod_cast K_pos hR
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hlog := Real.log_le_log (by positivity) hl
  rw [Real.log_rpow (by positivity), alpha, div_mul_eq_mul_div, div_le_iff₀ hk] at hlog
  apply Nat.le_floor
  rw [le_div_iff₀ (Real.log_pos hN'), mul_comm (R.K : ℝ)]
  exact hlog

private theorem two_factors (hn : 2 ≤ n) (hs : Squarefree n) (hc : ¬ n.Prime) :
    1 < n.primeFactors.card := by
  have he := Nat.prod_primeFactors_of_squarefree hs
  by_contra! he'
  rcases Nat.eq_zero_or_pos n.primeFactors.card with hz | hz
  · rw [card_eq_zero.mp hz, prod_empty] at he
    omega
  obtain ⟨p, hp⟩ := card_eq_one.mp (show n.primeFactors.card = 1 by omega)
  rw [hp, prod_singleton] at he
  have hl : p.Prime := Nat.prime_of_mem_primeFactors (n := n) (by simp [hp])
  exact hc (he ▸ hl)

theorem order_range (hR : R.Valid) (hN : 2 ≤ N) (hn : n ∈ R.orderSet N U)
    (hc : ¬ n.Prime) :
    n.primeFactors.card ∈ Icc 2 R.H ∧ ∀ p ∈ n.primeFactors,
      R.bin N p - R.A < R.width ∧ R.inBin N (R.bin N p - R.A) p := by
  obtain ⟨hn,hs,hrough,-⟩ := mem_filter.mp hn
  obtain ⟨hn,hl⟩ := mem_Icc.mp hn
  have hcard := two_factors hn hs hc
  have hbin (p) (h : p ∈ n.primeFactors) :=
    order_bin_rough hR hN (Nat.prime_of_mem_primeFactors h) (hrough p h)
  have hmin (p) (h : p ∈ n.primeFactors) : N ^ R.A ≤ p ^ R.K :=
    (Nat.pow_le_pow_right (show 0 < N by omega) (Nat.le_add_right _ _)).trans (hbin p h).1
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hcard
  refine ⟨mem_Icc.mpr ⟨hcard,?_⟩,?_⟩
  · have hlt : N ^ (n.primeFactors.card * R.A) < N ^ R.K := by
      calc
        _ = ∏ _i ∈ n.primeFactors, N ^ R.A := by rw [prod_const, ← pow_mul, mul_comm]
        _ < ∏ i ∈ n.primeFactors, i ^ R.K := by
          refine prod_lt_prod₀ (fun _ _ => by positivity) hmin ?_
          rcases lt_or_gt_of_ne hab with h | h
          · exact ⟨b,hb,(hmin a ha).trans_lt (Nat.pow_lt_pow_left h (K_pos hR).ne')⟩
          · exact ⟨a,ha,(hmin b hb).trans_lt (Nat.pow_lt_pow_left h (K_pos hR).ne')⟩
        _ ≤ _ := by
          rw [prod_pow, Nat.prod_primeFactors_of_squarefree hs]
          exact Nat.pow_le_pow_left hl _
    rw [H, Nat.le_div_iff_mul_le hR.1]
    have := (Nat.pow_lt_pow_iff_right hN).mp hlt
    omega
  · intro p hp
    have hx : ∃ q ∈ n.primeFactors, p ≠ q := by
      by_cases ht : p = a
      · exact ⟨b, hb, ht ▸ hab⟩
      exact ⟨a, ha, ht⟩
    obtain ⟨q,hq,hne⟩ := hx
    have hcop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne
    have hdvd := hcop.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)
    have hbound : N ^ (R.A + (R.bin N p - R.A) + R.A) ≤ N ^ R.K := by
      rw [pow_add]
      refine (Nat.mul_le_mul (hbin p hp).1 (hmin q hq)).trans ?_
      rw [← mul_pow]
      exact Nat.pow_le_pow_left ((Nat.le_of_dvd (by omega) hdvd).trans hl) _
    have := (Nat.pow_le_pow_iff_right hN).mp hbound
    exact ⟨by unfold width; omega, hbin p hp⟩

end Lin2.Tag.Row

end

/- TwoTagOrderComp -/
section

/-! Distinct prime divisors give exactly h! labelings for each squarefree
composite. The overcount on all remaining ordered tuples is nonnegative. -/

namespace Lin2.Tag.Row
open Finset
open scoped Classical
noncomputable section

variable {R : Row} {N n h : ℕ} {U : ℕ → Prop}

private abbrev Label (R : Row) (h : ℕ) :=
  Σ _x : Fin h → Fin R.width, Fin h → ℕ

private def labels (R : Row) (N : ℕ) (U : ℕ → Prop) (h : ℕ) : Finset (Label R h) :=
  univ.sigma fun x => R.orderCell N U x

theorem orderWeight_nonneg (R : Row) {h : ℕ} (x : Fin h → Fin R.width) :
    0 ≤ R.orderWeight x := by
  unfold orderWeight
  positivity

private theorem labels_sum (R : Row) (N : ℕ) (U : ℕ → Prop) (h : ℕ) :
    (∑ y ∈ labels R N U h, R.orderWeight y.1) =
      ∑ x : Fin h → Fin R.width, R.orderWeight x * (R.orderCell N U x).card := by
  unfold labels
  rw [sum_sigma]
  refine sum_congr rfl fun x _ => ?_
  change (∑ _p ∈ R.orderCell N U x, R.orderWeight x) = _
  rw [sum_const, nsmul_eq_mul, mul_comm]

private theorem labelings (hR : R.Valid) (hN : 2 ≤ N) (hn : n ∈ R.orderSet N U)
    (hc : ¬ n.Prime) (hf : n.primeFactors.card = h) :
    (R.g N n)^2 ≤
      ∑ y ∈ labels R N U h with (∏ i, y.2 i) = n, R.orderWeight y.1 := by
  have hx := (order_range hR hN hn hc).2
  obtain ⟨hn, hs, -, hu⟩ := mem_filter.mp hn
  let e : Fin h ≃ n.primeFactors := (equivFinOfCardEq hf).symm
  let P (σ : Equiv.Perm (Fin h)) (i : Fin h) := (e (σ i)).val
  have hP (σ) (i) : P σ i ∈ n.primeFactors := (e (σ i)).property
  let X (σ : Equiv.Perm (Fin h)) (i : Fin h) : Fin R.width :=
    ⟨R.bin N (P σ i) - R.A, (hx _ (hP σ i)).1⟩
  have hprime (σ) (i) := Nat.prime_of_mem_primeFactors (hP σ i)
  have hprod (σ : Equiv.Perm (Fin h)) : (∏ i, P σ i) = n := by
    exact ((σ.trans e).prod_comp (fun p => p.val)).trans
      ((prod_coe_sort n.primeFactors id).trans (Nat.prod_primeFactors_of_squarefree hs))
  have hbin (σ) (i) : R.inBin N (X σ i).val (P σ i) := (hx _ (hP σ i)).2
  let F (σ : Equiv.Perm (Fin h)) : Label R h := ⟨X σ, P σ⟩
  have hinj : Function.Injective F := by
    intro σ τ hEq
    apply Equiv.ext
    intro i
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun t : Label R h => t.2 i) hEq
  calc
    _ = ∑ _σ : Equiv.Perm (Fin h), (R.g N n)^2 / (h.factorial : ℝ) := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_perm, Fintype.card_fin]
      have hpos : 0 < (h.factorial : ℝ) := by positivity
      field_simp
    _ ≤ _ := by
      refine sum_le_sum_of_injOn F hinj.injOn ?_ ?_ (fun y _ _ => R.orderWeight_nonneg y.1)
      · intro y hy
        obtain ⟨σ, -, rfl⟩ := mem_image.mp hy
        refine mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_univ _, ?_⟩, hprod σ⟩
        refine mem_filter.mpr ⟨mem_cell.mpr ⟨fun i => ⟨hprime σ i, hbin σ i⟩, ?_⟩, ?_⟩
        · change (∏ i, (P σ i : ℝ)) ≤ 1 * N
          rw [← Nat.cast_prod, hprod, one_mul]
          exact Nat.cast_le.mpr (mem_Icc.mp hn).2
        · change U (∏ i, P σ i)
          rwa [hprod]
      · intro σ _
        have hi : Function.Injective (P σ) := fun _ _ h =>
          σ.injective (e.injective (Subtype.ext h))
        have hg := g_eq (x := fun i => (X σ i).val) hR hN (hprime σ) hi (hbin σ)
        rw [hprod] at hg
        rw [hg]
        exact le_rfl

theorem order_composite (hR : R.Valid) (hN : 2 ≤ N) (U : ℕ → Prop) :
    (∑ n ∈ R.orderSet N U with ¬ n.Prime, (R.g N n)^2) ≤
      ∑ h ∈ Icc 2 R.H, ∑ x : Fin h → Fin R.width,
        R.orderWeight x * (R.orderCell N U x).card := by
  have hm (n) (hn : n ∈ (R.orderSet N U).filter fun n => ¬ n.Prime) :
      n.primeFactors.card ∈ Icc 2 R.H := by
    obtain ⟨hn,hc⟩ := mem_filter.mp hn
    exact (order_range hR hN hn hc).1
  rw [← sum_fiberwise_of_maps_to (g := fun n : ℕ => n.primeFactors.card) hm]
  refine sum_le_sum fun h _ => ?_
  rw [← labels_sum]
  refine (sum_le_sum (g := fun n => ∑ y ∈ labels R N U h with (∏ i, y.2 i) = n,
    R.orderWeight y.1) (fun n hn => ?_)).trans ?_
  · obtain ⟨hn,hf⟩ := mem_filter.mp hn
    obtain ⟨hn,hc⟩ := mem_filter.mp hn
    exact labelings hR hN hn hc hf
  · rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ =>
      R.orderWeight_nonneg y.1

end
end Lin2.Tag.Row

end

/- TwoTagOrder -/
section

/-! Ordered prime tuple majorant for an arbitrary restriction on the product.
Primes below the tag cutoff are charged separately. -/

namespace Lin2.Tag.Row
open Finset
open scoped Classical

variable {R : Row} {N : ℕ}

private theorem small_prime {p : ℕ} (R : Row) (N : ℕ) (hp : p.Prime) :
    (1 - R.g N p)^2 ≤ 9 := by
  have hg : (R.g0 : ℝ) / D ≤ 1 :=
    (div_le_one (by norm_num [D] : (0 : ℝ) < D)).mpr
      (Nat.cast_le.mpr (show R.g0 ≤ D from min_le_left _ _))
  have hg' : 0 ≤ (R.g0 : ℝ) / D := by positivity
  have he : R.coeff N 1 = (R.g0 : ℝ) / D := by simp [coeff, tag]
  have hc := abs_le.mp (R.coeff_bound N p)
  rw [g, hp.divisors, sum_insert (by simp [hp.ne_one.symm]), sum_singleton, he]
  set y := 1 - ((R.g0 : ℝ) / D + R.coeff N p)
  have h₁ : 0 ≤ 3 - y := by unfold y; linarith
  have h₂ : 0 ≤ 3 + y := by unfold y; linarith
  nlinarith only [mul_nonneg h₁ h₂]

theorem order_prime (hN : 2 ≤ N) (R : Row) (U : ℕ → Prop) :
    (∑ n ∈ R.orderSet N U with n.Prime, (1 - R.g N n)^2) ≤
      (1 - (R.g0 : ℝ) / D)^2 * (R.orderPrimes N U).card + 9 * (N : ℝ)^R.theta := by
  let P := (R.orderSet N U).filter Nat.Prime
  have hp : P ⊆ R.orderPrimes N U := by
    intro p h
    obtain ⟨h, hprime⟩ := mem_filter.mp h
    obtain ⟨hi, -, hr, hu⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hi,hprime,hr p (by simp [hprime.primeFactors]), hu⟩
  let V := (N : ℝ)^R.theta
  have hc : ((P.filter fun p : ℕ => (p : ℝ) < V).card : ℝ) ≤ V := by
    refine le_trans ?_ (Nat.floor_le (show 0 ≤ V by unfold V; positivity))
    have hsub : (P.filter fun p : ℕ => (p : ℝ) < V) ⊆ Icc 1 ⌊V⌋₊ := by
      intro p h
      obtain ⟨hp, hlt⟩ := mem_filter.mp h
      exact mem_Icc.mpr ⟨(mem_filter.mp hp).2.one_le,Nat.le_floor hlt.le⟩
    simpa [Nat.card_Icc] using Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)
  calc
    _ ≤ ∑ n ∈ P, ((1 - (R.g0 : ℝ) / D)^2 + if (n : ℝ) < V then 9 else 0) := by
      refine sum_le_sum fun n hn => ?_
      have hprime := (mem_filter.mp hn).2
      split
      · exact (small_prime R N hprime).trans (le_add_of_nonneg_left (sq_nonneg _))
      · rename_i h
        rw [R.g_prime hN hprime (le_of_not_gt h), add_zero]
    _ = (1 - (R.g0 : ℝ) / D)^2 * P.card +
        9 * ((P.filter fun p : ℕ => (p : ℝ) < V).card : ℝ) := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hp)) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hc (by norm_num))

theorem order_bound {R : Row} {N : ℕ} (hR : R.Valid) (hN : 2 ≤ N) (U : ℕ → Prop) :
    (∑ n ∈ R.orderSet N U, ((if n.Prime then (1 : ℝ) else 0) - R.g N n)^2) ≤
      (1 - (R.g0 : ℝ) / D)^2 * (R.orderPrimes N U).card + 9 * (N : ℝ)^R.theta +
      ∑ h ∈ Icc 2 R.H, ∑ x : Fin h → Fin R.width,
        R.orderWeight x * (R.orderCell N U x).card := by
  rw [← sum_filter_add_sum_filter_not (R.orderSet N U) Nat.Prime]
  refine add_le_add (le_trans (le_of_eq ?_) (order_prime hN R U))
    (le_trans (le_of_eq ?_) (order_composite hR hN U))
  · refine sum_congr rfl fun n hn => ?_
    rw [ite_eq_left (mem_filter.mp hn).2]
  · refine sum_congr rfl fun n hn => ?_
    rw [ite_eq_right (mem_filter.mp hn).2, zero_sub, neg_sq]

end Lin2.Tag.Row

end

/- TwoTagAggregateMerge -/
section

/-! Collecting the normalized prime and composite terms for a fixed row.
The dilation acts twice, in the residue estimate and in the cell volume.
The common arithmetic factor is kept outside the sum of these volumes. -/

namespace Lin2.Tag.Row.Aggregate
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {R : Row} {N : ℕ}

def mass (R : Row) (δ : ℝ) : ℝ :=
  (1 - (R.g0 : ℝ) / D)^2 +
    ∑ h ∈ Icc 2 R.H, ∑ x : Fin h → Fin R.width,
      R.orderWeight x * ((1 + δ) * ((1 + δ) * R.costWeight x + δ))

def mult (R : Row) : ℝ :=
  (1 - (R.g0 : ℝ) / D)^2 + 1 +
    ∑ h ∈ Icc 2 R.H, ∑ x : Fin h → Fin R.width, R.orderWeight x

theorem margin (R : Row) (b c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (b + c * δ) * mass R δ ≤ b * R.cost + ε ∧
      δ * mult R ≤ ε := by
  have hc : ContinuousAt (fun δ : ℝ => (b + c * δ) * mass R δ) 0 := by
    unfold mass
    fun_prop
  have hm : ContinuousAt (fun δ : ℝ => δ * mult R) 0 := by fun_prop
  have h₁ : (b + c * 0) * mass R 0 < b * R.cost + ε := by
    simpa [mass, cost] using he
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ (b + c * δ) * mass R δ ≤ b * R.cost + ε ∧
      δ * mult R ≤ ε := by
    filter_upwards [eventually_mem_nhdsWithin,
      (hc.tendsto.eventually_le_const h₁).filter_mono nhdsWithin_le_nhds,
      (hm.tendsto.eventually_le_const (by simpa using he : 0 * mult R < ε)).filter_mono
        nhdsWithin_le_nhds] with δ hd h₁ h₂
    exact ⟨hd,h₁,h₂⟩
  exact h.exists

theorem small (hR : R.Valid) (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Real.log N ^ k / N * (9 * (N : ℝ)^R.theta) ≤ δ := by
  have ht : R.theta < 1 := by
    rw [theta, div_lt_one (by exact_mod_cast K_pos hR)]
    apply Nat.cast_lt.mpr
    unfold T
    obtain ⟨_,_,_⟩ := hR
    omega
  have hlim : Tendsto (fun n : ℕ => Real.log n ^ k / (n : ℝ)^(1 - R.theta)) atTop
      (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (k : ℝ) (sub_pos.mpr ht)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlim.eventually_le_const (show 0 < δ / 9 by positivity),
    eventually_gt_atTop (0 : ℕ)] with n h hn
  rw [Real.rpow_sub (by positivity : (0:ℝ) < n), Real.rpow_one, div_div_eq_mul_div] at h
  calc
    _ = Real.log n ^ k * (n : ℝ)^R.theta / n * 9 := by ring
    _ ≤ _ := (le_div_iff₀ (by norm_num : (0 : ℝ) < 9)).mp h

theorem bound (hR : R.Valid) (hN : 2 ≤ N) (U : ℕ → Prop) [DecidablePred U]
    {δ A k : ℝ} (hd : 0 < δ) (hA : 0 ≤ A) (hk : 0 ≤ k)
    (hsmall : k * (9 * (N : ℝ)^R.theta) ≤ δ)
    (hp : k * ((N.primesLE.filter U).card : ℝ) ≤ A + δ)
    (hc : ∀ h ∈ Icc 2 R.H, ∀ x : Fin h → Fin R.width,
      k * ((R.orderCell N U x).card : ℝ) ≤ A * (1 + δ) *
        (Real.log N / N * (R.cell N (fun i => (x i).val) (1 + δ)).card) + δ)
    (hv : ∀ h ∈ Icc 2 R.H, ∀ x : Fin h → Fin R.width,
      Real.log N / N * (R.cell N (fun i => (x i).val) (1 + δ)).card ≤
        (1 + δ) * R.costWeight x + δ) :
    k * (∑ n ∈ R.orderSet N U, ((if n.Prime then (1 : ℝ) else 0) - R.g N n)^2) ≤
      A * mass R δ + δ * mult R := by
  have hsub : R.orderPrimes N U ⊆ N.primesLE.filter U := by
    intro p hm
    simp only [orderPrimes, mem_filter] at hm
    obtain ⟨hi,hp,-,hu⟩ := hm
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(mem_Icc.mp hi).2, hp⟩,hu⟩
  have hpr := (mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)) hk).trans hp
  refine (mul_le_mul_of_nonneg_left (order_bound hR hN U) hk).trans ?_
  unfold mass mult
  rw [mul_add, mul_add A, mul_add δ, add_add_add_comm (A * _)]
  refine add_le_add ?_ ?_
  · rw [mul_add, mul_left_comm k]
    refine (add_le_add (mul_le_mul_of_nonneg_left hpr (sq_nonneg _)) hsmall).trans_eq ?_
    ring
  · rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun h hh => ?_
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have hw : 0 ≤ R.orderWeight x := by unfold orderWeight; positivity
    have hx := (hc h hh x).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hv h hh x) (by positivity)) le_rfl)
    rw [mul_left_comm k]
    exact (mul_le_mul_of_nonneg_left hx hw).trans_eq (by ring)

end
end Lin2.Tag.Row.Aggregate

end
