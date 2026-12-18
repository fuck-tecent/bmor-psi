import Mathlib
import Conjectures.Cuts.Refuteabd7a02be1d77ea776751db7.Basics

/-! ## PrimeKernel -/
section
/-! Endpoint weights and the distinct shifts of a separated tuple. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend

variable {H j : ℕ}

lemma primeAll_shifts (right : Bool) (p : ℕ) (u : Vec (Lab H) j) :
    primeAll p (shifts right u) ↔ p.Prime ∧ ∀ i, hits right p (u i) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [primeAt] using h 0 (mem_insert_self _ _)
    · intro i k
      exact h _ (mem_insert_of_mem (mem_image.mpr ⟨(i,k), mem_univ _, rfl⟩))
  · rintro ⟨hp,h⟩ a ha
    rcases mem_insert.mp ha with h0 | hi
    · subst a
      simpa [primeAt] using hp
    · obtain ⟨⟨i,k⟩, _, rfl⟩ := mem_image.mp hi
      exact h i k

lemma primeAt_shifts (right : Bool) (p : ℕ) (u : Vec (Lab H) j) :
    (∀ x ∈ shifts right u, primeAt p x) ↔ p.Prime ∧ ∀ i, hits right p (u i) :=
  primeAll_shifts right p u

lemma kernel_prod (n : ℕ) (A : Finset ℕ) (right : Bool) (p : ↥A)
    (u : Vec (Universe n) j) :
    (∏ i, weights n right A p (u i)) =
      sizeK n ^ j * ind (∀ i, ok n right p.val (u i)) := by
  by_cases h : ∀ i, ok n right p.val (u i)
  · simp [weights, values, ind, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hz : weights n right A p (u i) = 0 := by simp [weights, values, ind, hi]
    rw [prod_eq_zero (mem_univ i) hz, ind, ite_eq_right h, mul_zero]

theorem fullK_freq {n d : ℕ} {A : Finset ℕ} (h : Pool n d A) (right : Bool)
    {j : ℕ} (u : Vec (Universe n) j) (hr : ∀ i, Regular (u i)) :
    fullK (weights n right A) (fun _ => True) j u =
      sizeK n ^ j * freq A (shifts right u) := by
  rw [fullK, freq, mul_expect]
  refine expect_congr rfl ?_
  intro p _
  rw [ind_true, one_mul, kernel_prod, primeAll_shifts]
  simp only [ok, hr, h.prime p.val p.property, true_and]

theorem fullK_zero (n : ℕ) (A : Finset ℕ) (right : Bool)
    {j : ℕ} (u : Vec (Universe n) j) (hr : ¬∀ i, Regular (u i)) :
    fullK (weights n right A) (fun _ => True) j u = 0 := by
  apply expect_eq_zero
  intro p _
  have h : ¬∀ i, ok n right p.val (u i) := fun h => hr (fun i => (h i).1)
  rw [ind_true, one_mul, kernel_prod, ind, ite_eq_right h, mul_zero]

lemma kernel_t_bound (i : Fin 3) : 2 ≤ t i ∧ t i ≤ 6 := by
  unfold t
  omega

lemma legal_shift_abs (right : Bool) {x : Lab H} (hx : Legal x) (i : Fin 3) :
    |shift right x i| ≤ (H : ℤ)+6 := by
  have ht := kernel_t_bound i
  have hd := hx i
  rw [abs_le]
  unfold shift
  split <;> omega

lemma regular_shifts_abs (right : Bool) (u : Vec (Lab H) j) (hr : ∀ i, Regular (u i)) :
    ∀ a ∈ shifts right u, |a| ≤ (H : ℤ)+6 := by
  intro a ha
  rcases mem_insert.mp ha with h0 | hi
  · subst a
    rw [abs_zero]
    positivity
  · obtain ⟨⟨i,k⟩, _, rfl⟩ := mem_image.mp hi
    exact legal_shift_abs right (hr i).1 k

lemma regular_zero_absent (right : Bool) (u : Vec (Lab H) j) (hr : ∀ i, Regular (u i)) :
    0 ∉ (univ.image fun p : Fin j × Fin 3 => shift right (u p.1) p.2) := by
  intro h
  obtain ⟨⟨i,k⟩, _, hk⟩ := mem_image.mp h
  have ht := kernel_t_bound k
  have hd := (hr i).2.1 k
  change shift right (u i) k = 0 at hk
  unfold shift at hk
  split at hk <;> omega

lemma sep_shift_inj (right : Bool) {u : Vec (Lab H) j} (h : Sep u) :
    Function.Injective (fun p : Fin j × Fin 3 => shift right (u p.1) p.2) := by
  rintro ⟨i,k⟩ ⟨i',k'⟩ heq
  change shift right (u i) k = shift right (u i') k' at heq
  have h₁ := kernel_t_bound k
  have h₂ := kernel_t_bound k'
  have hsmall : |dx (u i) k - dx (u i') k'| ≤ 4 := by
    rw [abs_le]
    unfold shift at heq
    split at heq <;> omega
  have hi : i = i' := by
    by_contra hne
    have := h.2 i i' hne k k'
    omega
  subst i'
  have hk : k = k' := by
    by_contra hne
    have := (h.1 i).2.2 k k' hne
    omega
  subst k'
  rfl

lemma sep_card_shifts (right : Bool) {u : Vec (Lab H) j} (h : Sep u) :
    (shifts right u).card = 3*j + 1 := by
  rw [shifts, card_insert_of_notMem (regular_zero_absent right u h.1),
    card_image_of_injective _ (sep_shift_inj right h), card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm j 3]

end GN01BoundedBend
end
end

/-! ## Sieve -/
section
open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend

namespace Sieve

lemma sum_range_zmod {a : ℕ} [NeZero a] (f : ℕ → ℝ) :
    ∑ n ∈ range a, f n = ∑ x : ZMod a, f x.val := by
  refine sum_bij' (fun n _ => (n : ZMod a)) (fun x _ => x.val)
    (fun _ _ => mem_univ _) (fun x _ => mem_range.mpr x.val_lt)
    (fun n hn => ZMod.val_natCast_of_lt (mem_range.mp hn))
    (fun x _ => ZMod.natCast_zmod_val x) ?_
  intro n hn
  rw [ZMod.val_natCast_of_lt (mem_range.mp hn)]

lemma sum_coprime {a e : ℕ} (ha : a ≠ 0) (he : e ≠ 0)
    (hcop : Nat.Coprime a e) (f g : ℕ → ℝ)
    (hf : ∀ x y : ℕ, x ≡ y [MOD a] → f x = f y)
    (hg : ∀ x y : ℕ, x ≡ y [MOD e] → g x = g y) :
    (∑ n ∈ range (a*e), f n * g n) =
      (∑ n ∈ range a, f n) * ∑ n ∈ range e, g n := by
  let _ : NeZero a := ⟨ha⟩
  let _ : NeZero e := ⟨he⟩
  rw [sum_range_zmod, sum_range_zmod f, sum_range_zmod g,
    sum_mul_sum, ← Fintype.sum_prod_type (fun x : ZMod a × ZMod e => f x.1.val * g x.2.val)]
  refine Fintype.sum_equiv (ZMod.chineseRemainder hcop).toEquiv _ _ ?_
  intro x
  have h : (ZMod.chineseRemainder hcop x) = ((x.val : ZMod a), (x.val : ZMod e)) := by
    rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_zmod_val]
    rfl
  change f x.val * g x.val =
    f (ZMod.chineseRemainder hcop x).1.val * g (ZMod.chineseRemainder hcop x).2.val
  rw [h]
  congr 1
  · exact hf _ _ ((ZMod.natCast_eq_natCast_iff ..).mp (ZMod.natCast_zmod_val _).symm)
  · exact hg _ _ ((ZMod.natCast_eq_natCast_iff ..).mp (ZMod.natCast_zmod_val _).symm)

lemma prod_periodic {P : Finset ℕ} {f : ℕ → ℕ → ℝ}
    (hf : ∀ r∈P, ∀ x y : ℕ, x ≡ y [MOD r] → f r x = f r y)
    (x y : ℕ) (h : x ≡ y [MOD (∏ r∈P, r)]) :
    ∏ r∈P, f r x = ∏ r∈P, f r y := by
  exact prod_congr rfl fun r hr => hf r hr x y (h.of_dvd (dvd_prod_of_mem id hr))

/-- CRT factorisation of a sum over one complete period. -/
lemma mean_prod (P : Finset ℕ) (hp : ∀ r∈P, Nat.Prime r) (f : ℕ → ℕ → ℝ)
    (hf : ∀ r∈P, ∀ x y : ℕ, x ≡ y [MOD r] → f r x = f r y) :
    (∑ n ∈ range (∏ r∈P, r), ∏ r∈P, f r n) =
      ∏ r∈P, ∑ n ∈ range r, f r n := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hpa : Nat.Prime a := hp a (mem_insert_self a s)
    have hps : ∀ r∈s, Nat.Prime r := fun r hr => hp r (mem_insert_of_mem hr)
    have hne : ∀ r∈s, r ≠ a := fun r hr => fun h => ha (h ▸ hr)
    have hcop_r : ∀ r∈s, Nat.Coprime a r := by
      intro r hr
      exact (Nat.Prime.coprime_iff_not_dvd hpa).mpr fun h => hne r hr ((Nat.prime_dvd_prime_iff_eq hpa (hps r hr)).mp h).symm
    have hcop : Nat.Coprime a (∏ r∈s, r) := Nat.coprime_prod_right_iff.mpr hcop_r
    have he : (∏ r∈s, r) ≠ 0 := prod_ne_zero_iff.mpr fun r hr => (hps r hr).ne_zero
    have hfs : ∀ r∈s, ∀ x y : ℕ, x ≡ y [MOD r] → f r x = f r y :=
      fun r hr => hf r (mem_insert_of_mem hr)
    simp only [prod_insert ha]
    rw [sum_coprime hpa.ne_zero he hcop (f a) (fun n => ∏ r∈s, f r n)
      (hf a (mem_insert_self a s)) (prod_periodic hfs), ih hps hfs]

/-- Forbidden residues of the input for one prime. -/
def blocked (b : Finset ℤ) (r : ℕ) : Finset (ZMod r) :=
  b.image fun a : ℤ => -(a : ZMod r)

theorem card_blocked (b : Finset ℤ) (r : ℕ) : (blocked b r).card = occ b r := by
  let B := b.image fun a => a % (r:ℤ)
  have heq : blocked b r = B.image (fun a : ℤ => -(a : ZMod r)) := by
    unfold B blocked
    rw [image_image]
    apply image_congr
    intro a _
    simp only [Function.comp_apply, neg_inj, ZMod.intCast_eq_intCast_iff', Int.emod_emod]
  rw [heq]
  apply card_image_of_injOn
  rintro _ hx _ hy hxy
  rcases mem_image.mp hx with ⟨x, _, rfl⟩
  rcases mem_image.mp hy with ⟨y, _, rfl⟩
  simpa only [neg_inj, ZMod.intCast_eq_intCast_iff', Int.emod_emod] using hxy

lemma occ_le {r : ℕ} (hr : Nat.Prime r) (b : Finset ℤ) : occ b r ≤ r := by
  let _ : NeZero r := ⟨hr.ne_zero⟩
  rw [← card_blocked]
  exact (card_le_univ _).trans_eq (ZMod.card r)

lemma prime_of_mem {z r : ℕ} (hr : r ∈ primes z) : Nat.Prime r :=
  (mem_filter.mp hr).2

lemma rough_nonneg (b : Finset ℤ) (z : ℕ) : 0 ≤ roughFactor b z := by
  apply prod_nonneg
  intro r hr
  have hp := prime_of_mem hr
  exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast hp.pos : (0 : ℝ) < r)).mpr
    (by exact_mod_cast occ_le hp b))

lemma unblocked {b : Finset ℤ} {X z r n : ℕ} (hn : n ∈ sifted X z b)
    (hr : r ∈ primes z) : (n : ZMod r) ∉ blocked b r := by
  intro h
  rcases mem_image.mp h with ⟨a, ha, he⟩
  apply (mem_filter.mp hn).2 r hr a ha
  rw [← CharP.intCast_eq_zero_iff (ZMod r) r, Int.cast_add, Int.cast_natCast, ← he]
  exact neg_add_cancel _

lemma occ_lt {b : Finset ℤ} {X z r : ℕ} (hne : (sifted X z b).Nonempty)
    (hr : r ∈ primes z) : occ b r < r := by
  let _ : NeZero r := ⟨(prime_of_mem hr).ne_zero⟩
  obtain ⟨n, hn⟩ := hne
  have hlt : blocked b r ⊂ univ := by
    refine ⟨subset_univ _, fun h => ?_⟩
    exact unblocked hn hr (h (mem_univ _))
  simpa only [card_blocked, card_univ, ZMod.card] using card_lt_card hlt

def w (b : Finset ℤ) (r : ℕ) : ℝ :=
  (occ b r : ℝ) / ((r : ℝ) - (occ b r : ℝ))

def factor (b : Finset ℤ) (r n : ℕ) : ℝ :=
  if (n : ZMod r) ∈ blocked b r then -1 else w b r

lemma w_nonneg {b : Finset ℤ} {r : ℕ} (hr : occ b r < r) : 0 ≤ w b r :=
  div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hr.le))

lemma w_le {b : Finset ℤ} {r : ℕ} (hr : occ b r < r) : w b r ≤ (r : ℝ) := by
  have h : (occ b r : ℝ) + 1 ≤ r := by exact_mod_cast hr
  apply (div_le_iff₀ (show 0 < (r : ℝ) - occ b r by linarith)).mpr
  exact (show (occ b r : ℝ) ≤ r by linarith).trans
    (le_mul_of_one_le_right (by positivity) (by linarith))

lemma factor_abs {b : Finset ℤ} {r : ℕ} (hr : occ b r < r) (n : ℕ) :
    |factor b r n| ≤ (r : ℝ) := by
  unfold factor
  split
  · rw [abs_neg, abs_one]
    exact_mod_cast (show 1 ≤ r by omega)
  · rw [abs_of_nonneg (w_nonneg hr)]
    exact w_le hr

lemma factor_periodic (b : Finset ℤ) (r x y : ℕ) (h : x ≡ y [MOD r]) :
    factor b r x = factor b r y := by
  unfold factor
  rw [(ZMod.natCast_eq_natCast_iff ..).mpr h]

lemma factor_eq_w {b : Finset ℤ} {X z r n : ℕ} (hn : n ∈ sifted X z b)
    (hr : r ∈ primes z) : factor b r n = w b r :=
  ite_eq_right (unblocked hn hr)

lemma sum_factor_aux {r : ℕ} (hr : Nat.Prime r) (b : Finset ℤ) (u : ℝ → ℝ) :
    (∑ n ∈ range r, u (factor b r n)) =
      ((r:ℝ) - occ b r) * u (w b r) + occ b r * u (-1) := by
  let _ : NeZero r := ⟨hr.ne_zero⟩
  rw [sum_range_zmod]
  have heq (x : ZMod r) : u (factor b r x.val) =
      u (w b r) + (if x ∈ blocked b r then u (-1) - u (w b r) else 0) := by
    rw [factor, ZMod.natCast_zmod_val]
    split <;> ring
  simp only [heq, sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const,
    nsmul_eq_mul, card_univ, ZMod.card, filter_mem_eq_inter, univ_inter, card_blocked]
  ring

lemma sum_factor {b : Finset ℤ} {r : ℕ} (hp : Nat.Prime r) (hr : occ b r < r) :
    (∑ n ∈ range r, factor b r n) = 0 := by
  have hn : (r:ℝ) - occ b r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr.ne')
  rw [sum_factor_aux hp b (fun x => x)]
  unfold w
  field_simp
  ring

lemma sum_factor_sq {b : Finset ℤ} {r : ℕ} (hp : Nat.Prime r) (hr : occ b r < r) :
    (∑ n ∈ range r, factor b r n * factor b r n) = r * w b r := by
  have hn : (r:ℝ) - occ b r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr.ne')
  rw [sum_factor_aux hp b (fun x => x*x)]
  unfold w
  field_simp
  ring

end Sieve
end GN01BoundedBend
end
end

/-! ## SieveSquare -/
section
open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend.Sieve

/- Products indexed by subsets of the sieving primes represent squarefree moduli. -/
def modulus (P : Finset ℕ) : ℕ := ∏ r ∈ P, r
def basis (b : Finset ℤ) (P : Finset ℕ) (n : ℕ) : ℝ := ∏ r ∈ P, factor b r n
def weight (b : Finset ℤ) (P : Finset ℕ) : ℝ := ∏ r ∈ P, w b r
def small (z Y : ℕ) : Finset (Finset ℕ) :=
  (primes z).powerset.filter (fun P => modulus P ≤ Y)
def G (b : Finset ℤ) (z Y : ℕ) : ℝ := ∑ P ∈ small z Y, weight b P
def Gstar (b : Finset ℤ) (z : ℕ) : ℝ := ∏ r ∈ primes z, (1 + w b r)

lemma small_spec {P : Finset ℕ} {z Y : ℕ} (h : P ∈ small z Y) :
    P ⊆ primes z ∧ modulus P ≤ Y :=
  ⟨mem_powerset.mp (mem_filter.mp h).1, (mem_filter.mp h).2⟩

lemma modulus_pos {P : Finset ℕ} {z : ℕ} (h : P ⊆ primes z) :
    0 < modulus P :=
  prod_pos fun _ hr => (prime_of_mem (h hr)).pos

lemma weight_nonneg {b : Finset ℤ} {P : Finset ℕ} {z : ℕ}
    (ho : ∀ r ∈ primes z, occ b r < r) (h : P ⊆ primes z) :
    0 ≤ weight b P :=
  prod_nonneg fun _ hr => w_nonneg (ho _ (h hr))

lemma small_card (z Y : ℕ) : (small z Y).card ≤ Y := by
  have hi {P : Finset ℕ} (h : P ∈ small z Y) : (modulus P).primeFactors = P :=
    Nat.primeFactors_prod fun _ hr => prime_of_mem ((small_spec h).1 hr)
  have hc : (small z Y).card ≤ (Icc 1 Y).card := by
    apply card_le_card_of_injOn modulus
    · intro P h
      exact mem_Icc.mpr ⟨modulus_pos (small_spec h).1, (small_spec h).2⟩
    · intro P hP Q hQ heq
      exact (hi hP).symm.trans ((congrArg Nat.primeFactors heq).trans (hi hQ))
  simpa using hc

lemma G_ge_one {b : Finset ℤ} {z Y : ℕ}
    (ho : ∀ r ∈ primes z, occ b r < r) (hY : 1 ≤ Y) : 1 ≤ G b z Y := by
  have he : (∅ : Finset ℕ) ∈ small z Y :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simpa [modulus] using hY⟩
  have hl := single_le_sum (f := weight b)
    (fun P hP => weight_nonneg ho (small_spec hP).1) he
  simpa only [G, weight, prod_empty] using hl

lemma modulus_union_le {z Y : ℕ} {P Q : Finset ℕ}
    (hP : P ∈ small z Y) (hQ : Q ∈ small z Y) : modulus (P ∪ Q) ≤ Y^2 := by
  have hh : P ∩ Q ⊆ primes z := inter_subset_left.trans (small_spec hP).1
  calc
    modulus (P ∪ Q) ≤ modulus (P ∪ Q) * modulus (P ∩ Q) :=
      Nat.le_mul_of_pos_right _ (modulus_pos hh)
    _ = modulus P * modulus Q := prod_union_inter
    _ ≤ Y^2 := by rw [pow_two]; exact Nat.mul_le_mul (small_spec hP).2 (small_spec hQ).2

lemma basis_bound {b : Finset ℤ} {z Y : ℕ} {P : Finset ℕ}
    (ho : ∀ r ∈ primes z, occ b r < r) (hP : P ∈ small z Y) (n : ℕ) :
    |basis b P n| ≤ (Y:ℝ) := by
  rw [basis, abs_prod]
  calc
    _ ≤ ∏ r ∈ P, (r:ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun r hr => factor_abs (ho r ((small_spec hP).1 hr)) n)
    _ ≤ (Y:ℝ) := by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (small_spec hP).2

lemma basis_periodic {b : Finset ℤ} {P R : Finset ℕ} (hP : P ⊆ R)
    {x y : ℕ} (h : x ≡ y [MOD modulus R]) :
    basis b P x = basis b P y := by
  exact prod_congr rfl fun r hr =>
    factor_periodic b _ _ _ (h.of_dvd (dvd_prod_of_mem id (hP hr)))

def select (b : Finset ℤ) (P : Finset ℕ) (r n : ℕ) : ℝ :=
  if r ∈ P then factor b r n else 1

lemma select_prod (b : Finset ℤ) {P R : Finset ℕ} (h : P ⊆ R) (n : ℕ) :
    (∏ r ∈ R, select b P r n) = basis b P n := by
  rw [← prod_subset h (fun r _ hr => (show select b P r n = 1 by simp [select,hr]))]
  exact prod_congr rfl fun r hr => by simp [select,hr]

/-- On a complete period, distinct squarefree moduli are orthogonal. -/
lemma inner_complete {z : ℕ} {P Q : Finset ℕ} {b : Finset ℤ}
    (ho : ∀ r ∈ primes z, occ b r < r) (hP : P ⊆ primes z) (hQ : Q ⊆ primes z) :
    (∑ n ∈ range (modulus (P ∪ Q)), basis b P n * basis b Q n) =
      (modulus (P ∪ Q) : ℝ) * (if P = Q then weight b P else 0) := by
  have hs : P ∪ Q ⊆ primes z := union_subset hP hQ
  let f : ℕ → ℕ → ℝ := fun r n => select b P r n * select b Q r n
  have heq (n : ℕ) : basis b P n * basis b Q n = ∏ r ∈ P ∪ Q, f r n := by
    simp only [f, prod_mul_distrib, select_prod b (show P ⊆ P ∪ Q from subset_union_left),
      select_prod b (show Q ⊆ P ∪ Q from subset_union_right)]
  have hper : ∀ r ∈ P ∪ Q, ∀ x y : ℕ, x ≡ y [MOD r] → f r x = f r y := by
    intro r _ x y h
    simp only [f, select, factor_periodic b r x y h]
  simp only [heq]
  rw [modulus, mean_prod _ (fun _ hr => prime_of_mem (hs hr)) f hper]
  by_cases h : P = Q
  · subst Q
    simp only [union_idempotent, ↓reduceIte, weight, Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro r hr
    simpa only [f, select, hr, ↓reduceIte] using
      sum_factor_sq (prime_of_mem (hP hr)) (ho r (hP hr))
  · rw [ite_eq_right h, mul_zero]
    obtain ⟨r,hr⟩ := not_forall.mp (mt Finset.ext h)
    by_cases hrp : r ∈ P
    · have hrq : r ∉ Q := fun hq => hr (iff_of_true hrp hq)
      apply prod_eq_zero (mem_union_left Q hrp)
      simpa only [f, select, hrp, hrq, ↓reduceIte, mul_one] using
        sum_factor (prime_of_mem (hP hrp)) (ho r (hP hrp))
    · have hrq : r ∈ Q := by by_contra hq; exact hr (iff_of_false hrp hq)
      apply prod_eq_zero (mem_union_right P hrq)
      simpa only [f, select, hrp, hrq, ↓reduceIte, one_mul] using
        sum_factor (prime_of_mem (hQ hrq)) (ho r (hQ hrq))

lemma periodic_sum_le {m : ℕ} {v R : ℝ} (hm : 0 < m)
    (hv : 0 ≤ v) (hR : 0 ≤ R) (f : ℕ → ℝ)
    (hper : ∀ x y : ℕ, x ≡ y [MOD m] → f x = f y)
    (hb : ∀ n, f n ≤ R) (hs : (∑ n ∈ range m, f n) = m * v) (X : ℕ) :
    (∑ n ∈ range X, f n) ≤ X * v + m * R := by
  have hblocks (k : ℕ) : (∑ n ∈ range (m*k), f n) = ((m*k:ℕ):ℝ) * v := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk (i : ℕ) : f (m*k+i) = f i :=
        hper _ _ (Nat.add_modEq_right_iff.mpr (dvd_mul_right m k))
      rw [Nat.mul_succ, sum_range_add, ih]
      simp only [hk, hs, Nat.cast_add, add_mul]
  have ht : (∑ n ∈ range (X % m), f (m * (X / m) + n)) ≤ (m:ℝ) * R := by
    calc
      _ ≤ ∑ _n ∈ range (X % m), R := sum_le_sum (fun _ _ => hb _)
      _ = (Nat.mod X m : ℝ) * R := by
        rw [sum_const, card_range, nsmul_eq_mul]
        rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt X hm).le) hR
  conv_lhs => rw [← Nat.div_add_mod X m, sum_range_add, hblocks]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_div_le X m) hv) ht

lemma inner_le {z Y : ℕ} {P Q : Finset ℕ} {b : Finset ℤ}
    (ho : ∀ r ∈ primes z, occ b r < r) (hP : P ∈ small z Y) (hQ : Q ∈ small z Y)
    (X : ℕ) :
    (∑ n ∈ range X, basis b P n * basis b Q n) ≤
      (X:ℝ) * (if P = Q then weight b P else 0) + (Y:ℝ)^4 := by
  have hs : P ∪ Q ⊆ primes z := union_subset (small_spec hP).1 (small_spec hQ).1
  have hv : 0 ≤ (if P = Q then weight b P else 0) := by
    split
    · exact weight_nonneg ho (small_spec hP).1
    · exact le_rfl
  have hbound (n : ℕ) : basis b P n * basis b Q n ≤ (Y:ℝ)^2 := by
    rw [pow_two]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (basis_bound ho hP n) (basis_bound ho hQ n)
      (abs_nonneg _) (by positivity)
  refine (periodic_sum_le (modulus_pos hs) hv (sq_nonneg _) _
    (fun _ _ h => congrArg₂ (· * ·) (basis_periodic subset_union_left h)
      (basis_periodic subset_union_right h))
    hbound (inner_complete ho (small_spec hP).1 (small_spec hQ).1) X).trans ?_
  apply add_le_add_right
  calc
    _ ≤ (Y:ℝ)^2 * (Y:ℝ)^2 := mul_le_mul_of_nonneg_right
      (by exact_mod_cast modulus_union_le hP hQ) (sq_nonneg _)
    _ = _ := by ring

/-- Bound the complete square, including the incomplete last periods. -/
lemma sum_square_le {b : Finset ℤ} {z : ℕ} (ho : ∀ r ∈ primes z, occ b r < r)
    (X Y : ℕ) :
    (∑ n ∈ range X, (∑ P ∈ small z Y, basis b P n)^2) ≤
      (X:ℝ) * G b z Y + (Y:ℝ)^6 := by
  have row_le {P : Finset ℕ} (hP : P ∈ small z Y) :
      (∑ Q ∈ small z Y, ∑ n ∈ range X, basis b P n * basis b Q n) ≤
        (X:ℝ) * weight b P + (small z Y).card * (Y:ℝ)^4 := by
    refine (sum_le_sum (fun Q hQ => inner_le ho hP hQ X)).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    simp [hP]
  simp_rw [pow_two, sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ P ∈ small z Y, ((X:ℝ) * weight b P + (small z Y).card * (Y:ℝ)^4) := by
      apply sum_le_sum
      intro P hP
      rw [sum_comm]
      exact row_le hP
    _ = (X:ℝ) * G b z Y + ((small z Y).card:ℝ)^2 * (Y:ℝ)^4 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, G]
      ring
    _ ≤ _ := by
      apply add_le_add_right
      calc
        _ ≤ (Y:ℝ)^2 * (Y:ℝ)^4 := by
          gcongr
          exact small_card _ _
        _ = _ := by ring

lemma sifted_mul_sq_le {b : Finset ℤ} {z : ℕ} (ho : ∀ r ∈ primes z, occ b r < r)
    (X Y : ℕ) :
    ((sifted X z b).card : ℝ) * G b z Y ^ 2 ≤ (X:ℝ) * G b z Y + (Y:ℝ)^6 := by
  refine le_trans ?_ (sum_square_le ho X Y)
  calc
    _ = ∑ _n ∈ sifted X z b, G b z Y ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ n ∈ sifted X z b, (∑ P ∈ small z Y, basis b P n)^2 := by
      apply sum_congr rfl
      intro n hn
      unfold G
      congr 1
      apply sum_congr rfl
      intro P hP
      exact prod_congr rfl fun r hr => (factor_eq_w hn ((small_spec hP).1 hr)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

end GN01BoundedBend.Sieve
end
end

/-! ## SieveMarkov -/
section
open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend.Sieve

lemma prime_mem_le {r z : ℕ} (hr : r ∈ primes z) : r ≤ z :=
  Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hr).1)

lemma div_le_factorial_val {r : ℕ} (hr : Nat.Prime r) (z : ℕ) :
    z / r ≤ z.factorial.factorization r := by
  rw [Nat.factorization_factorial hr (show Nat.log r z < Nat.log r z + 2 by omega)]
  simpa only [pow_one] using
    (single_le_sum (f := fun i => z / r^i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log r z + 2) from mem_Ico.mpr ⟨le_rfl, by omega⟩))

lemma sum_log_le_factorial (z : ℕ) :
    (∑ r ∈ primes z, ((z/r:ℕ):ℝ) * Real.log r) ≤ Real.log z.factorial := by
  have hsub : primes z ⊆ z.factorial.primeFactors := by
    intro r hr
    have hp := prime_of_mem hr
    exact Nat.mem_primeFactors.mpr
      ⟨hp, Nat.dvd_factorial hp.pos (prime_mem_le hr), z.factorial_ne_zero⟩
  have hlog : Real.log z.factorial =
      ∑ r ∈ z.factorial.primeFactors, (z.factorial.factorization r : ℝ) * Real.log r := by
    have hprod : (z.factorial:ℝ) =
        ∏ r ∈ z.factorial.primeFactors, (r:ℝ) ^ z.factorial.factorization r := by
      simpa only [Nat.cast_prod, Nat.cast_pow] using congrArg (fun n : ℕ => (n:ℝ))
        (Nat.prod_primeFactors_pow_factorization z.factorial_ne_zero)
    have hne (r : ℕ) (hr : r ∈ z.factorial.primeFactors) :
        (r:ℝ) ^ z.factorial.factorization r ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Nat.mem_primeFactors.mp hr).1.ne_zero)
    rw [hprod, Real.log_prod hne]
    simp only [Real.log_pow]
  rw [hlog]
  calc
    _ ≤ ∑ r ∈ primes z, (z.factorial.factorization r : ℝ) * Real.log r := by
      apply sum_le_sum
      intro r hr
      have hp := prime_of_mem hr
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast div_le_factorial_val hp z)
        hp.log_pos.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun r hr _ =>
      mul_nonneg (by positivity) (Nat.mem_primeFactors.mp hr).1.log_pos.le)

lemma div_half {r z : ℕ} (hr : r ∈ primes z) : z ≤ 2 * (z/r) * r := by
  have hp := prime_of_mem hr
  have h1 : 1 ≤ z/r := (Nat.one_le_div_iff hp.pos).mpr (prime_mem_le hr)
  have h2 : r ≤ r * (z/r) := Nat.le_mul_of_pos_right _ h1
  have h3 := Nat.mod_lt z hp.pos
  have h4 := Nat.div_add_mod z r
  linarith

/-- The factorial gives an elementary upper bound for the mean cost of a prime. -/
lemma sum_log_div (z : ℕ) (hz : 0 < z) :
    (∑ r ∈ primes z, Real.log r / (r:ℝ)) ≤ 2 * Real.log z := by
  have hz' : (0:ℝ) < z := by exact_mod_cast hz
  apply le_of_mul_le_mul_left _ hz'
  calc
    _ = ∑ r ∈ primes z, (z:ℝ) * (Real.log r / (r:ℝ)) := mul_sum _ _ _
    _ ≤ ∑ r ∈ primes z, 2 * (((z/r:ℕ):ℝ) * Real.log r) := by
      refine sum_le_sum ?_
      intro r hr
      have hp := prime_of_mem hr
      have hr' : 0 < (r:ℝ) := by exact_mod_cast hp.pos
      rw [← mul_div_assoc, div_le_iff₀ hr']
      have hh : (z:ℝ) ≤ 2 * ((z/r:ℕ):ℝ) * r := by exact_mod_cast div_half hr
      exact (mul_le_mul_of_nonneg_right hh hp.log_pos.le).trans_eq (by ring)
    _ ≤ 2 * Real.log z.factorial := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_log_le_factorial z) (by norm_num)
    _ ≤ 2 * Real.log ((z:ℝ)^z) := by
      have hf : 0 < (z.factorial:ℝ) := by exact_mod_cast z.factorial_pos
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hf
        (by exact_mod_cast z.factorial_le_pow)) (by norm_num)
    _ = _ := by rw [Real.log_pow]; ring

lemma sum_weights (b : Finset ℤ) (P : Finset ℕ) :
    (∑ Q ∈ P.powerset, weight b Q) = ∏ r ∈ P, (1 + w b r) :=
  (prod_one_add _).symm

lemma w_identity {b : Finset ℤ} {r : ℕ} (hp : Nat.Prime r) (ho : occ b r < r) :
    w b r = (1 + w b r) * ((occ b r:ℝ) / r) := by
  have hn : (r:ℝ) - occ b r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ho.ne')
  have hr : (r:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold w
  field_simp
  ring

lemma sum_weight_log {b : Finset ℤ} (P : Finset ℕ)
    (hp : ∀ r ∈ P, Nat.Prime r) (ho : ∀ r ∈ P, occ b r < r) :
    (∑ Q ∈ P.powerset, weight b Q * Real.log (modulus Q)) =
      (∏ r ∈ P, (1 + w b r)) * ∑ r ∈ P, ((occ b r:ℝ)/r) * Real.log r := by
  induction P using Finset.induction_on with
  | empty => simp [weight, modulus]
  | @insert a P ha ih =>
    have hpa := hp a (mem_insert_self a P)
    have hoa := ho a (mem_insert_self a P)
    have hps : ∀ r ∈ P, Nat.Prime r := fun r hr => hp r (mem_insert_of_mem hr)
    have hos : ∀ r ∈ P, occ b r < r := fun r hr => ho r (mem_insert_of_mem hr)
    have hi : (∑ Q ∈ P.powerset, weight b (insert a Q) * Real.log (modulus (insert a Q))) =
        w b a * Real.log a * (∑ Q ∈ P.powerset, weight b Q) +
        w b a * (∑ Q ∈ P.powerset, weight b Q * Real.log (modulus Q)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro Q hQ
      have hsub := mem_powerset.mp hQ
      have haQ : a ∉ Q := fun hm => ha (hsub hm)
      have hm : modulus Q ≠ 0 := prod_ne_zero_iff.mpr
        fun _ hr => (hps _ (hsub hr)).ne_zero
      have hw : weight b (insert a Q) = w b a * weight b Q := prod_insert haQ
      have hq : modulus (insert a Q) = a * modulus Q := prod_insert haQ
      rw [hw, hq, Nat.cast_mul, Real.log_mul (by exact_mod_cast hpa.ne_zero)
        (by exact_mod_cast hm)]
      ring
    rw [sum_powerset_insert ha, hi, ih hps hos, sum_weights, prod_insert ha, sum_insert ha]
    have hv := w_identity hpa hoa
    linear_combination (Real.log a * (∏ r ∈ P, (1 + w b r))) * hv

lemma cost_le {z Y : ℕ} {b : Finset ℤ} (hz : 2 ≤ z) (hy : z^(8*b.card) ≤ Y) :
    2 * (∑ r ∈ primes z, ((occ b r:ℝ)/r) * Real.log r) ≤ Real.log Y := by
  have hz' : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hlog : 0 ≤ Real.log z := Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
  have ht : Real.log ((z:ℝ)^(8*b.card)) ≤ Real.log Y :=
    Real.log_le_log (by positivity) (by exact_mod_cast hy)
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at ht
  calc
    _ ≤ 2 * ((b.card:ℝ) * ∑ r ∈ primes z, Real.log r / (r:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [mul_sum]
      refine sum_le_sum ?_
      intro r hr
      have hc : (occ b r:ℝ) ≤ b.card := by
        exact_mod_cast (show occ b r ≤ b.card from card_image_le)
      have hp := prime_of_mem hr
      calc
        _ = (occ b r:ℝ) * (Real.log r / (r:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc
          (div_nonneg hp.log_pos.le (by positivity))
    _ ≤ 2 * ((b.card:ℝ) * (2 * Real.log z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sum_log_div _ (by omega)) (by positivity)) (by norm_num)
    _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b.card) hlog]

lemma y_two_le {z Y : ℕ} {b : Finset ℤ} (hb : b.Nonempty) (hz : 2 ≤ z)
    (hy : z^(8*b.card) ≤ Y) : 2 ≤ Y := by
  have hbc := card_pos.mpr hb
  exact hz.trans ((Nat.le_self_pow (by omega : 8*b.card ≠ 0) z).trans hy)

lemma Gstar_nonneg {b : Finset ℤ} {z : ℕ} (ho : ∀ r ∈ primes z, occ b r < r) :
    0 ≤ Gstar b z :=
  prod_nonneg fun _ hr => add_nonneg zero_le_one (w_nonneg (ho _ hr))

/-- Markov's inequality applied to the logarithms of the squarefree moduli. -/
lemma Gstar_le {b : Finset ℤ} {z Y : ℕ} (hb : b.Nonempty) (hz : 2 ≤ z)
    (hy : z^(8*b.card) ≤ Y) (ho : ∀ r ∈ primes z, occ b r < r) :
    Gstar b z ≤ 2 * G b z Y := by
  have hY := y_two_le hb hz hy
  have hlog : 0 < Real.log Y := Real.log_pos (by exact_mod_cast hY)
  have each (P : Finset ℕ) (hP : P ∈ (primes z).powerset) :
      weight b P * Real.log Y ≤ weight b P * Real.log (modulus P) +
        (if modulus P ≤ Y then weight b P else 0) * Real.log Y := by
    have hw := weight_nonneg ho (mem_powerset.mp hP)
    have hm := modulus_pos (mem_powerset.mp hP)
    split
    · have hnon : 0 ≤ Real.log (modulus P) := Real.log_nonneg (by exact_mod_cast hm)
      exact le_add_of_nonneg_left (mul_nonneg hw hnon)
    · rename_i h
      rw [zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (by exact_mod_cast (show 0 < Y by omega))
          (by exact_mod_cast (not_le.mp h).le)) hw
  have hsum := sum_le_sum each
  rw [← sum_mul, sum_weights, sum_add_distrib, ← sum_mul, ← sum_filter,
    sum_weight_log _ (fun _ hr => prime_of_mem hr) ho] at hsum
  change Gstar b z * Real.log Y ≤ Gstar b z *
    (∑ r ∈ primes z, ((occ b r:ℝ)/r) * Real.log r) + G b z Y * Real.log Y at hsum
  have hh := mul_le_mul_of_nonneg_left (cost_le hz hy) (Gstar_nonneg ho)
  apply le_of_mul_le_mul_right _ hlog
  linarith

lemma Gstar_mul_rough {b : Finset ℤ} {z : ℕ} (ho : ∀ r ∈ primes z, occ b r < r) :
    Gstar b z * roughFactor b z = 1 := by
  rw [Gstar, roughFactor, ← prod_mul_distrib]
  apply prod_eq_one
  intro r hr
  have hn : (r:ℝ) - occ b r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ho r hr).ne')
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast (prime_of_mem hr).ne_zero
  unfold w
  field_simp
  ring

end GN01BoundedBend.Sieve
end
end

/-! ## SieveBound -/
section
open Finset
noncomputable section
namespace GN01BoundedBend

open Sieve in
/-- Upper-bound sieve for a finite shift set, with explicit truncation error. -/
theorem sifted_bound {X Y z : ℕ} {b : Finset ℤ} (hb : b.Nonempty) (hz : 2 ≤ z)
    (hy : z^(8*b.card) ≤ Y) :
    ((sifted X z b).card : ℝ) ≤ 2*(X:ℝ)*roughFactor b z + 2*(Y:ℝ)^6 := by
  have hr := rough_nonneg b z
  by_cases hn : (sifted X z b).Nonempty
  · have ho : ∀ r ∈ primes z, occ b r < r := fun _ h => occ_lt hn h
    have hG : 1 ≤ G b z Y := G_ge_one ho (by have := y_two_le hb hz hy; omega)
    have hG' : 0 < G b z Y := lt_of_lt_of_le zero_lt_one hG
    have hi : 1 ≤ 2 * G b z Y * roughFactor b z :=
      (Gstar_mul_rough ho).symm.le.trans
        (mul_le_mul_of_nonneg_right (Gstar_le hb hz hy ho) hr)
    have ht : (X:ℝ) * G b z Y ≤ 2 * (X:ℝ) * roughFactor b z * G b z Y ^ 2 := by
      calc
        _ ≤ (X:ℝ) * G b z Y * (2 * G b z Y * roughFactor b z) :=
          le_mul_of_one_le_right (by positivity) hi
        _ = _ := by ring
    have he : (Y:ℝ)^6 ≤ 2 * (Y:ℝ)^6 * G b z Y ^ 2 := by
      calc
        _ ≤ 2 * (Y:ℝ)^6 := le_mul_of_one_le_left (by positivity) (by norm_num)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hG)
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hG')
    rw [add_mul]
    exact (sifted_mul_sq_le ho X Y).trans (add_le_add ht he)
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    positivity


end GN01BoundedBend
end
end

/-! ## TailBase -/
section
/-! Elementary bounds for individual singular factors. -/

open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend

lemma occ_le (b : Finset ℤ) {r : ℕ} (hr : 2 ≤ r) : occ b r ≤ r := by
  have hp : 0 < (r : ℤ) := by omega
  unfold occ
  have h : (b.image fun a => a % (r : ℤ)) ⊆ Ico 0 (r : ℤ) := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact mem_Ico.mpr ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
  simpa using card_le_card h

lemma tail_prime {r z : ℕ} (hr : r ∈ primes z) : 2 ≤ r :=
  (mem_filter.mp hr).2.two_le

lemma tail_base_pos {r : ℕ} (hr : 2 ≤ r) : 0 < 1 - 1/(r : ℝ) := by
  have ha : 1 < (r : ℝ) := by exact_mod_cast hr
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (r : ℝ))).mpr ha)

lemma tail_num_nonneg (b : Finset ℤ) {r : ℕ} (hr : 2 ≤ r) :
    0 ≤ 1 - (occ b r : ℝ) / (r : ℝ) := by
  have ha : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  exact sub_nonneg.mpr ((div_le_one ha).mpr (by exact_mod_cast occ_le b hr))

lemma sing_factor_nonneg (b : Finset ℤ) {r : ℕ} (hr : 2 ≤ r) :
    0 ≤ (1 - (occ b r : ℝ) / (r : ℝ)) / (1 - 1 / (r : ℝ))^b.card :=
  div_nonneg (tail_num_nonneg b hr) (pow_nonneg (tail_base_pos hr).le _)

lemma sing_nonneg (b : Finset ℤ) (z : ℕ) : 0 ≤ sing b z :=
  prod_nonneg fun _ hr => sing_factor_nonneg b (tail_prime hr)

lemma tail_rough_nonneg (b : Finset ℤ) (z : ℕ) : 0 ≤ roughFactor b z :=
  prod_nonneg fun _ hr => tail_num_nonneg b (tail_prime hr)

lemma tail_inv_nonneg (z : ℕ) : 0 ≤ ∏ r ∈ primes z, (1-1/(r : ℝ))⁻¹ :=
  prod_nonneg fun _ hr => inv_nonneg.mpr (tail_base_pos (tail_prime hr)).le

lemma sing_factorization (b : Finset ℤ) (z : ℕ) :
    sing b z = roughFactor b z * (∏ r ∈ primes z, (1-1/(r : ℝ))⁻¹)^b.card := by
  unfold sing roughFactor
  rw [prod_div_distrib, prod_pow, prod_inv_distrib, inv_pow, div_eq_mul_inv]

lemma prod_inv_le {z : ℕ} (hz : 1 ≤ z) :
    (∏ r ∈ primes z, (1-1/(r : ℝ))⁻¹) ≤ z := by
  induction z, hz using Nat.le_induction with
  | base =>
    have h : primes 1 = ∅ := by decide
    simp [h]
  | succ z hz ih =>
    rw [show primes (z+1) =
      if (z+1).Prime then insert (z+1) (primes z) else primes z by
        simp only [primes, range_add_one, filter_insert]]
    split
    · rw [prod_insert (by simp [primes])]
      have hp : 0 < (z : ℝ) := by exact_mod_cast hz
      have he : (1 - 1 / ((z+1:ℕ) : ℝ))⁻¹ = ((z+1:ℕ) : ℝ) / z := by
        push_cast
        rw [show (1 - 1 / ((z:ℝ)+1)) = (z:ℝ)/(z+1) by field_simp; ring, inv_div]
      rw [he]
      exact (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ ((z+1:ℕ):ℝ) / z)).trans
        (le_of_eq (div_mul_cancel₀ _ hp.ne'))
    · exact ih.trans (by norm_num)

lemma sing_le (b : Finset ℤ) {z : ℕ} (hz : 1 ≤ z) : sing b z ≤ (z : ℝ)^b.card := by
  have h : roughFactor b z ≤ 1 := by
    apply prod_le_one₀
    · exact fun _ hr => tail_num_nonneg b (tail_prime hr)
    · intro r _
      exact sub_le_self _ (by positivity)
  rw [sing_factorization]
  calc
    _ ≤ 1 * (z : ℝ)^b.card := mul_le_mul h
      (pow_le_pow_left₀ (tail_inv_nonneg z) (prod_inv_le hz) _)
      (pow_nonneg (tail_inv_nonneg z) _) (by norm_num)
    _ = _ := one_mul _

end GN01BoundedBend
end
end

/-! ## TailHarmonic -/
section
/-! A finite harmonic lower bound, using only the geometric Euler product on smooth numbers. -/

open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend

lemma tail_log_le (z : ℕ) :
    Real.log z ≤ ∏ r ∈ primes z, (1 - 1 / (r : ℝ))⁻¹ := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intros; simp [mul_comm] }
  have hp : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← one_div]
    exact sub_pos.mp (tail_base_pos hp.two_le)
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) hp (z+1)).2
  let I := Icc 1 z
  have hi : ∀ i ∈ I, i ∈ (z+1).smoothNumbers := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact Nat.mem_smoothNumbers'.mpr fun p _ hd =>
      Nat.lt_succ_of_le ((Nat.le_of_dvd h1 hd).trans h2)
  let e : ↥I ↪ ↥(z+1).smoothNumbers :=
    ⟨fun i => ⟨i.val, hi _ i.property⟩,
      fun _ _ he => Subtype.ext (congrArg (fun m : ↥(z+1).smoothNumbers => m.val) he)⟩
  have hs' := hs.summable.sum_le_tsum (I.attach.map e) (by
    intro n _
    change 0 ≤ ((n.val : ℕ) : ℝ)⁻¹
    positivity)
  rw [hs.tsum_eq, sum_map] at hs'
  have hlog : Real.log z ≤ (harmonic z : ℝ) := by
    simpa using log_le_harmonic_floor (z : ℝ) (Nat.cast_nonneg _)
  refine hlog.trans ?_
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [← Finset.sum_attach I (fun i => (i : ℝ)⁻¹)]
  simp only [one_div]
  exact hs'

theorem rough_le {z : ℕ} (hz : 2 ≤ z) (b : Finset ℤ) :
    roughFactor b z ≤ sing b z / (Real.log z)^b.card := by
  have hlog : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz)
  apply (le_div_iff₀ (pow_pos hlog _)).mpr
  rw [sing_factorization]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog.le (tail_log_le z) _)
    (tail_rough_nonneg b z)

end GN01BoundedBend
end
end

/-! ## PrimeSieve -/
section
/-! From the finite upper-bound sieve to the endpoint frequencies. -/
open Finset Filter
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend

namespace Sieve

lemma eventual_poly_le (h : ℕ) : ∀ᶠ n : ℕ in atTop, n^h ≤ 2^n := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt h
    (by norm_num : (1:ℝ) < 2)).eventually (ge_mem_nhds zero_lt_one)] with n hn
  have dh : (n:ℝ)^h / 2^n ≤ 1 := hn
  exact_mod_cast (div_le_one (by positivity : 0 < (2:ℝ)^n)).mp dh

lemma eventual_width : ∀ᶠ n : ℕ in atTop, 2^n + width n + 6 ≤ lowX n := by
  filter_upwards [eventual_poly_le 3, eventually_ge_atTop 1] with n hn hn1
  have h1 : 1 ≤ 2^n := Nat.one_le_pow _ _ (by decide)
  have h2 : 2^(n+19) ≤ lowX n := Nat.pow_le_pow_right (by decide) (by omega : n+19 ≤ 32*n)
  rw [pow_add] at h2
  rw [width, mul_pow]
  omega

lemma freq_card {A : Finset ℕ} (hA : A.Nonempty) (b : Finset ℤ) :
    freq A b * A.card = ((A.filter (fun p => primeAll p b)).card:ℝ) := by
  have hp : (A.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hA).ne'
  rw [freq, Fintype.expect_eq_sum_div_card, Fintype.card_coe, div_mul_cancel₀ _ hp]
  refine (sum_attach A (fun p => ind (primeAll p b))).trans ?_
  simp [ind]

lemma freq_le_sifted {n d : ℕ} {A : Finset ℕ} {b : Finset ℤ} (hA : Pool n d A)
    (hb : ∀ a ∈ b, |a| ≤ (width n:ℤ) + 6) (hn : 2^n + width n + 6 ≤ lowX n)
    (h : ℕ) :
    freq A b * A.card ≤ ((sifted (topX n) (2^(n/h)) b).card:ℝ) := by
  rw [freq_card hA.nonempty]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hp, hprime⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨mem_range.mpr (hA.hi _ hp), ?_⟩
  intro r hr a ha hd
  have hl := hA.lo p hp
  have hrp := prime_of_mem hr
  have hzp : r ≤ 2^n := (prime_mem_le hr).trans
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _))
  have hab := (abs_le.mp (hb a ha)).1
  have hlt : r < ((p:ℤ) + a).toNat := by omega
  have hd' : r ∣ ((p:ℤ) + a).toNat := by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ (p:ℤ) + a)]
    exact hd
  exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hrp (hprime a ha)).mp hd')

lemma z_ge_two {n h : ℕ} (hh : 1 ≤ h) (hn : h ≤ n) : 2 ≤ 2^(n/h) :=
  Nat.le_self_pow (by have := (Nat.one_le_div_iff hh).mpr hn; omega) _

lemma z_pow_le {n h : ℕ} : (2^(n/h))^(8*h) ≤ (2:ℕ)^(8*n) := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.div_mul_le_self n h
  linarith

lemma log_z_bound {n h : ℕ} (hh : 1 ≤ h) (hn : h ≤ n) :
    (n:ℝ) ≤ 4 * (h:ℝ) * Real.log ((2^(n/h):ℕ):ℝ) := by
  have h1 : 1 ≤ n/h := (Nat.one_le_div_iff hh).mpr hn
  have h2 : h ≤ h * (n/h) := Nat.le_mul_of_pos_right _ h1
  have h3 := Nat.mod_lt n hh
  have h4 := Nat.div_add_mod n h
  have h5 : n ≤ 2 * h * (n/h) := by linarith
  have h6 : (n:ℝ) ≤ 2 * (h:ℝ) * ((n/h:ℕ):ℝ) := by exact_mod_cast h5
  have hl : (1:ℝ) / 2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1
    norm_num
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  calc
    _ ≤ 2 * (h:ℝ) * ((n/h:ℕ):ℝ) := h6
    _ = 4 * (h:ℝ) * (((n/h:ℕ):ℝ) * (1/2)) := by ring
    _ ≤ _ := by gcongr

lemma scaled_error {n h : ℕ} (hn : n^h ≤ 2^n) :
    ((2^(8*n):ℕ):ℝ)^6 * (n:ℝ)^h ≤ (topX n:ℝ) := by
  have h' : (2^(8*n))^6 * n^h ≤ topX n := by
    calc
      _ ≤ (2^(8*n))^6 * 2^n := Nat.mul_le_mul_left _ hn
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega : 8*n*6+n ≤ 64*n)
  exact_mod_cast h'

lemma scaled_rough {n h : ℕ} {b : Finset ℤ} (hh : 1 ≤ h) (hn : h ≤ n)
    (hb : b.card = h) :
    roughFactor b (2^(n/h)) * (n:ℝ)^h ≤ (4 * (h:ℝ))^h * sing b (2^(n/h)) := by
  have hz := z_ge_two hh hn
  have hl : 0 < Real.log ((2^(n/h):ℕ):ℝ) := Real.log_pos (by exact_mod_cast hz)
  have hr := rough_le hz b
  rw [hb] at hr
  have hnn := sing_nonneg b (2^(n/h))
  calc
    _ ≤ sing b (2^(n/h)) / Real.log ((2^(n/h):ℕ):ℝ)^h *
        (4 * (h:ℝ) * Real.log ((2^(n/h):ℕ):ℝ))^h :=
      mul_le_mul hr (pow_le_pow_left₀ (by positivity) (log_z_bound hh hn) _)
        (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow]
      field_simp

lemma scaled_freq_card {n h d : ℕ} {b : Finset ℤ} {A : Finset ℕ}
    (hh : 1 ≤ h) (hn : h ≤ n) (hpoly : n^h ≤ 2^n)
    (hw : 2^n + width n + 6 ≤ lowX n) (hA : Pool n d A)
    (hc : b.card = h) (hb : ∀ a ∈ b, |a| ≤ (width n:ℤ) + 6) :
    freq A b * A.card * (n:ℝ)^h ≤
      2 * (topX n:ℝ) * ((4 * (h:ℝ))^h * sing b (2^(n/h)) + 1) := by
  have hne : b.Nonempty := card_pos.mp (by omega)
  have hy : (2^(n/h))^(8*b.card) ≤ (2:ℕ)^(8*n) := by rw [hc]; exact z_pow_le
  have hct := (freq_le_sifted hA hb hw h).trans
    (sifted_bound hne (z_ge_two hh hn) hy)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hct (pow_nonneg (Nat.cast_nonneg n) h)
    _ = 2*(topX n:ℝ) * (roughFactor b (2^(n/h)) * (n:ℝ)^h) +
        2 * (((2^(8*n):ℕ):ℝ)^6 * (n:ℝ)^h) := by ring
    _ ≤ 2*(topX n:ℝ) * ((4 * (h:ℝ))^h * sing b (2^(n/h))) +
        2*(topX n:ℝ) := add_le_add
      (mul_le_mul_of_nonneg_left (scaled_rough hh hn hc) (by positivity))
      (mul_le_mul_of_nonneg_left (scaled_error hpoly) (by norm_num))
    _ = _ := by ring

lemma freq_constant (d : ℕ) {h : ℕ} (hh : 1 ≤ h) {s : ℝ} (hs : 0 ≤ s) :
    2*(d:ℝ) * ((4*(h:ℝ))^h * s + 1) ≤
      ((((2*d+1)*4:ℕ):ℝ)*h)^h * (s+1) := by
  have hreal : (1:ℝ) ≤ h := by exact_mod_cast hh
  have h1 : 1 ≤ (4*(h:ℝ))^h := one_le_pow₀ (by linarith)
  have h2 : 2*(d:ℝ) ≤ (2*(d:ℝ)+1)^h :=
    (le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (by have := Nat.cast_nonneg (α := ℝ) d; linarith) (by omega))
  calc
    _ ≤ (2*(d:ℝ)+1)^h * ((4*(h:ℝ))^h * s + (4*(h:ℝ))^h) :=
      mul_le_mul h2 (add_le_add_right h1 _) (by positivity) (by positivity)
    _ = (2*(d:ℝ)+1)^h * (4*(h:ℝ))^h * (s+1) := by ring
    _ = _ := by
      rw [← mul_pow]
      push_cast
      ring

end Sieve

open Sieve in
/-- Each nonempty shift set of cardinality h has the expected sieve upper bound,
uniformly over the endpoint pools. Only the threshold depends on h. -/
theorem freq_bound (d : ℕ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ h : ℕ, 1 ≤ h →
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ, Pool n d A → ∀ b : Finset ℤ,
      b.card = h → (∀ a ∈ b, |a| ≤ (width n : ℤ)+6) →
      freq A b * (n : ℝ)^(h-1) ≤ ((C : ℝ)*h)^h * (sing b (2^(n/h)) + 1) := by
  refine ⟨(2*d+1)*4, by omega, ?_⟩
  intro h hh
  filter_upwards [eventually_ge_atTop h, eventual_poly_le h, eventual_width]
    with n hn hpoly hw
  intro A hA b hc hb
  have ht : 0 < (topX n:ℝ) := by exact_mod_cast topX_pos n
  have hf : 0 ≤ freq A b := expect_nonneg (fun _ _ => ind_nonneg _)
  have hmany : (topX n:ℝ) ≤ (d:ℝ) * n * A.card := by exact_mod_cast hA.many
  have hpow : (n:ℝ)^(h-1) * n = (n:ℝ)^h := by
    rw [← pow_succ, Nat.sub_add_cancel hh]
  apply le_of_mul_le_mul_right _ ht
  calc
    _ ≤ freq A b * (n:ℝ)^(h-1) * (d * (n:ℝ) * A.card) :=
      mul_le_mul_of_nonneg_left hmany (by positivity)
    _ = d * (freq A b * A.card * (n:ℝ)^h) := by rw [← hpow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (scaled_freq_card hh hn hpoly hw hA hc hb)
      (Nat.cast_nonneg d)
    _ = 2*(d:ℝ) * ((4*(h:ℝ))^h * sing b (2^(n/h)) + 1) * topX n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (freq_constant d hh (sing_nonneg b _)) ht.le


end GN01BoundedBend
end
end

/-! ## SingularRows -/
section
/-! Collision estimates for affine rows in the bounded bend problem. -/

open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend.SingAvg

abbrev Row (j : ℕ) := Option (Fin j × Fin 3)
abbrev Pair (j : ℕ) := Row j × Row j

variable {H j : ℕ}

def val (right : Bool) (u : Vec (Lab H) j) (i : Row j) : ℤ :=
  match i with
  | none => 0
  | some ai => shift right (u ai.1) ai.2

def dif (right : Bool) (p : Pair j) (u : Vec (Lab H) j) : ℤ :=
  val right u p.1 - val right u p.2

lemma rows_image (right : Bool) (u : Vec (Lab H) j) :
    shifts right u = univ.image (val right u) := by
  ext z
  simp only [shifts, mem_insert, mem_image, mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨ai, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some ai, rfl⟩
  · rintro ⟨_ | ai, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨ai, rfl⟩

lemma card_rows (j : ℕ) : Fintype.card (Row j) = 3*j+1 := by
  simp [Row, Fintype.card_option, mul_comm]

lemma card_pairs (j : ℕ) : Fintype.card (Pair j) = (3*j+1)^2 := by
  rw [Fintype.card_prod, card_rows, pow_two]

lemma card_shifts_le (right : Bool) (u : Vec (Lab H) j) :
    (shifts right u).card ≤ 3*j+1 := by
  rw [rows_image, ← card_rows, ← card_univ]
  exact card_image_le

lemma val_bound (_hH : 1 ≤ H) (right : Bool) (u : Vec (Lab H) j) (i : Row j) :
    |val right u i| ≤ 12 * (H:ℤ) := by
  rcases i with _ | ⟨a, k⟩
  · simp [val]
  · have ha := (u a).1.isLt
    have hb := (u a).2.1.isLt
    have hc := (u a).2.2.isLt
    rw [abs_le]
    cases right <;> fin_cases k <;> simp [val, shift, t, dx] <;> omega

lemma dif_bound (hH : 1 ≤ H) (right : Bool) (p : Pair j) (u : Vec (Lab H) j) :
    (dif right p u).natAbs ≤ 24 * H := by
  have ha := abs_le.mp (val_bound hH right u p.1)
  have hb := abs_le.mp (val_bound hH right u p.2)
  unfold dif
  omega

section Translation
variable [NeZero H]

/-- Translate just one of the two free coordinates in one label. -/
def step (x : Bool) (v : Fin H) : Lab H := if x then (v,0,0) else (0,v,0)

def move (a : Fin j) (x : Bool) (v : Fin H) : Equiv.Perm (Vec (Lab H) j) :=
  Equiv.addRight (fun b => if b = a then step x v else 0)

lemma move_eq (a : Fin j) (x : Bool) (v : Fin H) (u : Vec (Lab H) j) :
    move a x v u a = u a + step x v := by simp [move]

lemma move_ne {a b : Fin j} (hab : b ≠ a) (x : Bool) (v : Fin H)
    (u : Vec (Lab H) j) : move a x v u b = u b := by simp [move, hab]

lemma single_inj (right : Bool) (k : Fin 3) :
    ∃ x : Bool, ∀ y : Lab H, Function.Injective fun v : Fin H =>
      shift right (y + step x v) k := by
  fin_cases k
  · refine ⟨true, fun y v w he => add_left_cancel (a := y.1) ?_⟩
    apply Fin.ext
    cases right <;> simp [shift, dx, step, t] at he <;> omega
  · refine ⟨false, fun y v w he => add_left_cancel (a := y.2.1) ?_⟩
    apply Fin.ext
    cases right <;> simp [shift, dx, step, t] at he <;> omega
  · refine ⟨true, fun y v w he => add_left_cancel (a := y.1) ?_⟩
    apply Fin.ext
    cases right <;> simp [shift, dx, step, t] at he <;> omega

lemma same_inj (right : Bool) {k l : Fin 3} (hkl : k ≠ l) (y : Lab H) :
    Function.Injective fun v : Fin H =>
      shift right (y + step true v) k - shift right (y + step true v) l := by
  intro v w he
  apply add_left_cancel (a := y.1)
  apply Fin.ext
  fin_cases k <;> fin_cases l <;> first
    | exact False.elim (hkl rfl)
    | cases right <;> simp [shift, dx, step, t] at he <;> omega

lemma dif_inj (right : Bool) (p : Pair j) (hne : p.1 ≠ p.2) :
    ∃ e : Fin H → Equiv.Perm (Vec (Lab H) j), ∀ u,
      Function.Injective fun v => dif right p (e v u) := by
  rcases p with ⟨_ | ⟨a,k⟩, _ | ⟨b,l⟩⟩
  · exact False.elim (hne rfl)
  · obtain ⟨x, h⟩ := single_inj (H := H) right l
    refine ⟨move b x, fun u v w he => h (u b) ?_⟩
    simpa [dif, val, move_eq] using he
  · obtain ⟨x, h⟩ := single_inj (H := H) right k
    refine ⟨move a x, fun u v w he => h (u a) ?_⟩
    simpa [dif, val, move_eq] using he
  · by_cases hab : b = a
    · subst b
      have hkl : k ≠ l := fun eq => hne (by rw [eq])
      refine ⟨move a true, fun u v w he => same_inj right hkl (u a) ?_⟩
      simpa [dif, val, move_eq] using he
    · obtain ⟨x, h⟩ := single_inj (H := H) right k
      refine ⟨move a x, fun u v w he => h (u a) ?_⟩
      simpa [dif, val, move_eq, move_ne hab] using he

end Translation

/-- The empty product is counted also for the zero difference. -/
abbrev Hit (d : ℕ) (a : ℤ) : Prop := d = 1 ∨ (a ≠ 0 ∧ (d : ℤ) ∣ a)

lemma count_dvd {d : ℕ} (f : Fin H → ℤ) (hf : Function.Injective f)
    (hb : ∀ v, (f v).natAbs ≤ 24 * H) :
    ((univ : Finset (Fin H)).filter fun v => f v ≠ 0 ∧ (d : ℤ) ∣ f v).card ≤
       2 * (24 * H / d) := by
  let N := 24 * H / d
  let s := (Icc (-(N : ℤ)) (N : ℤ)).erase 0
  have hcard : s.card = 2 * N := by
    unfold s
    rw [card_erase_of_mem (by simp), Int.card_Icc]
    omega
  change _ ≤ 2 * N
  rw [← hcard]
  apply card_le_card_of_injOn (fun v => f v / (d : ℤ))
  · intro v hv
    obtain ⟨hn,hd⟩ := (mem_filter.mp hv).2
    have ha : (f v / (d:ℤ)).natAbs ≤ N := by
      rw [Int.natAbs_ediv]
      simpa [hd, N] using (Nat.div_le_div_right (hb v) :
        (f v).natAbs / d ≤ 24 * H / d)
    change f v / (d : ℤ) ∈ s
    refine mem_erase.mpr ⟨?_, mem_Icc.mpr (by omega)⟩
    intro he
    exact hn (by rw [← Int.ediv_mul_cancel hd, he, zero_mul])
  · intro v hv w hw he
    apply hf
    rw [← Int.ediv_mul_cancel (mem_filter.mp hv).2.2,
        ← Int.ediv_mul_cancel (mem_filter.mp hw).2.2]
    exact congrArg (fun x => x * (d : ℤ)) he

lemma avg_dvd (hH : 1 ≤ H) {d : ℕ} (hd : 0 < d) (f : Fin H → ℤ)
    (hf : Function.Injective f) (hb : ∀ v, (f v).natAbs ≤ 24 * H) :
    (𝔼 v, if Hit d (f v) then (1:ℝ) else 0) ≤ 48 / d := by
  have : NeZero H := ⟨by omega⟩
  by_cases hd1 : d = 1
  · subst d
    norm_num [Hit, Fintype.expect_const]
  simp only [Hit, hd1, false_or, expect_eq_sum_div_card, sum_boole, card_univ,
             Fintype.card_fin]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast
  refine (Nat.mul_le_mul_right d (count_dvd f hf hb)).trans ?_
  rw [mul_assoc]
  have h := Nat.div_mul_le_self (24*H) d
  omega

lemma avg_hit (hH : 1 ≤ H) {d : ℕ} (hd : 0 < d) (right : Bool) (p : Pair j) :
    (𝔼 u : Vec (Lab H) j, if Hit d (dif right p u) then (1:ℝ) else 0) ≤ 48 / d := by
  have : NeZero H := ⟨by omega⟩
  by_cases hd1 : d = 1
  · subst d
    norm_num [Hit, Fintype.expect_const]
  by_cases he : p.1 = p.2
  · simp [dif, he, Hit, hd1]
    positivity
  obtain ⟨e, hi⟩ := dif_inj (H := H) right p he
  let g (u : Vec (Lab H) j) := if Hit d (dif right p u) then (1:ℝ) else 0
  calc
    _ = 𝔼 v : Fin H, 𝔼 u, g (e v u) := by
      change (𝔼 u, g u) = _
      symm
      refine (expect_congr rfl ?_).trans (Fintype.expect_const _)
      exact fun v _ => Fintype.expect_equiv (e v) _ g (fun _ => rfl)
    _ = 𝔼 u, 𝔼 v, g (e v u) := expect_comm _ _ _
    _ ≤ _ := expect_le univ_nonempty fun u _ =>
      avg_dvd hH hd (fun v => dif right p (e v u)) (hi u)
        (fun v => dif_bound hH right p (e v u))

end GN01BoundedBend.SingAvg
end
end

/-! ## SingularAverage -/
section
/-! An averaged Euler product over the large primes dividing an affine row difference. -/

open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend.SingAvg

variable {H j M : ℕ}

def bump (M : ℕ) (a : ℤ) (r : ℕ) : ℝ :=
  if r ∈ a.natAbs.primeFactors then (M : ℝ) / r else 0

lemma bump_nonneg (M : ℕ) (a : ℤ) (r : ℕ) : 0 ≤ bump M a r := by
  unfold bump
  split <;> positivity

lemma hit_of_subset {s : Finset ℕ} {a : ℤ} (hs : s ⊆ a.natAbs.primeFactors) :
    Hit (∏ r ∈ s, r) a := by
  by_cases ha : a = 0
  · subst a
    simp at hs
    simp [hs, Hit]
  · right
    refine ⟨ha, Int.natCast_dvd.mpr ?_⟩
    exact (prod_dvd_prod_of_subset s a.natAbs.primeFactors (fun r => r) hs).trans
      (Nat.prod_primeFactors_dvd _)

lemma prod_bump_le (M : ℕ) (s : Finset ℕ) (a : ℤ) :
    (∏ r ∈ s, bump M a r) ≤
      (∏ r ∈ s, (M:ℝ) / r) * (if Hit (∏ r ∈ s, r) a then (1:ℝ) else 0) := by
  by_cases hs : s ⊆ a.natAbs.primeFactors
  · rw [ite_eq_left (hit_of_subset hs), mul_one]
    exact le_of_eq (prod_congr rfl fun r hr => ite_eq_left (hs hr))
  obtain ⟨r, hr, he⟩ := not_subset.mp hs
  rw [prod_eq_zero hr (by simp [bump, he])]
  split <;> positivity

lemma mean_bump (hH : 1 ≤ H) (M : ℕ) {s : Finset ℕ} (hs : ∀ r ∈ s, 0 < r)
    (right : Bool) (p : Pair j) :
    (𝔼 u : Vec (Lab H) j, ∏ r ∈ s, bump M (dif right p u) r) ≤
      48 * ∏ r ∈ s, (M:ℝ) / (r:ℝ)^2 := by
  have hd : 0 < ∏ r ∈ s, r := prod_pos hs
  refine (expect_le_expect (s := univ) (fun u _ => prod_bump_le M s (dif right p u))).trans ?_
  rw [← mul_expect]
  refine (mul_le_mul_of_nonneg_left (avg_hit hH hd right p) (by positivity :
      0 ≤ ∏ r ∈ s, (M:ℝ) / r)).trans ?_
  rw [mul_div_assoc', mul_comm _ (48:ℝ), mul_div_assoc, Nat.cast_prod, ← prod_div_distrib]
  simp only [div_div, pow_two, le_refl]

lemma recip_bound {s : Finset ℕ} (hM : 0 < M) (hs : ∀ r ∈ s, M < r) :
    (∑ r ∈ s, (M:ℝ) / (r:ℝ)^2) ≤ 1 := by
  let N := s.sup id + M + 1
  let f (n : ℕ) := -(M:ℝ) / ((n:ℝ)-1)
  have hN : M+1 ≤ N := by unfold N; omega
  have hsub : s ⊆ Ico (M+1) N := by
    intro r hr
    have he : r ≤ s.sup id := le_sup (f := id) hr
    exact mem_Ico.mpr ⟨hs r hr, by unfold N; omega⟩
  calc
    _ ≤ ∑ r ∈ Ico (M+1) N, (M:ℝ) / (r:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ ∑ r ∈ Ico (M+1) N, (f (r+1) - f r) := by
      refine sum_le_sum fun r hr => ?_
      have hr' : 1 < (r : ℝ) := by
        exact_mod_cast (show 1 < r from lt_of_lt_of_le (by omega) (mem_Ico.mp hr).1)
      have h1 : 0 < (r : ℝ) - 1 := by linarith
      have h2 : 0 < (r : ℝ) := by linarith
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      nlinarith
    _ = f N - f (M+1) := sum_Ico_sub _ hN
    _ ≤ 1 := by
      have hN' : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
      have h0 : 0 < (M:ℝ) := by positivity
      have hneg : f N ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have h1 : f (M+1) = -1 := by
        simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        field_simp
      linarith

lemma mean_product (hH : 1 ≤ H) (hM : 0 < M) {s : Finset ℕ} (hs : ∀ r ∈ s, M < r)
    (right : Bool) (p : Pair j) :
    (𝔼 u : Vec (Lab H) j, ∏ r ∈ s, (1 + bump M (dif right p u) r)) ≤ 144 := by
  simp_rw [prod_one_add]
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ t ∈ s.powerset, 48 * ∏ r ∈ t, (M:ℝ) / (r:ℝ)^2 :=
      sum_le_sum fun t ht => mean_bump hH M (fun r hr => hM.trans
        (hs r (mem_powerset.mp ht hr))) right p
    _ = 48 * ∏ r ∈ s, (1 + (M:ℝ) / (r:ℝ)^2) := by rw [← mul_sum, prod_one_add]
    _ ≤ 48 * Real.exp (∑ r ∈ s, (M:ℝ) / (r:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (Real.prod_one_add_le_exp_sum s (fun r => by positivity))
        (by norm_num)
    _ ≤ 48 * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (recip_bound hM hs)) (by norm_num)
    _ ≤ 144 := by linarith [Real.exp_one_lt_three]

end GN01BoundedBend.SingAvg
end
end

/-! ## SingularBound -/
section
/-! From local collisions to a fourth-moment upper bound. No independence of
the affine forms modulo different primes is assumed. -/

open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend.SingAvg

variable {H j M r h : ℕ}

def loc (b : Finset ℤ) (r : ℕ) : ℝ :=
  (1 - (occ b r : ℝ) / (r : ℝ)) / (1 - 1 / (r : ℝ))^b.card

def price (h : ℕ) (a : ℤ) (r : ℕ) : ℝ :=
  if r ∈ a.natAbs.primeFactors then ((1 - 1 / (r:ℝ))⁻¹)^(4*h) else 1

lemma base_le (r : ℕ) : 1 - 1 / (r:ℝ) ≤ 1 := sub_le_self _ (by positivity)

lemma bern (hr : 2 ≤ r) (h : ℕ) :
    1 - (h:ℝ) / r ≤ (1 - 1 / (r:ℝ)) ^ h := by
  have he := tail_base_pos hr
  have hb := one_add_mul_le_pow (a := -(1 / (r:ℝ))) (by linarith) h
  rw [← sub_eq_add_neg] at hb
  exact le_trans (by ring_nf; exact le_rfl) hb

lemma loc_no_coll {b : Finset ℤ} (hr : 2 ≤ r) (he : occ b r = b.card) :
    loc b r ≤ 1 := by
  unfold loc
  rw [he, div_le_one (pow_pos (tail_base_pos hr) _)]
  exact bern hr _

lemma price_one (hr : 2 ≤ r) (h : ℕ) (a : ℤ) : 1 ≤ price h a r := by
  unfold price
  split
  · exact one_le_pow₀ ((one_le_inv₀ (tail_base_pos hr)).mpr (base_le r))
  · exact le_rfl

lemma loc_coll {b : Finset ℤ} {a : ℤ} (hr : 2 ≤ r) (hb : b.card ≤ h)
    (ha : r ∈ a.natAbs.primeFactors) :
    loc b r ^ 4 ≤ price h a r := by
  have hg := tail_base_pos hr
  have hf : loc b r ≤ ((1 - 1 / (r:ℝ))⁻¹)^h := by
    unfold loc
    rw [inv_pow, ← one_div]
    exact div_le_div₀ zero_le_one (sub_le_self _ (by positivity))
      (pow_pos hg _) (pow_le_pow_of_le_one hg.le (base_le _) hb)
  unfold price
  rw [ite_eq_left ha, mul_comm 4 h, pow_mul]
  exact pow_le_pow_left₀ (sing_factor_nonneg b hr) hf 4

lemma row_collision (hp : r.Prime) (right : Bool) (u : Vec (Lab H) j)
    (hc : occ (shifts right u) r ≠ (shifts right u).card) :
    ∃ p : Pair j, r ∈ (dif right p u).natAbs.primeFactors := by
  have hi : ¬ Set.InjOn (fun a : ℤ => a % (r : ℤ)) (shifts right u) := by
    intro he
    exact hc (card_image_iff.mpr he)
  unfold Set.InjOn at hi
  push Not at hi
  obtain ⟨a, ha, b, hb, he, hne⟩ := hi
  have hd : (r:ℤ) ∣ a - b :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he)
  have ha' : a ∈ univ.image (val right u) := rows_image right u ▸
    (show a ∈ shifts right u from ha)
  have hb' : b ∈ univ.image (val right u) := rows_image right u ▸
    (show b ∈ shifts right u from hb)
  obtain ⟨x, _, rfl⟩ := mem_image.mp ha'
  obtain ⟨y, _, rfl⟩ := mem_image.mp hb'
  exact ⟨(x,y), Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hd,
    Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)⟩⟩

lemma loc_le_prices (hp : r.Prime) (right : Bool) (u : Vec (Lab H) j) :
    loc (shifts right u) r ^ 4 ≤
       ∏ p : Pair j, price (3*j+1) (dif right p u) r := by
  have hr := hp.two_le
  let f (p : Pair j) := price (3*j+1) (dif right p u) r
  have hf : ∀ p, 1 ≤ f p := fun p => price_one hr _ _
  by_cases hc : occ (shifts right u) r = (shifts right u).card
  · exact (pow_le_one₀ (sing_factor_nonneg _ hr) (loc_no_coll hr hc)).trans
      (one_le_prod₀ fun p _ => hf p)
  obtain ⟨p,hp'⟩ := row_collision hp right u hc
  refine (loc_coll hr (card_shifts_le right u) hp').trans ?_
  change f p ≤ ∏ i, f i
  rw [← mul_prod_erase univ f (mem_univ p)]
  exact le_mul_of_one_le_right (zero_le_one.trans (hf p)) (one_le_prod₀ fun q _ => hf q)

lemma price_power (hr : 2 ≤ r) (hM : 8*h^3 = M) (hMr : M < r) (a : ℤ) :
    price h a r ^ (h^2) ≤ 1 + bump M a r := by
  unfold price bump
  split
  · rw [← pow_mul, show 4*h*h^2 = 4*h^3 by ring, inv_pow]
    have hg := tail_base_pos hr
    have hb := bern hr (4*h^3)
    have hratio : (M:ℝ) / r ≤ 1 := (div_le_one (by positivity :
        0 < (r:ℝ))).mpr (by exact_mod_cast hMr.le)
    have hc : (M:ℝ) = 8*(h:ℝ)^3 := by exact_mod_cast hM.symm
    push_cast at hb
    have hd : 0 ≤ (M:ℝ) / r := by positivity
    have he : 1 - ((M:ℝ) / r) / 2 ≤ (1 - 1 / (r:ℝ)) ^ (4*h^3) := by
      rw [hc]
      convert hb using 1
      ring
    rw [inv_le_iff_one_le_mul₀ (pow_pos hg _)]
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hratio),
      mul_le_mul_of_nonneg_left he (add_nonneg zero_le_one hd)]
  · simp

lemma max_pow_bound {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    ∏ i, f i ≤ ∑ i, f i ^ Fintype.card ι := by
  obtain ⟨i, hi, hmax⟩ := exists_max_image univ f univ_nonempty
  calc
    _ ≤ ∏ _j : ι, f i := prod_le_prod₀ (fun a _ => hf a) hmax
    _ = f i ^ Fintype.card ι := by rw [prod_const, card_univ]
    _ ≤ _ := single_le_sum (fun a _ => pow_nonneg (hf a) _) hi

lemma large_bound {s : Finset ℕ} (hs : ∀ r ∈ s, r.Prime ∧ M < r)
    (hM : 8*(3*j+1)^3 = M) (right : Bool) (u : Vec (Lab H) j) :
    (∏ r ∈ s, loc (shifts right u) r)^4 ≤
      ∑ p : Pair j, ∏ r ∈ s, (1 + bump M (dif right p u) r) := by
  let f (p : Pair j) (r : ℕ) := price (3*j+1) (dif right p u) r
  have hf : ∀ p, ∀ r ∈ s, 0 ≤ f p r := fun p r hr =>
    zero_le_one.trans (price_one (hs r hr).1.two_le _ _)
  calc
    _ = ∏ r ∈ s, loc (shifts right u) r^4 := (prod_pow _ _ _).symm
    _ ≤ ∏ r ∈ s, ∏ p : Pair j, f p r := prod_le_prod₀
      (fun _ _ => by positivity) (fun r hr => loc_le_prices (hs r hr).1 right u)
    _ = ∏ p : Pair j, ∏ r ∈ s, f p r := prod_comm
    _ ≤ ∑ p : Pair j, (∏ r ∈ s, f p r)^Fintype.card (Pair j) :=
      max_pow_bound _ (fun p => prod_nonneg (hf p))
    _ ≤ _ := by
      refine sum_le_sum fun p _ => ?_
      rw [card_pairs, ← prod_pow]
      exact prod_le_prod₀ (fun r hr => pow_nonneg (hf p r hr) _)
        (fun r hr => price_power (hs r hr).1.two_le hM (hs r hr).2 _)

end GN01BoundedBend.SingAvg
end
end

/-! ## Singular -/
section
/-! Uniform fourth moments of singular series in the affine label box. -/

open Finset Filter
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend
namespace SingAvg

def large (z M : ℕ) := (primes z).filter fun r => M < r

lemma large_mem {z M r : ℕ} (hr : r ∈ large z M) : r.Prime ∧ M < r :=
  ⟨(mem_filter.mp (mem_filter.mp hr).1).2, (mem_filter.mp hr).2⟩

lemma split_sing (z M : ℕ) (b : Finset ℤ) :
    sing b z = sing b (min z M) * ∏ r ∈ large z M, loc b r := by
  have hs : primes (min z M) = (primes z).filter (fun r => ¬ M < r) := by
    ext r
    simp [primes, le_min_iff, and_assoc, and_left_comm, and_comm]
  change (∏ r ∈ primes z, loc b r) =
    (∏ r ∈ primes (min z M), loc b r) * ∏ r ∈ large z M, loc b r
  rw [hs, mul_comm, large, prod_filter_mul_prod_filter_not]

lemma tiny_bound (z M : ℕ) (hM : 1 ≤ M) (b : Finset ℤ) :
    sing b (min z M) ≤ (M:ℝ)^b.card := by
  by_cases hz : z = 0
  · have hp : primes 0 = ∅ := by decide
    simpa [hz, sing, hp] using
      (one_le_pow₀ (by exact_mod_cast hM : (1:ℝ) ≤ M) (n := b.card))
  · exact (sing_le b (by omega : 1 ≤ min z M)).trans
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast min_le_right z M) _)

lemma numerical {j : ℕ} (hj : 1 ≤ j) :
    ((8 * (3*j+1)^3 : ℕ) : ℝ) ^ (4 * (3*j+1)) *
      ((((3*j+1)^2 : ℕ) : ℝ) * 144) ≤ ((64:ℝ) * (j+1)) ^ (64*j) := by
  norm_cast
  let h := 3*j+1
  let b := 64*(j+1)
  change (8*h^3)^(4*h) * (h^2 * 144) ≤ b^(64*j)
  have hu : 2*h ≤ b := by unfold h b; omega
  have hv : 12*h ≤ b := by unfold h b; omega
  have hw : 3*(4*h)+2 ≤ 64*j := by unfold h; omega
  rw [show 8*h^3 = (2*h)^3 by ring, show h^2 * 144 = (12*h)^2 by ring]
  calc
    _ ≤ (b^3)^(4*h) * b^2 := by gcongr
    _ = b^(3*(4*h)+2) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by unfold b; omega) hw

end SingAvg
open SingAvg

/-- A uniform bound for the whole label box, including degenerate tuples.
Only collisions of *unequal* integer shifts are charged. -/
theorem sing_avg_all {H j : ℕ} (hH : 1 ≤ H) (hj : 1 ≤ j) (z : ℕ) (right : Bool) :
    (𝔼 u : Fin j → Lab H, (sing (shifts right u) z)^4) ≤
      ((64:ℝ)*(j+1))^(64*j) := by
  let M := 8*(3*j+1)^3
  let s := large z M
  have hM : 1 ≤ M := by change 0 < M; unfold M; positivity
  have hs : ∀ r ∈ s, r.Prime ∧ M < r := fun _ hr => large_mem hr
  let g (u : Vec (Lab H) j) (p : Pair j) := ∏ r ∈ s, (1 + bump M (dif right p u) r)
  calc
    _ ≤ 𝔼 u : Vec (Lab H) j, (M:ℝ)^(4*(3*j+1)) * ∑ p, g u p := by
      refine expect_le_expect fun u _ => ?_
      rw [split_sing z M, mul_pow]
      have ht := (tiny_bound z M hM (shifts right u)).trans
        (pow_le_pow_right₀ (by exact_mod_cast hM) (card_shifts_le right u))
      have ht' := pow_le_pow_left₀ (sing_nonneg _ _) ht 4
      rw [← pow_mul, mul_comm (3*j+1) 4] at ht'
      exact mul_le_mul ht' (large_bound hs rfl right u) (by positivity) (by positivity)
    _ = (M:ℝ)^(4*(3*j+1)) * ∑ p, 𝔼 u, g u p := by rw [← mul_expect, expect_sum_comm]
    _ ≤ (M:ℝ)^(4*(3*j+1)) * ∑ _p : Pair j, (144:ℝ) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => ?_) (by positivity)
      exact mean_product hH hM (fun r hr => (hs r hr).2) right p
    _ ≤ _ := by
      rw [sum_const, card_univ, card_pairs, nsmul_eq_mul]
      exact numerical hj

theorem sing_avg : ∃ C : ℕ, 1 ≤ C ∧ ∀ j : ℕ, 1 ≤ j → ∀ᶠ H : ℕ in atTop,
    ∀ (z : ℕ) (right : Bool),
      (𝔼 u : Fin j → Lab H, if Sep u then (sing (shifts right u) z)^4 else (0:ℝ)) ≤
      ((C:ℝ)*(j+1))^(C*j) := by
  refine ⟨64, by decide, fun j hj => ?_⟩
  filter_upwards [eventually_ge_atTop 1] with H hH z right
  refine le_trans ?_ (by simpa using sing_avg_all hH hj z right)
  exact expect_le_expect fun u _ => by split <;> first | exact le_rfl | positivity

end GN01BoundedBend
end
end

/-! ## PrimeMoment -/
section
/-! Uniform square and fourth moment bounds for the separated prime kernels. -/
open Finset Filter
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend

namespace PrimeMoment

def k₀ : ℕ := 3 * 64^3

def budget (c : ℕ) : ℕ := k₀ + 4*c + 128

def factor (c j : ℕ) : ℝ :=
  (k₀ : ℝ)^j * ((c : ℝ) * ((3*j+1 : ℕ) : ℝ))^(3*j+1)

lemma budget_pos (c : ℕ) : 1 ≤ budget c := by unfold budget; omega

lemma factor_nonneg (c j : ℕ) : 0 ≤ factor c j := by unfold factor; positivity

lemma factor_bound (c : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    factor c j ^ 4 * (32 * growth 64 j) ≤ growth (budget c) j := by
  unfold factor growth
  norm_cast
  let B := budget c * (j+1)
  have hB : budget c ≤ B := Nat.le_mul_of_pos_right _ (by omega)
  have hc : 128 ≤ budget c := by unfold budget; omega
  have hk : k₀ ≤ B := by unfold budget at hB; omega
  have h₁ : 32 ≤ B^j :=
    (show 32 ≤ B by omega).trans (Nat.le_self_pow (by omega) _)
  have h₂ : c * (3*j+1) ≤ B := by
    calc
      _ ≤ c * (4 * (j+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 4*c*(j+1) := by ring
      _ ≤ B := Nat.mul_le_mul_right _ (by unfold budget; omega)
  have h₃ : 64*(j+1) ≤ B := Nat.mul_le_mul_right _ (by omega)
  have h₄ : (j+(3*j+1))*4 + (j+64*j) ≤ budget c * j := by
    have := Nat.mul_le_mul_right j hc
    omega
  calc
    _ ≤ (B^j * B^(3*j+1))^4 * (B^j * B^(64*j)) := by gcongr
    _ = B^((j+(3*j+1))*4 + (j+64*j)) := by rw [← pow_add, ← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega : 0 < B) h₄

lemma scale (n j : ℕ) :
    sizeK n ^ j = (k₀ : ℝ)^j * (n : ℝ)^((3*j+1)-1) := by
  rw [Nat.add_sub_cancel, pow_mul, ← mul_pow]
  unfold sizeK width k₀
  push_cast
  ring

lemma fourth_shift {v : ℝ} (hv : 0 ≤ v) : (v+1)^4 ≤ 16*(v^4+1) := by
  rcases le_total v 1 with h | h
  · calc
      _ ≤ (2:ℝ)^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by linarith [show 0 ≤ v^4 by positivity]
  · calc
      _ ≤ (2*v)^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by rw [mul_pow]; linarith

lemma fourth_to_sq {U : Type} [Fintype U] [Nonempty U] (f : U → ℝ)
    {G : ℝ} (hG : 1 ≤ G) (h₄ : (𝔼 x, (f x)^4) ≤ G) : sq f ≤ G := by
  have hu : (𝔼 x, 2 * (f x)^2) ≤ 𝔼 x, ((f x)^4 + 1) := by
    refine expect_le_expect ?_
    intro x _
    nlinarith [sq_nonneg ((f x)^2 - 1)]
  rw [← mul_expect, expect_add_distrib, Fintype.expect_const] at hu
  unfold sq
  linarith

lemma mean_bound {U : Type} [Fintype U] [Nonempty U] {f v : U → ℝ}
    {c G : ℝ} (hG : 1 ≤ G) (h₄ : (𝔼 x, (v x)^4) ≤ G)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ c * (v x + 1)) (hv : ∀ x, 0 ≤ v x) :
    (𝔼 x, (f x)^4) ≤ c^4 * (32 * G) := by
  calc
    _ ≤ 𝔼 x, c^4 * (16 * ((v x)^4 + 1)) := by
      refine expect_le_expect ?_
      intro x _
      refine (pow_le_pow_left₀ (h x).1 (h x).2 4).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (fourth_shift (hv x)) (by positivity)
    _ ≤ _ := by
      rw [← mul_expect, ← mul_expect, expect_add_distrib, Fintype.expect_const]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma kernel_le {n c d j : ℕ} {A : Finset ℕ} (hA : Pool n d A)
    (hb : ∀ b : Finset ℤ, b.card = 3*j+1 → (∀ a ∈ b, |a| ≤ (width n : ℤ)+6) →
      freq A b * (n : ℝ)^((3*j+1)-1) ≤ ((c : ℝ)*((3*j+1:ℕ):ℝ))^(3*j+1) *
        (sing b (2^(n/(3*j+1))) + 1))
    (right : Bool) (u : Vec (Universe n) j) :
    let f := sepK (sepMask n) (weights n right A) (fun _ => True) j u
    0 ≤ f ∧ f ≤ factor c j * (sing (shifts right u) (2^(n/(3*j+1))) + 1) := by
  dsimp only [sepK, sepMask]
  by_cases hu : Sep u
  · rw [show ind (Sep u) = 1 by simp [ind, hu], one_mul, fullK_freq hA right u hu.1]
    have hf : 0 ≤ freq A (shifts right u) := expect_nonneg fun _ _ => ind_nonneg _
    rw [scale]
    refine ⟨by positivity, ?_⟩
    have h := hb _ (sep_card_shifts right hu) (regular_shifts_abs right u hu.1)
    calc
      _ = (k₀ : ℝ)^j * (freq A (shifts right u) * (n:ℝ)^((3*j+1)-1)) := by ring
      _ ≤ _ := by
        rw [factor, mul_assoc ((k₀ : ℝ)^j) _ (sing _ _ + 1)]
        exact mul_le_mul_of_nonneg_left h (by positivity)
  · rw [show ind (Sep u) = 0 by simp [ind, hu], zero_mul]
    exact ⟨le_rfl, mul_nonneg (factor_nonneg _ _) (add_nonneg (sing_nonneg _ _) zero_le_one)⟩

end PrimeMoment

open PrimeMoment in
theorem prime_moment (d : ℕ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ j : ℕ, 1 ≤ j →
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ, Pool n d A → ∀ right : Bool,
      let f := sepK (sepMask n) (weights n right A) (fun _ => True) j
      sq f ≤ growth C j ∧ (𝔼 x, (f x)^4) ≤ growth C j := by
  obtain ⟨c, _, hb⟩ := freq_bound d
  refine ⟨budget c, budget_pos c, ?_⟩
  intro j hj
  filter_upwards [eventually_ge_atTop 1, hb (3*j+1) (by omega)] with n hn hfreq
  intro A hA right
  have hw := width_pos hn
  have : Nonempty (Universe n) := ⟨⟨0, hw⟩, ⟨0, hw⟩, 0⟩
  have hs := sing_avg_all hw hj (2^(n/(3*j+1))) right
  have h₄ := (mean_bound (growth_one (by decide : 1 ≤ 64) j) (by simpa [growth] using hs)
    (kernel_le hA (hfreq A hA) right) (fun _ => sing_nonneg _ _)).trans (factor_bound c hj)
  exact ⟨fourth_to_sq _ (growth_one (budget_pos c) _) h₄, h₄⟩

end GN01BoundedBend
end
end

/-! ## TailDisc -/
section
/-! Counting large primes that identify two distinct shifts, by integer powers. -/

open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend

def tailDisc (b : Finset ℤ) : ℕ :=
  ∏ w ∈ b ×ˢ b, max 1 (w.1 - w.2).natAbs

lemma tailDisc_pos (b : Finset ℤ) : 0 < tailDisc b := by
  exact prod_pos fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma tailDisc_le {H : ℕ} {b : Finset ℤ} (ha : ∀ a ∈ b, |a| ≤ (H:ℤ)+6) :
    tailDisc b ≤ (2*H+12)^(b.card*b.card) := by
  unfold tailDisc
  rw [← card_product]
  apply Finset.prod_le_pow_card
  intro w hw
  obtain ⟨h₁,h₂⟩ := mem_product.mp hw
  have hu := abs_le.mp (ha _ h₁)
  have hv := abs_le.mp (ha _ h₂)
  omega

lemma tailDisc_dvd {b : Finset ℤ} {r : ℕ} (hc : occ b r ≠ b.card) : r ∣ tailDisc b := by
  by_contra h
  apply hc
  apply card_image_iff.mpr
  intro a ha d hd had
  by_contra he
  have hp : 1 ≤ (a - d).natAbs := by omega
  have hm : (r : ℤ) ∣ a - d := Int.modEq_iff_dvd.mp
    (show d ≡ a [ZMOD (r : ℤ)] from Eq.symm had)
  apply h
  have hf := Finset.dvd_prod_of_mem (fun w : ℤ × ℤ => max 1 (w.1 - w.2).natAbs)
    (show (a,d) ∈ b ×ˢ b from mem_product.mpr ⟨ha, hd⟩)
  exact dvd_trans
    (show r ∣ max 1 (a - d).natAbs by rw [max_eq_right hp]; exact Int.natCast_dvd.mp hm) hf

lemma tail_sdiff_prime {r z y : ℕ} (hr : r ∈ primes z \ primes y) :
    Nat.Prime r ∧ y < r := by
  obtain ⟨hrz,hry⟩ := mem_sdiff.mp hr
  have hp := (mem_filter.mp hrz).2
  exact ⟨hp, lt_of_not_ge fun h => hry (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le h), hp⟩)⟩

lemma tail_large_prime_prod {b : Finset ℤ} {y z : ℕ} :
    y ^ ((primes z \ primes y).filter fun r => occ b r ≠ b.card).card ≤ tailDisc b := by
  let T := (primes z \ primes y).filter fun r => occ b r ≠ b.card
  have hd : (∏ r ∈ T, r) ∣ tailDisc b := by
    exact Finset.prod_primes_dvd _
      (fun _ hr => (tail_sdiff_prime (mem_filter.mp hr).1).1.prime)
      (fun _ hr => tailDisc_dvd (mem_filter.mp hr).2)
  exact (Finset.pow_card_le_prod T (fun r => r) y
    (fun _ hr => (tail_sdiff_prime (mem_filter.mp hr).1).2.le)).trans
      (Nat.le_of_dvd (tailDisc_pos b) hd)

lemma tail_width_bound {H y : ℕ} (hH : 6 ≤ H) (hy : y = Nat.log 4 H / 2) (hy1 : 1 ≤ y) :
    2*H+12 ≤ 4^(5*y) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 4) H
  calc
    _ ≤ 4*H := by omega
    _ ≤ 4 * 4 ^ (Nat.log 4 H).succ := Nat.mul_le_mul_left _ h.le
    _ = 4 ^ ((Nat.log 4 H).succ + 1) := by rw [mul_comm]; exact (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

lemma tail_card_bound {H y z h : ℕ} {b : Finset ℤ} (hH : 6 ≤ H)
    (hy : y = Nat.log 4 H / 2) (hy0 : 4^(10*(h+1)^3) ≤ y)
    (hb : b.card ≤ h) (ha : ∀ a ∈ b, |a| ≤ (H:ℤ)+6) :
    2*b.card*((primes z \ primes y).filter fun r => occ b r ≠ b.card).card ≤ y := by
  let N := ((primes z \ primes y).filter fun r => occ b r ≠ b.card).card
  have hy1 : 1 ≤ y := (Nat.one_le_pow _ _ (by decide : 0 < 4)).trans hy0
  have hs : 4 ^ ((10*(h+1)^3)*N) ≤ 4 ^ ((5*y)*((h+1)^2)) := by
    calc
      _ = (4^(10*(h+1)^3))^N := pow_mul _ _ _
      _ ≤ y^N := Nat.pow_le_pow_left hy0 N
      _ ≤ tailDisc b := tail_large_prime_prod
      _ ≤ (2*H+12)^(b.card*b.card) := tailDisc_le ha
      _ ≤ (4^(5*y))^(b.card*b.card) :=
        Nat.pow_le_pow_left (tail_width_bound hH hy hy1) _
      _ ≤ (4^(5*y))^((h+1)^2) :=
        Nat.pow_le_pow_right (by positivity) (by rw [pow_two]; gcongr <;> omega)
      _ = _ := (pow_mul _ _ _).symm
  have he := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 4)).mp hs
  have hc : 2*(h+1)*N ≤ y := by
    apply Nat.le_of_mul_le_mul_right (c := 5*(h+1)^2) _ (by positivity)
    convert he using 1 <;> ring
  exact (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 2 (show b.card ≤ h+1 by omega))).trans hc

end GN01BoundedBend
end
end

/-! ## Tail -/
section
/-! Uniform control of singular factors above a short prime cutoff. -/

open Finset Filter
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend

lemma tail_bernoulli {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    1 - (m:ℝ)/(r:ℝ) ≤ (1 - 1/(r:ℝ))^m := by
  have h : -2 ≤ - (1 / (r:ℝ)) := by linarith [tail_base_pos hr]
  convert one_add_mul_le_pow h m using 1; ring

lemma tail_good {r : ℕ} {b : Finset ℤ} (hr : 2 ≤ r) (he : occ b r = b.card) :
    (1 - (occ b r : ℝ) / (r : ℝ)) / (1 - 1 / (r : ℝ))^b.card ≤ 1 := by
  rw [he]
  exact (div_le_one (pow_pos (tail_base_pos hr) _)).mpr (tail_bernoulli hr _)

lemma tail_bad {r k : ℕ} (b : Finset ℤ) (hk : 2 ≤ k) (hr : k ≤ r) :
    (1 - (occ b r : ℝ) / (r : ℝ)) / (1 - 1 / (r : ℝ))^b.card ≤
      ((1 - 1 / (k:ℝ))^b.card)⁻¹ := by
  have hr' := hk.trans hr
  have hkp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkr : (1 - 1/(k:ℝ)) ≤ (1 - 1/(r:ℝ)) :=
    sub_le_sub_left (one_div_le_one_div_of_le hkp (by exact_mod_cast hr)) _
  calc
    _ ≤ 1 / (1 - 1 / (r:ℝ))^b.card :=
      div_le_div_of_nonneg_right (sub_le_self _ (by positivity))
        (pow_nonneg (tail_base_pos hr').le _)
    _ ≤ 1 / (1 - 1 / (k:ℝ))^b.card :=
      one_div_le_one_div_of_le (pow_pos (tail_base_pos hk) _)
        (pow_le_pow_left₀ (tail_base_pos hk).le hkr _)
    _ = _ := one_div _

lemma tail_bernoulli_inv {k m : ℕ} (hk : 2 ≤ k) (hm : 2*m ≤ k) :
    ((1-1/(k:ℝ))^m)⁻¹ ≤ 2 := by
  have hkp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hh : (m:ℝ) / k ≤ 1/2 := by
    apply (div_le_iff₀ hkp).mpr
    linarith [show 2*(m:ℝ) ≤ k by exact_mod_cast hm]
  apply (inv_le_iff_one_le_mul₀ (pow_pos (tail_base_pos hk) _)).mpr
  linarith [tail_bernoulli hk m]

lemma tail_prod_bound {b : Finset ℤ} {y z : ℕ} (hy : 1 ≤ y)
    (hc : 2*b.card*((primes z \ primes y).filter fun r => occ b r ≠ b.card).card ≤ y) :
    (∏ r ∈ primes z \ primes y,
      ((1 - (occ b r : ℝ) / (r : ℝ)) / (1 - 1 / (r : ℝ))^b.card)) ≤ 2 := by
  have hyy : 2 ≤ y+1 := by omega
  let M := ((1 - 1 / ((y+1:ℕ):ℝ))^b.card)⁻¹
  calc
    _ ≤ ∏ r ∈ primes z \ primes y, if occ b r ≠ b.card then M else 1 := by
      apply Finset.prod_le_prod₀
      · exact fun _ hr => sing_factor_nonneg b (tail_sdiff_prime hr).1.two_le
      · intro r hr
        split
        · exact tail_bad b hyy (tail_sdiff_prime hr).2
        · rename_i he
          exact tail_good (tail_sdiff_prime hr).1.two_le (not_not.mp he)
    _ ≤ 2 := by
      rw [← prod_filter, prod_const]
      unfold M
      rw [inv_pow, ← pow_mul]
      exact tail_bernoulli_inv hyy (by rw [← mul_assoc]; exact Nat.le_succ_of_le hc)

lemma sing_tail_explicit {h H y z : ℕ} (hH : 6 ≤ H) (hy : y = Nat.log 4 H / 2)
    (hy0 : 4^(10*(h+1)^3) ≤ y) (b : Finset ℤ) (hb : b.card ≤ h)
    (ha : ∀ a ∈ b, |a| ≤ (H:ℤ)+6) (hz : y ≤ z) :
    sing b z ≤ 2 * sing b y := by
  have hy1 : 1 ≤ y := (Nat.one_le_pow _ _ (by decide : 0 < 4)).trans hy0
  have hsub : primes y ⊆ primes z := by
    intro r hr
    obtain ⟨hr1,hr2⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr1).trans_le (Nat.succ_le_succ hz)),hr2⟩
  have hpr := tail_prod_bound hy1 (tail_card_bound (z := z) hH hy hy0 hb ha)
  unfold sing
  rw [← prod_sdiff hsub]
  exact mul_le_mul_of_nonneg_right hpr (sing_nonneg b y)

theorem sing_tail (h : ℕ) :
    ∀ᶠ H : ℕ in Filter.atTop, ∀ (b : Finset ℤ), b.card ≤ h →
      (∀ a ∈ b, |a| ≤ (H:ℤ)+6) → ∀ z : ℕ, Nat.log 4 H / 2 ≤ z →
      sing b z ≤ 2 * sing b (Nat.log 4 H / 2) := by
  filter_upwards [eventually_ge_atTop 6,
    eventually_ge_atTop (4^(2*4^(10*(h+1)^3)))] with H hH hl
  have hy : 4^(10*(h+1)^3) ≤ Nat.log 4 H / 2 := by
    have he := Nat.le_log_of_pow_le (by decide : 1 < 4) hl
    omega
  exact fun b hb ha _ hz => sing_tail_explicit hH rfl hy b hb ha hz

lemma sing_le_soft {h z m : ℕ} {b : Finset ℤ} (hb : b.card ≤ h) (hz : z ≤ m) :
    sing b z ≤ ((m:ℝ)+1)^h := by
  have hm : 1 ≤ (m:ℝ)+1 := by simp
  rcases Nat.eq_zero_or_pos z with rfl | hpos
  · have he : primes 0 = ∅ := by decide
    simpa [sing, he] using one_le_pow₀ hm (n := h)
  · have hle : (z:ℝ) ≤ (m:ℝ)+1 :=
      (Nat.cast_le.mpr hz).trans (le_add_of_nonneg_right zero_le_one)
    exact (sing_le b hpos).trans
      ((pow_le_pow_left₀ (Nat.cast_nonneg z) hle _).trans (pow_le_pow_right₀ hm hb))

theorem sing_point (h : ℕ) :
    ∀ᶠ H : ℕ in Filter.atTop, ∀ (b : Finset ℤ), b.card ≤ h →
      (∀ a ∈ b, |a| ≤ (H:ℤ)+6) → ∀ z : ℕ,
      sing b z ≤ 2 * ((Nat.log 4 H : ℝ)+1)^h := by
  filter_upwards [sing_tail h] with H htail
  intro b hb ha z
  have hy : Nat.log 4 H / 2 ≤ Nat.log 4 H := Nat.div_le_self _ _
  rcases le_total (Nat.log 4 H / 2) z with hz | hz
  · exact (htail b hb ha z hz).trans
      (mul_le_mul_of_nonneg_left (sing_le_soft hb hy) (by norm_num))
  · exact (sing_le_soft hb (hz.trans hy)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))


end GN01BoundedBend
end
end
