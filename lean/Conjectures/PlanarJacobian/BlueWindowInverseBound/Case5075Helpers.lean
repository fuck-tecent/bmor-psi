import Conjectures.PlanarJacobian.BlueWindowInverseBound.LowerSlope

noncomputable section
namespace BlueWindowClass.C50

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra BlueWindowClass.Chain

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

section Helpers

omit [CharZero k] [IsAlgClosed k] in
theorem L1_nat (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : L1 k) = single (0 : ℤ) (OfNat.ofNat n : k) := by
  rw [← Nat.cast_ofNat (R := L1 k), ← Nat.cast_ofNat (R := k), L1_single_zero_nat]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_single_neg (m : ℤ) (a : k) : -(single m a : L1 k) = single m (-a) :=
  (single_neg m a).symm

omit [CharZero k] [IsAlgClosed k] in
theorem L1_single_pow (m : ℤ) (a : k) :
    ∀ n : ℕ, (single m a : L1 k) ^ n = single ((n : ℤ) * m) (a ^ n)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, L1_single_pow m a n, L1_single_mul_single, pow_succ]
    congr 1; push_cast; ring

omit [CharZero k] [IsAlgClosed k] in
theorem L1_coeff_single_mul (m : ℤ) (a : k) (f : L1 k) (n : ℤ) :
    (single m a * f).coeff n = a * f.coeff (n - m) := by
  rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp), Finsupp.sum_eq_single (n - m)]
  · rw [ite_eq_left (by ring)]
  · intro j _ hne; rw [ite_eq_right (by omega)]
  · intro _; simp

omit [CharZero k] [IsAlgClosed k] in
theorem L1_coeff_mul_single (f : L1 k) (m : ℤ) (a : k) (n : ℤ) :
    (f * single m a).coeff n = f.coeff (n - m) * a := by
  rw [mul_comm, L1_coeff_single_mul, mul_comm]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_coeff_add (f g : L1 k) (n : ℤ) : (f + g).coeff n = f.coeff n + g.coeff n := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_coeff_sub (f g : L1 k) (n : ℤ) : (f - g).coeff n = f.coeff n - g.coeff n := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_coeff_neg (f : L1 k) (n : ℤ) : (-f).coeff n = -(f.coeff n) := by
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_coeff_smul (r : k) (f : L1 k) (n : ℤ) : (r • f).coeff n = r * f.coeff n := by
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_coeff_single (m : ℤ) (a : k) (n : ℤ) :
    (single m a : L1 k).coeff n = if m = n then a else 0 := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_coeff_zero (n : ℤ) : (0 : L1 k).coeff n = 0 := by
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_ext {f g : L1 k} (h : ∀ n : ℤ, f.coeff n = g.coeff n) : f = g := by
  apply AddMonoidAlgebra.ext; ext n; exact h n

omit [CharZero k] [IsAlgClosed k] in
theorem L1_single_ne {m : ℤ} {a : k} (ha : a ≠ 0) : (single m a : L1 k) ≠ 0 := by
  intro h0; have := congrArg (fun x : L1 k => x.coeff m) h0
  rw [L1_coeff_single, ite_eq_left rfl, L1_coeff_zero] at this; exact ha this

omit [CharZero k] [IsAlgClosed k] in
theorem L1_embedY_C (c : k) : embedY (C c) = single (0 : ℤ) c := by
  rw [← monomial_zero_left, embedY_monomial]; rfl

omit [CharZero k] [IsAlgClosed k] in
theorem L1_embedY_X : embedY (X : k[X]) = single (1 : ℤ) (1 : k) := by
  rw [← monomial_one_one_eq_X, embedY_monomial]; rfl

omit [CharZero k] [IsAlgClosed k] in
theorem L1_embedY_inj : Function.Injective (embedY (k := k)) := by
  intro p q h; ext n
  have hc := congrArg (fun x : L1 k => x.coeff (n : ℤ)) h
  rw [embedY_coeff, embedY_coeff] at hc; simpa using hc

omit [CharZero k] [IsAlgClosed k] in
theorem L1_supp_le_add {f g : L1 k} {d : ℤ}
    (hf : ∀ n, d < n → f.coeff n = 0) (hg : ∀ n, d < n → g.coeff n = 0) :
    ∀ n, d < n → (f + g).coeff n = 0 := fun n hn => by rw [L1_coeff_add, hf n hn, hg n hn, add_zero]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_supp_le_sub {f g : L1 k} {d : ℤ}
    (hf : ∀ n, d < n → f.coeff n = 0) (hg : ∀ n, d < n → g.coeff n = 0) :
    ∀ n, d < n → (f - g).coeff n = 0 := fun n hn => by rw [L1_coeff_sub, hf n hn, hg n hn, sub_zero]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_supp_le_dY {f : L1 k} {d : ℤ} (hf : ∀ n, d < n → f.coeff n = 0) :
    ∀ n, d - 1 < n → (dY f).coeff n = 0 := fun n hn => by rw [dY_coeff, hf (n + 1) (by omega), mul_zero]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_supp_le_mul {f g : L1 k} {df dg : ℤ}
    (hf : ∀ n, df < n → f.coeff n = 0) (hg : ∀ n, dg < n → g.coeff n = 0) :
    ∀ n, df + dg < n → (f * g).coeff n = 0 := by
  intro n hn; rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_zero]
  intro i hi; rw [Finsupp.sum, Finset.sum_eq_zero]; intro j hj
  have h1 : i ≤ df := by by_contra h; exact Finsupp.mem_support_iff.mp hi (hf i (by omega))
  have h2 : j ≤ dg := by by_contra h; exact Finsupp.mem_support_iff.mp hj (hg j (by omega))
  rw [ite_eq_right (by omega)]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_top_coeff_mul {f g : L1 k} {df dg : ℤ}
    (hf : ∀ n, df < n → f.coeff n = 0) (hg : ∀ n, dg < n → g.coeff n = 0) :
    (f * g).coeff (df + dg) = f.coeff df * g.coeff dg := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_eq_single df]
  · rw [Finsupp.sum_eq_single dg]
    · simp
    · intro j _ hne; rw [ite_eq_right (by omega)]
    · intro _; simp
  · intro i hi hne; rw [Finsupp.sum, Finset.sum_eq_zero]; intro j hj
    have h1 : i ≤ df := by by_contra h; exact hi (hf i (by omega))
    have h2 : j ≤ dg := by by_contra h; exact Finsupp.mem_support_iff.mp hj (hg j (by omega))
    rw [ite_eq_right (by omega)]
  · intro _; simp

omit [CharZero k] [IsAlgClosed k] in
theorem L1_supp_ge_add {f g : L1 k} {o : ℤ}
    (hf : ∀ n, n < o → f.coeff n = 0) (hg : ∀ n, n < o → g.coeff n = 0) :
    ∀ n, n < o → (f + g).coeff n = 0 := fun n hn => by rw [L1_coeff_add, hf n hn, hg n hn, add_zero]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_supp_ge_sub {f g : L1 k} {o : ℤ}
    (hf : ∀ n, n < o → f.coeff n = 0) (hg : ∀ n, n < o → g.coeff n = 0) :
    ∀ n, n < o → (f - g).coeff n = 0 := fun n hn => by rw [L1_coeff_sub, hf n hn, hg n hn, sub_zero]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_supp_ge_smul {f : L1 k} {o : ℤ} (r : k) (hf : ∀ n, n < o → f.coeff n = 0) :
    ∀ n, n < o → (r • f).coeff n = 0 := fun n hn => by rw [L1_coeff_smul, hf n hn, mul_zero]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_supp_ge_mul {f g : L1 k} {of og : ℤ}
    (hf : ∀ n, n < of → f.coeff n = 0) (hg : ∀ n, n < og → g.coeff n = 0) :
    ∀ n, n < of + og → (f * g).coeff n = 0 := by
  intro n hn; rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_zero]
  intro i hi; rw [Finsupp.sum, Finset.sum_eq_zero]; intro j hj
  have h1 : of ≤ i := by by_contra h; exact Finsupp.mem_support_iff.mp hi (hf i (by omega))
  have h2 : og ≤ j := by by_contra h; exact Finsupp.mem_support_iff.mp hj (hg j (by omega))
  rw [ite_eq_right (by omega)]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_bot_coeff_mul {f g : L1 k} {of og : ℤ}
    (hf : ∀ n, n < of → f.coeff n = 0) (hg : ∀ n, n < og → g.coeff n = 0) :
    (f * g).coeff (of + og) = f.coeff of * g.coeff og := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_eq_single of]
  · rw [Finsupp.sum_eq_single og]
    · simp
    · intro j _ hne; rw [ite_eq_right (by omega)]
    · intro _; simp
  · intro i hi hne; rw [Finsupp.sum, Finset.sum_eq_zero]; intro j hj
    have h1 : of ≤ i := by by_contra h; exact hi (hf i (by omega))
    have h2 : og ≤ j := by by_contra h; exact Finsupp.mem_support_iff.mp hj (hg j (by omega))
    rw [ite_eq_right (by omega)]
  · intro _; simp

omit [CharZero k] [IsAlgClosed k] in
theorem L1_min_max_supp {f : L1 k} (hf : f ≠ 0) :
    ∃ o d : ℤ, o ≤ d ∧ f.coeff o ≠ 0 ∧ f.coeff d ≠ 0 ∧
      (∀ n, n < o → f.coeff n = 0) ∧ (∀ n, d < n → f.coeff n = 0) := by
  have hne : f.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun hc => hf (AddMonoidAlgebra.ext hc)
  refine ⟨f.coeff.support.min' hne, f.coeff.support.max' hne,
    Finset.min'_le _ _ (Finset.max'_mem _ hne),
    Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne),
    Finsupp.mem_support_iff.mp (Finset.max'_mem _ hne), ?_, ?_⟩
  · intro n hn; by_contra hnz; have := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hnz); omega
  · intro n hn; by_contra hnz; have := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hnz); omega

omit [CharZero k] [IsAlgClosed k] in
theorem L1_mul_ne_zero {f g : L1 k} (hf : f ≠ 0) (hg : g ≠ 0) : f * g ≠ 0 := by
  obtain ⟨of, _, _, hfo, _, hflo, _⟩ := L1_min_max_supp hf
  obtain ⟨og, _, _, hgo, _, hglo, _⟩ := L1_min_max_supp hg
  intro h0; have hc := congrArg (fun x : L1 k => x.coeff (of + og)) h0
  rw [L1_bot_coeff_mul hflo hglo, L1_coeff_zero] at hc; exact mul_ne_zero hfo hgo hc

omit [CharZero k] [IsAlgClosed k] in
theorem L1_mul_left_cancel {f g h : L1 k} (hf : f ≠ 0) (heq : f * g = f * h) : g = h := by
  by_contra hne; apply L1_mul_ne_zero hf (sub_ne_zero.mpr hne); rw [mul_sub, sub_eq_zero]; exact heq

def IsEvenL1 (f : L1 k) : Prop := ∀ n : ℤ, ¬ (2 : ℤ) ∣ n → f.coeff n = 0
def IsOddL1 (f : L1 k) : Prop := ∀ n : ℤ, (2 : ℤ) ∣ n → f.coeff n = 0

omit [CharZero k] [IsAlgClosed k] in
theorem isEven_doubleY (f : L1 k) : IsEvenL1 (doubleY f) := fun n hn => by
  rw [doubleY_coeff, ite_eq_right hn]

omit [CharZero k] [IsAlgClosed k] in
theorem isEven_zero : IsEvenL1 (0 : L1 k) := fun n _ => L1_coeff_zero n

omit [CharZero k] [IsAlgClosed k] in
theorem isOdd_zero : IsOddL1 (0 : L1 k) := fun n _ => L1_coeff_zero n

omit [CharZero k] [IsAlgClosed k] in
theorem isEven_single (m : ℤ) (a : k) (hm : (2 : ℤ) ∣ m) : IsEvenL1 (single m a : L1 k) :=
  fun n hn => by rw [L1_coeff_single]; split_ifs with h; (exact (hn (h ▸ hm)).elim); rfl

omit [CharZero k] [IsAlgClosed k] in
theorem isOdd_single (m : ℤ) (a : k) (hm : ¬ (2 : ℤ) ∣ m) : IsOddL1 (single m a : L1 k) :=
  fun n hn => by rw [L1_coeff_single]; split_ifs with h; (exact (hm (h ▸ hn)).elim); rfl

omit [CharZero k] [IsAlgClosed k] in
theorem isEven_add {f g : L1 k} (hf : IsEvenL1 f) (hg : IsEvenL1 g) : IsEvenL1 (f + g) :=
  fun n hn => by rw [L1_coeff_add, hf n hn, hg n hn, add_zero]

omit [CharZero k] [IsAlgClosed k] in
theorem isEven_sub {f g : L1 k} (hf : IsEvenL1 f) (hg : IsEvenL1 g) : IsEvenL1 (f - g) :=
  fun n hn => by rw [L1_coeff_sub, hf n hn, hg n hn, sub_zero]

omit [CharZero k] [IsAlgClosed k] in
theorem isEven_neg {f : L1 k} (hf : IsEvenL1 f) : IsEvenL1 (-f) :=
  fun n hn => by rw [L1_coeff_neg, hf n hn, neg_zero]

omit [CharZero k] [IsAlgClosed k] in
theorem isEven_smul (r : k) {f : L1 k} (hf : IsEvenL1 f) : IsEvenL1 (r • f) :=
  fun n hn => by rw [L1_coeff_smul, hf n hn, mul_zero]

omit [CharZero k] [IsAlgClosed k] in
theorem isOdd_add {f g : L1 k} (hf : IsOddL1 f) (hg : IsOddL1 g) : IsOddL1 (f + g) :=
  fun n hn => by rw [L1_coeff_add, hf n hn, hg n hn, add_zero]

omit [CharZero k] [IsAlgClosed k] in
theorem isOdd_sub {f g : L1 k} (hf : IsOddL1 f) (hg : IsOddL1 g) : IsOddL1 (f - g) :=
  fun n hn => by rw [L1_coeff_sub, hf n hn, hg n hn, sub_zero]

omit [CharZero k] [IsAlgClosed k] in
theorem isEven_mul_even {f g : L1 k} (hf : IsEvenL1 f) (hg : IsEvenL1 g) : IsEvenL1 (f * g) := by
  intro n hn; rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_zero]
  intro i hi; rw [Finsupp.sum, Finset.sum_eq_zero]; intro j hj
  have hi2 : (2 : ℤ) ∣ i := by by_contra h; exact Finsupp.mem_support_iff.mp hi (hf i h)
  have hj2 : (2 : ℤ) ∣ j := by by_contra h; exact Finsupp.mem_support_iff.mp hj (hg j h)
  rw [ite_eq_right]; intro heq; exact hn (heq ▸ dvd_add hi2 hj2)

omit [CharZero k] [IsAlgClosed k] in
theorem isOdd_mul_even {f g : L1 k} (hf : IsOddL1 f) (hg : IsEvenL1 g) : IsOddL1 (f * g) := by
  intro n hn; rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_zero]
  intro i hi; rw [Finsupp.sum, Finset.sum_eq_zero]; intro j hj
  have hi2 : ¬ (2 : ℤ) ∣ i := fun h => Finsupp.mem_support_iff.mp hi (hf i h)
  have hj2 : (2 : ℤ) ∣ j := by by_contra h; exact Finsupp.mem_support_iff.mp hj (hg j h)
  rw [ite_eq_right]; intro heq; apply hi2; obtain ⟨a, ha⟩ := hn; obtain ⟨b, hb⟩ := hj2; exact ⟨a - b, by omega⟩

omit [CharZero k] [IsAlgClosed k] in
theorem isEven_mul_odd {f g : L1 k} (hf : IsEvenL1 f) (hg : IsOddL1 g) : IsOddL1 (f * g) := by
  rw [mul_comm]; exact isOdd_mul_even hg hf

omit [CharZero k] [IsAlgClosed k] in
theorem isOdd_mul_odd {f g : L1 k} (hf : IsOddL1 f) (hg : IsOddL1 g) : IsEvenL1 (f * g) := by
  intro n hn; rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_zero]
  intro i hi; rw [Finsupp.sum, Finset.sum_eq_zero]; intro j hj
  have hi2 : ¬ (2 : ℤ) ∣ i := fun h => Finsupp.mem_support_iff.mp hi (hf i h)
  have hj2 : ¬ (2 : ℤ) ∣ j := fun h => Finsupp.mem_support_iff.mp hj (hg j h)
  rw [ite_eq_right]; intro heq; omega

omit [IsAlgClosed k] in
theorem L1_ode_3n_zero {f : L1 k} {m : ℤ} (hnd : ¬ (3 : ℤ) ∣ m)
    (h : single 1 (3 : k) * dY f - single 0 (m : k) * f = 0) : f = 0 := by
  apply L1_ext; intro n
  have hc := congrArg (fun x : L1 k => x.coeff n) h
  rw [L1_coeff_sub, L1_coeff_single_mul, L1_coeff_single_mul, dY_coeff, L1_coeff_zero,
    show n - 1 + 1 = n by ring, sub_zero] at hc
  have hfac : ((3 * n - m : ℤ) : k) * f.coeff n = 0 := by push_cast; linear_combination hc
  exact (mul_eq_zero.mp hfac).resolve_left (Int.cast_ne_zero.mpr fun heq => hnd ⟨n, by omega⟩)

omit [IsAlgClosed k] in
theorem L1_ode_3n_single {f : L1 k} {r : ℤ}
    (h : single 1 (3 : k) * dY f - single 0 ((3 * r : ℤ) : k) * f = 0) :
    ∃ c : k, f = single r c := by
  refine ⟨f.coeff r, L1_ext fun n => ?_⟩
  rw [L1_coeff_single]
  by_cases hn : r = n
  · subst hn; simp
  · rw [ite_eq_right hn]
    have hc := congrArg (fun x : L1 k => x.coeff n) h
    rw [L1_coeff_sub, L1_coeff_single_mul, L1_coeff_single_mul, dY_coeff, L1_coeff_zero,
      show n - 1 + 1 = n by ring, sub_zero] at hc
    have hfac : ((3 * (n - r) : ℤ) : k) * f.coeff n = 0 := by push_cast at hc ⊢; linear_combination hc
    exact (mul_eq_zero.mp hfac).resolve_left (Int.cast_ne_zero.mpr (by omega))

omit [CharZero k] in
theorem poly_even_mult_deg2 {Q : k[X]} (hQ : Q ≠ 0) (hdeg : Q.natDegree = 2)
    (heven : ∀ z : k, 2 ∣ Q.rootMultiplicity z) :
    ∃ a β : k, a ≠ 0 ∧ Q = C a * (X - C β) ^ 2 := by
  classical
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root Q (by rw [degree_eq_natDegree hQ, hdeg]; decide)
  have hge2 : 2 ≤ Q.rootMultiplicity β := Nat.le_of_dvd ((rootMultiplicity_pos hQ).mpr hβ) (heven β)
  have hle2 : Q.rootMultiplicity β ≤ 2 := by
    rw [← count_roots]; exact (Multiset.count_le_card _ _).trans ((card_roots' Q).trans hdeg.le)
  obtain ⟨S, hS⟩ := pow_rootMultiplicity_dvd Q β
  rw [show Q.rootMultiplicity β = 2 by omega] at hS
  have hS_ne : S ≠ 0 := fun h => hQ (by rw [hS, h, mul_zero])
  have hS_deg : S.natDegree = 0 := by
    have h1 := congrArg natDegree hS
    rw [hdeg, natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero β)) hS_ne, natDegree_pow,
      natDegree_X_sub_C, mul_one] at h1; omega
  have hS_C : S = C (S.coeff 0) := eq_C_of_natDegree_eq_zero hS_deg
  exact ⟨S.coeff 0, β, fun h => hS_ne (by rw [hS_C, h, map_zero]), by rw [hS, mul_comm]; conv_lhs => rw [hS_C]⟩

omit [CharZero k] in
theorem poly_even_mult_deg4 {Q : k[X]} (hQ : Q ≠ 0) (hdeg : Q.natDegree = 4)
    (heven : ∀ z : k, 2 ∣ Q.rootMultiplicity z) :
    ∃ a β1 β2 : k, a ≠ 0 ∧ Q = C a * (X - C β1) ^ 2 * (X - C β2) ^ 2 := by
  classical
  obtain ⟨β1, hβ1⟩ := IsAlgClosed.exists_root Q (by rw [degree_eq_natDegree hQ, hdeg]; decide)
  have hge2 : 2 ≤ Q.rootMultiplicity β1 := Nat.le_of_dvd ((rootMultiplicity_pos hQ).mpr hβ1) (heven β1)
  obtain ⟨Q2, hQ2⟩ := (pow_dvd_pow _ hge2).trans (pow_rootMultiplicity_dvd Q β1)
  have hQ2_ne : Q2 ≠ 0 := fun h => hQ (by rw [hQ2, h, mul_zero])
  have hQ2_deg : Q2.natDegree = 2 := by
    have h1 := congrArg natDegree hQ2
    rw [hdeg, natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero β1)) hQ2_ne, natDegree_pow,
      natDegree_X_sub_C, mul_one] at h1; omega
  have hQ2_even : ∀ z : k, 2 ∣ Q2.rootMultiplicity z := by
    intro z
    have hmul : Q.rootMultiplicity z = ((X - C β1) ^ 2).rootMultiplicity z + Q2.rootMultiplicity z := by
      rw [hQ2, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero β1)) hQ2_ne)]
    have hpow : ((X - C β1) ^ 2).rootMultiplicity z = 2 * (X - C β1).rootMultiplicity z := by
      rw [pow_two, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero β1) (X_sub_C_ne_zero β1))]; ring
    obtain ⟨m, hm⟩ := heven z
    exact ⟨m - (X - C β1).rootMultiplicity z, by omega⟩
  obtain ⟨a, β2, ha, hQ2_form⟩ := poly_even_mult_deg2 hQ2_ne hQ2_deg hQ2_even
  exact ⟨a, β1, β2, ha, by rw [hQ2, hQ2_form]; ring⟩

/-- Shared `realizeK 4` + rescaling helper for both Branch A and Branch B. -/
theorem realize_scale_4 {F3 G3 : L k} {dP dQ jP jQ : ℕ} {a4 b4 c : k} {gF : k[X]}
    (ha4 : a4 ≠ 0) (hb4 : b4 ≠ 0) (hc : c ≠ 0)
    (hcapF : capped 1 (-4) 0 F3) (hcapG : capped 1 (-4) 0 G3)
    (hF4 : RowAt (-1) 4 F3 dP (C a4 * X ^ jP)) (hG4 : RowAt (-1) 4 G3 dQ (C b4 * X ^ jQ))
    (hF5 : RowAt (-1) 5 F3 10 gF) (hj3 : jac F3 G3 = single (0, 0) c) :
    ∃ (P0 Q0 : Polynomial (Polynomial k)) (c' : k),
      c' ≠ 0 ∧ jac9 P0 Q0 = monomial 2 (C c') ∧
      (∀ i j : ℕ, (P0.coeff i).coeff j = a4⁻¹ * F3.coeff ((4 : ℤ) * j - i, j)) ∧
      (∀ i : ℕ, dP < i → P0.coeff i = 0) ∧
      (∀ i : ℕ, dQ < i → Q0.coeff i = 0) ∧
      P0.coeff dP = monomial jP (1 : k) ∧
      Q0.coeff dQ = monomial jQ (1 : k) ∧
      (∀ i j : ℕ, 10 < i + j → (P0.coeff i).coeff j = 0) ∧
      (∀ i : ℕ, i ≤ 10 → (P0.coeff i).coeff (10 - i) = a4⁻¹ * gF.coeff (10 - i)) := by
  obtain ⟨Praw, hPraw_ins, hPraw_c⟩ := realizeK 4 F3 hcapF
  obtain ⟨Qraw, hQraw_ins, hQraw_c⟩ := realizeK 4 G3 hcapG
  have hjac_raw : jac9 Praw Qraw = monomial 2 (C (-c)) :=
    realizeK_jac (by decide : 2 ≤ 4) hPraw_ins hQraw_ins hj3
  let P0 : Polynomial (Polynomial k) := C (C a4⁻¹) * Praw
  let Q0 : Polynomial (Polynomial k) := C (C b4⁻¹) * Qraw
  have hP0_c : ∀ i j : ℕ, (P0.coeff i).coeff j = a4⁻¹ * F3.coeff ((4 : ℤ) * j - i, j) := fun i j => by
    simp [P0, hPraw_c]
  have hQ0_c : ∀ i j : ℕ, (Q0.coeff i).coeff j = b4⁻¹ * G3.coeff ((4 : ℤ) * j - i, j) := fun i j => by
    simp [Q0, hQraw_c]
  have hjac0 : jac9 P0 Q0 = monomial 2 (C (-(a4⁻¹ * b4⁻¹ * c))) := by
    have hmul : jac9 P0 Q0 = C (C (a4⁻¹ * b4⁻¹)) * jac9 Praw Qraw := by
      have hPy : dy9 P0 = C (C a4⁻¹) * dy9 Praw := by ext i j; simp [P0, dyCoeff9]
      have hQy : dy9 Q0 = C (C b4⁻¹) * dy9 Qraw := by ext i j; simp [Q0, dyCoeff9]
      rw [jac9, show P0.derivative = C (C a4⁻¹) * Praw.derivative by simp [P0],
        show Q0.derivative = C (C b4⁻¹) * Qraw.derivative by simp [Q0], hPy, hQy, jac9]
      simp only [map_mul]; ring
    rw [hmul, hjac_raw, C_mul_monomial, ← C_mul]; congr 1; ring
  refine ⟨P0, Q0, -(a4⁻¹ * b4⁻¹ * c),
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (inv_ne_zero ha4) (inv_ne_zero hb4)) hc),
    hjac0, hP0_c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; ext j; rw [hP0_c, Polynomial.coeff_zero]
    suffices F3.coeff ((4 : ℤ) * j - i, j) = 0 by rw [this, mul_zero]
    by_contra hne; have := hF4.cap _ (Finsupp.mem_support_iff.mpr hne); simp only [wt] at this; omega
  · intro i hi; ext j; rw [hQ0_c, Polynomial.coeff_zero]
    suffices G3.coeff ((4 : ℤ) * j - i, j) = 0 by rw [this, mul_zero]
    by_contra hne; have := hG4.cap _ (Finsupp.mem_support_iff.mpr hne); simp only [wt] at this; omega
  · ext j; rw [hP0_c, coeff_monomial]
    have ht := topRow_coeff (ρ := -1) (σ := 4) (d := (dP : ℤ)) (by decide)
      (i := (4 : ℤ) * j - dP) (j := j) (by simp only [wt]; ring) F3
    rw [hF4.row, coeff_C_mul, coeff_X_pow] at ht; rw [← ht]
    split_ifs with hj
    · subst hj; simp [inv_mul_cancel₀ ha4]
    · simp [Ne.symm hj]
  · ext j; rw [hQ0_c, coeff_monomial]
    have ht := topRow_coeff (ρ := -1) (σ := 4) (d := (dQ : ℤ)) (by decide)
      (i := (4 : ℤ) * j - dQ) (j := j) (by simp only [wt]; ring) G3
    rw [hG4.row, coeff_C_mul, coeff_X_pow] at ht; rw [← ht]
    split_ifs with hj
    · subst hj; simp [inv_mul_cancel₀ hb4]
    · simp [Ne.symm hj]
  · intro i j hij; rw [hP0_c]
    suffices F3.coeff ((4 : ℤ) * j - i, j) = 0 by rw [this, mul_zero]
    by_contra hne; have := hF5.cap _ (Finsupp.mem_support_iff.mpr hne); simp only [wt] at this; omega
  · intro i hi; rw [hP0_c]; congr 1
    have ht := topRow_coeff (ρ := -1) (σ := 5) (d := ((10 : ℕ) : ℤ)) (by decide)
      (i := (4 : ℤ) * ((10 - i : ℕ) : ℤ) - (i : ℤ)) (j := 10 - i) (by simp only [wt]; omega) F3
    rw [hF5.row] at ht; exact ht.symm

end Helpers

end BlueWindowClass.C50
