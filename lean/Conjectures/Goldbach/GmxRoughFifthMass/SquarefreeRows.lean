import Conjectures.Goldbach.GmxRoughFifthMass.SieveBridge

/-!
Squarefree coordinates for the sieve

An index is the set of its prime factors. The entire power set describes
admissibility, but the sums in a row may run over any finite subcollection.
In particular, a short certificate need only exhibit the supports it uses.
The cost formula and normalization of explicit weights are included here
so a finite certificate can be checked independently of the Fourier proof.
-/

namespace Conjectures.Goldbach.GmxRoughFifthMass
open Finset Real

namespace Rows
open Sieve

/-- Odd primes strictly before the row prime. -/
def earlier (q : ℕ) : Finset ℕ := (Ico 3 q).filter Nat.Prime

/-- The support of a squarefree coordinate in row `q` is any subset of `earlier q`. -/
def supports (q : ℕ) : Finset (Finset ℕ) := (earlier q).powerset

/-- The squarefree integer indexing a basis function. -/
def d (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

/-- Integer product for checking finite witnesses. -/
def cNat (s : Finset ℕ) : ℕ := ∏ p ∈ s, (p - 2)

/-- A finite witness can store the two integer products in the order `(c, d)`. -/
def products (s : Finset ℕ) : ℕ × ℕ := (cNat s, d s)

/-- The diagonal factor, also the bound on the sum of absolute coefficients. -/
noncomputable def c (s : Finset ℕ) : ℝ := ∏ p ∈ s, ((p : ℝ) - 2)

variable {n p q r : ℕ} {s t : Finset ℕ}

lemma mem_earlier : p ∈ earlier q ↔ 3 ≤ p ∧ p < q ∧ p.Prime := by
  simp only [earlier, mem_filter, mem_Ico, and_assoc]

lemma mem_supports : s ∈ supports q ↔ s ⊆ earlier q := mem_powerset

lemma mem_supports_iff : s ∈ supports q ↔ ∀ p ∈ s, 3 ≤ p ∧ p < q ∧ p.Prime := by
  rw [mem_supports]
  exact ⟨fun h _ hp => mem_earlier.mp (h hp), fun h _ hp => mem_earlier.mpr (h _ hp)⟩

@[simp] lemma empty_mem_supports (q : ℕ) : ∅ ∈ supports q :=
  mem_supports.mpr (empty_subset _)

lemma earlier_mono (h : q ≤ r) : earlier q ⊆ earlier r := by
  intro p hp
  obtain ⟨h3, hlt, hpr⟩ := mem_earlier.mp hp
  exact mem_earlier.mpr ⟨h3, hlt.trans_le h, hpr⟩

lemma supports_mono (h : q ≤ r) : supports q ⊆ supports r :=
  powerset_mono.mpr (earlier_mono h)

lemma union_mem_supports (hs : s ∈ supports q) (ht : t ∈ supports q) :
    s ∪ t ∈ supports q :=
  mem_supports.mpr (union_subset (mem_supports.mp hs) (mem_supports.mp ht))

lemma prime_of_mem (hs : s ∈ supports q) (hp : p ∈ s) : p.Prime :=
  (mem_supports_iff.mp hs p hp).2.2

lemma three_le_of_mem (hs : s ∈ supports q) (hp : p ∈ s) : 3 ≤ p :=
  (mem_supports_iff.mp hs p hp).1

lemma lt_of_mem (hs : s ∈ supports q) (hp : p ∈ s) : p < q :=
  (mem_supports_iff.mp hs p hp).2.1

/-- Equality at the fifth-power cutoff is included. -/
lemma mem_moduli_iff : q ∈ moduli n ↔ 3 ≤ q ∧ q.Prime ∧ q^5 ≤ n := by
  rw [moduli, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.1.1, h.2⟩,
    fun h => ⟨⟨h.1, (Nat.le_self_pow (by decide : 5 ≠ 0) q).trans h.2.2⟩, h.2⟩⟩

lemma earlier_eq_filter (hq : q ∈ moduli n) :
    earlier q = (moduli n).filter (fun p => p < q) := by
  ext p
  rw [mem_earlier, mem_filter, mem_moduli_iff]
  constructor
  · rintro ⟨h3, hl, hp⟩
    exact ⟨⟨h3, hp, (Nat.pow_le_pow_left hl.le 5).trans (mem_moduli_iff.mp hq).2.2⟩, hl⟩
  · rintro ⟨⟨h3, hp, _⟩, hl⟩
    exact ⟨h3, hl, hp⟩

lemma mem_moduli_of_mem (hq : q ∈ moduli n) (hs : s ∈ supports q) (hp : p ∈ s) :
    p ∈ moduli n := by
  have h := mem_supports.mp hs hp
  rw [earlier_eq_filter hq] at h
  exact (mem_filter.mp h).1

@[simp] lemma d_empty : d ∅ = 1 := prod_empty
@[simp] lemma cNat_empty : cNat ∅ = 1 := prod_empty
@[simp] lemma c_empty : c ∅ = 1 := prod_empty

lemma d_insert (hp : p ∉ s) : d (insert p s) = p * d s := prod_insert hp

lemma cNat_insert (hp : p ∉ s) : cNat (insert p s) = (p - 2) * cNat s :=
  prod_insert hp

lemma c_insert (hp : p ∉ s) : c (insert p s) = ((p : ℝ) - 2) * c s :=
  prod_insert hp

lemma d_pos (hs : s ∈ supports q) : 0 < d s :=
  prod_pos fun _ hp => (prime_of_mem hs hp).pos

lemma cNat_pos (hs : s ∈ supports q) : 0 < cNat s :=
  prod_pos fun _ hp => Nat.sub_pos_of_lt (three_le_of_mem hs hp)

lemma cast_cNat (hs : s ∈ supports q) : (cNat s : ℝ) = c s := by
  rw [cNat, Nat.cast_prod, c]
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (le_trans (by decide : 2 ≤ 3) (three_le_of_mem hs hp))]
  norm_num

lemma one_le_c (hs : s ∈ supports q) : 1 ≤ c s := by
  rw [← cast_cNat hs]
  exact_mod_cast cNat_pos hs

lemma c_pos (hs : s ∈ supports q) : 0 < c s := zero_lt_one.trans_le (one_le_c hs)

lemma log_c (hs : s ∈ supports q) :
    log (c s) = ∑ p ∈ s, log ((p : ℝ) - 2) := by
  refine Real.log_prod fun p hp => ?_
  have h : (3 : ℝ) ≤ p := by exact_mod_cast three_le_of_mem hs hp
  linarith

lemma log_d (hs : s ∈ supports q) : log (d s : ℝ) = ∑ p ∈ s, log (p : ℝ) := by
  rw [d, Nat.cast_prod]
  exact Real.log_prod fun _ hp => Nat.cast_ne_zero.mpr (prime_of_mem hs hp).ne_zero

lemma log_qd_sq (hq : 0 < q) (hs : s ∈ supports q) :
    log ((q : ℝ) * (d s : ℝ) ^ 2) = log (q : ℝ) + 2 * log (d s : ℝ) := by
  have hd : (d s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (d_pos hs).ne'
  rw [Real.log_mul (Nat.cast_ne_zero.mpr hq.ne') (pow_ne_zero 2 hd), Real.log_pow]
  norm_num

lemma primeFactors_d (hs : s ∈ supports q) : (d s).primeFactors = s :=
  Nat.primeFactors_prod fun _ hp => prime_of_mem hs hp

lemma squarefree_d (hs : s ∈ supports q) : Squarefree (d s) := by
  have h := Nat.squarefree_prod_primeFactors (d s)
  rw [primeFactors_d hs] at h
  exact h

/-- Division by a prime detects membership without computing a power set. -/
lemma dvd_d_iff (hs : s ∈ supports q) (hp : p.Prime) : p ∣ d s ↔ p ∈ s := by
  have h := Nat.mem_primeFactors (n := d s) (p := p)
  rw [primeFactors_d hs] at h
  exact ⟨fun hdiv => h.mpr ⟨hp, hdiv, (d_pos hs).ne'⟩, fun hmem => (h.mp hmem).2.1⟩

lemma d_eq_iff (hs : s ∈ supports q) (ht : t ∈ supports r) : d s = d t ↔ s = t := by
  refine ⟨fun h => ?_, congrArg d⟩
  exact (primeFactors_d hs).symm.trans ((congrArg Nat.primeFactors h).trans (primeFactors_d ht))

/-- Supports can be reindexed by their squarefree integers, even on a truncated row. -/
theorem support_product_injective (q : ℕ) : Set.InjOn d (supports q : Set (Finset ℕ)) :=
  fun _ hs _ ht => (d_eq_iff (q := q) (r := q) hs ht).mp

lemma products_injOn {S : Finset (Finset ℕ)} (hS : S ⊆ supports q) :
    Set.InjOn products (S : Set (Finset ℕ)) :=
  fun _ hs _ ht he => support_product_injective q (hS hs) (hS ht) (congrArg Prod.snd he)

lemma mem_image_d {k : ℕ} :
    k ∈ (supports q).image d ↔ Squarefree k ∧ k.primeFactors ⊆ earlier q := by
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := mem_image.mp h
    exact ⟨squarefree_d hs, by rw [primeFactors_d hs]; exact mem_supports.mp hs⟩
  · rintro ⟨hk, hsub⟩
    exact mem_image.mpr ⟨_, mem_supports.mpr hsub, Nat.prod_primeFactors_of_squarefree hk⟩

lemma coprime_d (hq : q.Prime) (hs : s ∈ supports q) : q.Coprime (d s) :=
  Nat.coprime_prod_right_iff.mpr fun _ hp =>
    (Nat.coprime_primes hq (prime_of_mem hs hp)).mpr (lt_of_mem hs hp).ne'

lemma smooth_d (hq : q ∈ moduli n) (hs : s ∈ supports q) : smooth n (d s) := by
  intro p hp hdiv
  exact (mem_moduli_iff.mp (mem_moduli_of_mem hq hs ((dvd_d_iff hs hp).mp hdiv))).2.2

lemma d_union_dvd (s t : Finset ℕ) : d (s ∪ t) ∣ d s * d t :=
  ⟨d (s ∩ t), prod_union_inter.symm⟩

end Rows

namespace Sieve
open Rows

/-- Cost bound for a row, normalized by the mass scale `n`. Its logarithm
parameter is explicit so that certificates can bound it on an interval. -/
noncomputable def vectorCost (L : ℝ) (q : ℕ) (S : Finset (Finset ℕ))
    (u : Finset ℕ → ℝ) : ℝ :=
  1 / ((q : ℝ) - 1) * (∑ s ∈ S, c s * u s ^ 2) +
    Tail.principal L * (∑ s ∈ S, c s * u s) *
      (∑ s ∈ S, c s * u s * log ((q : ℝ) * (d s : ℝ) ^ 2))

variable {q : ℕ} {S : Finset (Finset ℕ)} {u : Finset ℕ → ℝ}

/-- A bound computed at a lower endpoint for the logarithm remains valid. -/
lemma vectorCost_antitone (hS : S ⊆ supports q) (hu : ∀ s ∈ S, 0 ≤ u s) :
    Antitone (fun L => vectorCost L q S u) := by
  have hcu : ∀ s ∈ S, 0 ≤ c s * u s :=
    fun s hs => mul_nonneg (c_pos (hS hs)).le (hu s hs)
  have hlog (s : Finset ℕ) : 0 ≤ log ((q : ℝ) * (d s : ℝ) ^ 2) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul]
    exact Real.log_natCast_nonneg _
  intro L R hLR
  unfold vectorCost Tail.principal
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (sum_nonneg hcu))
    (sum_nonneg fun s hs => mul_nonneg (hcu s hs) (hlog s)))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

/-- Normalize raw entries `t s / c s` and expose the exact three sums needed
to bound their cost. The constant choice `t = 1` gives reciprocal weights. -/
theorem vector_of_weights (L : ℝ) (hS : S ⊆ supports q) (t : Finset ℕ → ℝ)
    (ht : ∀ s ∈ S, 0 ≤ t s) {D : ℝ} (hD : 0 < D) (hsum : (∑ s ∈ S, t s / c s) = D) :
    ∃ u : Finset ℕ → ℝ, (∀ s ∈ S, 0 ≤ u s) ∧ (∑ s ∈ S, u s) = 1 ∧
      vectorCost L q S u =
        (∑ s ∈ S, t s ^ 2 / c s) / (((q : ℝ) - 1) * D ^ 2) +
        Tail.principal L * (∑ s ∈ S, t s) *
          (∑ s ∈ S, t s * log ((q : ℝ) * (d s : ℝ) ^ 2)) / D ^ 2 := by
  let u := fun s => t s / c s / D
  refine ⟨u, fun s hs => div_nonneg (div_nonneg (ht s hs) (c_pos (hS hs)).le) hD.le, ?_, ?_⟩
  · unfold u
    rw [← sum_div, hsum, div_self hD.ne']
  have hdiag : (∑ s ∈ S, c s * u s ^ 2) = (∑ s ∈ S, t s ^ 2 / c s) / D ^ 2 := by
    rw [sum_div]
    apply sum_congr rfl
    intro s hs
    have hc := c_pos (hS hs)
    unfold u
    field_simp
  have hcu (s : Finset ℕ) (hs : s ∈ S) : c s * u s = t s / D := by
    have hc := c_pos (hS hs)
    unfold u
    field_simp
  have hlin : (∑ s ∈ S, c s * u s) = (∑ s ∈ S, t s) / D := by
    rw [sum_div]
    exact sum_congr rfl hcu
  have hlog : (∑ s ∈ S, c s * u s * log ((q : ℝ) * (d s : ℝ) ^ 2)) =
      (∑ s ∈ S, t s * log ((q : ℝ) * (d s : ℝ) ^ 2)) / D := by
    rw [sum_div]
    apply sum_congr rfl
    intro s hs
    rw [hcu s hs, div_mul_eq_mul_div]
  rw [vectorCost, hdiag, hlin, hlog, ← div_div _ ((q : ℝ) - 1) (D ^ 2)]
  ring

/-- Reindex a sparse table of certified integer pairs `(c, d)` without
enumerating the power set. The split logarithm matches separate enclosures
for the row prime and the squarefree integer. -/
theorem vector_of_products (L : ℝ) (hq : 0 < q) {T : Finset (ℕ × ℕ)}
    (hT : ∀ x ∈ T, ∃ s ∈ supports q, products s = x)
    (t : ℕ × ℕ → ℝ) (ht : ∀ x ∈ T, 0 ≤ t x) {D : ℝ} (hD : 0 < D)
    (hsum : (∑ x ∈ T, t x / (x.1 : ℝ)) = D) :
    ∃ (S : Finset (Finset ℕ)) (u : Finset ℕ → ℝ),
      S ⊆ supports q ∧ (∀ s ∈ S, 0 ≤ u s) ∧ (∑ s ∈ S, u s) = 1 ∧
      vectorCost L q S u =
        (∑ x ∈ T, t x ^ 2 / (x.1 : ℝ)) / (((q : ℝ) - 1) * D ^ 2) +
        Tail.principal L * (∑ x ∈ T, t x) *
          (∑ x ∈ T, t x * (log (q : ℝ) + 2 * log (x.2 : ℝ))) / D ^ 2 := by
  let S := T.image (fun x => x.2.primeFactors)
  have hvalid : ∀ s ∈ S, s ∈ supports q ∧ products s ∈ T := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    obtain ⟨r, hr, rfl⟩ := hT x hx
    change (d r).primeFactors ∈ supports q ∧ products (d r).primeFactors ∈ T
    rw [primeFactors_d hr]
    exact ⟨hr, hx⟩
  have hS : S ⊆ supports q := fun s hs => (hvalid s hs).1
  have he : S.image products = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
      exact (hvalid s hs).2
    · intro hx
      obtain ⟨s, hs, rfl⟩ := hT x hx
      exact mem_image.mpr ⟨s, mem_image.mpr ⟨_, hx, primeFactors_d hs⟩, rfl⟩
  have hi := products_injOn hS
  have hnorm : (∑ s ∈ S, t (products s) / c s) = D := by
    rw [← hsum, ← he, sum_image hi]
    apply sum_congr rfl
    intro s hs
    rw [← cast_cNat (hS hs)]
    rfl
  obtain ⟨u, hu, hu1, hcost⟩ := vector_of_weights L hS (fun s => t (products s))
    (fun s hs => ht _ (hvalid s hs).2) hD hnorm
  refine ⟨S, u, hS, hu, hu1, hcost.trans ?_⟩
  rw [← he, sum_image hi, sum_image hi, sum_image hi]
  have hdiag : (∑ s ∈ S, t (products s) ^ 2 / c s) =
      ∑ s ∈ S, t (products s) ^ 2 / ((products s).1 : ℝ) := by
    apply sum_congr rfl
    intro s hs
    rw [← cast_cNat (hS hs)]
    rfl
  rw [hdiag]
  congr 3
  apply sum_congr rfl
  intro s hs
  rw [log_qd_sq hq (hS hs)]
  rfl

end Sieve
end Conjectures.Goldbach.GmxRoughFifthMass
