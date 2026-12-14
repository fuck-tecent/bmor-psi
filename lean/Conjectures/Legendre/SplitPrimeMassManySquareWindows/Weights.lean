import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ModFiveSieve
open ArithmeticFunction Finset

/-- Divisors up to the sieve cut-off and their coprime residual factors. -/
def dom (s : BoundingSieve) (u : ℕ) :=
  s.prodPrimes.divisors.filter (· ≤ u)

def rest (s : BoundingSieve) (u d : ℕ) :=
  (dom s u).filter fun e => e ≤ u/d ∧ Nat.Coprime e d

def total (s : BoundingSieve) (u : ℕ) := ∑ d ∈ dom s u, s.selbergTerms d

def tail (s : BoundingSieve) (u d : ℕ) := ∑ e ∈ rest s u d, s.selbergTerms e

def mass (s : BoundingSieve) (u d : ℕ) :=
  ∑ e ∈ dom s u, if d ∣ e then s.selbergTerms e else 0

def wt (s : BoundingSieve) (u d : ℕ) : ℝ :=
  (moebius d : ℝ) / (s.nu d * total s u) * mass s u d

variable {s : BoundingSieve} {u d e : ℕ}

lemma dvdP (hd : d ∈ dom s u) : d ∣ s.prodPrimes :=
  (Nat.mem_divisors.mp (mem_filter.mp hd).1).1

lemma sf (hd : d ∈ dom s u) : Squarefree d :=
  BoundingSieve.squarefree_of_dvd_prodPrimes (dvdP hd)

lemma sub (hd : d ∈ dom s u) (he : e ∣ d) : e ∈ dom s u :=
  mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he.trans (dvdP hd), s.prodPrimes_ne_zero⟩,
    (Nat.le_of_dvd (sf hd).ne_zero.bot_lt he).trans (mem_filter.mp hd).2⟩

lemma mem_one (s : BoundingSieve) (hu : 1 ≤ u) : 1 ∈ dom s u :=
  mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, s.prodPrimes_ne_zero⟩, hu⟩

lemma wpos (hd : d ∈ dom s u) : 0 < s.selbergTerms d :=
  BoundingSieve.selbergTerms_pos (dvdP hd)

lemma npos (hd : d ∈ dom s u) : 0 < s.nu d :=
  BoundingSieve.nu_pos_of_dvd_prodPrimes (dvdP hd)

lemma gpos (s : BoundingSieve) (hu : 1 ≤ u) : 0 < total s u :=
  sum_pos (fun _ hd => wpos hd) ⟨1,mem_one s hu⟩

lemma mul_mem (hd : d ∈ dom s u) (he : e ∈ rest s u d) : d * e ∈ dom s u := by
  obtain ⟨he', hle, hc⟩ := mem_filter.mp he
  have hP := hc.symm.mul_dvd_of_dvd_of_dvd (dvdP hd) (dvdP he')
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hP, s.prodPrimes_ne_zero⟩,
    by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (sf hd).ne_zero.bot_lt).mp hle⟩

lemma mass_eq (hd : d ∈ dom s u) :
    mass s u d = s.selbergTerms d * tail s u d := by
  have hd0 := (sf hd).ne_zero.bot_lt
  unfold mass tail
  rw [← sum_filter, mul_sum]
  symm
  refine sum_bij (fun e _ => d*e) ?_ ?_ ?_ ?_
  · exact fun e he => mem_filter.mpr ⟨mul_mem hd he, dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hd0 he
  · intro x hx
    obtain ⟨hx, hdx⟩ := mem_filter.mp hx
    obtain ⟨e, rfl⟩ := hdx
    have hcop : Nat.Coprime d e := Nat.coprime_of_squarefree_mul (sf hx)
    exact ⟨e, mem_filter.mpr ⟨sub hx (dvd_mul_left _ _),
      (Nat.le_div_iff_mul_le hd0).mpr (by rw [Nat.mul_comm]; exact (mem_filter.mp hx).2),
      hcop.symm⟩,rfl⟩
  · intro e he
    exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime
      (mem_filter.mp he).2.2.symm).symm

lemma divisor_sum (hd : d ∈ dom s u) :
    (∑ l ∈ d.divisors, s.selbergTerms l) = s.selbergTerms d * (s.nu d)⁻¹ := by
  have h := BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv (dvdP hd)
  rwa [← sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero (dvdP hd)] at h

/-- Insert any divisor of d into each coprime residual term. Their products
are all distinct since taking gcd with d recovers the inserted divisor. -/
lemma bound_mass (hd : d ∈ dom s u) : mass s u d * (s.nu d)⁻¹ ≤ total s u := by
  rw [mass_eq hd, mul_right_comm, ← divisor_sum hd]
  unfold tail total
  rw [sum_mul_sum, ← sum_product']
  let f : ℕ × ℕ → ℕ := fun a => a.1 * a.2
  let T := d.divisors ×ˢ rest s u d
  have prop (a : ℕ × ℕ) (ha : a ∈ T) : f a ∈ dom s u ∧
      Nat.gcd (f a) d = a.1 ∧ 0 < a.1 ∧ s.selbergTerms (f a) =
        s.selbergTerms a.1 * s.selbergTerms a.2 := by
    obtain ⟨hl, he⟩ := mem_product.mp ha
    have hld := (Nat.mem_divisors.mp hl).1
    have hc := (mem_filter.mp he).2.2
    have hcd := hc.symm.of_dvd_left hld
    exact ⟨sub (mul_mem hd he) (Nat.mul_dvd_mul hld dvd_rfl),
      (hc.gcd_mul_right_cancel a.1).trans (Nat.gcd_eq_left hld),
      Nat.pos_of_mem_divisors hl, s.selbergTerms_isMultiplicative.map_mul_of_coprime hcd⟩
  have hi : Set.InjOn f T := by
    rintro ⟨l,e⟩ ha ⟨m,g⟩ hb he
    have h : l = m := (prop _ ha).2.1.symm.trans
      ((congrArg (fun v => Nat.gcd v d) he).trans (prop _ hb).2.1)
    subst m
    congr
    exact Nat.eq_of_mul_eq_mul_left (prop _ ha).2.2.1 he
  calc
    _ = ∑ m ∈ T.image f, s.selbergTerms m := by
      rw [sum_image hi]
      exact sum_congr rfl fun a ha => (prop _ ha).2.2.2.symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.mpr fun a ha => (prop a ha).1)
      (fun _ hm _ => (wpos hm).le)

lemma wt_bound (hu : 1 ≤ u) (hd : d ∈ dom s u) : |wt s u d| ≤ 1 := by
  have ha : |(moebius d : ℝ)| = 1 := by
    exact_mod_cast abs_moebius_eq_one_of_squarefree (sf hd)
  have hn := npos hd
  have hg := gpos s hu
  have hm : 0 ≤ mass s u d := sum_nonneg fun e he => by
    split
    · exact (wpos he).le
    · exact le_rfl
  rw [wt, abs_mul, abs_div, ha, abs_of_pos (mul_pos hn hg), abs_of_nonneg hm]
  have hh := bound_mass hd
  rw [← div_eq_mul_inv, div_le_iff₀ hn] at hh
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hn hg)]
  linarith

lemma wt_one (s : BoundingSieve) (hu : 1 ≤ u) : wt s u 1 = 1 := by
  have hw : s.nu 1 = 1 := s.nu_mult.map_one
  have hm : mass s u 1 = total s u := by simp [mass,total]
  rw [wt, hw, hm, moebius_apply_one, Int.cast_one, one_mul, one_div,
    inv_mul_cancel₀ (gpos s hu).ne']

end ModFiveSieve
