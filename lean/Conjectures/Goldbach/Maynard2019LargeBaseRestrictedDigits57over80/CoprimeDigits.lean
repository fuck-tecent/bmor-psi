import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Transfer

namespace LargeBaseDigits
noncomputable section
open Finset Filter
open scoped Classical

open Maynard2019PrimesMissingDecimalDigit

open Maynard2019PrimesMissingDecimalDigit

def nextResidue (q d a : ℕ) (b : ℤ) := (b-a) * d.gcdB q

lemma divisible_step {q d : ℕ} (hc : Nat.Coprime d q) (a n : ℕ) (b : ℤ) :
    (d:ℤ) ∣ (↑(a + q*n:ℕ):ℤ) - b ↔ (d:ℤ) ∣ (n:ℤ) - nextResidue q d a b := by
  have he := Nat.gcd_eq_gcd_ab d q
  rw [hc.gcd_eq_one, Nat.cast_one] at he
  have hz : (q:ℤ)*((n:ℤ)-nextResidue q d a b) =
      (↑(a+q*n:ℕ):ℤ) - b + d * ((b-a)*d.gcdA q) := by
    unfold nextResidue
    push_cast
    linear_combination (b-a) * he
  constructor
  · intro hd
    apply (Nat.isCoprime_iff_coprime.mpr hc).dvd_of_dvd_mul_left
    rw [hz]
    exact dvd_add hd (dvd_mul_right _ _)
  · intro hd
    have hh := dvd_mul_of_dvd_right hd (q:ℤ)
    rw [hz] at hh
    exact (dvd_add_left (dvd_mul_right (d:ℤ) _)).mp hh

def primitiveCount (q m k d : ℕ) (b : ℤ) :=
  ((digits q m k).filter (fun n : ℕ => n.Coprime q ∧ (d:ℤ) ∣ (n:ℤ)-b)).card

theorem primitive_fibers {q m d : ℕ} (hq : 1 < q) (hm : 2 ≤ m) (hmq : m ≤ q)
    (hc : d.Coprime q) (k : ℕ) (b : ℤ) :
    primitiveCount q m (k+1) d b =
      ∑ a ∈ usable q m, ((digits q m k).filter
        (fun n : ℕ => (d:ℤ) ∣ (n:ℤ) - nextResidue q d a b)).card := by
  let S := (digits q m (k+1)).filter (fun n : ℕ => n.Coprime q ∧ (d:ℤ) ∣ (n:ℤ)-b)
  have hp : 0 < q := by omega
  have hp' : 0 < m := by omega
  have hmap : Set.MapsTo (fun n => n % q) (S : Set ℕ) (usable q m : Set ℕ) := by
    intro n hn
    obtain ⟨h0,hc',_⟩ := mem_filter.mp hn
    have hstep := digit_step hp hp' (Nat.mod_lt n hp) (n/q)
    rw [Nat.mod_add_div] at hstep
    have hnm := (hstep.mp (mem_filter.mp h0).2).1
    have hh := Nat.coprime_add_mul_left_left (n % q) q (n/q)
    rw [Nat.mod_add_div] at hh
    exact mem_filter.mpr ⟨mem_range.mpr hnm,hh.mp hc'⟩
  unfold primitiveCount
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro a ha
  obtain ⟨ham,hac⟩ := mem_filter.mp ha
  have hm' := mem_range.mp ham
  have haq := hm'.trans_le hmq
  have he (n : ℕ) : n % q + q*(n/q) = n := Nat.mod_add_div n q
  refine card_bij' (fun n _ => n/q) (fun n _ => a+q*n) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    obtain ⟨h3,_,h4⟩ := mem_filter.mp h1
    obtain ⟨h5,h6⟩ := mem_filter.mp h3
    have heq : a + q*(n/q) = n := by rw [← h2,he]
    have hd := digit_step hp hp' haq (n/q)
    rw [heq] at hd
    have h7 : n/q < q^k := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [← pow_succ]; exact mem_range.mp h5)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr h7, (hd.mp h6).2⟩, ?_⟩
    exact (divisible_step hc a (n/q) b).mp (by rw [heq]; exact h4)
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    obtain ⟨h3,h4⟩ := mem_filter.mp h1
    have h5 := (Nat.add_mul_div_left a n hp).trans (by rw [Nat.div_eq_of_lt haq, zero_add])
    have h6 := (Nat.div_lt_iff_lt_mul hp).mp (h5.trans_lt (mem_range.mp h3))
    rw [← pow_succ] at h6
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr h6,
      (digit_step hp hp' haq _).mpr ⟨hm',h4⟩⟩, (Nat.coprime_add_mul_left_left _ _ _).mpr hac,
      (divisible_step hc a n b).mpr h2⟩, ?_⟩
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt haq]
  · intro n hn
    have hh : n % q = a := (mem_filter.mp hn).2
    rw [← hh, he]
  · intro n _
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt haq, zero_add]

lemma full_digits {q : ℕ} (hq : 1 < q) (k : ℕ) : digits q q k = range (q^k) := by
  apply filter_true_of_mem
  exact fun _ _ _ _ => Nat.mod_lt _ (by omega)

lemma count_residue_full {d : ℕ} (hd : 0 < d) (b : ℤ) (L : ℕ) :
    ((range (d*L)).filter (fun n : ℕ => (d:ℤ) ∣ (n:ℤ) - b)).card = L := by
  let r := (b % (d:ℤ)).toNat
  have hd' : (0:ℤ) < d := by omega
  have h0 := Int.emod_nonneg b hd'.ne'
  have hlt := Int.emod_lt_of_pos b hd'
  have hr : r < d := by unfold r; omega
  have hb : (d:ℤ) ∣ (r:ℤ)-b := by
    unfold r
    rw [Int.toNat_of_nonneg h0, Int.emod_def]
    exact ⟨-(b/(d:ℤ)), by ring⟩
  have hcond (n : ℕ) : (d:ℤ) ∣ (n:ℤ)-b ↔ n % d = r := by
    rw [show (n:ℤ)-b = ((n:ℤ)-r) + ((r:ℤ)-b) by ring,dvd_add_left hb,
      ← Int.modEq_iff_dvd, Int.natCast_modEq_iff]
    exact (show r % d = n % d ↔ _ from by rw [Nat.mod_eq_of_lt hr, eq_comm])
  have he : ((range (d*L)).filter (fun n : ℕ => (d:ℤ) ∣ (n:ℤ)-b)) =
      (range L).image (fun z => r+d*z) := by
    ext n
    simp only [mem_filter,mem_range,hcond,mem_image]
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨n/d,(Nat.div_lt_iff_lt_mul hd).mpr (by rwa [mul_comm]),?_⟩
      rw [← h2,Nat.mod_add_div]
    · rintro ⟨z,hz,rfl⟩
      have hh := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hz)
      rw [Nat.mul_succ] at hh
      exact ⟨by omega,by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]⟩
  rw [he,card_image_of_injOn,card_range]
  intro i _ j _ h
  exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)

lemma count_residue_error {d : ℕ} (hd : 0 < d) (b : ℤ) (L : ℕ) :
    |(((range L).filter (fun n : ℕ => (d:ℤ) ∣ (n:ℤ)-b)).card:ℝ) - (L:ℝ)/d| ≤ 1 := by
  let f := fun n => ((range n).filter (fun j : ℕ => (d:ℤ) ∣ (j:ℤ)-b)).card
  have hf : Monotone f := fun _ _ h => card_le_card (filter_subset_filter _
    (range_mono h))
  have he (t) : f (d*t) = t := count_residue_full hd b t
  have h1 := hf (Nat.mul_div_le L d)
  have hh : L < d*(L/d+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have h := Nat.div_add_mod L d
    have := Nat.mod_lt L hd
    omega
  have h2 := hf hh.le
  rw [he] at h1 h2
  have hr1 : (↑(L/d:ℕ):ℝ) ≤ f L := by exact_mod_cast h1
  have hr2 : (f L:ℝ) ≤ (↑(L/d:ℕ):ℝ) + 1 := by exact_mod_cast h2
  have hr3 : (↑(L/d:ℕ):ℝ) ≤ (L:ℝ)/d := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self _ _
  have hr4 : (L:ℝ)/d ≤ (↑(L/d:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast hh.le
  change |(f L:ℝ) - (L:ℝ)/d| ≤ 1
  rw [abs_le]
  constructor <;> linarith

def discUnit (q m k d : ℕ) (b : ℤ) : ℝ :=
  |(primitiveCount q m (k+1) d b:ℝ) - (usable q m).card * ((m:ℝ)^k / d)|

lemma discUnit_le {q m d : ℕ} (hq : 1 < q) (hm : 2 ≤ m) (hmq : m ≤ q)
    (hc : d.Coprime q) (k : ℕ) (b : ℤ) :
    discUnit q m k d b ≤ ∑ a ∈ usable q m, disc q m k d (nextResidue q d a b) := by
  rw [discUnit,primitive_fibers hq hm hmq hc,Nat.cast_sum,← nsmul_eq_mul,← sum_const,
    ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

lemma usable_full (q : ℕ) : (usable q q).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  apply congrArg Finset.card
  ext x
  simp only [usable,mem_filter,Nat.coprime_comm]

lemma discUnit_self {q d : ℕ} (hq : 1 < q) (hd : 1 ≤ d) (hc : d.Coprime q)
    (k : ℕ) (b : ℤ) : discUnit q q k d b ≤ (q.totient:ℝ) := by
  apply (discUnit_le hq hq le_rfl hc k b).trans
  calc
    _ ≤ ∑ _a ∈ usable q q, (1:ℝ) := by
      refine sum_le_sum fun a _ => ?_
      rw [disc,full_digits hq]
      simpa only [Nat.cast_pow] using count_residue_error hd (nextResidue q d a b) (q^k)
    _ = _ := by simp [usable_full]

theorem unit_distribution {q m : ℕ} (hb : MassBound q m (36/125))
    (hm : 2 ≤ m) (hmq : m ≤ q) (A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ D : ℕ, 1 ≤ D → (D:ℝ) ≤ ((q:ℝ)^k)^((2:ℝ)/3) →
    ∀ b : ℕ → ℤ, ∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime q), discUnit q m k d (b d) ≤
      (usable q m).card * ((m:ℝ)^k/(k:ℝ)^A) := by
  filter_upwards [typeI hb hm hmq A] with k hk D hd hs b
  let T := (Icc 1 D).filter fun d => d.Coprime q
  calc
    _ ≤ ∑ d ∈ T, ∑ a ∈ usable q m, disc q m k d (nextResidue q d a (b d)) :=
      sum_le_sum fun d h => discUnit_le hb.base hm hmq (mem_filter.mp h).2 k (b d)
    _ ≤ ∑ _a ∈ usable q m, ((m:ℝ)^k/(k:ℝ)^A) := by
      rw [sum_comm]
      exact sum_le_sum fun a _ => hk D hd hs (fun d => nextResidue q d a (b d))
    _ = _ := by rw [sum_const,nsmul_eq_mul]

def unitWeight (q m k d : ℕ) (b : ℤ) : ℝ :=
  ∑ n ∈ (range (q^k)).filter (fun n : ℕ => n.Coprime q ∧ (d:ℤ) ∣ (n:ℤ)-b),
    discrepancy q m k n

lemma unitWeight_eq {q m : ℕ} (hq : 1 < q) (k d : ℕ) (b : ℤ) :
    unitWeight q m k d b = (primitiveCount q m k d b:ℝ) -
      density q m k * primitiveCount q q k d b := by
  let S := (range (q^k)).filter (fun n : ℕ => n.Coprime q ∧ (d:ℤ) ∣ (n:ℤ)-b)
  have he : S.filter (fun n => n ∈ digits q m k) =
      (digits q m k).filter (fun n : ℕ => n.Coprime q ∧ (d:ℤ) ∣ (n:ℤ)-b) := by
    ext n
    simp only [S,digits,mem_filter]
    tauto
  unfold unitWeight discrepancy oneWeight indSet
  rw [sum_sub_distrib, sum_boole, he, sum_const, nsmul_eq_mul, mul_one,primitiveCount,
    primitiveCount, full_digits hq, mul_comm (density q m k)]

lemma unitWeight_le {q m d : ℕ} (hq : 1 < q) (hm : 2 ≤ m) (_hmq : m ≤ q)
    (hd : 1 ≤ d) (hc : d.Coprime q) (k : ℕ) (b : ℤ) :
    |unitWeight q m (k+1) d b| ≤ discUnit q m k d b + density q m (k+1)*q.totient := by
  have hdp : 0 ≤ density q m (k+1) := by
    have := localFactor_pos hq hm
    unfold density
    positivity
  have he : density q m (k+1) * ((usable q q).card * ((q:ℝ)^k/d)) =
      (usable q m).card * ((m:ℝ)^k/d) := by
    rw [usable_full]
    have ht := Nat.totient_pos.mpr (by omega : 0 < q)
    unfold density localFactor
    rw [div_pow,pow_succ, pow_succ]
    field_simp
  let M := (usable q m).card * ((m:ℝ)^k/d)
  rw [unitWeight_eq hq]
  refine (abs_sub_le _ M _).trans (add_le_add le_rfl ?_)
  unfold M
  rw [← he,← mul_sub, abs_mul, abs_of_nonneg hdp,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (discUnit_self hq hd hc k b) hdp

lemma unit_mass_error {q m k D : ℕ} (hb : MassBound q m (36/125))
    (hm : 2 ≤ m) (hmq : m ≤ q) (b : ℕ → ℤ) :
    let S := (Icc 1 D).filter (fun d => d.Coprime q)
    ∑ d ∈ S, |unitWeight q m (k+1) d (b d)| ≤
      (∑ d ∈ S, discUnit q m k d (b d)) + (D:ℝ)*(density q m (k+1)*q.totient) := by
  intro S
  have hc : S.card ≤ D := by
    simpa only [Nat.card_Icc, add_tsub_cancel_right] using
      card_le_card (show S ⊆ Icc 1 D from filter_subset _ _)
  have hp := localFactor_pos hb.base hm
  calc
    _ ≤ ∑ d ∈ S, (discUnit q m k d (b d) + density q m (k+1)*q.totient) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hi,hdq⟩ := mem_filter.mp hd
      exact unitWeight_le hb.base hm hmq (mem_Icc.mp hi).1 hdq k _
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      gcongr
      · unfold density; positivity

lemma unit_density_scale {q m : ℕ} (hq : 1 < q) (hm : 2 ≤ m) (k : ℕ) :
    density q m (k+1)*q.totient =
      ((usable q m).card:ℝ)*(m:ℝ)^k / (q:ℝ)^k := by
  have ht := Nat.totient_pos.mpr (by omega : 0 < q)
  unfold density localFactor
  rw [div_pow, pow_succ (m:ℝ),pow_succ (q:ℝ)]
  field_simp

theorem weighted_typeI {q m : ℕ} (hb : MassBound q m (36/125))
    (hm : 2 ≤ m) (hmq : m ≤ q) (A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ D : ℕ, 1 ≤ D → (D:ℝ) ≤ ((q:ℝ)^k)^((2:ℝ)/3) →
    ∀ b : ℕ → ℤ, ∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime q),
      |unitWeight q m (k+1) d (b d)| ≤ (m:ℝ)^(k+1)/(k:ℝ)^A := by
  have hq := hb.base
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hp := Real.one_lt_rpow hq' (by norm_num : (0:ℝ) < 1/3)
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) A hp).bound
    (by norm_num : (0:ℝ)<1/2)
  filter_upwards [unit_distribution hb hm hmq (A+1),hl,eventually_ge_atTop (2:ℕ)] with k h1 h2 hk D hd hsize b
  have hx : 0 < (q:ℝ)^k := by positivity
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (k:ℝ)^A),
    Real.norm_of_nonneg (by positivity : 0 ≤ ((q:ℝ)^((1:ℝ)/3))^k), ← scale_power (q:ℝ)
      (by positivity) k] at h2
  let u := ((usable q m).card:ℝ)
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have hu' : u ≤ m := by
    unfold u
    exact Nat.cast_le.mpr (by simpa [usable] using (card_filter_le (range m) (fun a => a.Coprime q)))
  let M := (m:ℝ)^k
  have hM : 0 ≤ M := by unfold M; positivity
  have h3 : (D:ℝ)*(k:ℝ)^A ≤ 1/2 * (q:ℝ)^k := by
    apply (mul_le_mul hsize h2 (by positivity) (by positivity)).trans_eq
    rw [mul_left_comm, ← Real.rpow_add hx]
    norm_num
  have h4 : (D:ℝ)*(density q m (k+1)*q.totient) ≤ (u*M/2)/(k:ℝ)^A := by
    rw [unit_density_scale hq hm,← mul_div_assoc,div_le_div_iff₀ hx (by positivity)]
    change D * (u*M) * (k:ℝ)^A ≤ u*M/2 * (q:ℝ)^k
    linarith only [mul_le_mul_of_nonneg_right h3 (mul_nonneg hu hM)]
  apply (unit_mass_error hb hm hmq b).trans
  apply (add_le_add (h1 D hd hsize b) h4).trans
  change u * (M/(k:ℝ)^(A+1)) + u*M/2/(k:ℝ)^A ≤ _
  have hh : (2:ℝ) ≤ k := by exact_mod_cast hk
  calc
    _ = (u*M/k + u*M/2)/(k:ℝ)^A := by rw [pow_succ]; field_simp
    _ ≤ (u*M/2 + u*M/2)/(k:ℝ)^A := by
      exact div_le_div_of_nonneg_right (add_le_add_left
        (div_le_div_of_nonneg_left (mul_nonneg hu hM) (by norm_num) hh) _) (by positivity)
    _ ≤ _ := by
      rw [show u*M/2 + u*M/2 = u*M by ring,pow_succ (m:ℝ),mul_comm M]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu' hM) (by positivity)

end
end LargeBaseDigits
