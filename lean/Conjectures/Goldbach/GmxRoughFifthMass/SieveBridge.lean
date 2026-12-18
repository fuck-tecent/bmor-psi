import Conjectures.Goldbach.GmxRoughFifthMass.MassTransfer
import Conjectures.Goldbach.GmxRoughFifthMass.SieveCore
import Conjectures.Goldbach.GmxRoughFifthMass.RampBounds

/-! From the GRH character estimate to the first-forbidden-prime sieve. -/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Sieve
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

def smooth (n m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → p^5 ≤ n
def bases (n : ℕ) := (Ico 1 n).filter (fun b => n < b.minFac^5)
def weight (n b : ℕ) := vonMangoldt b * W ((b:ℝ)/n)
def moduli (n : ℕ) := (Icc 3 n).filter (fun q => q.Prime ∧ q^5 ≤ n)
def residue (n q : ℕ) := if q ∣ n then 1 else n
def bad (n q b : ℕ) := b ≡ residue n q [MOD q]
instance (n q : ℕ) : DecidablePred (bad n q) := fun b => by unfold bad; infer_instance

lemma smooth_coprime {n b m : ℕ} (hm : smooth n m) (hb : n < b.minFac^5) :
    b.Coprime m := by
  apply Nat.coprime_of_dvd
  intro p hp hpb hpm
  exact (not_le_of_gt hb) ((Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hpb) 5).trans
    (hm p hp hpm))

lemma residue_unit {n q : ℕ} (hq : q.Prime) : (residue n q).Coprime q := by
  unfold residue
  split
  · exact Nat.coprime_one_left _
  · rename_i h
    exact (hq.coprime_iff_not_dvd.mpr h).symm

lemma survive {n : ℕ} (he : Even n) :
    ((bases n).filter (fun b => ∀ q ∈ moduli n, ¬bad n q b)) ⊆ sifted n := by
  intro b hb
  obtain ⟨hb,havoid⟩ := mem_filter.mp hb
  obtain ⟨hr,hb⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨hr,hb,?_⟩
  by_cases h1 : n-b = 1
  · exact Or.inl h1
  right
  by_contra! hq
  let q := (n-b).minFac
  have hp : q.Prime := Nat.minFac_prime h1
  have hd : q ∣ n-b := Nat.minFac_dvd _
  have hb' := (mem_Ico.mp hr).2
  have hnq : ¬q ∣ n := by
    intro h
    have hd' : q ∣ b := by simpa only [Nat.sub_sub_self hb'.le] using Nat.dvd_sub h hd
    have hm := Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hd') 5
    exact hb.not_ge (hm.trans hq)
  have hne : q ≠ 2 := by
    intro h
    apply hnq
    rw [h]
    exact even_iff_two_dvd.mp he
  have ht : 3 ≤ q := by have := hp.two_le; omega
  have hle : q ≤ n := (Nat.le_of_dvd (by omega : 0 < n-b) hd).trans (Nat.sub_le _ _)
  apply havoid q (mem_filter.mpr ⟨mem_Icc.mpr ⟨ht,hle⟩,hp,hq⟩)
  rw [bad,residue,ite_eq_right hnq]
  exact (Nat.modEq_iff_dvd' hb'.le).mpr hd

variable {m n : ℕ} [NeZero m]

omit [NeZero m] in
theorem conductor_sum (χ : DirichletCharacter ℂ m) (hm : smooth n m) :
    Source.rough n χ.primitiveCharacter = Source.rough n χ := by
  apply sum_congr rfl
  intro b hb
  have hcop := smooth_coprime hm (mem_filter.mp hb).2
  have h := χ.primitiveCharacter_apply_of_isCoprime (a := (b:ℤ)) (Nat.isCoprime_iff_coprime.mpr hcop)
  simp only [Int.cast_natCast] at h
  rw [Source.term,Source.term,h]

theorem character (χ : DirichletCharacter ℂ m) (hn : 442414 < n) (hm : smooth n m) :
    ‖Source.rough n χ - (if χ = 1 then (n:ℂ) else 0)‖ ≤
      31/10 * √(n:ℝ) * max 1 (log (m:ℝ)) := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h := Ramp.primitive χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hn
  simp only [conductor_sum χ hm,← DirichletCharacter.eq_one_iff_conductor_eq_one] at h
  have hl : log (χ.conductor:ℝ) ≤ log (m:ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero)
      (by exact_mod_cast Nat.le_of_dvd (NeZero.pos m) χ.conductor_dvd_level)
  exact h.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl hl) (by positivity))

lemma initial (hn : 442414 < n) :
    (n:ℝ) - 31/10 * √(n:ℝ) ≤ ∑ b ∈ bases n, weight n b := by
  have h := character (1:DirichletCharacter ℂ 1) hn (by
    intro p hp hd; exact (hp.not_dvd_one hd).elim)
  have he : Source.rough n (1:DirichletCharacter ℂ 1) =
      ((∑ b ∈ bases n, weight n b : ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro b _
    have hu : IsUnit (b:ZMod 1) := (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_one_right _)
    rw [Source.term,MulChar.one_apply hu,mul_one]
    rfl
  rw [he,ite_eq_left rfl, Nat.cast_one,Real.log_one,max_eq_left zero_le_one,mul_one] at h
  have h' := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re,Complex.ofReal_re,Complex.natCast_re,abs_le] at h'
  linarith

lemma weight_nonneg (hn : 442414 < n) {b : ℕ} (hb : b < n) : 0 ≤ weight n b := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact mul_nonneg vonMangoldt_nonneg (W_nonneg ⟨by positivity,(div_le_one hp).mpr
    (by exact_mod_cast hb.le)⟩)

theorem ratio_lower (hn : 442414 < n) (he : Even n)
    (row : ℕ → ℕ → ℝ) (cost : ℕ → ℝ)
    (hrow : ∀ b ∈ bases n, ∀ q ∈ moduli n, bad n q b →
      (∀ p ∈ moduli n, p < q → ¬bad n p b) → row q b = 1)
    (hcost : ∀ q ∈ moduli n, (∑ b ∈ bases n, weight n b * charge (bad n) row q b) ≤ n * cost q) :
    1 - Tail.principal (log n) - (∑ q ∈ moduli n, cost q) ≤ ratio n := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hf : ∀ b ∈ bases n, 0 ≤ weight n b :=
    fun b hb => weight_nonneg hn (mem_Ico.mp (mem_filter.mp hb).1).2
  have hs := lower_sum (moduli n) (bad n) row (bases n) (weight n) hf hrow
  have ht := sum_le_sum_of_subset_of_nonneg (survive he)
    (f := weight n) (fun _ hb _ => weight_nonneg hn (mem_Ico.mp (mem_filter.mp hb).1).2)
  have hx := hs.trans ht
  have hc := sum_le_sum hcost
  rw [← mul_sum] at hc
  have hex : n * exp (-(log n / 2)) = √(n:ℝ) := by
    rw [← Source.half_log (show 0 < n by omega)]
    conv_lhs => lhs; rw [← exp_log hp]
    rw [← exp_add]; congr 1; ring
  rw [ratio,le_div_iff₀ hp]
  change _ ≤ ∑ b ∈ sifted n, weight n b
  unfold Tail.principal
  linarith only [hx,hc,hex,initial hn]

end Conjectures.Goldbach.GmxRoughFifthMass.Sieve
