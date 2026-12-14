import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauDefs
import Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion

/-!
A triple-count formula for the third divisor function, and passage
from pairwise uniformity over the unit classes to the exact average.
All the identities hold including modulus one.
-/

noncomputable section
open Finset

namespace Dwork.Tau

def BoxSaving (θ σ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X q u U v V w W : ℕ, 2 ≤ X → 2 ≤ q →
    (q : ℝ) ≤ (X : ℝ) ^ θ → U * V * W ≤ X →
    ∀ a b : ℕ, a.Coprime q → b.Coprime q →
      |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤
        C * ((X : ℝ) / q) * (X : ℝ) ^ (-σ)

def APCount (X q a : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => n % q = a % q), (tau3 n : ℝ)

def APSaving (θ δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X q a : ℕ, 2 ≤ X → 1 ≤ q → a.Coprime q →
    (q : ℝ) ≤ (X : ℝ) ^ θ →
      |APCount X q a - (1 / (q.totient : ℝ)) *
        (∑ n ∈ (Icc 1 X).filter (fun n : ℕ => n.Coprime q), (tau3 n : ℝ))| ≤
        C * ((X : ℝ) / q) * (X : ℝ) ^ (-δ)

private def triples (B : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Ioc 0 B ×ˢ (Ioc 0 B ×ˢ Ioc 0 B)

private def value (t : ℕ × ℕ × ℕ) : ℕ := t.1 * t.2.1 * t.2.2

private lemma tau3_eq_card {n B : ℕ} (hn : 0 < n) (hb : n ≤ B) :
    tau3 n = ((triples B).filter (fun t => value t = n)).card := by
  unfold tau3
  rw [← card_sigma (σ := fun _ : ℕ => ℕ)]
  refine card_nbij' (fun p => (p.snd, p.fst / p.snd, n / p.fst))
    (fun t => ⟨t.1 * t.2.1, t.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨d, x⟩ ht
    obtain ⟨hd, hx⟩ := mem_sigma.mp ht
    change d ∈ n.divisors at hd
    change x ∈ d.divisors at hx
    have hd0 := Nat.pos_of_mem_divisors hd
    have hx0 := Nat.pos_of_mem_divisors hx
    have hd' := (Nat.mem_divisors.mp hd).1
    have hx' := (Nat.mem_divisors.mp hx).1
    have hdn := Nat.le_of_dvd hn hd'
    have hxd := Nat.le_of_dvd hd0 hx'
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hx0, hxd.trans (hdn.trans hb)⟩,
      mem_product.mpr ⟨mem_Ioc.mpr ⟨Nat.div_pos hxd hx0,
        (Nat.div_le_self _ _).trans (hdn.trans hb)⟩, mem_Ioc.mpr
          ⟨Nat.div_pos hdn hd0, (Nat.div_le_self _ _).trans hb⟩⟩⟩, ?_⟩
    change x * (d / x) * (n / d) = n
    rw [Nat.mul_div_cancel' hx', Nat.mul_div_cancel' hd']
  · rintro ⟨x,y,z⟩ ht
    change (x, y, z) ∈ (triples B).filter (fun t => value t = n) at ht
    obtain ⟨h,he⟩ := mem_filter.mp ht
    have hx : 0 < x := (mem_Ioc.mp (mem_product.mp h).1).1
    have hy : 0 < y := (mem_Ioc.mp (mem_product.mp (mem_product.mp h).2).1).1
    change x * y * z = n at he
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨⟨z, he.symm⟩, hn.ne'⟩,
      Nat.mem_divisors.mpr ⟨⟨y, rfl⟩, (Nat.mul_pos hx hy).ne'⟩⟩
  · rintro ⟨d, x⟩ ht
    have hx : x ∣ d := (Nat.mem_divisors.mp (mem_sigma.mp ht).2).1
    change (⟨x * (d / x), x⟩ : Σ _ : ℕ, ℕ) = ⟨d, x⟩
    rw [Nat.mul_div_cancel' hx]
  · rintro ⟨x,y,z⟩ ht
    change (x, y, z) ∈ (triples B).filter (fun t => value t = n) at ht
    obtain ⟨h,he⟩ := mem_filter.mp ht
    have hx : 0 < x := (mem_Ioc.mp (mem_product.mp h).1).1
    have hy : 0 < y := (mem_Ioc.mp (mem_product.mp (mem_product.mp h).2).1).1
    change x * y * z = n at he
    change (x, x * y / x, n / (x * y)) = (x,y,z)
    rw [Nat.mul_div_cancel_left _ hx, ← he, Nat.mul_div_cancel_left _ (Nat.mul_pos hx hy)]

/-- Triple count for any set of positive integers bounded by the side of the cube. -/
theorem sum_tau3_eq {B : ℕ} {S : Finset ℕ} (h : ∀ n ∈ S, 0 < n ∧ n ≤ B) :
    (∑ n ∈ S, (tau3 n : ℝ)) =
      ∑ x ∈ Ioc 0 B, ∑ y ∈ Ioc 0 B, ∑ z ∈ Ioc 0 B,
        if x * y * z ∈ S then (1 : ℝ) else 0 := by
  calc
    _ = ∑ n ∈ S, (((triples B).filter (fun t => value t = n)).card : ℝ) :=
      sum_congr rfl fun n hn => congrArg Nat.cast (tau3_eq_card (h n hn).1 (h n hn).2)
    _ = (((triples B).filter (fun t => value t ∈ S)).card : ℝ) := by
      rw [← sum_card_fiberwise_eq_card_filter, Nat.cast_sum]
    _ = ∑ t ∈ triples B, if value t ∈ S then (1 : ℝ) else 0 := by
      rw [← sum_filter]
      simp
    _ = _ := by
      simp only [triples, sum_product, value]
      rfl

theorem tau3_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n : ℕ, 1 ≤ n → (tau3 n : ℝ) ≤ D * (n : ℝ) ^ ε := by
  obtain ⟨C,hC,hd⟩ := InverseCompletion.farey_divisors_card_le_rpow (ε / 2) (by positivity)
  refine ⟨C * C, one_le_mul_of_one_le_of_one_le hC hC, ?_⟩
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold tau3
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ n.divisors, C * (n : ℝ) ^ (ε / 2) := by
      refine sum_le_sum fun d h => (hd d (Nat.pos_of_mem_divisors h)).trans ?_
      have := Nat.le_of_dvd hn (Nat.mem_divisors.mp h).1
      gcongr
    _ ≤ C * (n : ℝ) ^ (ε / 2) * (C * (n : ℝ) ^ (ε / 2)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hd n hn) (by positivity)
    _ = _ := by
      rw [mul_mul_mul_comm, ← Real.rpow_add hn', add_halves]

private def units (q : ℕ) : Finset ℕ :=
  (range q).filter (fun a : ℕ => q.Coprime a)

private lemma mem_units {q : ℕ} (hq : 0 < q) (n : ℕ) :
    n % q ∈ units q ↔ n.Coprime q := by
  rw [units, mem_filter, mem_range, and_iff_right (Nat.mod_lt n hq), Nat.coprime_comm,
      Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm q n]

theorem sum_units_eq {q : ℕ} (hq : 0 < q) (X : ℕ) :
    (∑ b ∈ (range q).filter (fun b : ℕ => q.Coprime b), APCount X q b) =
      ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => n.Coprime q), (tau3 n : ℝ) := by
  change (∑ b ∈ units q, APCount X q b) = _
  have h (b : ℕ) (hb : b ∈ units q) :
      APCount X q b = ∑ n ∈ Icc 1 X, if n % q = b then (tau3 n : ℝ) else 0 := by
    rw [APCount, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1), sum_filter]
  rw [sum_congr rfl h, sum_comm, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_ite_eq (units q) (n % q) (fun _ => (tau3 n : ℝ))]
  exact if_congr (mem_units hq n) rfl rfl

theorem error_of_classes {q X a : ℕ} (hq : 0 < q) {B : ℝ}
    (h : ∀ b : ℕ, b.Coprime q → |APCount X q a - APCount X q b| ≤ B) :
    |APCount X q a - (1 / (q.totient : ℝ)) *
      (∑ n ∈ (Icc 1 X).filter (fun n : ℕ => n.Coprime q), (tau3 n : ℝ))| ≤ B := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hc : (units q).card = q.totient := (Nat.totient_eq_card_coprime q).symm
  have he : APCount X q a - (1 / (q.totient : ℝ)) *
      (∑ n ∈ (Icc 1 X).filter (fun n : ℕ => n.Coprime q), (tau3 n : ℝ)) =
      (∑ b ∈ units q, (APCount X q a - APCount X q b)) / q.totient := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hc, ← sum_units_eq hq X]
    unfold units
    field_simp
  rw [he, abs_div, abs_of_pos hφ, div_le_iff₀ hφ]
  calc
    _ ≤ ∑ b ∈ units q, |APCount X q a - APCount X q b| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ units q, B := sum_le_sum fun b hb => h b (mem_filter.mp hb).2.symm
    _ = _ := by rw [sum_const, nsmul_eq_mul, hc, mul_comm]

end Dwork.Tau
