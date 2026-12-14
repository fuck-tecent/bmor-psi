import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Polynomial

namespace AdlemanHB

private noncomputable def unitPoly (k : ℕ) : ℤ[X] := X ^ k - 1
private noncomputable def shiftPoly (k : ℕ) : ℤ[X] := (X + 1) ^ k - 1

noncomputable def wendt (k : ℕ) : ℤ := (unitPoly k).resultant (shiftPoly k) k k

private theorem pow_k {p q k : ℕ} [Fact q.Prime] (hq : q = k * p + 1)
    {a : ZMod q} (ha : a ≠ 0) : (a ^ p) ^ k = 1 := by
  rw [← pow_mul, Nat.mul_comm p k, show k * p = q - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one ha

theorem exponent_not_power {p q k : ℕ} [Fact q.Prime] (hq : q = k * p + 1)
    (hk : Even k) (hgood : ¬ (q : ℤ) ∣ (k : ℤ) ^ k - 1) (x : ZMod q) :
    x ^ p ≠ (p : ZMod q) := by
  intro hx
  have hkp : (k : ZMod q) * (p : ZMod q) = -1 := by
    have h : (k : ZMod q) * (p : ZMod q) + 1 = 0 := by
      rw [← Nat.cast_mul, ← Nat.cast_add_one, ← hq, ZMod.natCast_self]
    linear_combination h
  have hp : (p : ZMod q) ≠ 0 := by
    intro hz
    simp [hz] at hkp
  have hpos : 0 < p := by
    by_contra! h
    have : p = 0 := by omega
    simp [this] at hp
  have hx0 : x ≠ 0 := by
    intro hz
    rw [hz, zero_pow hpos.ne'] at hx
    exact hp hx.symm
  have hpPow := pow_k hq hx0
  rw [hx] at hpPow
  have hh := congrArg (fun v : ZMod q => v ^ k) hkp
  change ((k : ZMod q) * (p : ZMod q)) ^ k = (-1 : ZMod q) ^ k at hh
  rw [mul_pow, hpPow, mul_one, hk.neg_one_pow] at hh
  apply hgood
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  exact sub_eq_zero.mpr hh

private theorem natDegree_shift {K : Type*} [Field K] {k : ℕ} (hk : 0 < k) :
    (((X + 1 : K[X]) ^ k - 1).natDegree) = k := by
  have hd : ((X + 1 : K[X]) ^ k).natDegree = k := by
    simp
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [hd, hk]), hd]

theorem no_consecutive {p q k : ℕ} [Fact q.Prime] (hk : 0 < k) (hq : q = k*p+1)
    (hgood : ¬ (q : ℤ) ∣ wendt k) (x y : ZMod q) (hx : x ≠ 0) (hy : y ≠ 0) :
    x ^ p ≠ 1 + y ^ p := by
  intro he
  let f : (ZMod q)[X] := X ^ k - 1
  let g : (ZMod q)[X] := (X + 1) ^ k - 1
  have hf : f.natDegree = k := by simpa [f] using (natDegree_X_pow_sub_C (n := k) (1 : ZMod q))
  have hg : g.natDegree = k := natDegree_shift hk
  have hnc : ¬ IsCoprime f g := by
    rintro ⟨a, b, hab⟩
    have h := congrArg (Polynomial.eval (y^p)) hab
    have h₁ : f.eval (y ^ p) = 0 := by simp [f, pow_k hq hy]
    have h₂ : g.eval (y ^ p) = 0 := by simp [g, add_comm (y^p), ← he, pow_k hq hx]
    simp [h₁,h₂] at h
  have hres := Polynomial.resultant_eq_zero_iff.mpr
    (show (f ≠ 0 ∨ g ≠ 0) ∧ ¬ IsCoprime f g from
      ⟨Or.inl (ne_zero_of_natDegree_gt (hf.symm ▸ hk)), hnc⟩)
  change f.resultant g f.natDegree g.natDegree = 0 at hres
  rw [hf, hg] at hres
  apply hgood
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change (Int.castRingHom (ZMod q)) ((unitPoly k).resultant (shiftPoly k) k k) = 0
  let φ := Int.castRingHom (ZMod q)
  have hm₁ : (unitPoly k).map φ = f := by
    unfold unitPoly f
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  have hm₂ : (shiftPoly k).map φ = g := by
    unfold shiftPoly g
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
  change φ ((unitPoly k).resultant (shiftPoly k) k k) = 0
  rw [← Polynomial.resultant_map_map, hm₁, hm₂]
  exact hres

private theorem norm_eq_one {k : ℕ} (hk : 0 < k) (z : ℂ) (h : z ^ k = 1) : ‖z‖ = 1 := by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg z) hk.ne').mp
  rw [← norm_pow, h, norm_one]

private theorem distinct_roots {k : ℕ} (hk : 0 < k) (h3 : ¬ 3 ∣ k)
    (z : ℂ) (hz : z ^ k = 1) : (z + 1) ^ k ≠ 1 := by
  intro ht
  have ha : z * (star z) = 1 := by
    simpa [norm_eq_one hk z hz] using Complex.mul_conj' z
  have hb : (z + 1) * (star z + 1) = 1 := by
    simpa [norm_eq_one hk (z+1) ht] using Complex.mul_conj' (z+1)
  have hc : z + star z + 1 = 0 := by linear_combination hb - ha
  have hcycl : z^2 + z + 1 = 0 := by linear_combination z * hc - ha
  have hcube : z^3 = 1 := by linear_combination (z-1)*hcycl
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hcube) with h|h
  · rw [orderOf_eq_one_iff.mp h] at hcycl
    norm_num at hcycl
  · exact h3 (h ▸ orderOf_dvd_of_pow_eq_one hz)

private theorem product_bound (s : Multiset ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ z ∈ s, ‖z‖ ≤ B) : ‖s.prod‖ ≤ B ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (hb _ (Multiset.mem_cons_self ..))
      (ih (fun z hz => hb z (Multiset.mem_cons_of_mem hz))) (norm_nonneg _) hB

theorem wendt_bounds {k : ℕ} (hk : 0 < k) (h3 : ¬ 3 ∣ k) :
    wendt k ≠ 0 ∧ (wendt k).natAbs ≤ (2 ^ k + 1) ^ k := by
  let f : ℂ[X] := X ^ k - 1
  let g : ℂ[X] := (X + 1) ^ k - 1
  have hf : f.natDegree = k := by simpa [f] using (natDegree_X_pow_sub_C (n := k) (1 : ℂ))
  have hmon : f.Monic := by simpa [f] using (monic_X_pow_sub_C (1 : ℂ) hk.ne')
  have hg : g.natDegree = k := natDegree_shift hk
  have hroots (z : ℂ) (hz : z ∈ f.roots) : z ^ k = 1 := by
    have hv := (Polynomial.mem_roots hmon.ne_zero).mp hz
    apply sub_eq_zero.mp; simpa [Polynomial.IsRoot, f] using hv
  have hval (z : ℂ) : g.eval z = (z + 1) ^ k - 1 := by simp [g]
  let φ := Int.castRingHom ℂ
  have hm₁ : (unitPoly k).map φ = f := by unfold unitPoly f; rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  have hm₂ : (shiftPoly k).map φ = g := by unfold shiftPoly g; rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
  have hprod : (wendt k : ℂ) = (f.roots.map g.eval).prod := by
    change φ ((unitPoly k).resultant (shiftPoly k) k k) = _
    rw [← Polynomial.resultant_map_map, hm₁, hm₂]
    simpa only [hf, hmon.leadingCoeff, one_pow, one_mul] using
      f.resultant_eq_prod_eval g k hg.le (IsAlgClosed.splits f)
  constructor
  · intro h
    rw [h, Int.cast_zero] at hprod
    obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp ((Multiset.prod_eq_zero_iff).mp hprod.symm)
    exact distinct_roots hk h3 z (hroots z hz) (sub_eq_zero.mp ((hval z).symm.trans he))
  · have hb : ∀ w ∈ f.roots.map g.eval, ‖w‖ ≤ (2 : ℝ)^k + 1 := by
      intro w hw
      obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hw
      rw [hval]
      calc
        _ ≤ ‖(z+1)^k‖ + ‖(1:ℂ)‖ := norm_sub_le ..
        _ ≤ (2:ℝ)^k + 1 := by
          rw [norm_pow, norm_one]
          gcongr
          have ht := norm_add_le z (1:ℂ)
          rw [norm_eq_one hk z (hroots z hz), norm_one] at ht
          linarith
    have h := product_bound _ _ (by positivity) hb
    rw [← hprod, Multiset.card_map, ← (IsAlgClosed.splits f).natDegree_eq_card_roots, hf] at h
    exact_mod_cast (show ((wendt k).natAbs : ℝ) ≤ ((2:ℝ)^k + 1)^k by simpa using h)

noncomputable def exceptions (k : ℕ) : Finset ℕ :=
  ((k ^ k - 1) * (wendt k).natAbs).primeFactors

theorem exceptions_card {k : ℕ} (hk : 2 ≤ k) (h3 : ¬ 3 ∣ k) :
    (exceptions k).card ≤ 3*k^2 := by
  classical
  obtain ⟨hn,hsize⟩ := wendt_bounds (by omega : 0 < k) h3
  have hkpow : 1 < k ^ k := one_lt_pow₀ (by omega) (by omega)
  let D := (k ^ k - 1) * (wendt k).natAbs
  have hD : 0 < D := Nat.mul_pos (by omega) (Int.natAbs_pos.mpr hn)
  have hlow : 2 ^ D.primeFactors.card ≤ D := calc
    _ = ∏ _p ∈ D.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ D.primeFactors, p :=
      Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ D := Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D)
  have hu : 2^k + 1 ≤ 2^(k+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos k
    omega
  have hhi : D ≤ 2 ^ (3*k^2) := calc
    _ ≤ (2 ^ k) ^ k * (2 ^ (k+1)) ^ k :=
      Nat.mul_le_mul ((Nat.sub_le ..).trans (Nat.pow_le_pow_left k.lt_two_pow_self.le _))
        (hsize.trans (Nat.pow_le_pow_left hu _))
    _ = 2 ^ (k*k + (k+1)*k) := by rw [← pow_mul, ← pow_mul, pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hlow.trans hhi)

theorem valid_exponent {k q : ℕ} (hk : 2 ≤ k) (h3 : ¬ 3 ∣ k) (hq : q.Prime)
    (hg : q ∉ exceptions k) : (¬ (q : ℤ) ∣ (k : ℤ)^k - 1) ∧ ¬ (q : ℤ) ∣ wendt k := by
  have hn := (wendt_bounds (by omega : 0 < k) h3).1
  have hkpow : 1 < k ^ k := one_lt_pow₀ (by omega) (by omega)
  have hD : (k^k-1) * (wendt k).natAbs ≠ 0 :=
    Nat.mul_ne_zero (by omega) (Int.natAbs_ne_zero.mpr hn)
  have hnd : ¬ q ∣ (k^k-1) * (wendt k).natAbs := fun hd =>
    hg (Nat.mem_primeFactors.mpr ⟨hq, hd, hD⟩)
  constructor
  · intro h
    have he : ((k^k-1 : ℕ) : ℤ) = (k:ℤ)^k - 1 := by push_cast [Nat.cast_sub hkpow.le]; rfl
    rw [← he] at h
    exact hnd (dvd_mul_of_dvd_left (by exact_mod_cast h) _)
  · intro h
    exact hnd (dvd_mul_of_dvd_right ((Int.natAbs_dvd_natAbs.mpr h) : q ∣ (wendt k).natAbs) _)

end AdlemanHB
