import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612

/-
Derived from goldbach-frontier. Copyright 2026 the authors.
Apache License, Version 2.0; see repository LICENSE.
Source: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Revision: b9a1090c996159da138958e0939535a836e49d63
Files: lean/Goldbach/DigitsSieveAuxSep.lean
Modified by cjz97: local signed-envelope and compatibility arguments; module regrouping
-/


section
namespace Goldbach
namespace DigitsSieve
open Finset
theorem farey_sep (R q h q' h' : ℕ) (hq1 : 1 ≤ q) (hqR : q ≤ R) (hh : h < q)
    (hc : Nat.Coprime h q) (hq1' : 1 ≤ q') (hqR' : q' ≤ R) (hh' : h' < q')
    (hc' : Nat.Coprime h' q') (hne : (q, h) ≠ (q', h')) (n : ℤ) :
    (1 : ℝ) / ((R ^ 2 : ℕ) : ℝ) ≤ |(h : ℝ) / q - (h' : ℝ) / q' - n| := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  have hqne : (q : ℝ) ≠ 0 := hq0.ne'
  have hqne' : (q' : ℝ) ≠ 0 := hq0'.ne'
  have hm : (h : ℝ) / q - (h' : ℝ) / q' - n =
      ((((h : ℤ) * q' - h' * q - n * q * q' : ℤ)) : ℝ) / ((q : ℝ) * q') := by
    push_cast
    field_simp
  have hmne : (((h : ℤ) * q' - h' * q - n * q * q' : ℤ)) ≠ 0 := by
    intro hm0
    have hd1 : (q : ℤ) ∣ (q' : ℤ) := by
      have h1 : (q : ℤ) ∣ (h : ℤ) * q' := ⟨h' + n * q', by linear_combination hm0⟩
      exact (Nat.isCoprime_iff_coprime.mpr hc).symm.dvd_of_dvd_mul_left h1
    have hd2 : (q' : ℤ) ∣ (q : ℤ) := by
      have h1 : (q' : ℤ) ∣ (h' : ℤ) * q := ⟨h - n * q, by linear_combination (-1 : ℤ) * hm0⟩
      exact (Nat.isCoprime_iff_coprime.mpr hc').symm.dvd_of_dvd_mul_left h1
    have hqq : q = q' :=
      Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hd1) (Int.natCast_dvd_natCast.mp hd2)
    subst hqq
    have hq0z : (0 : ℤ) < q := by exact_mod_cast hq1
    have h3 : (q : ℤ) * ((h : ℤ) - h' - n * q) = 0 := by linear_combination hm0
    have h4 : (h : ℤ) - h' = n * q := by
      rcases mul_eq_zero.1 h3 with h0 | h0
      · omega
      · linarith
    have hhz : (h : ℤ) < q := by exact_mod_cast hh
    have hhz' : (h' : ℤ) < q := by exact_mod_cast hh'
    have hn : n = 0 := by
      by_contra hn0
      rcases lt_or_gt_of_ne hn0 with hn | hn
      · nlinarith [Int.natCast_nonneg h, Int.natCast_nonneg h']
      · nlinarith [Int.natCast_nonneg h, Int.natCast_nonneg h']
    subst hn
    have h5 : h = h' := by omega
    exact hne (by rw [h5])
  rw [hm, abs_div, abs_of_pos (mul_pos hq0 hq0')]
  have h1 : (1 : ℝ) ≤ |((((h : ℤ) * q' - h' * q - n * q * q' : ℤ)) : ℝ)| := by
    have := Int.one_le_abs hmne
    exact_mod_cast this
  have h2 : (q : ℝ) * q' ≤ ((R ^ 2 : ℕ) : ℝ) := by
    push_cast
    rw [sq]
    exact mul_le_mul (by exact_mod_cast hqR) (by exact_mod_cast hqR') hq0'.le (by positivity)
  calc (1 : ℝ) / ((R ^ 2 : ℕ) : ℝ) ≤ 1 / ((q : ℝ) * q') :=
        one_div_le_one_div_of_le (mul_pos hq0 hq0') h2
    _ ≤ _ := by gcongr
end DigitsSieve
end Goldbach
end

section
namespace Goldbach.DigitsSieve
open Finset
open scoped Classical
noncomputable section
def env (N : ℕ) (β : ℝ) : ℝ :=
  ‖∑ j ∈ range N, Goldbach.e ((j : ℝ) * β)‖ / (N : ℝ)
lemma env_nonneg (N : ℕ) (β : ℝ) : 0 ≤ env N β :=
  div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
lemma norm_dirichlet_le (N : ℕ) (hN : 0 < N) (β : ℝ) :
    ‖∑ j ∈ range N, Goldbach.e ((j : ℝ) * β)‖ ≤ (N : ℝ) * env N β := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  rw [env, mul_comm (N : ℝ), div_mul_cancel₀ _ hn]
private lemma cap_one (N : ℕ) (hn : 0 < (N : ℝ)) (β : ℝ) : env N β ≤ 1 := by
  rw [env, div_le_iff₀ hn, one_mul]
  refine (norm_sum_le _ _).trans ?_
  simp [ModelMajor.norm_e]
private lemma cap_dist (M N : ℕ) (hm : 0 < (M : ℝ)) (hmn : (M : ℝ) ≤ N) (β : ℝ) :
    env N β * (2 * (|β - (round β : ℝ)| * (M : ℝ))) ≤ 1 := by
  have hn := hm.trans_le hmn
  rcases (abs_nonneg (β - (round β : ℝ))).eq_or_lt with hz | hp
  · simp [← hz]
  have hg : ‖∑ j ∈ range N, Goldbach.e ((j : ℝ) * β)‖ ≤
      1 / (2 * |β - (round β : ℝ)|) := by
    simpa only [Goldbach.e, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, mul_assoc] using
      goldbach_geometric_sum_le_inv_twice_round_distance β N hp
  have hg' := (le_div_iff₀ (by positivity : 0 < 2 * |β - (round β : ℝ)|)).mp hg
  rw [env, div_mul_eq_mul_div, div_le_iff₀ hn, one_mul, ← mul_assoc (2 : ℝ), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hg' hm.le).trans (by rwa [one_mul])
private lemma side_sum {ι : Type} (s : Finset ι) (M : ℕ) (d v : ι → ℝ)
    (hd : ∀ i ∈ s, 0 ≤ d i ∧ d i ≤ M)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |d i - d j|)
    (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 1 ∧ v i * (2 * d i) ≤ 1) :
    ∑ i ∈ s, v i ≤ 1 + (1 + Real.log (M : ℝ)) / 2 := by
  let k (i : ι) := ⌊d i⌋₊
  let w (j : ℕ) : ℝ := if j = 0 then 1 else (j : ℝ)⁻¹ / 2
  let t := insert 0 (Icc 1 M)
  have hlow (i) (hi : i ∈ s) : (k i : ℝ) ≤ d i := Nat.floor_le (hd i hi).1
  have hupp (i) : d i < (k i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hI : Set.InjOn k (s : Set ι) := by
    intro i hi j hj he
    by_contra hne
    have h := hsep i hi j hj hne
    have h₁ := hlow i hi
    have h₂ := hupp i
    rw [he] at h₁ h₂
    exact (not_lt_of_ge h) (abs_lt.mpr ⟨by linarith [hupp j], by linarith [hlow j hj]⟩)
  have ht : s.image k ⊆ t := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    apply mem_insert.mpr
    have hki : k i ≤ M := by exact_mod_cast (hlow i hi).trans (hd i hi).2
    by_cases h : k i = 0
    · exact Or.inl h
    · exact Or.inr (mem_Icc.mpr ⟨Nat.pos_of_ne_zero h, hki⟩)
  have hvw (i) (hi : i ∈ s) : v i ≤ w (k i) := by
    obtain ⟨hv0,hv1,hv2⟩ := hv i hi
    dsimp [w]
    split_ifs with h
    · exact hv1
    · have hk : 0 < (k i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      rw [← one_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hk]
      nlinarith only [mul_le_mul_of_nonneg_left (hlow i hi) hv0, hv2]
  have hn (j : ℕ) : 0 ≤ w j := by unfold w; split_ifs <;> positivity
  refine (sum_le_sum_of_injOn k hI ht hvw (fun j _ _ => hn j)).trans ?_
  have hw : ∑ j ∈ Icc 1 M, w j = (∑ j ∈ Icc 1 M, (j : ℝ)⁻¹) / 2 := by
    rw [sum_div]
    refine sum_congr rfl fun j hj => ?_
    exact if_neg (Nat.ne_of_gt (show 0 < j from (mem_Icc.mp hj).1))
  unfold t
  rw [sum_insert (by simp), hw, show w 0 = 1 by simp [w]]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (ModelCount.harm_le M) (by norm_num))
lemma farey_count {ι : Type} (s : Finset ι) (f : ι → ℝ) (M : ℕ) (hM : 1 ≤ M)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ n : ℤ, 1 / (M : ℝ) ≤ |f i - f j - n|)
    (α : ℝ) (N : ℕ) (hMN : (M : ℝ) ≤ N) :
    ∑ i ∈ s, env N (f i - α) ≤ 3 + Real.log (M : ℝ) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M from hM)
  let z i := f i - α
  let r i := z i - (round (z i) : ℝ)
  let d i := |r i| * (M : ℝ)
  let v i := env N (z i)
  have side (u : Finset ι) (hu : u ⊆ s)
      (same : ∀ i ∈ u, ∀ j ∈ u, abs (|r i| - |r j|) = |r i - r j|) :
      ∑ i ∈ u, v i ≤ 1 + (1 + Real.log (M : ℝ)) / 2 := by
    apply side_sum u M d v
    · intro i _
      have hb : |r i| ≤ 1 := (abs_sub_round (z i)).trans (by norm_num)
      exact ⟨mul_nonneg (abs_nonneg _) hm.le, (mul_le_mul_of_nonneg_right hb hm.le).trans (by simp)⟩
    · intro i hi j hj hij
      have hb := hs i (hu hi) j (hu hj) hij (round (z i) - round (z j))
      have hz : f i - f j - ((round (z i) - round (z j) : ℤ) : ℝ) = r i - r j := by
        rw [Int.cast_sub]; dsimp [r,z]; ring
      rw [hz, div_le_iff₀ hm] at hb
      dsimp only [d]
      rw [← sub_mul, abs_mul, abs_of_pos hm, same i hi j hj]
      exact hb
    · exact fun i _ => ⟨env_nonneg _ _, cap_one N (hm.trans_le hMN) _, cap_dist M N hm hMN _⟩
  have hpos := side (s.filter (fun i => 0 ≤ r i)) (filter_subset _ _) (by
    intro i hi j hj
    rw [abs_of_nonneg (mem_filter.mp hi).2, abs_of_nonneg (mem_filter.mp hj).2])
  have hneg := side (s.filter (fun i => ¬ 0 ≤ r i)) (filter_subset _ _) (by
    intro i hi j hj
    rw [abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2), abs_of_neg (lt_of_not_ge (mem_filter.mp hj).2),
      neg_sub_neg, abs_sub_comm])
  change ∑ i ∈ s, v i ≤ _
  rw [← sum_filter_add_sum_filter_not s (fun i => 0 ≤ r i)]
  linarith only [hpos,hneg]
end
end Goldbach.DigitsSieve
end

section
namespace Goldbach.Linnik4Model
open Finset ArithmeticFunction ModelCount
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
lemma dg_model_ramanujan_of (R m : ℕ) :
    modelR R m = ∑ q ∈ Icc 1 R,
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) * ModelCount.ram q m := by
  calc
    modelR R m = ∑ d ∈ Icc 1 R, ∑ q ∈ d.divisors,
        modelWeight R d / (d : ℝ) * ModelCount.ram q m := by
      unfold modelR
      rw [sum_filter]
      refine sum_congr rfl fun d hd => ?_
      have hd1 : 0 < d := (mem_Icc.mp hd).1
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd1.ne'
      rw [← mul_sum, ModelCount.sum_ram_divisors m d hd1]
      by_cases h : d ∣ m
      · rw [if_pos h, if_pos h, div_mul_cancel₀ _ hd0]
      · rw [if_neg h, if_neg h, mul_zero]
    _ = ∑ q ∈ Icc 1 R, ∑ d ∈ (Icc 1 R).filter (fun d => q ∣ d),
        modelWeight R d / (d : ℝ) * ModelCount.ram q m := by
      refine sum_comm' (h := ?_)
      intro d q
      simp only [mem_filter, Nat.mem_divisors, mem_Icc]
      constructor
      · rintro ⟨⟨hd, hdR⟩, hqd, _⟩
        exact ⟨⟨⟨hd, hdR⟩, hqd⟩, Nat.pos_of_dvd_of_pos hqd hd, (Nat.le_of_dvd hd hqd).trans hdR⟩
      · rintro ⟨⟨⟨hd, hdR⟩, hqd⟩, _⟩
        exact ⟨⟨hd, hdR⟩, hqd, Nat.ne_of_gt (show 0 < d from hd)⟩
    _ = _ := by
      refine sum_congr rfl fun q hq => ?_
      rw [← sum_mul, ModelCount.weight_key R q hq]
private lemma ram_mul_of_coprime (res : ℕ) {d t : ℕ} (hdt : d.Coprime t) :
    ram (d * t) res = ram d res * ram t res := by
  let hit : ArithmeticFunction ℤ := ⟨fun n => if n ∣ res then (n : ℤ) else 0, by simp⟩
  have hh : hit.IsMultiplicative := by
    refine ⟨by simp [hit], ?_⟩
    intro m n hmn
    have hdiv : m * n ∣ res ↔ m ∣ res ∧ n ∣ res :=
      ⟨fun h => ⟨(dvd_mul_right m n).trans h, (dvd_mul_left n m).trans h⟩,
        fun h => hmn.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases hm : m ∣ res <;> by_cases hn : n ∣ res <;> simp [hit, hdiv, hm, hn]
  have hram (q : ℕ) : ram q res = (((μ * hit) q : ℤ) : ℝ) := by
    rw [ram, ArithmeticFunction.mul_apply, Int.cast_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [hit, ArithmeticFunction.coe_mk, Int.cast_mul]
    split_ifs <;> simp
  rw [hram (d * t), (isMultiplicative_moebius.mul hh).map_mul_of_coprime hdt,
    Int.cast_mul, ← hram d, ← hram t]
private lemma realRam_as_phase (m : ℕ) (q : ℕ) : 0 < q →
    (ModelCount.ram q m : ℂ) = GoldbachExplicitModeledMajor.ram q m := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => intro h; omega
  | prime_pow p j hp =>
    intro _
    cases j with
    | zero =>
      have hone : ModelCount.ram 1 m = 1 := by
        simpa using ModelCount.sum_ram_divisors m 1 Nat.one_pos
      rw [pow_zero, hone, GoldbachExplicitModeledMajor.ram_one, Complex.ofReal_one]
    | succ k =>
      have hi := ModelCount.sum_ram_divisors m (p ^ (k+1)) (pow_pos hp.pos _)
      have lo := ModelCount.sum_ram_divisors m (p ^ k) (pow_pos hp.pos _)
      rw [Nat.sum_divisors_prime_pow hp, sum_range_succ] at hi
      rw [Nat.sum_divisors_prime_pow hp] at lo
      rw [lo] at hi
      have hstep : ModelCount.ram (p ^ (k+1)) m =
          (if p ^ (k+1) ∣ m then ((p ^ (k+1) : ℕ) : ℝ) else 0) -
          (if p ^ k ∣ m then ((p ^ k : ℕ) : ℝ) else 0) := by
        exact eq_sub_of_add_eq (by rw [add_comm]; exact hi)
      rw [hstep, GoldbachExplicitModeledMajor.ram_primePower p k m hp]
      split_ifs <;> simp
  | coprime q r hq hr hqr iq ir =>
    intro _
    have hq0 : 0 < q := by omega
    have hr0 : 0 < r := by omega
    rw [ram_mul_of_coprime m hqr, Complex.ofReal_mul, iq hq0, ir hr0,
      GoldbachExplicitModeledMajor.ram_mul hq0 hr0 hqr]
lemma dg_kluyver_of (q m : ℕ) (hq : 0 < q) :
    (ModelCount.ram q m : ℂ) =
      ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), e ((m : ℝ) * b / q) := by
  rw [realRam_as_phase m q hq, GoldbachExplicitModeledMajor.ram]
  refine sum_congr rfl fun b _ => ?_
  unfold GoldbachExplicitModeledMajor.phase Goldbach.e
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_natCast]
end
end Goldbach.Linnik4Model
end

section
namespace Goldbach
open Finset Filter Linnik
 theorem lk_prime_powers_of (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ mangoldtCount N 4 - primeCount N 4 ∧
      mangoldtCount N 4 - primeCount N 4 ≤
        (ell N : ℝ)^4 * 4 * Real.sqrt N * Real.log N ^ 2 := by
  have key := fun t : Fin 4 → Fin (ell N) =>
    LinnikAssembly.goldbachR_sub_primeWeight (n := N - powSum t) hN (Nat.sub_le _ _)
  unfold mangoldtCount primeCount tuples
  rw [← sum_sub_distrib]
  refine ⟨sum_nonneg fun t _ => (key t).1, ?_⟩
  calc ∑ t : Fin 4 → Fin (ell N),
      (goldbachR (N - powSum t) - primeWeight (N - powSum t))
      ≤ ∑ _t : Fin 4 → Fin (ell N), 4 * Real.sqrt N * Real.log N ^ 2 :=
        sum_le_sum fun t _ => (key t).2
    _ = (ell N : ℝ)^4 * 4 * Real.sqrt N * Real.log N ^ 2 := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
end Goldbach
end
