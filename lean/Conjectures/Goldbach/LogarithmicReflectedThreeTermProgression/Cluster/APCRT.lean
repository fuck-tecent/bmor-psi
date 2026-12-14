import Mathlib

/- Derived from FixedDiameterClusterPowerExceptions.APCRT in the same project. -/

/-!
# Complete periods and incomplete arithmetic progressions

Coprime averaging factors an average of local functions into local averages.
On an interval in a second, coprime residue class, each fibre differs from its
expected size by at most two, independent of the modulus defining the progression.
-/

namespace FixedCluster.Corr

open Finset

private theorem crt_sum_two {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (f g : ℕ → ℝ)
    (hf : ∀ {u v}, u ≡ v [MOD a] → f u = f v)
    (hg : ∀ {u v}, u ≡ v [MOD b] → g u = g v) :
    (∑ n ∈ range (a * b), f n * g n) = (∑ u ∈ range a, f u) * (∑ v ∈ range b, g v) := by
  calc
    _ = ∑ x ∈ range a ×ˢ range b, f x.1 * g x.2 := by
      refine sum_bij (fun n _ => (n % a, n % b)) ?_ ?_ ?_ ?_
      · intro n _
        exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt n ha), mem_range.mpr (Nat.mod_lt n hb)⟩
      · intro u hu v hv h
        have hm : u ≡ v [MOD a * b] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hab).mp
            ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        exact hm.eq_of_lt_of_lt (mem_range.mp hu) (mem_range.mp hv)
      · rintro ⟨u,v⟩ huv
        obtain ⟨hu,hv⟩ := mem_product.mp huv
        let t := Nat.chineseRemainder hab u v
        refine ⟨t, mem_range.mpr (Nat.chineseRemainder_lt_mul hab u v ha.ne' hb.ne'), ?_⟩
        exact Prod.ext (Eq.trans t.prop.1 (Nat.mod_eq_of_lt (mem_range.mp hu)))
          (Eq.trans t.prop.2 (Nat.mod_eq_of_lt (mem_range.mp hv)))
      · intro n _
        exact congrArg₂ (· * ·) (hf (Nat.mod_modEq n a).symm) (hg (Nat.mod_modEq n b).symm)
    _ = _ := by rw [sum_product, sum_mul]; simp only [mul_sum]

/-- Averaging independent local factors over one period. -/
theorem mean_prime_product (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (f : ℕ → ℕ → ℝ) (hf : ∀ p ∈ S, ∀ {u v}, u ≡ v [MOD p] → f p u = f p v) :
    (∑ n ∈ range (∏ p ∈ S, p), ∏ p ∈ S, f p n) / ((∏ p ∈ S, p : ℕ) : ℝ) =
      ∏ p ∈ S, (∑ n ∈ range p, f p n) / (p : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hP := hS p (mem_insert_self p S)
    have hT : ∀ r ∈ S, r.Prime := fun r hr => hS r (mem_insert_of_mem hr)
    have hF : ∀ r ∈ S, ∀ {u v}, u ≡ v [MOD r] → f r u = f r v :=
      fun r hr => hf r (mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ S, r) := by
      refine Nat.coprime_prod_right_iff.mpr fun r hr => (Nat.coprime_primes hP (hT r hr)).mpr ?_
      exact fun e => hp (e.symm ▸ hr)
    have hpos : 0 < ∏ r ∈ S, r := prod_pos fun r hr => (hT r hr).pos
    have hper : ∀ {u v}, u ≡ v [MOD ∏ r ∈ S, r] →
        ∏ r ∈ S, f r u = ∏ r ∈ S, f r v := by
      intro u v huv
      exact prod_congr rfl fun r hr => hF r hr (huv.of_dvd (dvd_prod_of_mem id hr))
    simp only [prod_insert hp, Nat.cast_mul]
    rw [crt_sum_two hP.pos hpos hcop (f p) (fun n => ∏ r ∈ S, f r n)
          (hf p (mem_insert_self p S)) hper, ← ih hT hF, div_mul_div_comm]

/-- Count the elements in any residue class on a natural half-open interval. -/
theorem card_modEq_approx {q : ℕ} (hq : 0 < q) (L U v : ℕ) :
    |(((Ioc L U).filter fun n => n ≡ v [MOD q]).card : ℝ) -
      ((U-L : ℕ) : ℝ) / q| ≤ 1 := by
  by_cases h : L ≤ U
  · have hcard := Nat.Ioc_filter_modEq_card L U hq v
    rw [← Rat.floor_cast (α := ℝ), ← Rat.floor_cast (α := ℝ)
      ((L - (v : ℚ)) / q)] at hcard
    push_cast at hcard
    have hmono : ⌊((L:ℝ)-v)/q⌋ ≤ ⌊((U:ℝ)-v)/q⌋ := by
      apply Int.floor_mono
      gcongr
    rw [max_eq_left (sub_nonneg.mpr hmono)] at hcard
    have hc := congrArg (fun t : ℤ => (t : ℝ)) hcard
    push_cast at hc
    rw [hc, Nat.cast_sub h, show ((U:ℝ)-L)/q = ((U:ℝ)-v)/q - ((L:ℝ)-v)/q by ring]
    apply abs_le.mpr
    constructor <;> linarith [Int.floor_le (((U:ℝ)-v)/q), Int.floor_le (((L:ℝ)-v)/q),
      Int.lt_floor_add_one (((U:ℝ)-v)/q), Int.lt_floor_add_one (((L:ℝ)-v)/q)]
  · simp [Ioc_eq_empty_of_le (le_of_not_ge h), Nat.sub_eq_zero_of_le (le_of_not_ge h)]

theorem card_ap_approx {W b : ℕ} (hb : b < W) (L U : ℕ) :
    |(((Ioc L U).filter fun n => n % W = b).card : ℝ) - ((U-L : ℕ) : ℝ) / W| ≤ 1 := by
  have hh := card_modEq_approx (Nat.zero_le _ |>.trans_lt hb) L U b
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hb] using hh

private theorem fibre_card_approx {W q b : ℕ} (hW : 0 < W) (hq : 0 < q)
    (hc : W.Coprime q) (L U : ℕ) (hb : b < W) {r : ℕ} (hr : r < q) :
    let A := (Ioc L U).filter (fun n => n % W = b)
    |((A.filter fun n => n % q = r).card : ℝ) - (A.card : ℝ) / q| ≤ 2 := by
  let A := (Ioc L U).filter (fun n => n % W = b)
  let t := Nat.chineseRemainder hc b r
  have heq : A.filter (fun n => n % q = r) =
      (Ioc L U).filter (fun n => n ≡ t.val [MOD W * q]) := by
    ext n
    simp only [A, mem_filter, and_assoc]
    refine and_congr_right fun _ => ⟨fun ⟨hn, hn'⟩ => ?_, fun hn => ?_⟩
    · exact Nat.chineseRemainder_modEq_unique hc (show n ≡ b [MOD W] by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt hb]) (show n ≡ r [MOD q] by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr])
    · obtain ⟨hl,hu⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr hn
      exact ⟨Eq.trans (hl.trans t.prop.1) (Nat.mod_eq_of_lt hb),
        Eq.trans (hu.trans t.prop.2) (Nat.mod_eq_of_lt hr)⟩
  have h1 := card_modEq_approx (mul_pos hW hq) L U t.val
  rw [← heq, Nat.cast_mul, ← div_div] at h1
  have h2 : |(((U-L : ℕ) : ℝ) / W) / q - (A.card : ℝ) / q| ≤ 1 := by
    rw [abs_sub_comm, ← sub_div, abs_div, abs_of_pos (show 0 < (q:ℝ) by positivity),
      div_le_iff₀ (by positivity), one_mul]
    exact (card_ap_approx hb L U).trans (by exact_mod_cast (show 1 ≤ q from hq))
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans (by norm_num))

/-- Replacing a bounded periodic function by its average on one period costs at
most twice its period, even on a progression of arbitrary coprime step. -/
theorem sum_ap_approx {W q L U b : ℕ} (hW : 0 < W) (hq : 0 < q)
    (hc : W.Coprime q) (f : ℕ → ℝ)
    (hf : ∀ {u v}, u ≡ v [MOD q] → f u = f v) (hf1 : ∀ n, |f n| ≤ 1) :
    let A := (Ioc L U).filter (fun n => n % W = b)
    |(∑ n ∈ A, f n) - (A.card : ℝ) * ((∑ r ∈ range q, f r) / q)| ≤ 2 * (q : ℝ) := by
  let A := (Ioc L U).filter (fun n => n % W = b)
  change |(∑ n ∈ A, f n) - (A.card : ℝ) * ((∑ r ∈ range q, f r) / q)| ≤ _
  by_cases hb : b < W
  · have heq : (∑ n ∈ A, f n) =
        ∑ r ∈ range q, ((A.filter fun n => n % q = r).card : ℝ) * f r := by
      refine (sum_fiberwise_of_maps_to (s := A) (t := range q) (g := fun n => n % q)
        (fun n _ => mem_range.mpr (Nat.mod_lt n hq)) f).symm.trans ?_
      refine sum_congr rfl fun r _ => ?_
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun n hn => hf <| (Nat.mod_modEq n q).symm.trans
        (congrArg (fun k => k % q) (mem_filter.mp hn).2)
    rw [heq, ← mul_div_assoc, mul_comm (A.card : ℝ), mul_div_assoc,
      sum_mul, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ range q, (2:ℝ) := by
        refine sum_le_sum fun r hr => ?_
        rw [mul_comm (f r), ← sub_mul, abs_mul]
        exact (mul_le_mul (fibre_card_approx hW hq hc L U hb (mem_range.mp hr)) (hf1 r)
          (abs_nonneg _) (by norm_num)).trans (by norm_num)
      _ = _ := by simp [mul_comm]
  · have hA : A = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun n hn => ?_
      exact hb ((mem_filter.mp hn).2 ▸ Nat.mod_lt n hW)
    simp [hA]

end FixedCluster.Corr
