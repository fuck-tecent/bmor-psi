import Mathlib
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftEuler
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftProp118Defs

-- Source: KcOmegaSatheShift.Prop118Vaughan by whyself.
section
namespace KcSatheShift.Vaughan

open Finset

private noncomputable def cutMu (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun k => if k ≤ U then (ArithmeticFunction.moebius k : ℝ) else 0, by simp⟩

private noncomputable def cutLam (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun k => if k ≤ V then ArithmeticFunction.vonMangoldt k else 0, by simp⟩

private lemma cutMu_apply (U k : ℕ) :
    cutMu U k = if k ≤ U then (ArithmeticFunction.moebius k : ℝ) else 0 := rfl

private lemma cutLam_apply (V k : ℕ) :
    cutLam V k = if k ≤ V then ArithmeticFunction.vonMangoldt k else 0 := rfl

private lemma cutMu_cast (U d : ℕ) :
    ((if d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0) : ℂ)
      = if d ≤ U then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
  by_cases h : d ≤ U <;> simp [h]

private lemma cutLam_cast (V l : ℕ) :
    ((if l ≤ V then ArithmeticFunction.vonMangoldt l else 0) : ℂ)
      = if l ≤ V then ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) else 0 := by
  by_cases h : l ≤ V <;> simp [h]

private lemma rz_mul_aux (z : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (if ∀ p ∈ (m * n).primeFactors, z < (p : ℝ) then (1 : ℂ) else 0) =
      (if ∀ p ∈ m.primeFactors, z < (p : ℝ) then (1 : ℂ) else 0) *
      (if ∀ p ∈ n.primeFactors, z < (p : ℝ) then (1 : ℂ) else 0) := by
  have hiff : (∀ p ∈ (m * n).primeFactors, z < (p : ℝ)) ↔
      (∀ p ∈ m.primeFactors, z < (p : ℝ)) ∧ (∀ p ∈ n.primeFactors, z < (p : ℝ)) := by
    rw [Nat.primeFactors_mul hm hn, Finset.forall_mem_union]
  rcases Classical.em (∀ p ∈ m.primeFactors, z < (p : ℝ)) with h1 | h1
  · rcases Classical.em (∀ p ∈ n.primeFactors, z < (p : ℝ)) with h2 | h2
    · rw [ite_eq_left (hiff.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, mul_one]
    · rw [ite_eq_right (fun h => h2 (hiff.mp h).2), ite_eq_left h1, ite_eq_right h2, mul_zero]
  · rw [ite_eq_right (fun h => h1 (hiff.mp h).1), ite_eq_right h1, zero_mul]

private lemma vaughan_point (U V n : ℕ) :
    ArithmeticFunction.vonMangoldt n
      = (cutLam V + cutMu U * ArithmeticFunction.log - cutMu U * cutLam V * ArithmeticFunction.zeta
          + ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - cutMu U) *
            ((ArithmeticFunction.vonMangoldt - cutLam V) * ArithmeticFunction.zeta)) n := by
  have h1 : (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.zeta = 1 :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  have h2 : (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) * ArithmeticFunction.zeta =
      ArithmeticFunction.log := ArithmeticFunction.vonMangoldt_mul_zeta
  have hid : (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ)
      = cutLam V + cutMu U * ArithmeticFunction.log - cutMu U * cutLam V * ArithmeticFunction.zeta
        + ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - cutMu U) *
          ((ArithmeticFunction.vonMangoldt - cutLam V) * ArithmeticFunction.zeta) := by
    calc ArithmeticFunction.vonMangoldt
        = cutLam V + (1 : ArithmeticFunction ℝ) *
            ((ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) - cutLam V) := by
          rw [one_mul]; abel
      _ = cutLam V + ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.zeta) *
            ((ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) - cutLam V) := by rw [h1]
      _ = cutLam V + cutMu U * ArithmeticFunction.log - cutMu U * cutLam V * ArithmeticFunction.zeta
            + ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - cutMu U) *
              ((ArithmeticFunction.vonMangoldt - cutLam V) * ArithmeticFunction.zeta) := by
          rw [← h2]; ring
  exact DFunLike.congr_fun hid n

private lemma vaughan_point_expanded (U V n : ℕ) :
    ArithmeticFunction.vonMangoldt n
      = (if n ≤ V then ArithmeticFunction.vonMangoldt n else 0)
        + (∑ x ∈ n.divisorsAntidiagonal, (if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0) * ArithmeticFunction.log x.2)
        - (∑ x ∈ n.divisorsAntidiagonal, (∑ y ∈ x.1.divisorsAntidiagonal, (if y.1 ≤ U then (ArithmeticFunction.moebius y.1 : ℝ) else 0) * (if y.2 ≤ V then ArithmeticFunction.vonMangoldt y.2 else 0)) * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.2))
        + (∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℝ) - (if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0)) * (((ArithmeticFunction.vonMangoldt - cutLam V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) x.2)) := by
  conv_lhs => rw [vaughan_point U V n]
  simp only [add_apply, sub_apply, ArithmeticFunction.mul_apply, cutMu_apply, cutLam_apply]
  rfl

private lemma vaughan_point_complex (U V n : ℕ) :
    ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
      = ((if n ≤ V then ArithmeticFunction.vonMangoldt n else 0 : ℝ) : ℂ)
        + ((∑ x ∈ n.divisorsAntidiagonal, (if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0) * ArithmeticFunction.log x.2 : ℝ) : ℂ)
        - ((∑ x ∈ n.divisorsAntidiagonal, (∑ y ∈ x.1.divisorsAntidiagonal, (if y.1 ≤ U then (ArithmeticFunction.moebius y.1 : ℝ) else 0) * (if y.2 ≤ V then ArithmeticFunction.vonMangoldt y.2 else 0)) * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.2) : ℝ) : ℂ)
        + ((∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℝ) - (if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0)) * (((ArithmeticFunction.vonMangoldt - cutLam V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) x.2) : ℝ) : ℂ) := by
  conv_lhs => rw [vaughan_point_expanded U V n]
  push_cast
  ring

private lemma box_eq (N : ℕ) : (Ioc 0 N ×ˢ Ioc 0 N) = (Icc 1 N ×ˢ Icc 1 N) := by
  ext q
  simp only [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Icc]
  omega

private lemma divisorsAntidiagonal_box (N n : ℕ) (hn : n ≤ N) (h : ℕ × ℕ → ℂ) :
    ∑ x ∈ n.divisorsAntidiagonal, h x
      = ∑ q ∈ (Icc 1 N ×ˢ Icc 1 N), if q.1 * q.2 = n then h q else 0 := by
  by_cases h0 : n = 0
  · subst h0
    rw [Nat.divisorsAntidiagonal_zero, Finset.sum_empty]
    symm
    apply Finset.sum_eq_zero
    intro q hq
    rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
    simp only [Finset.mem_Icc] at h1 h2
    rw [ite_eq_right (Nat.mul_ne_zero (by omega) (by omega))]
  · rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le h0 hn, box_eq N, Finset.sum_filter]

private lemma box_collapse (N : ℕ) (h : ℕ × ℕ → ℂ) (g : ℕ → ℂ)
    (hg : ∀ n, N < n → g n = 0) :
    ∑ d ∈ Icc 1 N, (∑ q ∈ (Icc 1 N ×ˢ Icc 1 N), if q.1 * q.2 = d then h q else 0) * g d
      = ∑ q ∈ (Icc 1 N ×ˢ Icc 1 N), h q * g (q.1 * q.2) := by
  have hstep1 : ∀ d ∈ Icc 1 N,
      (∑ q ∈ (Icc 1 N ×ˢ Icc 1 N), if q.1 * q.2 = d then h q else 0) * g d
        = ∑ q ∈ (Icc 1 N ×ˢ Icc 1 N), if q.1 * q.2 = d then h q * g d else 0 := by
    intro d hd
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hqd : q.1 * q.2 = d <;> simp [hqd]
  calc ∑ d ∈ Icc 1 N, (∑ q ∈ (Icc 1 N ×ˢ Icc 1 N), if q.1 * q.2 = d then h q else 0) * g d
      = ∑ d ∈ Icc 1 N, ∑ q ∈ (Icc 1 N ×ˢ Icc 1 N), (if q.1 * q.2 = d then h q * g d else 0) :=
        Finset.sum_congr rfl hstep1
    _ = ∑ q ∈ (Icc 1 N ×ˢ Icc 1 N), ∑ d ∈ Icc 1 N, (if q.1 * q.2 = d then h q * g d else 0) :=
        Finset.sum_comm
    _ = ∑ q ∈ (Icc 1 N ×ˢ Icc 1 N), (if q.1 * q.2 ∈ Icc 1 N then h q * g (q.1 * q.2) else 0) := by
        apply Finset.sum_congr rfl
        intro q hq
        exact Finset.sum_ite_eq (Icc 1 N) (q.1 * q.2) (fun d => h q * g d)
    _ = ∑ q ∈ (Icc 1 N ×ˢ Icc 1 N), h q * g (q.1 * q.2) := by
        apply Finset.sum_congr rfl
        intro q hq
        rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
        simp only [Finset.mem_Icc] at h1 h2
        have hprod : 0 < q.1 * q.2 := Nat.mul_pos (by omega) (by omega)
        by_cases hle : q.1 * q.2 ≤ N
        · rw [ite_eq_left (by simp only [Finset.mem_Icc]; exact ⟨hprod, hle⟩)]
        · rw [ite_eq_right (by simp only [Finset.mem_Icc]; exact fun h => hle h.2),
              hg _ (Nat.lt_of_not_le hle), mul_zero]

private lemma sum_conv2 (N : ℕ) (A B F Rz : ℕ → ℂ)
    (hRzmul : ∀ m n, m ≠ 0 → n ≠ 0 → Rz (m * n) = Rz m * Rz n)
    (hF : ∀ v, N < v → F v = 0) :
    ∑ v ∈ Icc 1 N, (∑ x ∈ v.divisorsAntidiagonal, A x.1 * B x.2) * (Rz v * F v)
      = ∑ d ∈ Icc 1 N, ∑ g ∈ Icc 1 N, A d * B g * Rz d * Rz g * F (d * g) := by
  have hstep : ∑ v ∈ Icc 1 N, (∑ x ∈ v.divisorsAntidiagonal, A x.1 * B x.2) * (Rz v * F v)
      = ∑ v ∈ Icc 1 N, (∑ q ∈ (Icc 1 N ×ˢ Icc 1 N), if q.1 * q.2 = v then A q.1 * B q.2 else 0) * (Rz v * F v) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [divisorsAntidiagonal_box N v (Finset.mem_Icc.mp hv).2]
  rw [hstep, box_collapse N (fun q => A q.1 * B q.2) (fun n => Rz n * F n) (by intro n hn; rw [hF n hn, mul_zero])]
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro g hg
  have hd0 : d ≠ 0 := by simp only [Finset.mem_Icc] at hd; omega
  have hg0 : g ≠ 0 := by simp only [Finset.mem_Icc] at hg; omega
  rw [hRzmul d g hd0 hg0]
  ring

private lemma sum_conv3 (N : ℕ) (A B C F Rz : ℕ → ℂ)
    (hRzmul : ∀ m n, m ≠ 0 → n ≠ 0 → Rz (m * n) = Rz m * Rz n)
    (hF : ∀ v, N < v → F v = 0) :
    ∑ v ∈ Icc 1 N, (∑ x ∈ v.divisorsAntidiagonal,
        (∑ y ∈ x.1.divisorsAntidiagonal, A y.1 * B y.2) * C x.2) * (Rz v * F v)
      = ∑ d ∈ Icc 1 N, ∑ l ∈ Icc 1 N, ∑ g ∈ Icc 1 N,
          A d * B l * C g * Rz d * Rz l * Rz g * F (d * l * g) := by
  have h1 : ∑ v ∈ Icc 1 N, (∑ x ∈ v.divisorsAntidiagonal,
        (∑ y ∈ x.1.divisorsAntidiagonal, A y.1 * B y.2) * C x.2) * (Rz v * F v)
      = ∑ v ∈ Icc 1 N, (∑ x ∈ (Icc 1 N ×ˢ Icc 1 N), if x.1 * x.2 = v then
          (∑ y ∈ x.1.divisorsAntidiagonal, A y.1 * B y.2) * C x.2 else 0) * (Rz v * F v) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [divisorsAntidiagonal_box N v (Finset.mem_Icc.mp hv).2]
  rw [h1, box_collapse N (fun x => (∑ y ∈ x.1.divisorsAntidiagonal, A y.1 * B y.2) * C x.2)
        (fun n => Rz n * F n) (by intro n hn; rw [hF n hn, mul_zero])]
  have h2 : ∀ x ∈ (Icc 1 N ×ˢ Icc 1 N),
      (∑ y ∈ x.1.divisorsAntidiagonal, A y.1 * B y.2) * C x.2 * (Rz (x.1 * x.2) * F (x.1 * x.2))
      = (∑ y ∈ (Icc 1 N ×ˢ Icc 1 N), if y.1 * y.2 = x.1 then A y.1 * B y.2 else 0)
          * C x.2 * (Rz (x.1 * x.2) * F (x.1 * x.2)) := by
    intro x hx
    rw [divisorsAntidiagonal_box N x.1 (Finset.mem_Icc.mp (Finset.mem_product.mp hx).1).2]
  rw [Finset.sum_congr rfl h2, Finset.sum_product]
  have h3 : ∀ x, ∑ c ∈ Icc 1 N, (∑ q ∈ (Icc 1 N ×ˢ Icc 1 N), if q.1 * q.2 = x then A q.1 * B q.2 else 0) * C c * (Rz (x * c) * F (x * c))
      = (∑ q ∈ (Icc 1 N ×ˢ Icc 1 N), if q.1 * q.2 = x then A q.1 * B q.2 else 0) *
          (∑ c ∈ Icc 1 N, C c * (Rz (x * c) * F (x * c))) := by
    intro x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    ring
  rw [Finset.sum_congr rfl (fun x _ => h3 x)]
  rw [box_collapse N (fun y => A y.1 * B y.2)
        (fun n => ∑ c ∈ Icc 1 N, C c * (Rz (n * c) * F (n * c))) ?_]
  · rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    have hd0 : d ≠ 0 := by simp only [Finset.mem_Icc] at hd; omega
    have hl0 : l ≠ 0 := by simp only [Finset.mem_Icc] at hl; omega
    have hg0 : g ≠ 0 := by simp only [Finset.mem_Icc] at hg; omega
    rw [hRzmul (d * l) g (Nat.mul_ne_zero hd0 hl0) hg0, hRzmul d l hd0 hl0]
    ring
  · intro n hn
    apply Finset.sum_eq_zero
    intro c hc
    simp only [Finset.mem_Icc] at hc
    have hnc : N < n * c := lt_of_lt_of_le hn (Nat.le_mul_of_pos_right n (by omega))
    rw [hF (n * c) hnc, mul_zero, mul_zero]

private lemma floor_lt_iff (V : ℕ) (V₀ : ℝ) (hle : (V : ℝ) ≤ V₀) (hlt : V₀ < (V : ℝ) + 1)
    (l : ℕ) : V < l ↔ V₀ < (l : ℝ) := by
  constructor
  · intro h
    have h1 : ((V : ℝ) + 1) ≤ (l : ℝ) := by
      have h2 : V + 1 ≤ l := h
      exact_mod_cast h2
    linarith
  · intro h
    have h1 : (V : ℝ) < (l : ℝ) := lt_of_le_of_lt hle h
    exact_mod_cast h1

private lemma cV_real (V : ℕ) (V₀ : ℝ) (hle : (V : ℝ) ≤ V₀) (hlt : V₀ < (V : ℝ) + 1) (r : ℕ) :
    ((ArithmeticFunction.vonMangoldt - cutLam V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) r
      = ∑ l ∈ r.divisors.filter (fun l : ℕ => V₀ < (l : ℝ)), ArithmeticFunction.vonMangoldt l := by
  rw [ArithmeticFunction.mul_apply]
  have hterm : ∀ x ∈ r.divisorsAntidiagonal,
      (ArithmeticFunction.vonMangoldt - cutLam V) x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.2
        = (if x.1 ≤ V then 0 else ArithmeticFunction.vonMangoldt x.1) := by
    intro x hx
    have hx2 : x.2 ≠ 0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx
    have hz : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.2 = 1 := by simp [hx2]
    rw [hz, mul_one]
    simp only [sub_apply, cutLam_apply]
    by_cases h : x.1 ≤ V
    · simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl hterm, Nat.sum_divisorsAntidiagonal
    (fun a _ => if a ≤ V then (0 : ℝ) else ArithmeticFunction.vonMangoldt a)]
  have h4 : (∑ i ∈ r.divisors, if i ≤ V then (0 : ℝ) else ArithmeticFunction.vonMangoldt i)
      = ∑ i ∈ r.divisors, if V₀ < (i : ℝ) then ArithmeticFunction.vonMangoldt i else 0 := by
    apply Finset.sum_congr rfl
    intro l hl
    by_cases h : V < l
    · rw [ite_eq_right (by omega), ite_eq_left ((floor_lt_iff V V₀ hle hlt l).mp h)]
    · have h2 : ¬ V₀ < (l : ℝ) := fun hh => h ((floor_lt_iff V V₀ hle hlt l).mpr hh)
      rw [ite_eq_left (by omega), ite_eq_right h2]
  rw [h4, ← Finset.sum_filter]

private lemma sum_Icc_narrow (N K : ℕ) (hKN : K ≤ N) {f : ℕ → ℂ} (hf : ∀ d, K < d → f d = 0) :
    ∑ d ∈ Icc 1 N, f d = ∑ d ∈ Icc 1 K, f d := by
  refine (Finset.sum_subset ?_ ?_).symm
  · exact Finset.Icc_subset_Icc_right hKN
  · intro x hx hx'
    apply hf
    simp only [Finset.mem_Icc] at hx hx'
    omega

private lemma sum_Icc_wide (N U : ℕ) {f : ℕ → ℂ} (hf : ∀ d, d ≤ U → f d = 0) :
    ∑ d ∈ Icc 1 N, f d = ∑ d ∈ Icc (U + 1) N, f d := by
  refine (Finset.sum_subset ?_ ?_).symm
  · exact Finset.Icc_subset_Icc (by omega) le_rfl
  · intro x hx hx'
    apply hf
    simp only [Finset.mem_Icc] at hx hx'
    omega

private lemma b_term_zero (N V : ℕ) (V₀ : ℝ) (F Rz : ℕ → ℂ)
    (hVle : (V : ℝ) ≤ V₀)
    (hF : ∀ v, F v ≠ 0 → V₀ < (v : ℝ) ∧ (v : ℝ) ≤ (N : ℝ)) :
    ∑ v ∈ Icc 1 N, ((if v ≤ V then ArithmeticFunction.vonMangoldt v else 0 : ℝ) : ℂ) * Rz v * F v = 0 := by
  apply Finset.sum_eq_zero
  intro v hv
  by_cases hFv : F v = 0
  · simp [hFv]
  · obtain ⟨h1, h2⟩ := hF v hFv
    have hgt : ¬ v ≤ V := by
      have h3 : (V : ℝ) < (v : ℝ) := lt_of_le_of_lt hVle h1
      intro h
      have h4 : (v : ℝ) ≤ (V : ℝ) := by exact_mod_cast h
      linarith
    rw [ite_eq_right hgt]
    simp

private lemma cast_ite (P : Prop) [Decidable P] (a b : ℝ) :
    ((if P then a else b : ℝ) : ℂ) = if P then (a : ℂ) else (b : ℂ) := by
  by_cases h : P <;> simp [h]

private lemma sum_assoc_weight (N : ℕ) (A Rz F : ℕ → ℂ) :
    ∑ v ∈ Icc 1 N, A v * Rz v * F v = ∑ v ∈ Icc 1 N, A v * (Rz v * F v) := by
  apply Finset.sum_congr rfl
  intro v hv
  ring

private lemma log_term (N U : ℕ) (F Rz : ℕ → ℂ)
    (hRzmul : ∀ m n, m ≠ 0 → n ≠ 0 → Rz (m * n) = Rz m * Rz n)
    (hF : ∀ v, N < v → F v = 0) (hUN : U ≤ N) :
    ∑ v ∈ Icc 1 N, ((∑ x ∈ v.divisorsAntidiagonal, (if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0) * ArithmeticFunction.log x.2 : ℝ) : ℂ) * Rz v * F v
      = ∑ d ∈ Icc 1 U, ∑ g ∈ Icc 1 N,
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * Rz d * Rz g * ((Real.log (g : ℝ)) : ℂ) * F (d * g) := by
  have hcast : ∀ v : ℕ, ((∑ x ∈ v.divisorsAntidiagonal, (if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0) * ArithmeticFunction.log x.2 : ℝ) : ℂ)
      = ∑ x ∈ v.divisorsAntidiagonal,
          (((if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0) : ℂ) * ((ArithmeticFunction.log x.2 : ℝ) : ℂ)) := by
    intro v
    push_cast
    simp only [cast_ite]
    simp
  rw [Finset.sum_congr rfl (fun v (_ : v ∈ Icc 1 N) => by rw [hcast v])]
  rw [sum_assoc_weight]
  rw [sum_conv2 N (fun d => ((if d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0) : ℂ))
        (fun g => ((ArithmeticFunction.log g : ℝ) : ℂ)) F Rz hRzmul hF]
  rw [sum_Icc_narrow N U hUN ?_]
  · apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro g hg
    have hdU : d ≤ U := (Finset.mem_Icc.mp hd).2
    rw [cutMu_cast, ite_eq_left hdU]
    simp only [ArithmeticFunction.log_apply]
    ring
  · intro d hd
    apply Finset.sum_eq_zero
    intro g hg
    rw [cutMu_cast, ite_eq_right (by omega)]
    simp

private lemma conv_term (N U V : ℕ) (F Rz : ℕ → ℂ)
    (hRzmul : ∀ m n, m ≠ 0 → n ≠ 0 → Rz (m * n) = Rz m * Rz n)
    (hF : ∀ v, N < v → F v = 0) (hUN : U ≤ N) (hVN : V ≤ N) :
    ∑ v ∈ Icc 1 N, ((∑ x ∈ v.divisorsAntidiagonal,
        (∑ y ∈ x.1.divisorsAntidiagonal, (if y.1 ≤ U then (ArithmeticFunction.moebius y.1 : ℝ) else 0) *
          (if y.2 ≤ V then ArithmeticFunction.vonMangoldt y.2 else 0)) *
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.2) : ℝ) : ℂ) * Rz v * F v
      = ∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 V, ∑ g ∈ Icc 1 N,
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
            Rz (d * l) * Rz g * F (d * l * g) := by
  have hcast : ∀ v : ℕ, ((∑ x ∈ v.divisorsAntidiagonal,
        (∑ y ∈ x.1.divisorsAntidiagonal, (if y.1 ≤ U then (ArithmeticFunction.moebius y.1 : ℝ) else 0) *
          (if y.2 ≤ V then ArithmeticFunction.vonMangoldt y.2 else 0)) *
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.2) : ℝ) : ℂ)
      = ∑ x ∈ v.divisorsAntidiagonal,
        ((∑ y ∈ x.1.divisorsAntidiagonal,
          (((if y.1 ≤ U then (ArithmeticFunction.moebius y.1 : ℝ) else 0) : ℂ) *
          ((if y.2 ≤ V then ArithmeticFunction.vonMangoldt y.2 else 0) : ℂ))) *
        ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.2 : ℝ)) : ℂ)) := by
    intro v
    push_cast
    simp only [cast_ite]
    simp
  rw [Finset.sum_congr rfl (fun v (_ : v ∈ Icc 1 N) => by rw [hcast v])]
  rw [sum_assoc_weight]
  rw [sum_conv3 N (fun d => ((if d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0) : ℂ))
        (fun l => ((if l ≤ V then ArithmeticFunction.vonMangoldt l else 0) : ℂ))
        (fun g => (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) g : ℝ) : ℂ)) F Rz hRzmul hF]
  rw [sum_Icc_narrow N U hUN ?_]
  · apply Finset.sum_congr rfl
    intro d hd
    rw [sum_Icc_narrow N V hVN ?_]
    · apply Finset.sum_congr rfl
      intro l hl
      apply Finset.sum_congr rfl
      intro g hg
      have hdU : d ≤ U := (Finset.mem_Icc.mp hd).2
      have hlV : l ≤ V := (Finset.mem_Icc.mp hl).2
      have hd0 : d ≠ 0 := by simp only [Finset.mem_Icc] at hd; omega
      have hl0 : l ≠ 0 := by simp only [Finset.mem_Icc] at hl; omega
      have hg0 : g ≠ 0 := by simp only [Finset.mem_Icc] at hg; omega
      have hz : (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) g : ℝ) : ℂ) = 1 := by
        simp [hg0]
      rw [cutMu_cast, ite_eq_left hdU, cutLam_cast, ite_eq_left hlV, hz, mul_one,
          hRzmul d l hd0 hl0]
      ring
    · intro l hl
      apply Finset.sum_eq_zero
      intro g hg
      rw [cutLam_cast, ite_eq_right (by omega : ¬ l ≤ V)]
      simp
  · intro d hd
    apply Finset.sum_eq_zero
    intro l hl
    apply Finset.sum_eq_zero
    intro g hg
    rw [cutMu_cast, ite_eq_right (by omega : ¬ d ≤ U)]
    simp

private lemma cV_zero_cast (V : ℕ) (V₀ : ℝ) (hle : (V : ℝ) ≤ V₀) {r : ℕ} (hr : r ≤ V) :
    ∑ l ∈ r.divisors.filter (fun l : ℕ => V₀ < (l : ℝ)), ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) = 0 := by
  apply Finset.sum_eq_zero
  intro l hl
  simp only [Finset.mem_filter, Nat.mem_divisors] at hl
  obtain ⟨⟨hdvd, hne⟩, hgt⟩ := hl
  have hpos : 0 < r := Nat.pos_of_ne_zero hne
  have h1 : l ≤ r := Nat.le_of_dvd hpos hdvd
  have h2 : (l : ℝ) ≤ (V : ℝ) := by exact_mod_cast le_trans h1 hr
  linarith

private lemma third_term (N U V : ℕ) (V₀ : ℝ) (F Rz : ℕ → ℂ)
    (hVle : (V : ℝ) ≤ V₀) (hVlt : V₀ < (V : ℝ) + 1)
    (hRzmul : ∀ m n, m ≠ 0 → n ≠ 0 → Rz (m * n) = Rz m * Rz n)
    (hF : ∀ v, N < v → F v = 0) :
    ∑ v ∈ Icc 1 N, ((∑ x ∈ v.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℝ) - (if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0)) * (((ArithmeticFunction.vonMangoldt - cutLam V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) x.2) : ℝ) : ℂ) * Rz v * F v
      = ∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (V + 1) N,
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * Rz d *
            (∑ l ∈ r.divisors.filter (fun l : ℕ => V₀ < (l : ℝ)), ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ)) *
            Rz r * F (d * r) := by
  have hA : ∀ d : ℕ, ¬ d ≤ U →
      (((ArithmeticFunction.moebius d : ℝ) - (if d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0)) : ℂ)
        = ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    intro d hd
    rw [ite_eq_right hd]
    push_cast
    ring
  have hB : ∀ r : ℕ, ((((ArithmeticFunction.vonMangoldt - cutLam V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) r : ℝ) : ℂ)
      = ∑ l ∈ r.divisors.filter (fun l : ℕ => V₀ < (l : ℝ)), ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) := by
    intro r
    rw [cV_real V V₀ hVle hVlt r]
    push_cast
    ring
  have hcast : ∀ v : ℕ, ((∑ x ∈ v.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℝ) - (if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0)) * (((ArithmeticFunction.vonMangoldt - cutLam V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) x.2) : ℝ) : ℂ)
      = ∑ x ∈ v.divisorsAntidiagonal,
          ((((ArithmeticFunction.moebius x.1 : ℝ) - (if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0)) : ℂ) *
            ((((ArithmeticFunction.vonMangoldt - cutLam V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) x.2 : ℝ) : ℂ)) := by
    intro v
    push_cast
    simp only [cast_ite]
  rw [Finset.sum_congr rfl (fun v (_ : v ∈ Icc 1 N) => by rw [hcast v])]
  rw [sum_assoc_weight]
  rw [sum_conv2 N (fun d => (((ArithmeticFunction.moebius d : ℝ) - (if d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0)) : ℂ))
        (fun r => ((((ArithmeticFunction.vonMangoldt - cutLam V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) r : ℝ) : ℂ)) F Rz hRzmul hF]
  rw [sum_Icc_wide N U ?_]
  · apply Finset.sum_congr rfl
    intro d hd
    rw [sum_Icc_wide (N := N) (U := V) ?_]
    · apply Finset.sum_congr rfl
      intro r hr
      simp only [Finset.mem_Icc] at hd hr
      rw [hA d (by omega), hB r]
      ring
    · intro r hr
      rw [hB r, cV_zero_cast V V₀ hVle hr]
      simp
  · intro d hd
    apply Finset.sum_eq_zero
    intro r hr
    have h0 : (((ArithmeticFunction.moebius d : ℝ) - (if d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0)) : ℂ) = 0 := by
      rw [ite_eq_left hd]
      push_cast
      ring
    rw [h0]
    simp

theorem vaughan_core (z : ℝ) (N U V : ℕ) (V₀ : ℝ)
    (Rz : ℕ → ℂ) (hRz : ∀ n, Rz n = if ∀ p ∈ n.primeFactors, z < (p : ℝ) then (1 : ℂ) else 0)
    (hVle : (V : ℝ) ≤ V₀) (hVlt : V₀ < (V : ℝ) + 1)
    (hUN : U ≤ N) (hVN : V ≤ N)
    (F : ℕ → ℂ) (hF : ∀ v, F v ≠ 0 → V₀ < (v : ℝ) ∧ (v : ℝ) ≤ (N : ℝ)) :
    ∑ v ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) * Rz v * F v
      = (∑ d ∈ Icc 1 U, ∑ g ∈ Icc 1 N,
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * Rz d * Rz g * ((Real.log (g : ℝ)) : ℂ) * F (d * g))
        - (∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 V, ∑ g ∈ Icc 1 N,
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
            Rz (d * l) * Rz g * F (d * l * g))
        + (∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (V + 1) N,
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * Rz d *
            (∑ l ∈ r.divisors.filter (fun l : ℕ => V₀ < (l : ℝ)), ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ)) *
            Rz r * F (d * r)) := by
  have hRzmul : ∀ m n, m ≠ 0 → n ≠ 0 → Rz (m * n) = Rz m * Rz n := by
    intro m n hm hn
    rw [hRz m, hRz (m * n), hRz n, rz_mul_aux z hm hn]
  have hF' : ∀ v, N < v → F v = 0 := by
    intro v hv
    by_contra h
    have h2 : (v : ℝ) ≤ (N : ℝ) := (hF v h).2
    have h3 : (N : ℝ) < (v : ℝ) := by exact_mod_cast hv
    linarith
  have hsplit : ∑ v ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) * Rz v * F v
      = ∑ v ∈ Icc 1 N, (((if v ≤ V then ArithmeticFunction.vonMangoldt v else 0 : ℝ) : ℂ) * Rz v * F v
          + ((∑ x ∈ v.divisorsAntidiagonal, (if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0) * ArithmeticFunction.log x.2 : ℝ) : ℂ) * Rz v * F v
          - ((∑ x ∈ v.divisorsAntidiagonal,
              (∑ y ∈ x.1.divisorsAntidiagonal, (if y.1 ≤ U then (ArithmeticFunction.moebius y.1 : ℝ) else 0) *
                (if y.2 ≤ V then ArithmeticFunction.vonMangoldt y.2 else 0)) *
              ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.2) : ℝ) : ℂ) * Rz v * F v
          + ((∑ x ∈ v.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℝ) - (if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0)) * (((ArithmeticFunction.vonMangoldt - cutLam V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) x.2) : ℝ) : ℂ) * Rz v * F v) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [vaughan_point_complex U V v]
    ring
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    b_term_zero N V V₀ F Rz hVle hF, log_term N U F Rz hRzmul hF' hUN,
    conv_term N U V F Rz hRzmul hF' hUN hVN,
    third_term N U V V₀ F Rz hVle hVlt hRzmul hF']
  ring

end KcSatheShift.Vaughan

end

-- Source: KcOmegaSatheShift.Prop118Prime by whyself.
section
namespace KcSatheShift

noncomputable section

open Finset Filter
open scoped BigOperators Classical

lemma card_filter_dvd_le (M_A : ℝ) (b : ℤ) (x : ℕ) (Aset : Finset ℕ) (hA : AdmA M_A b x Aset)
    (w : ℕ) (hw : w ≠ 0) (hw2x : w ≤ 2 * x) (hL : 256 ≤ Real.log (x : ℝ)) :
    ((Aset.filter (fun a => a ∣ w)).card : ℝ) ≤ 2 * (x : ℝ) ^ ((1 : ℝ) / 8) := by
  set S : Finset ℕ := w.primeFactors.filter (fun p : ℕ => Real.log (x : ℝ) < (p : ℝ))
  have hcard : (Aset.filter (fun a => a ∣ w)).card ≤ S.powerset.card := by
    apply Finset.card_le_card_of_injOn (fun a => a.primeFactors)
    · intro a ha
      obtain ⟨haA, haw⟩ := Finset.mem_filter.mp ha
      simp only [Finset.mem_coe, Finset.mem_powerset]
      intro p hp
      have hpP := Nat.prime_of_mem_primeFactors hp
      have hpa := Nat.dvd_of_mem_primeFactors hp
      refine Finset.mem_filter.mpr ⟨?_, ((hA.1 a haA).2.2.2 p hp).1⟩
      exact Nat.mem_primeFactors.mpr ⟨hpP, hpa.trans haw, hw⟩
    · intro a ha b' hb' hab
      have ha' := (hA.1 a (Finset.mem_filter.mp ha).1).2.1
      have hb'' := (hA.1 b' (Finset.mem_filter.mp hb').1).2.1
      simp only at hab
      rw [← Nat.prod_primeFactors_of_squarefree ha', ← Nat.prod_primeFactors_of_squarefree hb'', hab]
  rw [Finset.card_powerset] at hcard
  have hx0 : (0 : ℝ) < x := by
    by_contra h
    push Not at h
    have : (x : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg x)
    rw [this, Real.log_zero] at hL
    linarith
  have hprod : (256 : ℝ) ^ S.card ≤ 2 * (x : ℝ) := by
    have h1 : (256 : ℝ) ^ S.card ≤ ∏ p ∈ S, (p : ℝ) := by
      calc (256 : ℝ) ^ S.card = ∏ _p ∈ S, (256 : ℝ) := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ S, (p : ℝ) := Finset.prod_le_prod₀ (fun _ _ => by norm_num)
            (fun p hp => hL.trans (Finset.mem_filter.mp hp).2.le)
    have h2 : (∏ p ∈ S, p) ∣ w :=
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd w)
    have h3 : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (w : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hw) h2
    have h4 : (w : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hw2x
    push_cast at h3
    linarith
  have hxpow : ((2 : ℝ) ^ S.card) ^ (8 : ℕ) ≤ 2 * (x : ℝ) := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
    exact hprod
  have hc : ((Aset.filter (fun a => a ∣ w)).card : ℝ) ≤ (2 : ℝ) ^ S.card := by
    exact_mod_cast hcard
  refine hc.trans ?_
  have h8 : (((2 : ℝ) ^ S.card) ^ (8 : ℕ)) ^ ((8 : ℕ)⁻¹ : ℝ) = (2 : ℝ) ^ S.card :=
    Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  have hrpow : (2 : ℝ) ^ S.card ≤ (2 * (x : ℝ)) ^ ((1 : ℝ) / 8) := by
    rw [← h8, show ((1 : ℝ) / 8) = ((8 : ℕ)⁻¹ : ℝ) by norm_num]
    exact Real.rpow_le_rpow (by positivity) hxpow (by positivity)
  have h2le : (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ 2 := by
    have h1 : (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    simpa using h1
  calc (2 : ℝ) ^ S.card ≤ (2 * (x : ℝ)) ^ ((1 : ℝ) / 8) := hrpow
    _ = (2 : ℝ) ^ ((1 : ℝ) / 8) * (x : ℝ) ^ ((1 : ℝ) / 8) := Real.mul_rpow (by norm_num) hx0.le
    _ ≤ 2 * (x : ℝ) ^ ((1 : ℝ) / 8) := mul_le_mul_of_nonneg_right h2le (by positivity)

lemma abs_cLam_le (lam : ℝ) (x : ℕ) (cs : ℕ → ℝ) (hcs : ∀ d, |cs d| ≤ 1) (n : ℕ) :
    |cLam lam x cs n| ≤ 1 := by
  unfold cLam
  split_ifs
  · exact hcs _
  · simp

lemma norm_Fv_le (M_A lam η : ℝ) (b : ℤ) (x : ℕ) (Aset : Finset ℕ) (hA : AdmA M_A b x Aset)
    (cs : ℕ → ℝ) (hcs : ∀ d, |cs d| ≤ 1) (hL : 256 ≤ Real.log (x : ℝ))
    (hb_lt : (Int.natAbs b : ℝ) < η * (x : ℝ)) (hb_le : Int.natAbs b ≤ x) (v : ℕ) :
    ‖Fv lam η b x Aset cs v‖ ≤ 2 * (x : ℝ) ^ ((1 : ℝ) / 8) := by
  unfold Fv
  split_ifs with hI
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have hvle : v ≤ x := by exact_mod_cast hI.2
    have hbv : Int.natAbs b < v := by
      have : (Int.natAbs b : ℝ) < (v : ℝ) := lt_of_lt_of_le hb_lt hI.1
      exact_mod_cast this
    have hw_ne : shiftNat b v ≠ 0 := by
      unfold shiftNat
      have : (v : ℤ) - b ≠ 0 := by
        have h1 : b ≤ (Int.natAbs b : ℤ) := Int.le_natAbs
        omega
      exact Int.natAbs_ne_zero.mpr this
    have hw_le : shiftNat b v ≤ 2 * x := by
      unfold shiftNat
      have h1 : (v : ℤ) - b ≤ (v : ℤ) + (Int.natAbs b : ℤ) := by omega
      have h2 : 0 ≤ (v : ℤ) - b := by
        have := Int.le_natAbs (a := b); omega
      have h3 : ((Int.natAbs ((v : ℤ) - b) : ℕ) : ℤ) = (v : ℤ) - b := Int.natAbs_of_nonneg h2
      omega
    have h1 : |∑ a ∈ Aset.filter (fun a => a ∣ shiftNat b v), cLam lam x cs (shiftNat b v / a)| ≤
        ((Aset.filter (fun a => a ∣ shiftNat b v)).card : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a ∈ Aset.filter (fun a => a ∣ shiftNat b v), |cLam lam x cs (shiftNat b v / a)|
          ≤ ∑ a ∈ Aset.filter (fun a => a ∣ shiftNat b v), (1 : ℝ) :=
            Finset.sum_le_sum (fun a _ => abs_cLam_le lam x cs hcs _)
        _ = _ := by simp
    exact h1.trans (card_filter_dvd_le M_A b x Aset hA (shiftNat b v) hw_ne hw_le hL)
  · simp; positivity

lemma norm_Rzf_le (z : ℝ) (n : ℕ) : ‖Rzf z n‖ ≤ 1 := by
  unfold Rzf
  split_ifs <;> simp

lemma eventually_large (b : ℤ) (η : ℝ) (hη : 0 < η) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      256 ≤ Real.log (x : ℝ) ∧ zcut x < η * (x : ℝ) ∧
        (Int.natAbs b : ℝ) < η * (x : ℝ) ∧ Int.natAbs b ≤ x := by
  have hev : ∀ᶠ t : ℝ in atTop, 256 ≤ t ∧ t ^ (-(7 / 10 : ℝ)) ≤ 1 / 2 ∧
      2 * (Real.log (1 / η) + 1) ≤ t := by
    filter_upwards [eventually_ge_atTop (256 : ℝ),
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 10)).eventually
        (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop (2 * (Real.log (1 / η) + 1))] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have htend : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp (htend.eventually hev)
  refine ⟨max (max x₁ (Nat.ceil ((Int.natAbs b : ℝ) / η) + 1)) (Int.natAbs b + 1), fun x hx => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb1 : Nat.ceil ((Int.natAbs b : ℝ) / η) + 1 ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxb2 : Int.natAbs b + 1 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨h1, h2, h3⟩ := hx₁ x hx1
  have hblt : (Int.natAbs b : ℝ) < η * (x : ℝ) := by
    have hceil : (Int.natAbs b : ℝ) / η < (x : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil ((Int.natAbs b : ℝ) / η) < x))
    rwa [div_lt_iff₀ hη, mul_comm] at hceil
  refine ⟨h1, ?_, hblt, by omega⟩
  set t := Real.log (x : ℝ)
  have ht0 : 0 < t := by linarith
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hpow : t ^ ((3 : ℝ) / 10) ≤ t / 2 := by
    have heq : t ^ ((3 : ℝ) / 10) = t * t ^ (-(7 / 10 : ℝ)) := by
      have h := Real.rpow_add ht0 1 (-(7 / 10 : ℝ))
      rw [Real.rpow_one] at h
      rw [← h]
      congr 1; norm_num
    rw [heq]
    nlinarith
  unfold zcut
  have hlog : Real.log (η * (x : ℝ)) = Real.log η + t := Real.log_mul hη.ne' hx0.ne'
  have hlη : Real.log (1 / η) = -Real.log η := by rw [one_div, Real.log_inv]
  calc Real.exp (t ^ ((3 : ℝ) / 10)) < Real.exp (Real.log (η * (x : ℝ))) := by
        apply Real.exp_lt_exp.mpr
        rw [hlog]
        linarith
    _ = η * (x : ℝ) := Real.exp_log (by positivity)

theorem blk118Prime_proof : Blk118Prime := by
  intro M_A _ b _ η hη _ lam _ _
  obtain ⟨x₀, hx₀⟩ := eventually_large b η hη
  refine ⟨32, by norm_num, max x₀ 1, ?_⟩
  intro x hx Aset hA cs hcs _
  obtain ⟨hL, hz, hb_lt, hb_le⟩ := hx₀ x (le_trans (le_max_left _ _) hx)
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  set z := zcut x
  set t : ℕ → ℂ := fun v => ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) * Rzf z v *
    Fv lam η b x Aset cs v with ht
  have hsub : primesI η x ⊆ Icc 1 x := by
    intro p hp
    obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨h2.one_lt.le, Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)⟩
  have hsplit : (∑ v ∈ Icc 1 x, t v) = (∑ v ∈ primesI η x, t v) +
      ∑ v ∈ (Icc 1 x).filter (fun v => ¬ v ∈ primesI η x), t v := by
    rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 x) (fun v => v ∈ primesI η x)]
    congr 1
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  have hprime : (∑ v ∈ primesI η x, t v) = ((lhs118 lam η b x Aset cs : ℝ) : ℂ) := by
    unfold lhs118
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hpR, hpP, hp1⟩ := Finset.mem_filter.mp hp
    have hp2 : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hpR)
    have hΛ : ArithmeticFunction.vonMangoldt p = Real.log (p : ℝ) :=
      ArithmeticFunction.vonMangoldt_apply_prime hpP
    have hR : Rzf z p = 1 := by
      unfold Rzf
      rw [if_pos]
      intro q hq
      rw [hpP.primeFactors, Finset.mem_singleton] at hq
      rw [hq]
      linarith
    have hF : Fv lam η b x Aset cs p =
        ((∑ a ∈ Aset.filter (fun a => a ∣ shiftNat b p),
          cLam lam x cs (shiftNat b p / a) : ℝ) : ℂ) := by
      unfold Fv
      rw [if_pos ⟨hp1, hp2⟩]
    rw [ht]
    simp only []
    rw [hΛ, hR, hF, mul_one, Complex.ofReal_mul]
  have hrest : ‖∑ v ∈ (Icc 1 x).filter (fun v => ¬ v ∈ primesI η x), t v‖ ≤
      2 * (x : ℝ) ^ ((1 : ℝ) / 8) * (2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ v ∈ (Icc 1 x).filter (fun v => ¬ v ∈ primesI η x),
        ‖t v‖ ≤ 2 * (x : ℝ) ^ ((1 : ℝ) / 8) *
          (if v.Prime then 0 else ArithmeticFunction.vonMangoldt v) := by
      intro v hv
      obtain ⟨hvI, hvn⟩ := Finset.mem_filter.mp hv
      have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt v := ArithmeticFunction.vonMangoldt_nonneg
      by_cases hvP : v.Prime
      · rw [if_pos hvP, mul_zero]
        have hF : Fv lam η b x Aset cs v = 0 := by
          unfold Fv
          rw [if_neg]
          rintro ⟨h1, h2⟩
          apply hvn
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hvP, h1⟩
          have : v ≤ x := by exact_mod_cast h2
          omega
        rw [ht]
        simp [hF]
      · rw [if_neg hvP]
        rw [ht]
        simp only []
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ0]
        have h1 := norm_Rzf_le z v
        have h2 := norm_Fv_le M_A lam η b x Aset hA cs hcs hL hb_lt hb_le v
        calc ArithmeticFunction.vonMangoldt v * ‖Rzf z v‖ * ‖Fv lam η b x Aset cs v‖
            ≤ ArithmeticFunction.vonMangoldt v * 1 * (2 * (x : ℝ) ^ ((1 : ℝ) / 8)) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left h1 hΛ0) h2 (norm_nonneg _)
              positivity
          _ = _ := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsub2 : (Icc 1 x).filter (fun v => ¬ v ∈ primesI η x) ⊆ Icc 1 x :=
      Finset.filter_subset _ _
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun v _ _ => by
      split_ifs
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt_nonneg)).trans ?_
    have hIcc : Icc 1 x = Ioc 0 x := by
      ext v; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hpsi := Chebyshev.psi_sub_theta_eq_sum_not_prime (x : ℝ)
    have habs := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := (x : ℝ)) (by exact_mod_cast hx1)
    rw [Nat.floor_natCast] at hpsi
    have heq : (∑ v ∈ Icc 1 x, if v.Prime then 0 else ArithmeticFunction.vonMangoldt v) =
        ∑ n ∈ Ioc 0 x with ¬ n.Prime, ArithmeticFunction.vonMangoldt n := by
      rw [hIcc, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> rfl
    rw [heq, ← hpsi]
    exact (le_abs_self _).trans habs
  rw [hsplit, hprime, add_sub_cancel_left]
  refine hrest.trans ?_
  have hlog : Real.log (x : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 8) / (1 / 8) :=
    Real.log_le_rpow_div hx0.le (by norm_num)
  have hsq : Real.sqrt (x : ℝ) = (x : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  have h18 : 0 ≤ 2 * (x : ℝ) ^ ((1 : ℝ) / 8) := by positivity
  have hcomb : (x : ℝ) ^ ((1 : ℝ) / 8) * (x : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((1 : ℝ) / 8) =
      (x : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    norm_num
  rw [hsq]
  calc 2 * (x : ℝ) ^ ((1 : ℝ) / 8) * (2 * (x : ℝ) ^ ((1 : ℝ) / 2) * Real.log (x : ℝ))
      ≤ 2 * (x : ℝ) ^ ((1 : ℝ) / 8) * (2 * (x : ℝ) ^ ((1 : ℝ) / 2) * ((x : ℝ) ^ ((1 : ℝ) / 8) / (1 / 8))) := by
        apply mul_le_mul_of_nonneg_left _ h18
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 32 * ((x : ℝ) ^ ((1 : ℝ) / 8) * (x : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((1 : ℝ) / 8)) := by ring
    _ = 32 * (x : ℝ) ^ ((3 : ℝ) / 4) := by rw [hcomb]

lemma ev_logpow (A s : ℝ) (hs : 0 < s) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → Real.log (x : ℝ) ^ A ≤ (x : ℝ) ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop A hs).bound one_pos
  have h' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (h.and (eventually_ge_atTop (0 : ℝ)))
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp h'
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hx₀ x hx
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h2 s)] at h1
  exact le_trans (le_abs_self _) h1

lemma rpow_one_sub_le (A s : ℝ) (x : ℕ) (hx : 3 ≤ x) (h : Real.log (x : ℝ) ^ A ≤ (x : ℝ) ^ s) :
    (x : ℝ) ^ (1 - s) ≤ (x : ℝ) * Real.log (x : ℝ) ^ (-A) := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hL : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  rw [sub_eq_add_neg, Real.rpow_add hxpos, Real.rpow_one, Real.rpow_neg hxpos.le,
    Real.rpow_neg hL.le]
  apply mul_le_mul_of_nonneg_left _ hxpos.le
  exact inv_anti₀ (Real.rpow_pos_of_pos hL A) h

lemma ev_small_cut (lam η : ℝ) (hl0 : 0 < lam) (hl : lam ≤ 1 / 8) (hη : 0 < η) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → (x : ℝ) ^ (lam / 10) < η * (x : ℝ) := by
  have ht := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 - lam / 10)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hev := ht.eventually (gt_mem_nhds hη)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hev
  refine ⟨max x₀ 1, fun x hx => ?_⟩
  have h1 := hx₀ x (le_trans (le_max_left _ _) hx)
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hx))
  simp only [Function.comp] at h1
  have heq : (x : ℝ) ^ (lam / 10) = (x : ℝ) * (x : ℝ) ^ (-(1 - lam / 10)) := by
    rw [← Real.rpow_one_add' hxpos.le (by linarith)]
    congr 1; ring
  rw [heq, mul_comm η]
  exact mul_lt_mul_of_pos_left h1 hxpos

theorem prop118_of_blocks (hP : Blk118Prime) (h2 : Blk118TypeII) (h1 : Blk118TypeI) :
    Prop118Stmt := by
  intro A hA
  obtain ⟨k, hk, h2k⟩ := h2 A hA
  refine ⟨k, hk, fun b hb η hη hη2 lam hl hl8 => ?_⟩
  have hMA : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨C1, hC1, x1, hP'⟩ := hP ((3 : ℝ) ^ k) hMA b hb η hη hη2 lam hl hl8
  obtain ⟨C2, hC2, x2, h2'⟩ := h2k b hb η hη hη2 lam hl hl8
  obtain ⟨C3, hC3, x3, h1'⟩ := h1 ((3 : ℝ) ^ k) hMA b hb η hη hη2 lam hl hl8 A hA
  obtain ⟨xA, hxA⟩ := ev_admA_AJ k hk b hb
  obtain ⟨x4, hx4⟩ := ev_logpow A (1 / 4 : ℝ) (by norm_num)
  obtain ⟨x5, hx5⟩ := ev_small_cut lam η hl hl8 hη
  refine ⟨C1 + C2 + C3 + 1, by linarith,
    max (max (max x1 x2) (max x3 xA)) (max (max x4 x5) 3), ?_⟩
  intro x hx J hJ cs hcs hcs'
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hx)
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hx)
  have hx3 : x3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hx)
  have hxA' : xA ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hx)
  have hx4' : x4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hx)
  have hx5' : x5 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hx)
  have hx3' : 3 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hx1r : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  set Aset := AJ (lam0Of x) b J
  have hAd : AdmA ((3 : ℝ) ^ k) b x Aset := hxA x hxA' J hJ
  have hcut : (x : ℝ) ^ (lam / 10) ≤ (x : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hx1r (by linarith : lam / 10 ≤ 1)
    simpa using this
  have hUle : ((Ucut lam x : ℕ) : ℝ) ≤ (x : ℝ) ^ (lam / 10) :=
    Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hUx : Ucut lam x ≤ x := by exact_mod_cast le_trans hUle hcut
  have hcore : (∑ v ∈ Icc 1 x, ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) * Rzf (zcut x) v *
        Fv lam η b x Aset cs v) =
      T1 lam η b x Aset cs - T2 lam η b x Aset cs + T3 lam η b x Aset cs := by
    refine Vaughan.vaughan_core (zcut x) x (Ucut lam x) (Ucut lam x) ((x : ℝ) ^ (lam / 10))
      (Rzf (zcut x)) (fun _ => rfl) hUle (Nat.lt_floor_add_one _) hUx hUx
      (Fv lam η b x Aset cs) ?_
    intro v hv
    unfold Fv at hv
    split_ifs at hv with hc
    · exact ⟨lt_of_lt_of_le (hx5 x hx5') hc.1, hc.2⟩
    · exact absurd rfl hv
  have eP := hP' x hx1 Aset hAd cs hcs hcs'
  have e2 := h2' x hx2 J hJ cs hcs hcs'
  have e1 := h1' x hx3 Aset hAd cs hcs hcs'
  have k1 : (x : ℝ) ^ ((3 : ℝ) / 4) ≤ (x : ℝ) * Real.log (x : ℝ) ^ (-A) := by
    rw [show ((3 : ℝ) / 4) = 1 - 1 / 4 by norm_num]
    exact rpow_one_sub_le A (1 / 4 : ℝ) x hx3' (hx4 x hx4')
  have hLpos' : 0 ≤ (x : ℝ) * Real.log (x : ℝ) ^ (-A) := by positivity
  set S := (∑ v ∈ Icc 1 x, ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) * Rzf (zcut x) v *
        Fv lam η b x Aset cs v)
  have hdecomp : (((lhs118 lam η b x Aset cs - rhs118 lam η b x Aset cs : ℝ)) : ℂ) =
      -(S - ((lhs118 lam η b x Aset cs : ℝ) : ℂ)) + T3 lam η b x Aset cs +
        (T1 lam η b x Aset cs - T2 lam η b x Aset cs - ((rhs118 lam η b x Aset cs : ℝ) : ℂ)) := by
    rw [hcore]; push_cast; ring
  have habs : |lhs118 lam η b x Aset cs - rhs118 lam η b x Aset cs| =
      ‖(((lhs118 lam η b x Aset cs - rhs118 lam η b x Aset cs : ℝ)) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs, hdecomp]
  calc ‖-(S - ((lhs118 lam η b x Aset cs : ℝ) : ℂ)) + T3 lam η b x Aset cs +
        (T1 lam η b x Aset cs - T2 lam η b x Aset cs - ((rhs118 lam η b x Aset cs : ℝ) : ℂ))‖
      ≤ ‖S - ((lhs118 lam η b x Aset cs : ℝ) : ℂ)‖ + ‖T3 lam η b x Aset cs‖ +
        ‖T1 lam η b x Aset cs - T2 lam η b x Aset cs - ((rhs118 lam η b x Aset cs : ℝ) : ℂ)‖ := by
        refine le_trans (norm_add_le _ _) ?_
        gcongr
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_neg]
    _ ≤ C1 * (x : ℝ) ^ ((3 : ℝ) / 4) +
          C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-A) +
          C3 * (x : ℝ) * Real.log (x : ℝ) ^ (-A) := by gcongr
    _ ≤ (C1 + C2 + C3 + 1) * (x : ℝ) * Real.log (x : ℝ) ^ (-A) := by
        have a1 := mul_le_mul_of_nonneg_left k1 hC1.le
        nlinarith [hLpos']

end

end KcSatheShift

end
