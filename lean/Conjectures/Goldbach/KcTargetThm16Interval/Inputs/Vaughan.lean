
import Mathlib
import Conjectures.Goldbach.VaughanCutoffIdentity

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

private lemma cV_zero (V : ℕ) (V₀ : ℝ) (hle : (V : ℝ) ≤ V₀) {r : ℕ} (hr : r ≤ V) :
    ∑ l ∈ r.divisors.filter (fun l : ℕ => V₀ < (l : ℝ)), ArithmeticFunction.vonMangoldt l = 0 := by
  apply Finset.sum_eq_zero
  intro l hl
  simp only [Finset.mem_filter, Nat.mem_divisors] at hl
  obtain ⟨⟨hdvd, hne⟩, hgt⟩ := hl
  have hpos : 0 < r := Nat.pos_of_ne_zero hne
  have h1 : l ≤ r := Nat.le_of_dvd hpos hdvd
  have h2 : (l : ℝ) ≤ (V : ℝ) := by exact_mod_cast le_trans h1 hr
  linarith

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


private lemma vaughan_core (z : ℝ) (N U V : ℕ) (V₀ : ℝ)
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


theorem KcThm16.Inputs.vaughan_tenth : (
∀ (ζ : ℝ), 0 < ζ → ζ < 1 → ∀ (N : ℕ), 3 ≤ N → Even N →
  let L := Real.log (N : ℝ);
  let z := Real.exp (L ^ ζ);
  let U₀ := (N : ℝ) ^ ((1 : ℝ) / 10);
  let V₀ := (N : ℝ) ^ ((1 : ℝ) / 10);
  let Rz := fun n : ℕ => if ∀ p ∈ n.primeFactors, z < (p : ℝ) then (1 : ℂ) else 0;
  let ν := fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ) * Rz n;
  let cV := fun r : ℕ => ∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => V₀ < (ℓ : ℝ)),
    ((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ);
  ∀ F : ℕ → ℂ, (∀ v : ℕ, F v ≠ 0 → V₀ < (v : ℝ) ∧ (v : ℝ) ≤ (N : ℝ)) →
    (∑ v ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) * Rz v * F v) =
      (∑ d ∈ Finset.Icc 1 (Nat.floor U₀), ∑ g ∈ Finset.Icc 1 N,
          ν d * Rz g * ((Real.log (g : ℝ)) : ℂ) * F (d * g)) -
      (∑ d ∈ Finset.Icc 1 (Nat.floor U₀), ∑ ℓ ∈ Finset.Icc 1 (Nat.floor V₀), ∑ g ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ) *
            Rz (d * ℓ) * Rz g * F (d * ℓ * g)) +
      (∑ d ∈ Finset.Icc (Nat.floor U₀ + 1) N, ∑ r ∈ Finset.Icc (Nat.floor V₀ + 1) N,
          ν d * cV r * Rz r * F (d * r))
) := by
  intro ζ hζ0 hζ1 N hN hNeven
  dsimp only
  intro F hF
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hUpow : (N : ℝ) ^ ((1 : ℝ) / 10) ≤ (N : ℝ) := by
    have h1 : (N : ℝ) ^ ((1 : ℝ) / 10) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
        (by norm_num : ((1 : ℝ) / 10) ≤ 1)
    simpa using h1
  refine vaughan_core (Real.exp (Real.log (N : ℝ) ^ ζ)) N
    (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 10))) (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 10)))
    ((N : ℝ) ^ ((1 : ℝ) / 10))
    (fun n => if ∀ p ∈ n.primeFactors, Real.exp (Real.log (N : ℝ) ^ ζ) < (p : ℝ) then (1 : ℂ) else 0)
    (fun n => rfl) ?_ ?_ ?_ ?_ F hF
  · exact Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hNpos _))
  · exact Nat.lt_floor_add_one _
  · have h1 : ((Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 10)) : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) :=
      Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hNpos _))
    exact_mod_cast le_trans h1 hUpow
  · have h1 : ((Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 10)) : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) :=
      Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hNpos _))
    exact_mod_cast le_trans h1 hUpow

theorem KcThm16.Inputs.lem169_vaughan : (
∀ (ζ : ℝ), 0 < ζ → ζ < 1 → ∀ (N : ℕ), 3 ≤ N → Even N →
  let L := Real.log (N : ℝ);
  let z := Real.exp (L ^ ζ);
  let U₀ := (N : ℝ) ^ ((3 : ℝ) / 50);
  let V₀ := (N : ℝ) ^ ((2 : ℝ) / 5);
  let Rz := fun n : ℕ => if ∀ p ∈ n.primeFactors, z < (p : ℝ) then (1 : ℂ) else 0;
  let ν := fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ) * Rz n;
  let cV := fun r : ℕ => ∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => V₀ < (ℓ : ℝ)),
    ((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ);
  ∀ F : ℕ → ℂ, (∀ v : ℕ, F v ≠ 0 → V₀ < (v : ℝ) ∧ (v : ℝ) ≤ (N : ℝ)) →
    (∑ v ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) * Rz v * F v) =
      (∑ d ∈ Finset.Icc 1 (Nat.floor U₀), ∑ g ∈ Finset.Icc 1 N,
          ν d * Rz g * ((Real.log (g : ℝ)) : ℂ) * F (d * g)) -
      (∑ d ∈ Finset.Icc 1 (Nat.floor U₀), ∑ ℓ ∈ Finset.Icc 1 (Nat.floor V₀), ∑ g ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ) *
            Rz (d * ℓ) * Rz g * F (d * ℓ * g)) +
      (∑ d ∈ Finset.Icc (Nat.floor U₀ + 1) N, ∑ r ∈ Finset.Icc (Nat.floor V₀ + 1) N,
          ν d * cV r * Rz r * F (d * r))
) := by
  intro ζ hζ0 hζ1 N hN hNeven
  dsimp only
  intro F hF
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hUpow : (N : ℝ) ^ ((3 : ℝ) / 50) ≤ (N : ℝ) := by
    have h1 : (N : ℝ) ^ ((3 : ℝ) / 50) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
        (by norm_num : ((3 : ℝ) / 50) ≤ 1)
    simpa using h1
  have hVpow : (N : ℝ) ^ ((2 : ℝ) / 5) ≤ (N : ℝ) := by
    have h1 : (N : ℝ) ^ ((2 : ℝ) / 5) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
        (by norm_num : ((2 : ℝ) / 5) ≤ 1)
    simpa using h1
  refine vaughan_core (Real.exp (Real.log (N : ℝ) ^ ζ)) N
    (Nat.floor ((N : ℝ) ^ ((3 : ℝ) / 50))) (Nat.floor ((N : ℝ) ^ ((2 : ℝ) / 5)))
    ((N : ℝ) ^ ((2 : ℝ) / 5))
    (fun n => if ∀ p ∈ n.primeFactors, Real.exp (Real.log (N : ℝ) ^ ζ) < (p : ℝ) then (1 : ℂ) else 0)
    (fun n => rfl) ?_ ?_ ?_ ?_ F hF
  · exact Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hNpos _))
  · exact Nat.lt_floor_add_one _
  · have h1 : ((Nat.floor ((N : ℝ) ^ ((3 : ℝ) / 50)) : ℕ) : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 50) :=
      Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hNpos _))
    exact_mod_cast le_trans h1 hUpow
  · have h1 : ((Nat.floor ((N : ℝ) ^ ((2 : ℝ) / 5)) : ℕ) : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5) :=
      Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hNpos _))
    exact_mod_cast le_trans h1 hVpow
