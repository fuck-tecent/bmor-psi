import Mathlib

/-!
DL 块 F2a：关系系数的有界性（纯幂级数代数）。

设 p, q 互素，Fp, Fq ∈ E⟦X⟧ 常数项为 1、所有系数 |·|_v ≤ 1。
若 Fq^p − Fp^q + Σ_{(i,j)∈S} γ_ij X^{pq−pi−qj} Fp^i Fq^j = 0，
（即 Laurent 关系 f_q^p − f_p^q + Σ γ_ij f_p^i f_q^j = 0 乘以 t^{pq}，其中 f = t^{-k} F），
则：非阿基米德 v 上 |γ_ij| ≤ 1；阿基米德 v 上 |γ_ij| ≤ C(p,q)（与 E, v, Fp, Fq 无关）。
S = {(i, j) : j < p, p i + q j < p q}。
-/

namespace DLF2a

open PowerSeries

variable {E : Type} [Field E]

/-! ### 非阿基米德：乘积系数 ≤ 1 -/

theorem na_sum_le {ι : Type} (v : AbsoluteValue E ℝ) (hv : IsNonarchimedean v) (s : Finset ι)
    (f : ι → E) (hf : ∀ i ∈ s, v (f i) ≤ 1) : v (∑ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (hv _ _).trans (max_le (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem na_coeff_mul_le (v : AbsoluteValue E ℝ) (hv : IsNonarchimedean v) {φ ψ : E⟦X⟧}
    (hφ : ∀ m, v (coeff m φ) ≤ 1) (hψ : ∀ m, v (coeff m ψ) ≤ 1) (m : ℕ) :
    v (coeff m (φ * ψ)) ≤ 1 := by
  rw [coeff_mul]
  refine na_sum_le v hv _ _ (fun x _ => ?_)
  rw [map_mul]
  exact mul_le_one₀ (hφ _) (v.nonneg _) (hψ _)

theorem na_coeff_pow_le (v : AbsoluteValue E ℝ) (hv : IsNonarchimedean v) {φ : E⟦X⟧}
    (hφ : ∀ m, v (coeff m φ) ≤ 1) (n : ℕ) (m : ℕ) : v (coeff m (φ ^ n)) ≤ 1 := by
  induction n generalizing m with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ n ih => rw [pow_succ]; exact na_coeff_mul_le v hv ih hφ m

/-! ### 阿基米德：乘积系数的多项式增长 -/

/-- φ 的系数被 A·(m+1)^a 控制。 -/
def PolyBd (v : AbsoluteValue E ℝ) (φ : E⟦X⟧) (A : ℝ) (a : ℕ) : Prop :=
  ∀ m : ℕ, v (coeff m φ) ≤ A * ((m : ℝ) + 1) ^ a

theorem polyBd_mul (v : AbsoluteValue E ℝ) {φ ψ : E⟦X⟧} {A B : ℝ} {a b : ℕ} (hA : 0 ≤ A)
    (hφ : PolyBd v φ A a) (hψ : PolyBd v ψ B b) : PolyBd v (φ * ψ) (A * B) (a + b + 1) := by
  intro m
  rw [coeff_mul]
  have hB : 0 ≤ B := by
    have := hψ 0
    have h0 := v.nonneg (coeff 0 ψ)
    have h1 : (0 : ℝ) < ((0 : ℕ) : ℝ) + 1 := by norm_num
    nlinarith [pow_pos h1 b]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  refine (AbsoluteValue.sum_le v _ _).trans ?_
  have key : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal m,
      v (coeff x.1 φ * coeff x.2 ψ) ≤ (A * ((m : ℝ) + 1) ^ a) * (B * ((m : ℝ) + 1) ^ b) := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [map_mul]
    have hx1 : (x.1 : ℝ) ≤ m := by exact_mod_cast (show x.1 ≤ m by omega)
    have hx2 : (x.2 : ℝ) ≤ m := by exact_mod_cast (show x.2 ≤ m by omega)
    refine mul_le_mul ((hφ x.1).trans ?_) ((hψ x.2).trans ?_) (v.nonneg _)
      (by positivity)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) a) hA
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) b) hB
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  push_cast; ring

theorem polyBd_pow (v : AbsoluteValue E ℝ) {φ : E⟦X⟧} (hφ : PolyBd v φ 1 0) (n : ℕ) :
    PolyBd v (φ ^ n) 1 (2 * n) := by
  induction n with
  | zero =>
    intro m
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ]
    have := polyBd_mul v zero_le_one ih hφ
    intro m
    have h := this m
    rw [one_mul] at h
    refine h.trans ?_
    have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
    rw [one_mul]
    exact (pow_le_pow_right₀ h1 (by omega : 2 * n + 0 + 1 ≤ 2 * (n + 1))).trans (le_of_eq (one_mul _).symm)

theorem abv_sub_le' (v : AbsoluteValue E ℝ) (a b : E) : v (a - b) ≤ v a + v b := by
  rw [sub_eq_add_neg]
  exact (v.add_le _ _).trans (le_of_eq (by rw [AbsoluteValue.map_neg]))

/-! ### 指标集与权 -/

section Main

variable (p q : ℕ)

/-- S = {(i, j) : i ≤ q, j < p, p i + q j < p q}。 -/
def S : Finset (ℕ × ℕ) :=
  ((Finset.range (q + 1)) ×ˢ (Finset.range p)).filter (fun ij => p * ij.1 + q * ij.2 < p * q)

/-- 距首项的距离 n(i, j) = p q − (p i + q j)。 -/
def nn (ij : ℕ × ℕ) : ℕ := p * q - (p * ij.1 + q * ij.2)

variable {p q}

theorem mem_S {ij : ℕ × ℕ} : ij ∈ S p q ↔ ij.1 < q + 1 ∧ ij.2 < p ∧ p * ij.1 + q * ij.2 < p * q := by
  simp [S, and_assoc]

theorem nn_pos {ij : ℕ × ℕ} (h : ij ∈ S p q) : 1 ≤ nn p q ij := by
  rw [mem_S] at h; unfold nn; omega

theorem nn_le (ij : ℕ × ℕ) : nn p q ij ≤ p * q := by unfold nn; omega

theorem nn_inj (hp : 0 < p) (hcop : Nat.Coprime p q) {ij ij' : ℕ × ℕ} (h1 : ij ∈ S p q)
    (h2 : ij' ∈ S p q) (h : nn p q ij = nn p q ij') : ij = ij' := by
  rw [mem_S] at h1 h2
  have hw : p * ij.1 + q * ij.2 = p * ij'.1 + q * ij'.2 := by unfold nn at h; omega
  have e1 : (p * ij.1 + q * ij.2) % p = (q * ij.2) % p := by
    rw [add_comm, Nat.add_mul_mod_self_left]
  have e2 : (p * ij'.1 + q * ij'.2) % p = (q * ij'.2) % p := by
    rw [add_comm, Nat.add_mul_mod_self_left]
  have hmod : q * ij.2 ≡ q * ij'.2 [MOD p] := by
    unfold Nat.ModEq; rw [← e1, ← e2, hw]
  have hj : ij.2 = ij'.2 :=
    Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime hcop hmod) h1.2.1 h2.2.1
  have hi : ij.1 = ij'.1 := by
    rw [hj] at hw
    exact Nat.eq_of_mul_eq_mul_left hp (by omega)
  exact Prod.ext hi hj

/-! ### 系数递推 -/

/-- 在 t^{n(ij₀)} 处取系数得到的递推式。 -/
theorem gamma_eq (hp : 0 < p) (hcop : Nat.Coprime p q) {Fp Fq : E⟦X⟧}
    (hp1 : constantCoeff Fp = 1) (hq1 : constantCoeff Fq = 1) (γ : ℕ × ℕ → E)
    (hrel : Fq ^ p - Fp ^ q +
      ∑ ij ∈ S p q, γ ij • (X ^ (nn p q ij) * (Fp ^ ij.1 * Fq ^ ij.2)) = 0)
    {ij₀ : ℕ × ℕ} (h₀ : ij₀ ∈ S p q) :
    γ ij₀ = -(coeff (nn p q ij₀) (Fq ^ p - Fp ^ q)) -
      ∑ ij ∈ (S p q).filter (fun ij => nn p q ij < nn p q ij₀),
        γ ij * coeff (nn p q ij₀ - nn p q ij) (Fp ^ ij.1 * Fq ^ ij.2) := by
  classical
  have h := congrArg (coeff (nn p q ij₀)) hrel
  rw [map_add, map_sum, map_zero] at h
  simp only [map_smul, smul_eq_mul, coeff_X_pow_mul'] at h
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem h₀] at h
  have hc : coeff 0 (Fp ^ ij₀.1 * Fq ^ ij₀.2) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, map_pow, hp1, hq1]; simp
  rw [if_pos le_rfl, Nat.sub_self, hc, mul_one] at h
  have hrest : ∑ x ∈ S p q \ {ij₀}, γ x * (if nn p q x ≤ nn p q ij₀ then
        coeff (nn p q ij₀ - nn p q x) (Fp ^ x.1 * Fq ^ x.2) else 0) =
      ∑ ij ∈ (S p q).filter (fun ij => nn p q ij < nn p q ij₀),
        γ ij * coeff (nn p q ij₀ - nn p q ij) (Fp ^ ij.1 * Fq ^ ij.2) := by
    rw [Finset.sum_filter]
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem h₀ (fun ij => if nn p q ij < nn p q ij₀ then
        γ ij * coeff (nn p q ij₀ - nn p q ij) (Fp ^ ij.1 * Fq ^ ij.2) else 0)]
    rw [if_neg (lt_irrefl _), zero_add]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
    have hne : nn p q x ≠ nn p q ij₀ := fun e => hx.2 (nn_inj hp hcop hx.1 h₀ e)
    by_cases hlt : nn p q x < nn p q ij₀
    · rw [if_pos hlt.le, if_pos hlt]
    · rw [if_neg (by omega), if_neg hlt, mul_zero]
  rw [hrest] at h
  linear_combination h

/-! ### 结论 -/

/-- 非阿基米德：|γ| ≤ 1。 -/
theorem gamma_le_one_na (hp : 0 < p) (hcop : Nat.Coprime p q) (v : AbsoluteValue E ℝ)
    (hv : IsNonarchimedean v) {Fp Fq : E⟦X⟧}
    (hp1 : constantCoeff Fp = 1) (hq1 : constantCoeff Fq = 1)
    (hbp : ∀ m, v (coeff m Fp) ≤ 1) (hbq : ∀ m, v (coeff m Fq) ≤ 1) (γ : ℕ × ℕ → E)
    (hrel : Fq ^ p - Fp ^ q +
      ∑ ij ∈ S p q, γ ij • (X ^ (nn p q ij) * (Fp ^ ij.1 * Fq ^ ij.2)) = 0) :
    ∀ ij ∈ S p q, v (γ ij) ≤ 1 := by
  classical
  have key : ∀ N : ℕ, ∀ ij ∈ S p q, nn p q ij ≤ N → v (γ ij) ≤ 1 := by
    intro N
    induction N with
    | zero => intro ij hij hle; have := nn_pos hij; omega
    | succ N ih =>
      intro ij hij hle
      rw [gamma_eq hp hcop hp1 hq1 γ hrel hij]
      have hd : v (coeff (nn p q ij) (Fq ^ p - Fp ^ q)) ≤ 1 := by
        rw [map_sub]
        have := hv (coeff (nn p q ij) (Fq ^ p)) (-(coeff (nn p q ij) (Fp ^ q)))
        rw [← sub_eq_add_neg, AbsoluteValue.map_neg] at this
        exact this.trans (max_le (na_coeff_pow_le v hv hbq p _) (na_coeff_pow_le v hv hbp q _))
      have hs : v (∑ x ∈ (S p q).filter (fun x => nn p q x < nn p q ij),
          γ x * coeff (nn p q ij - nn p q x) (Fp ^ x.1 * Fq ^ x.2)) ≤ 1 := by
        refine na_sum_le v hv _ _ (fun x hx => ?_)
        rw [Finset.mem_filter] at hx
        rw [map_mul]
        exact mul_le_one₀ (ih x hx.1 (by omega)) (v.nonneg _)
          (na_coeff_mul_le v hv (na_coeff_pow_le v hv hbp _) (na_coeff_pow_le v hv hbq _) _)
      have := hv (-(coeff (nn p q ij) (Fq ^ p - Fp ^ q))) (-(∑ x ∈ (S p q).filter
        (fun x => nn p q x < nn p q ij), γ x * coeff (nn p q ij - nn p q x) (Fp ^ x.1 * Fq ^ x.2)))
      rw [← sub_eq_add_neg, AbsoluteValue.map_neg, AbsoluteValue.map_neg] at this
      exact this.trans (max_le hd hs)
  exact fun ij hij => key _ ij hij le_rfl

/-- 阿基米德（实际上对任意绝对值）：|γ| ≤ C(p, q)。 -/
theorem gamma_le_arch (hp : 0 < p) (hcop : Nat.Coprime p q) :
    ∃ C : ℝ, ∀ (E : Type) [Field E] (v : AbsoluteValue E ℝ) (Fp Fq : E⟦X⟧),
      constantCoeff Fp = 1 → constantCoeff Fq = 1 →
      (∀ m, v (coeff m Fp) ≤ 1) → (∀ m, v (coeff m Fq) ≤ 1) → ∀ γ : ℕ × ℕ → E,
      (Fq ^ p - Fp ^ q + ∑ ij ∈ S p q, γ ij • (X ^ (nn p q ij) * (Fp ^ ij.1 * Fq ^ ij.2)) = 0) →
      ∀ ij ∈ S p q, v (γ ij) ≤ C := by
  classical
  set B : ℝ := ((p * q : ℕ) + 1 : ℝ) ^ (2 * (p + q) + 1) with hB
  have hB1 : 1 ≤ B := one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) (p * q); linarith)
  set c : ℕ := (S p q).card
  set T : ℝ := 2 * B * (c + 1) with hT
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ (c : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) c; linarith
    nlinarith
  refine ⟨T ^ (p * q), ?_⟩
  intro E _ v Fp Fq hp1 hq1 hbp hbq γ hrel
  have hPp : PolyBd v Fp 1 0 := fun m => by simpa using hbp m
  have hPq : PolyBd v Fq 1 0 := fun m => by simpa using hbq m
  have hbase : ∀ m : ℕ, m ≤ p * q → (1 : ℝ) ≤ (m : ℝ) + 1 ∧ (m : ℝ) + 1 ≤ ((p * q : ℕ) : ℝ) + 1 := by
    intro m hm
    refine ⟨by have := Nat.cast_nonneg (α := ℝ) m; linarith, ?_⟩
    have : (m : ℝ) ≤ ((p * q : ℕ) : ℝ) := by exact_mod_cast hm
    linarith
  have hG : ∀ x ∈ S p q, ∀ m : ℕ, m ≤ p * q → v (coeff m (Fp ^ x.1 * Fq ^ x.2)) ≤ B := by
    intro x hx m hm
    rw [mem_S] at hx
    have h := polyBd_mul v zero_le_one (polyBd_pow v hPp x.1) (polyBd_pow v hPq x.2) m
    obtain ⟨h1, h2⟩ := hbase m hm
    refine h.trans ?_
    rw [one_mul, one_mul]
    calc ((m : ℝ) + 1) ^ (2 * x.1 + 2 * x.2 + 1)
        ≤ ((m : ℝ) + 1) ^ (2 * (p + q) + 1) := pow_le_pow_right₀ h1 (by omega)
      _ ≤ B := pow_le_pow_left₀ (by linarith) h2 _
  have hD : ∀ m : ℕ, m ≤ p * q → v (coeff m (Fq ^ p - Fp ^ q)) ≤ 2 * B := by
    intro m hm
    obtain ⟨h1, h2⟩ := hbase m hm
    rw [map_sub]
    refine (abv_sub_le' v _ _).trans ?_
    have a1 := polyBd_pow v hPq p m
    have a2 := polyBd_pow v hPp q m
    rw [one_mul] at a1 a2
    have b1 : ((m : ℝ) + 1) ^ (2 * p) ≤ B :=
      (pow_le_pow_right₀ h1 (by omega)).trans (pow_le_pow_left₀ (by linarith) h2 _)
    have b2 : ((m : ℝ) + 1) ^ (2 * q) ≤ B :=
      (pow_le_pow_right₀ h1 (by omega)).trans (pow_le_pow_left₀ (by linarith) h2 _)
    linarith
  have key : ∀ N : ℕ, ∀ ij ∈ S p q, nn p q ij ≤ N → v (γ ij) ≤ T ^ N := by
    intro N
    induction N with
    | zero => intro ij hij hle; have := nn_pos hij; omega
    | succ N ih =>
      intro ij hij hle
      rw [gamma_eq hp hcop hp1 hq1 γ hrel hij]
      refine (abv_sub_le' v _ _).trans ?_
      rw [AbsoluteValue.map_neg]
      have h1 := hD _ (nn_le ij)
      have h2 : v (∑ x ∈ (S p q).filter (fun x => nn p q x < nn p q ij),
          γ x * coeff (nn p q ij - nn p q x) (Fp ^ x.1 * Fq ^ x.2)) ≤ c * (T ^ N * (2 * B)) := by
        refine (AbsoluteValue.sum_le v _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (T ^ N * (2 * B)) (fun x hx => ?_)).trans ?_
        · rw [Finset.mem_filter] at hx
          rw [map_mul]
          refine mul_le_mul (ih x hx.1 (by omega)) ((hG x hx.1 _ (by have := nn_le (p := p) (q := q) ij; omega)).trans
            (by linarith)) (v.nonneg _) (by positivity)
        · rw [nsmul_eq_mul]
          have : (((S p q).filter (fun x => nn p q x < nn p q ij)).card : ℝ) ≤ c := by
            exact_mod_cast Finset.card_filter_le _ _
          have : 0 ≤ T ^ N * (2 * B) := by positivity
          nlinarith
      have hTN : 1 ≤ T ^ N := one_le_pow₀ hT1
      calc v (coeff (nn p q ij) (Fq ^ p - Fp ^ q)) + v (∑ x ∈ (S p q).filter
            (fun x => nn p q x < nn p q ij), γ x * coeff (nn p q ij - nn p q x) (Fp ^ x.1 * Fq ^ x.2))
          ≤ 2 * B + c * (T ^ N * (2 * B)) := add_le_add h1 h2
        _ ≤ T ^ (N + 1) := by
          rw [pow_succ, hT]
          have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
          nlinarith
  exact fun ij hij => (key _ ij hij le_rfl).trans (pow_le_pow_right₀ hT1 (nn_le ij))

/-! ### Laurent 形式 -/

open HahnSeries in
theorem laurent_decomp {f : LaurentSeries E} {k : ℕ} (ho : f.order = -(k : ℤ)) :
    f = single (-(k : ℤ)) (1 : E) * ofPowerSeries ℤ E f.powerSeriesPart := by
  conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart f]
  rw [ho]

open HahnSeries in
theorem single_mul_pow (k : ℤ) (P : E⟦X⟧) (n : ℕ) :
    (single k (1 : E) * ofPowerSeries ℤ E P) ^ n =
      single (n * k) (1 : E) * ofPowerSeries ℤ E (P ^ n) := by
  rw [mul_pow, single_pow, one_pow, map_pow, nsmul_eq_mul]

open HahnSeries in
/-- Laurent 关系 ⇒ 幂级数关系。 -/
theorem ps_relation {p q : ℕ} {fp fq : LaurentSeries E} (hop : fp.order = -(p : ℤ))
    (hoq : fq.order = -(q : ℤ)) (γ : ℕ × ℕ → E)
    (hrel : fq ^ p - fp ^ q + ∑ ij ∈ S p q, γ ij • (fp ^ ij.1 * fq ^ ij.2) = 0) :
    fq.powerSeriesPart ^ p - fp.powerSeriesPart ^ q +
      ∑ ij ∈ S p q, γ ij • (X ^ (nn p q ij) * (fp.powerSeriesPart ^ ij.1 * fq.powerSeriesPart ^ ij.2))
      = 0 := by
  apply ofPowerSeries_injective (Γ := ℤ) (R := E)
  set Fp := fp.powerSeriesPart
  set Fq := fq.powerSeriesPart
  have h := congrArg (fun z => single ((p * q : ℕ) : ℤ) (1 : E) * z) hrel
  simp only [mul_zero] at h
  rw [laurent_decomp hop, laurent_decomp hoq] at h
  rw [map_zero, ← h]
  simp only [map_add, map_sub, map_sum, mul_add, mul_sub, Finset.mul_sum, single_mul_pow]
  congr 1
  · congr 1
    · rw [← mul_assoc, single_mul_single, one_mul, map_pow]
      have : ((p * q : ℕ) : ℤ) + p * -(q : ℤ) = 0 := by push_cast; ring
      rw [this, single_zero_one, one_mul]
    · rw [← mul_assoc, single_mul_single, one_mul, map_pow]
      have : ((p * q : ℕ) : ℤ) + q * -(p : ℤ) = 0 := by push_cast; ring
      rw [this, single_zero_one, one_mul]
  · refine Finset.sum_congr rfl (fun ij hij => ?_)
    rw [mem_S] at hij
    rw [PowerSeries.smul_eq_C_mul, ← C_mul_eq_smul, map_mul, ofPowerSeries_C,
      mul_left_comm (single ((p * q : ℕ) : ℤ) (1 : E)) (HahnSeries.C (γ ij))]
    congr 1
    rw [map_mul, map_mul, map_pow, ← map_pow, ofPowerSeries_X_pow]
    have e : ((p * q : ℕ) : ℤ) + (ij.1 * -(p : ℤ) + ij.2 * -(q : ℤ)) = ((nn p q ij : ℕ) : ℤ) := by
      unfold nn
      have : p * ij.1 + q * ij.2 ≤ p * q := hij.2.2.le
      push_cast [Nat.cast_sub this]; ring
    have key : single ((p * q : ℕ) : ℤ) (1 : E) *
          ((single (ij.1 * -(p : ℤ)) 1 * ofPowerSeries ℤ E (Fp ^ ij.1)) *
            (single (ij.2 * -(q : ℤ)) 1 * ofPowerSeries ℤ E (Fq ^ ij.2)))
        = single (((p * q : ℕ) : ℤ) + (ij.1 * -(p : ℤ) + ij.2 * -(q : ℤ))) (1 : E) *
            (ofPowerSeries ℤ E (Fp ^ ij.1) * ofPowerSeries ℤ E (Fq ^ ij.2)) := by
      rw [show single ((p * q : ℕ) : ℤ) (1 : E) *
          ((single (ij.1 * -(p : ℤ)) 1 * ofPowerSeries ℤ E (Fp ^ ij.1)) *
            (single (ij.2 * -(q : ℤ)) 1 * ofPowerSeries ℤ E (Fq ^ ij.2))) =
          single ((p * q : ℕ) : ℤ) (1 : E) * (single (ij.1 * -(p : ℤ)) 1 * single (ij.2 * -(q : ℤ)) 1) *
            (ofPowerSeries ℤ E (Fp ^ ij.1) * ofPowerSeries ℤ E (Fq ^ ij.2)) by ring]
      rw [single_mul_single, single_mul_single, one_mul, one_mul]
    rw [key, e]

/-- 主结论（Laurent 形式）：非阿基米德 |γ| ≤ 1，且存在只依赖 p、q 的 C 使 |γ| ≤ C。 -/
theorem gamma_bounds_laurent (hp : 0 < p) (hcop : Nat.Coprime p q) :
    ∃ C : ℝ, ∀ (E : Type) [Field E] (v : AbsoluteValue E ℝ) (fp fq : LaurentSeries E),
      fp.order = -(p : ℤ) → fq.order = -(q : ℤ) → fp.leadingCoeff = 1 → fq.leadingCoeff = 1 →
      (∀ m, v (fp.coeff m) ≤ 1) → (∀ m, v (fq.coeff m) ≤ 1) → ∀ γ : ℕ × ℕ → E,
      (fq ^ p - fp ^ q + ∑ ij ∈ S p q, γ ij • (fp ^ ij.1 * fq ^ ij.2) = 0) →
      ∀ ij ∈ S p q, v (γ ij) ≤ C ∧ (IsNonarchimedean v → v (γ ij) ≤ 1) := by
  obtain ⟨C, hC⟩ := gamma_le_arch hp hcop
  refine ⟨C, ?_⟩
  intro E _ v fp fq hop hoq hlp hlq hbp hbq γ hrel ij hij
  have hrel' := ps_relation hop hoq γ hrel
  have c1 : ∀ {f : LaurentSeries E}, f.leadingCoeff = 1 → constantCoeff f.powerSeriesPart = 1 := by
    intro f hf
    rw [← coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero, ← HahnSeries.leadingCoeff_eq, hf]
  have b1 : ∀ {f : LaurentSeries E}, (∀ m, v (f.coeff m) ≤ 1) → ∀ m, v (coeff m f.powerSeriesPart) ≤ 1 := by
    intro f hf m
    rw [LaurentSeries.powerSeriesPart_coeff]; exact hf _
  exact ⟨hC E v _ _ (c1 hlp) (c1 hlq) (b1 hbp) (b1 hbq) γ hrel' ij hij,
    fun hv => gamma_le_one_na hp hcop v hv (c1 hlp) (c1 hlq) (b1 hbp) (b1 hbq) γ hrel' ij hij⟩

end Main

end DLF2a
