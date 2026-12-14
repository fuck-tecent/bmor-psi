import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- ElementaryPsiInteger.lean
section
namespace Erdos708.ElementaryPsi
open Finset
def lcmUpto (n : ℕ) : ℕ := (Icc 1 n).lcm id
theorem lcmUpto_ne_zero (n : ℕ) : lcmUpto n ≠ 0 := by
  simp [lcmUpto]
theorem lcmUpto_factorization (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (lcmUpto n).factorization p = p.log n := by
  rw [lcmUpto, Finset.factorization_lcm (fun _ _ ↦ by grind)]
  have hp1 := hp.one_lt
  refine le_antisymm ?_ ?_
  · simp only [Finset.sup_le_iff, mem_Icc, and_imp]
    exact fun m _ h ↦ Nat.le_log_of_pow_le hp1
      ((Nat.le_of_dvd (by grind) (Nat.ordProj_dvd m p)).trans h)
  by_cases hn : p ≤ n
  · have hpw := Nat.pow_log_le_self p (x := n) (lt_of_lt_of_le hp.pos hn).ne'
    grw [← le_sup (b := p ^ p.log n) (by grind)]
    simp [hp]
  · simp [Nat.log_of_lt (Nat.lt_of_not_ge hn)]
theorem log_le_log_add_choose {n m p : ℕ} (hp : p.Prime)
    (hm : m ≤ n) (hb : n ≤ 2*m) :
    p.log n ≤ p.log m + (n.choose m).factorization p := by
  by_cases he : p.log n ≤ p.log m
  · exact he.trans (Nat.le_add_right _ _)
  have hmn : 0 < n := by
    by_contra! hn
    have : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    simp at he
  let k := p.log n
  have hkn : p^k ≤ n := Nat.pow_log_le_self _ hmn.ne'
  have hmk : m < p^k := by
    exact Nat.lt_pow_of_log_lt hp.one_lt (Nat.lt_of_not_ge he)
  have hbig : n < p ^ (p.log m + 2) := by
    have h1 : m < p ^ (p.log m+1) := Nat.lt_pow_succ_log_self hp.one_lt _
    have h2 := Nat.mul_lt_mul_of_pos_left h1 (by decide : 0 < (2:ℕ))
    have h3 := Nat.mul_le_mul_right (p ^ (p.log m+1)) hp.two_le
    calc
      n ≤ 2*m := hb
      _ < 2 * p ^ (p.log m+1) := h2
      _ ≤ p * p ^ (p.log m+1) := h3
      _ = p ^ (p.log m+2) := (pow_succ' _ _).symm
  have hcap : p.log n < p.log m + 2 := Nat.log_lt_of_lt_pow hmn.ne' hbig
  have hk0 : 0 < k := by change 0 < p.log n; omega
  have hmem : k ∈ (Ico 1 (k+1)).filter (fun i ↦ p^i ≤ m % p^i + (n-m) % p^i) := by
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨hk0, Nat.lt_succ_self _⟩, ?_⟩
    rw [Nat.mod_eq_of_lt hmk, Nat.mod_eq_of_lt (by omega : n-m < p^k)]
    omega
  have hC : 1 ≤ (n.choose m).factorization p := by
    rw [Nat.factorization_choose hp hm (show p.log n < k+1 from Nat.lt_succ_self _)]
    exact card_pos.mpr ⟨_,hmem⟩
  omega
theorem lcm_dvd_mid_binomial {n m : ℕ} (hm : m ≤ n) (hb : n ≤ 2*m) :
    lcmUpto n ∣ lcmUpto m * n.choose m := by
  have hcn : n.choose m ≠ 0 := (Nat.choose_pos hm).ne'
  rw [← Nat.factorization_prime_le_iff_dvd (lcmUpto_ne_zero n)
      (Nat.mul_ne_zero (lcmUpto_ne_zero m) hcn)]
  intro p hp
  rw [Nat.factorization_mul (lcmUpto_ne_zero m) hcn, Finsupp.add_apply,
    lcmUpto_factorization _ hp, lcmUpto_factorization _ hp]
  exact log_le_log_add_choose hp hm hb
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem psi_integer_small :
    ∀ n : Fin 126, lcmUpto n.val ^ 125 ≤ 2 ^ (252*n.val) := by
  decide +kernel
theorem psi_integer (n : ℕ) : lcmUpto n ^ 125 ≤ 2 ^ (252*n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 126
    · exact psi_integer_small ⟨n,hn⟩
    let m := (n+1)/2
    have hm : m ≤ n := by omega
    have hml : m < n := by omega
    have h2 : n ≤ 2*m := by omega
    have bd := Nat.le_of_dvd (Nat.mul_pos
      (Nat.pos_of_ne_zero (lcmUpto_ne_zero m)) (Nat.choose_pos hm))
      (lcm_dvd_mid_binomial hm h2)
    have hc : (n.choose m)^125 ≤ (2^n)^125 :=
      Nat.pow_le_pow_left (Nat.choose_le_two_pow n m) _
    calc
      lcmUpto n ^ 125 ≤ (lcmUpto m * n.choose m) ^ 125 := Nat.pow_le_pow_left bd _
      _ = lcmUpto m ^ 125 * (n.choose m)^125 := mul_pow _ _ _
      _ ≤ 2^(252*m) * (2^n)^125 := Nat.mul_le_mul (ih _ hml) hc
      _ = 2^(252*m+n*125) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2^(252*n) := Nat.pow_le_pow_right (by decide) (by omega)
end Erdos708.ElementaryPsi
end

-- FloorAll.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
def rows (X : ℝ) := Finset.Icc 1 ⌊X⌋₊
theorem row_mem {n : ℕ} {X : ℝ} (hx : 0 ≤ X) :
    n ∈ rows X ↔ 0 < n ∧ (n:ℝ) ≤ X := by
  simp only [rows, mem_Icc, Nat.le_floor_iff hx]
  rfl
theorem row_prod {n m : ℕ} {X : ℝ} (hx : 0 ≤ X) :
    n ∈ rows X ∧ m ∈ rows (X/n) ↔ n*m ∈ rows X := by
  rw [row_mem hx, row_mem (div_nonneg hx (Nat.cast_nonneg _)), row_mem hx]
  constructor
  · rintro ⟨⟨hn,_⟩,hm,h⟩
    refine ⟨Nat.mul_pos hn hm, ?_⟩
    rw [Nat.cast_mul, mul_comm]
    exact (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mp h
  rintro ⟨hnm,hx'⟩
  have hn : 0<n := Nat.pos_of_mul_pos_right hnm
  have hm : 0<m := Nat.pos_of_mul_pos_left hnm
  have hle : n ≤ n*m := Nat.le_mul_of_pos_right _ hm
  refine ⟨⟨hn,(show (n:ℝ) ≤ ↑(n*m) by exact_mod_cast hle).trans hx'⟩,hm,?_⟩
  apply (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr
  rwa [mul_comm, ← Nat.cast_mul]
theorem convolution {a l : ℕ → ℝ} (h : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = l n)
    (f : ℕ → ℝ) {X : ℝ} (hx : 0 ≤ X) :
    (∑ n ∈ rows X, a n * ∑ m ∈ rows (X/n), f (n*m)) =
      ∑ n ∈ rows X, l n * f n := by
  calc
    _ = ∑ p ∈ (rows X).sigma (fun n => rows (X/n)), a p.1 * f (p.1*p.2) := by
      rw [sum_sigma]
      simp only [Finset.mul_sum]
    _ = ∑ p ∈ (rows X).sigma Nat.divisors, a p.2 * f p.1 := by
      apply sum_bij (fun p _ => ⟨p.1*p.2,p.1⟩)
      · rintro ⟨n,m⟩ hnm
        have hrow : n*m ∈ rows X := (row_prod hx).mp (mem_sigma.mp hnm)
        exact mem_sigma.mpr ⟨hrow,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,((row_mem hx).mp hrow).1.ne'⟩⟩
      · rintro ⟨n,m⟩ hn ⟨o,r⟩ _ he
        have h₁ : n*m = o*r := congrArg Sigma.fst he
        have h₂ : n = o := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
        subst o
        have h₃ : 0<n := ((row_mem hx).mp (mem_sigma.mp hn).1).1
        rw [Nat.mul_left_cancel h₃ h₁]
      · rintro ⟨n,m⟩ hp
        obtain ⟨hn,hd⟩ := mem_sigma.mp hp
        have hd' : m ∣ n := (Nat.mem_divisors.mp hd).1
        refine ⟨⟨m,n/m⟩, mem_sigma.mpr ((row_prod hx).mpr ?_), ?_⟩
        · simpa only [Nat.mul_div_cancel' hd'] using hn
        simp only [Nat.mul_div_cancel' hd']
      · intro p _
        rfl
    _ = _ := by
      rw [sum_sigma]
      apply sum_congr rfl
      intro n hn
      change (∑ d ∈ n.divisors, a d * f n) = l n * f n
      rw [← sum_mul, h n ((row_mem hx).mp hn).1]
end
end Erdos708.FloorKernels
namespace Erdos708.FloorKernels
open Finset
noncomputable section
def T (a : ℕ → ℝ) (X : ℝ) (f : ℝ → ℝ) := ∑ n ∈ rows X, a n * f (X/n) / X
def harmonic (x : ℝ) := ∑ n ∈ rows x, (1:ℝ)/n
def E (a : ℕ → ℝ) (X x γ : ℝ) := (∑ n ∈ rows X, a n/n) - x + γ
def F (a l : ℕ → ℝ) (X x γ : ℝ) :=
  (∑ n ∈ rows X, a n/n*(x-l n)) - x^2/2 + γ*x
def second (log : ℝ → ℝ) (t : ℝ) := t*(harmonic t - log t)
theorem T_first (a : ℕ → ℝ) {X : ℝ} (hx : 0 < X) (x γ : ℝ) :
    T a X id = x - γ + E a X x γ := by
  unfold E
  rw [show x - γ + ((∑ n ∈ rows X, a n/n) - x + γ) = ∑ n ∈ rows X, a n/n by ring]
  apply sum_congr rfl
  intro n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast ((row_mem hx.le).mp hn).1
  simp only [id]
  field_simp
theorem T_second {a l : ℕ → ℝ} (h : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = l n)
    (log : ℝ → ℝ) {X : ℝ} (hx : 0 < X) (x γ : ℝ)
    (hl : ∀ n ∈ rows X, log (X/n) = x-l n) :
    T a X (second log) =
      γ*x + ((∑ n ∈ rows X, l n/n) - x^2/2) - F a l X x γ := by
  have hc := convolution h (fun n => (1:ℝ)/n) hx.le
  simp only [Nat.cast_mul, one_div, mul_inv_rev, ← Finset.sum_mul] at hc
  calc
    _ = ∑ n ∈ rows X, (a n * ((∑ m ∈ rows (X/n), (m:ℝ)⁻¹) * (n:ℝ)⁻¹) - a n/n*(x-l n)) := by
      apply sum_congr rfl
      intro n hn
      have hn' : (0:ℝ)<n := by exact_mod_cast ((row_mem hx.le).mp hn).1
      simp only [second, harmonic, hl n hn, one_div]
      field_simp
    _ = _ := by
      rw [sum_sub_distrib, hc]
      simp only [F, div_eq_mul_inv]
      ring
end
end Erdos708.FloorKernels
namespace Erdos708.FloorKernels
open Finset
noncomputable section
def floorK (k t : ℝ) := (⌊t/k⌋₊ : ℝ)
def triK (k t : ℝ) := floorK k t - floorK k t * (floorK k t+1)/(2*(t/k))
def L (l : ℕ → ℝ) (X : ℝ) := ∑ n ∈ rows X, l n
def J (l : ℕ → ℝ) (X : ℝ) := ∑ n ∈ rows X, l n * (1-n/X)
theorem sum_to (m : ℕ) : (∑ j ∈ Icc 1 m, (j:ℝ)) = (m:ℝ)*(m+1)/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, sum_insert (by simp), ih, Nat.cast_succ]
    ring
theorem sum_tri {v : ℝ} :
    (∑ j ∈ rows v, (1 - (j:ℝ)/v)) =
      (⌊v⌋₊ : ℝ) - (⌊v⌋₊ : ℝ) * ((⌊v⌋₊ : ℝ)+1)/(2*v) := by
  simp only [rows, sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul, sum_to, sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [mul_inv_rev]
  ring
theorem rows_sub {k X : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ X) : rows (X/k) ⊆ rows X := by
  intro n hn
  obtain ⟨hn,hm⟩ := (row_mem (div_nonneg hx (by linarith : 0 ≤ k))).mp hn
  exact (row_mem hx).mpr ⟨hn,hm.trans (div_le_self hx hk)⟩
theorem weighted {a l : ℕ → ℝ} (h : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = l n)
    (f : ℕ → ℝ) {k X : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ X) :
    (∑ n ∈ rows X, a n * ∑ m ∈ rows (X/k/n), f (n*m)) =
      ∑ n ∈ rows (X/k), l n * f n := by
  rw [← convolution h f (div_nonneg hx (by linarith : 0 ≤ k))]
  symm
  apply sum_subset (rows_sub hk hx)
  intro n hn hnot
  have hn' := ((row_mem hx).mp hn).1
  have hn'' : (0:ℝ)<n := by exact_mod_cast hn'
  have hu : X/k < n := lt_of_not_ge fun hle =>
    hnot ((row_mem (div_nonneg hx (by linarith : 0 ≤ k))).mpr ⟨hn',hle⟩)
  have hem : rows (X/k/n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hj,h⟩ := (row_mem (div_nonneg (div_nonneg hx (by linarith : 0 ≤ k)) hn''.le)).mp hj
    have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
    exact (div_lt_one hn'').mpr hu |>.not_ge (h1.trans h)
  simp [hem]
theorem T_floor {a l : ℕ → ℝ} (h : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = l n)
    {k X : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ X) :
    T a X (floorK k) = L l (X/k)/X := by
  have hh := weighted h (fun _ => 1) hk hx
  simp only [sum_const, rows, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at hh
  unfold T floorK L
  simp_rw [div_right_comm X _ k]
  simp only [div_eq_mul_inv, ← sum_mul]
  simp only [rows, div_eq_mul_inv] at hh ⊢
  rw [hh]
theorem T_triangle {a l : ℕ → ℝ} (h : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = l n)
    {k X : ℝ} (hk : 1 ≤ k) (hx : 0 < X) :
    T a X (triK k) = J l (X/k)/X := by
  unfold T J
  rw [← weighted h (fun m => 1-(m:ℝ)/(X/k)) hk hx.le]
  simp only [div_eq_mul_inv, ← sum_mul]
  apply congrArg (· * X⁻¹)
  apply sum_congr rfl
  intro n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast ((row_mem hx.le).mp hn).1
  have hk' : 0 < k := by linarith
  have hi (m : ℕ) : (↑(n*m):ℝ) * (X*k⁻¹)⁻¹ = (m:ℝ)/(X/k/n) := by
    rw [Nat.cast_mul]
    field_simp
  simp_rw [hi]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv X k, sum_tri]
  unfold triK floorK
  rw [div_right_comm X n k]
end
end Erdos708.FloorKernels
namespace Erdos708.FloorKernels
open Finset
noncomputable section
def MassBound (a : ℕ → ℝ) (B : ℝ) :=
  ∀ X : ℝ, 0 < X → (∑ n ∈ rows X, a n) ≤ B*X
def LocalBound (m e d : ℝ) (f : ℝ → ℝ) :=
  (∀ t : ℝ, 1 ≤ t → t ≤ m → f t ≤ e) ∧ (∀ t : ℝ, m < t → f t ≤ d)
theorem two_cells {a : ℕ → ℝ} {B m e d X : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hmass : MassBound a B)
    (hm : 1 ≤ m) (he : 0 ≤ e) (hd : 0 ≤ d) (hx : 0 < X)
    {f : ℝ → ℝ} (h : LocalBound m e d f) :
    T a X f ≤ B*(e+d/m) := by
  have hm' : 0 < m := by linarith
  have hsub := rows_sub hm hx.le
  have heq : (∑ n ∈ rows X, if n ∈ rows (X/m) then a n * d else 0) =
      ∑ n ∈ rows (X/m), a n * d := by
    rw [← sum_filter]
    congr 1
    ext n
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun h => hsub h)
  have hsum : (∑ n ∈ rows X, a n * f (X/n)) ≤
      ∑ n ∈ rows X, (a n * e + if n ∈ rows (X/m) then a n * d else 0) := by
    apply sum_le_sum
    intro n hn
    obtain ⟨hn₁,hn₂⟩ := (row_mem hx.le).mp hn
    have hn' : (0:ℝ)<n := by exact_mod_cast hn₁
    by_cases hv : X/n ≤ m
    · have hle := h.1 _ ((one_le_div hn').mpr hn₂) hv
      apply (mul_le_mul_of_nonneg_left hle (ha n)).trans
      apply le_add_of_nonneg_right
      split
      · exact mul_nonneg (ha n) hd
      exact le_rfl
    have hh := lt_of_not_ge hv
    have hn'': n ∈ rows (X/m) := by
      apply (row_mem (div_nonneg hx.le hm'.le)).mpr
      refine ⟨hn₁,(le_div_iff₀ hm').mpr ?_⟩
      rw [mul_comm]
      exact ((lt_div_iff₀ hn').mp hh).le
    rw [ite_eq_left hn'']
    exact (mul_le_mul_of_nonneg_left (h.2 _ hh) (ha n)).trans
      (le_add_of_nonneg_left (mul_nonneg (ha n) he))
  rw [sum_add_distrib, heq, ← sum_mul, ← sum_mul] at hsum
  have hfin := hsum.trans (add_le_add
    (mul_le_mul_of_nonneg_right (hmass X hx) he)
    (mul_le_mul_of_nonneg_right (hmass _ (div_pos hx hm')) hd))
  unfold T
  simp only [div_eq_mul_inv, ← sum_mul]
  apply (mul_le_mul_of_nonneg_right hfin (inv_nonneg.mpr hx.le)).trans
  field_simp
  linarith
end
end Erdos708.FloorKernels
end

-- FloorLP.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
variable {ι : Type*}
def atom (b : Bool) (k : ℝ) := if b then triK k else floorK k
def slope (b : Bool) (k : ℝ) : ℝ := if b then 1/(2*k) else 1/k
def bias (log : ℝ → ℝ) (b : Bool) (k : ℝ) : ℝ :=
  if b then (-log k/2 -3/4)/k else (-log k-1)/k
structure Mix (ι : Type*) where
  cells : Finset ι
  isTri : ι → Bool
  width : ι → ℝ
  coeff : ι → ℝ
  admissible : ∀ i ∈ cells, 1 ≤ width i
namespace Mix
variable (P : Mix ι)
def eval (t : ℝ) : ℝ := ∑ i ∈ P.cells, P.coeff i * atom (P.isTri i) (P.width i) t
def linear : ℝ := ∑ i ∈ P.cells, P.coeff i * slope (P.isTri i) (P.width i)
def offset (log : ℝ → ℝ) : ℝ := ∑ i ∈ P.cells, P.coeff i * bias log (P.isTri i) (P.width i)
def mass : ℝ := ∑ i ∈ P.cells, |P.coeff i|
end Mix
variable {a l : ℕ → ℝ} {X : ℝ} {log : ℝ → ℝ} {x τ : ℝ}
structure FactorialControl (l : ℕ → ℝ) (log : ℝ → ℝ) (X x τ : ℝ) : Prop where
  floor : ∀ k : ℝ, 1 ≤ k → |L l (X/k)/X - (x-log k-1)/k| ≤ τ
  tri : ∀ k : ℝ, 1 ≤ k → |J l (X/k)/X - ((x-log k)/2-3/4)/k| ≤ τ
theorem atom_bound (h : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = l n) (hx : 0 < X)
    (hc : FactorialControl l log X x τ) (b : Bool) {k : ℝ} (hk : 1 ≤ k) :
    |T a X (atom b k) - (x*slope b k+bias log b k)| ≤ τ := by
  cases b
  · simp only [atom, Bool.false_eq_true, ↓reduceIte, slope, bias]
    rw [T_floor h hk hx.le, show x*(1/k)+(-log k-1)/k=(x-log k-1)/k by ring]
    exact hc.floor k hk
  simp only [atom, ↓reduceIte, slope, bias]
  rw [T_triangle h hk hx, show x*(1/(2*k))+(-log k/2-3/4)/k=((x-log k)/2-3/4)/k by ring]
  exact hc.tri k hk
theorem T_eval (P : Mix ι) :
    T a X P.eval = ∑ i ∈ P.cells, P.coeff i * T a X (atom (P.isTri i) (P.width i)) := by
  unfold T Mix.eval
  simp only [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro n _
  ring
theorem T_cost (h : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = l n) (hx : 0 < X)
    (hc : FactorialControl l log X x τ) (P : Mix ι) (σ : ℝ) (hs : |σ| ≤ 1) :
    σ*(T a X P.eval - x*P.linear - P.offset log) ≤ P.mass * τ := by
  rw [T_eval]
  unfold Mix.linear Mix.offset Mix.mass
  rw [Finset.mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  let e := T a X (atom (P.isTri i) (P.width i)) -
    (x*slope (P.isTri i) (P.width i)+bias log (P.isTri i) (P.width i))
  have he : |e| ≤ τ := atom_bound h hx hc _ (P.admissible i hi)
  calc
    _ = σ * (P.coeff i * e) := by dsimp [e]; ring
    _ ≤ |σ * (P.coeff i * e)| := le_abs_self _
    _ ≤ |P.coeff i| * τ := by
      rw [abs_mul, abs_mul]
      apply (mul_le_mul_of_nonneg_right hs (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
theorem T_diff (f g : ℝ → ℝ) (σ : ℝ) :
    T a X (fun t => σ*(f t-g t)) = σ*(T a X f-T a X g) := by
  unfold T
  rw [← sum_sub_distrib, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring
theorem LP (h : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = l n) (hx : 0 < X)
    (hc : FactorialControl l log X x τ) (P : Mix ι) {σ B m e d : ℝ}
    (hs : |σ| ≤ 1) (ha : ∀ n, 0 ≤ a n) (hmass : MassBound a B)
    (hm : 1 ≤ m) (he : 0 ≤ e) (hd : 0 ≤ d)
    {f : ℝ → ℝ} (hl : LocalBound m e d (fun t => σ*(f t-P.eval t))) :
    σ*(T a X f-x*P.linear) ≤ σ * P.offset log + P.mass*τ + B*(e+d/m) := by
  have h₁ := T_cost h hx hc P σ hs
  have h₂ := two_cells ha hmass hm he hd hx hl
  rw [T_diff] at h₂
  linarith only [h₁,h₂]
end
end Erdos708.FloorKernels
end

-- FloorSecant.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
structure LogLaws (g : ℝ → ℝ) : Prop where
  one : g 1 = 0
  mono : ∀ {x y}, 0 < x → x ≤ y → g x ≤ g y
  tangent : ∀ {x y}, 0 < x → 0 < y → x * (g y - g x) ≤ y - x
  ratio : ∀ {x y}, 0 < x → 0 < y → g (x/y) = g x - g y
def U (g : ℝ → ℝ) (t : ℝ) := t * (g t - 1)
def V (g : ℝ → ℝ) (t : ℝ) := t^2 * (g t/2-3/4)
def Ld (g : ℝ → ℝ) (n : ℕ) := ∑ j ∈ Icc 1 n, g j
def Jd (g : ℝ → ℝ) (n : ℕ) (y : ℝ) := ∑ j ∈ Icc 1 n, g j * (y-j)
namespace LogLaws
variable {g : ℝ → ℝ} (h : LogLaws g) {x y X : ℝ}
include h
theorem secant (hx : 0 < x) (hy : 0 < y) :
    (y-x)*g x ≤ U g y-U g x ∧ U g y-U g x ≤ (y-x)*g y := by
  unfold U
  constructor <;> linarith only [h.tangent hx hy, h.tangent hy hx]
theorem quad (hx : 1 ≤ x) (hy : x ≤ y) (hz : y-x ≤ 1) (hX : y ≤ X) (hX' : 1/2 ≤ g X) :
    (y-x)*(U g x + 1 + g x) - (y-x)*(1+g X) ≤ V g y-V g x ∧
      V g y-V g x ≤ (y-x)*(U g x+1+g X) := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < y := by linarith
  have h2 : 0 ≤ y-x := by linarith
  have hxg : 0 ≤ g x := by linarith only [h.one, h.mono zero_lt_one hx]
  have hxy := h.mono h0 hy
  have hyX := h.mono h1 hX
  have hraw : (y-x)*U g x + (y-x)^2*(g x/2-1/4) ≤ V g y - V g x ∧
      V g y - V g x ≤ (y-x)*U g y + (y-x)^2*(1/4-g y/2) := by
    unfold U V
    constructor
    · linarith only [mul_le_mul_of_nonneg_left (h.tangent h1 h0) h1.le]
    · linarith only [mul_le_mul_of_nonneg_left (h.tangent h0 h1) h0.le]
  constructor
  · apply le_trans _ hraw.1
    rw [sq]
    by_cases hc : 1/2 ≤ g x
    · linarith only [mul_le_mul_of_nonneg_left (hxy.trans hyX) h2,
        mul_nonneg (mul_nonneg h2 h2) (show 0 ≤ g x/2-1/4 by linarith)]
    have hc' : g x/2-1/4 ≤ 0 := by linarith
    have ht : g x-g X ≤ (y-x)*(g x/2-1/4) := by
      apply le_trans _ (mul_le_mul_of_nonpos_right hz hc')
      linarith
    linarith only [mul_le_mul_of_nonneg_left ht h2]
  apply hraw.2.trans
  have hu : U g y-U g x ≤ g X :=
    (h.secant h0 h1).2.trans ((mul_le_of_le_one_left (hxg.trans hxy) hz).trans hyX)
  have hb : (y-x)*(1/4-g y/2) ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left (show 1/4-g y/2 ≤ 1 by linarith) h2)
    linarith
  linarith only [mul_le_mul_of_nonneg_left hu h2, mul_le_mul_of_nonneg_left hb h2]
theorem linear_nat (n : ℕ) (hn : 1 ≤ n) :
    U g n ≤ Ld g n ∧ Ld g n ≤ U g n+1+g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n=0
    · subst n
      norm_num [Ld,U,h.one]
    have hpos : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn'
    obtain ⟨hl,hu⟩ := h.secant hpos (show 0 < (n:ℝ)+1 by linarith)
    obtain ⟨il,iu⟩ := ih (by omega)
    have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    unfold Ld at *
    rw [he, sum_insert (by simp), Nat.cast_succ]
    constructor <;> linarith
omit h in
theorem Jd_change (g : ℝ → ℝ) (n : ℕ) (y : ℝ) :
    Jd g n y = Jd g n n + (y-n)*Ld g n := by
  unfold Jd Ld
  rw [Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring
theorem step (hX : 1/2 ≤ g X) (n : ℕ) (hn : 1 ≤ n) (hny : (n:ℝ) ≤ y)
    (hy : y ≤ X) (hz : y-(n:ℝ) ≤ 1)
    (ih : |Jd g n n - V g n| ≤ n*(1+g X)) :
    |Jd g n y - V g y| ≤ y*(1+g X) := by
  obtain ⟨ha,hb⟩ := abs_le.mp ih
  obtain ⟨hc,hd⟩ := h.quad (by exact_mod_cast hn : (1:ℝ)≤n) hny hz hy hX
  obtain ⟨he,hf⟩ := h.linear_nat n hn
  have hg := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hny)
  have hh := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hny)
  rw [Jd_change]
  apply abs_le.mpr
  constructor <;> linarith
theorem quad_nat (hX : 1/2 ≤ g X) (n : ℕ) (hn : 1 ≤ n) (hnX : (n:ℝ) ≤ X) :
    |Jd g n n - V g n| ≤ n*(1+g X) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n=0
    · subst n
      norm_num [Jd,V,h.one]
      linarith
    have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    have hj : Jd g (n+1) ↑(n+1) = Jd g n ↑(n+1) := by
      unfold Jd
      rw [he,sum_insert (by simp)]
      simp
    rw [hj]
    rw [Nat.cast_succ] at hnX ⊢
    exact h.step hX n (by omega) (by linarith) hnX (by linarith) (ih (by omega) (by linarith))
theorem est (hX : 1/2 ≤ g X) (hy : 0 < y) (hyX : y ≤ X) :
    |L (fun n => g n) y - U g y| ≤ 1+g X ∧
    |Jd g ⌊y⌋₊ y - V g y| ≤ y*(1+g X) := by
  by_cases hsmall : y < 1
  · have he : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hsmall
    have hgy := h.mono hy hsmall.le
    have ht := h.tangent hy zero_lt_one
    rw [h.one] at ht hgy
    have hp := mul_le_mul_of_nonneg_left hgy hy.le
    have hu := mul_le_mul_of_nonneg_left ht hy.le
    have hv := mul_le_mul_of_nonneg_left hX hy.le
    have hw := mul_le_mul_of_nonneg_left hp hy.le
    simp only [L,rows,he,Jd, U,V, Finset.Icc_eq_empty_of_lt (show 0 < (1:ℕ) by decide),sum_empty]
    constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith
  have hn : 1 ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy.le).mpr (by simpa using le_of_not_gt hsmall)
  have hx : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy.le
  have h1 : (1:ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast hn
  have hz : y-(⌊y⌋₊:ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one y]
  refine ⟨?_, h.step hX _ hn hx hyX hz (h.quad_nat hX _ hn (hx.trans hyX))⟩
  change |Ld g ⌊y⌋₊ - U g y| ≤ _
  have hpos : (0:ℝ) < ⌊y⌋₊ := by linarith
  obtain ⟨a,b⟩ := h.secant hpos hy
  obtain ⟨d,e⟩ := h.linear_nat ⌊y⌋₊ hn
  have f := h.mono hpos hx
  have l := h.mono hy hyX
  have m := h.mono zero_lt_one h1
  have hb := mul_le_of_le_one_left (show 0 ≤ g y by linarith [h.one]) hz
  have ha := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ g ⌊y⌋₊ by linarith [h.one])
  apply abs_le.mpr
  constructor <;> linarith
end LogLaws
end
end Erdos708.FloorKernels
namespace Erdos708.FloorKernels
open Finset
noncomputable section
theorem J_eq (g : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    J (fun n => g n) x = Jd g ⌊x⌋₊ x / x := by
  unfold J Jd rows
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply sum_congr rfl
  intro n _
  field_simp
theorem factorial_bound {g : ℝ → ℝ} (h : LogLaws g)
    (hY : g 250000 ≤ 13) {X : ℝ} (hx : 250000 ≤ X) :
    FactorialControl (fun n => g n) g X (g X) (14/250000) := by
  have hx' : 0 < X := by linarith
  have hX : 1/2 ≤ g X := by
    have hm := h.mono (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ X by linarith)
    linarith [h.tangent (by norm_num : (0:ℝ)<2) zero_lt_one,h.one]
  have hbound : 1+g X ≤ X*(14/250000) := by
    linarith [h.tangent (by norm_num : (0:ℝ)<250000) hx']
  constructor
  · intro k hk
    have hk' : 0 < k := by linarith
    have hu := (h.est hX (div_pos hx' hk') (div_le_self hx'.le hk)).1
    rw [show (g X-g k-1)/k = U g (X/k)/X by
      unfold U; rw [h.ratio hx' hk']; field_simp]
    rw [← sub_div,abs_div,abs_of_pos hx']
    apply (div_le_iff₀ hx').mpr
    exact hu.trans (by rwa [mul_comm])
  intro k hk
  have hk' : 0 < k := by linarith
  have hy := div_pos hx' hk'
  have hu := (h.est hX hy (div_le_self hx'.le hk)).2
  rw [show ((g X-g k)/2-3/4)/k = V g (X/k)/(X/k)/X by
    unfold V; rw [h.ratio hx' hk']; field_simp]
  rw [J_eq g hy, ← sub_div, ← sub_div,abs_div,abs_div,abs_of_pos hx',abs_of_pos hy]
  apply (div_le_iff₀ hx').mpr
  apply (div_le_iff₀ hy).mpr
  exact hu.trans (by rw [mul_comm, mul_comm (14/250000:ℝ)]; exact mul_le_mul_of_nonneg_right hbound hy.le)
end
end Erdos708.FloorKernels
end

-- FloorBundle.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
def SignedCert (g f : ℝ → ℝ) (σ slope bound : ℝ) : Prop :=
  ∃ (P : Mix ℕ) (e d : ℝ), 0 ≤ e ∧ 0 ≤ d ∧ P.linear = slope ∧
    LocalBound 300 e d (fun t => σ*(f t - P.eval t)) ∧
    σ*P.offset g + P.mass*(14/250000) + 1.4*(e+d/300) ≤ bound
def Between (g f : ℝ → ℝ) (s lo hi : ℝ) :=
  SignedCert g f 1 s hi ∧ SignedCert g f (-1) s (-lo)
structure FloorCertificate (g : ℝ → ℝ) (γ : ℝ) : Prop where
  first : Between g id 1 (-0.11-γ) (0.11-γ)
  harmonic : Between g (second g) γ (-0.292+28/250000) (-0.231-28/250000)
  count : Between g (fun _ => 1) 0 0.916 1.081
structure Elementary (a : ℕ → ℝ) (g : ℝ → ℝ) : Prop where
  pos : ∀ n, 0 ≤ a n
  divisor : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = g n
  mass : MassBound a 1.4
  ll : LogLaws g
  cap : g 250000 ≤ 13
variable {a : ℕ → ℝ} {g f : ℝ → ℝ} {s lo hi γ X : ℝ}
theorem Between.pay (C : Between g f s lo hi) (H : Elementary a g)
    (hx : 250000 ≤ X) :
    lo ≤ T a X f-g X*s ∧ T a X f-g X*s ≤ hi := by
  have hpos : 0 < X := by linarith
  have hc := factorial_bound H.ll H.cap hx
  obtain ⟨⟨P,e,d,he,hd,hP,hL,hA⟩,⟨Q,r,t,hr,ht,hQ,hR,hB⟩⟩ := C
  have hu := (LP H.divisor hpos hc P (by norm_num : |(1:ℝ)|≤1) H.pos H.mass
    (by norm_num) he hd hL).trans hA
  have hl := (LP H.divisor hpos hc Q (by norm_num : |(-1:ℝ)|≤1) H.pos H.mass
    (by norm_num) hr ht hR).trans hB
  rw [hP] at hu
  rw [hQ] at hl
  constructor <;> linarith
theorem FloorCertificate.first_bound (C : FloorCertificate g γ) (H : Elementary a g)
    (hx : 250000 ≤ X) : |E a X (g X) γ| ≤ 0.11 := by
  obtain ⟨hl,hu⟩ := C.first.pay H hx
  rw [T_first a (by linarith : 0<X) (g X) γ] at hl hu
  apply abs_le.mpr
  constructor <;> linarith
theorem FloorCertificate.psi_bound (C : FloorCertificate g γ) (H : Elementary a g)
    (hx : 250000 ≤ X) :
    0.916*X ≤ ∑ n ∈ rows X, a n ∧ (∑ n ∈ rows X, a n) ≤ 1.081*X := by
  obtain ⟨hl,hu⟩ := C.count.pay H hx
  have hpos : 0 < X := by linarith
  have eq : T a X (fun _ => 1) = (∑ n ∈ rows X, a n)/X := by
    simp only [T, mul_one, div_eq_mul_inv, Finset.sum_mul]
  rw [eq,mul_zero,sub_zero] at hl hu
  exact ⟨(le_div_iff₀ hpos).mp hl,(div_le_iff₀ hpos).mp hu⟩
def tail (g : ℝ → ℝ) (X : ℝ) :=
    (∑ n ∈ rows X, g n/n) - (g X)^2/2
theorem FloorCertificate.second_bound (C : FloorCertificate g γ) (H : Elementary a g)
    (hx : 250000 ≤ X) {η : ℝ} (heta : |tail g X-η| ≤ 28/250000) :
    -0.292 ≤ η-F a (fun n => g n) X (g X) γ ∧
      η-F a (fun n => g n) X (g X) γ ≤ -0.231 := by
  obtain ⟨hl,hu⟩ := C.harmonic.pay H hx
  have hpos : 0 < X := by linarith
  have hh (n : ℕ) (hn : n ∈ rows X) : g (X/n) = g X-g n :=
    H.ll.ratio hpos (by exact_mod_cast ((row_mem hpos.le).mp hn).1)
  rw [T_second H.divisor g hpos (g X) γ hh] at hl hu
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp heta
  unfold tail at ht₁ ht₂
  constructor <;> linarith
end
end Erdos708.FloorKernels
end

-- FloorTail.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
def density (g : ℝ → ℝ) (x : ℝ) := g x / x
def primitive (g : ℝ → ℝ) (x : ℝ) := (g x)^2/2
namespace LogLaws
variable {g : ℝ → ℝ} (h : LogLaws g)
include h
theorem log_quad {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) (hz : y-x ≤ 1) :
    (y-x)*density g y - (1/x-1/y) ≤ primitive g y-primitive g x ∧
      primitive g y-primitive g x ≤ (y-x)*density g x + (1/x-1/y) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hxy := h.mono hx0 hy
  have hp : 0 ≤ g x := by linarith [h.one,h.mono zero_lt_one hx]
  have hm : 0 ≤ (g y+g x)/2 := by linarith
  have hi : (y-x)/y ≤ g y - g x := by
    apply (div_le_iff₀ hy0).mpr
    linarith [h.tangent hy0 hx0]
  have hj : g y-g x ≤ (y-x)/x := by
    apply (le_div_iff₀ hx0).mpr
    linarith [h.tangent hx0 hy0]
  have hd : 0 ≤ y-x := by linarith
  have hgap : (y-x)/y*((y-x)/x)/2 ≤ 1/x-1/y := by
    field_simp
    nlinarith
  have hgap' : (y-x)/x*((y-x)/x)/2 ≤ 1/x-1/y := by
    have haux : (y-x)*y ≤ 2*x := by nlinarith
    have hc := mul_le_mul_of_nonneg_left haux hd
    field_simp
    linarith
  unfold primitive density
  simp only [div_eq_mul_inv] at hi hj hgap hgap' ⊢
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hj (mul_nonneg hd (inv_nonneg.mpr hy0.le)),
      mul_le_mul_of_nonneg_right hi hm,hgap]
  linarith only [mul_le_mul_of_nonneg_left hj (mul_nonneg hd (inv_nonneg.mpr hx0.le)),
    mul_le_mul_of_nonneg_right hj hm,hgap']
omit h in
theorem tail_step (g : ℝ → ℝ) (n : ℕ) :
    tail g (n+1) - tail g n =
      density g (n+1) - (primitive g (n+1)-primitive g n) := by
  have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  have hfloor : ⌊(n:ℝ)+1⌋₊ = n+1 := by rw [← Nat.cast_succ, Nat.floor_natCast]
  unfold tail density primitive rows
  rw [hfloor, Nat.floor_natCast, he, sum_insert (by simp), Nat.cast_succ]
  ring
theorem tail_nat (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) :
    density g n-density g m-(1/(m:ℝ)-1/(n:ℝ)) ≤ tail g n-tail g m ∧
    tail g n-tail g m ≤ 1/(m:ℝ)-1/(n:ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases hn.eq_or_lt with he|hl
    · rw [← he]
      simp
    have hmn : m ≤ n := by omega
    obtain ⟨a,b⟩ := ih hmn
    have hx : (1:ℝ) ≤ n := by exact_mod_cast hm.trans hmn
    obtain ⟨c,d⟩ := h.log_quad hx (show (n:ℝ) ≤ n+1 by linarith) (by linarith)
    rw [Nat.cast_succ]
    constructor <;> linarith [tail_step g n]
theorem tail_bound (hY : g 250000 ≤ 13) {X : ℝ} (hx : 250000 ≤ X) :
    |tail g X - tail g 250000| ≤ 28/250000 := by
  let n := ⌊X⌋₊
  have hx0 : 0 < X := by linarith
  have hn : 250000 ≤ n := (Nat.le_floor_iff hx0.le).mpr (by norm_num; exact hx)
  have hnx : (n:ℝ) ≤ X := Nat.floor_le hx0.le
  have hs : X - (n:ℝ) ≤ 1 := by unfold n; linarith [Nat.lt_floor_add_one X]
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpos : 0 < (n:ℝ) := by linarith
  obtain ⟨a,b⟩ := h.tail_nat 250000 n (by decide) hn
  norm_num [density] at a b
  obtain ⟨_,d⟩ := h.log_quad hp hnx hs
  have h₁ : 0 ≤ g n := by linarith [h.mono zero_lt_one hp,h.one]
  have h₂ := h.mono hpos hnx
  have h₃ : primitive g n ≤ primitive g X := by
    unfold primitive
    nlinarith
  have h₄ := mul_le_of_le_one_left (div_nonneg h₁ hpos.le) hs
  have he : tail g X-tail g n = primitive g n-primitive g X := by
    unfold tail primitive rows
    rw [Nat.floor_natCast]
    change (∑ j ∈ Icc 1 n, g j / j) - _ - ((∑ j ∈ Icc 1 n, g j / j)-_) = _
    ring
  unfold density at d
  rw [one_div, one_div] at d
  apply abs_le.mpr
  constructor <;> linarith [inv_pos.mpr hx0,inv_pos.mpr hpos]
end LogLaws
end
end Erdos708.FloorKernels
end

-- FloorReal.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
theorem real_log_laws : LogLaws Real.log where
  one := Real.log_one
  mono := fun hx h => Real.log_le_log hx h
  tangent := by
    intro x y hx hy
    have hh := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at hh
    have ht := mul_le_mul_of_nonneg_left hh hx.le
    rw [mul_sub x (y/x), mul_one, mul_div_cancel₀ _ hx.ne'] at ht
    exact ht
  ratio := fun hx hy => Real.log_div hx.ne' hy.ne'
theorem cap_real : Real.log 250000 ≤ 13 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<250000)
    (show (250000:ℝ) ≤ (209/200)^288 by
      rw [show (288:ℕ) = 16*18 by decide,pow_mul]
      exact le_trans (show (250000:ℝ) ≤ 2^18 by norm_num)
        (pow_le_pow_left₀ (by norm_num) (by norm_num) 18))
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<209/200)]
theorem real_factorial {X : ℝ} (hx : 250000 ≤ X) :
    FactorialControl (fun n => Real.log n) Real.log X (Real.log X) (14/250000) :=
  factorial_bound real_log_laws cap_real hx
theorem real_elementary {a : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n)
    (hl : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = Real.log n)
    (hm : MassBound a 1.4) : Elementary a Real.log :=
  ⟨ha, hl, hm, real_log_laws, cap_real⟩
theorem elementary_signed_bounds {γ X : ℝ} {a : ℕ → ℝ}
    (C : FloorCertificate Real.log γ)
    (H : Elementary a Real.log) (hx : 250000 ≤ X) :
    |E a X (Real.log X) γ| ≤ 0.11 ∧
    (-0.292 ≤ tail Real.log 250000 - F a (fun n => Real.log n) X (Real.log X) γ ∧
      tail Real.log 250000 - F a (fun n => Real.log n) X (Real.log X) γ ≤ -0.231) ∧
    (0.916*X ≤ ∑ n ∈ rows X, a n ∧ (∑ n ∈ rows X, a n) ≤ 1.081*X) :=
  ⟨C.first_bound H hx, C.second_bound H hx (real_log_laws.tail_bound cap_real hx),
    C.psi_bound H hx⟩
end
end Erdos708.FloorKernels
end

-- MangoldtMass.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
open Erdos708.ElementaryPsi
theorem log_two_cap : Real.log 2 ≤ 347/500 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ (501/500)^347 by
      rw [div_pow,le_div_iff₀ (by positivity : (0:ℝ) < 500^347)]
      exact_mod_cast (by decide +kernel : (2:ℕ)*500^347 ≤ 501^347))
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<501/500)]
theorem lcm_log_cap (n : ℕ) : Real.log (lcmUpto n) ≤ 1.4*n := by
  have h0 : 0 < (lcmUpto n:ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (lcmUpto_ne_zero n))
  have hh : (lcmUpto n:ℝ)^125 ≤ 2^(252*n) := by exact_mod_cast psi_integer n
  have hl := Real.log_le_log (pow_pos h0 _) hh
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  linarith only [hl,mul_le_mul_of_nonneg_left log_two_cap (Nat.cast_nonneg (α:=ℝ) n),
    Nat.cast_nonneg (α:=ℝ) n]
theorem mass_of_divisors {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hl : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = Real.log n) :
    MassBound a 1.4 := by
  intro X hx
  let n := ⌊X⌋₊
  have hs : rows X ⊆ (lcmUpto n).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨Finset.dvd_lcm (f:=id) hd,lcmUpto_ne_zero _⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ ↦ ha d)).trans
  rw [hl _ (Nat.pos_of_ne_zero (lcmUpto_ne_zero n))]
  exact (lcm_log_cap n).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) (by norm_num))
end
end Erdos708.FloorKernels
end

-- MangoldtReal.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
open ArithmeticFunction
theorem mangoldt_mass : MassBound vonMangoldt 1.4 :=
  mass_of_divisors (fun _ ↦ vonMangoldt_nonneg) (fun _ _ ↦ vonMangoldt_sum)
theorem mangoldt_real : Elementary vonMangoldt Real.log :=
  real_elementary (fun _ ↦ vonMangoldt_nonneg) (fun _ _ ↦ vonMangoldt_sum) mangoldt_mass
theorem mangoldt_floor {γ X : ℝ} (C : FloorCertificate Real.log γ) (hx : 250000 ≤ X) :
    |E vonMangoldt X (Real.log X) γ| ≤ 0.11 ∧
    (-0.292 ≤ tail Real.log 250000 - F vonMangoldt (fun n ↦ Real.log n) X (Real.log X) γ ∧
      tail Real.log 250000 - F vonMangoldt (fun n ↦ Real.log n) X (Real.log X) γ ≤ -0.231) ∧
    (0.916*X ≤ ∑ n ∈ rows X, vonMangoldt n ∧ (∑ n ∈ rows X, vonMangoldt n) ≤ 1.081*X) :=
  elementary_signed_bounds C mangoldt_real hx
end
end Erdos708.FloorKernels
end

-- MangoldtPowers.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
open ArithmeticFunction
def primeList (n : ℕ) := (Icc 1 n).filter Nat.Prime
def powers (n p : ℕ) := (Icc 1 (p.log n)).image (fun e ↦ p^e)
theorem mem_powers {p n a : ℕ} (hp : p.Prime) :
    a ∈ powers n p ↔ a ≤ n ∧ ∃ e : ℕ, 0 < e ∧ p^e = a := by
  constructor
  · intro ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨hl,hu⟩ := mem_Icc.mp he
    by_cases hn : n = 0
    · subst n
      simp at hu
      omega
    exact ⟨Nat.pow_le_of_le_log hn hu,e,hl,rfl⟩
  rintro ⟨hu,e,he,rfl⟩
  exact mem_image.mpr ⟨e,mem_Icc.mpr ⟨he,Nat.le_log_of_pow_le hp.one_lt hu⟩,rfl⟩
theorem unique_base {p q n a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : a ∈ powers n p) (h' : a ∈ powers n q) : p = q := by
  obtain ⟨_,e,he,rfl⟩ := (mem_powers hp).mp h
  obtain ⟨_,f,_,hf⟩ := (mem_powers hq).mp h'
  have hd : p ∣ q^f := hf.symm ▸ dvd_pow_self _ he.ne'
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
theorem mangoldt_stamps (n : ℕ) (w : ℕ → ℝ) :
    (∑ m ∈ Icc 1 n, vonMangoldt m * w m) =
      ∑ p ∈ primeList n, ∑ e ∈ Icc 1 (p.log n), Real.log p * w (p^e) := by
  let U := (primeList n).biUnion (powers n)
  have hs : U ⊆ Icc 1 n := by
    intro a ha
    obtain ⟨p,hp,hm⟩ := mem_biUnion.mp ha
    have hh := (mem_filter.mp hp).2
    obtain ⟨hl,e,_,rfl⟩ := (mem_powers hh).mp hm
    exact mem_Icc.mpr ⟨pow_pos hh.pos e,hl⟩
  have hz : ∀ m ∈ Icc 1 n, m ∉ U → vonMangoldt m * w m = 0 := by
    intro m hm hn
    apply mul_eq_zero_of_left
    rw [vonMangoldt_eq_zero_iff,isPrimePow_nat_iff]
    rintro ⟨p,e,hp,he,rfl⟩
    have hmn := (mem_Icc.mp hm).2
    have hpn := (Nat.le_of_dvd (pow_pos hp.pos e) (dvd_pow_self p he.ne')).trans hmn
    exact hn (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hpn⟩,hp⟩,
      (mem_powers hp).mpr ⟨hmn,e,he,rfl⟩⟩)
  have hd : (primeList n : Set ℕ).PairwiseDisjoint (powers n) := by
    intro p hp q hq hn
    apply disjoint_left.mpr
    exact fun _ h h' ↦ hn (unique_base (mem_filter.mp (mem_coe.mp hp)).2
      (mem_filter.mp (mem_coe.mp hq)).2 h h')
  rw [←sum_subset hs hz]
  unfold U
  rw [sum_biUnion hd]
  apply sum_congr rfl
  intro p hp
  have hpr := (mem_filter.mp hp).2
  unfold powers
  rw [sum_image (Nat.pow_right_injective hpr.two_le).injOn]
  apply sum_congr rfl
  intro e he
  rw [vonMangoldt_apply_pow (show e ≠ 0 from Nat.ne_of_gt (mem_Icc.mp he).1),
    vonMangoldt_apply_prime hpr]
end
end Erdos708.FloorKernels
end

-- ClockCount.lean
section
namespace Erdos708.ProductClock
open Finset
open scoped Classical
noncomputable section
def sift (p : ℕ) (t T : ℝ) : Finset ℤ :=
  (Ico ⌈t⌉ ⌈t+T⌉).filter (fun x ↦ ∀ q : ℕ, q.Prime → q ≤ p → ¬ (q : ℤ) ∣ x)
def count (p : ℕ) (t T : ℝ) : ℕ := (sift p t T).card
def error (V : ℝ) (p : ℕ) (t T : ℝ) : ℝ := V - count p t T / T
variable {p : ℕ}
theorem error_not_prime (hp : ¬p.Prime) (V t T : ℝ) :
    error V p t T = error V (p-1) t T := by
  have he : sift p t T = sift (p-1) t T := by
    ext x
    simp only [sift,mem_filter]
    refine and_congr_right (fun _ ↦ ⟨fun h q hq hl ↦ h _ hq (by omega),?_⟩)
    intro h q hq hl
    have hn : q ≠ p := fun he ↦ hp (he ▸ hq)
    exact h q hq (by omega)
  unfold error count
  rw [he]
theorem error_le (p : ℕ) (V t T : ℝ) (hT : 0 < T) : error V p t T ≤ V :=
  sub_le_self _ (by positivity)
theorem sift_step (hp : p.Prime) (t T : ℝ) :
    sift p t T = (sift (p-1) t T).filter (fun x ↦ ¬(p : ℤ) ∣ x) := by
  ext x
  simp only [sift,mem_filter]
  refine ⟨fun ⟨h,H⟩ ↦ ⟨⟨h,fun q hq hl ↦ H q hq (by omega)⟩,H p hp le_rfl⟩,?_⟩
  rintro ⟨⟨h,H⟩,hn⟩
  refine ⟨h,?_⟩
  intro q hq hl
  rcases hl.eq_or_lt with rfl|hl
  · exact hn
  · exact H q hq (by omega)
theorem sift_child (hp : p.Prime) (t T : ℝ) (x : ℤ) :
    x ∈ sift (p-1) (t/p) (T/p) ↔ (p:ℤ)*x ∈ sift (p-1) t T := by
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  simp only [sift,mem_filter,mem_Ico,Int.ceil_le,Int.lt_ceil,Int.cast_mul,Int.cast_natCast,
    ←add_div,div_le_iff₀ hpos,lt_div_iff₀ hpos,mul_comm (p:ℝ) (x:ℝ)]
  refine and_congr_right (fun _ ↦ ⟨?_,?_⟩)
  · intro h q hq hl hd
    rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hd
    rcases hq.dvd_mul.mp hd with hd|hd
    · have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      have := hp.pos
      omega
    · exact h q hq hl (Int.natCast_dvd.mpr hd)
  · intro h q hq hl hd
    exact h q hq hl (dvd_mul_of_dvd_right hd _)
theorem count_step (hp : p.Prime) (t T : ℝ) :
    count (p-1) t T = count (p-1) (t/p) (T/p) + count p t T := by
  unfold count
  rw [sift_step hp]
  have he : (sift (p-1) (t/p) (T/p)).card =
      ((sift (p-1) t T).filter (fun x ↦ (p : ℤ) ∣ x)).card := by
    refine card_bij (fun x _ ↦ (p:ℤ)*x) ?_ ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨(sift_child hp t T x).mp hx,dvd_mul_right _ _⟩
    · intro x _ y _ he
      exact mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero) he
    · intro x hx
      obtain ⟨hx',y,rfl⟩ := mem_filter.mp hx
      exact ⟨y,(sift_child hp t T y).mpr hx',rfl⟩
  rw [he]
  exact (card_filter_add_card_filter_not (s := sift (p-1) t T) (fun x ↦ (p : ℤ) ∣ x)).symm
theorem error_step (hp : p.Prime) (V t T : ℝ) (hT : 0 < T) :
    error (V - V / p) p t T =
      error V (p-1) t T + (-error V (p-1) (t/p) (T/p)) / p := by
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  unfold error
  rw [count_step hp, Nat.cast_add]
  field_simp
  ring
end
end Erdos708.ProductClock
end

-- ClockLocal.lean
section
namespace Erdos708.ProductClock
open Set
noncomputable section
theorem descent {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (left : ∀ x ∈ Icc a b, ∃ M : ℝ, 0 < M ∧
      ∀ y ∈ Icc a x, F x ≤ F y + (x-y)*M)
    (right : ∀ x ∈ Ico a b, ∃ y ∈ Ioc x b, F y ≤ F x) :
    F b ≤ F a := by
  let S := {y | y ∈ Icc a b ∧ F y ≤ F a}
  have ma : a ∈ S := ⟨⟨le_rfl,hab⟩, le_rfl⟩
  have ne : S.Nonempty := ⟨a,ma⟩
  have up : BddAbove S := ⟨b,fun _ h ↦ h.1.2⟩
  have ha : a ≤ sSup S := le_csSup up ma
  have hb : sSup S ≤ b := csSup_le ne fun _ h ↦ h.1.2
  have htop : F (sSup S) ≤ F a := by
    obtain ⟨M,hM,hm⟩ := left (sSup S) ⟨ha,hb⟩
    by_contra! hg
    have hp : 0 < (F (sSup S) - F a) / M := div_pos (by linarith) hM
    obtain ⟨y,hy,hy'⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup S) hp)
    have hq := hm y ⟨hy.1.1,le_csSup up hy⟩
    have hk : (sSup S-y)*M < F (sSup S) - F a :=
      (lt_div_iff₀ hM).mp (by linarith)
    linarith [hy.2]
  rcases hb.eq_or_lt with he | hlt
  · rwa [← he]
  · obtain ⟨y,hy,hy'⟩ := right _ ⟨ha,hlt⟩
    have hit : y ∈ S := ⟨⟨ha.trans hy.1.le,hy.2⟩,hy'.trans htop⟩
    exact (not_lt_of_ge (le_csSup up hit) hy.1).elim
def time (w z : ℝ) : ℝ := z * (w + 8*z)
def charge (g h : ℝ → ℝ) (w z : ℝ) : ℝ :=
  z * g (time w z) + z^3 * h (time w z)
def falls (g : ℝ → ℝ) (t m : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ u ∈ Ioo t (t+δ), (m-ε)*(u-t) ≤ g t - g u
theorem time_up {w z y : ℝ} (hz : 0 < z) (ht : 0 < time w z)
    (hy : z ≤ y) : time w z ≤ time w y := by
  unfold time at *
  have hk : 0 < w+8*z := pos_of_mul_pos_right ht hz.le
  exact mul_le_mul hy (by linarith) hk.le (hz.le.trans hy)
theorem left_charge {g h : ℝ → ℝ} {w z y : ℝ} (hy : 0 < y) (hyz : y ≤ z)
    (hg : g (time w z) ≤ g (time w y)) (hh : h (time w z) ≤ h (time w y))
    (hh0 : 0 ≤ h (time w z)) :
    charge g h w z ≤ charge g h w y +
      (z-y) * (g (time w z) + 3*z^2*h (time w z)) := by
  have hy3 : 0 ≤ y^3 := by positivity
  have hp : 0 ≤ (z-y)^2 * (2*z+y) * h (time w z) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hh0
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left hg hy.le, mul_le_mul_of_nonneg_left hh hy3,hp]
theorem right_charge {g h : ℝ → ℝ} {w x y m k ε : ℝ} (hx : 0 < x) (hd : x < y)
    (he : y-x ≤ ε) (he1 : ε ≤ 1)
    (hg : g (time w y) ≤ g (time w x)) (hh : h (time w y) ≤ h (time w x))
    (hh0 : 0 ≤ h (time w x))
    (hg' : (m-ε)*(time w y-time w x) ≤ g (time w x)-g (time w y))
    (hh' : (k-ε)*(time w y-time w x) ≤ h (time w x)-h (time w y))
    (hpos : 0 ≤ m + x^2*k - ε*(1+x^2)) :
    charge g h w y - charge g h w x ≤ (y-x) *
     (g (time w x) + 3*x^2*h (time w x) -
       (time w x+8*x^2)*(m+x^2*k) +
       ε*((3*x+1)*h (time w x) + (time w x+8*x^2)*(1+x^2))) := by
  have d := sub_pos.mpr hd
  have d3 : 0 ≤ y^3-x^3 := by
    rw [show y^3-x^3=(y-x)*(y^2+y*x+x^2) by ring]
    have hy := hx.trans hd
    positivity
  have dh : y^3-x^3 ≤ (y-x)*(3*x^2+ε*(3*x+1)) := by
    have h1 : (y-x)*(3*x+(y-x)) ≤ ε*(3*x+1) :=
      mul_le_mul he (by linarith) (by linarith) (by linarith)
    linarith only [mul_le_mul_of_nonneg_left h1 d.le]
  have du : (y-x)*(time w x+8*x^2) ≤ x*(time w y-time w x) := by
    unfold time
    linarith only [mul_nonneg hx.le (sq_nonneg (y-x))]
  have hx3 : 0 ≤ x^3 := by positivity
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left hg d.le, mul_le_mul_of_nonneg_left hh d3,
    mul_le_mul_of_nonneg_left hg' hx.le, mul_le_mul_of_nonneg_left hh' hx3,
    mul_le_mul_of_nonneg_right du hpos, mul_le_mul_of_nonneg_right dh hh0]
theorem choose_gain {x B M R A : ℝ} (hM : 0 < M) (hB : 0 ≤ B) (hA : 0 < A)
    (hR : R < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ M-ε*(1+x^2) ∧ R+ε*(B+A) ≤ 0 := by
  let c := M / (1+x^2)
  let d := (-R) / (B+A)
  have hc : 0 < c := div_pos hM (by positivity)
  have hd : 0 < d := div_pos (by linarith) (by linarith)
  let e := min 1 (min c d)
  have he : 0 < e := lt_min (by norm_num) (lt_min hc hd)
  have h1 : e ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : e ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e,he,min_le_left _ _,sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mp h1),?_⟩
  linarith only [(le_div_iff₀ (show 0 < B+A by linarith)).mp h2]
theorem small_time_step {x w b ε δ : ℝ} (hx : 0 < x) (ht : 0 < time w x)
    (hxb : x < b) (he : 0 < ε) (hd : 0 < δ) :
    ∃ y ∈ Ioc x b, y-x ≤ ε ∧ time w y ∈ Ioo (time w x) (time w x+δ) := by
  have h0 : 0 < w+8*x := pos_of_mul_pos_right ht hx.le
  have ha : 0 < w+8*(x+b) := by linarith
  have h1 : x < min b (min (x+ε) (x+δ/(w+8*(x+b)))) :=
    lt_min hxb (lt_min (lt_add_of_pos_right _ he) (lt_add_of_pos_right _ (div_pos hd ha)))
  obtain ⟨y,hxy,hy⟩ := exists_between h1
  obtain ⟨hyb,hy⟩ := lt_min_iff.mp hy
  obtain ⟨hye,hyd⟩ := lt_min_iff.mp hy
  refine ⟨y,⟨hxy,hyb.le⟩,by linarith,?_⟩
  have hdu : (y-x)*(w+8*(x+b)) < δ := (lt_div_iff₀ ha).mp (by linarith)
  have hdl := mul_pos (sub_pos.mpr hxy) (show 0 < w+8*(x+y) by linarith)
  have hdup := mul_le_mul_of_nonneg_left
    (show w+8*(x+y) ≤ w+8*(x+b) by linarith) (sub_pos.mpr hxy).le
  unfold time
  constructor <;> linarith only [hdu,hdl,hdup]
theorem clock_descent {g h : ℝ → ℝ} {a b w C : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (ht : 0 < time w a) (hc : 0 ≤ C)
    (hg : ∀ u v : ℝ, time w a ≤ u → u ≤ v → g v ≤ g u)
    (hh : ∀ u v : ℝ, time w a ≤ u → u ≤ v → h v ≤ h u)
    (hp : ∀ t : ℝ, time w a ≤ t → 0 ≤ g t ∧ 0 ≤ h t)
    (hlocal : ∀ x ∈ Ico a b, ∃ m k : ℝ,
       falls g (time w x) m ∧ falls h (time w x) k ∧ 0 < m+x^2*k ∧
       g (time w x) + 3*x^2*h (time w x) + C <
       (time w x+8*x^2)*(m+x^2*k)) :
    charge g h w b + (b-a)*C ≤ charge g h w a := by
  let F := fun x ↦ charge g h w x + x*C
  suffices F b ≤ F a by unfold F at this; linarith only [this]
  apply descent hab
  · intro x hx
    have hx0 := ha.trans_le hx.1
    have htx := time_up ha ht hx.1
    obtain ⟨hg0,hh0⟩ := hp _ htx
    refine ⟨g (time w x) + 3*x^2*h (time w x) + C + 1,by positivity,?_⟩
    intro y hy
    have hty := time_up ha ht hy.1
    have hyx := time_up (ha.trans_le hy.1) (ht.trans_le hty) hy.2
    have h1 := left_charge (ha.trans_le hy.1) hy.2 (hg _ _ hty hyx) (hh _ _ hty hyx) hh0
    unfold F
    linarith only [h1,hy.2]
  · intro x hx
    have hx0 := ha.trans_le hx.1
    have htx := time_up ha ht hx.1
    have htx0 := ht.trans_le htx
    have hh0 := (hp _ htx).2
    obtain ⟨m,k,mg,mh,hpos,hgain⟩ := hlocal x hx
    obtain ⟨ε,he,he1,hepos,heg⟩ :=
      choose_gain (x := x) (B := (3*x+1)*h (time w x))
       (A := (time w x+8*x^2)*(1+x^2))
       (R := g (time w x) + 3*x^2*h (time w x) - (time w x+8*x^2)*(m+x^2*k)+C)
       hpos (by positivity) (by positivity) (by linarith only [hgain])
    obtain ⟨dg,hdg,hg'⟩ := mg ε he
    obtain ⟨dh,hdh,hh'⟩ := mh ε he
    obtain ⟨y,hy,hyd,hty⟩ := small_time_step hx0 htx0 hx.2 he (lt_min hdg hdh)
    have ht1 := min_le_left dg dh
    have ht2 := min_le_right dg dh
    have hg1 := hg' _ ⟨hty.1, hty.2.trans_le (by linarith only [ht1])⟩
    have hh1 := hh' _ ⟨hty.1, hty.2.trans_le (by linarith only [ht2])⟩
    have hy1 := right_charge hx0 hy.1 hyd he1 (hg _ _ htx hty.1.le)
      (hh _ _ htx hty.1.le) hh0 hg1 hh1 hepos
    refine ⟨y,hy,?_⟩
    unfold F
    linarith only [hy1,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1.le) heg]
end
end Erdos708.ProductClock
end

-- ClockStep.lean
section
namespace Erdos708.ProductClock
open Set
noncomputable section
structure PrimeStep (a b x p : ℝ) : Prop where
  large : 10000 < p
  logLarge : 92/10 < x
  oldPos : 0 < b
  clock : a = b - b/p
  upper : b*x ≤ 1 + 1/(2*x^2)
  lower : 1 - 1/(2*x^2) ≤ a*x
namespace PrimeStep
variable {a b x p : ℝ}
theorem bounds (r : PrimeStep a b x p) :
    0 < a ∧ a ≤ b ∧ b ≤ 11/100 ∧ b^2 ≤ 1001/1000*a^2 ∧
      b*x ≤ 1 + 51/100*a^2 := by
  have hp := r.large
  have hx := r.logLarge
  have hb := r.oldPos
  have hc := r.clock
  have hp0 : 0 < p := by linarith
  have hx0 : 0 < x := by linarith
  have hxb : 1/(2*x^2) < 6/1000 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have hax : 994/1000 < a*x := by linarith [r.lower]
  have ha := pos_of_mul_pos_left (show 0 < a*x by linarith) hx0.le
  have hab : a ≤ b := by linarith [div_nonneg hb.le hp0.le]
  have hbu : b ≤ 11/100 := by
    nlinarith [r.upper]
  have hq : b/p < b/10000 := by
    apply (div_lt_div_of_pos_left hb (by norm_num) hp)
  have hcmp : b^2 ≤ 1001/1000*a^2 := by
    have aux : 9999/10000*b ≤ a := by linarith
    have hy := mul_self_le_mul_self (by positivity) aux
    nlinarith [sq_nonneg b]
  refine ⟨ha,hab,hbu,hcmp,r.upper.trans (add_le_add_right ?_ _)⟩
  apply (div_le_iff₀ (by positivity)).mpr
  have hs := mul_self_le_mul_self (by norm_num) hax.le
  nlinarith only [hs]
theorem child_time (r : PrimeStep a b x p) {w z : ℝ}
    (h0 : 0 < time w a) (hz : z ∈ Icc a b) :
    time w z - 1 - 51/100*z^2 ≤ time (w-x) b ∧
    0 ≤ 51/100*z^2 ∧ 51/100*z^2 ≤ 62/10000 ∧ b^2 ≤ 1001/1000*z^2 := by
  obtain ⟨ha,_,hb,hcmp,hbx⟩ := r.bounds
  have haz := mul_self_le_mul_self ha.le hz.1
  have hzb := mul_self_le_mul_self (ha.le.trans hz.1) (hz.2.trans hb)
  have htx := time_up ha h0 hz.1
  have htz := time_up (ha.trans_le hz.1) (h0.trans_le htx) hz.2
  rw [show time (w-x) b = time w b - b*x by unfold time; ring]
  exact ⟨by linarith only [haz,hbx,htz], by positivity, by linarith only [hzb],
    by linarith only [haz,hcmp]⟩
end PrimeStep
structure Profiles (g f h : ℝ → ℝ) (T : ℝ) : Prop where
  pos : 0 < T
  g_nonneg : ∀ t, T ≤ t → 0 ≤ g t
  f_nonneg : ∀ t, T-1-62/10000 ≤ t → 0 ≤ f t
  h_nonneg : ∀ t, 0 ≤ h t
  g_mono : ∀ u v, T ≤ u → u ≤ v → g v ≤ g u
  h_mono : ∀ u v, u ≤ v → h v ≤ h u
  local_data : ∀ t, T ≤ t → ∃ m k M : ℝ,
    0 < m ∧ 0 ≤ k ∧ falls g t m ∧ falls h t k ∧
    t*m = g t + f (t-1) ∧
    (∀ u d : ℝ, 0 ≤ d → d ≤ 62/10000 → t-1-d ≤ u →
      f u ≤ f (t-1) + d*M) ∧
    51/100*M + 1001/1000*h (t-1-62/10000) < 8*m - 3*h t + t*k
namespace Profiles
variable {g f h : ℝ → ℝ} {T a b x p w : ℝ}
theorem differential (P : Profiles g f h T) (r : PrimeStep a b x p)
    (ht : T ≤ time w a) (z : ℝ) (hz : z ∈ Ico a b) :
    ∃ m k : ℝ, falls g (time w z) m ∧ falls h (time w z) k ∧ 0 < m+z^2*k ∧
      g (time w z) + 3*z^2*h (time w z) +
        (f (time (w-x) b) + b^2*h (time (w-x) b)) <
      (time w z + 8*z^2)*(m+z^2*k) := by
  obtain ⟨ha,_,_,_,_⟩ := r.bounds
  have ht0 := P.pos.trans_le ht
  have htz := ht.trans (time_up ha ht0 hz.1)
  have hz0 := ha.trans_le hz.1
  obtain ⟨m,k,M,hm,hk,hgm,hhk,he,hf,hgain⟩ := P.local_data _ htz
  refine ⟨m,k,hgm,hhk,by positivity,?_⟩
  obtain ⟨hu,hd0,hdu,hcmp⟩ := r.child_time ht0 (show z ∈ Icc a b from ⟨hz.1,hz.2.le⟩)
  have hfu := hf _ _ hd0 hdu hu
  have hhu := P.h_mono _ (time (w-x) b)
    (show time w z - 1 - 62/10000 ≤ _ by linarith only [hu,hdu])
  have hcu := mul_le_mul hcmp hhu (P.h_nonneg _) (by positivity)
  have hgainz := mul_lt_mul_of_pos_left hgain (sq_pos_of_pos hz0)
  have hplus : 0 ≤ z^4*k := by positivity
  linarith only [he,hfu,hcu,hgainz,hplus]
theorem transfer (P : Profiles g f h T) (r : PrimeStep a b x p)
    (ht : T ≤ time w a) :
    charge g h w b + charge f h (w-x) b / p ≤ charge g h w a := by
  obtain ⟨ha,hab,_,_,_⟩ := r.bounds
  obtain ⟨hu,_,hd,_⟩ := r.child_time (P.pos.trans_le ht)
    (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
  have htu : T-1-62/10000 ≤ time (w-x) b := by linarith only [hu,hd,ht]
  have hc : 0 ≤ f (time (w-x) b) + b^2*h (time (w-x) b) :=
    (add_nonneg) (P.f_nonneg _ htu) (mul_nonneg (sq_nonneg b) (P.h_nonneg _))
  have h1 := clock_descent ha hab (P.pos.trans_le ht) hc
    (fun u v hu huv ↦ P.g_mono u v (ht.trans hu) huv)
    (fun u v _ huv ↦ P.h_mono u v huv)
    (fun t ht' ↦ ⟨P.g_nonneg t (ht.trans ht'),P.h_nonneg _⟩)
    (P.differential r ht)
  rw [show b-a = b/p by linarith only [r.clock]] at h1
  rw [show charge f h (w-x) b / p =
      b/p * (f (time (w-x) b) + b^2*h (time (w-x) b)) by
    unfold charge
    ring]
  exact h1
theorem signed (P : Profiles g f h T) (r : PrimeStep a b x p)
    (ht : T ≤ time w a) {old child : ℝ}
    (hs : old ≤ charge g h w b) (hc : child ≤ charge f h (w-x) b) :
    old + child/p ≤ charge g h w a := by
  have hp := r.large
  exact (add_le_add hs (div_le_div_of_nonneg_right hc (by linarith))).trans (P.transfer r ht)
end Profiles
end
end Erdos708.ProductClock
end

-- ClockChain.lean
section
namespace Erdos708.ProductClock
noncomputable section
structure SignedBound (g f h L : ℝ → ℝ) (z : ℝ) (E : ℝ → ℝ → ℝ) : Prop where
  lower : ∀ r T : ℝ, 0 < T → E r T ≤ charge g h (L T) z
  upper : ∀ r T : ℝ, 0 < T → 19/20 ≤ time (L T) z → -E r T ≤ charge f h (L T) z
namespace SignedBound
variable {g f h L : ℝ → ℝ} {a b x p κ : ℝ} {E F : ℝ → ℝ → ℝ}
theorem extend (B : SignedBound g f h L b E) (r : PrimeStep a b x p)
    (D : Profiles g f h 2) (A : Profiles f g h (19/20))
    (init : ∀ t : ℝ, t < 2 → g t = κ)
    (cap : ∀ r T : ℝ, 0 < T → F r T ≤ a*κ)
    (next : ∀ r T : ℝ, 0 < T → F r T = E r T + (-E (r/p) (T/p))/p)
    (log_step : ∀ T : ℝ, 0 < T → L (T/p) = L T - x) :
    SignedBound g f h L a F := by
  obtain ⟨ha,hab,_,_,_⟩ := r.bounds
  have hp : 0 < p := by linarith [r.large]
  constructor
  · intro y T hT
    rcases lt_or_ge (time (L T) a) 2 with h0 | h0
    · unfold charge
      rw [init _ h0]
      exact (cap y T hT).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (D.h_nonneg _)))
    have hT' := div_pos hT hp
    have hu : 19/20 ≤ time (L (T/p)) b := by
      rw [log_step _ hT]
      have ht : 0 < time (L T) a := by linarith only [h0]
      obtain ⟨h1,_,h2,_⟩ := r.child_time ht
        (show a ∈ Set.Icc a b from ⟨le_rfl,hab⟩)
      linarith only [h0,h1,h2]
    have child := B.upper (y/p) (T/p) hT' hu
    rw [log_step _ hT] at child
    rw [next y T hT]
    exact D.signed r h0 (B.lower _ _ hT) child
  · intro y T hT h0
    have child := B.lower (y/p) (T/p) (div_pos hT hp)
    rw [log_step _ hT] at child
    rw [next y T hT,show -(E y T + -E (y/p) (T/p)/p) =
         -E y T + E (y/p) (T/p)/p by ring]
    exact A.signed r h0 (B.upper _ _ hT ((h0.trans
      (time_up ha (by linarith only [h0]) hab)))) child
theorem chain {n₀ : ℕ} {z : ℕ → ℝ} {err : ℕ → ℝ → ℝ → ℝ}
    (D : Profiles g f h 2) (A : Profiles f g h (19/20))
    (init : ∀ t : ℝ, t < 2 → g t = κ)
    (base : SignedBound g f h L (z n₀) (err n₀))
    (cap : ∀ n ≥ n₀, ∀ r T : ℝ, 0 < T → err (n+1) r T ≤ z (n+1)*κ)
    (rel : ∀ n ≥ n₀,
      (z (n+1) = z n ∧ err (n+1) = err n) ∨
      ∃ x p : ℝ, PrimeStep (z (n+1)) (z n) x p ∧
        (∀ r T : ℝ, 0 < T → err (n+1) r T =
          err n r T + (-err n (r/p) (T/p))/p) ∧
        (∀ T : ℝ, 0 < T → L (T/p) = L T - x))
    {N : ℕ} (hn : n₀ ≤ N) : SignedBound g f h L (z N) (err N) := by
  induction N, hn using Nat.le_induction with
  | base => exact base
  | succ n h ih =>
    rcases rel n h with ⟨hz,he⟩ | ⟨x,p,hp,he,hl⟩
    · rw [hz,he]
      exact ih
    · exact ih.extend hp D A init (cap n h) he hl
end SignedBound
end
end Erdos708.ProductClock
end

-- ClockSieve.lean
section
namespace Erdos708.ProductClock
open Finset
noncomputable section
def density : ℕ → ℝ
  | 0 => 1
  | n+1 => if (n+1).Prime then density n - density n/(↑(n+1:ℕ):ℝ) else density n
theorem density_prod (n : ℕ) :
    density n = ∏ p ∈ (range (n+1)).filter Nat.Prime, (1 - 1/(p:ℝ)) := by
  induction n with
  | zero => simp [density,filter_singleton,Nat.not_prime_zero]
  | succ n ih =>
    rw [density,range_add_one]
    by_cases hp : (n+1).Prime
    · rw [ite_eq_left hp,filter_insert,ite_eq_left hp,prod_insert,← ih]
      · ring
      · simp
    · simp [filter_insert,hp,ih]
theorem density_pos (n : ℕ) : 0 < density n := by
  induction n with
  | zero => simp [density]
  | succ n ih =>
    rw [density]
    split
    · rename_i hp
      exact sub_pos.mpr (div_lt_self ih (by exact_mod_cast hp.one_lt))
    · exact ih
structure Estimates (κ : ℝ) (log : ℝ → ℝ) : Prop where
  pos : 0 < κ
  large : ∀ p : ℕ, 10000 < p → p.Prime → 92/10 < log p
  upper : ∀ p : ℕ, 10000 < p → p.Prime →
    (density (p-1)/κ)*log p ≤ 1 + 1/(2*(log p)^2)
  lower : ∀ p : ℕ, 10000 < p → p.Prime →
    1 - 1/(2*(log p)^2) ≤ (density p/κ)*log p
variable {κ : ℝ} {g f h L log : ℝ → ℝ}
theorem Estimates.step (E : Estimates κ log) {n : ℕ} (hn : 10000 ≤ n)
    (hp : (n+1).Prime) :
    PrimeStep (density (n+1)/κ) (density n/κ) (log (n+1:ℕ)) (n+1:ℕ) := by
  have hl : 10000 < n+1 := by omega
  refine ⟨by exact_mod_cast hl,E.large _ hl hp,div_pos (density_pos n) E.pos,?_,
    E.upper _ hl hp,E.lower _ hl hp⟩
  rw [density,ite_eq_left hp]
  ring
theorem sieve_chain (E : Estimates κ log)
    (D : Profiles g f h 2) (A : Profiles f g h (19/20))
    (init : ∀ t : ℝ, t < 2 → g t = κ)
    (base : SignedBound g f h L (density 10000 / κ) (error (density 10000) 10000))
    (log_step : ∀ p : ℕ, 10000 < p → p.Prime → ∀ T : ℝ, 0 < T →
      L (T/p) = L T - log p)
    {N : ℕ} (hn : 10000 ≤ N) :
    SignedBound g f h L (density N / κ) (error (density N) N) := by
  refine SignedBound.chain (z := fun n ↦ density n / κ) (err := fun n ↦ error (density n) n)
    D A init base ?_ ?_ hn
  · intro n _ r T hT
    rw [div_mul_cancel₀ _ E.pos.ne']
    exact error_le _ _ _ _ hT
  intro n hn
  by_cases hp : (n+1).Prime
  · right
    refine ⟨_,_,E.step hn hp,?_, log_step _ (by omega) hp⟩
    intro r T hT
    rw [density,ite_eq_left hp]
    exact error_step hp _ _ _ hT
  left
  rw [density,ite_eq_right hp]
  refine ⟨rfl,?_⟩
  funext r T
  exact error_not_prime hp _ _ _
end
end Erdos708.ProductClock
end

-- SlimClockStep.lean
section
namespace Erdos708.ProductClock.Compact
open Set
noncomputable section
structure PrimeStep (a b x p : ℝ) : Prop where
  large : 600 < p
  logLarge : 639/100 < x
  oldPos : 0 < b
  clock : a = b - b/p
  upper : b*x ≤ 1 + 1/(2*x^2)
  lower : 1 - 1/(2*x^2) ≤ a*x
namespace PrimeStep
variable {a b x p : ℝ}
theorem bounds (r : PrimeStep a b x p) :
    0 < a ∧ a ≤ b ∧ b ≤ 16/100 ∧ b^2 ≤ 1004/1000*a^2 ∧
      b*x ≤ 1 + 52/100*a^2 := by
  have hp := r.large
  have hx := r.logLarge
  have hb := r.oldPos
  have hc := r.clock
  have hp0 : 0 < p := by linarith
  have hx0 : 0 < x := by linarith
  have hxb : 1/(2*x^2) < 13/1000 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have hax : 987/1000 < a*x := by linarith [r.lower]
  have ha := pos_of_mul_pos_left (show 0 < a*x by linarith) hx0.le
  have hab : a ≤ b := by linarith [div_nonneg hb.le hp0.le]
  have hbu : b ≤ 16/100 := by
    nlinarith [r.upper]
  have hq : b/p < b/600 := by
    apply (div_lt_div_of_pos_left hb (by norm_num) hp)
  have hcmp : b^2 ≤ 1004/1000*a^2 := by
    have aux : 599/600*b ≤ a := by linarith
    have hy := mul_self_le_mul_self (by positivity) aux
    nlinarith [sq_nonneg b]
  refine ⟨ha,hab,hbu,hcmp,r.upper.trans (add_le_add_right ?_ _)⟩
  apply (div_le_iff₀ (by positivity)).mpr
  have hs := mul_self_le_mul_self (by norm_num) hax.le
  nlinarith only [hs]
theorem child_time (r : PrimeStep a b x p) {w z : ℝ}
    (h0 : 0 < time w a) (hz : z ∈ Icc a b) :
    time w z - 1 - 52/100*z^2 ≤ time (w-x) b ∧
    0 ≤ 52/100*z^2 ∧ 52/100*z^2 ≤ 15/1000 ∧ b^2 ≤ 1004/1000*z^2 := by
  obtain ⟨ha,_,hb,hcmp,hbx⟩ := r.bounds
  have haz := mul_self_le_mul_self ha.le hz.1
  have hzb := mul_self_le_mul_self (ha.le.trans hz.1) (hz.2.trans hb)
  have htx := time_up ha h0 hz.1
  have htz := time_up (ha.trans_le hz.1) (h0.trans_le htx) hz.2
  rw [show time (w-x) b = time w b - b*x by unfold time; ring]
  exact ⟨by linarith only [haz,hbx,htz], by positivity, by linarith only [hzb],
    by linarith only [haz,hcmp]⟩
end PrimeStep
structure Profiles (g f h : ℝ → ℝ) (T : ℝ) : Prop where
  pos : 0 < T
  g_nonneg : ∀ t, T ≤ t → 0 ≤ g t
  f_nonneg : ∀ t, T-1-15/1000 ≤ t → 0 ≤ f t
  h_nonneg : ∀ t, 0 ≤ h t
  g_mono : ∀ u v, T ≤ u → u ≤ v → g v ≤ g u
  h_mono : ∀ u v, u ≤ v → h v ≤ h u
  local_data : ∀ t, T ≤ t → ∃ m k M : ℝ,
    0 < m ∧ 0 ≤ k ∧ falls g t m ∧ falls h t k ∧
    t*m = g t + f (t-1) ∧
    (∀ u d : ℝ, 0 ≤ d → d ≤ 15/1000 → t-1-d ≤ u →
      f u ≤ f (t-1) + d*M) ∧
    52/100*M + 1004/1000*h (t-1-15/1000) < 8*m - 3*h t + t*k
namespace Profiles
variable {g f h : ℝ → ℝ} {T a b x p w : ℝ}
theorem differential (P : Profiles g f h T) (r : PrimeStep a b x p)
    (ht : T ≤ time w a) (z : ℝ) (hz : z ∈ Ico a b) :
    ∃ m k : ℝ, falls g (time w z) m ∧ falls h (time w z) k ∧ 0 < m+z^2*k ∧
      g (time w z) + 3*z^2*h (time w z) +
        (f (time (w-x) b) + b^2*h (time (w-x) b)) <
      (time w z + 8*z^2)*(m+z^2*k) := by
  obtain ⟨ha,_,_,_,_⟩ := r.bounds
  have ht0 := P.pos.trans_le ht
  have htz := ht.trans (time_up ha ht0 hz.1)
  have hz0 := ha.trans_le hz.1
  obtain ⟨m,k,M,hm,hk,hgm,hhk,he,hf,hgain⟩ := P.local_data _ htz
  refine ⟨m,k,hgm,hhk,by positivity,?_⟩
  obtain ⟨hu,hd0,hdu,hcmp⟩ := r.child_time ht0 (show z ∈ Icc a b from ⟨hz.1,hz.2.le⟩)
  have hfu := hf _ _ hd0 hdu hu
  have hhu := P.h_mono _ (time (w-x) b)
    (show time w z - 1 - 15/1000 ≤ _ by linarith only [hu,hdu])
  have hcu := mul_le_mul hcmp hhu (P.h_nonneg _) (by positivity)
  have hgainz := mul_lt_mul_of_pos_left hgain (sq_pos_of_pos hz0)
  have hplus : 0 ≤ z^4*k := by positivity
  linarith only [he,hfu,hcu,hgainz,hplus]
theorem transfer (P : Profiles g f h T) (r : PrimeStep a b x p)
    (ht : T ≤ time w a) :
    charge g h w b + charge f h (w-x) b / p ≤ charge g h w a := by
  obtain ⟨ha,hab,_,_,_⟩ := r.bounds
  obtain ⟨hu,_,hd,_⟩ := r.child_time (P.pos.trans_le ht)
    (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
  have htu : T-1-15/1000 ≤ time (w-x) b := by linarith only [hu,hd,ht]
  have hc : 0 ≤ f (time (w-x) b) + b^2*h (time (w-x) b) :=
    (add_nonneg) (P.f_nonneg _ htu) (mul_nonneg (sq_nonneg b) (P.h_nonneg _))
  have h1 := clock_descent ha hab (P.pos.trans_le ht) hc
    (fun u v hu huv ↦ P.g_mono u v (ht.trans hu) huv)
    (fun u v _ huv ↦ P.h_mono u v huv)
    (fun t ht' ↦ ⟨P.g_nonneg t (ht.trans ht'),P.h_nonneg _⟩)
    (P.differential r ht)
  rw [show b-a = b/p by linarith only [r.clock]] at h1
  rw [show charge f h (w-x) b / p =
      b/p * (f (time (w-x) b) + b^2*h (time (w-x) b)) by
    unfold charge
    ring]
  exact h1
theorem signed (P : Profiles g f h T) (r : PrimeStep a b x p)
    (ht : T ≤ time w a) {old child : ℝ}
    (hs : old ≤ charge g h w b) (hc : child ≤ charge f h (w-x) b) :
    old + child/p ≤ charge g h w a := by
  have hp := r.large
  exact (add_le_add hs (div_le_div_of_nonneg_right hc (by linarith))).trans (P.transfer r ht)
end Profiles
end
end Erdos708.ProductClock.Compact
end
