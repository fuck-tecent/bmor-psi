import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Rolle
import Conjectures.Erdos.P708.Part031

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- MertensRows.lean
section
namespace Erdos708.Mertens
open Finset FloorKernels
open scoped Classical
noncomputable section
def primes (y : ℝ) := (rows y).filter Nat.Prime
def free (P : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ P, ¬ p ∣ n
def cells (P : Finset ℕ) (z : ℝ) := (rows z).filter (free P)
def density (P : Finset ℕ) := ∏ p ∈ P, (1-(p:ℝ)⁻¹)
def charge (P : Finset ℕ) := ∑ p ∈ P, Real.log p/((p:ℝ)-1)
def H (P : Finset ℕ) (z : ℝ) := ∑ n ∈ cells P z, (n:ℝ)⁻¹
def IsList (P : Finset ℕ) : Prop := ∀ p ∈ P, Nat.Prime p
variable {P : Finset ℕ} {p n : ℕ} {x y z : ℝ}
theorem listed (y : ℝ) : IsList (primes y) :=
  fun _ h => (mem_filter.mp h).2
theorem mem_cells (hz : 0 ≤ z) : n ∈ cells P z ↔ 0 < n ∧ (n:ℝ) ≤ z ∧ free P n := by
  rw [cells,mem_filter,row_mem hz,and_assoc]
theorem cells_mono (hx : 0 ≤ x) (hy : x ≤ y) : cells P x ⊆ cells P y := by
  intro n h
  rw [mem_cells hx] at h
  exact (mem_cells (hx.trans hy)).mpr ⟨h.1,h.2.1.trans hy,h.2.2⟩
theorem cells_empty (z : ℝ) : cells ∅ z = rows z := by
  ext i
  simp [cells,free]
theorem free_one (hp : IsList P) : free P 1 := by
  intro p h
  exact (hp _ h).not_dvd_one
theorem free_prime (hp : IsList P) (hq : Nat.Prime p) (hn : p ∉ P) : free P p := by
  intro q h hq'
  exact hn (((Nat.prime_dvd_prime_iff_eq (hp q h) hq).mp hq') ▸ h)
theorem free_mul (hp : IsList P) (i j : ℕ) : free P (i*j) ↔ free P i ∧ free P j := by
  constructor
  · intro h
    exact ⟨fun q hq h1 => h q hq (dvd_mul_of_dvd_left h1 _),
      fun q hq h1 => h q hq (dvd_mul_of_dvd_right h1 _)⟩
  · rintro ⟨h1,h2⟩ q hq hd
    exact ((hp q hq).dvd_mul.mp hd).elim (h1 q hq) (h2 q hq)
theorem free_cut (hy : 1 ≤ y) {n : ℕ} (hn : 0 < n) (hn' : (n:ℝ) ≤ y)
    (hf : free (primes y) n) : n = 1 := by
  by_contra h0
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h0
  have hny : (p:ℝ) ≤ y := (by exact_mod_cast Nat.le_of_dvd hn hd : (p:ℝ) ≤ n).trans hn'
  exact hf p (mem_filter.mpr ⟨(row_mem (zero_le_one.trans hy)).mpr ⟨hp.pos,hny⟩,hp⟩) hd
theorem weighted_strip (hp : IsList P) (hq : Nat.Prime p) (hn : p ∉ P)
    (hz : 0 ≤ z) (f : ℕ → ℝ) :
    (∑ n ∈ cells P z, f n) = (∑ n ∈ cells (insert p P) z, f n) +
      ∑ m ∈ cells P (z/p), f (p*m) := by
  have hs : (cells P z).filter (fun n => ¬p ∣ n) = cells (insert p P) z := by
    ext i
    simp only [cells,mem_filter,free,mem_insert]
    grind
  have ht : (∑ m ∈ cells P (z/p), f (p*m)) = ∑ n ∈ (cells P z).filter (p ∣ ·), f n := by
    have hm (m : ℕ) : m ∈ cells P (z/p) ↔ p*m ∈ cells P z := by
      rw [mem_cells (div_nonneg hz (Nat.cast_nonneg _)), mem_cells hz,
        free_mul hp, Nat.cast_mul, and_iff_right (free_prime hp hq hn)]
      have hpr : (0:ℝ) < p := by exact_mod_cast hq.pos
      rw [le_div_iff₀ hpr,mul_comm (m:ℝ)]
      exact and_congr (by simp [Nat.mul_pos_iff_of_pos_left hq.pos]) Iff.rfl
    apply sum_bij (fun m _ => p*m)
    · exact fun m h => mem_filter.mpr ⟨(hm m).mp h,dvd_mul_right _ _⟩
    · exact fun _ _ _ _ he => Nat.mul_left_cancel hq.pos he
    · intro n h
      obtain ⟨h',⟨m,rfl⟩⟩ := mem_filter.mp h
      exact ⟨m,(hm m).mpr h',rfl⟩
    · exact fun _ _ => rfl
  rw [ht, ← hs, add_comm, sum_filter_add_sum_filter_not]
theorem H_strip (hp : IsList P) (hq : Nat.Prime p) (hn : p ∉ P) (hz : 0 ≤ z) :
    H P z = H (insert p P) z + (p:ℝ)⁻¹ * H P (z/p) := by
  unfold H
  rw [weighted_strip hp hq hn hz, mul_sum]
  congr 1
  apply sum_congr rfl
  intro m _
  rw [Nat.cast_mul,mul_inv]
theorem H_mono (hx : 0 ≤ x) (hy : x ≤ y) : H P x ≤ H P y :=
  sum_le_sum_of_subset_of_nonneg (cells_mono hx hy) (fun _ _ _ => by positivity)
theorem H_step (hp : IsList P) (hq : Nat.Prime p) (hn : p ∉ P) (hz : 0 ≤ z) :
    (1-(p:ℝ)⁻¹)*H P z ≤ H (insert p P) z := by
  have hm : H P (z/p) ≤ H P z := H_mono (by positivity)
    (div_le_self hz (by exact_mod_cast hq.one_le))
  linarith [H_strip hp hq hn hz,mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ (p:ℝ)⁻¹)]
theorem p_pos (hq : Nat.Prime p) : (1:ℝ) < p := by exact_mod_cast hq.one_lt
theorem factor_pos (hq : Nat.Prime p) : 0 ≤ 1-(p:ℝ)⁻¹ :=
  sub_nonneg.mpr (inv_le_one_of_one_le₀ (p_pos hq).le)
theorem density_range (hp : IsList P) : 0 ≤ density P ∧ density P ≤ 1 := by
  constructor
  · exact prod_nonneg (fun p h => factor_pos (hp p h))
  · exact prod_le_one₀ (fun p h => factor_pos (hp p h))
      (fun _ _ => sub_le_self _ (by positivity))
theorem H_floor (hp : IsList P) (hz : 0 ≤ z) : density P * H ∅ z ≤ H P z := by
  induction P using Finset.induction_on with
  | empty => simp [density]
  | @insert p P hn ih =>
    have hq := hp p (mem_insert_self _ _)
    have hl : IsList P := fun _ h => hp _ (mem_insert_of_mem h)
    rw [density,prod_insert hn,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih hl) (factor_pos hq)).trans (H_step hl hq hn hz)
end
end Erdos708.Mertens
end

-- MertensTent.lean
section
namespace Erdos708.Mertens
open Finset FloorKernels
open scoped Classical
noncomputable section
def weight (z c : ℝ) (n : ℕ) := min c (Real.log z - Real.log n)
def tent (P : Finset ℕ) (z c : ℝ) := ∑ n ∈ cells P z, weight z c n * (n:ℝ)⁻¹
variable {P : Finset ℕ} {p n : ℕ} {x y z c : ℝ}
theorem shift_cost (hq : Nat.Prime p) (hz : 0 < z) (P : Finset ℕ) (c : ℝ) :
    tent P z c - Real.log p * H P z ≤
      ∑ n ∈ cells P (z/p), weight z c (p*n) * (n:ℝ)⁻¹ := by
  let f := fun n : ℕ => (weight z c n - Real.log p) * (n:ℝ)⁻¹
  have hp : (0:ℝ) < p := zero_lt_one.trans (p_pos hq)
  have hm := cells_mono (P:=P) (show 0 ≤ z/p by positivity)
    (div_le_self hz.le (p_pos hq).le)
  have hs : (∑ n ∈ cells P z, f n) ≤ ∑ n ∈ cells P (z/p), f n := by
    have h : (∑ n ∈ cells P (z/p), -f n) ≤ ∑ n ∈ cells P z, -f n := by
      apply sum_le_sum_of_subset_of_nonneg hm
      intro n hn hn'
      obtain ⟨hn0,_,hF⟩ := (mem_cells hz.le).mp hn
      have hl : z/p < (n:ℝ) := by
        by_contra! ht
        exact hn' ((mem_cells (by positivity)).mpr ⟨hn0,ht,hF⟩)
      have hlog := Real.log_le_log (by positivity : 0 < z/p) hl.le
      rw [Real.log_div hz.ne' hp.ne'] at hlog
      apply neg_nonneg.mpr
      apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
      linarith [show weight z c n ≤ Real.log z - Real.log n from min_le_right _ _]
    simpa only [sum_neg_distrib,neg_le_neg_iff] using h
  have he : tent P z c - Real.log p * H P z = ∑ n ∈ cells P z, f n := by
    rw [tent,H,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => (sub_mul _ _ _).symm)
  rw [he]
  apply hs.trans
  apply sum_le_sum
  intro n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast ((mem_cells (by positivity)).mp hn).1
  unfold f
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold weight
  rw [Nat.cast_mul,Real.log_mul hp.ne' hn0.ne']
  apply le_min
  · exact (sub_le_self _ (Real.log_nonneg (p_pos hq).le)).trans (min_le_left _ _)
  · linarith [min_le_right c (Real.log z - Real.log n)]
theorem tent_step (hp : IsList P) (hq : Nat.Prime p) (hn : p ∉ P) (hz : 0 < z) (c : ℝ) :
    tent (insert p P) z c ≤ (1-(p:ℝ)⁻¹)*tent P z c +
      (p:ℝ)⁻¹*Real.log p * H P z := by
  have h := mul_le_mul_of_nonneg_left (shift_cost hq hz P c)
    (by positivity : (0:ℝ) ≤ (p:ℝ)⁻¹)
  have he : tent P z c = tent (insert p P) z c +
      (p:ℝ)⁻¹ * (∑ n ∈ cells P (z/p), weight z c (p*n) * (n:ℝ)⁻¹) := by
    rw [tent,weighted_strip hp hq hn hz.le,tent,mul_sum]
    congr 1
    apply sum_congr rfl
    intro n _
    rw [Nat.cast_mul,mul_inv]
    ring
  linarith
theorem charge_pos (hp : IsList P) : 0 ≤ charge P := by
  apply sum_nonneg
  intro p h
  exact div_nonneg (Real.log_nonneg (p_pos (hp p h)).le) (sub_nonneg.mpr (p_pos (hp p h)).le)
theorem tent_control (hp : IsList P) (hz : 0 < z) (c : ℝ) :
    tent P z c ≤ density P * tent ∅ z c + charge P * H P z := by
  induction P using Finset.induction_on with
  | empty => simp [density,charge]
  | @insert p P hn ih =>
    have hq := hp p (mem_insert_self _ _)
    have hl : IsList P := fun _ h => hp _ (mem_insert_of_mem h)
    have hx := p_pos hq
    have hf := factor_pos hq
    have h1 := mul_le_mul_of_nonneg_left (ih hl) hf
    have h2 := mul_le_mul_of_nonneg_left (H_step hl hq hn hz.le) (charge_pos hp)
    have he : Real.log p/((p:ℝ)-1) * (1-(p:ℝ)⁻¹) = (p:ℝ)⁻¹*Real.log p := by
      have hpn : (p:ℝ) ≠ 0 := by linarith
      have hpn' : (p:ℝ)-1 ≠ 0 := by linarith
      field_simp
    have h3 : charge (insert p P) = Real.log p/((p:ℝ)-1) + charge P := sum_insert hn
    have h4 : density (insert p P) = (1-(p:ℝ)⁻¹)*density P := prod_insert hn
    rw [h3] at h2
    rw [h4,h3]
    linarith [tent_step hl hq hn hz c,congrArg (fun v => v*H P z) he]
theorem tent_low (hx : 0 < x) (hxz : x ≤ z) (hc : 0 ≤ c)
    (hle : c ≤ Real.log z - Real.log x) (P : Finset ℕ) :
    c * H P x ≤ tent P z c := by
  have hz := hx.trans_le hxz
  have h : c * H P x = ∑ n ∈ cells P x, weight z c n * (n:ℝ)⁻¹ := by
    rw [H,mul_sum]
    apply sum_congr rfl
    intro n hn
    obtain ⟨hn0,hn',_⟩ := (mem_cells hx.le).mp hn
    have hlog := Real.log_le_log (by exact_mod_cast hn0 : (0:ℝ)<n) hn'
    rw [weight,min_eq_left (by linarith : c ≤ Real.log z-Real.log n)]
  rw [h]
  apply sum_le_sum_of_subset_of_nonneg (cells_mono hx.le hxz)
  intro n hn _
  obtain ⟨hn0,hn',_⟩ := (mem_cells hz.le).mp hn
  exact mul_nonneg (le_min hc (sub_nonneg.mpr (Real.log_le_log
    (by exact_mod_cast hn0 : (0:ℝ)<n) hn'))) (by positivity)
theorem tent_high (P : Finset ℕ) (z c : ℝ) : tent P z c ≤ c * H P z := by
  rw [H,mul_sum]
  exact sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
theorem transfer (hp : IsList P) (hx : 0 < x) (hxz : x ≤ z) (hc : 0 ≤ c)
    (hle : c ≤ Real.log z - Real.log x) :
    c * H P x ≤ density P * (c * H ∅ z) + charge P * H P z := by
  exact ((tent_low hx hxz hc hle P).trans (tent_control hp (hx.trans_le hxz) c)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (tent_high ∅ z c) (density_range hp).1) _)
end
end Erdos708.Mertens
end

-- MertensMass.lean
section
namespace Erdos708.Mertens
open Finset FloorKernels ArithmeticFunction
open scoped Classical ArithmeticFunction
noncomputable section
def B (z : ℝ) := ∑ n ∈ rows z, Λ n / n
def mass (y z : ℝ) := ∑ n ∈ cells (primes y) z, Λ n / n
variable {p n : ℕ} {x y z : ℝ}
theorem mangoldt_power (hp : Nat.Prime p) (hd : p ∣ n) (hn : Λ n ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ p^k = n := by
  obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hn)
  have he := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
  exact ⟨k,hk,by rw [he]⟩
theorem successive (hp : Nat.Prime p) {j : ℕ} (h : n < j)
    (hn : Λ n ≠ 0) (hj : Λ j ≠ 0) (hd : p ∣ n) (he : p ∣ j) :
    2*n ≤ j := by
  obtain ⟨k,_,rfl⟩ := mangoldt_power hp hd hn
  obtain ⟨l,_,rfl⟩ := mangoldt_power hp he hj
  have hkl : k < l := by
    by_contra! h'
    exact (not_le_of_gt h) (pow_le_pow_right₀ hp.one_le h')
  calc
    2*p^k ≤ p*p^k := Nat.mul_le_mul_right _ hp.two_le
    _ = p^(k+1) := (pow_succ' p k).symm
    _ ≤ p^l := pow_le_pow_right₀ hp.one_le hkl
theorem power_tail (hp : Nat.Prime p) (S : Finset ℕ) (hy : 0 < y)
    (hs : ∀ n ∈ S, Λ n ≠ 0 → p ∣ n ∧ y < (n:ℝ)) :
    ∑ n ∈ S, Λ n / n ≤ 2*Real.log p/y := by
  have hl := Real.log_nonneg (p_pos hp).le
  induction S using Finset.induction_on_min generalizing y with
  | empty => rw [sum_empty]; positivity
  | insert n S hm ih =>
    have hnot : n ∉ S := fun h => (lt_irrefl n) (hm n h)
    rw [sum_insert hnot]
    by_cases hn : Λ n = 0
    · rw [hn,zero_div,zero_add]
      exact ih hy (fun _ h => hs _ (mem_insert_of_mem h))
    obtain ⟨hd,hu⟩ := hs n (mem_insert_self _ _) hn
    have ha : Λ n = Real.log p := by
      obtain ⟨k,hk,rfl⟩ := mangoldt_power hp hd hn
      rw [vonMangoldt_apply_pow hk.ne',vonMangoldt_apply_prime hp]
    have h1 : Λ n / n ≤ Real.log p/y := by
      rw [ha]
      exact div_le_div_of_nonneg_left hl hy hu.le
    have h2 : ∑ j ∈ S, Λ j / j ≤ 2*Real.log p/(2*y) := by
      apply ih (by positivity)
      intro j hj hne
      have hpd := (hs j (mem_insert_of_mem hj) hne).1
      have h3 := successive hp (hm j hj) hn hne hd hpd
      have h4 : (2:ℝ)*n ≤ j := by exact_mod_cast h3
      exact ⟨hpd, by linarith⟩
    rw [show 2*Real.log p/(2*y) = Real.log p/y by field_simp] at h2
    rw [mul_div_assoc]
    linarith
theorem primes_sum (hm : MassBound (fun n => Λ n) 1.4) (hy : 0 < y) :
    (∑ p ∈ primes y, Real.log p) ≤ 1.4*y := by
  calc
    _ = ∑ p ∈ primes y, Λ p := sum_congr rfl
      (fun p h => (vonMangoldt_apply_prime (listed _ p h)).symm)
    _ ≤ ∑ n ∈ rows y, Λ n := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ _ := hm y hy
theorem bad_bound (hm : MassBound (fun n => Λ n) 1.4) (hy : 0 < y)
    (S : Finset ℕ) (hs : ∀ n ∈ S, y < (n:ℝ) ∧ ¬free (primes y) n) :
    ∑ n ∈ S, Λ n/n ≤ 2.8 := by
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ primes y, if p ∣ n then Λ n/n else 0 := by
      apply sum_le_sum
      intro n hn
      have hb := (hs n hn).2
      unfold free at hb
      push Not at hb
      obtain ⟨q,hq,hd⟩ := hb
      have hl : 0 ≤ Λ n/n := div_nonneg vonMangoldt_nonneg (by positivity)
      have hr := single_le_sum (f:=fun p => if p ∣ n then Λ n/n else 0)
        (fun p _ => by split <;> simp [hl]) hq
      simpa only [ite_eq_left hd] using hr
    _ ≤ ∑ p ∈ primes y, 2*Real.log p/y := by
      rw [sum_comm]
      apply sum_le_sum
      intro p hp
      rw [← sum_filter]
      apply power_tail (listed _ p hp) _ hy
      intro n hn _
      exact ⟨(mem_filter.mp hn).2,(hs n (mem_filter.mp hn).1).1⟩
    _ ≤ _ := by
      simp only [div_eq_mul_inv,← sum_mul,← mul_sum]
      rw [← div_eq_mul_inv, div_le_iff₀ hy]
      linarith [primes_sum hm hy]
theorem mass_small (hy : 1 ≤ y) (hz : 0 ≤ z) (hle : z ≤ y) : mass y z = 0 := by
  apply sum_eq_zero
  intro n hn
  obtain ⟨hn0,hn',hF⟩ := (mem_cells hz).mp hn
  rw [free_cut hy hn0 (hn'.trans hle) hF,vonMangoldt_apply_one,zero_div]
theorem mass_split (hm : MassBound (fun n => Λ n) 1.4) (hy : 1 ≤ y) (hz : y ≤ z) :
    B z - B y - 2.8 ≤ mass y z ∧ mass y z ≤ B z - B y := by
  have hy' := zero_lt_one.trans_le hy
  have hz' := hy'.le.trans hz
  let S := rows z \ rows y
  have hS : rows y ⊆ rows z := by
    intro n hn
    obtain ⟨h,h'⟩ := (row_mem hy'.le).mp hn
    exact (row_mem hz').mpr ⟨h,h'.trans hz⟩
  have hs : ∑ n ∈ S, Λ n/n = B z-B y := by
    rw [eq_sub_iff_add_eq]
    exact sum_sdiff hS
  have ht : mass y z = ∑ n ∈ S with free (primes y) n, Λ n/n := by
    symm
    apply sum_subset (filter_subset_filter _ (sdiff_subset))
    intro n hn hn'
    obtain ⟨hn1,hf⟩ := mem_filter.mp hn
    have hny : n ∈ rows y := by
      by_contra h
      exact hn' (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hn1,h⟩,hf⟩)
    obtain ⟨hpos,hny'⟩ := (row_mem hy'.le).mp hny
    rw [free_cut hy hpos hny' hf,vonMangoldt_apply_one,zero_div]
  have hb := bad_bound hm hy' (S.filter (fun n => ¬free (primes y) n)) (by
    intro n hn
    obtain ⟨hsn,hf⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hsn
    refine ⟨?_,hf⟩
    by_contra! h
    exact h2 ((row_mem hy'.le).mpr ⟨((row_mem hz').mp h1).1,h⟩))
  have hp : 0 ≤ ∑ n ∈ S with ¬free (primes y) n, Λ n/n :=
    sum_nonneg (fun _ _ => div_nonneg vonMangoldt_nonneg (by positivity))
  have hq := sum_filter_add_sum_filter_not S (free (primes y)) (fun n => Λ n/n)
  rw [← ht,hs] at hq
  constructor <;> linarith
end
end Erdos708.Mertens
end

-- MertensRough.lean
section
namespace Erdos708.Mertens
open Finset FloorKernels ArithmeticFunction
open scoped Classical ArithmeticFunction
noncomputable section
structure Regular (γ : ℝ) : Prop where
  nonneg : 0 ≤ γ
  major : MassBound (fun n => Λ n) 1.4
  first : ∀ z, 250000 ≤ z → |B z - Real.log z + γ| ≤ 0.11
variable {γ y z : ℝ}
theorem Regular.estimate (h : Regular γ) (hy : 250000 ≤ y) (hz : 0 < z) :
    |mass y z - max 0 (Real.log z-Real.log y)| ≤ 4 := by
  have hp : 0 < y := by linarith
  rcases le_total y z with hl|hl
  · rw [max_eq_right (sub_nonneg.mpr (Real.log_le_log hp hl)), abs_le]
    obtain ⟨hm,hm'⟩ := mass_split h.major (by linarith : 1 ≤ y) hl
    obtain ⟨hx,hx'⟩ := abs_le.mp (h.first y hy)
    obtain ⟨hr,hr'⟩ := abs_le.mp (h.first z (hy.trans hl))
    constructor <;> linarith
  · rw [max_eq_left (sub_nonpos.mpr (Real.log_le_log hz hl)),
      mass_small (by linarith : 1 ≤ y) hz.le hl]
    norm_num
theorem Regular.charge (h : Regular γ) (hy : 250000 ≤ y) (hx : 1 ≤ Real.log y) :
    Mertens.charge (primes y) ≤ 3*Real.log y := by
  have hb : Mertens.charge (primes y) ≤ 2*B y := by
    unfold Mertens.charge B
    rw [mul_sum]
    apply le_trans (b:=∑ p ∈ primes y, 2*(Λ p/p))
    · apply sum_le_sum
      intro p hp
      have hq := listed y p hp
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast hq.two_le
      have h3 : (0:ℝ) < p := by linarith
      have hl := Real.log_nonneg (p_pos hq).le
      rw [vonMangoldt_apply_prime hq, ← mul_div_assoc]
      rw [div_le_div_iff₀ (by linarith : 0 < (p:ℝ)-1) h3]
      linarith [mul_le_mul_of_nonneg_left h2 hl]
    · apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      exact fun _ _ _ => mul_nonneg (by norm_num) (div_nonneg vonMangoldt_nonneg (by positivity))
  linarith [(abs_le.mp (h.first y hy)).2, h.nonneg]
theorem cell_product {d r : ℕ} (hz : 0 ≤ z) :
    r ∈ cells (primes y) z ∧ d ∈ cells (primes y) (z/r) ↔
    d*r ∈ cells (primes y) z := by
  simp only [cells,mem_filter,free_mul (listed y)]
  rw [Nat.mul_comm d r, ← row_prod hz]
  tauto
theorem log_convolution (y : ℝ) (hz : 0 ≤ z) :
    (∑ r ∈ cells (primes y) z, mass y (z/r) * (r:ℝ)⁻¹) =
      ∑ n ∈ cells (primes y) z, Real.log n * (n:ℝ)⁻¹ := by
  calc
    _ = ∑ p ∈ (cells (primes y) z).sigma (fun r => cells (primes y) (z/r)),
          Λ p.2 / p.2 * (p.1:ℝ)⁻¹ := by
      rw [sum_sigma]
      simp only [mass,sum_mul]
    _ = ∑ p ∈ (cells (primes y) z).sigma Nat.divisors, Λ p.2 * (p.1:ℝ)⁻¹ := by
      apply sum_bij (fun p _ => ⟨p.2*p.1,p.2⟩)
      · rintro ⟨r,d⟩ h
        have hr := (cell_product hz).mp (mem_sigma.mp h)
        exact mem_sigma.mpr ⟨hr,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,((mem_cells hz).mp hr).1.ne'⟩⟩
      · rintro ⟨r,d⟩ hr ⟨s,e⟩ _ he
        have h1 : d*r=e*s := congrArg Sigma.fst he
        have h2 : d=e := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
        subst e
        have hd : 0 < d :=
          ((mem_cells (div_nonneg hz (Nat.cast_nonneg r))).mp (mem_sigma.mp hr).2).1
        rw [Nat.mul_left_cancel hd h1]
      · rintro ⟨n,d⟩ h
        obtain ⟨hn,hd⟩ := mem_sigma.mp h
        have h0 : d ∣ n := (Nat.mem_divisors.mp hd).1
        refine ⟨⟨n/d,d⟩,mem_sigma.mpr ((cell_product hz).mpr ?_),?_⟩
        · simpa only [Nat.mul_div_cancel' h0] using hn
        · simp only [Nat.mul_div_cancel' h0]
      · rintro ⟨r,d⟩ _
        simp only [Nat.cast_mul,mul_inv,div_eq_mul_inv,mul_assoc]
    _ = _ := by
      rw [sum_sigma]
      apply sum_congr rfl
      intro n _
      change (∑ j ∈ n.divisors, Λ j * (n:ℝ)⁻¹) = Real.log n * (n:ℝ)⁻¹
      rw [← sum_mul,vonMangoldt_sum]
end
end Erdos708.Mertens
end

-- MertensCycle.lean
section
namespace Erdos708.Mertens
open Finset Buchstab
noncomputable section
def cumulative (m n : ℕ) : ℝ := ∑ j ∈ range (n+1), family m j
def Renewal (D : ℕ → ℝ) (m : ℕ) : Prop :=
  (∀ k : ℕ, k ≤ m → D k = 1) ∧
  ∀ k : ℕ, |(k:ℝ)*D k - (∑ j ∈ range k, D j) - ∑ j ∈ range (k-m), D j| ≤ 3*D k
theorem cumulative_shift (m k : ℕ) :
    cumulative m k = ((m+k+1:ℕ):ℝ)*family m (m+k+1) := by
  rw [(family_law m).2, show m+k+1-m=k+1 by omega]
  rfl
theorem cumulative_first (m k : ℕ) (hk : k ≤ m) : cumulative m k = 1 := by
  unfold cumulative
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos k)) _,
    (family_law m).1]
  intro i hi hi0
  have h := (family_law m).2 i
  have hm : i ≤ m := le_trans (Nat.le_of_lt_succ (mem_range.mp hi)) hk
  rw [Nat.sub_eq_zero_of_le hm, sum_range_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hi0)
theorem cumulative_exact (m k : ℕ) :
    (k:ℝ)*cumulative m k - (∑ j ∈ range k, cumulative m j) -
      ∑ j ∈ range (k-m), cumulative m j = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,show cumulative m (k+1) = cumulative m k + family m (k+1)
      from sum_range_succ _ _]
    have he := (family_law m).2 (k+1)
    by_cases h : m ≤ k
    · rw [show k+1-m=k-m+1 by omega, sum_range_succ]
      rw [show k+1-m=k-m+1 by omega] at he
      change ((k+1:ℕ):ℝ)*family m (k+1) = cumulative m (k-m) at he
      push_cast at he ⊢
      linarith
    · rw [show k+1-m=0 by omega, sum_range_zero] at he ⊢
      rw [show k-m=0 by omega,sum_range_zero] at ih
      push_cast at he ⊢
      linarith
theorem cumulative_mesh {m : ℕ} (hm : 0 < m) (k : ℕ) {w : ℝ → ℝ} (hw : Equation w) :
    |cumulative m k - grid m (k+1) * w (grid m (k+1))| ≤ grid m (k+1)/m := by
  have hr : (0:ℝ) < m := by exact_mod_cast hm
  have he : ((m+k+1:ℕ):ℝ) = grid m (k+1) * m := by
    unfold grid
    rw [add_mul,div_mul_cancel₀ _ hr.ne']
    push_cast
    ring
  have hp : 0 < grid m (k+1) := zero_lt_one.trans_le grid_ge
  have h := uniform_mesh hw.control hm ((family_law m).scaled hm) k
  rw [cumulative_shift,he,mul_assoc,← mul_sub,abs_mul,abs_of_pos hp]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h hp.le
theorem cumulative_major {m k : ℕ} (hm : 18 ≤ m) (hk : m ≤ k)
    {w : ℝ → ℝ} (hw : Equation w) :
    cumulative m k ≤ 3*(k:ℝ)/m := by
  have h0 : (18:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (m:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < m := by linarith
  have hs : grid m (k+1) ≤ (5/2)*(k:ℝ)/m := by
    unfold grid
    push_cast
    field_simp
    linarith
  have hb := (abs_le.mp (cumulative_mesh (by omega : 0 < m) k hw)).2
  have hl := (abs_le.mp (hw.control.bounded (grid m (k+1)) grid_ge)).2
  have hg : 0 ≤ grid m (k+1) := zero_le_one.trans grid_ge
  have hh : grid m (k+1)/m ≤ grid m (k+1)/5 := by
    apply div_le_div_of_nonneg_left hg (by norm_num)
    linarith
  simp only [div_eq_mul_inv] at hs hh hb ⊢
  linarith [mul_le_mul_of_nonneg_left hl hg]
theorem squares (k : ℕ) : 3*(∑ j ∈ range k, (j:ℝ)^2) ≤ (k:ℝ)^3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) k]
theorem comparison {D : ℕ → ℝ} {m : ℕ} (hd : Renewal D m) (hm : 18 ≤ m)
    {w : ℝ → ℝ} (hw : Equation w) (k : ℕ) :
    |D k - cumulative m k| * (m:ℝ)^3 ≤ 72*(k:ℝ)^2 := by
  have hm' : (18:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases le_or_gt k m with h|h
    · rw [hd.1 _ h, cumulative_first _ _ h, sub_self,abs_zero,zero_mul]
      positivity
    have hk : (m:ℝ) ≤ k := by exact_mod_cast h.le
    have hk' : (0:ℝ) < k := by linarith
    have partial_sum (n : ℕ) (hn : n ≤ k) :
        |(∑ j ∈ range n, D j) - ∑ j ∈ range n, cumulative m j| * (m:ℝ)^3 ≤
          24*(k:ℝ)^3 := by
      rw [← sum_sub_distrib]
      apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity : (0:ℝ) ≤ (m:ℝ)^3)).trans
      rw [sum_mul]
      have h0 := sum_le_sum (s:=range n) (fun j hj => ih j (lt_of_lt_of_le (mem_range.mp hj) hn))
      apply h0.trans
      rw [← mul_sum]
      have h1 : (n:ℝ)^3 ≤ (k:ℝ)^3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn) _
      linarith [squares n]
    let e := |D k - cumulative m k|
    have hs : (k:ℝ)*e*(m:ℝ)^3 ≤ 3*D k*(m:ℝ)^3 + 48*(k:ℝ)^3 := by
      have h1 := hd.2 k
      have h2 := cumulative_exact m k
      have ht := partial_sum k le_rfl
      have hu := partial_sum (k-m) (Nat.sub_le _ _)
      unfold e
      rw [← abs_of_pos hk', ← abs_mul, abs_of_pos hk', ← abs_of_pos (by positivity : (0:ℝ)<(m:ℝ)^3),
        ← abs_mul, abs_of_pos (by positivity : (0:ℝ)<(m:ℝ)^3)]
      have hh := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ (m:ℝ)^3)
      have eq := congrArg (fun x : ℝ => x * (m:ℝ)^3) h2
      rw [← abs_of_pos (by positivity : (0:ℝ)<(m:ℝ)^3), ← abs_mul] at ht hu hh
      rw [abs_of_pos (by positivity : (0:ℝ)<(m:ℝ)^3)] at hh
      rw [abs_le] at ht hu hh ⊢
      constructor <;> linarith
    have hc : cumulative m k*(m:ℝ) ≤ 3*(k:ℝ) := (le_div_iff₀ hp).mp (cumulative_major hm h.le hw)
    have hb := mul_le_mul_of_nonneg_right hc (sq_nonneg (m:ℝ))
    have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hk 2) hk'.le
    have hv : D k ≤ cumulative m k + e := by
      unfold e
      linarith [le_abs_self (D k - cumulative m k)]
    have hx := mul_le_mul_of_nonneg_right hv (by positivity : (0:ℝ) ≤ (m:ℝ)^3)
    have hy := mul_le_mul_of_nonneg_right (by linarith : (18:ℝ) ≤ k)
      (mul_nonneg (abs_nonneg (D k-cumulative m k)) (by positivity : (0:ℝ) ≤ (m:ℝ)^3))
    apply le_of_mul_le_mul_left _ hk'
    unfold e at hs hx
    linarith [show (0:ℝ) ≤ (k:ℝ)^3 by positivity]
end
end Erdos708.Mertens
end

-- MertensDiscretize.lean
section
namespace Erdos708.Mertens
open Finset FloorKernels
open scoped Classical
noncomputable section
def cutoff (T : ℝ) (k : ℕ) := Real.exp ((k:ℝ)*T)
def D (y T : ℝ) (k : ℕ) := H (primes y) (cutoff T k)
def count (q : ℝ) (k : ℕ) := ∑ j ∈ range k, if q ≤ j then (1:ℝ) else 0
variable {γ y T : ℝ} {m n k : ℕ}
theorem count_bounds {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    0 ≤ max 0 ((k:ℝ)-q) - count q k ∧ max 0 ((k:ℝ)-q) - count q k ≤ 1 := by
  induction k with
  | zero => simp [count,hq]
  | succ k ih =>
    rw [count,sum_range_succ,Nat.cast_succ]
    change 0 ≤ max 0 ((k:ℝ)+1-q) - (count q k + _) ∧ _
    by_cases h : q ≤ k
    · rw [max_eq_right (by linarith : (0:ℝ) ≤ k+1-q),ite_eq_left h]
      rw [max_eq_right (sub_nonneg.mpr h)] at ih
      unfold count at *
      constructor <;> linarith
    have h0 : count q k = 0 := by
      apply sum_eq_zero
      intro i hi
      exact ite_eq_right (not_le.mpr (lt_trans (by exact_mod_cast mem_range.mp hi : (i:ℝ) < k)
        (not_le.mp h)))
    unfold count at h0 ⊢
    rw [ite_eq_right h,h0]
    constructor
    · simp
    · simpa using (max_le (zero_le_one : (0:ℝ) ≤ 1) (show (k:ℝ)+1-q ≤ 1 by linarith))
theorem cutoff_pos (T : ℝ) (k : ℕ) : 0 < cutoff T k := Real.exp_pos _
theorem cutoff_mono (ht : 0 ≤ T) {i j : ℕ} (h : i ≤ j) : cutoff T i ≤ cutoff T j :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast h) ht)
theorem cutoff_iff (ht : 0 < T) (hn : 0 < n) :
    (n:ℝ) ≤ cutoff T k ↔ Real.log n/T ≤ k := by
  rw [div_le_iff₀ ht,Real.log_le_iff_le_exp (by exact_mod_cast hn : (0:ℝ)<n)]
  rfl
theorem initial_D (hy : 250000 ≤ y) (ht : 0 < T) (he : Real.log y = m*T)
    (hk : k ≤ m) : D y T k = 1 := by
  have hx : cutoff T m = y := by
    rw [cutoff,← he,Real.exp_log (by linarith : 0 < y)]
  have hle := (cutoff_mono ht.le hk).trans hx.le
  have hr : 1 ≤ cutoff T k := Real.one_le_exp (by positivity)
  have h1 : 1 ∈ cells (primes y) (cutoff T k) := (mem_cells (cutoff_pos _ _).le).mpr
    ⟨Nat.one_pos, by simpa using hr, free_one (listed y)⟩
  unfold D H
  rw [sum_eq_single_of_mem 1 h1]
  · simp
  intro i hi hi'
  obtain ⟨hp,hc,hf⟩ := (mem_cells (cutoff_pos _ _).le).mp hi
  exact (hi' (free_cut (by linarith : 1 ≤ y) hp (hc.trans hle) hf)).elim
theorem sum_D (y : ℝ) (ht : 0 < T) {l : ℕ} (hl : l ≤ k) :
    (∑ j ∈ range l, D y T j) = ∑ n ∈ cells (primes y) (cutoff T k),
      count (Real.log n/T) l * (n:ℝ)⁻¹ := by
  unfold count
  simp only [sum_mul]
  rw [sum_comm (s:=cells (primes y) (cutoff T k))]
  apply sum_congr rfl
  intro j hj
  let S := cells (primes y) (cutoff T k)
  have hsub : S.filter (fun n : ℕ => Real.log n/T ≤ j) = cells (primes y) (cutoff T j) := by
    ext n
    rw [mem_filter]
    constructor
    · rintro ⟨hs,hq⟩
      obtain ⟨hn,_,hf⟩ := (mem_cells (cutoff_pos _ _).le).mp hs
      exact (mem_cells (cutoff_pos _ _).le).mpr ⟨hn,(cutoff_iff ht hn).mpr hq,hf⟩
    · intro hn
      obtain ⟨hn0,hn1,_⟩ := (mem_cells (cutoff_pos _ _).le).mp hn
      exact ⟨cells_mono (cutoff_pos _ _).le (cutoff_mono ht.le ((mem_range.mp hj).le.trans hl)) hn,
        (cutoff_iff ht hn0).mp hn1⟩
  rw [D,H,← hsub,sum_filter]
  simp only [ite_mul,one_mul,zero_mul]
  rfl
theorem point_error (h : Regular γ) (hy : 250000 ≤ y) (ht : 4 ≤ T)
    (he : Real.log y = m*T) (k : ℕ) {n : ℕ}
    (hn : n ∈ cells (primes y) (cutoff T k)) :
    |(k:ℝ) - count (Real.log n/T) k - Real.log n/T +
      (mass y (cutoff T k / n)/T - count (Real.log n/T) (k-m))| ≤ 3 := by
  have hp : 0 < T := by linarith
  obtain ⟨hn0,hn1,_⟩ := (mem_cells (cutoff_pos _ _).le).mp hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hq : 0 ≤ Real.log n/T :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hn0)) hp.le
  have hqk := (cutoff_iff hp hn0).mp hn1
  have h1 := count_bounds hq k
  rw [max_eq_right (sub_nonneg.mpr hqk)] at h1
  have h2 := count_bounds hq (k-m)
  have h3 := h.estimate hy (div_pos (cutoff_pos T k) hn')
  have heq : max 0 (Real.log (cutoff T k / n)-Real.log y) =
      max 0 (((k-m:ℕ):ℝ)-Real.log n/T)*T := by
    rw [Real.log_div (cutoff_pos _ _).ne' hn'.ne',cutoff,Real.log_exp,he]
    by_cases hl : m ≤ k
    · rw [Nat.cast_sub hl, max_mul_of_nonneg _ _ hp.le,zero_mul,sub_mul,div_mul_cancel₀ _ hp.ne']
      congr 1
      ring
    · have hh : (k:ℝ) ≤ m := by exact_mod_cast (not_le.mp hl).le
      have hlog := Real.log_nonneg (by exact_mod_cast hn0 : (1:ℝ) ≤ n)
      rw [Nat.sub_eq_zero_of_le (not_le.mp hl).le,Nat.cast_zero,max_eq_left (by linarith :
          0-Real.log n/T ≤ 0),zero_mul]
      exact max_eq_left (by linarith [mul_le_mul_of_nonneg_right hh hp.le])
  rw [heq,abs_le] at h3
  have hu : mass y (cutoff T k/n)/T ≤ max 0 (((k-m:ℕ):ℝ)-Real.log n/T)+1 :=
    (div_le_iff₀ hp).mpr (by linarith)
  have hl : max 0 (((k-m:ℕ):ℝ)-Real.log n/T)-1 ≤ mass y (cutoff T k/n)/T :=
    (le_div_iff₀ hp).mpr (by linarith)
  rw [abs_le]
  constructor <;> linarith
theorem renewal (h : Regular γ) (hy : 250000 ≤ y) (ht : 4 ≤ T)
    (he : Real.log y = m*T) : Renewal (D y T) m := by
  have hp : 0 < T := by linarith
  refine ⟨fun _ hk => initial_D hy hp he hk,fun k => ?_⟩
  let S := cells (primes y) (cutoff T k)
  let e := fun n : ℕ => (k:ℝ) - count (Real.log n/T) k - Real.log n/T +
      (mass y (cutoff T k/n)/T - count (Real.log n/T) (k-m))
  have heq : (k:ℝ)*D y T k-(∑ j ∈ range k, D y T j)-(∑ j ∈ range (k-m), D y T j) =
      ∑ n ∈ S, e n * (n:ℝ)⁻¹ := by
    rw [sum_D y hp (le_refl k), sum_D y hp (Nat.sub_le k m)]
    have hz : (∑ n ∈ S, mass y (cutoff T k/n)/T * (n:ℝ)⁻¹) =
        ∑ n ∈ S, Real.log n/T * (n:ℝ)⁻¹ := by
      have ho := congrArg (fun a : ℝ => a*T⁻¹) (log_convolution y (cutoff_pos T k).le)
      rw [sum_mul,sum_mul] at ho
      simp only [div_eq_mul_inv,mul_right_comm _ T⁻¹]
      exact ho
    unfold e
    simp only [add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]
    rw [hz,D,H,mul_sum]
    unfold S
    ring
  rw [heq]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [D,H,mul_sum]
  apply sum_le_sum
  intro n hn
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_right (point_error h hy ht he k hn) (by positivity)
end
end Erdos708.Mertens
end

-- MertensGrid.lean
section
namespace Erdos708.Mertens
open Buchstab
noncomputable section
theorem decay {u : ℕ} (hu : 2 ≤ u) : ((u:ℝ)+2)*(1/2:ℝ)^u ≤ 1 := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    push_cast
    rw [pow_succ (1/2:ℝ)]
    have h : 0 ≤ ((n:ℝ)+1)*(1/2:ℝ)^n := by positivity
    linarith
theorem at_grid {D : ℕ → ℝ} {m u : ℕ} (hd : Renewal D m)
    (hm : 18 ≤ m) (hu : 2 ≤ u) (hu' : 25*u^2 ≤ m)
    {w : ℝ → ℝ} (hw : Equation w) {κ : ℝ} (hc : EulerValue κ)
    (hk : 0 ≤ κ) (hk' : κ ≤ 1) : |D (m*u) - κ*u| ≤ 7 := by
  have hm' : (18:ℝ) ≤ m := by exact_mod_cast hm
  have hu0 : (2:ℝ) ≤ u := by exact_mod_cast hu
  have hu1 : (25:ℝ)*(u:ℝ)^2 ≤ m := by exact_mod_cast hu'
  have hp : (0:ℝ) < m := by linarith
  let t := grid m (m*u+1)
  have ht : t = (u:ℝ)+1+1/m := by
    unfold t grid
    push_cast
    field_simp
    ring
  have hu2 : (u:ℝ) ≤ t := by linarith [show (0:ℝ) ≤ 1/(m:ℝ) by positivity]
  have hu3 : t ≤ (u:ℝ)+2 := by linarith [(div_le_one hp).mpr (show (1:ℝ) ≤ m by linarith)]
  have hu4 : t ≤ m := by nlinarith [sq_nonneg ((u:ℝ)-2)]
  have h1 : |D (m*u) - cumulative m (m*u)| ≤ 3 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (m:ℝ)^3)
    apply (comparison hd hm hw (m*u)).trans
    push_cast
    linarith [mul_le_mul_of_nonneg_left hu1 (sq_nonneg (m:ℝ)),
      show (0:ℝ) ≤ (m:ℝ)^3 by positivity]
  have h2 : |cumulative m (m*u) - t*w t| ≤ 1 :=
    (cumulative_mesh (by omega : 0 < m) (m*u) hw).trans ((div_le_one hp).mpr hu4)
  have h3 : |t*w t - t*κ| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < t)]
    apply le_trans _ (decay hu)
    exact mul_le_mul hu3 (hw.euler_ray hc (by omega : 1 ≤ u) hu2) (abs_nonneg _) (by positivity)
  have h4 : |t*κ - κ*u| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_right hu2 hk, mul_le_mul_of_nonneg_right hu3 hk]
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith
theorem normalize_numeric {κ h X V D F : ℝ} (hh : 4 ≤ h)
    (hk : κ ≤ 1) (hV : V ≤ 1)
    (hd : |D-κ*h^2| ≤ 7) (hf : |F-κ*(h^2+h)| ≤ 7)
    (hl : V*(h^2*X) ≤ D) (hu : D ≤ V*(1+(h^2+h)*X)+3*F/h) :
    |V*X-κ| ≤ 12/h := by
  have hp : 0 < h := by linarith
  have h2 : 16 ≤ h^2 := by nlinarith
  rw [abs_le] at hd hf
  have hv : V*X ≤ 2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    linarith [mul_le_mul_of_nonneg_right hk (sq_nonneg h)]
  have hF : 3*F/h ≤ 3*h+9 := by
    rw [div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ h^2+h)]
  rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ hp <;> linarith [mul_le_mul_of_nonneg_right hv hp.le]
end
end Erdos708.Mertens
end

-- MertensHarmonic.lean
section
namespace Erdos708.Mertens
open Finset FloorKernels
noncomputable section
def harm (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, (i:ℝ)⁻¹
theorem harm_step (n : ℕ) : harm (n+1) = harm n + ((n:ℝ)+1)⁻¹ := by
  have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  unfold harm
  rw [he, sum_insert (by simp),Nat.cast_add,Nat.cast_one,add_comm]
theorem log_step {x : ℝ} (hx : 0 < x) :
    (x+1)⁻¹ ≤ Real.log (x+1) - Real.log x ∧ Real.log (x+1)-Real.log x ≤ x⁻¹ := by
  have hp : 0 < x+1 := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hp)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hp hx)
  rw [Real.log_div hx.ne' hp.ne'] at h1
  rw [Real.log_div hp.ne' hx.ne'] at h2
  constructor
  · have hh : x/(x+1)-1 = -(x+1)⁻¹ := by field_simp; ring
    linarith
  · have hh : (x+1)/x-1 = x⁻¹ := by field_simp; ring
    linarith
theorem harmonic_lower (n : ℕ) : Real.log ((n:ℝ)+1) ≤ harm n := by
  induction n with
  | zero => simp [harm]
  | succ n ih =>
    rw [Nat.cast_succ, harm_step]
    linarith [(log_step (by positivity : (0:ℝ) < (n:ℝ)+1)).2]
theorem harmonic_upper {n : ℕ} (hn : 1 ≤ n) : harm n ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp [harm]
  | succ n hn ih =>
    rw [Nat.cast_succ, harm_step]
    linarith [(log_step (by exact_mod_cast hn : (0:ℝ) < n)).1]
theorem harmonic {z : ℝ} (hz : 1 ≤ z) :
    Real.log z ≤ H ∅ z ∧ H ∅ z ≤ 1 + Real.log z := by
  have hp := zero_lt_one.trans_le hz
  have hm : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa)
  have h1 := harmonic_lower ⌊z⌋₊
  have h2 := harmonic_upper hm
  rw [H,cells_empty]
  constructor
  · exact (Real.log_le_log hp (Nat.lt_floor_add_one z).le).trans h1
  · have h3 := Real.log_le_log (by exact_mod_cast hm : (0:ℝ) < ⌊z⌋₊) (Nat.floor_le hp.le)
    exact h2.trans (by linarith)
theorem from_harmonic {P : Finset ℕ} (hp : IsList P) {κ h X x z : ℝ} (hh : 4 ≤ h)
    (hX : 0 < X) (hx : 1 ≤ x) (hxz : x ≤ z)
    (hlx : Real.log x = h^2*X) (hlz : Real.log z = (h^2+h)*X)
    (hk : κ ≤ 1) (hc : charge P ≤ 3*X)
    (hd : |H P x-κ*h^2| ≤ 7) (hf : |H P z-κ*(h^2+h)| ≤ 7) :
    |density P * X - κ| ≤ 12/h := by
  have hpos : 0 < h := by linarith
  have dh := density_range hp
  apply normalize_numeric hh hk dh.2 hd hf
  · rw [← hlx]
    exact (mul_le_mul_of_nonneg_left (harmonic hx).1 dh.1).trans (H_floor hp (by linarith))
  have hs := transfer hp (by linarith : 0 < x) hxz (by positivity : 0 ≤ h*X)
    (by linarith)
  have hu := (harmonic (hx.trans hxz)).2
  rw [hlz] at hu
  have hz : 0 ≤ H P z := sum_nonneg (fun _ _ => by positivity)
  have hl := mul_le_mul_of_nonneg_left hu (mul_nonneg dh.1 (mul_pos hpos hX).le)
  have hm := mul_le_mul_of_nonneg_right hc hz
  apply le_of_mul_le_mul_left _ (mul_pos hpos hX)
  rw [mul_add, mul_assoc h X (3*H P z/h)]
  have he : h*(X*(3*H P z/h)) = 3*X*H P z := by field_simp
  linarith
end
end Erdos708.Mertens
end

-- BuchstabPrimitive.lean
section
namespace Erdos708.RealPrimitive
open Set
noncomputable section
def Admissible (h : ℝ → ℝ) (b : ℝ) (F : ℝ → ℝ) : Prop :=
  F 0 = 0 ∧ ∀ u v c : ℝ, 0 ≤ u → u ≤ v → v ≤ b →
    (∀ z ∈ Icc u v, h z ≤ c) → F v - F u ≤ (v-u)*c
def endpoints (h : ℝ → ℝ) (b : ℝ) : Set ℝ :=
  {y | ∃ F, Admissible h b F ∧ y = F b}
def area (h : ℝ → ℝ) (b : ℝ) := sSup (endpoints h b)
variable {h : ℝ → ℝ} {a b c : ℝ}
theorem populated (hh : Continuous h) (hb : 0 ≤ b) : (endpoints h b).Nonempty := by
  obtain ⟨x,_,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb) hh.continuousOn
  refine ⟨_,fun t => t * h x,⟨zero_mul _,?_⟩,rfl⟩
  intro u v d hu hv hb' hd
  have h1 : h x ≤ h u := hm ⟨hu,hv.trans hb'⟩
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_left (h1.trans (hd u ⟨le_rfl,hv⟩)) (sub_nonneg.mpr hv)
theorem bounded (hh : Continuous h) (hb : 0 ≤ b) : BddAbove (endpoints h b) := by
  obtain ⟨x,_,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb) hh.continuousOn
  refine ⟨b*h x,?_⟩
  rintro _ ⟨F,hF,rfl⟩
  simpa [hF.1] using hF.2 0 b (h x) le_rfl hb le_rfl (fun _ hz => hm hz)
theorem area_upper (hh : Continuous h) (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : ∀ z ∈ Icc a b, h z ≤ c) :
    area h b - area h a ≤ (b-a)*c := by
  rw [sub_le_iff_le_add]
  apply csSup_le (populated hh (ha.trans hab))
  rintro _ ⟨F,hF,rfl⟩
  have hs : F a ≤ area h a := by
    apply le_csSup (bounded hh ha)
    refine ⟨F,⟨hF.1,?_⟩,rfl⟩
    exact fun u v d hu hv hva hd => hF.2 u v d hu hv (hva.trans hab) hd
  linarith [hF.2 a b c ha hab le_rfl hc]
theorem extend {F : ℝ → ℝ} (hF : Admissible h a F)
    (ha : 0 ≤ a) (hc : ∀ z ∈ Icc a b, c ≤ h z) :
    Admissible h b (fun t => if t ≤ a then F t else F a + (t-a)*c) := by
  constructor
  · simpa [ha] using hF.1
  intro u v d hu hv hv' hd
  dsimp only
  by_cases h1 : v ≤ a
  · rw [ite_eq_left h1, ite_eq_left (hv.trans h1)]
    exact hF.2 _ _ _ hu hv h1 hd
  rw [ite_eq_right h1]
  by_cases h2 : u ≤ a
  · rw [ite_eq_left h2]
    have h3 : a ≤ v := le_of_not_ge h1
    have h4 := (hc a ⟨le_rfl,h3.trans hv'⟩).trans (hd a ⟨h2,h3⟩)
    have h5 := hF.2 u a d hu h2 le_rfl (fun z hz => hd z ⟨hz.1,hz.2.trans h3⟩)
    linarith [mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr h3)]
  rw [ite_eq_right h2]
  have h3 := (hc u ⟨le_of_not_ge h2,hv.trans hv'⟩).trans (hd u ⟨le_rfl,hv⟩)
  linarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hv)]
theorem area_lower (hh : Continuous h) (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : ∀ z ∈ Icc a b, c ≤ h z) :
    (b-a)*c ≤ area h b - area h a := by
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  apply csSup_le (populated hh ha)
  rintro _ ⟨F,hF,rfl⟩
  have hh' : (if b ≤ a then F b else F a + (b-a)*c) ≤ area h b :=
    le_csSup (bounded hh (ha.trans hab)) ⟨_,extend hF ha hc,rfl⟩
  rcases hab.eq_or_lt with h0|h0
  · subst b
    simpa using hh'
  rw [ite_eq_right (not_le.mpr h0)] at hh'
  linarith
theorem area_mean (hh : Continuous h) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ z ∈ Icc a b, area h b - area h a = (b-a)*h z := by
  rcases hab.eq_or_lt with h0|h0
  · subst b
    exact ⟨a,⟨le_rfl,le_rfl⟩,by simp⟩
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hh.continuousOn
  obtain ⟨y,hy,hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hh.continuousOn
  have hp := sub_pos.mpr h0
  have h1 : h x ≤ (area h b-area h a)/(b-a) := by
    rw [le_div_iff₀ hp, mul_comm]
    exact area_lower hh ha hab (fun _ hz => hm hz)
  have h2 : (area h b-area h a)/(b-a) ≤ h y := by
    rw [div_le_iff₀ hp, mul_comm]
    exact area_upper hh ha hab (fun _ hz => hM hz)
  obtain ⟨z,hz,he⟩ := isPreconnected_Icc.intermediate_value hx hy hh.continuousOn
    (show _ ∈ Icc (h x) (h y) from ⟨h1,h2⟩)
  exact ⟨z,hz,by rw [he, mul_div_cancel₀ _ hp.ne']⟩
theorem center (hh : Continuous h) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ z, |z-a| ≤ |b-a| ∧ area h b - area h a = (b-a)*h z := by
  rcases le_total a b with h0|h0
  · obtain ⟨z,⟨hz,hz'⟩,he⟩ := area_mean hh ha h0
    refine ⟨z,?_,he⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hz), abs_of_nonneg (sub_nonneg.mpr h0)]
    linarith
  obtain ⟨z,⟨hz,hz'⟩,he⟩ := area_mean hh hb h0
  refine ⟨z,?_,by linarith⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hz'), abs_of_nonpos (sub_nonpos.mpr h0)]
  linarith
theorem area_continuous (hh : Continuous h) (ha : 0 < a) : ContinuousAt (area h) a := by
  rw [Metric.continuousAt_iff]
  intro ε he
  obtain ⟨δ,hd,hd'⟩ := Metric.continuousAt_iff.mp (hh.continuousAt (x:=a)) 1 zero_lt_one
  have hp : 0 < |h a|+1 := by positivity
  refine ⟨min a (min δ (ε/(|h a|+1))), by positivity, ?_⟩
  intro b hb
  rw [Real.dist_eq, lt_min_iff, lt_min_iff] at hb
  have hb' : 0 < b := by linarith [(abs_lt.mp hb.1).1]
  obtain ⟨z,hz,hs⟩ := center hh ha.le hb'.le
  have hz' := hd' (x:=z) (by rw [Real.dist_eq]; exact hz.trans_lt hb.2.1)
  rw [Real.dist_eq] at hz'
  have hbound : |h z| ≤ |h a|+1 := by
    have hx := abs_add_le (h z - h a) (h a)
    rw [sub_add_cancel] at hx
    linarith
  rw [Real.dist_eq, hs, abs_mul]
  exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg _)).trans_lt ((lt_div_iff₀ hp).mp hb.2.2)
def integral (h : ℝ → ℝ) (x : ℝ) : ℝ := area h (max x 1)
theorem integral_continuous (hh : Continuous h) : Continuous (integral h) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (area_continuous hh (by linarith [le_max_right x (1:ℝ)] : 0 < max x 1)).comp (f:=fun t : ℝ => max t 1)
    (show ContinuousAt (fun t : ℝ => max t 1) x from (continuous_id.max continuous_const).continuousAt)
theorem integral_congr {g : ℝ → ℝ} (ha : 1 ≤ a)
    (he : ∀ t : ℝ, t ≤ a → h t = g t) : integral h a = integral g a := by
  have ha' : ∀ F, Admissible h a F ↔ Admissible g a F := by
    intro F
    constructor
    · rintro ⟨h0,hf⟩
      refine ⟨h0,fun u v c hu huv hv hc => hf u v c hu huv hv ?_⟩
      intro z hz
      rw [he z (hz.2.trans hv)]
      exact hc _ hz
    · rintro ⟨h0,hf⟩
      refine ⟨h0,fun u v c hu huv hv hc => hf u v c hu huv hv ?_⟩
      intro z hz
      rw [← he z (hz.2.trans hv)]
      exact hc _ hz
  have hs : endpoints h a = endpoints g a := by ext; simp only [endpoints, mem_ofPred_eq, ha']
  simp only [integral, max_eq_left ha, area, hs]
end
end Erdos708.RealPrimitive
end

-- BuchstabBuild.lean
section
namespace Erdos708.DelayBuild
open Erdos708.RealPrimitive
open Set Filter
noncomputable section
def start (κ : ℝ) (i : Bool) (t : ℝ) : ℝ :=
  if i then 2 / max t (1/2) - κ else κ
def grow (κ : ℝ) (A : Bool → ℝ → ℝ) (i : Bool) (t : ℝ) : ℝ :=
  if t ≤ 2 then start κ i t
  else (2 * start κ i 2 - (integral (fun u => A (!i) (u-1)) t -
      integral (fun u => A (!i) (u-1)) 2)) / max t 1
def stage (κ : ℝ) : ℕ → Bool → ℝ → ℝ
  | 0 => start κ
  | n+1 => grow κ (stage κ n)
def levelAt (κ : ℝ) (i : Bool) (t : ℝ) : ℝ := stage κ ⌊t⌋₊ i t
theorem start_cont (κ : ℝ) (i : Bool) : Continuous (start κ i) := by
  cases i
  · exact continuous_const
  · exact ((show Continuous (fun _ : ℝ => (2:ℝ)) from continuous_const).div (continuous_id.max (show Continuous (fun _ : ℝ => (1/2:ℝ)) from continuous_const))
      (fun t => ne_of_gt (by linarith [le_max_right t (1/2:ℝ)] : 0 < max t (1/2)))).sub
        continuous_const
theorem grow_cont (κ : ℝ) {A : Bool → ℝ → ℝ} (hA : ∀ i, Continuous (A i))
    (i : Bool) : Continuous (grow κ A i) := by
  apply Continuous.if_le (start_cont κ i) _ continuous_id continuous_const
  · intro t ht
    change t = 2 at ht
    subst t
    norm_num
  · have hc : Continuous (fun u => A (!i) (u-1)) :=
      (hA (!i)).comp (continuous_id.sub continuous_const)
    exact (continuous_const.sub ((integral_continuous hc).sub continuous_const)).div
      (continuous_id.max continuous_const)
      (fun t => ne_of_gt (by linarith [le_max_right t (1:ℝ)] : 0 < max t 1))
theorem stage_cont (κ : ℝ) (n : ℕ) (i : Bool) : Continuous (stage κ n i) := by
  induction n generalizing i with
  | zero => exact start_cont κ i
  | succ n ih => exact grow_cont κ ih i
theorem grow_congr {A B : Bool → ℝ → ℝ} {κ t : ℝ}
    (h : ∀ i s, s ≤ t-1 → A i s = B i s) (i : Bool) :
    grow κ A i t = grow κ B i t := by
  unfold grow
  split
  · rfl
  next ht =>
    have hg : ∀ u : ℝ, 1 ≤ u → u ≤ t →
        integral (fun z => A (!i) (z-1)) u = integral (fun z => B (!i) (z-1)) u :=
      fun u hu hu' => integral_congr hu (fun z hz => h _ _ (by linarith))
    rw [hg t (by linarith) le_rfl, hg 2 (by norm_num) (by linarith)]
theorem steady (κ : ℝ) (n : ℕ) (i : Bool) (t : ℝ) (ht : t ≤ 2+n) :
    stage κ (n+1) i t = stage κ n i t := by
  induction n generalizing i t with
  | zero =>
    have ht' : t ≤ 2 := by simpa using ht
    simp [stage,grow,ht']
  | succ n ih =>
    push_cast at ht
    exact grow_congr (fun j s hs => ih j s (by linarith)) i
theorem fixed (κ : ℝ) {n m : ℕ} (hnm : n ≤ m) (i : Bool) (t : ℝ) (ht : t ≤ 2+n) :
    stage κ m i t = stage κ n i t := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    exact (steady κ m i t (by linarith [(by exact_mod_cast h : (n:ℝ) ≤ m)])).trans ih
theorem at_stage (κ : ℝ) (n : ℕ) (i : Bool) (t : ℝ) (ht : t ≤ 2+n) :
    levelAt κ i t = stage κ n i t := by
  unfold levelAt
  rcases le_total n ⌊t⌋₊ with h|h
  · exact fixed κ h i t ht
  · exact (fixed κ h i t (by linarith [Nat.lt_floor_add_one t])).symm
theorem level_cont (κ : ℝ) (i : Bool) : Continuous (levelAt κ i) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt t
  apply (stage_cont κ n i).continuousAt.congr
  filter_upwards [gt_mem_nhds hn] with s hs
  exact (at_stage κ n i s (by linarith)).symm
theorem level_fixed (κ : ℝ) (i : Bool) (t : ℝ) :
    levelAt κ i t = grow κ (levelAt κ) i t := by
  obtain ⟨n,hn⟩ := exists_nat_gt t
  rw [at_stage κ (n+1) i t (by push_cast; linarith), stage]
  exact grow_congr (fun j s hs => (at_stage κ n j s (by linarith)).symm) i
end
end Erdos708.DelayBuild
end

-- BuchstabScaled.lean
section
namespace Erdos708.DelayBuild
open Erdos708.RealPrimitive
noncomputable section
def other (κ : ℝ) (i : Bool) (t : ℝ) : ℝ := levelAt κ (!i) (t-1)
theorem other_cont (κ : ℝ) (i : Bool) : Continuous (other κ i) :=
  (level_cont κ (!i)).comp (continuous_id.sub continuous_const)
theorem initial (κ : ℝ) (i : Bool) {t : ℝ} (ht : t ≤ 2) :
    levelAt κ i t = start κ i t := by
  rw [level_fixed κ i t, grow, ite_eq_left ht]
theorem lower (κ : ℝ) {t : ℝ} (ht : t ≤ 2) : levelAt κ false t = κ :=
  initial κ false ht
theorem upper_first (κ : ℝ) {t : ℝ} (ht : 19/20 ≤ t) (ht' : t ≤ 2) :
    levelAt κ true t = 2/t-κ := by
  rw [initial κ true ht', start, ite_eq_left rfl, max_eq_left (by linarith : 1/2 ≤ t)]
theorem scaled_after (κ : ℝ) (i : Bool) {t : ℝ} (ht : 2 ≤ t) :
    t * levelAt κ i t = 2 * start κ i 2 - (area (other κ i) t - area (other κ i) 2) := by
  rcases ht.eq_or_lt with h|h
  · subst t
    rw [initial κ i le_rfl, sub_self, sub_zero]
  rw [level_fixed κ i t, grow, ite_eq_right (not_le.mpr h), max_eq_left (by linarith : 1 ≤ t),
    mul_div_cancel₀ _ (by linarith : t ≠ 0)]
  simp only [integral, max_eq_left (by linarith : 1 ≤ t), max_eq_left (by norm_num : (1:ℝ) ≤ 2)]
  rfl
theorem scaled_upper (κ : ℝ) {t : ℝ} (ht : 19/20 ≤ t) :
    t * levelAt κ true t = 2 * start κ true 2 -
      (area (other κ true) t - area (other κ true) 2) := by
  rcases le_total 2 t with h|h
  · exact scaled_after κ true h
  obtain ⟨z,⟨_,hz⟩,he⟩ := area_mean (other_cont κ true) (by linarith : 0 ≤ t) h
  have hs : other κ true z = κ := lower κ (by linarith)
  rw [hs] at he
  rw [upper_first κ ht h, mul_sub, mul_div_cancel₀ _ (by linarith : t ≠ 0)]
  have h2 : start κ true 2 = 1-κ := by norm_num [start]
  rw [h2]
  linarith
theorem upper (κ : ℝ) {t : ℝ} (ht : 19/20 ≤ t) (ht' : t ≤ 3) :
    levelAt κ true t + κ = 2/t := by
  rcases le_total t 2 with h|h
  · rw [upper_first κ ht h, sub_add_cancel]
  obtain ⟨z,⟨_,hz⟩,he⟩ := area_mean (other_cont κ true) (by norm_num : (0:ℝ) ≤ 2) h
  have hs : other κ true z = κ := lower κ (by linarith)
  rw [hs] at he
  have h2 : start κ true 2 = 1-κ := by norm_num [start]
  have hu := scaled_upper κ ht
  rw [h2] at hu
  rw [eq_div_iff (by linarith : t ≠ 0)]
  linarith
end
end Erdos708.DelayBuild
end

-- BuchstabRolle.lean
section
namespace Erdos708.RealPrimitive
open Set Filter
open scoped Topology
noncomputable section
def Rate (f : ℝ → ℝ) (d x : ℝ) : Prop :=
  Tendsto (fun y => (f y-f x)/(y-x)) (𝓝[≠] x) (𝓝 d)
namespace Rate
variable {f g : ℝ → ℝ} {d e x : ℝ}
theorem add (hf : Rate f d x) (hg : Rate g e x) : Rate (fun y => f y+g y) (d+e) x := by
  unfold Rate at *
  apply (hf.add hg).congr'
  filter_upwards with y
  rw [← add_div]
  ring
theorem sub (hf : Rate f d x) (hg : Rate g e x) : Rate (fun y => f y-g y) (d-e) x := by
  unfold Rate at *
  apply (hf.sub hg).congr'
  filter_upwards with y
  rw [← sub_div]
  ring
theorem const_sub (c : ℝ) (hf : Rate f d x) : Rate (fun y => c-f y) (-d) x := by
  unfold Rate at *
  apply hf.neg.congr'
  filter_upwards with y
  rw [← neg_div]
  ring
theorem sub_const (hf : Rate f d x) (c : ℝ) : Rate (fun y => f y-c) d x := by
  unfold Rate at *
  apply hf.congr'
  filter_upwards with y
  rw [sub_sub_sub_cancel_right]
theorem div_const (hf : Rate f d x) (c : ℝ) : Rate (fun y => f y/c) (d/c) x := by
  unfold Rate at *
  apply (hf.div_const c).congr'
  filter_upwards with y
  rw [← sub_div,div_right_comm]
theorem linear (x c : ℝ) : Rate (fun y => y*c) c x := by
  unfold Rate
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h : y ≠ x := hy
  rw [← sub_mul,mul_div_cancel_left₀ _ (sub_ne_zero.mpr h)]
theorem mul_shift (hf : Rate f d x) (c : ℝ) :
    Rate (fun y => (y-c)*f y) (f x+(x-c)*d) x := by
  have ht : Tendsto (fun y => y-c) (𝓝[≠] x) (𝓝 (x-c)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
  unfold Rate at *
  apply (tendsto_const_nhds.add (ht.mul hf)).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h : y-x ≠ 0 := sub_ne_zero.mpr (show y ≠ x from hy)
  field_simp
  ring
theorem shift_one (hf : Rate f d (x-1)) : Rate (fun y => f (y-1)) d x := by
  rw [Rate,Metric.tendsto_nhdsWithin_nhds] at hf ⊢
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := hf ε hε
  refine ⟨δ,hδ,?_⟩
  intro y hy hy'
  have hne : y ≠ x := hy
  have hz := h (x:=y-1) (show y-1 ≠ x-1 by intro hxy; exact hne (by linarith))
    (by simpa only [Real.dist_eq,sub_sub_sub_cancel_right] using hy')
  rwa [sub_sub_sub_cancel_right] at hz
theorem congr (hf : Rate f d x) (h : g x = f x) (he : ∀ᶠ y in 𝓝 x, g y = f y) :
    Rate g d x := by
  unfold Rate at *
  apply hf.congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with y hy
  rw [h,hy]
theorem zero (hf : Rate f d x) (h : IsLocalExtr f x) : d = 0 := by
  unfold Rate at hf
  have hl := hf.mono_left (nhdsLT_le_nhdsNE x)
  have hr := hf.mono_left (nhdsGT_le_nhdsNE x)
  rcases h with h|h
  · have h0 : ∀ᶠ y in 𝓝 x, f x ≤ f y := h
    apply le_antisymm
    · apply le_of_tendsto hl
      filter_upwards [self_mem_nhdsWithin, h0.filter_mono nhdsWithin_le_nhds] with y hy h1
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr (le_of_lt hy))
    · apply ge_of_tendsto hr
      filter_upwards [self_mem_nhdsWithin, h0.filter_mono nhdsWithin_le_nhds] with y hy h1
      exact div_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (le_of_lt hy))
  · have h0 : ∀ᶠ y in 𝓝 x, f y ≤ f x := h
    apply le_antisymm
    · apply le_of_tendsto hr
      filter_upwards [self_mem_nhdsWithin, h0.filter_mono nhdsWithin_le_nhds] with y hy h1
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (sub_nonneg.mpr (le_of_lt hy))
    · apply ge_of_tendsto hl
      filter_upwards [self_mem_nhdsWithin, h0.filter_mono nhdsWithin_le_nhds] with y hy h1
      exact div_nonneg_of_nonpos (sub_nonpos.mpr h1) (sub_nonpos.mpr (le_of_lt hy))
end Rate
theorem mean_rate (f d : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, Rate f (d x) x) :
    ∃ z ∈ Ioo a b, d z = (f b - f a)/(b-a) := by
  let c := (f b - f a)/(b-a)
  let F := fun x => f x - x*c
  have hF : ContinuousOn F (Icc a b) :=
    hc.sub (continuousOn_id.mul continuousOn_const)
  have he : F a = F b := by
    have h : c*(b-a) = f b - f a := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
    unfold F
    linarith
  obtain ⟨z,hz,h0⟩ := exists_isLocalExtr_Ioo hab hF he
  exact ⟨z,hz,sub_eq_zero.mp (((hd z hz).sub (Rate.linear z c)).zero h0)⟩
end
end Erdos708.RealPrimitive
end

-- BuchstabDeriv.lean
section
namespace Erdos708.RealPrimitive
open Set
noncomputable section
theorem derivative {h : ℝ → ℝ} (hh : Continuous h) {t : ℝ} (ht : 0 < t) :
    Rate (area h) (h t) t := by
  rw [Rate, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp (hh.continuousAt (x:=t)) ε hε
  refine ⟨min t δ,lt_min ht hδ,?_⟩
  intro y hy hy'
  have hne : y ≠ t := hy
  rw [Real.dist_eq, lt_min_iff] at hy'
  have hp : 0 ≤ y := by linarith [(abs_lt.mp hy'.1).1]
  obtain ⟨z,hz,he⟩ := center hh ht.le hp
  rw [he, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]
  exact hδ' (by rw [Real.dist_eq]; exact hz.trans_lt hy'.2)
theorem interior_mean {h : ℝ → ℝ} (hh : Continuous h) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ z ∈ Ioo a b, area h b - area h a = (b-a)*h z := by
  have hcont : ContinuousOn (area h) (Icc a b) :=
    fun _ hx => (area_continuous hh (ha.trans_le hx.1)).continuousWithinAt
  obtain ⟨z,hz,he⟩ := mean_rate (area h) h hab hcont
    (fun _ hx => derivative hh (ha.trans hx.1))
  exact ⟨z,hz,by rw [he,mul_div_cancel₀ _ (sub_pos.mpr hab).ne']⟩
end
end Erdos708.RealPrimitive
namespace Erdos708.DelayBuild
open Set Filter Erdos708.RealPrimitive Erdos708.ProductClock
noncomputable section
def weight (κ : ℝ) (i : Bool) (x : ℝ) : ℝ := x * levelAt κ i x
theorem weight_cont (κ : ℝ) (i : Bool) : Continuous (weight κ i) :=
  continuous_id.mul (level_cont κ i)
theorem scaled (κ : ℝ) (i : Bool) {t : ℝ} (ht : leftEnd i ≤ t) :
    weight κ i t = 2 * start κ i 2 - (area (other κ i) t - area (other κ i) 2) := by
  cases i
  · exact scaled_after κ false ht
  · exact scaled_upper κ ht
theorem weight_deriv (κ : ℝ) (i : Bool) {t : ℝ} (ht : leftEnd i < t) :
    Rate (weight κ i) (-other κ i t) t := by
  have hd := (derivative (other_cont κ i) ((left_pos i).trans ht)).sub_const (area (other κ i) 2)
  apply (hd.const_sub (2 * start κ i 2)).congr (scaled κ i ht.le)
  filter_upwards [lt_mem_nhds ht] with x hx
  exact scaled κ i hx.le
theorem step (κ : ℝ) (i : Bool) (u v : ℝ) (hu : leftEnd i ≤ u) (hv : u ≤ v) :
    ∃ z, u-1 ≤ z ∧ z ≤ v-1 ∧
      u*levelAt κ i u - v*levelAt κ i v = (v-u)*levelAt κ (!i) z := by
  have h0 := (left_pos i).trans_le hu
  obtain ⟨z,⟨hz,hz'⟩,he⟩ := area_mean (other_cont κ i) h0.le hv
  refine ⟨z-1,by linarith,by linarith,?_⟩
  change weight κ i u - weight κ i v = (v-u)*other κ i z
  rw [scaled κ i hu, scaled κ i (hu.trans hv)]
  linarith
def joint (κ : ℝ) := mass (levelAt κ false) (levelAt κ true)
theorem joint_cont (κ : ℝ) : Continuous (joint κ) :=
  continuous_id.mul ((level_cont κ false).add (level_cont κ true))
theorem joint_deriv (κ : ℝ) {x : ℝ} (hx : 2 < x) :
    Rate (joint κ) (-(levelAt κ false (x-1)+levelAt κ true (x-1))) x := by
  have hg := weight_deriv κ false (t:=x) hx
  have hf := weight_deriv κ true (t:=x) (by change 19/20 < x; linarith)
  have hs : joint κ = fun z => weight κ false z + weight κ true z := by
    funext z
    simp [joint,mass,weight,mul_add]
  rw [hs]
  have he : -(levelAt κ false (x-1)+levelAt κ true (x-1)) =
      -other κ false x + -other κ true x := by
    simp [other, neg_add_rev]
  rw [he]
  exact hg.add hf
def phase (κ : ℝ) := centered (levelAt κ false) (levelAt κ true) κ
theorem phase_cont (κ : ℝ) : Continuous (fun x => x * phase κ x) :=
  continuous_id.mul (continuous_const.sub
    (((level_cont κ false).sub (level_cont κ true)).div_const 2))
theorem phase_deriv (κ : ℝ) {x : ℝ} (hx : 2 < x) :
    Rate (fun y => y * phase κ y) (phase κ (x-1)) x := by
  have hg := weight_deriv κ false (t:=x) hx
  have hf := weight_deriv κ true (t:=x) (by change 19/20 < x; linarith)
  have hd := (Rate.linear x κ).sub ((hg.sub hf).div_const 2)
  have he : phase κ (x-1) = κ - (-other κ false x - -other κ true x)/2 := by
    simp only [phase,centered,other,Bool.not_true,Bool.not_false]
    ring
  rw [he]
  apply hd.congr
  · simp only [phase,centered,weight]
    ring
  filter_upwards with z
  simp only [phase,centered,weight]
  ring
end
end Erdos708.DelayBuild
end

-- BuchstabExistence.lean
section
namespace Erdos708.DelayBuild
open Set Filter Erdos708.RealPrimitive Erdos708.ProductClock
noncomputable section
theorem joint_first (κ : ℝ) {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 2) :
    joint κ x = 2 := by
  have hu := upper κ (by linarith : 19/20 ≤ x) (by linarith)
  change x * (levelAt κ false x + levelAt κ true x) = 2
  rw [lower κ hx', add_comm, hu, mul_div_cancel₀ _ (by linarith : x ≠ 0)]
def balance (κ : ℝ) (x : ℝ) : ℝ :=
  (x-1)*joint κ x - (area (joint κ) x - area (joint κ) (x-1))
theorem balance_start (κ : ℝ) : balance κ 2 = 0 := by
  obtain ⟨z,hz,hz'⟩ := area_mean (joint_cont κ) (a:=1) (b:=2) (by norm_num) (by norm_num)
  rw [joint_first κ hz.1 hz.2] at hz'
  rw [balance, joint_first κ (by norm_num : (1:ℝ) ≤ 2) le_rfl, show (2:ℝ)-1=1 by norm_num]
  linarith
theorem balance_cont (κ : ℝ) {x : ℝ} (hx : 2 ≤ x) : ContinuousAt (balance κ) x := by
  have hj := joint_cont κ
  have h1 : ContinuousAt (area (joint κ)) x := area_continuous hj (by linarith)
  have h2 : ContinuousAt (fun t => area (joint κ) (t-1)) x :=
    (area_continuous hj (a:=x-1) (by linarith)).comp (f:=fun t : ℝ => t-1)
      (continuousAt_id.sub continuousAt_const)
  exact ((continuousAt_id.sub continuousAt_const).mul hj.continuousAt).sub (h1.sub h2)
theorem balance_deriv (κ : ℝ) {x : ℝ} (hx : 2 < x) :
    Rate (balance κ) 0 x := by
  have hj := joint_cont κ
  have h1 := derivative hj (by linarith : 0 < x)
  have h2 := (derivative hj (by linarith : 0 < x-1)).shift_one (x:=x)
  have hd := ((joint_deriv κ hx).mul_shift 1).sub (h1.sub h2)
  have he : joint κ x + (x-1)*(-(levelAt κ false (x-1)+levelAt κ true (x-1))) -
      (joint κ x-joint κ (x-1)) = 0 := by
    unfold joint mass
    ring
  rw [← he]
  exact hd
theorem rolling (κ : ℝ) (t : ℝ) (ht : 2 ≤ t) :
    ∃ z, t-1 < z ∧ z < t ∧ (t-1)*joint κ t = joint κ z := by
  have hb : balance κ t = 0 := by
    rcases ht.eq_or_lt with he|he
    · exact he ▸ balance_start κ
    have hcont : ContinuousOn (balance κ) (Icc 2 t) :=
      fun _ hx => (balance_cont κ hx.1).continuousWithinAt
    obtain ⟨z,_,hh⟩ := mean_rate (balance κ) (fun _ => 0) he hcont
      (fun _ hx => balance_deriv κ hx.1)
    rw [eq_div_iff (sub_pos.mpr he).ne', balance_start] at hh
    linarith
  obtain ⟨z,hz,he⟩ := interior_mean (joint_cont κ) (by linarith : 0 < t-1) (by linarith : t-1 < t)
  rw [balance] at hb
  exact ⟨z,hz.1,hz.2,by linarith⟩
theorem joint_step (κ : ℝ) (u v : ℝ) (hu : 2 ≤ u) (hv : u ≤ v) :
    ∃ z, u-1 ≤ z ∧ z ≤ v-1 ∧
      joint κ u - joint κ v = (v-u)*(levelAt κ false z + levelAt κ true z) := by
  rcases hv.eq_or_lt with h|h
  · subst v
    exact ⟨u-1,le_rfl,le_rfl,by simp⟩
  obtain ⟨z,hz,he⟩ := mean_rate (joint κ)
    (fun x => -(levelAt κ false (x-1)+levelAt κ true (x-1))) h
    (joint_cont κ).continuousOn (fun _ hx => joint_deriv κ (hu.trans_lt hx.1))
  rw [eq_div_iff (sub_pos.mpr h).ne'] at he
  exact ⟨z-1,by linarith [hz.1],by linarith [hz.2],by linarith⟩
theorem phase_step (κ : ℝ) (u v : ℝ) (hu : 2 ≤ u) (hv : u ≤ v) :
    ∃ z, u-1 ≤ z ∧ z ≤ v-1 ∧
      v*phase κ v - u*phase κ u = (v-u)*phase κ z := by
  rcases hv.eq_or_lt with h|h
  · subst v
    exact ⟨u-1,le_rfl,le_rfl,by simp⟩
  obtain ⟨z,hz,he⟩ := mean_rate (fun x => x*phase κ x)
    (fun x => phase κ (x-1)) h (phase_cont κ).continuousOn
    (fun _ hx => phase_deriv κ (hu.trans_lt hx.1))
  rw [eq_div_iff (sub_pos.mpr h).ne'] at he
  exact ⟨z-1,by linarith [hz.1],by linarith [hz.2],by linarith⟩
theorem equations (κ : ℝ) : Equations (levelAt κ false) (levelAt κ true) κ where
  lower _ ht := lower κ ht
  upper _ ht ht' := upper κ ht ht'
  step i u v hu hv := by
    cases i
    · exact step κ false u v hu hv
    · exact step κ true u v hu hv
  total := joint_step κ
  average := rolling κ
  difference := phase_step κ
theorem exists_equations (κ : ℝ) : ∃ g f, Equations g f κ := ⟨_,_,equations κ⟩
end
end Erdos708.DelayBuild
end

-- MertensCompare.lean
section
namespace Erdos708.Mertens
open Finset FloorKernels Buchstab ArithmeticFunction
open scoped ArithmeticFunction
noncomputable section
variable {κ γ y : ℝ}
theorem finite (h : Regular γ) (hc : EulerValue κ) (hy : 250000 ≤ y)
    {r : ℕ} (hr : 4 ≤ r) (hx : 400*(r:ℝ)^4 ≤ Real.log y) :
    |density (primes y)*Real.log y - κ| ≤ 12/r := by
  let m := 100*r^4
  let T := Real.log y/(m:ℝ)
  let u := r^2
  let v := u+r
  have hm : 18 ≤ m := by
    unfold m
    have hr1 : 1 ≤ r^4 := Nat.one_le_pow _ _ (by omega)
    omega
  have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have he : Real.log y = m*T := (mul_div_cancel₀ _ hm'.ne').symm
  have ht : 4 ≤ T := by
    unfold T m
    rw [le_div_iff₀ hm']
    unfold m
    push_cast
    linarith
  have hx' : 1 ≤ Real.log y := by
    have hs : (18:ℝ) ≤ m := by exact_mod_cast hm
    linarith [mul_le_mul_of_nonneg_left ht hm'.le]
  have hD := renewal h hy ht he
  obtain ⟨g,f,P⟩ := DelayBuild.exists_equations κ
  obtain ⟨hk,hk'⟩ := P.constant_bounds hc
  have hu : 2 ≤ u := by unfold u; nlinarith
  have hv : 2 ≤ v := by unfold v; omega
  have h25 : 25*v^2 ≤ m := by
    have hle : v ≤ 2*r^2 := by unfold v u; nlinarith
    calc
      25*v^2 ≤ 25*(2*r^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)
      _ = m := by unfold m; ring
  have hu25 : 25*u^2 ≤ m :=
    le_trans (Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left (show u ≤ v by unfold v; omega) 2)) h25
  have hU := at_grid hD hm hu hu25 P.buchstab hc (by linarith) (by linarith)
  have hV := at_grid hD hm hv h25 P.buchstab hc (by linarith) (by linarith)
  have hxz : cutoff T (m*u) ≤ cutoff T (m*v) :=
    cutoff_mono (by linarith) (Nat.mul_le_mul_left _ (by unfold v; omega))
  have h1 : 1 ≤ cutoff T (m*u) := Real.one_le_exp
    (mul_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ T))
  have hu' : (u:ℝ) = (r:ℝ)^2 := by unfold u; push_cast; rfl
  have hv' : (v:ℝ) = (r:ℝ)^2+r := by unfold v; rw [Nat.cast_add,hu']
  have hlx : Real.log (cutoff T (m*u)) = (r:ℝ)^2*Real.log y := by
    rw [cutoff,Real.log_exp,Nat.cast_mul,hu',he]
    ring
  have hlz : Real.log (cutoff T (m*v)) = ((r:ℝ)^2+r)*Real.log y := by
    rw [cutoff,Real.log_exp,Nat.cast_mul,hv',he]
    ring
  rw [hu'] at hU
  rw [hv'] at hV
  exact from_harmonic (listed y) (by exact_mod_cast hr : (4:ℝ) ≤ r) (by linarith)
    h1 hxz hlx hlz (by linarith) (h.charge hy hx') hU hV
theorem normalized (h : Regular γ) (hc : EulerValue κ) (ε : ℝ) (hε : 0 < ε) :
    ∃ y0 : ℝ, ∀ y : ℝ, y0 ≤ y →
      |(∏ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1-(p:ℝ)⁻¹))*Real.log y - κ| ≤ ε := by
  obtain ⟨r,hr⟩ := exists_nat_gt (4+12/ε)
  have h0 : (4:ℝ) < r := by linarith [show (0:ℝ) < 12/ε by positivity]
  have hr0 : (0:ℝ) < r := by linarith
  have hl : 12/(r:ℝ) ≤ ε := by
    rw [div_le_iff₀ hr0]
    linarith [(div_lt_iff₀ hε).mp (show 12/ε < r by linarith)]
  refine ⟨max 250000 (Real.exp (400*(r:ℝ)^4)),?_⟩
  intro y hy
  obtain ⟨hy',hx⟩ := max_le_iff.mp hy
  have hz := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at hz
  exact (finite h hc hy' (by exact_mod_cast h0.le : 4 ≤ r) hz).trans hl
theorem normalized_of_floors (hc : EulerValue κ) (hγ : 0 ≤ γ)
    (hm : MassBound (fun n => Λ n) 1.4)
    (he : ∀ z, 250000 ≤ z → |E (fun n => Λ n) z (Real.log z) γ| ≤ 0.11) :
    ∀ ε : ℝ, 0 < ε → ∃ y0 : ℝ, ∀ y : ℝ, y0 ≤ y →
      |(∏ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1-(p:ℝ)⁻¹))*Real.log y - κ| ≤ ε :=
  normalized (γ:=γ) ⟨hγ,hm,he⟩ hc
end
end Erdos708.Mertens
end
