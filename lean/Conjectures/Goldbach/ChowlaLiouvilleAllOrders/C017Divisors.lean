import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C011Law

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Divisors.Basic
/-! # Divisor counts in the initial word construction

The counts are defined on all integers, allowing negative exterior shifts.
The interval estimates apply at every start, including starts near zero.
-/

noncomputable section

noncomputable section
open Finset Chowla.Law

namespace Chowla.Divisors

def mass (A : Finset ℕ) : ℝ := ∑ d ∈ A, (d : ℝ)⁻¹

def w (A : Finset ℕ) (z : ℤ) : ℝ :=
  ∑ d ∈ A, if (d : ℤ) ∣ z then 1 else 0

def wPlus (A : Finset ℕ) (D : ℕ) (z : ℤ) : ℝ :=
  ∑ d ∈ A, if ((d / D : ℕ) : ℤ) ∣ z then 1 else 0

def W (A : Finset ℕ) (U V : ℝ) (z : ℤ) : ℝ :=
  if U ≤ w A z ∧ w A z ≤ V then w A z / mass A else 0

lemma mass_nonneg (A : Finset ℕ) : 0 ≤ mass A :=
  sum_nonneg fun _ _ => by positivity

lemma w_nonneg (A : Finset ℕ) (z : ℤ) : 0 ≤ w A z :=
  sum_nonneg fun _ _ => by split <;> simp

lemma wPlus_nonneg (A : Finset ℕ) (D : ℕ) (z : ℤ) : 0 ≤ wPlus A D z :=
  sum_nonneg fun _ _ => by split <;> simp

lemma w_le_wPlus (A : Finset ℕ) (D : ℕ) (z : ℤ) (hd : ∀ d ∈ A, D ∣ d) : w A z ≤ wPlus A D z := by
  apply sum_le_sum
  intro d hda
  have h : ((d / D : ℕ) : ℤ) ∣ d := by exact_mod_cast Nat.div_dvd_of_dvd (hd d hda)
  split
  · rename_i hz
    rw [ite_eq_left (dvd_trans h hz)]
  · split <;> simp

lemma W_nonneg (A : Finset ℕ) (U V : ℝ) (z : ℤ) : 0 ≤ W A U V z := by
  unfold W
  split
  · exact div_nonneg (w_nonneg _ _) (mass_nonneg _)
  · exact le_rfl

lemma W_le (A : Finset ℕ) (U V : ℝ) (z : ℤ) : W A U V z ≤ w A z / mass A := by
  unfold W
  split
  · exact le_rfl
  · exact div_nonneg (w_nonneg _ _) (mass_nonneg _)

lemma W_le_cap (A : Finset ℕ) (U : ℝ) {V : ℝ} (hV : 0 ≤ V) (z : ℤ) :
    W A U V z ≤ V / mass A := by
  unfold W
  split
  · rename_i h
    exact div_le_div_of_nonneg_right h.2 (mass_nonneg _)
  · exact div_nonneg hV (mass_nonneg _)

lemma w_le_card (A : Finset ℕ) (z : ℤ) : w A z ≤ A.card := by
  simpa [w, wPlus] using sum_le_card_nsmul A (fun d => if (d : ℤ) ∣ z then (1 : ℝ) else 0)
    1 (fun d _ => by split <;> simp)

lemma wPlus_le_card (A : Finset ℕ) (D : ℕ) (z : ℤ) : wPlus A D z ≤ A.card := by
  simpa [w, wPlus] using sum_le_card_nsmul A
    (fun d => if ((d / D : ℕ) : ℤ) ∣ z then (1 : ℝ) else 0)
    1 (fun d _ => by split <;> simp)

lemma w_nat (A : Finset ℕ) (n : ℕ) :
    w A n = ∑ d ∈ A, if d ∣ n then (1 : ℝ) else 0 := by
  simp only [w, Int.natCast_dvd_natCast]

lemma bdd_w (A : Finset ℕ) (z : ℕ → ℤ) : Bdd fun _ n => w A (z n) :=
  ⟨A.card, fun _ _ => by rw [abs_of_nonneg (w_nonneg _ _)]; exact w_le_card _ _⟩

lemma bdd_wPlus (A : Finset ℕ) (D : ℕ) (z : ℕ → ℤ) : Bdd fun _ n => wPlus A D (z n) :=
  ⟨A.card, fun _ _ => by rw [abs_of_nonneg (wPlus_nonneg _ _ _)]; exact wPlus_le_card _ _ _⟩

lemma I_w (u : Cut) (b : ℕ) (A : Finset ℕ) (ha : ∀ d ∈ A, 0 < d) :
    I u b (fun _ n => w A n) = b * mass A := by
  simp only [w_nat]
  rw [I_sum u b A (fun d _ n => if d ∣ n then (1 : ℝ) else 0)
    (fun d _ => Swap.bdd_dvd d), mass, mul_sum]
  exact sum_congr rfl fun d hd => Swap.I_dvd u b (ha d hd)

end Chowla.Divisors
end
end

-- Chowla.Divisors.Caps
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

lemma sum_shift_dvd_le (z : ℤ) (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ i ∈ range n, if (d : ℤ) ∣ z+i then (1 : ℝ) else 0) ≤
      n * (d : ℝ)⁻¹ + 1 := by
  let a := ((z - 1) % (d : ℤ)).toNat
  have h0 : 0 ≤ (z-1) % (d : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : (z-1) % (d : ℤ) < d := Int.emod_lt_of_pos _ (by omega)
  have ha : a < d := by unfold a; omega
  have he (i : ℕ) : (d : ℤ) ∣ z+i ↔ d ∣ a+i+1 := by
    rw [← Int.natCast_dvd_natCast, Int.natCast_add, Int.natCast_add, Int.natCast_one,
      show (a:ℤ) = (z-1) % (d:ℤ) from Int.toNat_of_nonneg h0, add_assoc]
    conv_lhs => rw [show z+(i:ℤ) = z-1+(i+1) by omega]
    rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
    conv_lhs => rw [Int.add_emod]
    conv_rhs => rw [Int.add_emod, Int.emod_emod]
  let f (j : ℕ) := if d ∣ j+1 then (1 : ℝ) else 0
  have h : (∑ i ∈ range n, f (a+i)) ≤ ∑ i ∈ range (a+n), f i := by
    rw [sum_range_add]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by unfold f; split <;> simp)
  simp only [he]
  refine h.trans ?_
  dsimp only [f]
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [Swap.sum_dvd, ← div_eq_mul_inv, ← div_self hp.ne', ← add_div, le_div_iff₀ hp]
  exact_mod_cast (Nat.div_mul_le_self (a+n) d).trans (show a+n ≤ n+d by omega)

lemma sum_w_le (A : Finset ℕ) (z : ℤ) (n : ℕ) {Q : ℕ} (hQ : 0 < Q)
    (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) :
    (∑ i ∈ range n, w A (z+i)) ≤ (n+2*(Q:ℝ))*mass A := by
  unfold w mass
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun d hd => (sum_shift_dvd_le z n (hQ.trans_le (ha d hd).1)).trans ?_
  have h : (0:ℝ) < d := by exact_mod_cast hQ.trans_le (ha d hd).1
  rw [add_mul]
  apply add_le_add le_rfl
  rw [← div_eq_mul_inv, one_le_div h]
  exact_mod_cast (ha d hd).2.le

lemma sum_wPlus_le (A : Finset ℕ) (D : ℕ) (z : ℤ) (n : ℕ) {Q : ℕ} (hQ : 0 < Q)
    (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (hD : 0 < D) (hd : ∀ d ∈ A, D ∣ d) :
    (∑ i ∈ range n, wPlus A D (z+i)) ≤ ((D:ℝ)*n+2*Q)*mass A := by
  unfold wPlus mass
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun d hda => ?_
  have hdn : 0 < d := hQ.trans_le (ha d hda).1
  have h : (0:ℝ) < d := by exact_mod_cast hdn
  have he : 0 < d / D := Nat.div_pos (Nat.le_of_dvd hdn (hd d hda)) hD
  refine (sum_shift_dvd_le z n he).trans ?_
  rw [Nat.cast_div (hd d hda) (by positivity : (D : ℝ) ≠ 0), inv_div, add_mul,
    show (n:ℝ)*(D/d:ℝ) = D*n*(d:ℝ)⁻¹ by ring]
  apply add_le_add le_rfl
  rw [← div_eq_mul_inv, one_le_div h]
  exact_mod_cast (ha d hda).2.le

lemma sum_W_le (A : Finset ℕ) (U V : ℝ) (z : ℤ) (n : ℕ) {Q : ℕ} (hQ : 0 < Q)
    (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (hm : 0 < mass A) :
    (∑ i ∈ range n, W A U V (z+i)) ≤ n+2*(Q:ℝ) := by
  refine (sum_le_sum (s := range n) (fun i _ => W_le A U V (z+i))).trans ?_
  rw [← sum_div, div_le_iff₀ hm]
  exact sum_w_le _ _ _ hQ ha

end Chowla.Divisors
end
end

-- Chowla.Divisors.Period
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

variable {A : Finset ℕ} {Q : ℕ}

lemma w_modEq (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    {x y : ℕ} (h : x ≡ y [MOD (2*Q).factorial]) : w A x = w A y := by
  rw [w_nat,w_nat]
  refine sum_congr rfl fun d hd => ?_
  simp only [h.dvd_iff (Nat.dvd_factorial (hQ.trans_le (hA d hd).1) (hA d hd).2.le)]

lemma W_modEq (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (U V : ℝ)
    {x y : ℕ} (h : x ≡ y [MOD (2*Q).factorial]) : W A U V x = W A U V y := by
  simp only [W,w_modEq hQ hA h]

lemma w_coprime (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    {d : ℕ} (hd : d.Coprime (2*Q).factorial) (x : ℕ) :
    w A (↑(d*x)) = w A x := by
  rw [w_nat,w_nat]
  refine sum_congr rfl fun a ha => ?_
  have h := (hd.of_dvd_right
    (Nat.dvd_factorial (hQ.trans_le (hA a ha).1) (hA a ha).2.le)).symm
  have he : a ∣ d*x ↔ a ∣ x :=
    ⟨fun hax => h.dvd_of_dvd_mul_left hax, fun hax => dvd_mul_of_dvd_right hax _⟩
  simp only [he]

lemma W_coprime (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (U V : ℝ)
    {d : ℕ} (hd : d.Coprime (2*Q).factorial) (x : ℕ) :
    W A U V (↑(d*x)) = W A U V x := by
  simp only [W,w_coprime hQ hA hd]

lemma I_period_mul (u : Cut) (b : ℕ) {M : ℕ} (f : ℕ → ℝ)
    (hf : Bdd (fun _ n => f n)) (hper : ∀ x, f (x+M) = f x) :
    (M:ℝ) * I u b (fun _ n => f n) = b * ∑ i ∈ range M, f i := by
  have h (n : ℕ) : ∑ i ∈ range M, f (n+i) = ∑ i ∈ range M, f i := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e := sum_range_succ' (fun i => f (n+i)) M
      rw [sum_range_succ, hper,Nat.add_zero] at e
      rw [← ih]
      simp only [Nat.succ_add, Nat.add_succ] at e ⊢
      exact (add_right_cancel e).symm
  let F (i : ℕ) : Obs := fun _ n => f (n+i)
  have hb (i : ℕ) : Bdd (F i) := by
    obtain ⟨C,hC⟩ := hf
    exact ⟨C,fun X n => hC X _⟩
  calc
    _ = ∑ i ∈ range M, I u b (F i) := by
      simp only [F, I_shift u b hf, sum_const, card_range, nsmul_eq_mul]
    _ = I u b (fun _ n => ∑ i ∈ range M, f (n+i)) :=
      (I_sum u b _ F (fun i _ => hb i)).symm
    _ = _ := by simp only [h,I_const]

lemma I_period_scale (u : Cut) (b k : ℕ) {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ)
    (hf : Bdd (fun _ n => f n)) (hper : ∀ x, f (x+M) = f x) :
    I u (k*b) (fun _ n => f n) = k * I u b (fun _ n => f n) := by
  apply mul_left_cancel₀ (by positivity : (M:ℝ) ≠ 0)
  rw [I_period_mul u _ _ hf hper, mul_left_comm (M:ℝ), I_period_mul u _ _ hf hper,
    Nat.cast_mul, mul_assoc]

end Chowla.Divisors
end
end

-- Chowla.Divisors.Subsets
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

def weight (h : Finset ℕ) : ℝ := (↑(∏ p ∈ h, p) : ℝ)⁻¹

lemma weight_nonneg (h : Finset ℕ) : 0 ≤ weight h := by unfold weight; positivity

def elementary (S : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ h ∈ S.powersetCard m, weight h

lemma elementary_nonneg (S : Finset ℕ) (m : ℕ) : 0 ≤ elementary S m :=
  sum_nonneg fun _ _ => weight_nonneg _

@[simp] lemma elementary_zero (S : Finset ℕ) : elementary S 0 = 1 := by
  simp [elementary, weight]

/-- Remove one prime from each subset. The identity keeps both
the exact increment and the cost of avoiding repeated primes. -/
lemma elementary_recurrence (S : Finset ℕ) (m : ℕ) :
    ((m:ℝ)+1) * elementary S (m+1) =
      ∑ h ∈ S.powersetCard m, weight h * mass (S \ h) := by
  have hr : ((m:ℝ)+1) * elementary S (m+1) =
      ∑ h ∈ S.powersetCard (m+1), ∑ _p ∈ h, weight h := by
    rw [elementary, mul_sum]
    refine sum_congr rfl fun h hh => ?_
    rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hh).2, Nat.cast_add, Nat.cast_one]
  rw [hr]
  simp only [mass, mul_sum]
  rw [sum_sigma' (σ := fun _ => ℕ) _ (fun h => h) (fun h _ => weight h),
      sum_sigma' (σ := fun _ => ℕ) _ (fun h => S \ h) (fun h p => weight h * (p:ℝ)⁻¹)]
  refine sum_bij' (fun x _ => ⟨x.1.erase x.2, x.2⟩) (fun x _ => ⟨insert x.2 x.1, x.2⟩)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨h,hp⟩ := mem_sigma.mp hx
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    apply mem_sigma.mpr
    exact ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs,
      by rw [card_erase_of_mem hp, hc]; omega⟩, mem_sdiff.mpr ⟨hs hp, notMem_erase _ _⟩⟩
  · obtain ⟨h,hp⟩ := mem_sigma.mp hx
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp hp
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hp₁ hs,
      by rw [card_insert_of_notMem hp₂,hc]⟩, mem_insert_self ..⟩
  · obtain ⟨h,hp⟩ := mem_sigma.mp hx
    simp only [insert_erase hp]
  · obtain ⟨h,hp⟩ := mem_sigma.mp hx
    simp only [erase_insert (mem_sdiff.mp hp).2]
  · obtain ⟨h,hp⟩ := mem_sigma.mp hx
    dsimp only [weight]
    rw [← mul_prod_erase _ _ hp, Nat.cast_mul, mul_inv, mul_comm]

lemma elementary_bound_add (S : Finset ℕ) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    elementary S (m+j) ≤ elementary S m * (mass S / m)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih
      (div_nonneg (mass_nonneg _) (Nat.cast_nonneg _)))
    have hp : (0:ℝ) < m := by exact_mod_cast hm
    rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm]
    have hi : (m:ℝ) ≤ ((m+j : ℕ):ℝ)+1 := by push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) j)]
    refine (mul_le_mul_of_nonneg_right hi (elementary_nonneg S (m+j+1))).trans ?_
    rw [elementary_recurrence, elementary, sum_mul]
    refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg h)
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p _ _ => by positivity)

lemma elementary_lower (S : Finset ℕ) {m : ℕ} (hm : 0 < m)
    (hS : 2 ≤ mass S) (hp : ∀ p ∈ S, m ≤ p) :
    ((m:ℝ)⁻¹)^m ≤ elementary S m := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  suffices ∀ k : ℕ, k ≤ m → ((m:ℝ)⁻¹)^k ≤ elementary S k from this m le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : ((k:ℝ)+1) ≤ m := by exact_mod_cast hk
    rw [pow_succ, ← div_eq_mul_inv, div_le_iff₀ hmr, mul_comm]
    refine (ih (by omega)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk' (elementary_nonneg S (k+1)))
    rw [elementary_recurrence, elementary]
    refine sum_le_sum fun h hh => ?_
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hh
    have ha : mass h ≤ 1 := by
      refine (sum_le_card_nsmul h (fun p => (p:ℝ)⁻¹) ((m:ℝ)⁻¹)
        (fun p hph => ?_)).trans ?_
      · simpa using one_div_le_one_div_of_le hmr (show (m:ℝ) ≤ p from by exact_mod_cast hp p (hs hph))
      · rw [nsmul_eq_mul, hc, ← div_eq_mul_inv, div_le_one hmr]
        exact_mod_cast (show k ≤ m by omega)
    have he : mass (S \ h) + mass h = mass S := sum_sdiff hs
    exact le_mul_of_one_le_right (weight_nonneg _) (by linarith)

end Chowla.Divisors
end
end

-- Chowla.Divisors.Laws
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

/-- Forward translation invariance implies the same identity for integer shifts
if one supplies a bounded observation on all of ℤ. -/
lemma I_translate (u : Cut) (b : ℕ) {F : ℤ → ℝ} {C : ℝ}
    (hF : ∀ x, |F x| ≤ C) (a : ℤ) :
    I u b (fun _ n => F ((n:ℤ)+a)) = I u b (fun _ n => F n) := by
  let f : Obs := fun _ n => F ((n:ℤ)+a)
  let g : Obs := fun _ n => F n
  have hf : Bdd f := ⟨C, fun _ _ => hF _⟩
  have hg : Bdd g := ⟨C, fun _ _ => hF _⟩
  change I u b f = I u b g
  rw [← I_shift u b hf (-a).toNat, ← I_shift u b hg a.toNat]
  apply I_congr
  intro X n _ _
  unfold f g
  congr 1
  omega

/-- Push the integer shift onto the residue condition. -/
lemma I_progression (u : Cut) (b : ℕ) {F : ℤ → ℝ} {C : ℝ}
    (hF : ∀ x, |F x| ≤ C) {d : ℕ} (hd : 0 < d) (a : ℤ) :
    I u b (fun _ n => F ((d:ℤ)*n+a)) =
      I u (d*b) (fun _ n => if (d:ℤ) ∣ (n:ℤ)-a then F n else 0) := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hF 0)
  let g : ℤ → ℝ := fun z => if (d:ℤ) ∣ z-a then F z else 0
  have hg : ∀ z, |g z| ≤ C := by
    intro z
    unfold g
    split
    · exact hF z
    · simpa using hc
  rw [← I_translate u (d*b) hg a]
  simp only [g, add_sub_cancel_right, Int.natCast_dvd_natCast]
  rw [I_dilate u b (fun _ n => F ((n:ℤ)+a)) hd]
  simp only [Int.natCast_mul]

lemma I_mono_time (u : Cut) {a b : ℕ} (hab : a ≤ b) {f : Obs}
    (hf : Bdd f) (h : ∀ X n, 0 ≤ f X n) : I u a f ≤ I u b f := by
  rw [← I_restrict u hab f]
  obtain ⟨C,hC⟩ := hf
  have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  refine I_mono u b ⟨C, fun X n => ?_⟩ ⟨C,hC⟩ (fun X n => ?_)
  · dsimp only
    split
    · exact hC _ _
    · simpa using hc
  · split
    · exact le_rfl
    · exact h _ _

lemma w_eq_card (A : Finset ℕ) (z : ℤ) :
    w A z = ((A.filter (fun p : ℕ => (p:ℤ) ∣ z)).card:ℝ) := by
  simp [w]

lemma I_affine_eq (u : Cut) (b : ℕ) (A : Finset ℕ) {d : ℕ}
    (ha : ∀ p ∈ A, p.Prime) (hd : ∀ p ∈ A, ¬p ∣ d)
    (F : ℝ → ℝ) (C : ℝ) (hF : ∀ z : ℤ, |F (w A z)| ≤ C) (a : ℤ) :
    I u b (fun _ n => F (w A ((d:ℤ)*n+a))) = I u b (fun _ n => F (w A n)) := by
  have hc : Nat.Coprime d (∏ p ∈ A, p) :=
    Nat.Coprime.prod_right (t := A) (s := fun p => p) fun p hp =>
      ((ha p hp).coprime_iff_not_dvd.mpr (hd p hp)).symm
  obtain ⟨x,y,hxy⟩ := hc.isCoprime
  rw [← I_translate u b (F := fun z => F (w A z)) hF (x*a)]
  apply I_congr
  intro X n _ _
  apply congrArg F
  apply sum_congr rfl
  intro p hp
  have hpa : (p : ℤ) ∣ (↑(∏ p ∈ A, p) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun q => q) hp)
  have hdiv : (p:ℤ) ∣ (d:ℤ)*n+a - d*((n:ℤ)+x*a) := by
    have he : (d:ℤ)*n+a - d*((n:ℤ)+x*a) = y*(↑(∏ p ∈ A, p):ℤ)*a := by
      linear_combination -a*hxy
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpa y) a
  have hp' := ((ha p hp).coprime_iff_not_dvd.mpr (hd p hp)).isCoprime
  have hdvd : (p:ℤ) ∣ (d:ℤ)*n+a ↔ (p:ℤ) ∣ (n:ℤ)+x*a :=
    (Int.modEq_iff_dvd.mpr hdiv).symm.dvd_iff.trans
      ⟨hp'.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h d⟩
  simp only [hdvd]

end Chowla.Divisors
end
end

-- Chowla.Divisors.Rare
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

/-- The expected number of size-m subsets of S dividing a random integer. -/
lemma I_factorial (u : Cut) (b : ℕ) (S : Finset ℕ) (m : ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    I u b (fun _ n => ∑ h ∈ S.powersetCard m,
      if (∏ p ∈ h, p) ∣ n then (1:ℝ) else 0) = b * elementary S m := by
  rw [I_sum u b _ (fun h : Finset ℕ => fun _ n =>
    if (∏ p ∈ h, p) ∣ n then (1:ℝ) else 0) (fun h _ => Swap.bdd_dvd _),
    elementary, mul_sum]
  exact sum_congr rfl fun h hh => Swap.I_dvd u b
    (prod_pos fun p hp => (hS p ((mem_powersetCard.mp hh).1 hp)).pos)

lemma prod_dvd_of_primes {h : Finset ℕ} {n : ℕ}
    (hp : ∀ p ∈ h, p.Prime) (hd : ∀ p ∈ h, p ∣ n) : (∏ p ∈ h, p) ∣ n := by
  rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
  exact prod_dvd_of_coprime (s := fun p : ℕ => (p:ℤ))
    (fun p hp' q hq hn => ((Nat.coprime_primes (hp p hp') (hp q hq)).mpr hn).isCoprime)
    (fun p hp' => Int.natCast_dvd_natCast.mpr (hd p hp'))

lemma bdd_flag (P : ℕ → Prop) [DecidablePred P] :
    Bdd fun _ n => if P n then (1:ℝ) else 0 := by
  refine ⟨1, fun _ _ => ?_⟩
  dsimp only
  split <;> simp

lemma I_rare (u : Cut) (b : ℕ) (S : Finset ℕ) (m : ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    I u b (fun _ n => if (m:ℝ) ≤ w S n then (1:ℝ) else 0) ≤ b * elementary S m := by
  rw [← I_factorial u b S m hS]
  refine I_mono u b (bdd_flag _) (bdd_sum _ (fun h : Finset ℕ => fun _ n =>
    if (∏ p ∈ h, p) ∣ n then (1:ℝ) else 0) (fun h _ => Swap.bdd_dvd _)) ?_
  intro X n
  split
  · rename_i h
    rw [w_eq_card] at h
    have hc : m ≤ #(S.filter fun p : ℕ => (p:ℤ) ∣ n) := by exact_mod_cast h
    obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq hc
    have hm : T ∈ S.powersetCard m := mem_powersetCard.mpr
      ⟨hT.trans (filter_subset _ _), hcard⟩
    have hdvd : (∏ p ∈ T, p) ∣ n :=
      prod_dvd_of_primes (fun p hp => hS p (mem_filter.mp (hT hp)).1)
        (fun p hp => Int.natCast_dvd_natCast.mp (mem_filter.mp (hT hp)).2)
    have he := single_le_sum (s := S.powersetCard m)
      (f := fun h => if (∏ p ∈ h, p) ∣ n then (1:ℝ) else 0)
      (fun _ _ => by split <;> simp) hm
    rw [ite_eq_left hdvd] at he
    exact he
  · exact sum_nonneg fun _ _ => by split <;> simp

/-- The rare-event bound can be used for an arbitrary predicate lying over the tail. -/
lemma I_rare_sub (u : Cut) (b : ℕ) (S : Finset ℕ) (m : ℕ)
    (hS : ∀ p ∈ S, p.Prime) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ n, P n → (m:ℝ) ≤ w S n) :
    I u b (fun _ n => if P n then (1:ℝ) else 0) ≤ b * elementary S m := by
  refine (I_mono u b (bdd_flag P) (bdd_flag _) ?_).trans (I_rare u b S m hS)
  intro X n
  by_cases hp : P n
  · simp [hp, h n hp]
  · rw [ite_eq_right hp]
    split <;> simp

/-- On a rare unweighted set, at most U marked rows can contribute
at one common output. The shift may be chosen differently for each row. -/
lemma sum_rare (u : Cut) (b : ℕ) (A S : Finset ℕ) {Q : ℕ}
    (hA : ∀ d ∈ A, 0 < d ∧ d < 2*Q)
    (hS : ∀ p ∈ S, p.Prime) (m : ℕ) (a : ℕ → ℤ)
    (P : ℤ → Prop) [DecidablePred P] {U : ℝ} (hU : 0 ≤ U)
    (hrare : ∀ z, P z → (m:ℝ) ≤ w S z)
    (hcap : ∀ z, P z →
      (∑ d ∈ A, if (d:ℤ) ∣ z - a d then (1:ℝ) else 0) ≤ U) :
    (∑ d ∈ A, I u b (fun _ n => if P ((d:ℤ)*n+a d) then (1:ℝ) else 0))
      ≤ U * ((2*Q*b:ℕ) : ℝ) * elementary S m := by
  let H : ℕ → Obs := fun d _ n =>
    if (d:ℤ) ∣ (n:ℤ)-a d then if P n then 1 else 0 else 0
  have hH (d : ℕ) : Bdd (H d) := by
    refine ⟨1, fun _ _ => ?_⟩
    unfold H
    split_ifs <;> simp
  let F (z : ℤ) := if P z then (1:ℝ) else 0
  have hF (z : ℤ) : |F z| ≤ 1 := by unfold F; split <;> simp
  calc
    _ ≤ ∑ d ∈ A, I u (2*Q*b) (H d) := by
      apply sum_le_sum
      intro d hd
      change I u b (fun _ n => F ((d:ℤ)*n+a d)) ≤ _
      rw [I_progression u b hF (hA d hd).1 (a d)]
      exact I_mono_time u (Nat.mul_le_mul_right _ (hA d hd).2.le) (hH d)
        (fun _ _ => by unfold F; split_ifs <;> simp)
    _ = I u (2*Q*b) (fun X n => ∑ d ∈ A, H d X n) :=
      (I_sum u _ _ _ (fun d _ => hH d)).symm
    _ ≤ I u (2*Q*b) (fun _ n => U * F n) := by
      apply I_mono u _ (bdd_sum _ _ (fun d _ => hH d))
        ((bdd_const U).mul ⟨1, fun _ n => hF n⟩)
      intro X n
      by_cases hp : P n
      · simpa only [H, F, ite_eq_left hp, mul_one] using hcap _ hp
      · simp [H, F, hp]
    _ ≤ _ := by
      rw [I_const_mul u _ _ (show Bdd (fun _ n => F n) from ⟨1, fun _ n => hF n⟩), mul_assoc U]
      exact mul_le_mul_of_nonneg_left (I_rare_sub u (2*Q*b) S m hS (fun n => P n)
        (fun n h => hrare _ h)) hU

end Chowla.Divisors
end
end

-- Chowla.Divisors.Profile
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

def hits (S : Finset ℕ) (z : ℤ) := S.filter (fun p : ℕ => (p:ℤ) ∣ z)

lemma w_hits (S : Finset ℕ) (z : ℤ) : w S z = ((hits S z).card:ℝ) := w_eq_card _ _

lemma mem_hits {S : Finset ℕ} {p : ℕ} {z : ℤ} :
    p ∈ hits S z ↔ p ∈ S ∧ (p:ℤ) ∣ z := mem_filter

lemma mem_hits_nat {S : Finset ℕ} {p n : ℕ} :
    p ∈ hits S n ↔ p ∈ S ∧ p ∣ n := by
  rw [mem_hits, Int.natCast_dvd_natCast]

lemma hits_sub (S : Finset ℕ) (z : ℤ) : hits S z ⊆ S := filter_subset _ _

/-- The first m prime labels, a tag prime and a bounded cofactor. -/
def Tagged (D m : ℕ) (S T : Finset ℕ) (d : ℕ) : Prop :=
  ∃ h ∈ S.powersetCard m, ∃ r ∈ T, ∃ a ∈ Icc 1 16,
    d = D * (∏ p ∈ h, p) * r * a

structure Separated (D m : ℕ) (S T : Finset ℕ) : Prop where
  pos : 0 < D
  small : ∀ p ∈ S, p.Prime ∧ 16 < p ∧ D < p ∧ m ≤ p
  large : ∀ r ∈ T, r.Prime ∧ 16 < r ∧ D < r ∧ ∀ p ∈ S, p < r

variable {D m d : ℕ} {S T h : Finset ℕ} {r a : ℕ}

lemma Tagged.full (ht : Tagged D m S T d) : D ∣ d := by
  obtain ⟨h,_,r,_,a,_,rfl⟩ := ht
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

lemma Separated.hits_exact (hs : Separated D m S T) (hh : h ∈ S.powersetCard m)
    (hr : r ∈ T) (ha : a ∈ Icc 1 16) (he : d = D * (∏ p ∈ h, p) * r * a) :
    hits S d = h ∧ hits T d = {r} := by
  have hh' := (mem_powersetCard.mp hh).1
  have hr' := hs.large _ hr
  have hc : ∀ p : ℕ, p.Prime → 16 < p → D < p →
      (p ∣ d ↔ p ∈ h ∨ p = r) := by
    intro p hp hp16 hpD
    have hpn : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt hs.pos hpD
    have hpa : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt (mem_Icc.mp ha).1
      ((mem_Icc.mp ha).2.trans_lt hp16)
    have hph : p ∣ (∏ t ∈ h, t) ↔ p ∈ h := by
      constructor
      · intro hd
        by_contra hnot
        have hcop : Nat.Coprime p (∏ t ∈ h, t) := Nat.Coprime.prod_right
          (t := h) (s := fun i => i) fun i hi =>
            (Nat.coprime_primes hp (hs.small _ (hh' hi)).1).mpr
              (fun heq => hnot (heq ▸ hi))
        exact hp.coprime_iff_not_dvd.mp hcop hd
      · exact fun hm => dvd_prod_of_mem (fun t => t) hm
    have hpr : p ∣ r ↔ p = r := by
      constructor
      · intro hpd
        by_contra hne
        exact hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hr'.1).mpr hne) hpd
      · intro hpr
        rw [hpr]
    rw [he, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul, hph, hpr]
    simp [hpn, hpa]
  constructor
  · ext p
    rw [mem_hits_nat]
    by_cases hp : p ∈ S
    · obtain ⟨h₁,h₂,h₃,_⟩ := hs.small _ hp
      rw [hc _ h₁ h₂ h₃]
      simp [hp, (hr'.2.2.2 p hp).ne]
    · exact iff_of_false (fun hps => hp hps.1) (fun hph => hp (hh' hph))
  · ext p
    rw [mem_hits_nat, mem_singleton]
    by_cases hp : p ∈ T
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := hs.large _ hp
      have hn : p ∉ h := fun hph => (lt_irrefl _) (h₄ p (hh' hph))
      rw [hc _ h₁ h₂ h₃]
      simp [hp,hn]
    · exact iff_of_false (fun hpt => hp hpt.1) (fun hpr => hp (hpr ▸ hr))

lemma Separated.hits_card (hs : Separated D m S T) (ht : Tagged D m S T d) :
    #(hits S d) = m ∧ #(hits T d) = 1 := by
  obtain ⟨h,hh,r,hr,a,ha,he⟩ := ht
  obtain ⟨hs₁,hs₂⟩ := hs.hits_exact hh hr ha he
  rw [hs₁, hs₂, card_singleton]
  exact ⟨(mem_powersetCard.mp hh).2, rfl⟩

lemma tagged_count_le (A : Finset ℕ) (ht : ∀ d ∈ A, Tagged D m S T d) (z : ℤ) :
    w A z ≤ ((#(hits S z)).choose m : ℝ) * w T z * 16 := by
  let good := ((hits S z).powersetCard m ×ˢ (hits T z)) ×ˢ Icc 1 16
  let out : (Finset ℕ × ℕ) × ℕ → ℕ :=
    fun x => D * (∏ p ∈ x.1.1, p) * x.1.2 * x.2
  have sub : hits A z ⊆ good.image out := by
    intro d hd
    obtain ⟨hdA,hdz⟩ := mem_hits.mp hd
    obtain ⟨h,hh,r,hr,a,ha,he⟩ := ht d hdA
    obtain ⟨hh',hc⟩ := mem_powersetCard.mp hh
    have aux : ∀ p : ℕ, p ∣ d → (p:ℤ) ∣ z :=
      fun p hp => (Int.natCast_dvd_natCast.mpr hp).trans hdz
    refine mem_image.mpr ⟨((h,r),a),mem_product.mpr ⟨mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨?_,hc⟩,mem_hits.mpr ⟨hr,aux _ ?_⟩⟩,ha⟩,he.symm⟩
    · intro p hp
      apply mem_hits.mpr
      refine ⟨hh' hp,aux _ ?_⟩
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_prod_of_mem (fun t => t) hp) _) _) _
    · rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hn := (card_le_card sub).trans card_image_le
  unfold good at hn
  rw [card_product,card_product,card_powersetCard,Nat.card_Icc] at hn
  rw [w_hits,w_hits]
  exact_mod_cast hn

end Chowla.Divisors
end
end

-- Chowla.Divisors.Blocks
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real

/-- A wide geometric prime block. Chebyshev's bounds suffice throughout. -/
def block (x : ℝ) : Finset ℕ := Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊x/16⌋₊

lemma mem_block {x : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ block x ↔ p.Prime ∧ x/16 < p ∧ (p:ℝ) ≤ x := by
  simp only [block, mem_sdiff, Nat.mem_primesLE, Nat.le_floor_iff hx,
    Nat.le_floor_iff (show 0 ≤ x/16 by positivity),lt_iff_not_ge]
  tauto

private lemma log_sqrt_le {x : ℝ} (hx : 100000000 ≤ x) : log x ≤ √x / 25 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 10000 ≤ √x := by
    nlinarith only [sq_sqrt hx0.le,sqrt_nonneg x,hx]
  have hsq := sq_sqrt (sqrt_nonneg x)
  have hx2 : 100 ≤ √(√x) := by nlinarith only [hsq,hx1,sqrt_nonneg (√x)]
  have hlog := log_le_sub_one_of_pos (sqrt_pos_of_pos (sqrt_pos_of_pos hx0))
  rw [log_sqrt (sqrt_nonneg x),log_sqrt hx0.le] at hlog
  nlinarith only [hlog,hsq,mul_le_mul_of_nonneg_right hx2 (sqrt_nonneg (√x))]

private lemma theta_gap {x : ℝ} (hx : 100000000 ≤ x) :
    x/8 ≤ Chebyshev.theta x - Chebyshev.theta (x/16) := by
  have hx0 : 0 < x := by linarith
  have h1 := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by positivity)
  rw [log_inv] at h1
  have h2 := log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
  have h3 := log_le_log (show 0 < x+2 by positivity)
    (show x+2 ≤ x^2 by nlinarith)
  rw [log_pow] at h3
  norm_num at h3
  have h4 := log_sqrt_le hx
  have hs := sq_sqrt hx0.le
  have h5 : √x ≤ x := by nlinarith only [hs,hx]
  have h6 := mul_le_mul_of_nonneg_left h4 (sqrt_nonneg x)
  have h7 := mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2 by linarith)
    (show 0 ≤ x-1 by linarith)
  have h8 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ x/16 by positivity)
  linarith only [h3,h4,h5,h6,h7,h8,hs,hx,Chebyshev.theta_ge' (x:=x) (by linarith),
    Chebyshev.theta_le_log4_mul_x (x:=x/16) (by positivity)]

theorem card_block_lower {x : ℝ} (hx : 100000000 ≤ x) :
    x / (8 * log x) ≤ ((block x).card:ℝ) := by
  have hx0 : 0 < x := by linarith
  have hlog := log_pos (show 1 < x by linarith)
  have hsub : Nat.primesLE ⌊x/16⌋₊ ⊆ Nat.primesLE ⌊x⌋₊ := by
    intro p hp
    obtain ⟨hp,hp'⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hp.trans (Nat.floor_mono (by linarith)),hp'⟩
  have he : ∑ p ∈ block x, log p = Chebyshev.theta x - Chebyshev.theta (x/16) := by
    rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE]
    exact eq_sub_of_add_eq (sum_sdiff hsub)
  have hupper : ∑ p ∈ block x, log p ≤ ((block x).card:ℝ)*log x := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp',-,hpx⟩ := (mem_block hx0.le).mp hp
    exact log_le_log (Nat.cast_pos.mpr hp'.pos) hpx
  rw [div_le_iff₀ (by positivity)]
  linarith only [hupper,he,theta_gap hx]

theorem mass_block_lower {x : ℝ} (hx : 100000000 ≤ x) :
    (8 * log x)⁻¹ ≤ mass (block x) := by
  have hx0 : 0 < x := by linarith
  calc
    _ = (x / (8 * log x)) * x⁻¹ := by
      rw [div_eq_mul_inv,mul_comm x,mul_assoc,mul_inv_cancel₀ hx0.ne',mul_one]
    _ ≤ ((block x).card:ℝ) * x⁻¹ :=
      mul_le_mul_of_nonneg_right (card_block_lower hx) (by positivity)
    _ ≤ _ := by
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro p hp
      obtain ⟨hp',-,hpx⟩ := (mem_block hx0.le).mp hp
      exact inv_anti₀ (Nat.cast_pos.mpr hp'.pos) hpx

end Chowla.Divisors
end
end

-- Chowla.Divisors.Concentration
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

variable {S T A : Finset ℕ} {D d m : ℕ}

lemma I_affine_mean (u : Cut) (b : ℕ) {S : Finset ℕ} {d : ℕ}
    (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, ¬ p ∣ d) (a : ℤ) :
    I u b (fun _ n => w S ((d:ℤ)*n+a)) = b * mass S := by
  rw [I_affine_eq u b S hp hd (fun x => x) S.card (fun z => by
    rw [abs_of_nonneg (w_nonneg _ _)]; exact w_le_card _ _) a]
  exact I_w u b S fun p h => (hp _ h).pos

lemma bdd_sq_w (S : Finset ℕ) (z : ℕ → ℤ) :
    Bdd (fun _ n => (w S (z n)-mass S)^2) := by
  simp only [sq]
  exact ((bdd_w S z).sub (bdd_const _)).mul ((bdd_w S z).sub (bdd_const _))

lemma I_affine_variance (u : Cut) (b : ℕ) {S : Finset ℕ} {d : ℕ}
    (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, ¬ p ∣ d) (a : ℤ) :
    I u b (fun _ n => (w S ((d:ℤ)*n+a)-mass S)^2) ≤ b * mass S := by
  have hv (z : ℤ) : |(w S z-mass S)^2| ≤ ((S.card:ℝ)+mass S)^2 := by
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (w_nonneg _ _),abs_of_nonneg (mass_nonneg _)]
    exact add_le_add (w_le_card _ _) le_rfl
  rw [I_affine_eq u b S hp hd (fun x => (x-mass S)^2) _ hv a]
  simp only [w_nat,mass]
  exact Swap.I_prime_variance_le u b S hp

lemma forced_count {a : ℤ} (ha : ∀ p ∈ hits S d, (p:ℤ) ∣ a) (n : ℕ) :
    w S ((d:ℤ)*n+a) = ((hits S d).card:ℝ) + w (S \ hits S d) ((d:ℤ)*n+a) := by
  unfold w
  rw [← sum_sdiff (hits_sub S d), add_comm]
  congr 1
  calc
    _ = ∑ _p ∈ hits S d, (1:ℝ) := by
      apply sum_congr rfl
      intro p hp
      exact ite_eq_left (dvd_add (dvd_mul_of_dvd_left (mem_hits.mp hp).2 _) (ha p hp))
    _ = _ := by simp

lemma mass_sdiff_le (S : Finset ℕ) (d : ℕ) : mass (S \ hits S d) ≤ mass S :=
  sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)

lemma Separated.mass_sdiff_ge (hs : Separated D m S T) (ht : Tagged D m S T d)
    (hm : 0 < m) : mass S - 1 ≤ mass (S \ hits S d) := by
  have he : mass (hits S d) ≤ 1 := by
    calc
      _ ≤ ∑ _p ∈ hits S d, (m:ℝ)⁻¹ := by
        apply sum_le_sum
        intro p hp
        exact inv_anti₀ (by positivity : (0:ℝ) < m)
          (by exact_mod_cast (hs.small p (hits_sub _ _ hp)).2.2.2)
      _ = 1 := by
        rw [sum_const, nsmul_eq_mul, (hs.hits_card ht).1]
        exact mul_inv_cancel₀ (by positivity)
  have he' : mass (S \ hits S d) + mass (hits S d) = mass S :=
    sum_sdiff (hits_sub _ _)
  linarith

lemma off_hits {p : ℕ} (h : p ∈ S \ hits S d) : ¬ p ∣ d :=
  fun hd => (mem_sdiff.mp h).2 (mem_hits_nat.mpr ⟨(mem_sdiff.mp h).1,hd⟩)

lemma Separated.I_intervalBad (u : Cut) (b : ℕ)
    (hs : Separated D m S T) (ht : Tagged D m S T d) (hm : 0 < m)
    {j l : ℕ} {t : ℝ} (ht0 : 0 < t)
    (hj : (j:ℝ)+1+t ≤ mass S) (hl : mass S+t ≤ l)
    {a : ℤ} (ha : ∀ p ∈ hits S d, (p:ℤ) ∣ a) :
    I u b (fun _ n => if ((m+j:ℕ):ℝ) ≤ w S ((d:ℤ)*n+a) ∧
      w S ((d:ℤ)*n+a) ≤ ((m+l:ℕ):ℝ) then (0:ℝ) else 1) ≤
      (b:ℝ) * mass S / t^2 := by
  let P (n : ℕ) := ((m+j:ℕ):ℝ) ≤ w S ((d:ℤ)*n+a) ∧ w S ((d:ℤ)*n+a) ≤ ((m+l:ℕ):ℝ)
  have hP : Bdd fun _ n => if P n then (0:ℝ) else 1 := by
    refine ⟨1, fun _ _ => ?_⟩
    dsimp only
    split <;> simp
  have h₁ := hs.mass_sdiff_ge ht hm
  have h₂ := mass_sdiff_le S d
  rw [le_div_iff₀ (by positivity), ← I_mul_const u b hP]
  refine (I_mono u b (hP.mul (bdd_const _)) (bdd_sq_w (S \ hits S d)
    (fun n => (d:ℤ)*n+a)) ?_).trans ((I_affine_variance u b
    (fun p hp => (hs.small p (mem_sdiff.mp hp).1).1) (fun p hp => off_hits hp) a).trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  intro X n
  split
  · rw [zero_mul]; exact sq_nonneg _
  · rename_i hf
    rw [one_mul, ← sq_abs (w _ _ - _)]
    apply pow_le_pow_left₀ ht0.le
    unfold P at hf
    rw [forced_count ha n,(hs.hits_card ht).1,Nat.cast_add,Nat.cast_add] at hf
    by_cases hlo : (j:ℝ) ≤ w (S \ hits S d) ((d:ℤ)*n+a)
    · have hu : (l:ℝ) < w (S \ hits S d) ((d:ℤ)*n+a) := by
        by_contra! hh
        exact hf ⟨by linarith,by linarith⟩
      exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)

end Chowla.Divisors
end
end

-- Chowla.Divisors.Scales
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real Filter

def slope : ℝ := 1 / 100000
def rate : ℝ := slope / 10

lemma rate_pos : 0 < rate := by norm_num [rate,slope]

def order (x : ℝ) := ⌊exp (x/10)⌋₊
def lower (x γ : ℝ) := ⌊(slope - 2*γ)*x⌋₊
def upper (x γ : ℝ) := ⌈(slope + 2*γ)*x⌉₊
def bot (x γ : ℝ) := exp ((rate-γ)*x^2)
def top (x γ : ℝ) := exp ((rate+γ)*x^2)

structure Ready (D : ℕ) (γ δ x : ℝ) : Prop where
  Dpos : 0 < D
  gpos : 0 < γ
  gsmall : γ < rate
  dpos : 0 < δ
  xbig : 200000 ≤ x
  dx : (16:ℝ)*D ≤ x
  gx : 100 ≤ γ*x
  lg : log x + 1 ≤ γ*x
  freq : 1 ≤ δ * γ^2 * x
  dec : 3 ≤ δ * x
  rare : -log δ ≤ x

variable {D Q : ℕ} {γ δ x : ℝ}

lemma Ready.xpos (H : Ready D γ δ x) : 0 < x := by linarith only [H.xbig]

theorem eventually_ready (hD : 0 < D) (hg : 0 < γ) (hgr : γ < rate) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, Ready D γ δ x := by
  filter_upwards [eventually_ge_atTop (200000:ℝ),eventually_ge_atTop (16*(D:ℝ)),
    (tendsto_id.const_mul_atTop hg).eventually_ge_atTop 100,
    (tendsto_sqrt_atTop.const_mul_atTop hg).eventually_ge_atTop 2,
    (tendsto_id.const_mul_atTop (show 0 < δ*γ^2 by positivity)).eventually_ge_atTop 1,
    (tendsto_id.const_mul_atTop hδ).eventually_ge_atTop 3,
    eventually_ge_atTop (-log δ)] with x hx hd h1 h2 h3 h4 h5
  refine ⟨hD,hg,hgr,hδ,hx,hd,h1,?_,h3,h4,h5⟩
  have hx0 : 0 < x := by linarith only [hx]
  have hlog := log_le_sub_one_of_pos (sqrt_pos_of_pos hx0)
  rw [log_sqrt hx0.le] at hlog
  have hv := mul_le_mul_of_nonneg_right h2 (sqrt_nonneg x)
  rw [mul_assoc γ,← sq,sq_sqrt hx0.le] at hv
  linarith only [hv,hlog]

lemma Ready.m_lower (H : Ready D γ δ x) : exp (x/10) / 2 ≤ (order x:ℝ) := by
  have h : exp (x/10) < (order x:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [h,H.xbig,add_one_le_exp (x/10)]

lemma order_bound (x : ℝ) : (order x:ℝ) ≤ exp (x/10) :=
  Nat.floor_le (exp_pos _).le

lemma Ready.mpos (H : Ready D γ δ x) : 0 < order x :=
  Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) H.m_lower)

lemma Ready.log_m (H : Ready D γ δ x) :
    x/10-1 ≤ log (order x) ∧ log (order x) ≤ x/10 := by
  have hl := log_le_log (by positivity) H.m_lower
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at hl
  refine ⟨by linarith only [hl,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)],?_⟩
  exact (log_le_iff_le_exp (Nat.cast_pos.mpr H.mpos)).mpr (order_bound x)

lemma Ready.x_le_m (H : Ready D γ δ x) : x ≤ (order x:ℝ) := by
  rw [← log_le_log_iff H.xpos (Nat.cast_pos.mpr H.mpos)]
  have h := mul_le_mul_of_nonneg_right H.gsmall.le H.xpos.le
  unfold rate slope at h
  linarith only [h,H.log_m.1,H.lg,H.xpos]

lemma Ready.m_big (H : Ready D γ δ x) : 8 ≤ order x ∧ D ≤ order x := by
  constructor
  · exact_mod_cast (show (8:ℝ) ≤ order x by linarith only [H.x_le_m,H.xbig])
  · exact_mod_cast (show (D:ℝ) ≤ order x by linarith only [H.x_le_m,H.dx,H.xpos])

lemma Ready.supply (H : Ready D γ δ x) :
    2 ≤ slope*x ∧ slope*x+1 ≤ x ∧ 120*(slope*x) ≤ log (order x) - 1 := by
  unfold slope
  constructor
  · linarith only [H.xbig]
  constructor
  · linarith only [H.xbig]
  · linarith only [H.xbig,H.log_m.1]

lemma Ready.left (H : Ready D γ δ x) :
    (slope-3*γ)*x ≤ (lower x γ:ℝ) ∧ (lower x γ:ℝ)+1+γ*x ≤ slope*x := by
  have h0 : 0 ≤ slope-2*γ := by have := H.gsmall; unfold rate at this; linarith [H.gpos]
  unfold lower
  constructor
  · linarith only [H.gx,Nat.lt_floor_add_one ((slope-2*γ)*x)]
  · linarith only [H.gx,Nat.floor_le (mul_nonneg h0 H.xpos.le)]

lemma Ready.right (H : Ready D γ δ x) :
    slope*x+1+γ*x ≤ (upper x γ:ℝ) ∧ (upper x γ:ℝ) ≤ (slope+3*γ)*x ∧ upper x γ ≤ order x := by
  have h0 : 0 ≤ slope+2*γ := by unfold slope; have := H.gpos; positivity
  unfold upper
  constructor
  · linarith only [H.gx,Nat.le_ceil ((slope+2*γ)*x)]
  constructor
  · linarith only [H.gx,Nat.ceil_lt_add_one (mul_nonneg h0 H.xpos.le)]
  · apply Nat.ceil_le.mpr
    exact (mul_le_of_le_one_left H.xpos.le
      (by have := H.gsmall; unfold rate slope at *; linarith only [this])).trans H.x_le_m

end Chowla.Divisors
end
end

-- Chowla.Divisors.Supply
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real

lemma submass_exists {A : Finset ℕ} {y : ℝ} (hy : 0 < y) (hA : y ≤ mass A) :
    ∃ S ⊆ A, y ≤ mass S ∧ mass S ≤ y+1 := by
  let B := A.powerset.filter (fun S => y ≤ mass S)
  have hmem {S : Finset ℕ} : S ∈ B ↔ S ⊆ A ∧ y ≤ mass S := by simp [B]
  obtain ⟨S,hS,hmin⟩ := exists_min_image B Finset.card ⟨A,hmem.mpr ⟨Subset.rfl,hA⟩⟩
  obtain ⟨hS',hS''⟩ := hmem.mp hS
  have hn : S.Nonempty := by
    by_contra! h
    simp [h,mass] at hS''
    linarith
  obtain ⟨p,hp⟩ := hn
  have he : mass (S.erase p) < y := by
    by_contra! h
    exact (card_erase_lt_of_mem hp).not_ge (hmin _ (hmem.mpr ⟨(erase_subset _ _).trans hS',h⟩))
  have hs : mass S = mass (S.erase p) + (p:ℝ)⁻¹ := (sum_erase_add _ _ hp).symm
  have hp1 : (p:ℝ)⁻¹ ≤ 1 := by
    rcases Nat.eq_zero_or_pos p with h|h
    · simp [h]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)
  exact ⟨S,hS',hS'',by linarith⟩

lemma harmonic_real (n : ℕ) : (harmonic n:ℝ) = mass (Ioc 0 n) := by
  have he : Ioc 0 n = Icc 1 n := by ext p; simp only [mem_Ioc,mem_Icc]; omega
  simp only [mass,he,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]

lemma mass_le_harmonic {A : Finset ℕ} {Q : ℕ} (ha : ∀ p ∈ A, 0 < p ∧ p ≤ Q) :
    mass A ≤ 1 + log Q := by
  apply le_trans _ (harmonic_le_one_add_log Q)
  rw [harmonic_real]
  exact sum_le_sum_of_subset_of_nonneg (fun p hp => mem_Ioc.mpr (ha p hp)) (fun _ _ _ => by positivity)

private lemma part_harmonic {m : ℕ} (hm : 0 < m) :
    log m - 1 ≤ mass (Ioc m (m*m)) := by
  have hm2 : m ≤ m*m := Nat.le_mul_self m
  have hs : Ioc 0 m ⊆ Ioc 0 (m*m) := fun p hp =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1, (mem_Ioc.mp hp).2.trans hm2⟩
  have he : Ioc 0 (m*m) \ Ioc 0 m = Ioc m (m*m) := by
    ext n
    simp only [mem_Ioc,mem_sdiff]
    omega
  have hd : mass (Ioc m (m*m)) + mass (Ioc 0 m) = mass (Ioc 0 (m*m)) := by
    rw [← he]
    exact sum_sdiff hs
  have h1 := harmonic_le_one_add_log m
  have h2 := log_add_one_le_harmonic (m*m)
  rw [harmonic_real] at h1 h2
  have h3 : log (↑(m*m:ℕ):ℝ) ≤ log (↑(m*m+1:ℕ):ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast Nat.le_succ _)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at h3
  linarith

private lemma geometric_disjoint {i j : ℕ} (h : i < j) :
    Disjoint (block (16^i)) (block (16^j)) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have hu := ((mem_block (by positivity)).mp hp).2.2
  have hl := ((mem_block (by positivity)).mp hq).2.1
  have he := pow_le_pow_right₀ (show 1 ≤ (16:ℝ) by norm_num) (show i+1 ≤ j from h)
  rw [pow_succ] at he
  linarith

private lemma geometric_mass {m : ℕ} (hm : 8 ≤ m) :
    log m - 1 ≤ 120 * mass ((Ioc m (m*m)).biUnion (fun i => block (16^i))) := by
  have hdis : (↑(Ioc m (m*m)) : Set ℕ).PairwiseDisjoint (fun i => block (16^i)) := by
    intro i _ j _ h
    exact (lt_or_gt_of_ne h).elim geometric_disjoint (fun h => (geometric_disjoint h).symm)
  apply (part_harmonic (by omega : 0 < m)).trans
  unfold mass
  rw [sum_biUnion hdis, mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' := (mem_Ioc.mp hi).1
  have hix : (100000000:ℝ) ≤ 16^i := le_trans
    (by norm_num : (100000000:ℝ) ≤ 16^8)
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have hip : 0 < (i:ℝ) := Nat.cast_pos.mpr (by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left (mass_block_lower hix) (show (0:ℝ) ≤ 120 by norm_num))
  rw [log_pow,← div_eq_mul_inv,le_div_iff₀ (by have := log_pos (show (1:ℝ) < 16 by norm_num); positivity)]
  calc
    _ = 8*log 16 := by field_simp
    _ ≤ _ := by linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num)]

/-- A prescribed reciprocal mass, confined to the small-prime sector. -/
theorem small_supply {m : ℕ} (hm : 8 ≤ m) {y : ℝ} (hy : 0 < y) (hlog : 120*y ≤ log m-1) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 16^m < p ∧ p ≤ 16^(m*m)) ∧
      y ≤ mass S ∧ mass S ≤ y+1 := by
  obtain ⟨S,hS,hs⟩ := submass_exists hy
    (show y ≤ mass ((Ioc m (m*m)).biUnion (fun i => block (16^i))) by linarith [geometric_mass hm])
  refine ⟨S,?_,hs⟩
  intro p hp
  obtain ⟨i,hi,hp'⟩ := mem_biUnion.mp (hS hp)
  obtain ⟨hp₀,hp₁,hp₂⟩ := (mem_block (by positivity)).mp hp'
  obtain ⟨hi₀,hi₁⟩ := mem_Ioc.mp hi
  have he := pow_le_pow_right₀ (show 1 ≤ (16:ℝ) by norm_num) (show m+1 ≤ i from hi₀)
  rw [pow_succ] at he
  refine ⟨hp₀,?_,?_⟩
  · exact_mod_cast (show (16:ℝ)^m < p by linarith)
  · exact_mod_cast (hp₂.trans (pow_le_pow_right₀ (by norm_num) hi₁))

end Chowla.Divisors
end
end

-- Chowla.Divisors.Rows
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

variable {S T A : Finset ℕ} {D d m Q j l E : ℕ} {t U V Z : ℝ}

lemma bdd_fail (P : ℕ → Prop) [DecidablePred P] :
    Bdd fun _ n => if P n then (0:ℝ) else 1 := by
  refine ⟨1,fun _ _ => ?_⟩
  dsimp only
  split <;> simp

lemma card_le_mass (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) :
    (A.card:ℝ) ≤ 2 * Q * mass A := by
  unfold mass
  rw [mul_sum]
  calc
    _ = ∑ _d ∈ A, (1:ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      rw [← div_eq_mul_inv, le_div_iff₀
        (Nat.cast_pos.mpr (hQ.trans_le (hA d hd).1)), one_mul]
      exact_mod_cast (hA d hd).2.le

lemma shift_cap {a : ℕ → ℤ} (hE : ∀ d ∈ A, E ∣ d)
    (ha : ∀ d ∈ A, (↑(d/E : ℕ):ℤ) ∣ a d) (z : ℤ) :
    (∑ d ∈ A, if (d:ℤ) ∣ z - a d then (1:ℝ) else 0) ≤ wPlus A E z := by
  apply sum_le_sum
  intro d hd
  split
  · rename_i hz
    have hv : (↑(d/E : ℕ):ℤ) ∣ d := Int.natCast_dvd_natCast.mpr
      (Nat.div_dvd_of_dvd (hE d hd))
    have hw := dvd_add (hv.trans hz) (ha d hd)
    rw [sub_add_cancel] at hw
    rw [ite_eq_left hw]
  · split <;> simp

lemma Separated.shift_hits (hs : Separated D m S T) (ht : Tagged D m S T d)
    {a : ℤ} (ha : (↑(d/D : ℕ):ℤ) ∣ a) : ∀ p ∈ hits S d, (p:ℤ) ∣ a := by
  intro p hp
  obtain ⟨hps,hpd⟩ := mem_hits_nat.mp hp
  obtain ⟨hp',-,hpd',-⟩ := hs.small p hps
  have hn := Nat.not_dvd_of_pos_of_lt hs.pos hpd'
  have hpdD : p ∣ D * (d/D) := (Nat.mul_div_cancel' ht.full).symm ▸ hpd
  exact (Int.natCast_dvd_natCast.mpr ((hp'.dvd_mul.mp hpdD).resolve_left hn)).trans ha

/-- Uniform finite conditions on the tagged family. -/
structure Bounds (A S T : Finset ℕ) (Q D m j l : ℕ) (t Z U V : ℝ) : Prop where
  qpos : 0 < Q
  span : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q
  tagged : ∀ d ∈ A, Tagged D m S T d
  sep : Separated D m S T
  mpos : 0 < m
  tpos : 0 < t
  zpos : 0 < Z
  ulo : 0 ≤ U
  jlo : (j:ℝ)+1+t ≤ mass S
  lhi : mass S+t ≤ l
  vhi : ((m+l:ℕ):ℝ)^l * Z * 16 ≤ V

lemma Bounds.sum_low (u : Cut) (b : ℕ) (h : Bounds A S T Q D m j l t Z U V)
    {a : ℕ → ℤ} (hE : ∀ d ∈ A, E ∣ d)
    (he : ∀ d ∈ A, (↑(d/E : ℕ):ℤ) ∣ a d)
    (ha : ∀ d ∈ A, (↑(d/D : ℕ):ℤ) ∣ a d) :
    (∑ d ∈ A, I u b (fun _ n => if U ≤ wPlus A E ((d:ℤ)*n+a d) then (0:ℝ) else 1))
      ≤ 2 * b * Q * (mass A * (mass S / t^2) + U * elementary S m * (mass S / m)^j) := by
  let P (z : ℤ) := ((m+j:ℕ):ℝ) ≤ w S z ∧ wPlus A E z < U
  let F : ℕ → Obs := fun d _ n => if P ((d:ℤ)*n+a d) then 1 else 0
  have hl : (∑ d ∈ A, I u b (F d)) ≤ U * ((2*Q*b:ℕ) : ℝ) * elementary S (m+j) :=
    sum_rare u b A S (fun d hd => ⟨h.qpos.trans_le (h.span d hd).1,(h.span d hd).2⟩)
      (fun p hp => (h.sep.small p hp).1) (m+j) a P h.ulo (fun _ hp => hp.1)
      (fun z hp => (shift_cap hE he z).trans hp.2.le)
  calc
    _ ≤ ∑ d ∈ A, (b * mass S / t^2 + I u b (F d)) := by
      apply sum_le_sum
      intro d hd
      have hsub := h.sep.I_intervalBad u b (h.tagged d hd) h.mpos h.tpos h.jlo h.lhi
        (h.sep.shift_hits (h.tagged d hd) (ha d hd))
      apply le_trans _ (add_le_add hsub (le_refl (I u b (F d))))
      rw [← I_add u b (bdd_fail _) (show Bdd (F d) from bdd_flag _)]
      apply I_mono u b (bdd_fail _) ((bdd_fail _).add (show Bdd (F d) from bdd_flag _))
      intro X n
      dsimp only [F,P]
      split_ifs <;> grind
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      have hs0 := mass_nonneg S
      have hu := h.ulo
      have hcard := card_le_mass h.qpos h.span
      refine (add_le_add (mul_le_mul_of_nonneg_right hcard
        (show 0 ≤ (b:ℝ) * mass S / t^2 by positivity)) (hl.trans
        (mul_le_mul_of_nonneg_left (elementary_bound_add S h.mpos j) (by positivity)))).trans ?_
      push_cast
      exact le_of_eq (by ring)

lemma Separated.I_tag_mean (u : Cut) (b : ℕ) (hs : Separated D m S T)
    (ht : Tagged D m S T d) :
    I u b (fun _ n => w T ((d:ℤ)*n)) ≤ (b:ℝ)*(1+mass T) := by
  have h1 := hs.hits_card ht
  have hice := I_affine_mean u b (S := T \ hits T d) (d:=d)
    (fun p hp => (hs.large p (mem_sdiff.mp hp).1).1) (fun p hp => off_hits hp) 0
  simp only [add_zero] at hice
  have he (n : ℕ) : w T ((d:ℤ)*n) = 1 + w (T \ hits T d) ((d:ℤ)*n) := by
    simpa only [add_zero,h1.2,Nat.cast_one] using
      (forced_count (S := T) (d := d) (a:=0) (fun _ _ => dvd_zero _) n)
  simp only [he]
  rw [I_add u b (bdd_const _) (bdd_w _ _), I_const, hice, mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mass_sdiff_le _ _) (by positivity))

lemma Bounds.upper (h : Bounds A S T Q D m j l t Z U V) {z : ℤ}
    (hs : w S z ≤ ((m+l:ℕ):ℝ)) (ht : w T z ≤ Z) : w A z ≤ V := by
  rw [w_hits] at hs
  have hl : #(hits S z) ≤ m+l := by exact_mod_cast hs
  have hc : ((#(hits S z)).choose m:ℝ) ≤ ((m+l:ℕ):ℝ)^l := by
    have he := Nat.choose_symm (show m ≤ m+l by omega)
    rw [Nat.add_sub_cancel_left] at he
    exact_mod_cast (Nat.choose_le_choose m hl).trans (he ▸ Nat.choose_le_pow (m+l) l)
  exact (tagged_count_le A h.tagged z).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul hc ht (w_nonneg _ _) (by positivity)) (by norm_num)).trans h.vhi)

lemma Bounds.I_high (u : Cut) (b : ℕ) (h : Bounds A S T Q D m j l t Z U V) (hd : d ∈ A) :
    I u b (fun _ n => if w A ((d:ℤ)*n) ≤ V then (0:ℝ) else 1)
      ≤ b * mass S / t^2 + b * (1 + mass T) / Z := by
  have hb := h.sep.I_intervalBad u b (h.tagged d hd) h.mpos h.tpos h.jlo h.lhi (a:=0)
    (fun _ _ => dvd_zero _)
  simp only [add_zero] at hb
  have hZ := h.zpos
  have htag := mul_le_mul_of_nonneg_right (h.sep.I_tag_mean u b (h.tagged d hd))
    (inv_nonneg.mpr hZ.le)
  rw [div_eq_mul_inv (b * (1+mass T))]
  apply le_trans _ (add_le_add hb htag)
  rw [← I_mul_const u b (bdd_w _ _), ← I_add u b (bdd_fail _)
    ((bdd_w _ _).mul (bdd_const _))]
  apply I_mono u b (bdd_fail _) ((bdd_fail _).add ((bdd_w _ _).mul (bdd_const _)))
  intro X n
  have h0 := mul_nonneg (w_nonneg T ((d:ℤ)*n)) (inv_nonneg.mpr hZ.le)
  split
  · split <;> linarith
  · rename_i hv
    split
    · rename_i hm
      have ht : Z < w T ((d:ℤ)*n) := lt_of_not_ge (fun ht => hv (h.upper hm.2 ht))
      rw [zero_add, ← div_eq_mul_inv,le_div_iff₀ hZ,one_mul]
      exact ht.le
    · exact le_add_of_nonneg_right h0

lemma Bounds.sum_high (u : Cut) (b : ℕ) (h : Bounds A S T Q D m j l t Z U V) :
    (∑ d ∈ A, I u b (fun _ n => if w A ((d:ℤ)*n) ≤ V then (0:ℝ) else 1))
      ≤ 2 * b * Q * mass A * (mass S / t^2 + (1 + mass T) / Z) := by
  apply (sum_le_sum (s := A) fun d hd => h.I_high u b hd).trans
  rw [sum_const,nsmul_eq_mul]
  have hs := mass_nonneg S
  have ht := mass_nonneg T
  have hz := h.zpos
  exact (mul_le_mul_of_nonneg_right (card_le_mass h.qpos h.span) (by positivity)).trans
    (le_of_eq (by ring))

end Chowla.Divisors
end
end

-- Chowla.Divisors.Thresholds
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real Filter
variable {D Q : ℕ} {γ δ x : ℝ}

lemma Ready.upper_cap (H : Ready D γ δ x) :
    ((order x + upper x γ:ℕ):ℝ)^(upper x γ) * exp (2*x) * 16 ≤ top x γ := by
  have hm := H.mpos
  have he : ((order x + upper x γ:ℕ):ℝ) ≤ 2 * (order x:ℝ) := by exact_mod_cast
    (show order x + upper x γ ≤ 2 * order x by have := H.right.2.2; omega)
  have hg := log_le_log (by positivity) he
  rw [log_mul (by norm_num) (by positivity)] at hg
  have h₁ : log ((order x + upper x γ:ℕ):ℝ) ≤ 1 + x/10 := by
    linarith only [hg,H.log_m.2,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hl : (upper x γ:ℝ) ≤ x := H.right.2.1.trans
    (mul_le_of_le_one_left H.xpos.le (by have := H.gsmall; unfold rate slope at *; linarith only [this]))
  unfold top
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_exp]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ upper x γ by positivity)
  have h₃ := mul_le_mul_of_nonneg_right H.right.2.1 H.xpos.le
  have h₄ := mul_le_mul_of_nonneg_right H.gx H.xpos.le
  unfold rate
  linarith only [h₂,h₃,h₄,hl,H.xbig,log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num)]

lemma Ready.rare_cap (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q)) :
    bot x γ * (16 * D * log Q) * (x / (order x:ℝ))^(lower x γ) ≤ δ := by
  have hD := H.Dpos
  have hm := H.mpos
  have hxp := H.xpos
  have hQ1 : (1:ℝ) < Q := by exact_mod_cast hQ
  have hlog := log_pos hQ1
  have hn : γ*x - x/10 ≤ 0 := by
    have hg := mul_le_mul_of_nonneg_right H.gsmall.le hxp.le
    unfold rate slope at hg
    linarith only [hg,hxp]
  have hr₁ : log x - log (order x) ≤ γ*x - x/10 := by linarith only [H.log_m.1,H.lg]
  have hr₂ := mul_le_mul_of_nonneg_left hr₁ (show (0:ℝ) ≤ lower x γ by positivity)
  have hr₃ := mul_le_mul_of_nonpos_right H.left.1 hn
  have hr₄ := mul_le_mul_of_nonneg_right H.gx H.xpos.le
  have hr₅ := log_le_sub_one_of_pos (show 0 < (16:ℝ)*D by positivity)
  unfold bot
  rw [← log_le_log_iff (by positivity) H.dpos,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_div (by positivity) (by positivity),log_exp,← hx]
  unfold rate slope
  unfold slope at hr₃
  linarith only [hr₂,hr₃,hr₄,hr₅,H.dx,H.rare,H.xbig,sq_nonneg (γ*x)]

lemma Ready.freq_cap (H : Ready D γ δ x) {s : ℝ} (hs : s ≤ x) :
    s / (γ*x)^2 ≤ δ := by
  have := H.xpos
  have := H.gpos
  rw [div_le_iff₀ (by positivity)]
  linarith only [hs,mul_le_mul_of_nonneg_right H.freq H.xpos.le]

lemma Ready.extra_cap (H : Ready D γ δ x) {s : ℝ} (hs : s ≤ 1 + exp x) :
    (1 + s) / exp (2*x) ≤ δ := by
  have he := add_one_le_exp x
  have hx := H.xpos
  have hd := H.dpos
  rw [div_le_iff₀ (exp_pos _), two_mul,exp_add,← mul_assoc]
  have h₁ : 3 ≤ δ*exp x := H.dec.trans
    (mul_le_mul_of_nonneg_left (by linarith only [he]) hd.le)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (exp_pos x).le
  linarith only [hs,he,hx,h₂]

lemma Ready.allowance (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q)) :
    log (16 * D * log Q * (order x:ℝ)^(order x)) ≤ (log Q)^(1/5:ℝ) * x := by
  have hm := H.mpos
  have hD := H.Dpos
  have hQ1 : (1:ℝ) < Q := by exact_mod_cast hQ
  have hlog := log_pos hQ1
  have hd := log_le_sub_one_of_pos (show 0 < (16:ℝ)*D by positivity)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,rpow_def_of_pos hlog,← hx]
  have h₂ := mul_le_mul_of_nonneg_left H.log_m.2
    (show 0 ≤ (order x:ℝ) by positivity)
  have h₃ : (order x:ℝ) ≤ exp (x*(1/5)) :=
    (order_bound x).trans (exp_le_exp.mpr (by linarith only [H.xpos]))
  have h₄ := add_one_le_exp (x*(1/5))
  have h₅ : (3:ℝ) ≤ exp (x*(1/5)) := by linarith only [H.xbig,h₄]
  linarith only [h₂,hd,H.dx,H.xpos,mul_le_mul_of_nonneg_right h₃ H.xpos.le,
    mul_le_mul_of_nonneg_right h₅ H.xpos.le]

end Chowla.Divisors
end
end

-- Chowla.Divisors.Tags
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real

def pad (Q k : ℕ) := (Q-1)/k + 1

lemma pad_bounds {Q k : ℕ} (hk : Q < 16*k) (hu : k ≤ Q) :
    pad Q k ∈ Icc 1 16 ∧ Q ≤ k*pad Q k ∧ k*pad Q k < 2*Q := by
  have hk0 : 0 < k := by omega
  have h1 := (Nat.div_lt_iff_lt_mul hk0).mpr (show Q-1 < 16*k by omega)
  have h2 := (Nat.div_lt_iff_lt_mul hk0).mp (Nat.lt_succ_self ((Q-1)/k))
  have h3 := Nat.div_mul_le_self (Q-1) k
  unfold pad
  rw [mem_Icc,mul_comm k, Nat.succ_mul]
  rw [Nat.succ_mul] at h2
  exact ⟨⟨Nat.succ_pos _,h1⟩, by omega, by omega⟩

def core (D : ℕ) (h : Finset ℕ) := D * (∏ p ∈ h, p)
def tags (Q D : ℕ) (h : Finset ℕ) := block ((Q:ℝ) / core D h)
def code (Q D : ℕ) (z : (_h : Finset ℕ) × ℕ) :=
  let k := core D z.1 * z.2
  k * pad Q k
def family (Q D m : ℕ) (S : Finset ℕ) :=
  ((S.powersetCard m).sigma (fun h => tags Q D h)).image (code Q D)
def sector (Q C : ℕ) := (Ioc C Q).filter Nat.Prime

/-- The tag-prime construction only needs the simple numerical room condition
for a final prime larger than the whole small sector. -/
structure Room (Q D m C : ℕ) (S : Finset ℕ) : Prop where
  pos : 0 < D
  cD : D ≤ C
  cBig : 100000000 ≤ C
  enough : 16 * (C:ℝ) * (D * (C:ℝ)^m) ≤ Q
  small : ∀ p ∈ S, p.Prime ∧ 16 < p ∧ D < p ∧ m ≤ p ∧ p ≤ C

variable {Q D m C : ℕ} {S h : Finset ℕ} {r : ℕ}

lemma Room.sep (H : Room Q D m C S) : Separated D m S (sector Q C) where
  pos := H.pos
  small p hp := by
    obtain ⟨hp₁,hp₂,hp₃,hp₄,_⟩ := H.small p hp
    exact ⟨hp₁,hp₂,hp₃,hp₄⟩
  large r hr := by
    obtain ⟨hr,hp⟩ := mem_filter.mp hr
    have hc := (mem_Ioc.mp hr).1
    exact ⟨hp,by have := H.cBig; omega,H.cD.trans_lt hc,
      fun p hp => (H.small p hp).2.2.2.2.trans_lt hc⟩

lemma Room.core_bounds (H : Room Q D m C S) (hh : h ∈ S.powersetCard m) :
    0 < core D h ∧ 16 * (C:ℝ) ≤ (Q:ℝ) / core D h ∧ (Q:ℝ) / core D h ≤ Q := by
  obtain ⟨hh',hm⟩ := mem_powersetCard.mp hh
  have hcore : 0 < core D h :=
    Nat.mul_pos H.pos (prod_pos (fun p hp => (H.small p (hh' hp)).1.pos))
  have hu : core D h ≤ D * C^m := by
    unfold core
    apply Nat.mul_le_mul_left
    rw [← hm,← prod_const]
    exact prod_le_prod (fun p hp => (H.small p (hh' hp)).2.2.2.2)
  refine ⟨hcore,?_,div_le_self (by positivity) (by exact_mod_cast hcore)⟩
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hu :
    (core D h:ℝ) ≤ D * (C:ℝ)^m) (by positivity)).trans H.enough

lemma Room.data (H : Room Q D m C S) (hh : h ∈ S.powersetCard m)
    (hr : r ∈ tags Q D h) :
    r ∈ sector Q C ∧ pad Q (core D h*r) ∈ Icc 1 16 ∧
    Q ≤ code Q D ⟨h,r⟩ ∧ code Q D ⟨h,r⟩ < 2*Q := by
  obtain ⟨hpos,hlo,hhi⟩ := H.core_bounds hh
  obtain ⟨hr₀,hr₁,hr₂⟩ := (mem_block (by positivity)).mp hr
  have hrC : C < r := by exact_mod_cast (show (C:ℝ) < r by linarith)
  have hrQ : r ≤ Q := by exact_mod_cast hr₂.trans hhi
  rw [div_lt_iff₀ (by norm_num),div_lt_iff₀ (by positivity)] at hr₁
  rw [le_div_iff₀ (by positivity)] at hr₂
  refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hrC,hrQ⟩,hr₀⟩,pad_bounds ?_ ?_⟩
  · exact_mod_cast (show (Q:ℝ) < 16*(core D h*r) by linarith)
  · exact_mod_cast (show (core D h:ℝ)*r ≤ Q by linarith)

lemma Room.inj (H : Room Q D m C S) :
    Set.InjOn (code Q D) (↑((S.powersetCard m).sigma (fun h => tags Q D h))) := by
  have he (h : Finset ℕ) (r : ℕ) (hh : h ∈ S.powersetCard m) (hr : r ∈ tags Q D h) :
      hits S (code Q D ⟨h,r⟩) = h ∧ hits (sector Q C) (code Q D ⟨h,r⟩) = {r} := by
    obtain ⟨hr',ha,_⟩ := H.data hh hr
    exact H.sep.hits_exact hh hr' ha rfl
  rintro ⟨h,r⟩ hx ⟨k,s⟩ hy heq
  obtain ⟨hh,hr⟩ := mem_sigma.mp hx
  obtain ⟨hk,hs⟩ := mem_sigma.mp hy
  obtain ⟨hh',hr'⟩ := he h r hh hr
  obtain ⟨hk',hs'⟩ := he k s hk hs
  rw [heq,hk'] at hh'
  rw [heq,hs'] at hr'
  simp only [singleton_inj] at hr'
  rw [hh',hr']

lemma Room.output (H : Room Q D m C S) {d : ℕ} (hd : d ∈ family Q D m S) :
    (Q ≤ d ∧ d < 2*Q) ∧ Tagged D m S (sector Q C) d := by
  obtain ⟨⟨h,r⟩,hmem,rfl⟩ := mem_image.mp hd
  obtain ⟨hh,hr⟩ := mem_sigma.mp hmem
  obtain ⟨hr',ha,hspan⟩ := H.data hh hr
  exact ⟨hspan,h,hh,r,hr',pad Q (core D h*r),ha,rfl⟩

lemma Room.qpos (H : Room Q D m C S) : 0 < Q := by
  have := H.pos
  have hc : 0 < C := H.pos.trans_le H.cD
  exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) H.enough)

lemma Room.tags_lower (H : Room Q D m C S) (hh : h ∈ S.powersetCard m) :
    (Q:ℝ) * weight h ≤ 8 * D * log Q * ((tags Q D h).card:ℝ) := by
  obtain ⟨hpos,hlo,hhi⟩ := H.core_bounds hh
  have hx : (100000000:ℝ) ≤ (Q:ℝ) / core D h := by
    have : (100000000:ℝ) ≤ C := by exact_mod_cast H.cBig
    linarith
  have hx0 : 0 < (Q:ℝ) / core D h := by linarith
  have hlog := log_pos (show 1 < (Q:ℝ) / core D h by linarith)
  have hu := (div_le_iff₀ (by positivity)).mp (card_block_lower hx)
  have hlog' := log_le_log hx0 hhi
  have hD := H.pos
  calc
    _ = (D:ℝ) * ((Q:ℝ) / core D h) := by
      unfold weight core
      rw [Nat.cast_mul,div_eq_mul_inv,mul_inv,← mul_assoc, mul_comm (D:ℝ) (Q:ℝ),
        mul_assoc,← mul_assoc (D:ℝ),mul_inv_cancel₀ (by positivity),one_mul]
    _ ≤ (D:ℝ) * (((tags Q D h).card:ℝ)*(8*log ((Q:ℝ) / core D h))) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ _ := by
      have h' := mul_le_mul_of_nonneg_left hlog'
        (show 0 ≤ (D:ℝ)*(tags Q D h).card by positivity)
      linarith only [h']

lemma Room.mass_lower (H : Room Q D m C S) :
    elementary S m ≤ 16 * D * log Q * mass (family Q D m S) := by
  have hQ : 0 < (Q:ℝ) := Nat.cast_pos.mpr H.qpos
  have e : (family Q D m S).card = ∑ h ∈ S.powersetCard m, (tags Q D h).card := by
    unfold family
    rw [card_image_of_injOn H.inj,card_sigma]
  have h1 : (Q:ℝ) * elementary S m ≤ 8 * D * log Q * ((family Q D m S).card:ℝ) := by
    rw [elementary,e,Nat.cast_sum,mul_sum,mul_sum]
    exact sum_le_sum fun h hh => H.tags_lower hh
  have h2 := card_le_mass H.qpos (fun d hd => (H.output hd).1)
  have h3 := log_nonneg (show 1 ≤ (Q:ℝ) by exact_mod_cast H.qpos)
  apply le_of_mul_le_mul_left _ hQ
  apply h1.trans
  exact (mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 8*D*log Q by positivity)).trans
    (le_of_eq (by ring))

end Chowla.Divisors
end
end

-- Chowla.Divisors.Choice
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

variable {S T A : Finset ℕ} {D Q m j l : ℕ} {t U V Z : ℝ} {J : Finset ℚ}

def losses (u : Cut) (b : ℕ) (A : Finset ℕ) (P : ℕ → ℤ → Prop)
    [∀ d, DecidablePred (P d)] : ℝ :=
  ∑ d ∈ A, I u b (fun _ n => if P d ((d:ℤ)*n) then (0:ℝ) else 1)

lemma losses_and (u : Cut) (b : ℕ) (A : Finset ℕ) (P R : ℕ → ℤ → Prop)
    [∀ d, DecidablePred (P d)] [∀ d, DecidablePred (R d)] :
    losses u b A (fun d z => P d z ∧ R d z) ≤ losses u b A P + losses u b A R := by
  unfold losses
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  rw [← I_add u b (bdd_fail _) (bdd_fail _)]
  apply I_mono u b (bdd_fail _) ((bdd_fail _).add (bdd_fail _))
  intro X n
  split_ifs <;> grind

lemma losses_all (u : Cut) (b : ℕ) (A : Finset ℕ) (J : Finset ℚ)
    (P : ℚ → ℕ → ℤ → Prop) [∀ s d, DecidablePred (P s d)] :
    losses u b A (fun d z => ∀ s ∈ J, P s d z) ≤ ∑ s ∈ J, losses u b A (P s) := by
  let E (d : ℕ) (s : ℚ) : Obs :=
    fun _ n => if P s d ((d:ℤ)*n) then (0:ℝ) else 1
  have hE (d : ℕ) (s : ℚ) : Bdd (E d s) := bdd_fail _
  unfold losses
  rw [sum_comm (s := J)]
  apply sum_le_sum
  intro d hd
  rw [← I_sum u b J (E d) (fun s _ => hE d s)]
  apply I_mono u b (bdd_fail _) (bdd_sum _ _ (fun s _ => hE d s))
  intro X n
  have hn (s : ℚ) (_ : s ∈ J) : 0 ≤ E d s X n := by unfold E; split <;> simp
  split
  · exact sum_nonneg hn
  · rename_i hf
    push Not at hf
    obtain ⟨s,hs,hp⟩ := hf
    exact (show 1 ≤ E d s X n by simp [E,hp]).trans (single_le_sum hn hs)

lemma offset_dvd {d : ℕ} (hd : D ∣ d) {s : ℚ} (hs : (↑⌊(D:ℚ)*s⌋:ℚ) = D*s) :
    (↑(d/D : ℕ):ℤ) ∣ ⌊(d:ℚ)*s⌋ := by
  refine ⟨⌊(D:ℚ)*s⌋,?_⟩
  have he : (d:ℚ)*s = (((↑(d/D : ℕ):ℤ)*⌊(D:ℚ)*s⌋:ℤ):ℚ) := by
    rw [Int.cast_mul,Int.cast_natCast,hs,← mul_assoc,← Nat.cast_mul,
      Nat.div_mul_cancel hd]
  rw [he,Int.floor_intCast]

lemma Bounds.center (u : Cut) (b : ℕ) (h : Bounds A S T Q D m j l t Z U V) :
    losses u b A (fun _ z => U ≤ w A z ∧ w A z ≤ V) ≤
      2 * b * Q * (mass A * (mass S / t^2) + U * elementary S m * (mass S / m)^j) +
      2 * b * Q * mass A * (mass S / t^2 + (1 + mass T) / Z) := by
  apply (losses_and u b A (fun _ z => U ≤ w A z) (fun _ z => w A z ≤ V)).trans
  refine add_le_add ?_ (h.sum_high u b)
  simpa only [losses,wPlus,w,add_zero,Nat.div_one] using!
    h.sum_low u b (a := fun _ => 0) (E := 1)
      (fun _ _ => one_dvd _) (fun _ _ => dvd_zero _) (fun _ _ => dvd_zero _)

lemma Bounds.sides (u : Cut) (b : ℕ) (h : Bounds A S T Q D m j l t Z U V)
    (hJ : ∀ s ∈ J, (↑⌊(D:ℚ)*s⌋:ℚ) = D*s) :
    losses u b A (fun d z => ∀ s ∈ J, U ≤ wPlus A D (z+⌊(d:ℚ)*s⌋)) ≤
      J.card * (2 * b * Q * (mass A * (mass S / t^2) + U * elementary S m * (mass S / m)^j)) := by
  apply (losses_all u b A J (fun s d z => U ≤ wPlus A D (z+⌊(d:ℚ)*s⌋))).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro s hs
  have hd (d : ℕ) (hd : d ∈ A) := (h.tagged d hd).full
  have ha (d : ℕ) (hd' : d ∈ A) := offset_dvd (hd d hd') (hJ s hs)
  exact h.sum_low u b (a := fun d => ⌊(d:ℚ)*s⌋) hd ha ha

/-- Each of the three error contributions is small at scale δ. -/
structure Tiny (A S T : Finset ℕ) (m j : ℕ) (t Z U δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  freq : mass S / t^2 ≤ δ
  extra : (1 + mass T) / Z ≤ δ
  rare : U * elementary S m * (mass S / m)^j ≤ mass A * δ

lemma Bounds.choices (u : Cut) (b : ℕ) (h : Bounds A S T Q D m j l t Z U V)
    (hJ : ∀ s ∈ J, (↑⌊(D:ℚ)*s⌋:ℚ) = D*s)
    {δ ε : ℝ} (ht : Tiny A S T m j t Z U δ) (he : (8+4*(J.card:ℝ))*δ ≤ ε) :
    losses u b A (fun d z => (U ≤ w A z ∧ w A z ≤ V) ∧
          (∀ s ∈ J, U ≤ wPlus A D (z+⌊(d:ℚ)*s⌋))) ≤ ε * b * Q * mass A := by
  have hμ := mass_nonneg A
  have h₁ := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ht.freq hμ) ht.rare)
    (show (0:ℝ) ≤ 2*b*Q by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add ht.freq ht.extra)
    (show (0:ℝ) ≤ 2*b*Q*mass A by positivity)
  apply (losses_and u b A (fun _ z => U ≤ w A z ∧ w A z ≤ V)
    (fun d z => ∀ s ∈ J, U ≤ wPlus A D (z+⌊(d:ℚ)*s⌋))).trans
  apply (add_le_add (h.center u b) (h.sides u b hJ)).trans
  apply (add_le_add (add_le_add h₁ h₂)
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg J.card))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg b)) (Nat.cast_nonneg Q)) hμ)
  exact le_of_eq (by ring)

end Chowla.Divisors
end
end

-- Chowla.Divisors.Truncation
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

variable {A : Finset ℕ} {Q : ℕ} {U V ε : ℝ}

lemma center_le_joint (u : Cut) (b : ℕ) (A : Finset ℕ) (U V : ℝ) (P : ℕ → ℤ → Prop)
    [∀ d, DecidablePred (P d)] :
    losses u b A (fun _ z => U ≤ w A z ∧ w A z ≤ V) ≤
    losses u b A (fun d z => (U ≤ w A z ∧ w A z ≤ V) ∧ P d z) := by
  apply sum_le_sum
  intro d hd
  apply I_mono u b (bdd_fail _) (bdd_fail _)
  intro X n
  split_ifs <;> grind

lemma center_loss (u : Cut) (b : ℕ) (hQ : 0 < Q)
    (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (hμ : 0 < mass A)
    (h : losses u b A (fun _ z => U ≤ w A z ∧ w A z ≤ V) ≤
      ε * b * Q * mass A) :
    I u b (fun _ n => w A n / mass A - W A U V n) ≤ ε * b := by
  let F (z : ℤ) := if U ≤ w A z ∧ w A z ≤ V then (0:ℝ) else 1
  have hf (z : ℤ) : |F z| ≤ 1 := by unfold F; split <;> simp
  let G (d : ℕ) : Obs := fun _ n => if d ∣ n then F n else 0
  have hg (d : ℕ) : Bdd (G d) := by
    refine ⟨1,fun X n => ?_⟩
    unfold G
    split
    · exact hf _
    · simp
  have hp (d : ℕ) (hd : d ∈ A) :
      (Q:ℝ) * I u b (G d) ≤ I u b (fun _ n => F ((d:ℤ)*n)) := by
    have hd' := hQ.trans_le (hA d hd).1

    have e := I_progression u b hf hd' 0
    simp only [add_zero,sub_zero,Int.natCast_dvd_natCast] at e
    rw [e]
    change _ ≤ I u (d*b) (G d)
    apply le_trans _ (I_mono_time u (Nat.mul_le_mul_right b (hA d hd).1)
      (hg d) (fun X n => by unfold G F; split_ifs <;> simp))
    apply le_of_eq
    symm
    apply I_period_scale u b Q (Nat.factorial_pos (2*Q))
      (fun n => if d ∣ n then F n else 0) (hg d)
    intro x
    have he : x+(2*Q).factorial ≡ x [MOD (2*Q).factorial] := by
      show (x+(2*Q).factorial) % (2*Q).factorial = x % (2*Q).factorial
      rw [Nat.add_mod_right]
    simp only [he.dvd_iff (Nat.dvd_factorial hd' (hA d hd).2.le),F,w_modEq hQ hA he]
  have hall := (sum_le_sum hp).trans h
  rw [← mul_sum, ← I_sum u b _ G (fun d _ => hg d)] at hall
  have hsum (X n : ℕ) : (∑ d ∈ A, G d X n) =
      (w A n / mass A - W A U V n) * mass A := by
    have he : (∑ d ∈ A, G d X n) = w A n * F n := by
      rw [w_nat,sum_mul]
      apply sum_congr rfl
      intro d hd
      unfold G
      split <;> simp
    rw [he]
    unfold F W
    split
    · simp
    · rw [sub_zero,mul_one,div_mul_cancel₀ _ hμ.ne']
  simp only [hsum] at hall
  have hb : Bdd (fun _ n => w A n / mass A - W A U V n) := by
    refine ⟨A.card / mass A,fun X n => ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (W_le ..))]
    exact (sub_le_self _ (W_nonneg ..)).trans (div_le_div_of_nonneg_right (w_le_card ..) hμ.le)
  rw [I_mul_const u b hb,← mul_assoc] at hall
  have h' := le_of_mul_le_mul_right hall hμ
  rw [mul_comm (ε * b)] at h'
  exact le_of_mul_le_mul_left h' (Nat.cast_pos.mpr hQ)

end Chowla.Divisors
end
end

-- Chowla.Divisors.Room
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real Filter
variable {D Q : ℕ} {γ δ x : ℝ}

def ceilingPrime (m : ℕ) := 16^(m*m)

lemma Ready.space (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q)) :
    16 * (ceilingPrime (order x):ℝ) * (D * (ceilingPrime (order x):ℝ)^(order x)) ≤ Q := by
  let m := order x
  let C := ceilingPrime m
  have hD := H.Dpos
  have hm := H.mpos
  have hC : 0 < C := by unfold C ceilingPrime; positivity
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast H.mpos
  have hQ1 : (1:ℝ) < Q := by exact_mod_cast hQ
  have h16 := log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num)
  have hc : log C = (m:ℝ)^2 * log 16 := by
    unfold C ceilingPrime
    rw [Nat.cast_pow, log_pow, Nat.cast_mul]
    norm_num [sq]
  have hD' : log D ≤ (m:ℝ) := (log_le_sub_one_of_pos (Nat.cast_pos.mpr hD)).trans
    ((sub_le_self _ zero_le_one).trans (by exact_mod_cast H.m_big.2))
  change 16 * (C:ℝ) * (D * (C:ℝ)^m) ≤ Q
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,hc]
  calc
    _ ≤ 50 * (m:ℝ)^3 := by
      have hm2 : (m:ℝ) ≤ (m:ℝ)^2 := by nlinarith
      have hm3 : (m:ℝ)^2 ≤ (m:ℝ)^3 := by nlinarith only [mul_le_mul_of_nonneg_left hm2 (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      linarith only [hm1,hm2,hm3,h16,hD',mul_le_mul_of_nonneg_left h16 (sq_nonneg (m:ℝ)),
        mul_le_mul_of_nonneg_left h16 (show 0 ≤ (m:ℝ)^3 by positivity)]

    _ ≤ exp (7*x/10) * exp (3*x/10) := by
      have he : 50 ≤ exp (7*x/10) := by linarith only [H.xbig,add_one_le_exp (7*x/10)]
      have he' : (m:ℝ)^3 ≤ exp (3*x/10) := by
        rw [show 3*x/10 = (↑(3:ℕ):ℝ)*(x/10) by norm_num; ring,exp_nat_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg m) (order_bound x) 3
      exact mul_le_mul he he' (by positivity) (by positivity)
    _ = log Q := by
      rw [← exp_add,show 7*x/10+3*x/10=x by ring,hx,exp_log (log_pos hQ1)]

lemma Ready.pools (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q)) :
    ∃ S : Finset ℕ, Room Q D (order x) (ceilingPrime (order x)) S ∧
      slope * x ≤ mass S ∧ mass S ≤ slope * x + 1 := by
  obtain ⟨hs,-,hlog⟩ := H.supply
  obtain ⟨S,hp,hlo,hhi⟩ := small_supply H.m_big.1 (show 0 < slope*x by linarith) hlog
  have h8 := H.m_big.1
  have hm : order x ≤ order x * order x := Nat.le_mul_self _
  have hm' : order x < 16^(order x) := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by norm_num) _)
  have hd : D ≤ 16^(order x) := H.m_big.2.trans hm'.le
  refine ⟨S,⟨H.Dpos, hd.trans (Nat.pow_le_pow_right (by norm_num) hm),?_,H.space hQ hx,?_⟩,hlo,hhi⟩
  · exact le_trans (by norm_num : 100000000 ≤ (16:ℕ)^8)
      (Nat.pow_le_pow_right (by norm_num) (h8.trans hm))
  · intro p hp'
    obtain ⟨p₁,p₂,p₃⟩ := hp p hp'
    have h16 : 16 ≤ 16^(order x) := by
      simpa using Nat.pow_le_pow_right (n:=16) (by norm_num) (show 1 ≤ order x by omega)
    exact ⟨p₁,h16.trans_lt p₂,hd.trans_lt p₂,(hm'.trans p₂).le,p₃⟩

end Chowla.Divisors
end
end

-- Chowla.Divisors.Assemble
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real Filter

variable {D Q : ℕ} {γ δ x : ℝ} {S : Finset ℕ}

lemma Ready.tilt (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q))
    (R : Room Q D (order x) (ceilingPrime (order x)) S)
    (hs : slope*x ≤ mass S) :
    0 < mass (family Q D (order x) S) ∧
      log (1 / mass (family Q D (order x) S)) ≤ (log Q)^(1/5:ℝ) * x := by
  have hm := H.mpos
  have hD := H.Dpos
  have hQ1 : (1:ℝ) < Q := by exact_mod_cast hQ
  have hlog := log_pos hQ1
  have hlo := elementary_lower S H.mpos (H.supply.1.trans hs)
    (fun p hp => (R.small p hp).2.2.2.1)
  have he := hlo.trans R.mass_lower
  have hμ : 0 < mass (family Q D (order x) S) := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 16*D*log Q by positivity) h
    exact (not_lt.mpr (he.trans h')) (by positivity)
  refine ⟨hμ,(log_le_log (by positivity) ?_).trans (H.allowance hQ hx)⟩
  rw [div_le_iff₀ hμ]
  rw [inv_pow,← one_div,div_le_iff₀ (by positivity)] at he
  exact he.trans (le_of_eq (by ring))

lemma Ready.bounds (H : Ready D γ δ x)
    (R : Room Q D (order x) (ceilingPrime (order x)) S)
    (hs : slope*x ≤ mass S) (hs' : mass S ≤ slope*x+1) :
    Bounds (family Q D (order x) S) S (sector Q (ceilingPrime (order x)))
      Q D (order x) (lower x γ) (upper x γ) (γ*x) (exp (2*x)) (bot x γ) (top x γ) where
  qpos := R.qpos
  span _d hd := (R.output hd).1
  tagged _d hd := (R.output hd).2
  sep := R.sep
  mpos := H.mpos
  tpos := mul_pos H.gpos H.xpos
  zpos := exp_pos _
  ulo := (exp_pos _).le
  jlo := H.left.2.trans hs
  lhi := (add_le_add hs' le_rfl).trans H.right.1
  vhi := H.upper_cap

lemma Ready.tiny (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q))
    (R : Room Q D (order x) (ceilingPrime (order x)) S)
    (hs' : mass S ≤ slope*x+1) :
    Tiny (family Q D (order x) S) S (sector Q (ceilingPrime (order x)))
      (order x) (lower x γ) (γ*x) (exp (2*x)) (bot x γ) δ := by
  have hs := hs'.trans H.supply.2.1
  refine ⟨H.dpos.le, H.freq_cap hs,H.extra_cap ?_,?_⟩
  · have hQ1 : (1:ℝ) < Q := by exact_mod_cast hQ
    rw [hx,exp_log (log_pos hQ1)]
    apply mass_le_harmonic
    intro r hr
    obtain ⟨hr₁,hr₂⟩ := mem_filter.mp hr
    exact ⟨hr₂.pos,(mem_Ioc.mp hr₁).2⟩
  · have h0 : 0 ≤ bot x γ := (exp_pos _).le
    have hm := mass_nonneg S
    have hμ := mass_nonneg (family Q D (order x) S)
    have hQ1 : (1:ℝ) < Q := by exact_mod_cast hQ
    have hlog := log_pos hQ1
    have h1 := mul_le_mul_of_nonneg_left R.mass_lower h0
    have h2 := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hs (show 0 ≤ (order x:ℝ) by positivity)) (lower x γ)
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    apply h3.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (H.rare_cap hQ hx) hμ)
    exact le_of_eq (by ring)

end Chowla.Divisors
end
end

-- Chowla.Divisors.Families
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real Filter

/-- Tagged families at all sufficiently large scales. The loss estimate holds
simultaneously in every ordinary cutoff law and at every integer initial segment.
The center loss is stated separately in the original normalization. -/
theorem families (J : Finset ℚ) (D : ℕ)
    (hJ : ∀ s ∈ J, (↑⌊(D:ℚ)*s⌋:ℚ) = D*s) (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ < c → ∀ η : ℝ, 0 < η →
    ∀ᶠ Q : ℕ in atTop, ∃ A : Finset ℕ,
      (∀ d ∈ A, Q ≤ d ∧ d < 2*Q) ∧ (∀ d ∈ A, D ∣ d) ∧
      0 < mass A ∧ log (1 / mass A) ≤ (log Q)^(1/5:ℝ) * log (log Q) ∧
      (∀ u b, losses u b A (fun d z =>
        (exp ((c-γ)*log (log Q)^2) ≤ w A z ∧ w A z ≤ exp ((c+γ)*log (log Q)^2)) ∧
          (∀ s ∈ J, exp ((c-γ)*log (log Q)^2) ≤ wPlus A D (z+⌊(d:ℚ)*s⌋)))
          ≤ η*b*Q*mass A) ∧
      (∀ u b, I u b (fun _ n => w A n / mass A -
        W A (exp ((c-γ)*log (log Q)^2)) (exp ((c+γ)*log (log Q)^2)) n) ≤ η*b) := by
  refine ⟨rate,rate_pos,?_⟩
  intro γ hγ hg η hη
  let δ : ℝ := η / (8+4*(J.card:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : (8+4*(J.card:ℝ))*δ ≤ η := by
    unfold δ
    exact le_of_eq (mul_div_cancel₀ _ (by positivity))
  have hll : Tendsto (fun Q : ℕ => log (log Q)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop (1:ℕ),
    hll.eventually (eventually_ready hD hγ hg hδ)] with Q hQ H
  let x := log (log Q)
  obtain ⟨S,hR,hlo,hhi⟩ := H.pools hQ rfl
  obtain ⟨hμ,hl⟩ := H.tilt hQ rfl hR hlo
  have hb := H.bounds hR hlo hhi
  have ht := H.tiny hQ rfl hR hhi
  let A := family Q D (order x) S
  have hc (u : Cut) (b : ℕ) := hb.choices u b hJ ht he
  refine ⟨A,hb.span,fun d hd => (hb.tagged d hd).full,hμ,hl,hc,?_⟩
  intro u b
  exact center_loss u b hb.qpos hb.span hμ
    ((center_le_joint u b A (bot x γ) (top x γ)
      (fun d z => ∀ s ∈ J, bot x γ ≤ wPlus A D (z+⌊(d:ℚ)*s⌋))).trans (hc u b))

end Chowla.Divisors
end
end
