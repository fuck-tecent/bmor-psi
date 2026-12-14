import Mathlib
import Conjectures.Goldbach.BwSphereMeanSquare.Binary.Induction

namespace SpHG
open Finset
open scoped RealInnerProductSpace

noncomputable def energy (z : ℕ → ℂ) (S : Finset ℕ) : ℝ :=
  (S.card : ℝ)^2 - ‖∑ i ∈ S, z i‖^2

variable {z : ℕ → ℂ} {S : Finset ℕ} {t H : ℝ}

lemma energy_nonneg (hz : ∀ i, ‖z i‖ = 1) (S : Finset ℕ) : 0 ≤ energy z S := by
  have hsum : ‖∑ i ∈ S, z i‖ ≤ S.card := by
    simpa [hz] using norm_sum_le S z
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hsum 2)

private lemma energy_step (hz : ∀ i, ‖z i‖ = 1) (i : ℕ) (hi : i ∉ S)
    (h : ∀ j ∈ S, ‖z i - z j‖^2 ≤ t) :
    energy z (insert i S) - energy z S ≤ S.card*t := by
  have hs : (∑ j ∈ S, ‖z i - z j‖^2) ≤ (S.card:ℝ)*t := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := S) (g := fun _ => t) h)
  have he : (∑ j ∈ S, ‖z i - z j‖^2) =
      energy z (insert i S) - energy z S := by
    simp only [norm_sub_sq_real, hz, sum_add_distrib, sum_sub_distrib, sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum]
    rw [energy, energy, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      sum_insert hi, norm_add_sq_real, hz]
    ring
  exact he.symm.le.trans hs

private lemma energy_bound (hz : ∀ i, ‖z i‖ = 1) (ht : 0 ≤ t)
    (hall : ∀ i ∈ S, ∀ j ∈ S, ‖z i - z j‖^2 ≤ t) :
    energy z S ≤ (S.card:ℝ)^2*t := by
  induction S using Finset.induction_on with
  | empty => simp [energy]
  | @insert i S hi ih =>
    have hprev := ih (fun j hj k hk =>
      hall j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have hd := energy_step hz i hi
      (fun j hj => hall i (mem_insert_self i S) j (mem_insert_of_mem hj))
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith only [hprev, hd, ht, mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) ht]

lemma energy_pair (hz : ∀ i, ‖z i‖ = 1) (hS : (S.card:ℝ) ≤ H)
    (he : 0 < energy z S) :
    ∃ (i j : ℕ) (T : Finset ℕ) (t : ℝ), i ∉ T ∧ j ∉ T ∧ i ≠ j ∧
      insert i (insert j T) = S ∧ T.card + 2 = S.card ∧
      0 < t ∧ t ≤ 4 ∧ ‖z i + z j‖ ≤ 2*(1-t/16) ∧
      energy z S ≤ H^2*t ∧ energy z S - energy z T ≤ 2*H*t := by
  have hs : S.Nonempty := by
    by_contra hs
    rw [not_nonempty_iff_eq_empty.mp hs] at he
    simp [energy] at he
  obtain ⟨⟨i,j⟩, hp, hmax⟩ := (S ×ˢ S).exists_max_image
    (fun a : ℕ × ℕ => ‖z a.1 - z a.2‖^2) (hs.product hs)
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  let t := ‖z i - z j‖^2
  have hall (l : ℕ) (hl : l ∈ S) (m : ℕ) (hm : m ∈ S) : ‖z l - z m‖^2 ≤ t :=
    hmax (l,m) (mem_product.mpr ⟨hl,hm⟩)
  have ht0 : 0 ≤ t := sq_nonneg _
  have hcap : energy z S ≤ H^2*t := (energy_bound hz ht0 hall).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hS 2) ht0)
  have ht : 0 < t := by
    by_contra! hu
    exact (not_le_of_gt he) (hcap.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hu))
  have hne : i ≠ j := by
    rintro rfl
    simp [t] at ht
  let T := (S.erase i).erase j
  have hai : i ∉ T := by simp [T]
  have haj : j ∉ T := by simp [T]
  have heq : insert i (insert j T) = S := by
    unfold T
    rw [insert_erase (mem_erase.mpr ⟨hne.symm,hj⟩), insert_erase hi]
  have hc : T.card + 2 = S.card := by
    have h := congrArg Finset.card heq
    rw [card_insert_of_notMem (by simp [hne,hai]), card_insert_of_notMem haj] at h
    exact h
  have hsum : ‖z i + z j‖^2 + t = 4 := by
    unfold t
    rw [norm_add_sq_real, norm_sub_sq_real, hz, hz]
    ring
  have ht4 : t ≤ 4 := by linarith only [hsum, sq_nonneg ‖z i + z j‖]
  refine ⟨i,j,T,t,hai,haj,hne,heq,hc,ht,ht4,?_,hcap,?_⟩
  · apply le_of_sq_le_sq _ (by linarith)
    nlinarith only [hsum, ht, sq_nonneg t]
  · have hsub : insert j T ⊆ S := by
      rw [← heq]
      exact subset_insert _ _
    have h₁ := energy_step hz i (show i ∉ insert j T by simp [hne,hai])
      (fun l hl => hall i hi l (hsub hl))
    have h₂ := energy_step hz j haj
      (fun l hl => hall j hj l (hsub (mem_insert_of_mem hl)))
    rw [heq, card_insert_of_notMem haj, Nat.cast_add, Nat.cast_one] at h₁
    have hT : (T.card : ℝ) + 2 ≤ H := le_trans (by exact_mod_cast hc.le) hS
    linarith only [h₁, h₂, ht, mul_le_mul_of_nonneg_right hT ht0]

end SpHG

namespace SpHG

lemma pair_cost {E F H t : ℝ} (he : 0 < E) (hf : 0 ≤ F) (hh : 0 < H) (ht : 0 < t)
    (hcap : E ≤ H^2*t) (hd : E-F ≤ 2*H*t) :
    ∃ (m : ℕ) (c : ℝ), (m:ℝ) ≤ H ∧ 0 ≤ c ∧ 16*c*H^2 ≤ 1-(1-t/16) ∧
      c*m ≤ F/(1024*H^3) ∧ c*((m:ℝ)+1) = E/(1024*H^3) := by
  let m := ⌊E/(4*H*t)⌋₊
  have hpos : 0 < 4*H*t := by positivity
  have hlo : (m:ℝ)*(4*H*t) ≤ E := (le_div_iff₀ hpos).mp
    (Nat.floor_le (by positivity : 0 ≤ E/(4*H*t)))
  have hhi : E < ((m:ℝ)+1)*(4*H*t) := (div_lt_iff₀ hpos).mp
    (Nat.lt_floor_add_one (E/(4*H*t)))
  have hm : (m:ℝ) ≤ H := by
    apply le_of_mul_le_mul_right _ hpos
    refine hlo.trans (hcap.trans ?_)
    linarith only [mul_nonneg (sq_nonneg H) ht.le]
  have hold : E*m ≤ F*((m:ℝ)+1) := by
    by_cases h : m = 0
    · simpa [h] using hf
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have h2 : (E-F)*((m:ℝ)+1) ≤ E := by
      refine (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (m:ℝ)+1)).trans
        (le_trans ?_ hlo)
      linarith only [mul_le_mul_of_nonneg_right h1 (mul_pos hh ht).le]
    linarith only [h2]
  refine ⟨m, (E/(1024*H^3))/((m:ℝ)+1), hm, by positivity, ?_, ?_, ?_⟩
  · field_simp
    linarith only [hhi]
  · field_simp
    linarith only [hold]
  · exact div_mul_cancel₀ _ (by positivity)

lemma decay_exp {H K X : ℝ} (hh : 0 < H) (hk : 0 ≤ K) (hk' : K ≤ H)
    (hx : 0 ≤ X) (hx' : X ≤ H) :
    -((H^2-X^2)/(1024*H^3))*K*(H-K) ≤
      -(1/4096:ℝ) * min K (H-K) * (1-X/H) := by
  have hmin : min K (H-K) * H ≤ 2*K*(H-K) := by
    linarith only [mul_le_mul_of_nonneg_right (min_le_left K (H-K)) (sub_nonneg.mpr hk'),
      mul_le_mul_of_nonneg_left (min_le_right K (H-K)) hk]
  have hE : H*(H-X) ≤ H^2-X^2 := by
    linarith only [mul_nonneg hx (sub_nonneg.mpr hx')]
  have hpos : 0 ≤ H*(H-X) := mul_nonneg hh.le (sub_nonneg.mpr hx')
  have hprod := mul_le_mul hmin hE hpos
    (mul_nonneg (mul_nonneg (by norm_num) hk) (sub_nonneg.mpr hk'))
  have hnn := mul_nonneg (show 0 ≤ K*(H-K) from mul_nonneg hk (sub_nonneg.mpr hk'))
    (hpos.trans hE)
  field_simp
  linarith only [hprod, hnn]

end SpHG

namespace SpHG
open Finset SpBW

private lemma price_weak {c d : ℝ} {m n : ℕ} (h : d*n ≤ c*m) (N k : ℕ) :
    price c m N k ≤ price d n N k := by
  by_cases hk : k ≤ N
  · unfold price
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Real.exp_le_exp.mpr
    rw [show -c*m = -(c*m) by ring, show -d*n = -(d*n) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))
      (sub_nonneg.mpr (by exact_mod_cast hk))
  · simp [price, Nat.choose_eq_zero_of_lt (not_le.mp hk)]

private lemma energy_price {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ = 1) {H : ℝ} (hh : 0 < H)
    (n : ℕ) (S : Finset ℕ) (hs : S.card ≤ n) (hS : (S.card:ℝ) ≤ H) :
    ∀ k, ‖sym z S k‖ ≤ price (energy z S/(1024*H^3)) 1 S.card k := by
  induction n generalizing S with
  | zero =>
    have hempty := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst S
    intro k
    simpa [energy, price] using sym_plain hz ∅ k
  | succ n ih =>
    by_cases he : energy z S = 0
    · intro k
      simpa [he, price] using sym_plain hz S k
    have he' : 0 < energy z S := lt_of_le_of_ne (energy_nonneg hz S) (Ne.symm he)
    obtain ⟨i,j,T,t,hi,hj,hne,heq,hcard,ht,ht4,hij,hcap,hd⟩ := energy_pair hz hS he'
    obtain ⟨m,c,hm,hc,hc₀,hc₁,hc₂⟩ := pair_cost he' (energy_nonneg hz T) hh ht hcap hd
    have hT : (T.card:ℝ) + 2 ≤ H := le_trans (by exact_mod_cast hcard.le) hS
    have hprev (k : ℕ) : ‖sym z T k‖ ≤ price c m T.card k := by
      refine (ih T (by omega) (by linarith) k).trans (price_weak ?_ _ _)
      simpa only [Nat.cast_one, mul_one] using hc₁
    intro k
    have hres := SpBW.add_pair hz (show 0 ≤ 1-t/16 by linarith) (by linarith) hh hc hc₀ hm
      hi hj hne hij hT hprev k
    rw [heq, hcard] at hres
    refine hres.trans (price_weak ?_ _ _)
    rw [Nat.cast_one, mul_one, Nat.cast_add, Nat.cast_one, hc₂]

theorem decay (S : Finset ℕ) (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ = 1) (k : ℕ)
    (hk : k ≤ S.card) (hS : 1 ≤ S.card) :
    ‖sym z S k‖ ≤ (Nat.choose S.card k : ℝ) * Real.exp (-(1/4096:ℝ) *
      (min k (S.card-k) : ℝ) * (1 - ‖∑ i ∈ S, z i‖ / (S.card:ℝ))) := by
  have hh : 0 < (S.card:ℝ) := by exact_mod_cast (show 0 < S.card from hS)
  have hsum : ‖∑ i ∈ S, z i‖ ≤ S.card := by simpa [hz] using norm_sum_le S z
  refine (energy_price hz hh S.card S le_rfl le_rfl k).trans ?_
  unfold price energy
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  simpa [Nat.cast_sub hk] using decay_exp hh (Nat.cast_nonneg k)
    (by exact_mod_cast hk) (norm_nonneg _) hsum

end SpHG
