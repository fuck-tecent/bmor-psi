import Mathlib
/-!
Wave 152-A: the inverse Moebius-Liouville sieve, the quartilinear and general r-factor
mixed closed forms, the odd/even-characteristic Liouville coset variance, the squarefree
constant-term coset count and the general arbitrary-degree prime-power Liouville laws.
Author: nap <249539153+CappuChira@users.noreply.github.com>
Zero placeholders; only the standard assumptions `propext`, `choice`, `Quot.sound`.
The polynomial machinery of sections `Basics` .. `LiouStratum` is the certified
Wave 150-A / 151-A base.
-/
open Polynomial
open Classical
open UniqueFactorizationMonoid
open Finset hiding card
open Fintype (card)
namespace Wave152A
section Basics
variable {F : Type*} [Field F]
noncomputable def polyOf (n : ℕ) (c : Fin n → F) : Polynomial F :=
 X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)
theorem polyOf_coeff_lt (n : ℕ) (c : Fin n → F) (i : Fin n) :
  (polyOf n c).coeff (i : ℕ) = c i := by
 rw [polyOf, coeff_add, coeff_X_pow, if_neg (ne_of_lt (Fin.is_lt i)), zero_add, finsetSum_coeff, sum_eq_single i]
 ·rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
 ·intro j _ hji
  rw [coeff_C_mul, coeff_X_pow, if_neg (Fin.val_ne_of_ne hji.symm), mul_zero]
 ·intro hi; exact absurd (mem_univ i) hi
theorem tail_natDegree_le (n : ℕ) (c : Fin n → F) :
  (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).natDegree ≤ n - 1 := by
 refine natDegree_sum_le_of_forall_le univ (fun i : Fin n => C (c i) * X ^ (i : ℕ))
  (n := n - 1) fun i _ => ?_
 exact le_trans (natDegree_C_mul_X_pow_le (c i) (i : ℕ)) (Nat.le_sub_one_of_lt (Fin.is_lt i))
theorem tail_natDegree_lt (n : ℕ) (hn : 0 < n) (c : Fin n → F) :
  (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).natDegree < n := by
 have h := tail_natDegree_le n c
 omega
theorem polyOf_monic (n : ℕ) (c : Fin n → F) : (polyOf n c).Monic := by
 rcases Nat.eq_zero_or_pos n with rfl | hn
 ·simp [polyOf]
 ·refine monic_X_pow_add ?_
  refine lt_of_le_of_lt (degree_le_natDegree) ?_
  exact WithBot.coe_lt_coe.mpr (tail_natDegree_lt n hn c)
theorem polyOf_natDegree (n : ℕ) (c : Fin n → F) : (polyOf n c).natDegree = n := by
 rcases Nat.eq_zero_or_pos n with rfl | hn
 ·simp [polyOf]
 ·have hlt : (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).natDegree <
     (X ^ n : Polynomial F).natDegree := by
   rw [natDegree_X_pow]; exact tail_natDegree_lt n hn c
  rw [polyOf]
  exact (natDegree_add_eq_left_of_natDegree_lt hlt).trans (natDegree_X_pow n)
theorem polyOf_injective (n : ℕ) : Function.Injective (polyOf (F := F) n) := by
 intro c₁ c₂ h
 ext i
 have := congr_arg (fun p : Polynomial F => p.coeff (i : ℕ)) h
 simpa [polyOf_coeff_lt] using this
theorem polyOf_of_monic (n : ℕ) {p : Polynomial F} (hp : p.Monic) (hdeg : p.natDegree = n) :
  polyOf n (fun i => p.coeff (i : ℕ)) = p := by
 ext k
 rw [polyOf, coeff_add, coeff_X_pow, finsetSum_coeff]
 by_cases hk : k < n
 ·rw [if_neg (ne_of_lt hk), zero_add, sum_eq_single (⟨k, hk⟩ : Fin n)]
  ·rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
  ·intro j _ hjk
   rw [coeff_C_mul, coeff_X_pow, if_neg (Fin.val_ne_of_ne hjk.symm), mul_zero]
  ·intro h; exact absurd (mem_univ (⟨k, hk⟩ : Fin n)) h
 ·by_cases hkn : k = n
  ·subst hkn
   have hsum : (∑ i : Fin k, (C (p.coeff (i : ℕ)) * X ^ (i : ℕ)).coeff k) = 0 := by
     refine sum_eq_zero fun i _ => ?_
     rw [coeff_C_mul, coeff_X_pow, if_neg (ne_of_gt (Fin.is_lt i)), mul_zero]
   rw [hsum, if_pos rfl, add_zero, ← hdeg]
   exact hp.leadingCoeff.symm
  ·have hgt : n < k := lt_of_le_of_ne (not_lt.mp hk) (Ne.symm hkn)
   have hsum : (∑ i : Fin n, (C (p.coeff (i : ℕ)) * X ^ (i : ℕ)).coeff k) = 0 := by
     refine sum_eq_zero fun i _ => ?_
     rw [coeff_C_mul, coeff_X_pow, if_neg (ne_of_gt (lt_trans (Fin.is_lt i) hgt)), mul_zero]
   rw [if_neg hkn, hsum, add_zero]
   exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
theorem polyOf_eval_zero (n : ℕ) (hn : 1 ≤ n) (c : Fin n → F) :
  (polyOf n c).eval 0 = c ⟨0, hn⟩ := by
 rw [polyOf, eval_add, eval_pow, eval_X, zero_pow (by omega), zero_add]
 have hsum : eval 0 (∑ i : Fin n, C (c i) * X ^ (i : ℕ))
   = ∑ i : Fin n, eval 0 (C (c i) * X ^ (i : ℕ)) := map_sum (evalRingHom 0) _ _
 rw [hsum, sum_eq_single (⟨0, hn⟩ : Fin n)]
 ·simp
 ·intro i _ hi0
  rw [eval_mul, eval_C, eval_pow, eval_X, zero_pow (Fin.val_ne_of_ne hi0), mul_zero]
 ·intro h; exact absurd (mem_univ (⟨0, hn⟩ : Fin n)) h
end Basics
section MonicDeg
variable {F : Type*} [Field F] [Fintype F]
noncomputable def MD (n : ℕ) : Finset (Polynomial F) :=
 univ.image (polyOf n)
theorem mem_MD {n : ℕ} {p : Polynomial F} : p ∈ MD n ↔ p.Monic ∧ p.natDegree = n := by
 simp only [MD, mem_image, mem_univ, true_and]
 constructor
 ·rintro ⟨c, rfl⟩; exact ⟨polyOf_monic n c, polyOf_natDegree n c⟩
 ·rintro ⟨hm, hd⟩
  exact ⟨fun i => p.coeff (i : ℕ), polyOf_of_monic n hm hd⟩
theorem MD_zero : MD (F := F) 0 = {1} := by
 ext p
 simp only [mem_MD, mem_singleton]
 constructor
 ·rintro ⟨hm, hd⟩
  exact eq_one_of_monic_natDegree_zero hm hd
 ·rintro rfl; simp [monic_one, natDegree_one]
theorem card_MD (n : ℕ) : (MD (F := F) n).card = (card F) ^ n := by
 rw [MD, card_image_of_injective _ (polyOf_injective n), card_univ, Fintype.card_fun, Fintype.card_fin]
noncomputable def MDle (n : ℕ) : Finset (Polynomial F) :=
 (range (n + 1)).biUnion MD
theorem mem_MDle {n : ℕ} {p : Polynomial F} : p ∈ MDle n ↔ p.Monic ∧ p.natDegree ≤ n := by
 simp only [MDle, mem_biUnion, mem_range, mem_MD]
 constructor
 ·rintro ⟨k, hk, hm, hd⟩; exact ⟨hm, by omega⟩
 ·rintro ⟨hm, hd⟩; exact ⟨p.natDegree, Nat.lt_succ_of_le hd, hm, rfl⟩
theorem MDle_mono {m n : ℕ} (h : m ≤ n) : MDle (F := F) m ⊆ MDle n := by
 intro p hp
 rw [mem_MDle] at hp ⊢
 exact ⟨hp.1, le_trans hp.2 h⟩
theorem sum_MDle (n : ℕ) (g : Polynomial F → ℤ) :
  (∑ d ∈ MDle n, g d) = ∑ k ∈ range (n + 1), ∑ d ∈ MD k, g d := by
 refine sum_biUnion ?_
 intro i _ j _ hij
 change Disjoint (MD i) (MD j)
 rw [disjoint_left]
 intro d hdi hdj
 rw [mem_MD] at hdi hdj
 exact hij (hdi.2.symm.trans hdj.2)
theorem MDle_zero : MDle (F := F) 0 = {1} := by
 simp [MDle, MD_zero]
end MonicDeg
section Moebius
variable {F : Type*} [Field F] [Fintype F]
noncomputable def moeb (p : Polynomial F) : ℤ :=
 @UniqueFactorizationMonoid.moebius (Polynomial F) _ _ p
theorem moeb_one : moeb (F := F) 1 = 1 :=
 moebius_one
theorem moeb_mul_irreducible {P d : Polynomial F} (hP : Irreducible P) :
  moeb (P * d) = if P ∣ d then 0 else - moeb d := by
 split_ifs with h
 ·obtain ⟨e, rfl⟩ := h
  have hsq : ¬ Squarefree (P * (P * e)) := fun hsf => hP.not_isUnit (hsf P ⟨e, by ring⟩)
  exact moebius_of_not_squarefree hsq
 ·have hrel : IsRelPrime P d := hP.isRelPrime_iff_not_dvd.mpr h
  simp only [moeb]
  rw [hrel.moebius_mul, hP.moebius_eq]
  ring
theorem exists_monic_irreducible_dvd {p : Polynomial F} (hp : p.Monic) (hdeg : 0 < p.natDegree) :
  ∃ P : Polynomial F, P.Monic ∧ Irreducible P ∧ P ∣ p := by
 have hp0 : p ≠ 0 := hp.ne_zero
 have hnu : ¬ IsUnit p := by
  intro hu
  have h1 : p = 1 := hp.isUnit_iff.mp hu
  rw [h1, natDegree_one] at hdeg
  omega
 obtain ⟨q, hq_mem⟩ := exists_mem_factors hp0 hnu
 have hqi : Irreducible q := irreducible_of_factor q hq_mem
 have hqd : q ∣ p := dvd_of_mem_factors hq_mem
 have hq0 : q ≠ 0 := hqi.ne_zero
 have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
 have hu : IsUnit (C q.leadingCoeff) := IsUnit.map C (IsUnit.mk0 q.leadingCoeff hlc)
 have hassoc : Associated (q * C q.leadingCoeff⁻¹) q := by
  refine ⟨hu.unit, ?_⟩
  have hspec : (hu.unit : Polynomial F) = C q.leadingCoeff := hu.unit_spec
  rw [hspec]
  calc q * C q.leadingCoeff⁻¹ * C q.leadingCoeff
     = q * (C q.leadingCoeff⁻¹ * C q.leadingCoeff) := by ring
   _ = q * C (q.leadingCoeff⁻¹ * q.leadingCoeff) := by rw [← C_mul]
   _ = q * 1 := by rw [inv_mul_cancel₀ hlc, C_1]
   _ = q := mul_one q
 refine ⟨q * C q.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hq0, hassoc.symm.irreducible hqi, ?_⟩
 exact dvd_trans hassoc.dvd hqd
theorem monic_irreducible_natDegree_pos {P : Polynomial F} (hPi : Irreducible P) (hPm : P.Monic) :
  1 ≤ P.natDegree := by
 by_contra h
 have h0 : P.natDegree = 0 := by omega
 have h1 : P = 1 := eq_one_of_monic_natDegree_zero hPm h0
 exact hPi.not_isUnit (h1 ▸ isUnit_one)
theorem sum_filter_dvd_eq {m n : ℕ} {P : Polynomial F} (hn : n = m + P.natDegree)
  (hPm : P.Monic) (hP0 : P ≠ 0) (g : Polynomial F → ℤ) :
  (∑ d ∈ (MDle n).filter (fun d => P ∣ d), g d) = ∑ e ∈ MDle m, g (P * e) := by
 refine (sum_bij (fun e _ => P * e) ?_ ?_ ?_ ?_).symm
 ·intro e he
  rw [mem_MDle] at he
  rw [mem_filter, mem_MDle]
  obtain ⟨hem, hed⟩ := he
  refine ⟨⟨hPm.mul hem, ?_⟩, ⟨e, rfl⟩⟩
  rw [natDegree_mul hP0 hem.ne_zero]
  omega
 ·intro e₁ _ e₂ _ h
  exact mul_left_cancel₀ hP0 h
 ·intro d hd
  rw [mem_filter, mem_MDle] at hd
  obtain ⟨⟨hdm, hdd⟩, hPd⟩ := hd
  obtain ⟨e, rfl⟩ := hPd
  have hem : e.Monic := hPm.of_mul_monic_left hdm
  refine ⟨e, ?_, rfl⟩
  rw [mem_MDle]
  refine ⟨hem, ?_⟩
  have hnd := natDegree_mul hP0 hem.ne_zero
  omega
 ·intro e _; rfl
theorem sum_moebius_peel {P G : Polynomial F} (hP : Irreducible P) (hPm : P.Monic)
  (hG : G.Monic) :
  (∑ d ∈ MDle (G.natDegree + P.natDegree), if d ∣ P * G then moeb d else 0) = 0 := by
 have hP0 : P ≠ 0 := hP.ne_zero
 have hPpos : 1 ≤ P.natDegree := monic_irreducible_natDegree_pos hP hPm
 set m := G.natDegree
 set n := m + P.natDegree
 set f : Polynomial F → ℤ := fun d => if d ∣ P * G then moeb d else 0
 -- split the sum according to `P ∣ d`
 have hsplit := (sum_filter_add_sum_filter_not (MDle n) f (p := fun d => P ∣ d)).symm
 rw [hsplit]
 -- part A: `d` divisible by `P`
 have hA : (∑ d ∈ (MDle n).filter (fun d => P ∣ d), f d)
   = -(∑ e ∈ (MDle m).filter (fun e => ¬ P ∣ e), if e ∣ G then moeb e else 0) := by
  rw [sum_filter_dvd_eq (m := m) (n := n) rfl hPm hP0 f]
  have hrew : (∑ e ∈ MDle m, f (P * e))
     = ∑ e ∈ MDle m, (if P ∣ e then (0 : ℤ) else if e ∣ G then - moeb e else 0) := by
   refine sum_congr rfl fun e _ => ?_
   have hcancel : P * e ∣ P * G ↔ e ∣ G := mul_dvd_mul_iff_left hP0
   simp only [f, hcancel, moeb_mul_irreducible hP]
   split_ifs <;> simp
  rw [hrew]
  have hpart : (∑ e ∈ MDle m, (if P ∣ e then (0 : ℤ) else if e ∣ G then - moeb e else 0))
     = -(∑ e ∈ (MDle m).filter (fun e => ¬ P ∣ e), if e ∣ G then moeb e else 0) := by
   rw [sum_filter, ← sum_neg_distrib]
   refine sum_congr rfl fun e _ => ?_
   by_cases h1 : P ∣ e <;> by_cases h2 : e ∣ G <;> simp [h1, h2]
  exact hpart
 -- part B: `d` not divisible by `P`
 have hB : (∑ d ∈ (MDle n).filter (fun d => ¬ P ∣ d), f d)
   = ∑ e ∈ (MDle m).filter (fun e => ¬ P ∣ e), if e ∣ G then moeb e else 0 := by
  have hsub : (MDle m).filter (fun d => ¬ P ∣ d) ⊆ (MDle n).filter (fun d => ¬ P ∣ d) :=
   filter_subset_filter _ (MDle_mono (by omega))
  rw [← sum_subset hsub]
  ·refine sum_congr rfl fun d hd => ?_
   have hnd : ¬ P ∣ d := (mem_filter.mp hd).2
   have hiff : d ∣ P * G ↔ d ∣ G := by
     constructor
     ·intro hdvd
      have hrel : IsRelPrime d P := (hP.isRelPrime_iff_not_dvd.mpr hnd).symm
      exact hrel.dvd_of_dvd_mul_left hdvd
     ·exact fun h => dvd_mul_of_dvd_right h P
   simp only [f, hiff]
  ·intro d hd hnot
   rw [mem_filter] at hd hnot
   obtain ⟨hdmem, hnd⟩ := hd
   have hdnot : d ∉ MDle m := fun h => hnot ⟨h, hnd⟩
   rw [mem_MDle] at hdmem hdnot
   have hG0 : G ≠ 0 := hG.ne_zero
   have hdvd : ¬ d ∣ P * G := by
     intro hdvd
     have hrel : IsRelPrime d P := (hP.isRelPrime_iff_not_dvd.mpr hnd).symm
     have hdG : d ∣ G := hrel.dvd_of_dvd_mul_left hdvd
     have hle : d.natDegree ≤ m := natDegree_le_of_dvd hdG hG0
     have hgt : ¬ d.natDegree ≤ m := fun h => hdnot ⟨hdmem.1, h⟩
     omega
   simp [f, hdvd]
 rw [hA, hB]
 ring
theorem sum_moebius_divisors {p : Polynomial F} (hp : p.Monic) :
  (∑ d ∈ MDle p.natDegree, if d ∣ p then moeb d else 0) = if p = 1 then 1 else 0 := by
 by_cases hp1 : p = 1
 ·subst hp1
  rw [natDegree_one, MDle_zero, sum_singleton, if_pos dvd_rfl, moeb_one, if_pos rfl]
 ·rw [if_neg hp1]
  have hp0 : p ≠ 0 := hp.ne_zero
  have hdeg : 0 < p.natDegree := by
   by_contra h
   have h0 : p.natDegree = 0 := by omega
   exact hp1 (eq_one_of_monic_natDegree_zero hp h0)
  obtain ⟨P, hPm, hPi, hPd⟩ := exists_monic_irreducible_dvd hp hdeg
  obtain ⟨G, rfl⟩ := hPd
  have hG : G.Monic := hPm.of_mul_monic_left hp
  rw [natDegree_mul hPi.ne_zero hG.ne_zero, add_comm]
  exact sum_moebius_peel hPi hPm hG
theorem sum_moebius_main (n : ℕ) (hn : 1 ≤ n) (Q : Polynomial F → Prop) :
  (∑ k ∈ range (n + 1), ∑ d ∈ MD k, moeb d * (∑ G ∈ MD (n - k), if Q (d * G) then (1 : ℤ) else 0)) = 0 := by
 have hkey : (∑ F ∈ MD n, (if Q F then (1 : ℤ) else 0) * (∑ d ∈ MDle n, if d ∣ F then moeb d else 0)) = 0 := by
  refine sum_eq_zero fun F hF => ?_
  rw [mem_MD] at hF
  have hF1 : F ≠ 1 := by
   intro h1
   rw [h1, natDegree_one] at hF
   omega
  rw [← hF.2, sum_moebius_divisors hF.1, if_neg hF1, mul_zero]
 have hswap : (∑ F ∈ MD n, (if Q F then (1 : ℤ) else 0) * (∑ d ∈ MDle n, if d ∣ F then moeb d else 0))
   = ∑ d ∈ MDle n, moeb d * (∑ F ∈ MD n, if d ∣ F then (if Q F then 1 else 0) else 0) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  refine sum_congr rfl fun F _ => ?_
  by_cases h1 : Q F <;> by_cases h2 : d ∣ F <;> simp [h1, h2]
 rw [sum_MDle] at hswap
 -- reindex the inner sum by `G ↦ d·G`
 have hinner : ∀ k ∈ range (n + 1), ∀ d ∈ MD k,
   (∑ G ∈ MD (n - k), if Q (d * G) then (1 : ℤ) else 0)
     = ∑ F ∈ MD n, if d ∣ F then (if Q F then 1 else 0) else 0 := by
  intro k hk d hd
  rw [mem_MD] at hd
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hfilter : (∑ F ∈ MD n, if d ∣ F then (if Q F then (1 : ℤ) else 0) else 0)
     = ∑ F ∈ (MD n).filter (fun F => d ∣ F), (if Q F then (1 : ℤ) else 0) :=
   (sum_filter (fun F : Polynomial F => d ∣ F)
     (fun F => if Q F then (1 : ℤ) else 0)).symm
  rw [hfilter]
  refine sum_bij (fun G _ => d * G) ?_ ?_ ?_ ?_
  ·intro G hG
   rw [mem_MD] at hG
   rw [mem_filter, mem_MD]
   refine ⟨⟨hd.1.mul hG.1, ?_⟩, ⟨G, rfl⟩⟩
   rw [natDegree_mul hd.1.ne_zero hG.1.ne_zero, hd.2, hG.2]
   omega
  ·intro G₁ _ G₂ _ h
   exact mul_left_cancel₀ hd.1.ne_zero h
  ·intro F hF
   obtain ⟨hFm, hFd⟩ := mem_filter.mp hF
   rw [mem_MD] at hFm
   obtain ⟨G, rfl⟩ := hFd
   have hGm : G.Monic := hd.1.of_mul_monic_left hFm.1
   refine ⟨G, ?_, rfl⟩
   rw [mem_MD]
   refine ⟨hGm, ?_⟩
   have hnd := natDegree_mul hd.1.ne_zero hGm.ne_zero
   rw [hd.2, hFm.2] at hnd
   omega
  ·intro G _; rfl
 have hgoal : (∑ k ∈ range (n + 1), ∑ d ∈ MD k, moeb d * (∑ G ∈ MD (n - k), if Q (d * G) then (1 : ℤ) else 0))
   = ∑ k ∈ range (n + 1), ∑ d ∈ MD k, moeb d *
   (∑ F ∈ MD n, if d ∣ F then (if Q F then 1 else 0) else 0) := by
  refine sum_congr rfl fun k hk => sum_congr rfl fun d hd => ?_
  rw [hinner k hk d hd]
 rw [hgoal, ← hswap, hkey]
end Moebius
section Cosets
variable {F : Type*} [Field F] [Fintype F]
noncomputable def cosetSum (n : ℕ) (a : F) : ℤ :=
 ∑ d ∈ MD (F := F) n, if d.eval 0 = a then moeb d else 0
noncomputable def nonZeroSum (n : ℕ) : ℤ :=
 ∑ d ∈ MD (F := F) n, if d.eval 0 = 0 then 0 else moeb d
noncomputable def totalSum (n : ℕ) : ℤ :=
 ∑ d ∈ MD (F := F) n, moeb d
theorem sum_MD_eval (m : ℕ) (b : F) :
  (∑ G ∈ MD m, if G.eval 0 = b then (1 : ℤ) else 0)
   = if m = 0 then (if b = 1 then (1 : ℤ) else 0) else (card F : ℤ) ^ (m - 1) := by
 rcases Nat.eq_zero_or_pos m with rfl | hm
 ·rw [MD_zero, sum_singleton, eval_one, if_pos rfl]
  by_cases hb : (1 : F) = b
  ·rw [if_pos hb, if_pos hb.symm]
  ·rw [if_neg hb, if_neg (Ne.symm hb)]
 ·obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [if_neg (Nat.succ_ne_zero t)]
  have himg : (∑ G ∈ MD (t + 1), if G.eval 0 = b then (1 : ℤ) else 0)
     = ∑ c : Fin (t + 1) → F, if (polyOf (t + 1) c).eval 0 = b then (1 : ℤ) else 0 := by
   rw [MD, sum_image (fun _ _ _ _ h => polyOf_injective (t + 1) h)]
  rw [himg]
  have hev : (∑ c : Fin (t + 1) → F, if (polyOf (t + 1) c).eval 0 = b then (1 : ℤ) else 0)
     = ∑ c : Fin (t + 1) → F, if c 0 = b then (1 : ℤ) else 0 := by
   refine sum_congr rfl fun c _ => ?_
   have hzero : c ⟨0, Nat.succ_pos t⟩ = c 0 := by congr 1
   rw [polyOf_eval_zero (t + 1) (Nat.succ_pos t) c, hzero]
  rw [hev, ← sum_filter]
  have hcard : (∑ _c ∈ univ.filter (fun c : Fin (t + 1) → F => c 0 = b), (1 : ℤ))
     = ((card F : ℤ) ^ t) := by
   rw [sum_const, nsmul_eq_mul, mul_one]
   have hbi : (univ.filter (fun c : Fin (t + 1) → F => c 0 = b)).card
      = (univ : Finset (Fin t → F)).card := by
     refine card_bij (fun c _ => Fin.tail c) ?_ ?_ ?_
     ·intro c _; exact mem_univ _
     ·intro c₁ hc₁ c₂ hc₂ h
      have h1 : c₁ 0 = b := (mem_filter.mp hc₁).2
      have h2 : c₂ 0 = b := (mem_filter.mp hc₂).2
      have h3 : c₁ = Fin.cons b (Fin.tail c₁) := by
        have h0 := Fin.cons_self_tail c₁
        rw [h1] at h0
        exact h0.symm
      have h4 : c₂ = Fin.cons b (Fin.tail c₂) := by
        have h0 := Fin.cons_self_tail c₂
        rw [h2] at h0
        exact h0.symm
      rw [h3, h4, h]
     ·intro c' _
      refine ⟨Fin.cons b c', ?_, ?_⟩
      · rw [mem_filter]
        exact ⟨mem_univ _, by simp⟩
      · ext i; simp
   rw [hbi, card_univ, Fintype.card_fun, Fintype.card_fin]
   push_cast
   rfl
  exact hcard
theorem sum_MD_eval_mul (m : ℕ) (d : Polynomial F) (a : F) (ha : a ≠ 0) :
  (∑ G ∈ MD m, if (d * G).eval 0 = a then (1 : ℤ) else 0)
   = if m = 0 then (if d.eval 0 = a then 1 else 0)
     else if d.eval 0 = 0 then 0 else (card F : ℤ) ^ (m - 1) := by
 rcases Nat.eq_zero_or_pos m with rfl | hm
 ·rw [MD_zero, sum_singleton, mul_one, if_pos rfl]
 ·rw [if_neg (by omega)]
  by_cases hd0 : d.eval 0 = 0
  ·rw [if_pos hd0]
   refine sum_eq_zero fun G _ => ?_
   rw [eval_mul, hd0, zero_mul, if_neg (Ne.symm ha)]
  ·rw [if_neg hd0]
   have hcongr : (∑ G ∈ MD m, if (d * G).eval 0 = a then (1 : ℤ) else 0)
      = ∑ G ∈ MD m, if G.eval 0 = a / d.eval 0 then (1 : ℤ) else 0 := by
     refine sum_congr rfl fun G _ => ?_
     rw [eval_mul]
     have hiff : d.eval 0 * G.eval 0 = a ↔ G.eval 0 = a / d.eval 0 := by
      constructor
      · intro h
        rw [eq_div_iff hd0, mul_comm]
        exact h
      · intro h
        rw [h, mul_div_cancel₀ _ hd0]
     rw [hiff]
   rw [hcongr, sum_MD_eval m (a / d.eval 0), if_neg (by omega)]
theorem cosetSum_recursion (n : ℕ) (hn : 1 ≤ n) (a : F) (ha : a ≠ 0) :
  cosetSum n a + ∑ k ∈ range n, (card F : ℤ) ^ (n - 1 - k) * nonZeroSum (F := F) k = 0 := by
 have hmain := sum_moebius_main n hn (fun F => F.eval 0 = a)
 have hinner : ∀ k ∈ range n, ∀ d ∈ MD (F := F) k,
   moeb d * (∑ G ∈ MD (n - k), if (d * G).eval 0 = a then (1 : ℤ) else 0)
     = (card F : ℤ) ^ (n - 1 - k) * (if d.eval 0 = 0 then 0 else moeb d) := by
  intro k hk d _
  have hk_lt : k < n := mem_range.mp hk
  have hpos : n - k ≠ 0 := by omega
  rw [sum_MD_eval_mul (n - k) d a ha, if_neg hpos]
  by_cases hd0 : d.eval 0 = 0
  ·rw [if_pos hd0, if_pos hd0, mul_zero, mul_zero]
  ·rw [if_neg hd0, if_neg hd0, mul_comm]
   have hexp : n - k - 1 = n - 1 - k := by omega
   rw [hexp]
 have hlast : (∑ d ∈ MD (F := F) n, moeb d * (∑ G ∈ MD (n - n), if (d * G).eval 0 = a then (1 : ℤ) else 0)) = cosetSum n a := by
  refine sum_congr rfl fun d _ => ?_
  rw [Nat.sub_self, sum_MD_eval_mul 0 d a ha, if_pos rfl]
  by_cases h : d.eval 0 = a
  ·rw [if_pos h, if_pos h, mul_one]
  ·rw [if_neg h, if_neg h, mul_zero]
 have hsum : (∑ k ∈ range n, ∑ d ∈ MD k, moeb d * (∑ G ∈ MD (n - k), if (d * G).eval 0 = a then (1 : ℤ) else 0))
   = ∑ k ∈ range n, (card F : ℤ) ^ (n - 1 - k) * nonZeroSum (F := F) k := by
  refine sum_congr rfl fun k hk => ?_
  rw [nonZeroSum, mul_sum]
  refine sum_congr rfl fun d hd => hinner k hk d hd
 rw [sum_range_succ] at hmain
 rw [hlast, hsum] at hmain
 rw [add_comm]
 exact hmain
theorem nonZeroSum_eq_sum_coset (k : ℕ) :
  nonZeroSum (F := F) k = ∑ b ∈ univ.filter (fun b : F => b ≠ 0), cosetSum k b := by
 have hsplit : (∑ b ∈ univ.filter (fun b : F => b ≠ 0), cosetSum k b)
   = ∑ b : F, ∑ d ∈ MD (F := F) k,
      (if b ≠ 0 then (if d.eval 0 = b then moeb d else 0) else 0) := by
  unfold cosetSum
  rw [sum_filter]
  refine sum_congr rfl fun b _ => ?_
  split_ifs
  ·rfl
  ·simp
 unfold nonZeroSum
 rw [hsplit, sum_comm]
 refine sum_congr rfl fun d _ => ?_
 by_cases h0 : d.eval 0 = 0
 ·rw [if_pos h0]
  symm
  refine sum_eq_zero fun b _ => ?_
  by_cases hb : b = 0
  ·rw [hb, if_neg (not_not.mpr rfl)]
  ·rw [if_pos hb, if_neg (by rw [h0]; exact Ne.symm hb)]
 ·rw [if_neg h0]
  rw [sum_eq_single (d.eval 0)]
  ·rw [if_pos h0, if_pos rfl]
  ·intro b _ hb
   rw [if_neg (Ne.symm hb)]
   split_ifs <;> rfl
  ·intro h; exact absurd (mem_univ _) h
theorem nonZeroSum_zero : nonZeroSum (F := F) 0 = 1 := by
 unfold nonZeroSum
 rw [MD_zero, sum_singleton, eval_one, if_neg one_ne_zero]
 exact moeb_one
theorem nonZeroSum_of_coset (k : ℕ) (ih : ∀ b : F, b ≠ 0 → cosetSum k b = -1) :
  nonZeroSum (F := F) k = -((card F : ℤ) - 1) := by
 rw [nonZeroSum_eq_sum_coset]
 have h1 : (∑ b ∈ univ.filter (fun b : F => b ≠ 0), cosetSum k b)
   = ∑ _b ∈ univ.filter (fun b : F => b ≠ 0), (-1 : ℤ) := by
  refine sum_congr rfl fun b hb => ih b (mem_filter.mp hb).2
 rw [h1, sum_const, nsmul_eq_mul]
 have hcard : (univ.filter (fun b : F => b ≠ 0)).card = card F - 1 := by
  have h2 : (univ.filter (fun b : F => b ≠ 0)) = univ.erase 0 := by
   ext b; simp
  rw [h2, card_erase_of_mem (mem_univ (0 : F)), card_univ]
 rw [hcard, Nat.cast_sub (Fintype.card_pos)]
 ring
theorem cosetSum_eq_neg_one : ∀ (n : ℕ), 1 ≤ n → ∀ (a : F), a ≠ 0 → cosetSum n a = -1 := by
 intro n
 induction n using Nat.strong_induction_on with
 | ind n ih =>
  intro hn a ha
  have hrec := cosetSum_recursion n hn a ha
  set q : ℤ := (card F : ℤ)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hsplit : (∑ k ∈ range (m + 1), q ^ (m + 1 - 1 - k) * nonZeroSum (F := F) k)
     = q ^ m + ∑ j ∈ range m, q ^ (m - 1 - j) * nonZeroSum (F := F) (j + 1) := by
   rw [sum_range_succ']
   have h0 : q ^ (m + 1 - 1 - 0) * nonZeroSum (F := F) 0 = q ^ m := by
     rw [Nat.sub_zero, Nat.add_sub_cancel, nonZeroSum_zero, mul_one]
   rw [h0, add_comm, add_right_inj]
   refine sum_congr rfl fun j _ => ?_
   have hexp : m + 1 - 1 - (j + 1) = m - 1 - j := by omega
   rw [hexp]
  have hrest : (∑ j ∈ range m, q ^ (m - 1 - j) * nonZeroSum (F := F) (j + 1))
     = -(q - 1) * ∑ j ∈ range m, q ^ j := by
   have h1 : (∑ j ∈ range m, q ^ (m - 1 - j) * nonZeroSum (F := F) (j + 1))
      = ∑ j ∈ range m, q ^ (m - 1 - j) * (-(q - 1)) := by
     refine sum_congr rfl fun j hj => ?_
     have hj_lt : j < m := mem_range.mp hj
     have hnz : nonZeroSum (F := F) (j + 1) = -(q - 1) :=
      nonZeroSum_of_coset (j + 1) (fun b hb => ih (j + 1) (by omega) (by omega) b hb)
     rw [hnz]
   rw [h1]
   have h2 : (∑ j ∈ range m, q ^ (m - 1 - j) * (-(q - 1)))
      = (-(q - 1)) * ∑ j ∈ range m, q ^ (m - 1 - j) := by
     rw [mul_sum]
     refine sum_congr rfl fun j _ => mul_comm _ _
   rw [h2, sum_range_reflect (fun j => q ^ j) m]
  rw [hsplit, hrest] at hrec
  have hg : (∑ j ∈ range m, q ^ j) * (1 - q) = 1 - q ^ m := geom_sum_mul_neg q m
  linear_combination hrec - hg
theorem totalSum_recursion (n : ℕ) (hn : 1 ≤ n) :
  totalSum (F := F) n + ∑ k ∈ range n, totalSum (F := F) k * (card F : ℤ) ^ (n - k) = 0 := by
 have hmain := sum_moebius_main (F := F) n hn (fun G : Polynomial F => G.eval 0 = G.eval 0)
 have hinner : ∀ k ∈ range (n + 1), ∀ d ∈ MD (F := F) k,
   moeb d * (∑ G ∈ MD (F := F) (n - k), if (d * G).eval 0 = (d * G).eval 0 then (1 : ℤ) else 0)
     = moeb d * (card F : ℤ) ^ (n - k) := by
  intro k _ d _
  have h1 : (∑ G ∈ MD (F := F) (n - k), if (d * G).eval 0 = (d * G).eval 0 then (1 : ℤ) else 0)
     = (MD (F := F) (n - k)).card := by
   simp
  rw [h1, card_MD]
  push_cast
  rfl
 have hsum : (∑ k ∈ range (n + 1), ∑ d ∈ MD (F := F) k, moeb d * (∑ G ∈ MD (F := F) (n - k), if (d * G).eval 0 = (d * G).eval 0 then (1 : ℤ) else 0))
   = ∑ k ∈ range (n + 1), totalSum (F := F) k * (card F : ℤ) ^ (n - k) := by
  refine sum_congr rfl fun k hk => ?_
  rw [sum_congr rfl (fun d hd => hinner k hk d hd), ← sum_mul]
  rfl
 have hgoal : (∑ k ∈ range (n + 1), totalSum (F := F) k * (card F : ℤ) ^ (n - k)) = 0 := by
  rw [← hsum]
  exact hmain
 rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hgoal
 rw [add_comm]
 exact hgoal
theorem totalSum_zero : totalSum (F := F) 0 = 1 := by
 unfold totalSum
 rw [MD_zero, sum_singleton]
 exact moeb_one
theorem totalSum_one : totalSum (F := F) 1 = -(card F : ℤ) := by
 have h := totalSum_recursion (F := F) 1 (by omega)
 rw [sum_range_one, Nat.sub_zero, pow_one, totalSum_zero] at h
 linarith
theorem totalSum_eq_zero (n : ℕ) (hn : 2 ≤ n) : totalSum (F := F) n = 0 := by
 induction n using Nat.strong_induction_on with
 | ind n ih =>
  have hrec := totalSum_recursion (F := F) n (by omega)
  set q : ℤ := (card F : ℤ)
  have hsub : (∑ k ∈ range 2, totalSum (F := F) k * q ^ (n - k))
     = ∑ k ∈ range n, totalSum (F := F) k * q ^ (n - k) := by
   refine sum_subset (by
     intro k hk
     exact mem_range.mpr (by have := mem_range.mp hk; omega)) ?_
   intro k hk hk2
   have hk_lt : k < n := mem_range.mp hk
   have hk_ge : 2 ≤ k := by
     by_contra h
     exact hk2 (mem_range.mpr (by omega))
   rw [ih k hk_lt hk_ge, zero_mul]
  have h2 : (∑ k ∈ range 2, totalSum (F := F) k * q ^ (n - k))
     = totalSum (F := F) 0 * q ^ n + totalSum (F := F) 1 * q ^ (n - 1) := by
   rw [sum_range_succ, sum_range_one, Nat.sub_zero]
  rw [← hsub, h2, totalSum_zero, totalSum_one] at hrec
  have hpow : q * q ^ (n - 1) = q ^ n := by
   have hn1 : n = (n - 1) + 1 := by omega
   conv_rhs => rw [hn1, pow_succ']
  linarith
end Cosets
section Helpers
variable {F : Type*} [Field F] [Fintype F]
theorem dvd_X_pow_one (P : Polynomial F) (e : ℕ) : P ∣ P ^ (e + 1) := by
 rw [pow_succ]
 exact dvd_mul_of_dvd_right (dvd_refl P) (P ^ e)
theorem sum_filter_dvd_MD_eq {m n : ℕ} {P : Polynomial F} (hn : n = m + P.natDegree)
  (hPm : P.Monic) (hP0 : P ≠ 0) (g : Polynomial F → ℤ) :
  (∑ d ∈ (MD n).filter (fun d => P ∣ d), g d) = ∑ e ∈ MD m, g (P * e) := by
 refine (sum_bij (fun e _ => P * e) ?_ ?_ ?_ ?_).symm
 ·intro e he
  rw [mem_MD] at he
  rw [mem_filter, mem_MD]
  refine ⟨⟨hPm.mul he.1, ?_⟩, ⟨e, rfl⟩⟩
  rw [natDegree_mul hP0 he.1.ne_zero, he.2, hn]
  omega
 ·intro e₁ _ e₂ _ h
  exact mul_left_cancel₀ hP0 h
 ·intro d hd
  rw [mem_filter, mem_MD] at hd
  obtain ⟨⟨hdm, hdd⟩, hPd⟩ := hd
  obtain ⟨e, rfl⟩ := hPd
  have hem : e.Monic := hPm.of_mul_monic_left hdm
  refine ⟨e, ?_, rfl⟩
  rw [mem_MD]
  refine ⟨hem, ?_⟩
  have hnd := natDegree_mul hP0 hem.ne_zero
  rw [hdd, hn] at hnd
  omega
 ·intro e _; rfl
theorem sum_MD_filter_bridge_gen (n : ℕ) (Q : Polynomial F → Prop) (f : Polynomial F → ℤ) :
  (∑ d ∈ MD (F := F) n, if Q d then f d else 0)
   = ∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => Q (polyOf n c))
      (decPred _) univ, f (polyOf n c) := by
 rw [MD, sum_image (fun _ _ _ _ hh => polyOf_injective n hh), ← sum_filter]
theorem X_dvd_sub_C_iff (b : F) (J : Polynomial F) : X ∣ J - C b ↔ J.eval 0 = b := by
 rw [X_dvd_iff, coeff_sub, coeff_C_zero, coeff_zero_eq_eval_zero, sub_eq_zero]
end Helpers
section Lambda
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def liou (p : Polynomial F) : ℤ :=
 (-1) ^ (normalizedFactors p).card
theorem liou_mul_irreducible {P g : Polynomial F} (hPi : Irreducible P) (hg : g ≠ 0) :
  liou (P * g) = -liou g := by
 unfold liou
 rw [normalizedFactors_mul hPi.ne_zero hg, normalizedFactors_irreducible hPi]
 simp only [Multiset.card_add, Multiset.card_singleton]
 rw [pow_add, pow_one]
 ring
end Lambda
section SqDiv
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def sqSum (p : Polynomial F) : ℤ :=
 ∑ d ∈ MDle (p.natDegree / 2), if d ^ 2 ∣ p then moeb (p / d ^ 2) else 0
theorem liou_one : liou (F := F) 1 = 1 := by
 unfold liou
 rw [normalizedFactors_one]
 simp
theorem ite_dec {P : Prop} (h1 h2 : Decidable P) (a b : ℤ) :
  @ite ℤ P h1 a b = @ite ℤ P h2 a b := by rw [Subsingleton.elim h1 h2]
theorem sum_MD_eval_dec (m : ℕ) (b : F) :
  (∑ d ∈ MD (F := F) m, if d.eval 0 = b then (1 : ℤ) else 0)
   = if m = 0 then @ite ℤ (b = 1) (propDecidable _) 1 0
     else (card F : ℤ) ^ (m - 1) := by
 have h : (∑ d ∈ MD (F := F) m, if d.eval 0 = b then (1 : ℤ) else 0)
   = ∑ d ∈ MD (F := F) m, @ite ℤ (d.eval 0 = b) (propDecidable _) 1 0 := by
  refine sum_congr rfl fun d _ => ite_dec _ _ _ _
 rw [h]
 exact sum_MD_eval m b
theorem cosetSum_dec (m : ℕ) (b : F) :
  (∑ H ∈ MD (F := F) m, if H.eval 0 = b then moeb H else 0) = cosetSum m b := by
 unfold cosetSum
 refine sum_congr rfl fun H _ => ite_dec _ _ _ _
theorem sqSum_one : sqSum (F := F) 1 = 1 := by
 unfold sqSum
 rw [natDegree_one, MDle_zero, sum_singleton]
 simp [moeb_one]
theorem filter_sq_dvd_mul_irreducible {P p : Polynomial F} (hPi : Irreducible P) (hp : p.Monic)
  (hnd : ¬ P ∣ p) :
  (MDle ((P * p).natDegree / 2)).filter (fun d => d ^ 2 ∣ P * p)
   = (MDle (p.natDegree / 2)).filter (fun d => d ^ 2 ∣ p) := by
 ext d
 constructor
 ·intro hd
  rw [mem_filter, mem_MDle] at hd
  obtain ⟨⟨hdm, hdd⟩, hdvd⟩ := hd
  have hP0 : P ≠ 0 := hPi.ne_zero
  have hd2 : d ^ 2 ∣ p := by
   have hnP : ¬ P ∣ d := by
     intro hPd
     have hP2 : P ^ 2 ∣ d ^ 2 := pow_dvd_pow_of_dvd hPd 2
     have h1 : P ^ 2 ∣ P * p := dvd_trans hP2 hdvd
     obtain ⟨k, hk⟩ := h1
     apply hnd
     refine ⟨k, ?_⟩
     have h2 : P * p = P * (P * k) := by rw [hk]; ring
     exact mul_left_cancel₀ hP0 h2
   have hrel : IsRelPrime d P := (hPi.isRelPrime_iff_not_dvd.mpr hnP).symm
   exact hrel.pow_left.dvd_of_dvd_mul_left hdvd
  have hle : 2 * d.natDegree ≤ p.natDegree := by
   have h1 := natDegree_le_of_dvd hd2 hp.ne_zero
   rwa [natDegree_pow] at h1
  rw [mem_filter, mem_MDle]
  exact ⟨⟨hdm, by omega⟩, hd2⟩
 ·intro hd
  rw [mem_filter, mem_MDle] at hd
  obtain ⟨⟨hdm, hdd⟩, hdvd⟩ := hd
  have hle : 2 * d.natDegree ≤ p.natDegree := by
   have h1 := natDegree_le_of_dvd hdvd hp.ne_zero
   rwa [natDegree_pow] at h1
  rw [mem_filter, mem_MDle]
  refine ⟨⟨hdm, ?_⟩, dvd_mul_of_dvd_right hdvd P⟩
  rw [natDegree_mul hPi.ne_zero hp.ne_zero]
  omega
theorem sqSum_mul_irreducible {P p : Polynomial F} (hPi : Irreducible P) (hPm : P.Monic)
  (hp : p.Monic) (hnd : ¬ P ∣ p) : sqSum (P * p) = -sqSum p := by
 have hP0 : P ≠ 0 := hPi.ne_zero
 unfold sqSum
 rw [← sum_filter, ← sum_filter, filter_sq_dvd_mul_irreducible hPi hp hnd, ← sum_neg_distrib]
 refine sum_congr rfl fun d hd => ?_
 obtain ⟨hdmem, hdvd⟩ := mem_filter.mp hd
 rw [mem_MDle] at hdmem
 obtain ⟨hdm, hdd⟩ := hdmem
 have hd0 : d ≠ 0 := hdm.ne_zero
 have hd2 : d ^ 2 ≠ 0 := by rw [sq]; exact mul_ne_zero hd0 hd0
 have hex : ∃ k, p = d ^ 2 * k := hdvd
 rcases hex with ⟨k, hk⟩
 have hk' : p / d ^ 2 = k := by
  rw [hk, mul_div_cancel_left₀ k hd2]
 have hdiv : P * p / d ^ 2 = P * k := by
  have h1 : P * p = d ^ 2 * (P * k) := by rw [hk]; ring
  rw [h1, mul_div_cancel_left₀ (P * k) hd2]
 rw [hdiv, hk', moeb_mul_irreducible hPi]
 have hnk : ¬ P ∣ k := by
  intro hPk
  apply hnd
  rcases hPk with ⟨l, hl⟩
  refine ⟨d ^ 2 * l, ?_⟩
  rw [hk, hl]
  ring
 rw [if_neg hnk]
theorem sqSum_mul_irreducible_sq {P p : Polynomial F} (hPi : Irreducible P) (hPm : P.Monic)
  (hp : p.Monic) : sqSum (P ^ 2 * p) = sqSum p := by
 have hP0 : P ≠ 0 := hPi.ne_zero
 have hP2 : P ^ 2 ≠ 0 := by rw [sq]; exact mul_ne_zero hP0 hP0
 unfold sqSum
 set N := (P ^ 2 * p).natDegree / 2
 set g : Polynomial F → ℤ := fun d => if d ^ 2 ∣ P ^ 2 * p then moeb (P ^ 2 * p / d ^ 2) else 0
 have hsplit : (∑ d ∈ MDle N, g d)
   = (∑ d ∈ (MDle N).filter (fun d => P ∣ d), g d)
     + (∑ d ∈ (MDle N).filter (fun d => ¬ P ∣ d), g d) :=
  (sum_filter_add_sum_filter_not (MDle N) g (p := fun d => P ∣ d)).symm
 rw [hsplit]
 have hA : (∑ d ∈ (MDle N).filter (fun d => P ∣ d), g d)
   = ∑ e ∈ (MDle (p.natDegree / 2)).filter (fun e => e ^ 2 ∣ p), moeb (p / e ^ 2) := by
  have hfilt : (∑ d ∈ (MDle N).filter (fun d => P ∣ d), g d)
     = ∑ d ∈ (MDle N).filter (fun d => P ∣ d ∧ d ^ 2 ∣ P ^ 2 * p), g d := by
   have hf1 : (∑ d ∈ (MDle N).filter (fun d => P ∣ d), g d)
      = ∑ d ∈ MDle N, if P ∣ d then g d else 0 := sum_filter _ _
   have hf2 : (∑ d ∈ (MDle N).filter (fun d => P ∣ d ∧ d ^ 2 ∣ P ^ 2 * p), g d)
      = ∑ d ∈ MDle N, if P ∣ d ∧ d ^ 2 ∣ P ^ 2 * p then g d else 0 := sum_filter _ _
   rw [hf1, hf2]
   refine sum_congr rfl fun d _ => ?_
   change (if P ∣ d then (if d ^ 2 ∣ P ^ 2 * p then moeb (P ^ 2 * p / d ^ 2) else 0) else 0)
     = (if P ∣ d ∧ d ^ 2 ∣ P ^ 2 * p then
        (if d ^ 2 ∣ P ^ 2 * p then moeb (P ^ 2 * p / d ^ 2) else 0) else 0)
   by_cases h : P ∣ d ∧ d ^ 2 ∣ P ^ 2 * p
   · rw [if_pos h.1, if_pos h, if_pos h.2]
   · rw [if_neg h]
     by_cases h2 : P ∣ d
     ·rw [if_pos h2, if_neg (fun h3 => h ⟨h2, h3⟩)]
     ·rw [if_neg h2]
  rw [hfilt]
  refine (sum_bij (fun e _ => P * e) ?_ ?_ ?_ ?_).symm
  ·intro e he
   obtain ⟨hemem, he2⟩ := mem_filter.mp he
   rw [mem_MDle] at hemem
   obtain ⟨hem, hed⟩ := hemem
   have he0 : e ≠ 0 := hem.ne_zero
   have hle : 2 * e.natDegree ≤ p.natDegree := by
     have h1 := natDegree_le_of_dvd he2 hp.ne_zero
     rwa [natDegree_pow] at h1
   rw [mem_filter, mem_MDle]
   refine ⟨⟨hPm.mul hem, ?_⟩, ⟨⟨e, rfl⟩, ?_⟩⟩
   · have hN : N = (P ^ 2 * p).natDegree / 2 := rfl
     rw [hN, natDegree_mul hP0 he0, natDegree_mul hP2 hp.ne_zero, natDegree_pow]
     omega
   · rw [mul_pow]
     have hex : ∃ c, p = e ^ 2 * c := he2
     rcases hex with ⟨c, hc⟩
     exact ⟨c, by rw [hc]; ring⟩
  ·intro e₁ _ e₂ _ h
   exact mul_left_cancel₀ hP0 h
  ·intro d hd
   obtain ⟨hdmem, ⟨hPd, hd2⟩⟩ := mem_filter.mp hd
   rw [mem_MDle] at hdmem
   obtain ⟨hdm, hdd⟩ := hdmem
   obtain ⟨e, rfl⟩ := hPd
   have hem : e.Monic := hPm.of_mul_monic_left hdm
   have he2 : e ^ 2 ∣ p := by
     rw [mul_pow] at hd2
     exact (mul_dvd_mul_iff_left hP2).mp hd2
   have hle : 2 * e.natDegree ≤ p.natDegree := by
     have h1 := natDegree_le_of_dvd he2 hp.ne_zero
     rwa [natDegree_pow] at h1
   refine ⟨e, ?_, rfl⟩
   rw [mem_filter, mem_MDle]
   exact ⟨⟨hem, by omega⟩, he2⟩
  ·intro e he
   obtain ⟨hemem, he2⟩ := mem_filter.mp he
   rw [mem_MDle] at hemem
   obtain ⟨hem, hed⟩ := hemem
   have hdvd : (P * e) ^ 2 ∣ P ^ 2 * p := by
     rw [mul_pow]
     have hex : ∃ c, p = e ^ 2 * c := he2
     rcases hex with ⟨c, hc⟩
     exact ⟨c, by rw [hc]; ring⟩
   simp only [g]
   rw [if_pos hdvd, mul_pow]
   have he0 : e ≠ 0 := hem.ne_zero
   have he2' : e ^ 2 ≠ 0 := by rw [sq]; exact mul_ne_zero he0 he0
   have hex : ∃ c, p = e ^ 2 * c := he2
   rcases hex with ⟨c, hc⟩
   have hd1 : P ^ 2 * p = (P ^ 2 * e ^ 2) * c := by rw [hc]; ring
   rw [hd1, hc, mul_div_cancel_left₀ c (mul_ne_zero hP2 he2'), mul_div_cancel_left₀ c he2']
 have hB : (∑ d ∈ (MDle N).filter (fun d => ¬ P ∣ d), g d) = 0 := by
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨hdmem, hnd⟩ := mem_filter.mp hd
  rw [mem_MDle] at hdmem
  obtain ⟨hdm, hdd⟩ := hdmem
  have hd0 : d ≠ 0 := hdm.ne_zero
  change (if d ^ 2 ∣ P ^ 2 * p then moeb (P ^ 2 * p / d ^ 2) else 0) = 0
  by_cases hdvd : d ^ 2 ∣ P ^ 2 * p
  ·rw [if_pos hdvd]
   have hrel : IsRelPrime (d ^ 2) (P ^ 2) :=
     ((hPi.isRelPrime_iff_not_dvd.mpr hnd).symm.pow_left).pow_right
   have hd2 : d ^ 2 ∣ p := hrel.dvd_of_dvd_mul_left hdvd
   have hd2' : d ^ 2 ≠ 0 := by rw [sq]; exact mul_ne_zero hd0 hd0
   have hex : ∃ k, p = d ^ 2 * k := hd2
   rcases hex with ⟨k, hk⟩
   have hdiv : P ^ 2 * p / d ^ 2 = P ^ 2 * k := by
     have h1 : P ^ 2 * p = d ^ 2 * (P ^ 2 * k) := by rw [hk]; ring
     rw [h1, mul_div_cancel_left₀ (P ^ 2 * k) hd2']
   rw [hdiv]
   simp only [moeb]
   refine moebius_of_not_squarefree fun hsf => hPi.not_isUnit ?_
   exact hsf P ⟨k, by ring⟩
  ·rw [if_neg hdvd]
 rw [hA, hB, add_zero, sum_filter]
theorem sqSum_eq_liou : ∀ (n : ℕ) (p : Polynomial F), p.Monic → p.natDegree = n →
  sqSum p = liou p := by
 intro n
 induction n using Nat.strong_induction_on with
 | ind n ih =>
  intro p hp hdeg
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  ·have hp1 : p = 1 := eq_one_of_monic_natDegree_zero hp (h0 ▸ hdeg)
   rw [hp1, sqSum_one, liou_one]
  ·obtain ⟨P, hPm, hPi, hPd⟩ := exists_monic_irreducible_dvd hp (by omega)
   obtain ⟨p₁, rfl⟩ := hPd
   have hp₁ : p₁.Monic := hPm.of_mul_monic_left hp
   have hPpos : 1 ≤ P.natDegree := monic_irreducible_natDegree_pos hPi hPm
   have hd₁ : p₁.natDegree < n := by
     rw [← hdeg, natDegree_mul hPi.ne_zero hp₁.ne_zero]
     omega
   by_cases hP1 : P ∣ p₁
   · obtain ⟨p₂, rfl⟩ := hP1
     have hp₂ : p₂.Monic := hPm.of_mul_monic_left hp₁
     have hd₂ : p₂.natDegree < n := by
      rw [← hdeg, natDegree_mul hPi.ne_zero hp₁.ne_zero, natDegree_mul hPi.ne_zero hp₂.ne_zero]
      omega
     have heq : P * (P * p₂) = P ^ 2 * p₂ := by ring
     rw [heq, sqSum_mul_irreducible_sq hPi hPm hp₂]
     have hl : liou (P ^ 2 * p₂) = liou p₂ := by
      have h1 : P ^ 2 * p₂ = P * (P * p₂) := by ring
      rw [h1, liou_mul_irreducible hPi (hPm.mul hp₂).ne_zero, liou_mul_irreducible hPi hp₂.ne_zero]
      ring
     rw [hl, ih p₂.natDegree hd₂ p₂ hp₂ rfl]
   · rw [sqSum_mul_irreducible hPi hPm hp₁ hP1, ih p₁.natDegree hd₁ p₁ hp₁ rfl, liou_mul_irreducible hPi hp₁.ne_zero]
theorem sum_liou_sq_coset (n : ℕ) (b : F) :
  (∑ F ∈ MD n, if F.eval 0 = b then liou F else 0)
   = ∑ j ∈ range (n / 2 + 1), ∑ d ∈ MD j,
      ∑ H ∈ MD (n - 2 * j), if (d ^ 2 * H).eval 0 = b then moeb H else 0 := by
 have h1 : (∑ F ∈ MD n, if F.eval 0 = b then liou F else 0)
   = ∑ F ∈ MD n, ∑ d ∈ MDle (n / 2),
      if d ^ 2 ∣ F then (if F.eval 0 = b then moeb (F / d ^ 2) else 0) else 0 := by
  refine sum_congr rfl fun F hF => ?_
  obtain ⟨hFm, hFd⟩ := mem_MD.mp hF
  have hsq := sqSum_eq_liou n F hFm hFd
  unfold sqSum at hsq
  rw [hFd] at hsq
  rw [← hsq]
  by_cases he : F.eval 0 = b
  ·rw [if_pos he]
   refine sum_congr rfl fun d _ => ?_
   rw [if_pos he]
  ·rw [if_neg he]
   symm
   refine sum_eq_zero fun d _ => ?_
   simp [he]
 rw [h1]
 have h2 : (∑ F ∈ MD n, ∑ d ∈ MDle (n / 2), if d ^ 2 ∣ F then (if F.eval 0 = b then moeb (F / d ^ 2) else 0) else 0)
   = ∑ d ∈ MDle (n / 2), ∑ F ∈ MD n,
      if d ^ 2 ∣ F then (if F.eval 0 = b then moeb (F / d ^ 2) else 0) else 0 :=
  sum_comm
 rw [h2]
 have h3 : (∑ d ∈ MDle (n / 2), ∑ F ∈ MD n, if d ^ 2 ∣ F then (if F.eval 0 = b then moeb (F / d ^ 2) else 0) else 0)
   = ∑ d ∈ MDle (n / 2), ∑ H ∈ MD (n - 2 * d.natDegree),
      if (d ^ 2 * H).eval 0 = b then moeb H else 0 := by
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hdm, hdd⟩ := mem_MDle.mp hd
  have hd0 : d ≠ 0 := hdm.ne_zero
  have hd2 : d ^ 2 ≠ 0 := by rw [sq]; exact mul_ne_zero hd0 hd0
  have hrew : (∑ F ∈ MD n, if d ^ 2 ∣ F then (if F.eval 0 = b then moeb (F / d ^ 2) else 0) else 0)
     = ∑ F ∈ (MD n).filter (fun F => d ^ 2 ∣ F),
        (if F.eval 0 = b then moeb (F / d ^ 2) else 0) := by
   rw [sum_filter]
  rw [hrew]
  have hn : n = (n - 2 * d.natDegree) + (d ^ 2).natDegree := by
   rw [natDegree_pow]
   omega
  rw [sum_filter_dvd_MD_eq hn (hdm.pow 2) hd2 _]
  refine sum_congr rfl fun H _ => ?_
  rw [mul_div_cancel_left₀ H hd2]
 rw [h3, sum_MDle (n / 2)]
 refine sum_congr rfl fun j _ => sum_congr rfl fun d hd => ?_
 rw [(mem_MD.mp hd).2]
theorem sum_liou_sq_total (n : ℕ) :
  (∑ p ∈ MD (F := F) n, liou p)
   = ∑ j ∈ range (n / 2 + 1),
      (card F : ℤ) ^ j * totalSum (F := F) (n - 2 * j) := by
 have h1 : (∑ p ∈ MD (F := F) n, liou p)
   = ∑ p ∈ MD (F := F) n, ∑ d ∈ MDle (F := F) (n / 2),
      if d ^ 2 ∣ p then moeb (p / d ^ 2) else 0 := by
  refine sum_congr rfl fun p hF => ?_
  obtain ⟨hFm, hFd⟩ := mem_MD.mp hF
  have hsq := sqSum_eq_liou n p hFm hFd
  unfold sqSum at hsq
  rw [hFd] at hsq
  exact hsq.symm
 rw [h1]
 have h2 : (∑ p ∈ MD (F := F) n, ∑ d ∈ MDle (F := F) (n / 2), if d ^ 2 ∣ p then moeb (p / d ^ 2) else 0)
   = ∑ d ∈ MDle (F := F) (n / 2), ∑ p ∈ MD (F := F) n,
      if d ^ 2 ∣ p then moeb (p / d ^ 2) else 0 :=
  sum_comm
 rw [h2]
 have h3 : (∑ d ∈ MDle (F := F) (n / 2), ∑ p ∈ MD (F := F) n, if d ^ 2 ∣ p then moeb (p / d ^ 2) else 0)
   = ∑ d ∈ MDle (F := F) (n / 2), totalSum (F := F) (n - 2 * d.natDegree) := by
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hdm, hdd⟩ := mem_MDle.mp hd
  have hd0 : d ≠ 0 := hdm.ne_zero
  have hd2 : d ^ 2 ≠ 0 := by rw [sq]; exact mul_ne_zero hd0 hd0
  have hrew : (∑ p ∈ MD (F := F) n, if d ^ 2 ∣ p then moeb (p / d ^ 2) else 0)
     = ∑ p ∈ (MD (F := F) n).filter (fun p => d ^ 2 ∣ p), moeb (p / d ^ 2) := by
   rw [sum_filter]
  rw [hrew]
  have hn : n = (n - 2 * d.natDegree) + (d ^ 2).natDegree := by
   rw [natDegree_pow]
   omega
  rw [sum_filter_dvd_MD_eq hn (hdm.pow 2) hd2 _]
  have h2' : (∑ e ∈ MD (F := F) (n - 2 * d.natDegree), moeb (d ^ 2 * e / d ^ 2))
     = ∑ e ∈ MD (F := F) (n - 2 * d.natDegree), moeb e := by
   refine sum_congr rfl fun e _ => ?_
   rw [mul_div_cancel_left₀ e hd2]
  rw [h2']
  rfl
 rw [h3, sum_MDle (n / 2)]
 refine sum_congr rfl fun j _ => ?_
 have hc : (∑ d ∈ MD (F := F) j, totalSum (F := F) (n - 2 * d.natDegree))
   = ∑ _d ∈ MD (F := F) j, totalSum (F := F) (n - 2 * j) :=
  sum_congr rfl fun d hd => by rw [(mem_MD.mp hd).2]
 rw [hc, sum_const, nsmul_eq_mul, card_MD]
 push_cast
 rfl
theorem sum_MD_eval_ne_zero (j : ℕ) :
  (∑ d ∈ MD (F := F) j, if d.eval 0 = 0 then (0 : ℤ) else 1)
   = (card F : ℤ) ^ j -
      (if j = 0 then 0 else (card F : ℤ) ^ (j - 1)) := by
 have h : (∑ d ∈ MD (F := F) j, if d.eval 0 = 0 then (0 : ℤ) else 1)
   = (∑ _d ∈ MD (F := F) j, (1 : ℤ)) -
      (∑ d ∈ MD (F := F) j, if d.eval 0 = 0 then 1 else 0) := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d.eval 0 = 0 <;> simp [hd]
 rw [h, sum_const, nsmul_eq_mul, mul_one, card_MD, sum_MD_eval_dec j 0, if_neg (zero_ne_one : (0 : F) ≠ 1)]
 push_cast
 rfl
theorem sum_range_eval_ne_zero (m : ℕ) :
  (∑ j ∈ range (m + 1), ∑ d ∈ MD (F := F) j, if d.eval 0 = 0 then (0 : ℤ) else 1)
   = (card F : ℤ) ^ m := by
 induction m with
 | zero =>
  simp [sum_MD_eval_ne_zero]
 | succ m ih =>
  rw [sum_range_succ, ih, sum_MD_eval_ne_zero (m + 1), if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel]
  ring
theorem sum_MD_eval_sq (j : ℕ) (hj : 1 ≤ j) (b : F) :
  (∑ d ∈ MD (F := F) j, if b = d.eval 0 ^ 2 then (1 : ℤ) else 0)
   = (card F : ℤ) ^ (j - 1) *
      ((univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) := by
 have h1 : (∑ d ∈ MD (F := F) j, if b = d.eval 0 ^ 2 then (1 : ℤ) else 0)
   = ∑ d ∈ MD (F := F) j, ∑ c ∈ univ.filter (fun c : F => c ^ 2 = b),
      (if d.eval 0 = c then (1 : ℤ) else 0) := by
  refine sum_congr rfl fun d _ => ?_
  rw [sum_filter, sum_eq_single (d.eval 0)]
  ·by_cases h : d.eval 0 ^ 2 = b
   · rw [if_pos h, if_pos h.symm, if_pos rfl]
   · rw [if_neg h, if_neg (Ne.symm h)]
  ·intro c _ hc
   simp [hc, hc.symm]
  ·intro h
   exact absurd (mem_univ _) h
 rw [h1, sum_comm]
 have h2 : (∑ c ∈ univ.filter (fun c : F => c ^ 2 = b), ∑ d ∈ MD (F := F) j, (if d.eval 0 = c then (1 : ℤ) else 0))
   = ∑ _c ∈ univ.filter (fun c : F => c ^ 2 = b), (card F : ℤ) ^ (j - 1) := by
  refine sum_congr rfl fun c _ => ?_
  rw [sum_MD_eval_dec j c, if_neg (by omega)]
 rw [h2, sum_const, nsmul_eq_mul]
 ring
theorem sum_sq_mul_coset (m : ℕ) (d : Polynomial F) (b : F) (hb : b ≠ 0) :
  (∑ H ∈ MD m, if (d ^ 2 * H).eval 0 = b then moeb H else 0)
   = if m = 0 then (if b = d.eval 0 ^ 2 then 1 else 0)
     else if d.eval 0 = 0 then 0 else -1 := by
 rcases Nat.eq_zero_or_pos m with rfl | hm
 ·rw [MD_zero, sum_singleton, mul_one, eval_pow, moeb_one, if_pos rfl]
  by_cases h : b = d.eval 0 ^ 2
  ·rw [if_pos h, if_pos h.symm]
  ·rw [if_neg h, if_neg (Ne.symm h)]
 ·rw [if_neg (by omega)]
  by_cases hd0 : d.eval 0 = 0
  ·rw [if_pos hd0]
   refine sum_eq_zero fun H _ => ?_
   rw [eval_mul, eval_pow, hd0, zero_pow (by norm_num), zero_mul, if_neg (Ne.symm hb)]
  ·rw [if_neg hd0]
   have hrew : (∑ H ∈ MD m, if (d ^ 2 * H).eval 0 = b then moeb H else 0)
      = ∑ H ∈ MD m, if H.eval 0 = b / d.eval 0 ^ 2 then moeb H else 0 := by
     refine sum_congr rfl fun H _ => ?_
     rw [eval_mul, eval_pow]
     have hiff : d.eval 0 ^ 2 * H.eval 0 = b ↔ H.eval 0 = b / d.eval 0 ^ 2 := by
      constructor
      · intro h
        rw [eq_div_iff (pow_ne_zero 2 hd0)]
        exact (mul_comm _ _).trans h
      · intro h
        rw [h, mul_div_cancel₀ _ (pow_ne_zero 2 hd0)]
     simp only [hiff]
   rw [hrew]
   have hd2 : d.eval 0 ^ 2 ≠ 0 := pow_ne_zero 2 hd0
   rw [cosetSum_dec m (b / d.eval 0 ^ 2), cosetSum_eq_neg_one m (by omega) _ (div_ne_zero hb hd2)]
theorem liou_coset_even (n : ℕ) (hn : 2 ≤ n) (heven : n % 2 = 0) (b : F) (hb : b ≠ 0) :
  (∑ F ∈ MD n, if F.eval 0 = b then liou F else 0)
   = (card F : ℤ) ^ (n / 2 - 1) *
      (((univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1) := by
 rw [sum_liou_sq_coset n b, sum_range_succ]
 have hinner : ∀ j ∈ range (n / 2),
   (∑ d ∈ MD j, ∑ H ∈ MD (n - 2 * j), if (d ^ 2 * H).eval 0 = b then moeb H else 0)
     = -(∑ d ∈ MD (F := F) j, if d.eval 0 = 0 then (0 : ℤ) else 1) := by
  intro j hj
  have hj_lt : j < n / 2 := mem_range.mp hj
  have hm : n - 2 * j ≠ 0 := by omega
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_sq_mul_coset (n - 2 * j) d b hb, if_neg hm]
  by_cases hd0 : d.eval 0 = 0
  ·rw [if_pos hd0, if_pos hd0]
   ring
  ·rw [if_neg hd0, if_neg hd0]
 have hcongr : (∑ j ∈ range (n / 2), ∑ d ∈ MD (F := F) j, ∑ H ∈ MD (F := F) (n - 2 * j), if (d ^ 2 * H).eval 0 = b then moeb H else 0)
   = ∑ j ∈ range (n / 2),
      -(∑ d ∈ MD (F := F) j, if d.eval 0 = 0 then (0 : ℤ) else 1) :=
  sum_congr rfl hinner
 rw [hcongr, sum_neg_distrib]
 have hsum : (∑ j ∈ range (n / 2), ∑ d ∈ MD (F := F) j, if d.eval 0 = 0 then (0 : ℤ) else 1)
   = (card F : ℤ) ^ (n / 2 - 1) := by
  have h1 : n / 2 = (n / 2 - 1) + 1 := by omega
  rw [h1]
  exact sum_range_eval_ne_zero (n / 2 - 1)
 have hlast : (∑ d ∈ MD (F := F) (n / 2), ∑ H ∈ MD (F := F) (n - 2 * (n / 2)), if (d ^ 2 * H).eval 0 = b then moeb H else 0)
   = (card F : ℤ) ^ (n / 2 - 1) *
      ((univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) := by
  have h2 : n - 2 * (n / 2) = 0 := by omega
  rw [h2]
  have h3 : (∑ d ∈ MD (F := F) (n / 2), ∑ H ∈ MD (F := F) 0, if (d ^ 2 * H).eval 0 = b then moeb H else 0)
     = ∑ d ∈ MD (F := F) (n / 2), if b = d.eval 0 ^ 2 then (1 : ℤ) else 0 := by
   refine sum_congr rfl fun d _ => ?_
   rw [sum_sq_mul_coset 0 d b hb, if_pos rfl]
  rw [h3, sum_MD_eval_sq (n / 2) (by omega) b]
 rw [hsum, hlast]
 ring
theorem liou_total (n : ℕ) :
  (∑ p ∈ MD (F := F) n, liou p)
   = if n % 2 = 0 then (card F : ℤ) ^ (n / 2)
     else -((card F : ℤ) ^ ((n + 1) / 2)) := by
 rw [sum_liou_sq_total n]
 by_cases h : n % 2 = 0
 ·rw [if_pos h, sum_range_succ]
  have hzero : (∑ j ∈ range (n / 2), (card F : ℤ) ^ j * totalSum (F := F) (n - 2 * j)) = 0 := by
   refine sum_eq_zero fun j hj => ?_
   have hj_lt : j < n / 2 := mem_range.mp hj
   have h2 : 2 ≤ n - 2 * j := by omega
   rw [totalSum_eq_zero (F := F) (n - 2 * j) h2, mul_zero]
  rw [hzero, zero_add, show n - 2 * (n / 2) = 0 by omega, totalSum_zero, mul_one]
 ·rw [if_neg h, sum_range_succ]
  have hzero : (∑ j ∈ range (n / 2), (card F : ℤ) ^ j * totalSum (F := F) (n - 2 * j)) = 0 := by
   refine sum_eq_zero fun j hj => ?_
   have hj_lt : j < n / 2 := mem_range.mp hj
   have h2 : 2 ≤ n - 2 * j := by omega
   rw [totalSum_eq_zero (F := F) (n - 2 * j) h2, mul_zero]
  rw [hzero, zero_add, show n - 2 * (n / 2) = 1 by omega, totalSum_one]
  have hexp : (card F : ℤ) ^ (n / 2) * (card F : ℤ)
     = (card F : ℤ) ^ ((n + 1) / 2) := by
   have h1 : (n + 1) / 2 = n / 2 + 1 := by omega
   rw [h1, pow_succ]
  linarith
theorem sqDiv_mul_irreducible_sq {P p₂ : Polynomial F} (hPi : Irreducible P) (hPm : P.Monic)
  (hp₂ : p₂.Monic) (f : Polynomial F → ℤ)
  (hf : ∀ k : Polynomial F, k ≠ 0 → f (P ^ 2 * k) = f k) :
  (∑ d ∈ MDle ((P ^ 2 * p₂).natDegree / 2), if d ^ 2 ∣ P ^ 2 * p₂ then moeb d * f (P ^ 2 * p₂ / d ^ 2) else 0) = 0 := by
 have hP0 : P ≠ 0 := hPi.ne_zero
 set N := (P ^ 2 * p₂).natDegree / 2
 set g : Polynomial F → ℤ := fun d =>
  if d ^ 2 ∣ P ^ 2 * p₂ then moeb d * f (P ^ 2 * p₂ / d ^ 2) else 0
 have hsplit : (∑ d ∈ MDle N, g d)
   = (∑ d ∈ (MDle N).filter (fun d => P ∣ d), g d)
     + (∑ d ∈ (MDle N).filter (fun d => ¬ P ∣ d), g d) :=
  (sum_filter_add_sum_filter_not (MDle N) g (p := fun d => P ∣ d)).symm
 rw [hsplit]
 have hN : N = p₂.natDegree / 2 + P.natDegree := by
  have hdeg : (P ^ 2 * p₂).natDegree = 2 * P.natDegree + p₂.natDegree := by
   rw [natDegree_mul (pow_ne_zero 2 hP0) hp₂.ne_zero, natDegree_pow]
  have hN' : N = (P ^ 2 * p₂).natDegree / 2 := rfl
  rw [hN', hdeg]
  omega
 have hA : (∑ d ∈ (MDle N).filter (fun d => P ∣ d), g d)
   = -(∑ e ∈ (MDle (p₂.natDegree / 2)).filter (fun e => ¬ P ∣ e), (if e ^ 2 ∣ p₂ then moeb e * f (p₂ / e ^ 2) else 0)) := by
  rw [hN, sum_filter_dvd_eq rfl hPm hP0 g, sum_filter, ← sum_neg_distrib]
  refine sum_congr rfl fun e he => ?_
  have he0 : e ≠ 0 := (mem_MDle.mp he).1.ne_zero
  have he2 : (P * e) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hP0 he0)
  have hiff : (P * e) ^ 2 ∣ P ^ 2 * p₂ ↔ e ^ 2 ∣ p₂ := by
   rw [mul_pow]
   exact mul_dvd_mul_iff_left (pow_ne_zero 2 hP0)
  simp only [g]
  by_cases hdvd : e ^ 2 ∣ p₂
  ·rw [if_pos (hiff.mpr hdvd), if_pos hdvd]
   obtain ⟨k, hk⟩ := hdvd
   have hdvd' : e ^ 2 ∣ p₂ := ⟨k, hk⟩
   have he2' : e ^ 2 ≠ 0 := pow_ne_zero 2 he0
   have hk0 : k ≠ 0 := by
     intro h0
     rw [h0, mul_zero] at hk
     exact hp₂.ne_zero hk
   have hdiv : P ^ 2 * p₂ / (P * e) ^ 2 = k := by
     have h1 : P ^ 2 * p₂ = (P * e) ^ 2 * k := by rw [hk]; ring
     rw [h1, mul_div_cancel_left₀ k he2]
   have hk' : p₂ / e ^ 2 = k := by rw [hk, mul_div_cancel_left₀ k he2']
   rw [hdiv, hk', moeb_mul_irreducible hPi]
   by_cases hPe : P ∣ e <;> simp [hPe]
  ·rw [if_neg (mt hiff.mp hdvd), if_neg hdvd]
   simp
 have hB1 : (∑ d ∈ (MDle (p₂.natDegree / 2)).filter (fun d => ¬ P ∣ d), g d)
   = (∑ d ∈ (MDle N).filter (fun d => ¬ P ∣ d), g d) := by
  refine sum_subset (filter_subset_filter _ (MDle_mono (by omega))) ?_
  intro d hd hnot
  obtain ⟨hdmem, hnd⟩ := mem_filter.mp hd
  have hdnot : d ∉ MDle (p₂.natDegree / 2) := fun h =>
   hnot (mem_filter.mpr ⟨h, hnd⟩)
  rw [mem_MDle] at hdmem hdnot
  obtain ⟨hdm, hdd⟩ := hdmem
  have hrel : IsRelPrime (d ^ 2) (P ^ 2) :=
   ((hPi.isRelPrime_iff_not_dvd.mpr hnd).symm.pow_left).pow_right
  simp only [g]
  by_cases hdvd : d ^ 2 ∣ P ^ 2 * p₂
  ·have hd2' : d ^ 2 ∣ p₂ := hrel.dvd_of_dvd_mul_left hdvd
   have hle : 2 * d.natDegree ≤ p₂.natDegree := by
     have h1 := natDegree_le_of_dvd hd2' hp₂.ne_zero
     rwa [natDegree_pow] at h1
   exact absurd ⟨hdm, by omega⟩ hdnot
  ·rw [if_neg hdvd]
 have hB2 : (∑ d ∈ (MDle (p₂.natDegree / 2)).filter (fun d => ¬ P ∣ d), g d)
   = ∑ e ∈ (MDle (p₂.natDegree / 2)).filter (fun e => ¬ P ∣ e),
      (if e ^ 2 ∣ p₂ then moeb e * f (p₂ / e ^ 2) else 0) := by
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hdmem, hnd⟩ := mem_filter.mp hd
  rw [mem_MDle] at hdmem
  obtain ⟨hdm, hdd⟩ := hdmem
  have hd0 : d ≠ 0 := hdm.ne_zero
  have hd2 : d ^ 2 ≠ 0 := by rw [sq]; exact mul_ne_zero hd0 hd0
  have hrel : IsRelPrime (d ^ 2) (P ^ 2) :=
   ((hPi.isRelPrime_iff_not_dvd.mpr hnd).symm.pow_left).pow_right
  have hiff : d ^ 2 ∣ P ^ 2 * p₂ ↔ d ^ 2 ∣ p₂ := by
   constructor
   · intro h; exact hrel.dvd_of_dvd_mul_left h
   · intro h; exact dvd_mul_of_dvd_right h (P ^ 2)
  simp only [g]
  by_cases hdvd : d ^ 2 ∣ p₂
  ·rw [if_pos (hiff.mpr hdvd), if_pos hdvd]
   obtain ⟨k, hk⟩ := hdvd
   have hdvd' : d ^ 2 ∣ p₂ := ⟨k, hk⟩
   have hk0 : k ≠ 0 := by
     intro h0
     rw [h0, mul_zero] at hk
     exact hp₂.ne_zero hk
   have hdiv : P ^ 2 * p₂ / d ^ 2 = P ^ 2 * k := by
     have h1 : P ^ 2 * p₂ = d ^ 2 * (P ^ 2 * k) := by rw [hk]; ring
     rw [h1, mul_div_cancel_left₀ (P ^ 2 * k) hd2]
   have hk' : p₂ / d ^ 2 = k := by rw [hk, mul_div_cancel_left₀ k hd2]
   rw [hdiv, hk', hf k hk0]
  ·rw [if_neg (mt hiff.mp hdvd), if_neg hdvd]
 rw [hA, ← hB1, hB2]
 ring
end SqDiv
section LiouStratum
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def liouTot (m : ℕ) : ℤ :=
 if m % 2 = 0 then (card F : ℤ) ^ (m / 2) else -((card F : ℤ) ^ ((m + 1) / 2))
theorem liou_total_eq (m : ℕ) : (∑ p ∈ MD (F := F) m, liou p) = liouTot (F := F) m := liou_total m
theorem sum_liou_prime_power (P : Polynomial F) (hPm : P.Monic) (hPi : Irreducible P) :
  ∀ (e n : ℕ), e * P.natDegree ≤ n →
   (∑ d ∈ MD (F := F) n, if P ^ e ∣ d then liou d else 0)
     = (-1) ^ e * (∑ g ∈ MD (F := F) (n - e * P.natDegree), liou g) := by
 intro e
 induction e with
 | zero =>
  intro n _
  simp
 | succ e ih =>
  intro n hn
  have hP0 : P ≠ 0 := hPi.ne_zero
  have hrew : (∑ d ∈ MD n, if P ^ (e + 1) ∣ d then liou d else 0)
     = ∑ d ∈ (MD n).filter (fun d => P ∣ d), (if P ^ (e + 1) ∣ d then liou d else 0) := by
   rw [sum_filter]
   refine sum_congr rfl fun d _ => ?_
   by_cases h : P ∣ d
   · rw [if_pos h]
   · rw [if_neg h, if_neg (fun h2 => h (dvd_trans (dvd_X_pow_one P e) h2))]
  rw [hrew]
  have hmul : (e + 1) * P.natDegree = e * P.natDegree + P.natDegree := by ring
  rw [hmul] at hn
  have hn' : n = (n - P.natDegree) + P.natDegree := by omega
  rw [sum_filter_dvd_MD_eq hn' hPm hP0 _]
  have h2 : (∑ g ∈ MD (n - P.natDegree), if P ^ (e + 1) ∣ P * g then liou (P * g) else 0)
     = -(∑ g ∈ MD (n - P.natDegree), if P ^ e ∣ g then liou g else 0) := by
   rw [← sum_neg_distrib]
   refine sum_congr rfl fun g hg => ?_
   have hiff : P ^ (e + 1) ∣ P * g ↔ P ^ e ∣ g := by
     have hpe : P ^ (e + 1) = P * P ^ e := by rw [pow_succ]; ring
     rw [hpe, mul_dvd_mul_iff_left hP0]
   rw [hiff]
   have hg0 : g ≠ 0 := (mem_MD.mp hg).1.ne_zero
   rw [liou_mul_irreducible hPi hg0]
   by_cases h : P ^ e ∣ g <;> simp [h]
  rw [h2, ih (n - P.natDegree) (by omega)]
  have hidx : n - P.natDegree - e * P.natDegree = n - (e + 1) * P.natDegree := by
   rw [hmul]; omega
  rw [hidx, pow_succ]
  ring
theorem sum_liou_prime_power_stratum (P : Polynomial F) (hPm : P.Monic) (hPi : Irreducible P)
  (e n : ℕ) (hn : (e + 1) * P.natDegree ≤ n) :
  (∑ d ∈ MD (F := F) n, if P ^ e ∣ d then liou d else 0)
   - (∑ d ∈ MD (F := F) n, if P ^ (e + 1) ∣ d then liou d else 0)
   = (-1) ^ e * (liouTot (F := F) (n - e * P.natDegree) + liouTot (F := F) (n - (e + 1) * P.natDegree)) := by
 have hmul : (e + 1) * P.natDegree = e * P.natDegree + P.natDegree := by ring
 have hle : e * P.natDegree ≤ n := by rw [hmul] at hn; omega
 rw [sum_liou_prime_power P hPm hPi e n hle, sum_liou_prime_power P hPm hPi (e + 1) n hn, liou_total_eq, liou_total_eq]
 have hidx : n - (e + 1) * P.natDegree = n - P.natDegree - e * P.natDegree := by
  rw [hmul]; omega
 rw [hidx, pow_succ]
 ring
theorem sum_liou_prime_power_stratum_filter (P : Polynomial F) (hPm : P.Monic)
  (hPi : Irreducible P) (e n : ℕ) (hn : (e + 1) * P.natDegree ≤ n) :
  (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ e ∣ polyOf n c)
     (decPred _) univ, liou (polyOf n c))
   - (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ (e + 1) ∣ polyOf n c)
     (decPred _) univ, liou (polyOf n c))
   = (-1) ^ e * (liouTot (F := F) (n - e * P.natDegree) + liouTot (F := F) (n - (e + 1) * P.natDegree)) := by
 rw [← sum_MD_filter_bridge_gen n (fun d : Polynomial F => P ^ e ∣ d) liou, ← sum_MD_filter_bridge_gen n (fun d : Polynomial F => P ^ (e + 1) ∣ d) liou]
 exact sum_liou_prime_power_stratum P hPm hPi e n hn
end LiouStratum
section LinProd
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def linProd (as : List F) : Polynomial F :=
 (as.map (fun a => X - C a)).prod
theorem linProd_cons (a : F) (as : List F) :
  linProd (a :: as) = (X - C a) * linProd as := by
 simp [linProd]
theorem linProd_monic (as : List F) : (linProd as).Monic := by
 induction as with
 | nil => simp [linProd]
 | cons a as ih =>
  rw [linProd_cons]
  exact (monic_X_sub_C a).mul ih
theorem linProd_ne_zero (as : List F) : linProd as ≠ 0 :=
 (linProd_monic as).ne_zero
theorem not_dvd_mul_of_not_dvd (P L g : Polynomial F) (hPi : Irreducible P) (hL : Irreducible L)
  (hPL : ¬ P ∣ L) : ¬ P ∣ L * g ↔ ¬ P ∣ g := by
 constructor
 ·intro h hPg
  exact h (dvd_mul_of_dvd_right hPg L)
 ·intro h hP
  exact h ((hPi.isRelPrime_iff_not_dvd.mpr hPL).dvd_of_dvd_mul_left hP)
theorem linProd_natDegree (as : List F) : (linProd as).natDegree = as.length := by
 induction as with
 | nil => simp [linProd]
 | cons a as ih =>
  rw [linProd_cons, List.length_cons]
  have h1 : (X - C a : Polynomial F) ≠ 0 := (monic_X_sub_C a).ne_zero
  rw [natDegree_mul h1 (linProd_ne_zero as), natDegree_X_sub_C, ih]
  omega
theorem X_sub_C_dvd_iff (a : F) (g : Polynomial F) : (X - C a) ∣ g ↔ g.eval a = 0 := by
 rw [dvd_iff_isRoot, IsRoot.def]
theorem X_sub_C_not_dvd_X_sub_C {a a' : F} (h : a' ≠ a) : ¬ (X - C a') ∣ (X - C a) := by
 rw [X_sub_C_dvd_iff]
 simp [sub_ne_zero.mpr h]
theorem linProd_eval (as : List F) (x : F) :
  (linProd as).eval x = (as.map (fun a => x - a)).prod := by
 induction as with
 | nil => simp [linProd]
 | cons a as ih =>
  rw [linProd_cons, eval_mul, eval_sub, eval_X, eval_C, ih, List.map_cons, List.prod_cons]
theorem linProd_eval_ne_zero {as : List F} {x : F} (h : x ∉ as) :
  (linProd as).eval x ≠ 0 := by
 rw [linProd_eval]
 induction as with
 | nil => simp
 | cons a as ih =>
  rw [List.map_cons, List.prod_cons]
  have hne : x - a ≠ 0 := sub_ne_zero.mpr (fun h' => h (h' ▸ List.mem_cons_self))
  have hrest : (as.map (fun a => x - a)).prod ≠ 0 :=
   ih (fun h' => h (List.mem_cons_of_mem a h'))
  exact mul_ne_zero hne hrest
theorem X_sub_C_not_dvd_linProd {a : F} {as : List F} (h : a ∉ as) :
  ¬ (X - C a) ∣ linProd as := by
 rw [X_sub_C_dvd_iff]
 exact linProd_eval_ne_zero h
end LinProd
section RestrictedCoset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def RS (as : List F) (m : ℕ) (c : F) : ℤ :=
 ∑ G ∈ MD m, if G.eval 0 = c ∧ (∀ a ∈ as, ¬ (X - C a) ∣ G) then moeb G else 0
theorem RS_nil (m : ℕ) (c : F) : RS (F := F) [] m c = cosetSum m c := by
 unfold RS cosetSum
 refine sum_congr rfl fun G _ => ?_
 simp
theorem RS_cons (a : F) (as : List F) (ha0 : a ≠ 0) (ha : a ∉ as) (m : ℕ) (hm : 1 ≤ m)
  (c : F) :
  RS (a :: as) m c = RS as m c + RS (a :: as) (m - 1) (c / (-a)) := by
 set L : Polynomial F := X - C a
 have hLm : L.Monic := monic_X_sub_C a
 have hLi : Irreducible L := irreducible_X_sub_C a
 have hL0 : L ≠ 0 := hLi.ne_zero
 have hnd : L.natDegree = 1 := natDegree_X_sub_C a
 have hne : -a ≠ 0 := neg_ne_zero.mpr ha0
 set A : Polynomial F → Prop := fun G => G.eval 0 = c ∧ (∀ a' ∈ as, ¬ (X - C a') ∣ G)
 have hRSas : RS (F := F) as m c = ∑ G ∈ MD m, if A G then moeb G else 0 := by
  unfold RS
  rfl
 have hRScons : RS (F := F) (a :: as) m c =
   ∑ G ∈ MD m, if A G ∧ ¬ L ∣ G then moeb G else 0 := by
  unfold RS
  refine sum_congr rfl fun G _ => ?_
  have heq : (G.eval 0 = c ∧ (∀ a' ∈ a :: as, ¬ (X - C a') ∣ G)) ↔ (A G ∧ ¬ L ∣ G) := by
   simp only [A, L, List.forall_mem_cons]
   constructor
   · rintro ⟨h1, h2, h3⟩
     exact ⟨⟨h1, h3⟩, h2⟩
   · rintro ⟨⟨h1, h3⟩, h2⟩
     exact ⟨h1, h2, h3⟩
  by_cases h : G.eval 0 = c ∧ (∀ a' ∈ a :: as, ¬ (X - C a') ∣ G)
  ·rw [if_pos h, if_pos (heq.mp h)]
  ·rw [if_neg h, if_neg (mt heq.mpr h)]
 have hsplit : RS (F := F) as m c = RS (a :: as) m c +
   ∑ G ∈ MD m, if A G ∧ L ∣ G then moeb G else 0 := by
  rw [hRSas, hRScons, ← sum_add_distrib]
  refine sum_congr rfl fun G _ => ?_
  by_cases hA : A G <;> by_cases hL : L ∣ G <;> simp [hA, hL]
 have hre : (∑ G ∈ MD m, if A G ∧ L ∣ G then moeb G else 0)
   = -(RS (F := F) (a :: as) (m - 1) (c / (-a))) := by
  have h1 : (∑ G ∈ MD m, if A G ∧ L ∣ G then moeb G else 0)
     = ∑ G ∈ ((MD m).filter (fun G => L ∣ G)).filter A, moeb G := by
   rw [← sum_filter]
   congr 1
   apply ext
   intro G
   simp only [mem_filter]
   constructor
   · rintro ⟨h1, h2, h3⟩
     exact ⟨⟨h1, h3⟩, h2⟩
   · rintro ⟨⟨h1, h3⟩, h2⟩
     exact ⟨h1, h2, h3⟩
  rw [h1, sum_filter]
  have hn : m = (m - 1) + L.natDegree := by rw [hnd]; omega
  rw [sum_filter_dvd_MD_eq hn hLm hL0 (fun G => if A G then moeb G else 0)]
  have hpt : ∀ H : Polynomial F, (if A (L * H) then moeb (L * H) else 0)
     = -(if H.eval 0 = c / (-a) ∧ (∀ a' ∈ a :: as, ¬ (X - C a') ∣ H) then moeb H else 0) := by
   intro H
   have hAiff : A (L * H) ↔ (H.eval 0 = c / (-a) ∧ ∀ a' ∈ as, ¬ (X - C a') ∣ H) := by
     simp only [A]
     constructor
     ·rintro ⟨he, h1⟩
      refine ⟨?_, fun a' ha' => ?_⟩
      · rw [eval_mul, eval_sub, eval_X, eval_C, zero_sub] at he
        rw [eq_div_iff hne]
        linear_combination he
      · have hne' : a' ≠ a := fun h => ha (h ▸ ha')
        exact (not_dvd_mul_of_not_dvd (X - C a') L H (irreducible_X_sub_C a') hLi
          (X_sub_C_not_dvd_X_sub_C hne')).mp (h1 a' ha')
     ·rintro ⟨he, h1⟩
      refine ⟨?_, fun a' ha' => ?_⟩
      · rw [eval_mul, eval_sub, eval_X, eval_C, zero_sub, he]
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hne]
      · have hne' : a' ≠ a := fun h => ha (h ▸ ha')
        exact (not_dvd_mul_of_not_dvd (X - C a') L H (irreducible_X_sub_C a') hLi
          (X_sub_C_not_dvd_X_sub_C hne')).mpr (h1 a' ha')
   by_cases hL : L ∣ H
   · have hnotB : ¬ (H.eval 0 = c / (-a) ∧ (∀ a' ∈ a :: as, ¬ (X - C a') ∣ H)) :=
      fun ⟨_, h2⟩ => h2 a List.mem_cons_self hL
     have hLHS : (if A (L * H) then moeb (L * H) else 0) = 0 := by
      rw [moeb_mul_irreducible hLi]
      by_cases hA' : A (L * H) <;> simp [hA', hL]
     rw [hLHS, if_neg hnotB]
     ring
   · by_cases hA' : A (L * H)
     ·have hB' : H.eval 0 = c / (-a) ∧ (∀ a' ∈ a :: as, ¬ (X - C a') ∣ H) := by
        have hB := hAiff.mp hA'
        refine ⟨hB.1, ?_⟩
        intro a' ha'
        rcases List.mem_cons.mp ha' with hEq | hmem
        · rw [hEq]; exact hL
        · exact hB.2 a' hmem
      rw [if_pos hA', if_pos hB', moeb_mul_irreducible hLi, if_neg hL]
     ·have hnotB : ¬ (H.eval 0 = c / (-a) ∧ (∀ a' ∈ a :: as, ¬ (X - C a') ∣ H)) := by
        rintro ⟨h1, h2⟩
        apply hA'
        exact hAiff.mpr ⟨h1, fun a' ha' => h2 a' (List.mem_cons_of_mem a ha')⟩
      rw [if_neg hA', if_neg hnotB]
      ring
  simp_rw [hpt]
  unfold RS
  rw [sum_neg_distrib]
 linear_combination -hsplit - hre
end RestrictedCoset
section NoDecEq
variable {F : Type*} [Field F] [Fintype F]
theorem sum_MD_eq_sum_polyOf (j : ℕ) (g : Polynomial F → ℤ) :
  (∑ d ∈ MD j, g d) = ∑ c : Fin j → F, g (polyOf j c) := by
 rw [MD, sum_image (fun _ _ _ _ hh => polyOf_injective j hh)]
end NoDecEq
section InvSieve
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
/-- The inverse Moebius-Liouville sieve mass `∑_{d² ∣ p} μ(d) λ(p / d²)`. -/
noncomputable def invSum (p : Polynomial F) : ℤ :=
 ∑ d ∈ MDle (p.natDegree / 2), if d ^ 2 ∣ p then moeb d * liou (p / d ^ 2) else 0
theorem invSum_one : invSum (F := F) 1 = 1 := by
 unfold invSum
 rw [natDegree_one, MDle_zero, sum_singleton]
 simp [moeb_one, liou_one]
theorem invSum_mul_irreducible {P p₁ : Polynomial F} (hPi : Irreducible P) (hPm : P.Monic)
  (hp₁ : p₁.Monic) (hnd : ¬ P ∣ p₁) : invSum (P * p₁) = -invSum p₁ := by
 unfold invSum
 rw [← sum_filter, ← sum_filter, filter_sq_dvd_mul_irreducible hPi hp₁ hnd, ← sum_neg_distrib]
 refine sum_congr rfl fun d hd => ?_
 obtain ⟨hdmem, hdvd⟩ := mem_filter.mp hd
 rw [mem_MDle] at hdmem
 obtain ⟨hdm, hdd⟩ := hdmem
 have hd0 : d ≠ 0 := hdm.ne_zero
 have hd2 : d ^ 2 ≠ 0 := by rw [sq]; exact mul_ne_zero hd0 hd0
 obtain ⟨k, hk⟩ := hdvd
 have hdvd' : d ^ 2 ∣ p₁ := ⟨k, hk⟩
 have hk' : p₁ / d ^ 2 = k := by rw [hk, mul_div_cancel_left₀ k hd2]
 have hdiv : P * p₁ / d ^ 2 = P * k := by
  have h1 : P * p₁ = d ^ 2 * (P * k) := by rw [hk]; ring
  rw [h1, mul_div_cancel_left₀ (P * k) hd2]
 have hk0 : k ≠ 0 := by
  intro h0
  rw [h0, mul_zero] at hk
  exact hp₁.ne_zero hk
 rw [hdiv, hk', liou_mul_irreducible hPi hk0]
 ring
theorem invSum_mul_irreducible_sq {P p₂ : Polynomial F} (hPi : Irreducible P) (hPm : P.Monic)
  (hp₂ : p₂.Monic) : invSum (P ^ 2 * p₂) = 0 := by
 unfold invSum
 refine sqDiv_mul_irreducible_sq hPi hPm hp₂ liou (fun k hk => ?_)
 have h1 : P ^ 2 * k = P * (P * k) := by ring
 rw [h1, liou_mul_irreducible hPi (mul_ne_zero hPi.ne_zero hk), liou_mul_irreducible hPi hk]
 ring
theorem invSum_eq_moeb : ∀ (n : ℕ) (p : Polynomial F), p.Monic → p.natDegree = n →
  invSum p = moeb p := by
 intro n
 induction n using Nat.strong_induction_on with
 | ind n ih =>
  intro p hp hdeg
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  ·have hp1 : p = 1 := eq_one_of_monic_natDegree_zero hp (h0 ▸ hdeg)
   rw [hp1, invSum_one, moeb_one]
  ·obtain ⟨P, hPm, hPi, hPd⟩ := exists_monic_irreducible_dvd hp (by omega)
   obtain ⟨p₁, rfl⟩ := hPd
   have hp₁ : p₁.Monic := hPm.of_mul_monic_left hp
   have hPpos : 1 ≤ P.natDegree := monic_irreducible_natDegree_pos hPi hPm
   have hd₁ : p₁.natDegree < n := by
     rw [← hdeg, natDegree_mul hPi.ne_zero hp₁.ne_zero]
     omega
   by_cases hP1 : P ∣ p₁
   · obtain ⟨p₂, rfl⟩ := hP1
     have hp₂ : p₂.Monic := hPm.of_mul_monic_left hp₁
     have hd₂ : p₂.natDegree < n := by
      rw [← hdeg, natDegree_mul hPi.ne_zero hp₁.ne_zero, natDegree_mul hPi.ne_zero hp₂.ne_zero]
      omega
     have heq : P * (P * p₂) = P ^ 2 * p₂ := by ring
     rw [heq, invSum_mul_irreducible_sq hPi hPm hp₂]
     have hm : moeb (P ^ 2 * p₂) = 0 := by
      refine moebius_of_not_squarefree fun hsf => hPi.not_isUnit ?_
      exact hsf P ⟨p₂, by ring⟩
     rw [hm]
   · rw [invSum_mul_irreducible hPi hPm hp₁ hP1, ih p₁.natDegree hd₁ p₁ hp₁ rfl, moeb_mul_irreducible hPi, if_neg hP1]
end InvSieve
section CntG
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
/-- The alternating-monomial count attached to a list of linear factors. -/
noncomputable def cntG (as : List F) (m : ℕ) (c : F) : ℤ :=
 ∑ e ∈ (univ : Finset (Fin as.length → Fin (m + 1))),
  if (∑ i : Fin as.length, (e i : ℕ)) = m ∧
    c = ∏ i : Fin as.length, (-(as.get i)) ^ (e i : ℕ)
  then 1 else 0
theorem RS_zero' (as : List F) (c : F) : RS (F := F) as 0 c = if c = 1 then 1 else 0 := by
 unfold RS
 rw [MD_zero, sum_singleton]
 have hne : ∀ a : F, ¬ (X - C a) ∣ (1 : Polynomial F) := by
  intro a h
  have h1 := (X_sub_C_dvd_iff a 1).mp h
  rw [eval_one] at h1
  exact one_ne_zero h1
 by_cases hc : c = 1
 ·have hcond : (1 : Polynomial F).eval 0 = c ∧
     (∀ a ∈ as, ¬ (X - C a) ∣ (1 : Polynomial F)) :=
   ⟨by rw [eval_one]; exact hc.symm, fun a _ => hne a⟩
  rw [if_pos hcond, if_pos hc, moeb_one]
 ·have hnot : ¬ ((1 : Polynomial F).eval 0 = c ∧ (∀ a ∈ as, ¬ (X - C a) ∣ (1 : Polynomial F))) := by
   rintro ⟨h1, _⟩
   rw [eval_one] at h1
   exact hc h1.symm
  rw [if_neg hnot, if_neg hc]
theorem cntG_nil (m : ℕ) (c : F) : cntG (F := F) [] m c = if m = 0 ∧ c = 1 then 1 else 0 := by
 unfold cntG
 simp only [List.length_nil]
 have hu : (univ : Finset (Fin 0 → Fin (m + 1))) = {Fin.elim0} := by
  ext e
  simp only [mem_univ, mem_singleton, true_iff]
  funext i
  exact i.elim0
 rw [hu, sum_singleton]
 simp [eq_comm]
theorem cntG_zero (as : List F) (c : F) : cntG (F := F) as 0 c = if c = 1 then 1 else 0 := by
 unfold cntG
 have hu : (univ : Finset (Fin as.length → Fin 1)) = {fun _ => 0} := by
  ext e
  simp only [mem_univ, mem_singleton, true_iff]
  funext i
  exact Fin.eq_zero (e i)
 rw [hu, sum_singleton]
 simp
theorem cntG_cons (a : F) (as : List F) (ha0 : a ≠ 0) (m : ℕ) (c : F) :
  cntG (a :: as) (m + 1) c = cntG as (m + 1) c + cntG (a :: as) m (c / (-a)) := by
 set n := as.length
 set φ : (Fin (n + 1) → Fin (m + 2)) → ℤ := fun e =>
  if (∑ i : Fin (n + 1), (e i : ℕ)) = m + 1 ∧
    c = ∏ i : Fin (n + 1), (-((a :: as).get i)) ^ (e i : ℕ) then 1 else 0
 set ψ : (Fin n → Fin (m + 2)) → ℤ := fun e =>
  if (∑ i : Fin n, (e i : ℕ)) = m + 1 ∧
    c = ∏ i : Fin n, (-(as.get i)) ^ (e i : ℕ) then 1 else 0
 set χ : (Fin (n + 1) → Fin (m + 1)) → ℤ := fun e =>
  if (∑ i : Fin (n + 1), (e i : ℕ)) = m ∧
    c / (-a) = ∏ i : Fin (n + 1), (-((a :: as).get i)) ^ (e i : ℕ) then 1 else 0
 have hA : (∑ e : Fin (n + 1) → Fin (m + 2), φ e)
   = (∑ e' : Fin n → Fin (m + 2), φ (Fin.cons 0 e'))
     + (∑ i : Fin (m + 1), ∑ e' : Fin n → Fin (m + 2), φ (Fin.cons i.succ e')) := by
  have h1 : (∑ e : Fin (n + 1) → Fin (m + 2), φ e)
     = ∑ p : Fin (m + 2) × (Fin n → Fin (m + 2)), φ (Fin.cons p.1 p.2) := by
   symm
   refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Fin (m + 2)))
     (fun p => φ (Fin.cons p.1 p.2)) φ ?_
   intro p
   rfl
  rw [h1, Fintype.sum_prod_type, Fin.sum_univ_succ]
 have hB : (∑ e' : Fin n → Fin (m + 2), φ (Fin.cons 0 e')) = ∑ e' : Fin n → Fin (m + 2), ψ e' := by
  refine sum_congr rfl fun e' _ => ?_
  have hsum : (∑ i : Fin (n + 1), ((Fin.cons 0 e' : Fin (n + 1) → Fin (m + 2)) i : ℕ))
     = ∑ i : Fin n, (e' i : ℕ) := by
   rw [Fin.sum_univ_succ]
   simp
  have hprod : (∏ i : Fin (n + 1), (-((a :: as).get i)) ^ ((Fin.cons 0 e' : Fin (n + 1) → Fin (m + 2)) i : ℕ))
     = ∏ i : Fin n, (-(as.get i)) ^ (e' i : ℕ) := by
   rw [Fin.prod_univ_succ]
   simp
  simp only [φ, ψ, hsum, hprod]
 have hC : (∑ i : Fin (m + 1), ∑ e' : Fin n → Fin (m + 2), φ (Fin.cons i.succ e'))
   = ∑ e'' : Fin (n + 1) → Fin (m + 1), χ e'' := by
  have hprod_eq : (∑ i : Fin (m + 1), ∑ e' : Fin n → Fin (m + 2), φ (Fin.cons i.succ e'))
     = ∑ p : Fin (m + 1) × (Fin n → Fin (m + 2)), φ (Fin.cons p.1.succ p.2) := by
   rw [Fintype.sum_prod_type]
  rw [hprod_eq]
  set S := (univ : Finset (Fin (m + 1) × (Fin n → Fin (m + 2)))).filter
   (fun p => ∀ j : Fin n, (p.2 j : ℕ) ≤ m)
  have hS : (∑ p : Fin (m + 1) × (Fin n → Fin (m + 2)), φ (Fin.cons p.1.succ p.2))
     = ∑ p ∈ S, φ (Fin.cons p.1.succ p.2) := by
   symm
   refine sum_subset (filter_subset _ _) ?_
   intro p _ hnot
   simp only [S, mem_filter, mem_univ, true_and] at hnot
   have hnz : (∑ i : Fin (n + 1), ((Fin.cons p.1.succ p.2 : Fin (n + 1) → Fin (m + 2)) i : ℕ)) ≠ m + 1 := by
     intro heq
     have heq' : (p.1 : ℕ) + 1 + ∑ j : Fin n, (p.2 j : ℕ) = m + 1 := by
      have h := heq
      rw [Fin.sum_univ_succ] at h
      simpa [add_assoc] using h
     have hge : m + 1 ≤ ∑ j : Fin n, (p.2 j : ℕ) := by
      obtain ⟨j, hj⟩ := not_forall.mp hnot
      have h1 : m + 1 ≤ (p.2 j : ℕ) := by omega
      exact le_trans h1 (single_le_sum (f := fun j : Fin n => (p.2 j : ℕ))
        (fun _ _ => Nat.zero_le _) (mem_univ j))
     omega
   simp only [φ]
   rw [if_neg]
   intro h
   exact hnz h.1
  rw [hS]
  refine sum_bij (fun p hp => Fin.cons p.1 (fun j => ⟨(p.2 j : ℕ), Nat.lt_succ_of_le ((mem_filter.mp hp).2 j)⟩)) ?_ ?_ ?_ ?_
  ·intro p _
   exact mem_univ _
  ·intro p₁ _ p₂ _ h
   have h1 : p₁.1 = p₂.1 := by
     have := congr_arg (fun e : Fin (n + 1) → Fin (m + 1) => e 0) h
     simpa using this
   have h2 : p₁.2 = p₂.2 := by
     funext j
     have := congr_arg (fun e : Fin (n + 1) → Fin (m + 1) => (e j.succ : ℕ)) h
     exact Fin.ext (by simpa using this)
   exact Prod.ext h1 h2
  ·intro e'' _
   refine ⟨(e'' 0, fun j => Fin.castSucc (e'' j.succ)), ?_, ?_⟩
   · simp only [S, mem_filter, mem_univ, true_and]
     intro j
     exact Nat.le_of_lt_succ (e'' j.succ).isLt
   · have ht : (fun j : Fin n => (⟨(Fin.castSucc (e'' j.succ) : ℕ), Nat.lt_succ_of_le (Nat.le_of_lt_succ (e'' j.succ).isLt)⟩ : Fin (m + 1)))
        = fun j : Fin n => e'' j.succ := by
      funext j
      exact Fin.ext (by simp)
     rw [ht]
     exact Fin.cons_self_tail e''
  ·intro p hp
   set gg : Fin (n + 1) → Fin (m + 1) := Fin.cons p.1 (fun j => ⟨(p.2 j : ℕ), Nat.lt_succ_of_le ((mem_filter.mp hp).2 j)⟩)
   have hsum1 : (∑ i : Fin (n + 1), ((Fin.cons p.1.succ p.2 : Fin (n + 1) → Fin (m + 2)) i : ℕ))
      = (p.1 : ℕ) + 1 + ∑ j : Fin n, (p.2 j : ℕ) := by
     rw [Fin.sum_univ_succ]
     simp [add_assoc]
   have hsum2 : (∑ i : Fin (n + 1), (gg i : ℕ)) = (p.1 : ℕ) + ∑ j : Fin n, (p.2 j : ℕ) := by
     rw [Fin.sum_univ_succ]
     simp [gg]
   have hprod1 : (∏ i : Fin (n + 1), (-((a :: as).get i)) ^ ((Fin.cons p.1.succ p.2 : Fin (n + 1) → Fin (m + 2)) i : ℕ))
      = (-a) * ∏ i : Fin (n + 1), (-((a :: as).get i)) ^ (gg i : ℕ) := by
     have hl : (∏ i : Fin (n + 1), (-((a :: as).get i)) ^ ((Fin.cons p.1.succ p.2 : Fin (n + 1) → Fin (m + 2)) i : ℕ))
        = (-a) ^ ((p.1 : ℕ) + 1) * ∏ j : Fin n, (-(as.get j)) ^ (p.2 j : ℕ) := by
      rw [Fin.prod_univ_succ]
      simp
     have hr : (∏ i : Fin (n + 1), (-((a :: as).get i)) ^ (gg i : ℕ))
        = (-a) ^ (p.1 : ℕ) * ∏ j : Fin n, (-(as.get j)) ^ (p.2 j : ℕ) := by
      rw [Fin.prod_univ_succ]
      simp [gg]
     rw [hl, hr, pow_succ]
     ring
   simp only [φ, χ, hsum1, hsum2, hprod1]
   have hne : -a ≠ 0 := neg_ne_zero.mpr ha0
   have hkey1 : ∀ X : F, -a * X / -a = X := fun X => mul_div_cancel_left₀ X hne
   have hkey2 : ∀ X : F, -a * (X / -a) = X := fun X => by
     rw [mul_comm]; exact div_mul_cancel₀ X hne
   by_cases h1 : (p.1 : ℕ) + 1 + ∑ j : Fin n, (p.2 j : ℕ) = m + 1
   · by_cases h2 : c = (-a) * ∏ i : Fin (n + 1), (-((a :: as).get i)) ^ (gg i : ℕ)
     ·rw [if_pos ⟨h1, h2⟩, if_pos]
      refine ⟨by omega, ?_⟩
      rw [h2, hkey1]
     ·rw [if_neg (fun h => h2 h.2), if_neg]
      intro h
      apply h2
      rw [← h.2]
      exact (hkey2 c).symm
   · rw [if_neg (fun h => h1 h.1), if_neg]
     intro h
     omega
 have hL : cntG (F := F) (a :: as) (m + 1) c = ∑ e : Fin (n + 1) → Fin (m + 2), φ e := rfl
 have hM : cntG (F := F) as (m + 1) c = ∑ e' : Fin n → Fin (m + 2), ψ e' := rfl
 have hR : cntG (F := F) (a :: as) m (c / (-a)) = ∑ e'' : Fin (n + 1) → Fin (m + 1), χ e'' := rfl
 rw [hL, hM, hR, hA, hB, hC]
theorem closed_gen : ∀ (as : List F), as.Nodup → (∀ a ∈ as, a ≠ 0) →
  ∀ (m : ℕ) (c : F), c ≠ 0 → 1 ≤ m →
   RS as m c = cntG as m c - ((m + as.length - 1).choose as.length : ℤ) := by
 intro as
 induction as with
 | nil =>
  intro _ _ m c hc hm
  rw [List.length_nil, Nat.choose_zero_right, RS_nil, cosetSum_eq_neg_one m hm c hc, cntG_nil]
  have h0 : ¬(m = 0 ∧ c = 1) := fun h => by omega
  rw [if_neg h0]
  ring
 | cons a as ih =>
  intro hnd hne
  have ha0 : a ≠ 0 := hne a List.mem_cons_self
  have ha : a ∉ as := (List.nodup_cons.mp hnd).1
  have hnd' : as.Nodup := (List.nodup_cons.mp hnd).2
  have hne' : ∀ a' ∈ as, a' ≠ 0 := fun a' h => hne a' (List.mem_cons_of_mem a h)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ihm =>
   intro c hc hm
   have hrec : RS (a :: as) m c = RS as m c + RS (a :: as) (m - 1) (c / (-a)) :=
     RS_cons a as ha0 ha m hm c
   have hcnt : cntG (a :: as) m c = cntG as m c + cntG (a :: as) (m - 1) (c / (-a)) := by
     have h := cntG_cons a as ha0 (m - 1) c
     have hm' : m - 1 + 1 = m := by omega
     rw [hm'] at h
     exact h
   have hc' : c / (-a) ≠ 0 := div_ne_zero hc (neg_ne_zero.mpr ha0)
   obtain rfl | hm2 := Nat.eq_or_lt_of_le hm
   · rw [hrec, hcnt, ih hnd' hne' 1 c hc (le_refl 1), RS_zero', cntG_zero]
     simp only [List.length_cons]
     have hch1 : ((1 + as.length - 1).choose as.length : ℤ) = 1 := by
      have : 1 + as.length - 1 = as.length := by omega
      rw [this, Nat.choose_self]; norm_num
     have hch2 : ((1 + (as.length + 1) - 1).choose (as.length + 1) : ℤ) = 1 := by
      have : 1 + (as.length + 1) - 1 = as.length + 1 := by omega
      rw [this, Nat.choose_self]; norm_num
     rw [hch1, hch2]
     ring
   · rw [hrec, hcnt, ih hnd' hne' m c hc hm, ihm (m - 1) (by omega) (c / (-a)) hc' (by omega)]
     simp only [List.length_cons]
     have h1 : m - 1 + (as.length + 1) - 1 = m + as.length - 1 := by omega
     have h2 : m + (as.length + 1) - 1 = m + as.length := by omega
     rw [h1, h2]
     have hpas : ((m + as.length).choose (as.length + 1) : ℤ)
        = ((m + as.length - 1).choose as.length : ℤ)
          + ((m + as.length - 1).choose (as.length + 1) : ℤ) := by
      have h := Nat.choose_succ_succ (m + as.length - 1) as.length
      have h3 : (m + as.length - 1).succ = m + as.length := by omega
      have h4 : as.length.succ = as.length + 1 := by omega
      rw [h3, h4] at h
      rw [h, Nat.cast_add]
     linarith
theorem closed_gen_zero (as : List F) (c : F) (hr : 1 ≤ as.length) :
  RS as 0 c = cntG as 0 c - ((0 + as.length - 1).choose as.length : ℤ) := by
 rw [RS_zero', cntG_zero]
 have hch : (0 + as.length - 1).choose as.length = 0 :=
  Nat.choose_eq_zero_of_lt (by omega)
 rw [hch, Nat.cast_zero]
 ring
end CntG
section SqRoots
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem two_ne_zero_of_ringChar (h : ringChar F ≠ 2) : (2 : F) ≠ 0 := by
 intro h0
 have hdvd : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h0
 obtain ⟨k, hk⟩ := hdvd
 have hne1 : ringChar F ≠ 1 := CharP.char_ne_one F (ringChar F)
 have hcases : ringChar F = 0 ∨ ringChar F = 1 ∨ ringChar F = 2 ∨ 3 ≤ ringChar F := by omega
 rcases hcases with hc | hc | hc | hc
 ·rw [hc] at hk; omega
 ·exact hne1 hc
 ·exact h hc
 ·have hk' : ringChar F * k = 2 := hk.symm
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  ·simp at hk'
  ·have h3 : 3 ≤ ringChar F * k := Nat.mul_le_mul hc (Nat.succ_le_of_lt hkpos)
   omega
theorem neg_eq_self_of_char2 (h : CharP F 2) (x : F) : -x = x := by
 haveI : CharP F 2 := h
 have h2 : (2 : F) = 0 := (CharP.cast_eq_zero_iff F 2 2).mpr ⟨1, rfl⟩
 have hx : x + x = 0 := by
  calc x + x = (2 : F) * x := by ring
   _ = 0 := by rw [h2, zero_mul]
 exact neg_eq_of_add_eq_zero_left hx
theorem card_sq_roots_char2 (h : CharP F 2) (b : F) :
  (univ.filter (fun c : F => c ^ 2 = b)).card = 1 := by
 have hinj : Function.Injective (fun c : F => c ^ 2) := by
  intro c₁ c₂ h12
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h12 with h1 | h2
  ·exact h1
  ·rw [neg_eq_self_of_char2 h c₂] at h2
   exact h2
 have hbij : Function.Bijective (fun c : F => c ^ 2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨hinj, rfl⟩
 obtain ⟨c₀, hc₀⟩ := hbij.2 b
 rw [card_eq_one]
 refine ⟨c₀, ?_⟩
 ext c
 simp only [mem_filter, mem_univ, true_and, mem_singleton]
 constructor
 ·intro hc
  exact hinj (hc.trans hc₀.symm)
 ·intro hc
  rw [hc]
  exact hc₀
theorem card_sq_roots_odd (h : ringChar F ≠ 2) (b : F) (hb : b ≠ 0) :
  (univ.filter (fun c : F => c ^ 2 = b)).card = 0 ∨
   (univ.filter (fun c : F => c ^ 2 = b)).card = 2 := by
 by_cases hne : (univ.filter (fun c : F => c ^ 2 = b)).Nonempty
 ·right
  obtain ⟨c₀, hc₀⟩ := hne
  have hc₀b : c₀ ^ 2 = b := (mem_filter.mp hc₀).2
  have hpair : univ.filter (fun c : F => c ^ 2 = b) = {c₀, -c₀} := by
   ext c
   simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
   constructor
   · intro hc
     rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hc.trans hc₀b.symm) with h1 | h2
     ·exact Or.inl h1
     ·exact Or.inr h2
   · rintro (rfl | rfl)
     ·exact hc₀b
     ·rw [neg_sq]; exact hc₀b
  have hc0 : c₀ ≠ 0 := by
   intro h0
   rw [h0, zero_pow (by norm_num)] at hc₀b
   exact hb hc₀b.symm
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar h
  have hne' : c₀ ≠ -c₀ := by
   intro heq
   have hx : c₀ + c₀ = 0 := by
     calc c₀ + c₀ = c₀ + -c₀ := by rw [← heq]
      _ = 0 := by ring
   have h2c : (2 : F) * c₀ = 0 := by linear_combination hx
   rcases mul_eq_zero.mp h2c with h20 | h00
   · exact h2 h20
   · exact hc0 h00
  rw [hpair, card_pair hne']
 ·left
  rw [not_nonempty_iff_eq_empty] at hne
  rw [hne, card_empty]
theorem sq_roots_odd_sq (h : ringChar F ≠ 2) (b : F) (hb : b ≠ 0) :
  (((univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1) ^ 2 = 1 := by
 rcases card_sq_roots_odd h b hb with h0 | h2
 ·rw [h0]; norm_num
 ·rw [h2]; norm_num
end SqRoots
section Variance
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem liou_variance_even (k : ℕ) (hk : 2 ≤ k) (heven : k % 2 = 0) :
  (∑ b ∈ univ.filter (fun b : F => b ≠ 0), (∑ J ∈ MD k, if J.eval 0 = b then liou J else 0) ^ 2)
   = (card F : ℤ) ^ (k - 2) *
     (∑ b ∈ univ.filter (fun b : F => b ≠ 0), (((univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1) ^ 2) := by
 rw [mul_sum]
 refine sum_congr rfl fun b hb => ?_
 have hb0 : b ≠ 0 := (mem_filter.mp hb).2
 rw [liou_coset_even k hk heven b hb0]
 have hexp : ((card F : ℤ) ^ (k / 2 - 1)) ^ 2 = (card F : ℤ) ^ (k - 2) := by
  rw [← pow_mul]; congr 1; omega
 linear_combination ((((univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1) ^ 2) * hexp
theorem liou_variance_char2 (h : CharP F 2) (k : ℕ) (hk : 2 ≤ k) (heven : k % 2 = 0) :
  (∀ b : F, b ≠ 0 → (∑ J ∈ MD k, if J.eval 0 = b then liou J else 0) = 0) ∧
   (∑ b ∈ univ.filter (fun b : F => b ≠ 0), (∑ J ∈ MD k, if J.eval 0 = b then liou J else 0) ^ 2) = 0 := by
 have h1 : ∀ b : F, b ≠ 0 → (∑ J ∈ MD k, if J.eval 0 = b then liou J else 0) = 0 := by
  intro b hb
  rw [liou_coset_even k hk heven b hb, card_sq_roots_char2 h b]
  norm_num
 refine ⟨h1, ?_⟩
 refine sum_eq_zero fun b hb => ?_
 rw [h1 b (mem_filter.mp hb).2]
 ring
theorem liou_variance_odd (h : ringChar F ≠ 2) (k : ℕ) (hk : 2 ≤ k) (heven : k % 2 = 0) :
  (∀ b : F, b ≠ 0 → (((univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1) ^ 2 = 1) ∧
   (∑ b ∈ univ.filter (fun b : F => b ≠ 0), (∑ J ∈ MD k, if J.eval 0 = b then liou J else 0) ^ 2) =
     ((card F : ℤ) - 1) * (card F : ℤ) ^ (k - 2) := by
 refine ⟨fun b hb => sq_roots_odd_sq h b hb, ?_⟩
 rw [liou_variance_even k hk heven]
 have hsum : (∑ b ∈ univ.filter (fun b : F => b ≠ 0), (((univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1) ^ 2)
   = (card F : ℤ) - 1 := by
  have h1 : (∑ b ∈ univ.filter (fun b : F => b ≠ 0), (((univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1) ^ 2)
     = ∑ _b ∈ univ.filter (fun b : F => b ≠ 0), (1 : ℤ) := by
   refine sum_congr rfl fun b hb => sq_roots_odd_sq h b (mem_filter.mp hb).2
  rw [h1, sum_const, nsmul_eq_mul, mul_one]
  have hcard : (univ.filter (fun b : F => b ≠ 0)).card = card F - 1 := by
   have h2 : (univ.filter (fun b : F => b ≠ 0)) = univ.erase 0 := by
     ext b; simp
   rw [h2, card_erase_of_mem (mem_univ (0 : F)), card_univ]
  rw [hcard, Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos)]
  simp
 rw [hsum]
 ring
end Variance
section SqFree
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
/-- The square-divisor Moebius mass `∑_{d² ∣ p} μ(d)`. -/
noncomputable def sq2 (p : Polynomial F) : ℤ :=
 ∑ d ∈ MDle (p.natDegree / 2), if d ^ 2 ∣ p then moeb d else 0
theorem sq2_one : sq2 (F := F) 1 = 1 := by
 unfold sq2
 rw [natDegree_one, MDle_zero, sum_singleton]
 simp [moeb_one]
theorem sq2_mul_irreducible {P p₁ : Polynomial F} (hPi : Irreducible P) (hp₁ : p₁.Monic)
  (hnd : ¬ P ∣ p₁) : sq2 (P * p₁) = sq2 p₁ := by
 unfold sq2
 rw [← sum_filter, ← sum_filter, filter_sq_dvd_mul_irreducible hPi hp₁ hnd]
theorem sq2_mul_irreducible_sq {P p₂ : Polynomial F} (hPi : Irreducible P) (hPm : P.Monic)
  (hp₂ : p₂.Monic) : sq2 (P ^ 2 * p₂) = 0 := by
 unfold sq2
 have h := sqDiv_mul_irreducible_sq hPi hPm hp₂ (fun _ => 1) (fun _ _ => rfl)
 simp only [mul_one] at h
 exact h
/-- **Square-divisor indicator**: `∑_{d² ∣ p} μ(d)` is `1` for squarefree `p` and `0` otherwise. -/
theorem sq2_eq_squarefree : ∀ (n : ℕ) (p : Polynomial F), p.Monic → p.natDegree = n →
  sq2 p = if Squarefree p then 1 else 0 := by
 intro n
 induction n using Nat.strong_induction_on with
 | ind n ih =>
  intro p hp hdeg
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  ·have hp1 : p = 1 := eq_one_of_monic_natDegree_zero hp (h0 ▸ hdeg)
   rw [hp1, sq2_one]
   have hsf : Squarefree (1 : Polynomial F) := by
     intro x hx
     exact isUnit_of_dvd_one (dvd_trans (dvd_mul_right x x) hx)
   rw [if_pos hsf]
  ·obtain ⟨P, hPm, hPi, hPd⟩ := exists_monic_irreducible_dvd hp (by omega)
   obtain ⟨p₁, rfl⟩ := hPd
   have hp₁ : p₁.Monic := hPm.of_mul_monic_left hp
   have hPpos : 1 ≤ P.natDegree := monic_irreducible_natDegree_pos hPi hPm
   have hd₁ : p₁.natDegree < n := by
     rw [← hdeg, natDegree_mul hPi.ne_zero hp₁.ne_zero]
     omega
   by_cases hP1 : P ∣ p₁
   · obtain ⟨p₂, rfl⟩ := hP1
     have heq : P * (P * p₂) = P ^ 2 * p₂ := by ring
     rw [heq, sq2_mul_irreducible_sq hPi hPm (hPm.of_mul_monic_left hp₁)]
     have hnsf : ¬ Squarefree (P ^ 2 * p₂) := by
      intro hsf
      exact hPi.not_isUnit (hsf P ⟨p₂, by ring⟩)
     rw [if_neg hnsf]
   · rw [sq2_mul_irreducible hPi hp₁ hP1, ih p₁.natDegree hd₁ p₁ hp₁ rfl]
     have hsfiff : Squarefree (P * p₁) ↔ Squarefree p₁ := by
      rw [squarefree_mul_iff]
      exact ⟨fun h => h.2.2, fun h => ⟨(hPi.isRelPrime_iff_not_dvd.mpr hP1), hPi.squarefree, h⟩⟩
     by_cases hsf : Squarefree p₁
     ·rw [if_pos (hsfiff.mpr hsf), if_pos hsf]
     ·rw [if_neg (mt hsfiff.mp hsf), if_neg hsf]
theorem sum_moeb_sq_eval (j : ℕ) (hj : 1 ≤ j) (b : F) (hb : b ≠ 0) :
  (∑ d ∈ MD j, if b = d.eval 0 ^ 2 then moeb d else 0)
   = -(((univ.filter (fun c : F => c ^ 2 = b)).card : ℤ)) := by
 have h1 : (∑ d ∈ MD j, if b = d.eval 0 ^ 2 then moeb d else 0)
   = ∑ d ∈ MD j, ∑ c ∈ univ.filter (fun c : F => c ^ 2 = b),
      (if d.eval 0 = c then moeb d else 0) := by
  refine sum_congr rfl fun d _ => ?_
  rw [sum_filter, sum_eq_single (d.eval 0)]
  ·by_cases h : d.eval 0 ^ 2 = b
   · rw [if_pos h, if_pos h.symm, if_pos rfl]
   · rw [if_neg h, if_neg (Ne.symm h)]
  ·intro c _ hc
   simp [hc, hc.symm]
  ·intro h
   exact absurd (mem_univ _) h
 rw [h1, sum_comm]
 have h2 : (∑ c ∈ univ.filter (fun c : F => c ^ 2 = b), ∑ d ∈ MD j, (if d.eval 0 = c then moeb d else 0))
   = ∑ _c ∈ univ.filter (fun c : F => c ^ 2 = b), (-1 : ℤ) := by
  refine sum_congr rfl fun c hc => ?_
  have hc0 : c ≠ 0 := by
   intro h0
   have hcb : c ^ 2 = b := (mem_filter.mp hc).2
   rw [h0, zero_pow (by norm_num)] at hcb
   exact hb hcb.symm
  rw [cosetSum_dec j c, cosetSum_eq_neg_one j hj c hc0]
 rw [h2, sum_const, nsmul_eq_mul]
 ring
theorem sqfree_coset_count (n : ℕ) (hn : 1 ≤ n) (b : F) (hb : b ≠ 0) :
  (∑ Fp ∈ MD n, if Fp.eval 0 = b ∧ Squarefree Fp then (1 : ℤ) else 0)
   = (card F : ℤ) ^ (n - 1) -
     ((card F : ℤ) - 1) *
      (∑ j ∈ Ico 1 ((n + 1) / 2), (card F : ℤ) ^ (n - 2 * j - 1)) -
     (if n % 2 = 0 then ((univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) else 0) := by
 have h1 : (∑ Fp ∈ MD n, if Fp.eval 0 = b ∧ Squarefree Fp then (1 : ℤ) else 0)
   = ∑ Fp ∈ MD n, ∑ d ∈ MDle (n / 2),
      if d ^ 2 ∣ Fp then (if Fp.eval 0 = b then moeb d else 0) else 0 := by
  refine sum_congr rfl fun Fp hFp => ?_
  obtain ⟨hFm, hFd⟩ := mem_MD.mp hFp
  have hsq := sq2_eq_squarefree n Fp hFm hFd
  unfold sq2 at hsq
  rw [hFd] at hsq
  by_cases he : Fp.eval 0 = b
  ·have hcg : (∑ d ∈ MDle (n / 2), if d ^ 2 ∣ Fp then (if Fp.eval 0 = b then moeb d else 0) else 0)
      = ∑ d ∈ MDle (n / 2), if d ^ 2 ∣ Fp then moeb d else 0 :=
     sum_congr rfl fun d _ => by rw [if_pos he]
   rw [hcg, hsq]
   by_cases hsf : Squarefree Fp
   · rw [if_pos ⟨he, hsf⟩, if_pos hsf]
   · rw [if_neg (fun h => hsf h.2), if_neg hsf]
  ·rw [if_neg (fun h => he h.1)]
   symm
   refine sum_eq_zero fun d _ => by simp [he]
 rw [h1, sum_comm]
 have h3 : (∑ d ∈ MDle (n / 2), ∑ Fp ∈ MD n, if d ^ 2 ∣ Fp then (if Fp.eval 0 = b then moeb d else 0) else 0)
   = ∑ j ∈ range (n / 2 + 1), ∑ d ∈ MD j,
      moeb d * (∑ H ∈ MD (n - 2 * j), if (d ^ 2 * H).eval 0 = b then (1 : ℤ) else 0) := by
  have hA : (∑ d ∈ MDle (n / 2), ∑ Fp ∈ MD n, if d ^ 2 ∣ Fp then (if Fp.eval 0 = b then moeb d else 0) else 0)
     = ∑ d ∈ MDle (n / 2), moeb d *
        (∑ H ∈ MD (n - 2 * d.natDegree), if (d ^ 2 * H).eval 0 = b then (1 : ℤ) else 0) := by
   refine sum_congr rfl fun d hd => ?_
   obtain ⟨hdm, hdd⟩ := mem_MDle.mp hd
   have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hdm.ne_zero
   have hrew : (∑ Fp ∈ MD n, if d ^ 2 ∣ Fp then (if Fp.eval 0 = b then moeb d else 0) else 0)
      = ∑ Fp ∈ (MD n).filter (fun Fp => d ^ 2 ∣ Fp),
          (if Fp.eval 0 = b then moeb d else 0) := by rw [sum_filter]
   have hn' : n = (n - 2 * d.natDegree) + (d ^ 2).natDegree := by
     rw [natDegree_pow]; omega
   rw [hrew, sum_filter_dvd_MD_eq hn' (hdm.pow 2) hd2 _, mul_sum]
   refine sum_congr rfl fun H _ => ?_
   by_cases h : (d ^ 2 * H).eval 0 = b <;> simp [h]
  rw [hA, sum_MDle (n / 2)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun d hd => ?_
  rw [(mem_MD.mp hd).2]
 rw [h3]
 have hinner : ∀ j ∈ range (n / 2 + 1), ∀ d ∈ MD j,
   (∑ H ∈ MD (n - 2 * j), if (d ^ 2 * H).eval 0 = b then (1 : ℤ) else 0)
     = if n - 2 * j = 0 then (if b = d.eval 0 ^ 2 then 1 else 0)
      else if d.eval 0 = 0 then 0 else (card F : ℤ) ^ (n - 2 * j - 1) := by
  intro j _ d _
  have h := sum_MD_eval_mul (n - 2 * j) (d ^ 2) b hb
  have hev : (d ^ 2).eval 0 = d.eval 0 ^ 2 := by rw [eval_pow]
  rw [hev] at h
  have hconv : (∑ H ∈ MD (n - 2 * j), if (d ^ 2 * H).eval 0 = b then (1 : ℤ) else 0)
     = ∑ G ∈ MD (n - 2 * j),
        @ite ℤ ((d ^ 2 * G).eval 0 = b) (propDecidable _) 1 0 := by
   refine sum_congr rfl fun H _ => ite_dec _ _ _ _
  rw [hconv]
  by_cases hm : n - 2 * j = 0
  ·rw [if_pos hm] at h; rw [if_pos hm]
   by_cases h1 : d.eval 0 ^ 2 = b
   · rw [if_pos h1] at h; rw [if_pos h1.symm]; exact h
   · rw [if_neg h1] at h; rw [if_neg (Ne.symm h1)]; exact h
  ·rw [if_neg hm] at h; rw [if_neg hm]
   by_cases hd0 : d.eval 0 = 0
   · rw [hd0, zero_pow (by norm_num), if_pos rfl] at h; rw [if_pos hd0]; exact h
   · rw [if_neg (pow_ne_zero 2 hd0)] at h; rw [if_neg hd0]; exact h
 have hterm : ∀ j : ℕ, (∑ d ∈ MD (F := F) j, moeb d * (if n - 2 * j = 0 then (if b = d.eval 0 ^ 2 then (1 : ℤ) else 0) else if d.eval 0 = 0 then 0 else (card F : ℤ) ^ (n - 2 * j - 1)))
   = if n - 2 * j = 0 then (∑ d ∈ MD (F := F) j, if b = d.eval 0 ^ 2 then moeb d else 0)
     else (card F : ℤ) ^ (n - 2 * j - 1) * nonZeroSum (F := F) j := by
  intro j
  by_cases hm : n - 2 * j = 0
  ·simp only [hm, ↓reduceIte]
   refine sum_congr rfl fun d _ => ?_
   by_cases h : b = d.eval 0 ^ 2 <;> simp [h]
  ·simp only [hm, ↓reduceIte]
   unfold nonZeroSum
   rw [mul_sum]
   refine sum_congr rfl fun d _ => ?_
   by_cases hd0 : d.eval 0 = 0
   · simp [hd0]
   · simp [hd0, mul_comm]
 have h5 : (∑ j ∈ range (n / 2 + 1), ∑ d ∈ MD j, moeb d * (∑ H ∈ MD (n - 2 * j), if (d ^ 2 * H).eval 0 = b then (1 : ℤ) else 0))
   = (∑ j ∈ range ((n + 1) / 2), (card F : ℤ) ^ (n - 2 * j - 1) * nonZeroSum (F := F) j)
     + (if n % 2 = 0 then
        (∑ d ∈ MD (n / 2), if b = d.eval 0 ^ 2 then moeb d else 0) else 0) := by
  have hcongr : (∑ j ∈ range (n / 2 + 1), ∑ d ∈ MD j, moeb d * (∑ H ∈ MD (n - 2 * j), if (d ^ 2 * H).eval 0 = b then (1 : ℤ) else 0))
     = ∑ j ∈ range (n / 2 + 1),
      if n - 2 * j = 0 then (∑ d ∈ MD (F := F) j, if b = d.eval 0 ^ 2 then moeb d else 0)
      else (card F : ℤ) ^ (n - 2 * j - 1) * nonZeroSum (F := F) j := by
   refine sum_congr rfl fun j hj => ?_
   rw [← hterm j]
   refine sum_congr rfl fun d hd => by rw [hinner j hj d hd]
  rw [hcongr]
  by_cases hpar : n % 2 = 0
  ·rw [if_pos hpar]
   have hq : (n + 1) / 2 = n / 2 := by omega
   have hz : n - 2 * (n / 2) = 0 := by omega
   rw [hq, sum_range_succ, if_pos hz]
   refine congrArg₂ (· + ·) ?_ rfl
   refine sum_congr rfl fun j hj => ?_
   have hnz : n - 2 * j ≠ 0 := by have := mem_range.mp hj; omega
   rw [if_neg hnz]
  ·rw [if_neg hpar]
   have hq : (n + 1) / 2 = n / 2 + 1 := by omega
   have hz : n - 2 * (n / 2) ≠ 0 := by omega
   rw [hq, sum_range_succ, sum_range_succ, if_neg hz, add_zero]
   refine congrArg₂ (· + ·) ?_ rfl
   refine sum_congr rfl fun j hj => ?_
   have hnz : n - 2 * j ≠ 0 := by have := mem_range.mp hj; omega
   rw [if_neg hnz]
 rw [h5]
 have hfirst : (∑ j ∈ range ((n + 1) / 2), (card F : ℤ) ^ (n - 2 * j - 1) * nonZeroSum (F := F) j)
   = (card F : ℤ) ^ (n - 1) -
     ((card F : ℤ) - 1) *
      (∑ j ∈ Ico 1 ((n + 1) / 2), (card F : ℤ) ^ (n - 2 * j - 1)) := by
  have hsucc : (n + 1) / 2 = ((n + 1) / 2 - 1) + 1 := by omega
  conv_lhs => rw [hsucc]
  rw [sum_range_succ']
  have h0 : (card F : ℤ) ^ (n - 2 * 0 - 1) * nonZeroSum (F := F) 0
     = (card F : ℤ) ^ (n - 1) := by
   rw [nonZeroSum_zero, mul_one]; simp
  rw [h0]
  have hIco : (∑ j ∈ Ico 1 ((n + 1) / 2), (card F : ℤ) ^ (n - 2 * j - 1))
     = ∑ k ∈ range ((n + 1) / 2 - 1),
        (card F : ℤ) ^ (n - 2 * (k + 1) - 1) := by
   rw [sum_Ico_eq_sum_range]
   refine sum_congr rfl fun k _ => by congr 1; omega
  rw [hIco, mul_sum]
  have hsum : (∑ k ∈ range ((n + 1) / 2 - 1), (card F : ℤ) ^ (n - 2 * (k + 1) - 1) * nonZeroSum (F := F) (k + 1))
     = ∑ k ∈ range ((n + 1) / 2 - 1),
      -(((card F : ℤ) - 1) * (card F : ℤ) ^ (n - 2 * (k + 1) - 1)) := by
   refine sum_congr rfl fun k _ => ?_
   have hnz : nonZeroSum (F := F) (k + 1) = -((card F : ℤ) - 1) :=
     nonZeroSum_of_coset (k + 1) (fun c hc => cosetSum_eq_neg_one (k + 1) (by omega) c hc)
   rw [hnz]; ring
  rw [hsum, sum_neg_distrib]; ring
 have hlast : (if n % 2 = 0 then
     (∑ d ∈ MD (F := F) (n / 2), if b = d.eval 0 ^ 2 then moeb d else 0) else 0)
   = -(if n % 2 = 0 then
      ((univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) else 0) := by
  by_cases hpar : n % 2 = 0
  ·simp only [hpar, ↓reduceIte]
   have hpos : 1 ≤ n / 2 := by omega
   rw [sum_moeb_sq_eval (n / 2) hpos b hb]
  ·simp only [hpar, ↓reduceIte, neg_zero]
 rw [hfirst, hlast]
 ring
end SqFree
section GenPP
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem sum_liou_prime_power_tot (P : Polynomial F) (hPm : P.Monic) (hPi : Irreducible P)
  (e n : ℕ) (hn : e * P.natDegree ≤ n) :
  (∑ d ∈ MD n, if P ^ e ∣ d then liou d else 0)
   = (-1) ^ e * liouTot (F := F) (n - e * P.natDegree) := by
 rw [sum_liou_prime_power P hPm hPi e n hn, liou_total_eq]
theorem sum_liou_prime_power_tot_filter (P : Polynomial F) (hPm : P.Monic) (hPi : Irreducible P)
  (e n : ℕ) (hn : e * P.natDegree ≤ n) :
  (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ e ∣ polyOf n c)
     (decPred _) univ, liou (polyOf n c))
   = (-1) ^ e * liouTot (F := F) (n - e * P.natDegree) := by
 rw [← sum_MD_filter_bridge_gen n (fun d : Polynomial F => P ^ e ∣ d) liou]
 exact sum_liou_prime_power_tot P hPm hPi e n hn
end GenPP
section MixedDirect
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem X_sub_C_dvd_linProd {a : F} {as : List F} (h : a ∈ as) :
  (X - C a) ∣ linProd as := by
 induction as with
 | nil => cases h
 | cons a' as ih =>
  rw [linProd_cons]
  rcases List.mem_cons.mp h with rfl | hmem
  ·exact dvd_mul_right _ _
  ·exact dvd_mul_of_dvd_right (ih hmem) _
theorem moeb_linProd_mul (as : List F) (hnodup : as.Nodup) (J : Polynomial F)
  (hJ : ∀ a ∈ as, ¬ (X - C a) ∣ J) :
  moeb (linProd as * J) = (-1) ^ as.length * moeb J := by
 induction as with
 | nil =>
  simp [linProd]
 | cons a as ih =>
  have ha : a ∉ as := (List.nodup_cons.mp hnodup).1
  have hnd' : as.Nodup := (List.nodup_cons.mp hnodup).2
  have hJ' : ∀ a' ∈ as, ¬ (X - C a') ∣ J := fun a' h => hJ a' (List.mem_cons_of_mem a h)
  have hna : ¬ (X - C a) ∣ J := hJ a List.mem_cons_self
  have hrew : linProd (a :: as) * J = (X - C a) * (linProd as * J) := by
   rw [linProd_cons]; ring
  rw [hrew, moeb_mul_irreducible (irreducible_X_sub_C a)]
  have hndv : ¬ (X - C a) ∣ linProd as * J := by
   intro h
   rw [X_sub_C_dvd_iff, eval_mul] at h
   rcases mul_eq_zero.mp h with h1 | h2
   · exact linProd_eval_ne_zero ha h1
   · exact hna ((X_sub_C_dvd_iff a J).mpr h2)
  rw [if_neg hndv, ih hnd' hJ', List.length_cons, pow_succ]
  ring
theorem mixed_list_direct (as : List F) (hnodup : as.Nodup) (hne : ∀ a ∈ as, a ≠ 0)
  (n : ℕ) (hn : as.length + 1 ≤ n) (b : F) (hb : b ≠ 0) :
  (∑ d ∈ MD n, if X ^ 2 * linProd as ∣ d - C b * X * linProd as then moeb d else 0)
   = (-1) ^ (as.length + 1) *
     (∑ J ∈ MD (n - 1 - as.length), if J.eval 0 = b then
      (if (∀ a ∈ as, ¬ (X - C a) ∣ J) then moeb J else 0) else 0) := by
 set L := linProd as
 have hL0 : L.eval 0 ≠ 0 := linProd_eval_ne_zero (fun h => hne 0 h rfl)
 have hXbL : ¬ (X : Polynomial F) ∣ C b * L := by
  rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_mul, eval_C]
  exact mul_ne_zero hb hL0
 have hkey : ∀ d : Polynomial F, X ^ 2 * L ∣ d - C b * X * L → X ∣ d := by
  intro d h
  have h1 : X ∣ X ^ 2 * L := by
   have hx : X ^ 2 * L = X * (X * L) := by ring
   rw [hx]; exact dvd_mul_right X (X * L)
  have h3 : X ∣ C b * X * L := by
   have hx : C b * X * L = X * (C b * L) := by ring
   rw [hx]; exact dvd_mul_right X (C b * L)
  obtain ⟨k, hk⟩ := dvd_trans h1 h
  obtain ⟨l, hl⟩ := h3
  refine ⟨k + l, ?_⟩
  calc d = (d - C b * X * L) + C b * X * L := by ring
   _ = X * k + X * l := by rw [hk, hl]
   _ = X * (k + l) := by ring
 have hA : (∑ d ∈ MD n, if X ^ 2 * L ∣ d - C b * X * L then moeb d else 0)
   = ∑ d ∈ (MD n).filter (fun d => X ∣ d),
      (if X ^ 2 * L ∣ d - C b * X * L then moeb d else 0) := by
  rw [sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : X ∣ d
  ·rw [if_pos h]
  ·rw [if_neg h, if_neg (mt (hkey d) h)]
 have hn1 : n = (n - 1) + (X : Polynomial F).natDegree := by rw [natDegree_X]; omega
 rw [hA, sum_filter_dvd_MD_eq hn1 monic_X X_ne_zero _]
 have hB : (∑ G ∈ MD (n - 1), if X ^ 2 * L ∣ X * G - C b * X * L then moeb (X * G) else 0)
   = -(∑ G ∈ MD (n - 1), if X * L ∣ G - C b * L then moeb G else 0) := by
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun G hG => ?_
  have hiff : X ^ 2 * L ∣ X * G - C b * X * L ↔ X * L ∣ G - C b * L := by
   have hsub : X * G - C b * X * L = X * (G - C b * L) := by ring
   have hpow : X ^ 2 * L = X * (X * L) := by ring
   rw [hsub, hpow, mul_dvd_mul_iff_left X_ne_zero]
  by_cases h : X * L ∣ G - C b * L
  ·rw [if_pos (hiff.mpr h), if_pos h]
   have hnX : ¬ X ∣ G := by
     intro hXG
     obtain ⟨k, hk⟩ := dvd_trans (dvd_mul_right X L) h
     obtain ⟨l, hl⟩ := hXG
     apply hXbL
     refine ⟨l - k, ?_⟩
     calc C b * L = G - (G - C b * L) := by ring
      _ = X * l - X * k := by rw [hk, hl]
      _ = X * (l - k) := by ring
   rw [moeb_mul_irreducible irreducible_X, if_neg hnX]
  ·rw [if_neg (mt hiff.mp h), if_neg h]
   ring
 rw [hB]
 have hkey2 : ∀ G : Polynomial F, X * L ∣ G - C b * L → L ∣ G := by
  intro G h
  obtain ⟨k, hk⟩ := dvd_trans (dvd_mul_left L X) h
  obtain ⟨l, hl⟩ := dvd_mul_left L (C b)
  refine ⟨k + l, ?_⟩
  calc G = (G - C b * L) + C b * L := by ring
   _ = L * k + L * l := by rw [hk, hl]
   _ = L * (k + l) := by ring
 have hC : (∑ G ∈ MD (n - 1), if X * L ∣ G - C b * L then moeb G else 0)
   = ∑ G ∈ (MD (n - 1)).filter (fun G => L ∣ G),
      (if X * L ∣ G - C b * L then moeb G else 0) := by
  rw [sum_filter]
  refine sum_congr rfl fun G _ => ?_
  by_cases h : L ∣ G
  ·rw [if_pos h]
  ·rw [if_neg h, if_neg (mt (hkey2 G) h)]
 have hn2 : n - 1 = (n - 1 - as.length) + L.natDegree := by
  have : L.natDegree = as.length := linProd_natDegree as
  omega
 rw [hC, sum_filter_dvd_MD_eq hn2 (linProd_monic as) (linProd_ne_zero as) _]
 have hD : (∑ J ∈ MD (n - 1 - as.length), if X * L ∣ L * J - C b * L then moeb (L * J) else 0)
   = (-1) ^ as.length * (∑ J ∈ MD (n - 1 - as.length), if J.eval 0 = b then
      (if (∀ a ∈ as, ¬ (X - C a) ∣ J) then moeb J else 0) else 0) := by
  rw [mul_sum]
  refine sum_congr rfl fun J _ => ?_
  have hiff : X * L ∣ L * J - C b * L ↔ J.eval 0 = b := by
   have hsub : L * J - C b * L = L * (J - C b) := by ring
   have hpow : X * L = L * X := by ring
   rw [hsub, hpow, mul_dvd_mul_iff_left (linProd_ne_zero as), X_dvd_sub_C_iff]
  by_cases h : J.eval 0 = b
  ·rw [if_pos (hiff.mpr h), if_pos h]
   by_cases h2 : ∀ a ∈ as, ¬ (X - C a) ∣ J
   · rw [if_pos h2, moeb_linProd_mul as hnodup J h2]
   · rw [if_neg h2, mul_zero]
     obtain ⟨a, ha0⟩ := not_forall.mp h2
     obtain ⟨ha, haJ⟩ := not_imp.mp ha0
     have hsq : (X - C a) * (X - C a) ∣ L * J :=
      mul_dvd_mul (X_sub_C_dvd_linProd ha) (not_not.mp haJ)
     refine moebius_of_not_squarefree fun hsf =>
      (irreducible_X_sub_C a).not_isUnit (hsf (X - C a) hsq)
  ·rw [if_neg (mt hiff.mp h), if_neg h, mul_zero]
 rw [hD, pow_succ]
 ring
end MixedDirect
section Published
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem cntG_four (a₁ a₂ a₃ a₄ : F) (m : ℕ) (b : F) :
  cntG [a₁, a₂, a₃, a₄] m b
   = ∑ e₁ ∈ range (m + 1), ∑ e₂ ∈ range (m + 1),
      ∑ e₃ ∈ range (m + 1), ∑ e₄ ∈ range (m + 1),
        if e₁ + e₂ + e₃ + e₄ = m ∧
           b = (-a₁) ^ e₁ * (-a₂) ^ e₂ * (-a₃) ^ e₃ * (-a₄) ^ e₄
        then (1 : ℤ) else 0 := by
 unfold cntG
 simp only [List.length_cons, List.length_nil]
 set g : ℕ → ℕ → ℕ → ℕ → ℤ := fun e₁ e₂ e₃ e₄ =>
  if e₁ + e₂ + e₃ + e₄ = m ∧ b = (-a₁) ^ e₁ * (-a₂) ^ e₂ * (-a₃) ^ e₃ * (-a₄) ^ e₄
  then 1 else 0
 have h1 : (∑ e : Fin 4 → Fin (m + 1), if (∑ i : Fin 4, (e i : ℕ)) = m ∧ b = ∏ i : Fin 4, (-(([a₁, a₂, a₃, a₄] : List F).get i)) ^ (e i : ℕ) then (1 : ℤ) else 0)
   = ∑ p ∈ range (m + 1) ×ˢ (range (m + 1) ×ˢ
      (range (m + 1) ×ˢ range (m + 1))),
      g p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  let φ : (Fin 4 → Fin (m + 1)) → ℕ × (ℕ × (ℕ × ℕ)) :=
   fun e => ((e 0 : ℕ), ((e 1 : ℕ), ((e 2 : ℕ), (e 3 : ℕ))))
  refine sum_bij (fun e _ => φ e) ?_ ?_ ?_ ?_
  ·intro e _
   simp only [mem_product, mem_range]
   exact ⟨(e 0).isLt, (e 1).isLt, (e 2).isLt, (e 3).isLt⟩
  ·intro e₁ _ e₂ _ h
   have h0 : e₁ 0 = e₂ 0 := Fin.ext (congr_arg Prod.fst h)
   have h1' : e₁ 1 = e₂ 1 := Fin.ext (congr_arg (fun p => p.2.1) h)
   have h2' : e₁ 2 = e₂ 2 := Fin.ext (congr_arg (fun p => p.2.2.1) h)
   have h3' : e₁ 3 = e₂ 3 := Fin.ext (congr_arg (fun p => p.2.2.2) h)
   funext i
   fin_cases i
   · exact h0
   · exact h1'
   · exact h2'
   · exact h3'
  ·intro p hp
   simp only [mem_product, mem_range] at hp
   refine ⟨![⟨p.1, hp.1⟩, ⟨p.2.1, hp.2.1⟩, ⟨p.2.2.1, hp.2.2.1⟩, ⟨p.2.2.2, hp.2.2.2⟩], mem_univ _, ?_⟩
   rfl
  ·intro e _
   have hsum : (∑ i : Fin 4, (e i : ℕ)) = (e 0 : ℕ) + (e 1 : ℕ) + (e 2 : ℕ) + (e 3 : ℕ) := by
     rw [Fin.sum_univ_four]
   have hprod : (∏ i : Fin 4, (-(([a₁, a₂, a₃, a₄] : List F).get i)) ^ (e i : ℕ))
      = (-a₁) ^ (e 0 : ℕ) * (-a₂) ^ (e 1 : ℕ) * (-a₃) ^ (e 2 : ℕ) * (-a₄) ^ (e 3 : ℕ) := by
     rw [Fin.prod_univ_four]
     simp
   rw [hsum, hprod]
 rw [h1]
 let G : ℕ × (ℕ × (ℕ × ℕ)) → ℤ := fun p => g p.1 p.2.1 p.2.2.1 p.2.2.2
 have h2 : (∑ p ∈ range (m + 1) ×ˢ (range (m + 1) ×ˢ
     (range (m + 1) ×ˢ range (m + 1))), G p)
   = ∑ e₁ ∈ range (m + 1), ∑ e₂ ∈ range (m + 1),
      ∑ e₃ ∈ range (m + 1), ∑ e₄ ∈ range (m + 1), g e₁ e₂ e₃ e₄ := by
  simp only [sum_product]
  rfl
 rw [h2]
end Published
end Wave152A
open Wave152A
namespace Conjectures.TwinPrimes
section Published
theorem FqMoebiusInverseLiouvilleSieve : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
  (p : Polynomial F), p.Monic →
 let polyOf : ∀ (j : ℕ), (Fin j → F) → Polynomial F := fun j c =>
  X ^ j + ∑ i : Fin j, C (c i) * X ^ (i : ℕ)
 let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
 let liouville : Polynomial F → ℤ := fun q =>
  (-1) ^ (normalizedFactors q).card
 (∑ j ∈ range (p.natDegree / 2 + 1), ∑ c ∈ @Finset.filter (Fin j → F)
   (fun c : Fin j → F => (polyOf j c) ^ 2 ∣ p) (decPred _) univ, μ (polyOf j c) * liouville (p / (polyOf j c) ^ 2)) = μ p := by
 intro F _ _ _ p hp polyOf μ liouville
 have h := invSum_eq_moeb (F := F) p.natDegree p hp rfl
 unfold invSum at h
 change (∑ j ∈ range (p.natDegree / 2 + 1), ∑ c ∈ @Finset.filter (Fin j → F)
   (fun c : Fin j → F => (Wave152A.polyOf j c) ^ 2 ∣ p) (decPred _) univ, moeb (Wave152A.polyOf j c) * liou (p / (Wave152A.polyOf j c) ^ 2)) = moeb p
 rw [← h, sum_MDle]
 refine sum_congr rfl fun j _ => ?_
 rw [sum_MD_eq_sum_polyOf, ← sum_filter]
theorem FqQuartilinearMixedClosedForm : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
  (a₁ a₂ a₃ a₄ b : F), a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 → a₄ ≠ 0 →
   a₁ ≠ a₂ → a₁ ≠ a₃ → a₁ ≠ a₄ → a₂ ≠ a₃ → a₂ ≠ a₄ → a₃ ≠ a₄ → b ≠ 0 →
 ∀ (n : ℕ), 5 ≤ n →
 let polyOf : (Fin n → F) → Polynomial F := fun c =>
  X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)
 let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
 (∑ c ∈ @Finset.filter (Fin n → F)
   (fun c : Fin n → F => X ^ 2 * (((X - C a₁) * (X - C a₂)) * ((X - C a₃) * (X - C a₄))) ∣ polyOf c - C b * X *
      (((X - C a₁) * (X - C a₂)) * ((X - C a₃) * (X - C a₄))))
   (decPred _) univ, μ (polyOf c)) =
  (((n - 2).choose 4 : ℕ) : ℤ) -
   (∑ e₁ ∈ range (n - 4), ∑ e₂ ∈ range (n - 4), ∑ e₃ ∈ range (n - 4), ∑ e₄ ∈ range (n - 4), if e₁ + e₂ + e₃ + e₄ = n - 5 ∧ b = (-a₁) ^ e₁ * (-a₂) ^ e₂ * (-a₃) ^ e₃ * (-a₄) ^ e₄ then (1 : ℤ) else 0) := by
 intro F _ _ _ a₁ a₂ a₃ a₄ b ha₁ ha₂ ha₃ ha₄ h12 h13 h14 h23 h24 h34 hb n hn polyOf μ
 set L : Polynomial F := ((X - C a₁) * (X - C a₂)) * ((X - C a₃) * (X - C a₄))
 have hL : linProd [a₁, a₂, a₃, a₄] = L := by
  simp [linProd, L, List.map_cons, List.prod_cons, mul_assoc]
 have hnodup : ([a₁, a₂, a₃, a₄] : List F).Nodup := by
  simp [h12, h13, h14, h23, h24, h34]
 have hne : ∀ a ∈ ([a₁, a₂, a₃, a₄] : List F), a ≠ 0 := by simp [ha₁, ha₂, ha₃, ha₄]
 have hlen4 : ([a₁, a₂, a₃, a₄] : List F).length = 4 := by simp
 have h := mixed_list_direct [a₁, a₂, a₃, a₄] hnodup hne n (by rw [hlen4]; omega) b hb
 rw [hL] at h
 change (∑ c ∈ @Finset.filter (Fin n → F)
   (fun c : Fin n → F => X ^ 2 * L ∣ Wave152A.polyOf n c - C b * X * L)
   (decPred _) univ, moeb (Wave152A.polyOf n c)) = _
 rw [← sum_MD_filter_bridge_gen n (fun d : Polynomial F => X ^ 2 * L ∣ d - C b * X * L) moeb]
 rw [h]
 have hRS : (∑ J ∈ MD (n - 1 - ([a₁, a₂, a₃, a₄] : List F).length), if J.eval 0 = b then
     (if (∀ a ∈ ([a₁, a₂, a₃, a₄] : List F), ¬ (X - C a) ∣ J) then moeb J else 0) else 0)
   = RS [a₁, a₂, a₃, a₄] (n - 5) b := by
  have hlen : n - 1 - ([a₁, a₂, a₃, a₄] : List F).length = n - 5 := by
   rw [hlen4]; omega
  rw [hlen]
  unfold RS
  refine sum_congr rfl fun J _ => ?_
  by_cases h1 : J.eval 0 = b
  ·by_cases h2 : ∀ a ∈ ([a₁, a₂, a₃, a₄] : List F), ¬ (X - C a) ∣ J
   · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
   · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]
  ·rw [if_neg h1, if_neg (fun h => h1 h.1)]
 rw [hRS]
 have hclosed : RS [a₁, a₂, a₃, a₄] (n - 5) b
   = cntG [a₁, a₂, a₃, a₄] (n - 5) b - ((n - 5 + 4 - 1).choose 4 : ℤ) := by
  by_cases hn5 : n = 5
  ·have h0 := closed_gen_zero [a₁, a₂, a₃, a₄] b (by simp)
   rw [hlen4] at h0
   have hsub : n - 5 = 0 := by omega
   have hch : (0 + 4 - 1).choose 4 = 0 := by decide
   rw [hch, Nat.cast_zero] at h0
   rw [hsub, hch, Nat.cast_zero]
   exact h0
  ·have hm1 : 1 ≤ n - 5 := by omega
   have h0 := closed_gen [a₁, a₂, a₃, a₄] hnodup hne (n - 5) b hb hm1
   rw [hlen4] at h0
   exact h0
 rw [hclosed]
 have hlen2 : n - 5 + 4 - 1 = n - 2 := by omega
 have hlen3 : n - 5 + 1 = n - 4 := by omega
 rw [hlen2]
 rw [cntG_four a₁ a₂ a₃ a₄ (n - 5) b]
 rw [hlen3, hlen4]
 have hpow : (-1 : ℤ) ^ (4 + 1) = -1 := by norm_num
 rw [hpow]
 ring
theorem FqGeneralRFactorMixedClosedForm : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
  (as : List F), as.Nodup → (∀ a ∈ as, a ≠ 0) →
 ∀ (b : F), b ≠ 0 → ∀ (n : ℕ), as.length + 2 ≤ n →
 let polyOf : (Fin n → F) → Polynomial F := fun c =>
  X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)
 let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
 let Lp : Polynomial F := (as.map (fun a : F => X - C a)).prod
 (∑ c ∈ @Finset.filter (Fin n → F)
   (fun c : Fin n → F => X ^ 2 * Lp ∣ polyOf c - C b * X * Lp)
   (decPred _) univ, μ (polyOf c)) =
  (-1) ^ (as.length + 1) *
   ((∑ e ∈ (univ : Finset (Fin as.length → Fin (n - as.length))), if (∑ i : Fin as.length, (e i : ℕ)) = n - 1 - as.length ∧ b = ∏ i : Fin as.length, (-(as.get i)) ^ (e i : ℕ) then (1 : ℤ) else 0)
    - (((n - 2).choose as.length : ℕ) : ℤ)) := by
 intro F _ _ _ as hnodup hne b hb n hn polyOf μ Lp
 have h := mixed_list_direct as hnodup hne n (by omega) b hb
 change (∑ c ∈ @Finset.filter (Fin n → F)
   (fun c : Fin n → F => X ^ 2 * linProd as ∣ Wave152A.polyOf n c - C b * X * linProd as)
   (decPred _) univ, moeb (Wave152A.polyOf n c)) = _
 rw [← sum_MD_filter_bridge_gen n
   (fun d : Polynomial F => X ^ 2 * linProd as ∣ d - C b * X * linProd as) moeb]
 rw [h]
 have hRS : (∑ J ∈ MD (n - 1 - as.length), if J.eval 0 = b then
     (if (∀ a ∈ as, ¬ (X - C a) ∣ J) then moeb J else 0) else 0)
   = RS as (n - 1 - as.length) b := by
  unfold RS
  refine sum_congr rfl fun J _ => ?_
  by_cases h1 : J.eval 0 = b
  ·by_cases h2 : ∀ a ∈ as, ¬ (X - C a) ∣ J
   · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
   · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]
  ·rw [if_neg h1, if_neg (fun h => h1 h.1)]
 have hm1 : 1 ≤ n - 1 - as.length := by omega
 rw [hRS, closed_gen as hnodup hne (n - 1 - as.length) b hb hm1]
 have hlen : n - 1 - as.length + as.length - 1 = n - 2 := by omega
 rw [hlen]
 have hfin : n - as.length = n - 1 - as.length + 1 := by omega
 unfold cntG
 rw [hfin]
theorem FqOddCharLiouvilleVarianceExact : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
  (k : ℕ), 2 ≤ k → k % 2 = 0 →
 let polyOf : (Fin k → F) → Polynomial F := fun c =>
  X ^ k + ∑ i : Fin k, C (c i) * X ^ (i : ℕ)
 let liouville : Polynomial F → ℤ := fun p =>
  (-1) ^ (normalizedFactors p).card
 let coset : F → ℤ := fun b =>
  ∑ c ∈ @Finset.filter (Fin k → F) (fun c : Fin k → F => (polyOf c).eval 0 = b)
   (decPred _) univ, liouville (polyOf c)
 (CharP F 2 → (∀ b : F, b ≠ 0 → coset b = 0) ∧ (∑ b ∈ univ.filter (fun b : F => b ≠ 0), (coset b) ^ 2) = 0) ∧
 (ringChar F ≠ 2 → (∀ b : F, b ≠ 0 → (((univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1) ^ 2 = 1) ∧ (∑ b ∈ univ.filter (fun b : F => b ≠ 0), (coset b) ^ 2) =
   ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (k - 2)) := by
 intro F _ _ _ k hk heven polyOf liouville coset
 have hinner : ∀ b : F, coset b = ∑ J ∈ MD k, if J.eval 0 = b then liou J else 0 := by
  intro b
  dsimp only [coset]
  change (∑ c ∈ @Finset.filter (Fin k → F)
     (fun c : Fin k → F => (Wave152A.polyOf k c).eval 0 = b)
     (decPred _) univ, liou (Wave152A.polyOf k c)) = _
  rw [← sum_MD_filter_bridge_gen k (fun d : Polynomial F => d.eval 0 = b) liou]
  refine sum_congr rfl fun J _ => ite_dec _ _ _ _
 refine ⟨fun h2 => ?_, fun hodd => ?_⟩
 ·obtain ⟨h1, h2'⟩ := liou_variance_char2 h2 k hk heven
  refine ⟨fun b hb => ?_, ?_⟩
  ·rw [hinner b, h1 b hb]
  ·simp_rw [hinner]; exact h2'
 ·obtain ⟨h1, h2'⟩ := liou_variance_odd hodd k hk heven
  refine ⟨fun b hb => h1 b hb, ?_⟩
  simp_rw [hinner]; exact h2'
theorem FqSquarefreeConstantTermCoset : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
  (b : F), b ≠ 0 → ∀ (n : ℕ), 1 ≤ n →
 let polyOf : (Fin n → F) → Polynomial F := fun c =>
  X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)
 (∑ c ∈ @Finset.filter (Fin n → F)
   (fun c : Fin n → F => (polyOf c).eval 0 = b ∧ Squarefree (polyOf c))
   (decPred _) univ, (1 : ℤ)) =
  (Fintype.card F : ℤ) ^ (n - 1) -
   ((Fintype.card F : ℤ) - 1) *
     (∑ j ∈ Ico 1 ((n + 1) / 2), (Fintype.card F : ℤ) ^ (n - 2 * j - 1)) -
   (if n % 2 = 0 then ((univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) else 0) := by
 intro F _ _ _ b hb n hn polyOf
 change (∑ c ∈ @Finset.filter (Fin n → F)
   (fun c : Fin n → F => (Wave152A.polyOf n c).eval 0 = b ∧ Squarefree (Wave152A.polyOf n c))
   (decPred _) univ, (1 : ℤ)) = _
 rw [← sum_MD_filter_bridge_gen n
  (fun d : Polynomial F => d.eval 0 = b ∧ Squarefree d) (fun _ => (1 : ℤ))]
 convert sqfree_coset_count n hn b hb using 1
 refine sum_congr rfl fun d _ => ite_dec _ _ _ _
theorem FqGeneralPrimePowerLiouville : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
  (P : Polynomial F), P.Monic → Irreducible P →
 let L : ℕ → ℤ := fun m => if m % 2 = 0 then (Fintype.card F : ℤ) ^ (m / 2)
  else -((Fintype.card F : ℤ) ^ ((m + 1) / 2))
 (∀ (e n : ℕ), e * P.natDegree ≤ n → let polyOf : (Fin n → F) → Polynomial F := fun c => X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)
  (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ e ∣ polyOf c)
     (decPred _) univ, (-1) ^ (normalizedFactors (polyOf c)).card) = (-1) ^ e * L (n - e * P.natDegree)) ∧
 (∀ (e n : ℕ), (e + 1) * P.natDegree ≤ n → let polyOf : (Fin n → F) → Polynomial F := fun c => X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)
  (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ e ∣ polyOf c)
     (decPred _) univ, (-1) ^ (normalizedFactors (polyOf c)).card) - (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ (e + 1) ∣ polyOf c)
     (decPred _) univ, (-1) ^ (normalizedFactors (polyOf c)).card) = (-1) ^ e * (L (n - e * P.natDegree) + L (n - (e + 1) * P.natDegree))) := by
 intro F _ _ _ P hPm hPi L
 refine ⟨fun e n hn => ?_, fun e n hn => ?_⟩
 ·exact sum_liou_prime_power_tot_filter P hPm hPi e n hn
 ·exact sum_liou_prime_power_stratum_filter P hPm hPi e n hn
end Published
end Conjectures.TwinPrimes
