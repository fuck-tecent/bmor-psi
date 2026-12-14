import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.EntropyFunctionalEqAux

/-!
# Single-Scale Conditional Entropy Decrement and Hoeffding Weights

Self-contained single-scale lemmas (pure Mathlib plus EntropyFunctionalEqAux, no Main):
- Prime-shift bijections and bounded zero-mean Hoeffding test weights `primeShiftWt`,
- Sparse AP sign blocks `sparseBlock` and single-scale conditional entropy decrement `single_scale_ent_decrement`.
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real Tao2016Chowla

noncomputable section

/-! ### Section 1: Prime-shift bijection and single-prime Hoeffding weight -/

lemma dyadicPrimes_lt_two_pow_succ {m p : ℕ} (hm : 1 ≤ m) (hp : p ∈ dyadicPrimes m) :
    p < 2 ^ (m + 1) := by
  obtain ⟨hlo, hhi, hpr⟩ := mem_dyadicPrimes.mp hp
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · exfalso
    have h2dvd : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (by omega)
    have h2eq : 2 = 2 ^ (m + 1) := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2dvd
    have h4 : 4 ≤ 2 ^ (m + 1) := by
      have : 2 ^ 2 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    omega
  · exact hlt

private lemma mod_add_mul_unique_r {p a : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) (z : Fin p) :
    ∃! r : Fin p, (z.1 + a * r.1) % p = 0 := by
  have hcop : Nat.Coprime p a := hp.coprime_iff_not_dvd.mpr hpa
  let f : Fin p → Fin p := fun r => ⟨(z.1 + a * r.1) % p, Nat.mod_lt _ hp.pos⟩
  have hinj : Function.Injective f := by
    intro r₁ r₂ hr
    have hmod : (z.1 + a * r₁.1) % p = (z.1 + a * r₂.1) % p := congrArg Fin.val hr
    have hdiff : ∀ u v : ℕ, u < p → v < p → u ≤ v → (z.1 + a * u) % p = (z.1 + a * v) % p → u = v := by
      intro u v _ hv huv heq
      have hzm : ((z.1 + a * v : ℕ) : ℤ) ≡ ((z.1 + a * u : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
        rw [Int.ModEq]; exact_mod_cast heq.symm
      have hdvdZ : (p : ℤ) ∣ ((z.1 + a * v : ℕ) : ℤ) - ((z.1 + a * u : ℕ) : ℤ) :=
        Int.modEq_iff_dvd.mp hzm.symm
      have hdvdN : p ∣ a * (v - u) := by
        have hcast : ((z.1 + a * v : ℕ) : ℤ) - ((z.1 + a * u : ℕ) : ℤ) =
            ((a * (v - u) : ℕ) : ℤ) := by
          rw [Nat.mul_sub_left_distrib]; push_cast [Nat.mul_le_mul_left a huv]; ring
        rw [hcast] at hdvdZ
        exact Int.natCast_dvd_natCast.mp hdvdZ
      have hpvu : p ∣ v - u := hcop.dvd_of_dvd_mul_left hdvdN
      have h0 : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hpvu (by omega)
      omega
    rcases le_total r₁.1 r₂.1 with hle | hle
    · exact Fin.ext (hdiff r₁.1 r₂.1 r₁.2 r₂.2 hle hmod)
    · exact Fin.ext (hdiff r₂.1 r₁.1 r₂.2 r₁.2 hle hmod.symm).symm
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
  obtain ⟨r0, hr0⟩ := hbij.2 ⟨0, hp.pos⟩
  have hr0v : (z.1 + a * r0.1) % p = 0 := congrArg Fin.val hr0
  refine ⟨r0, hr0v, ?_⟩
  intro r hr
  exact hinj (Fin.ext (by dsimp [f]; rw [hr, hr0v]))

private lemma mod_add_mul_unique_z {p a : ℕ} (hp : p.Prime) (r : Fin p) :
    ∃! z : Fin p, (z.1 + a * r.1) % p = 0 := by
  let z0 : Fin p := ⟨(p - (a * r.1) % p) % p, Nat.mod_lt _ hp.pos⟩
  have hz0 : (z0.1 + a * r.1) % p = 0 := by
    dsimp [z0]
    have hlt : (a * r.1) % p < p := Nat.mod_lt _ hp.pos
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_add_mod]
    by_cases h0 : (a * r.1) % p = 0
    · rw [h0, Nat.sub_zero, Nat.add_zero, Nat.mod_self]
    · rw [Nat.sub_add_cancel hlt.le, Nat.mod_self]
  refine ⟨z0, hz0, ?_⟩
  intro z hz
  have hz_mod : (z.1 + (a * r.1) % p) % p = 0 := by
    rw [Nat.add_mod_mod]; exact hz
  have hz0_mod : (z0.1 + (a * r.1) % p) % p = 0 := by
    rw [Nat.add_mod_mod]; exact hz0
  have hlt : (a * r.1) % p < p := Nat.mod_lt _ hp.pos
  have hzu : ∀ u : Fin p, (u.1 + (a * r.1) % p) % p = 0 →
      (a * r.1) % p = 0 ∧ u.1 = 0 ∨ (a * r.1) % p ≠ 0 ∧ u.1 + (a * r.1) % p = p := by
    intro u hu
    have hu_lt : u.1 < p := u.2
    by_cases h0 : (a * r.1) % p = 0
    · rw [h0, add_zero, Nat.mod_eq_of_lt hu_lt] at hu; exact Or.inl ⟨h0, hu⟩
    · refine Or.inr ⟨h0, ?_⟩
      rcases Nat.dvd_of_mod_eq_zero hu with ⟨k, hk⟩
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
      have hk2 : k < 2 := by
        by_contra hge; have : 2 * p ≤ p * k := by nlinarith
        omega
      have hk1 : k = 1 := by omega
      subst hk1; omega
  rcases hzu z hz_mod with ⟨h0, hz1⟩ | ⟨h0, hz1⟩ <;>
    rcases hzu z0 hz0_mod with ⟨_, hz2⟩ | ⟨h0', hz2⟩
  · exact Fin.ext (by omega)
  · exact absurd h0 h0'
  · exact absurd hz2.symm (by omega)
  · exact Fin.ext (by omega)

/-- Single-prime zero-mean bounded-range Hoeffding test weight `W_p(z, u)`. -/
def primeShiftWt {a m : ℕ} (hm : 1 ≤ m) (p : ℕ) (hp : p ∈ dyadicPrimes m) (c : ℝ)
    (z : Fin p) (u : Fin (8 * 2 ^ m) → Bool) : ℝ :=
  c * ∑ r : Fin p,
    ((if (z.1 + a * r.1) % p = 0 then (1 : ℝ) else 0) - (p : ℝ)⁻¹) *
      (boolSign (u ⟨r.1, by have := dyadicPrimes_lt_two_pow_succ hm hp; have := r.2; omega⟩) *
       boolSign (u ⟨r.1 + p, by have := dyadicPrimes_lt_two_pow_succ hm hp; have := r.2; omega⟩) *
       boolSign (u ⟨r.1 + 2 * p, by have := dyadicPrimes_lt_two_pow_succ hm hp; have := r.2; omega⟩))

lemma primeShiftWt_mean_zero {a m : ℕ} (hm : 1 ≤ m) (p : ℕ) (hp : p ∈ dyadicPrimes m)
    (c : ℝ) (u : Fin (8 * 2 ^ m) → Bool) :
    ∑ z : Fin p, primeShiftWt (a := a) hm p hp c z u = 0 := by
  have hp_prime : p.Prime := (mem_dyadicPrimes.mp hp).2.2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  unfold primeShiftWt
  rw [← Finset.mul_sum, Finset.sum_comm]
  suffices h0 : ∀ r : Fin p,
      ∑ z : Fin p, ((if (z.1 + a * r.1) % p = 0 then (1 : ℝ) else 0) - (p : ℝ)⁻¹) = 0 by
    have hsum : ∀ r : Fin p,
        ∑ z : Fin p,
          ((if (z.1 + a * r.1) % p = 0 then (1 : ℝ) else 0) - (p : ℝ)⁻¹) *
            (boolSign (u ⟨r.1, by have := dyadicPrimes_lt_two_pow_succ hm hp; have := r.2; omega⟩) *
             boolSign (u ⟨r.1 + p, by have := dyadicPrimes_lt_two_pow_succ hm hp; have := r.2; omega⟩) *
             boolSign (u ⟨r.1 + 2 * p, by have := dyadicPrimes_lt_two_pow_succ hm hp; have := r.2; omega⟩)) = 0 := by
      intro r; rw [← Finset.sum_mul, h0 r, zero_mul]
    simp_rw [hsum, Finset.sum_const_zero, mul_zero]
  intro r
  obtain ⟨z0, hz0, huniq⟩ := mod_add_mul_unique_z (a := a) hp_prime r
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_inv_cancel₀ hp_pos.ne']
  have h1 : ∑ z : Fin p, (if (z.1 + a * r.1) % p = 0 then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single z0]
    · exact ite_eq_left hz0
    · intro z _ hne; exact ite_eq_right (fun h => hne (huniq z h))
    · intro h; exact absurd (Finset.mem_univ z0) h
  rw [h1, sub_self]

lemma primeShiftWt_range {a m : ℕ} (hm : 1 ≤ m) (p : ℕ) (hp : p ∈ dyadicPrimes m)
    (hpa : ¬ p ∣ a) {c : ℝ} (hc : |c| ≤ 1) (u : Fin (8 * 2 ^ m) → Bool) :
    ∃ lo : ℝ, ∀ z : Fin p, lo ≤ primeShiftWt (a := a) hm p hp c z u ∧
      primeShiftWt (a := a) hm p hp c z u ≤ lo + 2 := by
  have hp_prime : p.Prime := (mem_dyadicPrimes.mp hp).2.2
  let ψ : Fin p → ℝ := fun r =>
    boolSign (u ⟨r.1, by have := dyadicPrimes_lt_two_pow_succ hm hp; have := r.2; omega⟩) *
    boolSign (u ⟨r.1 + p, by have := dyadicPrimes_lt_two_pow_succ hm hp; have := r.2; omega⟩) *
    boolSign (u ⟨r.1 + 2 * p, by have := dyadicPrimes_lt_two_pow_succ hm hp; have := r.2; omega⟩)
  have hψ : ∀ r : Fin p, |ψ r| = 1 := fun r => by
    dsimp [ψ]; rw [abs_mul, abs_mul, abs_boolSign, abs_boolSign, abs_boolSign]; norm_num
  let μ : ℝ := c * ((p : ℝ)⁻¹ * ∑ r : Fin p, ψ r)
  refine ⟨-1 - μ, fun z => ?_⟩
  obtain ⟨r0, hr0, huniq⟩ := mod_add_mul_unique_r hp_prime hpa z
  have heq : primeShiftWt (a := a) hm p hp c z u = c * ψ r0 - μ := by
    unfold primeShiftWt
    change c * ∑ r : Fin p,
      ((if (z.1 + a * r.1) % p = 0 then (1 : ℝ) else 0) - (p : ℝ)⁻¹) * ψ r = _
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
    congr 1
    rw [Finset.sum_eq_single r0]
    · rw [ite_eq_left hr0, one_mul]
    · intro r _ hne; rw [ite_eq_right (fun h => hne (huniq r h)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ r0) h
  rw [heq]
  have habs : |c * ψ r0| ≤ 1 := by rw [abs_mul, hψ r0, mul_one]; exact hc
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  constructor <;> linarith

/-! ### Section 2: Sparse AP sign blocks and conditional entropy decrement -/

/-- Sparse arithmetic-progression sign block `(lamBool (n + a * h))_{h < 8 * 2^m}`. -/
def sparseBlock (a m n : ℕ) : Fin (8 * 2 ^ m) → Bool :=
  fun h => lamBool (n + a * h.1)

private lemma sparseBlock_two_blocks_le {β : Type*} [Fintype β] [DecidableEq β]
    (a m : ℕ) (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n) (Y : ℕ → β) :
    rvCondEnt Ω w (sparseBlock a (m + 1)) Y ≤
      rvCondEnt Ω w (sparseBlock a m) Y +
        rvCondEnt Ω w (fun n => sparseBlock a m (n + a * (8 * 2 ^ m))) Y := by
  have hlen : 8 * 2 ^ (m + 1) = 8 * 2 ^ m + 8 * 2 ^ m := by ring
  let e : ((Fin (8 * 2 ^ m) → Bool) × (Fin (8 * 2 ^ m) → Bool)) ≃ (Fin (8 * 2 ^ (m + 1)) → Bool) :=
    { toFun := fun ⟨u, v⟩ h =>
        if hh : h.1 < 8 * 2 ^ m then u ⟨h.1, hh⟩
        else v ⟨h.1 - 8 * 2 ^ m, by omega⟩
      invFun := fun f =>
        (fun h => f ⟨h.1, by omega⟩, fun h => f ⟨8 * 2 ^ m + h.1, by omega⟩)
      left_inv := fun ⟨u, v⟩ => by
        apply Prod.ext <;> funext h
        · simp [h.2]
        · have hnot : ¬ (8 * 2 ^ m + h.1 < 8 * 2 ^ m) := by omega
          simp [hnot]
      right_inv := fun f => by
        funext h
        by_cases hh : h.1 < 8 * 2 ^ m
        · simp [hh]
        · simp only [hh, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega }
  have hcomp : sparseBlock a (m + 1) =
      fun n => e (sparseBlock a m n, sparseBlock a m (n + a * (8 * 2 ^ m))) := by
    funext n h
    dsimp [e, sparseBlock]
    by_cases hh : h.1 < 8 * 2 ^ m
    · simp [hh]
    · simp only [hh]
      congr 1
      have hsub : a * (8 * 2 ^ m) + a * (h.1 - 8 * 2 ^ m) = a * h.1 := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
  rw [hcomp, rvCondEnt_eq_of_equiv_left Ω w _ Y e]
  exact rvCondEnt_pair_le_add Ω w hw (sparseBlock a m) (fun n => sparseBlock a m (n + a * (8 * 2 ^ m))) Y

private lemma coprime_primorialW_dyadicPrimes (m : ℕ) :
    Nat.Coprime (primorialW (2 ^ m)) (∏ p ∈ dyadicPrimes m, p) := by
  refine Nat.Coprime.prod_right fun p hp => ?_
  obtain ⟨hgt, _, hpr⟩ := mem_dyadicPrimes.mp hp
  exact (coprime_primorialW_of_gt hpr hgt).symm

/-- Conditional entropy decrement at a single dyadic scale `m` on `(A, N]`. -/
lemma single_scale_ent_decrement {a m A N : ℕ} (hA : 1 ≤ A) (hAN : A < N) :
    let Ω := Finset.Ioc A N
    let w := logWIoc A N
    let Wm := primorialW (2 ^ m)
    let Wm1 := primorialW (2 ^ (m + 1))
    let Qm := ∏ p ∈ dyadicPrimes m, p
    let Xm : ℕ → (Fin (8 * 2 ^ m) → Bool) := sparseBlock a m
    let Xm1 : ℕ → (Fin (8 * 2 ^ (m + 1)) → Bool) := sparseBlock a (m + 1)
    let Ym : ℕ → Fin Wm := fun n => ⟨n % Wm, Nat.mod_lt n (primorialW_pos (2 ^ m))⟩
    let Ym1 : ℕ → Fin Wm1 := fun n => ⟨n % Wm1, Nat.mod_lt n (primorialW_pos (2 ^ (m + 1)))⟩
    let Zm : ℕ → Fin Qm := fun n => ⟨n % Qm, Nat.mod_lt n (dyadicPrimes_prod_pos m)⟩
    let Dm := Real.log (Qm : ℝ) - rvCondEnt Ω w Zm (fun n => (Xm n, Ym n))
    let cX : ℝ := (Fintype.card (Fin (8 * 2 ^ m) → Bool) : ℝ)
    let err : ℝ :=
      2 * (Wm1 : ℝ) * Real.sqrt (3 * (Wm1 : ℝ) / ((A : ℝ) * logHIoc A N)) +
      (cX * (Wm1 : ℝ) + (Wm1 : ℝ)) *
        Real.sqrt (3 * ((a * (8 * 2 ^ m) : ℕ) : ℝ) / ((A : ℝ) * logHIoc A N))
    0 ≤ Dm ∧
    Dm / ((8 * 2 ^ m : ℕ) : ℝ) ≤
      rvCondEnt Ω w Xm Ym / ((8 * 2 ^ m : ℕ) : ℝ) -
      rvCondEnt Ω w Xm1 Ym1 / ((8 * 2 ^ (m + 1) : ℕ) : ℝ) +
      err / ((8 * 2 ^ m : ℕ) : ℝ) := by
  intro Ω w Wm Wm1 Qm Xm Xm1 Ym Ym1 Zm Dm cX err
  have hw : ∀ n ∈ Ω, 0 ≤ w n := fun n _ => logWIoc_nonneg hAN n
  have hs : ∑ n ∈ Ω, w n = 1 := sum_logWIoc hAN
  have hWm_pos : 0 < Wm := primorialW_pos (2 ^ m)
  have hWm1_pos : 0 < Wm1 := primorialW_pos (2 ^ (m + 1))
  have hQm_pos : 0 < Qm := dyadicPrimes_prod_pos m
  have hWsucc : Wm1 = Wm * Qm := primorialW_two_pow_succ m
  have hDm_nn : 0 ≤ Dm := by
    have : Nonempty (Fin Qm) := ⟨⟨0, hQm_pos⟩⟩
    have hmi := rvMutInfo_nonneg Ω w hw hs Zm (fun n => (Xm n, Ym n))
    have hle := rvEnt_le_log_card Ω w hw hs Zm
    rw [Fintype.card_fin] at hle
    unfold rvMutInfo at hmi
    dsimp [Dm]
    linarith
  refine ⟨hDm_nn, ?_⟩
  obtain ⟨eCRT, heCRT⟩ := crt_pair_equiv hWm_pos hQm_pos (coprime_primorialW_dyadicPrimes m)
  let eW : Fin Wm1 ≃ Fin Wm × Fin Qm := (finCongr hWsucc).trans eCRT
  have heW : ∀ n : ℕ, eW (Ym1 n) = (Ym n, Zm n) := fun n => by
    dsimp [eW, Ym1, Ym, Zm]
    rw [← heCRT n]
    congr 1; apply Fin.ext; simp [hWsucc]
  have hHYm1 : rvEnt Ω w Ym1 = rvEnt Ω w (fun n => (Ym n, Zm n)) := by
    have h1 := rvEnt_eq_of_equiv Ω w Ym1 eW
    rw [← h1]; congr 1; funext n; exact heW n
  have hHXYm1 : rvEnt Ω w (fun n => (Xm n, Ym1 n)) =
      rvEnt Ω w (fun n => (Zm n, (Xm n, Ym n))) := by
    let eTot : ((Fin (8 * 2 ^ m) → Bool) × Fin Wm1) ≃
        (Fin Qm × ((Fin (8 * 2 ^ m) → Bool) × Fin Wm)) :=
      ((Equiv.refl _).prodCongr eW).trans
        { toFun := fun ⟨x, y, z⟩ => (z, x, y)
          invFun := fun ⟨z, x, y⟩ => (x, y, z)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
    have h1 := rvEnt_eq_of_equiv Ω w (fun n => (Xm n, Ym1 n)) eTot
    rw [← h1]; congr 1; funext n
    simp only [eTot, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
      heW n]
    rfl
  have hDm_eq : Dm =
      (rvCondEnt Ω w Xm Ym - rvCondEnt Ω w Xm Ym1) +
      (Real.log (Qm : ℝ) + rvEnt Ω w Ym - rvEnt Ω w Ym1) := by
    dsimp [Dm]; unfold rvCondEnt
    rw [hHXYm1]
    ring
  have hdef : Real.log (Qm : ℝ) + rvEnt Ω w Ym - rvEnt Ω w Ym1 ≤
      2 * (Wm1 : ℝ) * Real.sqrt (3 * (Wm1 : ℝ) / ((A : ℝ) * logHIoc A N)) := by
    have : Nonempty (Fin Wm) := ⟨⟨0, hWm_pos⟩⟩
    have hYm_le : rvEnt Ω w Ym ≤ Real.log (Wm : ℝ) := by
      simpa [Fintype.card_fin] using rvEnt_le_log_card Ω w hw hs Ym
    have hlogW : Real.log (Wm1 : ℝ) = Real.log (Wm : ℝ) + Real.log (Qm : ℝ) := by
      rw [hWsucc, Nat.cast_mul, Real.log_mul (by exact_mod_cast hWm_pos.ne')
        (by exact_mod_cast hQm_pos.ne')]
    have hmod := log_mod_ent_deficit_Ioc (M := Wm1) hWm1_pos hA hAN
    linarith
  have h2blk := sparseBlock_two_blocks_le a m Ω w hw Ym1
  have hsh_eq := rvCondEnt_mod_shift (M := Wm1) (r := a * (8 * 2 ^ m)) hWm1_pos Ω w Xm
  have hsh_diff := rvCondEnt_shift_diff_Ioc (r := a * (8 * 2 ^ m)) hA hAN Xm Ym1
  rw [Fintype.card_fin] at hsh_diff
  have hshift_le : rvCondEnt Ω w (fun n => Xm (n + a * (8 * 2 ^ m))) Ym1 ≤
      rvCondEnt Ω w Xm Ym1 +
      2 * (cX * (Wm1 : ℝ) + (Wm1 : ℝ)) *
        Real.sqrt (3 * ((a * (8 * 2 ^ m) : ℕ) : ℝ) / ((A : ℝ) * logHIoc A N)) := by
    change rvCondEnt Ω w (fun n => Xm (n + a * (8 * 2 ^ m)))
      (fun n => (⟨n % Wm1, Nat.mod_lt n hWm1_pos⟩ : Fin Wm1)) ≤ _
    rw [hsh_eq]
    have := (abs_le.mp hsh_diff).2
    linarith
  have hDm_le : Dm ≤
      rvCondEnt Ω w Xm Ym - rvCondEnt Ω w Xm1 Ym1 / 2 + err := by
    dsimp [err]
    linarith
  have hLpos : (0 : ℝ) < ((8 * 2 ^ m : ℕ) : ℝ) := by positivity
  have hL2 : ((8 * 2 ^ (m + 1) : ℕ) : ℝ) = 2 * ((8 * 2 ^ m : ℕ) : ℝ) := by
    push_cast; ring
  have hdiv := div_le_div_of_nonneg_right hDm_le hLpos.le
  have hrhs :
      (rvCondEnt Ω w Xm Ym - rvCondEnt Ω w Xm1 Ym1 / 2 + err) / ((8 * 2 ^ m : ℕ) : ℝ) =
        rvCondEnt Ω w Xm Ym / ((8 * 2 ^ m : ℕ) : ℝ) -
        rvCondEnt Ω w Xm1 Ym1 / ((8 * 2 ^ (m + 1) : ℕ) : ℝ) +
        err / ((8 * 2 ^ m : ℕ) : ℝ) := by
    rw [hL2]; ring
  linarith

end

end MrtTt2018
