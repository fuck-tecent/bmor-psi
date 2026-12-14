import Mathlib
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L1Interface
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4Base
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4Model
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4EulerA

/-!
# PROB-L4 Module 3b: Unconditional Rough Pretentious-Distance Bound (L4Pretentious)

Proves unconditionally from HalaszMeanValueHyp and L4EulerA that in the
¬ calSmall X f branch of calModel X f g, the canonical maximizer (q, χ, t)
satisfies calDistRough X f q χ t ≤ 48 * Real.log (calY X).
-/

namespace Conjectures.Goldbach.Ogp07.L4

open Finset
open Conjectures.Goldbach.Ogp07.Common
open scoped BigOperators Classical

noncomputable section

/-! ### Section 3: Non-Small AP Implies Small Pretentious Distance via `HalaszMeanValueHyp` -/

/-- Complex-conjugate Dirichlet character `x ↦ star (ψ x)`. -/
def conjDirichletChar {q : ℕ} (ψ : DirichletCharacter ℂ q) : DirichletCharacter ℂ q where
  toFun x := star (ψ x)
  map_one' := by simp
  map_mul' x y := by simp [map_mul]
  map_nonunit' x hx := by simp [ψ.map_nonunit hx]

lemma star_conjDirichletChar_apply {q : ℕ} (ψ : DirichletCharacter ℂ q) (x : ZMod q) :
    star (conjDirichletChar ψ x) = ψ x :=
  star_star (ψ x)

/-- Product of `f` and a Dirichlet character `ψ` is 1-bounded multiplicative with value `1` at `1`. -/
private lemma isBoundedMult_mul_char {f : ℕ → ℂ} (hf : IsBoundedMult f) {d : ℕ}
    (ψ : DirichletCharacter ℂ d) :
    IsBoundedMult (fun n => f n * ψ (n : ZMod d)) := by
  refine ⟨fun n hn => ?_, fun a b ha hb hcop => ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul (hf.1 n hn) (norm_dirichletChar_le_one ψ n) (norm_nonneg _) zero_le_one).trans
      (by norm_num)
  · dsimp only
    rw [hf.2 a b ha hb hcop, Nat.cast_mul, map_mul]; ring

/-- Elementary bound `2 ^ g.primeFactors.card ≤ g` for `1 ≤ g`. -/
private lemma two_pow_card_primeFactors_le {g : ℕ} (hg : 1 ≤ g) :
    2 ^ g.primeFactors.card ≤ g := by
  have hprod := Nat.prod_factorization_pow_eq_self (by omega : g ≠ 0)
  rw [Finsupp.prod, Nat.support_factorization] at hprod
  calc 2 ^ g.primeFactors.card = ∏ _p ∈ g.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ g.primeFactors, p ^ (g.factorization p) := by
        refine Finset.prod_le_prod fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpos : 1 ≤ g.factorization p := by
          have hne : g.factorization p ≠ 0 :=
            Finsupp.mem_support_iff.mp (Nat.support_factorization g ▸ hp)
          omega
        calc 2 ≤ p := hpr.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (g.factorization p) := Nat.pow_le_pow_right hpr.pos hpos
    _ = g := hprod

/-- Step 1 of `nonsmall_calDist_le`: from a large arithmetic-progression sum of `f` inside `[1, X]`,
factor out `g = gcd(u, d)`, truncate the `g`-smooth part at `Y^8`, expand coprimality & congruence
via Dirichlet characters mod `d`, and pigeonhole to a character initial sum on `[1, M₁]`. -/
private lemma exists_char_init_of_large_ap
    {X : ℕ} {Y : ℝ} (hX4000 : 4000 ≤ X) (hY_ge1000 : 1000 ≤ Y)
    (hlogY_ge100 : 100 ≤ Real.log Y) (hY_le_logX : Y ≤ Real.log (X : ℝ))
    {f : ℕ → ℂ} (hf : IsBoundedMult f)
    {u d k : ℕ} (hu0 : 0 < u) (hd0 : 0 < d) (_hk0 : 0 < k)
    (hbound : u + (k - 1) * d ≤ X)
    (hbig : (X : ℝ) / Y < ‖∑ i ∈ Finset.range k, f (u + i * d)‖) :
    (d : ℝ) ≤ 2 * Y ∧
    ∃ (a : ℕ) (ψ : DirichletCharacter ℂ d) (M₁ : ℕ),
      0 < a ∧ (a : ℝ) ≤ Y ^ (8 : ℝ) ∧ M₁ ≤ X ∧ (M₁ : ℝ) ≤ (X : ℝ) / (a : ℝ) ∧
      (X : ℝ) / (72 * Y ^ 2 * Real.log Y * (a : ℝ)) <
        ‖∑ m ∈ Finset.Icc 1 M₁, f m * ψ (m : ZMod d)‖ := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hY_pos : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y := by linarith
  have hX_div_Y_ge : (100 : ℝ) ≤ (X : ℝ) / Y := by
    rw [le_div_iff₀ hY_pos]
    have h2 : Real.log ((X : ℝ) / 200) ≤ (X : ℝ) / 200 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    rw [Real.log_div hX_pos.ne' (by norm_num)] at h2
    have hlog200 : Real.log 200 ≤ 10 := by
      have : (200 : ℝ) ≤ Real.exp 10 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 5
        simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
    have hX4000R : (4000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4000
    linarith
  have hk_gt : (X : ℝ) / Y < (k : ℝ) := by
    have hle : ‖∑ i ∈ Finset.range k, f (u + i * d)‖ ≤ (k : ℝ) := by
      calc ‖∑ i ∈ Finset.range k, f (u + i * d)‖
          ≤ ∑ i ∈ Finset.range k, ‖f (u + i * d)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range k, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => hf.1 _ (by omega)
        _ = (k : ℝ) := by simp
    linarith
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast this.le
  have hd_le_2Y : (d : ℝ) ≤ 2 * Y := by
    have hk1 : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
      have : k ≤ 2 * (k - 1) := by omega
      have hR : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hmul : ((k - 1 : ℕ) : ℝ) * (d : ℝ) ≤ (X : ℝ) := by
      have : (k - 1) * d ≤ X := by omega
      exact_mod_cast this
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
    have h1 : ((X : ℝ) / (2 * Y)) * (d : ℝ) ≤ (X : ℝ) := by
      calc ((X : ℝ) / (2 * Y)) * (d : ℝ) = ((X : ℝ) / Y / 2) * (d : ℝ) := by ring
        _ ≤ ((k : ℝ) / 2) * (d : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hd_pos.le
        _ ≤ ((k - 1 : ℕ) : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_right hk1 hd_pos.le
        _ ≤ (X : ℝ) := hmul
    have h2 : (X : ℝ) * (d : ℝ) ≤ (X : ℝ) * (2 * Y) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Y)
      have hne : (2 * Y : ℝ) ≠ 0 := by positivity
      have heq : 2 * Y * (((X : ℝ) / (2 * Y)) * (d : ℝ)) = (X : ℝ) * (d : ℝ) := by field_simp [hne]
      linarith
    nlinarith [hX_pos]
  refine ⟨hd_le_2Y, ?_⟩
  -- Factor out g = gcd(u, d): u = g * u', d = g * d', Coprime u' d'
  set g : ℕ := Nat.gcd u d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hu0
  have hg_dvd_u : g ∣ u := Nat.gcd_dvd_left u d
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right u d
  set u' : ℕ := u / g
  set d' : ℕ := d / g
  have hgu : g * u' = u := Nat.mul_div_cancel' hg_dvd_u
  have hgd : g * d' = d := Nat.mul_div_cancel' hg_dvd_d
  have hu'0 : 0 < u' := by nlinarith
  have hd'0 : 0 < d' := by nlinarith
  have hcop_u'd' : Nat.Coprime u' d' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hg_le_2Y : (g : ℝ) ≤ 2 * Y := by
    have : g ≤ d := Nat.le_of_dvd hd0 hg_dvd_d
    exact (Nat.cast_le.mpr this).trans hd_le_2Y
  -- Truncate indices i ∈ range k where divSmoothPart g (u' + i * d') > Y^8
  set Tg : ℝ := Y ^ (8 : ℝ)
  have hTg_ge1 : 1 ≤ Tg := Real.one_le_rpow (by linarith) (by norm_num)
  let I_big : Finset ℕ := (Finset.range k).filter (fun i : ℕ => Tg < (divSmoothPart g (u' + i * d') : ℝ))
  let I_sm : Finset ℕ := (Finset.range k).filter (fun i : ℕ => (divSmoothPart g (u' + i * d') : ℝ) ≤ Tg)
  have hI_split : ∑ i ∈ Finset.range k, f (u + i * d) =
      (∑ i ∈ I_sm, f (u + i * d)) + (∑ i ∈ I_big, f (u + i * d)) := by
    rw [← Finset.sum_union]
    · congr 1; ext i; simp only [I_sm, I_big, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi
        by_cases hle : (divSmoothPart g (u' + i * d') : ℝ) ≤ Tg
        · exact Or.inl ⟨hi, hle⟩
        · exact Or.inr ⟨hi, lt_of_not_ge hle⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rw [Finset.disjoint_left]
      intro i h1 h2
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      linarith
  -- Bound |I_big| ≤ X / (2 * Y) using sum_inv_divSmooth_tail_le
  have hI_big_card : (I_big.card : ℝ) ≤ (X : ℝ) / (2 * Y) := by
    let φ : ℕ → ℕ := fun i => u' + i * d'
    have hφ_inj : Set.InjOn φ (I_big : Set ℕ) := by
      intro i₁ _ i₂ _ heq
      dsimp only [φ] at heq
      exact Nat.eq_of_mul_eq_mul_right hd'0 (Nat.add_left_cancel heq)
    let N_big : Finset ℕ := (Finset.Icc 1 X).filter (fun n : ℕ => Tg < (divSmoothPart g n : ℝ))
    have hφ_maps : I_big.image φ ⊆ N_big := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
      rcases Finset.mem_filter.mp hi with ⟨hi_r, hgt⟩
      have hi_lt : i < k := Finset.mem_range.mp hi_r
      have hleX : u' + i * d' ≤ X := by
        have h1 : g * (u' + i * d') = u + i * d := by
          calc g * (u' + i * d') = g * u' + i * (g * d') := by ring
            _ = u + i * d := by rw [hgu, hgd]
        have h2 : u + i * d ≤ X := by
          have : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
          omega
        calc u' + i * d' ≤ g * (u' + i * d') := Nat.le_mul_of_pos_left _ hg_pos
          _ = u + i * d := h1
          _ ≤ X := h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.add_pos_left hu'0 _, hleX⟩, hgt⟩
    let A_big : Finset ℕ := (Finset.Icc 1 X).filter
      (fun a : ℕ => (∀ p ∈ a.primeFactors, p ∣ g) ∧ Tg < (a : ℝ))
    have hN_sub : N_big ⊆ A_big.biUnion (fun a => (Finset.Icc 1 (X / a)).image (fun m => a * m)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hI, hgt⟩
      rcases Finset.mem_Icc.mp hI with ⟨hn1, hnX⟩
      set a := divSmoothPart g n
      set m := divCoprimePart g n
      have ham : a * m = n := divSmoothPart_mul_divCoprimePart g hn1
      have ha_pos : 0 < a := divSmoothPart_pos g n
      have hm_pos : 0 < m := divCoprimePart_pos g n
      have ha_leX : a ≤ X := (Nat.le_mul_of_pos_right a hm_pos).trans (ham.le.trans hnX)
      have hm_le : m ≤ X / a := (Nat.le_div_iff_mul_le ha_pos).mpr (by rw [mul_comm, ham]; exact hnX)
      exact Finset.mem_biUnion.mpr ⟨a,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_leX⟩,
          divSmoothPart_primeFactors_dvd g n, hgt⟩,
        Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, ham⟩⟩
    have hcard_le : (I_big.card : ℝ) ≤ (X : ℝ) * ∑ a ∈ A_big, (1 : ℝ) / (a : ℝ) := by
      have h1 : I_big.card ≤ N_big.card := by
        rw [← Finset.card_image_of_injOn hφ_inj]
        exact Finset.card_le_card hφ_maps
      have h2 : N_big.card ≤ ∑ a ∈ A_big, (X / a) := by
        calc N_big.card
            ≤ (A_big.biUnion (fun a => (Finset.Icc 1 (X / a)).image (fun m => a * m))).card :=
              Finset.card_le_card hN_sub
          _ ≤ ∑ a ∈ A_big, ((Finset.Icc 1 (X / a)).image (fun m => a * m)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ a ∈ A_big, (Finset.Icc 1 (X / a)).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = ∑ a ∈ A_big, (X / a) := by
              refine Finset.sum_congr rfl fun _ _ => ?_; simp [Nat.card_Icc]
      have h3 : ((∑ a ∈ A_big, (X / a) : ℕ) : ℝ) ≤ (X : ℝ) * ∑ a ∈ A_big, (1 : ℝ) / (a : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun a ha => ?_
        have ha_pos : (0 : ℝ) < (a : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        have hdiv : ((X / a : ℕ) : ℝ) ≤ (X : ℝ) / (a : ℝ) := Nat.cast_div_le
        linarith [show (X : ℝ) * (1 / (a : ℝ)) = (X : ℝ) / (a : ℝ) by ring]
      exact (Nat.cast_le.mpr (h1.trans h2)).trans h3
    have htail := sum_inv_divSmooth_tail_le hg_pos hTg_ge1 X
    have h4ω : (4 : ℝ) ^ g.primeFactors.card ≤ 4 * Y ^ 2 := by
      have h2ω : (2 : ℝ) ^ g.primeFactors.card ≤ 2 * Y :=
        (by exact_mod_cast two_pow_card_primeFactors_le hg_pos :
          (2 : ℝ) ^ g.primeFactors.card ≤ (g : ℝ)).trans hg_le_2Y
      have hsq : (4 : ℝ) ^ g.primeFactors.card = ((2 : ℝ) ^ g.primeFactors.card) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hsq]
      calc ((2 : ℝ) ^ g.primeFactors.card) ^ 2 ≤ (2 * Y) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h2ω 2
        _ = 4 * Y ^ 2 := by ring
    have hTg_pow : Tg ^ (-(1 / 2 : ℝ)) = Y ^ (-4 : ℝ) := by
      dsimp only [Tg]
      rw [← Real.rpow_mul hY_pos.le]; congr 1; norm_num
    have hprod_le : Tg ^ (-(1 / 2 : ℝ)) * (4 : ℝ) ^ g.primeFactors.card ≤ 1 / (2 * Y) := by
      rw [hTg_pow]
      calc Y ^ (-4 : ℝ) * (4 : ℝ) ^ g.primeFactors.card
          ≤ Y ^ (-4 : ℝ) * (4 * Y ^ 2) := mul_le_mul_of_nonneg_left h4ω (by positivity)
        _ = 4 / Y ^ 2 := by
            have h1 : Y ^ (-4 : ℝ) = (Y ^ 4)⁻¹ := by
              rw [Real.rpow_neg hY_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            rw [h1]; field_simp [hY_pos.ne']
        _ ≤ 1 / (2 * Y) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [hY_ge1000]
    calc (I_big.card : ℝ) ≤ (X : ℝ) * ∑ a ∈ A_big, (1 : ℝ) / (a : ℝ) := hcard_le
      _ ≤ (X : ℝ) * (Tg ^ (-(1 / 2 : ℝ)) * (4 : ℝ) ^ g.primeFactors.card) :=
          mul_le_mul_of_nonneg_left htail hX_pos.le
      _ ≤ (X : ℝ) * (1 / (2 * Y)) := mul_le_mul_of_nonneg_left hprod_le hX_pos.le
      _ = (X : ℝ) / (2 * Y) := by ring
  have hI_sm_big : (X : ℝ) / (2 * Y) < ‖∑ i ∈ I_sm, f (u + i * d)‖ := by
    have hbig_bd : ‖∑ i ∈ I_big, f (u + i * d)‖ ≤ (X : ℝ) / (2 * Y) := by
      calc ‖∑ i ∈ I_big, f (u + i * d)‖
          ≤ ∑ i ∈ I_big, ‖f (u + i * d)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ I_big, (1 : ℝ) := Finset.sum_le_sum fun i _ => hf.1 _ (by omega)
        _ = (I_big.card : ℝ) := by simp
        _ ≤ (X : ℝ) / (2 * Y) := hI_big_card
    have htri := norm_add_le (∑ i ∈ I_sm, f (u + i * d)) (∑ i ∈ I_big, f (u + i * d))
    rw [← hI_split] at htri
    have hhalf : (X : ℝ) / Y = 2 * ((X : ℝ) / (2 * Y)) := by ring
    linarith
  -- Group I_sm by a = divSmoothPart g (u' + i * d') ∈ A_sm ⊆ Icc 1 ⌊Tg⌋₊
  let A_sm : Finset ℕ := (Finset.Icc 1 ⌊Tg⌋₊).filter
    (fun a : ℕ => (∀ p ∈ a.primeFactors, p ∣ g) ∧ Nat.Coprime a d')
  have hgroup_sm : ∑ i ∈ I_sm, f (u + i * d) =
      ∑ a ∈ A_sm, f (g * a) *
        ∑ m ∈ (Finset.Ioc ((u' - 1) / a) ((u' + (k - 1) * d') / a)).filter
          (fun m : ℕ => Nat.Coprime m g ∧ (a * m) % d' = u' % d'), f m := by
    have hfiber : ∀ i ∈ I_sm,
        let a := divSmoothPart g (u' + i * d')
        let m := divCoprimePart g (u' + i * d')
        a ∈ A_sm ∧ m ∈ (Finset.Ioc ((u' - 1) / a) ((u' + (k - 1) * d') / a)).filter
          (fun m : ℕ => Nat.Coprime m g ∧ (a * m) % d' = u' % d') ∧
        f (u + i * d) = f (g * a) * f m := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hi_r, hle_Tg⟩
      have hi_lt : i < k := Finset.mem_range.mp hi_r
      set a := divSmoothPart g (u' + i * d')
      set m := divCoprimePart g (u' + i * d')
      have hpos_val : 0 < u' + i * d' := Nat.add_pos_left hu'0 _
      have ham : a * m = u' + i * d' := divSmoothPart_mul_divCoprimePart g hpos_val
      have ha_pos : 0 < a := divSmoothPart_pos g _
      have hm_pos : 0 < m := divCoprimePart_pos g _
      have ha_cop_d' : Nat.Coprime a d' := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        let p := (Nat.gcd a d').minFac
        have hp := Nat.minFac_prime hne
        have hpd := Nat.minFac_dvd (Nat.gcd a d')
        have hpa : p ∣ a := hpd.trans (Nat.gcd_dvd_left _ _)
        have hpd' : p ∣ d' := hpd.trans (Nat.gcd_dvd_right _ _)
        have hp_sum : p ∣ u' + i * d' := by rw [← ham]; exact hpa.trans (dvd_mul_right a m)
        have hpu' : p ∣ u' := (Nat.dvd_add_left (hpd'.trans (dvd_mul_left d' i))).mp hp_sum
        have hpg : p ∣ Nat.gcd u' d' := Nat.dvd_gcd hpu' hpd'
        rw [hcop_u'd'.gcd_eq_one] at hpg
        exact hp.ne_one (Nat.dvd_one.mp hpg)
      have ha_mem : a ∈ A_sm := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha_pos, Nat.le_floor hle_Tg⟩,
          divSmoothPart_primeFactors_dvd g _, ha_cop_d'⟩
      have hm_lo : (u' - 1) / a < m := by
        rw [Nat.div_lt_iff_lt_mul ha_pos]
        have : u' ≤ a * m := by omega
        rw [mul_comm]; omega
      have hm_hi : m ≤ (u' + (k - 1) * d') / a := by
        rw [Nat.le_div_iff_mul_le ha_pos, mul_comm, ham]
        have : i * d' ≤ (k - 1) * d' := Nat.mul_le_mul_right d' (by omega)
        omega
      have hmod : (a * m) % d' = u' % d' := by
        rw [ham, Nat.add_mul_mod_self_right]
      have hcop_ga_m : Nat.Coprime (g * a) m :=
        (coprime_divCoprimePart g _).symm.mul_left (coprime_divSmoothPart_divCoprimePart g _)
      have hmul_eq : u + i * d = (g * a) * m := by
        calc u + i * d = g * u' + i * (g * d') := by rw [hgu, hgd]
          _ = g * (u' + i * d') := by ring
          _ = g * (a * m) := by rw [ham]
          _ = (g * a) * m := by ring
      refine ⟨ha_mem, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm_lo, hm_hi⟩,
        coprime_divCoprimePart g _, hmod⟩, ?_⟩
      rw [hmul_eq, hf.2 (g * a) m (Nat.mul_pos hg_pos ha_pos) hm_pos hcop_ga_m]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => divSmoothPart g (u' + i * d'))
      (t := A_sm) (fun i hi => (hfiber i hi).1)]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    have ha_spec := Finset.mem_filter.mp ha
    have ha_pos : 0 < a := (Finset.mem_Icc.mp ha_spec.1).1
    refine Finset.sum_bij (fun i _ => divCoprimePart g (u' + i * d')) ?_ ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hi_sm, hdiv_eq⟩
      have hfib := (hfiber i hi_sm).2.1
      rwa [hdiv_eq] at hfib
    · intro i₁ hi₁ i₂ hi₂ hmeq
      rcases Finset.mem_filter.mp hi₁ with ⟨_, heq1⟩
      rcases Finset.mem_filter.mp hi₂ with ⟨_, heq2⟩
      have h1 := divSmoothPart_mul_divCoprimePart g (Nat.add_pos_left hu'0 (i₁ * d'))
      have h2 := divSmoothPart_mul_divCoprimePart g (Nat.add_pos_left hu'0 (i₂ * d'))
      rw [heq1] at h1; rw [heq2, ← hmeq] at h2
      have hsum_eq : u' + i₁ * d' = u' + i₂ * d' := h1.symm.trans h2
      exact Nat.eq_of_mul_eq_mul_right hd'0 (Nat.add_left_cancel hsum_eq)
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hIoc, hm_cop, hmod⟩
      rcases Finset.mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
      have ham_ge : u' ≤ a * m := by
        have h1 := (Nat.div_lt_iff_lt_mul ha_pos).mp hlo
        rw [mul_comm] at h1; omega
      have ham_le : a * m ≤ u' + (k - 1) * d' := by
        have h1 := (Nat.le_div_iff_mul_le ha_pos).mp hhi
        rw [mul_comm] at h1; exact h1
      have hdvd_diff : d' ∣ a * m - u' :=
        (Nat.modEq_iff_dvd' ham_ge).mp hmod.symm
      set i := (a * m - u') / d'
      have hi_eq : u' + i * d' = a * m := by
        have h1 : d' * i = a * m - u' := Nat.mul_div_cancel' hdvd_diff
        have h2 : i * d' = a * m - u' := by rw [mul_comm]; exact h1
        omega
      have hi_lt : i < k := by
        have h1 : i * d' ≤ (k - 1) * d' := by omega
        have h2 : i ≤ k - 1 := Nat.le_of_mul_le_mul_right h1 hd'0
        omega
      have hm_pos : 0 < m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at ham_ge; omega
      have huniq := divSmoothPart_divCoprimePart_unique g ha_pos hm_pos ha_spec.2.1 hm_cop
      rw [← hi_eq] at huniq
      have ha_leTg : (a : ℝ) ≤ Tg :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp ha_spec.1).2).trans (Nat.floor_le (by positivity))
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt,
        by rwa [huniq.1]⟩, huniq.1⟩, huniq.2⟩
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hi_sm, hdiv_eq⟩
      have hfib := (hfiber i hi_sm).2.2
      rwa [hdiv_eq] at hfib
  -- Pigeonhole over a ∈ A_sm using ∑_{a ≤ Tg} 1/a ≤ 9 * log Y
  have hharm_Tg : ∑ a ∈ A_sm, (1 : ℝ) / (a : ℝ) ≤ 9 * Real.log Y := by
    have hfl_ge1 : 1 ≤ ⌊Tg⌋₊ := Nat.le_floor hTg_ge1
    have hsub : A_sm ⊆ Finset.Icc 1 ⌊Tg⌋₊ := Finset.filter_subset _ _
    calc ∑ a ∈ A_sm, (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 ⌊Tg⌋₊, (1 : ℝ) / (a : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ Real.log (⌊Tg⌋₊ : ℝ) + 1 := sum_inv_Icc_le_log_add_one hfl_ge1
      _ ≤ Real.log Tg + 1 := by
          have hfl_pos : (0 : ℝ) < (⌊Tg⌋₊ : ℝ) := by exact_mod_cast hfl_ge1
          linarith [Real.log_le_log hfl_pos (Nat.floor_le (by positivity))]
      _ = 8 * Real.log Y + 1 := by dsimp only [Tg]; rw [Real.log_rpow hY_pos]
      _ ≤ 9 * Real.log Y := by linarith
  have hex_a : ∃ a ∈ A_sm,
      (X : ℝ) / (18 * Y * Real.log Y * (a : ℝ)) <
        ‖∑ m ∈ (Finset.Ioc ((u' - 1) / a) ((u' + (k - 1) * d') / a)).filter
          (fun m : ℕ => Nat.Coprime m g ∧ (a * m) % d' = u' % d'), f m‖ := by
    by_contra hall
    push Not at hall
    have hle : ‖∑ i ∈ I_sm, f (u + i * d)‖ ≤ (X : ℝ) / (2 * Y) := by
      rw [hgroup_sm]
      calc ‖∑ a ∈ A_sm, f (g * a) * _‖
          ≤ ∑ a ∈ A_sm, ‖f (g * a) * _‖ := norm_sum_le _ _
        _ ≤ ∑ a ∈ A_sm, ((X : ℝ) / (18 * Y * Real.log Y)) * ((1 : ℝ) / (a : ℝ)) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha_pos : 0 < a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
            rw [norm_mul]
            calc ‖f (g * a)‖ * ‖∑ m ∈ _, f m‖
                ≤ 1 * ((X : ℝ) / (18 * Y * Real.log Y * (a : ℝ))) :=
                  mul_le_mul (hf.1 _ (Nat.mul_pos hg_pos ha_pos)) (hall a ha) (norm_nonneg _) zero_le_one
              _ = ((X : ℝ) / (18 * Y * Real.log Y)) * ((1 : ℝ) / (a : ℝ)) := by ring
        _ = ((X : ℝ) / (18 * Y * Real.log Y)) * ∑ a ∈ A_sm, (1 : ℝ) / (a : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((X : ℝ) / (18 * Y * Real.log Y)) * (9 * Real.log Y) :=
            mul_le_mul_of_nonneg_left hharm_Tg (by positivity)
        _ = (X : ℝ) / (2 * Y) := by field_simp [hY_pos.ne', hlogY_pos.ne']; ring
    linarith
  obtain ⟨a, ha_mem, ha_big⟩ := hex_a
  have ha_spec := Finset.mem_filter.mp ha_mem
  have ha_pos : 0 < a := (Finset.mem_Icc.mp ha_spec.1).1
  have ha_leTg : (a : ℝ) ≤ Tg :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp ha_spec.1).2).trans (Nat.floor_le (by positivity))
  let A_lo : ℕ := (u' - 1) / a
  let B_hi : ℕ := (u' + (k - 1) * d') / a
  have hB_le : (B_hi : ℝ) ≤ (X : ℝ) / (a : ℝ) := by
    have h1 : u' + (k - 1) * d' ≤ X := by
      have h2 : g * (u' + (k - 1) * d') = u + (k - 1) * d := by
        calc g * (u' + (k - 1) * d') = g * u' + (k - 1) * (g * d') := by ring
          _ = u + (k - 1) * d := by rw [hgu, hgd]
      calc u' + (k - 1) * d' ≤ g * (u' + (k - 1) * d') := Nat.le_mul_of_pos_left _ hg_pos
        _ = u + (k - 1) * d := h2
        _ ≤ X := hbound
    have h2 : B_hi ≤ X / a := Nat.div_le_div_right h1
    exact (Nat.cast_le.mpr h2).trans Nat.cast_div_le
  -- Expand congruence & coprimality via Dirichlet characters mod d
  have : NeZero d := ⟨by omega⟩
  have hd'_dvd_d : d' ∣ d := ⟨g, by rw [mul_comm, hgd]⟩
  let S_res : Finset (ZMod d)ˣ := Finset.univ.filter
    (fun r : (ZMod d)ˣ => (a * (r : ZMod d).val) % d' = u' % d')
  have hind : ∀ m : ℕ,
      (if Nat.Coprime m g ∧ (a * m) % d' = u' % d' then (1 : ℂ) else 0) =
      ∑ ψ : DirichletCharacter ℂ d,
        (((d.totient : ℂ))⁻¹ * ∑ r ∈ S_res, star (ψ (r : ZMod d))) * ψ (m : ZMod d) := by
    intro m
    have hφ_ne : (d.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd0).ne'
    have hswap : ∑ ψ : DirichletCharacter ℂ d,
          (((d.totient : ℂ))⁻¹ * ∑ r ∈ S_res, star (ψ (r : ZMod d))) * ψ (m : ZMod d) =
        ((d.totient : ℂ))⁻¹ * ∑ r ∈ S_res,
          ∑ ψ : DirichletCharacter ℂ d, star (ψ (r : ZMod d)) * ψ (m : ZMod d) := by
      calc ∑ ψ : DirichletCharacter ℂ d,
            (((d.totient : ℂ))⁻¹ * ∑ r ∈ S_res, star (ψ (r : ZMod d))) * ψ (m : ZMod d)
          = ∑ ψ : DirichletCharacter ℂ d, ∑ r ∈ S_res,
              ((d.totient : ℂ))⁻¹ * (star (ψ (r : ZMod d)) * ψ (m : ZMod d)) := by
            refine Finset.sum_congr rfl fun ψ _ => ?_
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        _ = ∑ r ∈ S_res, ∑ ψ : DirichletCharacter ℂ d,
              ((d.totient : ℂ))⁻¹ * (star (ψ (r : ZMod d)) * ψ (m : ZMod d)) := Finset.sum_comm
        _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    by_cases hm_cop : Nat.Coprime m d
    · let vm : (ZMod d)ˣ := ZMod.unitOfCoprime m hm_cop
      have hvm : (vm : ZMod d) = (m : ZMod d) := ZMod.coe_unitOfCoprime m hm_cop
      simp_rw [← hvm, sum_dirichletChar_orthog d]
      have hvm_mem : vm ∈ S_res ↔ Nat.Coprime m g ∧ (a * m) % d' = u' % d' := by
        simp only [S_res, Finset.mem_filter, Finset.mem_univ, true_and]
        have hmg : Nat.Coprime m g := hm_cop.coprime_dvd_right hg_dvd_d
        have hval : (vm : ZMod d).val = m % d := by rw [hvm, ZMod.val_natCast]
        have hmod_eq : (a * (vm : ZMod d).val) % d' = (a * m) % d' := by
          rw [hval, Nat.mul_mod, Nat.mod_mod_of_dvd m hd'_dvd_d, ← Nat.mul_mod]
        constructor
        · intro h; exact ⟨hmg, hmod_eq.symm.trans h⟩
        · intro h; exact hmod_eq.trans h.2
      by_cases hcond : Nat.Coprime m g ∧ (a * m) % d' = u' % d'
      · have hvm_in : vm ∈ S_res := hvm_mem.mpr hcond
        have hL : (if Nat.Coprime m g ∧ (a * m) % d' = u' % d' then (1 : ℂ) else 0) = 1 := by
          split_ifs; rfl
        rw [hL, Finset.sum_ite_eq']
        simp only [hvm_in, ↓reduceIte, inv_mul_cancel₀ hφ_ne]
      · have hvm_out : vm ∉ S_res := fun h => hcond (hvm_mem.mp h)
        have hL : (if Nat.Coprime m g ∧ (a * m) % d' = u' % d' then (1 : ℂ) else 0) = 0 := by
          split_ifs; rfl
        rw [hL, Finset.sum_ite_eq']
        simp only [hvm_out, ↓reduceIte, mul_zero]
    · have hnot_cond : ¬ (Nat.Coprime m g ∧ (a * m) % d' = u' % d') := by
        rintro ⟨hmg, hmod⟩
        apply hm_cop
        rw [← hgd]
        refine hmg.mul_right ?_
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        let p := (Nat.gcd m d').minFac
        have hp := Nat.minFac_prime hne
        have hpd := Nat.minFac_dvd (Nat.gcd m d')
        have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_left _ _)
        have hpd' : p ∣ d' := hpd.trans (Nat.gcd_dvd_right _ _)
        have hpa_m : p ∣ a * m := hpm.trans (dvd_mul_left m a)
        have hpu' : p ∣ u' := by
          have h1 : (a * m) % p = 0 := Nat.mod_eq_zero_of_dvd hpa_m
          have h2 : u' % p = (u' % d') % p := (Nat.mod_mod_of_dvd u' hpd').symm
          have h3 : (a * m) % p = ((a * m) % d') % p := (Nat.mod_mod_of_dvd (a * m) hpd').symm
          exact Nat.dvd_of_mod_eq_zero (by rw [h2, ← hmod, ← h3, h1])
        have hpg : p ∣ Nat.gcd u' d' := Nat.dvd_gcd hpu' hpd'
        rw [hcop_u'd'.gcd_eq_one] at hpg
        exact hp.ne_one (Nat.dvd_one.mp hpg)
      simp only [hnot_cond, ↓reduceIte]
      have hnu : ¬ IsUnit (m : ZMod d) := by
        intro hu
        exact hm_cop ((ZMod.isUnit_iff_coprime m d).mp hu)
      have hzero : ∀ ψ : DirichletCharacter ℂ d, ψ (m : ZMod d) = 0 := fun ψ => ψ.map_nonunit hnu
      simp [hzero]
  have hchar_expand :
      ∑ m ∈ (Finset.Ioc A_lo B_hi).filter (fun m : ℕ => Nat.Coprime m g ∧ (a * m) % d' = u' % d'), f m =
      ∑ ψ : DirichletCharacter ℂ d,
        (((d.totient : ℂ))⁻¹ * ∑ r ∈ S_res, star (ψ (r : ZMod d))) *
          ∑ m ∈ Finset.Ioc A_lo B_hi, f m * ψ (m : ZMod d) := by
    rw [Finset.sum_filter]
    have h1 : ∑ m ∈ Finset.Ioc A_lo B_hi,
          (if Nat.Coprime m g ∧ (a * m) % d' = u' % d' then f m else 0) =
        ∑ m ∈ Finset.Ioc A_lo B_hi, ∑ ψ : DirichletCharacter ℂ d,
          (((d.totient : ℂ))⁻¹ * ∑ r ∈ S_res, star (ψ (r : ZMod d))) * (f m * ψ (m : ZMod d)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have hfm : (if Nat.Coprime m g ∧ (a * m) % d' = u' % d' then f m else 0) =
          f m * (if Nat.Coprime m g ∧ (a * m) % d' = u' % d' then (1 : ℂ) else 0) := by
        split_ifs <;> ring
      rw [hfm, hind m, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ => by ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ _ => (Finset.mul_sum _ _ _).symm
  have hcoeff_le : ∀ ψ : DirichletCharacter ℂ d,
      ‖((d.totient : ℂ))⁻¹ * ∑ r ∈ S_res, star (ψ (r : ZMod d))‖ ≤ 1 := by
    intro ψ
    have hφ_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd0
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (d.totient : ℝ)⁻¹ * ‖∑ r ∈ S_res, star (ψ (r : ZMod d))‖
        ≤ (d.totient : ℝ)⁻¹ * ∑ r ∈ S_res, ‖star (ψ (r : ZMod d))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hφ_pos.le)
      _ ≤ (d.totient : ℝ)⁻¹ * ∑ _r ∈ S_res, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => by
            rw [norm_star, ← ZMod.natCast_zmod_val (r : ZMod d)]
            exact norm_dirichletChar_le_one ψ _) (inv_nonneg.mpr hφ_pos.le)
      _ = (d.totient : ℝ)⁻¹ * (S_res.card : ℝ) := by simp
      _ ≤ (d.totient : ℝ)⁻¹ * (d.totient : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hφ_pos.le)
          have hcard : S_res.card ≤ Fintype.card (ZMod d)ˣ := Finset.card_le_univ S_res
          rw [ZMod.card_units_eq_totient] at hcard
          exact_mod_cast hcard
      _ = 1 := inv_mul_cancel₀ hφ_pos.ne'
  have hcard_char : (Fintype.card (DirichletCharacter ℂ d) : ℝ) ≤ 2 * Y := by
    have h1 : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
    rw [h1]
    exact (Nat.cast_le.mpr (Nat.totient_le d)).trans hd_le_2Y
  have hex_ψ : ∃ ψ : DirichletCharacter ℂ d,
      (X : ℝ) / (36 * Y ^ 2 * Real.log Y * (a : ℝ)) <
        ‖∑ m ∈ Finset.Ioc A_lo B_hi, f m * ψ (m : ZMod d)‖ := by
    by_contra hall
    push Not at hall
    have hle : ‖∑ m ∈ (Finset.Ioc A_lo B_hi).filter (fun m : ℕ => Nat.Coprime m g ∧ (a * m) % d' = u' % d'), f m‖ ≤
        (X : ℝ) / (18 * Y * Real.log Y * (a : ℝ)) := by
      rw [hchar_expand]
      calc ‖∑ ψ : DirichletCharacter ℂ d, _‖
          ≤ ∑ ψ : DirichletCharacter ℂ d, ‖(((d.totient : ℂ))⁻¹ * ∑ r ∈ S_res, star (ψ (r : ZMod d))) *
              ∑ m ∈ Finset.Ioc A_lo B_hi, f m * ψ (m : ZMod d)‖ := norm_sum_le _ _
        _ ≤ ∑ _ψ : DirichletCharacter ℂ d, ((X : ℝ) / (36 * Y ^ 2 * Real.log Y * (a : ℝ))) := by
            refine Finset.sum_le_sum fun ψ _ => ?_
            rw [norm_mul]
            exact (mul_le_mul (hcoeff_le ψ) (hall ψ) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
        _ = (Fintype.card (DirichletCharacter ℂ d) : ℝ) * ((X : ℝ) / (36 * Y ^ 2 * Real.log Y * (a : ℝ))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * Y) * ((X : ℝ) / (36 * Y ^ 2 * Real.log Y * (a : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_char (by positivity)
        _ = (X : ℝ) / (18 * Y * Real.log Y * (a : ℝ)) := by field_simp [hY_pos.ne', hlogY_pos.ne']; ring
    linarith
  obtain ⟨ψ, hψ_big⟩ := hex_ψ
  have hAB_le : A_lo ≤ B_hi := Nat.div_le_div_right (by omega)
  have hIoc_diff : ∑ m ∈ Finset.Ioc A_lo B_hi, f m * ψ (m : ZMod d) =
      (∑ m ∈ Finset.Icc 1 B_hi, f m * ψ (m : ZMod d)) -
      (∑ m ∈ Finset.Icc 1 A_lo, f m * ψ (m : ZMod d)) := by
    have hunion : Finset.Icc 1 B_hi = Finset.Icc 1 A_lo ∪ Finset.Ioc A_lo B_hi := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hm : m ≤ A_lo
        · exact Or.inl ⟨h1, hm⟩
        · exact Or.inr ⟨Nat.lt_of_not_ge hm, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hAB_le⟩
        · exact ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le A_lo) h1), h2⟩
    have hdisj : Disjoint (Finset.Icc 1 A_lo) (Finset.Ioc A_lo B_hi) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      exact absurd (Finset.mem_Icc.mp h1).2 (not_le_of_gt (Finset.mem_Ioc.mp h2).1)
    rw [hunion, Finset.sum_union hdisj]; ring
  have htri : ‖∑ m ∈ Finset.Ioc A_lo B_hi, f m * ψ (m : ZMod d)‖ ≤
      ‖∑ m ∈ Finset.Icc 1 B_hi, f m * ψ (m : ZMod d)‖ +
      ‖∑ m ∈ Finset.Icc 1 A_lo, f m * ψ (m : ZMod d)‖ := by
    rw [hIoc_diff]; exact norm_sub_le _ _
  have hB_leX : B_hi ≤ X := by
    have : (B_hi : ℝ) ≤ (X : ℝ) := hB_le.trans (div_le_self hX_pos.le (by exact_mod_cast ha_pos))
    exact_mod_cast this
  by_cases hBbig : (X : ℝ) / (72 * Y ^ 2 * Real.log Y * (a : ℝ)) <
      ‖∑ m ∈ Finset.Icc 1 B_hi, f m * ψ (m : ZMod d)‖
  · exact ⟨a, ψ, B_hi, ha_pos, ha_leTg, hB_leX, hB_le, hBbig⟩
  · refine ⟨a, ψ, A_lo, ha_pos, ha_leTg, hAB_le.trans hB_leX,
      (Nat.cast_le.mpr hAB_le).trans hB_le, ?_⟩
    have hhalf : (X : ℝ) / (36 * Y ^ 2 * Real.log Y * (a : ℝ)) =
        2 * ((X : ℝ) / (72 * Y ^ 2 * Real.log Y * (a : ℝ))) := by ring
    linarith

/-- Step 2 of `nonsmall_calDist_le`: apply `HalaszMeanValueHyp` to the large character initial sum
on `[1, M₁]` to extract a real shift `v₀` (`|v₀| ≤ Y^10`) with `archDistSq M₁ (f * ψ) v₀ < 45 log Y`
and `√X ≤ M₁`. -/
private lemma archDistSq_lt_of_large_char_init
    {Ch : ℝ} (hCh_pos : 0 < Ch) {Mh : ℕ}
    (hHal_bd : ∀ M : ℕ, Mh ≤ M → ∀ (h : ℕ → ℂ) (T : ℝ),
      IsBoundedMult h → h 1 = 1 → 1 ≤ T →
      ‖∑ n ∈ Finset.Icc 1 M, h n‖ ≤ (M : ℝ) * Ch *
        (Real.exp (-(1 / 20 : ℝ) * sInf {r : ℝ | ∃ t : ℝ, |t| ≤ T ∧ r = archDistSq M h t})
          + T ^ (-(1 / 4 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))))
    {X : ℕ} (hX_mh : Mh ^ 2 ≤ X) (hX256 : 256 ≤ X)
    (hlogX_ge_e : Real.exp 20000000 ≤ Real.log (X : ℝ))
    (hY_ge_e100 : Real.exp 100 ≤ calY X)
    (hY_ge_big : (2 * Ch + 1) ^ 20 + (4 * Ch + 1) ^ 4 + 1000 * Ch + 1000 ≤ calY X)
    {f : ℕ → ℂ} (hf : IsBoundedMult f) (hf1 : f 1 = 1)
    {d a M₁ : ℕ} (ψ : DirichletCharacter ℂ d)
    (ha_pos : 0 < a) (ha_le : (a : ℝ) ≤ calY X ^ (8 : ℝ))
    (hM1_leXa : (M₁ : ℝ) ≤ (X : ℝ) / (a : ℝ))
    (hM1_big : (X : ℝ) / (72 * calY X ^ 2 * Real.log (calY X) * (a : ℝ)) <
      ‖∑ m ∈ Finset.Icc 1 M₁, f m * ψ (m : ZMod d)‖) :
    (X : ℝ) ^ (1 / 2 : ℝ) ≤ (M₁ : ℝ) ∧
    ∃ v₀ : ℝ, |v₀| ≤ calY X ^ (10 : ℝ) ∧
      archDistSq M₁ (fun n => f n * ψ (n : ZMod d)) v₀ < 45 * Real.log (calY X) := by
  set Y : ℝ := calY X
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge_e
  have hY_pos : 0 < Y := lt_of_lt_of_le (Real.exp_pos 100) hY_ge_e100
  have hlogY_ge100 : 100 ≤ Real.log Y := (Real.le_log_iff_exp_le hY_pos).mpr hY_ge_e100
  have hlogY_pos : 0 < Real.log Y := by linarith
  have hY_ge_1000 : 1000 * Ch + 1000 ≤ Y := by
    have h1 : 0 ≤ (2 * Ch + 1) ^ 20 := by positivity
    have h2 : 0 ≤ (4 * Ch + 1) ^ 4 := by positivity
    linarith
  have ha_posR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hM1_ge_norm : ‖∑ m ∈ Finset.Icc 1 M₁, f m * ψ (m : ZMod d)‖ ≤ (M₁ : ℝ) := by
    calc ‖∑ m ∈ Finset.Icc 1 M₁, f m * ψ (m : ZMod d)‖
        ≤ ∑ m ∈ Finset.Icc 1 M₁, ‖f m * ψ (m : ZMod d)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 M₁, (1 : ℝ) := Finset.sum_le_sum fun m hm =>
          (isBoundedMult_mul_char hf ψ).1 m (Finset.mem_Icc.mp hm).1
      _ = (M₁ : ℝ) := by simp [Nat.card_Icc]
  have hM1_lb : (X : ℝ) / (Y ^ (11 : ℝ)) ≤ (M₁ : ℝ) := by
    have hden : 72 * Y ^ 2 * Real.log Y * (a : ℝ) ≤ Y ^ (11 : ℝ) := by
      have h72 : (72 : ℝ) * Real.log Y ≤ Y := by
        have hsqrt : Real.log Y ≤ 2 * Y ^ (1 / 2 : ℝ) := by
          have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hY_pos (1 / 2 : ℝ))
          rw [Real.log_rpow hY_pos] at this; linarith
        have hY12 : (144 : ℝ) ≤ Y ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hY_pos.le]
          have : (144 : ℝ) ^ 2 ≤ Real.exp 100 := by
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 100) 4
            simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
          linarith
        have hmul : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
          rw [← Real.rpow_add hY_pos]; norm_num
        nlinarith [Real.rpow_pos_of_pos hY_pos (1 / 2 : ℝ)]
      have hpow11 : Y ^ (11 : ℝ) = Y * Y ^ 2 * Y ^ (8 : ℝ) := by
        rw [show (11 : ℝ) = 1 + 2 + 8 by norm_num, Real.rpow_add hY_pos, Real.rpow_add hY_pos,
          Real.rpow_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hpow11]
      have h1 : 72 * Y ^ 2 * Real.log Y ≤ Y * Y ^ 2 := by nlinarith [sq_nonneg Y]
      exact mul_le_mul h1 ha_le ha_posR.le (by positivity)
    have h1 := div_le_div_of_nonneg_left hX_pos.le (by positivity) hden
    linarith
  have hM1_mean : (M₁ : ℝ) * Y ^ (-(11 / 5 : ℝ)) < ‖∑ m ∈ Finset.Icc 1 M₁, f m * ψ (m : ZMod d)‖ := by
    have h72 : 72 * Real.log Y ≤ Y ^ (1 / 5 : ℝ) := by
      have h1 : Real.log Y ≤ 10 * Y ^ (1 / 10 : ℝ) := by
        have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hY_pos (1 / 10 : ℝ))
        rw [Real.log_rpow hY_pos] at this; linarith
      have h2 : (720 : ℝ) ≤ Y ^ (1 / 10 : ℝ) := by
        have hexp10 : Real.exp 10 ≤ Y ^ (1 / 10 : ℝ) := by
          have := Real.rpow_le_rpow (Real.exp_pos 100).le hY_ge_e100 (by norm_num : (0 : ℝ) ≤ 1 / 10)
          rw [← Real.exp_mul] at this; norm_num at this; exact this
        have h720 : (720 : ℝ) ≤ Real.exp 10 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 6
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        linarith
      have hmul : Y ^ (1 / 10 : ℝ) * Y ^ (1 / 10 : ℝ) = Y ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_add hY_pos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hY_pos (1 / 10 : ℝ)]
    have h1 : (M₁ : ℝ) * Y ^ (-(11 / 5 : ℝ)) ≤ (X : ℝ) / (72 * Y ^ 2 * Real.log Y * (a : ℝ)) := by
      have hpow : Y ^ (-(11 / 5 : ℝ)) = (Y ^ 2 * Y ^ (1 / 5 : ℝ))⁻¹ := by
        rw [Real.rpow_neg hY_pos.le, show (11 / 5 : ℝ) = 2 + 1 / 5 by norm_num,
          Real.rpow_add hY_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hpow]
      calc (M₁ : ℝ) * (Y ^ 2 * Y ^ (1 / 5 : ℝ))⁻¹
          ≤ ((X : ℝ) / (a : ℝ)) * (Y ^ 2 * (72 * Real.log Y))⁻¹ := by
            refine mul_le_mul hM1_leXa (inv_anti₀ (by positivity)
              (mul_le_mul_of_nonneg_left h72 (by positivity))) (by positivity) (by positivity)
        _ = (X : ℝ) / (72 * Y ^ 2 * Real.log Y * (a : ℝ)) := by ring
    linarith
  have hM1_ge_sqrt : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (M₁ : ℝ) := by
    have hY11_le_sqrt : Y ^ (11 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : Y ^ (11 : ℝ) ≤ Real.log (X : ℝ) := by
        dsimp only [Y, calY]; rw [← Real.rpow_mul hlogX_pos.le]
        have hlog1 : 1 ≤ Real.log (X : ℝ) := by linarith [Real.add_one_le_exp 20000000]
        exact (Real.rpow_le_rpow_of_exponent_le hlog1
          (by norm_num : (1 / 1000000 : ℝ) * 11 ≤ 1)).trans (by rw [Real.rpow_one])
      have hlog_X14 : Real.log (X : ℝ) ≤ 4 * (X : ℝ) ^ (1 / 4 : ℝ) := by
        have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 4 : ℝ))
        rw [Real.log_rpow hX_pos] at this; linarith
      have hX256R : (4 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
        have h := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hX256 : (256 : ℝ) ≤ (X : ℝ))
          (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have h256 : (256 : ℝ) ^ (1 / 4 : ℝ) = 4 := by
          rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith
      have hmul : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hX_pos (1 / 4 : ℝ)]
    have hmul : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    calc (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ) := by
          rw [eq_div_iff (Real.rpow_pos_of_pos hX_pos _).ne', hmul]
      _ ≤ (X : ℝ) / Y ^ (11 : ℝ) :=
          div_le_div_of_nonneg_left hX_pos.le (by positivity) hY11_le_sqrt
      _ ≤ (M₁ : ℝ) := hM1_lb
  refine ⟨hM1_ge_sqrt, ?_⟩
  have hM1_ge_Mh : Mh ≤ M₁ := by
    have hMh_sq : (Mh : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast hX_mh
    have hMh_le : (Mh : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg _) hX_pos.le]
      exact hMh_sq
    exact_mod_cast (hMh_le.trans hM1_ge_sqrt)
  have hT_ge1 : 1 ≤ Y ^ (10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hhal := hHal_bd M₁ hM1_ge_Mh (fun n => f n * ψ (n : ZMod d)) (Y ^ (10 : ℝ))
    (isBoundedMult_mul_char hf ψ) (by simp [hf1]) hT_ge1
  set S_arch : Set ℝ := {r : ℝ | ∃ v : ℝ, |v| ≤ Y ^ (10 : ℝ) ∧ r = archDistSq M₁ (fun n => f n * ψ (n : ZMod d)) v}
  have hS_ne : S_arch.Nonempty := ⟨archDistSq M₁ (fun n => f n * ψ (n : ZMod d)) 0, 0, by simp; positivity, rfl⟩
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := lt_of_lt_of_le (by positivity) hM1_lb
  have hlogM1_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (M₁ : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hM1_ge_sqrt
    rw [Real.log_rpow hX_pos] at h1; linarith
  have hCh_T : Ch * ((Y ^ (10 : ℝ)) ^ (-(1 / 4 : ℝ))) ≤ (1 / 4 : ℝ) * Y ^ (-(11 / 5 : ℝ)) := by
    rw [← Real.rpow_mul hY_pos.le]
    have hexp : (10 : ℝ) * -(1 / 4 : ℝ) = -(11 / 5 : ℝ) + -(3 / 10 : ℝ) := by norm_num
    rw [hexp, Real.rpow_add hY_pos]
    have h1 : Ch * Y ^ (-(3 / 10 : ℝ)) ≤ 1 / 4 := by
      rw [Real.rpow_neg hY_pos.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h4Ch : 4 * Ch ≤ Y ^ (3 / 10 : ℝ) := by
        have hY14 : 4 * Ch + 1 ≤ Y ^ (1 / 4 : ℝ) := by
          have hpow4 : (4 * Ch + 1) ^ (4 : ℝ) ≤ Y := by
            have hcast : (4 * Ch + 1) ^ (4 : ℝ) = (4 * Ch + 1) ^ (4 : ℕ) := by simp
            rw [hcast]
            have h1' : 0 ≤ (2 * Ch + 1) ^ 20 := by positivity
            linarith
          have h2' := Real.rpow_le_rpow (by positivity) hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_mul (by positivity)] at h2'; norm_num at h2'; exact h2'
        have hmon : Y ^ (1 / 4 : ℝ) ≤ Y ^ (3 / 10 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        linarith
      linarith
    have := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hY_pos (-(11 / 5 : ℝ))).le
    linarith
  have hCh_log : Ch * (Real.log (M₁ : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ (1 / 4 : ℝ) * Y ^ (-(11 / 5 : ℝ)) := by
    have h1 : (Real.log (M₁ : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hlogM1_ge (by norm_num))
    have h2 : ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ 2 * Y ^ (-10 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hlogX_pos.le]
      have hhalf : (1 / 2 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 2 := by
        rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) (by norm_num)]
        have : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        rw [Real.rpow_one] at this; linarith
      have hY10 : (Real.log (X : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ Y ^ (-10 : ℝ) := by
        dsimp only [Y, calY]; rw [← Real.rpow_mul hlogX_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp 20000000])
          (by norm_num : -(1 / 4 : ℝ) ≤ (1 / 1000000 : ℝ) * (-10 : ℝ))
      exact mul_le_mul hhalf hY10 (by positivity) (by norm_num)
    have h3 : 2 * Ch * Y ^ (-10 : ℝ) ≤ (1 / 4 : ℝ) * Y ^ (-(11 / 5 : ℝ)) := by
      have hexp : (-10 : ℝ) = -(11 / 5 : ℝ) + -(39 / 5 : ℝ) := by norm_num
      rw [hexp, Real.rpow_add hY_pos]
      have hY39 : 8 * Ch ≤ Y ^ (39 / 5 : ℝ) := by
        have hY1 : Y ≤ Y ^ (39 / 5 : ℝ) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Y) (by norm_num : (1 : ℝ) ≤ 39 / 5)
        linarith
      have hinv : 2 * Ch * Y ^ (-(39 / 5 : ℝ)) ≤ 1 / 4 := by
        rw [Real.rpow_neg hY_pos.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith
      have := mul_le_mul_of_nonneg_left hinv (Real.rpow_pos_of_pos hY_pos (-(11 / 5 : ℝ))).le
      linarith
    have h4 : Ch * (Real.log (M₁ : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ Ch * (2 * Y ^ (-10 : ℝ)) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) hCh_pos.le
    linarith
  have hexp_lb : (1 / 2 : ℝ) * Y ^ (-(11 / 5 : ℝ)) <
      Ch * Real.exp (-(1 / 20 : ℝ) * sInf S_arch) := by
    have h1 : (M₁ : ℝ) * Y ^ (-(11 / 5 : ℝ)) <
        (M₁ : ℝ) * (Ch * Real.exp (-(1 / 20 : ℝ) * sInf S_arch) +
          Ch * (Y ^ (10 : ℝ)) ^ (-(1 / 4 : ℝ)) +
          Ch * (Real.log (M₁ : ℝ)) ^ (-(1 / 4 : ℝ))) := by
      calc (M₁ : ℝ) * Y ^ (-(11 / 5 : ℝ))
          < ‖∑ m ∈ Finset.Icc 1 M₁, f m * ψ (m : ZMod d)‖ := hM1_mean
        _ ≤ (M₁ : ℝ) * Ch * (Real.exp (-(1 / 20 : ℝ) * sInf S_arch) +
              (Y ^ (10 : ℝ)) ^ (-(1 / 4 : ℝ)) + (Real.log (M₁ : ℝ)) ^ (-(1 / 4 : ℝ))) := hhal
        _ = _ := by ring
    have h2 : Y ^ (-(11 / 5 : ℝ)) <
        Ch * Real.exp (-(1 / 20 : ℝ) * sInf S_arch) +
          Ch * (Y ^ (10 : ℝ)) ^ (-(1 / 4 : ℝ)) +
          Ch * (Real.log (M₁ : ℝ)) ^ (-(1 / 4 : ℝ)) := lt_of_mul_lt_mul_left h1 hM1_pos.le
    linarith
  have hsInf_lt : sInf S_arch < 45 * Real.log Y := by
    have hdiv : (1 / (2 * Ch)) * Y ^ (-(11 / 5 : ℝ)) < Real.exp (-(1 / 20 : ℝ) * sInf S_arch) := by
      have hmul := mul_lt_mul_of_pos_left hexp_lb (inv_pos.mpr hCh_pos)
      have hlhs : Ch⁻¹ * ((1 / 2 : ℝ) * Y ^ (-(11 / 5 : ℝ))) = (1 / (2 * Ch)) * Y ^ (-(11 / 5 : ℝ)) := by ring
      have hrhs : Ch⁻¹ * (Ch * Real.exp (-(1 / 20 : ℝ) * sInf S_arch)) = Real.exp (-(1 / 20 : ℝ) * sInf S_arch) := by
        rw [← mul_assoc, inv_mul_cancel₀ hCh_pos.ne', one_mul]
      linarith
    have hlog := Real.log_lt_log (by positivity) hdiv
    rw [Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_rpow hY_pos,
      Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub] at hlog
    have hlog2Ch : 20 * Real.log (2 * Ch) ≤ Real.log Y := by
      have hpow20 : (2 * Ch) ^ 20 ≤ Y := by
        have h1' : (2 * Ch) ^ 20 ≤ (2 * Ch + 1) ^ 20 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 20
        have h2' : 0 ≤ (4 * Ch + 1) ^ 4 := by positivity
        linarith
      have hlog_pow := Real.log_le_log (by positivity) hpow20
      rw [Real.log_pow] at hlog_pow
      norm_num at hlog_pow; exact hlog_pow
    linarith
  obtain ⟨r₀, ⟨v₀, hv0_abs, hr0_eq⟩, hr0_lt⟩ := exists_lt_of_csInf_lt hS_ne hsInf_lt
  exact ⟨v₀, hv0_abs, hr0_eq ▸ hr0_lt⟩

/-- Step 3 of `nonsmall_calDist_le`: extend `archDistSq M₁ (f * ψ) v₀` to `calDist X f d (conj ψ) v₀`
using Mertens' second theorem on `(M₁, X]`. -/
private lemma calDist_le_of_archDistSq
    {M_mm C_mert : ℝ} (hMert2 : ∀ N : ℕ, 3 ≤ N →
      |∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        (Real.log (Real.log (N : ℝ)) + M_mm)| ≤ C_mert / Real.log (N : ℝ))
    {X M₁ d : ℕ} (hX9 : 9 ≤ X) (hM1_leX : M₁ ≤ X)
    (hM1_ge_sqrt : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (M₁ : ℝ))
    (hlogX_ge : 4 * C_mert + 4 ≤ Real.log (X : ℝ))
    (hlogY_ge100 : 100 ≤ Real.log (calY X))
    {f : ℕ → ℂ} (hf : IsBoundedMult f) (ψ : DirichletCharacter ℂ d) {v₀ : ℝ}
    (harch : archDistSq M₁ (fun n => f n * ψ (n : ZMod d)) v₀ < 45 * Real.log (calY X)) :
    calDist X f d (conjDirichletChar ψ) v₀ ≤ 47 * Real.log (calY X) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have : Real.log 9 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hX9)
    have : (0 : ℝ) < Real.log 9 := Real.log_pos (by norm_num)
    linarith
  have hM1_ge3 : 3 ≤ M₁ := by
    have h1 : (3 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hX_pos.le]
      exact_mod_cast (show 3 ^ 2 ≤ X by omega)
    exact_mod_cast (h1.trans hM1_ge_sqrt)
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (show 0 < M₁ by omega)
  have hlogM1_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (M₁ : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hM1_ge_sqrt
    rw [Real.log_rpow hX_pos] at h1; linarith
  have hlogM1_pos : 0 < Real.log (M₁ : ℝ) := by linarith
  set χ₁ : DirichletCharacter ℂ d := conjDirichletChar ψ
  have harch_eq : archDistSq M₁ (fun n => f n * ψ (n : ZMod d)) v₀ =
      ∑ p ∈ (Finset.Icc 2 M₁).filter Nat.Prime,
        (1 - (f p * star (χ₁ (p : ZMod d)) * Complex.exp (-Complex.I * v₀ * Real.log (p : ℝ))).re) / (p : ℝ) := by
    unfold archDistSq
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [star_conjDirichletChar_apply]
  have hunion : (Finset.Icc 2 X).filter Nat.Prime =
      (Finset.Icc 2 M₁).filter Nat.Prime ∪ (Finset.Ioc M₁ X).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h2, hle⟩, hpr⟩
      by_cases hm : p ≤ M₁
      · exact Or.inl ⟨⟨h2, hm⟩, hpr⟩
      · exact Or.inr ⟨⟨by omega, hle⟩, hpr⟩
    · rintro (⟨⟨h2, hm⟩, hpr⟩ | ⟨⟨hgt, hle⟩, hpr⟩)
      · exact ⟨⟨h2, hm.trans hM1_leX⟩, hpr⟩
      · exact ⟨⟨by omega, hle⟩, hpr⟩
  have hdisj : Disjoint ((Finset.Icc 2 M₁).filter Nat.Prime) ((Finset.Ioc M₁ X).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have a2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
  have hterm_le : ∀ p ∈ (Finset.Ioc M₁ X).filter Nat.Prime,
      (1 - (f p * star (χ₁ (p : ZMod d)) * Complex.exp (-Complex.I * v₀ * Real.log (p : ℝ))).re) / (p : ℝ) ≤
        2 * ((1 : ℝ) / (p : ℝ)) := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hre_ge : -1 ≤ (f p * star (χ₁ (p : ZMod d)) * Complex.exp (-Complex.I * v₀ * Real.log (p : ℝ))).re := by
      have hnorm : ‖f p * star (χ₁ (p : ZMod d)) * Complex.exp (-Complex.I * v₀ * Real.log (p : ℝ))‖ ≤ 1 := by
        rw [norm_mul, norm_mul, norm_star]
        have hexp : ‖Complex.exp (-Complex.I * (v₀ : ℂ) * Real.log (p : ℝ))‖ = 1 := by
          have hrew : -Complex.I * (v₀ : ℂ) * Real.log (p : ℝ) =
              ((-(v₀ * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hrew, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, mul_one]
        exact (mul_le_mul (hf.1 p hpr.pos) (norm_dirichletChar_le_one χ₁ p) (norm_nonneg _)
          zero_le_one).trans (by norm_num)
      linarith [(neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hnorm)]
    calc (1 - (f p * star (χ₁ (p : ZMod d)) * Complex.exp (-Complex.I * v₀ * Real.log (p : ℝ))).re) / (p : ℝ)
        ≤ 2 / (p : ℝ) := div_le_div_of_nonneg_right (by linarith) hp_pos.le
      _ = 2 * (1 / (p : ℝ)) := by ring
  have hIoc_inv : ∑ p ∈ (Finset.Ioc M₁ X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      (∑ p ∈ (Finset.Icc 2 M₁).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
    rw [hunion, Finset.sum_union hdisj]; ring
  have hmX := abs_le.mp (hMert2 X (by omega))
  have hmM1 := abs_le.mp (hMert2 M₁ hM1_ge3)
  have hlog_ratio : Real.log (Real.log (X : ℝ)) - Real.log (Real.log (M₁ : ℝ)) ≤ Real.log 2 := by
    rw [← Real.log_div hlogX_pos.ne' hlogM1_pos.ne']
    refine Real.log_le_log (div_pos hlogX_pos hlogM1_pos) ?_
    rw [div_le_iff₀ hlogM1_pos]; linarith
  have herr_bd : C_mert / Real.log (X : ℝ) + C_mert / Real.log (M₁ : ℝ) ≤ 1 := by
    have h1 : C_mert / Real.log (X : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hlogX_pos]; linarith
    have h2 : C_mert / Real.log (M₁ : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hlogM1_pos]; linarith
    linarith
  have hinv_le : ∑ p ∈ (Finset.Ioc M₁ X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ Real.log 2 + 1 := by
    rw [hIoc_inv]; linarith
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have htail_p : ∑ p ∈ (Finset.Ioc M₁ X).filter Nat.Prime,
      (1 - (f p * star (χ₁ (p : ZMod d)) * Complex.exp (-Complex.I * v₀ * Real.log (p : ℝ))).re) / (p : ℝ) ≤
        2 * Real.log (calY X) := by
    calc ∑ p ∈ (Finset.Ioc M₁ X).filter Nat.Prime, _
        ≤ ∑ p ∈ (Finset.Ioc M₁ X).filter Nat.Prime, 2 * ((1 : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = 2 * ∑ p ∈ (Finset.Ioc M₁ X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (Real.log 2 + 1) := mul_le_mul_of_nonneg_left hinv_le (by norm_num)
      _ ≤ 2 * Real.log (calY X) := by linarith
  unfold calDist
  rw [hunion, Finset.sum_union hdisj, ← harch_eq]
  linarith

/-- From `¬ calSmall X f` and `HalaszMeanValueHyp`, the minimizer `(q, χ, s)` of `calModel`
satisfies `calDist X f q χ s ≤ 47 * Real.log (calY X)` for all sufficiently large `X`. -/
theorem nonsmall_calDist_le (hHal : HalaszMeanValueHyp) :
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℝ),
        IsBoundedMult f → f 1 = 1 → ¬ calSmall X f →
        0 < q → (q : ℝ) ≤ 2 * calY X → |s| ≤ calY X ^ 10 →
        (∀ (r : ℕ) (ψ : DirichletCharacter ℂ r) (v : ℝ),
          0 < r → (r : ℝ) ≤ 2 * calY X → |v| ≤ calY X ^ 10 →
          calDist X f q χ s ≤ calDist X f r ψ v) →
        calDist X f q χ s ≤ 47 * Real.log (calY X) := by
  obtain ⟨Ch, hCh_pos, Mh, hHal_bd⟩ := hHal
  obtain ⟨M_mm, C_mert, hCm_pos, hMert⟩ := mertens_bounds
  let K₀ : ℝ := max (Real.exp 100) ((2 * Ch + 1) ^ 20 + (4 * Ch + 1) ^ 4 + 1000 * Ch + 1000 * C_mert + 1000)
  let X₀ : ℕ := max (max (Mh ^ 2 + 100 * Mh + 1000) 10000)
    (⌈Real.exp (K₀ ^ (1000000 : ℝ))⌉₊ + ⌈Real.exp (Real.exp 20000000)⌉₊ + 100)
  refine ⟨X₀, by omega, fun X hX f q χ s hf hf1 hnsmall _hq0 _hqY _hsY hmin => ?_⟩
  have hX_big1 : Real.exp (K₀ ^ (1000000 : ℝ)) ≤ (X : ℝ) := by
    have h1 : ⌈Real.exp (K₀ ^ (1000000 : ℝ))⌉₊ ≤ X := by
      have := (le_max_right _ _).trans hX; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hX_big2 : Real.exp (Real.exp 20000000) ≤ (X : ℝ) := by
    have h1 : ⌈Real.exp (Real.exp 20000000)⌉₊ ≤ X := by
      have := (le_max_right _ _).trans hX; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hX_big2
  have hK0_pos : 0 < K₀ := lt_of_lt_of_le (Real.exp_pos 100) (le_max_left _ _)
  have hlogX_ge_K : K₀ ^ (1000000 : ℝ) ≤ Real.log (X : ℝ) :=
    (Real.le_log_iff_exp_le hX_pos).mpr hX_big1
  have hlogX_ge_e : Real.exp 20000000 ≤ Real.log (X : ℝ) :=
    (Real.le_log_iff_exp_le hX_pos).mpr hX_big2
  have hY_ge_K : K₀ ≤ calY X := by
    unfold calY
    have h1 := Real.rpow_le_rpow (by positivity) hlogX_ge_K (by norm_num : (0 : ℝ) ≤ 1 / 1000000)
    rw [← Real.rpow_mul hK0_pos.le] at h1; norm_num at h1; exact h1
  have hY_ge_e100 : Real.exp 100 ≤ calY X := (le_max_left _ _).trans hY_ge_K
  have hY_ge_big_all : (2 * Ch + 1) ^ 20 + (4 * Ch + 1) ^ 4 + 1000 * Ch + 1000 * C_mert + 1000 ≤ calY X :=
    (le_max_right _ _).trans hY_ge_K
  have hY_ge_big : (2 * Ch + 1) ^ 20 + (4 * Ch + 1) ^ 4 + 1000 * Ch + 1000 ≤ calY X := by linarith
  have hY_pos : 0 < calY X := lt_of_lt_of_le (Real.exp_pos 100) hY_ge_e100
  have hlogY_ge100 : 100 ≤ Real.log (calY X) := (Real.le_log_iff_exp_le hY_pos).mpr hY_ge_e100
  have hY_le_logX : calY X ≤ Real.log (X : ℝ) := by
    unfold calY
    have h1 : 1 ≤ Real.log (X : ℝ) :=
      (by norm_num : (1 : ℝ) ≤ 20000000 + 1).trans ((Real.add_one_le_exp 20000000).trans hlogX_ge_e)
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 1000000 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
  have hY_ge1000 : 1000 ≤ calY X := by
    have h1 : 0 ≤ (2 * Ch + 1) ^ 20 := by positivity
    have h2 : 0 ≤ (4 * Ch + 1) ^ 4 := by positivity
    linarith
  have hex_ap : ∃ u d k : ℕ, 0 < u ∧ 0 < d ∧ 0 < k ∧ u + (k - 1) * d ≤ X ∧
      (X : ℝ) / calY X < ‖∑ i ∈ Finset.range k, f (u + i * d)‖ := by
    unfold calSmall at hnsmall
    push Not at hnsmall
    exact hnsmall
  obtain ⟨u, d, k, hu0, hd0, hk0, hbound, hbig⟩ := hex_ap
  have hX_left : max (Mh ^ 2 + 100 * Mh + 1000) 10000 ≤ X := (le_max_left _ _).trans hX
  obtain ⟨hd_le_2Y, a, ψ, M₁, ha_pos, ha_le, hM1_leX, hM1_leXa, hM1_big⟩ :=
    exists_char_init_of_large_ap (by omega) hY_ge1000 hlogY_ge100 hY_le_logX hf hu0 hd0 hk0 hbound hbig
  obtain ⟨hM1_ge_sqrt, v₀, hv0_abs, harch⟩ :=
    archDistSq_lt_of_large_char_init hCh_pos hHal_bd (by omega) (by omega) hlogX_ge_e hY_ge_e100
      hY_ge_big hf hf1 ψ ha_pos ha_le hM1_leXa hM1_big
  have hlogX_ge_Cm : 4 * C_mert + 4 ≤ Real.log (X : ℝ) := by
    have h1 : 0 ≤ (2 * Ch + 1) ^ 20 := by positivity
    have h2 : 0 ≤ (4 * Ch + 1) ^ 4 := by positivity
    linarith
  have hcalDist_d : calDist X f d (conjDirichletChar ψ) v₀ ≤ 47 * Real.log (calY X) :=
    calDist_le_of_archDistSq (fun N hN => (hMert N hN).2) (by omega) hM1_leX hM1_ge_sqrt
      hlogX_ge_Cm hlogY_ge100 hf ψ harch
  have hv0_nat : |v₀| ≤ calY X ^ 10 := by
    rwa [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hv0_abs
  exact (hmin d (conjDirichletChar ψ) v₀ hd0 hd_le_2Y hv0_nat).trans hcalDist_d

/-! ### Section 4: Transfer from `s` to Canonical Maximizer `t` -/

/-- Unconditional rough pretentious-distance bound for the canonical maximizer `(q, χ, t)` in `calModel`. -/
theorem nonsmall_calDistRough_t_le (hHal : HalaszMeanValueHyp) :
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (s t : ℝ),
        IsBoundedMult f → f 1 = 1 → ¬ calSmall X f →
        0 < q → (q : ℝ) ≤ 2 * calY X → |s| ≤ calY X ^ 10 →
        (∀ (r : ℕ) (ψ : DirichletCharacter ℂ r) (v : ℝ),
          0 < r → (r : ℝ) ≤ 2 * calY X → |v| ≤ calY X ^ 10 →
          calDist X f q χ s ≤ calDist X f r ψ v) →
        |t| ≤ Real.log (X : ℝ) →
        (∀ v : ℝ, |v| ≤ Real.log (X : ℝ) →
          calA X f q χ v ≤ calA X f q χ t ∧ (calA X f q χ v = calA X f q χ t → t ≤ v)) →
        calDistRough X f q χ t ≤ 48 * Real.log (calY X) := by
  obtain ⟨X₁, hX1_16, hDist_s⟩ := nonsmall_calDist_le hHal
  obtain ⟨_M_mm, C_mert, hCm_pos, hMert⟩ := mertens_bounds
  let K₁ : ℝ := Real.exp (18 + 6 * C_mert + 100)
  let X₀ : ℕ := max X₁ (⌈Real.exp (K₁ ^ (1000000 : ℝ))⌉₊ + ⌈Real.exp (Real.exp 20000000)⌉₊ + 100)
  refine ⟨X₀, by omega, fun X hX f q χ s t hf hf1 hnsmall hq0 hqY hsY hmin _htlog hmax => ?_⟩
  have hXX1 : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX_big1 : Real.exp (K₁ ^ (1000000 : ℝ)) ≤ (X : ℝ) := by
    have h1 : ⌈Real.exp (K₁ ^ (1000000 : ℝ))⌉₊ ≤ X := by
      have := (le_max_right _ _).trans hX; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hX_big2 : Real.exp (Real.exp 20000000) ≤ (X : ℝ) := by
    have h1 : ⌈Real.exp (Real.exp 20000000)⌉₊ ≤ X := by
      have := (le_max_right _ _).trans hX; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hX_big2
  have hK1_pos : 0 < K₁ := Real.exp_pos _
  have hlogX_ge_K : K₁ ^ (1000000 : ℝ) ≤ Real.log (X : ℝ) :=
    (Real.le_log_iff_exp_le hX_pos).mpr hX_big1
  have hlogX_ge_e : Real.exp 20000000 ≤ Real.log (X : ℝ) :=
    (Real.le_log_iff_exp_le hX_pos).mpr hX_big2
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge_e
  have hY_ge_K1 : K₁ ≤ calY X := by
    unfold calY
    have h1 := Real.rpow_le_rpow (by positivity) hlogX_ge_K (by norm_num : (0 : ℝ) ≤ 1 / 1000000)
    rw [← Real.rpow_mul hK1_pos.le] at h1; norm_num at h1; exact h1
  have hY_pos : 0 < calY X := lt_of_lt_of_le hK1_pos hY_ge_K1
  have hY4 : 4 ≤ calY X := by
    have h1 : (4 : ℝ) ≤ K₁ :=
      (by linarith [hCm_pos] : (4 : ℝ) ≤ (18 + 6 * C_mert + 100) + 1).trans (Real.add_one_le_exp _)
    linarith
  have hlogY_ge : 18 + 6 * C_mert ≤ Real.log (calY X) := by
    have h1 := (Real.le_log_iff_exp_le hY_pos).mpr hY_ge_K1
    linarith
  have hs_le_logX : |s| ≤ Real.log (X : ℝ) := by
    have hY10 : calY X ^ 10 ≤ Real.log (X : ℝ) := by
      unfold calY
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlogX_pos.le]
      have hlog1 : 1 ≤ Real.log (X : ℝ) := by linarith [Real.add_one_le_exp 20000000]
      exact (Real.rpow_le_rpow_of_exponent_le hlog1
        (by norm_num : (1 / 1000000 : ℝ) * ((10 : ℕ) : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
    linarith
  have hAs_le_At : calA X f q χ s ≤ calA X f q χ t := (hmax s hs_le_logX).1
  obtain ⟨hAs_pos, hlog_s⟩ := abs_log_calA_sub_sum_le hCm_pos (fun N hN => (hMert N hN).1)
    (by omega) hY4 hf q χ s
  obtain ⟨hAt_pos, hlog_t⟩ := abs_log_calA_sub_sum_le hCm_pos (fun N hN => (hMert N hN).1)
    (by omega) hY4 hf q χ t
  have hlog_le : Real.log (calA X f q χ s) ≤ Real.log (calA X f q χ t) :=
    Real.log_le_log hAs_pos hAs_le_At
  have hDs : calDistRough X f q χ s ≤ 47 * Real.log (calY X) :=
    (calDistRough_le_calDist X hf q χ s).trans (hDist_s X hXX1 f q χ s hf hf1 hnsmall hq0 hqY hsY hmin)
  have hdiff : calDistRough X f q χ t - calDistRough X f q χ s =
      (∑ p ∈ (Finset.Icc 2 X).filter (fun p : ℕ => p.Prime ∧ 4 * calY X < (p : ℝ)),
        (f p * star (χ p) * Complex.exp (-Complex.I * s * Real.log (p : ℝ))).re / (p : ℝ)) -
      (∑ p ∈ (Finset.Icc 2 X).filter (fun p : ℕ => p.Prime ∧ 4 * calY X < (p : ℝ)),
        (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re / (p : ℝ)) := by
    unfold calDistRough
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hbs := abs_le.mp hlog_s
  have hbt := abs_le.mp hlog_t
  linarith

end

end Conjectures.Goldbach.Ogp07.L4
