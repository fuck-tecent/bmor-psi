import Conjectures.TriangleLogSaving.SZ4.LowZero
import Conjectures.TriangleLogSaving.SZ4.HighZero

open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount
open scoped BigOperators Topology

noncomputable section

namespace TriangleLogSavingSZ4

/-! ### Section 5: Pointwise Assembly, Small-X Bound, and Main Theorem -/

set_option maxHeartbeats 800000 in
private lemma large_X_bound
    (hRH : RiemannHypothesis)
    (D : ℝ) (hDpos : 0 < D)
    (hD : ∀ Y a T : ℝ, 2 ≤ Y → 0 ≤ a → a < T → 1 ≤ T → T ≤ Y ^ 2 →
      let F : ℝ → ℂ := fun x => ∑ᶠ y : ℝ, if a < y ∧ y ≤ T then
        ((analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) : ℕ) : ℂ) *
          Complex.exp (Complex.I * ((y * Real.log x : ℝ) : ℂ)) else 0
      let l := Real.log Y
      let B := ∑ m ∈ Finset.Ico 2 ⌈Real.sqrt (Real.log Y / 6)⌉₊,
        if (2 * Real.pi * Real.exp (-(1 / 2 : ℝ) - (3 / 10 : ℝ) / (m : ℝ)) * Y ^ (1 / (m : ℝ))) / 4 ≤ T ∧
            a < 2 * (512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * Y ^ (1 / (m : ℝ))) then
          min T (2 * (512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * Y ^ (1 / (m : ℝ)))) *
            (l / (m : ℝ)) ^ 2 else 0
      let U := if a < Y ∧ Y / l ^ 2 ≤ 2 * T then min T Y * l ^ 2 else 0
      (∫ x in Set.Icc Y (2 * Y), ‖F x‖ ^ 2 / x) ≤ D * (T * l + B + U))
    {X H : ℝ} (hX : 10 ≤ X) (hH1 : 1 ≤ H) (hHX : H ≤ X) :
    let ψ : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n
    let J := ∫ x in Set.Icc X (2 * X), (ψ (x + H) - ψ x - H) ^ 2
    let l := Real.log (2 * X)
    let T := X / H
    let lo : ℝ → ℕ → ℝ := fun Y m =>
      2 * Real.pi * Real.exp (-(1 / 2 : ℝ) - (3 / 10 : ℝ) / (m : ℝ)) * Y ^ (1 / (m : ℝ))
    let hi : ℝ → ℕ → ℝ := fun Y m =>
      512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * Y ^ (1 / (m : ℝ))
    let idx : ℝ → Finset ℕ := fun Y => Finset.Ico 2 ⌈Real.sqrt (Real.log Y / 6)⌉₊
    let V := H * X * (l + l ^ 2 * min 1 (Real.sqrt (l ^ 2 / H)) +
      ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 * min 1
        (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)))
    let m0 := (analyticOrderNatAt riemannZeta (1 / 2 : ℂ) : ℝ)
    J ≤ (16 * (40960020 : ℝ) ^ 2 + 256 * m0 ^ 2 + 2360320 * D) * V := by
  intro ψ J l T lo hi idx V m0
  classical
  have hTcut : 2 ≤ X ^ 2 := by nlinarith
  obtain ⟨Z, hZ'⟩ := exists_nontrivial_character_zero_finset (1 : DirichletCharacter ℂ 1) (X ^ 2)
  have hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ X ^ 2 ∧ riemannZeta s = 0 := by
    intro s; rw [hZ' s, DirichletCharacter.LFunction_modOne_eq]
  let δ : ℝ := 1 / (200 * X)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδ4 : δ ≤ 1 / 4 := by dsimp [δ]; rw [div_le_iff₀ (by positivity)]; linarith
  have hexp_d : Real.exp δ ≤ 1 + 2 * δ := by
    have h2d : δ ≤ 1 := by dsimp [δ]; rw [div_le_iff₀ (by positivity)]; linarith
    have hb := Real.exp_bound (x := δ) (n := 1) (by rw [abs_of_pos hδpos]; linarith) (by omega)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one, Nat.factorial_one, mul_one] at hb
    have := le_abs_self (Real.exp δ - 1)
    norm_num at hb; rw [abs_of_pos hδpos] at hb; linarith
  let Z0 := Z.filter (fun ρ => ρ.im = 0)
  let Zp := Z.filter (fun ρ => 0 < ρ.im)
  let Zm := Z.filter (fun ρ => ρ.im < 0)
  let Z_lo := Z.filter (fun ρ => 0 < ρ.im ∧ ρ.im ≤ T)
  let Z_hi := Z.filter (fun ρ => T < ρ.im)
  have hZp_split : Zp = Z_lo ∪ Z_hi := by
    ext ρ; simp only [Zp, Z_lo, Z_hi, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩; rcases le_or_gt ρ.im T with h | h
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr ⟨h1, h⟩
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, lt_trans (div_pos (by linarith) (by linarith)) h2⟩
  have hZp_disj : Disjoint Z_lo Z_hi := by
    rw [Finset.disjoint_left]; intro ρ h1 h2
    have := (Finset.mem_filter.mp h1).2.2
    have := (Finset.mem_filter.mp h2).2
    linarith
  have hZ_split : Z = (Z0 ∪ Zp) ∪ Zm := by
    ext ρ; simp only [Z0, Zp, Zm, Finset.mem_filter, Finset.mem_union]
    constructor
    · intro h; rcases lt_trichotomy ρ.im 0 with hlt | heq | hgt
      · exact Or.inr ⟨h, hlt⟩
      · exact Or.inl (Or.inl ⟨h, heq⟩)
      · exact Or.inl (Or.inr ⟨h, hgt⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hZ_disj1 : Disjoint Z0 Zp := by
    rw [Finset.disjoint_left]; intro ρ h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hZ_disj2 : Disjoint (Z0 ∪ Zp) Zm := by
    rw [Finset.disjoint_left]; intro ρ h1 h2
    have hlt := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with ha | hb
    · linarith [(Finset.mem_filter.mp ha).2]
    · linarith [(Finset.mem_filter.mp hb).2]
  let S_lo : ℝ → ℂ := fun x =>
    ∑ ρ ∈ Z_lo, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
      ((((Real.exp δ * x + Real.exp δ * H : ℝ) : ℂ) ^ ρ -
        ((Real.exp δ * x : ℝ) : ℂ) ^ ρ) * mellin δ ρ / ρ)
  let S_hi : ℝ → ℂ := fun x =>
    ∑ ρ ∈ Z_hi, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
      ((((Real.exp δ * x + Real.exp δ * H : ℝ) : ℂ) ^ ρ -
        ((Real.exp δ * x : ℝ) : ℂ) ^ ρ) * mellin δ ρ / ρ)
  have hpt_x : ∀ x ∈ Set.Icc X (2 * X),
      (ψ (x + H) - ψ x - H) ^ 2 ≤
        4 * ((40960020 : ℝ) * Real.log (8 * X)) ^ 2 +
        4 * (m0 * 8 * H / Real.sqrt X) ^ 2 +
        16 * ‖S_lo x‖ ^ 2 + 16 * ‖S_hi x‖ ^ 2 := by
    intro x hx
    let x' : ℝ := Real.exp δ * x
    let h' : ℝ := Real.exp δ * H
    have hx' : 4 ≤ x' := by
      have : 1 ≤ Real.exp δ := Real.one_le_exp hδpos.le
      have : x ≤ x' := by dsimp [x']; nlinarith [hx.1]
      linarith [hx.1]
    have hh' : 0 < h' := by dsimp [h']; positivity
    have hhx' : h' ≤ x' := mul_le_mul_of_nonneg_left (hHX.trans hx.1) (Real.exp_pos _).le
    have hx'h'_le : x' + h' ≤ 4 * X := by
      have h1 : x' + h' = Real.exp δ * (x + H) := by dsimp [x', h']; ring
      have h2 : (1 + 2 * δ) * (x + H) ≤ 4 * X := by
        have : 2 * δ * (x + H) ≤ 1 := by
          dsimp [δ]; field_simp [show X ≠ 0 by linarith]; linarith [hx.2]
        nlinarith [hx.2]
      rw [h1]
      exact (mul_le_mul_of_nonneg_right hexp_d (by linarith [hx.1])).trans h2
    have hx'h'_le_6X : x' + h' ≤ 3 * (2 * X) := by linarith
    have hef := rh_smoothed_diff_explicit_formula hRH hTcut Z hZ hx' hh' hhx' hδpos hδ4
    have hef_bd : 5 * (Real.log (x' + h') + δ - 1 / 8) +
        (8 * Real.sqrt (x' + h') * Real.exp (δ / 2) / δ ^ 2) *
          (8 * (Real.log (X ^ 2) + 6) / (X ^ 2) ^ 2) ≤ 40960010 * Real.log (8 * X) := by
      have hlog80 : 4 ≤ Real.log (8 * X) := by
        have h1 : Real.exp 4 ≤ 80 := by
          have he1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
          rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact (pow_le_pow_left₀ (Real.exp_pos _).le he1 4).trans (by norm_num)
        rw [← Real.log_exp 4]
        exact Real.log_le_log (Real.exp_pos _) (h1.trans (by linarith))
      have ht1 : 5 * (Real.log (x' + h') + δ - 1 / 8) ≤ 6 * Real.log (8 * X) := by
        have hl : Real.log (x' + h') ≤ Real.log (8 * X) :=
          Real.log_le_log (by positivity) (by linarith)
        linarith [hδ4, hlog80]
      have ht2 : (8 * Real.sqrt (x' + h') * Real.exp (δ / 2) / δ ^ 2) *
          (8 * (Real.log (X ^ 2) + 6) / (X ^ 2) ^ 2) ≤ 40960000 * Real.log (8 * X) := by
        have hsq : Real.sqrt (x' + h') ≤ 2 * Real.sqrt X := by
          rw [show 2 * Real.sqrt X = Real.sqrt (4 * X) by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
          exact Real.sqrt_le_sqrt hx'h'_le
        have hexp_half : Real.exp (δ / 2) ≤ 2 := by
          have : δ / 2 ≤ 1 / 2 := by linarith
          calc Real.exp (δ / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr this
            _ ≤ 2 := by
              have h1 := Real.exp_one_lt_d9
              have hsq' : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
                rw [← Real.exp_nat_mul]; norm_num
              nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have hlogX2 : Real.log (X ^ 2) + 6 ≤ 4 * Real.log (8 * X) := by
          have h1 : Real.log (X ^ 2) = 2 * Real.log X := by rw [Real.log_pow]; norm_num
          have h2 : Real.log X ≤ Real.log (8 * X) := Real.log_le_log (by linarith) (by linarith)
          linarith [hlog80]
        have h1 : 8 * Real.sqrt (x' + h') * Real.exp (δ / 2) / δ ^ 2 ≤
            8 * (2 * Real.sqrt X) * 2 / (1 / (200 * X)) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hexp_half (Real.exp_pos _).le (by positivity)
        have h1' : 8 * (2 * Real.sqrt X) * 2 / (1 / (200 * X)) ^ 2 = 1280000 * Real.sqrt X * X ^ 2 := by
          field_simp [show X ≠ 0 by linarith]; ring
        have h2 : 8 * (Real.log (X ^ 2) + 6) / (X ^ 2) ^ 2 ≤ 32 * Real.log (8 * X) / X ^ 4 := by
          calc 8 * (Real.log (X ^ 2) + 6) / (X ^ 2) ^ 2
              ≤ 8 * (4 * Real.log (8 * X)) / (X ^ 2) ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
            _ = 32 * Real.log (8 * X) / X ^ 4 := by ring
        have hsqX_le : Real.sqrt X ≤ X ^ 2 := by
          have h1'' : Real.sqrt X ≤ X := by
            calc Real.sqrt X ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
              _ = X := Real.sqrt_sq (by linarith)
          nlinarith
        calc (8 * Real.sqrt (x' + h') * Real.exp (δ / 2) / δ ^ 2) *
              (8 * (Real.log (X ^ 2) + 6) / (X ^ 2) ^ 2)
            ≤ (1280000 * Real.sqrt X * X ^ 2) * (32 * Real.log (8 * X) / X ^ 4) :=
              mul_le_mul (h1.trans_eq h1') h2
                (div_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ X ^ 2 by nlinarith)]) (by positivity))
                (by positivity)
          _ = 40960000 * (Real.sqrt X / X ^ 2) * Real.log (8 * X) := by
              field_simp [show X ≠ 0 by linarith]; ring
          _ ≤ 40960000 * 1 * Real.log (8 * X) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hsqX_le)
                (by norm_num)) (by linarith)
          _ = 40960000 * Real.log (8 * X) := by ring
      linarith
    have hsharp := SingleN2sSelberg.norm_mangoldtSum_diff_sub_sharp_le (1 : DirichletCharacter ℂ 1)
      (X := 2 * X) (x := x') (h := h') (δ := δ) (by linarith) hx' hh' hx'h'_le_6X
      (by dsimp [δ]; ring)
    have hsharp_eq : (∑ n ∈ Finset.Icc (1 : ℕ) ⌊4 * (2 * X)⌋₊,
        if x' < (n : ℝ) ∧ (n : ℝ) ≤ x' + h' then
          ((1 : DirichletCharacter ℂ 1) (n : ZMod 1) * (ArithmeticFunction.vonMangoldt n : ℂ)) else 0) =
        ((ψ (x' + h') - ψ x' : ℝ) : ℂ) := by
      have hψ_sub : ψ (x' + h') - ψ x' = ∑ n ∈ Finset.Icc (1 : ℕ) ⌊4 * (2 * X)⌋₊,
          if x' < (n : ℝ) ∧ (n : ℝ) ≤ x' + h' then ArithmeticFunction.vonMangoldt n else 0 := by
        dsimp only [ψ]
        have hsub1 : Finset.Icc (1 : ℕ) ⌊x'⌋₊ ⊆ Finset.Icc (1 : ℕ) ⌊x' + h'⌋₊ :=
          Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith))
        have hfilt : (Finset.Icc (1 : ℕ) ⌊4 * (2 * X)⌋₊).filter (fun n : ℕ => x' < (n : ℝ) ∧ (n : ℝ) ≤ x' + h') =
            Finset.Icc (1 : ℕ) ⌊x' + h'⌋₊ \ Finset.Icc (1 : ℕ) ⌊x'⌋₊ := by
          ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hn1, _⟩, hgt, hle⟩
            refine ⟨⟨hn1, Nat.le_floor hle⟩, ?_⟩
            intro ⟨_, hle2⟩
            have : (n : ℝ) ≤ x' := (Nat.le_floor_iff (by positivity)).mp hle2
            linarith
          · rintro ⟨⟨hn1, hn2⟩, hnot⟩
            have hn2R : (n : ℝ) ≤ x' + h' := (Nat.le_floor_iff (by positivity)).mp hn2
            have hn1R : x' < (n : ℝ) := by
              by_contra hle
              exact hnot ⟨hn1, Nat.le_floor (not_lt.mp hle)⟩
            exact ⟨⟨hn1, Nat.le_floor (by linarith)⟩, hn1R, hn2R⟩
        rw [← Finset.sum_filter, hfilt, Finset.sum_sdiff_eq_sub hsub1]
      rw [hψ_sub, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    have hsharp' : ‖mangoldtSum (1 : DirichletCharacter ℂ 1) (difference (Real.log (x' + h')) δ (Real.log x') δ) -
        ((ψ (x' + h') - ψ x' : ℝ) : ℂ)‖ ≤ 6 * Real.log (8 * X) := by
      dsimp only at hsharp
      rw [show (4 : ℝ) * (2 * X) = 8 * X by ring] at hsharp
      rw [← hsharp_eq]
      simpa only [show ⌊8 * X⌋₊ = ⌊4 * (2 * X)⌋₊ by ring_nf] using hsharp
    have hshift_int : ∀ y : ℝ, 4 ≤ y → y ≤ 3 * X →
        |ψ (Real.exp δ * y) - ψ y| ≤ Real.log (8 * X) := by
      intro y hy4 hy3X
      have hy_le : y ≤ Real.exp δ * y := le_mul_of_one_le_left (by positivity) (Real.one_le_exp hδpos.le)
      have hgap : Real.exp δ * y - y < 1 := by
        calc Real.exp δ * y - y = (Real.exp δ - 1) * y := by ring
          _ ≤ (2 * δ) * (3 * X) := mul_le_mul (by linarith) hy3X (by positivity) (by positivity)
          _ = 3 / 100 := by dsimp [δ]; field_simp [show X ≠ 0 by linarith]; ring
          _ < 1 := by norm_num
      have hexp_y_le : Real.exp δ * y ≤ 4 * X := by
        calc Real.exp δ * y ≤ (1 + 2 * δ) * (3 * X) := mul_le_mul hexp_d hy3X (by positivity) (by positivity)
          _ ≤ 4 * X := by dsimp [δ]; field_simp [show X ≠ 0 by linarith]; linarith
      dsimp only [ψ]
      have hsub : Finset.Icc 1 ⌊y⌋₊ ⊆ Finset.Icc 1 ⌊Real.exp δ * y⌋₊ :=
        Finset.Icc_subset_Icc_right (Nat.floor_mono hy_le)
      rw [abs_of_nonneg (sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)))]
      rw [← Finset.sum_sdiff_eq_sub hsub]
      let S_diff := Finset.Icc 1 ⌊Real.exp δ * y⌋₊ \ Finset.Icc 1 ⌊y⌋₊
      have hcard : S_diff.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        simp only [S_diff, Finset.mem_sdiff, Finset.mem_Icc] at ha hb
        have ha1 : y < (a : ℝ) := by
          by_contra hle; exact ha.2 ⟨ha.1.1, Nat.le_floor (not_lt.mp hle)⟩
        have ha2 : (a : ℝ) ≤ Real.exp δ * y := (Nat.le_floor_iff (by positivity)).mp ha.1.2
        have hb1 : y < (b : ℝ) := by
          by_contra hle; exact hb.2 ⟨hb.1.1, Nat.le_floor (not_lt.mp hle)⟩
        have hb2 : (b : ℝ) ≤ Real.exp δ * y := (Nat.le_floor_iff (by positivity)).mp hb.1.2
        have h1 : (a : ℝ) - (b : ℝ) < 1 := by linarith
        have h2 : (b : ℝ) - (a : ℝ) < 1 := by linarith
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show a + 1 ≤ b by omega)
          linarith
        · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (show b + 1 ≤ a by omega)
          linarith
      have hterm_le : ∀ n ∈ S_diff, ArithmeticFunction.vonMangoldt n ≤ Real.log (8 * X) := by
        intro n hn
        simp only [S_diff, Finset.mem_sdiff, Finset.mem_Icc] at hn
        refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
        apply Real.log_le_log (by exact_mod_cast hn.1.1)
        exact ((Nat.le_floor_iff (by positivity)).mp hn.1.2).trans (by linarith)
      calc ∑ n ∈ S_diff, ArithmeticFunction.vonMangoldt n
          ≤ ∑ _n ∈ S_diff, Real.log (8 * X) := Finset.sum_le_sum hterm_le
        _ = (S_diff.card : ℝ) * Real.log (8 * X) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * Real.log (8 * X) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by linarith))
        _ = Real.log (8 * X) := one_mul _
    have hshift1 : |ψ x' - ψ x| ≤ Real.log (8 * X) := hshift_int x (by linarith [hx.1]) (by linarith [hx.2])
    have hshift2 : |ψ (x' + h') - ψ (x + H)| ≤ Real.log (8 * X) := by
      have heq : x' + h' = Real.exp δ * (x + H) := by dsimp [x', h']; ring
      rw [heq]
      exact hshift_int (x + H) (by linarith [hx.1]) (by linarith [hx.2])
    have hm1 : ‖(h' : ℂ) * mellin δ 1 - (H : ℂ)‖ ≤ Real.log (8 * X) := by
      have hm_sub : ‖mellin δ 1 - 1‖ ≤ 2 * δ :=
        SingleN2sSelberg.norm_mellin_one_sub_one_le hδpos hδ4
      have heq : (h' : ℂ) * mellin δ 1 - (H : ℂ) = (h' : ℂ) * (mellin δ 1 - 1) + ((h' - H : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq]
      have h1 : ‖(h' : ℂ) * (mellin δ 1 - 1)‖ ≤ h' * (2 * δ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh'.le]
        exact mul_le_mul_of_nonneg_left hm_sub hh'.le
      have h2 : ‖((h' - H : ℝ) : ℂ)‖ ≤ 2 * δ * H := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp [h']; exact sub_nonneg.mpr (le_mul_of_one_le_left (by positivity) (Real.one_le_exp hδpos.le)))]
        dsimp [h']
        nlinarith [hexp_d]
      have h3 : h' * (2 * δ) + 2 * δ * H ≤ 1 := by
        have h'le : h' ≤ 2 * H := by
          dsimp [h']; calc Real.exp δ * H ≤ (1 + 2 * δ) * H := mul_le_mul_of_nonneg_right hexp_d (by positivity)
            _ ≤ 2 * H := by nlinarith [hδ4]
        have hdH : δ * H ≤ 1 / 200 := by
          dsimp [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
        nlinarith
      have hlog8 : 1 ≤ Real.log (8 * X) := (log_two_X_ge_one (X := X) (by linarith)).trans
        (Real.log_le_log (by positivity) (by linarith))
      exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans (h3.trans hlog8)
    have hZ0_bd : ‖∑ ρ ∈ Z0, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        ((((x' + h' : ℝ) : ℂ) ^ ρ - (x' : ℂ) ^ ρ) * mellin δ ρ / ρ)‖ ≤ m0 * 8 * H / Real.sqrt X := by
      have hsub : Z0 ⊆ {(1 / 2 : ℂ)} := by
        intro ρ hρ
        have hρZ := (hZ ρ).mp (Finset.mem_filter.mp hρ).1
        have him := (Finset.mem_filter.mp hρ).2
        have hre := re_eq_half_of_rh hRH hρZ.1 hρZ.2.1 (by simpa [DirichletCharacter.LFunction_modOne_eq] using hρZ.2.2.2)
        rw [Finset.mem_singleton]
        apply Complex.ext <;> simp [hre, him]
      by_cases hmem : (1 / 2 : ℂ) ∈ Z0
      · have hZ0_eq : Z0 = {(1 / 2 : ℂ)} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
        rw [hZ0_eq, Finset.sum_singleton]
        have hcp1 : ((x' + h' : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (x' + h') : ℂ) := by
          rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
          congr 1; norm_num
        have hcp2 : (x' : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x' : ℂ) := by
          rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
          congr 1; norm_num
        have hdiff_r : ‖((x' + h' : ℝ) : ℂ) ^ (1 / 2 : ℂ) - (x' : ℂ) ^ (1 / 2 : ℂ)‖ ≤ h' / (2 * Real.sqrt X) := by
          rw [hcp1, hcp2, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))]
          have hden_pos : 0 < Real.sqrt (x' + h') + Real.sqrt x' := by positivity
          have hmul : (Real.sqrt (x' + h') - Real.sqrt x') * (Real.sqrt (x' + h') + Real.sqrt x') = h' := by
            nlinarith [Real.mul_self_sqrt (by positivity : 0 ≤ x' + h'),
              Real.mul_self_sqrt (by positivity : 0 ≤ x')]
          have h1 : Real.sqrt (x' + h') - Real.sqrt x' = h' / (Real.sqrt (x' + h') + Real.sqrt x') :=
            eq_div_of_mul_eq hden_pos.ne' hmul
          rw [h1]
          refine div_le_div_of_nonneg_left hh'.le (by positivity) ?_
          have hx'_ge_X : X ≤ x' := by
            dsimp [x']
            exact hx.1.trans (le_mul_of_one_le_left (by linarith [hx.1]) (Real.one_le_exp hδpos.le))
          have hsx : Real.sqrt X ≤ Real.sqrt x' := Real.sqrt_le_sqrt hx'_ge_X
          have hsxh : Real.sqrt X ≤ Real.sqrt (x' + h') := Real.sqrt_le_sqrt (by linarith [hx'_ge_X, hh'])
          linarith
        have hm_bd : ‖mellin δ (1 / 2 : ℂ)‖ ≤ 2 := by
          refine (SingleN2sSelberg.norm_mellin_le_exp hδpos (by norm_num)).trans ?_
          have hre : |(1 / 2 : ℂ).re| = 1 / 2 := by norm_num
          rw [hre]
          exact (Real.exp_le_exp.mpr (by linarith : δ * (1 / 2) ≤ 1 / 2)).trans (by
            have h1 := Real.exp_one_lt_d9
            have hsq' : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; norm_num
            nlinarith [Real.exp_pos (1 / 2 : ℝ)])
        have h'le : h' ≤ 2 * H := by
          dsimp [h']; calc Real.exp δ * H ≤ (1 + 2 * δ) * H := mul_le_mul_of_nonneg_right hexp_d (by positivity)
            _ ≤ 2 * H := by nlinarith [hδ4]
        have hinv : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul, hinv]
        calc m0 * (‖((x' + h' : ℝ) : ℂ) ^ (1 / 2 : ℂ) - (x' : ℂ) ^ (1 / 2 : ℂ)‖ * ‖mellin δ (1 / 2 : ℂ)‖ / (1 / 2))
            ≤ m0 * ((h' / (2 * Real.sqrt X)) * 2 / (1 / 2)) := by
              refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (mul_le_mul hdiff_r hm_bd (norm_nonneg _) (by positivity)) (by norm_num)) (Nat.cast_nonneg _)
          _ = m0 * 2 * h' / Real.sqrt X := by ring
          _ ≤ m0 * 2 * (2 * H) / Real.sqrt X := by
              refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h'le (by positivity)) (Real.sqrt_nonneg _)
          _ ≤ m0 * 8 * H / Real.sqrt X := by
              refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
              nlinarith [Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt riemannZeta (1 / 2 : ℂ))]
      · have hZ0_eq : Z0 = ∅ := by
          by_contra hne
          obtain ⟨ρ, hρ⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have := Finset.mem_singleton.mp (hsub hρ)
          subst this; exact hmem hρ
        rw [hZ0_eq, Finset.sum_empty, norm_zero]
        positivity
    have hZm_eq : ‖∑ ρ ∈ Zm, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        ((((x' + h' : ℝ) : ℂ) ^ ρ - (x' : ℂ) ^ ρ) * mellin δ ρ / ρ)‖ = ‖S_lo x + S_hi x‖ := by
      have hconj_eq : (∑ ρ ∈ Zm, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
          ((((x' + h' : ℝ) : ℂ) ^ ρ - (x' : ℂ) ^ ρ) * mellin δ ρ / ρ)) =
          starRingEnd ℂ (S_lo x + S_hi x) := by
        dsimp only [S_lo, S_hi]
        rw [← Finset.sum_union hZp_disj, ← hZp_split, map_sum]
        refine Finset.sum_bij (fun ρ _ => starRingEnd ℂ ρ)
          (fun ρ hρ => by
            have hρ' := Finset.mem_filter.mp hρ
            have hρZ := (hZ ρ).mp hρ'.1
            rw [Finset.mem_filter, hZ]
            refine ⟨⟨by simpa using hρZ.1, by simpa using hρZ.2.1,
              by simpa using hρZ.2.2.1, by rw [riemannZeta_conj, hρZ.2.2.2, map_zero]⟩, ?_⟩
            simpa using hρ'.2)
          (fun a _ b _ h => by simpa using congrArg (starRingEnd ℂ) h)
          (fun ρ hρ => by
            have hρ' := Finset.mem_filter.mp hρ
            have hρZ := (hZ ρ).mp hρ'.1
            refine ⟨starRingEnd ℂ ρ, Finset.mem_filter.mpr ⟨(hZ _).mpr
              ⟨by simpa using hρZ.1, by simpa using hρZ.2.1,
               by simpa using hρZ.2.2.1, by rw [riemannZeta_conj, hρZ.2.2.2, map_zero]⟩,
              by simpa using hρ'.2⟩, by simp⟩)
          (fun ρ hρ => by
            have hρZ := (hZ ρ).mp (Finset.mem_filter.mp hρ).1
            have hne1 : ρ ≠ 1 := fun h => by have := hρZ.2.1; simp [h] at this
            simp only [map_mul, map_div₀, map_sub, Complex.conj_natCast,
              ofReal_cpow_conj (by positivity : 0 < Real.exp δ * x + Real.exp δ * H) ρ,
              ofReal_cpow_conj (by positivity : 0 < Real.exp δ * x) ρ,
              mellin_conj δ ρ, Complex.conj_conj, analyticOrderNatAt_riemannZeta_conj hne1]
            rfl)
      rw [hconj_eq, Complex.norm_conj]
    have hsplit_Z : (∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        ((((x' + h' : ℝ) : ℂ) ^ ρ - (x' : ℂ) ^ ρ) * mellin δ ρ / ρ)) =
        (∑ ρ ∈ Z0, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
          ((((x' + h' : ℝ) : ℂ) ^ ρ - (x' : ℂ) ^ ρ) * mellin δ ρ / ρ)) +
        ((S_lo x + S_hi x) +
         ∑ ρ ∈ Zm, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
          ((((x' + h' : ℝ) : ℂ) ^ ρ - (x' : ℂ) ^ ρ) * mellin δ ρ / ρ)) := by
      rw [hZ_split, Finset.sum_union hZ_disj2, Finset.sum_union hZ_disj1,
        hZp_split, Finset.sum_union hZp_disj]
      dsimp only [S_lo, S_hi]
      ring
    have halg : (((ψ (x + H) - ψ x - H : ℝ) : ℂ)) =
        (((ψ (x + H) - ψ x) - (ψ (x' + h') - ψ x') : ℝ) : ℂ) +
        (((ψ (x' + h') - ψ x' : ℝ) : ℂ) - mangoldtSum (1 : DirichletCharacter ℂ 1)
          (difference (Real.log (x' + h')) δ (Real.log x') δ)) +
        (mangoldtSum (1 : DirichletCharacter ℂ 1) (difference (Real.log (x' + h')) δ (Real.log x') δ) -
          ((h' : ℂ) * mellin δ 1 - ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
            ((((x' + h' : ℝ) : ℂ) ^ ρ - (x' : ℂ) ^ ρ) * mellin δ ρ / ρ))) +
        ((h' : ℂ) * mellin δ 1 - (H : ℂ)) -
        ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
          ((((x' + h' : ℝ) : ℂ) ^ ρ - (x' : ℂ) ^ ρ) * mellin δ ρ / ρ) := by
      push_cast; ring
    have hnorm_total : |ψ (x + H) - ψ x - H| ≤
        40960020 * Real.log (8 * X) + m0 * 8 * H / Real.sqrt X + 2 * ‖S_lo x‖ + 2 * ‖S_hi x‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      rw [halg, hsplit_Z]
      have h1 : |ψ (x + H) - ψ x - (ψ (x' + h') - ψ x')| ≤ 2 * Real.log (8 * X) := by
        rw [show ψ (x + H) - ψ x - (ψ (x' + h') - ψ x') = (ψ (x + H) - ψ (x' + h')) + (ψ x' - ψ x) by ring]
        calc |ψ (x + H) - ψ (x' + h') + (ψ x' - ψ x)|
            ≤ |ψ (x + H) - ψ (x' + h')| + |ψ x' - ψ x| := abs_add_le _ _
          _ = |ψ (x' + h') - ψ (x + H)| + |ψ x' - ψ x| := by rw [abs_sub_comm]
          _ ≤ Real.log (8 * X) + Real.log (8 * X) := add_le_add hshift2 hshift1
          _ = 2 * Real.log (8 * X) := by ring
      have h2 : ‖((ψ (x' + h') - ψ x' : ℝ) : ℂ) - mangoldtSum (1 : DirichletCharacter ℂ 1)
          (difference (Real.log (x' + h')) δ (Real.log x') δ)‖ ≤ 6 * Real.log (8 * X) := by
        rw [norm_sub_rev]; exact hsharp'
      have h3 := hef.trans hef_bd
      have htri : ∀ a b c d e f : ℂ, ‖a + b + c + d - (e + f)‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
        intro a b c d e f
        calc ‖a + b + c + d - (e + f)‖
            ≤ ‖a + b + c + d‖ + ‖e + f‖ := norm_sub_le _ _
          _ ≤ (‖a + b + c‖ + ‖d‖) + (‖e‖ + ‖f‖) := add_le_add (norm_add_le _ _) (norm_add_le _ _)
          _ ≤ (‖a + b‖ + ‖c‖ + ‖d‖) + (‖e‖ + ‖f‖) := by linarith [norm_add_le (a + b) c]
          _ ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) + (‖e‖ + ‖f‖) := by linarith [norm_add_le a b]
          _ = ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by ring
      have hzm_split : ‖(S_lo x + S_hi x) +
          ∑ ρ ∈ Zm, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
            ((((x' + h' : ℝ) : ℂ) ^ ρ - (x' : ℂ) ^ ρ) * mellin δ ρ / ρ)‖ ≤ 2 * ‖S_lo x‖ + 2 * ‖S_hi x‖ := by
        calc _ ≤ ‖S_lo x + S_hi x‖ + ‖∑ ρ ∈ Zm, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
              ((((x' + h' : ℝ) : ℂ) ^ ρ - (x' : ℂ) ^ ρ) * mellin δ ρ / ρ)‖ := norm_add_le _ _
          _ = 2 * ‖S_lo x + S_hi x‖ := by rw [hZm_eq]; ring
          _ ≤ 2 * (‖S_lo x‖ + ‖S_hi x‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
          _ = 2 * ‖S_lo x‖ + 2 * ‖S_hi x‖ := by ring
      have hn1 : ‖(((ψ (x + H) - ψ x) - (ψ (x' + h') - ψ x') : ℝ) : ℂ)‖ ≤ 2 * Real.log (8 * X) := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact h1
      calc _ ≤ 2 * Real.log (8 * X) + 6 * Real.log (8 * X) + 40960010 * Real.log (8 * X) +
              Real.log (8 * X) + m0 * 8 * H / Real.sqrt X + (2 * ‖S_lo x‖ + 2 * ‖S_hi x‖) := by
            refine (htri _ _ _ _ _ _).trans ?_
            rw [hsplit_Z] at h3
            linarith [hn1, h2, h3, hm1, hZ0_bd, hzm_split]
        _ ≤ 40960020 * Real.log (8 * X) + m0 * 8 * H / Real.sqrt X + 2 * ‖S_lo x‖ + 2 * ‖S_hi x‖ := by
            linarith [Real.log_nonneg (show (1 : ℝ) ≤ 8 * X by linarith)]
    calc (ψ (x + H) - ψ x - H) ^ 2
        = |ψ (x + H) - ψ x - H| ^ 2 := (sq_abs _).symm
      _ ≤ (40960020 * Real.log (8 * X) + m0 * 8 * H / Real.sqrt X + 2 * ‖S_lo x‖ + 2 * ‖S_hi x‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hnorm_total 2
      _ ≤ 4 * ((40960020 * Real.log (8 * X)) ^ 2 + (m0 * 8 * H / Real.sqrt X) ^ 2 +
            (2 * ‖S_lo x‖) ^ 2 + (2 * ‖S_hi x‖) ^ 2) := four_sq_le
      _ = 4 * ((40960020 : ℝ) * Real.log (8 * X)) ^ 2 + 4 * (m0 * 8 * H / Real.sqrt X) ^ 2 +
            16 * ‖S_lo x‖ ^ 2 + 16 * ‖S_hi x‖ ^ 2 := by ring
  have hψ_meas : Measurable ψ := by
    change Measurable ((fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n) ∘ Nat.floor)
    exact (measurable_of_countable _).comp Nat.measurable_floor
  have hJ_int : IntegrableOn (fun x => (ψ (x + H) - ψ x - H) ^ 2) (Set.Icc X (2 * X)) := by
    have hm : Measurable (fun x : ℝ => (ψ (x + H) - ψ x - H) ^ 2) :=
      (((hψ_meas.comp (measurable_id.add_const H)).sub hψ_meas).sub measurable_const).pow_const 2
    haveI : IsFiniteMeasure (volume.restrict (Set.Icc X (2 * X))) := ⟨by simp [measure_Icc_lt_top]⟩
    let Bψ : ℝ := ∑ n ∈ Finset.Icc 1 ⌊3 * X⌋₊, ArithmeticFunction.vonMangoldt n
    refine (integrable_const ((Bψ + H) ^ 2)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnn1 : 0 ≤ ψ x := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hnn2 : 0 ≤ ψ (x + H) := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hle2 : ψ (x + H) ≤ Bψ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith [hx.2])))
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hle1 : ψ x ≤ Bψ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith [hx.2])))
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have habs : |ψ (x + H) - ψ x - H| ≤ Bψ + H := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hSlo_int : IntegrableOn (fun x => ‖S_lo x‖ ^ 2) (Set.Icc X (2 * X)) :=
    (continuousOn_S_diff Z_lo (by linarith) (by linarith)).integrableOn_Icc
  have hShi_int : IntegrableOn (fun x => ‖S_hi x‖ ^ 2) (Set.Icc X (2 * X)) :=
    (continuousOn_S_diff Z_hi (by linarith) (by linarith)).integrableOn_Icc
  haveI : IsFiniteMeasure (volume.restrict (Set.Icc X (2 * X))) := ⟨by simp⟩
  have hrhs_int : IntegrableOn (fun x =>
      4 * ((40960020 : ℝ) * Real.log (8 * X)) ^ 2 +
      4 * (m0 * 8 * H / Real.sqrt X) ^ 2 +
      16 * ‖S_lo x‖ ^ 2 + 16 * ‖S_hi x‖ ^ 2) (Set.Icc X (2 * X)) :=
    (((continuousOn_const.integrableOn_Icc).add continuousOn_const.integrableOn_Icc).add (hSlo_int.const_mul 16)).add (hShi_int.const_mul 16)
  have hJ_le : J ≤
      (4 * ((40960020 : ℝ) * Real.log (8 * X)) ^ 2 + 4 * (m0 * 8 * H / Real.sqrt X) ^ 2) * X +
      16 * (∫ x in Set.Icc X (2 * X), ‖S_lo x‖ ^ 2) +
      16 * (∫ x in Set.Icc X (2 * X), ‖S_hi x‖ ^ 2) := by
    have h1 : J ≤ ∫ x in Set.Icc X (2 * X),
        (4 * ((40960020 : ℝ) * Real.log (8 * X)) ^ 2 +
         4 * (m0 * 8 * H / Real.sqrt X) ^ 2 +
         16 * ‖S_lo x‖ ^ 2 + 16 * ‖S_hi x‖ ^ 2) := by
      refine integral_mono_ae hJ_int hrhs_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hpt_x x hx
    refine h1.trans_eq ?_
    have hmx : (volume (Set.Icc X (2 * X))).toReal = X := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    have hc1 : IntegrableOn (fun _ : ℝ => 4 * ((40960020 : ℝ) * Real.log (8 * X)) ^ 2 +
        4 * (m0 * 8 * H / Real.sqrt X) ^ 2) (Set.Icc X (2 * X)) :=
      continuousOn_const.integrableOn_Icc
    have hadd1 : (∫ x in Set.Icc X (2 * X),
        4 * ((40960020 : ℝ) * Real.log (8 * X)) ^ 2 + 4 * (m0 * 8 * H / Real.sqrt X) ^ 2 +
          16 * ‖S_lo x‖ ^ 2 + 16 * ‖S_hi x‖ ^ 2) =
        (∫ x in Set.Icc X (2 * X),
          4 * ((40960020 : ℝ) * Real.log (8 * X)) ^ 2 + 4 * (m0 * 8 * H / Real.sqrt X) ^ 2 +
            16 * ‖S_lo x‖ ^ 2) +
        (∫ x in Set.Icc X (2 * X), 16 * ‖S_hi x‖ ^ 2) :=
      MeasureTheory.integral_add (hc1.add (hSlo_int.const_mul 16)) (hShi_int.const_mul 16)
    have hadd2 : (∫ x in Set.Icc X (2 * X),
        4 * ((40960020 : ℝ) * Real.log (8 * X)) ^ 2 + 4 * (m0 * 8 * H / Real.sqrt X) ^ 2 +
          16 * ‖S_lo x‖ ^ 2) =
        (∫ x in Set.Icc X (2 * X),
          4 * ((40960020 : ℝ) * Real.log (8 * X)) ^ 2 + 4 * (m0 * 8 * H / Real.sqrt X) ^ 2) +
        (∫ x in Set.Icc X (2 * X), 16 * ‖S_lo x‖ ^ 2) :=
      MeasureTheory.integral_add hc1 (hSlo_int.const_mul 16)
    rw [hadd1, hadd2, MeasureTheory.setIntegral_const,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      smul_eq_mul, Measure.real_def, hmx]
    ring
  have hlow := low_zero_L2_bound hRH D hDpos hD hX hH1 hHX Z hZ
  have hhigh := high_zero_L2_bound hRH D hDpos hD hX hH1 hHX Z hZ
  have hXV := X_mul_l_sq_le_V (X := X) (H := H) (by linarith) hH1 hHX
  have hHXV := H_X_l_le_V (X := X) (H := H) (by linarith) hH1 hHX
  have hl8_le : Real.log (8 * X) ≤ 2 * l := log_eight_X_le_two_l (by linarith)
  have hrem_V : 4 * ((40960020 : ℝ) * Real.log (8 * X)) ^ 2 * X ≤ 16 * (40960020 : ℝ) ^ 2 * V := by
    have hsq : (Real.log (8 * X)) ^ 2 ≤ (2 * l) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hl8_le 2
    calc 4 * ((40960020 : ℝ) * Real.log (8 * X)) ^ 2 * X
        ≤ 4 * ((40960020 : ℝ) ^ 2 * (4 * l ^ 2)) * X := by
          nlinarith [sq_nonneg (40960020 : ℝ)]
      _ = 16 * (40960020 : ℝ) ^ 2 * (X * l ^ 2) := by ring
      _ ≤ 16 * (40960020 : ℝ) ^ 2 * V :=
          mul_le_mul_of_nonneg_left hXV (by positivity)
  have hz0_V : 4 * (m0 * 8 * H / Real.sqrt X) ^ 2 * X ≤ 256 * m0 ^ 2 * V := by
    have hsqX : (Real.sqrt X) ^ 2 = X := Real.sq_sqrt (by linarith)
    have hcalc : 4 * (m0 * 8 * H / Real.sqrt X) ^ 2 * X = 256 * m0 ^ 2 * H ^ 2 := by
      rw [div_pow, hsqX]
      field_simp [show X ≠ 0 by linarith]
      ring
    rw [hcalc]
    have hH2_le : H ^ 2 ≤ V := by
      have hl1 : 1 ≤ l := log_two_X_ge_one (by linarith)
      have hH2 : H ^ 2 ≤ H * X := by rw [sq]; exact mul_le_mul_of_nonneg_left hHX (by linarith)
      have h1 : H * X ≤ H * X * l := le_mul_of_one_le_right (by positivity) hl1
      exact hH2.trans (h1.trans hHXV)
    exact mul_le_mul_of_nonneg_left hH2_le (by positivity)
  have h16_comb : 16 * (∫ x in Set.Icc X (2 * X), ‖S_lo x‖ ^ 2) +
      16 * (∫ x in Set.Icc X (2 * X), ‖S_hi x‖ ^ 2) ≤ 2360320 * D * V := by
    calc _ ≤ 16 * (64 * D * V) + 16 * (147456 * D * V) := by
          have hlow' : (∫ x in Set.Icc X (2 * X), ‖S_lo x‖ ^ 2) ≤ 64 * D * V := hlow
          have hhigh' : (∫ x in Set.Icc X (2 * X), ‖S_hi x‖ ^ 2) ≤ 147456 * D * V := hhigh
          linarith [hlow', hhigh']
      _ = 2360320 * D * V := by ring
  linarith [hJ_le, hrem_V, hz0_V, h16_comb]

private lemma small_X_bound {X H : ℝ} (hX2 : 2 ≤ X) (hX10 : X ≤ 10) (hH1 : 1 ≤ H) (hHX : H ≤ X) :
    let ψ : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n
    let J := ∫ x in Set.Icc X (2 * X), (ψ (x + H) - ψ x - H) ^ 2
    let l := Real.log (2 * X)
    let T := X / H
    let lo : ℝ → ℕ → ℝ := fun Y m =>
      2 * Real.pi * Real.exp (-(1 / 2 : ℝ) - (3 / 10 : ℝ) / (m : ℝ)) * Y ^ (1 / (m : ℝ))
    let hi : ℝ → ℕ → ℝ := fun Y m =>
      512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * Y ^ (1 / (m : ℝ))
    let idx : ℝ → Finset ℕ := fun Y => Finset.Ico 2 ⌈Real.sqrt (Real.log Y / 6)⌉₊
    let V := H * X * (l + l ^ 2 * min 1 (Real.sqrt (l ^ 2 / H)) +
      ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 * min 1
        (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)))
    J ≤ 16900 * V := by
  intro ψ J l T lo hi idx V
  have hψ_meas : Measurable ψ := by
    change Measurable ((fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n) ∘ Nat.floor)
    exact (measurable_of_countable _).comp Nat.measurable_floor
  have hlog30 : Real.log 30 ≤ 4 := by
    have h30 : (30 : ℝ) ≤ Real.exp 4 := by
      have he1 : 2.7 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact (by norm_num : (30 : ℝ) ≤ (2.7 : ℝ) ^ 4).trans (pow_le_pow_left₀ (by norm_num) he1 4)
    rw [← Real.log_exp 4]
    exact Real.log_le_log (by norm_num) h30
  have hψ_bd : ∀ x ∈ Set.Icc X (2 * X), (ψ (x + H) - ψ x - H) ^ 2 ≤ 16900 := by
    intro x hx
    have hxh30 : x + H ≤ 30 := by linarith [hx.2]
    have hψ_le : ψ (x + H) ≤ 120 := by
      dsimp only [ψ]
      have hsub : Finset.Icc 1 ⌊x + H⌋₊ ⊆ Finset.Icc 1 30 :=
        Finset.Icc_subset_Icc_right (Nat.floor_le_of_le (by push_cast; linarith))
      calc ∑ n ∈ Finset.Icc 1 ⌊x + H⌋₊, ArithmeticFunction.vonMangoldt n
          ≤ ∑ n ∈ Finset.Icc 1 30, ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ ≤ ∑ _n ∈ Finset.Icc 1 30, (4 : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnI := Finset.mem_Icc.mp hn
            refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
            exact (Real.log_le_log (by exact_mod_cast hnI.1) (by exact_mod_cast hnI.2)).trans hlog30
        _ = 120 := by simp; norm_num
    have hnn1 : 0 ≤ ψ x := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hnn2 : 0 ≤ ψ (x + H) := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hle1 : ψ x ≤ ψ (x + H) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith)))
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have habs : |ψ (x + H) - ψ x - H| ≤ 130 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc (ψ (x + H) - ψ x - H) ^ 2 = |ψ (x + H) - ψ x - H| ^ 2 := (sq_abs _).symm
      _ ≤ 130 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = 16900 := by norm_num
  have hJ_int : IntegrableOn (fun x => (ψ (x + H) - ψ x - H) ^ 2) (Set.Icc X (2 * X)) := by
    have hm : Measurable (fun x : ℝ => (ψ (x + H) - ψ x - H) ^ 2) :=
      (((hψ_meas.comp (measurable_id.add_const H)).sub hψ_meas).sub measurable_const).pow_const 2
    haveI : IsFiniteMeasure (volume.restrict (Set.Icc X (2 * X))) := ⟨by simp [measure_Icc_lt_top]⟩
    refine (integrable_const 16900).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hψ_bd x hx
  haveI : IsFiniteMeasure (volume.restrict (Set.Icc X (2 * X))) := ⟨by simp⟩
  have hJ_le : J ≤ 16900 * X := by
    have hmx : (volume (Set.Icc X (2 * X))).toReal = X := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    calc J ≤ ∫ _x in Set.Icc X (2 * X), (16900 : ℝ) := by
          refine integral_mono_ae hJ_int (integrable_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          exact hψ_bd x hx
      _ = 16900 * X := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, hmx, mul_comm]
  have hV_ge : X ≤ V := by
    have hl1 : 1 ≤ l := log_two_X_ge_one hX2
    have hHXV := H_X_l_le_V hX2 hH1 hHX
    have hHX1 : X ≤ H * X := le_mul_of_one_le_left (by linarith) hH1
    have h1 : H * X ≤ H * X * l := le_mul_of_one_le_right (by positivity) hl1
    exact hHX1.trans (h1.trans hHXV)
  linarith

end TriangleLogSavingSZ4

theorem Conjectures.TriangleLogSaving.SZ4 : (RiemannHypothesis →
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta ((1/2:ℂ) + (y:ℂ)*Complex.I)
let lo : ℝ → ℕ → ℝ := fun Y m =>
  2*Real.pi*Real.exp (-(1/2:ℝ)-(3/10:ℝ)/(m:ℝ))*Y^(1/(m:ℝ))
let hi : ℝ → ℕ → ℝ := fun Y m =>
  512*Real.pi*Real.exp ((Real.log 2+3/10)/(m:ℝ))*Y^(1/(m:ℝ))
let idx : ℝ → Finset ℕ := fun Y => Finset.Ico 2 ⌈Real.sqrt (Real.log Y/6)⌉₊
let ψ : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n
let J : ℝ → ℝ → ℝ := fun X H =>
  ∫ x in Set.Icc X (2*X), (ψ (x+H)-ψ x-H)^2
let V : ℝ → ℝ → ℝ := fun X H =>
 let l := Real.log (2*X)
 let T := X/H
 H*X*(l + l^2*min 1 (Real.sqrt (l^2/H)) +
   ∑ m ∈ idx (2*X), (l/(m:ℝ))^2*min 1
    (min (Real.sqrt (T/(lo X m/4))) (2*hi (2*X) m/T)))
(∃ D : ℝ, 0 < D ∧ ∀ Y a T : ℝ, 2 ≤ Y → 0 ≤ a → a < T → 1 ≤ T → T ≤ Y^2 →
 let F : ℝ → ℂ := fun x => ∑ᶠ y : ℝ, if a < y ∧ y ≤ T then (mult y:ℂ)*e (y*Real.log x) else 0
 let l := Real.log Y
 let B := ∑ m ∈ idx Y, if lo Y m/4 ≤ T ∧ a < 2*hi Y m then
   min T (2*hi Y m)*(l/(m:ℝ))^2 else 0
 let U := if a < Y ∧ Y/l^2 ≤ 2*T then min T Y*l^2 else 0
 (∫ x in Set.Icc Y (2*Y), ‖F x‖^2/x) ≤ D*(T*l+B+U)) →
∃ C : ℝ, 0 < C ∧ ∀ X H : ℝ, 2 ≤ X → 1 ≤ H → H ≤ X → J X H ≤ C*V X H) := by
  intro hRH e mult lo hi idx ψ J V hD_ex
  obtain ⟨D, hDpos, hD⟩ := hD_ex
  let m0 : ℝ := (analyticOrderNatAt riemannZeta (1 / 2 : ℂ) : ℝ)
  let C : ℝ := max 16900 (16 * (40960020 : ℝ) ^ 2 + 256 * m0 ^ 2 + 2360320 * D)
  refine ⟨C, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16900) (le_max_left _ _), ?_⟩
  intro X H hX2 hH1 hHX
  have hV_nn : 0 ≤ V X H := by
    have hl1 := TriangleLogSavingSZ4.log_two_X_ge_one hX2
    have hHX1 : X ≤ H * X := le_mul_of_one_le_left (by linarith) hH1
    have h1 : H * X ≤ H * X * Real.log (2 * X) := le_mul_of_one_le_right (by positivity) hl1
    exact (by linarith : 0 ≤ X).trans (hHX1.trans (h1.trans (TriangleLogSavingSZ4.H_X_l_le_V hX2 hH1 hHX)))
  rcases le_or_gt X 10 with hX10 | hX10
  · have hs := TriangleLogSavingSZ4.small_X_bound hX2 hX10 hH1 hHX
    exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hV_nn)
  · have hl := TriangleLogSavingSZ4.large_X_bound hRH D hDpos hD hX10.le hH1 hHX
    exact hl.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hV_nn)
