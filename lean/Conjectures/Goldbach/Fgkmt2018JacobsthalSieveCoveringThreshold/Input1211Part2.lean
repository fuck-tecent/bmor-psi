import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Input1211Analytic

namespace FgkmtInput1211
noncomputable section
open Complex MeasureTheory Set Filter Topology DirichletCharacter Metric
open scoped ArithmeticFunction.vonMangoldt BigOperators FourierTransform Real
namespace M
variable (t : ℝ)
lemma ϛ {q : ℕ} [ἅ q]
    (χ : ğ q) (_hsq : χ ^ 2 = 1) {σ : ℝ} (ἱ : 1 < σ) :
    0 ≤ (Æ (σ : ℂ)).re + (Â χ (σ : ℂ)).re := by
  have h := Ö ἱ [(1, λ _ ↦ 1, 0), (1, λ n ↦ χ n, 0)]
    (by intro p ἰ n; simp only [List.mem_cons, List.not_mem_nil, or_false] at ἰ
        rcases ἰ with rfl | rfl <;> simp [Ċ])
    λ n _ ↦ by
      simp only [Ő, ŝ, ő, Ş, Ż, ţ,
        Ź, neg_zero, ű, ἃ, ἄ, Ἁ]
      linarith [(ŵ ((Ņ _).trans (χ.norm_le_one n))).1]
  simp only [Ő, ŝ, ő, Ş, Ż, ἃ,
    ţ, Ź, Ż] at h
  rw [Å (by simpa), Ã χ (by simpa)]; linarith
lemma ϭ {ἲ ἳ : ℕ} [ἅ ἲ] [ἅ ἳ] [ἅ (Nat.lcm ἲ ἳ)]
    (ἰ : ğ ἲ) (ἱ : ğ ἳ)
    (Ἰ : ἰ ^ 2 = 1) (Ἱ : ἱ ^ 2 = 1) {σ : ℝ} (Ἶ : 1 < σ) :
    0 ≤ (Æ (σ : ℂ)).re + (Â ἰ (σ : ℂ)).re +
        (Â ἱ (σ : ℂ)).re + (Â (DirichletCharacter.mul ἰ ἱ) (σ : ℂ)).re := by
  have h := Ö Ἶ
    [(1, λ _ ↦ 1, 0), (1, λ n ↦ ἰ n, 0), (1, λ n ↦ ἱ n, 0), (1, λ n ↦ (DirichletCharacter.mul ἰ ἱ) n, 0)]
    (by intro p Ἲ n; simp only [List.mem_cons, List.not_mem_nil, or_false] at Ἲ
        rcases Ἲ with rfl | rfl | rfl | rfl <;> simp [Ċ])
    λ n _ ↦ by
      simp only [Ő, ŝ, ő, Ş, Ż, ţ,
        Ź, neg_zero, ű, ἃ, ἄ, Ἁ]
      have ἶ : (DirichletCharacter.mul ἰ ἱ) n = ἰ n * ἱ n := by
        by_cases ἴ : Nat.Coprime n (Nat.lcm ἲ ἳ)
        · obtain ⟨u, Ἳ⟩ := (ė n _).mpr ἴ
          dsimp only [DirichletCharacter.mul]
          rw [← Ἳ, MulChar.mul_apply,
            changeLevel_eq_cast_of_dvd ἰ (Nat.dvd_lcm_left ἲ ἳ) u,
            changeLevel_eq_cast_of_dvd ἱ (Nat.dvd_lcm_right ἲ ἳ) u,
            Ἳ, ZMod.cast_natCast (Nat.dvd_lcm_left ἲ ἳ), ZMod.cast_natCast (Nat.dvd_lcm_right ἲ ἳ)]
        · rw [(DirichletCharacter.mul ἰ ἱ).map_nonunit (by rwa [ė])]
          have ἷ : ¬ (Nat.Coprime n ἲ ∧ Nat.Coprime n ἳ) :=
            λ ⟨h1, h2⟩ ↦ ἴ ((h1.mul_right h2).coprime_dvd_right (Nat.lcm_dvd_mul ἲ ἳ))
          rw [not_and_or] at ἷ; rcases ἷ with h | h
          · rw [ἰ.map_nonunit (by rwa [ė]), ź]
          · rw [ἱ.map_nonunit (by rwa [ė]), Ź]
      have ἵ : ((DirichletCharacter.mul ἰ ἱ) n).re = (ἰ n).re * (ἱ n).re := by
        rw [ἶ, Ἀ, (show (ἰ n).im = 0 by rcases ê ἰ Ἰ n with h | h | h <;> simp [h]), (show (ἱ n).im = 0 by rcases ê ἱ Ἱ n with h | h | h <;> simp [h]), Ź, ż]
      have Ἴ := (ŵ ((Ņ _).trans (ἰ.norm_le_one n))).1
      have Ἵ := (ŵ ((Ņ _).trans (ἱ.norm_le_one n))).1
      rw [ἵ]; nlinarith
  simp only [Ő, ŝ, ő, Ş, Ż, ἃ,
    ţ, Ź, Ż] at h
  rw [Å (by simpa), Ã ἰ (by simpa),
    Ã ἱ (by simpa), Ã (DirichletCharacter.mul ἰ ἱ) (by simpa)]
  linarith
lemma Ϗ {ἱ ἲ : ℕ} [ἅ ἱ] [ἅ ἲ]
    (ἶ : ğ ἱ) (Ἲ : ğ ἲ)
    (Ἳ : ἶ.IsPrimitive) (Ἴ : Ἲ.IsPrimitive) (ἵ : ἶ ^ 2 = 1) (Ἵ : ἱ ≠ ἲ) :
    DirichletCharacter.mul ἶ Ἲ ≠ 1 := by
  have : ἅ (Nat.lcm ἱ ἲ) := ⟨Nat.lcm_ne_zero (NeZero.ne ἱ) (NeZero.ne ἲ)⟩
  intro Ἶ
  set ϫ := changeLevel (Nat.dvd_lcm_left ἱ ἲ) ἶ
  set ἳ := changeLevel (Nat.dvd_lcm_right ἱ ἲ) Ἲ
  have ἰ : ϫ ^ 2 = 1 := by
    dsimp only [ϫ]
    rw [← map_pow, ἵ, map_one]
  have ἴ : ϫ * ἳ = 1 := Ἶ
  have ἷ : ϫ = ἳ := by
    calc ϫ = ϫ * 1 := (ἄ _).symm
      _ = ϫ * (ϫ * ἳ) := by rw [ἴ]
      _ = ϫ ^ 2 * ἳ := by rw [sq, Ŵ]
      _ = ἳ := by rw [ἰ, ἃ]
  have Ἰ : ϫ.conductor = ἱ := by
    rw [conductor_changeLevel, Ἳ]
  have Ἱ : ἳ.conductor = ἲ := by
    rw [conductor_changeLevel, Ἴ]
  exact Ἵ (by rw [← Ἰ, ἷ, Ἱ])
def Ó : ℝ := max (8 * Í) 80
lemma î : (80 : ℝ) ≤ Ó := Š _ _
lemma ϱ : 8 * Í ≤ Ó := Ŧ _ _
def È : ℝ := 10 * (604 + 20 * Real.log Ó)
lemma Ø : (6040 : ℝ) ≤ È := by
  have ἰ : 0 ≤ Real.log Ó := Ŀ (by linarith [î])
  unfold È; linarith
lemma ϴ {L : ℝ} (Ἳ : 2 < L) :
    7 + 40 * (Real.log Ó + 2 * Real.log È + 5 * L) < È * L / 4 := by
  have ἱ : 0 < È := by linarith [Ø]
  have ἲ : Real.log (1000 : ℝ) ≤ 10 := by
    have ἳ : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
    have Ἱ := ŀ (by norm_num : (0 : ℝ) < 1000) ἳ
    rw [ŗ] at Ἱ
    have Ἴ : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    push_cast at Ἱ; linarith
  have ἷ : Real.log È ≤ 10 + È / 1000 := by
    have Ἰ : È = 1000 * (È / 1000) := by ring
    rw [Ἰ, ŕ (by norm_num) (by positivity)]
    have Ἲ := Đ (show 0 < È / 1000 by positivity)
    linarith
  have ἰ : 0 ≤ Real.log Ó := Ŀ (by linarith [î])
  have ἴ : 7 + 40 * (Real.log Ó + 2 * Real.log È + 5 * L) ≤
      (807 + 40 * Real.log Ó) + (2 / 25 : ℝ) * È + 200 * L := by
    linarith
  have ἵ : (807 + 40 * Real.log Ó) + (2 / 25 : ℝ) * È + 200 * L <
      (604 + 20 * Real.log Ó) * L + (1 / 25 : ℝ) * È * L := by
    nlinarith [ἰ, ἱ]
  have ἶ : (604 + 20 * Real.log Ó) * L + (1 / 25 : ℝ) * È * L =
      (7 / 50 : ℝ) * È * L := by
    unfold È; ring
  nlinarith [ἱ, Ἳ]
lemma ϯ {X : ℝ} (ἱ : 1 ≤ X) : (1 : ℝ) ≤ Ó * È ^ 2 * X ^ 5 := by
  have ἲ : (1 : ℝ) ≤ Ó := by linarith [î]
  have ἳ : (1 : ℝ) ≤ È ^ 2 := by have := Ø; nlinarith
  have ἴ : (1 : ℝ) ≤ X ^ 5 := one_le_pow₀ ἱ
  have ἰ : (1 : ℝ) ≤ Ó * È ^ 2 := by nlinarith
  nlinarith
lemma ϶ {X : ℝ} (ἲ : 0 < X) :
    Real.log (Ó * È ^ 2 * X ^ 5) = Real.log Ó + 2 * Real.log È + 5 * Real.log X := by
  have ἰ : 0 < Ó := by linarith [î]
  have ἱ : 0 < È := by linarith [Ø]
  rw [ŕ (by positivity) (by positivity),
    ŕ ἰ.ne' (by positivity),
    ŗ, ŗ]
  push_cast; ring
abbrev ë (Q : ℕ) (T t : ℝ) : ℂ := ((1 + 1 / (È * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) + I * (t : ℂ)
abbrev ϲ (Q : ℕ) (T : ℝ) : ℝ := 8 * (Real.log Ó + 2 * Real.log È + 5 * Real.log ((Q : ℝ) * (T + 4)))
lemma ϩ {Q : ℕ} (ἲ : 2 ≤ Q) {T : ℝ} (ἳ : 2 ≤ T) : 2 < Real.log ((Q : ℝ) * (T + 4)) := by
  have ἱ : (2 : ℝ) ≤ Q := by exact_mod_cast ἲ
  have ἰ : rexp 2 < (Q : ℝ) * (T + 4) := by
    have := Ğ; rw [show (2 : ℝ) = 1 + 1 by norm_num, ř]; nlinarith [Ř 1]
  exact (Ŗ 2).symm.trans_lt (Real.log_lt_log (Ř 2) ἰ)
lemma Ç {N Q : ℕ} [ἅ N] (὆ : 2 ≤ Q) (ὒ : N ≤ Q * Q)
    (χ : ğ N) (Ἲ : χ ≠ 1) {T t : ℝ} (ὓ : 2 ≤ T) (ὕ : |t| ≤ 2 * (T + 1))
    {S : List ℂ} (Ἷ : S.Nodup) (὇ : ∀ ρ ∈ S, ρ ∈ closedBall (ë Q T t) (1 / 4) ∧ χ.LFunction ρ = 0) :
    (Â χ (ë Q T t)).re ≤ ϲ Q T + (S.length : ℝ) -
      (S.map (λ ρ ↦ (1 / (ë Q T t - ρ)).re)).sum := by
  set X : ℝ := (Q : ℝ) * (T + 4); set L := Real.log X; set δ := 1 / (È * L); set σ := 1 + δ; set ἰ := ë Q T t
  have Ὀ : (2 : ℝ) ≤ Q := by exact_mod_cast ὆
  have ὀ : (12 : ℝ) ≤ X := by dsimp [X]; nlinarith
  have Ὁ := ϩ ὆ ὓ; have ὔ := Ø
  have Ἳ : 0 < δ := by dsimp [δ]; positivity
  have Ὂ : δ ≤ 1 / 4 := by dsimp [δ]; rw [Ł (by positivity) (by norm_num)]; nlinarith
  have ἱ : ἰ.re = σ := by simp [ἰ, ë, σ, δ, L, X]
  have ἲ : χ.LFunction ἰ ≠ 0 := ĉ χ (.inl Ἲ) (by rw [ἱ]; dsimp [σ]; linarith)
  have Ἴ : ∀ z ∈ closedBall ἰ (1 / 2), ‖χ.LFunction z‖ ≤ (Ó * È ^ 2 * X ^ 5) * ‖χ.LFunction ἰ‖ := λ z ὑ ↦ by
    have Ἰ := é χ Ἲ (by dsimp [σ]; linarith : 1 < σ) (by dsimp [σ]; linarith : σ ≤ 5 / 4) ὑ
    have ἳ := ϐ χ (by dsimp [σ]; linarith : 1 < σ) t
    rw [show σ - 1 = δ by dsimp [σ]; ring] at ἳ
    have ἴ : ‖1 / χ.LFunction ἰ‖ ≤ 2 / δ := ἳ.trans (Ē (by dsimp [σ]; linarith) Ἳ.le)
    have Ὃ : (N : ℝ) ^ 2 ≤ (Q : ℝ) ^ 4 := by
      have ὁ : (N : ℝ) ≤ (Q : ℝ) ^ 2 := by simpa [sq] using (show (N : ℝ) ≤ ((Q * Q : ℕ) : ℝ) by exact_mod_cast ὒ)
      calc (N : ℝ) ^ 2 ≤ ((Q : ℝ) ^ 2) ^ 2 := Ĺ (ł N) ὁ 2
        _ = (Q : ℝ) ^ 4 := by ring
    have Ὄ : (Q : ℝ) ^ 4 * (T + 4) ≤ X ^ 4 := by
      have ὁ := ē (one_le_pow₀ (by linarith : (1 : ℝ) ≤ T + 4) (n := 3)) (by positivity : 0 ≤ (Q : ℝ) ^ 4 * (T + 4))
      linarith [show (Q : ℝ) ^ 4 * (T + 4) * (T + 4) ^ 3 = X ^ 4 by dsimp [X]; ring]
    have Ὅ : L ≤ X := (Đ (by linarith)).trans (by linarith)
    have ὎ : 4 * Í ≤ Ó := by linarith [ϱ, å]
    have ἵ : Í * (4 + |t|) * (N : ℝ) ^ 2 * (2 / δ) ≤ Ó * È ^ 2 * X ^ 5 := by
      rw [show 2 / δ = 2 * È * L by dsimp [δ]; field_simp [(by linarith : L ≠ 0)]]
      have ὏ := å; have ὐ : 0 ≤ Ó := by linarith [î]
      calc Í * (4 + |t|) * (N : ℝ) ^ 2 * (2 * È * L)
          ≤ Í * (2 * (T + 4)) * (Q : ℝ) ^ 4 * (2 * È * L) := by gcongr; linarith
        _ = (4 * Í) * È * ((Q : ℝ) ^ 4 * (T + 4)) * L := by ring
        _ ≤ Ó * È ^ 2 * X ^ 4 * X := by gcongr; nlinarith
        _ = Ó * È ^ 2 * X ^ 5 := by ring
    refine (div_le_iff₀ (ĺ ἲ)).mp ?_
    rw [← Ÿ, show χ.LFunction z / χ.LFunction ἰ = χ.LFunction z * (1 / χ.LFunction ἰ) by ring, ŷ]
    exact (Ū Ἰ ἴ (Ť _) (by have := å; positivity)).trans ἵ
  have ἶ := û (r := 1 / 4) (R := 1 / 2) (by norm_num) (by norm_num) (ϯ (by linarith))
    ((Ĕ Ἲ).differentiableOn.analyticOnNhd isOpen_univ |>.mono (subset_univ _))
    ἲ Ἴ (λ ρ _ Ἵ ↦ by by_contra ἷ; push Not at ἷ; exact ĉ χ (.inl Ἲ) (by rw [ἱ] at ἷ; dsimp [σ] at ἷ; linarith) Ἵ)
    Ἷ ὇
  rw [show (2 : ℝ) / (1 / 4) = 8 by norm_num, ϶ (show 0 < X by linarith)] at ἶ
  have ὂ : (S.map (λ ρ ↦ (1 / (ἰ - ρ)).re)).sum - (S.length : ℝ) ≤
      (S.map (λ ρ ↦ (1 / (ἰ - ρ)).re - (ἰ - ρ).re / (1 / 2 : ℝ) ^ 2)).sum := by
    have Ἱ : ∀ l : List ℂ, (∀ ρ ∈ l, ρ ∈ closedBall ἰ (1 / 4)) →
        (l.map (λ ρ ↦ (1 / (ἰ - ρ)).re)).sum - (l.length : ℝ) ≤
          (l.map (λ ρ ↦ (1 / (ἰ - ρ)).re - (ἰ - ρ).re / (1 / 2 : ℝ) ^ 2)).sum := λ l ↦ by
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro ὅ; simp only [Ő, ő, List.length_cons, Nat.cast_add, Ŝ]
        have ὃ := ὅ a (į ..); rw [Ň, ś] at ὃ
        have Ô := (ŵ ((Ņ (a - ἰ)).trans ὃ)).1
        rw [ἆ] at Ô
        have ὄ : (ἰ - a).re / (1 / 2 : ℝ) ^ 2 ≤ 1 := by rw [ἆ, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; linarith
        linarith [ih λ ρ Ἶ ↦ ὅ ρ (Ĥ a Ἶ)]
    exact Ἱ S λ ρ Ἶ ↦ (὇ ρ Ἶ).1
  unfold Â; dsimp [ϲ]; linarith
lemma Ϝ {Q : ℕ} (Ὂ : 2 ≤ Q) {T γ : ℝ} (ὐ : 2 ≤ T) (ὓ : |γ| ≤ T + 1) :
    (Æ (ë Q T (2 * γ))).re ≤ ϲ Q T +
      (1 / (È * Real.log ((Q : ℝ) * (T + 4)))) / ((1 / (È * Real.log ((Q : ℝ) * (T + 4)))) ^ 2 + 4 * γ ^ 2) := by
  set X : ℝ := (Q : ℝ) * (T + 4); set L := Real.log X; set δ := 1 / (È * L); set σ := 1 + δ; set ἲ := ë Q T (2 * γ)
  have Ὃ : (2 : ℝ) ≤ Q := by exact_mod_cast Ὂ
  have ὇ : (12 : ℝ) ≤ X := by dsimp [X]; nlinarith
  have Ὄ := ϩ Ὂ ὐ; have ὑ := Ø
  have Ἲ : 0 < δ := by dsimp [δ]; positivity
  have Ὅ : δ ≤ 1 / 4 := by dsimp [δ]; rw [Ł (by positivity) (by norm_num)]; nlinarith
  have ἰ : ἲ.re = σ := by simp [ἲ, ë, σ, δ, L, X]
  have ἳ : ἲ.im = 2 * γ := by simp [ἲ, ë]
  have ἱ : ἲ ≠ 1 := λ h ↦ by have := ſ Complex.re h; rw [ἰ, Ἁ] at this; dsimp [σ] at this; linarith
  have ἴ : riemannZeta ἲ ≠ 0 := ć (by rw [ἰ]; dsimp [σ]; linarith)
  have Ἵ : Ï ἲ ≠ 0 := by rw [Ë (by rw [ἰ]; dsimp [σ]; linarith) ἱ]; exact mul_ne_zero (Ń ἱ) ἴ
  have ὄ : Ľ Ï (closedBall ἲ (1 / 2)) :=
    (ϡ.analyticOnNhd (isOpen_lt ļ ō)).mono λ z Ἴ ↦ by
      rw [Ň, ś] at Ἴ
      have := (ŵ ((Ņ (z - ἲ)).trans Ἴ)).1
      rw [ἆ, ἰ] at this; change 0 < z.re; dsimp [σ] at this; linarith
  have ὅ : ∀ z ∈ closedBall ἲ (1 / 2), ‖Ï z‖ ≤ (Ó * È ^ 2 * X ^ 5) * ‖Ï ἲ‖ := λ z Ἴ ↦ by
    rw [Ň, ś] at Ἴ
    have Ô := ŵ ((Ņ (z - ἲ)).trans Ἴ)
    have Ἶ := ŵ ((abs_im_le_norm (z - ἲ)).trans Ἴ)
    rw [ἆ, ἰ] at Ô; rw [Ἃ, ἳ] at Ἶ
    have Ἷ : |z.im| + 4 ≤ 2 * (T + 4) := by
      have ὒ : |z.im| ≤ |2 * γ| + |z.im - 2 * γ| := by simpa [add_sub_cancel] using abs_add_le (2 * γ) (z.im - 2 * γ)
      have ὎ : |2 * γ| = 2 * |γ| := by rw [abs_mul, Ŭ two_pos]
      linarith [ŭ Ἶ]
    have ὀ : ‖Ï z‖ ≤ 40 * (T + 4) ^ 2 := by
      have := Ϥ (by dsimp [σ] at Ô; linarith : 1 / 2 ≤ z.re) (by dsimp [σ] at Ô; linarith : z.re ≤ 2)
      linarith [Ĺ (by positivity) Ἷ 2, show 10 * (2 * (T + 4)) ^ 2 = 40 * (T + 4) ^ 2 by ring]
    have ἷ : ‖1 / riemannZeta ἲ‖ ≤ 2 / δ := by
      have h := ø (show 1 < σ by dsimp [σ]; linarith) (2 * γ)
      rw [show σ - 1 = δ by dsimp [σ]; ring] at h
      exact (h.2.1.trans h.2.2).trans (Ē (by dsimp [σ]; linarith) Ἲ.le)
    have Ἰ : ‖1 / (ἲ - 1)‖ ≤ 1 / δ := by
      rw [Ÿ, norm_one]; refine one_div_le_one_div_of_le Ἲ ?_
      have := Ņ (ἲ - 1)
      rwa [ἆ, ἰ, Ἁ, show σ - 1 = δ by dsimp [σ]; ring, Ŭ Ἲ] at this
    have Ἱ : ‖1 / Ï ἲ‖ ≤ 2 / δ ^ 2 := by
      rw [Ë (by rw [ἰ]; dsimp [σ]; linarith) ἱ,
        show (1 : ℂ) / ((ἲ - 1) * riemannZeta ἲ) = (1 / (ἲ - 1)) * (1 / riemannZeta ἲ) by rw [div_mul_div_comm, ἃ], ŷ]
      exact (Ū Ἰ ἷ (Ť _) (by positivity)).trans_eq (by ring)
    have Ἳ : 40 * (T + 4) ^ 2 * (2 / δ ^ 2) ≤ Ó * È ^ 2 * X ^ 5 := by
      rw [show 2 / δ ^ 2 = 2 * È ^ 2 * L ^ 2 by dsimp [δ]; field_simp [(by linarith : L ≠ 0)]]
      have ὏ : (T + 4) ^ 2 ≤ X ^ 2 := Ĺ (by linarith) (by dsimp [X]; nlinarith) 2
      have Ὀ : L ^ 2 ≤ X ^ 2 := Ĺ (by linarith) ((Đ (by linarith)).trans (by linarith)) 2
      have Ὁ : X ^ 4 ≤ X ^ 5 := by linarith [ē (show (1 : ℝ) ≤ X by linarith) (by positivity : 0 ≤ X ^ 4), show X ^ 4 * X = X ^ 5 by ring]
      have := î
      calc 40 * (T + 4) ^ 2 * (2 * È ^ 2 * L ^ 2) = 80 * È ^ 2 * ((T + 4) ^ 2 * L ^ 2) := by ring
        _ ≤ Ó * È ^ 2 * (X ^ 2 * X ^ 2) := by gcongr
        _ = Ó * È ^ 2 * X ^ 4 := by ring
        _ ≤ Ó * È ^ 2 * X ^ 5 := by gcongr
    refine (div_le_iff₀ (ĺ Ἵ)).mp ?_
    rw [← Ÿ, show Ï z / Ï ἲ = Ï z * (1 / Ï ἲ) by ring, ŷ]
    exact (Ū ὀ Ἱ (Ť _) (by positivity)).trans Ἳ
  have ἵ := û (r := 1 / 4) (R := 1 / 2) (S := []) (by norm_num) (by norm_num) (ϯ (by linarith)) ὄ Ἵ ὅ
    (λ ρ _ ὃ ↦ by
      by_contra ἶ; push Not at ἶ; rw [ἰ] at ἶ
      have ὁ : ρ ≠ 1 := λ h ↦ by have := ſ Complex.re h; simp at this; dsimp [σ] at ἶ; linarith
      rw [Ë (by dsimp [σ] at ἶ; linarith) ὁ] at ὃ
      exact mul_ne_zero (Ń ὁ) (ć (by dsimp [σ] at ἶ; linarith)) ὃ)
    List.nodup_nil (by simp)
  simp only [ŝ, Ş, ż] at ἵ
  rw [show (2 : ℝ) / (1 / 4) = 8 by norm_num, ϶ (show 0 < X by linarith)] at ἵ
  have ὂ := ſ Complex.re (ϔ (by rw [ἰ]; dsimp [σ]; linarith) ἱ ἴ)
  rw [ἆ] at ὂ
  have ὆ : (1 / (ἲ - 1)).re = δ / (δ ^ 2 + 4 * γ ^ 2) := by
    rw [ἁ, Ἂ, Ŕ, ἆ, ἰ, Ἁ,
      Ἃ, ἳ, one_im, ż, show σ - 1 = δ by dsimp [σ]; ring]; ring
  unfold Æ ü at *; dsimp [ϲ]; linarith
def Ý : ℝ := 1 / (15 * È)
lemma þ : 0 < Ý := by unfold Ý; have := Ø; positivity
lemma ϥ : Ý ≤ 1 / 4 := by unfold Ý; rw [Ł (by linarith [Ø]) (by norm_num)]; linarith [Ø]
lemma ϣ {Q : ℕ} (ἵ : 2 ≤ Q) {T : ℝ} (ἶ : 2 ≤ T) :
    let L := Real.log ((Q : ℝ) * (T + 4)); let δ := 1 / (È * L)
    2 < L ∧ 0 < δ ∧ δ ≤ 1 / 16 ∧ Ý / L = δ / 15 ∧
    (Æ ((1 + δ : ℝ) : ℂ)).re ≤ 1 / δ + 1 ∧
    7 + 5 * ϲ Q T < (1 / δ) / 4 ∧ 0 ≤ ϲ Q T := by
  set L := Real.log ((Q : ℝ) * (T + 4)); set δ := 1 / (È * L)
  have ἱ := ϩ ἵ ἶ; have ἷ := Ø
  have ἳ : 0 < δ := by dsimp [δ]; positivity
  have ἲ := ϴ ἱ
  rw [show È * L = 1 / δ by dsimp [δ]; field_simp [(by linarith : L ≠ 0)]] at ἲ
  have ἰ : 7 + 5 * ϲ Q T < (1 / δ) / 4 := by linarith
  have ἴ : 0 ≤ ϲ Q T := by linarith [Ŀ (by linarith [î] : (1 : ℝ) ≤ Ó), Ŀ (by linarith : (1 : ℝ) ≤ È)]
  exact ⟨ἱ, ἳ, by rw [Ł (by positivity) (by norm_num)]; nlinarith,
    by unfold Ý; field_simp [(by linarith : L ≠ 0)],
    by have := ϊ (show 1 < 1 + δ by linarith); rwa [show 1 + δ - 1 = δ by ring] at this,
    ἰ, ἴ⟩
lemma ϕ {δ β γ : ℝ} (ἳ : 0 < δ) (ἲ : δ ≤ 1 / 16) (ἴ : 1 - β ≤ δ / 15) (ἵ : β < 1) (s : ℂ) (ἰ : s.re = β) (ἱ : s.im = γ) :
    s ∈ closedBall (((1 + δ : ℝ) : ℂ) + I * (γ : ℂ)) (1 / 4) ∧
    (1 / ((((1 + δ : ℝ) : ℂ) + I * (γ : ℂ)) - s)).re = 1 / (1 + δ - β) ∧
    15 / (16 * δ) ≤ 1 / (1 + δ - β) := by
  refine ⟨?_, ?_, by rw [Ł (by positivity) (by linarith)]; linarith⟩
  · rw [Ň, ś,
      show s - (((1 + δ : ℝ) : ℂ) + I * (γ : ℂ)) = (((β - (1 + δ) : ℝ) : ℂ)) from ť (by simp [ἰ]) (by simp [ἱ]),
      Ů, ĸ, abs_of_neg (by linarith)]; linarith
  · rw [show (((1 + δ : ℝ) : ℂ) + I * (γ : ℂ)) - s = (((1 + δ - β : ℝ) : ℂ)) from ť (by simp [ἰ]) (by simp [ἱ]),
      ← ũ, ← Ũ, ů]
lemma ϑ {d Q : ℕ} [ἅ d] (Ἱ : 2 ≤ Q) (Ἲ : d ≤ Q)
    (χ : ğ d) (Ἷ : χ ≠ 1) (Ἳ : χ ^ 2 ≠ 1) {T : ℝ} (Ἴ : 2 ≤ T)
    {s : ℂ} (Ô : 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re) (ὃ : |s.im| ≤ T + 1) :
    χ.LFunction s ≠ 0 := λ Ἶ ↦ by
  have ἱ : s.re < 1 := by by_contra h; exact ĉ χ (.inl Ἷ) (ų h) Ἶ
  obtain ⟨_, ἷ, ἴ, ὄ, ὀ, Ἵ, _⟩ := ϣ Ἱ Ἴ
  set L := Real.log ((Q : ℝ) * (T + 4)); set δ := 1 / (È * L)
  obtain ⟨ἵ, Ἰ, ὁ⟩ := ϕ ἷ ἴ (by linarith) ἱ s rfl rfl
  have ἰ := Ἲ.trans (Nat.le_mul_self Q)
  have ἲ := Ç Ἱ ἰ χ Ἷ Ἴ (by linarith [abs_nonneg s.im] : |s.im| ≤ 2 * (T + 1)) (S := [s]) (List.nodup_singleton s)
    (λ ρ ὂ ↦ by rcases ĝ ὂ with rfl; exact ⟨ἵ, Ἶ⟩)
  have ἶ := Ç Ἱ ἰ (χ ^ 2) Ἳ Ἴ (by rw [abs_mul, Ŭ two_pos]; linarith : |2 * s.im| ≤ 2 * (T + 1)) (S := []) List.nodup_nil (by simp)
  simp only [List.map, ő, Ş, List.length, Nat.cast_zero, Ŝ, Ż, ż, zero_add] at ἲ ἶ
  rw [Ἰ] at ἲ
  have ἳ := ç χ (show 1 < 1 + δ by linarith) s.im
  rw [show ((1 + δ : ℝ) : ℂ) + 2 * I * (s.im : ℂ) = ë Q T (2 * s.im) by dsimp [ë, δ, L]; push_cast; ring] at ἳ
  have : 15 / (4 * δ) < 13 / (4 * δ) := by linarith [show 4 * (15 / (16 * δ)) = 15 / (4 * δ) by ring, show 3 * (1 / δ) + (1 / δ) / 4 = 13 / (4 * δ) by ring]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at this; linarith
lemma á {d Q : ℕ} [ἅ d] (Ἵ : 2 ≤ Q) (Ὂ : d ≤ Q)
    (χ : ğ d) (Ἶ : χ ≠ 1) (ἲ : χ ^ 2 = 1) {T : ℝ} (Ἷ : 2 ≤ T)
    {s : ℂ} (Ô : 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re) (Ὃ : |s.im| ≤ T + 1) (Ἲ : s.im ≠ 0) :
    χ.LFunction s ≠ 0 := λ Ἳ ↦ by
  have ἳ : s.re < 1 := by by_contra h; exact ĉ χ (.inl Ἶ) (ų h) Ἳ
  obtain ⟨_, Ὀ, Ἰ, ὕ, ὒ, ὎, ὓ⟩ := ϣ Ἵ Ἷ
  set L := Real.log ((Q : ℝ) * (T + 4)); set δ := 1 / (È * L); set σ := 1 + δ
  have ἰ := Ὂ.trans (Nat.le_mul_self Q)
  by_cases ὏ : δ / 2 < |s.im|
  · obtain ⟨Ἱ, Ὁ, ὔ⟩ := ϕ Ὀ Ἰ (by linarith) ἳ s rfl rfl
    have ἴ := Ç Ἵ ἰ χ Ἶ Ἷ (by linarith [abs_nonneg s.im] : |s.im| ≤ 2 * (T + 1)) (S := [s]) (List.nodup_singleton s)
      (λ ρ Ἴ ↦ by rcases ĝ Ἴ with rfl; exact ⟨Ἱ, Ἳ⟩)
    simp only [List.map, ő, Ş, List.length, Ż, zero_add] at ἴ
    rw [Ὁ] at ἴ
    have ὐ := Ϝ Ἵ Ἷ Ὃ
    have ὀ : δ / (δ ^ 2 + 4 * s.im ^ 2) ≤ 1 / (2 * δ) := by
      have ὁ : (δ / 2) ^ 2 < |s.im| ^ 2 := by nlinarith
      rw [sq_abs] at ὁ; rw [Ł (by positivity) (by positivity)]; linarith
    have ἵ := ñ χ ἲ (show 1 < σ by dsimp [σ]; linarith) s.im
    rw [show (σ : ℂ) + 2 * I * (s.im : ℂ) = ë Q T (2 * s.im) by dsimp [ë, σ, δ, L]; push_cast; ring] at ἵ
    linarith [show 4 * (15 / (16 * δ)) = 15 / (4 * δ) by ring, show 3 * (1 / δ) + 1 / (2 * δ) + (1 / δ) / 4 = 15 / (4 * δ) by ring]
  · push Not at ὏
    have ὂ : χ.LFunction (ŋ s) = 0 := by rw [Ϛ χ Ἶ ἲ s, Ἳ, map_zero]
    have ὃ : s ≠ ŋ s := λ h ↦ Ἲ (by have := ſ Complex.im h; simp only [conj_im] at this; linarith)
    have ἶ : ‖s - (σ : ℂ)‖ ≤ 1 / 4 := (norm_le_abs_re_add_abs_im _).trans (by
      simp only [ἆ, ů, Ἃ, Ű, ż]
      rw [abs_of_neg (by dsimp [σ]; linarith)]; dsimp [σ]; linarith)
    have ὄ : s ∈ closedBall (ë Q T 0) (1 / 4) := by simpa [ë, σ, δ, L, Ň, ś] using ἶ
    have ὅ : ŋ s ∈ closedBall (ë Q T 0) (1 / 4) := by
      rw [Ň, ś, show ŋ s - ë Q T 0 = ŋ (s - (σ : ℂ)) by simp [ë, σ, δ, L], norm_conj]; exact ἶ
    have ἱ := Ç Ἵ ἰ χ Ἶ Ἷ (t := 0) (by simp; linarith) (S := [s, ŋ s])
      (by simp [ὃ]) (λ ρ Ἴ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at Ἴ
        rcases Ἴ with rfl | rfl
        · exact ⟨ὄ, Ἳ⟩
        · exact ⟨ὅ, ὂ⟩)
    simp only [ë, ţ, Ź, Ż, Ő, ŝ, ő, Ş,
      List.length_cons, List.length_nil, Nat.cast_add, Ŝ, zero_add] at ἱ
    have Ὄ := ϛ χ ἲ (show 1 < σ by dsimp [σ]; linarith)
    have ὆ : (1 / ((σ : ℂ) - s)).re = (σ - s.re) / ((σ - s.re) ^ 2 + s.im ^ 2) := by rw [ἁ, Ἂ, Ŕ]; simp; ring
    have ὇ : (1 / ((σ : ℂ) - ŋ s)).re = (σ - s.re) / ((σ - s.re) ^ 2 + s.im ^ 2) := by rw [ἁ, Ἂ, Ŕ]; simp; ring
    rw [show (((1 + 1 / (È * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ)) = (σ : ℂ) from rfl, ὆, ὇] at ἱ
    have Ὅ : s.im ^ 2 ≤ (1 / 4 : ℝ) * δ ^ 2 := by
      have ὁ : |s.im| ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith [abs_nonneg s.im]
      rw [sq_abs] at ὁ; linarith
    have ἷ : (σ - s.re) ^ 2 + s.im ^ 2 ≤ (1249 / 900 : ℝ) * δ ^ 2 := by
      have : (σ - s.re) ^ 2 ≤ ((16 / 15 : ℝ) * δ) ^ 2 := by dsimp [σ]; nlinarith
      linarith [show ((16 / 15 : ℝ) * δ) ^ 2 + (1 / 4 : ℝ) * δ ^ 2 = (1249 / 900 : ℝ) * δ ^ 2 by ring]
    have ὑ : 5 / (4 * δ) ≤ 2 * (σ - s.re) / ((σ - s.re) ^ 2 + s.im ^ 2) := by
      rw [Ł (by positivity) (by dsimp [σ]; positivity)]; dsimp [σ]; nlinarith
    linarith [show (σ - s.re) / ((σ - s.re) ^ 2 + s.im ^ 2) + (σ - s.re) / ((σ - s.re) ^ 2 + s.im ^ 2) = 2 * (σ - s.re) / ((σ - s.re) ^ 2 + s.im ^ 2) by ring,
      show 1 / δ + (1 / δ) / 4 = 5 / (4 * δ) by ring]
lemma ÿ {ἰ ἱ Q : ℕ} [ἅ ἰ] [ἅ ἱ]
    (὇ : 2 ≤ Q) (ἶ : ἰ ≤ Q) (ἷ : ἱ ≤ Q) (὏ : ἰ ≠ ἱ)
    (ἲ : ğ ἰ) (ὐ : ἲ.IsPrimitive) (ὀ : ἲ ≠ 1) (Ἰ : ἲ ^ 2 = 1)
    (ἳ : ğ ἱ) (ὑ : ἳ.IsPrimitive) (ὁ : ἳ ≠ 1) (ὂ : ἳ ^ 2 = 1)
    {T : ℝ} (Ὀ : 2 ≤ T) {ὃ ὄ : ℝ}
    (ὗ : 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ ὃ) (ὅ : ἲ.LFunction (ὃ : ℂ) = 0)
    (὘ : 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ ὄ) (὆ : ἳ.LFunction (ὄ : ℂ) = 0) : False := by
  have : ἅ (Nat.lcm ἰ ἱ) := ⟨Nat.lcm_ne_zero (NeZero.ne ἰ) (NeZero.ne ἱ)⟩
  have Ἴ : ὃ < 1 := by by_contra h; exact ĉ ἲ (.inl ὀ) (by simpa using ų h) ὅ
  have Ἵ : ὄ < 1 := by by_contra h; exact ĉ ἳ (.inl ὁ) (by simpa using ų h) ὆
  obtain ⟨_, Ἷ, ἵ, Ὑ, ὓ, ὒ, ὔ⟩ := ϣ ὇ Ὀ
  set L := Real.log ((Q : ℝ) * (T + 4)); set δ := 1 / (È * L)
  obtain ⟨Ὂ, Ὃ, ὕ⟩ := ϕ (γ := 0) Ἷ ἵ (by linarith) Ἴ (ὃ : ℂ) (by simp) (by simp)
  obtain ⟨Ὄ, Ὅ, ὖ⟩ := ϕ (γ := 0) Ἷ ἵ (by linarith) Ἵ (ὄ : ℂ) (by simp) (by simp)
  have Ἱ : |(0 : ℝ)| ≤ 2 * (T + 1) := by simp; linarith
  have Ἲ := Ç ὇ (ἶ.trans (Nat.le_mul_self Q)) ἲ ὀ Ὀ Ἱ (S := [(ὃ : ℂ)]) (List.nodup_singleton _)
    (λ ρ ὎ ↦ by rcases ĝ ὎ with rfl; exact ⟨Ὂ, ὅ⟩)
  have Ἳ := Ç ὇ (ἷ.trans (Nat.le_mul_self Q)) ἳ ὁ Ὀ Ἱ (S := [(ὄ : ℂ)]) (List.nodup_singleton _)
    (λ ρ ὎ ↦ by rcases ĝ ὎ with rfl; exact ⟨Ὄ, ὆⟩)
  have Ἶ : Nat.lcm ἰ ἱ ≤ Q * Q := (Nat.le_of_dvd (Nat.mul_pos (ū ἰ) (ū ἱ)) (Nat.lcm_dvd_mul ἰ ἱ)).trans (Nat.mul_le_mul ἶ ἷ)
  have ἴ := Ç ὇ Ἶ (DirichletCharacter.mul ἲ ἳ) (Ϗ ἲ ἳ ὐ ὑ Ἰ ὏) Ὀ Ἱ (S := []) List.nodup_nil (by simp)
  simp only [List.map, ő, Ş, List.length, Nat.cast_zero, Ŝ, Ż, ż, zero_add] at Ἲ Ἳ ἴ
  rw [Ὃ] at Ἲ; rw [Ὅ] at Ἳ
  simp only [ë, ţ, Ź, Ż] at Ἲ Ἳ ἴ
  have Ὁ := ϭ ἲ ἳ Ἰ ὂ (show 1 < 1 + δ by linarith)
  have : 15 / (8 * δ) < 5 / (4 * δ) := by
    linarith [show 15 / (16 * δ) + 15 / (16 * δ) = 15 / (8 * δ) by ring, show 1 / δ + (1 / δ) / 4 = 5 / (4 * δ) by ring]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at this; linarith
lemma Ϫ {Q : ℕ} (Ἱ : 2 ≤ Q) {T : ℝ} (Ἲ : 2 ≤ T) :
    ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧ B ≤ Q ∧
      ∀ d : ℕ, [ἅ d] → 1 ≤ d → d ≤ Q → Nat.Coprime d B →
        ∀ χ : ğ d, χ.IsPrimitive → χ ≠ 1 →
          ∀ s : ℂ, 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re → |s.im| ≤ T + 1 →
            χ.LFunction s ≠ 0 := by
  by_cases ἴ : ∃ d : ℕ, ∃ (_ : ἅ d), 1 ≤ d ∧ d ≤ Q ∧
      ∃ χ : ğ d, χ.IsPrimitive ∧ χ ≠ 1 ∧ χ ^ 2 = 1 ∧
        ∃ β : ℝ, 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ β ∧ χ.LFunction (β : ℂ) = 0
  · obtain ⟨ἳ, _, _, ἲ, ὁ, Ἴ, ἷ, Ἰ, ὂ, Ἵ, Ἶ⟩ := ἴ
    have ἵ : 1 < ἳ := by
      by_contra h
      have ὀ : ἳ = 1 := by have := ū ἳ; omega
      subst ὀ; exact ἷ (Subsingleton.elim _ _)
    refine ⟨ἳ.minFac, Or.inr (Nat.minFac_prime (by omega)), (Nat.minFac_le (by omega)).trans ἲ, λ d _ _ hdQ hcop χ hp hχ s Ô him ↦ ?_⟩
    by_cases ἰ : χ ^ 2 = 1
    · by_cases ἱ : s.im = 0
      · intro ἶ
        have Ἳ : ἳ ≠ d := λ Ἷ ↦ by
          subst Ἷ; exact absurd ((Nat.Coprime.gcd_eq_one hcop) ▸ Nat.dvd_gcd (Nat.minFac_dvd ἳ) dvd_rfl) (Nat.Prime.not_dvd_one (Nat.minFac_prime (by omega)))
        exact ÿ Ἱ ἲ hdQ Ἳ ὁ Ἴ ἷ Ἰ χ hp hχ ἰ Ἲ Ἵ Ἶ Ô (by rw [show (s.re : ℂ) = s from ť (by simp) (by simp [ἱ])]; exact ἶ)
      · exact á Ἱ hdQ χ hχ ἰ Ἲ Ô him ἱ
    · exact ϑ Ἱ hdQ χ hχ ἰ Ἲ Ô him
  · refine ⟨1, Or.inl rfl, by omega, λ d _ hd1 hdQ _ χ hp hχ s Ô him ↦ ?_⟩
    by_cases ἰ : χ ^ 2 = 1
    · by_cases ἱ : s.im = 0
      · intro ἶ; exact ἴ ⟨d, inferInstance, hd1, hdQ, χ, hp, hχ, ἰ, s.re, Ô, by rw [show (s.re : ℂ) = s from ť (by simp) (by simp [ἱ])]; exact ἶ⟩
      · exact á Ἱ hdQ χ hχ ἰ Ἲ Ô him ἱ
    · exact ϑ Ἱ hdQ χ hχ ἰ Ἲ Ô him
def Ä : ℝ := Ý / 16
lemma Ù : 0 < Ä := by unfold Ä; have := þ; positivity
def ï : ℝ := max (1 / Ä + 1) ((64 / Ý) * (Real.log (4 * Í * (8 / Ý)) + 4))
lemma Ϯ : 0 < ï := lt_of_lt_of_le (by have := Ù; positivity) (Ŧ _ _)
lemma Ϟ {d Q : ℕ} [ἅ d] (Ὃ : 2 ≤ Q) (ὅ : d ≤ Q)
    (χ : ğ d) (Ὄ : χ ≠ 1) {T : ℝ} (ὖ : 2 ≤ T)
    (Ἷ : ∀ z : ℂ, 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ z.re → |z.im| ≤ T + 1 → χ.LFunction z ≠ 0)
    {s : ℂ} (ὀ : 1 - Ä / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re) (ὗ : |s.im| ≤ T) :
    χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ ï * (Real.log ((Q : ℝ) * (T + 4))) ^ 2 := by
  set X : ℝ := (Q : ℝ) * (T + 4); set L := Real.log X
  have Ὅ : (2 : ℝ) ≤ Q := by exact_mod_cast Ὃ
  have ὆ : (12 : ℝ) ≤ X := by dsimp [X]; nlinarith
  have ὎ := ϩ Ὃ ὖ
  refine ⟨Ἷ s (by linarith [Ē (show Ä ≤ Ý by unfold Ä; linarith [þ]) (by linarith : 0 ≤ L)]) (by linarith), ?_⟩
  by_cases ὏ : 1 + Ä / L ≤ s.re
  · have ἶ := ß χ (by linarith [ἂ Ù (by linarith : 0 < L)] : 1 < s.re) s.im
    rw [show (s.re : ℂ) + I * (s.im : ℂ) = s from ť (by simp) (by simp)] at ἶ
    unfold Â at ἶ; rw [neg_div, norm_neg] at ἶ
    have ὘ : 1 / (s.re - 1) ≤ (1 / Ä) * L := by
      have ὐ := đ (show Ä / L ≤ s.re - 1 by linarith) (by linarith : 0 ≤ L)
      rw [div_mul_cancel₀ _ (by linarith : L ≠ 0)] at ὐ
      rw [show (1 / Ä) * L = L / Ä by ring, Ł (by linarith [ἂ Ù (by linarith : 0 < L)]) Ù]; linarith
    have := ē (show L ≤ L ^ 2 by nlinarith) (show 0 ≤ 1 / Ä by have := Ù; positivity)
    exact (by nlinarith : ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ (1 / Ä + 1) * L ^ 2).trans (đ (Ŧ _ _) (Ų L))
  · push Not at ὏
    set η : ℝ := Ý / (8 * L); set ἰ : ℂ := ((1 + η : ℝ) : ℂ) + I * (s.im : ℂ)
    have ὁ : 0 < η := by dsimp [η]; have := þ; positivity
    have ὇ : η ≤ 1 / 32 := by dsimp [η]; rw [Ł (by positivity) (by norm_num)]; linarith [ϥ]
    have ἲ : ∀ z ∈ ball ἰ (5 * η), χ.LFunction z ≠ 0 := λ z ἵ ↦ by
      rw [Ŷ, ś] at ἵ
      have Ô := ŵ ((Ņ (z - ἰ)).trans ἵ.le)
      have ἳ := ŵ ((abs_im_le_norm (z - ἰ)).trans ἵ.le)
      simp only [ἆ, Ἃ, ἰ, ἇ, ů, Ἀ, I_re, ź, I_im, Ű, Ź, sub_self, Ż, add_im, mul_im, ἃ, zero_add] at Ô ἳ
      have ὑ : 4 * η ≤ Ý / L := by dsimp [η]; rw [show 4 * (Ý / (8 * L)) = Ý / (2 * L) by ring, Ł (by positivity) (by linarith)]; nlinarith [þ]
      have Ὀ : |z.im| ≤ |s.im| + |z.im - s.im| := by simpa [add_sub_cancel] using abs_add_le s.im (z.im - s.im)
      exact Ἷ z (by linarith) (by linarith [ŭ ἳ])
    obtain ⟨Log, ὃ, Ἶ, ὄ⟩ := í (by positivity : 0 < 5 * η) (Ĕ Ὄ).differentiableOn ἲ
    have ἴ : closedBall ἰ (4 * η) ⊆ ball ἰ (5 * η) := closedBall_subset_ball (by linarith)
    set ἱ : ℝ := (Real.log (4 * Í * (8 / Ý)) + 4) * L
    have Ἰ : ∀ z ∈ closedBall ἰ (4 * η), (Log z).re ≤ ἱ := λ z ἵ ↦ by
      have Ἱ := ἴ ἵ
      have Ἲ := é χ Ὄ (by linarith : 1 < 1 + η) (by linarith : 1 + η ≤ 5 / 4) (Č (by linarith) ἵ)
      have Ἳ : ‖1 / χ.LFunction ἰ‖ ≤ 2 / η := by
        have h := ϐ χ (by linarith : 1 < 1 + η) s.im; rw [show (1 + η) - 1 = η by ring] at h
        exact h.trans (Ē (by linarith) ὁ.le)
      have Ἴ : ‖χ.LFunction z / χ.LFunction ἰ‖ ≤ (4 * Í * (8 / Ý)) * X ^ 4 := by
        rw [show χ.LFunction z / χ.LFunction ἰ = χ.LFunction z * (1 / χ.LFunction ἰ) by ring, ŷ]
        have ὒ : 4 + |s.im| ≤ T + 4 := by linarith
        have ὓ : (d : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := Ĺ (ł d) (by exact_mod_cast ὅ) 2
        have Ὁ : (Q : ℝ) ^ 2 * (T + 4) ≤ X ^ 3 := by
          dsimp [X]; linarith [ē (show (1 : ℝ) ≤ (Q : ℝ) * (T + 4) ^ 2 by nlinarith) (by positivity : 0 ≤ (Q : ℝ) ^ 2 * (T + 4)),
            show (Q : ℝ) ^ 2 * (T + 4) * ((Q : ℝ) * (T + 4) ^ 2) = ((Q : ℝ) * (T + 4)) ^ 3 by ring]
        have ὔ : L ≤ X := (Đ (by linarith)).trans (by linarith)
        have ἷ := å; have ὕ := þ
        calc ‖χ.LFunction z‖ * ‖1 / χ.LFunction ἰ‖ ≤ (Í * (4 + |s.im|) * (d : ℝ) ^ 2) * (2 / η) := Ū Ἲ Ἳ (Ť _) (by positivity)
          _ ≤ (Í * (T + 4) * (Q : ℝ) ^ 2) * (2 * (8 / Ý) * L) := by rw [show 2 / η = 2 * (8 / Ý) * L by dsimp [η]; field_simp [(by linarith : L ≠ 0), þ.ne']]; gcongr
          _ = (2 * Í * (8 / Ý)) * ((Q : ℝ) ^ 2 * (T + 4)) * L := by ring
          _ ≤ (4 * Í * (8 / Ý)) * X ^ 3 * X := by gcongr; nlinarith [show 0 < 8 / Ý by positivity]
          _ = (4 * Í * (8 / Ý)) * X ^ 4 := by ring
      have Ἵ := ŀ (by rw [Ÿ]; exact ἂ (ĺ (ἲ z Ἱ)) (ĺ (ἲ ἰ (mem_ball_self (by positivity))))) Ἴ
      rw [← ὄ z Ἱ, norm_exp, Ŗ, ŕ (by have := å; have := þ; positivity) (by positivity), ŗ] at Ἵ
      push_cast at Ἵ
      have Ὂ : 0 ≤ Real.log (4 * Í * (8 / Ý)) := Ŀ (by have := å; have : 1 ≤ 8 / Ý := (one_le_div þ).mpr (by linarith [ϥ]); nlinarith)
      dsimp [ἱ, L]; nlinarith
    have ὂ : ‖s - ἰ‖ ≤ 2 * η := by
      rw [show s - ἰ = (((s.re - (1 + η) : ℝ) : ℂ)) from ť (by simp [ἰ]) (by simp [ἰ]), Ů, ĸ, abs_le]
      have : Ä / L = η / 2 := by unfold Ä; dsimp [η]; ring
      constructor <;> linarith
    have ἷ := ϝ (by positivity : 0 < 4 * η) (by linarith : 2 * η < 4 * η) (λ z ἵ ↦ (Ἶ z (ἴ ἵ)).differentiableAt.differentiableWithinAt) Ἰ ὂ
    rw [(Ἶ s (by rw [Ŷ, ś]; linarith)).deriv, ὃ, ἀ, ż,
      show 8 * (4 * η) / (4 * η - 2 * η) ^ 2 * ἱ = ((64 / Ý) * (Real.log (4 * Í * (8 / Ý)) + 4)) * L ^ 2 by dsimp [ἱ, η]; field_simp [(by linarith : L ≠ 0), þ.ne']; ring] at ἷ
    exact ἷ.trans (đ (Š _ _) (Ų L))
abbrev É (c t : ℝ) : ℂ := (c : ℂ) + I * t
abbrev Ϸ (s : ℂ) : ℂ := (s * (s + 1))⁻¹
abbrev ϫ {q : ℕ} (χ : ğ q) (Y : ℝ) : ℂ :=
  ∑ k ∈ ŧ 1 ⌊Y⌋₊, (Ĉ k : ℂ) * χ k * ((Y : ℂ) - k)
lemma ύ (c t : ℝ) : (É c t).re = c := by simp [É]
lemma ϻ (c t : ℝ) : (É c t).im = t := by simp [É]
lemma ἠ {c : ℝ} (ἰ : 0 < c) (t : ℝ) : É c t ≠ 0 := λ e ↦ by have := ſ Complex.re e; rw [ύ] at this; simp at this; linarith
lemma ϸ {c : ℝ} (ἰ : 0 < c) (t : ℝ) : É c t + 1 ≠ 0 := λ e ↦ by have := ſ Complex.re e; simp [É] at this; linarith
lemma ἣ {c : ℝ} (ἳ : 0 < c) (t : ℝ) : ‖Ϸ (É c t)‖ ≤ (c ^ 2 + t ^ 2)⁻¹ := by
  rw [Ϸ, norm_inv, ŷ]
  have ἲ : c ^ 2 + t ^ 2 = ‖É c t‖ ^ 2 := by rw [Complex.sq_norm, Ŕ, ύ, ϻ, sq, sq]
  have ἱ : ‖É c t‖ ≤ ‖É c t + 1‖ := by
    rw [← sq_le_sq₀ (Ť _) (Ť _), Complex.sq_norm, Complex.sq_norm, Ŕ, Ŕ]; simp [É]; nlinarith
  have ἰ := ĺ (ἠ ἳ t)
  rw [inv_le_inv₀ (mul_pos ἰ (ἰ.trans_le ἱ)) (by positivity), ἲ, sq]; exact ē ἱ ἰ.le
lemma Ϲ {c : ℝ} (ἰ : 0 < c) : Integrable (λ t : ℝ ↦ (c ^ 2 + t ^ 2)⁻¹) :=
  ((integrable_inv_one_add_sq.comp_div ἰ.ne').const_mul (c ^ 2)⁻¹).congr (Ģ λ _ ↦ by field_simp [ἰ.ne'])
lemma ἥ {c y : ℝ} (ἴ : 0 < c) (ἳ : 0 < y) :
    (1 / (2 * π : ℂ)) * ∫ t : ℝ, (y : ℂ) ^ É c t * Ϸ (É c t) = if 1 ≤ y then 1 - (y : ℂ)⁻¹ else 0 := by
  let h : ℝ → ℂ := λ u ↦ if 0 ≤ u then cexp (-(c : ℂ) * u) - cexp (-((c : ℂ) + 1) * u) else 0
  have Ἳ : Continuous h := Continuous.if_le (by fun_prop) ļ ļ continuous_id λ _ e ↦ by simp [← e]
  have Ἴ : Integrable h := by
    rw [show h = (Ici (0 : ℝ)).indicator (λ u : ℝ ↦ cexp (-(c : ℂ) * u) - cexp (-((c : ℂ) + 1) * u)) by ext; simp [h, indicator, mem_Ici],
      integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact (Ć (a := -(c : ℂ)) (by simpa) 0).sub (Ć (a := -((c : ℂ) + 1)) (by simp; linarith) 0)
  have ἵ : ∀ ξ : ℝ, 𝓕 h ξ = Ϸ (É c (2 * π * ξ)) := λ ξ ↦ by
    rw [Real.fourier_eq']
    have Ἵ : (λ v : ℝ ↦ cexp (↑(-2 * π * inner ℝ v ξ) * I) • h v) =
        (Ici (0 : ℝ)).indicator (λ v : ℝ ↦ cexp (-É c (2 * π * ξ) * v) - cexp (-(É c (2 * π * ξ) + 1) * v)) := by
      ext v; by_cases ἶ : 0 ≤ v
      · simp only [h, É, ἶ, ↓reduceIte, indicator_of_mem (mem_Ici.mpr ἶ), smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_sub, ← ľ]
        congr 1 <;> (congr 1; push_cast; ring)
      · simp [h, ἶ]
    have Ἱ : (-É c (2 * π * ξ)).re < 0 := by simp [É]; linarith
    have Ἲ : (-(É c (2 * π * ξ) + 1)).re < 0 := by simp [É]; linarith
    rw [Ἵ, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_sub (Ć Ἱ 0) (Ć Ἲ 0),
      integral_exp_mul_complex_Ioi Ἱ 0, integral_exp_mul_complex_Ioi Ἲ 0]
    simp only [ţ, Ź, Ķ, div_neg, neg_div, neg_neg]
    rw [div_sub_div _ _ (ἠ ἴ _) (ϸ ἴ _), ἃ, ἄ, show É c (2 * π * ξ) + 1 - É c (2 * π * ξ) = 1 by ring, ἁ]
  have ἷ : Integrable (𝓕 h) :=
    ((Ϲ ἴ).comp_mul_left' (by positivity : (2 * π) ≠ 0)).mono'
      (show Continuous (𝓕 h) by rw [show 𝓕 h = _ from funext ἵ]; exact Continuous.inv₀ (by fun_prop) λ ξ ↦ mul_ne_zero (ἠ ἴ _) (ϸ ἴ _)).aestronglyMeasurable
      (Ģ λ ξ ↦ by rw [ἵ]; exact ἣ ἴ _)
  have ἰ := congr_fun (Ἳ.fourierInv_fourier_eq Ἴ ἷ) (Real.log y)
  rw [Real.fourierInv_eq'] at ἰ; simp_rw [ἵ, smul_eq_mul, RCLike.inner_apply, conj_trivial] at ἰ
  have ἲ := Measure.integral_comp_mul_left (g := λ t : ℝ ↦ cexp (↑(Real.log y * t) * I) * Ϸ (É c t)) (a := 2 * π)
  rw [Ŭ (by positivity : (0 : ℝ) < (2 * π)⁻¹)] at ἲ
  rw [show (λ ξ : ℝ ↦ cexp (↑(2 * π * (Real.log y * ξ)) * I) * Ϸ (É c (2 * π * ξ))) =
      λ ξ : ℝ ↦ cexp (↑(Real.log y * (2 * π * ξ)) * I) * Ϸ (É c (2 * π * ξ)) by ext ξ; rw [show 2 * π * (Real.log y * ξ) = Real.log y * (2 * π * ξ) by ring], ἲ] at ἰ
  have Ἰ : (y : ℂ) ^ (c : ℂ) * ((2 * π)⁻¹ • ∫ t : ℝ, cexp (↑(Real.log y * t) * I) * Ϸ (É c t)) =
      (1 / (2 * π : ℂ)) * ∫ t : ℝ, (y : ℂ) ^ É c t * Ϸ (É c t) := by
    rw [real_smul, ← Ŵ, mul_comm ((y : ℂ) ^ (c : ℂ)), Ŵ, ← integral_const_mul]
    simp only [ἁ, ofReal_inv, ofReal_mul, Complex.ofReal_ofNat]
    refine congrArg (fun z : ℂ => (2 * (π : ℂ))⁻¹ * z) (integral_congr_ae (Ģ λ t ↦ ?_))
    dsimp only
    rw [← Ŵ]
    refine congrArg (fun z : ℂ => z * Ϸ (É c t)) ?_
    rw [Ħ (ĭ ἳ.ne'), Ħ (ĭ ἳ.ne'), ← ľ, ← ofReal_log ἳ.le]
    apply congrArg Complex.exp
    dsimp [É]
    ring
  rw [← Ἰ, ἰ]; dsimp only [h]
  by_cases ἱ : 1 ≤ y
  · simp only [ἱ, Ŀ ἱ, ↓reduceIte, mul_sub]
    rw [Ħ (ĭ ἳ.ne'), ← ofReal_log ἳ.le, ← ľ, ← ľ,
      show (Real.log y : ℂ) * c + -(c : ℂ) * Real.log y = 0 by ring,
      show (Real.log y : ℂ) * c + -((c : ℂ) + 1) * Real.log y = -(Real.log y : ℂ) by ring,
      Ķ, Complex.exp_neg, ← ofReal_exp, Real.exp_log ἳ]
  · simp [ἱ, not_le.mpr (Real.log_neg ἳ (not_le.mp ἱ))]
lemma ἡ {q : ℕ} [ἅ q] (χ : ğ q) {X c : ℝ} (ὂ : 1 ≤ X) (ὁ : 1 < c) :
    ϫ χ X = (1 / (2 * π : ℂ)) * ∫ t : ℝ, Â χ (É c t) * (X : ℂ) ^ (É c t + 1) * Ϸ (É c t) := by
  have ἰ : 0 < X := ĥ ὂ; have ἱ : 0 < c := ĳ ὁ
  have ἵ : ž (λ n : ℕ ↦ Ĉ n / (n : ℝ) ^ c) :=
    (ā (s := (c : ℂ)) (by simpa)).norm.congr λ n ↦ by
      rcases Ž n 0 with rfl | h; · simp [LSeries.term]
      rw [Ė h, Ÿ, ĕ (Į h)]
      simp [abs_of_nonneg (ă (n := n))]
  let F : ℕ → ℝ → ℂ := λ n t ↦ LSeries.term (λ k ↦ (Ĉ k : ℂ) * χ k) (É c t) n * (X : ℂ) ^ (É c t + 1) * Ϸ (É c t)
  have Ἰ : ∀ n, AEStronglyMeasurable (F n) volume := λ n ↦ by
    rcases Ž n 0 with rfl | ἲ; · simp [F, LSeries.term]; exact aestronglyMeasurable_const
    refine Continuous.aestronglyMeasurable ?_; dsimp [F, Ϸ]; simp only [Ė ἲ]
    exact ((ļ.div (Continuous.const_cpow (by fun_prop) (Or.inl (ģ ἲ))) λ _ ↦ by rw [Ħ (ģ ἲ)]; exact Complex.exp_ne_zero _).mul
      (Continuous.const_cpow (by fun_prop) (Or.inl (ĭ ἰ.ne')))).mul
      (Continuous.inv₀ (by fun_prop) λ t ↦ mul_ne_zero (ἠ ἱ t) (ϸ ἱ t))
  have Ἱ : (∑' n : ℕ, ∫⁻ t, ‖F n t‖ₑ) ≠ ⊤ := by
    have Ἲ : ∀ n, ∫⁻ t, ‖F n t‖ₑ ≤ ENNReal.ofReal ((Ĉ n / (n : ℝ) ^ c) * X ^ (c + 1)) * ∫⁻ t, ENNReal.ofReal ((c ^ 2 + t ^ 2)⁻¹) := λ n ↦ by
      rw [← lintegral_const_mul _ (by fun_prop)]; refine lintegral_mono λ t ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity [ă (n := n)]), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_; dsimp [F]
      rw [ŷ, ŷ, č ἰ, ἇ, ύ, Ἁ]
      have Ἳ : ‖LSeries.term (λ k ↦ (Ĉ k : ℂ) * χ k) (É c t) n‖ ≤ Ĉ n / (n : ℝ) ^ c := by
        rcases Ž n 0 with rfl | ἲ; · simp [LSeries.term]
        rw [Ė ἲ, Ÿ, ŷ, ĕ (Į ἲ), ύ,
          Ů, ħ (ă (n := n))]
        gcongr; exact Ę (ă (n := n)) (χ.norm_le_one n)
      exact Ū (đ Ἳ (by positivity)) (ἣ ἱ t) (Ť _) (by positivity)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum Ἲ)
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top (by rw [← ENNReal.ofReal_tsum_of_nonneg (λ n ↦ by positivity [ă (n := n)]) (ἵ.mul_right _)]; exact ENNReal.ofReal_ne_top)
      ((hasFiniteIntegral_iff_ofReal (Ģ λ _ ↦ by positivity)).mp (Ϲ ἱ).hasFiniteIntegral).ne
  have ἶ := (MeasureTheory.integral_tsum Ἰ Ἱ).symm
  have Ἴ : ∀ t : ℝ, (∑' n : ℕ, F n t) = Â χ (É c t) * (X : ℂ) ^ (É c t + 1) * Ϸ (É c t) := λ t ↦ by
    have Ἵ : ∑' n : ℕ, LSeries.term (λ k ↦ (Ĉ k : ℂ) * χ k) (É c t) n = Â χ (É c t) := by
      rw [Ã χ (by rw [ύ]; exact ὁ)]; change LSeries _ _ = LSeries _ _; congr 1; funext k; exact mul_comm _ _
    simp_rw [F, Ŵ, tsum_mul_right, Ἵ]
  simp_rw [Ἴ] at ἶ; rw [← ἶ, ← tsum_mul_left]
  have Ἶ : ∀ n : ℕ, (1 / (2 * π : ℂ)) * ∫ t : ℝ, F n t =
      if n ∈ ŧ 1 ⌊X⌋₊ then (Ĉ n : ℂ) * χ n * ((X : ℂ) - n) else 0 := λ n ↦ by
    rcases Ž n 0 with rfl | ἲ; · simp [F, LSeries.term]
    have ἴ : (0 : ℝ) < n := Ļ (Į ἲ)
    have Ἷ : (λ t : ℝ ↦ F n t) = λ t : ℝ ↦ ((Ĉ n : ℂ) * χ n * (X : ℂ)) * (((X / n : ℝ) : ℂ) ^ É c t * Ϸ (É c t)) := by
      ext t; dsimp [F]; rw [Ė ἲ]
      have ὀ : (X : ℂ) ^ (É c t + 1) / (n : ℂ) ^ É c t = (X : ℂ) * ((X / n : ℝ) : ℂ) ^ É c t := by
        rw [add_comm, cpow_add _ _ (ĭ ἰ.ne'), cpow_one, mul_div_assoc]; congr 1
        rw [Ħ (ĭ ἰ.ne'), Ħ (ģ ἲ),
          Ħ (ĭ (ἂ ἰ ἴ).ne'), ← Complex.exp_sub,
          ← ofReal_log ἰ.le, ← ņ, ← ofReal_log ἴ.le,
          ← ofReal_log (ἂ ἰ ἴ).le, Real.log_div ἰ.ne' ἴ.ne']; congr 1; push_cast; ring
      rw [show (Ĉ n : ℂ) * χ n / (n : ℂ) ^ É c t * (X : ℂ) ^ (É c t + 1) * Ϸ (É c t) =
        (Ĉ n : ℂ) * χ n * ((X : ℂ) ^ (É c t + 1) / (n : ℂ) ^ É c t) * Ϸ (É c t) by ring, ὀ]; ring
    rw [Ἷ, integral_const_mul, ← Ŵ, mul_comm (1 / (2 * π : ℂ)), Ŵ, ἥ ἱ (ἂ ἰ ἴ)]
    have ἳ : 1 ≤ X / n ↔ n ∈ ŧ 1 ⌊X⌋₊ := by
      rw [one_le_div ἴ, ń, Nat.le_floor_iff ἰ.le]; exact ⟨λ h ↦ ⟨Nat.one_le_iff_ne_zero.mpr ἲ, h⟩, λ h ↦ h.2⟩
    by_cases ἷ : n ∈ ŧ 1 ⌊X⌋₊
    · simp only [ἷ, ἳ.mpr ἷ, ↓reduceIte, Ũ, inv_div]; push_cast; field_simp [ĭ ἰ.ne']
    · simp [ἷ, show ¬ 1 ≤ X / n from λ h ↦ ἷ (ἳ.mp h)]
  simp_rw [Ἶ]; rw [tsum_eq_sum (s := ŧ 1 ⌊X⌋₊) λ _ h ↦ ite_eq_right h]
  exact (ĵ rfl λ _ h ↦ ite_eq_left h).symm
lemma ἤ {q : ℕ} [ἅ q] (χ : ğ q) (Ὃ : χ ≠ 1)
    {Y a c T M : ℝ} (Ὁ : 1 ≤ Y) (ὖ : 1 / 2 ≤ a) (ἶ : a ≤ c) (ἷ : 1 < c) (὏ : c ≤ 2) (ὐ : 1 ≤ T) (ὑ : 0 ≤ M)
    (H : ∀ s : ℂ, a ≤ s.re → s.re ≤ c → |s.im| ≤ T → χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ M) :
    ‖ϫ χ Y‖ ≤ (4 / (c - 1)) * Y ^ (c + 1) / T + 4 * M * Y ^ (a + 1) * T + 4 * M * Y ^ (c + 1) / T ^ 2 := by
  have ἲ : 0 < Y := ĥ Ὁ; have ἰ : 0 < T := ĥ ὐ; have Ἱ : 0 < c := ĳ ἷ
  let g : ℂ → ℂ := λ s ↦ Â χ s * (Y : ℂ) ^ (s + 1) * Ϸ s
  rw [ἡ χ Ὁ ἷ, ŷ]
  refine (Ĝ (Ť _) (by
    rw [ἁ, norm_inv, ŷ, Complex.norm_ofNat, Ů, ĸ, Ŭ Real.pi_pos]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))).trans ?_
  have Ἲ : ∀ t : ℝ, ‖g (É c t)‖ ≤ (2 / (c - 1)) * Y ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := λ t ↦ by
    have Ὄ : ‖Â χ (É c t)‖ ≤ 2 / (c - 1) :=
      (ß χ ἷ t).trans (by rw [show 2 / (c - 1) = 1 / (c - 1) + 1 / (c - 1) by ring]; linarith [(one_le_div (by linarith : 0 < c - 1)).mpr (by linarith : c - 1 ≤ 1)])
    dsimp [g]; rw [ŷ, ŷ, č ἲ, ἇ, ύ, Ἁ]
    exact Ū (đ Ὄ (by positivity)) (ἣ Ἱ t) (Ť _) (by positivity)
  have Ἵ : ∀ s : ℂ, 0 < s.re → χ.LFunction s ≠ 0 → DifferentiableAt ℂ g s := λ s Ἳ ὆ ↦ by
    have Ἶ := Ĕ Ὃ
    exact (((Ἶ.deriv.differentiableAt.neg.div Ἶ.differentiableAt ὆).mul
      ((ī.add (differentiableAt_const 1)).const_cpow (Or.inl (ĭ ἲ.ne')))).mul
      ((ī.mul (ī.add (differentiableAt_const 1))).inv
        (mul_ne_zero (λ e ↦ by subst e; simp at Ἳ) (λ e ↦ by have := ſ Complex.re e; simp at this; linarith))))
  have ἳ : Integrable (λ t : ℝ ↦ g (É c t)) :=
    ((Ϲ Ἱ).const_mul _).mono'
      (continuous_iff_continuousAt.mpr λ t ↦ ContinuousAt.comp (f := É c)
        (Ἵ _ (by rw [ύ]; exact Ἱ) (ĉ χ (.inl Ὃ) (by rw [ύ]; exact ἷ.le))).continuousAt (by fun_prop)).aestronglyMeasurable
      (Ģ Ἲ)
  have Ἷ : ∀ f : ℝ → ℂ, Integrable f → (∀ t : ℝ, ‖f t‖ ≤ (2 / (c - 1)) * Y ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹) →
      ‖∫ t in Ioi T, f t‖ ≤ (2 / (c - 1)) * Y ^ (c + 1) / T := λ f ὇ Ὀ ↦ by
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on ὇.norm.integrableOn
      ((Ď (by norm_num : (-2 : ℝ) < -1) ἰ).const_mul _) Ĳ λ t ἵ =>
        (Ὀ t).trans (ē (by rw [Ŏ (ἰ.trans ἵ).le, Œ]; exact inv_anti₀ (sq_pos_of_pos (ἰ.trans ἵ)) (by nlinarith)) (by positivity))).trans_eq ?_)
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ἰ, show -(2 : ℝ) + 1 = -1 by ring, Real.rpow_neg_one]; ring
  have ὃ : (∫ t : ℝ, g (É c t)) = (∫ t in -T..T, g (É c t)) + (∫ t in Iic (-T), g (É c t)) + (∫ t in Ioi T, g (É c t)) := by
    have ὁ := integral_add_compl measurableSet_Ioc ἳ (s := Ioc (-T) T)
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [show (Ioc (-T) T)ᶜ = Iic (-T) ∪ Ioi T by ext t; simp only [mem_compl_iff, mem_Ioc, mem_union, mem_Iic, mem_Ioi]; by_cases ἵ : t ≤ -T <;> constructor <;> intro h <;> first | exact Or.inl ἵ | exact Or.inr (lt_of_not_ge λ Ἴ ↦ h ⟨lt_of_not_ge ἵ, Ἴ⟩) | (rcases h with h | h <;> intro Ἴ <;> linarith [Ἴ.1, Ἴ.2]),
      setIntegral_union (disjoint_left.mpr λ _ ὁ Ἴ ↦ by simp only [mem_Iic, mem_Ioi] at ὁ Ἴ; linarith) Ĳ ἳ.integrableOn ἳ.integrableOn] at ὁ
    rw [← ὁ]; ring
  have Ἰ := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g (⟨a, -T⟩ : ℂ) (⟨c, T⟩ : ℂ) λ s Ἳ ↦ by
    simp only [mem_reProdIm, uIcc_of_le ἶ, uIcc_of_le (show -T ≤ T by linarith)] at Ἳ
    exact (Ἵ s (by linarith [Ἳ.1.1]) (H s Ἳ.1.1 Ἳ.1.2 (ŭ Ἳ.2)).1).differentiableWithinAt
  simp only [smul_eq_mul, show ∀ t : ℝ, (c : ℂ) + (t : ℂ) * I = É c t by intro; dsimp [É]; ring,
    show ∀ t : ℝ, (a : ℂ) + (t : ℂ) * I = É a t by intro; dsimp [É]; ring] at Ἰ
  have ὄ : (∫ t in -T..T, g (É c t)) = (∫ t in -T..T, g (É a t)) +
      I * (∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I)) - I * (∫ x in a..c, g ((x : ℂ) + (T : ℝ) * I)) := by
    have Ὂ := ſ ((-I) * ·) Ἰ; simp only [Ź, mul_add, mul_sub, neg_mul, ← Ŵ, I_mul_I, neg_neg, ἃ] at Ὂ; linear_combination Ὂ
  have Ὅ : ‖∫ t in -T..T, g (É a t)‖ ≤ 4 * M * Y ^ (a + 1) * T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M * Y ^ (a + 1)) λ t ἵ ↦ ?_).trans_eq (by rw [sub_neg_eq_add, Ŭ (by linarith)]; ring)
    rw [uIoc_of_le (by linarith)] at ἵ
    have ὅ := (H (É a t) (by rw [ύ]) (by rw [ύ]; exact ἶ) (by rw [ϻ]; exact ŭ ⟨ἵ.1.le, ἵ.2⟩)).2
    dsimp [g, Â, Ϸ]; rw [ŷ, ŷ, norm_inv, ← ň, neg_div, norm_neg, č ἲ, ἇ, ύ, Ἁ]
    have ὒ : 1 / 2 ≤ ‖É a t‖ := by have := Ņ (É a t); rw [ύ] at this; linarith [le_abs_self a]
    have ὓ : 1 ≤ ‖É a t + 1‖ := by have := Ņ (É a t + 1); simp [É] at this; linarith [le_abs_self (a + 1)]
    exact (div_le_div₀ (by positivity) (đ ὅ (ķ ἲ.le _)) (by norm_num : (0 : ℝ) < 1 / 2) (by rw [ŷ]; nlinarith)).trans_eq (by ring)
  have ὀ : ∀ ἱ : ℝ, |ἱ| = T → ‖I * ∫ x in a..c, g ((x : ℂ) + (ἱ : ℂ) * I)‖ ≤ 2 * M * Y ^ (c + 1) / T ^ 2 := λ ἱ ἴ ↦ by
    rw [ŷ, norm_I, ἃ]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * Y ^ (c + 1) / T ^ 2) λ x ὂ ↦ ?_).trans ?_
    · rw [uIoc_of_le ἶ] at ὂ
      have ὅ := (H ((x : ℂ) + (ἱ : ℂ) * I) (by simp; exact ὂ.1.le) (by simp; exact ὂ.2) (by simp [ἴ])).2
      dsimp [g, Â, Ϸ]; rw [ŷ, ŷ, norm_inv, ← ň, neg_div, norm_neg, č ἲ, show ((x : ℂ) + (ἱ : ℂ) * I + 1).re = x + 1 by simp]
      exact div_le_div₀ (by positivity) (Ū ὅ (ą Ὁ (by linarith [ὂ.2])) (by positivity) ὑ)
        (by positivity) (by rw [ŷ, sq]; exact Ū (by simpa [ἴ] using abs_im_le_norm ((x : ℂ) + (ἱ : ℂ) * I)) (by simpa [ἴ] using abs_im_le_norm ((x : ℂ) + (ἱ : ℂ) * I + 1)) ἰ.le (Ť _))
    · rw [abs_of_nonneg (ŉ ἶ)]; exact (ē (show c - a ≤ 2 by linarith) (by positivity)).trans_eq (by ring)
  have ὔ : ‖∫ t in Iic (-T), g (É c t)‖ ≤ (2 / (c - 1)) * Y ^ (c + 1) / T := by
    rw [show ∫ t in Iic (-T), g (É c t) = ∫ t in Ioi T, g (É c (-t)) by simpa using integral_comp_neg_Iic (-T) λ t : ℝ ↦ g (É c (-t))]
    exact Ἷ _ ἳ.comp_neg λ t ↦ by simpa [neg_sq] using Ἲ (-t)
  have ὎ : ‖∫ t in -T..T, g (É c t)‖ ≤ 4 * M * Y ^ (a + 1) * T + 4 * M * Y ^ (c + 1) / T ^ 2 := by
    rw [ὄ]; refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    have ὕ : ‖I * ∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I)‖ ≤ 2 * M * Y ^ (c + 1) / T ^ 2 := by simpa using ὀ (-T) (by rw [abs_neg, Ŭ ἰ])
    linarith [ὀ T (Ŭ ἰ), show 4 * M * Y ^ (c + 1) / T ^ 2 = 2 * M * Y ^ (c + 1) / T ^ 2 + 2 * M * Y ^ (c + 1) / T ^ 2 by ring]
  change ‖∫ t : ℝ, g (É c t)‖ ≤ _; rw [ὃ]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  linarith [Ἷ _ ἳ Ἲ, show (4 / (c - 1)) * Y ^ (c + 1) / T = (2 / (c - 1)) * Y ^ (c + 1) / T + (2 / (c - 1)) * Y ^ (c + 1) / T by ring]
lemma Ϻ {q : ℕ} [ἅ q] (χ : ğ q) {y : ℕ} {h : ℝ} (ἷ : 1 ≤ y) (ἵ : 0 < h) :
    h * ‖∑ k ∈ ŧ 1 y, (Ĉ k : ℂ) * χ k‖ ≤
      ‖ϫ χ ((y : ℝ) + h)‖ + ‖ϫ χ (y : ℝ)‖ + h * ((h + 1) * Real.log ((y : ℝ) + h)) := by
  have ἰ : y ≤ ⌊(y : ℝ) + h⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by linarith)
  have ἶ : (1 : ℝ) ≤ y := by exact_mod_cast ἷ
  have ἱ : (h : ℂ) * (∑ k ∈ ŧ 1 y, (Ĉ k : ℂ) * χ k) =
      ϫ χ ((y : ℝ) + h) - ϫ χ (y : ℝ) -
      (∑ k ∈ Finset.Ioc y ⌊(y : ℝ) + h⌋₊, (Ĉ k : ℂ) * χ k * ((((y : ℝ) + h : ℝ) : ℂ) - k)) := by
    dsimp [ϫ]; rw [Nat.floor_natCast,
      show ŧ 1 ⌊(y : ℝ) + h⌋₊ = ŧ 1 y ∪ Finset.Ioc y ⌊(y : ℝ) + h⌋₊ by ext k; simp only [ń, Finset.mem_union, Finset.mem_Ioc]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr λ _ a b ↦ by simp only [ń, Finset.mem_Ioc] at a b; omega), add_sub_right_comm, add_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact ĵ rfl λ _ _ ↦ by push_cast; ring
  have ἲ : ‖∑ k ∈ Finset.Ioc y ⌊(y : ℝ) + h⌋₊, (Ĉ k : ℂ) * χ k * ((((y : ℝ) + h : ℝ) : ℂ) - k)‖ ≤
      h * ((h + 1) * Real.log ((y : ℝ) + h)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := λ _ ↦ h * Real.log ((y : ℝ) + h)) λ k ἴ ↦ ?_).trans ?_)
    · rw [Finset.mem_Ioc] at ἴ
      have ἳ : (k : ℝ) ≤ y + h := (Nat.cast_le.mpr ἴ.2).trans (ş (by positivity))
      rw [ŷ, ŷ, Ů, ħ (ă (n := k)),
        show ((((y : ℝ) + h : ℝ) : ℂ) - k) = (((y : ℝ) + h - k : ℝ) : ℂ) by push_cast; ring, Ů, ħ (by linarith)]
      exact (Ū ((Ę (ă (n := k)) (χ.norm_le_one k)).trans
        (Ą.trans (ŀ (Ļ (by omega)) ἳ)))
        (show (y : ℝ) + h - k ≤ h by linarith [show (y : ℝ) < k from Nat.cast_lt.mpr ἴ.1]) (by linarith) (Ŀ (by linarith))).trans_eq (mul_comm _ _)
    · rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      exact (đ (by rw [Nat.cast_sub ἰ]; linarith [ş (by positivity : (0 : ℝ) ≤ y + h)] : ((⌊(y : ℝ) + h⌋₊ - y : ℕ) : ℝ) ≤ h + 1)
        (mul_nonneg ἵ.le (Ŀ (by linarith)))).trans_eq (by ring)
  have ϵ := ſ norm ἱ; rw [ŷ, Ů, ħ ἵ.le] at ϵ
  rw [ϵ]; exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans (by linarith)
end M
end
end FgkmtInput1211
