import Conjectures.Goldbach.Ogp07CancellationFull.VPSingle
import Conjectures.Goldbach.Ogp07ResiduesDistinct.L2Fourier

/- Valid-region estimates and finite Fourier expansion adapted from
   Ogp07ResiduesDistinct.L2Fourier on official main (meredith2328, dbe8838cc).
   Each nonconstant frequency now uses a separated top slot.
   The short twist window is compared by inclusion. -/
namespace Conjectures.Goldbach.Ogp07.ResidueTransfer
open Conjectures.Goldbach.Ogp07.L2 Conjectures.Goldbach.Ogp07.Peluse.Varied
open Finset
open scoped BigOperators Classical
noncomputable section

theorem fixedOne (hg : Uniform) : (by
  classical
  exact
    let B := fun f : ℕ → ℂ => (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b
    let m := fun (X T : ℝ) (f : ℕ → ℂ) => sInf {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2*X^2) ^ (1/125 : ℝ) ∧
      ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T ∧
        r = ∑ p ∈ (Finset.Icc 2 ⌊X/2⌋₊).filter Nat.Prime, (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)}
    ∀ (k : ℕ) (P : Fin (k+1) → Polynomial ℤ), 1 ≤ k → P 0 = 0 → Function.Injective P → (∀ i, (P i).eval 0 = 0) →
    let D := Finset.univ.sup (fun i => (P i).natDegree)
    let F := ∀ i j, i ≠ j → (P i-P j).natDegree = D
    let G := ∃ b, ∀ i j, i ≠ b → j ≠ b → i ≠ j → (P i-P b).natDegree ≠ (P j-P b).natDegree
    let E : ℝ := 1
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let S := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 ⌊(N : ℝ)^(1/(D : ℝ))⌋₊)
    let v := fun (z : ℕ × ℕ) i => (z.1 : ℤ) + (P i).eval (z.2 : ℤ)
    let V := S.filter (fun z => ∀ i, 0 < v z i)
    let L := Real.log (Real.log N)
    let X := (16+2*∑ i, ∑ a ∈ Finset.range (D+1), ((P i).coeff a).natAbs : ℕ) * N
    ∀ (j : Fin (k+1)) (f : Fin (k+1) → ℕ → ℂ) (w : ℕ → ℂ),
    (∀ i, i ≠ j → (P j - P i).natDegree = D) → B (f j) → f j 1 = 1 → (∀ i n, 0 < n → ‖f i n‖ ≤ 1) → (∀ y, ‖w y‖ ≤ 1) →
    ‖∑ z ∈ V, w z.2 * ∏ i, f i (v z i).toNat‖ ≤ S.card * C * Real.exp (-c*(m X (Real.log X) (f j))^(1/E))) := by
  classical
  intro _ _ k P hk hp hi he d _ _
  choose C c A hC hc hA hbound using single_estimate hg hk P hp hi he
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
  obtain ⟨j,_,hmin⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  intro E
  refine ⟨C i,c j,hC i,hc j,Finset.univ.sup A,?_⟩
  intro N hN S v V L X a f w hdiff hf hf1 hfn hw
  have hNA : A a ≤ N := (Finset.le_sup (f := A) (Finset.mem_univ a)).trans hN
  have hn : 16 ≤ N := (hA a).trans hNA
  have hx : 16 ≤ X := hn.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hm := OGPWindow.m₀_nonneg hx hf
  let Y := rootY (degreeMax P) N
  have hs : S.card = N*Y := by
    unfold S
    rw [Finset.card_product,Nat.card_Icc,Nat.card_Icc]
    simp [Y,rootY,degreeMax,d]
  unfold E
  rw [hs,Nat.cast_mul,div_one,Real.rpow_one]
  apply (hbound a N hNA f w hdiff hf hf1 hfn hw).trans
  change (N:ℝ)*Y*C a*Real.exp (-c a * OGPWindow.m₀ X (f a)) ≤
    (N:ℝ)*Y*C i*Real.exp (-c j * OGPWindow.m₀ X (f a))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hmax a (Finset.mem_univ _)) (by positivity))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hmin a (Finset.mem_univ _))) hm))
    (Real.exp_pos _).le (mul_nonneg (by positivity) (hC i).le)

private lemma l2_polyDeg_pos {k : ℕ} {P : Fin (k + 1) → Polynomial ℤ}
    (hk : 1 ≤ k) (hP0 : P 0 = 0) (hInj : Function.Injective P)
    (hEval0 : ∀ i, (P i).eval 0 = 0) :
    1 ≤ Finset.univ.sup (fun i => (P i).natDegree) := by
  let i₁ : Fin (k + 1) := ⟨1, by omega⟩
  have hne : i₁ ≠ 0 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i₁])
  have hP1ne : P i₁ ≠ 0 := fun h => hne (hInj (h.trans hP0.symm))
  have hdegPos : 1 ≤ (P i₁).natDegree := by
    by_contra h0
    have hd : (P i₁).natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hc0 : (P i₁).coeff 0 = 0 := by
      have h1 := hEval0 i₁; rw [hC, Polynomial.eval_C] at h1; exact h1
    rw [hc0, map_zero] at hC; exact hP1ne hC
  exact hdegPos.trans (Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ i₁))

private lemma l2_abs_eval_le {p : Polynomial ℤ} {D y : ℕ}
    (hdeg : p.natDegree ≤ D) (hy1 : 1 ≤ y) :
    |p.eval (y : ℤ)| ≤ ((∑ a ∈ Finset.range (D + 1), (p.coeff a).natAbs : ℕ) : ℤ) * (y : ℤ) ^ D := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  calc
    |∑ a ∈ Finset.range (D + 1), p.coeff a * (y : ℤ) ^ a|
        ≤ ∑ a ∈ Finset.range (D + 1), |p.coeff a * (y : ℤ) ^ a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Finset.range (D + 1), ((p.coeff a).natAbs : ℤ) * (y : ℤ) ^ D := by
        refine Finset.sum_le_sum fun a ha => ?_
        have haD : a ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [abs_mul, abs_of_nonneg (pow_nonneg (by positivity : (0 : ℤ) ≤ y) a), Int.abs_eq_natAbs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hy1) haD) (Nat.cast_nonneg _)
    _ = ((∑ a ∈ Finset.range (D + 1), (p.coeff a).natAbs : ℕ) : ℤ) * (y : ℤ) ^ D := by
        rw [← Finset.sum_mul]; push_cast; rfl

private lemma l2_valid_card_lower {k : ℕ} {P : Fin (k + 1) → Polynomial ℤ}
    (hD : 1 ≤ Finset.univ.sup (fun i => (P i).natDegree)) :
    let D := Finset.univ.sup (fun i => (P i).natDegree)
    ∃ c_P : ℝ, 0 < c_P ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let S := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / (D : ℝ))⌋₊)
      let V := S.filter (fun z => ∀ i, 0 < (z.1 : ℤ) + (P i).eval (z.2 : ℤ))
      c_P * (S.card : ℝ) ≤ (V.card : ℝ) := by
  dsimp only
  let D := Finset.univ.sup (fun i => (P i).natDegree)
  let B_P : ℕ := 1 + ∑ j, ∑ a ∈ Finset.range (D + 1), ((P j).coeff a).natAbs
  have hBP1 : 1 ≤ B_P := by dsimp [B_P]; omega
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  refine ⟨(1 / 4 : ℝ) * (2 * (B_P : ℝ)) ^ (-(1 / (D : ℝ))), by positivity, 16 * B_P, ?_⟩
  intro N hN
  let Y₁ : ℕ := ⌊((N : ℝ) / (2 * (B_P : ℝ))) ^ (1 / (D : ℝ))⌋₊
  let Y : ℕ := ⌊(N : ℝ) ^ (1 / (D : ℝ))⌋₊
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hRatioGe : (1 : ℝ) ≤ (N : ℝ) / (2 * (B_P : ℝ)) := by
    rw [one_le_div (by positivity)]; exact_mod_cast (show 2 * B_P ≤ N by omega)
  have hY1ge1 : 1 ≤ Y₁ := Nat.le_floor (Real.one_le_rpow hRatioGe (by positivity))
  have hY1leY : Y₁ ≤ Y := by
    refine Nat.floor_mono (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
    have hBPge1 : (1 : ℝ) ≤ (B_P : ℝ) := by exact_mod_cast hBP1
    exact div_le_self hNpos.le (by linarith)
  have hSub : (Finset.Icc (N / 2 + 1) N) ×ˢ (Finset.Icc 1 Y₁) ⊆
      ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 Y)).filter (fun z => ∀ i, 0 < (z.1 : ℤ) + (P i).eval (z.2 : ℤ)) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz
    obtain ⟨h1lo, h1hi⟩ := Finset.mem_Icc.mp hz1
    obtain ⟨h2lo, h2hi⟩ := Finset.mem_Icc.mp hz2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, h1hi⟩, Finset.mem_Icc.mpr ⟨h2lo, h2hi.trans hY1leY⟩⟩, ?_⟩
    intro i
    have hdeg : (P i).natDegree ≤ D := Finset.le_sup (f := fun j => (P j).natDegree) (Finset.mem_univ i)
    have heval := l2_abs_eval_le hdeg h2lo
    have hSumLe : ∑ a ∈ Finset.range (D + 1), ((P i).coeff a).natAbs ≤ B_P := by
      have := Finset.single_le_sum (f := fun j => ∑ a ∈ Finset.range (D + 1), ((P j).coeff a).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      dsimp [B_P]; omega
    have hyDR : (z.2 : ℝ) ^ D ≤ (N : ℝ) / (2 * (B_P : ℝ)) := by
      have h1 : (z.2 : ℝ) ≤ ((N : ℝ) / (2 * (B_P : ℝ))) ^ (1 / (D : ℝ)) :=
        (Nat.cast_le.mpr h2hi).trans (Nat.floor_le (by positivity))
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 D
      rwa [← Real.rpow_natCast (((N : ℝ) / _) ^ _), ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hDpos.ne', Real.rpow_one] at h2
    have hBmul : (B_P : ℝ) * (z.2 : ℝ) ^ D ≤ (N : ℝ) / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hyDR (show (0 : ℝ) ≤ (B_P : ℝ) by positivity)
      have hBPne : (B_P : ℝ) ≠ 0 := by positivity
      have hEq : (B_P : ℝ) * ((N : ℝ) / (2 * (B_P : ℝ))) = (N : ℝ) / 2 := by field_simp [hBPne]
      linarith
    have hEvalR : |(((P i).eval (z.2 : ℤ) : ℤ) : ℝ)| ≤ (N : ℝ) / 2 := by
      have h1 : |(((P i).eval (z.2 : ℤ) : ℤ) : ℝ)| ≤
          ((∑ a ∈ Finset.range (D + 1), ((P i).coeff a).natAbs : ℕ) : ℝ) * (z.2 : ℝ) ^ D := by
        have hZ : ((|Polynomial.eval (z.2 : ℤ) (P i)| : ℤ) : ℝ) ≤
            ((((∑ a ∈ Finset.range (D + 1), ((P i).coeff a).natAbs : ℕ) : ℤ) * (z.2 : ℤ) ^ D : ℤ) : ℝ) :=
          Int.cast_le.mpr heval
        simpa [Int.cast_abs] using hZ
      exact h1.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hSumLe) (by positivity)).trans hBmul)
    have hz1R : (N : ℝ) / 2 < (z.1 : ℝ) := by
      have h1 : N < 2 * z.1 := by omega
      have h2 : (N : ℝ) < 2 * (z.1 : ℝ) := by exact_mod_cast h1
      linarith
    have hPosR : (0 : ℝ) < (((z.1 : ℤ) + (P i).eval (z.2 : ℤ) : ℤ) : ℝ) := by
      push_cast; linarith [(neg_le_of_abs_le hEvalR)]
    exact_mod_cast hPosR
  have hCardSub : (((Finset.Icc (N / 2 + 1) N).card : ℝ) * ((Finset.Icc 1 Y₁).card : ℝ)) ≤
      ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 Y)).filter
        (fun z => ∀ i, 0 < (z.1 : ℤ) + (P i).eval (z.2 : ℤ))).card : ℝ) := by
    have h1 := Finset.card_le_card hSub; rw [Finset.card_product] at h1; exact_mod_cast h1
  have hCard1 : (1 / 2 : ℝ) * (N : ℝ) ≤ ((Finset.Icc (N / 2 + 1) N).card : ℝ) := by
    rw [Nat.card_Icc]
    have h1 : N ≤ 2 * (N + 1 - (N / 2 + 1)) := by omega
    have h2 : (N : ℝ) ≤ 2 * ((N + 1 - (N / 2 + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hCard2 : (1 / 2 : ℝ) * (2 * (B_P : ℝ)) ^ (-(1 / (D : ℝ))) * (Y : ℝ) ≤ ((Finset.Icc 1 Y₁).card : ℝ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hlt : ((N : ℝ) / (2 * (B_P : ℝ))) ^ (1 / (D : ℝ)) < (Y₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2Y1 : (Y₁ : ℝ) + 1 ≤ 2 * (Y₁ : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Y₁ : ℝ) := by exact_mod_cast hY1ge1
      linarith
    have hSplit : ((N : ℝ) / (2 * (B_P : ℝ))) ^ (1 / (D : ℝ)) =
        (2 * (B_P : ℝ)) ^ (-(1 / (D : ℝ))) * (N : ℝ) ^ (1 / (D : ℝ)) := by
      rw [Real.div_rpow hNpos.le (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv, mul_comm]
    have hYle : (Y : ℝ) ≤ (N : ℝ) ^ (1 / (D : ℝ)) := Nat.floor_le (by positivity)
    have h3 : (2 * (B_P : ℝ)) ^ (-(1 / (D : ℝ))) * (Y : ℝ) ≤ 2 * (Y₁ : ℝ) :=
      (mul_le_mul_of_nonneg_left hYle (by positivity)).trans (by linarith only [hSplit, hlt, h2Y1])
    linarith
  have hBoxCard : (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 Y)).card : ℝ) = (N : ℝ) * (Y : ℝ) := by
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel]
    push_cast; rfl
  rw [hBoxCard]
  calc
    (1 / 4 : ℝ) * (2 * (B_P : ℝ)) ^ (-(1 / (D : ℝ))) * ((N : ℝ) * (Y : ℝ))
        = ((1 / 2 : ℝ) * (N : ℝ)) * ((1 / 2 : ℝ) * (2 * (B_P : ℝ)) ^ (-(1 / (D : ℝ))) * (Y : ℝ)) := by ring
    _ ≤ ((Finset.Icc (N / 2 + 1) N).card : ℝ) * ((Finset.Icc 1 Y₁).card : ℝ) :=
        mul_le_mul hCard1 hCard2 (by positivity) (by positivity)
    _ ≤ _ := hCardSub

/-! ### 4. Uniform Pretentious Lower Bound Over All `1 ≤ r < b` -/

private lemma uniform_pretDist_root (hPret : PretDistConstRootHyp) {b : ℕ} (hb : 2 ≤ b) :
    ∃ c_all : ℝ, 0 < c_all ∧ ∃ X₀_all : ℝ, 6 ≤ X₀_all ∧
      ∀ (r : ℕ), 1 ≤ r → r < b → ∀ (X : ℝ) (f : ℕ → ℂ),
        X₀_all ≤ X → (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) →
        (∀ p : ℕ, p.Prime → f p = Complex.exp (2 * Real.pi * Complex.I * ((r : ℝ) / (b : ℝ)))) →
        c_all * Real.log (Real.log X) ≤
          sInf {s : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2 * X ^ 2) ^ (1 / 125 : ℝ) ∧
            ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 ∧
              s = ∑ p ∈ (Finset.Icc 2 ⌊X / 2⌋₊).filter Nat.Prime,
                (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)} := by
  have hInd : ∀ m : ℕ, 1 ≤ m → m ≤ b →
      ∃ c_m : ℝ, 0 < c_m ∧ ∃ X₀_m : ℝ, 6 ≤ X₀_m ∧
        ∀ r : ℕ, 1 ≤ r → r < m → ∀ (X : ℝ) (f : ℕ → ℂ),
          X₀_m ≤ X → (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) →
          (∀ p : ℕ, p.Prime → f p = Complex.exp (2 * Real.pi * Complex.I * ((r : ℝ) / (b : ℝ)))) →
          c_m * Real.log (Real.log X) ≤
            sInf {s : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2 * X ^ 2) ^ (1 / 125 : ℝ) ∧
              ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 ∧
                s = ∑ p ∈ (Finset.Icc 2 ⌊X / 2⌋₊).filter Nat.Prime,
                  (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)} := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hm1 hmb
      rcases eq_or_lt_of_le hm1 with h1 | hlt
      · refine ⟨1, zero_lt_one, 6, le_rfl, fun r hr1 hrm => by omega⟩
      · obtain ⟨c_prev, hcPrev, X₀_prev, hXprev, hPrev⟩ := ih (by omega) (by omega)
        obtain ⟨c_cur, hcCur, X₀_cur, hXcur, hCur⟩ := hPret b m hb (by omega) (by omega)
        refine ⟨min c_prev c_cur, lt_min hcPrev hcCur, max X₀_prev X₀_cur,
          hXprev.trans (le_max_left _ _), ?_⟩
        intro r hr1 hrm X f hX hf hfp
        have hLogLogNn : 0 ≤ Real.log (Real.log X) := by
          have hX6 : 6 ≤ X := (hXprev.trans (le_max_left _ _)).trans hX
          have hlog : 1 ≤ Real.log X := by
            have : Real.exp 1 ≤ 6 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (this.trans hX6)
          exact Real.log_nonneg hlog
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrm) with rfl | hrlt
        · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hLogLogNn).trans
            (hCur X f ((le_max_right _ _).trans hX) hf hfp)
        · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hLogLogNn).trans
            (hPrev r hr1 hrlt X f ((le_max_left _ _).trans hX) hf hfp)
  exact hInd b (by omega) le_rfl

/-! ### 5. Main Fourier Expansion Theorem: `L2L1Hyp → PretDistConstRootHyp → L2Target` -/

private lemma fourier_tuple_identity {k b : ℕ} (hb : 0 < b) (V : Finset (ℕ × ℕ))
    (A : ℕ × ℕ → Fin (k + 1) → ℕ) (a : Fin (k + 1) → Fin b) (w : ℕ → ℂ) :
    (∑ z ∈ V.filter (fun z => ∀ i, A z i % b = (a i).val), w z.2) -
      (∑ z ∈ V, w z.2) / (b : ℂ) ^ (k + 1) =
    (1 / (b : ℂ) ^ (k + 1)) *
      ∑ r ∈ (Finset.univ : Finset (Fin (k + 1) → Fin b)).erase (fun _ => ⟨0, hb⟩),
        (∏ i : Fin (k + 1), rootZeta b (-((r i).val : ℤ) * ((a i).val : ℤ))) *
          ∑ z ∈ V, w z.2 * ∏ i : Fin (k + 1), rootZeta b (((r i).val : ℤ) * (A z i : ℤ)) := by
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hbPowNe : (b : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hbC
  have hPointwise : ∀ z : ℕ × ℕ,
      (if ∀ i, A z i % b = (a i).val then w z.2 else 0) =
      (1 / (b : ℂ) ^ (k + 1)) *
        ∑ r : Fin (k + 1) → Fin b,
          (∏ i : Fin (k + 1), rootZeta b (-((r i).val : ℤ) * ((a i).val : ℤ))) *
            (w z.2 * ∏ i : Fin (k + 1), rootZeta b (((r i).val : ℤ) * (A z i : ℤ))) := by
    intro z
    have hProd :
        (∏ i : Fin (k + 1), if A z i % b = (a i).val then (b : ℂ) else 0) =
        ∑ r : Fin (k + 1) → Fin b,
          ∏ i : Fin (k + 1), rootZeta b (((r i).val : ℤ) * ((A z i : ℤ) - ((a i).val : ℤ))) := by
      have h1 : (∏ i : Fin (k + 1), if A z i % b = (a i).val then (b : ℂ) else 0) =
          ∏ i : Fin (k + 1), ∑ r : Fin b, rootZeta b ((r.val : ℤ) * ((A z i : ℤ) - ((a i).val : ℤ))) :=
        Finset.prod_congr rfl fun i _ => (sum_rootZeta_mod_eq hb (A z i) (a i)).symm
      rw [h1, Fintype.prod_sum]
    have hProdIte :
        (∏ i : Fin (k + 1), if A z i % b = (a i).val then (b : ℂ) else 0) =
        if ∀ i, A z i % b = (a i).val then (b : ℂ) ^ (k + 1) else 0 := by
      split_ifs with hAll
      · have : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))),
            (if A z i % b = (a i).val then (b : ℂ) else 0) = (b : ℂ) :=
          fun i _ => ite_eq_left (hAll i)
        rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · push Not at hAll
        obtain ⟨i₀, hi₀⟩ := hAll
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
    have hSumSplit :
        (∑ r : Fin (k + 1) → Fin b,
          (∏ i : Fin (k + 1), rootZeta b (-((r i).val : ℤ) * ((a i).val : ℤ))) *
            (w z.2 * ∏ i : Fin (k + 1), rootZeta b (((r i).val : ℤ) * (A z i : ℤ)))) =
        w z.2 * ∑ r : Fin (k + 1) → Fin b,
          ∏ i : Fin (k + 1), rootZeta b (((r i).val : ℤ) * ((A z i : ℤ) - ((a i).val : ℤ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show (∏ i : Fin (k + 1), rootZeta b (-((r i).val : ℤ) * ((a i).val : ℤ))) *
            (w z.2 * ∏ i : Fin (k + 1), rootZeta b (((r i).val : ℤ) * (A z i : ℤ))) =
          w z.2 * ((∏ i : Fin (k + 1), rootZeta b (-((r i).val : ℤ) * ((a i).val : ℤ))) *
            (∏ i : Fin (k + 1), rootZeta b (((r i).val : ℤ) * (A z i : ℤ)))) by ring]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← rootZeta_add]
      congr 1; ring
    rw [hSumSplit, ← hProd, hProdIte]
    split_ifs
    · field_simp [hbPowNe]
    · simp
  have hLHS : (∑ z ∈ V.filter (fun z => ∀ i, A z i % b = (a i).val), w z.2) =
      (1 / (b : ℂ) ^ (k + 1)) *
        ∑ r : Fin (k + 1) → Fin b,
          (∏ i : Fin (k + 1), rootZeta b (-((r i).val : ℤ) * ((a i).val : ℤ))) *
            ∑ z ∈ V, w z.2 * ∏ i : Fin (k + 1), rootZeta b (((r i).val : ℤ) * (A z i : ℤ)) := by
    rw [Finset.sum_filter]
    calc
      (∑ z ∈ V, if ∀ i, A z i % b = (a i).val then w z.2 else 0)
          = ∑ z ∈ V, (1 / (b : ℂ) ^ (k + 1)) *
              ∑ r : Fin (k + 1) → Fin b,
                (∏ i : Fin (k + 1), rootZeta b (-((r i).val : ℤ) * ((a i).val : ℤ))) *
                  (w z.2 * ∏ i : Fin (k + 1), rootZeta b (((r i).val : ℤ) * (A z i : ℤ))) :=
            Finset.sum_congr rfl fun z _ => hPointwise z
      _ = (1 / (b : ℂ) ^ (k + 1)) *
            ∑ z ∈ V, ∑ r : Fin (k + 1) → Fin b,
              (∏ i : Fin (k + 1), rootZeta b (-((r i).val : ℤ) * ((a i).val : ℤ))) *
                (w z.2 * ∏ i : Fin (k + 1), rootZeta b (((r i).val : ℤ) * (A z i : ℤ))) := by
            rw [← Finset.mul_sum]
      _ = (1 / (b : ℂ) ^ (k + 1)) *
            ∑ r : Fin (k + 1) → Fin b, ∑ z ∈ V,
              (∏ i : Fin (k + 1), rootZeta b (-((r i).val : ℤ) * ((a i).val : ℤ))) *
                (w z.2 * ∏ i : Fin (k + 1), rootZeta b (((r i).val : ℤ) * (A z i : ℤ))) := by
            congr 1; exact Finset.sum_comm
      _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
  let z0 : Fin (k + 1) → Fin b := fun _ => ⟨0, hb⟩
  have hSplit0 :
      (∑ r : Fin (k + 1) → Fin b,
        (∏ i : Fin (k + 1), rootZeta b (-((r i).val : ℤ) * ((a i).val : ℤ))) *
          ∑ z ∈ V, w z.2 * ∏ i : Fin (k + 1), rootZeta b (((r i).val : ℤ) * (A z i : ℤ))) =
      (∑ z ∈ V, w z.2) +
        ∑ r ∈ (Finset.univ : Finset (Fin (k + 1) → Fin b)).erase z0,
          (∏ i : Fin (k + 1), rootZeta b (-((r i).val : ℤ) * ((a i).val : ℤ))) *
            ∑ z ∈ V, w z.2 * ∏ i : Fin (k + 1), rootZeta b (((r i).val : ℤ) * (A z i : ℤ)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0)]
    congr 1
    simp [z0, rootZeta_zero]
  rw [hLHS, hSplit0, mul_add]
  have hDivEq : (1 / (b : ℂ) ^ (k + 1)) * ∑ z ∈ V, w z.2 = (∑ z ∈ V, w z.2) / (b : ℂ) ^ (k + 1) := by
    ring
  rw [hDivEq, add_sub_cancel_left]
theorem solve (hg : Uniform) (hPret : PretDistConstRootHyp) : (by
  classical
  exact
    ∀ (k : ℕ) (P : Fin (k+1) → Polynomial ℤ), 1 ≤ k → P 0 = 0 → Function.Injective P → (∀ i, (P i).eval 0 = 0) →
    let D := Finset.univ.sup (fun i => (P i).natDegree)
    let F := ∀ i j, i ≠ j → (P i-P j).natDegree = D
    let G := ∃ b, ∀ i j, i ≠ b → j ≠ b → i ≠ j → (P i-P b).natDegree ≠ (P j-P b).natDegree
    F → ∃ E : ℝ, 1 ≤ E ∧
    ∀ b : ℕ, 2 ≤ b → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let S := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 ⌊(N : ℝ)^(1/(D : ℝ))⌋₊)
    let v := fun (z : ℕ × ℕ) i => (z.1 : ℤ) + (P i).eval (z.2 : ℤ)
    let V := S.filter (fun z => ∀ i, 0 < v z i)
    let L := Real.log (Real.log N)
    ∀ choice : Fin (k+1) → Bool,
    let A := fun z i => if choice i then (v z i).toNat.primeFactorsList.length else (v z i).toNat.primeFactors.card
    ∀ (a : Fin (k+1) → Fin b) (w : ℕ → ℂ), (∀ y, ‖w y‖ ≤ 1) →
    ‖(∑ z ∈ V.filter (fun z => ∀ i, A z i % b = (a i).val), w z.2) - (∑ z ∈ V, w z.2)/(b : ℂ)^(k+1)‖ ≤
    V.card * C * Real.exp (-c*L^(1/E))) := by
  classical

  intro k P hk hP0 hInj hEval0
  dsimp only
  intro hF
  refine ⟨1,le_rfl,?_⟩
  intro b hb
  have hDpos : 1 ≤ Finset.univ.sup (fun i => (P i).natDegree) := l2_polyDeg_pos hk hP0 hInj hEval0
  have hbPos : 0 < b := by omega
  obtain ⟨C_1, c_1, hC1pos, hc1pos, N_1, hL1all⟩ := fixedOne hg k P hk hP0 hInj hEval0
  obtain ⟨c_all, hcAllPos, X₀_all, hX0ge6, hPretAll⟩ := uniform_pretDist_root hPret hb
  obtain ⟨c_P, hcPpos, N_P, hCardAll⟩ := l2_valid_card_lower (P := P) hDpos
  let C : ℝ := C_1 / c_P
  let c : ℝ := c_1 * c_all
  have hCpos : 0 < C := div_pos hC1pos hcPpos
  have hcpos : 0 < c := mul_pos hc1pos hcAllPos
  refine ⟨C, c, hCpos, hcpos, max N_1 (max N_P (max ⌈X₀_all⌉₊ 3)), ?_⟩
  intro N hN choice a w hw
  let D := Finset.univ.sup (fun i => (P i).natDegree)
  let S := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / (D : ℝ))⌋₊)
  let v := fun (z : ℕ × ℕ) i => (z.1 : ℤ) + (P i).eval (z.2 : ℤ)
  let V := S.filter (fun z => ∀ i, 0 < v z i)
  let X : ℕ := (16 + 2 * ∑ i, ∑ d ∈ Finset.range (D + 1), ((P i).coeff d).natAbs) * N
  let A := fun z i => if choice i then (v z i).toNat.primeFactorsList.length else (v z i).toNat.primeFactors.card
  let z0 : Fin (k + 1) → Fin b := fun _ => ⟨0, hbPos⟩
  have hN1 : N_1 ≤ N := (le_max_left _ _).trans hN
  have hNP : N_P ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNX0 : ⌈X₀_all⌉₊ ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN3 : 3 ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hFour := fourier_tuple_identity hbPos V A a w
  have hBoundTerm : ∀ r ∈ (Finset.univ : Finset (Fin (k + 1) → Fin b)).erase z0,
      ‖(∏ i : Fin (k + 1), rootZeta b (-((r i).val : ℤ) * ((a i).val : ℤ))) *
        ∑ z ∈ V, w z.2 * ∏ i : Fin (k + 1), rootZeta b (((r i).val : ℤ) * (A z i : ℤ))‖ ≤
      (S.card : ℝ) * C_1 * Real.exp (-c * Real.log (Real.log (N : ℝ))) := by
    intro r hr
    have hrNe : r ≠ z0 := (Finset.mem_erase.mp hr).1
    have hExJ : ∃ j : Fin (k + 1), (r j).val ≠ 0 := by
      by_contra hAll0
      push Not at hAll0
      apply hrNe; funext i; exact Fin.ext (hAll0 i)
    obtain ⟨j, hjNe⟩ := hExJ
    have hj1 : 1 ≤ (r j).val := Nat.pos_of_ne_zero hjNe
    have hjb : (r j).val < b := (r j).isLt
    let f_r : Fin (k + 1) → ℕ → ℂ := fun i => fourierMult b (choice i) (r i)
    have hNormProd : ‖∏ i : Fin (k + 1), rootZeta b (-((r i).val : ℤ) * ((a i).val : ℤ))‖ = 1 := by
      rw [norm_prod]
      have h1 : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))),
          ‖rootZeta b (-((r i).val : ℤ) * ((a i).val : ℤ))‖ = 1 := fun i _ => norm_rootZeta b _
      rw [Finset.prod_congr rfl h1, Finset.prod_const_one]
    rw [norm_mul, hNormProd, one_mul]
    have hEqSum :
        (∑ z ∈ V, w z.2 * ∏ i : Fin (k + 1), rootZeta b (((r i).val : ℤ) * (A z i : ℤ))) =
        ∑ z ∈ V, w z.2 * ∏ i : Fin (k + 1), f_r i (v z i).toNat := rfl
    rw [hEqSum]
    have hL1inst := hL1all N hN1 j f_r w (fun i hi => hF j i hi.symm)
      (fourierMult_isBoundedMult b (choice j) (r j))
      (fourierMult_one b (choice j) (r j))
      (fun i n _ => le_of_eq (norm_fourierMult b (choice i) (r i) n))
      hw
    have hXgeN : (N : ℝ) ≤ (X : ℝ) := by
      have h1 : N ≤ X := by
        dsimp [X]
        calc
          N = 1 * N := (one_mul N).symm
          _ ≤ (16 + 2 * ∑ i, ∑ d ∈ Finset.range (D + 1), ((P i).coeff d).natAbs) * N :=
              Nat.mul_le_mul_right N (by omega)
      exact_mod_cast h1
    have hXgeX0 : X₀_all ≤ (X : ℝ) := (Nat.le_ceil X₀_all).trans ((Nat.cast_le.mpr hNX0).trans hXgeN)
    have hPretInst := hPretAll (r j).val hj1 hjb (X : ℝ) (f_r j) hXgeX0
      (fun n _ => le_of_eq (norm_fourierMult b (choice j) (r j) n))
      (fun p hp => fourierMult_prime b (choice j) (r j) hp)
    have hLogNpos : 0 < Real.log (N : ℝ) := by
      have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
      exact Real.log_pos this
    have hLogLogMono : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
      Real.log_le_log hLogNpos (Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) hXgeN)

    have hPretLo : c_all * Real.log (Real.log (N:ℝ)) ≤ OGPWindow.m₀ X (f_r j) := by
      have hx6 : 6 ≤ (X:ℝ) := hX0ge6.trans hXgeX0
      have hx16 : 16 ≤ (X:ℝ) := by
        have hX : 16 ≤ X := by
          unfold X
          exact le_trans (show 16 ≤ (16+2*∑ i, ∑ d ∈ Finset.range (D+1), ((P i).coeff d).natAbs) by omega)
            (Nat.le_mul_of_pos_right _ (by omega))
        exact_mod_cast hX
      have ht : Real.log X ≤ (X:ℝ)^2 := by
        nlinarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < X)]
      have hf : OGPWindow.B (f_r j) := fourierMult_isBoundedMult b (choice j) (r j)
      apply ((mul_le_mul_of_nonneg_left hLogLogMono hcAllPos.le).trans hPretInst).trans
      refine le_csInf (OGPWindow.costs_nonempty hx16 (Real.log_nonneg (by linarith)) (f_r j)) ?_
      rintro _ ⟨q,hq,hq',χ,t,ht',rfl⟩
      exact OGPWindow.m_le hf hq hq' χ (ht'.trans ht)
    have hExpLe :
        Real.exp (-c_1 * (OGPWindow.m₀ X (f_r j)) ^ (1 / (1 : ℝ))) ≤
        Real.exp (-c * Real.log (Real.log (N : ℝ))) := by
      rw [div_one, Real.rpow_one]
      refine Real.exp_le_exp.mpr ?_
      dsimp only [c]
      nlinarith only [hPretLo, hc1pos]
    exact hL1inst.trans (mul_le_mul_of_nonneg_left hExpLe (mul_nonneg (Nat.cast_nonneg _) hC1pos.le))
  have hCardBound : (S.card : ℝ) ≤ (V.card : ℝ) / c_P := by
    rw [le_div_iff₀ hcPpos, mul_comm]
    exact hCardAll N hNP
  have hSumLe :
      ‖(∑ z ∈ V.filter (fun z => ∀ i, A z i % b = (a i).val), w z.2) -
        (∑ z ∈ V, w z.2) / (b : ℂ) ^ (k + 1)‖ ≤
      (V.card : ℝ) * C * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 / (1 : ℝ))) := by
    rw [hFour, norm_mul, div_one, Real.rpow_one]
    have hNormInv : ‖(1 : ℂ) / (b : ℂ) ^ (k + 1)‖ = 1 / (b : ℝ) ^ (k + 1) := by
      rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
    rw [hNormInv]
    have hCardErase : (((Finset.univ : Finset (Fin (k + 1) → Fin b)).erase z0).card : ℝ) ≤ (b : ℝ) ^ (k + 1) := by
      have h1 : ((Finset.univ : Finset (Fin (k + 1) → Fin b)).erase z0).card ≤
          (Finset.univ : Finset (Fin (k + 1) → Fin b)).card := Finset.card_le_card (Finset.erase_subset _ _)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      exact_mod_cast h1
    have hbPowPos : (0 : ℝ) < (b : ℝ) ^ (k + 1) := by positivity
    have hSC1_nonneg : 0 ≤ (S.card : ℝ) * C_1 * Real.exp (-c * Real.log (Real.log (N : ℝ))) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC1pos.le) (Real.exp_pos _).le
    have hInvNonneg : 0 ≤ (1 : ℝ) / (b : ℝ) ^ (k + 1) := div_nonneg zero_le_one hbPowPos.le
    calc
      (1 / (b : ℝ) ^ (k + 1)) *
          ‖∑ r ∈ (Finset.univ : Finset (Fin (k + 1) → Fin b)).erase z0,
            (∏ i : Fin (k + 1), rootZeta b (-((r i).val : ℤ) * ((a i).val : ℤ))) *
              ∑ z ∈ V, w z.2 * ∏ i : Fin (k + 1), rootZeta b (((r i).val : ℤ) * (A z i : ℤ))‖
          ≤ (1 / (b : ℝ) ^ (k + 1)) *
              ∑ r ∈ (Finset.univ : Finset (Fin (k + 1) → Fin b)).erase z0,
                ((S.card : ℝ) * C_1 * Real.exp (-c * Real.log (Real.log (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hBoundTerm)) hInvNonneg
      _ = (1 / (b : ℝ) ^ (k + 1)) *
            ((((Finset.univ : Finset (Fin (k + 1) → Fin b)).erase z0).card : ℝ) *
              ((S.card : ℝ) * C_1 * Real.exp (-c * Real.log (Real.log (N : ℝ))))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / (b : ℝ) ^ (k + 1)) *
            ((b : ℝ) ^ (k + 1) * ((S.card : ℝ) * C_1 * Real.exp (-c * Real.log (Real.log (N : ℝ))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCardErase hSC1_nonneg) hInvNonneg
      _ = (S.card : ℝ) * C_1 * Real.exp (-c * Real.log (Real.log (N : ℝ))) := by
            field_simp [hbPowPos.ne']
      _ ≤ ((V.card : ℝ) / c_P) * C_1 * Real.exp (-c * Real.log (Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCardBound hC1pos.le) (Real.exp_pos _).le
      _ = (V.card : ℝ) * C * Real.exp (-c * Real.log (Real.log (N : ℝ))) := by
            dsimp only [C]; ring
  exact hSumLe

end

end Conjectures.Goldbach.Ogp07.ResidueTransfer
