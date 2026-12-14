import Mathlib

lemma smoothSupportBound {W : ℝ → ℂ} (hw : HasCompactSupport W) :
    ∃ L : ℝ, 0 < L ∧ ∀ x, L < x → W x = 0 := by
  obtain ⟨b, hb⟩ := hw.isCompact.bddAbove
  refine ⟨max b 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx
  by_contra h
  exact (not_lt_of_ge (hb (subset_tsupport W h))) (lt_of_le_of_lt (le_max_left _ _) hx)

lemma smoothDzero {W : ℝ → ℂ} {L y : ℝ} (hw : ∀ x, L < x → W x = 0) (hy : 2*L < y) :
    (∫ u in (0:ℝ)..y, W u * star (W (y-u))) = 0 := by
  have h : (fun u => W u * star (W (y-u))) = (fun _ => 0) := by
    funext u
    by_cases hu : L < u
    · simp [hw u hu]
    · simp [hw (y-u) (by linarith)]
  rw [h, intervalIntegral.integral_zero]

lemma smoothJzero {W : ℝ → ℂ} {L y : ℝ} (hw : ∀ x, L < x → W x = 0) (hy : L < y) :
    (∫ u in Set.Ioi (0:ℝ), W (u+y) * star (W u)) = 0 := by
  have he : Set.EqOn (fun u => W (u+y) * star (W u)) (fun _ => 0) (Set.Ioi (0:ℝ)) := by
    intro u hu
    have : 0 < u := hu
    simp [hw (u+y) (by linarith)]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi he]
  simp

lemma smoothCombine (S : ℕ → ℝ) (J D : ℝ → ℂ) (n : ℕ) (X : ℝ)
    (hn : 0 < (n:ℝ)) (hx : 0 < X)
    (L : ℝ) (hj : ∀ y, L < y → J y = 0) (hd : ∀ y, L < y → D y = 0) :
    (∑' k : ℕ, if k=0 then (0:ℂ) else (S (k*n):ℂ)*(2*((J (k*n/X)).re:ℂ)-D (k*n/X))) =
    2*Complex.ofReal (∑' k : ℕ, if k=0 then (0:ℝ) else S (k*n)*(J (k*n/X)).re) -
    (∑' k : ℕ, if k=0 then (0:ℂ) else (S (k*n):ℂ)*D (k*n/X)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (L*X/n)
  have tail (k : ℕ) (hk : k ∉ Finset.range m) : L < (k:ℝ)*n/X := by
    rw [lt_div_iff₀ hx, ← div_lt_iff₀ hn]
    exact hm.trans_le (by exact_mod_cast (not_lt.mp (mt Finset.mem_range.mpr hk)))
  rw [tsum_eq_sum (s := Finset.range m) (fun k hk => by simp [hj _ (tail k hk), hd _ (tail k hk)]),
      tsum_eq_sum (s := Finset.range m) (fun k hk => by simp [hj _ (tail k hk)]),
      tsum_eq_sum (s := Finset.range m) (fun k hk => by simp [hd _ (tail k hk)]),
      Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = 0
  · simp [hk]
  · simp only [if_neg hk, Complex.ofReal_mul]
    ring

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.LiuSmoothCassemble : (by
  classical
  exact
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let H := fun (W : ℝ → ℂ) (X : ℝ) (N : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else
      (S (k*N):ℂ)*(2*((J W (k*N/X)).re:ℂ)-D W (k*N/X))
    let f := fun (W : ℝ → ℂ) (t : ℝ) => mellin W ((1/2:ℂ)+(t:ℂ)*Complex.I)
    let term := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (γ : ℝ) =>
      let s := (1/2:ℂ)+(γ:ℂ)*Complex.I
      letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      let L := χ.primitiveCharacter.completedLFunction
      if L s=0 then ((analyticOrderAt L s).toNat:ℂ)*f W γ*Complex.exp (((a*γ*Real.log N:ℝ):ℂ)*Complex.I) else 0
    let K := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] =>
      (2/(N.totient:ℝ))*∑ χ : DirichletCharacter ℂ N, if χ (-1:ZMod N) = -1 then ‖∑' γ : ℝ, term W a N χ γ‖^2 else 0
    let main := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) =>
      a*Real.log N*(∫ u in Set.Ioi (0:ℝ), ‖W u‖^2) + (∫ u in Set.Ioi (0:ℝ), ‖W u‖^2*Real.log u)
    let B := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else R W X (k*n)
    let U := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else (S (k*n):ℂ)*D W (k*n/X)
    let T := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) => ∑' k : ℕ, if k=0 then (0:ℝ) else S (k*n)*(J W (k*n/X)).re
    let Expansion := ∀ W, Good W → ∀ b ε : ℝ, 1≤b → b<2 → 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M≤n → ∀ a : ℝ, 1≤a → a≤b →
      let X := (n:ℝ)^a
      ‖(K W a n:ℂ)-main W a n-2*(T W X n:ℂ)+B W X n/(X:ℂ)‖ ≤ C*(n:ℝ)^(a/2-1+ε)
    let Agg := ∀ W, Good W → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ n : ℕ, M≤n → ∀ X : ℝ, 1≤X → X≤(n:ℝ)^2 →
      ‖B W X n-(X:ℂ)*U W X n‖ ≤ C*X^((3:ℝ)/2)*(n:ℝ)^(-1+ε)
    let FF := ∀ W, Good W → ∀ b ε : ℝ, 1≤b → b<2 → 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M≤n → ∀ a : ℝ, 1≤a → a≤b →
      let X := (n:ℝ)^a
      ‖(K W a n:ℂ)-main W a n-H W X n‖ ≤ C*(n:ℝ)^(a/2-1+ε)
    Expansion → Agg → FF) := by
  classical
  intro twin S V R Good Small D J H f term K main B U T Expansion Agg FF he hg W hw b ε hb hb' hε
  obtain ⟨c, hc, m, hm⟩ := he W hw b ε hb hb' hε
  obtain ⟨d, hd, l, hl⟩ := hg W hw ε hε
  refine ⟨c+d, by positivity, max m l, ?_⟩
  intro n inst hn a ha ha'
  let X := (n:ℝ)^a
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn0
  have hn2 : 0 < (n:ℝ) := by positivity
  have hx1 : 1 ≤ X := Real.one_le_rpow hn1 (by linarith)
  have hx : 0 < X := by linarith
  have hx2 : X ≤ (n:ℝ)^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  obtain ⟨L,hL,hwL⟩ := smoothSupportBound hw.2.1
  have hH : H W X n = 2*(T W X n:ℂ) - U W X n :=
    smoothCombine S (J W) (D W) n X hn2 hx (2*L)
      (fun _ h => smoothJzero hwL (by linarith)) (fun _ h => smoothDzero hwL h)
  have hB := hl n (le_of_max_le_right hn) X hx1 hx2
  have hE := hm n (le_of_max_le_left hn) a ha ha'
  have hxC : (X:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hP : d*X^((3:ℝ)/2)*(n:ℝ)^(-1+ε) / X = d*(n:ℝ)^(a/2-1+ε) := by
    unfold X
    rw [← Real.rpow_mul hn2.le, mul_assoc, ← Real.rpow_add hn2, mul_div_assoc,
        ← Real.rpow_sub hn2]
    congr 2
    ring
  dsimp only
  rw [hH, show (K W a n:ℂ)-main W a n-(2*(T W X n:ℂ)-U W X n) =
    ((K W a n:ℂ)-main W a n-2*(T W X n:ℂ)+B W X n/(X:ℂ)) -
    (B W X n-(X:ℂ)*U W X n)/(X:ℂ) by field_simp; ring, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add hE ?_)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, ← hP]
  exact div_le_div_of_nonneg_right hB hx.le
