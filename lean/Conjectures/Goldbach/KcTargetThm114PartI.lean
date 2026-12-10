import Conjectures.Goldbach.KcTargetThm114SupShortIntervals
import Conjectures.Goldbach.KcTargetLem105MainTerm


/- Uses the verified strong short-interval estimate, Lemma 10.5, and the
   singular-series lower bound from the Goldbach project, revision e5d166ae. -/
open Finset Filter Real KcThm114

private lemma series_lower (N : ℕ) : (1 / 2 : ℝ) ≤ Sing N := by
  classical
  let f (p : ℕ) : ℝ :=
    if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hpart (n : ℕ) :
      ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) ≤ ∏ p ∈ Finset.range (n + 3), f p := by
    induction n with
    | zero =>
      norm_num [f, Finset.prod_range_succ]
    | succ n ih =>
      rw [show n.succ + 3 = (n + 3) + 1 by omega, Finset.prod_range_succ]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hf : 1 - 1 / ((n : ℝ) + 2) ^ 2 ≤ f (n + 3) := by
        dsimp only [f]
        split_ifs
        · push_cast
          ring_nf <;> exact le_rfl
        · exact sub_le_self _ (by positivity)
      have hnn : 0 ≤ 1 - 1 / ((n : ℝ) + 2) ^ 2 := by
        exact sub_nonneg.mpr (div_le_one_of_le₀ (by nlinarith) (sq_nonneg _))
      calc
        ((n.succ : ℝ) + 2) / (2 * ((n.succ : ℝ) + 1)) =
            (((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))) * (1 - 1 / ((n : ℝ) + 2) ^ 2) := by
              push_cast
              rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
              field_simp [h1.ne', h2.ne'] <;> ring
        _ ≤ _ := mul_le_mul ih hf hnn (le_trans (by positivity) ih)
  have hC : (1 / 2 : ℝ) ≤ ∏' p : ℕ, f p := by
    by_cases hm : Multipliable f
    · apply ge_of_tendsto' (hm.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 3))
      intro n
      apply le_trans _ (hpart n)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    · rw [tprod_eq_one_of_not_multipliable hm]
      norm_num
  have hN : (1 : ℝ) ≤ ∏ p ∈ N.primeFactors,
      if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
    apply Finset.one_le_prod₀
    intro p _
    split_ifs with h
    · have hp : (2 : ℝ) < p := by exact_mod_cast h
      exact (one_le_div (by linarith)).mpr (by linarith)
    · exact le_rfl
  change _ ≤ (2 * ∏' p : ℕ, f p) * _
  have h2 : (1 : ℝ) ≤ 2 * ∏' p : ℕ, f p := by linarith
  exact le_trans (by norm_num : (1 / 2 : ℝ) ≤ 1) (one_le_mul_of_one_le_of_one_le h2 hN)

private theorem widthEstimate {L c n w D : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hn : 0 ≤ n) (hw : 0 ≤ w) (h : c*n/L^D ≤ w) :
    Real.sqrt w * (n*n)^(1/4:ℝ) ≤ (1+1/c)*w*L^(D/2) := by
  have h1 := (div_le_iff₀ (Real.rpow_pos_of_pos hL D)).mp h
  have ht : 0 ≤ 1/c := by positivity
  have hh : n ≤ (1+1/c)^2 * (w*L^D) := by
    have ha : n ≤ (1/c)*(w*L^D) := by
      calc
        n = (1/c)*(c*n) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 ht
    exact ha.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (1/c)]) (by positivity))
  have hsq : (L^(D/2))^2 = L^D := by
    rw [← Real.rpow_mul_natCast hL.le]; congr 1; push_cast; ring
  have he : (n*n)^(1/4:ℝ) = Real.sqrt n := by
    rw [← sq, ← Real.rpow_natCast_mul hn, Real.sqrt_eq_rpow]; norm_num
  rw [he]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  calc
    _ = w*n := by rw [mul_pow, Real.sq_sqrt hw, Real.sq_sqrt hn]
    _ ≤ w*((1+1/c)^2*(w*L^D)) := mul_le_mul_of_nonneg_left hh hw
    _ = _ := by simp only [mul_pow, hsq]; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.KcTargetThm114PartI : ((∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∀ (γ : ℝ), 0 < γ → ∀ k : ℕ, 7 + 4 * γ < (k : ℝ) →
  ∃ B : ℝ, 2 ≤ B ∧ ∀ c₁ : ℝ, 0 < c₁ → ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ D : ℝ, 0 ≤ D → D < 2 * γ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ);
  let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
    L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B));
  let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
  let S := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
  let R := fun (a : ℕ) (x y : ℝ) => ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ);
  let Sa := fun a : ℕ => S * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2);
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (N : ℝ) → c₁ * (N : ℝ) / L ^ D ≤ y - x →
      |(∑ a ∈ (Finset.Icc 1 N).filter inA, R a x y) - (Real.log 2) ^ k * S * (y - x)| ≤
        C₀ * L ^ (-(γ - D / 2)) * (Real.log 2) ^ k * S * (y - x)) := by
  classical
  intro hyp γ hγ k hk
  obtain ⟨β,hβ,hz⟩ := hyp
  obtain ⟨B₁,hB₁,H⟩ := supStrong (hyp11w_of_hyp11 ⟨β,hβ,hz⟩) γ hγ k hk
  let α := 1-max ((1+β)/2) (5/6)
  have ha : 0 < α := sub_pos.mpr (max_lt (by linarith) (by norm_num))
  let B := max B₁ ((γ+2)/α)
  have hB : 2 ≤ B := hB₁.trans (le_max_left _ _)
  have hα : γ+2 ≤ α*B := by
    rw [mul_comm]; exact (div_le_iff₀ ha).mp (le_max_right _ _)
  have hk1 : 1 ≤ k := by
    have hh : (1:ℝ) ≤ k := by linarith
    exact_mod_cast hh
  obtain ⟨C,hC,Ns,hs⟩ := H B (le_max_left _ _)
  obtain ⟨M,hM,Nm,hm⟩ := Conjectures.Goldbach.KcTargetLem105MainTerm β hβ hz γ hγ B hB hα k hk1
  let b := (Real.log 2)^k
  have hb : 0 < b := pow_pos (Real.log_pos (by norm_num)) _
  refine ⟨B,hB,?_⟩
  intro c hc
  let t := 1+1/c
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨2*C*t/b + M, by positivity, ?_⟩
  intro D hD hDγ
  have small := (isLittleO_log_rpow_rpow_atTop D (by norm_num : (0:ℝ)<1)).bound hc
  have ev : ∀ᶠ N : ℕ in atTop, 3 ≤ N ∧ Ns ≤ N ∧ Nm ≤ N ∧
        1 ≤ Real.log N ∧ (Real.log N)^D ≤ c*N := by
    filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop Ns, eventually_ge_atTop Nm,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually small] with N h3 hs' hm' hL hh
    refine ⟨h3, hs', hm', hL, ?_⟩
    apply (le_abs_self _).trans
    simpa [Real.norm_eq_abs] using hh
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, ?_⟩
  intro N hN hEven L P inA S R Sa' x y hx hxy hy hlen
  obtain ⟨h3,hs',hm',hL1,hLD⟩ := h₀ N hN
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let A := (Finset.Icc 1 N).filter inA
  let w := y-x
  have hw : 1 ≤ w := le_trans ((le_div_iff₀ (Real.rpow_pos_of_pos hL D)).mpr (by simpa using hLD)) hlen
  have hn : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hset : A = Aset N k (stdLam N B) := filter_eq_Aset N k B hL inA (fun _ => Iff.rfl)
  have hcell : CellChoice (Aset N k (stdLam N B)) 0 N w (fun _ => (x,y)) :=
    fun _ _ => ⟨hx,hxy,hy,le_rfl⟩
  have hsup := hs N hs' hEven 0 N w le_rfl hn le_rfl hw (by dsimp [w]; linarith) _ hcell
  rw [← hset] at hsup
  have hsum : |(∑ a ∈ A, R a x y) - (∑ a ∈ A, Sa' a/(a:ℝ))*w| ≤
      C*L^(-γ)*(Real.sqrt w*((N:ℝ)*N)^(1/4:ℝ)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    change (∑ a ∈ A, |R a x y - Sa' a*w/(a:ℝ)|) ≤ C*L^(-γ)*(Real.sqrt w*((N:ℝ)*((N:ℝ)-0))^(1/4:ℝ)) at hsup
    rw [sub_zero] at hsup
    convert hsup using 1
    apply Finset.sum_congr rfl
    intro a _
    rw [div_mul_eq_mul_div]
  have hmain : |(∑ a ∈ A, Sa' a/(a:ℝ)) - b*S| ≤ M*L^(-γ)*b*S :=
    hm N hm' hEven h3
  have hS : (1/2:ℝ) ≤ S := series_lower N
  have hSn : 0 ≤ S := by linarith
  have hw0 : 0 ≤ w := by linarith
  have hweight := widthEstimate hL hc hn.le hw0 hlen
  have hp : L^(-γ)*L^(D/2) = L^(-(γ-D/2)) := by rw [← Real.rpow_add hL]; congr 1; ring
  have hmono : L^(-γ) ≤ L^(-(γ-D/2)) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hC' : C*t ≤ (2*C*t/b)*b*S := by
    rw [div_mul_cancel₀ _ hb.ne']; nlinarith [mul_nonneg (show 0 ≤ C*t by positivity) (sub_nonneg.mpr hS)]
  let z := L^(-(γ-D/2))
  have hz0 : 0 ≤ z := Real.rpow_nonneg hL.le _
  calc
    _ ≤ |(∑ a ∈ A, R a x y) - (∑ a ∈ A, Sa' a/(a:ℝ))*w| +
          |(∑ a ∈ A, Sa' a/(a:ℝ)) - b*S| * w := by
        change |(∑ a ∈ A, R a x y) - b*S*w| ≤ _
        calc
          _ ≤ _ := abs_sub_le _ ((∑ a ∈ A, Sa' a/(a:ℝ))*w) _
          _ = _ := by rw [← sub_mul, abs_mul, abs_of_nonneg hw0]
    _ ≤ C*L^(-γ)*(t*w*L^(D/2)) + (M*L^(-γ)*b*S)*w := by
        exact add_le_add (hsum.trans (mul_le_mul_of_nonneg_left hweight (by positivity))) (mul_le_mul_of_nonneg_right hmain hw0)
    _ ≤ _ := by
      have e1 : C*L^(-γ)*(t*w*L^(D/2)) = (C*t)*(z*w) := by dsimp only [z]; rw [← hp]; ring
      rw [e1]
      calc
        _ ≤ ((2*C*t/b)*b*S)*(z*w) + (M*z*b*S)*w := by
          exact add_le_add (mul_le_mul_of_nonneg_right hC' (mul_nonneg hz0 hw0))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hM.le) hb.le) hSn) hw0)
        _ = _ := by change _ = (2*C*t/b+M)*z*b*S*w; ring