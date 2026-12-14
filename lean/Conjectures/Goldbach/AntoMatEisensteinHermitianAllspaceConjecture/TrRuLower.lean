import Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture.TrFourier

/- The injection p ↦ p / W into ZMod M follows MainAssembly.lean of the
   Goldbach community proof Shao2014Density5over8VinogradovAndSharpness.
   The estimate for each fixed modulus follows from Mathlib's prime
   number theorem in arithmetic progressions. -/

namespace Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness

open Finset Filter
open scoped BigOperators Topology

noncomputable section

private def ruTheta (q a X : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % q = a % q), Real.log (p : ℝ)

private def ruLambda (W b M : ℕ) (x : G M) : ℝ :=
  ((Nat.totient W : ℝ) / (W : ℝ)) * ArithmeticFunction.vonMangoldt (W * x.val + b)

private theorem tr_theta_limit (q a : ℕ) (hq : 0 < q) (hcop : Nat.Coprime a q) :
    Tendsto (fun X : ℕ => ruTheta q a X / (X : ℝ))
      atTop (nhds (1 / (Nat.totient q : ℝ))) := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [one_div]
  refine ((Chebyshev.tendsto_sum_log_prime_modEq_div_atTop hcop).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr ?_
  intro n
  have he : Ioc (0 : ℕ) n = Icc 1 n := by ext i; simp; omega
  simp only [Function.comp_apply, Nat.floor_natCast, he, Nat.ModEq, ruTheta]

private lemma tr_theta_bounds {W b : ℕ} (hW : 1 ≤ W) (hc : b.Coprime W) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      3 * (n:ℝ) ≤ 4 * (W.totient:ℝ) * ruTheta W b n ∧
      (W.totient:ℝ) * ruTheta W b n ≤ 2 * (n:ℝ) := by
  have hphi : 0 < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (tr_theta_limit W b hW hc)
      (1 / (4 * (W.totient : ℝ))) (by positivity))
  refine ⟨N+1, fun n hn => ?_⟩
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := hN n (by omega)
  rw [Real.dist_eq, abs_lt] at h
  rcases h with ⟨ha, hb⟩
  field_simp at ha hb
  constructor <;> linarith only [ha, hb, hp]

private lemma tr_extract {M W b T : ℕ} [NeZero M] (hb : 1 ≤ b) (hbW : b < W)
    (hTM : T ≤ M) (hY : Nat.sqrt M ≤ W*T) :
    ((W.totient:ℝ) / (W:ℝ)) * (ruTheta W b (W*T) - ruTheta W b (Nat.sqrt M)) ≤
      ∑ x : G M, if x.val < T ∧ (W*x.val+b).Prime ∧
          Real.sqrt (M:ℝ) < ((W*x.val+b:ℕ):ℝ) then ruLambda W b M x else 0 := by
  classical
  let P (X : ℕ) := (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % W = b % W)
  let S := P (W*T) \ P (Nat.sqrt M)
  let g (p : ℕ) : G M := ((p / W : ℕ) : G M)
  let f (x : G M) := if x.val < T ∧ (W*x.val+b).Prime ∧
          Real.sqrt (M:ℝ) < ((W*x.val+b:ℕ):ℝ) then ruLambda W b M x else 0
  have hsub : P (Nat.sqrt M) ⊆ P (W*T) :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hY)
  have hsum : ruTheta W b (W*T) - ruTheta W b (Nat.sqrt M) =
      ∑ p ∈ S, Real.log (p:ℝ) := by
    apply sub_eq_iff_eq_add.mpr
    exact (Finset.sum_sdiff hsub).symm
  have hrep : ∀ p ∈ S, (g p).val < T ∧ W * (g p).val + b = p ∧
      p.Prime ∧ Real.sqrt (M:ℝ) < (p:ℝ) := by
    intro p hp
    obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hi, hpr, hmod⟩ := Finset.mem_filter.mp ha
    have hpX := Finset.mem_Icc.mp hi
    have hy : Nat.sqrt M < p := by
      by_contra! h
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpX.1, h⟩, hpr, hmod⟩)
    have he : W * (p / W) + b = p := by
      rw [Nat.mod_eq_of_lt hbW] at hmod
      rw [← hmod]
      exact Nat.div_add_mod p W
    have ht : p / W < T := by
      by_contra! h
      have := Nat.mul_le_mul_left W h
      omega
    have hv : (g p).val = p / W := ZMod.val_natCast_of_lt (ht.trans_le hTM)
    rw [hv]
    refine ⟨ht, he, hpr, ?_⟩
    rw [Real.sqrt_lt (by positivity) (by positivity)]
    exact_mod_cast Nat.sqrt_lt'.mp hy
  have hinj : Set.InjOn g (S : Set ℕ) := by
    intro p hp q hq he
    exact (hrep p hp).2.1.symm.trans ((congrArg (fun x : G M => W*x.val+b) he).trans (hrep q hq).2.1)
  have hf : ∀ x : G M, 0 ≤ f x := by
    intro x
    dsimp only [f]
    split_ifs
    · exact mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl
  rw [hsum, Finset.mul_sum]
  calc
    _ = ∑ p ∈ S, f (g p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨ht, he, hpr, hsq⟩ := hrep p hp
      dsimp only [f, ruLambda]
      rw [he, ite_eq_left ⟨ht, hpr, hsq⟩, ArithmeticFunction.vonMangoldt_apply_prime hpr]
    _ = ∑ x ∈ S.image g, f x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x : G M, f x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hf x)

/-- Average of the normalized von Mangoldt function restricted to a short
    initial segment and to primes above the square root of the ambient size. -/
theorem wtricked_prime_lower (W b L : ℕ) (hW : 1 ≤ W) (hb : 1 ≤ b)
    (hbW : b < W) (hc : b.Coprime W) (hL : 0 < L) :
    ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      1 / (16 * (L : ℝ)) ≤ E (fun x : G M =>
        if x.val < M / (4 * L) ∧ (W*x.val+b).Prime ∧
          Real.sqrt (M:ℝ) < ((W*x.val+b:ℕ):ℝ) then
            ((Nat.totient W : ℝ) / (W : ℝ)) * ArithmeticFunction.vonMangoldt (W*x.val+b) else 0) := by
  obtain ⟨N, hN⟩ := tr_theta_bounds hW hc
  refine ⟨max N (64*L) ^ 2, ?_⟩
  intro M inst hM
  let Y := Nat.sqrt M
  let T := M / (4*L)
  have hY : max N (64*L) ≤ Y := Nat.le_sqrt'.mpr hM
  have hY64 : 64 * L ≤ Y := (le_max_right _ _).trans hY
  have hd : 0 < 4*L := by omega
  have h8Y : 8*Y ≤ T := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    have h := (Nat.mul_le_mul_right Y hY64).trans (Nat.sqrt_le M)
    nlinarith only [h]
  have hM8 : M ≤ 8*L*T := by
    have ht : 1 ≤ T := by omega
    have h : M < (T+1)*(4*L) := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self T)
    have h' := Nat.mul_le_mul_left (4*L) ht
    nlinarith only [h,h']
  have h8 : 8*Y ≤ W*T := h8Y.trans (Nat.le_mul_of_pos_left T hW)
  have hYle : Y ≤ W*T := by omega
  have hNY : N ≤ Y := (le_max_left _ _).trans hY
  have hl := (hN (W*T) (hNY.trans hYle)).1
  have hu := (hN Y hNY).2
  have h8r : (8:ℝ)*Y ≤ ((W*T:ℕ):ℝ) := by exact_mod_cast h8
  have hM8r : (M:ℝ) ≤ 8 * (L:ℝ) * (T:ℝ) := by exact_mod_cast hM8
  have hw : 0 < (W:ℝ) := by exact_mod_cast hW
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  have hmp : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hmain : (T:ℝ) / 2 ≤ (W.totient:ℝ) / W * (ruTheta W b (W*T) - ruTheta W b Y) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hw]
    push_cast at hl h8r
    linarith only [hl,hu,h8r]
  rw [E, le_div_iff₀ hmp]
  refine le_trans ?_ (hmain.trans (tr_extract hb hbW (Nat.div_le_self M (4*L)) hYle))
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hM8r]

end
end Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness
