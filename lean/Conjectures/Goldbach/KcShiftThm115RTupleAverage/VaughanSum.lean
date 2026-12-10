import Conjectures.Goldbach.KcShiftThm115RTupleAverage.DyadicAssembly
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.VaughanBlocks

open Finset Filter KcShiftTII KcShiftSharp KcShiftP71 KcShiftP71.T2

namespace KcShiftTuple

/-- The complete Type II sum for Lemma 15.1. The support condition is the
geometric assertion (10.2) on the original shifted integers. -/
theorem vaughan_typeII_sum {θ ζ ι ϱ C E : ℝ} {k : ℕ}
    (hp : ParamHypS θ ζ ι ϱ (1/11) C E ζ k) {N : ℤ} (hN : N ≠ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℝ in atTop, ∀ (lam : ℕ → ℝ),
      Family x k lam (B0parS (1/11) C E ζ ζ ι ϱ k) θ → 0 ≤ Sbound k lam →
      ∀ h : ℕ → ℂ, (∀ i, ‖h i‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ q, ‖c q‖ ≤ 1) →
      ∀ Q : ℝ, 0 < Q → ∀ S : Finset ℕ, (∀ q ∈ S, Q < (q : ℝ)) → (∀ q ∉ S, c q = 0) →
      let L := Real.log x
      let U := x^(1/10:ℝ)
      let z := Real.exp (L^ζ)
      let F := fun n : ℕ => Gh x N k lam h c ((n : ℤ)-N)
      (∀ n, F n ≠ 0 → 4*x^(3/4:ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ x) →
      ‖∑ m ∈ Ioc ⌊U⌋₊ ⌊x⌋₊, ∑ n ∈ Ioc ⌊U⌋₊ ⌊x⌋₊,
        ((nuz z m*cV U n*Rz z n : ℝ) : ℂ) * F (m*n)‖ ≤
        D * Sbound k lam * x * L^(2-C-E/2) * Real.sqrt ((∑ q ∈ S, ‖c q‖^2)/Q) := by
  obtain ⟨D,hD,hbox⟩ := vaughan_block hp hN
  have hζ : 0 < ζ := hp.1.trans hp.2.2.1
  have hzlarge := (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hζ).comp
    Real.tendsto_log_atTop)).eventually (eventually_gt_atTop (N.natAbs : ℝ))
  refine ⟨6*D,by positivity,?_⟩
  filter_upwards [hbox, hzlarge, eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 1), (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/110)).eventually
      (eventually_ge_atTop 2)] with x hdx hzN hx₁ hxL hx110
  intro lam hFam hS0 h hh c hc Q hQ S hS hcs L U z F hF
  let u := ⌊U⌋₊
  let V := fun m n : ℕ => ((nuz z m*cV U n*Rz z n : ℝ) : ℂ) * F (m*n)
  let σ := Real.sqrt ((∑ q ∈ S, ‖c q‖^2)/Q)
  let T := D*Sbound k lam*L^(1-C-E/2)*σ
  have hL : 0 < L := zero_lt_one.trans_le hxL
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  have hT : 0 ≤ T := by dsimp [T,σ]; positivity
  have h11 : 1 ≤ x^(1/11:ℝ) := Real.one_le_rpow hx₁ (by norm_num)
  have hmin : x^(1/11:ℝ) ≤ (u : ℝ) := by
    have he : U = x^(1/11:ℝ)*x^(1/110:ℝ) := by dsimp [U]; rw [← Real.rpow_add hx]; norm_num
    change 2 ≤ x^(1/110:ℝ) at hx110
    have hh := mul_le_mul_of_nonneg_left hx110 (by positivity : 0 ≤ x^(1/11:ℝ))
    have hf := Nat.sub_one_lt_floor U
    dsimp [u]; linarith
  have hu : 1 ≤ u := by exact_mod_cast h11.trans hmin
  have hzN' : (N.natAbs : ℝ) < z := hzN
  have hge (i : ℕ) : x^(1/11:ℝ) ≤ ((u*2^i : ℕ) : ℝ) :=
    hmin.trans (by exact_mod_cast Nat.le_mul_of_pos_right u (show 0 < 2^i by positivity))
  have hV (m n : ℕ) (_ : m ≠ 0) (_ : n ≠ 0) (hnz : V m n ≠ 0) :=
    hF (m*n) (right_ne_zero_of_mul hnz)
  have hsingle (i j : ℕ) :
      let M := u*2^i
      let B := u*2^j
      x^(3/4:ℝ) ≤ (M : ℝ)*B → (M : ℝ)*B ≤ x →
      ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc B (2*B), V m n‖ ≤ T*((M : ℝ)*B) := by
    intro M B hsmall hbig
    have hd := hdx lam M B M (2*M) U hFam
      ⟨hge i,hge j,hsmall,hbig,le_rfl,le_rfl,le_rfl,le_rfl⟩ h hh c hc Q hQ S hS hcs
    let l := L^(C-1)
    have hl : 0 < l := Real.rpow_pos_of_pos hL _
    have hterm (m : ℕ) (hm : m ∈ Ioc M (2*M)) (n : ℕ) (hn : n ∈ Ioc B (2*B)) :
        alphaBlock z M (2*M) m * betaR x N z U L C B n * F (m*n) = (l : ℂ)*V m n := by
      have hm' := mem_Ioc.mp hm
      have hn' := mem_Ioc.mp hn
      have hα : alphaBlock z M (2*M) m = ((nuz z m : ℝ) : ℂ) := by
        by_cases hmo : m=1 ∨ z < (m.minFac : ℝ) <;> simp [alphaBlock,hm'.1,hm'.2,nuz,Rz,hmo]
      rw [hα]
      by_cases hFz : F (m*n) = 0
      · simp [V,hFz]
      have hnx : n ≤ ⌊x⌋₊ := (Nat.le_mul_of_pos_left _ (show 0 < m by omega)).trans (Nat.le_floor (hF _ hFz).2)
      by_cases hr : n=1 ∨ z < (n.minFac : ℝ)
      · have hcop := rough_coprime hN hzN' hr
        have hd' : B < n ∧ n ≤ 2*B ∧ Nat.Coprime n N.natAbs ∧ (n=1 ∨ z < (n.minFac:ℝ)) ∧ n ≤ ⌊x⌋₊ := ⟨hn'.1,hn'.2,hcop,hr,hnx⟩
        have hβ : betaR x N z U L C B n = ((L^(C-1)*cV U n:ℝ):ℂ) := by unfold betaR; exact ite_eq_left hd'
        have hR : Rz z n = 1 := by unfold Rz; simp only [hr,↓reduceIte]
        rw [hβ]; dsimp only [V]; rw [hR,mul_one]; push_cast; dsimp [l]; ring
      · simp [betaR,hr,V,Rz]
    have hid : (∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc B (2*B),
        alphaBlock z M (2*M) m * betaR x N z U L C B n * F (m*n)) =
        (l : ℂ)*(∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc B (2*B), V m n) := by
      simp only [mul_sum]; exact sum_congr rfl (fun m hm => sum_congr rfl (hterm m hm))
    change ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc B (2*B),
      alphaBlock z M (2*M) m * betaR x N z U L C B n * F (m*n)‖ ≤ _ at hd
    rw [hid,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl] at hd
    apply (le_of_mul_le_mul_left _ hl)
    refine hd.trans_eq ?_
    have hpows : l*L^(1-C-E/2) = L^(-(E/2)) := by dsimp [l]; rw [← Real.rpow_add hL]; congr 1; ring
    change D*Sbound k lam*((M:ℝ)*B)*L^(-(E/2))*σ = l*(T*((M:ℝ)*B))
    rw [← hpows]; dsimp [T]; ring
  refine (sum_dyadic_blocks hx₁ hT hu V hV hsingle).trans ?_
  have hpows : L^(1-C-E/2)*L = L^(2-C-E/2) := by
    conv_lhs => rhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL]; congr 1; ring
  calc T*(2*x*(2*Real.log x+1)) ≤ T*(6*x*L) := mul_le_mul_of_nonneg_left (by
          change 2*x*(2*L+1) ≤ 6*x*L
          have he := mul_le_mul_of_nonneg_left (show 1 ≤ L from hxL) hx.le
          nlinarith only [he]) hT
       _ = _ := by change T*(6*x*L) = 6*D*Sbound k lam*x*L^(2-C-E/2)*σ; rw [←hpows]; dsimp [T]; ring

end KcShiftTuple
