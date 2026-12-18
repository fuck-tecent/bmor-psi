import Conjectures.TriangleLogSaving.Am112.AmEulerBasic
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
namespace PairBudget
open Finset
noncomputable section

def invPrimeProd (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1-(p:ℝ)⁻¹)⁻¹

theorem harmonic_euler (y : ℕ) : (harmonic y:ℝ) ≤ invPrimeProd y.primesLE := by
  let P := y.primesLE
  let f : ℕ → ℝ := fun n => (n:ℝ)⁻¹
  have hmul {a b : ℕ} (_ : a.Coprime b) : f (a*b) = f a * f b := by
    simp only [f,Nat.cast_mul,mul_inv_rev,mul_comm]
  have hgeo (p : ℕ) (hp : p.Prime) : 0 ≤ (p:ℝ)⁻¹ ∧ (p:ℝ)⁻¹ < 1 := by
    have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    have hp0 : (0:ℝ)<p := by linarith
    exact ⟨by positivity,by rwa [inv_lt_one₀ hp0]⟩
  have hs {p : ℕ} (hp : p.Prime) : Summable (fun r : ℕ => ‖f (p^r)‖) := by
    convert summable_geometric_of_lt_one (hgeo p hp).1 (hgeo p hp).2 using 1
    funext r
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [f]; positivity)]
    simp only [f,Nat.cast_pow,inv_pow]
  have hEuler := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f:=f) (by simp [f]) hmul hs P).2
  have hprod : ∏ p ∈ P with p.Prime, ∑' r : ℕ, f (p^r) = invPrimeProd P := by
    rw [filter_true_of_mem (fun p hp => Nat.prime_of_mem_primesLE hp)]
    apply prod_congr rfl
    intro p hp
    simp only [f,Nat.cast_pow,← inv_pow]
    exact tsum_geometric_of_lt_one (hgeo p (Nat.prime_of_mem_primesLE hp)).1
      (hgeo p (Nat.prime_of_mem_primesLE hp)).2
  rw [hprod] at hEuler
  let S := Icc 1 y
  have hS (n : ℕ) (hn : n ∈ S) : n ∈ Nat.factoredNumbers P := by
    obtain ⟨hN,hle⟩ := mem_Icc.mp hn
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (by omega : n ≠ 0)
    intro p hp
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd hN (Nat.dvd_of_mem_primeFactors hp)).trans hle,
        Nat.prime_of_mem_primeFactors hp⟩
  let emb : {n // n ∈ S} ↪ Nat.factoredNumbers P :=
    ⟨fun n => ⟨n.1,hS n.1 n.2⟩,fun _ _ h => Subtype.ext (congrArg (fun x : Nat.factoredNumbers P => x.1) h)⟩
  have hh : (harmonic y:ℝ) = ∑ x ∈ S.attach.map emb, f x := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum,Finset.sum_map]
    change (∑ n ∈ S, ((↑(n:ℚ)⁻¹):ℝ)) = ∑ n ∈ S.attach, f n
    simp only [Rat.cast_inv,Rat.cast_natCast]
    exact (sum_attach S f).symm
  rw [hh,← hEuler.tsum_eq]
  exact hEuler.summable.sum_le_tsum _ (fun n _ => by dsimp [f]; positivity)

theorem one_minus_pos {p : ℕ} (hp : 2 ≤ p) : 0 < 1-(p:ℝ)⁻¹ := by
  have hp' : (1:ℝ)<p := by exact_mod_cast (show 1 < p by omega)
  apply sub_pos.mpr
  rwa [inv_lt_one₀ (by linarith : (0:ℝ)<p)]

theorem cutLocal {p : ℕ} (hp : 2 ≤ p) :
    cutFactor p ^ 3 ≤ (1+wt p)*(1-(p:ℝ)⁻¹)^2 := by
  let x := (p:ℝ)⁻¹
  have hx : 0 ≤ x := by dsimp [x];positivity
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hx2 : x ≤ 1/2 := by dsimp [x];rw [←one_div,div_le_iff₀ hp0];linarith
  have he : cutFactor p = 1-x^2 := by unfold cutFactor x;rw [inv_pow,one_div]
  have hw : wt p = 2*x := by unfold wt x;rw [div_eq_mul_inv]
  rw [he,hw]
  change (1-x^2)^3 ≤ (1+2*x)*(1-x)^2
  have hnon := mul_nonneg (show 0 ≤ x^3 by positivity)
    (show 0 ≤ 2-3*x+x^3 by nlinarith only [hx2, show 0 ≤ x^3 by positivity])
  nlinarith only [hnon]

theorem mass_ge : ∃ c : ℝ, 0 < c ∧ ∀ y : ℕ, 2 ≤ y →
    c*(Real.log y)^2 ≤ mass y.primesLE := by
  refine ⟨1/8,by norm_num,fun y hy => ?_⟩
  let P := y.primesLE
  let R := ∏ p ∈ P, (1-(p:ℝ)⁻¹)
  have hR : 0 < R := prod_pos (fun p hp => one_minus_pos (Nat.prime_of_mem_primesLE hp).two_le)
  have hC := prime_cut_prod (show 1 ≤ y by omega)
  have hCut : (1/8:ℝ) ≤ (∏ p ∈ P, cutFactor p)^3 := by
    convert pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hC 3 using 1; norm_num
  have hdrag : (∏ p ∈ P, cutFactor p)^3 ≤ mass P*R^2 := by
    dsimp only [R,mass]
    rw [←prod_pow,←prod_pow,←prod_mul_distrib]
    exact prod_le_prod₀ (fun p hp => by have := (cut_pos (Nat.prime_of_mem_primesLE hp).two_le).le;positivity)
      (fun p hp => cutLocal (Nat.prime_of_mem_primesLE hp).two_le)
  have hG : (1/8:ℝ)*R⁻¹^2 ≤ mass P := by
    have h := hCut.trans hdrag
    rw [inv_pow,←div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < R^2)).mpr h
  have hy₁ : (1:ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
  have hlog₀ : 0 ≤ Real.log y := Real.log_nonneg hy₁
  have hlog : Real.log y ≤ R⁻¹ := by
    change Real.log y ≤ (∏ p ∈ P, (1-(p:ℝ)⁻¹))⁻¹
    rw [←prod_inv_distrib]
    exact (Real.log_le_log (by positivity) (by push_cast;linarith : (y:ℝ) ≤ (y+1:ℕ))).trans
      ((log_add_one_le_harmonic y).trans (harmonic_euler y))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog₀ hlog 2) (by norm_num)).trans hG

end
end PairBudget
