import Conjectures.Goldbach.Ff17MeanSquare.Pair
import Conjectures.Goldbach.Ff17MeanSquare.Representation
open Polynomial FqMonicThree.TracePolynomial FqMonicThree.RayApprox FqMonicThree.Jet
open scoped BigOperators Classical
namespace FfBinary
noncomputable section

abbrev Tag (n : ℕ) := CentreTag K (n/2)
def loc (n l : ℕ) (t : Tag n) := drift n t.1.1 t.2.1 (X^l)
def M (ψ : AddChar K ℂ) (n l : ℕ) (a : V n) : ℂ :=
  if h : ∃ t : Tag n, centreLabel n (n/2) t = a then
    let t := Classical.choose h
    (2:ℂ)^l * ψ (loc n l t) * tagMean t ψ
  else 0

variable (ψ : AddChar K ℂ)
theorem M_at (n l : ℕ) (t : Tag n) :
    M ψ n l (centreLabel n (n/2) t) =
      (2:ℂ)^l * ψ (loc n l t) * tagMean t ψ := by
  have h : ∃ s : Tag n, centreLabel n (n/2) s = centreLabel n (n/2) t := ⟨t,rfl⟩
  rw [M,dite_eq_left h,centreLabel_injective n (n/2) (by omega) (Classical.choose_spec h)]

theorem M_out (n l : ℕ) (a : V n) (ha : a ∉ rationalCentres n (n/2)) : M ψ n l a = 0 := by
  rw [M,dite_eq_right (fun h => ha ((mem_rationalCentres _ _ _).mpr h))]

theorem sum_center {n : ℕ} [Fintype (Tag n)] {G : Type} [AddCommMonoid G]
    (f : V n → G) (hf : ∀ a, a ∉ rationalCentres n (n/2) → f a = 0) :
    ∑ a, f a = ∑ t : Tag n, f (centreLabel n (n/2) t) := by
  rw [← centre_resum (D:=n/2) (by omega) f]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun a _ h => hf a h)).symm

theorem main_inv (hψ : ψ ≠ 1) {n m : ℕ} (hm : m ≤ n) {H : F} (hh : Ok n m H) :
    invT ψ (fun a => M ψ n n a * M ψ n m a) (lowerCoeffs n H) =
      (2:ℂ)^n * ((2:ℂ)^m * pairSeries H (centrePrimes K (n/2)) (n/2)) := by
  let : Fintype (Tag n) := tagFintype n (n/2) (by omega)
  let z := ∑ t : Tag n, ψ (-(t.2.1 (AdjoinRoot.mk t.1.1 H))) * (tagMean t ψ)^2
  have he : z = (pairSeries H (centrePrimes K (n/2)) (n/2) : ℂ) := by
    refine pair_tag_sum _ ψ hψ H z ?_
    intro I
    have hi : I = (inferInstance : Fintype (Tag n)) := Subsingleton.elim _ _
    exact Finset.sum_congr (by congr 1;exact Subsingleton.elim _ _) (fun _ _ => rfl)
  rw [← he]
  unfold invT
  rw [sum_center (n:=n) _ (fun a ha => by simp [M_out ψ n n a ha])]
  unfold z
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [M_at,M_at,target_twist]
  have hphase : loc n n t + loc n m t + -(inputLinear (centreLabel n (n/2) t) H) =
      -(t.2.1 (AdjoinRoot.mk t.1.1 H)) := by
    have hd : drift n t.1.1 t.2.1 H = loc n n t + loc n m t := by
      have hn : drift n t.1.1 t.2.1 (X^m) = loc n m t := rfl
      by_cases h : m=n
      · subst m
        have hl := hh.2.2
        rw [ite_eq_left rfl] at hl
        rw [drift_short _ _ _ H hl]
        exact (show ∀ x : K, 0=x+x from by intro x; fin_cases x <;> rfl) _
      · have hl := hh.2.2
        rw [ite_eq_right h] at hl
        rw [drift_top n _ (drift_low n _ _) H (monicK hh.1) hl,←hn,drift_low n _ _ m (by omega),add_zero]
        rfl
    rw [←hd]
    change inputLinear (centreLabel n (n/2) t) H - t.2.1 (AdjoinRoot.mk t.1.1 H) + _ = _
    abel
  rw [←hphase,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
  ring

theorem mEnergy (hψ : ψ ≠ 1) (n : ℕ) :
    (∑ a, ‖M ψ n n a‖^2) ≤ ((2:ℝ)^n)^2 * (((n/2+1:ℕ):ℝ) * Real.exp 4) := by
  let : Fintype (Tag n) := tagFintype n (n/2) (by omega)
  rw [sum_center (n:=n) _ (fun a ha => by simp [M_out ψ n n a ha])]
  simp only [M_at,norm_mul,AddChar.norm_apply,mul_one,norm_pow,Complex.norm_ofNat,mul_pow,←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  let s := Finset.range (n/2+1)
  let d := fun t : Tag n => t.1.1.natDegree
  have hi : ∀ t ∈ (Finset.univ : Finset (Tag n)), d t ∈ s :=
    fun t _ => Finset.mem_range.mpr (Nat.lt_succ_of_le t.1.2.2)
  rw [← Finset.sum_fiberwise_of_maps_to hi]
  calc
    _ ≤ ∑ _k ∈ s, Real.exp 4 := by
      apply Finset.sum_le_sum;intro k hk
      rw [trueTag_energy_layer (n/2) k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) ψ hψ]
      exact layer_two _ (centrePrimes_primeList k) k cardK.symm
    _ = _ := by simp [s,nsmul_eq_mul]
end
end FfBinary
