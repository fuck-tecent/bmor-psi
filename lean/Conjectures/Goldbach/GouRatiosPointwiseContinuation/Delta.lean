import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MainParity
open scoped Classical
open Finset
namespace GouDelta
noncomputable section

def delta (n : ℕ) : ℂ := if hn : n=0 then 0 else
  letI : NeZero n := ⟨hn⟩
  ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ.IsPrimitive), χ (-1)

lemma delta_eq (n : ℕ) [NeZero n] : delta n =
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ.IsPrimitive), χ (-1) := by
  simp [delta, NeZero.ne n]

lemma level_neg_one (n d : ℕ) [NeZero n] (hd : d∣n) (ψ : DirichletCharacter ℂ d) :
    DirichletCharacter.changeLevel hd ψ (-1) = ψ (-1) := by
  simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd
    (a := -1) (IsCoprime.neg_left isCoprime_one_left)

lemma conductor_fiber (n d : ℕ) [NeZero n] (hd : d∣n) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ.conductor=d), χ (-1)) =
      delta d := by
  letI : NeZero d := ⟨fun hz => NeZero.ne n (Nat.eq_zero_of_zero_dvd (hz ▸ hd))⟩
  rw [delta_eq]
  symm
  apply Finset.sum_bij (fun ψ _ => DirichletCharacter.changeLevel hd ψ)
  · intro ψ hψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
    rw [DirichletCharacter.conductor_changeLevel]
    exact hψ
  · intro a _ b _ hab
    exact DirichletCharacter.changeLevel_injective hd hab
  · intro χ hχ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    have hm : d ∈ χ.conductorSet := by
      rw [DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hd, hχ]
    obtain ⟨_, ψ, hψ⟩ := hm
    refine ⟨ψ, ?_, hψ.symm⟩
    rw [hψ, DirichletCharacter.conductor_changeLevel] at hχ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hχ⟩
  · intro ψ _
    exact (level_neg_one n d hd ψ).symm

lemma minus_one_eq_one_iff (n:ℕ) : (-1:ZMod n)=1 ↔ n∣2 := by
  have he : (-1:ZMod n)=1 ↔ (2:ZMod n)=0 := by constructor <;> intro h <;> linear_combination -h
  rw [he]
  exact ZMod.natCast_eq_zero_iff 2 n

lemma divisor_sum (n : ℕ) (hn : 0<n) :
    ∑ d ∈ n.divisors, delta d = if n∣2 then (n.totient:ℂ) else 0 := by
  letI : NeZero n := ⟨hn.ne'⟩
  calc
    _ = ∑ d ∈ n.divisors, ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ.conductor=d), χ (-1) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact (conductor_fiber n d (Nat.dvd_of_mem_divisors hd)).symm
    _ = ∑ χ : DirichletCharacter ℂ n, χ (-1) := by
      apply Finset.sum_fiberwise_of_maps_to
      intro χ _
      exact Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, hn.ne'⟩
    _ = _ := by simp only [DirichletCharacter.sum_characters_eq,minus_one_eq_one_iff]

lemma moebius_formula (n:ℕ) (hn:0<n) :
    delta n = ∑ x ∈ n.divisorsAntidiagonal,
      (ArithmeticFunction.moebius x.1:ℂ)*(if x.2∣2 then (x.2.totient:ℂ) else 0) := by
  symm
  exact ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := delta) (g := fun m => if m∣2 then (m.totient:ℂ) else 0)).mp divisor_sum) n hn

lemma norm_moebius (n:ℕ) : ‖(ArithmeticFunction.moebius n:ℂ)‖≤1 := by
  simpa only [Complex.norm_intCast,Int.cast_abs,Int.cast_one] using
    (show (|ArithmeticFunction.moebius n|:ℝ)≤(1:ℤ) by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n))

lemma bound (n:ℕ) : ‖delta n‖≤2 := by
  by_cases hn:n=0
  · subst n; simp [delta]
  rw [moebius_formula n (Nat.pos_of_ne_zero hn)]
  calc
    _ ≤ ∑ x ∈ n.divisorsAntidiagonal,
        (if x.2∣2 then (x.2.totient:ℝ) else 0) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro x hx
      rw [norm_mul]
      by_cases hd:x.2∣2
      · simp only [hd,ite_true,Complex.norm_natCast]
        exact mul_le_of_le_one_left (Nat.cast_nonneg _) (norm_moebius _)
      · simp [hd]
    _ = ∑ d ∈ n.divisors, if d∣2 then (d.totient:ℝ) else 0 := by
      exact Nat.sum_divisorsAntidiagonal' (fun (_ d:ℕ) => if d∣2 then (d.totient:ℝ) else 0)
    _ = ∑ d ∈ n.divisors.filter (fun d => d∣2), (d.totient:ℝ) := by rw [Finset.sum_filter]
    _ ≤ ∑ d ∈ (2:ℕ).divisors, (d.totient:ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2,by decide⟩
      · intros; positivity
    _ = 2 := by norm_num

lemma delta_eq_parity (q:ℕ) [NeZero q] : delta q =
    (GouMainAnalytic.Me q 0:ℂ)-(GouMainAnalytic.Me q 1:ℂ) := by
  rw [delta_eq]
  change (∑ χ ∈ GouMainAnalytic.P q, χ (-1)) = _
  have he (χ:DirichletCharacter ℂ q) : χ (-1) =
      (if χ (-1)=1 then (1:ℂ) else 0)-(if χ (-1)=(-1:ℂ) then (1:ℂ) else 0) := by
    rcases χ.even_or_odd with h | h
    · change χ (-1)=1 at h
      norm_num [h]
    · change χ (-1)=(-1:ℂ) at h
      norm_num [h]
  have heq := Finset.sum_congr (s₁:=GouMainAnalytic.P q) rfl (fun χ _ => he χ)
  rw [heq]
  rw [Finset.sum_sub_distrib]
  simp only [GouMainAnalytic.Me,pow_zero,pow_one,← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul,mul_one]

lemma parity_bound (q:ℕ) [NeZero q] :
    ‖(GouMainAnalytic.Me q 0:ℂ)-(GouMainAnalytic.Me q 1:ℂ)‖≤2 := by
  rw [← delta_eq_parity]
  exact bound q

end
end GouDelta
