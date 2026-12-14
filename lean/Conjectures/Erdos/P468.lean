import Conjectures.Erdos.P468.BadTwo

/-! ## Realizing all prefixes and proving the frozen statement -/

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

theorem candidate_coprime {y P : ℕ} (g : Regular y) (hx : 648 * A y ^ 3 < X y)
    (hp : P ∈ candidates (X y)) : (A y).Coprime P := by
  obtain ⟨hP,hX,_⟩ := candidate_bounds hp
  have hy := g.hy
  have hA := A_ge_y (by omega : 1 ≤ y)
  have h₁ := (size_X hx).1
  have hgt : y < P := by omega
  apply Nat.Coprime.symm
  rw [hP.coprime_iff_not_dvd]
  intro hd
  have hf := Nat.mem_primeFactors.mpr ⟨hP,hd,(A_pos _).ne'⟩
  rw [A,Nat.primeFactors_pow _ (by decide : 2 ≠ 0),Nat.primeFactors_lcmUpto] at hf
  exact not_le.mpr hgt (Nat.mem_primesLE.mp hf).1

theorem candidate_sig {y P : ℕ} (g : Regular y) (hx : 648 * A y ^ 3 < X y)
    (hp : P ∈ candidates (X y)) :
    sig (A y * P) = sig (A y) * (1 + P) := by
  have hP := (candidate_bounds hp).1
  have hsig : sig P = 1 + P := by
    rw [sig_eq,hP.divisors, sum_pair hP.one_lt.ne]
    rfl
  rw [← hsig, sig, sig, sig]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (candidate_coprime g hx hp)

theorem removed_mul {y j : ℕ} (g : Regular y) (hj : j ∈ Icc 1 (K y)) (P : ℕ) :
    removed (A y * P) j = removed (A y) j * P := by
  rw [removed,removed,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_comm (A y) P,Nat.mul_div_assoc P (g.base_dvd (mem_Icc.mp hj).2 i hi),mul_comm]

theorem target_complement {y P j : ℕ} (g : Regular y) (hx : 648 * A y ^ 3 < X y)
    (hp : P ∈ candidates (X y)) (hj : j ∈ Icc 1 (K y)) :
    target y P j + removed (A y * P) j = sig (A y * P) := by
  have hc : coeff y j + removed (A y) j = sig (A y) :=
    Nat.sub_add_cancel (removed_lt g hj).le
  rw [target,removed_mul g hj,add_assoc,← add_mul,hc,candidate_sig g hx hp,mul_add,mul_one]

theorem cutoff_dvd {y j P : ℕ} (g : Regular y) (hj : j ∈ Icc 1 (K y)) :
    ∀ i ∈ Icc 1 (j+1), i ∣ A y * P := by
  intro i hi
  obtain ⟨hi₀,hi₁⟩ := mem_Icc.mp hi
  have hjk := (mem_Icc.mp hj).2
  have h₁ := g.dvd i (mem_Icc.mpr ⟨hi₀,by omega⟩)
  exact ((dvd_mul_left i 4).trans h₁).trans (dvd_mul_right _ _)

theorem cutoff_lt {y P j : ℕ} (g : Regular y)
    (hp : P ∈ candidates (X y)) (hj : j ∈ Icc 1 (K y)) :
    j+1 < A y * P := by
  have hd := g.hdiv
  have hjk := (mem_Icc.mp hj).2
  have hy := g.hy
  have hA := A_ge_y (by omega : 1 ≤ y)
  have hn := Nat.le_mul_of_pos_right (A y) (candidate_bounds hp).1.pos
  omega

/-- The retained sum ends at an actual nonunit divisor, including that divisor. -/
theorem target_prefix {y P j : ℕ} (g : Regular y) (hx : 648 * A y ^ 3 < X y)
    (hp : P ∈ candidates (X y)) (hj : j ∈ Icc 1 (K y)) :
    target y P j - 1 ∈ D (A y*P) ∧ 0 < target y P j - 1 := by
  obtain ⟨hc,hd,he⟩ := cut_top (cutoff_lt g hp hj) (cutoff_dvd g hj)
  have h := target_complement g hx hp hj
  rw [sig_eq, removed] at h
  have ht := target_large (P := P) g hj
  have hn := cutoff_lt g hp hj
  exact ⟨⟨A y*P / (j+1), hc, hd, by omega⟩, by omega⟩

theorem target_injOn {y P : ℕ} (g : Regular y) (hx : 648 * A y ^ 3 < X y)
    (hp : P ∈ candidates (X y)) :
    Set.InjOn (fun j => target y P j - 1) ↑(Icc 1 (K y)) := by
  apply StrictAntiOn.injOn
  intro i hi j hj hij
  have hi' : i ∈ Icc 1 (K y) := hi
  have hj' : j ∈ Icc 1 (K y) := hj
  have he₁ := target_complement g hx hp hi'
  have he₂ := target_complement g hx hp hj'
  have hlt : removed (A y*P) i < removed (A y*P) j := by
    have hpos := Nat.div_pos (cutoff_lt g hp hi').le (Nat.succ_pos i)
    calc
      _ < removed (A y*P) (i+1) := by
        rw [removed,removed,sum_Icc_succ_top (by omega : 1 ≤ i+1)]
        exact Nat.lt_add_of_pos_right hpos
      _ ≤ _ := by
        apply sum_le_sum_of_subset
        exact Icc_subset_Icc (le_refl _) hij
  have ht := target_large (P := P) g hj'
  dsimp only
  omega

end P468Cover
end

namespace P468Cover
open P468Spec P468Check Finset Filter

/-- Choose one y for all the estimates. The surviving prime works for every j. -/
theorem unbounded_fresh : ∀ k : ℕ, ∃ n : ℕ, k ≤ (Fresh n).ncard := by
  intro k
  have hall := (K_top.eventually_ge_atTop k).and (candidate_margin.and
    (regular_eventually.and (X_growth.and collision_cover_D)))
  obtain ⟨y,hk,hcount,g,hx,hcov⟩ := hall.exists
  exact finish (candidates (X y)) (bad₁ y) (bad₂ y) (fun P j => target y P j - 1)
    hk hcount (fun _ hp _ hj => target_prefix g hx hp hj)
    (fun _ hp => target_injOn g hx hp) hcov

end P468Cover

theorem Conjectures.Erdos.P468 : (
letI := Classical.propDecidable;
let D (n : ℕ) : Set ℕ :=
  {s : ℕ | ∃ c : ℕ, 1 < c ∧ c ∣ n ∧
    s = (n.divisors.filter (fun d => 1 < d ∧ d ≤ c)).sum id};
∀ k : ℕ, ∃ n : ℕ, k ≤ Set.ncard {s : ℕ | s ∈ D n ∧ ∀ m : ℕ, m < n → s ∉ D m}
) := by
  exact P468Check.to_frozen P468Cover.unbounded_fresh
