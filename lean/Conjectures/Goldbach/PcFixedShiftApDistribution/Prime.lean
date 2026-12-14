import Conjectures.Goldbach.PcFixedShiftApDistribution.MainCoeff

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

def ap (m v : ℕ) (f : ℕ → ℂ) (n : ℕ) := if Nat.ModEq m n v then f n else 0

def four (X : ℕ) (f : ℕ → ℂ) (θ : ℝ) := ∑ n ∈ range X, ee (θ*n) * f n

def kernel (X : ℕ) (θ : ℝ) := ∑ n ∈ range X, ee (θ*n)

theorem class_mem {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (n v : ℕ) :
    Nat.mod n (m*q) ∈ classes (m*q) m v ↔ n.Coprime (m*q) ∧ Nat.ModEq m n v := by
  have he := Nat.mod_modEq n (m*q)
  have hm' := he.of_dvd (dvd_mul_right m q)
  rw [classes,mem_filter,mem_range,Nat.coprime_iff_gcd_eq_one,show (Nat.mod n (m*q)).gcd (m*q) = n.gcd (m*q) from he.gcd_eq,
    Nat.coprime_iff_gcd_eq_one,and_iff_right (show Nat.mod n (m*q) < m*q from Nat.mod_lt n (Nat.mul_pos hm hq))]
  exact and_congr_right fun _ => ⟨fun h => hm'.symm.trans h,fun h => hm'.trans h⟩

theorem ap_char {m q : ℕ} [NeZero (m*q)] (hm : 0 < m) (hq : 0 < q)
    (a : ℤ) (v : ℕ) (β : ℝ) {n : ℕ} (hn : 0 < n) :
    ee (((a:ℝ)/↑(m*q : ℕ) + β)*n) * ap m v (good (m*q)) n -
        amp m q v a * ee (β*n) =
      (1 / ((m*q).totient : ℂ)) * ∑ χ : DirichletCharacter ℂ (m*q),
        gauss (classes (m*q) m v) a χ * (ee (β*n) * err χ n) := by
  let G := fun χ : DirichletCharacter ℂ (m*q) => gauss (classes (m*q) m v) a χ
  have he := expand (Q := m*q) (S := classes (m*q) m v)
    (fun _ hr => classes_spec hr) a n
  simp only [class_mem hm hq] at he
  have hp : ((m*q).totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.mul_pos hm hq)).ne'
  have hid : ∑ χ : DirichletCharacter ℂ (m*q), G χ * (ee (β*n) * err χ n) =
      (∑ χ, G χ * χ (n : ZMod (m*q))) * (ee (β*n) * vm n) -
        G 1 * ee (β*n) := by
    rw [sum_mul]
    have H : G 1 * ee (β*n) = ∑ χ, if χ = 1 then G χ * ee (β*n) else 0 := by simp
    rw [H,← sum_sub_distrib]
    refine sum_congr rfl fun χ _ => ?_
    rw [err,ite_eq_right hn.ne',vm]
    split <;> ring
  dsimp only [G] at hid
  rw [hid,he,gauss_one,show (((a:ℝ)/↑(m*q : ℕ) + β)*n) =
      (a:ℝ)*n/↑(m*q : ℕ) + β*n by ring,ee_add,amp,ap,good]
  simp only [ite_and]
  split_ifs <;> field_simp <;> ring

theorem ap_good {m q : ℕ} [NeZero (m*q)] (hm : 0 < m) (hq : 0 < q)
    (a : ℤ) (v : ℕ) (β : ℝ) (A B : ℕ) :
    block (ap m v (good (m*q))) ((a:ℝ)/↑(m*q : ℕ) + β) A B -
      amp m q v a * geom A B β =
      (1 / ((m*q).totient : ℂ)) * ∑ χ : DirichletCharacter ℂ (m*q),
        gauss (classes (m*q) m v) a χ * block (err χ) β A B := by
  unfold block geom
  rw [mul_sum,← sum_sub_distrib]
  have hp := fun n (hn : n ∈ Ioc A B) => ap_char hm hq a v β
    (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1)
  rw [sum_congr rfl hp,← mul_sum,sum_comm]
  simp only [mul_sum]

theorem ap_pp : ∃ D : ℝ, 0 < D ∧ ∀ (m q v X A B : ℕ) (θ : ℝ),
    0 < m → 0 < q → m*q ≤ A → B ≤ X →
    ‖block (ap m v pw) θ A B - block (ap m v (good (m*q))) θ A B‖ ≤ D * Real.sqrt X := by
  obtain ⟨D,hD,h⟩ := SingleN2sMain.exists_prime_power_sum_le
  refine ⟨D,hD,?_⟩
  intro m q v X A B θ hm hq hA hB
  unfold block
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (h X))
  calc
    _ ≤ ∑ n ∈ Ioc A B, if ¬ n.Prime then vonMangoldt n else 0 := by
      apply sum_le_sum
      intro n hn
      by_cases hp : n.Prime
      · have hc := hp.coprime_iff_not_dvd.mpr (fun h' =>
          not_lt_of_ge (Nat.le_of_dvd (Nat.mul_pos hm hq) h') (hA.trans_lt (mem_Ioc.mp hn).1))
        unfold ap good
        rw [ite_eq_left hc]
        simp [pw,vm,hp,vonMangoldt_apply_prime hp]
      · have hnn := vonMangoldt_nonneg (n := n)
        unfold ap good
        split_ifs <;> simp [pw,vm,hp,hnn,norm_ee,abs_of_nonneg hnn]
    _ ≤ _ := by
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        rw [mem_filter,mem_Ioc] at hn
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hn.2⟩
      · exact fun _ _ _ => vonMangoldt_nonneg

theorem ap_large (grh : SingleN2sSelberg.GRHProp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m q v X J T A B : ℕ) (a : ℤ) (β : ℝ),
      v < m → 10 ≤ X → X ≤ J*T → 1 ≤ q → q ≤ J →
      |β| ≤ 1 / ((q:ℝ)*T) → 1000*J ≤ A → m*q ≤ A → B ≤ X →
      ‖block (ap m v pw) ((a:ℝ)/↑(m*q : ℕ) + β) A B - amp m q v a * geom A B β‖ ≤
        C * Real.sqrt J * Real.sqrt X * logs X ^ 3 := by
  obtain ⟨D,hD,h₁⟩ := ap_pp
  obtain ⟨E,hE,h₂⟩ := interval grh
  refine ⟨D+E,by positivity,?_⟩
  intro m q v X J T A B a β hv hx hxt hq hqj hβ hj ha hb
  have hm : 0 < m := by omega
  have : NeZero (m*q) := ⟨(Nat.mul_pos hm hq).ne'⟩
  have hr := one_le_logs hx
  have hr' := zero_le_one.trans hr
  let θ := (a:ℝ)/↑(m*q : ℕ) + β
  refine (norm_sub_le_norm_sub_add_norm_sub _ (block (ap m v (good (m*q))) θ A B) _).trans ?_
  rw [add_mul,add_mul,add_mul]
  apply add_le_add
  · apply (h₁ m q v X A B θ hm hq ha hb).trans
    have hh : 1 ≤ Real.sqrt J := Real.one_le_sqrt.mpr (by exact_mod_cast hq.trans hqj)
    calc
      _ = D * 1 * Real.sqrt X * (1:ℝ)^3 := by ring
      _ ≤ _ := by gcongr
  · unfold θ
    rw [ap_good hm hq]
    refine gauss_bound (fun _ hr => classes_spec hr) hq (classes_card hv) a _ (by positivity) ?_
    intro χ
    exact (h₂ X J T q (m*q) χ β A B hx hxt hq hqj hβ hj ha hb).trans (by gcongr)

end PCDist
