import Mathlib
import Conjectures.Goldbach.AlpogeResearchNormCubicSupport

open Conjectures.Goldbach.AlpogeResearchNormCubicSupportAux
open Filter

namespace Span393

lemma big (B n : ℕ) (hB : 1 ≤ B) (hn : 2 * (B ^ 2 + 1) ≤ n) :
    B ^ n < n.factorial := by
  let k := n / 2
  have hk : B ^ 2 < k := by unfold k; omega
  have hp : 0 < n - k := by unfold k; omega
  calc
    B ^ n ≤ B ^ (2 * (n - k)) := Nat.pow_le_pow_right hB (by unfold k; omega)
    _ = (B ^ 2) ^ (n - k) := pow_mul _ _ _
    _ < k ^ (n - k) := Nat.pow_lt_pow_left hk hp.ne'
    _ ≤ k.factorial * k ^ (n - k) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ n.factorial := Nat.factorial_mul_pow_sub_le_factorial (by unfold k; omega)

lemma rd {x n : ℕ} (h : x ∣ n.factorial) : rad x ≤ 4 ^ n := by
  apply le_trans _ (primorial_le_four_pow n)
  unfold rad primorial
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (pr.dvd_factorial.mp (dvd_trans (Nat.dvd_of_mem_primeFactors hp) h))), pr⟩
  · intro p hp _
    exact (Finset.mem_filter.mp hp).2.pos

end Span393
open Span393



theorem Conjectures.Erdos.P393 : (open Filter Asymptotics in
open scoped Nat in
let f (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
    ∏ i ∈ s, i = n !};
Tendsto f atTop atTop) := by
  intro f
  obtain ⟨L, hl⟩ := lower Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
    0 1 1 1 (by decide) (by decide) (by decide) 1 (by norm_num)
  apply tendsto_atTop.2
  intro M
  let B := 4 + M + L
  let C := B ^ (7 * (M + 1))
  have hb : 4 ≤ B := by unfold B; omega
  filter_upwards [eventually_ge_atTop (2 * (C ^ 2 + 1))] with n hn
  have hn2 : 2 ≤ n := by omega
  have hf := hn2.trans (Nat.self_le_factorial n)
  let S := {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
    ∏ i ∈ s, i = n.factorial}
  have hs : S.Nonempty := by
    refine ⟨n.factorial - 1, by omega, 1, {1, n.factorial}, ?_⟩
    rw [show 1 + (n.factorial - 1) = n.factorial by omega]
    refine ⟨?_, by simp, by simp, by simp [show 1 ≠ n.factorial by omega]⟩
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_Icc]
    omega
  change M ≤ sInf S
  by_contra! bad
  let m := sInf S
  have hm : m < M := bad
  obtain ⟨hm1, a, s, hsub, ha, htop, he⟩ := (show m ∈ S from Nat.sInf_mem hs)
  have dv (i) (hi : i ∈ s) : i ∣ n.factorial := by
    rw [← he]
    exact Finset.dvd_prod_of_mem id hi
  have ha0 := Nat.pos_of_dvd_of_pos (dv a ha) (Nat.factorial_pos _)
  let g := a.gcd m
  let x := a / g
  let y := m / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left m ha0
  have ex : g * x = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a m)
  have ey : g * y = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right a m)
  have ez : g * (x+y) = a+m := by rw [mul_add, ex, ey]
  have hx : 0 < x := Nat.pos_of_mul_pos_left (ex.symm ▸ ha0 : 0 < g*x)
  have hy : 0 < y := Nat.pos_of_mul_pos_left (ey.symm ▸ hm1 : 0 < g*y)
  have cp : x.Coprime y := Nat.coprime_div_gcd_div_gcd hg
  let T := B ^ n
  have ht : B ≤ T := Nat.le_self_pow (by omega) _
  have h4 : 4 ^ n ≤ T := Nat.pow_le_pow_left hb n
  have hgm : g ≤ m := Nat.le_of_dvd hm1 (Nat.gcd_dvd_right a m)
  have hmt : m ≤ T := by unfold B at ht; omega
  have hlt : L ≤ T := by unfold B at ht; omega
  have hxy : x+y ≤ T^6 := by
    by_cases h : L ≤ x+y
    · have hrad : rad (x*y*(x+y)) ≤ T*T*T := by
        have dx : x ∣ a := ⟨g, by rw [mul_comm, ex]⟩
        have dz : x+y ∣ a+m := ⟨g, by rw [mul_comm, ez]⟩
        exact (rad_mul_le _ _).trans (Nat.mul_le_mul
          ((rad_mul_le _ _).trans (Nat.mul_le_mul
            ((rd (dx.trans (dv a ha))).trans h4)
            ((rad_le hy).trans ((Nat.div_le_self m g).trans hmt))))
          ((rd (dz.trans (dv _ htop))).trans h4))
      have u := hl (x+y) h x y (x+y) (T*T*T) hx hy cp rfl
        (by simp) (by simpa using hrad)
      rw [pow_one, show (1+1:ℝ) = ↑(2:ℕ) by norm_num, Real.rpow_natCast] at u
      have v : x+y ≤ (T*T*T)^2 := by exact_mod_cast u
      exact v.trans_eq (by ring)
    exact (le_trans (by omega : x+y ≤ T) (Nat.le_self_pow (by decide) _))
  have hab : a+m ≤ T^7 := by
    rw [← ez, pow_succ']
    exact Nat.mul_le_mul (hgm.trans hmt) hxy
  have sc : s.card ≤ M+1 := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  apply (big C n (by unfold C; exact Nat.pow_pos (by omega : 0 < B)) hn).not_ge
  calc
    n.factorial = ∏ i ∈ s, i := he.symm
    _ ≤ ∏ _i ∈ s, T^7 := Finset.prod_le_prod fun i hi =>
      (Finset.mem_Icc.mp (hsub hi)).2.trans hab
    _ = (T^7)^s.card := Finset.prod_const _
    _ ≤ (T^7)^(M+1) := Nat.pow_le_pow_right (Nat.pow_pos (by omega : 0 < T)) sc
    _ = C^n := by unfold T C; simp only [← pow_mul]; ring
