import Conjectures.Goldbach.PcSphericalMobiusParity.SphMass

open Finset SpherePC
noncomputable section
namespace CheckDD

variable {h N : ℕ}

theorem e_unit (r : ℝ) : Dp.e r = 1 ↔ ∃ n : ℤ, r = (n:ℝ) := by
  have hk : (2:ℂ) * Real.pi * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have he : ((2*Real.pi*r:ℝ):ℂ)*Complex.I = (r:ℂ)*(2*Real.pi*Complex.I) := by
    push_cast
    ring
  unfold Dp.e
  rw [Complex.exp_eq_one_iff,he]
  exact exists_congr fun n => by rw [mul_left_inj' hk, ←Complex.ofReal_intCast, Complex.ofReal_inj]

theorem e_pow (r : ℝ) (n : ℕ) : Dp.e r ^ n = Dp.e (n*r) := by
  unfold Dp.e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem ezero : Dp.e 0 = 1 := by simp [Dp.e]

theorem finite_orth {x y : ℤ} (hp : 0 < N) (hl : -(N:ℤ) < x-y) (hh : x-y < N) :
    ∑ j ∈ range N, Dp.e ((j:ℝ)/N * ((x:ℝ)-y)) = if x = y then (N:ℂ) else 0 := by
  by_cases he : x = y
  · simp [he,ezero]
  rw [ite_eq_right he]
  have hn : 0 < (N:ℝ) := by exact_mod_cast hp
  let r := ((x:ℝ)-y)/N
  have hz : Dp.e r ≠ 1 := by
    intro ha
    obtain ⟨m,hm⟩ := (e_unit r).mp ha
    have h1 : (-1:ℝ) < m := by
      rw [← hm]
      apply (lt_div_iff₀ hn).mpr
      rw [neg_one_mul]
      exact_mod_cast hl
    have h2 : (m:ℝ) < 1 := by
      rw [← hm]
      apply (div_lt_iff₀ hn).mpr
      rw [one_mul]
      exact_mod_cast hh
    have h1' : -1 < m := by exact_mod_cast h1
    have h2' : m < 1 := by exact_mod_cast h2
    rw [show m = 0 by omega,Int.cast_zero] at hm
    exact he (by exact_mod_cast sub_eq_zero.mp ((div_eq_zero_iff.mp hm).resolve_right hn.ne'))
  have hw : Dp.e r ^ N = 1 := by
    rw [e_pow,e_unit]
    exact ⟨x-y,by unfold r;rw [mul_div_cancel₀ _ hn.ne'];push_cast;rfl⟩
  have eq (j : ℕ) : Dp.e ((j:ℝ)/N * ((x:ℝ)-y)) = Dp.e r ^ j := by
    rw [e_pow];congr 1;unfold r;ring
  simp only [eq]
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hz)
  rw [geom_sum_mul,hw,sub_self]

theorem e_sum {ι : Type} (t : Finset ι) (u : ι → ℝ) :
    Dp.e (∑ i ∈ t, u i) = ∏ i ∈ t, Dp.e (u i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [ezero]
  | @insert i t hi ih => rw [sum_insert hi,prod_insert hi,Dp.e_add',ih]

def freq (h N : ℕ) := cube (range N) h
def pat (h T : ℕ) := cube (Icc (-(T:ℤ)) T) h
def arg (N : ℕ) (j : Fin h → ℕ) (x : Fin h → ℤ) :=
  ∑ i, (j i:ℝ)/N * (x i:ℝ)
def chi (N : ℕ) (j : Fin h → ℕ) (x : Fin h → ℤ) := Dp.e (arg N j x)

theorem pat_card (h T : ℕ) : (pat h T).card = (2*T+1)^h := by
  have ht : (Icc (-(T:ℤ)) T).card = 2*T+1 := by rw [Int.card_Icc];omega
  simp [pat,cube,grid,Fintype.card_piFinset,ht]

theorem freq_card (h N : ℕ) : (freq h N).card = N^h := by
  simp [freq,cube,grid,Fintype.card_piFinset]

theorem orth {T : ℕ} {x y : Fin h → ℤ} (hx : x ∈ pat h T) (hy : y ∈ pat h T) :
    let L := 2*T+1
    ∑ j ∈ freq h L, chi L j x * Dp.e (-arg L j y) =
      if x = y then ((L^h:ℕ):ℂ) else 0 := by
  intro L
  have he (j) : chi L j x * Dp.e (-arg L j y) =
      ∏ i, Dp.e ((j i:ℝ)/L * ((x i:ℝ)-y i)) := by
    rw [chi,← Dp.e_add',← e_sum,arg,arg,← sub_eq_add_neg,← sum_sub_distrib]
    simp only [mul_sub]
  simp only [he,freq,cube,grid,← prod_univ_sum (fun _ : Fin h => range L)
    (fun i j => Dp.e ((j:ℝ)/L * ((x i:ℝ)-y i)))]
  have ht (i) : ∑ j ∈ range L, Dp.e ((j:ℝ)/L * ((x i:ℝ)-y i)) =
      if x i = y i then (L:ℂ) else 0 := by
    have := mem_Icc.mp (mem.mp hx i)
    have := mem_Icc.mp (mem.mp hy i)
    exact finite_orth (by omega) (by omega) (by omega)
  simp only [ht]
  split
  · next e => simp [e]
  · next e =>
    obtain ⟨i,h⟩ := not_forall.mp (mt funext e)
    exact prod_eq_zero (mem_univ i) (ite_eq_right h)

end CheckDD
