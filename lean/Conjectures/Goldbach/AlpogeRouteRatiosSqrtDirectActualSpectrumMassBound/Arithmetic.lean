import Conjectures.Goldbach.AlpogeRouteRatiosPrimitiveProjectionDeletedPrimes
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Selector
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmetic
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFinitePrimitiveConductorActualBudget.Support

/- The divisor projection uses DeletedPrimeProjection.assembled (02e7fd2c).
The integer selector uses GouExactSelector.exact_pair_selector and tsum_add_eq. -/
namespace DirectActualMass
open ArithmeticFunction DeletedPrimeProjection Finset
open scoped Classical
noncomputable section

def sinc (x : ℝ) := if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
def sel (x : ℝ) := Real.exp (20*(1-x))*(sinc x)^2
def amp (N : ℕ) (p : ℕ×ℕ) :=
  Real.sqrt ((p.1:ℝ)/N * ((p.2:ℝ)/N)) * vonMangoldt p.1 * vonMangoldt p.2
def wt (N : ℕ) (p : ℕ×ℕ) := amp N p * sel (((p.1:ℝ)+p.2)/N)
def diag (N : ℕ) (p : ℕ×ℕ) := if p.1+p.2=N then amp N p else 0
def excess (N : ℕ) (p : ℕ×ℕ) :=
  if (p.1*p.2).Coprime N ∨ ¬strip N (p.1*p.2) ∣ p.1+p.2 then 0 else
    ((strip N (p.1*p.2)).totient:ℝ)/(N.totient:ℝ) *
      Real.sqrt ((p.1:ℝ)/N * ((p.2:ℝ)/N)) * sel (((p.1:ℝ)+p.2)/N) *
        vonMangoldt p.1 * vonMangoldt p.2
def c (q : ℕ) (p : ℕ×ℕ) := K q p.1 p.2
def coeff (N q : ℕ) (p : ℕ×ℕ) := (wt N p:ℂ)*c q p

lemma sel_eq (x : ℝ) : sel x = GouExactSelector.select x := by
  by_cases h : x=1
  · simp [sel,sinc,GouExactSelector.select,h]
  · simp [sel,sinc,GouExactSelector.select,h,Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr h))]

lemma amp_nonneg (N : ℕ) (p : ℕ×ℕ) : 0 ≤ amp N p :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) vonMangoldt_nonneg) vonMangoldt_nonneg

lemma one_c (p : ℕ×ℕ) : c 1 p = 1 := by
  have hp (χ : DirichletCharacter ℂ 1) : χ.IsPrimitive := Nat.dvd_one.mp χ.conductor_dvd_level
  have h (χ : DirichletCharacter ℂ 1) (x : ZMod 1) : χ x = 1 := by
    rw [Subsingleton.elim x 1,map_one]
  simp [c,K,hp,h,← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

lemma two_c (p : ℕ×ℕ) : c 2 p = 0 := by
  have h (χ : DirichletCharacter ℂ 2) : ¬χ.IsPrimitive :=
    FiniteActualBudget.imprimitive_of_equal_totient (d:=1) (by decide) (by decide) (by decide) χ
  simp [c,K,h]

lemma upper_point {N : ℕ} (hN : 0<N) (p : ℕ×ℕ) :
    (∑ q ∈ N.divisors, coeff N q p).re ≤ (N.totient:ℝ)*(diag N p+excess N p) := by
  obtain ⟨m,n⟩ := p
  let D := strip N (m*n)
  have hφ : (N.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr hN).ne'
  simp only [coeff,c,← Finset.mul_sum,assembled N hN]
  by_cases hc : (m*n).Coprime N
  · have hD : strip N (m*n)=N := Nat.dvd_antisymm (strip_dvd hN.ne' _) (dvd_strip hN.ne' dvd_rfl hc)
    have hsel := GouExactSelector.exact_pair_selector (m:=m) (n:=n) hN (fun i j => amp N (i,j))
    rw [← sel_eq, Nat.cast_add] at hsel
    have hex : excess N (m,n)=0 := if_pos (Or.inl hc)
    rw [hex,add_zero,hD]
    by_cases hd : N ∣ m+n
    · rw [if_pos hd] at hsel ⊢
      change wt N (m,n) = diag N (m,n) at hsel
      simp only [← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re,hsel]
      exact le_of_eq (mul_comm _ _)
    · rw [if_neg hd] at hsel ⊢
      change 0 = diag N (m,n) at hsel
      rw [← hsel,mul_zero,mul_zero,Complex.zero_re]
  · have hdg : 0≤diag N (m,n) := by unfold diag; split_ifs <;> simp [amp_nonneg]
    have hh : (N.totient:ℝ)*excess N (m,n) ≤ (N.totient:ℝ)*(diag N (m,n)+excess N (m,n)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hdg) (Nat.cast_nonneg _)
    refine le_trans (le_of_eq ?_) hh
    by_cases hd : strip N (m*n) ∣ m+n
    · simp only [excess,hc,hd,not_true_eq_false,or_self,ite_false,ite_true,← Complex.ofReal_natCast,
        ← Complex.ofReal_mul,Complex.ofReal_re,wt,amp]
      field_simp
    · simp [hd,excess,hc]

lemma diag_sum (N : ℕ) :
    Summable (diag N) ∧ (∑' p : ℕ×ℕ, diag N p) =
      ∑ m ∈ Finset.range (N+1), amp N (m,N-m) := by
  have hs : Summable (diag N) := summable_of_ne_finset_zero (s:=(range (N+1)) ×ˢ (range (N+1))) (by
    rintro ⟨m,n⟩ hn
    change (if m+n=N then _ else _) = _
    apply if_neg
    simp only [mem_product,mem_range] at hn
    omega)
  exact ⟨hs,hs.tsum_prod.trans (GouExactSelector.tsum_add_eq N (fun i j => amp N (i,j)))⟩

lemma amp_normalize {N : ℕ} (hN : 0<N) (p : ℕ×ℕ) :
    amp N p = (Real.sqrt (p.1:ℝ)*vonMangoldt p.1)*(Real.sqrt (p.2:ℝ)*vonMangoldt p.2)/(N:ℝ) := by
  have h : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  unfold amp
  rw [show (p.1:ℝ)/N * ((p.2:ℝ)/N) = ((p.1:ℝ)*p.2)/(N:ℝ)^2 by ring,
    Real.sqrt_div (by positivity),Real.sqrt_sq h,Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

end
end DirectActualMass
