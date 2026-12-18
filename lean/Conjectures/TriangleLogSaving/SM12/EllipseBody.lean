import Conjectures.TriangleLogSaving.SM12.RealDefs

open Complex Finset
open scoped ComplexConjugate

noncomputable section
namespace Mesh12

def amp (p : ℕ) : ℝ := Real.exp (-Real.log p/2)

def drift (G : ℂ → ℂ) (z : ℂ) (p : ℕ) : ℝ := z.im * Real.log p - (SM23.th G z).im

private def angle (G : ℂ → ℂ) (z : ℂ) (p : ℕ) : ℝ := (SM23.th G z).re - z.re*Real.log p

def ellipseA (G : ℂ → ℂ) (z : ℂ) (p : ℕ) : ℝ := (2 * amp p) * Real.cosh (drift G z p)

def ellipseB (G : ℂ → ℂ) (z : ℂ) (p : ℕ) : ℝ := (2 * amp p) * Real.sinh (drift G z p)

private def spectral (G : ℂ → ℂ) (z : ℂ) (p : ℕ) (u : ℝ) : ℂ :=
  exp (I * SM23.th G z) * (e (2*Real.pi*u) * (p:ℂ)^(-1/2-I*z)) +
  exp (-I * SM23.th G z) * star (e (2*Real.pi*u) * (p:ℂ)^(-1/2-I*(star z)))

theorem amp_pos (p : ℕ) : 0 < amp p := Real.exp_pos _

theorem amp_anti {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) : amp q ≤ amp p := by
  apply Real.exp_le_exp.mpr
  have h := Real.log_le_log (by exact_mod_cast hp : 0 < (p:ℝ)) (by exact_mod_cast hpq : (p:ℝ) ≤ q)
  linarith

private theorem spectral_eq (G : ℂ → ℂ) (z : ℂ) {p : ℕ} (hp : 0 < p) (u : ℝ) :
    spectral G z p u =
      ((ellipseA G z p * Real.cos (2*Real.pi*u + angle G z p):ℝ):ℂ) +
      ((ellipseB G z p * Real.sin (2*Real.pi*u + angle G z p):ℝ):ℂ)*I := by
  let L := Real.log p
  let V := drift G z p
  let f := 2*Real.pi*u + angle G z p
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hL : Complex.log (p:ℂ) = (L:ℂ) := Complex.natCast_log.symm
  have h₁ : I * SM23.th G z + (I * ((2*Real.pi*u:ℝ):ℂ) + (L:ℂ)*(-1/2-I*z)) =
      ((-L/2+V:ℝ):ℂ) + (f:ℂ)*I := by
    apply Complex.ext <;> simp [V, f, L, drift, angle] <;> ring
  have h₂ : -I * SM23.th G z + (starRingEnd ℂ)
      (I * ((2*Real.pi*u:ℝ):ℂ) + (L:ℂ)*(-1/2-I*(star z))) =
      ((-L/2-V:ℝ):ℂ) - (f:ℂ)*I := by
    have hm : (starRingEnd ℂ) ((L:ℂ) * (-1/2-I*(star z))) = (L:ℂ)*(-1/2+I*z) := by
      change (starRingEnd ℂ) ((L:ℂ) * (-1/2-I*((starRingEnd ℂ) z))) = _
      simp [map_div₀, map_ofNat]
    rw [map_add, hm]
    have hi : (starRingEnd ℂ) (I * ((2*Real.pi*u:ℝ):ℂ)) = -I * ((2*Real.pi*u:ℝ):ℂ) := by simp [map_ofNat]
    rw [hi]
    apply Complex.ext <;> simp [V, f, L, drift, angle] <;> ring
  unfold spectral e
  rw [Complex.cpow_def_of_ne_zero hp', Complex.cpow_def_of_ne_zero hp', hL]
  simp only [← Complex.exp_add]
  change exp _ + exp (-I * SM23.th G z) * (starRingEnd ℂ) (exp _) = _
  rw [← Complex.exp_conj, ← Complex.exp_add, h₁, h₂]
  rw [show ((-L/2-V:ℝ):ℂ) - (f:ℂ)*I = ((-L/2-V:ℝ):ℂ) + ((-f:ℝ):ℂ)*I by push_cast; ring]
  rw [Complex.exp_add_mul_I, Complex.exp_add_mul_I]
  rw [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  simp only [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hE₁ : Real.exp (-L/2+V) = Real.exp (-L/2) * Real.exp V := Real.exp_add _ _
  have hE₂ : Real.exp (-L/2-V) = Real.exp (-L/2) * Real.exp (-V) := by rw [sub_eq_add_neg, Real.exp_add]
  rw [hE₁, hE₂]
  unfold ellipseA ellipseB amp
  change _ = (((2*Real.exp (-L/2))*Real.cosh V * Real.cos f:ℝ):ℂ) +
    (((2*Real.exp (-L/2))*Real.sinh V * Real.sin f:ℝ):ℂ)*I
  rw [Real.cosh_eq, Real.sinh_eq]
  push_cast
  ring

private theorem prime_phase (K : ℕ) (p : Fin (K+1)) (hp : p.val.Prime)
    (hK : K < p.val^2) (x : Fin (K+1) → ℝ) :
    (∑ q : Fin (K+1),
      (p.val.factorization q.val:ℝ)*(if K < q.val^2 then 2*Real.pi*x q else 0)) =
    2*Real.pi*x p := by
  classical
  rw [Finset.sum_eq_single p]
  · simp [hp.factorization_self,hK]
  · intro q hq hne
    have hne' : q.val ≠ p.val := fun h => hne (Fin.ext h)
    have hz : p.val.factorization q.val = 0 := by rw [hp.factorization, Finsupp.single_eq_of_ne hne']
    simp [hz]
  · simp

private theorem unselected_update {K n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ K)
    (p : Fin (K+1)) (hp : K < 2*p.val) (hne : n ≠ p.val)
    (x : Fin (K+1) → ℝ) (u : ℝ) :
    (∑ q : Fin (K+1), (n.factorization q.val:ℝ) *
      (if K < q.val^2 then 2*Real.pi*Function.update x p u q else 0)) =
    ∑ q : Fin (K+1), (n.factorization q.val:ℝ) * (if K < q.val^2 then 2*Real.pi*x q else 0) := by
  have hd : ¬ p.val ∣ n := by
    rintro ⟨m, hm⟩
    have hm₁ : 1 ≤ m := by
      by_contra! h
      have h0 : m = 0 := by omega
      simp [h0] at hm
      omega
    have hm₂ : m ≠ 1 := by
      rintro rfl
      exact hne (by simpa using hm)
    have hmn : 2*p.val ≤ n := by
      rw [hm, mul_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  refine sum_congr rfl fun q hq => ?_
  by_cases h : q = p
  · subst q
    simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · rw [Function.update_of_ne h]

private def Dterm (K n : ℕ) (x : Fin (K+1) → ℝ) (z : ℂ) : ℂ :=
  e (∑ p : Fin (K+1), (n.factorization p.val:ℝ)*(if K < p.val^2 then 2*Real.pi*x p else 0)) *
    (n:ℂ)^(-1/2-I*z)

private def sumTerm (G : ℂ → ℂ) (K n : ℕ) (z : ℂ) (x : Fin (K+1) → ℝ) : ℂ :=
  exp (I * SM23.th G z) * Dterm K n x z +
  exp (-I * SM23.th G z) * star (Dterm K n x (star z))

private theorem sumTerm_cont (G : ℂ → ℂ) (K n : ℕ) (z : ℂ) :
    Continuous (sumTerm G K n z) := by
  have hphase : Continuous (fun x : Fin (K+1) → ℝ =>
      ∑ p : Fin (K+1), (n.factorization p.val:ℝ) *
        (if K < p.val^2 then 2*Real.pi*x p else 0)) := by
    apply continuous_finsetSum
    intro p _
    by_cases h : K < p.val^2
    · simp only [ite_eq_left h]; fun_prop
    · simpa [h] using (continuous_const : Continuous (fun _ : Fin (K+1) → ℝ => (0:ℝ)))
  unfold sumTerm Dterm e
  fun_prop

private theorem Y_group (G : ℂ → ℂ) (K : ℕ) (z : ℂ) (x : Fin (K+1) → ℝ) :
    Y G K x z = SM23.Rr K z + ∑ n ∈ Icc 1 K, sumTerm G K n z x := by
  simp only [Y, F, sumTerm, Dterm, star_sum, Finset.sum_add_distrib, Finset.mul_sum]
  ring

set_option maxHeartbeats 800000 in
theorem ellipses_of_basis (K : ℕ)
    (G : ℂ → ℂ) (z : ℂ) (c : ℝ) (s : Fin 14 ↪ Fin (K+1))
    (hs : ∀ j, (s j).val.Prime ∧ K < 2*(s j).val)
    (ha : ∀ j, c ≤ ellipseA G z (s j).val ∧ c*|z.im| ≤ |ellipseB G z (s j).val|) :
    Ellipses c z.im (fun x => Y G K x z) := by
  classical
  let p : Fin 14 ↪ ℕ := s.trans ⟨Fin.val, Fin.val_injective⟩
  let P := univ.map p
  let J := (Icc 1 K).filter (· ∉ P)
  have hm (j : Fin 14) : p j ∈ Icc 1 K :=
    Finset.mem_Icc.mpr ⟨(hs j).1.pos, by have h := (s j).isLt; change p j < K+1 at h; omega⟩
  have hP : P ⊆ Icc 1 K := by
    intro n hn
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hn
    exact hm j
  have hfilter : (Icc 1 K).filter (· ∈ P) = P := by
    ext n
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hP h,h⟩⟩
  let H (x : Fin (K+1) → ℝ) := SM23.Rr K z + ∑ n ∈ J, sumTerm G K n z x
  have hC : Continuous H := continuous_const.add (continuous_finsetSum _ fun n _ => sumTerm_cont G K n z)
  refine ⟨s, fun j => ellipseA G z (p j), fun j => ellipseB G z (p j),
    fun j => angle G z (p j), H, hC, ?_, ha, ?_⟩
  · intro x j u
    change SM23.Rr K z + (∑ n ∈ J, sumTerm G K n z (Function.update x (s j) u)) =
      SM23.Rr K z + ∑ n ∈ J, sumTerm G K n z x
    apply congrArg ((SM23.Rr K z) + ·)
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hn, hn'⟩ := mem_filter.mp hn
    have hn'' : n ≠ p j := by
      rintro rfl
      exact hn' (mem_map.mpr ⟨j, mem_univ _, rfl⟩)
    have he := unselected_update (mem_Icc.mp hn).1 (mem_Icc.mp hn).2 (s j) (hs j).2 hn'' x u
    simp only [sumTerm, Dterm, he]
  · intro x
    change Y G K x z = _
    rw [Y_group]
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := Icc 1 K) (p := (· ∈ P))
      (f := fun n => sumTerm G K n z x)
    rw [hfilter] at hsplit
    rw [← hsplit]
    unfold H
    have hsum : (∑ n ∈ P, sumTerm G K n z x) = ∑ j : Fin 14,
        (((ellipseA G z (p j) * Real.cos (2*Real.pi*x (s j)+angle G z (p j)):ℝ):ℂ) +
          ((ellipseB G z (p j) * Real.sin (2*Real.pi*x (s j)+angle G z (p j)):ℝ):ℂ)*I) := by
      rw [show P = univ.map p from rfl, sum_map]
      refine sum_congr rfl fun j _ => ?_
      have hp2 : K < (s j).val^2 := by
        have h := Nat.mul_le_mul_left (s j).val (hs j).1.two_le
        rw [mul_comm, ← sq] at h
        exact (hs j).2.trans_le h
      unfold sumTerm Dterm
      rw [show p j = (s j).val from rfl, prime_phase K (s j) (hs j).1 hp2 x]
      exact spectral_eq G z (hs j).1.pos (x (s j))
    rw [hsum]
    abel

end Mesh12
