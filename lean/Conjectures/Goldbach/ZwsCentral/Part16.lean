import Conjectures.Goldbach.ZwsCentral.Part09
import Conjectures.Goldbach.ZwsCentral.Part13
import Conjectures.Goldbach.ZwsCentral.Part14
import Conjectures.Goldbach.ZwsCentral.Part15
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Harmonic.Bounds

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

-- DivisorBlock.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset DirichletCharacter
open scoped Classical

def liouvilleCoeff (N h n : ℕ) : ℂ :=
  if n.Coprime (N*h) then (ArithmeticFunction.liouville n : ℂ) else 0

theorem liouvilleCoeff_bound (N h n : ℕ) : ‖liouvilleCoeff N h n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [liouvilleCoeff, hn]
  simp [liouvilleCoeff, ArithmeticFunction.liouville_apply hn, norm_pow, apply_ite norm]
  split <;> norm_num

theorem quotient_twisted {r : ℕ} (N h : ℕ) (s : Finset ℕ) (χ : DirichletCharacter ℂ r) :
    primitiveQuotient N h s χ = twisted s (liouvilleCoeff N h) χ := by
  simp [primitiveQuotient, sum_filter, twisted, liouvilleCoeff, ite_mul]

def primitiveMoment (N h i j r : ℕ) : ℝ :=
  ∑ χ ∈ primitiveChars r, ‖primitiveQuotient N h (Ico i j) χ‖^2

theorem primitiveMoment_nonneg (N h i j r : ℕ) : 0 ≤ primitiveMoment N h i j r :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem primitiveMoment_bound (T : Finset ℕ+) {P M : ℕ} (hP : 0 < P) (hM : 0 < M)
    (hT : ∀ r ∈ T, (r:ℕ) ≤ P) (N h : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M+1) :
    (∑ r ∈ T, ((r:ℕ):ℝ) / (r:ℕ).totient * primitiveMoment N h i j r) ≤
      ((P:ℝ)^2 + 4*Real.pi*M) * ((j:ℝ) - i) := by
  simp only [primitiveMoment, quotient_twisted]
  refine (multiplicative hP hT (Ico i j) (liouvilleCoeff N h) hM
    (fun n hn => by have := mem_Ico.mp hn; omega)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _ ∈ Ico i j, (1:ℝ) := sum_le_sum fun n _ =>
      by simpa using pow_le_pow_left₀ (norm_nonneg _) (liouvilleCoeff_bound N h n) 2
    _ = _ := by simp [Nat.cast_sub hij]

abbrev DivisorPair := Σ q : ℕ+, {r // r ∈ (q:ℕ).divisors}

def splitPair (p : DivisorPair) : ℕ × ℕ+ :=
  ((p.1:ℕ) / p.2.val, ⟨p.2.val, Nat.pos_of_mem_divisors p.2.property⟩)

theorem recover_pair (p : DivisorPair) :
    ((splitPair p).2:ℕ) * (splitPair p).1 = (p.1:ℕ) :=
  Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors p.2.property)

theorem splitPair_injective : Function.Injective splitPair := by
  intro p p' he
  have hq : p.1 = p'.1 := PNat.coe_injective (by
    rw [← recover_pair p, ← recover_pair p', he])
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := p'
  change a = c at hq
  subst c
  have hd : b.val = d.val := congrArg (fun z : ℕ × ℕ+ => (z.2:ℕ)) he
  exact congrArg (Sigma.mk a) (Subtype.ext hd)

def levelPairs (Q T : Finset ℕ+) : Finset DivisorPair :=
  Q.sigma (fun q => (q:ℕ).divisors.attach.filter (fun d =>
    d.val ∈ T.image (fun r : ℕ+ => (r:ℕ))))

def coeffWeight (D q : ℕ) : ℝ := (1 + (D:ℝ)/q)/q.totient

def pairCost (N D i j : ℕ) (p : DivisorPair) : ℝ :=
  coeffWeight D p.1 * primitiveMoment N ((p.1:ℕ)/p.2.val) i j p.2.val

theorem sum_pairCost (Q T : Finset ℕ+) (N D i j : ℕ) :
    (∑ q ∈ Q, coeffWeight D q * blockMoment q N (T.image (fun r : ℕ+ => (r:ℕ))) i j) =
    ∑ p ∈ levelPairs Q T, pairCost N D i j p := by
  rw [levelPairs, sum_sigma]
  apply sum_congr rfl
  intro q _
  unfold blockMoment
  rw [← sum_filter, mul_sum]
  rfl

theorem splitPair_maps {Q T : Finset ℕ+} {p : DivisorPair} (hp : p ∈ levelPairs Q T) :
    (splitPair p).2 ∈ T := by
  obtain ⟨r,hr,he⟩ := mem_image.mp (mem_filter.mp (mem_sigma.mp hp).2).2
  have he' : r = (splitPair p).2 := PNat.coe_injective he
  rwa [← he']

theorem splitPair_bound {Q T : Finset ℕ+} {p : DivisorPair} (hp : p ∈ levelPairs Q T)
    {D : ℕ} {A R : ℝ} (hA : 0 ≤ A) (hR : 0 < R)
    (hQ : ∀ q ∈ Q, 1+(D:ℝ)/(q:ℕ) ≤ A) (hT : ∀ r ∈ T, R ≤ (r:ℕ)) :
    coeffWeight D p.1 ≤ (A / R) * (1 / ((splitPair p).1.totient:ℝ)) *
        (((splitPair p).2:ℕ):ℝ) / ((splitPair p).2:ℕ).totient := by
  let r := ((splitPair p).2:ℕ)
  let h := (splitPair p).1
  have he : r*h = (p.1:ℕ) := recover_pair p
  have hr : 0 < r := (splitPair p).2.pos
  have hh : 0 < h := Nat.pos_of_ne_zero fun e =>
    (p.1.pos.ne' (by rw [← he, e, mul_zero]))
  have hφ : 0 < (r.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
  have hψ : 0 < (h.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
  have ht : (r.totient:ℝ) * h.totient ≤ ((p.1:ℕ).totient:ℝ) := by
    exact_mod_cast (he ▸ Nat.totient_super_multiplicative r h :
      r.totient * h.totient ≤ (p.1:ℕ).totient)
  have hm : R ≤ (r:ℝ) := hT _ (splitPair_maps hp)
  calc
    _ ≤ A / ((r.totient:ℝ) * h.totient) :=
      div_le_div₀ hA (hQ _ (mem_sigma.mp hp).1) (by positivity) ht
    _ ≤ A / ((r.totient:ℝ) * h.totient) * ((r:ℝ)/R) :=
      le_mul_of_one_le_right (by positivity) ((one_le_div hR).mpr hm)
    _ = _ := by
      change _ = A / R * (1 / (h.totient:ℝ)) * r / r.totient
      ring

theorem modulus_block (Q T : Finset ℕ+) (H : Finset ℕ)
    {N D P M : ℕ} {A R : ℝ} (hA : 0 ≤ A) (hR : 0 < R)
    (hP : 0 < P) (hM : 0 < M)
    (hQ : ∀ q ∈ Q, 1+(D:ℝ)/(q:ℕ) ≤ A)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ)) (hT' : ∀ r ∈ T, (r:ℕ) ≤ P)
    (hH : ∀ q ∈ Q, ∀ r ∈ T, (r:ℕ) ∣ (q:ℕ) → (q:ℕ)/(r:ℕ) ∈ H)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M+1) :
    (∑ q ∈ Q, coeffWeight D q * blockMoment q N (T.image (fun r : ℕ+ => (r:ℕ))) i j) ≤
    (A / R) * (∑ h ∈ H, 1 / (h.totient:ℝ)) *
      ((P:ℝ)^2 + 4*Real.pi*M) * ((j:ℝ) - i) := by
  rw [sum_pairCost]
  let G (z : ℕ × ℕ+) :=
    (A / R) * (1/(z.1.totient:ℝ)) * ((((z.2:ℕ):ℝ) / (z.2:ℕ).totient) *
      primitiveMoment N z.1 i j z.2)
  calc
    _ ≤ ∑ z ∈ H ×ˢ T, G z := by
      apply sum_le_sum_of_injOn splitPair splitPair_injective.injOn
      · intro z hz
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
        have hrt := splitPair_maps hp
        exact mem_product.mpr ⟨hH p.1 (mem_sigma.mp hp).1 _ hrt
          (Nat.dvd_of_mem_divisors p.2.property), hrt⟩
      · intro p hp
        unfold pairCost G
        have he := mul_le_mul_of_nonneg_right (splitPair_bound hp hA hR hQ hT)
          (primitiveMoment_nonneg N (splitPair p).1 i j (splitPair p).2)
        apply le_trans he
        exact le_of_eq (by simp only [mul_assoc, mul_div_assoc])
      · intro z _ _
        unfold G
        exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (primitiveMoment_nonneg _ _ _ _ _))
    _ ≤ _ := by
      rw [sum_product, mul_sum, sum_mul, sum_mul]
      apply sum_le_sum
      intro h _
      dsimp only [G]
      rw [← mul_sum, mul_assoc (A / R * (1/(h.totient:ℝ)))]
      exact mul_le_mul_of_nonneg_left (primitiveMoment_bound T hP hM hT' N h hij hj)
        (by positivity)


theorem rectangle_moment (Q T : Finset ℕ+) (H : Finset ℕ) (N D k : ℕ)
    (m n : ℕ+ → ℕ → ℕ)
    {P : ℕ} {A R : ℝ} (hA : 0 ≤ A) (hR : 0 < R) (hP : 0 < P)
    (hQ : ∀ q ∈ Q, 1+(D:ℝ)/(q:ℕ) ≤ A)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ)) (hT' : ∀ r ∈ T, (r:ℕ) ≤ P)
    (hH : ∀ q ∈ Q, ∀ r ∈ T, (r:ℕ) ∣ (q:ℕ) → (q:ℕ)/(r:ℕ) ∈ H)
    (hm : ∀ q ∈ Q, ∀ d ∈ Ico D (2*D), d.Coprime (q:ℕ) →
      1 ≤ m q d ∧ m q d ≤ n q d ∧ n q d ≤ 1+2^k) :
    (∑ q ∈ Q, ∑ d ∈ Ico D (2*D) with d.Coprime (q:ℕ),
        ‖blockKernel q N (T.image (fun r : ℕ+ => (r:ℕ))) d (m q d) (n q d)‖^2) ≤
    4*((k:ℝ)+1)^2 * ((A / R) * (∑ h ∈ H, 1 / (h.totient:ℝ)) *
      ((P:ℝ)^2 + 4*Real.pi*2^k)) * 2^k := by
  let C := T.image (fun r : ℕ+ => (r:ℕ))
  let S := Q.sigma (fun q => (Ico D (2*D)).filter fun d : ℕ => d.Coprime (q:ℕ))
  let F (x : Σ _ : ℕ+, ℕ) := blockKernel x.1 N C x.2
  let cost := (A / R) * (∑ h ∈ H, 1 / (h.totient:ℝ)) *
      ((P:ℝ)^2 + 4*Real.pi*2^k)
  have hf : ∀ x ∈ S, Consecutive (F x) := fun _ _ _ _ _ h₁ h₂ =>
    divisor_additive _ _ _ h₁ h₂
  have ht : ∀ x ∈ S, 1 ≤ m x.1 x.2 ∧ m x.1 x.2 ≤ n x.1 x.2 ∧ n x.1 x.2 ≤ 1+2^k := by
    intro x hx
    obtain ⟨hq,hd⟩ := mem_sigma.mp hx
    exact hm _ hq _ (mem_filter.mp hd).1 (mem_filter.mp hd).2
  have hc : ∀ i j, 1 ≤ i → i < j → j ≤ 1+2^k →
      ∑ x ∈ S, energy (F x) i j ≤ cost * ((j:ℝ)-i) := by
    intro i j _ hij hj
    have hb := modulus_block Q T H (N:=N) hA hR hP (M:=2^k)
      (by positivity) hQ hT hT' hH hij.le (by omega)
    push_cast at hb
    unfold S
    rw [sum_sigma]
    exact (sum_le_sum (fun q (_ : q ∈ Q) => dParseval_quotient (q:=(q:ℕ)) N D
      (Ico i j) C)).trans hb
  have h := tree_consolidation S F hf k 1 (fun x => m x.1 x.2) (fun x => n x.1 x.2) ht cost hc
  unfold S at h
  rw [sum_sigma] at h
  exact h

end SpectralChen.LargeSieve
end
end

-- DivisorTotient.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset

theorem totient_card_lower (n : ℕ) : n ≤ n.divisors.card * n.totient := by
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _ ∈ n.divisors, n.totient := by
      refine sum_le_sum fun d hd => Nat.le_of_dvd ?_ (Nat.totient_dvd_of_dvd
        (Nat.dvd_of_mem_divisors hd))
      exact Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
    _ = _ := by simp

theorem totient_majorant {n : ℕ} (hn : 0 < n) :
    1 / (n.totient:ℝ) ≤
    ∑ x ∈ n.divisorsAntidiagonal, (x.1:ℝ)⁻¹ * (x.2:ℝ)⁻¹ := by
  have ht : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  calc
    _ ≤ (n.divisors.card:ℝ) / n := by
      rw [div_le_div_iff₀ ht (by positivity), one_mul]
      exact_mod_cast totient_card_lower n
    _ = ∑ _ ∈ n.divisors, (n:ℝ)⁻¹ := by simp [div_eq_mul_inv]
    _ = _ := by
      rw [Nat.sum_divisorsAntidiagonal (fun a b => (a:ℝ)⁻¹ * (b:ℝ)⁻¹)]
      apply sum_congr rfl
      intro d hd
      rw [← mul_inv, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]

theorem totient_harmonic (H : ℕ) :
    (∑ n ∈ Icc 1 H, 1 / (n.totient:ℝ)) ≤ (1 + Real.log H)^2 := by
  have hd : Set.PairwiseDisjoint (↑(Icc 1 H) : Set ℕ) Nat.divisorsAntidiagonal := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro x hx hy
    exact hab ((Nat.mem_divisorsAntidiagonal.mp hx).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hy).1)
  have hmem : ∀ {n d : ℕ}, n ∈ Icc 1 H → d ∈ n.divisors → d ∈ Icc 1 H := by
    intro n d hn hd'
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd',
      (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_divisors hd')).trans
      (mem_Icc.mp hn).2⟩
  calc
    _ ≤ ∑ n ∈ Icc 1 H, ∑ x ∈ n.divisorsAntidiagonal, (x.1:ℝ)⁻¹ * (x.2:ℝ)⁻¹ :=
      sum_le_sum fun _ hn => totient_majorant (mem_Icc.mp hn).1
    _ ≤ ∑ x ∈ (Icc 1 H) ×ˢ (Icc 1 H), (x.1:ℝ)⁻¹ * (x.2:ℝ)⁻¹ := by
      rw [← sum_biUnion hd]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro x hx
      obtain ⟨n,hn,hd'⟩ := mem_biUnion.mp hx
      exact mem_product.mpr ⟨hmem hn (Nat.fst_mem_divisors_of_mem_antidiagonal hd'),
        hmem hn (Nat.snd_mem_divisors_of_mem_antidiagonal hd')⟩
    _ = (∑ n ∈ Icc 1 H, (n:ℝ)⁻¹)^2 := by rw [sum_product, sq, sum_mul_sum]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log H


theorem rectangle_explicit (Q T : Finset ℕ+) (N D k : ℕ)
    (m n : ℕ+ → ℕ → ℕ) {Y R X : ℝ}
    (hY : 0 < Y) (hR : 1 ≤ R) (hX : (2:ℝ)^k ≤ 2*X)
    (hQ : ∀ q ∈ Q, Y ≤ (q:ℕ) ∧ ((q:ℕ):ℝ) ≤ 2*Y)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ) ∧ ((r:ℕ):ℝ) ≤ 2*R)
    (hm : ∀ q ∈ Q, ∀ d ∈ Ico D (2*D), d.Coprime (q:ℕ) →
      1 ≤ m q d ∧ m q d ≤ n q d ∧ n q d ≤ 1+2^k) :
    (∑ q ∈ Q, ∑ d ∈ Ico D (2*D) with d.Coprime (q:ℕ),
        ‖blockKernel q N (T.image (fun r : ℕ+ => (r:ℕ))) d (m q d) (n q d)‖^2) ≤
    64*Real.pi*((k:ℝ)+1)^2 * (1+Real.log ↑⌊2*Y/R⌋₊)^2 *
      ((1+D/Y)/R) * (X+R^2) * X := by
  have hr : 0 < R := by linarith
  have hx : 0 < X := by linarith [show 0 < (2:ℝ)^k by positivity]
  have hp : 0 < ⌊2*R⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hq : ∀ q ∈ Q, 1+(D:ℝ)/(q:ℕ) ≤ 1+(D:ℝ)/Y := by
    intro q h
    exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) hY (hQ q h).1) _
  have hh : ∀ q ∈ Q, ∀ r ∈ T, (r:ℕ) ∣ (q:ℕ) →
      (q:ℕ)/(r:ℕ) ∈ Icc 1 ⌊2*Y/R⌋₊ := by
    intro q hq' r hr' hd
    have he := Nat.div_mul_cancel hd
    refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd q.pos hd) r.pos,
      Nat.le_floor ((le_div_iff₀ hr).mpr ?_)⟩
    calc
      _ ≤ (((q:ℕ)/(r:ℕ):ℕ):ℝ) * (r:ℕ) :=
        mul_le_mul_of_nonneg_left (hT _ hr').1 (by positivity)
      _ ≤ _ := by rw [← Nat.cast_mul, he]; exact (hQ _ hq').2
  have hg : (↑⌊2*R⌋₊:ℝ)^2 + 4*Real.pi*2^k ≤ 8*Real.pi*(X+R^2) := by
    have hb := pow_le_pow_left₀ (by positivity) (Nat.floor_le (show 0 ≤ 2*R by positivity)) 2
    have hc := mul_le_mul_of_nonneg_left hX (show 0 ≤ 4*Real.pi by positivity)
    nlinarith [mul_le_mul_of_nonneg_right Real.two_le_pi (sq_nonneg R)]
  refine (rectangle_moment Q T _ N D k m n (by positivity) hr hp hq
    (fun r h => (hT r h).1) (fun r h => Nat.le_floor (hT r h).2) hh hm).trans ?_
  calc
    _ ≤ 4*((k:ℝ)+1)^2 * (((1+(D:ℝ)/Y)/R) * (1+Real.log ↑⌊2*Y/R⌋₊)^2 *
        (8*Real.pi*(X+R^2))) * (2*X) := by
      gcongr
      exact totient_harmonic _
    _ = _ := by ring

theorem norm_bilinear_sq {α : Type*} (s : Finset α) (a b : α → ℂ) :
    ‖∑ x ∈ s, a x * b x‖^2 ≤ (∑ x ∈ s, ‖a x‖^2) * (∑ x ∈ s, ‖b x‖^2) := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem last_block_scaling {D X Y R : ℝ} (hD : 0 < D) (hX : 0 < X) (hY : 0 < Y)
    (hR : 0 < R) (W Z : ℝ) :
    W*Y*D * (Z*((1+D/Y)/R)*(X+R^2)*X) =
      W*Z*(D*X)^2*((1+Y/D)*(1/R+R/X)) := by
  field_simp
  ring


theorem last_block (Q T : Finset ℕ+) (N D k : ℕ)
    (m n : ℕ+ → ℕ → ℕ) (c : ℕ+ → ℕ → ℂ) {Y R X W : ℝ}
    (hD : 0 < D) (hY : 0 < Y) (hR : 1 ≤ R) (hX : (2:ℝ)^k ≤ 2*X)
    (hQ : ∀ q ∈ Q, Y ≤ (q:ℕ) ∧ ((q:ℕ):ℝ) ≤ 2*Y)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ) ∧ ((r:ℕ):ℝ) ≤ 2*R)
    (hm : ∀ q ∈ Q, ∀ d ∈ Ico D (2*D), d.Coprime (q:ℕ) →
      1 ≤ m q d ∧ m q d ≤ n q d ∧ n q d ≤ 1+2^k)
    (hc : (∑ q ∈ Q, ∑ d ∈ Ico D (2*D) with d.Coprime (q:ℕ),
      ‖c q d‖^2) ≤ W*Y*D) :
    ‖∑ q ∈ Q, ∑ d ∈ Ico D (2*D) with d.Coprime (q:ℕ),
      c q d * blockKernel q N (T.image (fun r : ℕ+ => (r:ℕ))) d (m q d) (n q d)‖^2 ≤
    W * (64*Real.pi*((k:ℝ)+1)^2 * (1+Real.log ↑⌊2*Y/R⌋₊)^2) *
      (D*X)^2 * ((1+Y/D)*(1/R+R/X)) := by
  let S := Q.sigma (fun q => (Ico D (2*D)).filter fun d : ℕ => d.Coprime (q:ℕ))
  let K (q : ℕ+) (d : ℕ) :=
    blockKernel q N (T.image (fun r : ℕ+ => (r:ℕ))) d (m q d) (n q d)
  have h := norm_bilinear_sq S (fun x => c x.1 x.2) (fun x => K x.1 x.2)
  simp only [S, sum_sigma] at h
  have hx : 0 < X := by linarith [show 0 < (2:ℝ)^k by positivity]
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hr : 0 < R := by linarith
  refine h.trans ?_
  rw [← last_block_scaling hd hx hY hr]
  exact mul_le_mul hc (rectangle_explicit Q T N D k m n hY hR hX hQ hT hm)
    (by positivity) ((by positivity : 0 ≤ ∑ q ∈ Q, ∑ d ∈ Ico D (2*D) with
      d.Coprime (q:ℕ), ‖c q d‖^2).trans hc)

open Real


theorem interior_four_terms {D X Y R B C : ℝ}
    (hD : 0 < D) (hX : D ≤ X) (_hY : 0 ≤ Y) (hR : 0 < R)
    (hB : 0 < B) (hC : 0 < C) (hlo : √X / B ≤ R)
    (hy : Y ≤ √(D*X) / C) (hr : R ≤ √(D*X) / C) :
    1/R ≤ B/√(√(D*X)) ∧ Y/(D*R) ≤ B/(C*√D) ∧
    R/X ≤ 1/C ∧ Y*R/(D*X) ≤ 1/C^2 := by
  have hx := hD.trans_le hX
  have hu : √(D*X) ≤ X := (sqrt_le_iff.mpr
    ⟨hx.le, by rw [sq]; exact mul_le_mul_of_nonneg_right hX hx.le⟩)
  have ht : √X ≤ R*B := (div_le_iff₀ hB).mp hlo
  have hy' : Y*C ≤ √(D*X) := (le_div_iff₀ hC).mp hy
  have hr' : R*C ≤ √(D*X) := (le_div_iff₀ hC).mp hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hR (by positivity), one_mul, mul_comm B]
    exact (sqrt_le_sqrt hu).trans ht
  · rw [div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
    calc
      _ ≤ √(D*X) * √D := mul_le_mul_of_nonneg_right hy' (by positivity)
      _ = √X * D := by rw [sqrt_mul hD.le, mul_comm (√D), mul_assoc, mul_self_sqrt hD.le]
      _ ≤ R*B*D := mul_le_mul_of_nonneg_right ht hD.le
      _ = _ := by ring
  · rw [div_le_div_iff₀ hx hC, one_mul]
    exact hr'.trans hu
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, sq C,
      mul_mul_mul_comm Y R C C]
    exact (mul_le_mul hy' hr' (by positivity) (by positivity)).trans_eq
      (mul_self_sqrt (by positivity))

theorem interior_bound {D X Y R B C : ℝ}
    (hD : 0 < D) (hX : D ≤ X) (hY : 0 ≤ Y) (hR : 0 < R)
    (hB : 0 < B) (hC : 0 < C) (hlo : √X / B ≤ R)
    (hy : Y ≤ √(D*X) / C) (hr : R ≤ √(D*X) / C) :
    (1+Y/D)*(1/R+R/X) ≤ B/√(√(D*X)) + B/(C*√D) + 1/C + 1/C^2 := by
  obtain ⟨a,b,c,d⟩ := interior_four_terms hD hX hY hR hB hC hlo hy hr
  calc
    _ = 1/R + Y/(D*R) + R/X + Y*R/(D*X) := by ring
    _ ≤ _ := add_le_add (add_le_add (add_le_add a b) c) d

end SpectralChen.LargeSieve
end
end

-- ShiftInterval.lean
section
noncomputable section
namespace SpectralChen.Matrix
open scoped Classical

def quotientInterval (N l : ℕ) := Finset.Ioc ((N-1)/(4*l)) (3*N/(4*l))

lemma count_Ioc {l u : ℕ} (h : l ≤ u) (q : ℕ) :
    count (Finset.Ioc l u) q = ((u/q : ℕ) : ℝ) - ((l/q : ℕ) : ℝ) := by
  have hs : Finset.Ioc l u = Finset.Ioc 0 u \ Finset.Ioc 0 l := by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_sdiff]
    omega
  have ht : (Finset.Ioc 0 l).filter (q ∣ ·) ⊆ (Finset.Ioc 0 u).filter (q ∣ ·) := by
    intro n hn
    simp only [Finset.mem_Ioc,Finset.mem_filter] at hn ⊢
    exact ⟨⟨hn.1.1,hn.1.2.trans h⟩,hn.2⟩
  have hx : ((Finset.Ioc 0 u \ Finset.Ioc 0 l).filter (q ∣ ·)) =
      (Finset.Ioc 0 u).filter (q ∣ ·) \ (Finset.Ioc 0 l).filter (q ∣ ·) := by
    ext m
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [count,hs,hx,Finset.card_sdiff_of_subset ht,Nat.cast_sub (Finset.card_le_card ht),
    Nat.Ioc_filter_dvd_card_eq_div,Nat.Ioc_filter_dvd_card_eq_div]

theorem quotient_count (N l d : ℕ) :
    count (quotientInterval N l) d = count (interval N) (l*d) := by
  have h : (N-1)/(4*l) ≤ (3*N)/(4*l) := Nat.div_le_div_right (by omega)
  rw [quotientInterval,count_Ioc h,raw_count,Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul,mul_assoc]

lemma translate_count (N v k : ℕ) :
    (∑ m ∈ interval N, if k ∣ m+v then (1:ℝ) else 0) =
      count (Finset.Ioc ((N-1)/4 + v) (3*N/4 + v)) k := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,count]
  congr 1
  refine Finset.card_bij' (fun m _ => m+v) (fun n _ => n-v) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, interval,Finset.mem_Ioc] at hm ⊢
    exact ⟨⟨by omega,by omega⟩,hm.2⟩
  · intro n hn
    simp only [Finset.mem_filter,interval,Finset.mem_Ioc] at hn ⊢
    rw [Nat.sub_add_cancel (by omega : v ≤ n)]
    exact ⟨⟨by omega,by omega⟩,hn.2⟩
  · exact fun m _ => Nat.add_sub_cancel _ _
  · intro n hn
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    omega

lemma translate_error {N k : ℕ} (hN : 0 < N) (hk : 0 < k) (v : ℕ) :
    |(∑ m ∈ interval N, if k ∣ m+v then (1:ℝ) else 0) -
       (N:ℝ)/(2*k)| ≤ 4 := by
  rw [translate_count,count_Ioc (by omega)]
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  obtain ⟨hu,hu'⟩ := floor_bounds (3*N/4+v) hk
  obtain ⟨hl,hl'⟩ := floor_bounds ((N-1)/4+v) hk
  obtain ⟨hu₀,hu₁⟩ := floor_bounds (3*N) (by decide : 0 < 4)
  obtain ⟨hl₀,hl₁⟩ := floor_bounds (N-1) (by decide : 0 < 4)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub hN,Nat.cast_one]
    at hu hu' hl hl' hu₀ hu₁ hl₀ hl₁
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem chinese_pair {N l q : ℕ} (hl : 0 < l) (hq : 0 < q) (hc : l.Coprime q) :
    ∃ v : ℕ, ∀ m ∈ interval N, (l ∣ m ∧ q ∣ N-m ↔ l*q ∣ m+v) := by
  let a := Nat.chineseRemainder hc 0 N
  have ha : (a:ℕ) < l*q := Nat.chineseRemainder_lt_mul hc 0 N hl.ne' hq.ne'
  let v := l*q-(a:ℕ)
  have hz : (a:ℕ)+v ≡ 0 [MOD l*q] :=
    Nat.modEq_zero_iff_dvd.mpr (by rw [show (a:ℕ)+v = l*q by unfold v; omega])
  refine ⟨v,fun m hm => ?_⟩
  have ht : m ≤ N := by
    have := (Finset.mem_Ioc.mp hm).2
    omega
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_iff_dvd' ht, ← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    exact ((Nat.chineseRemainder_modEq_unique hc h.1 h.2).add_right v).trans hz
  · intro h
    have hma : m ≡ (a:ℕ) [MOD l*q] := Nat.ModEq.add_right_cancel' v (h.trans hz.symm)
    obtain ⟨h₁,h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr hma
    exact ⟨h₁.trans a.prop.1,h₂.trans a.prop.2⟩

def rawPair (N l q : ℕ) : ℝ :=
  ∑ m ∈ interval N, if l ∣ m ∧ q ∣ N-m then (1:ℝ) else 0

theorem rawPair_error {N l q : ℕ} (hN : 0 < N) (hl : 0 < l) (hq : 0 < q)
    (hc : l.Coprime q) : |rawPair N l q - (N:ℝ)/(2*(l*q:ℕ))| ≤ 4 := by
  obtain ⟨v,hv⟩ := chinese_pair (N := N) hl hq hc
  have he : rawPair N l q = ∑ m ∈ interval N, if l*q ∣ m+v then (1:ℝ) else 0 := by
    refine Finset.sum_congr rfl ?_
    intro m hm
    simp only [hv m hm]
  rw [he]
  exact translate_error hN (Nat.mul_pos hl hq) v

end SpectralChen.Matrix
end
end

-- CrossedModuli.lean
section
noncomputable section
namespace SpectralChen.Matrix
open Wave Filter
open scoped Topology


def expected (N l q : ℕ) : ℝ :=
  if l.Coprime q then (N.totient : ℝ) / (2 * l * q) else 0

theorem both_zero {N l q : ℕ} (h : ¬l.Coprime q) :
    intersections N l q = 0 ∧ expected N l q = 0 :=
  ⟨Nat.eq_zero_of_not_pos fun hp => h (inter_coprime hp), by simp [expected,h]⟩

def longDiscrepancy (a : Band) (N q : ℕ) : ℝ :=
  ∑ l ∈ a.mods N, a.cf N l * ((intersections N l q : ℝ) - expected N l q)

def longPrincipal (a : Band) (N q : ℕ) : ℝ :=
  ∑ l ∈ a.mods N, a.cf N l * expected N l q


def doubleKernel (a b : Band) (N : ℕ) := response b (longPrincipal a) N

theorem two_split (a b : Band) (N : ℕ) :
    bracket a.weight b.weight N =
      doubleKernel a b N + response b (longDiscrepancy a) N := by
  rw [by_pair,doubleKernel,response,response,← add_div,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_add,longPrincipal,longDiscrepancy,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  ring


theorem double_kernel_eq (a b : Band) (N : ℕ) :
    doubleKernel a b N =
      ((N.totient : ℝ)/2 *
        ∑ q ∈ b.mods N, ∑ l ∈ a.mods N,
          if l.Coprime q then a.cf N l * b.cf N q / (l * (q:ℝ)) else 0) / H N := by
  rw [doubleKernel,response,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [longPrincipal, Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold expected
  split <;> ring


def Dispersion (a : Band) :=
  Tendsto (normError (longDiscrepancy a)) evenInfinity (𝓝 0)

theorem Dispersion.pair {a b : Band} {z : ℝ} (he : Dispersion a)
    (hb : b.size ≤ 1/2 - gap) (hk : Tendsto (doubleKernel a b) evenInfinity (𝓝 z)) :
    Tendsto (bracket a.weight b.weight) evenInfinity (𝓝 z) := by
  have h := hk.add (response_zero hb he)
  rw [add_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun N => (two_split a b N).symm

end SpectralChen.Matrix
end
end

-- UnitProgression.lean
section
noncomputable section
namespace SpectralChen.Matrix
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma unit_weight {N : ℕ} (hN : 0 < N) (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ s.filter (fun x => x.Coprime N), f m) =
      ∑ d ∈ N.divisors, (μ d : ℝ) * ∑ m ∈ s, if d ∣ m then f m else 0 := by
  simp only [Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro m _
  trans (∑ d ∈ N.divisors, if d ∣ m then (μ d : ℝ) else 0) * f m
  · rw [moebius_coprime hN.ne', ite_mul, one_mul, zero_mul]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro d _
    split <;> simp

lemma weighted_error {N : ℕ} (hN : 0 < N) (f : ℕ → ℝ) (k : ℝ)
    (h : ∀ d ∈ N.divisors, |f d - ((N:ℝ)/d)*k| ≤ 4) :
    |(∑ d ∈ N.divisors, (μ d:ℝ)*f d) - (N.totient:ℝ)*k| ≤
      4 * (N.divisors.card:ℝ) := by
  rw [← totient_sum hN,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _d ∈ N.divisors, (4:ℝ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      rw [mul_assoc,← mul_sub,abs_mul]
      have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (h d hd)
    _ = _ := by simp [mul_comm]

lemma inter_expand {N l : ℕ} (q : ℕ) (hN : 0 < N) (hlN : l.Coprime N) :
    (intersections N l q : ℝ) = ∑ d ∈ N.divisors, (μ d:ℝ) * rawPair N (d*l) q := by
  have he : (intersections N l q : ℝ) =
      ∑ m ∈ center N, if l ∣ m ∧ q ∣ N-m then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,mul_one]
    rfl
  rw [he,interval_center hN,unit_weight hN]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdl := hlN.symm.of_dvd_left (Nat.dvd_of_mem_divisors hd)
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  have hi : d*l ∣ m ↔ d ∣ m ∧ l ∣ m :=
    ⟨fun h => ⟨(dvd_mul_right d l).trans h,(dvd_mul_left l d).trans h⟩,
       fun h => hdl.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [hi, and_assoc]
  split_ifs <;> tauto

theorem inter_error {N l q : ℕ} (hN : 0 < N) (hl : 0 < l) (hq : 0 < q)
    (hlN : l.Coprime N) (hqN : q.Coprime N) :
    |(intersections N l q : ℝ) - expected N l q| ≤ 4 * (N.divisors.card : ℝ) := by
  by_cases hc : l.Coprime q
  · rw [inter_expand q hN hlN,expected,ite_eq_left hc,div_eq_mul_one_div]
    apply weighted_error hN
    intro d hd
    have hdq := hqN.symm.of_dvd_left (Nat.dvd_of_mem_divisors hd)
    have hdlq := Nat.coprime_mul_iff_left.mpr ⟨hdq,hc⟩
    have h := rawPair_error hN (Nat.mul_pos (Nat.pos_of_mem_divisors hd) hl) hq hdlq
    have he : (N:ℝ)/d * (1/(2*l*q)) = N/(2*(d*l*q:ℕ):ℝ) := by
      push_cast
      ring
    rw [he]
    exact h
  · rw [(both_zero (N := N) hc).1,(both_zero (N := N) hc).2]
    simp only [Nat.cast_zero,sub_zero,abs_zero]
    positivity

lemma quotient_units {N l M : ℕ} (hM : 0 < M) :
    (((quotientInterval N l).filter (fun u => u.Coprime M)).card : ℝ) =
      ∑ d ∈ M.divisors, (μ d:ℝ) * count (interval N) (l*d) := by
  have h := unit_weight hM (quotientInterval N l) (fun _ => (1:ℝ))
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at h
  rw [h]
  simp_rw [← quotient_count, count_sum]

theorem principal_error {N l q : ℕ} (hN : 0 < N) (hl : 0 < l) (hq : 0 < q)
    (hqN : q.Coprime N) (hlq : l.Coprime q) :
    |(((quotientInterval N l).filter (fun u => u.Coprime (N*q))).card : ℝ) /
        (q.totient:ℝ) - expected N l q| ≤
      4 * ((N*q).divisors.card : ℝ) / (q.totient:ℝ) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hM := Nat.mul_pos hN hq
  have hm : expected N l q = ((N*q).totient:ℝ) * (1/(2*l*q)) / q.totient := by
    rw [expected,ite_eq_left hlq,Nat.totient_mul hqN.symm,Nat.cast_mul]
    field_simp
  rw [quotient_units hM,hm,← sub_div,abs_div,abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  apply weighted_error hM
  intro d hd
  have he : ((N*q:ℕ):ℝ)/d * (1/(2*l*q)) = N/(2*(l*d:ℕ):ℝ) := by
    push_cast
    field_simp
  rw [he]
  exact (interval_error hN (Nat.mul_pos hl (Nat.pos_of_mem_divisors hd))).trans (by norm_num)

end SpectralChen.Matrix
end
end

-- DispersionScale.lean
section
noncomputable section
namespace SpectralChen.Mixed
open Finset Real Filter LargeSieve SpectralChen.Matrix Wave
open scoped Classical

def exponent : ℝ := gap / 100

theorem exponent_pos : 0 < exponent := by unfold exponent gap; norm_num

structure Prepared (b : Band) (N : ℕ) (Z : ℝ) : Prop where
  hn : 2 ≤ N
  hz : 320 ≤ Z
  hL : ∀ d ∈ b.mods N, Z^400*d ≤ N
  hQ : ∀ q ∈ moduli N, Z^160*q ≤ N
  hR : ∀ q ∈ moduli N, Z^80*(q:ℝ)^2 ≤ N
  hA : ∀ d ∈ b.mods N, |b.cf N d| ≤ Z
  ht : ∀ x : ℕ, 1 ≤ x → x ≤ N → tau x ≤ Z
  hlog : ((Nat.log 2 N:ℕ):ℝ)+2 ≤ Z
  hsum : (1+log N)^2 ≤ Z

variable {N : ℕ} {Z : ℝ} {b : Band}

theorem Prepared.pos (h : Prepared b N Z) : 0 < Z := by linarith [h.hz]
theorem Prepared.one (h : Prepared b N Z) : 1 ≤ Z := by linarith [h.hz]
theorem Prepared.npos (h : Prepared b N Z) : 0 < N := (by have := h.hn; omega)
theorem Prepared.tauN (h : Prepared b N Z) : tau N ≤ Z := h.ht N h.npos le_rfl
theorem Prepared.harmonic (h : Prepared b N Z) :
    (∑ d ∈ Icc 1 N, 1 / (d.totient:ℝ)) ≤ Z := (totient_harmonic N).trans h.hsum

theorem pow_of_len {d : ℕ} {a : ℝ} (hn : 2 ≤ N) (hd : 0 < d)
    (hl : len N d < a) : (d:ℝ) ≤ (N:ℝ)^a := by
  have hp : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from hn)
  have hlog := (div_lt_iff₀ (log_pos hp)).mp hl
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow (by positivity)]
  exact hlog.le

theorem exponent_bound {x y : ℝ} {n k : ℕ} (hn : 1 ≤ N) {d : ℕ}
    (hd : (d:ℝ) ≤ (N:ℝ)^x) (hy : y*n + x*k ≤ 1) :
    ((N:ℝ)^y)^n * (d:ℝ)^k ≤ N := by
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp' : 0 < (N:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd k)
    (by positivity : 0 ≤ ((N:ℝ)^y)^n)).trans ?_
  rw [← rpow_natCast _ n, ← rpow_natCast _ k, ← rpow_mul hp'.le,
    ← rpow_mul hp'.le, ← rpow_add hp']
  exact (rpow_le_rpow_of_exponent_le hp hy).trans_eq (rpow_one _)

theorem prepared_eventually (b : Band) (hb : b.size ≤ 4/5) :
    ∀ᶠ N : ℕ in atTop, Prepared b N ((N:ℝ)^exponent) := by
  have hl := (tendsto_rpow_atTop exponent_pos).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop 320), eventually_ge_atTop 2,
    cf_subpower b exponent_pos, tau_subpower exponent_pos,
    log_loss_eventually 1 logScale_pos exponent_pos,
    log_loss_eventually 2 one_pos exponent_pos] with N hz hn ha ht hlog hs
  have hn₁ : 1 ≤ N := by omega
  refine ⟨hn,hz,?_,?_,?_,ha,ht,?_,by rwa [one_mul] at hs⟩
  · intro d hd
    have h := Band.mem.mp hd
    have hx := pow_of_len hn h.1.1 (h.2.2.2.trans_le hb)
    simpa only [pow_one] using exponent_bound (y:=exponent) (n:=400) (k:=1) hn₁ hx
      (by unfold exponent gap; norm_num)
  · intro q hq
    have h := mem_filter.mp hq
    have hx := pow_of_len hn (mem_Icc.mp h.1).1 h.2.2
    simpa only [pow_one] using exponent_bound (y:=exponent) (n:=160) (k:=1) hn₁ hx
      (by unfold exponent gap; norm_num)
  · intro q hq
    have h := mem_filter.mp hq
    have hx := pow_of_len hn (mem_Icc.mp h.1).1 h.2.2
    exact exponent_bound hn₁ hx (by unfold exponent gap; norm_num)
  · have ht' := Real.natLog_le_logb N 2
    rw [logb, div_eq_mul_inv, Nat.cast_ofNat] at ht'
    have h₂ : 0 < log 2 := log_pos (by norm_num)
    have h₃ := log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast hn₁)
    have h₄ : 0 < (log 2)⁻¹ := by positivity
    rw [pow_one,logScale] at hlog
    nlinarith

end SpectralChen.Mixed
end
end
