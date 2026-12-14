import Mathlib
import Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion


namespace FouvryMichelTypeII

noncomputable def kernel (p : ℕ) [Fact p.Prime] (a : ℤ) (m n : ℕ) : ℂ :=
  ZMod.stdAddChar ((a : ZMod p) * (m : ZMod p)⁻¹ * (n : ZMod p)⁻¹)

lemma norm_kernel (p : ℕ) [Fact p.Prime] (a : ℤ) (m n : ℕ) :
    ‖kernel p a m n‖ = 1 := Circle.norm_coe _

lemma kernel_exp (p : ℕ) [Fact p.Prime] (a : ℤ) (m n : ℕ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((a * (((m * n : ℕ) : ZMod p)⁻¹.val : ℤ)) : ℂ) / (p : ℂ)) = kernel p a m n := by
  rw [← Int.cast_mul, ← ZMod.stdAddChar_coe]
  unfold kernel
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val, mul_inv_rev]
  ring

def freq (p : ℕ) (a : ℤ) (i j : ℕ) : ℤ :=
  a * (((i : ZMod p)⁻¹.val : ℤ) - ((j : ZMod p)⁻¹.val : ℤ))

lemma freq_cast (p : ℕ) [Fact p.Prime] (a : ℤ) (i j : ℕ) :
    ((freq p a i j : ℤ) : ZMod p) = (a : ZMod p) * ((i : ZMod p)⁻¹ - (j : ZMod p)⁻¹) := by
  simp [freq]

lemma freq_coprime (p : ℕ) [hp : Fact p.Prime] (a : ℤ) (ha : Nat.Coprime a.natAbs p)
    (i j : ℕ) (hne : (i : ZMod p) ≠ (j : ZMod p)) : Nat.Coprime (freq p a i j).natAbs p := by
  apply Nat.Coprime.symm
  apply (hp.out.coprime_iff_not_dvd).2
  intro hd
  have hz : ((freq p a i j : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 (Int.natCast_dvd.mpr hd)
  have hna : (a : ZMod p) ≠ 0 := by
    intro h
    apply ((hp.out.coprime_iff_not_dvd).1 ha.symm)
    exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 h)
  rw [freq_cast, mul_eq_zero] at hz
  exact hne (inv_injective (sub_eq_zero.mp (hz.resolve_left hna)))

lemma kernel_corr (p : ℕ) [Fact p.Prime] (a : ℤ) (m i j : ℕ) :
    kernel p a m i * (starRingEnd ℂ) (kernel p a m j) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((freq p a i j) * ((m : ZMod p)⁻¹.val : ℤ)) : ℂ) / (p : ℂ)) := by
  rw [← Int.cast_mul, ← ZMod.stdAddChar_coe]
  unfold kernel
  have hstar (x : ZMod p) : (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    change (starRingEnd ℂ) (ZMod.toCircle x : ℂ) = (ZMod.toCircle (-x) : ℂ)
    rw [AddChar.map_neg_eq_inv]
    exact (Circle.coe_inv_eq_conj _).symm
  rw [hstar, ← AddChar.map_add_eq_mul]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val, freq_cast]
  ring

end FouvryMichelTypeII


namespace FouvryMichelTypeII

lemma same_residues (p N i : ℕ) (hp : 0 < p) (Y : Finset ℕ)
    (hY : Y ⊆ Finset.Ioc N (2*N)) :
    ((Y.filter (fun j : ℕ => (i : ZMod p) = (j : ZMod p))).card : ℝ) ≤ 1 + 2*(N:ℝ)/p := by
  classical
  have hc : (Y.filter (fun j : ℕ => (i : ZMod p) = (j : ZMod p))).card ≤
      (Finset.range (2*N/p+1)).card := by
    apply Finset.card_le_card_of_injOn (fun j => j / p)
    · intro j hj
      have h := (Finset.mem_Ioc.mp (hY (Finset.mem_filter.mp hj).1)).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h))
    · intro j hj k hk heq
      have hz := (Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hk).2
      have hmod := (ZMod.natCast_eq_natCast_iff ..).1 hz
      have h1 := Nat.mod_add_div j p
      have h2 := Nat.mod_add_div k p
      change j % p = k % p at hmod
      change j/p = k/p at heq
      rw [heq, hmod] at h1
      omega
  rw [Finset.card_range] at hc
  have hdiv : ((2*N/p : ℕ) : ℝ) ≤ 2*(N:ℝ)/p := by
    apply (le_div_iff₀ (by exact_mod_cast hp)).2
    exact_mod_cast Nat.div_mul_le_self (2*N) p
  exact le_trans (by exact_mod_cast hc : _ ≤ ((2*N/p:ℕ):ℝ)+1) (by linarith)

lemma bounded_gram (X Y : Finset ℕ) (α β : ℕ → ℂ) (f : ℕ → ℕ → ℂ)
    (ha : ∀ m, ‖α m‖ ≤ 1) (hb : ∀ n, ‖β n‖ ≤ 1) :
    ‖∑ m ∈ X, ∑ n ∈ Y, α m * β n * f m n‖ ^ 2 ≤
      (X.card : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y,
        ‖∑ m ∈ X, f m i * (starRingEnd ℂ) (f m j)‖ := by
  classical
  let row m := ∑ n ∈ Y, β n * f m n
  have he : (∑ i ∈ Y, ∑ j ∈ Y, β i * (starRingEnd ℂ) (β j) *
        ∑ m ∈ X, f m i * (starRingEnd ℂ) (f m j)) =
      ((∑ m ∈ X, ‖row m‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, j]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj]
    simp only [row, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have he' : (∑ m ∈ X, ‖row m‖ ^ 2) ≤ ∑ i ∈ Y, ∑ j ∈ Y, ‖∑ m ∈ X, f m i * (starRingEnd ℂ) (f m j)‖ := by
    have ht := norm_sum_le Y (fun i => ∑ j ∈ Y, β i * (starRingEnd ℂ) (β j) * ∑ m ∈ X, f m i * (starRingEnd ℂ) (f m j))
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at ht
    refine ht.trans (Finset.sum_le_sum (fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))))
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hb i) (norm_nonneg _) (hb j))
  have hL : (∑ m ∈ X, ∑ n ∈ Y, α m * β n * f m n) = ∑ m ∈ X, α m * row m := by
    simp only [row, Finset.mul_sum, mul_assoc]
  rw [hL]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
  apply mul_le_mul _ he' (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  simpa using Finset.sum_le_sum (s := X) (fun m _ => (pow_le_one₀ (norm_nonneg _) (ha m) : ‖α m‖ ^ 2 ≤ 1))

end FouvryMichelTypeII


namespace FouvryMichelTypeII

lemma scalar (M N p C ε S : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hp : 1 ≤ p)
    (hC : 0 ≤ C) (hε : 0 < ε) (hS : 0 ≤ S)
    (hs : S^2 ≤ M * (N * ((1+2*N/p)*M + N*C*(M/p + p^(1/2+ε))))) :
    S ≤ (C+2)*p^ε*(M*Real.sqrt N + M*N/Real.sqrt p + Real.sqrt M*N*p^(1/4:ℝ)) := by
  let A := M*Real.sqrt N
  let B := M*N/Real.sqrt p
  let D := Real.sqrt M*N*p^(1/4:ℝ)
  let W := p^ε
  have hp0 : 0 < p := by linarith
  have hw : 1 ≤ W := Real.one_le_rpow hp hε.le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hA2 : A^2 = M^2*N := by simp [A,mul_pow,Real.sq_sqrt hN]
  have hB2 : B^2 = M^2*N^2/p := by simp [B,div_pow,mul_pow,Real.sq_sqrt hp0.le]
  have hD2 : D^2 = M*N^2*p^(1/2:ℝ) := by
    dsimp [D]
    rw [mul_pow, mul_pow, Real.sq_sqrt hM, ← Real.rpow_mul_natCast hp0.le]
    norm_num
  have hS2 : S^2 ≤ A^2 +(C+2)*B^2 + C*W*D^2 := hs.trans_eq (by
    rw [hA2,hB2,hD2,Real.rpow_add hp0]
    dsimp [W]
    ring)
  let K := (C+2)*W
  have hk : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by linarith) hw
  have hkc : C+2 ≤ K := le_mul_of_one_le_right (by linarith) hw
  have hkw : C*W ≤ K := by dsimp [K]; gcongr <;> linarith
  have hkk : K ≤ K^2 := by nlinarith [mul_nonneg (show 0 ≤ K by linarith) (sub_nonneg.mpr hk)]
  have ht : S^2 ≤ (K*(A+B+D))^2 := calc
    _ ≤ A^2 +(C+2)*B^2 + C*W*D^2 := hS2
    _ ≤ K^2*A^2 + K^2*B^2 + K^2*D^2 := by
      have h1 := mul_le_mul_of_nonneg_right (hk.trans hkk) (sq_nonneg A)
      have h2 := mul_le_mul_of_nonneg_right (hkc.trans hkk) (sq_nonneg B)
      have h3 := mul_le_mul_of_nonneg_right (hkw.trans hkk) (sq_nonneg D)
      linarith
    _ ≤ _ := by
      rw [mul_pow K]
      calc _ = K^2*(A^2+B^2+D^2) := by ring
           _ ≤ K^2*(A+B+D)^2 := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hA hB,mul_nonneg hB hD,mul_nonneg hA hD]) (sq_nonneg K)
  exact (sq_le_sq₀ hS (mul_nonneg (by linarith) (by positivity))).mp ht

end FouvryMichelTypeII

open FouvryMichelTypeII

theorem Conjectures.Goldbach.FouvryMichel1998TypeIiModularInverseBilinear : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (p M N : ℕ) (a : ℤ) (α β : ℕ → ℂ),
      Nat.Prime p → 3 ≤ p → Nat.Coprime a.natAbs p →
      1 ≤ M → 1 ≤ N →
      (∀ m : ℕ, ‖α m‖ ≤ 1) → (∀ n : ℕ, ‖β n‖ ≤ 1) →
      ‖∑ m ∈ (Finset.Ioc M (2 * M)).filter (fun m : ℕ => Nat.Coprime m p),
          ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime n p),
            α m * β n *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                ((a * (((m * n : ℕ) : ZMod p)⁻¹.val : ℤ)) : ℂ) / (p : ℂ))‖ ≤
        C * ((p : ℝ) ^ ε) *
          ((M : ℝ) * Real.sqrt (N : ℝ) +
           ((M : ℝ) * (N : ℝ)) / Real.sqrt (p : ℝ) +
           Real.sqrt (M : ℝ) * (N : ℝ) * ((p : ℝ) ^ ((1 : ℝ) / 4)))) := by
  classical
  letI := Classical.propDecidable
  intro ε hε
  obtain ⟨C, hC, hcomp⟩ := Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion ε hε
  refine ⟨C+2, by linarith, ?_⟩
  intro p M N a α β hp hp3 ha hM hN hα hβ
  letI : Fact p.Prime := ⟨hp⟩
  let X := (Finset.Ioc M (2*M)).filter (fun m : ℕ => m.Coprime p)
  let Y := (Finset.Ioc N (2*N)).filter (fun n : ℕ => n.Coprime p)
  have hX : X.card ≤ M := by
    have h := Finset.card_filter_le (s := Finset.Ioc M (2*M)) (fun m : ℕ => m.Coprime p)
    simpa [X, Nat.card_Ioc, two_mul,Nat.add_sub_cancel] using h
  have hY : Y.card ≤ N := by
    have h := Finset.card_filter_le (s := Finset.Ioc N (2*N)) (fun n : ℕ => n.Coprime p)
    simpa [Y, Nat.card_Ioc, two_mul,Nat.add_sub_cancel] using h
  have hXR : (X.card : ℝ) ≤ M := by exact_mod_cast hX
  have hYR : (Y.card : ℝ) ≤ N := by exact_mod_cast hY
  let F := kernel p a
  let T (i j : ℕ) := ‖∑ m ∈ X, F m i * (starRingEnd ℂ) (F m j)‖
  let E := C * ((M:ℝ)/p + (p:ℝ)^((1:ℝ)/2+ε))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have triv (i j : ℕ) : T i j ≤ M := by
    apply (norm_sum_le _ _).trans
    simpa [F,norm_mul,Complex.norm_conj,norm_kernel] using hXR
  have off (i j : ℕ) (hn : (i : ZMod p) ≠ (j : ZMod p)) : T i j ≤ E := by
    have h := hcomp p M M (freq p a i j) hp.two_le hM (freq_coprime p a ha i j hn)
    dsimp only [T, F, E, X]
    simp_rw [kernel_corr]
    simpa only [two_mul] using h
  have hrow (i : ℕ) : (∑ j ∈ Y, T i j) ≤ (1+2*(N:ℝ)/p)*M + (N:ℝ)*E := by
    let P := fun j : ℕ => (i : ZMod p) = (j : ZMod p)
    have hcard := same_residues p N i hp.pos Y (Finset.filter_subset _ _)
    have hcardP : ((Y.filter P).card : ℝ) ≤ 1 + 2*(N:ℝ)/p := by
      convert hcard using 2
      apply congrArg Finset.card
      ext j
      simp [P]
    have hcard' : ((Y.filter (fun j => ¬P j)).card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_filter_le ..).trans hY
    rw [← Finset.sum_filter_add_sum_filter_not Y P]
    apply add_le_add
    · calc _ ≤ ∑ _j ∈ Y.filter P, (M:ℝ) := Finset.sum_le_sum (fun j _ => triv i j)
           _ ≤ _ := by simpa only [Finset.sum_const, nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcardP (Nat.cast_nonneg M)
    · calc _ ≤ ∑ _j ∈ Y.filter (fun j => ¬P j), E :=
             Finset.sum_le_sum (fun j hj => off i j (Finset.mem_filter.mp hj).2)
           _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hcard' hE
  have hsum : (∑ i ∈ Y, ∑ j ∈ Y, T i j) ≤ (N:ℝ)*((1+2*(N:ℝ)/p)*M + N*E) := calc
    _ ≤ ∑ _i ∈ Y, ((1+2*(N:ℝ)/p)*M + N*E) := Finset.sum_le_sum (fun i _ => hrow i)
    _ ≤ _ := by simpa only [Finset.sum_const, nsmul_eq_mul] using mul_le_mul_of_nonneg_right hYR (show 0 ≤ (1+2*(N:ℝ)/p)*M + N*E by positivity)
  have hg := bounded_gram X Y α β F hα hβ
  have hs := hg.trans (mul_le_mul hXR hsum (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => norm_nonneg _))) (Nat.cast_nonneg M))
  have hs' : ‖∑ m ∈ X, ∑ n ∈ Y, α m * β n * F m n‖^2 ≤
      (M:ℝ)*(N*((1+2*(N:ℝ)/p)*M + N*C*((M:ℝ)/p+(p:ℝ)^(1/2+ε)))) := by
    simpa only [T, E, mul_assoc] using hs
  simp_rw [kernel_exp]
  exact scalar _ _ _ _ _ _ (Nat.cast_nonneg M) (Nat.cast_nonneg N) (by exact_mod_cast hp.one_le)
    hC.le hε (norm_nonneg _) hs'

