import Mathlib
import Conjectures.Erdos.SkolemInputCertificate
import Conjectures.Erdos.SkolemEvalHeight
import Conjectures.Erdos.SkolemActiveIndex.OrbitIndex

namespace SkolemActiveIndexAux

private lemma primrec_factorial : Primrec Nat.factorial := by
  refine (Primrec.nat_rec₁ (f := fun i a : ℕ => (i + 1) * a) 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg ((n + 1) * ·) ih

private def periodCap (k : ℕ) : ℕ :=
  (2 * (k.factorial * k.factorial)).factorial

private lemma primrec_periodCap : Primrec periodCap := by
  unfold periodCap
  have hf : Primrec Nat.factorial := primrec_factorial
  exact hf.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp hf hf))

private lemma period_le_periodCap (k : ℕ) :
    (Finset.Icc 1 (2 * (Nat.factorial k) ^ 2)).lcm id ≤ periodCap k := by
  unfold periodCap
  have heq : 2 * (Nat.factorial k) ^ 2 = 2 * (k.factorial * k.factorial) := by ring
  rw [heq]
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  apply Finset.lcm_dvd
  intro x hx
  obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp hx
  exact Nat.dvd_factorial (Nat.lt_of_lt_of_le Nat.zero_lt_one hx1) hxn

private lemma log_absorb (P : ℝ) (hP : 1 ≤ P) (n : ℕ) :
    P * Real.log ((n : ℝ) + 2) ≤ (n : ℝ) / 2 + 2 * P ^ 2 := by
  have hPpos : (0 : ℝ) < P := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h2P : (0 : ℝ) < 2 * P := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hn2 h2P)
  rw [Real.log_div hn2.ne' h2P.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos h2P
  have h3 : Real.log ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) / (2 * P) + 2 * P - 2 := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hPpos.le
  have hcancel : P * (((n : ℝ) + 2) / (2 * P) + 2 * P - 2) =
      (n : ℝ) / 2 + 1 + 2 * P ^ 2 - 2 * P := by
    field_simp [hPpos.ne']
  rw [hcancel] at h4
  linarith

private lemma aeval_eq_eval_map {K : Type} [Field K] [Algebra ℚ K] (σ : K →ₐ[ℚ] ℂ)
    (Q : Polynomial K) (n : ℕ) :
    σ (Q.eval (n : K)) = (Q.map σ.toRingHom).eval (n : ℂ) := by
  have h := (Polynomial.hom_eval₂ Q (RingHom.id K) σ.toRingHom (n : K)).symm
  rw [RingHom.comp_id] at h
  rw [Polynomial.eval_map, ← map_natCast σ.toRingHom n]
  exact h.symm

end SkolemActiveIndexAux

theorem Conjectures.Erdos.SkolemActiveIndex :
  ∃ C : ℕ → ℕ, Computable C ∧
  ∀ (k : ℕ), 1 ≤ k →
  let L := (Finset.Icc 1 (2 * (Nat.factorial k)^2)).lcm id
  ∀ (c : Fin k → ℤ) (u : ℕ → ℤ),
  (∀ n : ℕ, u (n+k) = ∑ i : Fin k, c i * u (n+i.val)) →
  ∀ M : ℕ, 2 ≤ M → (∀ i, (c i).natAbs ≤ M) → (∀ i < k, (u i).natAbs ≤ M) →
  ∀ r : ℕ, r < L → ∀ s : ℕ, 1 ≤ s → s ≤ k →
  ∀ (α : Fin s → ℂ) (P : Fin s → Polynomial ℂ),
  (
    (∀ i, α i ≠ 0) ∧
    (∀ i j, i ≠ j → ∀ q : ℕ, 1 ≤ q → (α i)^q ≠ (α j)^q) ∧
    (∀ i, P i ≠ 0 ∧ (P i).natDegree < k) ∧
    ∀ n : ℕ, (u (k+r+L*n) : ℂ) = ∑ i : Fin s, (P i).eval (n : ℂ) * (α i)^n) →
  ∀ n : ℕ, u (k+r+L*n) = 0 → (∃ i, (P i).eval (n : ℂ) ≠ 0) →
    ((k+r+L*n : ℕ) : ℝ) ≤ (C k : ℝ) * (1 + Real.log (M : ℝ)) := by
  classical
  obtain ⟨Cin, hCin_comp, hIn⟩ := Conjectures.Erdos.SkolemInputCertificate
  obtain ⟨Corb, hCorb_comp, hOrb⟩ := SkolemActiveIndexOI.orbitIndex
  let Korb : ℕ → ℕ := fun k => SkolemActiveIndexOI.maxPrefix Corb (k, k.factorial)
  let P1 : ℕ → ℕ := fun k => Korb k * (1 + (2 * k + 1) * Cin k + k * k)
  let P2 : ℕ → ℕ := fun k => Korb k * (k * k) + 1
  let Lcap : ℕ → ℕ := SkolemActiveIndexAux.periodCap
  let C : ℕ → ℕ := fun k => k + Lcap k + Lcap k * (2 * P1 k + 4 * (P2 k * P2 k))
  have hKorb_comp : Computable Korb :=
    (SkolemActiveIndexOI.computable_maxPrefix hCorb_comp).comp
      (Computable.pair Computable.id SkolemActiveIndexAux.primrec_factorial.to_comp)
  have hkk_comp : Computable (fun k : ℕ => k * k) :=
    Primrec.nat_mul.to_comp.comp Computable.id Computable.id
  have hP1_comp : Computable P1 := by
    have h2k1 : Computable (fun k : ℕ => 2 * k + 1) :=
      Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id) (Computable.const 1)
    have ht1 : Computable (fun k : ℕ => (2 * k + 1) * Cin k) :=
      Primrec.nat_mul.to_comp.comp h2k1 hCin_comp
    have ht2 : Computable (fun k : ℕ => 1 + (2 * k + 1) * Cin k) :=
      Primrec.nat_add.to_comp.comp (Computable.const 1) ht1
    have ht3 : Computable (fun k : ℕ => 1 + (2 * k + 1) * Cin k + k * k) :=
      Primrec.nat_add.to_comp.comp ht2 hkk_comp
    exact Primrec.nat_mul.to_comp.comp hKorb_comp ht3
  have hP2_comp : Computable P2 :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp hKorb_comp hkk_comp) (Computable.const 1)
  have hC_comp : Computable C := by
    have hL : Computable Lcap := SkolemActiveIndexAux.primrec_periodCap.to_comp
    have h2P1 : Computable (fun k : ℕ => 2 * P1 k) :=
      Primrec.nat_mul.to_comp.comp (Computable.const 2) hP1_comp
    have hP2sq : Computable (fun k : ℕ => P2 k * P2 k) :=
      Primrec.nat_mul.to_comp.comp hP2_comp hP2_comp
    have h4P2 : Computable (fun k : ℕ => 4 * (P2 k * P2 k)) :=
      Primrec.nat_mul.to_comp.comp (Computable.const 4) hP2sq
    have hsum : Computable (fun k : ℕ => 2 * P1 k + 4 * (P2 k * P2 k)) :=
      Primrec.nat_add.to_comp.comp h2P1 h4P2
    have hmul : Computable (fun k : ℕ => Lcap k * (2 * P1 k + 4 * (P2 k * P2 k))) :=
      Primrec.nat_mul.to_comp.comp hL hsum
    have hkL : Computable (fun k : ℕ => k + Lcap k) :=
      Primrec.nat_add.to_comp.comp Computable.id hL
    exact Primrec.nat_add.to_comp.comp hkL hmul
  refine ⟨C, hC_comp, ?_⟩
  intro k hk L c u hrec M hM hc hu r hr s hs hsk α P hdata n hun hex
  obtain ⟨d, hk_eq⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  subst hk_eq
  obtain ⟨K, hField, hNF, σ, hdeg, a, Q, hmap, hdisc, haQ⟩ :=
    hIn (d + 1) hk c u hrec M hM hc hu r hr s hs hsk α P hdata
  let _ : Field K := hField
  let _ : NumberField K := hNF
  let e : ℝ := (Module.finrank ℚ K : ℝ)
  have he_pos : (0 : ℝ) < e := by
    dsimp only [e]
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  let Mlog : ℝ := 1 + Real.log (M : ℝ)
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hMlog_ge1 : (1 : ℝ) ≤ Mlog := by dsimp only [Mlog]; linarith
  let B : ℝ := (Cin (d + 1) : ℝ) * Mlog
  have hB_nn : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  let b : Fin s → K := fun i => (Q i).eval (n : K)
  have hσ_inj : Function.Injective σ := σ.toRingHom.injective
  have hb_map : ∀ i, σ (b i) = (P i).eval (n : ℂ) := by
    intro i
    have h1 := SkolemActiveIndexAux.aeval_eq_eval_map σ (Q i) n
    simpa [b, (hmap i).2] using h1
  have ha_ne : ∀ i, a i ≠ 0 := by
    intro i h0
    apply hdata.1 i
    rw [← (hmap i).1, h0, map_zero]
  have ha_nt : ∀ i j, i ≠ j → ∀ q : ℕ, 1 ≤ q → (a i) ^ q ≠ (a j) ^ q := by
    intro i j hij q hq heq
    apply hdata.2.1 i j hij q hq
    have := congrArg σ heq
    simpa [map_pow, (hmap i).1, (hmap j).1] using this
  have hsumK : (∑ i : Fin s, b i * (a i) ^ n) = 0 := by
    apply hσ_inj
    rw [map_sum, map_zero]
    have hrew : (∑ i : Fin s, σ (b i * (a i) ^ n)) =
        ∑ i : Fin s, (P i).eval (n : ℂ) * (α i) ^ n := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hb_map i, (hmap i).1]
    rw [hrew, ← hdata.2.2.2 n, hun, Int.cast_zero]
  have hb_ex : ∃ i, b i ≠ 0 := by
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, fun h0 => hi ?_⟩
    rw [← hb_map i, h0, map_zero]
  have horb := hOrb (d + 1).factorial (Nat.factorial_pos _) K hdeg s n a b
    ha_ne ha_nt hsumK hb_ex
  have hQdeg : ∀ i, (Q i).natDegree ≤ d := by
    intro i
    have hdeg_eq : ((Q i).map σ.toRingHom).natDegree = (Q i).natDegree :=
      Polynomial.natDegree_map_eq_of_injective hσ_inj _
    have hlt : (P i).natDegree < d + 1 := (hdata.2.2.1 i).2
    have hPe : (Q i).map σ.toRingHom = P i := (hmap i).2
    rw [hPe] at hdeg_eq
    omega
  have hb_ht : ∀ i, Height.logHeight₁ (b i) ≤
      e * B + e * (Real.log ((d : ℝ) + 1) + (d : ℝ) * Real.log ((n : ℝ) + 2)) := by
    intro i
    have hev := Conjectures.Erdos.SkolemEvalHeight K d n (Q i) (hQdeg i)
    have hci := (haQ i).2
    dsimp only [b, e, B, Mlog] at hci ⊢
    linarith
  have hlogd : Real.log ((d : ℝ) + 1) ≤ (d : ℝ) + 1 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 1)
    linarith
  have hlogn_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 2)
  have hterm_le : ∀ i : Fin s,
      Height.logHeight₁ (a i) + Height.logHeight₁ (b i) ≤
        e * (2 * B + ((d : ℝ) + 1) + ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2)) := by
    intro i
    have ha_i := (haQ i).1
    have hb_i := hb_ht i
    have hd_le : (d : ℝ) * Real.log ((n : ℝ) + 2) ≤ ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) := by
      nlinarith
    have h1 : Real.log ((d : ℝ) + 1) + (d : ℝ) * Real.log ((n : ℝ) + 2) ≤
        ((d : ℝ) + 1) + ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2) := by linarith
    have h2 : e * (Real.log ((d : ℝ) + 1) + (d : ℝ) * Real.log ((n : ℝ) + 2)) ≤
        e * (((d : ℝ) + 1) + ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left h1 he_pos.le
    dsimp only [e, B, Mlog] at ha_i ⊢
    linarith
  have hsum_ht :
      (∑ i : Fin s, (Height.logHeight₁ (a i) + Height.logHeight₁ (b i))) ≤
        e * (((d + 1 : ℕ) : ℝ) * (2 * B + ((d : ℝ) + 1) +
          ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2))) := by
    have h1 : (∑ i : Fin s, (Height.logHeight₁ (a i) + Height.logHeight₁ (b i))) ≤
        ∑ _i : Fin s, e * (2 * B + ((d : ℝ) + 1) + ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2)) :=
      Finset.sum_le_sum fun i _ => hterm_le i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hs_le : (s : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hsk
    have hfac_nn : 0 ≤ e * (2 * B + ((d : ℝ) + 1) + ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2)) := by
      positivity
    calc
      _ ≤ (s : ℝ) * (e * (2 * B + ((d : ℝ) + 1) + ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2))) := h1
      _ ≤ ((d + 1 : ℕ) : ℝ) * (e * (2 * B + ((d : ℝ) + 1) +
            ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_right hs_le hfac_nn
      _ = _ := by ring
  have hinner_le :
      1 + (Real.log |(NumberField.discr K : ℝ)| +
        ∑ i : Fin s, (Height.logHeight₁ (a i) + Height.logHeight₁ (b i))) / e ≤
        ((1 + (2 * (d + 1) + 1) * Cin (d + 1) + (d + 1) * (d + 1) : ℕ) : ℝ) * Mlog +
          (((d + 1) * (d + 1) : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) := by
    have hnum : Real.log |(NumberField.discr K : ℝ)| +
        ∑ i : Fin s, (Height.logHeight₁ (a i) + Height.logHeight₁ (b i)) ≤
        e * (B + ((d + 1 : ℕ) : ℝ) * (2 * B + ((d : ℝ) + 1) +
          ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2))) := by
      dsimp only [e, B, Mlog] at hdisc hsum_ht ⊢
      linarith
    have hdiv : (Real.log |(NumberField.discr K : ℝ)| +
        ∑ i : Fin s, (Height.logHeight₁ (a i) + Height.logHeight₁ (b i))) / e ≤
        B + ((d + 1 : ℕ) : ℝ) * (2 * B + ((d : ℝ) + 1) +
          ((d : ℝ) + 1) * Real.log ((n : ℝ) + 2)) := by
      rw [div_le_iff₀ he_pos]
      linarith
    have hd_sq_nn : (0 : ℝ) ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) := by positivity
    push_cast at hdiv ⊢
    dsimp only [B] at hdiv
    nlinarith
  have hCorb_le : (Corb (s, (d + 1).factorial) : ℝ) ≤ (Korb (d + 1) : ℝ) := by
    exact_mod_cast SkolemActiveIndexOI.le_maxPrefix Corb (d + 1).factorial (d + 1) s hsk
  have hrhs_nn : 0 ≤ ((1 + (2 * (d + 1) + 1) * Cin (d + 1) + (d + 1) * (d + 1) : ℕ) : ℝ) * Mlog +
      (((d + 1) * (d + 1) : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) := by
    positivity
  have hn_log : (n : ℝ) ≤ (P1 (d + 1) : ℝ) * Mlog + (P2 (d + 1) : ℝ) * Real.log ((n : ℝ) + 2) := by
    have hstep1 : (n : ℝ) ≤ (Korb (d + 1) : ℝ) *
        (((1 + (2 * (d + 1) + 1) * Cin (d + 1) + (d + 1) * (d + 1) : ℕ) : ℝ) * Mlog +
          (((d + 1) * (d + 1) : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) := by
      calc
        (n : ℝ) ≤ (Corb (s, (d + 1).factorial) : ℝ) *
            (1 + (Real.log |(NumberField.discr K : ℝ)| +
              ∑ i : Fin s, (Height.logHeight₁ (a i) + Height.logHeight₁ (b i))) / e) := horb
        _ ≤ (Corb (s, (d + 1).factorial) : ℝ) *
            (((1 + (2 * (d + 1) + 1) * Cin (d + 1) + (d + 1) * (d + 1) : ℕ) : ℝ) * Mlog +
              (((d + 1) * (d + 1) : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hinner_le (Nat.cast_nonneg _)
        _ ≤ (Korb (d + 1) : ℝ) * _ := mul_le_mul_of_nonneg_right hCorb_le hrhs_nn
    dsimp only [P1, P2]
    push_cast at hstep1 ⊢
    nlinarith
  have hP2_ge1 : (1 : ℝ) ≤ (P2 (d + 1) : ℝ) := by
    have h1 : 1 ≤ P2 (d + 1) := by dsimp only [P2]; omega
    exact_mod_cast h1
  have habs := SkolemActiveIndexAux.log_absorb (P2 (d + 1) : ℝ) hP2_ge1 n
  have hn_bound : (n : ℝ) ≤ ((2 * P1 (d + 1) + 4 * (P2 (d + 1) * P2 (d + 1)) : ℕ) : ℝ) * Mlog := by
    have hhalf : (n : ℝ) / 2 ≤ (P1 (d + 1) : ℝ) * Mlog + 2 * (P2 (d + 1) : ℝ) ^ 2 := by linarith
    have hP2sq_nn : (0 : ℝ) ≤ (P2 (d + 1) : ℝ) ^ 2 := sq_nonneg _
    push_cast
    nlinarith
  have hL_le : (L : ℝ) ≤ (Lcap (d + 1) : ℝ) := by
    exact_mod_cast SkolemActiveIndexAux.period_le_periodCap (d + 1)
  have hr_le : (r : ℝ) ≤ (Lcap (d + 1) : ℝ) := by
    have : r ≤ L := hr.le
    exact (by exact_mod_cast this : (r : ℝ) ≤ (L : ℝ)).trans hL_le
  have hLcap_nn : (0 : ℝ) ≤ (Lcap (d + 1) : ℝ) := Nat.cast_nonneg _
  have hLn_le : (L : ℝ) * (n : ℝ) ≤
      (Lcap (d + 1) : ℝ) * (((2 * P1 (d + 1) + 4 * (P2 (d + 1) * P2 (d + 1)) : ℕ) : ℝ) * Mlog) := by
    exact mul_le_mul hL_le hn_bound (Nat.cast_nonneg n) hLcap_nn
  dsimp only [C]
  push_cast at hLn_le ⊢
  dsimp only [Mlog] at hLn_le hMlog_ge1 ⊢
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  nlinarith
