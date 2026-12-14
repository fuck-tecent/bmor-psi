import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS1Energy
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS2Bad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispScales
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkDefs

open Finset SwitchSqrt
open scoped Classical

namespace TwinSwitch.Disp

private lemma s1_totient_inv_le {x : ℝ} {q t Q D : ℕ}
    (hq : 0 < q) (ht : 0 < t) (hQ : 0 < Q) (hD : 0 < D)
    (hq' : (q:ℝ) ≤ x) (ht' : (t:ℝ) ≤ x) (hqt : Q ≤ 2*q) (hdt : D ≤ t) :
    (1:ℝ)/((q*t).totient:ℝ) ≤ (8*(1+Real.log x))/((Q:ℝ)*D) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD
  have hφ : (0:ℝ) < (q*t).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq ht)
  have hlog : (q:ℝ)*t / ((q*t).totient:ℝ) ≤ 4*(1+Real.log x) := by
    rw [← Nat.cast_mul]
    refine (div_totient_le_two_log_add_one (q*t) (Nat.mul_pos hq ht)).trans ?_
    rw [Nat.cast_mul, Real.log_mul hq0.ne' ht0.ne']
    linarith [Real.log_le_log hq0 hq', Real.log_le_log ht0 ht']
  have hd : (Q:ℝ)*D ≤ 2*((q:ℝ)*t) := by
    calc
      _ ≤ (2*(q:ℝ))*t := mul_le_mul (by exact_mod_cast hqt) (by exact_mod_cast hdt)
        hD0.le (by positivity)
      _ = _ := by ring
  apply (div_le_div_iff₀ hφ (mul_pos hQ0 hD0)).mpr
  rw [one_mul]
  have hh := (div_le_iff₀ hφ).mp hlog
  linarith

/-- Both parts of the first smooth moment have the same dispersion scale. -/
theorem firstOne_normalized :
    ∃ C : ℝ, 0 < C ∧ ∀ {x margin Y B : ℝ} {M N Q R S L W K : ℕ}
      {I T : Finset ℕ} {β : ℕ → ℂ},
      ScaleBounds x margin Y M N Q R S → L < W → 2 ≤ W →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) → T ⊆ bulkT R S →
      (∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p) →
      (∀ n : ℕ, (n:ℝ) ≤ x^10 → n.divisors.card ≤ K) →
      0 ≤ B → (∀ t ∈ T, ‖β t‖ ≤ B) →
      ‖firstOne I T β Q M L - fixedZero1 I T β Q M L‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q * C * B^2 * (1+(L:ℝ))^6 * (1+Real.log x)^2 *
          ((K:ℝ)/M + 1/W) := by
  obtain ⟨C,hC,h⟩ := norm_firstOne_sub_zeroOneFull
  refine ⟨3072*C+4608,by positivity,?_⟩
  intro x margin Y B M N Q R S L W K I T β sc hLW hW hi hT hr hτ hB hβ
  let D := R*S
  have g : S2Good I T Q D L W := by
    refine ⟨sc.eTwo.hq,sc.eTwo.tpos,hLW,?_,?_⟩
    · intro i h
      exact ⟨(hi i h).1, sc.q_lt.trans (hi i h).2.1, sc.rs_lt.trans (hi i h).2.1⟩
    · intro s h
      obtain ⟨hs,hs'⟩ := mem_filter.mp (hT h)
      exact ⟨hs,hs',hr s h⟩
  have hI : I ⊆ Ioc N (2*N) := fun i h => mem_Ioc.mpr (hi i h).2
  have hcI := s1_card_short hI
  have hcT : (T.card:ℝ) ≤ 4*(D:ℝ) := by
    exact_mod_cast (card_le_card (fun t ht => (g.secondary t ht).1 : T ⊆ Icc D (4*D))).trans
      (show (Icc D (4*D)).card ≤ 4*D by
        have := g.hR
        rw [Nat.card_Icc]
        omega)
  have hQ : (0:ℝ) < Q := by exact_mod_cast g.hQ
  have hD : (0:ℝ) < D := by exact_mod_cast g.hR
  have hM : (0:ℝ) < M := by exact_mod_cast sc.eTwo.hm
  have hW0 : (0:ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hx : 1 ≤ x := (show 1 ≤ (N:ℝ) by exact_mod_cast sc.eTwo.hn.le).trans sc.eTwo.hnhi
  have hlog := Real.log_nonneg hx
  let U := 1+Real.log x
  have hU : 1 ≤ U := by dsimp [U]; linarith
  have hqx (q : ℕ) (hq : q ∈ ETwo.qWindow Q) : (q:ℝ) ≤ x :=
    ((Nat.cast_le (α := ℝ)).mpr ((mem_Icc.mp (mem_filter.mp hq).1).2.trans sc.q_lt.le)).trans
      sc.eTwo.hnhi
  have hdx : ((4*D:ℕ):ℝ) ≤ x :=
    ((Nat.cast_le (α := ℝ)).mpr sc.rs_lt.le).trans sc.eTwo.hnhi
  have htx (t : ℕ) (ht : t ∈ T) : (t:ℝ) ≤ x :=
    ((Nat.cast_le (α := ℝ)).mpr (mem_Icc.mp (g.secondary t ht).1).2).trans hdx
  have hφ (q : ℕ) (hq : q ∈ ETwo.qWindow Q) (t : ℕ) (ht : t ∈ T) :
      (1:ℝ)/((q*t).totient:ℝ) ≤ (8*U)/((Q:ℝ)*D) :=
    s1_totient_inv_le (S2Good.mod_pos hq) (g.sec_pos ht) g.hQ g.hR
      (hqx q hq) (htx t ht) (mem_filter.mp hq).2.1 (mem_Icc.mp (g.secondary t ht).1).1
  have hdv (q : ℕ) (hq : q ∈ ETwo.qWindow Q) (r : ℕ) (hr' : r ∈ T)
      (s : ℕ) (hs' : s ∈ T) :
      ((q*r).lcm (q*s)).divisors.card ≤ K := by
    apply hτ
    have hpos := Nat.mul_pos (Nat.mul_pos (S2Good.mod_pos hq) (g.sec_pos hr'))
      (Nat.mul_pos (S2Good.mod_pos hq) (g.sec_pos hs'))
    calc
      _ ≤ (((q*r)*(q*s):ℕ):ℝ) := by
        exact_mod_cast Nat.le_of_dvd hpos (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      _ ≤ x^4 := by
        push_cast
        rw [show x^4 = (x*x)*(x*x) by ring]
        gcongr
        · exact hqx q hq
        · exact htx r hr'
        · exact hqx q hq
        · exact htx s hs'
      _ ≤ x^10 := pow_le_pow_right₀ hx (by norm_num)
  let A := B^2*C*(L:ℝ)^6*(K:ℝ)*(N:ℝ)^2*((8*U)/((Q:ℝ)*D))^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hE₁ : ‖firstOne I T β Q M L - zeroOneFull I T β Q M L‖ ≤
      (N:ℝ)^2/Q * (3072*C) * B^2 * (1+(L:ℝ))^6 * U^2 * (K:ℝ) := by
    refine (h I T β Q M L sc.eTwo.hm (fun t ht => ⟨g.sec_pos ht,(g.secondary t ht).2.1⟩)
      (fun _ hq _ ht => g.conductor hq ht) (fun _ hq _ ht => g.short_both hq ht)).trans ?_
    calc
      _ ≤ ∑ _q ∈ ETwo.qWindow Q, ∑ _r ∈ T, ∑ _s ∈ T, A := by
        refine sum_le_sum fun q hq => sum_le_sum fun r hr' => sum_le_sum fun s hs' => ?_
        rw [show A = B*B*(C*(L:ℝ)^2*(K:ℝ)*((L:ℝ)^2*N)^2 *
          ((8*U)/((Q:ℝ)*D))*((8*U)/((Q:ℝ)*D))) by dsimp [A]; ring]
        rw [show ∀ a b c : ℝ, a / (b*c) = a * (1/b) * (1/c) by intros; ring]
        let V := (8*U)/((Q:ℝ)*D)
        let Vr := (1:ℝ)/((q*r).totient:ℝ)
        let Vs := (1:ℝ)/((q*s).totient:ℝ)
        have hVr : 0 ≤ Vr := by dsimp [Vr]; positivity
        have hVs : 0 ≤ Vs := by dsimp [Vs]; positivity
        have hV : 0 ≤ V := by dsimp [V,U]; positivity
        change ‖β r‖*‖β s‖*(C*(L:ℝ)^2*(((q*r).lcm (q*s)).divisors.card:ℝ)*
            ((L:ℝ)^2*I.card)^2*Vr*Vs) ≤
          B*B*(C*(L:ℝ)^2*(K:ℝ)*((L:ℝ)^2*N)^2*V*V)
        gcongr <;> first | exact hβ r hr' | exact hβ s hs' |
          exact_mod_cast hdv q hq r hr' s hs' | exact hφ q hq r hr' | exact hφ q hq s hs'
      _ ≤ 3*(Q:ℝ)*(4*(D:ℝ)*(4*(D:ℝ)*A)) := by
        simp only [sum_const, nsmul_eq_mul]
        gcongr
        exact s1_qWindow_card Q
      _ = (N:ℝ)^2/Q * (3072*C) * B^2 * (L:ℝ)^6 * U^2 * (K:ℝ) := by
        dsimp [A]
        field_simp
        ring
      _ ≤ _ := by gcongr; linarith
  have hE₂ : ‖zeroOneFull I T β Q M L - fixedZero1 I T β Q M L‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q * 4608 * B^2 * (1+(L:ℝ))^6 * U^2 * (1/W) := by
    refine (norm_zeroOneFull_sub_fixedZero1_le I T β Q M L D W
      (fun q => ‖s1Energy I L q‖) B g.hR hW hB (fun t ht => (g.secondary t ht).1)
      hβ hr (fun _ _ => le_rfl)).trans ?_
    have hb : ‖bumpHat 0‖ ≤ 2 := by
      obtain ⟨b,hb,hb',he⟩ := bumpHat_zero_real
      rw [he, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hb)]
      exact hb'
    have hD1n : 0 < 4*D := Nat.mul_pos (by decide) g.hR
    have hD1 : (0:ℝ) < ((4*D:ℕ):ℝ) := by exact_mod_cast hD1n
    have hDlog : 2*Real.log ((4*D:ℕ):ℝ)+1 ≤ 2*U := by
      dsimp [U]
      linarith [Real.log_le_log hD1 hdx]
    have hDlog0 : 0 ≤ 2*Real.log ((4*D:ℕ):ℝ)+1 := by
      have h' : (1:ℝ) ≤ ((4*D:ℕ):ℝ) := by exact_mod_cast hD1n
      linarith [Real.log_nonneg h']
    have hWinv : (1:ℝ)/((W-1:ℕ):ℝ) ≤ 2/W := by
      have h' : (0:ℝ) < ↑(W-1) := by exact_mod_cast (show 0 < W-1 by omega)
      have h'' : (2:ℝ) ≤ W := by exact_mod_cast hW
      rw [div_le_div_iff₀ h' hW0, one_mul, Nat.cast_sub (by omega : 1 ≤ W)]
      push_cast
      linarith
    calc
      _ = (16*(M:ℝ)*‖bumpHat 0‖*B^2*(2*Real.log ((4*D:ℕ):ℝ)+1)*
          (1/((W-1:ℕ):ℝ))) * (∑ q ∈ ETwo.qWindow Q, ‖s1Energy I L q‖/(q:ℝ)) := by ring
      _ ≤ (16*(M:ℝ)*2*B^2*(2*U)*(2/(W:ℝ)))*(36*(N:ℝ)^2/Q) := by
        gcongr
        exact s1Energy_div_sum_le I N Q L g.hQ hI sc.q_lt.le (fun _ hq => g.short_main hq)
      _ = (M:ℝ)*(N:ℝ)^2/Q * 4608 * B^2 * U * (1/W) := by ring
      _ ≤ _ := by
        have hU' : U ≤ U^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hU) (show 0 ≤ U by linarith)]
        have hL' : (1:ℝ) ≤ (1+(L:ℝ))^6 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) L])
        calc
          _ = (M:ℝ)*(N:ℝ)^2/Q * 4608 * B^2 * 1 * U * (1/W) := by ring
          _ ≤ _ := by gcongr
  calc
    _ ≤ ‖firstOne I T β Q M L - zeroOneFull I T β Q M L‖ +
        ‖zeroOneFull I T β Q M L - fixedZero1 I T β Q M L‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add hE₁ hE₂
    _ ≤ (N:ℝ)^2/Q * (3072*C+4608) * B^2 * (1+(L:ℝ))^6 * U^2 * (K:ℝ) +
        (M:ℝ)*(N:ℝ)^2/Q * (3072*C+4608) * B^2 * (1+(L:ℝ))^6 * U^2 * (1/W) := by
      apply add_le_add <;> gcongr <;> linarith
    _ = _ := by dsimp [U]; field_simp

end TwinSwitch.Disp
