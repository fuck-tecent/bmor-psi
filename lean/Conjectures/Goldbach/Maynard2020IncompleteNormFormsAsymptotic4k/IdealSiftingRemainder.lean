import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealMertens
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealDivisors
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ComparisonIdeals

namespace MaynardSquarefreeNormSupport

open NumberField Finset MaynardPrimeSupport MaynardIdealMertens
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem dvd_norm_iff {p : ℕ} (hp : p.Prime) (I : Ideal (𝓞 K)) :
    p ∣ I.absNorm ↔ ∃ P ∈ above K p, P ∣ I := by
  constructor
  · intro h
    obtain ⟨P,hmax,hover,hdiv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I h
    exact ⟨P,(mem_above K).mpr ⟨hmax.isPrime,⟨hover.symm⟩⟩,hdiv⟩
  · rintro ⟨P,hP,hdiv⟩
    rw [←below_of_mem_above K hP]
    exact (Int.absNorm_under_dvd_absNorm P).trans (map_dvd Ideal.absNorm hdiv)

private theorem prime_above {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)} (hP : P ∈ above K p) :
    Prime P := by
  have h := (mem_above K).mp hP
  exact Ideal.prime_of_isPrime
    (Ideal.ne_bot_of_mem_primesOver (Ideal.span_singleton_eq_bot.not.mpr
      (Int.natCast_ne_zero.mpr hp.ne_zero)) h) h.1

private theorem above_card (K : Type*) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    (above K p).card ≤ Module.finrank ℚ K := by
  let J : Ideal ℤ := Ideal.span {(p:ℤ)}
  let _ : J.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  have hs : (↑(above K p) : Set (Ideal (𝓞 K))) = J.primesOver (𝓞 K) := by
    ext P
    exact mem_above K
  rw [← Set.ncard_coe_finset, hs]
  exact MaynardPureNorm.primes_above_card_le K J

omit [NumberField K] in
private theorem combine_dvd {P D I : Ideal (𝓞 K)} (hp : Prime P) (hd : ¬P ∣ D) :
    D*P ∣ I ↔ D ∣ I ∧ P ∣ I := by
  constructor
  · exact fun h => ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩
  · rintro ⟨⟨J,rfl⟩,h⟩
    exact mul_dvd_mul_left _ ((hp.dvd_or_dvd h).resolve_left hd)

private noncomputable def selected (S T : Finset (Ideal (𝓞 K))) (D : Ideal (𝓞 K)) :
    Finset (Ideal (𝓞 K)) :=
  S.filter (fun I => D ∣ I ∧ ∃ P ∈ T, P ∣ I)

omit [NumberField K] in
private theorem insert_identity (S T : Finset (Ideal (𝓞 K))) {P D : Ideal (𝓞 K)}
    (hp : Prime P) (hd : ¬P ∣ D) :
    ((selected S (insert P T) D).card:ℝ) + (selected S T (D*P)).card =
      ((S.filter fun I => D*P ∣ I).card:ℝ) + (selected S T D).card := by
  classical
  let A := S.filter (fun I => D*P ∣ I)
  let B := selected S T D
  have hu : A ∪ B = selected S (insert P T) D := by
    ext I
    simp only [A, B, selected, mem_union, mem_filter, combine_dvd hp hd, exists_mem_insert]
    tauto
  have hi : A ∩ B = selected S T (D*P) := by
    ext I
    simp only [A, B, selected, mem_inter, mem_filter, combine_dvd hp hd]
    tauto
  have hc := card_union_add_card_inter A B
  rw [hu,hi] at hc
  exact_mod_cast hc

private theorem difference_step (a b c e v w u B E : ℝ) (he : a+e=b+c)
    (hb : |b-v*w| ≤ E) (hc : |c-v*(1-u)| + E ≤ B) (hd : |e-v*w*(1-u)| + E ≤ B) :
    |a-v*(1-(1-w)*u)| + E ≤ 2*B := by
  have h : a-v*(1-(1-w)*u) = (b-v*w) + (c-v*(1-u)) - (e-v*w*(1-u)) := by
    linear_combination he
  rw [h]
  have hu := (abs_sub ((b-v*w)+(c-v*(1-u))) (e-v*w*(1-u))).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  linarith only [hu,hb,hc,hd]

private theorem union_error (S : Finset (Ideal (𝓞 K))) (V E : ℝ)
    (R : Ideal (𝓞 K) → Prop) (happrox : ∀ D, R D →
      |((S.filter (fun I => D ∣ I)).card:ℝ) - V/(D.absNorm:ℝ)| ≤ E)
    (T : Finset (Ideal (𝓞 K))) (hT : ∀ P ∈ T, Prime P)
    (hstable : ∀ D, R D → ∀ P ∈ T, R (D*P)) (D : Ideal (𝓞 K)) (hD : R D)
    (havoid : ∀ P ∈ T, ¬P ∣ D) :
    |((selected S T D).card:ℝ) - V/(D.absNorm:ℝ) *
      (1-∏ P ∈ T, (1-(P.absNorm:ℝ)⁻¹))| + E ≤ (2:ℝ)^T.card * E := by
  classical
  induction T using Finset.induction_on generalizing D with
  | empty => simp [selected]
  | @insert P T hp ih =>
    have hpr := hT P (mem_insert_self ..)
    have hnd := havoid P (mem_insert_self ..)
    have hT' : ∀ Q ∈ T, Prime Q := fun Q hQ => hT Q (mem_insert_of_mem hQ)
    have hs : ∀ J, R J → ∀ Q ∈ T, R (J*Q) :=
      fun J hJ Q hQ => hstable J hJ Q (mem_insert_of_mem hQ)
    have hD' := hstable D hD P (mem_insert_self ..)
    have hn : ∀ Q ∈ T, ¬Q ∣ D := fun Q hQ => havoid Q (mem_insert_of_mem hQ)
    have hn' (Q : Ideal (𝓞 K)) (hq : Q ∈ T) : ¬Q ∣ D*P := by
      intro hd
      have hqp := ((hT' Q hq).dvd_or_dvd hd).resolve_left (hn Q hq)
      have he := associated_iff_eq.mp ((hT' Q hq).associated_of_dvd hpr hqp)
      exact hp (he ▸ hq)
    have hc := ih hT' hs D hD hn
    have he := ih hT' hs (D*P) hD' hn'
    have hb := happrox (D*P) hD'
    have hnorm : V / ((D*P).absNorm:ℝ) = V / (D.absNorm:ℝ) * (P.absNorm:ℝ)⁻¹ := by
      rw [map_mul, Nat.cast_mul, ←div_div, div_eq_mul_inv _ (P.absNorm:ℝ)]
    rw [hnorm] at he hb
    rw [prod_insert hp,card_insert_of_notMem hp,pow_succ',mul_assoc]
    exact difference_step _ _ _ _ _ _ _ _ _ (insert_identity S T hpr hnd) hb hc he

private noncomputable def normRows (S : Finset (Ideal (𝓞 K))) (P : Finset ℕ) :
    Finset (Ideal (𝓞 K)) :=
  S.filter fun I => ∀ p ∈ P, p ∣ I.absNorm

private def avoids (P : Finset ℕ) (D : Ideal (𝓞 K)) : Prop :=
  D ≠ ⊥ ∧ ∀ p ∈ P, ∀ J ∈ above K p, ¬J ∣ D

private theorem avoids_mul {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {p : ℕ} (hp : Nat.Prime p) (hpP : p ∉ P) (D : Ideal (𝓞 K)) (hD : avoids P D)
    (J : Ideal (𝓞 K)) (hJ : J ∈ above K p) : avoids P (D*J) := by
  have hpr := prime_above hp hJ
  refine ⟨mul_ne_zero hD.1 hpr.ne_zero, ?_⟩
  intro q hq Q hQ hdiv
  have hprime := prime_above (hP q hq) hQ
  have he := associated_iff_eq.mp
    (hprime.associated_of_dvd hpr ((hprime.dvd_or_dvd hdiv).resolve_left (hD.2 q hq Q hQ)))
  have hpq : p=q := (below_of_mem_above K (he ▸ hJ : Q ∈ above K p)).symm.trans (below_of_mem_above K hQ)
  exact hpP (hpq ▸ hq)

private theorem row_insert (S : Finset (Ideal (𝓞 K))) (D : Ideal (𝓞 K))
    (P : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    (normRows S (insert p P)).filter (fun I => D ∣ I) = selected (normRows S P) (above K p) D := by
  ext I
  simp only [normRows,selected,mem_filter,forall_mem_insert,dvd_norm_iff hp]
  tauto

private theorem all_rows (S : Finset (Ideal (𝓞 K))) {V E : ℝ} (hE : 0 ≤ E)
    (hD : ∀ D : Ideal (𝓞 K), D ≠ ⊥ →
      |((S.filter (fun I => D ∣ I)).card:ℝ) - V/(D.absNorm:ℝ)| ≤ E)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (D : Ideal (𝓞 K)) (ha : avoids P D) :
    |(((normRows S P).filter fun I => D ∣ I).card:ℝ) -
      V * (∏ p ∈ P, (1-primeIdealEulerFactor K p)) / (D.absNorm:ℝ)| ≤
        (∏ p ∈ P, (p:ℝ))^(Module.finrank ℚ K) * E := by
  classical
  induction P using Finset.induction_on generalizing D with
  | empty => simpa [normRows] using hD D ha.1
  | @insert p P hpP ih =>
    have hp := hP p (mem_insert_self ..)
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (mem_insert_of_mem hq)
    let U := V * ∏ q ∈ P, (1-primeIdealEulerFactor K q)
    let B := (∏ q ∈ P, (q:ℝ))^(Module.finrank ℚ K) * E
    have hb : 0 ≤ B := mul_nonneg (pow_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) _) hE
    have hh : avoids P D := ⟨ha.1,fun q hq => ha.2 q (mem_insert_of_mem hq)⟩
    have h := union_error (normRows S P) U B (avoids P) (ih hP') (above K p)
      (fun _ h => prime_above hp h) (avoids_mul hP' hp hpP) D hh (ha.2 p (mem_insert_self ..))
    have hpow : (2:ℝ)^(above K p).card ≤ (p:ℝ)^(Module.finrank ℚ K) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (above_card K hp)).trans
        (Nat.pow_le_pow_left hp.two_le _)
    rw [row_insert S D P hp,prod_insert hpP,prod_insert hpP,primeIdealEulerFactor_eq,mul_pow,
      mul_assoc ((p:ℝ)^(Module.finrank ℚ K))]
    rw [show V * ((1-∏ J ∈ above K p, (1-(J.absNorm:ℝ)⁻¹)) *
        ∏ q ∈ P, (1-primeIdealEulerFactor K q)) / (D.absNorm:ℝ) =
        U / (D.absNorm:ℝ) * (1-∏ J ∈ above K p, (1-(J.absNorm:ℝ)⁻¹)) by unfold U; ring]
    exact (le_add_of_nonneg_right hb).trans (h.trans (mul_le_mul_of_nonneg_right hpow hb))

theorem norm_support_error (K : Type*) [Field K] [NumberField K] (S : Finset (Ideal (𝓞 K)))
    (_hS : ∀ I ∈ S, I ≠ ⊥) {V E : ℝ}
    (hD : ∀ D : Ideal (𝓞 K), D ≠ ⊥ →
      |((S.filter (fun I => D ∣ I)).card:ℝ) - V/(D.absNorm:ℝ)| ≤ E)
    {d : ℕ} (hd : Squarefree d) :
    |((S.filter (fun I => d ∣ I.absNorm)).card:ℝ) -
      V*(∏ p ∈ d.primeFactors, (1-primeIdealEulerFactor K p))| ≤
      (d:ℝ)^(Module.finrank ℚ K)*E := by
  classical
  have hone : (1 : Ideal (𝓞 K)) ≠ ⊥ := one_ne_zero
  have hE : 0 ≤ E := (abs_nonneg _).trans (hD 1 hone)
  have ha : avoids d.primeFactors (1 : Ideal (𝓞 K)) :=
    ⟨hone,fun _ hp _ hJ => (prime_above (Nat.prime_of_mem_primeFactors hp) hJ).not_dvd_one⟩
  have h := all_rows S hE hD d.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) 1 ha
  have hnorm : normRows S d.primeFactors = S.filter (fun I => d ∣ I.absNorm) := by
    apply filter_congr
    intro I _
    constructor
    · intro hf
      have ht := Finset.prod_primes_dvd I.absNorm
        (s:=d.primeFactors) (fun _ h => (Nat.prime_of_mem_primeFactors h).prime) hf
      rwa [Nat.prod_primeFactors_of_squarefree hd] at ht
    · exact fun h _ hp => (Nat.mem_primeFactors.mp hp).2.1.trans h
  have he : (∏ p ∈ d.primeFactors, (p:ℝ)) = d := by
    rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hd]
  simpa only [one_dvd,filter_true,map_one,Nat.cast_one,div_one,hnorm,he] using h

end MaynardSquarefreeNormSupport

namespace MaynardIdealSifting

open NumberField CMGold MaynardComparison MaynardIdealMertens MaynardIdealDesmooth Finset
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

noncomputable def saving : ℝ := 1 / (4 * (Module.finrank ℚ K:ℝ))

theorem saving_pos : 0 < saving K := by
  have hd : 0 < (Module.finrank ℚ K:ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  unfold saving
  positivity

theorem saving_le : saving K ≤ 1/4 := by
  have hd : (1:ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private theorem norm_pos {D : Ideal (𝓞 K)} (hD : D ≠ ⊥) :
    0 < (D.absNorm:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD))

theorem ball_multiples_eq {Y : ℝ} (hY : 0 ≤ Y) {D : Ideal (𝓞 K)} (hD : D ≠ ⊥) :
    ((idealBall K ⌊Y⌋₊).filter (fun I => D ∣ I)).card =
      (idealBall K ⌊Y / D.absNorm⌋₊).card := by
  have hp := norm_pos K hD
  have hs (J : Ideal (𝓞 K)) :
      J ∈ idealBall K ⌊Y / D.absNorm⌋₊ ↔ D * J ∈ idealBall K ⌊Y⌋₊ := by
    rw [mem_idealBall, mem_idealBall, Nat.le_floor_iff (div_nonneg hY hp.le), Nat.le_floor_iff hY,
      le_div_iff₀ hp, map_mul, Nat.cast_mul, mul_comm (D.absNorm:ℝ)]
    exact and_congr_left fun _ =>
      ⟨fun hJ => mul_ne_zero hD hJ,fun h hJ => h (by rw [hJ,mul_zero])⟩
  symm
  refine Finset.card_bij (fun J _ => D * J) ?_ ?_ ?_
  · exact fun J hJ => mem_filter.mpr ⟨(hs J).mp hJ,dvd_mul_right D J⟩
  · exact fun _ _ _ _ h => mul_left_cancel₀ hD h
  · intro I hI
    obtain ⟨hi, J,rfl⟩ := mem_filter.mp hI
    exact ⟨J,(hs J).mpr hi,rfl⟩

theorem ball_count_real :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 0 ≤ Y →
      |((idealBall K ⌊Y⌋₊).card : ℝ) - dedekindZeta_residue K * Y| ≤ C * Y^(1-saving K) := by
  obtain ⟨C,hC,h⟩ := ideal_count_explicit K
  have hr := dedekindZeta_residue_pos K
  have hs := saving_le K
  have hδ : 0 ≤ 1 - saving K := by linarith
  refine ⟨C + dedekindZeta_residue K, by positivity, ?_⟩
  intro Y hY
  by_cases h1 : 1 ≤ Y
  · have hN : 1 ≤ ⌊Y⌋₊ := Nat.floor_pos.mpr h1
    have hN' := Nat.floor_le hY
    have hle : Y - ⌊Y⌋₊ ≤ Y^(1-saving K) :=
      (show Y - (⌊Y⌋₊:ℝ) ≤ 1 by linarith [Nat.lt_floor_add_one Y]).trans (Real.one_le_rpow h1 hδ)
    apply (abs_sub_le _ ((⌊Y⌋₊:ℝ) * dedekindZeta_residue K) _).trans
    rw [add_mul]
    apply add_le_add
    · exact (h _ hN).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hN' hδ)
        (zero_le_one.trans hC))
    · rw [mul_comm (⌊Y⌋₊:ℝ), ← mul_sub, abs_mul, abs_of_pos hr, abs_of_nonpos (sub_nonpos.mpr hN'),
        neg_sub]
      exact mul_le_mul_of_nonneg_left hle hr.le
  · have hzero : idealBall K ⌊Y⌋₊ = ∅ := by
      rw [Nat.floor_eq_zero.mpr (lt_of_not_ge h1)]
      apply eq_empty_iff_forall_notMem.mpr
      intro I hi
      obtain ⟨hI,hI'⟩ := mem_idealBall.mp hi
      exact hI (Ideal.absNorm_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hI'))
    rw [hzero,card_empty,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg hr.le hY)]
    have he := Real.self_le_rpow_of_le_one hY (le_of_not_ge h1) (sub_le_self 1 (saving_pos K).le)
    exact mul_le_mul (le_add_of_nonneg_left (zero_le_one.trans hC)) he hY (by positivity)

theorem scaled_ball_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 0 ≤ Y → ∀ D : Ideal (𝓞 K), D ≠ ⊥ →
      |(((idealBall K ⌊Y⌋₊).filter (fun I => D ∣ I)).card : ℝ) -
          (dedekindZeta_residue K * Y) / D.absNorm| ≤ C * (Y / D.absNorm)^(1-saving K) := by
  obtain ⟨C,hC,h⟩ := ball_count_real K
  refine ⟨C,hC,fun Y hY D hD => ?_⟩
  rw [ball_multiples_eq K hY hD,mul_div_assoc]
  exact h _ (div_nonneg hY (norm_pos K hD).le)

theorem ball_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 0 ≤ Y → ∀ D : Ideal (𝓞 K), D ≠ ⊥ →
      |(((idealBall K ⌊Y⌋₊).filter (fun I => D ∣ I)).card : ℝ) -
          (dedekindZeta_residue K * Y) / D.absNorm| ≤ C * Y^(1-saving K) := by
  obtain ⟨C,hC,h⟩ := scaled_ball_remainder K
  have hδ : 0 ≤ 1 - saving K := by linarith [saving_le K]
  refine ⟨C,hC,fun Y hY D hD => ?_⟩
  have hD' : (1:ℝ) ≤ D.absNorm := by
    exact_mod_cast (show 1 ≤ D.absNorm from Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD))
  exact (h Y hY D hD).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (div_le_self hY hD') hδ) hC.le)

private theorem window_multiple_count (n : ℕ) {a b : ℝ} (hab : a ≤ b) (X : ℕ)
    (D : Ideal (𝓞 K)) :
    (((window K n a b X).filter (fun I => D ∣ I)).card : ℝ) =
      (((idealBall K ⌊b*(X:ℝ)^n⌋₊).filter (fun I => D ∣ I)).card : ℝ) -
      (((idealBall K ⌊a*(X:ℝ)^n⌋₊).filter (fun I => D ∣ I)).card : ℝ) := by
  have hs := idealBall_mono (K:=K) (Nat.floor_mono (mul_le_mul_of_nonneg_right hab
    (show 0 ≤ (X:ℝ)^n by positivity)))
  have hsub := filter_subset_filter (fun I => D ∣ I) hs
  have heq : (window K n a b X).filter (fun I => D ∣ I) =
      (idealBall K ⌊b*(X:ℝ)^n⌋₊).filter (fun I => D ∣ I) \
      (idealBall K ⌊a*(X:ℝ)^n⌋₊).filter (fun I => D ∣ I) := by
    ext I
    simp only [window,mem_filter,Finset.mem_sdiff]
    tauto
  rw [heq,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]

theorem scaled_window_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b →
      ∀ X : ℕ, ∀ D : Ideal (𝓞 K), D ≠ ⊥ →
      |(((window K n a b X).filter (fun I => D ∣ I)).card : ℝ) -
        dedekindZeta_residue K * ((b-a)*(X:ℝ)^n) / D.absNorm| ≤
          C * (b*(X:ℝ)^n / D.absNorm)^(1-saving K) := by
  obtain ⟨C,hC,h⟩ := scaled_ball_remainder K
  have hδ : 0 ≤ 1 - saving K := by linarith [saving_le K]
  refine ⟨2*C,by positivity,fun n a b ha hab X D hD => ?_⟩
  have ha' : 0 ≤ a*(X:ℝ)^n := by positivity
  have hab' := mul_le_mul_of_nonneg_right hab (show 0 ≤ (X:ℝ)^n by positivity)
  have hb' := ha'.trans hab'
  have hlow := (h _ ha' D hD).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hab' (norm_pos K hD).le) hδ) hC.le)
  rw [window_multiple_count K n hab X D, sub_mul, mul_sub, sub_div, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (h _ hb' D hD) hlow).trans_eq (by ring))

theorem window_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b →
      ∀ X : ℕ, ∀ D : Ideal (𝓞 K), D ≠ ⊥ →
      |(((window K n a b X).filter (fun I => D ∣ I)).card : ℝ) -
        dedekindZeta_residue K * ((b-a)*(X:ℝ)^n) / D.absNorm| ≤
          C * (b*(X:ℝ)^n)^(1-saving K) := by
  obtain ⟨C,hC,h⟩ := scaled_window_remainder K
  have hδ : 0 ≤ 1 - saving K := by linarith [saving_le K]
  refine ⟨C,hC,fun n a b ha hab X D hD => ?_⟩
  have hb := ha.trans hab
  have hD' : (1:ℝ) ≤ D.absNorm := by
    exact_mod_cast (show 1 ≤ D.absNorm from Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD))
  exact (h n a b ha hab X D hD).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (div_le_self (by positivity) hD') hδ) hC.le)

theorem ball_squarefree_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 0 ≤ Y → ∀ d : ℕ, Squarefree d →
      |(((idealBall K ⌊Y⌋₊).filter (fun I => d ∣ I.absNorm)).card : ℝ) -
        dedekindZeta_residue K * Y * ∏ p ∈ d.primeFactors, (1-primeIdealEulerFactor K p)| ≤
          C * (d:ℝ)^(Module.finrank ℚ K) * Y^(1-saving K) := by
  obtain ⟨C,hC,h⟩ := ball_remainder K
  refine ⟨C,hC,fun Y hY d hd => ?_⟩
  have H := MaynardSquarefreeNormSupport.norm_support_error K (idealBall K ⌊Y⌋₊)
    (fun _ hi => (mem_idealBall.mp hi).1) (h Y hY) hd
  exact H.trans_eq (by ring)

theorem window_squarefree_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b →
      ∀ X d : ℕ, Squarefree d →
      |(((window K n a b X).filter (fun I => d ∣ I.absNorm)).card : ℝ) -
        dedekindZeta_residue K * ((b-a)*(X:ℝ)^n) *
          ∏ p ∈ d.primeFactors, (1-primeIdealEulerFactor K p)| ≤
          C * (d:ℝ)^(Module.finrank ℚ K) * (b*(X:ℝ)^n)^(1-saving K) := by
  obtain ⟨C,hC,h⟩ := window_remainder K
  refine ⟨C,hC,fun n a b ha hab X d hd => ?_⟩
  have H := MaynardSquarefreeNormSupport.norm_support_error K (window K n a b X)
    (fun _ hi => (mem_idealBall.mp (Finset.mem_sdiff.mp hi).1).1) (h n a b ha hab X) hd
  exact H.trans_eq (by ring)

theorem window_sieve_density :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b →
      ∀ X d : ℕ, Squarefree d →
      |(((window K n a b X).filter (fun I => d ∣ I.absNorm)).card : ℝ) -
        ((window K n a b X).card:ℝ) * ∏ p ∈ d.primeFactors, (1-primeIdealEulerFactor K p)| ≤
          C * (d:ℝ)^(Module.finrank ℚ K) * (b*(X:ℝ)^n)^(1-saving K) := by
  obtain ⟨C,hC,h⟩ := window_remainder K
  refine ⟨2*C,by positivity,fun n a b ha hab X d hd => ?_⟩
  let S := window K n a b X
  let V := dedekindZeta_residue K * ((b-a)*(X:ℝ)^n)
  let E := C * (b*(X:ℝ)^n)^(1-saving K)
  have h0 : |(S.card:ℝ) - V| ≤ E := by
    simpa only [S,V,E,one_dvd,filter_true,map_one,Nat.cast_one,div_one] using
      h n a b ha hab X 1 (show (1:Ideal (𝓞 K)) ≠ ⊥ from one_ne_zero)
  have hmul (D : Ideal (𝓞 K)) (hD : D ≠ ⊥) :
      |((S.filter (fun I => D ∣ I)).card:ℝ) - (S.card:ℝ)/D.absNorm| ≤ 2*E := by
    have hD' : (1:ℝ) ≤ D.absNorm := by
      exact_mod_cast (show 1 ≤ D.absNorm from Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD))
    have hdiff : |V / D.absNorm - (S.card:ℝ)/D.absNorm| ≤ E := by
      rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg D.absNorm : (0:ℝ) ≤ D.absNorm),
        abs_sub_comm]
      exact (div_le_self (abs_nonneg _) hD').trans h0
    apply (abs_sub_le _ (V/D.absNorm) _).trans
    rw [two_mul]
    exact add_le_add (h n a b ha hab X D hD) hdiff
  have H := MaynardSquarefreeNormSupport.norm_support_error K S
    (fun _ hi => (mem_idealBall.mp (Finset.mem_sdiff.mp hi).1).1) hmul hd
  exact H.trans_eq (by unfold E; ring)

end MaynardIdealSifting
