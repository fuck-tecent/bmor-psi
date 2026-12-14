import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.NormGrid
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.InteriorBoxes
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PreSieveMass
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealShortInterval
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.QuantitativeEuler
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.BrunPrimeBlocks
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.EdgePrimeMass
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealDivisors

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.SliceOscillation (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardBilinear

open Finset NumberField CMGold MaynardTruncated MaynardQuantitativeBrun
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {H z Z : ℕ} {B l u w x : ℝ}
  {D J : Ideal (𝓞 K)} {r : Ideal (𝓞 K) → ℕ}

omit [NumberField K] in
theorem sum_prefix (T U A : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (g : Ideal (𝓞 K) → ℝ) (J : Ideal (𝓞 K)) :
    (∑ D ∈ A, prefixWeight T U r g J D) =
      ∑ D ∈ T, g D * (if D ∈ A ∧ first U r D ≤ first U r J then (1:ℝ) else 0) := by
  calc
    _ = ∑ D ∈ A with D ∈ T, if first U r D ≤ first U r J then g D else 0 := by
      simp only [sum_filter,prefixWeight,ite_and]
    _ = _ := by
      rw [show A.filter (fun D => D ∈ T) = T.filter (fun D => D ∈ A) by ext; simp [and_comm],
        sum_filter]
      exact sum_congr rfl fun _ _ => by simp only [ite_and,mul_ite,mul_one,mul_zero]

def firstWindow (U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (B : ℝ)
    (V : Finset (Ideal (𝓞 K))) (J : Ideal (𝓞 K)) (x w : ℝ) : Finset (Ideal (𝓞 K)) :=
  (extending U r B V).filter fun P =>
    ((r P):WithTop ℕ) ≤ first U r J ∧ x < (P.absNorm:ℝ)*(modulus V).absNorm ∧
      (P.absNorm:ℝ)*(modulus V).absNorm ≤ x*(1+w)

theorem sum_crossing_window (hr : Set.InjOn r ↑(pool K H z u))
    (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hc : ∀ D ∈ crossed (pool K H z u) r B, (primorial Z).Coprime D.absNorm)
    (J : Ideal (𝓞 K)) :
    let U := pool K H z u
    (∑ D ∈ screenedWindow K Z x w, prefixWeight (crossed U r B) U r (parity U) J D) =
      ∑ V ∈ smallSets K H z u B, (-1:ℝ)^(V.card+1) * (firstWindow U r B V J x w).card := by
  intro U
  let f := fun D t => if D ∈ screenedWindow K Z x w ∧ t ≤ first U r J then (1:ℝ) else 0
  rw [sum_prefix]
  refine (sum_crossing_primes (B:=B) hr f).trans ?_
  apply sum_congr rfl
  intro V hv
  apply congrArg (_ * ·)
  rw [firstWindow,natCast_card_filter]
  apply sum_congr rfl
  intro P hp
  have hD : P * modulus V ∈ crossed U r B := by
    obtain ⟨ht,_,he,_⟩ := extend_mem hv hp
    exact mem_image.mpr ⟨_,ht,he⟩
  have h₀ := (crossed_in_range hD).1
  unfold f
  refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  rw [mem_screenedWindow K hx hw,and_iff_right h₀,and_iff_right (hc _ hD),map_mul,Nat.cast_mul]
  tauto

theorem sum_band_window (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hc : ∀ D ∈ bandColumns K H l u, (primorial Z).Coprime D.absNorm)
    (r : Ideal (𝓞 K) → ℕ) (J : Ideal (𝓞 K)) :
    let U := primePool K H u
    (∑ D ∈ screenedWindow K Z x w, prefixWeight (bandColumns K H l u) U r (fun _ => 1) J D) =
      ((U.filter fun P => (H:ℝ)^l < P.absNorm ∧ (r P:WithTop ℕ) ≤ first U r J ∧
        x < P.absNorm ∧ (P.absNorm:ℝ) ≤ x*(1+w)).card:ℝ) := by
  intro U
  let T := bandColumns K H l u
  have hprime (P) (hp : P ∈ U) : Prime P := by
    obtain ⟨h₀,hh,_⟩ := (mem_primePool K H u P).mp hp
    exact Ideal.prime_of_isPrime h₀ hh
  rw [sum_prefix]
  calc
    _ = ((T.filter fun P => (r P:WithTop ℕ) ≤ first U r J ∧
          x < P.absNorm ∧ (P.absNorm:ℝ) ≤ x*(1+w)).card:ℝ) := by
      rw [natCast_card_filter]
      apply sum_congr rfl
      intro P hp
      have hm := (mem_filter.mp hp).1
      rw [one_mul]
      refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
      rw [mem_screenedWindow K hx hw,and_iff_right (hprime P hm).ne_zero,
        and_iff_right (hc P hp),first_prime U r hprime hm]
      tauto
    _ = _ := by rw [show T = U.filter (fun P => (H:ℝ)^l < P.absNorm) from rfl,filter_filter]

theorem fiberMean_eq_window (hw : 0 < w) {Y : ℝ} (hy : normLeft w D * (1+w) ≤ Y)
    (z : ℕ) (q : Ideal (𝓞 K) → ℝ) :
    fiberMean ((idealBall K ⌊Y⌋₊).filter fun F => (primorial z).Coprime F.absNorm) (normCode w) q D =
      (∑ F ∈ screenedWindow K z (normLeft w D) w, q F) /
        (screenedWindow K z (normLeft w D) w).card := by
  let R := (idealBall K ⌊Y⌋₊).filter fun F => (primorial z).Coprime F.absNorm
  have hh : ∀ [d : DecidableEq ℤ], (R.filter fun F => normCode w F = normCode w D) =
      screenedWindow K z (normLeft w D) w := by
    intro d
    rw [←norm_fiber hw hy z]
    ext F
    simp only [R,mem_filter]
  rw [fiberMean]
  exact congrArg (fun A : Finset (Ideal (𝓞 K)) => (∑ F ∈ A, q F) / (A.card:ℝ))
    (@hh (Classical.typeDecidableEq ℤ))

theorem firstWindow_subset (hx : 0 ≤ x) (hw : 0 ≤ w)
    {V : Finset (Ideal (𝓞 K))} (hv : V ⊆ pool K H z u)
    (J : Ideal (𝓞 K)) (r : Ideal (𝓞 K) → ℕ) (B : ℝ) :
    firstWindow (pool K H z u) r B V J x w ⊆
      primeWindow K (x / (modulus V).absNorm) w := by
  have hm : 0 < ((modulus V).absNorm:ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (modulus_ne_zero hv)))
  intro P hp
  obtain ⟨hp,_,hl,hu⟩ := mem_filter.mp hp
  rw [mem_primeWindow K (div_nonneg hx hm.le) hw,div_lt_iff₀ hm,div_mul_eq_mul_div,le_div_iff₀ hm]
  exact ⟨prime_of_pool (mem_filter.mp hp).1,hl,hu⟩

end
end MaynardBilinear

namespace MaynardBilinear

open Finset NumberField MaynardTruncated MaynardQuantitativeBrun MaynardPreSieve
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {H : ℕ} {B l u τ w x d : ℝ}
  {J : Ideal (𝓞 K)} {r : Ideal (𝓞 K) → ℕ} {V U : Finset (Ideal (𝓞 K))}

def Slice (l u : ℝ) (U : Finset (Ideal (𝓞 K))) (J : Ideal (𝓞 K))
    (x w : ℝ) (A : Finset (Ideal (𝓞 K))) : Prop :=
  A ⊆ primeWindow K x w ∧
    (∀ P ∈ A, l < P.absNorm ∧ (P.absNorm:ℝ) ≤ u ∧
      ∀ Q ∈ U, Q ∣ J → P.absNorm ≤ Q.absNorm) ∧
    (∀ P ∈ primeWindow K x w, P.absNorm.Prime → l < P.absNorm → (P.absNorm:ℝ) < u →
      (∀ Q ∈ U, Q ∣ J → P.absNorm < Q.absNorm) → P ∈ A)

def cap (u : ℝ) (V : Finset (Ideal (𝓞 K))) :=
  (insert u (V.image fun P => (P.absNorm:ℝ))).min' (insert_nonempty ..)

theorem le_cap : x ≤ cap u V ↔ x ≤ u ∧ ∀ P ∈ V, x ≤ P.absNorm := by
  simp [cap,le_min'_iff]

theorem lt_cap : x < cap u V ↔ x < u ∧ ∀ P ∈ V, x < P.absNorm := by
  simp [cap,lt_min'_iff]

theorem firstWindow_slice (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hr : ranked (pool K H ⌊(H:ℝ)^τ⌋₊ u) r)
    (hv : V ⊆ pool K H ⌊(H:ℝ)^τ⌋₊ u) (B : ℝ) (J : Ideal (𝓞 K)) :
    let U := pool K H ⌊(H:ℝ)^τ⌋₊ u
    let d := ((modulus V).absNorm:ℝ)
    Slice (max ((H:ℝ)^τ) (B/d)) (cap ((H:ℝ)^u) V) U J (x/d) w (firstWindow U r B V J x w) := by
  intro U d
  have hd : 0 < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (Ideal.absNorm_eq_zero_iff.not.mpr (modulus_ne_zero hv)))
  refine ⟨firstWindow_subset hx hw hv J r B,?_,?_⟩
  · intro P hp
    obtain ⟨he,hl,_⟩ := mem_filter.mp hp
    obtain ⟨hpU,hlt,hb⟩ := mem_filter.mp he
    have hpn := rough_of_norm_coprime K (by positivity : 0 ≤ (H:ℝ)^τ)
      (mem_pool.mp hpU).2.2.2 (prime_of_pool hpU) (dvd_refl P)
    have hle (Q) (hq : Q ∈ U) (h : r P ≤ r Q) : P.absNorm ≤ Q.absNorm :=
      le_of_not_gt fun h' => (hr.2 Q hq P hpU h').not_ge h
    refine ⟨max_lt hpn ((div_lt_iff₀ hd).mpr hb),
      le_cap.mpr ⟨(mem_pool.mp hpU).2.2.1,?_⟩,?_⟩
    · intro Q hQ
      exact Nat.cast_le.mpr (hle Q (hv hQ) (hlt Q hQ).le)
    · intro Q hq hqj
      exact hle Q hq (WithTop.coe_le_coe.mp ((first_le_iff ..).mp hl Q hq hqj))
  · intro P hp hn hl hu hj
    obtain ⟨hpr,hx₀,hx₁⟩ := (mem_primeWindow K (div_nonneg hx hd.le) hw P).mp hp
    obtain ⟨hτ,hb⟩ := max_lt_iff.mp hl
    obtain ⟨hupper,hV⟩ := lt_cap.mp hu
    have hc : (primorial ⌊(H:ℝ)^τ⌋₊).Coprime P.absNorm := by
      rw [Nat.coprime_comm,hn.coprime_iff_not_dvd,hn.dvd_primorial_iff]
      exact not_le.mpr (Nat.floor_lt (by positivity : 0 ≤ (H:ℝ)^τ) |>.mpr hτ)
    have hpU : P ∈ U := mem_pool.mpr ⟨hpr.ne_zero,Ideal.isPrime_of_prime hpr,hupper.le,hc⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hpU,?_,(div_lt_iff₀ hd).mp hb⟩,
      (first_le_iff ..).mpr ?_,(div_lt_iff₀ hd).mp hx₀,?_⟩
    · intro Q hQ
      exact hr.2 P hpU Q (hv hQ) (Nat.cast_lt.mp (hV Q hQ))
    · intro Q hQ hqj
      exact WithTop.coe_le_coe.mpr (hr.2 P hpU Q hQ (hj Q hQ hqj)).le
    · rw [div_mul_eq_mul_div] at hx₁
      exact (le_div_iff₀ hd).mp hx₁

def bandSlice (K : Type) [Field K] [NumberField K] (H : ℕ) (l u : ℝ)
    (r : Ideal (𝓞 K) → ℕ) (J : Ideal (𝓞 K)) (x w : ℝ) :=
  (primePool K H u).filter fun P =>
    (H:ℝ)^l < P.absNorm ∧ (r P:WithTop ℕ) ≤ first (primePool K H u) r J ∧
      x < P.absNorm ∧ (P.absNorm:ℝ) ≤ x*(1+w)

theorem band_slice (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hr : ranked (primePool K H u) r) (l : ℝ) (J : Ideal (𝓞 K)) :
    Slice ((H:ℝ)^l) ((H:ℝ)^u) (primePool K H u) J x w (bandSlice K H l u r J x w) := by
  refine ⟨?_,?_,?_⟩
  · intro P hp
    obtain ⟨hP,_,_,hl,hu⟩ := mem_filter.mp hp
    obtain ⟨h₀,hpr,_⟩ := (mem_primePool K H u P).mp hP
    exact (mem_primeWindow K hx hw P).mpr ⟨Ideal.prime_of_isPrime h₀ hpr,hl,hu⟩
  · intro P hp
    obtain ⟨hP,hl,hr',_⟩ := mem_filter.mp hp
    refine ⟨hl,((mem_primePool K H u P).mp hP).2.2,?_⟩
    intro Q hQ hqj
    have h := WithTop.coe_le_coe.mp ((first_le_iff ..).mp hr' Q hQ hqj)
    exact le_of_not_gt fun h' => (hr.2 Q hQ P hP h').not_ge h
  · intro P hp _ hl hu hj
    obtain ⟨hP,hx₀,hx₁⟩ := (mem_primeWindow K hx hw P).mp hp
    have hm := (mem_primePool K H u P).mpr ⟨hP.ne_zero,Ideal.isPrime_of_prime hP,hu.le⟩
    refine mem_filter.mpr ⟨hm,hl,(first_le_iff ..).mpr ?_,hx₀,hx₁⟩
    intro Q hQ hd
    exact WithTop.coe_le_coe.mpr (hr.2 P hm Q hQ (hj Q hQ hd)).le

end
end MaynardBilinear

namespace MaynardPreSieve

open NumberField Filter Finset CMGold MaynardIdealRough
open scoped Classical

variable (K : Type) [Field K] [NumberField K] {τ b C : ℝ}

private theorem lower_rough_norm {J : Ideal (𝓞 K)} {Z : ℝ} (hZ : 0 ≤ Z)
    (hJ : J ≠ ⊥) (hc : (primorial ⌊Z⌋₊).Coprime J.absNorm) (hu : J ≠ 1) :
    Z < (J.absNorm:ℝ) := by
  by_contra! hle
  have hn : J.absNorm ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr (by rwa [← Ideal.one_eq_top])
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  have hj := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ)
  have hsmall : p ≤ ⌊Z⌋₊ := (Nat.le_of_dvd hj hd).trans ((Nat.le_floor_iff hZ).mpr hle)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hp.dvd_primorial_iff.mpr hsmall,hd⟩) hc

theorem norm_window (hτ : 0 < τ) (_hb : τ ≤ b) (hC : 1 ≤ C) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ H : ℕ in atTop, ∀ Y : ℝ, 0 < Y →
      ∀ S : Finset (Ideal (𝓞 K)),
      (∀ J ∈ S, J ≠ ⊥ ∧ (J.absNorm:ℝ) ≤ (H:ℝ)^b ∧ (primorial ⌊(H:ℝ)^τ⌋₊).Coprime J.absNorm) →
      (∀ J ∈ S, J ≠ 1 ∧ Y ≤ (J.absNorm:ℝ) ∧ (J.absNorm:ℝ) ≤ C*Y) →
      (∑ J ∈ S, 1/(J.absNorm:ℝ)) ≤ L/Real.log H := by
  obtain ⟨A,hA,hupper⟩ := rough_upper_threshold K
  have hC0 := zero_lt_one.trans_le hC
  have hZ := (tendsto_rpow_atTop hτ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨A*C/τ, by positivity, ?_⟩
  filter_upwards [hZ.eventually hupper,eventually_gt_atTop (1:ℕ)] with H hh hH
  intro Y hY S hS hw
  have hx : 1 < (H:ℝ) := by exact_mod_cast hH
  have hx0 := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  rcases S.eq_empty_or_nonempty with h0 | ⟨J,hJ⟩
  · rw [h0,sum_empty]
    positivity
  have hz0 := Real.rpow_pos_of_pos hx0 τ
  have hz := lower_rough_norm K hz0.le (hS J hJ).1 (hS J hJ).2.2 (hw J hJ).1
  have hs : S ⊆ roughBall K ((H:ℝ)^τ) (C*Y) := by
    intro I hi
    apply (mem_roughBall K).mpr
    exact ⟨mem_idealBall.mpr ⟨(hS I hi).1,Nat.le_floor (hw I hi).2.2⟩,
      fun _ hp hd => rough_of_norm_coprime K hz0.le (hS I hi).2.2 hp hd⟩
  have hcount := hh (C*Y) (hz.le.trans (hw J hJ).2.2)
  change ((roughBall K ((H:ℝ)^τ) (C*Y)).card:ℝ) ≤ A*(C*Y)/Real.log ((H:ℝ)^τ) at hcount
  rw [Real.log_rpow hx0] at hcount
  calc
    _ ≤ ∑ _J ∈ S, 1/Y := sum_le_sum fun I hi =>
      div_le_div_of_nonneg_left zero_le_one hY (hw I hi).2.1
    _ = (S.card:ℝ)*(1/Y) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (A*(C*Y)/(τ*Real.log H))*(1/Y) := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card hs)).trans hcount) (by positivity)
    _ = _ := by field_simp

private theorem window_dvd {J I : Ideal (𝓞 K)} {X Z : ℝ}
    (hj : J ≠ ⊥ ∧ (J.absNorm:ℝ) ≤ X ∧ (primorial ⌊Z⌋₊).Coprime J.absNorm) (hd : I ∣ J) :
    I ≠ ⊥ ∧ (I.absNorm:ℝ) ≤ X ∧ (primorial ⌊Z⌋₊).Coprime I.absNorm := by
  have hnorm := map_dvd Ideal.absNorm hd
  have hp := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hj.1)
  exact ⟨ne_zero_of_dvd_ne_zero hj.1 hd,
    (Nat.cast_le.mpr (Nat.le_of_dvd hp hnorm)).trans hj.2.1,
    Nat.Coprime.of_dvd_right hnorm hj.2.2⟩

private theorem window_root {Y q r : ℝ} (hC : 1 ≤ C) (hy : 0 < Y) (hq : 0 ≤ q) (hr : 0 < r)
    (hl : Y ≤ q*(q*r)) (hu : q*(q*r) ≤ C*Y) :
    Real.sqrt (Y/r) ≤ q ∧ q ≤ C*Real.sqrt (Y/r) := by
  have hc := zero_lt_one.trans_le hC
  constructor
  · exact Real.sqrt_le_iff.mpr ⟨hq,(div_le_iff₀ hr).mpr (by rw [sq,mul_assoc]; exact hl)⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),←mul_div_assoc,le_div_iff₀ hr,sq q,mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hC]) hy.le)

theorem prime_window (hτ : 0 < τ) (hb : τ ≤ b) (hC : 1 ≤ C) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ H : ℕ in atTop, ∀ Y : ℝ, 0 < Y →
      ∀ S : Finset (Ideal (𝓞 K)),
      (∀ J ∈ S, J ≠ ⊥ ∧ (J.absNorm:ℝ) ≤ (H:ℝ)^b ∧ (primorial ⌊(H:ℝ)^τ⌋₊).Coprime J.absNorm) →
      (∀ J ∈ S, ∃ Q : Ideal (𝓞 K), Prime Q ∧ Q ∣ J ∧ Y ≤ (Q.absNorm:ℝ)*J.absNorm ∧
        (Q.absNorm:ℝ)*J.absNorm ≤ C*Y) →
      (∑ J ∈ S, 1/(J.absNorm:ℝ)) ≤ L/Real.log H := by
  obtain ⟨A,hA,hwin⟩ := norm_window K hτ hb hC
  obtain ⟨B,hB,hmass⟩ := reciprocal_mass K
  have hb0 := hτ.trans_le hb
  have hZ := (tendsto_rpow_atTop hτ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨B*(1+b/τ)*A,by positivity,?_⟩
  filter_upwards [hwin,hZ.eventually_ge_atTop 2,eventually_gt_atTop (1:ℕ)] with H hw h2 hH
  intro Y hY S hS he
  have hx : 1 < (H:ℝ) := by exact_mod_cast hH
  have hlog := Real.log_pos hx
  have hchoose (J) (hJ : J ∈ S) : ∃ Q R : Ideal (𝓞 K), Prime Q ∧ J = Q*R ∧
      Y ≤ (Q.absNorm:ℝ)*J.absNorm ∧ (Q.absNorm:ℝ)*J.absNorm ≤ C*Y := by
    obtain ⟨Q,hp,⟨R,heq⟩,hl,hu⟩ := he J hJ
    exact ⟨Q,R,hp,heq,hl,hu⟩
  choose! Q R hp hfac hl hu using hchoose
  let T := S.image R
  have hT (r) (hr : r ∈ T) :
      r ≠ ⊥ ∧ (r.absNorm:ℝ) ≤ (H:ℝ)^b ∧ (primorial ⌊(H:ℝ)^τ⌋₊).Coprime r.absNorm := by
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp hr
    exact window_dvd K (hS J hJ) ⟨Q J,(hfac J hJ).trans (mul_comm ..)⟩
  have hf (r) (hr : r ∈ T) :
      (∑ J ∈ S.filter (fun J => R J = r), 1/(J.absNorm:ℝ)) ≤ 1/(r.absNorm:ℝ)*(A/Real.log H) := by
    let U := S.filter (fun J => R J = r)
    have hr0 : 0 < (r.absNorm:ℝ) := Nat.cast_pos.mpr
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (hT r hr).1))
    have hprod (J) (hj : J ∈ U) : J = Q J * r := by
      obtain ⟨hs,heq⟩ := mem_filter.mp hj
      exact (hfac J hs).trans (by rw [heq])
    have hn (J) (hj : J ∈ U) :
        (J.absNorm:ℝ) = (Q J).absNorm * (r.absNorm:ℝ) := by
      rw [←Nat.cast_mul,←map_mul,←hprod J hj]
    have hi : Set.InjOn Q (↑U) := by
      intro I hI J hJ heq
      exact (hprod I hI).trans ((congrArg (fun x => x*r) heq).trans (hprod J hJ).symm)
    have hq := hw (Real.sqrt (Y/r.absNorm)) (by positivity) (U.image Q)
      (fun q hq => by
        obtain ⟨J,hj,rfl⟩ := mem_image.mp hq
        exact window_dvd K (hS J (mem_filter.mp hj).1) ⟨r,hprod J hj⟩)
      (fun q hq => by
        obtain ⟨J,hj,rfl⟩ := mem_image.mp hq
        have hJ := (mem_filter.mp hj).1
        refine ⟨fun h => (hp J hJ).not_isUnit (h.symm ▸ isUnit_one),?_⟩
        apply window_root hC hY (Nat.cast_nonneg _) hr0
        · rw [←hn J hj]
          exact hl J hJ
        · rw [←hn J hj]
          exact hu J hJ)
    apply le_trans _ (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 1/(r.absNorm:ℝ)))
    rw [sum_image hi,mul_sum]
    apply sum_le_sum
    intro J hj
    rw [hn J hj]
    exact le_of_eq (by ring)
  rw [← sum_fiberwise_of_maps_to (show ∀ J ∈ S, R J ∈ T from fun J hj => mem_image_of_mem R hj)]
  apply (sum_le_sum hf).trans
  rw [←sum_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (hmass H τ b hx hτ hb h2 T hT) (by positivity)

theorem norm_window_gt_one (hτ : 0 < τ) (hb : τ ≤ b) (hC : 1 ≤ C) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ H : ℕ in atTop, ∀ Y : ℝ, 1 < Y →
      ∀ S : Finset (Ideal (𝓞 K)),
      (∀ J ∈ S, J ≠ ⊥ ∧ (J.absNorm:ℝ) ≤ (H:ℝ)^b ∧ (primorial ⌊(H:ℝ)^τ⌋₊).Coprime J.absNorm) →
      (∀ J ∈ S, Y ≤ (J.absNorm:ℝ) ∧ (J.absNorm:ℝ) ≤ C*Y) →
      (∑ J ∈ S, 1/(J.absNorm:ℝ)) ≤ L/Real.log H := by
  obtain ⟨L,hL,hwin⟩ := norm_window K hτ hb hC
  refine ⟨L,hL,?_⟩
  filter_upwards [hwin] with H hw
  intro Y hY S hS hy
  apply hw Y (zero_lt_one.trans hY) S hS
  intro J hj
  refine ⟨?_,hy J hj⟩
  intro he
  have h := (hy J hj).1
  rw [he,map_one,Nat.cast_one] at h
  exact hY.not_ge h

end MaynardPreSieve

namespace MaynardBilinear

open Finset NumberField Filter MaynardQuantitativeBrun MaynardPreSieve
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {H : ℕ} {J : Ideal (𝓞 K)}
  {x y X R w l u τ b : ℝ} {U A T : Finset (Ideal (𝓞 K))}

def hits (X R d : ℝ) : Prop := X ≤ d ∧ d ≤ R*X

def nearCut (X R l u : ℝ) (J : Ideal (𝓞 K)) : Prop :=
  hits X R (l*J.absNorm) ∨ hits X R (u*J.absNorm) ∨
    ∃ Q : Ideal (𝓞 K), Prime Q ∧ Q ∣ J ∧ hits X R ((Q.absNorm:ℝ)*J.absNorm)

def coversRange (X R x w : ℝ) (J : Ideal (𝓞 K)) : Prop :=
  X ≤ x*J.absNorm ∧ x*(1+w)*J.absNorm ≤ R*X

theorem range_hits (hc : coversRange X R x w J) {P : Ideal (𝓞 K)}
    (hp : P ∈ primeWindow K x w) (hx : 0 ≤ x) (hw : 0 ≤ w) :
    hits X R ((P.absNorm:ℝ)*J.absNorm) := by
  obtain ⟨_,hl,hu⟩ := (mem_primeWindow K hx hw P).mp hp
  exact ⟨hc.1.trans (mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg _)),
    (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)).trans hc.2⟩

private theorem bridge {a b d m : ℝ} (hm : 0 ≤ m) (ha : hits X R (a*m))
    (hb : hits X R (b*m)) (h : a ≤ d) (h' : d ≤ b) : hits X R (d*m) :=
  ⟨ha.1.trans (mul_le_mul_of_nonneg_right h hm),
    (mul_le_mul_of_nonneg_right h' hm).trans hb.2⟩

theorem slice_full_of_far (hu : ∀ Q ∈ U, Prime Q) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hX : coversRange X R x w J) (hY : coversRange X R y w J)
    (hA : Slice l u U J x w A) (hT : Slice l u U J y w T)
    (hne : A.Nonempty) (hfar : ¬nearCut X R l u J) :
    (primeWindow K y w).filter (fun P => P.absNorm.Prime) ⊆ T := by
  obtain ⟨P,hP⟩ := hne
  obtain ⟨hl,hr,hq⟩ := hA.2.1 P hP
  have hp := range_hits hX (hA.1 hP) hx hw
  intro F hF
  obtain ⟨hf,hpr⟩ := mem_filter.mp hF
  have ht := range_hits hY hf hy hw
  have hj : 0 ≤ (J.absNorm:ℝ) := Nat.cast_nonneg _
  refine hT.2.2 F hf hpr (lt_of_not_ge fun h => ?_) (lt_of_not_ge fun h => ?_) ?_
  · exact hfar (.inl (bridge hj ht hp h hl.le))
  · exact hfar (.inr (.inl (bridge hj hp ht hr h)))
  · intro Q hQ hd
    by_contra! hg
    exact hfar (.inr (.inr ⟨Q,hu Q hQ,hd,bridge hj hp ht
      (Nat.cast_le.mpr (hq Q hQ hd)) (Nat.cast_le.mpr hg)⟩))

theorem ratio_of_covers {J : Ideal (𝓞 K)} (hj : J ≠ 0) (hR : 1 ≤ R) (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hX : coversRange X R x w J) (hY : coversRange X R y w J) : x ≤ R*y := by
  have hj' : 0 < (J.absNorm:ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hj))
  apply le_of_mul_le_mul_right _ hj'
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hY.1 (zero_le_one.trans hR))
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hx (by linarith)) hj'.le).trans hX.2

theorem far_full (hu : ∀ Q ∈ U, Prime Q) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hX : coversRange X R x w J) (hY : coversRange X R y w J)
    (hA : Slice l u U J x w A) (hT : Slice l u U J y w T)
    (hne : A.Nonempty ∨ T.Nonempty) (hfar : ¬nearCut X R l u J) :
    (primeWindow K x w).filter (fun P => P.absNorm.Prime) ⊆ A ∧
    (primeWindow K y w).filter (fun P => P.absNorm.Prime) ⊆ T := by
  rcases hne with h|h
  · exact ⟨slice_full_of_far hu hx hx hw hX hX hA hA h hfar,
      slice_full_of_far hu hx hy hw hX hY hA hT h hfar⟩
  · exact ⟨slice_full_of_far hu hy hx hw hY hX hT hA h hfar,
      slice_full_of_far hu hy hy hw hY hY hT hT h hfar⟩

def RoughRows (H : ℕ) (τ b : ℝ) (S : Finset (Ideal (𝓞 K))) : Prop :=
  ∀ J ∈ S, J ≠ 0 ∧ (J.absNorm:ℝ) ≤ (H:ℝ)^b ∧ (primorial ⌊(H:ℝ)^τ⌋₊).Coprime J.absNorm

private theorem sum_union_bound {α : Type*} (S : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ i ∈ S with P i ∨ Q i, f i) ≤ (∑ i ∈ S with P i, f i) + ∑ i ∈ S with Q i, f i := by
  simp only [sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : P i <;> by_cases h' : Q i <;> simp [h,h',hf]

theorem cut_mass (K : Type) [Field K] [NumberField K] (hτ : 0 < τ) (hb : τ ≤ b) (hR : 1 ≤ R) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ H : ℕ in atTop,
      ∀ S : Finset (Ideal (𝓞 K)), RoughRows H τ b S → (∀ J ∈ S, J ≠ 1) →
      ∀ X l u : ℝ, 0 < X → 0 < l → 0 < u →
      (∑ J ∈ S with nearCut X R l u J, 1/(J.absNorm:ℝ)) ≤ L/Real.log H := by
  obtain ⟨A,ha,h⟩ := norm_window K hτ hb hR
  obtain ⟨B,hb',h'⟩ := prime_window K hτ hb hR
  refine ⟨A+(A+B),by positivity,?_⟩
  filter_upwards [h,h'] with H hx hy
  intro S hs hn X l u hX hl hu
  have hmass (v : ℝ) (hv : 0 < v) :
      (∑ J ∈ S with hits X R (v*J.absNorm), 1/(J.absNorm:ℝ)) ≤ A/Real.log H := by
    apply hx (X/v) (by positivity) _ (fun J hJ => hs J (mem_filter.mp hJ).1)
    intro J hJ
    obtain ⟨hm,ha,hb⟩ := mem_filter.mp hJ
    rw [← mul_div_assoc,div_le_iff₀ hv,le_div_iff₀ hv,mul_comm (J.absNorm:ℝ)]
    exact ⟨hn J hm,ha,hb⟩
  have hp : (∑ J ∈ S with ∃ Q : Ideal (𝓞 K), Prime Q ∧ Q ∣ J ∧
      hits X R ((Q.absNorm:ℝ)*J.absNorm), 1/(J.absNorm:ℝ)) ≤ B/Real.log H :=
    hy X hX _ (fun J hJ => hs J (mem_filter.mp hJ).1) (fun _ hJ => (mem_filter.mp hJ).2)
  rw [add_div,add_div]
  let f := fun J : Ideal (𝓞 K) => 1/(J.absNorm:ℝ)
  let L := fun J : Ideal (𝓞 K) => hits X R (l*J.absNorm)
  let U := fun J : Ideal (𝓞 K) => hits X R (u*J.absNorm)
  let P := fun J : Ideal (𝓞 K) => ∃ Q : Ideal (𝓞 K), Prime Q ∧ Q ∣ J ∧
      hits X R ((Q.absNorm:ℝ)*J.absNorm)
  have hf (J) : 0 ≤ f J := by unfold f; positivity
  have he : S.filter (nearCut X R l u) = S.filter (fun J => L J ∨ U J ∨ P J) := by
    ext J; simp only [mem_filter,nearCut,L,U,P]
  rw [he]
  exact (sum_union_bound S f hf L (fun J => U J ∨ P J)).trans (add_le_add (hmass l hl)
    ((sum_union_bound S f hf U P).trans (add_le_add (hmass u hu) hp)))

end
end MaynardBilinear

namespace MaynardQuantitativeBrun

open NumberField Finset Filter CMGold MaynardTruncated MaynardIdealAnalytic
open MaynardPureNorm MaynardEdgeMass OAI.LargePrimeGaps
open scoped Classical

variable (K : Type) [Field K] [NumberField K] {a D κ C : ℝ}

theorem prime_above_cutoff (ha : 0 < a) (hκ : 0 < κ) (hC : 0 < C) :
    ∀ᶠ H : ℕ in atTop, ∀ P : Ideal (𝓞 K), Prime P → (H:ℝ)^a < P.absNorm →
      cutoff κ C H < below P ∧ (primorial (cutoff κ C H)).Coprime P.absNorm := by
  let d := Module.finrank ℚ K
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  filter_upwards [cutoff_le_power hκ hC (div_pos ha hd)] with H hz
  intro P hp hl
  let _ : P.IsPrime := Ideal.isPrime_of_prime hp
  let _ : NeZero P := ⟨hp.ne_zero⟩
  have hbound := norm_le_below_pow hp.ne_zero (Ideal.isPrime_of_prime hp)
  have hu : cutoff κ C H < below P := by
    apply lt_of_le_of_lt hz
    rw [Nat.floor_lt (by positivity : 0 ≤ (H:ℝ)^(a/d))]
    apply lt_of_pow_lt_pow_left₀ d (Nat.cast_nonneg _)
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg H),div_mul_cancel₀ _ hd.ne']
    exact hl.trans_le (by exact_mod_cast hbound)
  refine ⟨hu,?_⟩
  by_contra hc
  obtain ⟨p,hp',hz',hd'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have he : below P ^ P.inertiaDeg ℤ = P.absNorm := Ideal.pow_inertiaDeg (P.under ℤ).absNorm P
  rw [←he] at hd'
  have heq := (Nat.prime_dvd_prime_iff_eq hp' (below_prime hp.ne_zero (Ideal.isPrime_of_prime hp))).mp
    (hp'.dvd_of_dvd_pow hd')
  exact hu.not_ge (heq ▸ hp'.dvd_primorial_iff.mp hz')

theorem prime_subset_screened (ha : 0 < a) (hκ : 0 < κ) (hC : 0 < C) :
    ∀ᶠ H : ℕ in atTop, ∀ x : ℝ, (H:ℝ)^a ≤ x → ∀ w : ℝ, 0 ≤ w →
      primeWindow K x w ⊆ screenedWindow K (cutoff κ C H) x w := by
  filter_upwards [prime_above_cutoff K ha hκ hC] with H hb
  intro x hx w hw P hp
  have hx0 := (Real.rpow_nonneg (Nat.cast_nonneg H) a).trans hx
  obtain ⟨hP,hl,hu⟩ := (mem_primeWindow K hx0 hw P).mp hp
  exact (mem_screenedWindow K hx0 hw P).mpr
    ⟨hP.ne_zero,(hb P hP (hx.trans_lt hl)).2,hl,hu⟩

private theorem nonlinear_window {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (S : Finset (Ideal (𝓞 K))) (hlo : (primeWindow K x w).filter (fun J => J.absNorm.Prime) ⊆ S)
    (hhi : S ⊆ primeWindow K x w) :
    |(S.card:ℝ) - (degreeOneWindow K x (x*w)).card| ≤
      2*(Module.finrank ℚ K:ℝ)*Real.sqrt x := by
  let U := degreeOneWindow K x (x*w)
  have he : x*(1+w) = x+x*w := by ring
  have hs : U ⊆ S := by
    intro I hi
    obtain ⟨hp,hl,hu⟩ := (mem_degreeOneWindow K hx (mul_nonneg hx hw) I).mp hi
    have hP : Prime I := UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (Ideal.irreducible_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hp))
    exact hlo (mem_filter.mpr ⟨(mem_primeWindow K hx hw I).mpr ⟨hP,hl,he.symm ▸ hu⟩,hp⟩)
  let N := ⌊x*(1+w)⌋₊
  have hc : (S \ U).card ≤ Module.finrank ℚ K * N.sqrt := by
    apply nonlinear_prime_ideals_card_le K
    intro I hi
    obtain ⟨his,hiu⟩ := mem_sdiff.mp hi
    obtain ⟨hp,hl,hu⟩ := (mem_primeWindow K hx hw I).mp (hhi his)
    refine ⟨hp.ne_zero,Ideal.isPrime_of_prime hp,Nat.le_floor hu,fun h => hiu ?_⟩
    exact (mem_degreeOneWindow K hx (mul_nonneg hx hw) I).mpr ⟨h,hl,he ▸ hu⟩
  have hsq : (N.sqrt:ℝ) ≤ 2*Real.sqrt x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hx]
    have hN : (N.sqrt:ℝ)^2 ≤ (N:ℝ) := by exact_mod_cast (Nat.le_sqrt'.mp (le_refl N.sqrt))
    apply (hN.trans (Nat.floor_le (by positivity : 0 ≤ x*(1+w)))).trans
    nlinarith only [hx,mul_le_mul_of_nonneg_left hw' hx]
  change |(S.card:ℝ)-U.card| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card hs))),
    ←Nat.cast_sub (card_le_card hs),←card_sdiff_of_subset hs]
  calc
    _ ≤ (Module.finrank ℚ K:ℝ)*N.sqrt := by exact_mod_cast hc
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (Module.finrank ℚ K))).trans_eq (by ring)

theorem prime_between_window_bound (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop, ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      ∀ S : Finset (Ideal (𝓞 K)), (primeWindow K x w).filter (fun J => J.absNorm.Prime) ⊆ S →
      S ⊆ primeWindow K x w → |(S.card:ℝ) - x*w/Real.log x| ≤
        B*x/(Real.log x)^(A+1) + (x*w)^2/(x*(Real.log x)^2) := by
  obtain ⟨B,hB,h⟩ := degree_one_window_bound K A hA
  let M := 2*(Module.finrank ℚ K:ℝ)
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨M+B,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ),
    eventually_log_rpow_le_rpow (A+1) (by norm_num : (0:ℝ)<1/2)] with x he hx hp
  intro w hw hw' S hlo hhi
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  rw [← Real.sqrt_eq_rpow] at hp
  have hm : M * Real.sqrt x ≤ M*x/(Real.log x)^(A+1) := by
    rw [le_div_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hx0.le)) hM
  apply (abs_sub_le _ ((degreeOneWindow K x (x*w)).card:ℝ) _).trans
  rw [add_mul,add_div,add_assoc]
  exact add_le_add ((nonlinear_window K hx0.le hw hw' S hlo hhi).trans hm)
    (he (x*w) (by positivity) (mul_le_of_le_one_right hx0.le hw'))

theorem prime_window_bound (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop, ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      |((primeWindow K x w).card:ℝ) - x*w/Real.log x| ≤
        B*x/(Real.log x)^(A+1) + (x*w)^2/(x*(Real.log x)^2) := by
  obtain ⟨B,hB,h⟩ := prime_between_window_bound K A hA
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with x he
  exact fun w hw hw' => he w hw hw' _ (filter_subset ..) (Subset.refl _)

private theorem mesh_bounds {t x : ℝ} (ha : 0 < a) (hD : 1 < D) (ht : 1 ≤ t)
    (hlog : a*t ≤ Real.log x) (hx : 0 < x) {B : ℝ} (hB : 0 < B) :
    let w := t^(-D)
    B*x/(Real.log x)^(D+2) + (x*w)^2/(x*(Real.log x)^2) ≤
      (B/a^(D+2) + 1/a^2)*(x*w/t^2) := by
  let w := t^(-D)
  have ht0 := zero_lt_one.trans_le ht
  have hw : 0 < w := Real.rpow_pos_of_pos ht0 _
  have hw' : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
  dsimp only
  rw [add_mul]
  apply add_le_add
  · calc
      _ ≤ B*x/(a*t)^(D+2) := div_le_div_of_nonneg_left (by positivity)
        (by positivity) (Real.rpow_le_rpow (by positivity) hlog (by linarith))
      _ = B/a^(D+2)*(x*w/t^2) := by
        unfold w
        rw [Real.mul_rpow ha.le ht0.le,Real.rpow_add ht0,Real.rpow_two,Real.rpow_neg ht0.le]
        ring
  · calc
      _ ≤ (x*w)^2/(x*(a*t)^2) := div_le_div_of_nonneg_left (by positivity)
        (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog _) hx.le)
      _ = w*(1/a^2*(x*w/t^2)) := by field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hw'

theorem prime_between_mesh_count (ha : 0 < a) (hD : 1 < D) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ H : ℕ in atTop, ∀ x : ℝ, (H:ℝ)^a ≤ x →
      let w := (Real.log H)^(-D)
      ∀ S : Finset (Ideal (𝓞 K)), (primeWindow K x w).filter (fun J => J.absNorm.Prime) ⊆ S →
      S ⊆ primeWindow K x w → |(S.card:ℝ) - x*w/Real.log x| ≤ B*(x*w/(Real.log H)^2) := by
  obtain ⟨B,hB,h⟩ := prime_between_window_bound K (D+1) (by linarith)
  obtain ⟨X,hX⟩ := eventually_atTop.mp h
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hp := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨B/a^(D+2) + 1/a^2,by positivity,?_⟩
  filter_upwards [hl.eventually_ge_atTop 1,hp.eventually_ge_atTop X,eventually_gt_atTop (1:ℕ)]
    with H ht hx hH
  intro x hxa
  dsimp only
  intro S hlo hhi
  have hh : 0 < (H:ℝ) := Nat.cast_pos.mpr (by omega)
  have ht0 : 1 ≤ Real.log H := ht
  have ht1 := zero_lt_one.trans_le ht0
  have hp0 := Real.rpow_pos_of_pos hh a
  have hlog := Real.log_le_log hp0 hxa
  rw [Real.log_rpow hh] at hlog
  have hb := hX x (le_trans hx hxa) ((Real.log H)^(-D)) (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos ht0 (by linarith)) S hlo hhi
  rw [show D+1+1=D+2 by ring] at hb
  exact hb.trans (mesh_bounds ha hD ht0 hlog (hp0.trans_le hxa) hB)

theorem prime_mesh_count (ha : 0 < a) (hD : 1 < D) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ H : ℕ in atTop, ∀ x : ℝ, (H:ℝ)^a ≤ x →
      let w := (Real.log H)^(-D)
      |((primeWindow K x w).card:ℝ) - x*w/Real.log x| ≤ B*(x*w/(Real.log H)^2) := by
  obtain ⟨B,hB,h⟩ := prime_between_mesh_count K ha hD
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with H he
  exact fun x hx => he x hx _ (filter_subset ..) (Subset.refl _)

private theorem screened_window_error {z : ℕ} {x t : ℝ} (ht : 1 ≤ t)
    (hx : 0 < x) (hD : 1 < D)
    (herr : ∀ y : ℝ, x ≤ y → |((screenedBall K z y).card:ℝ) -
      dedekindZeta_residue K*y*idealProduct K z| ≤ y/t^(D+2)) :
    let w := t^(-D)
    |((screenedWindow K z x w).card:ℝ) - dedekindZeta_residue K*idealProduct K z*(x*w)| ≤
      3*(x*w/t^2) := by
  let w := t^(-D)
  have ht0 := zero_lt_one.trans_le ht
  have hw : 0 < w := Real.rpow_pos_of_pos ht0 _
  have hw' : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
  have hxy : x ≤ x*(1+w) := le_mul_of_one_le_right hx.le (by linarith)
  have hs : screenedBall K z x ⊆ screenedBall K z (x*(1+w)) := by
    intro J hj
    obtain ⟨hj,hc⟩ := mem_filter.mp hj
    obtain ⟨hn,hb⟩ := mem_idealBall.mp hj
    exact mem_filter.mpr ⟨mem_idealBall.mpr ⟨hn,hb.trans (Nat.floor_mono hxy)⟩,hc⟩
  let ρ := dedekindZeta_residue K
  let P := idealProduct K z
  have he : ((screenedWindow K z x w).card:ℝ)-ρ*P*(x*w) =
      (((screenedBall K z (x*(1+w))).card:ℝ)-ρ*(x*(1+w))*P) -
      (((screenedBall K z x).card:ℝ)-ρ*x*P) := by
    rw [screenedWindow,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
    ring
  change |((screenedWindow K z x w).card:ℝ)-ρ*P*(x*w)| ≤ 3*(x*w/t^2)
  rw [he]
  apply (abs_sub _ _).trans
  apply (add_le_add (herr _ hxy) (herr _ le_rfl)).trans
  rw [←add_div]
  calc
    _ ≤ 3*x/t^(D+2) := div_le_div_of_nonneg_right
      (by nlinarith only [mul_le_mul_of_nonneg_left hw' hx.le]) (by positivity)
    _ = _ := by
      unfold w
      rw [Real.rpow_add ht0,Real.rpow_two,Real.rpow_neg ht0.le]
      ring

theorem cutoff_idealProduct_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ κ C : ℝ, 0 < κ → 0 < C →
      ∀ᶠ H : ℕ in atTop, c ≤ idealProduct K (cutoff κ C H) * Real.log H := by
  obtain ⟨c,hc,N,hN,hb⟩ := MaynardEulerShift.rational_prime_mertens_lower K
  refine ⟨c,hc,fun κ C hκ hC => ?_⟩
  filter_upwards [(cutoff_tendsto hκ hC).eventually_ge_atTop N,
    cutoff_le_power hκ hC zero_lt_one] with H hz hle
  let z := cutoff κ C H
  have hZ : 1 < z := lt_of_lt_of_le (by omega : 1 < N) hz
  have hZ' : 1 < (z:ℝ) := by exact_mod_cast hZ
  have hl := Real.log_pos hZ'
  have he : c/Real.log (z:ℝ) ≤ idealProduct K z := by
    rw [idealProduct,Nat.primesLE_eq_filter_Icc_two]
    exact hb z hz
  have hzH : (z:ℝ) ≤ H := by simpa only [Real.rpow_one] using
    ((Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity : 0 ≤ (H:ℝ)^(1:ℝ))))
  exact ((div_le_iff₀ hl).mp he).trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (zero_lt_one.trans hZ') hzH) (idealProduct_pos K z).le)

private theorem screened_lower {S ρ P h c t : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hh : 0 < h)
    (ht : 0 < t) (ht' : 6/(ρ*c) ≤ t) (hP : c ≤ P*t)
    (he : |S-ρ*P*h| ≤ 3*(h/t^2)) : ρ*P*h/2 ≤ S := by
  have h₁ : 3/t^2 ≤ ρ*P/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    calc
      _ = 6 := by norm_num
      _ ≤ t*(ρ*c) := (div_le_iff₀ (by positivity)).mp ht'
      _ ≤ t*(ρ*(P*t)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP hρ.le) ht.le
      _ = _ := by ring
  have h₂ : 3*(h/t^2) ≤ ρ*P*h/2 := by
    convert mul_le_mul_of_nonneg_right h₁ hh.le using 1 <;> ring
  linarith only [(abs_le.mp he).1,h₂]

theorem screened_mesh_count (ha : 0 < a) (hD : 1 < D) :
    ∃ κ₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ x : ℝ, (H:ℝ)^a ≤ x →
        let z := cutoff κ C H
        let w := (Real.log H)^(-D)
        let S := ((screenedWindow K z x w).card:ℝ)
        let M := dedekindZeta_residue K * idealProduct K z * (x*w)
        M/2 ≤ S ∧ |S-M| ≤ 3*(x*w/(Real.log H)^2) := by
  obtain ⟨κ₀,C₀,hκ₀,hC₀,hb⟩ := ideal_ball_log_saving K a ha (D+2) (by linarith)
  obtain ⟨c,hc,hp⟩ := cutoff_idealProduct_lower K
  have hρ := dedekindZeta_residue_pos K
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨κ₀,C₀,hκ₀,hC₀,fun κ C hκ hk hC => ?_⟩
  filter_upwards [hb κ C hκ hk hC,hp κ C hκ (hC₀.trans_le hC),
    hl.eventually_ge_atTop (6/(dedekindZeta_residue K*c)),hl.eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ)] with H hcount hP ht' ht hH
  intro x hx
  have ht0 : 0 < Real.log H := zero_lt_one.trans_le ht
  have hx0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hH : 0 < (H:ℝ)) a).trans_le hx
  have he := screened_window_error K (z:=cutoff κ C H) (t:=Real.log H) ht hx0 hD
    (fun y hy => hcount y (hx.trans hy))
  exact ⟨screened_lower hρ hc (by positivity) ht0 ht' hP he,he⟩

private theorem ratio_scaled_bound {N S ρ P h t l B c d : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hd : 1 ≤ d) (hB : 0 < B) (hρ : 0 < ρ)
    (hP : 0 < P) (ht : 0 < t) (hh : 0 < h) (hm : c ≤ P*t) (hl : a*t ≤ l)
    (hn : |N-h/l| ≤ B*(h/t^2))
    (hs : ρ*P*(h*d)/2 ≤ S) (he : |S-ρ*P*(h*d)| ≤ 3*(h*d/t^2)) :
    |N/S-1/(d*ρ*P*l)| ≤ ((B+3/(ρ*c*a))*2/ρ)/(d*P*t^2) := by
  have hd0 := zero_lt_one.trans_le hd
  have hl0 := (mul_pos ha ht).trans_le hl
  have hs0 : 0 < S := lt_of_lt_of_le (by positivity) hs
  have hprod : d*(ρ*c*a) ≤ d*ρ*P*l := by
    calc
      _ ≤ d*(ρ*(P*t)*a) := by gcongr
      _ = d*ρ*P*(a*t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  have hid : N/S - 1/(d*ρ*P*l) = (N-h/l-(S-ρ*P*(h*d))/(d*ρ*P*l))/S := by
    field_simp
    ring
  rw [hid,abs_div,abs_of_pos hs0]
  have hu : |N-h/l-(S-ρ*P*(h*d))/(d*ρ*P*l)| ≤ (B+3/(ρ*c*a))*(h/t^2) := by
    apply (abs_sub _ _).trans
    rw [add_mul,abs_div,abs_of_pos (by positivity : 0 < d*ρ*P*l)]
    apply add_le_add hn
    apply (div_le_div_of_nonneg_right he (by positivity : 0 ≤ d*ρ*P*l)).trans
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hprod).trans_eq
    field_simp
  apply (div_le_div_of_nonneg_right hu hs0.le).trans
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hs).trans_eq
  field_simp

theorem prime_screened_between (ha : 0 < a) (hD : 1 < D) :
    ∃ κ₀ C₀ A : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ 0 < A ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ x : ℝ, (H:ℝ)^a ≤ x → ∀ d : ℝ, 1 ≤ d →
        let z := cutoff κ C H
        let w := (Real.log H)^(-D)
        ∀ S : Finset (Ideal (𝓞 K)), (primeWindow K x w).filter (fun J => J.absNorm.Prime) ⊆ S →
        S ⊆ primeWindow K x w →
        0 < (screenedWindow K z (x*d) w).card ∧
          primeWindow K x w ⊆ screenedWindow K z x w ∧
          |(S.card:ℝ)/(screenedWindow K z (x*d) w).card -
            1/(d*dedekindZeta_residue K*idealProduct K z*Real.log x)| ≤
          A/(d*idealProduct K z*(Real.log H)^2) := by
  obtain ⟨κ₀,C₀,hκ₀,hC₀,hb⟩ := screened_mesh_count K ha hD
  obtain ⟨B,hB,hn⟩ := prime_between_mesh_count K ha hD
  obtain ⟨c,hc,hp⟩ := cutoff_idealProduct_lower K
  have hρ := dedekindZeta_residue_pos K
  refine ⟨κ₀,C₀,(B+3/(dedekindZeta_residue K*c*a))*2/dedekindZeta_residue K,
    hκ₀,hC₀,by positivity,fun κ C hκ hk hC => ?_⟩
  have hc0 := hC₀.trans_le hC
  filter_upwards [hb κ C hκ hk hC,hp κ C hκ hc0,hn,prime_subset_screened K ha hκ hc0,
    eventually_gt_atTop (1:ℕ)] with H hs hm hN hsub hH
  intro x hx d hd
  dsimp only
  intro S hlo hhi
  let z := cutoff κ C H
  let w := (Real.log H)^(-D)
  have hh : 1 < (H:ℝ) := by exact_mod_cast hH
  have hh0 := zero_lt_one.trans hh
  have ht := Real.log_pos hh
  have hw : 0 < w := Real.rpow_pos_of_pos ht _
  have hx0 := (Real.rpow_pos_of_pos hh0 a).trans_le hx
  have hd0 := zero_lt_one.trans_le hd
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hh0 a) hx
  rw [Real.log_rpow hh0] at hlog
  have hP := idealProduct_pos K z
  have hM := hs (x*d) (hx.trans (le_mul_of_one_le_right hx0.le hd))
  change dedekindZeta_residue K*idealProduct K z*(x*d*w)/2 ≤
    ((screenedWindow K z (x*d) w).card:ℝ) ∧
    |((screenedWindow K z (x*d) w).card:ℝ)-dedekindZeta_residue K*idealProduct K z*(x*d*w)| ≤
      3*(x*d*w/(Real.log H)^2) at hM
  rw [show x*d*w=x*w*d by ring] at hM
  refine ⟨Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hM.1),hsub x hx w hw.le,?_⟩
  exact ratio_scaled_bound ha hc hd hB hρ hP ht (mul_pos hx0 hw) hm hlog
    (hN x hx S hlo hhi) hM.1 hM.2

theorem prime_screened_scaled (ha : 0 < a) (hD : 1 < D) :
    ∃ κ₀ C₀ A : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ 0 < A ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ x : ℝ, (H:ℝ)^a ≤ x → ∀ d : ℝ, 1 ≤ d →
        let z := cutoff κ C H
        let w := (Real.log H)^(-D)
        0 < (screenedWindow K z (x*d) w).card ∧
          primeWindow K x w ⊆ screenedWindow K z x w ∧
          |((primeWindow K x w).card:ℝ)/(screenedWindow K z (x*d) w).card -
            1/(d*dedekindZeta_residue K*idealProduct K z*Real.log x)| ≤
          A/(d*idealProduct K z*(Real.log H)^2) := by
  obtain ⟨κ₀,C₀,A,hκ₀,hC₀,hA,h⟩ := prime_screened_between K ha hD
  refine ⟨κ₀,C₀,A,hκ₀,hC₀,hA,fun κ C hκ hk hC => ?_⟩
  filter_upwards [h κ C hκ hk hC] with H he
  exact fun x hx d hd => he x hx d hd _ (filter_subset ..) (Subset.refl _)

theorem degree_one_screened_scaled (ha : 0 < a) (hD : 1 < D) :
    ∃ κ₀ C₀ A : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ 0 < A ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ x : ℝ, (H:ℝ)^a ≤ x → ∀ d : ℝ, 1 ≤ d →
        let z := cutoff κ C H
        let w := (Real.log H)^(-D)
        0 < (screenedWindow K z (x*d) w).card ∧
          primeWindow K x w ⊆ screenedWindow K z x w ∧
          |(((primeWindow K x w).filter (fun J => J.absNorm.Prime)).card:ℝ) /
            (screenedWindow K z (x*d) w).card -
            1/(d*dedekindZeta_residue K*idealProduct K z*Real.log x)| ≤
          A/(d*idealProduct K z*(Real.log H)^2) := by
  obtain ⟨κ₀,C₀,A,hκ₀,hC₀,hA,h⟩ := prime_screened_between K ha hD
  refine ⟨κ₀,C₀,A,hκ₀,hC₀,hA,fun κ C hκ hk hC => ?_⟩
  filter_upwards [h κ C hκ hk hC] with H he
  exact fun x hx d hd => he x hx d hd _ (Subset.refl _) (filter_subset ..)

theorem prime_screened_ratio (ha : 0 < a) (hD : 1 < D) :
    ∃ κ₀ C₀ A : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ 0 < A ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ x : ℝ, (H:ℝ)^a ≤ x →
        let z := cutoff κ C H
        let w := (Real.log H)^(-D)
        0 < (screenedWindow K z x w).card ∧
          primeWindow K x w ⊆ screenedWindow K z x w ∧
          |((primeWindow K x w).card:ℝ)/(screenedWindow K z x w).card -
            1/(dedekindZeta_residue K*idealProduct K z*Real.log x)| ≤
          A/(idealProduct K z*(Real.log H)^2) := by
  obtain ⟨κ₀,C₀,A,hκ₀,hC₀,hA,h⟩ := prime_screened_scaled K ha hD
  refine ⟨κ₀,C₀,A,hκ₀,hC₀,hA,fun κ C hκ hk hC => ?_⟩
  filter_upwards [h κ C hκ hk hC] with H he
  intro x hx
  simpa only [mul_one,one_mul] using he x hx 1 le_rfl

end MaynardQuantitativeBrun

namespace MaynardQuantitativeBrun

open NumberField Finset Filter MaynardTruncated
open scoped Classical

variable (K : Type) [Field K] [NumberField K] {a D R : ℝ}

private theorem slice_upper {d t l ρ P u A : ℝ} (ha : 0 < a) (hd : 0 < d) (ht : 1 ≤ t)
    (hl : a*t ≤ l) (hρ : 0 < ρ) (hP : 0 < P) (hA : 0 < A)
    (he : |u - 1/(d*ρ*P*l)| ≤ A/(d*P*t^2)) :
    P*u ≤ (1/(ρ*a)+A)/d/t := by
  have ht0 := zero_lt_one.trans_le ht
  have hm : 1/(d*ρ*P*l) ≤ 1/(d*ρ*P*(a*t)) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hl (by positivity))
  have he' : A/(d*P*t^2) ≤ A/(d*P*t) :=
    div_le_div_of_nonneg_left hA.le (by positivity)
      (mul_le_mul_of_nonneg_left (by nlinarith only [ht]) (by positivity))
  calc
    _ ≤ P*(1/(d*ρ*P*(a*t))+A/(d*P*t)) := mul_le_mul_of_nonneg_left
      (by linarith only [hm,he',(abs_le.mp he).2]) hP.le
    _ = _ := by field_simp

private theorem slice_difference {d t l m ρ P u v A E : ℝ}
    (ha : 0 < a) (hd : 0 < d) (ht : 0 < t) (hl : a*t ≤ l) (hm : a*t ≤ m)
    (hρ : 0 < ρ) (hP : 0 < P) (hdiff : |m-l| ≤ E)
    (hu : |u - 1/(d*ρ*P*l)| ≤ A/(d*P*t^2)) (hv : |v - 1/(d*ρ*P*m)| ≤ A/(d*P*t^2)) :
    P * |u-v| ≤ (A+E/(ρ*a^2)+A)/d/t^2 := by
  have hl0 := (mul_pos ha ht).trans_le hl
  have hm0 := (mul_pos ha ht).trans_le hm
  have hE := (abs_nonneg _).trans hdiff
  have hmain : |1/(d*ρ*P*l)-1/(d*ρ*P*m)| ≤ E/(ρ*a^2)/(d*P*t^2) := by
    have heq : 1/(d*ρ*P*l)-1/(d*ρ*P*m) = (m-l)/(d*ρ*P*l*m) := by field_simp
    rw [heq,abs_div,abs_of_pos (by positivity : 0 < d*ρ*P*l*m)]
    apply (div_le_div_of_nonneg_right hdiff (by positivity : 0 ≤ d*ρ*P*l*m)).trans
    calc
      _ ≤ E/(d*ρ*P*(a*t)*(a*t)) := div_le_div_of_nonneg_left hE (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) hm (by positivity) (by positivity))
      _ = _ := by field_simp
  have hu' := (abs_sub_le u (1/(d*ρ*P*l)) (1/(d*ρ*P*m))).trans (add_le_add hu hmain)
  have hv' := (abs_sub_comm (1/(d*ρ*P*m)) v).trans_le hv
  apply (mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans (add_le_add hu' hv')) hP.le).trans_eq
  field_simp

theorem slice_comparison (ha : 0 < a) (hD : 1 < D) (hR : 1 ≤ R) :
    ∃ κ₀ C₀ A : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ 0 < A ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ x y d : ℝ, (H:ℝ)^a ≤ x → (H:ℝ)^a ≤ y →
      x ≤ R*y → y ≤ R*x → 1 ≤ d →
        let z := cutoff κ C H
        let w := (Real.log H)^(-D)
        ∀ S T : Finset (Ideal (𝓞 K)), S ⊆ primeWindow K x w → T ⊆ primeWindow K y w →
        let Δ := |(S.card:ℝ)/(screenedWindow K z (x*d) w).card -
          (T.card:ℝ)/(screenedWindow K z (y*d) w).card|
        idealProduct K z * Δ ≤ A/d/Real.log H ∧
          ((primeWindow K x w).filter (fun P => P.absNorm.Prime) ⊆ S →
            (primeWindow K y w).filter (fun P => P.absNorm.Prime) ⊆ T →
            idealProduct K z * Δ ≤ A/d/(Real.log H)^2) := by
  obtain ⟨κ₀,C₀,B,hκ₀,hC₀,hB,h⟩ := prime_screened_between K ha hD
  let ρ := dedekindZeta_residue K
  have hρ : 0 < ρ := dedekindZeta_residue_pos K
  let A := max (2*(1/(ρ*a)+B)) (B+Real.log R/(ρ*a^2)+B)
  have hA : 0 < A := lt_of_lt_of_le (by positivity : 0 < 2*(1/(ρ*a)+B)) (le_max_left ..)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨κ₀,C₀,A,hκ₀,hC₀,hA,fun κ C hκ hk hC => ?_⟩
  filter_upwards [h κ C hκ hk hC,hl.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with H he ht hH
  intro x y d hx hy hxy hyx hd
  dsimp only
  intro S T hs hu
  let z := cutoff κ C H
  let w := (Real.log H)^(-D)
  let t := Real.log H
  let P := idealProduct K z
  let r := fun (x : ℝ) (S : Finset (Ideal (𝓞 K))) =>
    (S.card:ℝ)/(screenedWindow K z (x*d) w).card
  have hp : 0 < P := idealProduct_pos K z
  have hd0 := zero_lt_one.trans_le hd
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hH0 : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  have hpow := Real.rpow_pos_of_pos hH0 a
  have hx0 := hpow.trans_le hx
  have hy0 := hpow.trans_le hy
  have hxl := Real.log_le_log hpow hx
  have hyl := Real.log_le_log hpow hy
  rw [Real.log_rpow hH0] at hxl hyl
  constructor
  · have hbound (u : ℝ) (hu : (H:ℝ)^a ≤ u) (hlog : a*t ≤ Real.log u)
        (U : Finset (Ideal (𝓞 K))) (hsu : U ⊆ primeWindow K u w) :
        P*r u U ≤ (1/(ρ*a)+B)/d/t := by
      have hm := (he u hu d hd _ (filter_subset ..) (Subset.refl _)).2.2
      apply le_trans _ (slice_upper ha hd0 ht hlog hρ hp hB hm)
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsu)) (Nat.cast_nonneg _)) hp.le
    have h₁ := hbound x hx hxl S hs
    have h₂ := hbound y hy hyl T hu
    have hn (u : ℝ) (U : Finset (Ideal (𝓞 K))) : 0 ≤ r u U := by unfold r; positivity
    change P * |r x S - r y T| ≤ A/d/t
    calc
      _ ≤ P * (r x S + r y T) := mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hn x S),abs_of_nonneg (hn y T)])) hp.le
      _ ≤ 2*(1/(ρ*a)+B)/d/t := by
        rw [mul_add]
        exact (add_le_add h₁ h₂).trans_eq (by ring)
      _ ≤ _ := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_left ..) hd0.le) ht0.le
  · intro hlo hhi
    have hR0 := zero_lt_one.trans_le hR
    have h1 := Real.log_le_log hx0 hxy
    have h2 := Real.log_le_log hy0 hyx
    rw [Real.log_mul hR0.ne' hy0.ne'] at h1
    rw [Real.log_mul hR0.ne' hx0.ne'] at h2
    have hdiff : |Real.log y - Real.log x| ≤ Real.log R := abs_le.mpr
      ⟨by linarith only [h1],by linarith only [h2]⟩
    have h₁ := (he x hx d hd S hlo hs).2.2
    have h₂ := (he y hy d hd T hhi hu).2.2
    apply (slice_difference ha hd0 ht0 hxl hyl hρ hp hdiff h₁ h₂).trans
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (le_max_right ..) hd0.le) (sq_nonneg _)

end MaynardQuantitativeBrun

namespace MaynardBilinear

open Finset NumberField Filter MaynardQuantitativeBrun MaynardPreSieve MaynardTruncated
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {H : ℕ} {J : Ideal (𝓞 K)}
  {x y X R w l u τ D b d : ℝ} {U A T : Finset (Ideal (𝓞 K))}

def cost (H : ℕ) (A X R l u : ℝ) (J : Ideal (𝓞 K)) : ℝ :=
  A/(Real.log H)^2 + if nearCut X R l u J then A/Real.log H else 0

theorem cost_nonneg {A : ℝ} (hH : 1 < (H:ℝ)) (hA : 0 < A)
    (X R l u : ℝ) (J : Ideal (𝓞 K)) : 0 ≤ cost H A X R l u J := by
  have := Real.log_pos hH
  unfold cost
  split <;> positivity

theorem cost_mass (K : Type) [Field K] [NumberField K] (hτ : 0 < τ) (hb : τ ≤ b)
    (hR : 1 ≤ R) {A : ℝ} (hA : 0 < A) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ H : ℕ in atTop,
      ∀ S : Finset (Ideal (𝓞 K)), RoughRows H τ b S → (∀ J ∈ S, J ≠ 1) →
      ∀ X l u : ℝ, 0 < X → 0 < l → 0 < u →
      (∑ J ∈ S, cost H A X R l u J / J.absNorm) ≤ L/(Real.log H)^2 := by
  obtain ⟨M,hm,hmass⟩ := reciprocal_mass K
  obtain ⟨L,hl,h⟩ := cut_mass K hτ hb hR
  have hb' := hτ.trans_le hb
  refine ⟨A*M*(1+b/τ)+A*L,by positivity,?_⟩
  have ht := (tendsto_rpow_atTop hτ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,ht.eventually_ge_atTop 2,eventually_gt_atTop (1:ℕ)] with H hf hh hH
  intro S hs hn X l u hX h₀ h₁
  have hx : 1 < (H:ℝ) := by exact_mod_cast hH
  have hlog := Real.log_pos hx
  have hv := hmass H τ b hx hτ hb hh S hs
  calc
    _ = A/(Real.log H)^2 * (∑ J ∈ S, 1/(J.absNorm:ℝ)) +
        A/Real.log H * ∑ J ∈ S with nearCut X R l u J, 1/(J.absNorm:ℝ) := by
      rw [sum_filter,mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro J _
      unfold cost
      split <;> ring
    _ ≤ A/(Real.log H)^2 * (M*(1+b/τ)) + A/Real.log H * (L/Real.log H) :=
      by
        exact add_le_add (mul_le_mul_of_nonneg_left hv (by positivity))
          (mul_le_mul_of_nonneg_left (hf S hs hn X l u hX h₀ h₁) (by positivity))
    _ = _ := by field_simp

private theorem slice_lower (hw : 0 ≤ w) (hw' : w ≤ 1) (hx : 0 < x)
    (hA : Slice l u U J x w A) (hne : A.Nonempty) : l < x*2 := by
  obtain ⟨P,hP⟩ := hne
  exact (hA.2.1 P hP).1.trans_le
    (((mem_primeWindow K hx.le hw P).mp (hA.1 hP)).2.2.trans
      (mul_le_mul_of_nonneg_left (by linarith) hx.le))

theorem slice_variation (K : Type) [Field K] [NumberField K]
    (hτ : 0 < τ) (hD : 1 < D) (hR : 1 ≤ R) :
    ∃ κ₀ C₀ L : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ 0 < L ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop,
      let z := cutoff κ C H
      let w := (Real.log H)^(-D)
      ∀ (l u X x y d : ℝ), (H:ℝ)^τ ≤ l → 0 < x → 0 < y → 1 ≤ d →
      ∀ (J : Ideal (𝓞 K)), J ≠ 0 → coversRange X R x w J → coversRange X R y w J →
      ∀ U : Finset (Ideal (𝓞 K)), (∀ Q ∈ U, Prime Q) →
      ∀ A T : Finset (Ideal (𝓞 K)), Slice l u U J x w A → Slice l u U J y w T →
        idealProduct K z *
          |(A.card:ℝ)/(screenedWindow K z (x*d) w).card -
           (T.card:ℝ)/(screenedWindow K z (y*d) w).card| ≤ cost H L X R l u J / d := by
  obtain ⟨κ₀,C₀,L,hk,hc,hl,h⟩ := slice_comparison K (half_pos hτ) hD hR
  refine ⟨κ₀,C₀,L,hk,hc,hl,?_⟩
  intro κ C hκ hκ' hC
  have ht := (tendsto_rpow_atTop (half_pos hτ)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h κ C hκ hκ' hC,ht.eventually_ge_atTop (2*R),hlog.eventually_ge_atTop 1,
    eventually_gt_atTop (1:ℕ)] with H he hR' hlog' hH
  intro z w l u X x y d hlow hx hy hd J hj hX hY U hu A T hA hT
  have hh : 1 < (H:ℝ) := by exact_mod_cast hH
  have hl' : 0 < Real.log (H:ℝ) := Real.log_pos hh
  have hw : 0 ≤ w := by unfold w; positivity
  have hw' : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlog' (by linarith)
  have hxy := ratio_of_covers hj hR hx.le hw hX hY
  have hyx := ratio_of_covers hj hR hy.le hw hY hX
  have hd' := zero_lt_one.trans_le hd
  by_cases hn : A.Nonempty ∨ T.Nonempty
  · have hlower (v : ℝ) (hp : 0 < v) (hv : l ≤ v*(2*R)) : (H:ℝ)^(τ/2) ≤ v := by
      have ht' := hlow.trans (hv.trans (mul_le_mul_of_nonneg_left hR' hp.le))
      have hh' := zero_lt_one.trans hh
      rw [show (H:ℝ)^τ = (H:ℝ)^(τ/2)*(H:ℝ)^(τ/2) from by
        rw [←Real.rpow_add hh']; ring_nf] at ht'
      exact le_of_mul_le_mul_right ht' (Real.rpow_pos_of_pos hh' _)
    have hboth : l ≤ x*(2*R) ∧ l ≤ y*(2*R) := by
      rcases hn with ha|hb
      · have hh' := slice_lower hw hw' hx hA ha
        constructor <;> nlinarith
      · have hh' := slice_lower hw hw' hy hT hb
        constructor <;> nlinarith
    have hbound := he x y d (hlower x hx hboth.1) (hlower y hy hboth.2)
      hxy hyx hd A T hA.1 hT.1
    by_cases edge : nearCut X R l u J
    · refine hbound.1.trans ?_
      rw [cost,ite_eq_left edge,add_div,div_right_comm L d]
      exact le_add_of_nonneg_left (by positivity)
    · obtain ⟨ha,hb⟩ := far_full hu hx.le hy.le hw hX hY hA hT hn edge
      refine (hbound.2 ha hb).trans_eq ?_
      rw [cost,ite_eq_right edge,add_zero,div_right_comm]
  · replace hn := not_or.mp hn
    rw [not_nonempty_iff_eq_empty.mp hn.1,not_nonempty_iff_eq_empty.mp hn.2,card_empty,
      Nat.cast_zero,zero_div,zero_div,sub_self,abs_zero,mul_zero]
    exact div_nonneg (cost_nonneg hh hl X R l u J) hd'.le

end
end MaynardBilinear
