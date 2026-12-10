import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Major.Base
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Major.Layer
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.MajW.Layer

/-! KTM: the layer bound in the gcd layer `d` of the modulus `qN` (concrete form of `layer_split`).
The characters modulo `Q = qN/d` are lifted to the modulus `N q` (`changeLevel`), where the
almost orthogonality on `A` (from Hypothesis P with `t = 0`) and the bound `M+` are stated. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace KcSec10.MajW

theorem lift_apply {Q M : ℕ} (hQ : Q ∣ M) (χ : DirichletCharacter ℂ Q) (b : ℕ)
    (hb : b.Coprime M) :
    DirichletCharacter.changeLevel hQ χ (b : ZMod M) = χ (b : ZMod Q) := by
  have := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := χ) hQ (a := (b : ℤ))
    (Nat.isCoprime_iff_coprime.mpr hb)
  simpa using this

theorem off_of_lift {Q M : ℕ} [NeZero M] (hQ : Q ∣ M) (A : Finset ℕ)
    (hA : ∀ b ∈ A, b.Coprime M) (ε : ℝ)
    (h : ∀ χ : DirichletCharacter ℂ M, χ ≠ 1 → ‖∑ b ∈ A, χ (b : ZMod M)‖ ≤ ε) :
    ∀ χ ψ : DirichletCharacter ℂ Q, χ ≠ ψ →
      ‖∑ b ∈ A, χ (b : ZMod Q) * star (ψ (b : ZMod Q))‖ ≤ ε := by
  intro χ ψ hne
  have hne' : DirichletCharacter.changeLevel hQ (χ * ψ⁻¹) ≠ 1 := by
    rw [Ne, DirichletCharacter.changeLevel_eq_one_iff]
    intro h1
    exact hne (mul_inv_eq_one.mp h1)
  refine le_of_eq_of_le ?_ (h _ hne')
  congr 1
  refine sum_congr rfl fun b hb => ?_
  rw [lift_apply hQ _ b (hA b hb), MulChar.star_apply', MulChar.mul_apply]

theorem sumI_of_lift {Q M : ℕ} (hQ : Q ∣ M) (I : Finset ℕ) (u : ℕ → ℂ)
    (hI : ∀ m ∈ I, m.Coprime M) (U₁ : ℝ)
    (h : ∀ χ : DirichletCharacter ℂ M, ‖∑ m ∈ I, u m * χ (m : ZMod M)‖ ≤ U₁) :
    ∀ χ : DirichletCharacter ℂ Q, ‖KcMaj.ch Q I u χ‖ ≤ U₁ := by
  intro χ
  refine le_of_eq_of_le ?_ (h (DirichletCharacter.changeLevel hQ χ))
  unfold KcMaj.ch
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [lift_apply hQ _ m (hI m hm)]

set_option maxHeartbeats 6000000 in
theorem lay_conc {N q d : ℕ} [NeZero N] (hq : 0 < q) (hd : d ∈ (q * N).divisors)
    (A I J : Finset ℕ) (w u v : ℕ → ℂ) (Y M₂ X : ℕ) (ε U₁ Lc Pt : ℝ)
    (hw : ∀ b ∈ A, ‖w b‖ ≤ 1) (hAc : ∀ b ∈ A, b.Coprime (q * N))
    (hAcard : (A.card : ℝ) ≤ 4 * Y) (hε : 0 ≤ ε)
    (hoffN : ∀ χ : DirichletCharacter ℂ (N * q), χ ≠ 1 → ‖∑ b ∈ A, χ (b : ZMod (N * q))‖ ≤ ε)
    (hIc : ∀ m ∈ I, m.Coprime (q * N))
    (hUN : ∀ χ : DirichletCharacter ℂ (N * q), ‖∑ m ∈ I, u m * χ (m : ZMod (N * q))‖ ≤ U₁)
    (hLc : 0 ≤ Lc) (hu : ∀ m ∈ I, ‖u m‖ ≤ Lc) (hv : ∀ n ∈ J, ‖v n‖ ≤ Lc)
    (hJ : J ⊆ Ioc M₂ (2 * M₂))
    (hmn : ∀ m ∈ I, ∀ n ∈ J, 1 ≤ m * n ∧ m * n ≤ X)
    (hPt : 0 ≤ Pt)
    (hD : ∀ X' : ℕ, X' ≤ X → (∑ x ∈ Icc 1 X', (x.divisors.card : ℝ) ^ 2) ≤ X' * Pt) :
    KcMaj.lay (q * N) d A I J w u v ≤
      (128 * (2 * Real.log ((q : ℝ) * N) + 1) * (Y : ℝ) ^ 2 * U₁ ^ 2 * Lc ^ 2 * (M₂ : ℝ) ^ 2 /
          N + 8 * Y * ε * ((X : ℝ) / N + 1) * Lc ^ 4 * X * Pt) / d := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hR : 0 < q * N := Nat.mul_pos hq hN0
  obtain ⟨hdR, _⟩ := Nat.mem_divisors.mp hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdR hR
  set Q := q * N / d with hQdef
  have hQ0 : 0 < Q := Nat.div_pos (Nat.le_of_dvd hR hdR) hd0
  haveI : NeZero Q := ⟨hQ0.ne'⟩
  haveI : NeZero (N * q) := ⟨(Nat.mul_pos hN0 hq).ne'⟩
  have hQd : Q * d = q * N := Nat.div_mul_cancel hdR
  have hQM : Q ∣ N * q := by rw [mul_comm N q]; exact Nat.div_dvd_of_dvd hdR
  have hlay : KcMaj.lay (q * N) d A I J w u v =
      KcMaj.layer Q A I (KcMaj.divset J d) w u (fun l => v (d * l)) := by
    unfold KcMaj.lay
    rw [dif_neg (by rw [← hQdef]; exact hQ0.ne')]
  rw [hlay]
  have hAcN : ∀ b ∈ A, b.Coprime (N * q) := fun b hb => by rw [mul_comm]; exact hAc b hb
  have hIcN : ∀ m ∈ I, m.Coprime (N * q) := fun m hm => by rw [mul_comm]; exact hIc m hm
  have hoff := off_of_lift hQM A hAcN ε hoffN
  have hU := sumI_of_lift hQM I u hIcN U₁ hUN
  set J' := KcMaj.divset J d with hJ'
  have hJc : ((J'.card : ℕ) : ℝ) ≤ 2 * M₂ / d := KcMaj.card_divset_le J M₂ d hJ hd0
  have hv' : ∀ l ∈ J', ‖v (d * l)‖ ≤ Lc := by
    intro l hl
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hl
    obtain ⟨hnJ, hdn⟩ := mem_filter.mp hn
    rw [Nat.mul_div_cancel' hdn]
    exact hv n hnJ
  have hV : ∀ χ : DirichletCharacter ℂ Q, ‖KcMaj.ch Q J' (fun l => v (d * l)) χ‖ ≤
      Lc * (2 * M₂ / d) := by
    intro χ
    unfold KcMaj.ch
    refine (norm_sum_le _ _).trans ?_
    calc (∑ l ∈ J', ‖v (d * l) * χ (l : ZMod Q)‖) ≤ ∑ l ∈ J', Lc :=
          sum_le_sum fun l hl => by
            rw [norm_mul]
            calc ‖v (d * l)‖ * ‖χ (l : ZMod Q)‖ ≤ Lc * 1 :=
                  mul_le_mul (hv' l hl) (DirichletCharacter.norm_le_one χ _) (norm_nonneg _) hLc
              _ = Lc := mul_one _
      _ = (J'.card : ℝ) * Lc := by simp
      _ ≤ (2 * M₂ / d) * Lc := mul_le_mul_of_nonneg_right hJc hLc
      _ = Lc * (2 * M₂ / d) := by ring
  -- products in the layer
  have hmn' : ∀ m ∈ I, ∀ l ∈ J', 1 ≤ m * l ∧ m * l ≤ X / d := by
    intro m hm l hl
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hl
    obtain ⟨hnJ, hdn⟩ := mem_filter.mp hn
    obtain ⟨h1, h2⟩ := hmn m hm n hnJ
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at h1
      · exact h
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at h1
      · exact h
    have hl1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn1 hdn) hd0
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rw [← Nat.mul_div_assoc m hdn]
    exact Nat.div_le_div_right h2
  have hPair := pair_mult Q (X / d) I J' u (fun l => v (d * l)) Lc Lc hLc hLc hu hv' hmn'
  have hsplit := layer_split A I J' w u (fun l => v (d * l)) hw ε (8 * Y * ε) U₁
    (Lc * (2 * M₂ / d)) _ hε (by positivity) hoff (by nlinarith) hU hV hPair
  refine hsplit.trans ?_
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hQd' : (d : ℝ) * Q = q * N := by rw [mul_comm]; exact_mod_cast hQd
  have hQle : (Q : ℝ) ≤ q * N := by
    rw [← hQd']; nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd0]
  have hφ : (Q.totient : ℝ)⁻¹ ≤ (2 * Real.log ((q : ℝ) * N) + 1) * d / N := by
    have h1 := KcMaj.totient_lower Q hQ0
    have htot : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.2 hQ0
    have hlog : Real.log (Q : ℝ) ≤ Real.log ((q : ℝ) * N) := Real.log_le_log hQr hQle
    have hlog0 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ0)
    have h2 : (Q.totient : ℝ)⁻¹ ≤ (2 * Real.log Q + 1) / Q := by
      rw [inv_eq_one_div, div_le_div_iff₀ htot hQr]; linarith
    refine h2.trans ?_
    rw [div_le_div_iff₀ hQr hNr]
    have h3 : (2 * Real.log Q + 1) * N ≤ (2 * Real.log ((q : ℝ) * N) + 1) * N :=
      mul_le_mul_of_nonneg_right (by linarith) hNr.le
    have h4 : (2 * Real.log ((q : ℝ) * N) + 1) * N ≤ (2 * Real.log ((q : ℝ) * N) + 1) * d * Q := by
      rw [mul_assoc, hQd']
      apply mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    linarith
  have hA0 : (0 : ℝ) ≤ A.card := by positivity
  have t1 : (Q.totient : ℝ)⁻¹ * (2 * (A.card : ℝ) ^ 2 * (U₁ * (Lc * (2 * M₂ / d))) ^ 2) ≤
      ((2 * Real.log ((q : ℝ) * N) + 1) * d / N) *
        (2 * (4 * (Y : ℝ)) ^ 2 * (U₁ * (Lc * (2 * M₂ / d))) ^ 2) := by
    have hlq : 0 ≤ Real.log ((q : ℝ) * N) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN0
      nlinarith)
    have hc0 : 0 ≤ (2 * Real.log ((q : ℝ) * N) + 1) * d / N := by positivity
    apply mul_le_mul hφ _ (by positivity) hc0
    have : (A.card : ℝ) ^ 2 ≤ (4 * (Y : ℝ)) ^ 2 := pow_le_pow_left₀ hA0 hAcard 2
    nlinarith [sq_nonneg (U₁ * (Lc * (2 * M₂ / d)))]
  have r1 : (((X / d : ℕ) : ℝ)) / Q ≤ (X : ℝ) / N := by
    calc (((X / d : ℕ) : ℝ)) / Q ≤ ((X : ℝ) / d) / Q :=
          div_le_div_of_nonneg_right Nat.cast_div_le hQr.le
      _ = X / (q * N) := by rw [div_div, hQd']
      _ ≤ X / N := div_le_div_of_nonneg_left (by positivity) hNr (by nlinarith)
  have r2 : (∑ x ∈ Icc 1 (X / d), (x.divisors.card : ℝ) ^ 2) ≤ (X : ℝ) / d * Pt :=
    (hD (X / d) (Nat.div_le_self _ _)).trans (mul_le_mul_of_nonneg_right Nat.cast_div_le hPt)
  have t2 : 8 * Y * ε * (((((X / d : ℕ) : ℝ)) / Q + 1) *
        ((Lc * Lc) ^ 2 * ∑ x ∈ Icc 1 (X / d), (x.divisors.card : ℝ) ^ 2)) ≤
      8 * Y * ε * (((X : ℝ) / N + 1) * ((Lc * Lc) ^ 2 * ((X : ℝ) / d * Pt))) := by
    have h0 : 0 ≤ ∑ x ∈ Icc 1 (X / d), (x.divisors.card : ℝ) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have h8 : 0 ≤ 8 * (Y : ℝ) * ε := by positivity
    have hX0 : (0 : ℝ) ≤ (X : ℝ) / N + 1 := by positivity
    apply mul_le_mul_of_nonneg_left _ h8
    apply mul_le_mul (by linarith)
      (mul_le_mul_of_nonneg_left r2 (sq_nonneg _)) (mul_nonneg (sq_nonneg _) h0) hX0
  refine (add_le_add t1 t2).trans (le_of_eq ?_)
  field_simp
  ring

end KcSec10.MajW
