import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit36
import Conjectures.Erdos.P408.Unit37
import Conjectures.Erdos.P408.Unit38
import Conjectures.Erdos.P408.Unit39
import Conjectures.Erdos.P408.Unit40
import Conjectures.Erdos.P408.Unit41
import Conjectures.Erdos.P408.Unit43
import Conjectures.Erdos.P408.Unit44
import Conjectures.Erdos.P408.Unit45
import Conjectures.Erdos.P408.Unit49
import Conjectures.Erdos.P408.Unit51
import Conjectures.Erdos.P408.Unit52
import Conjectures.Erdos.P408.Unit53
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.DiophantineApproximation.Basic

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
private theorem circleDist_le_abs_sub' (t: ℝ) (n: ℤ): circleDist t ≤ |t - n| := round_le t n
theorem card_block_le {β δ η: ℝ} {a' : ℤ} {q' : ℕ} (hq: 0 < q') (hcop: IsCoprime a' q')
    (hη : |q' * β - a'| ≤ η) (hδ : 0 ≤ δ) (t₀ : ℤ) (T : Finset ℤ)
    (hT : ∀ t ∈ T, t₀ ≤ t ∧ t < t₀ + q' ∧ circleDist (t * β) ≤ δ) :
    (T.card : ℝ) ≤ 2 * q' * (δ + η) + 1 := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hη
  set e := (q' : ℝ) * β - a' with he
  set R := (q' : ℝ) * (δ + η) with hR
  set g : ℤ → ℤ := fun t => t * a' - q' * round (t * β) with hg
  have hgb : ∀ t ∈ T, |(g t : ℝ) + t₀ * e| ≤ R := by
    intro t ht
    obtain ⟨h₁, h₂, h₃⟩ := hT t ht
    have hs0 : (0 : ℝ) ≤ t - t₀ := by
      have : (t₀ : ℝ) ≤ t := by exact_mod_cast h₁
      linarith
    have hsq : (t : ℝ) - t₀ ≤ q' := by
      have : (t : ℝ) < t₀ + q' := by exact_mod_cast h₂
      linarith
    have hkey : (g t : ℝ) + t₀ * e = q' * (t * β - round (t * β)) - (t - t₀) * e := by
      simp only [hg, he]
      push_cast
      ring
    rw [hkey]
    calc |(q' : ℝ) * (t * β - round (t * β)) - (t - t₀) * e|
        ≤ |(q' : ℝ) * (t * β - round (t * β))| + |(t - t₀) * e| := abs_sub _ _
      _ = q' * circleDist (t * β) + (t - t₀) * |e| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs0, Nat.abs_cast]
          rfl
      _ ≤ q' * δ + q' * η := add_le_add (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _))
            (mul_le_mul hsq hη (abs_nonneg _) (Nat.cast_nonneg _))
      _ = R := by rw [hR]; ring
  have hinj : Set.InjOn g T := by
    intro t₁ ht₁ t₂ ht₂ h
    simp only [hg] at h
    have hdvd : (q' : ℤ) ∣ (t₁ - t₂) * a' :=
      ⟨round (t₁ * β) - round (t₂ * β), by linear_combination h⟩
    have hdvd' : (q' : ℤ) ∣ t₁ - t₂ := hcop.symm.dvd_of_dvd_mul_right hdvd
    have hlt : |t₁ - t₂| < q' := by
      obtain ⟨a₁, b₁, -⟩ := hT t₁ ht₁
      obtain ⟨a₂, b₂, -⟩ := hT t₂ ht₂
      rw [abs_lt]
      constructor <;> omega
    exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hdvd' hlt)
  set lo := ⌈-(t₀ * e) - R⌉ with hlo
  set hi := ⌊-(t₀ * e) + R⌋ with hhi
  have hmaps : ∀ t ∈ T, g t ∈ Icc lo hi := by
    intro t ht
    have h := abs_le.1 (hgb t ht)
    refine mem_Icc.2 ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  have hcard := card_le_card_of_injOn g hmaps hinj
  rw [Int.card_Icc] at hcard
  have hcast : (T.card : ℝ) ≤ ((hi + 1 - lo).toNat : ℝ) := by exact_mod_cast hcard
  have htoNat : (((hi + 1 - lo).toNat : ℤ) : ℝ) = max ((hi + 1 - lo : ℤ) : ℝ) 0 := by
    rw [Int.toNat_eq_max]
    push_cast
    rfl
  have hhi' : (hi : ℝ) ≤ -(t₀ * e) + R := Int.floor_le _
  have hlo' : -(t₀ * e) - R ≤ (lo : ℝ) := Int.le_ceil _
  have hR0 : 0 ≤ R := by positivity
  calc (T.card : ℝ) ≤ ((hi + 1 - lo).toNat : ℝ) := hcast
    _ = max ((hi + 1 - lo : ℤ) : ℝ) 0 := by rw [← htoNat]; rfl
    _ ≤ 2 * R + 1 := by
        refine max_le ?_ (by linarith)
        push_cast
        linarith
    _ = 2 * q' * (δ + η) + 1 := by rw [hR]; ring
theorem card_filter_circleDist_le {β δ η: ℝ} {a' : ℤ} {q' : ℕ} (hq: 0 < q')
    (hcop : IsCoprime a' q') (hη : |q' * β - a'| ≤ η) (hδ : 0 ≤ δ) (M : ℕ) :
    (((Icc (-(M : ℤ)) M).filter fun t : ℤ => circleDist ((t : ℝ) * β) ≤ δ).card : ℝ) ≤
      (2 * M / q' + 1) * (2 * q' * (δ + η) + 1) := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hη
  set T := (Icc (-(M : ℤ)) M).filter fun t : ℤ => circleDist ((t : ℝ) * β) ≤ δ with hTdef
  set nb := 2 * M / q' + 1 with hnb
  set f : ℤ → ℕ := fun t => ((t + M) / q').toNat with hf
  have hq' : (0 : ℤ) < q' := by exact_mod_cast hq
  have hmaps : ∀ t ∈ T, f t ∈ range nb := by
    intro t ht
    obtain ⟨h₁, h₂⟩ := mem_Icc.1 (mem_filter.1 ht).1
    have h0 : 0 ≤ (t + M) / q' := Int.ediv_nonneg (by omega) hq'.le
    have hle : (t + M) / q' ≤ ((2 * M : ℕ) : ℤ) / q' := Int.ediv_le_ediv hq' (by push_cast; omega)
    rw [mem_range, hnb, Nat.lt_succ_iff]
    have : (((t + M) / q').toNat : ℤ) ≤ ((2 * M / q' : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h0]
      push_cast
      exact_mod_cast hle
    exact_mod_cast this
  have hblock : ∀ b ∈ range nb, ((T.filter fun t => f t = b).card : ℝ) ≤
      2 * q' * (δ + η) + 1 := by
    intro b _
    refine card_block_le hq hcop hη hδ (b * q' - M) _ fun t ht => ?_
    obtain ⟨ht, hfb⟩ := mem_filter.1 ht
    obtain ⟨hIcc, hcd⟩ := mem_filter.1 ht
    obtain ⟨h₁, -⟩ := mem_Icc.1 hIcc
    have h0 : 0 ≤ (t + M) / q' := Int.ediv_nonneg (by omega) hq'.le
    have hb : (t + M) / q' = b := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hfb
      simp only [hf, Int.toNat_of_nonneg h0] at this
      exact this
    have hlow := Int.ediv_mul_le (t + M) hq'.ne'
    have hhigh := Int.lt_ediv_add_one_mul_self (t + M) hq'
    rw [hb] at hlow hhigh
    refine ⟨by linarith, by linarith, hcd⟩
  have hsum := card_eq_sum_card_fiberwise hmaps
  have hnb' : (nb : ℝ) ≤ 2 * M / q' + 1 := by
    rw [hnb]
    push_cast
    have := Nat.cast_div_le (α := ℝ) (m := 2 * M) (n := q')
    push_cast at this
    linarith
  calc (T.card : ℝ) = ∑ b ∈ range nb, ((T.filter fun t => f t = b).card : ℝ) := by
        exact_mod_cast hsum
    _ ≤ ∑ _b ∈ range nb, (2 * q' * (δ + η) + 1) := sum_le_sum hblock
    _ = nb * (2 * q' * (δ + η) + 1) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (2 * M / q' + 1) * (2 * q' * (δ + η) + 1) :=
        mul_le_mul_of_nonneg_right hnb' (by positivity)
theorem exists_approx_of_good {α Y: ℝ} (hY: 1 ≤ Y)
    (hgood : ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ Y ^ (1 / 5 : ℝ) →
      Y ^ (-(7 / 10 : ℝ)) < circleDist (l * α))
    {p : ℕ} (hp : 0 < p) (c₀ : ℤ) :
    ∃ a' : ℤ, ∃ q' : ℕ, 0 < q' ∧ IsCoprime a' q' ∧
      |q' * ((c₀ + α) / p) - a'| ≤ 1 / q' ∧ Y ^ (1 / 5 : ℝ) < q' ∧
        (q' : ℝ) ≤ p * Y ^ (7 / 10 : ℝ) + 1 := by
  set β := (c₀ + α) / p with hβ
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hY0 : 0 < Y := by linarith
  have hY7 : 0 < Y ^ (7 / 10 : ℝ) := Real.rpow_pos_of_pos hY0 _
  set n := ⌈(p : ℝ) * Y ^ (7 / 10 : ℝ)⌉₊ with hn
  have hn0 : 0 < n := Nat.ceil_pos.2 (by positivity)
  have hnle : (p : ℝ) * Y ^ (7 / 10 : ℝ) ≤ n := Nat.le_ceil _
  obtain ⟨Q, hQ, hQden⟩ := Real.exists_rat_abs_sub_le_and_den_le β hn0
  have hd0 : (0 : ℝ) < Q.den := by exact_mod_cast Q.pos
  have hcop : IsCoprime Q.num (Q.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact Q.reduced
  have happ : |(Q.den : ℝ) * β - Q.num| ≤ 1 / ((n : ℝ) + 1) := by
    have hQ' : (Q : ℝ) = Q.num / Q.den := by
      rw [Rat.cast_def]
    have : (Q.den : ℝ) * β - Q.num = Q.den * (β - Q) := by
      rw [hQ']
      field_simp
    rw [this, abs_mul, Nat.abs_cast]
    calc (Q.den : ℝ) * |β - Q| ≤ Q.den * (1 / ((n + 1) * Q.den)) :=
          mul_le_mul_of_nonneg_left hQ hd0.le
      _ = 1 / ((n : ℝ) + 1) := by field_simp
  have hn1 : (Q.den : ℝ) < n + 1 := by
    have : (Q.den : ℝ) ≤ n := by exact_mod_cast hQden
    linarith
  refine ⟨Q.num, Q.den, Q.pos, hcop, ?_, ?_, ?_⟩
  · refine happ.trans ?_
    exact one_div_le_one_div_of_le hd0 hn1.le
  ·
    by_contra hle
    push Not at hle
    have hlt : circleDist (Q.den * α) < Y ^ (-(7 / 10 : ℝ)) := by
      have hid : (Q.den : ℝ) * α - ((p * Q.num - Q.den * c₀ : ℤ) : ℝ) =
          p * ((Q.den : ℝ) * β - Q.num) := by
        rw [hβ]
        push_cast
        field_simp
        ring
      calc circleDist (Q.den * α) ≤ |(Q.den : ℝ) * α - ((p * Q.num - Q.den * c₀ : ℤ) : ℝ)| :=
            circleDist_le_abs_sub' _ _
        _ = p * |(Q.den : ℝ) * β - Q.num| := by rw [hid, abs_mul, Nat.abs_cast]
        _ ≤ p * (1 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left happ hp'.le
        _ < p * (1 / (p * Y ^ (7 / 10 : ℝ))) := by
            refine mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt (by positivity) ?_) hp'
            linarith
        _ = Y ^ (-(7 / 10 : ℝ)) := by
            rw [Real.rpow_neg hY0.le]
            field_simp
    exact absurd (hgood Q.den Q.pos hle) (not_lt.2 hlt.le)
  · have : (Q.den : ℝ) ≤ n := by exact_mod_cast hQden
    have hn' : (n : ℝ) < p * Y ^ (7 / 10 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
theorem exists_lineForm {p: ℕ} (hp: p.Prime) (ℓ: ℕ) :
    ∃ A₁ A₂ : ℤ, ¬ ((p : ℤ) ∣ A₁ ∧ (p : ℤ) ∣ A₂) ∧
      ∀ z : ℤ × ℤ, lineOf p z = ℓ → (p : ℤ) ∣ A₁ * z.1 + A₂ * z.2 := by
  have hF : Fact p.Prime := ⟨hp⟩
  have hp1 : ¬ (p : ℤ) ∣ 1 := by
    rw [Int.natCast_dvd_ofNat]
    exact hp.not_dvd_one
  by_cases hℓ : ℓ < p
  · refine ⟨ℓ, -1, fun h => hp1 (by simpa using h.2), fun z hz => ?_⟩
    unfold lineOf at hz
    split_ifs at hz with h0
    · omega
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hℓ' : ((ℓ : ℕ) : ZMod p) = (z.2 : ZMod p) * (z.1 : ZMod p)⁻¹ := by
        rw [← hz, ZMod.natCast_zmod_val]
      have hcast : (((ℓ : ℤ) * z.1 + -1 * z.2 : ℤ) : ZMod p) =
          ((ℓ : ℕ) : ZMod p) * (z.1 : ZMod p) - (z.2 : ZMod p) := by
        push_cast
        ring
      rw [hcast, hℓ', mul_assoc, inv_mul_cancel₀ h0, mul_one, sub_self]
  · refine ⟨1, 0, fun h => hp1 h.1, fun z hz => ?_⟩
    unfold lineOf at hz
    split_ifs at hz with h0
    · rw [one_mul, zero_mul, add_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact h0
    · exact absurd (hz ▸ ZMod.val_lt _) hℓ
theorem card_filter_line_le {U V u v r Y: ℝ} (hU: 0 < U) (hY: 1 ≤ Y) {w: ℤ × ℤ}
    (hw : w ∈ rootPositions U V u v r) {D : ℕ}
    (hgood : ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ Y ^ (1 / 5 : ℝ) →
      Y ^ (-(7 / 10 : ℝ)) < circleDist (l * D * (tau r (complement w) / tau r w)))
    {p : ℕ} (hp : p.Prime) (hpD : ¬ p ∣ D) (ℓ : ℕ) {M : ℕ} (hM : (M : ℝ) ≤ 6 * Y) :
    (((rootPositions U V u v r).filter fun z =>
        (∃ t ∈ Icc (-(M : ℤ)) M, w.1 * z.2 - w.2 * z.1 = D * t) ∧ lineOf p z = ℓ).card : ℝ) ≤
      2 ^ 13 * (Y / p + Y ^ (4 / 5 : ℝ)) := by
  classical
  set c := complement w with hc
  set α := (D : ℝ) * (tau r c / tau r w) with hα
  have hp0 : 0 < p := hp.pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  have hY0 : 0 < Y := by linarith
  have hY45 : 1 ≤ Y ^ (4 / 5 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hw' := hw
  unfold rootPositions at hw'
  rw [mem_filter] at hw'
  obtain ⟨-, hgcd, hwU, -⟩ := hw'
  have huw : 0 < u * tau r w := hU.trans_le hwU
  have hdetc : w.1 * c.2 - w.2 * c.1 = 1 := by
    simp only [hc, complement]
    have := Int.gcd_eq_gcd_ab w.1 w.2
    rw [hgcd] at this
    push_cast at this
    linarith
  obtain ⟨A₁, A₂, hA0, hA⟩ := exists_lineForm hp ℓ
  set Aw := A₁ * w.1 + A₂ * w.2 with hAw
  set Ac := A₁ * c.1 + A₂ * c.2 with hAc
  have hdecomp : ∀ z : ℤ × ℤ, z.1 = (z.1 * c.2 - z.2 * c.1) * w.1 + (w.1 * z.2 - w.2 * z.1) * c.1 ∧
      z.2 = (z.1 * c.2 - z.2 * c.1) * w.2 + (w.1 * z.2 - w.2 * z.1) * c.2 := fun z =>
    ⟨by linear_combination (-z.1) * hdetc, by linear_combination (-z.2) * hdetc⟩
  have hstrip : ∀ z ∈ rootPositions U V u v r, ∀ t : ℤ, w.1 * z.2 - w.2 * z.1 = D * t →
      0 ≤ ((z.1 * c.2 - z.2 * c.1 : ℤ) : ℝ) + t * α ∧
        ((z.1 * c.2 - z.2 * c.1 : ℤ) : ℝ) + t * α ≤ 16 := by
    intro z hz t ht
    unfold rootPositions at hz
    rw [mem_filter] at hz
    obtain ⟨-, -, hzU, hzU', -⟩ := hz
    have hτ : tau r z = ((z.1 * c.2 - z.2 * c.1 : ℤ) : ℝ) * tau r w + (D * t : ℤ) * tau r c := by
      obtain ⟨h₁, h₂⟩ := hdecomp z
      rw [← ht]
      unfold tau
      have h₁' : (z.1 : ℝ) = ((z.1 * c.2 - z.2 * c.1 : ℤ) : ℝ) * w.1 +
          ((w.1 * z.2 - w.2 * z.1 : ℤ) : ℝ) * c.1 := by exact_mod_cast h₁
      have h₂' : (z.2 : ℝ) = ((z.1 * c.2 - z.2 * c.1 : ℤ) : ℝ) * w.2 +
          ((w.1 * z.2 - w.2 * z.1 : ℤ) : ℝ) * c.2 := by exact_mod_cast h₂
      rw [h₁', h₂']
      ring
    have hτw : tau r w ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at huw
      exact lt_irrefl _ huw
    have hratio : ((z.1 * c.2 - z.2 * c.1 : ℤ) : ℝ) + t * α = (u * tau r z) / (u * tau r w) := by
      rw [hτ, hα]
      have hu : u ≠ 0 := by
        rintro rfl
        rw [zero_mul] at huw
        exact lt_irrefl _ huw
      push_cast
      field_simp
    rw [hratio]
    refine ⟨div_nonneg (hU.le.trans hzU) huw.le, ?_⟩
    rw [div_le_iff₀ huw]
    nlinarith
  have hcount : ∃ β δ η : ℝ, ∃ a' : ℤ, ∃ q' : ℕ, 0 < q' ∧ IsCoprime a' q' ∧
      |q' * β - a'| ≤ η ∧ 0 ≤ δ ∧
      (∀ z ∈ rootPositions U V u v r, ∀ t : ℤ, w.1 * z.2 - w.2 * z.1 = D * t →
        lineOf p z = ℓ → circleDist ((t : ℝ) * β) ≤ δ) ∧
      (2 * M / q' + 1) * (2 * q' * (δ + η) + 1) ≤ 384 * Y / p + 103 * Y ^ (4 / 5 : ℝ) := by
    by_cases hAw0 : (p : ℤ) ∣ Aw
    ·
      have hAc0 : ¬ (p : ℤ) ∣ Ac := by
        intro hAc0
        refine hA0 ⟨?_, ?_⟩
        · have : A₁ = c.2 * Aw - w.2 * Ac := by
            simp only [hAw, hAc]
            linear_combination (-A₁) * hdetc
          rw [this]
          exact dvd_sub (dvd_mul_of_dvd_right hAw0 _) (dvd_mul_of_dvd_right hAc0 _)
        · have : A₂ = w.1 * Ac - c.1 * Aw := by
            simp only [hAw, hAc]
            linear_combination (-A₂) * hdetc
          rw [this]
          exact dvd_sub (dvd_mul_of_dvd_right hAc0 _) (dvd_mul_of_dvd_right hAw0 _)
      refine ⟨1 / p, 0, 0, 1, p, hp0, isCoprime_one_left, ?_, le_rfl, ?_, ?_⟩
      · rw [mul_one_div_cancel hp'.ne', Int.cast_one, sub_self, abs_zero]
      · intro z hz t ht hl
        have hdiv := hA z hl
        obtain ⟨h₁, h₂⟩ := hdecomp z
        have hlin : A₁ * z.1 + A₂ * z.2 = (z.1 * c.2 - z.2 * c.1) * Aw + D * t * Ac := by
          rw [← ht]
          simp only [hAw, hAc]
          linear_combination A₁ * h₁ + A₂ * h₂
        rw [hlin] at hdiv
        have hpt : (p : ℤ) ∣ D * t * Ac := (dvd_add_right (dvd_mul_of_dvd_right hAw0 _)).1 hdiv
        have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
        have hpD' : ¬ (p : ℤ) ∣ D := by exact_mod_cast hpD
        obtain ⟨k, hk⟩ : (p : ℤ) ∣ t := by
          rcases hpp.dvd_or_dvd hpt with h | h
          · exact (hpp.dvd_or_dvd h).resolve_left hpD'
          · exact absurd h hAc0
        rw [hk]
        have : ((p * k : ℤ) : ℝ) * (1 / p) = (k : ℝ) := by
          push_cast
          field_simp
        rw [this]
        have := circleDist_le_abs_sub' (k : ℝ) k
        rw [sub_self, abs_zero] at this
        exact this
      · have hM' : (2 * M / p + 1 : ℝ) * (2 * p * (0 + 0) + 1) = 2 * M / p + 1 := by ring
        rw [hM']
        have h1 : 2 * (M : ℝ) / p ≤ 12 * Y / p :=
          div_le_div_of_nonneg_right (by linarith) hp'.le
        have h2 : 12 * Y / p ≤ 384 * Y / p := by
          gcongr
          norm_num
        linarith
    ·
      have hcopw : IsCoprime Aw p := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        have : Nat.Coprime Aw.natAbs p := by
          rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
          intro h
          exact hAw0 (Int.natCast_dvd.2 h)
        simpa [Int.gcd] using this
      obtain ⟨μ, κ, hμκ⟩ := hcopw
      set c₀ : ℤ := -(D * Ac * μ) with hc₀
      obtain ⟨a', q', hq0, hcop, happ, hqY, hqp⟩ := exists_approx_of_good (α := α) hY
        (fun l hl hlY => by
          have := hgood l hl hlY
          rw [hα, ← mul_assoc]
          exact this) hp0 c₀
      refine ⟨(c₀ + α) / p, 16 / p, 1 / q', a', q', hq0, hcop, happ, by positivity, ?_, ?_⟩
      · intro z hz t ht hl
        have hdiv := hA z hl
        obtain ⟨h₁, h₂⟩ := hdecomp z
        set m := z.1 * c.2 - z.2 * c.1 with hm
        have hlin : A₁ * z.1 + A₂ * z.2 = m * Aw + D * t * Ac := by
          rw [← ht]
          simp only [hAw, hAc, hm]
          linear_combination A₁ * h₁ + A₂ * h₂
        rw [hlin] at hdiv
        have hmc : (p : ℤ) ∣ m - c₀ * t := by
          have : m - c₀ * t = μ * (m * Aw + D * t * Ac) + p * (m * κ) := by
            rw [hc₀]
            linear_combination (-m) * hμκ
          rw [this]
          exact dvd_add (dvd_mul_of_dvd_right hdiv _) (dvd_mul_right _ _)
        obtain ⟨k, hk⟩ := hmc
        obtain ⟨hs₁, hs₂⟩ := hstrip z hz t ht
        rw [← hm] at hs₁ hs₂
        have hid : (t : ℝ) * ((c₀ + α) / p) - ((-k : ℤ) : ℝ) = ((m : ℝ) + t * α) / p := by
          have hk' : (m : ℝ) = c₀ * t + p * k := by
            have := congrArg (fun n : ℤ => (n : ℝ)) hk
            push_cast at this
            linarith
          rw [hk']
          push_cast
          field_simp
          ring
        calc circleDist (t * ((c₀ + α) / p)) ≤ |(t : ℝ) * ((c₀ + α) / p) - ((-k : ℤ) : ℝ)| :=
              circleDist_le_abs_sub' _ _
          _ = ((m : ℝ) + t * α) / p := by
              rw [hid, abs_of_nonneg (div_nonneg hs₁ hp'.le)]
          _ ≤ 16 / p := div_le_div_of_nonneg_right hs₂ hp'.le
      ·
        have hq' : (0 : ℝ) < q' := by exact_mod_cast hq0
        have hY15 : 0 < Y ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hY0 _
        have hexp : 2 * (q' : ℝ) * (16 / p + 1 / q') + 1 = 32 * q' / p + 3 := by
          field_simp
          ring
        rw [hexp]
        have hYq : Y / q' ≤ Y ^ (4 / 5 : ℝ) := by
          rw [div_le_iff₀ hq']
          calc Y = Y ^ (4 / 5 : ℝ) * Y ^ (1 / 5 : ℝ) := by
                rw [← Real.rpow_add hY0]
                norm_num
            _ ≤ Y ^ (4 / 5 : ℝ) * q' := by gcongr
        have hY7 : Y ^ (7 / 10 : ℝ) ≤ Y ^ (4 / 5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
        have hqp' : (q' : ℝ) / p ≤ Y ^ (7 / 10 : ℝ) + 1 := by
          rw [div_le_iff₀ hp']
          have : (1 : ℝ) ≤ p := by exact_mod_cast hp0
          nlinarith [Real.rpow_pos_of_pos hY0 (7 / 10 : ℝ)]
        have hMq : (M : ℝ) / q' ≤ 6 * Y ^ (4 / 5 : ℝ) := by
          calc (M : ℝ) / q' ≤ 6 * Y / q' := by gcongr
            _ = 6 * (Y / q') := by ring
            _ ≤ 6 * Y ^ (4 / 5 : ℝ) := by gcongr
        have hMp : (M : ℝ) / p ≤ 6 * Y / p := by gcongr
        have hexpand : (2 * M / q' + 1 : ℝ) * (32 * q' / p + 3) =
            64 * (M / p) + 6 * (M / q') + 32 * (q' / p) + 3 := by
          field_simp
          ring
        rw [hexpand]
        have : 6 * Y / p * 64 = 384 * Y / p := by ring
        nlinarith
  obtain ⟨β, δ, η, a', q', hq0, hcop, hη, hδ, hgoodt, hbound⟩ := hcount
  set Tg := (Icc (-(M : ℤ)) M).filter fun t : ℤ => circleDist ((t : ℝ) * β) ≤ δ with hTg
  have hsub : ((rootPositions U V u v r).filter fun z =>
      (∃ t ∈ Icc (-(M : ℤ)) M, w.1 * z.2 - w.2 * z.1 = D * t) ∧ lineOf p z = ℓ) ⊆
        Tg.biUnion fun t => (rootPositions U V u v r).filter fun z =>
          w.1 * z.2 - w.2 * z.1 = D * t := by
    intro z hz
    obtain ⟨hzT, ⟨t, htI, ht⟩, hl⟩ := mem_filter.1 hz
    exact mem_biUnion.2 ⟨t, mem_filter.2 ⟨htI, hgoodt z hzT t ht hl⟩, mem_filter.2 ⟨hzT, ht⟩⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have h16 : ∑ t ∈ Tg, ((rootPositions U V u v r).filter fun z =>
      w.1 * z.2 - w.2 * z.1 = D * t).card ≤ ∑ _t ∈ Tg, 16 :=
    sum_le_sum fun t _ => card_filter_det_le hU hw _
  rw [sum_const, smul_eq_mul] at h16
  have hTgc := card_filter_circleDist_le hq0 hcop hη hδ M (β := β)
  have hfin : (((rootPositions U V u v r).filter fun z =>
      (∃ t ∈ Icc (-(M : ℤ)) M, w.1 * z.2 - w.2 * z.1 = D * t) ∧ lineOf p z = ℓ).card : ℝ) ≤
        Tg.card * 16 := by exact_mod_cast hcard.trans h16
  calc _ ≤ (Tg.card : ℝ) * 16 := hfin
    _ ≤ (384 * Y / p + 103 * Y ^ (4 / 5 : ℝ)) * 16 :=
        mul_le_mul_of_nonneg_right (hTgc.trans hbound) (by norm_num)
    _ ≤ 2 ^ 13 * (Y / p + Y ^ (4 / 5 : ℝ)) := by
        have : 0 ≤ Y / p := by positivity
        have : 384 * Y / p = 384 * (Y / p) := by ring
        nlinarith
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
section Coef
variable (q A₀ x: ℝ) (d: Data K) (Y d₀ u v r: ℝ) (B: ℕ)
def compChoices (S I: Finset (Fin K)): Finset (EdgeChoice x d Y d₀ u v r) :=
  (edgeChoices x d Y d₀ u v r).filter fun c =>
    c.2.1 = S ∧ univ.filter (fun i => (c.2.2.2.1 i).2 = true) = I
open scoped Classical in
def compCoef (N: ℕ) (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r): ℂ :=
  -(((if EdgeValid x d Y d₀ u v r B s c then
    ((((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 *
      pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 *
      pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) *
      (∏ i, if (c.2.2.2.1 i).2 then
        (∑ xp : Particle x d, if xp.1 = edgePromoted c i then (s.2.2.1 xp : ℝ) else 0) /
          primeMass x d (c.2.2.2.1 i).1
      else primeWeight q x d N (c.2.2.2.1 i).1) *
      (d₀ / edgePad s c) * dyadicBump ((∏ i, edgeSrc s c i (Fin.last _) : ℕ) / Y) *
      dyadicBump ((∏ i, (c.2.2.2.1 i).1 : ℕ) / Y) * plateau ((edgeDet s c / edgePad s c : ℤ) / Y))
  else 0 : ℝ) : ℂ) *
    arcIntegral A₀ x Y
      (edgeDet s c / edgePad s c - (∏ i, edgeSrc s c i (Fin.last _) : ℕ) +
        (∏ i, (c.2.2.2.1 i).1 : ℕ)))
def compOp (N: ℕ) (S I: Finset (Fin K)) :
    (ChainState x d Y d₀ u v r B → ℂ) → ChainState x d Y d₀ u v r B → ℂ :=
  choiceOp (compChoices x d Y d₀ u v r S I) (compCoef q A₀ x d Y d₀ u v r B N)
    (chainEdgeOut x d Y d₀ u v r B)
end Coef
section Bounds
variable {q A₀ x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B N: ℕ}
theorem compCoef_eq_zero {s: ChainState x d Y d₀ u v r B} {c: EdgeChoice x d Y d₀ u v r}
    (hv : ¬ EdgeValid x d Y d₀ u v r B s c) : compCoef q A₀ x d Y d₀ u v r B N s c = 0 := by
  classical
  unfold compCoef
  rw [ite_eq_right fun h => absurd h hv]
  simp
theorem lt_four_of_dyadicBump_ne_zero {y: ℝ} (h: dyadicBump y ≠ 0): y < 4 := by
  by_contra hy
  push Not at hy
  apply h
  unfold dyadicBump
  rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith),
    sub_self]
private theorem abs_dyadicBump_leFromDirtyComp' (y: ℝ): |dyadicBump y| ≤ 1 := by
  unfold dyadicBump
  have h₁ := smoothTransition.nonneg (y - 1)
  have h₂ := smoothTransition.le_one (y - 1)
  have h₃ := smoothTransition.nonneg (y / 2 - 1)
  have h₄ := smoothTransition.le_one (y / 2 - 1)
  exact abs_le.2 ⟨by linarith, by linarith⟩
private theorem mul_le_one_of_le' {a b: ℝ} (ha: a ≤ 1) (hb0: 0 ≤ b) (hb: b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb0).trans (by rw [one_mul]; exact hb)
theorem labelProd_lt_of_compCoef_ne_zero {s: ChainState x d Y d₀ u v r B}
    {c : EdgeChoice x d Y d₀ u v r} (hY : 0 < Y)
    (h : compCoef q A₀ x d Y d₀ u v r B N s c ≠ 0) :
    ((∏ i, (c.2.2.2.1 i).1 : ℕ) : ℝ) < 4 * Y := by
  classical
  by_cases hv : EdgeValid x d Y d₀ u v r B s c
  · have hη : dyadicBump ((∏ i, (c.2.2.2.1 i).1 : ℕ) / Y) ≠ 0 := by
      intro h0
      apply h
      unfold compCoef
      rw [ite_eq_left hv, h0]
      simp
    have := lt_four_of_dyadicBump_ne_zero hη
    rwa [div_lt_iff₀ hY] at this
  · exact absurd (compCoef_eq_zero hv) h
theorem arcIntegral_eq_zero_of_lt_one {A x Y: ℝ} (h: Real.log x ^ A < 1) (n: ℤ) :
    arcIntegral A x Y n = 0 := by
  unfold arcIntegral
  rw [Nat.floor_eq_zero.2 h]
  simp
theorem compCoef_eq_sub {A₁: ℝ} (h0: ∀ n, arcIntegral A₁ x Y n = 0)
    (s : ChainState x d Y d₀ u v r B) (c : EdgeChoice x d Y d₀ u v r) :
    compCoef q A₀ x d Y d₀ u v r B N s c =
      chainEdgeCoef q A₀ x d Y d₀ u v r B N s c - chainEdgeCoef q A₁ x d Y d₀ u v r B N s c := by
  classical
  unfold compCoef chainEdgeCoef
  by_cases hv : EdgeValid x d Y d₀ u v r B s c
  · simp only [hv, ↓reduceIte, h0]
    ring
  · simp [hv]
theorem norm_compCoef_le_crude {A₁: ℝ} (h0: ∀ n, arcIntegral A₁ x Y n = 0)
    (s : ChainState x d Y d₀ u v r B) (c : EdgeChoice x d Y d₀ u v r) :
    ‖compCoef q A₀ x d Y d₀ u v r B N s c‖ ≤
      ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N s c‖ +
        ‖chainEdgeCoef q A₁ x d Y d₀ u v r B N s c‖ := by
  rw [compCoef_eq_sub h0]
  exact norm_sub_le _ _
open scoped Classical in
theorem norm_compCoef_le (hq: 0 < q) (hq₁: q < 1) (hd₀: 0 < d₀) (hY: 0 < Y)
    (hL : 0 < Real.log x) (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    {s : ChainState x d Y d₀ u v r B} {c : EdgeChoice x d Y d₀ u v r}
    (hv : EdgeValid x d Y d₀ u v r B s c) :
    ‖compCoef q A₀ x d Y d₀ u v r B N s c‖ ≤
      (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 * crudeWeight q x d Y d₀ u v r B N s c *
        ((if ∃ t ∈ Icc (-(⌈5 * Y⌉₊ : ℤ)) ⌈5 * Y⌉₊, edgeDet s c = edgePad s c * t then 1 else 0) *
          (4 * Real.log x ^ (3 * A₀) / Y)) := by
  classical
  have hW := crudeWeight_nonneg hν s c
  have hρ0 : 0 ≤ pendingWeight q := (Real.rpow_pos_of_pos hq _).le
  have hρ1 : pendingWeight q ≤ 1 := Real.rpow_le_one hq.le hq₁.le (by norm_num)
  have hv' := hv
  obtain ⟨-, -, hD₀, -, hdvd, -⟩ := hv
  have hD : 0 < (edgePad s c : ℝ) := hd₀.trans_le hD₀
  set r₀ := (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 with hr₀
  set ψ := plateau ((edgeDet s c / edgePad s c : ℤ) / Y) with hψ
  set Ω := 4 * Real.log x ^ (3 * A₀) / Y with hΩ
  have hr0 : 0 ≤ r₀ := by positivity
  have hΩ0 : 0 ≤ Ω := by positivity
  have hψ0 : 0 ≤ ψ := smoothTransition.nonneg _
  have hψ1 : ψ ≤ 1 := smoothTransition.le_one _
  have hψI : ψ ≤ if ∃ t ∈ Icc (-(⌈5 * Y⌉₊ : ℤ)) ⌈5 * Y⌉₊, edgeDet s c = edgePad s c * t
      then 1 else 0 := by
    split_ifs with ht
    · exact hψ1
    · by_contra hlt
      push Not at hlt
      apply ht
      refine ⟨edgeDet s c / edgePad s c, ?_, (Int.mul_ediv_cancel' hdvd).symm⟩
      have h5 := abs_lt_of_plateau_ne_zero (ne_of_gt hlt)
      rw [abs_div, abs_of_pos hY, div_lt_iff₀ hY] at h5
      have hle : |((edgeDet s c / edgePad s c : ℤ) : ℝ)| ≤ ⌈5 * Y⌉₊ := h5.le.trans (Nat.le_ceil _)
      rw [abs_le] at hle
      exact mem_Icc.2 ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
  have hamp : |r₀ * pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 *
      pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) *
      crudeWeight q x d Y d₀ u v r B N s c * (d₀ / edgePad s c) *
      dyadicBump ((∏ i, edgeSrc s c i (Fin.last _) : ℕ) / Y) *
      dyadicBump ((∏ i, (c.2.2.2.1 i).1 : ℕ) / Y) * ψ| ≤
        r₀ * crudeWeight q x d Y d₀ u v r B N s c * ψ := by
    have hdD0 : 0 ≤ d₀ / (edgePad s c : ℝ) := div_nonneg hd₀.le hD.le
    have hdD1 : d₀ / (edgePad s c : ℝ) ≤ 1 := (div_le_one hD).2 hD₀
    simp only [abs_mul, abs_of_nonneg hr0, abs_of_nonneg hW, abs_of_nonneg hψ0,
      abs_of_nonneg hdD0, abs_of_nonneg (pow_nonneg hρ0 _)]
    have hη₁ := abs_dyadicBump_leFromDirtyComp' ((∏ i, edgeSrc s c i (Fin.last _) : ℕ) / Y)
    have hη₂ := abs_dyadicBump_leFromDirtyComp' ((∏ i, (c.2.2.2.1 i).1 : ℕ) / Y)
    have hp₁ := pow_le_one₀ (n := pendingHits x d s.1.1 s.2.2.1) hρ0 hρ1
    have hp₂ := pow_le_one₀ (n := pendingHits x d c.2.2.1.1 (edgeMem s c)) hρ0 hρ1
    have hfac : pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 *
        pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) * (d₀ / (edgePad s c : ℝ)) *
          |dyadicBump ((∏ i, edgeSrc s c i (Fin.last _) : ℕ) / Y)| *
            |dyadicBump ((∏ i, (c.2.2.2.1 i).1 : ℕ) / Y)| ≤ 1 := by
      exact mul_le_one_of_le' (mul_le_one_of_le' (mul_le_one_of_le' (mul_le_one_of_le' hp₁
        (pow_nonneg hρ0 _) hp₂) hdD0 hdD1) (abs_nonneg _) hη₁) (abs_nonneg _) hη₂
    calc _ = r₀ * crudeWeight q x d Y d₀ u v r B N s c * ψ *
          (pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 *
            pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) * (d₀ / (edgePad s c : ℝ)) *
              |dyadicBump ((∏ i, edgeSrc s c i (Fin.last _) : ℕ) / Y)| *
                |dyadicBump ((∏ i, (c.2.2.2.1 i).1 : ℕ) / Y)|) := by ring
      _ ≤ r₀ * crudeWeight q x d Y d₀ u v r B N s c * ψ * 1 :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = _ := mul_one _
  have harc := norm_arcIntegral_le A₀ hL hY
    (edgeDet s c / edgePad s c - (∏ i, edgeSrc s c i (Fin.last _) : ℕ) +
      (∏ i, (c.2.2.2.1 i).1 : ℕ))
  unfold compCoef
  rw [ite_eq_left hv', norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul hamp harc (norm_nonneg _) (by positivity)).trans ?_
  calc r₀ * crudeWeight q x d Y d₀ u v r B N s c * ψ * Ω
      = r₀ * crudeWeight q x d Y d₀ u v r B N s c * (ψ * Ω) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hψI hΩ0) (mul_nonneg hr0 hW)
theorem norm_compCoef_le' (hq: 0 < q) (hq₁: q < 1) (hd₀: 0 < d₀) (hY: 0 < Y)
    (hL : 0 < Real.log x) (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    {s : ChainState x d Y d₀ u v r B} {c : EdgeChoice x d Y d₀ u v r}
    (hv : EdgeValid x d Y d₀ u v r B s c) :
    ‖compCoef q A₀ x d Y d₀ u v r B N s c‖ ≤
      (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 * crudeWeight q x d Y d₀ u v r B N s c *
        (4 * Real.log x ^ (3 * A₀) / Y) := by
  classical
  refine (norm_compCoef_le hq hq₁ hd₀ hY hL hν hv).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by positivity) (crudeWeight_nonneg hν s c)))
  have hΩ : 0 ≤ 4 * Real.log x ^ (3 * A₀) / Y := by positivity
  calc _ ≤ 1 * (4 * Real.log x ^ (3 * A₀) / Y) :=
        mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) hΩ
    _ = _ := one_mul _
theorem exists_det_of_compCoef_ne_zero (hq: 0 < q) (hq₁: q < 1) (hd₀: 0 < d₀) (hY: 0 < Y)
    (hL : 0 < Real.log x) (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    {s : ChainState x d Y d₀ u v r B} {c : EdgeChoice x d Y d₀ u v r}
    (h : compCoef q A₀ x d Y d₀ u v r B N s c ≠ 0) :
    ∃ t ∈ Icc (-(⌈5 * Y⌉₊ : ℤ)) ⌈5 * Y⌉₊, edgeDet s c = edgePad s c * t := by
  classical
  by_contra ht
  have hv : EdgeValid x d Y d₀ u v r B s c := by
    by_contra hv
    exact h (compCoef_eq_zero hv)
  have := norm_compCoef_le (A₀ := A₀) hq hq₁ hd₀ hY hL hν hv
  rw [ite_eq_right ht, zero_mul, mul_zero] at this
  exact h (norm_le_zero_iff.1 this)
theorem not_dvd_prod_of_ne {M: ℕ} {p: ℕ} (hp: p.Prime) (f: Fin K → Fin M → ℕ)
    (hf : ∀ i h, (f i h).Prime) (hne : ∀ i h, p ≠ f i h) : ¬ p ∣ ∏ i, ∏ h, f i h :=
  Prime.not_dvd_finsetProd hp.prime fun i _ => Prime.not_dvd_finsetProd hp.prime fun h _ hd =>
    hne i h ((Nat.prime_dvd_prime_iff_eq hp (hf i h)).1 hd)
theorem omitProd_last {M: ℕ} (p: Lists K M) (σ: Fin K → Equiv.Perm (Fin (M + 1)))
    (hpos : ∀ i h, 0 < p i h) :
    omitProd p (fun i => σ i (Fin.last M)) = ∏ i, ∏ h : Fin M, p i (σ i h.castSucc) := by
  unfold omitProd
  refine prod_congr rfl fun i _ => ?_
  have h₁ : ∏ h, p i h = (∏ h : Fin M, p i (σ i h.castSucc)) * p i (σ i (Fin.last M)) := by
    rw [← Fin.prod_univ_castSucc (fun h => p i (σ i h))]
    exact (Equiv.prod_comp (σ i) (p i)).symm
  have h₂ : ∏ h, p i h = p i (σ i (Fin.last M)) * ∏ h ∈ univ.erase (σ i (Fin.last M)), p i h :=
    (mul_prod_erase _ _ (mem_univ _)).symm
  rw [h₂, mul_comm] at h₁
  exact mul_right_cancel₀ (hpos i _).ne' h₁
open scoped Classical in
theorem sum_norm_compCoef_le_of_mem (hq: 0 < q) (hq₁: q < 1) (hd₀: 0 < d₀) (hY: 1 ≤ Y)
    (hU : 0 < d₀ * Y * d.Hm) (hL : 0 < Real.log x) (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (hνi : ∀ i, ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ 4)
    (hV : ∀ i, ∀ p ∈ band x (d.a i), 1 / 2 ≤ primeMass x d p)
    {S I : Finset (Fin K)} {i₀ : Fin K} (hi₀ : i₀ ∈ I) {P : ℝ} (hP : 0 < P)
    (hPi : ∀ p ∈ band x (d.a i₀), P ≤ p) (s : ChainState x d Y d₀ u v r B) :
    ∑ c ∈ compChoices x d Y d₀ u v r S I, ‖compCoef q A₀ x d Y d₀ u v r B N s c‖ ≤
      2 ^ K * (2 * B + 4) ^ K *
        (4 * Real.log x ^ (3 * A₀) / Y * (2 ^ 13 * (Y / P + Y ^ (4 / 5 : ℝ)))) := by
  set M := padCount x with hM
  set Ω := 4 * Real.log x ^ (3 * A₀) / Y with hΩ
  set Λ := Ω * (2 ^ 13 * (Y / P + Y ^ (4 / 5 : ℝ))) with hΛ
  have hY0 : 0 < Y := by linarith
  have hΩ0 : 0 ≤ Ω := by positivity
  have hΛ0 : 0 ≤ Λ := by positivity
  have hRHS : 0 ≤ 2 ^ K * (2 * (B : ℝ) + 4) ^ K * Λ := by positivity
  by_cases hg : GoodFirst Y d₀ (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1
  swap
  · refine le_trans (le_of_eq (sum_eq_zero fun c _ => ?_)) hRHS
    rw [compCoef_eq_zero fun hv => hg hv.2.2.2.2.2.1.1, norm_zero]
  set r₀ := (((M + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 with hr₀
  set T := ⌈5 * Y⌉₊ with hT
  set ω : ℕ × Bool → ℝ := fun pf =>
    if pf.2 then 2 * primeMult x d s.2.2.1 pf.1 else primeWeight q x d N pf.1 with hω
  set Dσ : (Fin K → Equiv.Perm (Fin (M + 1))) → ℕ :=
    fun σ => ∏ i, ∏ h : Fin M, s.2.1.1 i (σ i h.castSucc) with hDσ
  set kern : (Fin K → Equiv.Perm (Fin (M + 1))) →
      ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) → ℝ := fun σ z' =>
    if d₀ ≤ (Dσ σ : ℝ) ∧ (Dσ σ : ℝ) < 2 * d₀ ∧
        ∃ t ∈ Icc (-(T : ℤ)) T, s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1 = Dσ σ * t
      then Ω else 0 with hkern
  set Ψ : (Fin K → Equiv.Perm (Fin (M + 1))) →
      ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) → ℕ × Bool → ℝ := fun σ z' pf =>
    if pf.2 ∧ ¬ pf.1 ∣ Dσ σ then
      2 * ∑ xp : Particle x d, if xp.1 = (pf.1, lineOf pf.1 z'.1) then (s.2.2.1 xp : ℝ) else 0
    else 0 with hΨ
  set g : (Fin K → Equiv.Perm (Fin (M + 1))) →
      ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) → Fin K → ℕ × Bool → ℝ :=
    fun σ z' i pf => if i = i₀ then Ψ σ z' pf else ω pf with hg'
  set F : (Fin K → Equiv.Perm (Fin (M + 1))) → ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) →
      (Fin K → ℕ × Bool) → ℝ := fun σ z' lab =>
    r₀ * (∏ i, g σ z' i (lab i)) * kern σ z' with hF
  have hr0 : 0 ≤ r₀ := by positivity
  have hω0 : ∀ pf, 0 ≤ ω pf := fun pf => by
    simp only [hω]
    split_ifs
    exacts [mul_nonneg (by norm_num) (primeMult_nonneg _ _), hν _]
  have hΨ0 : ∀ σ z' pf, 0 ≤ Ψ σ z' pf := fun σ z' pf => by
    simp only [hΨ]
    split_ifs
    · exact mul_nonneg (by norm_num) (sum_nonneg fun xp _ => by split_ifs <;> positivity)
    · exact le_rfl
  have hg0 : ∀ σ z' i pf, 0 ≤ g σ z' i pf := fun σ z' i pf => by
    simp only [hg']
    split_ifs
    exacts [hΨ0 _ _ _, hω0 _]
  have hkern0 : ∀ σ z', 0 ≤ kern σ z' := fun σ z' => by
    simp only [hkern]
    split_ifs
    exacts [hΩ0, le_rfl]
  have hF0 : ∀ σ z' lab, 0 ≤ F σ z' lab := fun σ z' lab =>
    mul_nonneg (mul_nonneg hr0 (prod_nonneg fun i _ => hg0 _ _ _ _)) (hkern0 _ _)
  have hpt : ∀ c ∈ compChoices x d Y d₀ u v r S I,
      ‖compCoef q A₀ x d Y d₀ u v r B N s c‖ ≤ F c.1 c.2.2.1 c.2.2.2.1 := by
    intro c hc
    obtain ⟨hc, hcS, hcI⟩ := mem_filter.1 hc
    by_cases hv : EdgeValid x d Y d₀ u v r B s c
    swap
    · rw [compCoef_eq_zero hv, norm_zero]
      exact hF0 _ _ _
    refine (norm_compCoef_le hq hq₁ hd₀ hY0 hL hν hv).trans ?_
    have hprom : (c.2.2.2.1 i₀).2 = true := by
      have := hcI ▸ hi₀
      exact (mem_filter.1 this).2
    have hban : ¬ (c.2.2.2.1 i₀).1 ∣ Dσ c.1 :=
      not_dvd_prod_of_ne (TypeII.band_prime (mem_band_of_mem_edgeChoices hc i₀)) _
        (fun i h => TypeII.band_prime (mem_band_of_mem_lists s.2.1.2 i _))
        (fun i h => hv.2.1 i₀ i _)
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hr0) ?_ (by positivity)
      (mul_nonneg hr0 (prod_nonneg fun i _ => hg0 _ _ _ _))
    ·
      refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
      · split_ifs
        · exact div_nonneg (sum_nonneg fun xp _ => by split_ifs <;> positivity)
            (le_trans (by norm_num) (hV i _ (mem_band_of_mem_edgeChoices hc i)))
        · exact hν _
      · have hVi := hV i _ (mem_band_of_mem_edgeChoices hc i)
        have hnum0 : 0 ≤ ∑ xp : Particle x d,
            if xp.1 = edgePromoted c i then (s.2.2.1 xp : ℝ) else 0 :=
          sum_nonneg fun xp _ => by split_ifs <;> positivity
        by_cases hi : i = i₀
        · subst hi
          simp only [hg', hΨ, ↓reduceIte, hprom, hban, not_false_eq_true, and_self]
          rw [div_le_iff₀ (by linarith)]
          have : (∑ xp : Particle x d,
              if xp.1 = edgePromoted c i then (s.2.2.1 xp : ℝ) else 0) =
                ∑ xp : Particle x d, if xp.1 = ((c.2.2.2.1 i).1, lineOf (c.2.2.2.1 i).1 c.2.2.1.1)
                  then (s.2.2.1 xp : ℝ) else 0 := rfl
          rw [← this]
          nlinarith
        · simp only [hg', hi, ↓reduceIte, hω]
          split_ifs with hf
          · have hnum : (∑ xp : Particle x d,
                if xp.1 = edgePromoted c i then (s.2.2.1 xp : ℝ) else 0) ≤
                  primeMult x d s.2.2.1 (c.2.2.2.1 i).1 := by
              refine sum_le_sum fun xp _ => ?_
              split_ifs with h₁ h₂ h₂
              · exact le_rfl
              · exact absurd (congrArg Prod.fst h₁) h₂
              · positivity
              · exact le_rfl
            rw [div_le_iff₀ (by linarith)]
            nlinarith [primeMult_nonneg s.2.2.1 (c.2.2.2.1 i).1]
          · exact le_rfl
    ·
      by_cases ht : ∃ t ∈ Icc (-(T : ℤ)) T, edgeDet s c = edgePad s c * t
      · rw [ite_eq_left ht, one_mul]
        have hk : kern c.1 c.2.2.1 = Ω := ite_eq_left ⟨hv.2.2.1, hv.2.2.2.1, ht⟩
        rw [hk]
      · rw [ite_eq_right ht, zero_mul]
        exact hkern0 _ _
  have hT6 : (T : ℝ) ≤ 6 * Y := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 5 * Y by linarith)
    rw [← hT] at this
    linarith
  set Φ : ℕ × Bool → ℝ := fun pf =>
    if pf.2 then 2 * primeMult x d s.2.2.1 pf.1 * Λ else 0 with hΦ
  have hΦ0 : ∀ pf, 0 ≤ Φ pf := fun pf => by
    simp only [hΦ]
    split_ifs
    · exact mul_nonneg (mul_nonneg (by norm_num) (primeMult_nonneg _ _)) hΛ0
    · exact le_rfl
  have hkey : ∀ σ, ∀ pf ∈ band x (d.a i₀) ×ˢ (univ : Finset Bool),
      ∑ z', Ψ σ z' pf * kern σ z' ≤ Φ pf := by
    intro σ pf hpf
    have hpb := (mem_product.1 hpf).1
    have hp := TypeII.band_prime hpb
    have hPp := hPi _ hpb
    by_cases hΨc : pf.2 ∧ ¬ pf.1 ∣ Dσ σ
    swap
    · rw [sum_eq_zero fun z' _ => by simp only [hΨ, ite_eq_right hΨc, zero_mul]]
      exact hΦ0 pf
    by_cases hDr : d₀ ≤ (Dσ σ : ℝ) ∧ (Dσ σ : ℝ) < 2 * d₀
    swap
    · rw [sum_eq_zero fun z' _ => by
        simp only [hkern]
        rw [ite_eq_right fun h => hDr ⟨h.1, h.2.1⟩, mul_zero]]
      exact hΦ0 pf
    have hom := omitProd_last s.2.1.1 σ
      (fun i h => (TypeII.band_prime (mem_band_of_mem_lists s.2.1.2 i h)).pos)
    have hgoodD : ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ Y ^ (1 / 5 : ℝ) →
        Y ^ (-(7 / 10 : ℝ)) <
          circleDist (l * (Dσ σ : ℕ) * (tau r (complement s.1.1) / tau r s.1.1)) := by
      intro l hl hlY
      have := hg (fun i => σ i (Fin.last M)) (by rw [hom]; exact hDr.1) (by rw [hom]; exact hDr.2)
        l hl hlY
      rwa [hom] at this
    have hinner : ∀ xp : Particle x d,
        ∑ z', (if xp.1 = (pf.1, lineOf pf.1 z'.1) then (1 : ℝ) else 0) * kern σ z' ≤
          if xp.1.1 = pf.1 then Λ else 0 := by
      intro xp
      by_cases hxp : xp.1.1 = pf.1
      · rw [ite_eq_left hxp]
        set cond : ℤ × ℤ → Prop := fun z =>
          (∃ t ∈ Icc (-(T : ℤ)) T, s.1.1.1 * z.2 - s.1.1.2 * z.1 = Dσ σ * t) ∧
            lineOf pf.1 z = xp.1.2 with hcond
        have hterm : ∀ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
            (if xp.1 = (pf.1, lineOf pf.1 z'.1) then (1 : ℝ) else 0) * kern σ z' ≤
              if cond z'.1 then Ω else 0 := by
          intro z'
          by_cases h1 : xp.1 = (pf.1, lineOf pf.1 z'.1)
          · rw [ite_eq_left h1, one_mul]
            by_cases ht : ∃ t ∈ Icc (-(T : ℤ)) T, s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1 = Dσ σ * t
            · have hc : cond z'.1 := ⟨ht, (congrArg Prod.snd h1).symm⟩
              rw [ite_eq_left hc]
              simp only [hkern]
              split_ifs
              exacts [le_rfl, hΩ0]
            · have hk : kern σ z' = 0 := ite_eq_right fun h => ht h.2.2
              rw [hk]
              split_ifs
              exacts [hΩ0, le_rfl]
          · rw [ite_eq_right h1, zero_mul]
            split_ifs
            exacts [hΩ0, le_rfl]
        have hcard := card_filter_line_le hU hY s.1.2 hgoodD hp hΨc.2 xp.1.2 hT6
        calc ∑ z', (if xp.1 = (pf.1, lineOf pf.1 z'.1) then (1 : ℝ) else 0) * kern σ z'
            ≤ ∑ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
                if cond z'.1 then Ω else 0 := sum_le_sum fun z' _ => hterm z'
          _ = ∑ z ∈ rootPositions (d₀ * Y * d.Hm) d.Hn u v r, if cond z then Ω else 0 :=
              sum_coe_sort (rootPositions (d₀ * Y * d.Hm) d.Hn u v r)
                (fun z => if cond z then Ω else 0)
          _ = (((rootPositions (d₀ * Y * d.Hm) d.Hn u v r).filter cond).card : ℝ) * Ω := by
              rw [← sum_filter, sum_const, nsmul_eq_mul]
          _ ≤ (2 ^ 13 * (Y / pf.1 + Y ^ (4 / 5 : ℝ))) * Ω :=
              mul_le_mul_of_nonneg_right hcard hΩ0
          _ ≤ (2 ^ 13 * (Y / P + Y ^ (4 / 5 : ℝ))) * Ω := by
              gcongr
          _ = Λ := by rw [hΛ]; ring
      · rw [ite_eq_right hxp]
        refine le_of_eq (sum_eq_zero fun z' _ => ?_)
        rw [ite_eq_right fun h => hxp (congrArg Prod.fst h), zero_mul]
    have hexp : ∀ z', Ψ σ z' pf * kern σ z' = 2 * ∑ xp : Particle x d, (s.2.2.1 xp : ℝ) *
        ((if xp.1 = (pf.1, lineOf pf.1 z'.1) then (1 : ℝ) else 0) * kern σ z') := by
      intro z'
      simp only [hΨ, ite_eq_left hΨc, mul_assoc, sum_mul]
      congr 1
      refine sum_congr rfl fun xp _ => ?_
      split_ifs <;> ring
    calc ∑ z', Ψ σ z' pf * kern σ z'
        = 2 * ∑ xp : Particle x d, (s.2.2.1 xp : ℝ) *
            ∑ z', (if xp.1 = (pf.1, lineOf pf.1 z'.1) then (1 : ℝ) else 0) * kern σ z' := by
          simp only [hexp, ← mul_sum]
          rw [sum_comm]
          simp only [mul_sum]
      _ ≤ 2 * ∑ xp : Particle x d, (s.2.2.1 xp : ℝ) * (if xp.1.1 = pf.1 then Λ else 0) := by
          gcongr with xp
          exact hinner xp
      _ = Φ pf := by
          simp only [hΦ, ite_eq_left hΨc.1, primeMult, mul_ite, mul_zero, mul_sum, sum_mul]
          refine sum_congr rfl fun xp _ => ?_
          split_ifs <;> ring
  have hlab : ∀ i, ∑ pf ∈ band x (d.a i) ×ˢ (univ : Finset Bool), ω pf ≤ 2 * B + 4 := by
    intro i
    rw [sum_product]
    simp only [Fintype.sum_bool, hω, ite_true, Bool.false_eq_true, ite_false, sum_add_distrib,
      ← mul_sum]
    have h₁ := sum_primeMult_le s.2.2.1 (band x (d.a i))
    have h₂ : (memSize s.2.2.1 : ℝ) ≤ B := by exact_mod_cast mem_memStates.1 s.2.2.2
    linarith [hνi i]
  have hlab₀ : ∑ pf ∈ band x (d.a i₀) ×ˢ (univ : Finset Bool), Φ pf ≤ (2 * B + 4) * Λ := by
    rw [sum_product]
    simp only [Fintype.sum_bool, hΦ, ite_true, Bool.false_eq_true, ite_false, add_zero,
      ← sum_mul, ← mul_sum]
    have h₁ := sum_primeMult_le s.2.2.1 (band x (d.a i₀))
    have h₂ : (memSize s.2.2.1 : ℝ) ≤ B := by exact_mod_cast mem_memStates.1 s.2.2.2
    have : 2 * ∑ p ∈ band x (d.a i₀), primeMult x d s.2.2.1 p ≤ 2 * B + 4 := by linarith
    exact mul_le_mul_of_nonneg_right this hΛ0
  set h : Fin K → ℕ × Bool → ℝ := fun i pf => if i = i₀ then Φ pf else ω pf with hh
  have hh0 : ∀ i pf, 0 ≤ h i pf := fun i pf => by
    simp only [hh]
    split_ifs
    exacts [hΦ0 _, hω0 _]
  have hinner : ∀ σ, ∑ lab ∈ Fintype.piFinset (fun i => band x (d.a i) ×ˢ (univ : Finset Bool)),
      ∑ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r), F σ z' lab ≤
        r₀ * ((2 * B + 4) ^ K * Λ) := by
    intro σ
    calc ∑ lab ∈ Fintype.piFinset (fun i => band x (d.a i) ×ˢ (univ : Finset Bool)),
          ∑ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r), F σ z' lab
        ≤ ∑ lab ∈ Fintype.piFinset (fun i => band x (d.a i) ×ˢ (univ : Finset Bool)),
            r₀ * ∏ i, h i (lab i) := by
          refine sum_le_sum fun lab hlab' => ?_
          have hlab₀' : lab i₀ ∈ band x (d.a i₀) ×ˢ (univ : Finset Bool) :=
            Fintype.mem_piFinset.1 hlab' i₀
          have hsplit : ∀ z', ∏ i, g σ z' i (lab i) =
              Ψ σ z' (lab i₀) * ∏ i ∈ univ.erase i₀, ω (lab i) := by
            intro z'
            rw [← mul_prod_erase univ _ (mem_univ i₀)]
            simp only [hg', ↓reduceIte]
            congr 1
            exact prod_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi)
          have hsplit' : ∏ i, h i (lab i) = Φ (lab i₀) * ∏ i ∈ univ.erase i₀, ω (lab i) := by
            rw [← mul_prod_erase univ _ (mem_univ i₀)]
            simp only [hh, ↓reduceIte]
            congr 1
            exact prod_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi)
          have hω' : 0 ≤ ∏ i ∈ univ.erase i₀, ω (lab i) := prod_nonneg fun i _ => hω0 _
          calc ∑ z', F σ z' lab
              = r₀ * (∏ i ∈ univ.erase i₀, ω (lab i)) * ∑ z', Ψ σ z' (lab i₀) * kern σ z' := by
                simp only [hF, hsplit, mul_sum]
                exact sum_congr rfl fun z' _ => by ring
            _ ≤ r₀ * (∏ i ∈ univ.erase i₀, ω (lab i)) * Φ (lab i₀) :=
                mul_le_mul_of_nonneg_left (hkey σ _ hlab₀') (mul_nonneg hr0 hω')
            _ = r₀ * ∏ i, h i (lab i) := by rw [hsplit']; ring
      _ = r₀ * ∏ i, ∑ pf ∈ band x (d.a i) ×ˢ (univ : Finset Bool), h i pf := by
          rw [prod_univ_sum, mul_sum]
      _ ≤ r₀ * ∏ i : Fin K, ((2 * (B : ℝ) + 4) * if i = i₀ then Λ else 1) := by
          refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => sum_nonneg fun pf _ =>
            hh0 _ _) fun i _ => ?_) hr0
          by_cases hi : i = i₀
          · subst hi
            simp only [hh, ↓reduceIte]
            exact hlab₀
          · simp only [hh, hi, ↓reduceIte, mul_one]
            exact hlab i
      _ = r₀ * ((2 * B + 4) ^ K * Λ) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite_eq']
          simp
  have hcard : (Fintype.card (Fin K → Equiv.Perm (Fin (M + 1))) : ℝ) =
      (((M + 1).factorial ^ K : ℕ) : ℝ) := by
    simp [Fintype.card_perm]
  have hf : (((M + 1).factorial ^ K : ℕ) : ℝ) ≠ 0 := by positivity
  calc ∑ c ∈ compChoices x d Y d₀ u v r S I, ‖compCoef q A₀ x d Y d₀ u v r B N s c‖
      ≤ ∑ c ∈ compChoices x d Y d₀ u v r S I, F c.1 c.2.2.1 c.2.2.2.1 := sum_le_sum hpt
    _ ≤ ∑ c ∈ edgeChoices x d Y d₀ u v r, F c.1 c.2.2.1 c.2.2.2.1 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => hF0 _ _ _
    _ = ∑ σ : Fin K → Equiv.Perm (Fin (M + 1)), ∑ _st : Finset (Fin K),
          ∑ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
            ∑ lab ∈ Fintype.piFinset (fun i => band x (d.a i) ×ˢ (univ : Finset Bool)),
              ∑ _σ' : Fin K → Equiv.Perm (Fin (M + 1)), F σ z' lab := by
        simp only [edgeChoices, sum_product]
        rfl
    _ = ∑ σ : Fin K → Equiv.Perm (Fin (M + 1)), ∑ _st : Finset (Fin K),
          (((M + 1).factorial ^ K : ℕ) : ℝ) *
            ∑ lab ∈ Fintype.piFinset (fun i => band x (d.a i) ×ˢ (univ : Finset Bool)),
              ∑ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r), F σ z' lab := by
        refine sum_congr rfl fun σ _ => sum_congr rfl fun _ _ => ?_
        simp only [sum_const, card_univ, nsmul_eq_mul, hcard]
        rw [sum_comm]
        simp only [mul_sum]
    _ ≤ ∑ _σ : Fin K → Equiv.Perm (Fin (M + 1)), ∑ _st : Finset (Fin K),
          (((M + 1).factorial ^ K : ℕ) : ℝ) * (r₀ * ((2 * B + 4) ^ K * Λ)) :=
        sum_le_sum fun σ _ => sum_le_sum fun _ _ =>
          mul_le_mul_of_nonneg_left (hinner σ) (by positivity)
    _ = 2 ^ K * (2 * B + 4) ^ K * Λ := by
        simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_finset, Fintype.card_fin, hcard,
          hr₀]
        field_simp
        push_cast
        ring
open scoped Classical in
theorem sum_col_compCoef_le_of_mem (hq: 0 < q) (hq₁: q < 1) (hd₀: 0 < d₀) (hY: 1 ≤ Y)
    (hU : 0 < d₀ * Y * d.Hm) (hL : 0 < Real.log x)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, ∀ p ∈ band x (d.a i), 1 / 2 ≤ primeMass x d p)
    (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (hνpos : ∀ i, ∀ p ∈ band x (d.a i), 0 < primeWeight q x d N p)
    (hνi : ∀ i, ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ 4)
    {S I : Finset (Fin K)} {i₀ : Fin K} (hi₀ : i₀ ∈ S) {P : ℝ} (hP : 0 < P)
    (hPi : ∀ p ∈ band x (d.a i₀), P ≤ p) (s' : ChainState x d Y d₀ u v r B) :
    ∑ s, ∑ c ∈ compChoices x d Y d₀ u v r S I with chainEdgeOut x d Y d₀ u v r B s c = s',
        chainMeasure q x d Y d₀ u v r B N s * ‖compCoef q A₀ x d Y d₀ u v r B N s c‖ ≤
      3 ^ K * (B + 4) ^ K *
        (B * (4 * Real.log x ^ (3 * A₀) / Y * (2 ^ 13 * (Y / P + Y ^ (4 / 5 : ℝ))))) *
        chainMeasure q x d Y d₀ u v r B N s' := by
  set M := padCount x with hM
  set Ω := 4 * Real.log x ^ (3 * A₀) / Y with hΩ
  set Λ := Ω * (2 ^ 13 * (Y / P + Y ^ (4 / 5 : ℝ))) with hΛ
  set r₀ := (((M + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 with hr₀
  set T := ⌈5 * Y⌉₊ with hT
  have hY0 : 0 < Y := by linarith
  have hΩ0 : 0 ≤ Ω := by positivity
  have hΛ0 : 0 ≤ Λ := by positivity
  have hr0 : 0 ≤ r₀ := by positivity
  have hμ0 : ∀ s : ChainState x d Y d₀ u v r B, 0 ≤ chainMeasure q x d Y d₀ u v r B N s :=
    fun s => mul_nonneg (prod_nonneg fun i _ => prod_nonneg fun h _ => hν _)
      (memWeight_nonneg (fun xp => hν _) _)
  have hRHS : 0 ≤ 3 ^ K * ((B : ℝ) + 4) ^ K * (B * Λ) * chainMeasure q x d Y d₀ u v r B N s' := by
    have := hμ0 s'
    positivity
  set A := ((univ ×ˢ compChoices x d Y d₀ u v r S I).filter fun p =>
      chainEdgeOut x d Y d₀ u v r B p.1 p.2 = s').filter fun p =>
    EdgeValid x d Y d₀ u v r B p.1 p.2 with hA
  have hfacts : ∀ p ∈ A, p.2 ∈ edgeChoices x d Y d₀ u v r ∧ p.2.2.1 = S ∧
      EdgeValid x d Y d₀ u v r B p.1 p.2 ∧
      s'.1 = p.2.2.2.1 ∧ s'.2.1.1 = edgeTgt p.1 p.2 ∧ s'.2.2.1 = edgeMem p.1 p.2 := by
    intro p hp
    simp only [hA, mem_filter, mem_product, mem_univ, true_and] at hp
    obtain ⟨⟨hc, hout⟩, hv⟩ := hp
    obtain ⟨hc, hcS, -⟩ := mem_filter.1 hc
    have he := hout.symm.trans (chainEdgeOut_of_valid hv)
    exact ⟨hc, hcS, hv, congrArg (fun t => t.1) he, congrArg (fun t => t.2.1.1) he,
      congrArg (fun t => t.2.2.1) he⟩
  have hsumA : ∑ s, ∑ c ∈ compChoices x d Y d₀ u v r S I with
      chainEdgeOut x d Y d₀ u v r B s c = s',
      chainMeasure q x d Y d₀ u v r B N s * ‖compCoef q A₀ x d Y d₀ u v r B N s c‖ =
        ∑ p ∈ A, chainMeasure q x d Y d₀ u v r B N p.1 *
          ‖compCoef q A₀ x d Y d₀ u v r B N p.1 p.2‖ := by
    have hne : ∀ p ∈ (univ ×ˢ compChoices x d Y d₀ u v r S I).filter
        (fun p => chainEdgeOut x d Y d₀ u v r B p.1 p.2 = s'),
        chainMeasure q x d Y d₀ u v r B N p.1 *
          ‖compCoef q A₀ x d Y d₀ u v r B N p.1 p.2‖ ≠ 0 →
        EdgeValid x d Y d₀ u v r B p.1 p.2 := by
      intro p _ h
      by_contra hnv
      apply h
      rw [compCoef_eq_zero hnv, norm_zero, mul_zero]
    rw [hA, sum_filter_of_ne hne, sum_filter, sum_product]
    simp only [sum_filter]
    congr! 3
  by_cases hg : GoodFirst Y d₀ (tau r (complement s'.1.1) / tau r s'.1.1) s'.2.1.1
  swap
  · rw [hsumA]
    refine le_trans (le_of_eq (sum_eq_zero fun p hp => ?_)) hRHS
    obtain ⟨-, -, hv, hz, htgt, -⟩ := hfacts p hp
    exact absurd (by rw [hz, htgt]; exact hv.2.2.2.2.2.2.1.1) hg
  set Dp : (Fin K → Equiv.Perm (Fin (M + 1))) → ℕ :=
    fun σ' => ∏ i, ∏ h : Fin M, s'.2.1.1 i ((σ' i).symm h.castSucc) with hDp
  set kern : (Fin K → Equiv.Perm (Fin (M + 1))) →
      ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) → ℝ := fun σ' z =>
    if d₀ ≤ (Dp σ' : ℝ) ∧ (Dp σ' : ℝ) < 2 * d₀ ∧
        ∃ t ∈ Icc (-(T : ℤ)) T, z.1.1 * s'.1.1.2 - z.1.2 * s'.1.1.1 = Dp σ' * t
      then Ω else 0 with hkern
  set Ξ : (Fin K → Equiv.Perm (Fin (M + 1))) → ℕ →
      ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) → ℝ := fun σ' b z =>
    if ¬ b ∣ Dp σ' then
      ∑ xp : Particle x d, if xp.1 = (b, lineOf b z.1) then (s'.2.2.1 xp : ℝ) else 0
    else 0 with hΞ
  set F : (Fin K → Equiv.Perm (Fin (M + 1))) × (Fin K → Equiv.Perm (Fin (M + 1))) ×
      (Fin K → Bool × Bool × ℕ) × ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) → ℝ := fun y =>
    chainMeasure q x d Y d₀ u v r B N s' * r₀ *
      (∏ i, colFactor q x d N s'.2.2.1 (y.2.2.1 i).1 (y.2.2.1 i).2.1 (y.2.2.1 i).2.2) *
      (Ξ y.2.1 (y.2.2.1 i₀).2.2 y.2.2.2 * kern y.2.1 y.2.2.2) with hF
  set φ : ChainState x d Y d₀ u v r B × EdgeChoice x d Y d₀ u v r →
      (Fin K → Equiv.Perm (Fin (M + 1))) × (Fin K → Equiv.Perm (Fin (M + 1))) ×
        (Fin K → Bool × Bool × ℕ) × ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) := fun p =>
    (p.2.1, p.2.2.2.2.2, fun i => (decide (i ∈ p.2.2.1), (p.2.2.2.2.1 i).2,
      edgeSrc p.1 p.2 i (Fin.last _)), p.1.1) with hφ
  set Params := (univ : Finset (Fin K → Equiv.Perm (Fin (M + 1)))) ×ˢ
    (univ : Finset (Fin K → Equiv.Perm (Fin (M + 1)))) ×ˢ
      Fintype.piFinset (fun i => (univ : Finset Bool) ×ˢ (univ : Finset Bool) ×ˢ
        band x (d.a i)) ×ˢ (univ : Finset ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r))
    with hParams
  have hcolF0 : ∀ st f b, 0 ≤ colFactor q x d N s'.2.2.1 st f b := fun st f b =>
    mul_nonneg (by split_ifs; exacts [primeMult_nonneg _ _, hν _]) (by split_ifs <;> norm_num)
  have hΞ0 : ∀ σ' b z, 0 ≤ Ξ σ' b z := fun σ' b z => by
    simp only [hΞ]
    split_ifs
    · exact le_rfl
    · exact sum_nonneg fun xp _ => by split_ifs <;> positivity
  have hkern0 : ∀ σ' z, 0 ≤ kern σ' z := fun σ' z => by
    simp only [hkern]
    split_ifs
    exacts [hΩ0, le_rfl]
  have hF0 : ∀ y, 0 ≤ F y := fun y =>
    mul_nonneg (mul_nonneg (mul_nonneg (hμ0 s') hr0) (prod_nonneg fun i _ => hcolF0 _ _ _))
      (mul_nonneg (hΞ0 _ _ _) (hkern0 _ _))
  have hinj : Set.InjOn φ A := by
    rintro ⟨s₁, c₁⟩ hp₁ ⟨s₂, c₂⟩ hp₂ h
    obtain ⟨hc₁, -, hv₁, hz₁, htgt₁, hmem₁⟩ := hfacts _ hp₁
    obtain ⟨-, -, hv₂, hz₂, htgt₂, hmem₂⟩ := hfacts _ hp₂
    dsimp only at hc₁ hv₁ hz₁ htgt₁ hmem₁ hv₂ hz₂ htgt₂ hmem₂
    simp only [hφ, Prod.mk.injEq] at h
    obtain ⟨hσ, hσ', htr, hz⟩ := h
    have htr' := fun i => congrFun htr i
    simp only [Prod.mk.injEq] at htr'
    have hst : c₁.2.1 = c₂.2.1 := Finset.ext fun i => by simpa using (htr' i).1
    have hb : ∀ i, edgeSrc s₁ c₁ i (Fin.last _) = edgeSrc s₂ c₂ i (Fin.last _) :=
      fun i => (htr' i).2.2
    have htgt : edgeTgt s₁ c₁ = edgeTgt s₂ c₂ := htgt₁.symm.trans htgt₂
    have hlab : c₁.2.2.2.1 = c₂.2.2.2.1 := funext fun i => Prod.ext
      (by rw [label_eq_tgt s₁ c₁, label_eq_tgt s₂ c₂, htgt, hσ']) (htr' i).2.1
    have hc : c₁ = c₂ :=
      Prod.ext hσ (Prod.ext hst (Prod.ext (hz₁.symm.trans hz₂) (Prod.ext hlab hσ')))
    subst hc
    have hact : s₁.2.1.1 = s₂.2.1.1 := by
      funext i h
      have key : ∀ s : ChainState x d Y d₀ u v r B,
          s.2.1.1 i h = edgeSrc s c₁ i ((c₁.1 i).symm h) := fun s => by
        simp only [edgeSrc, Equiv.apply_symm_apply]
      rw [key s₁, key s₂]
      by_cases hl : (c₁.1 i).symm h = Fin.last _
      · rw [hl]
        exact hb i
      · rw [edgeSrc_eq_tgt s₁ c₁ i hl, edgeSrc_eq_tgt s₂ c₁ i hl, htgt]
    have hS : ∀ xp, s₁.2.2.1 xp = s₂.2.2.1 xp := by
      intro xp
      have h₁ := congrFun (hmem₁.symm.trans hmem₂) xp
      have hQ : (c₁.2.1.filter fun i => edgeStored s₁ c₁ i = xp.1) =
          (c₁.2.1.filter fun i => edgeStored s₂ c₁ i = xp.1) :=
        filter_congr fun i _ => by simp only [edgeStored, hb i, hz]
      simp only [edgeMem, hQ] at h₁
      have hP₁ := card_promoted_le hdisj hc₁ hv₁ xp
      have hP₂ := card_promoted_le hdisj hc₁ hv₂ xp
      omega
    exact Prod.ext (Prod.ext hz (Prod.ext (Subtype.ext hact) (Subtype.ext (funext hS)))) rfl
  have hpt : ∀ p ∈ A, chainMeasure q x d Y d₀ u v r B N p.1 *
      ‖compCoef q A₀ x d Y d₀ u v r B N p.1 p.2‖ ≤ F (φ p) := by
    rintro ⟨s, c⟩ hp
    obtain ⟨hc, hcS, hv, hz, htgt, hmem⟩ := hfacts _ hp
    dsimp only at hc hcS hv hz htgt hmem
    have hi₀c : i₀ ∈ c.2.1 := hcS ▸ hi₀
    have hD : edgePad s c = Dp c.2.2.2.2 := by
      rw [edgePad_eq_tgt]
      simp only [hDp, htgt]
      rfl
    have hdet : edgeDet s c = s.1.1.1 * s'.1.1.2 - s.1.1.2 * s'.1.1.1 := by
      rw [hz]
      rfl
    have hμ' : chainMeasure q x d Y d₀ u v r B N s' =
        (∏ i, ∏ h, primeWeight q x d N (edgeTgt s c i h)) *
          memWeight (fun xp : Particle x d => primeWeight q x d N xp.1.1) (edgeMem s c) := by
      rw [chainMeasure, htgt, hmem]
    have hw := crudeWeight_le_col hdisj hV hν hνpos hc hv
    rw [← hμ', ← hmem] at hw
    have hban : ¬ edgeSrc s c i₀ (Fin.last _) ∣ Dp c.2.2.2.2 := by
      rw [← hD]
      refine not_dvd_prod_of_ne (TypeII.band_prime (mem_band_edgeSrc s c i₀ _)) _
        (fun i h => TypeII.band_prime (mem_band_edgeSrc s c i _)) fun i h heq => ?_
      by_cases hi : i = i₀
      · subst hi
        have h1 := injective_of_mem_lists s.2.1.2 i
          (show s.2.1.1 i (c.1 i (Fin.last _)) = s.2.1.1 i (c.1 i h.castSucc) from heq)
        exact Fin.castSucc_ne_last h ((c.1 i).injective h1).symm
      · have hm : edgeSrc s c i₀ (Fin.last _) ∈ band x (d.a i) := by
          rw [heq]
          exact mem_band_edgeSrc s c i _
        exact disjoint_left.1 (hdisj i₀ i (Ne.symm hi)) (mem_band_edgeSrc s c i₀ _) hm
    have hΞ1 : 1 ≤ Ξ c.2.2.2.2 (edgeSrc s c i₀ (Fin.last _)) s.1 := by
      set xs : Particle x d := ⟨edgeStored s c i₀, hv.2.2.2.2.2.2.2.2.1 i₀ hi₀c⟩ with hxs
      have hQ : 1 ≤ (c.2.1.filter fun i => edgeStored s c i = xs.1).card :=
        card_pos.2 ⟨i₀, mem_filter.2 ⟨hi₀c, rfl⟩⟩
      have hS1 : (1 : ℝ) ≤ (s'.2.2.1 xs : ℝ) := by
        rw [hmem]
        have : 1 ≤ edgeMem s c xs := by
          unfold edgeMem
          omega
        exact_mod_cast this
      simp only [hΞ, hban, not_false_eq_true, ite_true]
      calc (1 : ℝ) ≤ (s'.2.2.1 xs : ℝ) := hS1
        _ = if xs.1 = (edgeSrc s c i₀ (Fin.last _), lineOf (edgeSrc s c i₀ (Fin.last _)) s.1.1)
              then (s'.2.2.1 xs : ℝ) else 0 := (ite_eq_left rfl).symm
        _ ≤ _ := single_le_sum (f := fun xp : Particle x d =>
              if xp.1 = (edgeSrc s c i₀ (Fin.last _), lineOf (edgeSrc s c i₀ (Fin.last _)) s.1.1)
                then (s'.2.2.1 xp : ℝ) else 0)
              (fun xp _ => by split_ifs <;> positivity) (mem_univ xs)
    by_cases ht : ∃ t ∈ Icc (-(T : ℤ)) T, edgeDet s c = edgePad s c * t
    swap
    · have h0 : compCoef q A₀ x d Y d₀ u v r B N s c = 0 := by
        by_contra h0
        exact ht (exists_det_of_compCoef_ne_zero hq hq₁ hd₀ hY0 hL hν h0)
      rw [h0, norm_zero, mul_zero]
      exact hF0 _
    have hk : kern c.2.2.2.2 s.1 = Ω := by
      refine ite_eq_left ⟨hD ▸ hv.2.2.1, hD ▸ hv.2.2.2.1, ?_⟩
      rw [← hdet, ← hD]
      exact ht
    have hker : Ω ≤ Ξ c.2.2.2.2 (edgeSrc s c i₀ (Fin.last _)) s.1 * kern c.2.2.2.2 s.1 := by
      rw [hk]
      calc Ω = 1 * Ω := (one_mul Ω).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hΞ1 hΩ0
    calc chainMeasure q x d Y d₀ u v r B N s * ‖compCoef q A₀ x d Y d₀ u v r B N s c‖
        ≤ chainMeasure q x d Y d₀ u v r B N s *
            (r₀ * crudeWeight q x d Y d₀ u v r B N s c * Ω) :=
          mul_le_mul_of_nonneg_left (norm_compCoef_le' hq hq₁ hd₀ hY0 hL hν hv) (hμ0 s)
      _ = r₀ * (chainMeasure q x d Y d₀ u v r B N s * crudeWeight q x d Y d₀ u v r B N s c) *
            Ω := by ring
      _ ≤ r₀ * (chainMeasure q x d Y d₀ u v r B N s' *
            ∏ i, colFactor q x d N s'.2.2.1 (decide (i ∈ c.2.1)) (c.2.2.2.1 i).2
              (edgeSrc s c i (Fin.last _))) *
            (Ξ c.2.2.2.2 (edgeSrc s c i₀ (Fin.last _)) s.1 * kern c.2.2.2.2 s.1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw hr0) hker hΩ0
            (mul_nonneg hr0 (mul_nonneg (hμ0 s') (prod_nonneg fun i _ => hcolF0 _ _ _)))
      _ = F (φ (s, c)) := by
          simp only [hF, hφ]
          ring
  have himage : A.image φ ⊆ Params := by
    intro y hy
    obtain ⟨⟨s, c⟩, -, rfl⟩ := mem_image.1 hy
    simp only [hParams, hφ, mem_product, mem_univ, true_and, and_true, Fintype.mem_piFinset]
    exact fun i => mem_band_edgeSrc s c i (Fin.last _)
  have hT6 : (T : ℝ) ≤ 6 * Y := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 5 * Y by linarith)
    rw [← hT] at this
    linarith
  have hkey : ∀ σ', ∀ b ∈ band x (d.a i₀),
      ∑ z, Ξ σ' b z * kern σ' z ≤ primeMult x d s'.2.2.1 b * Λ := by
    intro σ' b hb
    have hp := TypeII.band_prime hb
    have hPp := hPi _ hb
    have hR0 : 0 ≤ primeMult x d s'.2.2.1 b * Λ := mul_nonneg (primeMult_nonneg _ _) hΛ0
    by_cases hbD : ¬ b ∣ Dp σ'
    swap
    · rw [sum_eq_zero fun z _ => by simp only [hΞ, ite_eq_right hbD, zero_mul]]
      exact hR0
    by_cases hDr : d₀ ≤ (Dp σ' : ℝ) ∧ (Dp σ' : ℝ) < 2 * d₀
    swap
    · rw [sum_eq_zero fun z _ => by
        simp only [hkern]
        rw [ite_eq_right fun h => hDr ⟨h.1, h.2.1⟩, mul_zero]]
      exact hR0
    have hom := omitProd_last s'.2.1.1 (fun i => (σ' i).symm)
      (fun i h => (TypeII.band_prime (mem_band_of_mem_lists s'.2.1.2 i h)).pos)
    have hgoodD : ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ Y ^ (1 / 5 : ℝ) →
        Y ^ (-(7 / 10 : ℝ)) <
          circleDist (l * (Dp σ' : ℕ) * (tau r (complement s'.1.1) / tau r s'.1.1)) := by
      intro l hl hlY
      have := hg (fun i => (σ' i).symm (Fin.last M)) (by rw [hom]; exact hDr.1)
        (by rw [hom]; exact hDr.2) l hl hlY
      rwa [hom] at this
    have hinner : ∀ xp : Particle x d,
        ∑ z, (if xp.1 = (b, lineOf b z.1) then (1 : ℝ) else 0) * kern σ' z ≤
          if xp.1.1 = b then Λ else 0 := by
      intro xp
      by_cases hxp : xp.1.1 = b
      · rw [ite_eq_left hxp]
        set cond : ℤ × ℤ → Prop := fun z =>
          (∃ t ∈ Icc (-(T : ℤ)) T, s'.1.1.1 * z.2 - s'.1.1.2 * z.1 = Dp σ' * t) ∧
            lineOf b z = xp.1.2 with hcond
        have hterm : ∀ z : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
            (if xp.1 = (b, lineOf b z.1) then (1 : ℝ) else 0) * kern σ' z ≤
              if cond z.1 then Ω else 0 := by
          intro z
          by_cases h1 : xp.1 = (b, lineOf b z.1)
          · rw [ite_eq_left h1, one_mul]
            by_cases ht : ∃ t ∈ Icc (-(T : ℤ)) T, z.1.1 * s'.1.1.2 - z.1.2 * s'.1.1.1 = Dp σ' * t
            · obtain ⟨t, htI, ht⟩ := ht
              have hc : cond z.1 := by
                refine ⟨⟨-t, ?_, by linear_combination -ht⟩, (congrArg Prod.snd h1).symm⟩
                obtain ⟨h₁, h₂⟩ := mem_Icc.1 htI
                exact mem_Icc.2 ⟨by omega, by omega⟩
              rw [ite_eq_left hc]
              simp only [hkern]
              split_ifs
              exacts [le_rfl, hΩ0]
            · have hk : kern σ' z = 0 := ite_eq_right fun h => ht h.2.2
              rw [hk]
              split_ifs
              exacts [hΩ0, le_rfl]
          · rw [ite_eq_right h1, zero_mul]
            split_ifs
            exacts [hΩ0, le_rfl]
        have hcard := card_filter_line_le hU hY s'.1.2 hgoodD hp hbD xp.1.2 hT6
        calc ∑ z, (if xp.1 = (b, lineOf b z.1) then (1 : ℝ) else 0) * kern σ' z
            ≤ ∑ z : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
                if cond z.1 then Ω else 0 := sum_le_sum fun z _ => hterm z
          _ = ∑ z ∈ rootPositions (d₀ * Y * d.Hm) d.Hn u v r, if cond z then Ω else 0 :=
              sum_coe_sort (rootPositions (d₀ * Y * d.Hm) d.Hn u v r)
                (fun z => if cond z then Ω else 0)
          _ = (((rootPositions (d₀ * Y * d.Hm) d.Hn u v r).filter cond).card : ℝ) * Ω := by
              rw [← sum_filter, sum_const, nsmul_eq_mul]
          _ ≤ (2 ^ 13 * (Y / b + Y ^ (4 / 5 : ℝ))) * Ω :=
              mul_le_mul_of_nonneg_right hcard hΩ0
          _ ≤ (2 ^ 13 * (Y / P + Y ^ (4 / 5 : ℝ))) * Ω := by
              gcongr
          _ = Λ := by rw [hΛ]; ring
      · rw [ite_eq_right hxp]
        refine le_of_eq (sum_eq_zero fun z _ => ?_)
        rw [ite_eq_right fun h => hxp (congrArg Prod.fst h), zero_mul]
    have hexp : ∀ z, Ξ σ' b z * kern σ' z = ∑ xp : Particle x d, (s'.2.2.1 xp : ℝ) *
        ((if xp.1 = (b, lineOf b z.1) then (1 : ℝ) else 0) * kern σ' z) := by
      intro z
      simp only [hΞ, ite_eq_left hbD, sum_mul]
      refine sum_congr rfl fun xp _ => ?_
      split_ifs <;> ring
    calc ∑ z, Ξ σ' b z * kern σ' z
        = ∑ xp : Particle x d, (s'.2.2.1 xp : ℝ) *
            ∑ z, (if xp.1 = (b, lineOf b z.1) then (1 : ℝ) else 0) * kern σ' z := by
          simp only [hexp]
          rw [sum_comm]
          simp only [mul_sum]
      _ ≤ ∑ xp : Particle x d, (s'.2.2.1 xp : ℝ) * (if xp.1.1 = b then Λ else 0) := by
          gcongr with xp
          exact hinner xp
      _ = primeMult x d s'.2.2.1 b * Λ := by
          simp only [primeMult, mul_ite, mul_zero, sum_mul]
          refine sum_congr rfl fun xp _ => ?_
          split_ifs <;> ring
  have hgroup : ∀ i, ∑ t ∈ (univ : Finset Bool) ×ˢ (univ : Finset Bool) ×ˢ band x (d.a i),
      colFactor q x d N s'.2.2.1 t.1 t.2.1 t.2.2 ≤ 3 * (B + 4) := by
    intro i
    have h₁ := sum_primeMult_le s'.2.2.1 (band x (d.a i))
    have h₂ : (memSize s'.2.2.1 : ℝ) ≤ B := by exact_mod_cast mem_memStates.1 s'.2.2.2
    have h₃ := hνi i
    rw [sum_product, Fintype.sum_bool, sum_product, sum_product, Fintype.sum_bool,
      Fintype.sum_bool]
    simp only [colFactor, ↓reduceIte, Bool.false_eq_true, ← sum_mul]
    linarith
  have hB' : ∀ b, primeMult x d s'.2.2.1 b ≤ B := fun b => by
    have h₁ := sum_primeMult_le s'.2.2.1 {b}
    rw [sum_singleton] at h₁
    have h₂ : (memSize s'.2.2.1 : ℝ) ≤ B := by exact_mod_cast mem_memStates.1 s'.2.2.2
    linarith
  set hh : Fin K → Bool × Bool × ℕ → ℝ := fun i t =>
    if i = i₀ then colFactor q x d N s'.2.2.1 t.1 t.2.1 t.2.2 * (B * Λ)
    else colFactor q x d N s'.2.2.1 t.1 t.2.1 t.2.2 with hhh
  have hhh0 : ∀ i t, 0 ≤ hh i t := fun i t => by
    simp only [hhh]
    split_ifs
    · exact mul_nonneg (hcolF0 _ _ _) (by positivity)
    · exact hcolF0 _ _ _
  have hinnerσ : ∀ σ σ', ∑ tr ∈ Fintype.piFinset (fun i => (univ : Finset Bool) ×ˢ
      (univ : Finset Bool) ×ˢ band x (d.a i)),
      ∑ z : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r), F (σ, σ', tr, z) ≤
        chainMeasure q x d Y d₀ u v r B N s' * r₀ * ((3 * (B + 4)) ^ K * (B * Λ)) := by
    intro σ σ'
    have hμr : 0 ≤ chainMeasure q x d Y d₀ u v r B N s' * r₀ := mul_nonneg (hμ0 s') hr0
    calc ∑ tr ∈ Fintype.piFinset (fun i => (univ : Finset Bool) ×ˢ
          (univ : Finset Bool) ×ˢ band x (d.a i)),
          ∑ z : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r), F (σ, σ', tr, z)
        ≤ ∑ tr ∈ Fintype.piFinset (fun i => (univ : Finset Bool) ×ˢ
            (univ : Finset Bool) ×ˢ band x (d.a i)),
            chainMeasure q x d Y d₀ u v r B N s' * r₀ * ∏ i, hh i (tr i) := by
          refine sum_le_sum fun tr htr => ?_
          have hb₀ : (tr i₀).2.2 ∈ band x (d.a i₀) :=
            (mem_product.1 (mem_product.1 (Fintype.mem_piFinset.1 htr i₀)).2).2
          have hsplit : ∏ i, colFactor q x d N s'.2.2.1 (tr i).1 (tr i).2.1 (tr i).2.2 =
              colFactor q x d N s'.2.2.1 (tr i₀).1 (tr i₀).2.1 (tr i₀).2.2 *
                ∏ i ∈ univ.erase i₀, colFactor q x d N s'.2.2.1 (tr i).1 (tr i).2.1 (tr i).2.2 :=
            (mul_prod_erase univ _ (mem_univ i₀)).symm
          have hsplit' : ∏ i, hh i (tr i) =
              colFactor q x d N s'.2.2.1 (tr i₀).1 (tr i₀).2.1 (tr i₀).2.2 * (B * Λ) *
                ∏ i ∈ univ.erase i₀, colFactor q x d N s'.2.2.1 (tr i).1 (tr i).2.1 (tr i).2.2 := by
            rw [← mul_prod_erase univ _ (mem_univ i₀)]
            simp only [hhh, ↓reduceIte]
            congr 1
            exact prod_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi)
          have hP0 : 0 ≤ ∏ i, colFactor q x d N s'.2.2.1 (tr i).1 (tr i).2.1 (tr i).2.2 :=
            prod_nonneg fun i _ => hcolF0 _ _ _
          calc ∑ z : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r), F (σ, σ', tr, z)
              = chainMeasure q x d Y d₀ u v r B N s' * r₀ *
                  (∏ i, colFactor q x d N s'.2.2.1 (tr i).1 (tr i).2.1 (tr i).2.2) *
                  ∑ z, Ξ σ' (tr i₀).2.2 z * kern σ' z := by
                simp only [hF, mul_sum]
            _ ≤ chainMeasure q x d Y d₀ u v r B N s' * r₀ *
                  (∏ i, colFactor q x d N s'.2.2.1 (tr i).1 (tr i).2.1 (tr i).2.2) *
                  (primeMult x d s'.2.2.1 (tr i₀).2.2 * Λ) :=
                mul_le_mul_of_nonneg_left (hkey σ' _ hb₀) (mul_nonneg hμr hP0)
            _ ≤ chainMeasure q x d Y d₀ u v r B N s' * r₀ *
                  (∏ i, colFactor q x d N s'.2.2.1 (tr i).1 (tr i).2.1 (tr i).2.2) * (B * Λ) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hB' _) hΛ0)
                  (mul_nonneg hμr hP0)
            _ = chainMeasure q x d Y d₀ u v r B N s' * r₀ * ∏ i, hh i (tr i) := by
                rw [hsplit', hsplit]
                ring
      _ = chainMeasure q x d Y d₀ u v r B N s' * r₀ *
            ∏ i, ∑ t ∈ (univ : Finset Bool) ×ˢ (univ : Finset Bool) ×ˢ band x (d.a i), hh i t := by
          rw [prod_univ_sum, mul_sum]
      _ ≤ chainMeasure q x d Y d₀ u v r B N s' * r₀ *
            ∏ i : Fin K, (3 * ((B : ℝ) + 4) * if i = i₀ then B * Λ else 1) := by
          refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => sum_nonneg fun t _ =>
            hhh0 _ _) fun i _ => ?_) hμr
          by_cases hi : i = i₀
          · subst hi
            simp only [hhh, ↓reduceIte, ← sum_mul]
            exact mul_le_mul_of_nonneg_right (hgroup i) (by positivity)
          · simp only [hhh, hi, ↓reduceIte, mul_one]
            exact hgroup i
      _ = chainMeasure q x d Y d₀ u v r B N s' * r₀ * ((3 * (B + 4)) ^ K * (B * Λ)) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite_eq']
          simp
  have hcard : (Fintype.card (Fin K → Equiv.Perm (Fin (M + 1))) : ℝ) =
      (((M + 1).factorial ^ K : ℕ) : ℝ) := by
    simp [Fintype.card_perm]
  have hf : (((M + 1).factorial ^ K : ℕ) : ℝ) ≠ 0 := by positivity
  have hparams : ∑ y ∈ Params, F y ≤
      3 ^ K * (B + 4) ^ K * (B * Λ) * chainMeasure q x d Y d₀ u v r B N s' := by
    calc ∑ y ∈ Params, F y
        = ∑ σ : Fin K → Equiv.Perm (Fin (M + 1)),
            ∑ σ' : Fin K → Equiv.Perm (Fin (M + 1)),
              ∑ tr ∈ Fintype.piFinset (fun i => (univ : Finset Bool) ×ˢ
                (univ : Finset Bool) ×ˢ band x (d.a i)),
                ∑ z : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r), F (σ, σ', tr, z) := by
          simp only [hParams, sum_product]
      _ ≤ ∑ _σ : Fin K → Equiv.Perm (Fin (M + 1)),
            ∑ _σ' : Fin K → Equiv.Perm (Fin (M + 1)),
              chainMeasure q x d Y d₀ u v r B N s' * r₀ * ((3 * (B + 4)) ^ K * (B * Λ)) :=
          sum_le_sum fun σ _ => sum_le_sum fun σ' _ => hinnerσ σ σ'
      _ = 3 ^ K * (B + 4) ^ K * (B * Λ) * chainMeasure q x d Y d₀ u v r B N s' := by
          simp only [sum_const, card_univ, nsmul_eq_mul, hcard, hr₀, mul_pow]
          field_simp
  calc ∑ s, ∑ c ∈ compChoices x d Y d₀ u v r S I with chainEdgeOut x d Y d₀ u v r B s c = s',
        chainMeasure q x d Y d₀ u v r B N s * ‖compCoef q A₀ x d Y d₀ u v r B N s c‖
      = ∑ p ∈ A, chainMeasure q x d Y d₀ u v r B N p.1 *
          ‖compCoef q A₀ x d Y d₀ u v r B N p.1 p.2‖ := hsumA
    _ ≤ ∑ p ∈ A, F (φ p) := sum_le_sum hpt
    _ = ∑ y ∈ A.image φ, F y := (sum_image hinj).symm
    _ ≤ ∑ y ∈ Params, F y := sum_le_sum_of_subset_of_nonneg himage fun y _ _ => hF0 y
    _ ≤ _ := hparams
end Bounds
section Facts
variable {q x: ℝ} {d: Data K} {N: ℕ}
private theorem mem_bandPrimes_of_mem_band {i: Fin K} {p: ℕ} (hp: p ∈ band x (d.a i)) :
    p ∈ bandPrimes x d :=
  mem_biUnion.2 ⟨i, mem_univ i, hp⟩
private theorem primeMass_nonneg (p: ℕ): 0 ≤ primeMass x d p :=
  sum_nonneg fun i _ => by
    split_ifs
    · exact sum_nonneg fun p _ => by positivity
    · exact le_rfl
private theorem half_le_primeMass (hV: ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i))) {i: Fin K}
    {p : ℕ} (hp : p ∈ band x (d.a i)) : 1 / 2 ≤ primeMass x d p :=
  calc 1 / 2 ≤ harmonicMass (band x (d.a i)) := hV i
    _ = if p ∈ band x (d.a i) then harmonicMass (band x (d.a i)) else 0 := (ite_eq_left hp).symm
    _ ≤ primeMass x d p :=
        single_le_sum (f := fun i => if p ∈ band x (d.a i) then harmonicMass (band x (d.a i))
          else 0) (fun j _ => by
            split_ifs
            · exact sum_nonneg fun p _ => by positivity
            · exact le_rfl) (mem_univ i)
private theorem primeWeight_nonneg (hb: ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) (p: ℕ) :
    0 ≤ primeWeight q x d N p := by
  unfold primeWeight
  by_cases hp : p ∈ bandPrimes x d
  · have := hb p hp
    exact one_div_nonneg.2 (mul_nonneg (mul_nonneg (primeMass_nonneg p) (by positivity))
      (by linarith))
  · have h0 : primeMass x d p = 0 :=
      sum_eq_zero fun i _ => ite_eq_right fun hpi => hp (mem_bandPrimes_of_mem_band hpi)
    rw [h0]
    simp
private theorem primeWeight_pos_le (hV: ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) {i : Fin K} {p : ℕ}
    (hp : p ∈ band x (d.a i)) :
    0 < primeWeight q x d N p ∧ primeWeight q x d N p ≤ 4 * (1 / p) := by
  have hV₁ := half_le_primeMass hV hp
  have hb₁ := hb p (mem_bandPrimes_of_mem_band hp)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (TypeII.band_prime hp).pos
  unfold primeWeight
  refine ⟨one_div_pos.2 (mul_pos (mul_pos (by linarith) (by positivity)) (by linarith)), ?_⟩
  calc 1 / (primeMass x d p * ((p : ℝ) + 1) * baseline q N p)
      ≤ 1 / (1 / 2 * p * (1 / 2)) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul (mul_le_mul hV₁ (by linarith) hp0.le (by linarith)) hb₁ (by norm_num)
            (mul_nonneg (by linarith) (by linarith)))
    _ = 4 * (1 / p) := by field_simp; norm_num
private theorem sum_primeWeight_band_le (hV: ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hV₁ : ∀ i, harmonicMass (band x (d.a i)) ≤ 1)
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) (i : Fin K) :
    ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ 4 :=
  calc ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ ∑ p ∈ band x (d.a i), 4 * (1 / (p : ℝ)) :=
        sum_le_sum fun p hp => (primeWeight_pos_le hV hb hp).2
    _ = 4 * harmonicMass (band x (d.a i)) := (mul_sum _ _ _).symm
    _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left (hV₁ i) (by norm_num)
    _ = 4 := mul_one 4
private theorem dampDefect_mem_Icc (hq: 0 < q) (hq₁: q < 1) (N j: ℕ) :
    0 ≤ dampDefect q N j ∧ dampDefect q N j ≤ 1 := by
  have hs : Real.sqrt q ≤ 1 := Real.sqrt_le_one.2 hq₁.le
  unfold dampDefect
  split_ifs <;> constructor <;> linarith [Real.sqrt_nonneg q]
private theorem half_le_baseline (hq: 0 < q) (hq₁: q < 1) {N p: ℕ}
    (hp : 2 * N + 1 ≤ p) : 1 / 2 ≤ baseline q N p := by
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  have hNp : 2 * ((N : ℝ) + 1) ≤ p + 1 := by exact_mod_cast (show 2 * (N + 1) ≤ p + 1 by omega)
  have hsum : ∑ j ∈ range (N + 1), dampDefect q N j ≤ (N : ℝ) + 1 :=
    calc ∑ j ∈ range (N + 1), dampDefect q N j ≤ ∑ _j ∈ range (N + 1), (1 : ℝ) :=
          sum_le_sum fun j _ => (dampDefect_mem_Icc hq hq₁ N j).2
      _ = (N : ℝ) + 1 := by simp
  have h₁ : ((p : ℝ) + 1)⁻¹ * ∑ j ∈ range (N + 1), dampDefect q N j ≤ 1 / 2 := by
    rw [inv_mul_le_iff₀ hp1]
    linarith
  unfold baseline
  linarith
end Facts
private theorem eventually_two_mul_add_one_le {C CX alo ahi g: ℝ} (halo: 1 / 10 < alo) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      ∀ p ∈ bandPrimes x d, 2 * (2 * momentPower x) + 1 ≤ p := by
  have hL := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_rpow_lt_of_mem_band (by linarith : 0 < alo) 1,
    hL.eventually_ge_atTop 8, Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with x hbig hs8 hL0 d hd p hp
  obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
  have hLp := hbig (d.a i) (hd.window i).1 p hpi
  rw [Real.rpow_one] at hLp
  set s := Real.log x ^ (1 / 2 : ℝ) with hs
  have hs8' : 8 ≤ s := hs8
  have hss : s * s = Real.log x := by
    rw [hs, ← Real.rpow_add hL0]
    norm_num
  have hR : (momentPower x : ℝ) < s / 2 + 1 := by
    unfold momentPower
    exact Nat.ceil_lt_add_one (by linarith)
  have h8 : 8 * s ≤ s * s := mul_le_mul_of_nonneg_right hs8' (by linarith)
  have : ((2 * (2 * momentPower x) + 1 : ℕ) : ℝ) < p := by
    push_cast
    linarith
  exact_mod_cast this.le
private theorem normLe_choiceOp_of_eq_zero {ι κ γ: Type*} [Fintype ι] [Fintype κ]
    {μ : ι → ℝ} {ν : κ → ℝ} (hν : ∀ j, 0 ≤ ν j) {cs : Finset γ} {a : ι → γ → ℂ}
    {out : ι → γ → κ} (ha : ∀ i, ∀ c ∈ cs, a i c = 0) (c : ℝ) :
    NormLe μ ν (choiceOp cs a out) c := by
  intro f
  have h0 : choiceOp cs a out f = 0 := funext fun i => sum_eq_zero fun c hc => by
    rw [ha i c hc, zero_mul]
  rw [h0]
  simp only [wnormSq, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sum_const_zero]
  exact mul_nonneg (sq_nonneg _) (sum_nonneg fun j _ => mul_nonneg (hν j) (sq_nonneg _))
private theorem final_le {L c₁ A G: ℝ} (hL: 1 ≤ L) (hc: c₁ ≤ L) (K: ℕ) :
    c₁ * (L ^ 3) ^ K * (L ^ 3) ^ K * L ^ (3 * A) * L ^ (3 * A) * L ^ 3 *
        L ^ (-(6 * (K : ℝ) + 6 * A + 3 + 2 * |G| + 3)) ≤
      (L ^ (-(G + 1))) ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hpow : (L ^ 3) ^ K * (L ^ 3) ^ K * L ^ (3 * A) * L ^ (3 * A) * L ^ 3 *
      L ^ (-(6 * (K : ℝ) + 6 * A + 3 + 2 * |G| + 3)) = L ^ (-(2 * |G| + 3)) := by
    rw [← pow_mul, ← pow_add, ← Real.rpow_natCast, ← Real.rpow_add hL0, ← Real.rpow_natCast,
      ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1
    push_cast
    ring
  have hsq : (L ^ (-(G + 1))) ^ 2 = L ^ (-(2 * G + 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1
    push_cast
    ring
  calc c₁ * (L ^ 3) ^ K * (L ^ 3) ^ K * L ^ (3 * A) * L ^ (3 * A) * L ^ 3 *
        L ^ (-(6 * (K : ℝ) + 6 * A + 3 + 2 * |G| + 3))
      = c₁ * L ^ (-(2 * |G| + 3)) := by rw [← hpow]; ring
    _ ≤ L * L ^ (-(2 * |G| + 3)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = L ^ (-(2 * |G| + 2)) := by
        rw [show L * L ^ (-(2 * |G| + 3)) = L ^ (1 : ℝ) * L ^ (-(2 * |G| + 3)) by
          rw [Real.rpow_one], ← Real.rpow_add hL0]
        congr 1
        ring
    _ ≤ L ^ (-(2 * G + 2)) :=
        Real.rpow_le_rpow_of_exponent_le hL (by linarith [le_abs_self G])
    _ = _ := hsq.symm
theorem eventually_compOp_normLe {q C CX alo ahi g A₀ G: ℝ} (hq: 0 < q) (hq₁: q < 1)
    (halo : 1 / 10 < alo) (hg : 0 < g) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      ∀ (Y d₀ u v r : ℝ) (B : ℕ), 1 ≤ Y → 0 < d₀ → (B : ℝ) ≤ Real.log x ^ 3 →
      ∀ S I : Finset (Fin K), (S, I) ≠ (∅, ∅) →
        NormLe (fun s => chainMeasure q x d Y d₀ u v r B (2 * momentPower x) s)
          (fun s => chainMeasure q x d Y d₀ u v r B (2 * momentPower x) s)
          (compOp q A₀ x d Y d₀ u v r B (2 * momentPower x) S I)
          (Real.log x ^ (-(G + 1))) := by
  classical
  set Am := max A₀ 0 with hAm
  set E : ℝ := 5 * (6 * (K : ℝ) + 6 * Am + 3 + 2 * |G| + 3) with hE
  set c₁ : ℝ := 180 ^ K * 2 ^ 28 with hc₁
  have hc₁1 : 1 ≤ c₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num)
  have hAm0 : 0 ≤ Am := le_max_right _ _
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  filter_upwards [eventually_harmonicMass_band halo.le, eventually_band_disjoint hg,
    eventually_two_mul_add_one_le halo, eventually_rpow_lt_of_mem_band (by linarith : 0 < alo) E,
    Real.tendsto_log_atTop.eventually_ge_atTop (max c₁ 2), eventually_gt_atTop 0]
    with x hV hdisj hbig hbandE hLc hx d hd Y d₀ u v r B hY hd₀ hB S I hSI
  set N := 2 * momentPower x with hN
  set L := Real.log x with hLdef
  have hL2 : 2 ≤ L := le_of_max_le_right hLc
  have hLc₁ : c₁ ≤ L := le_of_max_le_left hLc
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hY0 : 0 < Y := by linarith
  have hV₀ : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)) := fun i => (hV _ (hd.window i).1).1
  have hV₁ : ∀ i, harmonicMass (band x (d.a i)) ≤ 1 := fun i => (hV _ (hd.window i).1).2
  have hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p :=
    fun p hp => half_le_baseline hq hq₁ (hbig d hd p hp)
  have hdisj' : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdisj _ _ (hd.gap i j h)
    · exact (hdisj _ _ (hd.gap j i h)).symm
  have hHm : 0 < d.Hm := (Real.rpow_pos_of_pos hx _).trans_le hd.Hm_ge
  have hU : 0 < d₀ * Y * d.Hm := by positivity
  have hν := primeWeight_nonneg (q := q) (x := x) (d := d) (N := N) hb
  have hνpos : ∀ i, ∀ p ∈ band x (d.a i), 0 < primeWeight q x d N p :=
    fun i p hp => (primeWeight_pos_le hV₀ hb hp).1
  have hνi := sum_primeWeight_band_le (q := q) (N := N) hV₀ hV₁ hb
  have hVp : ∀ i, ∀ p ∈ band x (d.a i), 1 / 2 ≤ primeMass x d p :=
    fun i p hp => half_le_primeMass hV₀ hp
  have hμ0 : ∀ s : ChainState x d Y d₀ u v r B, 0 ≤ chainMeasure q x d Y d₀ u v r B N s :=
    fun s => mul_nonneg (prod_nonneg fun i _ => prod_nonneg fun h _ => hν _)
      (memWeight_nonneg (fun xp => hν _) _)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin K, i₀ ∈ S ∨ i₀ ∈ I := by
    by_contra h
    push Not at h
    exact hSI (Prod.ext (eq_empty_of_forall_notMem fun i hi => (h i).1 hi)
      (eq_empty_of_forall_notMem fun i hi => (h i).2 hi))
  by_cases hYs : 4 * Y ≤ L ^ E
  · refine normLe_choiceOp_of_eq_zero hμ0 (fun s c hc => ?_) _
    by_contra hne
    have hlt := labelProd_lt_of_compCoef_ne_zero hY0 hne
    have hcE := (mem_filter.1 hc).1
    have hbig' := hbandE (d.a i₀) (hd.window i₀).1 _ (mem_band_of_mem_edgeChoices hcE i₀)
    have hle : ((c.2.2.2.1 i₀).1 : ℝ) ≤ ((∏ i, (c.2.2.2.1 i).1 : ℕ) : ℝ) := by
      exact_mod_cast Finset.single_le_prod
        (fun i _ => (TypeII.band_prime (mem_band_of_mem_edgeChoices hcE i)).one_lt.le)
        (mem_univ i₀)
    linarith
  push Not at hYs
  set δ := L ^ (-(E / 5)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hLE5 : 0 < L ^ (E / 5) := by positivity
  have hδinv : δ = 1 / L ^ (E / 5) := by rw [hδ, Real.rpow_neg hL0.le, one_div]
  have hPi : ∀ i, ∀ p ∈ band x (d.a i), L ^ E ≤ p :=
    fun i p hp => (hbandE _ (hd.window i).1 p hp).le
  have hY5 : 0 < Y ^ (1 / 5 : ℝ) := by positivity
  have hYY : Y ^ (4 / 5 : ℝ) = Y * (1 / Y ^ (1 / 5 : ℝ)) := by
    rw [mul_one_div, eq_div_iff hY5.ne', ← Real.rpow_add hY0]
    norm_num
  have hE5 : L ^ (E / 5) ≤ 2 * Y ^ (1 / 5 : ℝ) := by
    have h5 : (L ^ (E / 5)) ^ 5 ≤ (2 * Y ^ (1 / 5 : ℝ)) ^ 5 := by
      rw [mul_pow, ← Real.rpow_natCast (L ^ (E / 5)), ← Real.rpow_natCast (Y ^ (1 / 5 : ℝ)),
        ← Real.rpow_mul hL0.le, ← Real.rpow_mul hY0.le]
      norm_num
      linarith
    exact (pow_le_pow_iff_left₀ hLE5.le (by positivity) (by norm_num)).1 h5
  have hdecay : 1 / L ^ E + 1 / Y ^ (1 / 5 : ℝ) ≤ 3 * δ := by
    have h₁ : 1 / L ^ E ≤ δ := by
      rw [hδinv]
      exact one_div_le_one_div_of_le hLE5
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
    have h₂ : 1 / Y ^ (1 / 5 : ℝ) ≤ 2 * δ := by
      rw [hδinv, div_le_iff₀ hY5]
      rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hLE5]
      linarith
    linarith
  set Λ := 4 * L ^ (3 * A₀) / Y * (2 ^ 13 * (Y / L ^ E + Y ^ (4 / 5 : ℝ))) with hΛ
  have hLA : L ^ (3 * A₀) ≤ L ^ (3 * Am) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hAm]; linarith [le_max_left A₀ 0])
  have hΛ0 : 0 ≤ Λ := by positivity
  have hΛle : Λ ≤ 2 ^ 17 * L ^ (3 * Am) * δ := by
    have hsplit : Λ = 2 ^ 15 * L ^ (3 * A₀) * (1 / L ^ E + 1 / Y ^ (1 / 5 : ℝ)) := by
      rw [hΛ, hYY]
      field_simp
      norm_num
    rw [hsplit]
    calc 2 ^ 15 * L ^ (3 * A₀) * (1 / L ^ E + 1 / Y ^ (1 / 5 : ℝ))
        ≤ 2 ^ 15 * L ^ (3 * Am) * (3 * δ) := by gcongr
      _ ≤ 2 ^ 17 * L ^ (3 * Am) * δ := by nlinarith [Real.rpow_nonneg hL0.le (3 * Am)]
  have hno : ∀ n, arcIntegral (-1) x Y n = 0 := arcIntegral_eq_zero_of_lt_one (by
    rw [Real.rpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by linarith))
  set κ : ℝ := 16 * (1 + 52 * L ^ (3 * A₀)) + 16 * (1 + 52 * L ^ (3 * (-1 : ℝ))) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκle : κ ≤ 1696 * L ^ (3 * Am) := by
    have h1 : L ^ (3 * (-1 : ℝ)) ≤ L ^ (3 * Am) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : 1 ≤ L ^ (3 * Am) := Real.one_le_rpow hL1 (by linarith)
    linarith
  have hrowc : ∀ s, ∑ c ∈ compChoices x d Y d₀ u v r S I,
      ‖compCoef q A₀ x d Y d₀ u v r B N s c‖ ≤ 2 ^ K * (2 * B + 4) ^ K * κ := by
    intro s
    calc ∑ c ∈ compChoices x d Y d₀ u v r S I, ‖compCoef q A₀ x d Y d₀ u v r B N s c‖
        ≤ ∑ c ∈ edgeChoices x d Y d₀ u v r, (‖chainEdgeCoef q A₀ x d Y d₀ u v r B N s c‖ +
            ‖chainEdgeCoef q (-1) x d Y d₀ u v r B N s c‖) :=
          (sum_le_sum fun c _ => norm_compCoef_le_crude hno s c).trans
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => by positivity)
      _ ≤ 2 ^ K * (2 * B + 4) ^ K * (16 * (1 + 52 * L ^ (3 * A₀))) +
            2 ^ K * (2 * B + 4) ^ K * (16 * (1 + 52 * L ^ (3 * (-1 : ℝ)))) := by
          rw [sum_add_distrib]
          exact add_le_add (sum_norm_chainEdgeCoef_le hq hq₁ hd₀ hY hU hL0 hν hνi hVp s)
            (sum_norm_chainEdgeCoef_le hq hq₁ hd₀ hY hU hL0 hν hνi hVp s)
      _ = 2 ^ K * (2 * B + 4) ^ K * κ := by rw [hκ]; ring
  have hcolc : ∀ s', ∑ s, ∑ c ∈ compChoices x d Y d₀ u v r S I with
      chainEdgeOut x d Y d₀ u v r B s c = s',
        chainMeasure q x d Y d₀ u v r B N s * ‖compCoef q A₀ x d Y d₀ u v r B N s c‖ ≤
      3 ^ K * (B + 4) ^ K * κ * chainMeasure q x d Y d₀ u v r B N s' := by
    intro s'
    calc ∑ s, ∑ c ∈ compChoices x d Y d₀ u v r S I with chainEdgeOut x d Y d₀ u v r B s c = s',
          chainMeasure q x d Y d₀ u v r B N s * ‖compCoef q A₀ x d Y d₀ u v r B N s c‖
        ≤ ∑ s, ∑ c ∈ edgeChoices x d Y d₀ u v r with chainEdgeOut x d Y d₀ u v r B s c = s',
            (chainMeasure q x d Y d₀ u v r B N s * ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N s c‖ +
              chainMeasure q x d Y d₀ u v r B N s *
                ‖chainEdgeCoef q (-1) x d Y d₀ u v r B N s c‖) := by
          refine sum_le_sum fun s _ => ?_
          refine (sum_le_sum fun c _ => ?_).trans (sum_le_sum_of_subset_of_nonneg
            (filter_subset_filter _ (filter_subset _ _)) fun c _ _ => by
              have := hμ0 s
              positivity)
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_compCoef_le_crude hno s c) (hμ0 s)
      _ ≤ 3 ^ K * (B + 4) ^ K * (16 * (1 + 52 * L ^ (3 * A₀))) *
            chainMeasure q x d Y d₀ u v r B N s' +
          3 ^ K * (B + 4) ^ K * (16 * (1 + 52 * L ^ (3 * (-1 : ℝ)))) *
            chainMeasure q x d Y d₀ u v r B N s' := by
          simp only [sum_add_distrib]
          exact add_le_add
            (sum_col_chainEdgeCoef_le hq hq₁ hd₀ hY hU hL0 hdisj' hVp hν hνpos hνi s')
            (sum_col_chainEdgeCoef_le hq hq₁ hd₀ hY hU hL0 hdisj' hVp hν hνpos hνi s')
      _ = 3 ^ K * (B + 4) ^ K * κ * chainMeasure q x d Y d₀ u v r B N s' := by rw [hκ]; ring
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
  have h2B : 2 * (B : ℝ) + 4 ≤ 6 * L ^ 3 := by linarith
  have hB4 : (B : ℝ) + 4 ≤ 5 * L ^ 3 := by linarith
  have hfin : ∀ R C' : ℝ, 0 ≤ R → 0 ≤ C' →
      R * C' ≤ c₁ * (L ^ 3) ^ K * (L ^ 3) ^ K * L ^ (3 * Am) * L ^ (3 * Am) * L ^ 3 * δ →
      (∀ s, ∑ c ∈ compChoices x d Y d₀ u v r S I,
        ‖compCoef q A₀ x d Y d₀ u v r B N s c‖ * 1 ≤ R * 1) →
      (∀ s', ∑ s, ∑ c ∈ compChoices x d Y d₀ u v r S I with
        chainEdgeOut x d Y d₀ u v r B s c = s',
          chainMeasure q x d Y d₀ u v r B N s * ‖compCoef q A₀ x d Y d₀ u v r B N s c‖ * 1 ≤
        C' * (chainMeasure q x d Y d₀ u v r B N s' * 1)) →
      NormLe (fun s => chainMeasure q x d Y d₀ u v r B N s)
        (fun s => chainMeasure q x d Y d₀ u v r B N s)
        (compOp q A₀ x d Y d₀ u v r B N S I) (L ^ (-(G + 1))) := by
    intro R C' hR hC' hRC hrow hcol f
    have hnorm := normLe_choiceOp (h := fun _ => (1 : ℝ)) (h' := fun _ => (1 : ℝ)) hR hC' hμ0
      (fun _ => one_pos) hrow hcol f
    refine hnorm.trans (mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun s _ => mul_nonneg (hμ0 s) (sq_nonneg _)))
    rw [Real.sq_sqrt (mul_nonneg hR hC')]
    refine hRC.trans ?_
    rw [hδ, hE, show 5 * (6 * (K : ℝ) + 6 * Am + 3 + 2 * |G| + 3) / 5 =
      6 * (K : ℝ) + 6 * Am + 3 + 2 * |G| + 3 by ring]
    exact final_le hL1 hLc₁ K
  have hR0 : ∀ R : ℝ, 0 ≤ R → (∀ s, ∑ c ∈ compChoices x d Y d₀ u v r S I,
      ‖compCoef q A₀ x d Y d₀ u v r B N s c‖ ≤ R) → ∀ s, ∑ c ∈ compChoices x d Y d₀ u v r S I,
        ‖compCoef q A₀ x d Y d₀ u v r B N s c‖ * 1 ≤ R * 1 := fun R _ h s => by
    simp only [mul_one]
    exact h s
  have hC0 : ∀ C' : ℝ, (∀ s', ∑ s, ∑ c ∈ compChoices x d Y d₀ u v r S I with
      chainEdgeOut x d Y d₀ u v r B s c = s',
        chainMeasure q x d Y d₀ u v r B N s * ‖compCoef q A₀ x d Y d₀ u v r B N s c‖ ≤
      C' * chainMeasure q x d Y d₀ u v r B N s') → ∀ s', ∑ s, ∑ c ∈ compChoices x d Y d₀ u v r S I
        with chainEdgeOut x d Y d₀ u v r B s c = s',
          chainMeasure q x d Y d₀ u v r B N s * ‖compCoef q A₀ x d Y d₀ u v r B N s c‖ * 1 ≤
        C' * (chainMeasure q x d Y d₀ u v r B N s' * 1) := fun C' h s' => by
    simp only [mul_one]
    exact h s'
  by_cases hI : i₀ ∈ I
  ·
    refine hfin (2 ^ K * (2 * B + 4) ^ K * Λ) (3 ^ K * (B + 4) ^ K * κ) (by positivity)
      (by positivity) ?_ (hR0 _ (by positivity) fun s =>
        sum_norm_compCoef_le_of_mem hq hq₁ hd₀ hY hU hL0 hν hνi hVp hI (by positivity)
          (hPi i₀) s) (hC0 _ hcolc)
    calc 2 ^ K * (2 * (B : ℝ) + 4) ^ K * Λ * (3 ^ K * ((B : ℝ) + 4) ^ K * κ)
        ≤ 2 ^ K * (6 * L ^ 3) ^ K * (2 ^ 17 * L ^ (3 * Am) * δ) *
            (3 ^ K * (5 * L ^ 3) ^ K * (1696 * L ^ (3 * Am))) := by
          gcongr
      _ = (180 ^ K * (2 ^ 17 * 1696)) * (L ^ 3) ^ K * (L ^ 3) ^ K * L ^ (3 * Am) *
            L ^ (3 * Am) * δ := by
          rw [show (180 : ℝ) = 2 * 6 * 3 * 5 by norm_num, mul_pow, mul_pow, mul_pow, mul_pow,
            mul_pow]
          ring
      _ ≤ c₁ * (L ^ 3) ^ K * (L ^ 3) ^ K * L ^ (3 * Am) * L ^ (3 * Am) * L ^ 3 * δ := by
          rw [hc₁]
          have h1 : (0 : ℝ) ≤ (L ^ 3) ^ K * (L ^ 3) ^ K * L ^ (3 * Am) * L ^ (3 * Am) * δ := by
            positivity
          have h2 : (180 : ℝ) ^ K * (2 ^ 17 * 1696) ≤ 180 ^ K * 2 ^ 28 :=
            mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
          calc (180 ^ K * (2 ^ 17 * 1696)) * (L ^ 3) ^ K * (L ^ 3) ^ K * L ^ (3 * Am) *
                L ^ (3 * Am) * δ
              = (180 ^ K * (2 ^ 17 * 1696)) *
                  ((L ^ 3) ^ K * (L ^ 3) ^ K * L ^ (3 * Am) * L ^ (3 * Am) * δ) := by ring
            _ ≤ (180 ^ K * 2 ^ 28) *
                  ((L ^ 3) ^ K * (L ^ 3) ^ K * L ^ (3 * Am) * L ^ (3 * Am) * δ * L ^ 3) :=
                mul_le_mul h2 (le_mul_of_one_le_right h1 hL3) h1 (by positivity)
            _ = _ := by ring
  ·
    have hS : i₀ ∈ S := hi₀.resolve_right hI
    refine hfin (2 ^ K * (2 * B + 4) ^ K * κ) (3 ^ K * (B + 4) ^ K * (B * Λ)) (by positivity)
      (by positivity) ?_ (hR0 _ (by positivity) hrowc) (hC0 _ fun s' =>
        sum_col_compCoef_le_of_mem hq hq₁ hd₀ hY hU hL0 hdisj' hVp hν hνpos hνi hS
          (by positivity) (hPi i₀) s')
    have hBL : (B : ℝ) ≤ L ^ 3 := hB
    calc 2 ^ K * (2 * (B : ℝ) + 4) ^ K * κ * (3 ^ K * ((B : ℝ) + 4) ^ K * (B * Λ))
        ≤ 2 ^ K * (6 * L ^ 3) ^ K * (1696 * L ^ (3 * Am)) *
            (3 ^ K * (5 * L ^ 3) ^ K * (L ^ 3 * (2 ^ 17 * L ^ (3 * Am) * δ))) := by
          gcongr
      _ = (180 ^ K * (2 ^ 17 * 1696)) * (L ^ 3) ^ K * (L ^ 3) ^ K * L ^ (3 * Am) *
            L ^ (3 * Am) * L ^ 3 * δ := by
          rw [show (180 : ℝ) = 2 * 6 * 3 * 5 by norm_num, mul_pow, mul_pow, mul_pow, mul_pow,
            mul_pow]
          ring
      _ ≤ c₁ * (L ^ 3) ^ K * (L ^ 3) ^ K * L ^ (3 * Am) * L ^ (3 * Am) * L ^ 3 * δ := by
          rw [hc₁]
          gcongr
          norm_num
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
section Parts
variable (q A₀ x: ℝ) (d: Data K) (Y d₀ u v r: ℝ) (B: ℕ)
variable {x d Y d₀ u v r B} in
def edgeShift (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r): ℤ :=
  edgeDet s c / edgePad s c - (∏ i, edgeSrc s c i (Fin.last _) : ℕ) + (∏ i, (c.2.2.2.1 i).1 : ℕ)
open scoped Classical in
def edgeAmp (N: ℕ) (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r): ℝ :=
  if EdgeValid x d Y d₀ u v r B s c then
    ((((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 *
      pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 *
      pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) *
      (∏ i, if (c.2.2.2.1 i).2 then
        (∑ xp : Particle x d, if xp.1 = edgePromoted c i then (s.2.2.1 xp : ℝ) else 0) /
          primeMass x d (c.2.2.2.1 i).1
      else primeWeight q x d N (c.2.2.2.1 i).1) *
      (d₀ / edgePad s c) * dyadicBump ((∏ i, edgeSrc s c i (Fin.last _) : ℕ) / Y) *
      dyadicBump ((∏ i, (c.2.2.2.1 i).1 : ℕ) / Y) * plateau ((edgeDet s c / edgePad s c : ℤ) / Y))
  else 0
theorem chainEdgeCoef_eq (N: ℕ) (s: ChainState x d Y d₀ u v r B)
    (c : EdgeChoice x d Y d₀ u v r) :
    chainEdgeCoef q A₀ x d Y d₀ u v r B N s c =
      (edgeAmp q x d Y d₀ u v r B N s c : ℂ) *
        ((if edgeShift s c = 0 then 1 else 0) - arcIntegral A₀ x Y (edgeShift s c)) := by
  unfold chainEdgeCoef edgeAmp edgeShift
  by_cases hv : EdgeValid x d Y d₀ u v r B s c
  ·
    have hk : ∀ t b a : ℤ, (t = b - a) = (t - b + a = 0) := fun t b a => propext (by omega)
    simp only [hv, ↓reduceIte, hk]
  · simp [hv]
def edgePartChoices (S I: Finset (Fin K)): Finset (EdgeChoice x d Y d₀ u v r) :=
  (edgeChoices x d Y d₀ u v r).filter fun c =>
    c.2.1 = S ∧ univ.filter (fun i => (c.2.2.2.1 i).2 = true) = I
def edgeClean (N: ℕ) :
    (ChainState x d Y d₀ u v r B → ℂ) → ChainState x d Y d₀ u v r B → ℂ :=
  choiceOp (edgePartChoices x d Y d₀ u v r ∅ ∅) (chainEdgeCoef q A₀ x d Y d₀ u v r B N)
    (chainEdgeOut x d Y d₀ u v r B)
def edgeRaw (N: ℕ) (S I: Finset (Fin K)) :
    (ChainState x d Y d₀ u v r B → ℂ) → ChainState x d Y d₀ u v r B → ℂ :=
  choiceOp (edgePartChoices x d Y d₀ u v r S I)
    (fun s c => (edgeAmp q x d Y d₀ u v r B N s c : ℂ) * if edgeShift s c = 0 then 1 else 0)
    (chainEdgeOut x d Y d₀ u v r B)
def edgeComp (N: ℕ) (S I: Finset (Fin K)) :
    (ChainState x d Y d₀ u v r B → ℂ) → ChainState x d Y d₀ u v r B → ℂ :=
  choiceOp (edgePartChoices x d Y d₀ u v r S I)
    (fun s c => -((edgeAmp q x d Y d₀ u v r B N s c : ℂ) * arcIntegral A₀ x Y (edgeShift s c)))
    (chainEdgeOut x d Y d₀ u v r B)
theorem chainEdge_eq_parts (N: ℕ) (f: ChainState x d Y d₀ u v r B → ℂ) :
    chainEdge q A₀ x d Y d₀ u v r B N f =
      edgeClean q A₀ x d Y d₀ u v r B N f +
        ∑ SI ∈ (univ : Finset (Finset (Fin K) × Finset (Fin K))).erase (∅, ∅),
          (edgeRaw q x d Y d₀ u v r B N SI.1 SI.2 f +
            edgeComp q A₀ x d Y d₀ u v r B N SI.1 SI.2 f) := by
  classical
  funext s
  have hfib : chainEdge q A₀ x d Y d₀ u v r B N f s =
      ∑ SI : Finset (Fin K) × Finset (Fin K), ∑ c ∈ edgePartChoices x d Y d₀ u v r SI.1 SI.2,
        chainEdgeCoef q A₀ x d Y d₀ u v r B N s c * f (chainEdgeOut x d Y d₀ u v r B s c) := by
    rw [chainEdge, choiceOp, ← sum_fiberwise (edgeChoices x d Y d₀ u v r)
      (fun c => (c.2.1, univ.filter fun i => (c.2.2.2.1 i).2 = true))]
    refine sum_congr rfl fun SI _ => ?_
    rw [edgePartChoices, filter_congr fun c _ => Prod.ext_iff]
  rw [hfib, ← add_sum_erase _ _ (mem_univ (∅, ∅))]
  simp only [Pi.add_apply, Finset.sum_apply]
  congr 1
  refine sum_congr rfl fun SI _ => ?_
  simp only [edgeRaw, edgeComp, choiceOp, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [chainEdgeCoef_eq]
  ring
end Parts
theorem wnormSq_eq_norm_sq {ι: Type*} [Fintype ι] {μ: ι → ℝ} (hμ: ∀ i, 0 ≤ μ i)
    (g : ι → ℂ) :
    wnormSq μ g =
      ‖(WithLp.toLp 2 fun i => (Real.sqrt (μ i) : ℂ) * g i : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, wnormSq]
  refine sum_congr rfl fun i _ => ?_
  rw [PiLp.toLp_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hμ i)]
theorem NormLe.sum {ι κ γ: Type*} [Fintype ι] [Fintype κ] {μ: ι → ℝ} {ν: κ → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (s : Finset γ) {T : γ → (κ → ℂ) → ι → ℂ} {c : γ → ℝ}
    (hc : ∀ k ∈ s, 0 ≤ c k) (hT : ∀ k ∈ s, NormLe μ ν (T k) (c k)) :
    NormLe μ ν (fun f => ∑ k ∈ s, T k f) (∑ k ∈ s, c k) := by
  intro f
  set φ : (ι → ℂ) → EuclideanSpace ℂ ι :=
    fun g => WithLp.toLp 2 fun i => (Real.sqrt (μ i) : ℂ) * g i with hφ
  have hk : ∀ k ∈ s, ‖φ (T k f)‖ ≤ c k * Real.sqrt (wnormSq ν f) := by
    intro k hk
    rw [← Real.sqrt_sq (norm_nonneg _), hφ, ← wnormSq_eq_norm_sq hμ, ← Real.sqrt_sq (hc k hk),
      ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hT k hk f)
  have hsum : ‖φ (∑ k ∈ s, T k f)‖ ≤ (∑ k ∈ s, c k) * Real.sqrt (wnormSq ν f) := by
    have : φ (∑ k ∈ s, T k f) = ∑ k ∈ s, φ (T k f) := by
      rw [hφ, ← WithLp.toLp_sum]
      refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
      simp [Finset.sum_apply, Finset.mul_sum]
    rw [this, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum hk)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hsum 2
  rw [hφ, ← wnormSq_eq_norm_sq hμ, mul_pow] at hsq
  by_cases hW : 0 ≤ wnormSq ν f
  · rwa [Real.sq_sqrt hW] at hsq
  ·
    push Not at hW
    have hc0 : ∀ k ∈ s, c k = 0 := by
      intro k hk
      have h0 : 0 ≤ c k ^ 2 * wnormSq ν f :=
        (sum_nonneg fun i _ => mul_nonneg (hμ i) (sq_nonneg _)).trans (hT k hk f)
      have : c k ^ 2 ≤ 0 := nonpos_of_mul_nonneg_left h0 hW
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _))
    rw [sum_eq_zero hc0] at hsq ⊢
    simpa using hsq
theorem NormLe.add {ι κ: Type*} [Fintype ι] [Fintype κ] {μ: ι → ℝ} {ν: κ → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {S T : (κ → ℂ) → ι → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : NormLe μ ν S a) (hT : NormLe μ ν T b) :
    NormLe μ ν (fun f => S f + T f) (a + b) := by
  have h := NormLe.sum hμ (univ : Finset Bool) (T := fun k => bif k then S else T)
    (c := fun k => bif k then a else b) (fun k _ => by cases k <;> assumption)
    (fun k _ => by cases k <;> assumption)
  simpa [Fintype.sum_bool] using h
theorem NormLe.mono {ι κ: Type*} [Fintype ι] [Fintype κ] {μ: ι → ℝ} {ν: κ → ℝ}
    (hν : ∀ j, 0 ≤ ν j) {T : (κ → ℂ) → ι → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hT : NormLe μ ν T a) : NormLe μ ν T b := fun f =>
  (hT f).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2)
    (sum_nonneg fun j _ => mul_nonneg (hν j) (sq_nonneg _)))
theorem eventually_edgeClean_normLe {q C CX alo ahi Dstar g: ℝ} (hq: 0 < q) (hq₁: q < 1)
    (hC : 0 < C) (hD : 0 < Dstar) (hCX : 1 ≤ CX) (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5)
    (hg : 0 < g) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ∀ u v r : ℝ, (2 : ℝ) ^ k * 2 ^ j * d.Hm ≤ u → u ≤ 16 * ((2 : ℝ) ^ k * 2 ^ j * d.Hm) →
        d.Hn ≤ v → v ≤ 2 * d.Hn → 0 ≤ r → r ≤ 1 →
      ∀ B N : ℕ, (B : ℝ) ≤ Real.log x ^ 3 → N = 2 * momentPower x →
        NormLe (fun s => chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s)
          (fun s => chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s)
          (edgeClean q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r B N)
          (Real.log x ^ (-(edgePrec Dstar C + 1 / 2))) :=
  eventually_cleanOp_normLe hq hq₁ hC hD hCX halo hahi hg
theorem eventually_edgeRaw_normLe {q C CX alo ahi Dstar g: ℝ} (hq: 0 < q) (hq₁: q < 1)
    (hC : 0 < C) (hD : 0 < Dstar) (halo : 1 / 10 < alo) (hK : bandThreshold Dstar C ≤ K)
    (hg : 0 < g) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ∀ u v r : ℝ, (2 : ℝ) ^ k * 2 ^ j * d.Hm ≤ u → u ≤ 16 * ((2 : ℝ) ^ k * 2 ^ j * d.Hm) →
        d.Hn ≤ v → v ≤ 2 * d.Hn → 0 ≤ r → r ≤ 1 →
      ∀ B N : ℕ, (B : ℝ) ≤ Real.log x ^ 3 → N = 2 * momentPower x →
      ∀ S I : Finset (Fin K), (S, I) ≠ (∅, ∅) →
        NormLe (fun s => chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s)
          (fun s => chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s)
          (edgeRaw q x d (2 ^ j) (2 ^ k) u v r B N S I)
          (Real.log x ^ (-(edgePrec Dstar C + 1))) := by
  filter_upwards [eventually_rawChoiceOp_normLe (CX := CX) (ahi := ahi) hq hq₁ hC hD halo hK hg]
    with x hx d hd j k u v r hu _ _ _ _ _ B N hB hN S I hSI
  exact hx d hd j k u v r hu B N hB hN S I hSI
theorem eventually_edgeComp_normLe {q C CX alo ahi Dstar g: ℝ} (hq: 0 < q) (hq₁: q < 1)
    (halo : 1 / 10 < alo) (hg : 0 < g) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ∀ u v r : ℝ, (2 : ℝ) ^ k * 2 ^ j * d.Hm ≤ u → u ≤ 16 * ((2 : ℝ) ^ k * 2 ^ j * d.Hm) →
        d.Hn ≤ v → v ≤ 2 * d.Hn → 0 ≤ r → r ≤ 1 →
      ∀ B N : ℕ, (B : ℝ) ≤ Real.log x ^ 3 → N = 2 * momentPower x →
      ∀ S I : Finset (Fin K), (S, I) ≠ (∅, ∅) →
        NormLe (fun s => chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s)
          (fun s => chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s)
          (edgeComp q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r B N S I)
          (Real.log x ^ (-(edgePrec Dstar C + 1))) := by
  filter_upwards [eventually_compOp_normLe (K := K) (C := C) (CX := CX) (ahi := ahi)
    (A₀ := arcExp Dstar C) (G := edgePrec Dstar C) hq hq₁ halo hg]
    with x hx d hd j k u v r _ _ _ _ _ _ B N hB hN S I hSI
  subst hN
  exact hx d hd (2 ^ j) (2 ^ k) u v r B (one_le_pow₀ (by norm_num)) (by positivity) hB S I hSI
private theorem eventually_edgeParts_le (G M: ℝ) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ (-(G + 1 / 2)) + M * (2 * Real.log x ^ (-(G + 1))) ≤
      Real.log x ^ (-G) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 4 (4 * M))] with x hL
  set L := Real.log x with hLdef
  have hL4 : 4 ≤ L := le_of_max_le_left hL
  have hLM : 4 * M ≤ L := le_of_max_le_right hL
  have hL0 : 0 < L := by linarith
  have hhalf : L ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
    have h2 : 2 ≤ L ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by linarith)
    rw [Real.rpow_neg hL0.le]
    calc (L ^ (1 / 2 : ℝ))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
      _ = 1 / 2 := by norm_num
  have hone : M * L ^ (-1 : ℝ) ≤ 1 / 4 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hL0]
    linarith
  rw [neg_add, Real.rpow_add hL0, neg_add, Real.rpow_add hL0]
  calc L ^ (-G) * L ^ (-(1 / 2 : ℝ)) + M * (2 * (L ^ (-G) * L ^ (-1 : ℝ)))
      = L ^ (-G) * (L ^ (-(1 / 2 : ℝ)) + 2 * (M * L ^ (-1 : ℝ))) := by ring
    _ ≤ L ^ (-G) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hL0.le _)
    _ = L ^ (-G) := mul_one _
theorem eventually_chainEdge_normLe_of_parts {q C CX alo ahi Dstar g: ℝ} (hq: 0 < q)
    (hq₁ : q < 1) (hC : 0 < C) (hD : 0 < Dstar) (hCX : 1 ≤ CX) (halo : 1 / 10 < alo)
    (hahi : ahi < 1 / 5) (hK : bandThreshold Dstar C ≤ K) (hg : 0 < g) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ∀ u v r : ℝ, (2 : ℝ) ^ k * 2 ^ j * d.Hm ≤ u → u ≤ 16 * ((2 : ℝ) ^ k * 2 ^ j * d.Hm) →
        d.Hn ≤ v → v ≤ 2 * d.Hn → 0 ≤ r → r ≤ 1 →
      ∀ B N : ℕ, (B : ℝ) ≤ Real.log x ^ 3 → N = 2 * momentPower x →
        NormLe (fun s => chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s)
          (fun s => chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s)
          (chainEdge q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r B N)
          (Real.log x ^ (-edgePrec Dstar C)) := by
  set G := edgePrec Dstar C
  set dirty := (univ : Finset (Finset (Fin K) × Finset (Fin K))).erase (∅, ∅)
  filter_upwards [eventually_edgeClean_normLe hq hq₁ hC hD hCX halo hahi hg,
    eventually_edgeRaw_normLe (CX := CX) (ahi := ahi) hq hq₁ hC hD halo hK hg,
    eventually_edgeComp_normLe (C := C) (CX := CX) (ahi := ahi) (Dstar := Dstar) hq hq₁ halo hg,
    eventually_chainMeasure_nonneg (C := C) (CX := CX) (ahi := ahi) (g := g) hq halo,
    eventually_edgeParts_le G dirty.card,
    Real.tendsto_log_atTop.eventually_ge_atTop 0]
    with x hclean hraw hcomp hμ hfin hL d hd j k u v r hu₁ hu₂ hv₁ hv₂ hr₀ hr₁ B N hB hN
  have hμ' := hμ d hd (2 ^ j) (2 ^ k) u v r B
  subst hN
  have hc₁ : 0 ≤ Real.log x ^ (-(G + 1)) := Real.rpow_nonneg hL _
  have hdirty : ∀ SI ∈ dirty, NormLe (fun s => chainMeasure q x d (2 ^ j) (2 ^ k) u v r B _ s)
      (fun s => chainMeasure q x d (2 ^ j) (2 ^ k) u v r B _ s)
      (fun f => edgeRaw q x d (2 ^ j) (2 ^ k) u v r B _ SI.1 SI.2 f +
        edgeComp q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r B _ SI.1 SI.2 f)
      (Real.log x ^ (-(G + 1)) + Real.log x ^ (-(G + 1))) := fun SI hSI =>
    NormLe.add hμ' hc₁ hc₁
      (hraw d hd j k u v r hu₁ hu₂ hv₁ hv₂ hr₀ hr₁ B _ hB rfl SI.1 SI.2 (ne_of_mem_erase hSI))
      (hcomp d hd j k u v r hu₁ hu₂ hv₁ hv₂ hr₀ hr₁ B _ hB rfl SI.1 SI.2 (ne_of_mem_erase hSI))
  have hsum := NormLe.add hμ' (Real.rpow_nonneg hL _)
    (sum_nonneg fun SI _ => add_nonneg hc₁ hc₁)
    (hclean d hd j k u v r hu₁ hu₂ hv₁ hv₂ hr₀ hr₁ B _ hB rfl)
    (NormLe.sum hμ' dirty (fun SI _ => add_nonneg hc₁ hc₁) hdirty)
  rw [sum_const, nsmul_eq_mul, ← two_mul] at hsum
  rw [show chainEdge q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r B (2 * momentPower x) =
      fun f => _ from funext (chainEdge_eq_parts q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r B _)]
  exact NormLe.mono hμ' (add_nonneg (Real.rpow_nonneg hL _)
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two hc₁))) hfin hsum
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ}
theorem abs_tau_sub_le_of_mem_cell {n i: ℕ} {s t: ℝ} (hs: (i: ℝ) / n ≤ s)
    (hs' : s < ((i : ℝ) + 1) / n) (ht : (i : ℝ) / n ≤ t) (ht' : t < ((i : ℝ) + 1) / n)
    (z : ℤ × ℤ) : |tau s z - tau t z| ≤ |(z.2 : ℝ)| / n := by
  rw [tau_sub_tau, abs_mul, div_eq_mul_one_div, mul_comm (|(z.2 : ℝ)|)]
  exact mul_le_mul_of_nonneg_right (abs_sub_le_of_mem_cell hs hs' ht ht') (abs_nonneg _)
open scoped Classical in
theorem card_uFace_fiber_le {U: ℝ} (hU: 0 < U) {n: ℕ} (hn: 1 ≤ n) (z: ℤ × ℤ) {c: ℝ}
    (hc : 1 ≤ c) (i₃ : ℕ) :
    (((range (15 * n)).filter fun i₁ : ℕ => ∃ u r : ℝ, (1 + i₁ / n) * U ≤ u ∧
        u < (1 + (i₁ + 1) / n) * U ∧ i₃ / n ≤ r ∧ r < (i₃ + 1) / n ∧
        u * tau r z = c * U).card : ℝ) ≤ 256 * |(z.2 : ℝ)| + 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcU : 0 < c * U := by positivity
  set S : Set ℝ := {u | ∃ r : ℝ, (i₃ : ℝ) / n ≤ r ∧ r < ((i₃ : ℝ) + 1) / n ∧ 0 ≤ u ∧
    u ≤ 16 * U ∧ u * tau r z = c * U}
  refine le_trans (card_cells_le (S := S) (α := U) (lam := U / n)
    (δ := 256 * U * |(z.2 : ℝ)| / n) (div_pos hU hn') (by positivity) ?_ ?_) (le_of_eq ?_)
  rotate_left 2
  · field_simp
  ·
    rintro s ⟨r, hr₁, hr₂, hs₀, hs₁, hs⟩ t ⟨r', hr₁', hr₂', ht₀, ht₁, ht⟩
    have key : s - t = s * t * (tau r' z - tau r z) / (c * U) := by
      rw [eq_div_iff hcU.ne']
      linear_combination (-s) * ht + t * hs
    have hτ := abs_tau_sub_le_of_mem_cell hr₁' hr₂' hr₁ hr₂ z
    calc s - t ≤ |s - t| := le_abs_self _
      _ = s * t * |tau r' z - tau r z| / (c * U) := by
          rw [key, abs_div, abs_mul, abs_mul, abs_of_nonneg hs₀, abs_of_nonneg ht₀,
            abs_of_pos hcU]
      _ ≤ (16 * U) * (16 * U) * (|(z.2 : ℝ)| / n) / (1 * U) := by
          gcongr
      _ = 256 * U * |(z.2 : ℝ)| / n := by field_simp; ring
  ·
    intro i₁ hi₁
    obtain ⟨hi₁, u, r, h₁, h₂, h₃, h₄, h₅⟩ := mem_filter.1 hi₁
    have e₁ := add_one_div_le hn (mem_range.1 hi₁)
    push_cast at e₁
    have f₁ : (0 : ℝ) ≤ i₁ / n := by positivity
    refine ⟨u, ⟨r, h₃, h₄, by nlinarith, by nlinarith, h₅⟩, ?_, ?_⟩
    · calc U + i₁ * (U / n) = (1 + i₁ / n) * U := by ring
        _ ≤ u := h₁
    · calc u < (1 + (i₁ + 1) / n) * U := h₂
        _ = U + (i₁ + 1) * (U / n) := by ring
open scoped Classical in
theorem card_vFace_fiber_le {U V: ℝ} (hU: 0 < U) (hV: 0 < V) (hUV: 1 ≤ U * V) {n: ℕ}
    (hn : 1 ≤ n) (z : ℤ × ℤ) (c : ℝ) (i₁ i₃ : ℕ) :
    (((range n).filter fun i₂ : ℕ => ∃ u v r : ℝ, InCube U V n (i₁, i₂, i₃) u v r ∧
        1 / 16 ≤ tau r z ∧ v * tau r z + z.2 / u = c * V).card : ℝ) ≤
      48 * |(z.2 : ℝ)| + 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have f₁ : (0 : ℝ) ≤ i₁ / n := by positivity
  set S : Set ℝ := {v | ∃ u r : ℝ, (1 + (i₁ : ℝ) / n) * U ≤ u ∧
    u < (1 + ((i₁ : ℝ) + 1) / n) * U ∧ (i₃ : ℝ) / n ≤ r ∧ r < ((i₃ : ℝ) + 1) / n ∧
    1 / 16 ≤ tau r z ∧ 0 ≤ v ∧ v ≤ 2 * V ∧ v * tau r z + z.2 / u = c * V}
  refine le_trans (card_cells_le (S := S) (α := V) (lam := V / n)
    (δ := 48 * V * |(z.2 : ℝ)| / n) (div_pos hV hn') (by positivity) ?_ ?_) (le_of_eq ?_)
  rotate_left 2
  · field_simp
  ·
    rintro s ⟨u, r, hu₁, hu₂, hr₁, hr₂, hτ, hs₀, hs₁, hs⟩
      t ⟨u', r', hu₁', hu₂', hr₁', hr₂', hτ', ht₀, ht₁, ht⟩
    have hu : U ≤ u := by nlinarith
    have hu' : U ≤ u' := by nlinarith
    have hu0 : 0 < u := by linarith
    have hu0' : 0 < u' := by linarith
    have key : (s - t) * tau r z = z.2 / u' - z.2 / u + t * (tau r' z - tau r z) := by
      linear_combination hs - ht
    have h₁ : |(z.2 : ℝ) / u' - z.2 / u| ≤ |(z.2 : ℝ)| / n * V := by
      have e : (z.2 : ℝ) / u' - z.2 / u = z.2 * (u - u') / (u * u') := by
        field_simp
      rw [e, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < u * u')]
      calc |(z.2 : ℝ)| * |u - u'| / (u * u') ≤ |(z.2 : ℝ)| * (U / n) / (U * U) := by
            gcongr
            exact abs_sub_le_of_mem_cell' hu₁ hu₂ hu₁' hu₂'
        _ = |(z.2 : ℝ)| / n * (1 / U) := by field_simp
        _ ≤ |(z.2 : ℝ)| / n * V := by
            gcongr
            rw [div_le_iff₀ hU]
            linarith
    have h₂ : |t * (tau r' z - tau r z)| ≤ 2 * V * (|(z.2 : ℝ)| / n) := by
      rw [abs_mul, abs_of_nonneg ht₀]
      exact mul_le_mul ht₁ (abs_tau_sub_le_of_mem_cell hr₁' hr₂' hr₁ hr₂ z) (abs_nonneg _)
        (by positivity)
    have h₃ : |s - t| ≤ 16 * |(s - t) * tau r z| := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < tau r z)]
      nlinarith [abs_nonneg (s - t)]
    calc s - t ≤ |s - t| := le_abs_self _
      _ ≤ 16 * |(s - t) * tau r z| := h₃
      _ ≤ 16 * (|(z.2 : ℝ)| / n * V + 2 * V * (|(z.2 : ℝ)| / n)) := by
          rw [key]
          gcongr
          exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
      _ = 48 * V * |(z.2 : ℝ)| / n := by ring
  ·
    intro i₂ hi₂
    obtain ⟨hi₂, u, v, r, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hτ, hv⟩ := mem_filter.1 hi₂
    have e₂ := add_one_div_le hn (show i₂ < 1 * n by have := mem_range.1 hi₂; omega)
    push_cast at e₂
    have f₂ : (0 : ℝ) ≤ i₂ / n := by positivity
    refine ⟨v, ⟨u, r, h₁, h₂, h₅, h₆, hτ, by nlinarith, by nlinarith, hv⟩, ?_, ?_⟩
    · calc V + i₂ * (V / n) = (1 + i₂ / n) * V := by ring
        _ ≤ v := h₃
    · calc v < (1 + (i₂ + 1) / n) * V := h₄
        _ = V + (i₂ + 1) * (V / n) := by ring
open scoped Classical in
theorem card_breakpoint_fiber_offset_le {z: ℤ × ℤ} (hz: Int.gcd z.1 z.2 = 1) {n: ℕ}
    (hn : 1 ≤ n) (m : ℤ) {e : ℝ} (he : e ≠ 0) :
    (((range n).filter fun i₃ : ℕ => ∃ s : ℝ, (i₃ : ℝ) / n ≤ s ∧ s < ((i₃ : ℝ) + 1) / n ∧
        1 / 16 ≤ tau s z ∧ m * (tau s (complement z) / tau s z) -
          round (m * (tau s (complement z) / tau s z)) = e).card : ℝ) ≤
      256 * |(m : ℝ)| + 1 := by
  generalize hF : ((range n).filter fun i₃ : ℕ => ∃ s : ℝ, (i₃ : ℝ) / n ≤ s ∧
    s < ((i₃ : ℝ) + 1) / n ∧ 1 / 16 ≤ tau s z ∧ m * (tau s (complement z) / tau s z) -
      round (m * (tau s (complement z) / tau s z)) = e) = F
  have hF' : ∀ i : ℕ, ∃ s : ℝ, i ∈ F → (i < n ∧ (i : ℝ) / n ≤ s ∧ s < ((i : ℝ) + 1) / n ∧
      1 / 16 ≤ tau s z ∧ m * (tau s (complement z) / tau s z) -
        round (m * (tau s (complement z) / tau s z)) = e) := fun i => by
    by_cases hi : i ∈ F
    · rw [← hF, mem_filter, mem_range] at hi
      obtain ⟨hin, s, hs⟩ := hi
      exact ⟨s, fun _ => ⟨hin, hs⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose s hs using hF'
  rcases F.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp only [card_empty, Nat.cast_zero]
    positivity
  have hm : (m : ℝ) ≠ 0 := by
    rintro hm
    have h := (hs i₀ hi₀).2.2.2.2
    rw [hm, zero_mul, round_zero, Int.cast_zero, sub_zero] at h
    exact he h.symm
  have hinj : Set.InjOn (fun i => round (m * (tau (s i) (complement z) / tau (s i) z)))
      (F : Set ℕ) := by
    intro i hi i' hi' hii'
    obtain ⟨-, h₁, h₂, h₃, h₄⟩ := hs i hi
    obtain ⟨-, h₁', h₂', h₃', h₄'⟩ := hs i' hi'
    have hcast : ((round (m * (tau (s i) (complement z) / tau (s i) z)) : ℤ) : ℝ) =
        ((round (m * (tau (s i') (complement z) / tau (s i') z)) : ℤ) : ℝ) := by
      exact_mod_cast hii'
    have hρ : (m : ℝ) * (tau (s i) (complement z) / tau (s i) z) =
        m * (tau (s i') (complement z) / tau (s i') z) := by linarith
    have hss := eq_of_tauRatio_eq hz (by linarith) (by linarith) (mul_left_cancel₀ hm hρ)
    rw [hss] at h₁ h₂
    exact eq_of_mem_cell hn h₁ h₂ h₁' h₂'
  rw [← card_image_of_injOn hinj]
  refine card_le_of_sub_le (by positivity) ?_
  simp only [mem_image]
  rintro _ ⟨i, hi, rfl⟩ _ ⟨i', hi', rfl⟩
  obtain ⟨hin, h₁, h₂, h₃, h₄⟩ := hs i hi
  obtain ⟨hin', h₁', h₂', h₃', h₄'⟩ := hs i' hi'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e₁ := add_one_div_le hn (show i < 1 * n by omega)
  have e₁' := add_one_div_le hn (show i' < 1 * n by omega)
  push_cast at e₁ e₁'
  have f₁ : (0 : ℝ) ≤ i / n := by positivity
  have f₁' : (0 : ℝ) ≤ i' / n := by positivity
  have hss : |s i - s i'| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hρ := abs_tauRatio_sub_le hz h₃ h₃'
  have hdiff : ((round (m * (tau (s i) (complement z) / tau (s i) z)) -
      round (m * (tau (s i') (complement z) / tau (s i') z)) : ℤ) : ℝ) =
      m * (tau (s i) (complement z) / tau (s i) z - tau (s i') (complement z) / tau (s i') z) := by
    push_cast
    linarith
  rw [hdiff]
  calc (m : ℝ) * (tau (s i) (complement z) / tau (s i) z -
        tau (s i') (complement z) / tau (s i') z)
      ≤ |(m : ℝ)| * |tau (s i) (complement z) / tau (s i) z -
          tau (s i') (complement z) / tau (s i') z| := by
        rw [← abs_mul]
        exact le_abs_self _
    _ ≤ |(m : ℝ)| * (256 * 1) := by
        gcongr
        exact hρ.trans (by linarith)
    _ = 256 * |(m : ℝ)| := by ring
open scoped Classical in
theorem card_breakpoint_fiber_le {z: ℤ × ℤ} (hz: Int.gcd z.1 z.2 = 1) {n: ℕ}
    (hn : 1 ≤ n) (m : ℤ) {θ : ℝ} (hθ : 0 < θ) :
    (((range n).filter fun i₃ : ℕ => ∃ s : ℝ, (i₃ : ℝ) / n ≤ s ∧ s < ((i₃ : ℝ) + 1) / n ∧
        1 / 16 ≤ tau s z ∧ circleDist (m * (tau s (complement z) / tau s z)) = θ).card : ℝ) ≤
      2 * (256 * |(m : ℝ)| + 1) := by
  have hsub : ((range n).filter fun i₃ : ℕ => ∃ s : ℝ, (i₃ : ℝ) / n ≤ s ∧
      s < ((i₃ : ℝ) + 1) / n ∧ 1 / 16 ≤ tau s z ∧
        circleDist (m * (tau s (complement z) / tau s z)) = θ) ⊆
      ((range n).filter fun i₃ : ℕ => ∃ s : ℝ, (i₃ : ℝ) / n ≤ s ∧ s < ((i₃ : ℝ) + 1) / n ∧
        1 / 16 ≤ tau s z ∧ m * (tau s (complement z) / tau s z) -
          round (m * (tau s (complement z) / tau s z)) = θ) ∪
      ((range n).filter fun i₃ : ℕ => ∃ s : ℝ, (i₃ : ℝ) / n ≤ s ∧ s < ((i₃ : ℝ) + 1) / n ∧
        1 / 16 ≤ tau s z ∧ m * (tau s (complement z) / tau s z) -
          round (m * (tau s (complement z) / tau s z)) = -θ) := by
    intro i hi
    obtain ⟨hi, s, h₁, h₂, h₃, h₄⟩ := mem_filter.1 hi
    unfold circleDist at h₄
    rcases (abs_eq hθ.le).1 h₄ with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨hi, s, h₁, h₂, h₃, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hi, s, h₁, h₂, h₃, h⟩)
  have h₁ := card_breakpoint_fiber_offset_le hz hn m hθ.ne'
  have h₂ := card_breakpoint_fiber_offset_le hz hn m (neg_ne_zero.2 hθ.ne')
  have hcast := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at hcast
  linarith
theorem pos_of_mem_goodAtoms {x: ℝ} {d: Data K} {Y: ℝ} (hY: 0 < Y) {J: ℕ}
    {p : Lists K J} {a : ℤ × ℝ} (ha : a ∈ goodAtoms x d Y p) : 0 < a.2 := by
  unfold goodAtoms at ha
  rcases mem_union.1 ha with ha | ha
  · obtain ⟨b, -, rfl⟩ := mem_image.1 ha
    exact Real.rpow_pos_of_pos hY _
  · obtain ⟨Ii, -, ha⟩ := mem_biUnion.1 ha
    obtain ⟨T, -, ha⟩ := mem_biUnion.1 ha
    obtain ⟨b, -, rfl⟩ := mem_image.1 ha
    positivity
open scoped Classical in
theorem card_filter_visitBad_le {x: ℝ} {d: Data K} {Y U V: ℝ} (hY: 0 < Y) (hU: 0 < U)
    (hV : 0 < V) (hUV : 1 ≤ U * V) {J : ℕ} (p : Lists K J) {n : ℕ} (hn : 1 ≤ n)
    (z : ℤ × ℤ) :
    (((range (15 * n) ×ˢ range n ×ˢ range n).filter (VisitBad x d Y U V p n z)).card : ℝ) ≤
      (n : ℝ) ^ 2 * (2 * (256 * |(z.2 : ℝ)| + 2) + 30 * (48 * |(z.2 : ℝ)| + 2) +
        15 * ∑ a ∈ goodAtoms x d Y p, 2 * (256 * |(a.1 : ℝ)| + 1)) := by
  set A := range (15 * n) ×ˢ range n ×ˢ range n
  have hsum : 0 ≤ ∑ a ∈ goodAtoms x d Y p, 2 * (256 * |(a.1 : ℝ)| + 1) :=
    sum_nonneg fun a _ => by positivity
  by_cases hz : Int.gcd z.1 z.2 = 1
  swap
  · have : A.filter (VisitBad x d Y U V p n z) = ∅ :=
      filter_eq_empty_iff.2 fun i _ h => hz h.1
    rw [this, card_empty, Nat.cast_zero]
    positivity
  have hsub : A.filter (VisitBad x d Y U V p n z) ⊆ A.filter (UFace U n z) ∪
      A.filter (VFace U V n z) ∪ A.filter (Breakpoint x d Y p n z) := by
    intro i hi
    obtain ⟨hi, -, h | h | h⟩ := mem_filter.1 hi
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hi, h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hi, h⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨hi, h⟩)
  have hcard := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans
    ((card_union_le _ _).trans (add_le_add (card_union_le _ _) le_rfl)))
  push_cast at hcard
  have h₁ : ((A.filter (UFace U n z)).card : ℝ) ≤ n * n * (2 * (256 * |(z.2 : ℝ)| + 2)) := by
    refine card_filter_prod_le₁ fun i₂ i₃ => ?_
    have hsub₁ : ((range (15 * n)).filter fun i₁ => UFace U n z (i₁, i₂, i₃)) ⊆
        ((range (15 * n)).filter fun i₁ : ℕ => ∃ u r : ℝ, (1 + i₁ / n) * U ≤ u ∧
          u < (1 + (i₁ + 1) / n) * U ∧ i₃ / n ≤ r ∧ r < (i₃ + 1) / n ∧
          u * tau r z = 1 * U) ∪
        ((range (15 * n)).filter fun i₁ : ℕ => ∃ u r : ℝ, (1 + i₁ / n) * U ≤ u ∧
          u < (1 + (i₁ + 1) / n) * U ∧ i₃ / n ≤ r ∧ r < (i₃ + 1) / n ∧
          u * tau r z = 16 * U) := by
      intro i₁ hi₁
      obtain ⟨hi₁, u, r, h₁, h₂, h₃, h₄, h₅ | h₅⟩ := mem_filter.1 hi₁
      · exact mem_union_left _
          (mem_filter.2 ⟨hi₁, u, r, h₁, h₂, h₃, h₄, by rw [one_mul]; exact h₅⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hi₁, u, r, h₁, h₂, h₃, h₄, h₅⟩)
    have e₁ := card_uFace_fiber_le hU hn z le_rfl i₃
    have e₂ := card_uFace_fiber_le hU hn z (by norm_num : (1 : ℝ) ≤ 16) i₃
    have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub₁).trans (card_union_le _ _))
    push_cast at hc
    linarith
  have h₂ : ((A.filter (VFace U V n z)).card : ℝ) ≤
      (15 * n : ℕ) * n * (2 * (48 * |(z.2 : ℝ)| + 2)) := by
    refine card_filter_prod_le₂ fun i₁ i₃ => ?_
    have hsub₂ : ((range n).filter fun i₂ => VFace U V n z (i₁, i₂, i₃)) ⊆
        ((range n).filter fun i₂ : ℕ => ∃ u v r : ℝ, InCube U V n (i₁, i₂, i₃) u v r ∧
          1 / 16 ≤ tau r z ∧ v * tau r z + z.2 / u = 1 * V) ∪
        ((range n).filter fun i₂ : ℕ => ∃ u v r : ℝ, InCube U V n (i₁, i₂, i₃) u v r ∧
          1 / 16 ≤ tau r z ∧ v * tau r z + z.2 / u = 2 * V) := by
      intro i₂ hi₂
      obtain ⟨hi₂, u, v, r, h₁, h₂, h₃ | h₃⟩ := mem_filter.1 hi₂
      · exact mem_union_left _
          (mem_filter.2 ⟨hi₂, u, v, r, h₁, h₂, by rw [one_mul]; exact h₃⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hi₂, u, v, r, h₁, h₂, h₃⟩)
    have e₁ := card_vFace_fiber_le hU hV hUV hn z 1 i₁ i₃
    have e₂ := card_vFace_fiber_le hU hV hUV hn z 2 i₁ i₃
    have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub₂).trans (card_union_le _ _))
    push_cast at hc
    linarith
  have h₃ : ((A.filter (Breakpoint x d Y p n z)).card : ℝ) ≤
      (15 * n : ℕ) * n * ∑ a ∈ goodAtoms x d Y p, 2 * (256 * |(a.1 : ℝ)| + 1) := by
    refine card_filter_prod_le₃ fun i₁ i₂ => ?_
    have hsub₃ : ((range n).filter fun i₃ => Breakpoint x d Y p n z (i₁, i₂, i₃)) ⊆
        (goodAtoms x d Y p).biUnion fun a => (range n).filter fun i₃ : ℕ => ∃ s : ℝ,
          (i₃ : ℝ) / n ≤ s ∧ s < ((i₃ : ℝ) + 1) / n ∧ 1 / 16 ≤ tau s z ∧
            circleDist (a.1 * (tau s (complement z) / tau s z)) = a.2 := by
      intro i₃ hi₃
      obtain ⟨hi₃, a, ha, s, hs⟩ := mem_filter.1 hi₃
      exact mem_biUnion.2 ⟨a, ha, mem_filter.2 ⟨hi₃, s, hs⟩⟩
    have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub₃).trans card_biUnion_le)
    push_cast at hc
    exact hc.trans (sum_le_sum fun a ha =>
      card_breakpoint_fiber_le hz hn a.1 (pos_of_mem_goodAtoms hY ha))
  push_cast at h₂ h₃
  calc ((A.filter (VisitBad x d Y U V p n z)).card : ℝ)
      ≤ n * n * (2 * (256 * |(z.2 : ℝ)| + 2)) + 15 * n * n * (2 * (48 * |(z.2 : ℝ)| + 2)) +
          15 * n * n * ∑ a ∈ goodAtoms x d Y p, 2 * (256 * |(a.1 : ℝ)| + 1) := by
        linarith
    _ = _ := by ring
end Erdos408.OneSided
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
