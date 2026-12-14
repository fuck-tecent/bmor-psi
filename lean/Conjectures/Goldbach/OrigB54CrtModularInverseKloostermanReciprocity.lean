import Mathlib
open Finset
namespace B54Recip

noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

lemma echar (m : ℕ) [NeZero m] (a b : ℕ) :
    e ((a : ℝ) * b / m) = ZMod.stdAddChar ((a : ZMod m) * (b : ZMod m)) := by
  have h := ZMod.stdAddChar_coe (N := m) ((a : ℤ) * b)
  push_cast at h
  rw [h, e]
  push_cast
  congr 1
  ring

lemma eneg (m : ℕ) [NeZero m] (a b : ℕ) :
    e (-((a : ℝ) * b / m)) = ZMod.stdAddChar (-((a : ZMod m) * (b : ZMod m))) := by
  have h := ZMod.stdAddChar_coe (N := m) (-((a : ℤ) * b))
  push_cast at h
  rw [h, e]
  push_cast
  congr 1
  ring

lemma orth (m : ℕ) [NeZero m] (a b : ℕ) :
    (∑ h ∈ range m, e ((h : ℝ) * a / m) * e (-((h : ℝ) * b / m))) =
      if b % m = a % m then (m : ℂ) else 0 := by
  calc
    _ = ∑ h : ZMod m, ZMod.stdAddChar (h * ((a : ZMod m) - (b : ZMod m))) := by
      apply sum_bij (fun (h : ℕ) _ => (h : ZMod m))
      · simp
      · intro x hx y hy h
        rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hx),
          Nat.mod_eq_of_lt (mem_range.mp hy)] at h
        exact h
      · exact fun x _ => ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
      · intro h _
        rw [echar, eneg, ← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg]
    _ = _ := by
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m)]
      simp only [sub_eq_zero, ZMod.natCast_eq_natCast_iff, Nat.ModEq, ZMod.card,
        apply_ite Nat.cast, Nat.cast_zero]
      split_ifs <;> grind

lemma fourier (m : ℕ) [NeZero m] (a K : ℕ) (P : ℕ → ℂ) :
    (∑ h ∈ range m, e ((h : ℝ) * a / m) *
      ∑ k ∈ range K, P k * e (-((h : ℝ) * k / m))) =
      (m : ℂ) * ∑ k ∈ range K with k % m = a % m, P k := by
  simp only [mul_sum, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp_rw [mul_left_comm _ (P k), ← mul_sum, orth]
  split <;> ring

lemma multiples (m d : ℕ) [NeZero m] [NeZero d] (a K : ℕ) (P : ℕ → ℂ) :
    (∑ h ∈ range (m*d) with d ∣ h, e ((h : ℝ) * a / ↑(m*d)) *
      ∑ k ∈ range K, P k * e (-((h : ℝ) * k / ↑(m*d)))) =
      (m : ℂ) * ∑ k ∈ range K with k % m = a % m, P k := by
  rw [← fourier]
  symm
  have hd := NeZero.pos d
  apply sum_bij (fun h _ => h * d)
  · exact fun h hh => mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_right hd).mpr
      (mem_range.mp hh)), dvd_mul_left _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hd h
  · intro b hb
    obtain ⟨h, hh⟩ := mem_filter.mp hb
    obtain ⟨i, rfl⟩ := hh
    rw [mul_comm d i] at h ⊢
    exact ⟨i, mem_range.mpr ((Nat.mul_lt_mul_right hd).mp (mem_range.mp h)), rfl⟩
  · intro h _
    have he (k : ℕ) : (↑(h*d) : ℝ) * k / ↑(m*d) = (h : ℝ) * k / m := by
      push_cast
      field_simp
    simp only [he]

end B54Recip
open B54Recip

set_option maxHeartbeats 600000 in
theorem Conjectures.Goldbach.OrigB54CrtModularInverseKloostermanReciprocity : (letI := Classical.propDecidable;
∀ (c d N q1 K : ℕ) [NeZero d] (Psi : ℕ → ℂ),
  Odd c → Odd d → 1 ≤ c → 3 ≤ d → Nat.Coprime c d → Nat.Coprime q1 d →
  let M : ℕ := 2 * c * d
  let u : ℕ := ZMod.val (((2 * c * q1 : ℕ) : ZMod d)⁻¹)
  let k0 : ℕ := (2 * c * ((N * u) % d) + c * d) % M
  let e_phase : ℝ → ℂ := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))
  let Psi_hat : ℕ → ℂ := fun h =>
    (Finset.range K).sum (fun k => Psi k * e_phase (- ((h : ℝ) * (k : ℝ) / (M : ℝ))))
  (∀ k : ℕ, (k % 2 = 1 ∧ c ∣ k ∧ (q1 * k) % d = N % d) ↔ k % M = k0) ∧
  (∀ h : ℕ, e_phase ((h : ℝ) * (k0 : ℝ) / (M : ℝ)) =
    ((-1 : ℂ) ^ h) * e_phase ((h : ℝ) * (N : ℝ) * (u : ℝ) / (d : ℝ))) ∧
  (((Finset.range K).filter (fun k => k % 2 = 1 ∧ c ∣ k ∧ (q1 * k) % d = N % d)).sum Psi =
    (1 / (d : ℂ)) * ((Finset.range K).filter (fun k => k % 2 = 1 ∧ c ∣ k)).sum Psi +
    (1 / (M : ℂ)) * ((Finset.range M).filter (fun h => ¬ (d ∣ h))).sum
      (fun h => ((-1 : ℂ) ^ h) * e_phase ((h : ℝ) * (N : ℝ) * (u : ℝ) / (d : ℝ)) * Psi_hat h))) := by
  classical
  intro c d N q K _ P oc od hc hd cd qd M u k0 ep ph
  have : NeZero (2*c) := ⟨by positivity⟩
  have : NeZero M := ⟨by unfold M; positivity⟩
  let a := 2*c*(N*u) + c*d
  have hk : k0 = a % M :=
    ((Nat.mod_modEq (N*u) d).mul_left' (2*c)).add_right (c*d)
  have pa : a % 2 = 1 := by
    unfold a
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (show 2 ∣ 2*c*(N*u) from dvd_mul_of_dvd_left (dvd_mul_right 2 c) _),
      Nat.odd_iff.mp (oc.mul od)]
    <;> decide
  have ca : a % c = 0 := Nat.mod_eq_zero_of_dvd (dvd_add
    (dvd_mul_of_dvd_left (dvd_mul_left c 2) _) (dvd_mul_right c d))
  have cp := (Nat.coprime_two_left.mpr od).mul_left cd
  have qa : q * a ≡ N [MOD d] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have hu : ((2*c*q : ℕ) : ZMod d) * (u : ZMod d) = 1 := by
      unfold u
      rw [ZMod.natCast_zmod_val]
      exact ZMod.coe_mul_inv_eq_one _ (cp.mul_left qd)
    unfold a
    push_cast at hu ⊢
    rw [ZMod.natCast_self]
    linear_combination (N : ZMod d) * hu
  have base (k : ℕ) : (k % 2 = 1 ∧ c ∣ k) ↔ k % (2*c) = a % (2*c) := by
    change _ ↔ k ≡ a [MOD 2*c]
    rw [← Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr oc),
      Nat.ModEq, Nat.ModEq, pa, ca, Nat.dvd_iff_mod_eq_zero]
  have crt (k : ℕ) : (k % 2 = 1 ∧ c ∣ k ∧ (q*k) % d = N % d) ↔ k % M = a % M := by
    rw [← and_assoc, base]
    change (_ ∧ q*k ≡ N [MOD d]) ↔ k ≡ a [MOD 2*c*d]
    rw [← Nat.modEq_and_modEq_iff_modEq_mul cp]
    exact and_congr_right fun _ => ⟨fun h => Nat.ModEq.cancel_left_of_coprime qd.symm
      (h.trans qa.symm), fun h => (h.mul_left q).trans qa⟩
  have phase (h : ℕ) : e ((h : ℝ)*a/M) = (-1 : ℂ)^h * e ((h : ℝ)*N*u/d) := by
    have he : (h : ℝ)*a/M = (h : ℝ)/2 + (h : ℝ)*N*u/d := by
      unfold a M
      push_cast
      field_simp
      <;> ring
    rw [he, e, e, Complex.ofReal_add, mul_add, Complex.exp_add]
    congr 1
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  refine ⟨fun k => hk.symm ▸ crt k, ?_, ?_⟩
  · intro h
    change e ((h : ℝ)*k0/M) = (-1 : ℂ)^h * e ((h : ℝ)*N*u/d)
    rw [← phase, echar, echar, (ZMod.natCast_eq_natCast_iff k0 a M).mpr
      (by rw [Nat.ModEq, hk, Nat.mod_mod])]
  · let F : ℕ → ℂ := fun h => e ((h : ℝ) * a / M) * ph h
    have hf : (∑ h ∈ range M, F h) = (M : ℂ) * ∑ k ∈ range K with k % M = a % M, P k :=
      fourier M a K P
    have hm : (∑ h ∈ range M with d ∣ h, F h) =
        ((2*c : ℕ) : ℂ) * ∑ k ∈ range K with k % (2*c) = a % (2*c), P k :=
      multiples (2*c) d a K P
    have hs := sum_filter_add_sum_filter_not (range M) (fun h => d ∣ h) F
    rw [hf, hm] at hs
    have hn := eq_sub_of_add_eq' hs
    have fe (h : ℕ) : (-1 : ℂ)^h * ep ((h : ℝ)*N*u/d) * ph h = F h := by
      unfold F
      rw [phase]
      rfl
    simp_rw [fe, crt, base]
    trans 1 / (d : ℂ) * (∑ k ∈ range K with k % (2*c) = a % (2*c), P k) +
      1 / (M : ℂ) * ((M : ℂ) * (∑ k ∈ range K with k % M = a % M, P k) -
        ((2*c : ℕ) : ℂ) * (∑ k ∈ range K with k % (2*c) = a % (2*c), P k))
    swap
    · rw [← hn]
      congr
    have me : (M : ℂ) = ((2*c : ℕ) : ℂ) * d := Nat.cast_mul _ _
    rw [me]
    have h2 : ((2*c : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show (2*c : ℕ) ≠ 0 by omega)
    have h3 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    field_simp [h2, h3]
    <;> ring
