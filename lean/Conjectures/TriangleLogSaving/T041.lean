import Mathlib

open Finset
open scoped ComplexConjugate

private lemma vanishRe {ι : Type} [Fintype ι] (e : Equiv.Perm ι) (a : ℂ) (ha : a ≠ 1)
    (f : ι → ℂ) (hf : ∀ x, f (e x) = a * f x) : (∑ x, (f x).re) = 0 := by
  have h := Equiv.sum_comp e f
  simp_rw [hf, ← mul_sum] at h
  have hz : ∑ x, f x = 0 := (mul_eq_zero.mp (show (a-1) * (∑ x, f x) = 0 by
    rw [sub_mul, h, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr ha)
  rw [← Complex.re_sum,hz,Complex.zero_re]

private lemma momentStep {ι : Type} [Fintype ι] (z w : ι → ℂ) (e : Equiv.Perm ι) (a : ℂ)
    (ha : a ≠ 1) (hb : a^2 ≠ 1) (hz : ∀ x, z (e x) = a * z x)
    (hw : ∀ x, w (e x) = w x) (r : ℝ) (hr : ∀ x, ‖z x‖^2 = r) :
    (∑ x, ‖z x + w x‖^2) = (Fintype.card ι:ℝ)*r + ∑ x, ‖w x‖^2 ∧
    (∑ x, ‖z x + w x‖^4) = (Fintype.card ι:ℝ)*r^2 +
      4*r*(∑ x, ‖w x‖^2) + ∑ x, ‖w x‖^4 := by
  let v := fun x => z x * conj (w x)
  have hv (x) : v (e x) = a * v x := by unfold v; rw [hz,hw,mul_assoc]
  have h0 := vanishRe e a ha v hv
  have h1 := vanishRe e (a^2) hb (fun x => (v x)^2) (fun x => by rw [hv,mul_pow])
  have h2 := vanishRe e a ha (fun x => ((r+‖w x‖^2:ℝ):ℂ)*v x)
    (fun x => by rw [hw,hv]; ring)
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h2
  have two (x) : ‖z x + w x‖^2 = r + ‖w x‖^2 + 2*(v x).re := by
    rw [Complex.sq_norm,Complex.normSq_add, ← Complex.sq_norm,hr, ← Complex.sq_norm]
  have four (x) : ‖z x + w x‖^4 = r^2 + 4*r*‖w x‖^2 + ‖w x‖^4 +
      4*((r+‖w x‖^2)*(v x).re) + 2*((v x)^2).re := by
    have h3 : 2*(v x).re^2 = r*‖w x‖^2 + ((v x)^2).re := by
      have h4 : ‖v x‖^2 = r*‖w x‖^2 := by
        unfold v
        rw [norm_mul,mul_pow,hr,Complex.norm_conj]
      rw [← h4, Complex.sq_norm,Complex.normSq_apply,sq (v x),Complex.mul_re (v x) (v x)]
      ring
    rw [show ‖z x + w x‖^4 = (‖z x + w x‖^2)^2 by ring,two]
    linarith only [h3]
  constructor
  · simp_rw [two]
    rw [sum_add_distrib, sum_add_distrib,← mul_sum,h0,sum_const,card_univ,nsmul_eq_mul]
    ring
  · simp_rw [four]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
      sum_const,card_univ,nsmul_eq_mul,← mul_sum,← mul_sum,← mul_sum,h1,h2]
    ring

theorem Conjectures.TriangleLogSaving.T041 : (∀ (M Q : ℕ) (b : Fin M → ℂ),
  5 ≤ Q →
  let phase : (Fin M → Fin Q) → Fin M → ℂ := fun φ j =>
    Complex.exp (Complex.I * ((2 * Real.pi * (φ j).1 / (Q : ℝ) : ℝ) : ℂ))
  let S : (Fin M → Fin Q) → ℂ := fun φ =>
    ∑ j : Fin M, (b j) ^ 2 * (phase φ j) ^ 2
  let E : ((Fin M → Fin Q) → ℝ) → ℝ := fun F =>
    (1 / ((Q : ℝ) ^ M)) * ∑ φ : Fin M → Fin Q, F φ
  let P2 : ℝ := ∑ j : Fin M, ‖b j‖ ^ 4
  let P4 : ℝ := ∑ j : Fin M, ‖b j‖ ^ 8
  E (fun φ => ‖S φ‖ ^ 2) = P2 ∧
  E (fun φ => ‖S φ‖ ^ 4) = 2 * P2 ^ 2 - P4 ∧
  (0 < P2 → E (fun φ => (‖S φ‖ ^ 2 / P2 - 1) ^ 2) = 1 - P4 / (P2 ^ 2))) := by

  intro M Q b hq phase S E P R
  have : NeZero Q := ⟨by omega⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / Q)
  have hp : IsPrimitiveRoot ζ Q := Complex.isPrimitiveRoot_exp Q (by omega)
  have ha : ζ^2 ≠ 1 := by
    rw [Ne, hp.pow_eq_one_iff_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hb : (ζ^2)^2 ≠ 1 := by
    rw [← pow_mul,Ne,hp.pow_eq_one_iff_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  let Z := fun (i : Fin M) (φ : Fin M → Fin Q) => b i ^ 2 * phase φ i ^ 2
  have hz (i : Fin M) (φ : Fin M → Fin Q) : ‖Z i φ‖^2 = ‖b i‖^4 := by
    have hi : ‖phase φ i‖ = 1 := by
      unfold phase
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    unfold Z
    rw [norm_mul,norm_pow,norm_pow,hi]
    ring
  have ph (φ : Fin M → Fin Q) (i : Fin M) : phase φ i = ζ^(φ i).val := by
    unfold phase ζ
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  let N : ℝ := (Q:ℝ)^M
  have hn : 0 < N := by unfold N; positivity
  have card : (Fintype.card (Fin M → Fin Q):ℝ) = N := by simp [N]
  let W := fun (s : Finset (Fin M)) (φ : Fin M → Fin Q) => ∑ i ∈ s, Z i φ
  have moment (s : Finset (Fin M)) :
      (∑ φ, ‖W s φ‖^2) = N * (∑ i ∈ s, ‖b i‖^4) ∧
      (∑ φ, ‖W s φ‖^4) = N * (2*(∑ i ∈ s, ‖b i‖^4)^2 - ∑ i ∈ s, ‖b i‖^8) := by
    induction s using Finset.induction_on with
    | empty => simp [W]
    | @insert i s hi ih =>
      let e : Equiv.Perm (Fin M → Fin Q) := Equiv.addRight (Pi.single i 1)
      have hu (φ) : Z i (e φ) = ζ^2 * Z i φ := by
        have hv : (e φ i).val = ((φ i).val+1) % Q := by
          change ((φ i + (Pi.single i 1 : Fin M → Fin Q) i):Fin Q).val = _
          rw [Pi.single_eq_same,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1<Q by omega)]
        have hm (n : ℕ) : ζ^(n % Q) = ζ^n := by
          simpa only [← hp.eq_orderOf] using pow_mod_orderOf ζ n
        unfold Z
        rw [ph,ph,hv,hm,pow_succ]
        ring
      have hv (φ) : W s (e φ) = W s φ := by
        refine sum_congr rfl (fun j hj => ?_)
        have hij : j ≠ i := by rintro rfl; contradiction
        have hh : e φ j = φ j := by simp [e,Pi.single_eq_of_ne hij]
        unfold Z
        rw [ph,ph,hh]
      have H := momentStep (Z i) (W s) e (ζ^2) ha hb hu hv _ (hz i)
      rw [card, ih.1, ih.2] at H
      have hins (φ) : W (insert i s) φ = Z i φ + W s φ := sum_insert hi
      simp_rw [hins, sum_insert hi]
      constructor <;> linarith only [H.1,H.2]
  have hm : (∑ φ, ‖S φ‖^2) = N*P ∧ (∑ φ, ‖S φ‖^4) = N*(2*P^2-R) := moment univ
  change (1/N)*(∑ φ, ‖S φ‖^2) = P ∧ (1/N)*(∑ φ, ‖S φ‖^4) = 2*P^2-R ∧ _
  rw [hm.1,hm.2]
  refine ⟨by field_simp, by field_simp, ?_⟩
  intro hP
  have eq (φ) : (‖S φ‖^2/P - 1)^2 = ‖S φ‖^4 / P^2 - ‖S φ‖^2 * (2/P) + 1 := by ring
  unfold E
  simp_rw [eq]
  rw [sum_add_distrib,sum_sub_distrib, ← sum_div, ← sum_mul,sum_const,card_univ,nsmul_eq_mul,card,hm.1,hm.2]
  change 1/N * (N*(2*P^2-R)/P^2-N*P*(2/P)+N*1) = _
  field_simp
  ring