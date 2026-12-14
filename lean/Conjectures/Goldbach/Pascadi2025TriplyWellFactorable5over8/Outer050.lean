import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Outer037

-- Fixed-residue adaptation of OuterFiber.
/-! Adapted from the DistributionSwitch DispFourier complementary-factor argument, Apache-2.0. -/

open Finset
open scoped Classical
namespace Pascal.Outer.DispLabel

lemma card_window_le {N Q R S : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hS : 1 ≤ S) :
    (window N Q R S).card ≤ 96*N^2*R^2*S := by
  by_cases hQ : Q = 0
  · simp [window,hQ]
  have hq : (Icc Q (2*Q)).card ≤ 3*Q := by rw [Nat.card_Icc]; omega
  have hc (V : ℕ) (hV : 1 ≤ V) : (Icc V (2*V)).card ≤ 2*V := by
    simp only [Nat.card_Icc]
    omega
  calc
    _ ≤ (Icc Q (2*Q)).card * (Icc 1 (2*N/Q)).card *
        (Icc N (2*N)).card * (Icc R (2*R)).card^2 * (Icc S (2*S)).card := by
          apply (card_filter_le _ _).trans
          simp only [card_map,card_product]
          ring_nf
          rfl
    _ ≤ (3*Q)*(2*N/Q)*(2*N)*(2*R)^2*(2*S) := by
      gcongr
      · simp
      · exact hc N hN
      · exact hc R hR
      · exact hc S hS
    _ ≤ 96*N^2*R^2*S := by
      have h := Nat.div_mul_le_self (2*N) Q
      calc
        _ = (Q*(2*N/Q)) * (3*(2*N)*(2*R)^2*(2*S)) := by ring
        _ ≤ (2*N) * (3*(2*N)*(2*R)^2*(2*S)) := by
          apply Nat.mul_le_mul_right
          simpa only [mul_comm] using h
        _ = _ := by ring

lemma key_mem_window {N Q R S : ℕ} {a : DispLabel} (ha : a ∈ window N Q R S) :
    a.key ∈ keyWindow N Q R S := by
  obtain ⟨_,hf,hi,hr₁,hr₂,hs₂,hj⟩ := mem_window.mp ha
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  obtain ⟨hr₁,hr₁'⟩ := mem_Icc.mp hr₁
  obtain ⟨hr₂,hr₂'⟩ := mem_Icc.mp hr₂
  obtain ⟨hs₂,hs₂'⟩ := mem_Icc.mp hs₂
  have hj' : a.j ≤ 2*N := (Nat.sub_le a.i (a.f*a.q)).trans hi₂
  change (a.f,a.b,a.c) ∈ _
  unfold keyWindow DistributionSwitch.DispLabel.keyWindow
  rw [Finset.mem_product, Finset.mem_product]
  refine ⟨hf,mem_Icc.mpr ⟨Nat.mul_le_mul hj hr₁,?_⟩,
    mem_Icc.mpr ⟨Nat.mul_le_mul (Nat.mul_le_mul hi₁ hr₂) hs₂,?_⟩⟩
  · exact (Nat.mul_le_mul hj' hr₁').trans_eq (by ring)
  · exact (Nat.mul_le_mul (Nat.mul_le_mul hi₂ hr₂') hs₂').trans_eq (by ring)

private lemma j_add {a : DispLabel} (h : 0 < a.j) : a.j + a.f*a.q = a.i := by
  unfold j
  have hpos : 0 < a.i-a.f*a.q := h
  omega

private lemma recode_injective {N Q R S : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R)
    {k : ℕ × ℕ × ℕ} : Set.InjOn (fun a : DispLabel => (a.j,a.i,a.r₂))
      ↑((window N Q R S).filter (fun a => a.key = k)) := by
  intro x hx y hy h
  obtain ⟨hxWin,hxKey⟩ := mem_filter.mp (Finset.mem_coe.mp hx)
  obtain ⟨hyWin,hyKey⟩ := mem_filter.mp (Finset.mem_coe.mp hy)
  have hk := hxKey.trans hyKey.symm
  have hf : x.f = y.f := congrArg Prod.fst hk
  have hb : x.j*x.r₁ = y.j*y.r₁ := congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) hk
  have hc : x.i*x.r₂*x.s₂ = y.i*y.r₂*y.s₂ := congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) hk
  have hj : x.j = y.j := congrArg Prod.fst h
  have hi : x.i = y.i := congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) h
  have hr₂ : x.r₂ = y.r₂ := congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) h
  obtain ⟨_,hfx,hix,_,hr₂x,_,hjx⟩ := mem_window.mp hxWin
  obtain ⟨_,_,_,_,_,_,hjy⟩ := mem_window.mp hyWin
  have hj₀ : 0 < x.j := hN.trans hjx
  have hi₀ : 0 < x.i := hN.trans (mem_Icc.mp hix).1
  have hfx₀ : 0 < x.f := (mem_Icc.mp hfx).1
  have hr₂₀ : 0 < x.r₂ := hR.trans (mem_Icc.mp hr₂x).1
  have h₁ : x.r₁ = y.r₁ := Nat.eq_of_mul_eq_mul_left hj₀ (by simpa only [← hj] using hb)
  have h₂ : x.s₂ = y.s₂ := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hi₀ hr₂₀)
    (by simpa only [← hi,← hr₂] using hc)
  have hq : x.q = y.q := by
    apply Nat.eq_of_mul_eq_mul_left hfx₀
    have hx' := j_add hj₀
    have hy' := j_add (hN.trans hjy)
    rw [hf] at hx' ⊢
    omega
  cases x
  cases y
  simp only [DispLabel.mk.injEq]
  exact ⟨hq,hf,hi,h₁,hr₂,h₂⟩

lemma card_key_fiber_le {N Q R S K : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hS : 1 ≤ S)
    {k : ℕ × ℕ × ℕ} (hb : k.2.1.divisors.card ≤ K) (hc : k.2.2.divisors.card ≤ K) :
    ((window N Q R S).filter (fun a => a.key = k)).card ≤ K^3 := by
  calc
    _ ≤ (k.2.1.divisors ×ˢ (k.2.2.divisors ×ˢ k.2.2.divisors)).card := by
      apply card_le_card_of_injOn (fun a : DispLabel => (a.j,a.i,a.r₂)) _ (recode_injective hN hR)
      intro a ha
      obtain ⟨ha,hak⟩ := mem_filter.mp ha
      obtain ⟨_,_,hi,hr₁,hr₂,hs₂,hj⟩ := mem_window.mp ha
      have hb₀ : a.b ≠ 0 := (Nat.mul_pos (hN.trans hj) (hR.trans (mem_Icc.mp hr₁).1)).ne'
      have hc₀ : a.c ≠ 0 := (Nat.mul_pos
        (Nat.mul_pos (hN.trans (mem_Icc.mp hi).1) (hR.trans (mem_Icc.mp hr₂).1))
        (hS.trans (mem_Icc.mp hs₂).1)).ne'
      rw [← hak]
      change (a.j,a.i,a.r₂) ∈ a.b.divisors ×ˢ (a.c.divisors ×ˢ a.c.divisors)
      rw [Finset.mem_product, Finset.mem_product]
      refine ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hb₀⟩, ?_,?_⟩
      · exact Nat.mem_divisors.mpr ⟨(dvd_mul_right _ a.r₂).trans (dvd_mul_right _ a.s₂),hc₀⟩
      · exact Nat.mem_divisors.mpr ⟨(dvd_mul_left a.r₂ a.i).trans (dvd_mul_right _ a.s₂),hc₀⟩
    _ ≤ K^3 := by
      simp only [card_product, pow_succ, pow_zero, one_mul, mul_assoc]
      gcongr

noncomputable section

private lemma squared_sum_by_key {N Q R S K : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R)
    (hS : 1 ≤ S) (U : ℕ × ℕ × ℕ → ℂ)
    (hdiv : ∀ k ∈ keyWindow N Q R S, k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K) :
    (∑ a ∈ window N Q R S, ‖U a.key‖^2) ≤
      (K:ℝ)^3 * ∑ k ∈ keyWindow N Q R S, ‖U k‖^2 := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := window N Q R S) (t := keyWindow N Q R S) (g := key)
    (fun _ ha => key_mem_window ha)]
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have hconst :
      ∑ a ∈ (window N Q R S).filter (fun a => a.key = k), ‖U a.key‖^2 =
        ∑ _a ∈ (window N Q R S).filter (fun a => a.key = k), ‖U k‖^2 := by
    apply sum_congr rfl
    intro a ha
    rw [(mem_filter.mp ha).2]
  rw [hconst, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast card_key_fiber_le hN hR hS (hdiv k hk).1 (hdiv k hk).2

 
theorem norm_sum_square_le {N Q R S K : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R)
    (hS : 1 ≤ S) (w : DispLabel → ℂ) (U : ℕ × ℕ × ℕ → ℂ) {A : ℝ}
    (hw : ∀ a ∈ window N Q R S, ‖w a‖ ≤ A)
    (hdiv : ∀ k ∈ keyWindow N Q R S, k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K) :
    ‖∑ a ∈ window N Q R S, w a * U a.key‖^2 ≤
      (96*(N:ℝ)^2*R^2*S) * A^2 * (K:ℝ)^3 *
        ∑ k ∈ keyWindow N Q R S, ‖U k‖^2 := by
  let z := window N Q R S
  have hnorm : ‖∑ a ∈ z, w a * U a.key‖ ≤ A * ∑ a ∈ z, ‖U a.key‖ := by
    refine (norm_sum_le z _).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun a ha => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw a ha) (norm_nonneg _)
  have hcard : (z.card:ℝ) ≤ 96*(N:ℝ)^2*R^2*S := by
    exact_mod_cast card_window_le hN hR hS
  have hW := squared_sum_by_key hN hR hS U hdiv
  calc
    _ ≤ (A * ∑ a ∈ z, ‖U a.key‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm _
    _ = A^2 * (∑ a ∈ z, ‖U a.key‖)^2 := by rw [mul_pow]
    _ ≤ A^2 * (z.card * ∑ a ∈ z, ‖U a.key‖^2) := by
      exact mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s := z) (f := fun a => ‖U a.key‖))
        (sq_nonneg _)
    _ ≤ A^2 * ((96*(N:ℝ)^2*R^2*S) *
        ((K:ℝ)^3 * ∑ k ∈ keyWindow N Q R S, ‖U k‖^2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact mul_le_mul hcard hW (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

end
end Pascal.Outer.DispLabel
