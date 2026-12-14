import Conjectures.Goldbach.Ogp02GowersShort.Seed

noncomputable section
/- Bilinear estimate from the verified Ogp02GowersShort.Raise. -/
namespace SingleApprox
open OGPWindow OGPWindow.High
open Finset
open scoped BigOperators Classical

theorem pick_q {D R : ℝ} {B H N : ℕ} (hD : 16 ≤ D) (hr : D^3 ≤ R) (hb : 0 < B)
    (F : ℕ → ℕ → ℝ) (hF : ∀ r q, 0 ≤ F r q)
    (Z : ℕ → ℝ) (hz : ∀ r, Z r ≤ 1) (h : (1/D)^2 ≤ 2 * 𝔼 r ∈ range (2*B), Z r)
    (hgood : ∀ r, 1/D^3 ≤ Z r →
      ∃ q : ℕ, 0 < q ∧ q*H ≤ N ∧ (q:ℝ) ≤ R ∧ 1/R ≤ F r q) :
    ∃ q : ℕ, 0 < q ∧ q*H ≤ N ∧
      1/R^3 ≤ 𝔼 r ∈ range (2*B), F r q := by
  have hd : 0 < D := by linarith
  have hp : 0 < R := lt_of_lt_of_le (by positivity) hr
  let I := range (2*B)
  let S := (Icc 1 ⌊R⌋₊).filter (fun q => q*H ≤ N)
  have hcard : (S.card : ℝ) ≤ R := by
    apply le_trans _ (Nat.floor_le hp.le)
    exact_mod_cast (show S.card ≤ ⌊R⌋₊ by
      unfold S
      apply le_trans (card_filter_le _ _)
      rw [Nat.card_Icc]
      omega)
  have he (r : ℕ) : Z r ≤ 1/D^3 + R * ∑ q ∈ S, F r q := by
    by_cases h₀ : 1/D^3 ≤ Z r
    · obtain ⟨q,hq,hqN,hqR,hqF⟩ := hgood r h₀
      have hqs : q ∈ S := mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hq,Nat.le_floor hqR⟩,hqN⟩
      have hf := hqF.trans (single_le_sum (f:=F r) (fun q _ => hF _ q) hqs)
      rw [div_le_iff₀ hp,mul_comm] at hf
      exact (hz r).trans (hf.trans (le_add_of_nonneg_left (by positivity)))
    · exact (le_of_not_ge h₀).trans (le_add_of_nonneg_right
        (mul_nonneg hp.le (sum_nonneg fun q _ => hF _ q)))
  by_contra! hn
  have hsum : (𝔼 r ∈ I, ∑ q ∈ S, F r q) ≤ R * (1/R^3) := by
    have hq (q : ℕ) (hq : q ∈ S) : (𝔼 r ∈ I, F r q) ≤ 1/R^3 :=
      (hn q (mem_Icc.mp (mem_filter.mp hq).1).1 (mem_filter.mp hq).2).le
    have hs := sum_le_sum hq
    simp only [expect_eq_sum_div_card,← sum_div,sum_const,nsmul_eq_mul] at hs
    rw [expect_eq_sum_div_card,sum_comm]
    rw [mul_div_assoc] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 1/R^3))
  have hh : (𝔼 r ∈ I, Z r) ≤ 1/D^3 + 1/R := by
    apply le_trans (expect_le_expect (s:=I) (fun r _ => he r))
    rw [expect_add_distrib,expect_const (nonempty_range_iff.mpr (by omega : 2*B ≠ 0)),
      ← mul_expect]
    apply add_le_add le_rfl
    exact (mul_le_mul_of_nonneg_left hsum hp.le).trans (le_of_eq (by field_simp))
  have hx := one_div_le_one_div_of_le (by positivity) hr
  have hl : (1/D)^2 ≤ 4/D^3 := by
    have hu : (1/D)^2 ≤ 2*(1/D^3 + 1/R) :=
      h.trans (mul_le_mul_of_nonneg_left hh (by norm_num))
    rw [show (4:ℝ)/D^3 = 4*(1/D^3) by ring]
    linarith
  field_simp at hl
  linarith

theorem profile_gain {R X P Z : ℝ} (hr : 16 ≤ R) (hp : 0 ≤ P)
    (hZ : 1/R^3 ≤ Z) (hX : X ≤ R)
    (h : Z^2 ≤ 8/(R^4)^2 + 2 * (X * P)) : 1/R^8 ≤ P := by
  have hR : 0 < R := by linarith
  have ht := (pow_le_pow_left₀ (by positivity) hZ 2).trans h
  by_contra! hn
  have h₁ := (mul_le_mul_of_nonneg_right hX hp).trans
    (mul_le_mul_of_nonneg_left hn.le hR.le)
  have h₂ : (1/R^3)^2 ≤ 8/(R^4)^2 + 2*(R * (1/R^8)) := by linarith
  field_simp at h₂
  nlinarith

theorem bi_one {A B s N : ℕ} [NeZero N] {V : ℕ → ZMod N → ℂ} {β : ℕ → ℂ}
    (hv : ∀ a x, ‖V a x‖ ≤ 1) (hb : ∀ b, ‖β b‖ ≤ 1) : bi A B s V β ≤ 1 := by
  exact meanA_le zero_le_one (fun a _ =>
    av_one fun b _ => bound_mul (hb b) (dual_one (hv a) _ _))

theorem lift_profile {A B m l N H : ℕ} [NeZero N] {D R : ℝ}
    (hD : 16 ≤ D) (hr : D^3 ≤ R) (hb : 0 < B)
    (ih : ∀ (V : ℕ → ZMod N → ℂ) (β : ℕ → ℂ), Lines (ZMod N) (2*l) V →
      (∀ b, ‖β b‖ ≤ 1) → 1/D^3 ≤ bi A B (m+2) V β →
      ∃ q : ℕ, 0 < q ∧ q*H ≤ N ∧ (q:ℝ) ≤ R ∧ 1/R ≤ profile A m H q V)
    {V : ℕ → ZMod N → ℂ} {β : ℕ → ℂ} (hv : Lines (ZMod N) l V) (hβ : ∀ b, ‖β b‖ ≤ 1)
    (h : 1/D ≤ bi A B (m+1+2) V β) :
    ∃ q : ℕ, 0 < q ∧ q*H ≤ N ∧ 1/R^3 ≤
      𝔼 r ∈ range (2*B), profile A m H q (advanced V B r) := by
  have hpos : 0 < D := by linarith
  let Y := fun r => advanced V B r
  let Z := fun r => bi A B (m+2) (Y r) (nextB B β r)
  have hline (r) : Lines (ZMod N) (2*l) (Y r) := hv.dilated (stepB N B r)
  have hstep : (1/D)^2 ≤ 2 * 𝔼 r ∈ range (2*B), Z r :=
    (pow_le_pow_left₀ (by positivity) h 2).trans (bi_step A B (m+2) hv.bound β)
  exact pick_q hD hr hb (fun r q => profile A m H q (Y r))
    (fun _ _ => profile_nonneg ..) Z
    (fun r => bi_one (hline r).bound (nextB_one hβ B r))
    hstep (fun r => ih _ _ (hline r) (nextB_one hβ B r))

theorem law_succ {m l : ℕ} (hi : Law m (2*l)) : Law (m+1) l := by
  obtain ⟨k,hk,ih⟩ := hi
  let L := 2*(2^m*l)
  let J := 3*k*4*4^L*5 + 2*(2^L) + 8 + 3*k*8
  have hk' : 1 ≤ J := by unfold J; omega
  refine ⟨J,hk',?_⟩
  intro D A B N _ hd hb hab ha hN
  let R := (D^3)^k
  let E := (R^4)^(4^L)
  have hp : 1 ≤ D := by linarith
  have hD : 16 ≤ D^3 := hd.trans (le_self_pow₀ hp (by norm_num))
  have h₁ : D^3 ≤ R := le_self_pow₀ (by linarith) (by omega)
  have hr := hD.trans h₁
  have hr' : 16 ≤ R^4 := hr.trans (le_self_pow₀ (by linarith) (by norm_num))
  have he := hr'.trans (le_self_pow₀ (by linarith : 1 ≤ R^4) (by positivity : 4^L ≠ (0:ℕ)))
  have he₅ : E^5 ≤ D^J := by
    rw [show E^5 = D^(3*k*4*4^L*5) by unfold E R; simp only [pow_mul]]
    exact pow_le_pow_right₀ hp (by unfold J; omega)
  have hr₈ : R^8 ≤ D^J := by
    rw [show R^8 = D^(3*k*8) by unfold R; simp only [pow_mul]]
    exact pow_le_pow_right₀ hp (by unfold J; omega)
  have hE : E ≤ D^J := (le_self_pow₀ (by linarith : 1 ≤ E) (by norm_num)).trans he₅
  have hR : R ≤ D^J := (le_self_pow₀ (by linarith : 1 ≤ R) (by norm_num)).trans hr₈
  have hea := hE.trans ha
  have ha₁ : (16:ℝ) ≤ A := he.trans hea
  have ha' : (A:ℝ) ≤ N := (le_self_pow₀ (by linarith) (by omega : J ≠ 0)).trans hN
  have hk₁ : (A:ℝ)^k ≤ N :=
    (pow_le_pow_right₀ (by linarith) (by unfold J; omega : k ≤ J)).trans hN
  obtain ⟨H,hH,hHR,hh⟩ := ih hD hb hab (hR.trans ha) hk₁
  have he₄ : E^4 ≤ D^J := (pow_le_pow_right₀ (by linarith : 1 ≤ E) (by decide : 4 ≤ 5)).trans he₅
  obtain ⟨H',hH',h₄,h₅⟩ := choose_length (by linarith : 2 ≤ E) ((he₄.trans ha).trans ha')
  refine ⟨H',hH',h₅.trans (mul_le_mul_of_nonneg_right he₅ (by positivity)),?_⟩
  intro V β hv hβ h
  obtain ⟨q,hq,hqN,hprof⟩ := lift_profile hd h₁ hb hh hv hβ h
  have hL : (2:ℝ)^L ≤ E := by
    have hsmall : L ≤ 4^L := (Nat.lt_two_pow_self (n:=L)).le.trans
      (Nat.pow_le_pow_left (by norm_num) _)
    exact (pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℝ) ≤ R^4) L).trans
      (pow_le_pow_right₀ (by linarith) hsmall)
  have hc := crt_enough hea he hL hb hab hN (by unfold J; omega) h₄
  have ht := profile_step hv hb hH hq hqN hH' hr' hea hc
  have hX : (N:ℝ)/H ≤ R := (div_le_iff₀ (by positivity)).mpr hHR
  have hH'N : H' ≤ N := by
    have hle : (1:ℝ) ≤ E^4 := one_le_pow₀ (by linarith)
    exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) H') hle).trans h₄
  refine ⟨1,by norm_num,by simpa,by simp; exact one_le_pow₀ hp,?_⟩
  have hr₀ : 0 < R := by linarith
  exact (one_div_le_one_div_of_le (by positivity) hr₈).trans
    (profile_gain hr (profile_nonneg ..) hprof hX ht)

theorem all_laws (m l : ℕ) : Law m l := by
  induction m generalizing l with
  | zero => exact law_zero l
  | succ m ih => exact law_succ (ih (2*l))

theorem bilinear_lower (s : ℕ) (hs : 2 ≤ s) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {D : ℝ} {A B N : ℕ} [NeZero N],
      16 ≤ D → 0 < B → (N:ℝ) ≤ 16*(A*B:ℝ) →
      D^K ≤ A → (A:ℝ)^K ≤ N → ∀ (g : ZMod N → ℂ) (β : ℕ → ℂ),
      (∀ x, ‖g x‖ ≤ 1) → (∀ b, ‖β b‖ ≤ 1) →
      1/D ≤ bi A B (s+1) (fun _ => g) β →
      1/D^(2*K) ≤ ‖cube s g‖ := by
  obtain ⟨m,rfl⟩ : ∃ m, s = m+1 := ⟨s-1,by omega⟩
  obtain ⟨K,hK,h⟩ := all_laws m 1
  refine ⟨K,hK,?_⟩
  intro D A B N _ hd hb hab ha hn g β hg hβ hbi
  have hp : 0 < D := by linarith
  obtain ⟨H,hH,hH₁,hw⟩ := h hd hb hab ha hn
  obtain ⟨q,hq,hqN,_,hc⟩ := hw _ β (Lines.constant hg) hβ hbi
  have h₁ := hc.trans (profile_top (by omega : 1 ≤ m) hH hq hqN A g)
  have hh : (N:ℝ)/H ≤ D^K := (div_le_iff₀ (by positivity)).mpr hH₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  rw [two_mul,pow_add,← div_div,div_le_iff₀ (by positivity),mul_comm _ (D^K)]
  exact h₂

end SingleApprox
