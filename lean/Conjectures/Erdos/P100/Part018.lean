import Conjectures.Erdos.P100.Part017

namespace Diameter100.LocalList
open scoped Classical Pointwise
open Diameter100.Dyadic Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coordinate_exceptions_of_progressions
    (A X Y : Finset Plane) (hA : Maximal A) (hXsub : X ⊆ A) (hYsub : Y ⊆ A)
    {P s l B : ℝ} (hP : 2 ≤ P) (hs : P^20000000 ≤ s) (hl : 1/P ≤ l) (hB : 0 ≤ B) (hBP : B ≤ P)
    (hM : density A ≤ P) (hX : (X.card:ℝ) ≤ P*s) (hY : (Y.card:ℝ) ≤ P*s)
    {c : Plane} (hin : ∀ x ∈ X, dist x c ≤ s) (I : Finset Motion) (hI : (I.card:ℝ) ≤ P*s)
    {K₀ : ℕ} (hconic : Contacts.ConicCap A K₀) (hcap : (K₀:ℝ) ≤ s/P^600)
    (w : ℕ) (hw : 2048 ≤ w) (hwP : P^50000000 ≤ (w:ℝ))
    (hprog : Progressions (P^5500000) w) (g : Shift) (na nl : ℕ) :
    ∃ U V : Finset Label, U ⊆ X ×ˢ Y ∧ V ⊆ X ×ˢ Y ∧ P*U.card < s^2 ∧ P*V.card < s^2 ∧
      (∀ t ∈ X ×ˢ Y, t ∉ U → (∃ f ∈ I, Carries true f t) → AngularGood X g w na l (2*l) B t.1) ∧
      (∀ t ∈ X ×ˢ Y, t ∉ V →
        (∃ f ∈ I, ∃ d ∈ I, Carries true f t ∧ Carries true d t ∧ f.1 ≠ d.1 ∧ (f.1:ℂ) ≠ -(d.1:ℂ)) →
        LevelsGood X g w nl l t.1) := by
  classical
  have hp₀ : 0 ≤ P := by linarith
  have hp₁ : 1 ≤ P := by linarith
  have hp' : 0 < P := by linarith
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hl₀ : 0 ≤ l := (by positivity : 0 ≤ 1/P).trans hl
  have pmono {a b : ℕ} (h : a ≤ b) : P^a ≤ P^b := pow_le_pow_right₀ hp₁ h
  have pconst {x : ℝ} {a : ℕ} (h : x ≤ (2:ℝ)^a) : x ≤ P^a :=
    h.trans (pow_le_pow_left₀ (by norm_num) hP _)
  have pwidth {a : ℕ} (h : a ≤ 50000000) : P^a ≤ (w:ℝ) := (pmono h).trans hwP
  let R := 2*P^2
  let R' := 2*(4*P)^2
  let K := P^5500000
  let V₀ := 2*P^151000
  let h := ⌊s/P^151000⌋₊
  let L := ⌊s/P^303000⌋₊
  let Q := ⌈P^303001⌉₊
  let D := ⌈P^1200100⌉₊
  obtain ⟨hR,hRR',hR'⟩ := enlarged_list_parameter hP
  have hr : 1 ≤ R := hR
  have hr' : 1 ≤ R' := hR.trans hRR'
  have hrp : R ≤ P^7 := hRR'.trans hR'
  have hrp' : R' ≤ P^7 := hR'
  have hscale (x : ℝ) (hx : 1 ≤ x) (hxp : x ≤ P^7) : 512*x^7 ≤ s :=
    (mul_le_power (m:=9) (n:=49) hp₀ (pconst (by norm_num : (512:ℝ) ≤ 2^9))
      (powers_le (by linarith) hxp 7) (by positivity)).trans ((pmono (by decide : 58 ≤ 20000000)).trans hs)
  have hcircle (S : Finset Plane) (hS : S ⊆ A) (x : ℝ) (hx : 1 ≤ x) (hxp : x ≤ P^7)
      (a : Plane) (r : ℝ) (hr : 0 < r) :
      ((S.filter fun y => dist y a = r).card:ℝ) ≤ s/(4*Direct.captureLoss x*x^2) := by
    have hcap₁ : ((S.filter fun y => dist y a = r).card:ℝ) ≤ K₀ :=
      Nat.cast_le.mpr (hconic.circle hS a hr)
    have hx₀ : 0 < x := by linarith
    have hcap₀ : 0 < Direct.captureLoss x := by unfold Direct.captureLoss Direct.quotientLoss; positivity
    have hm : 4*Direct.captureLoss x ≤ P^512 := mul_le_power (m:=2) (n:=510) hp₀
      (pconst (by norm_num)) (motion_losses_of_power hP hx hxp).1 hcap₀.le
    have hb : 4*Direct.captureLoss x*x^2 ≤ P^526 := mul_le_power (m:=512) (n:=14) hp₀ hm
      (powers_le hx₀.le hxp 2) (sq_nonneg _)
    exact hcap₁.trans (hcap.trans (div_le_div_of_nonneg_left hs'.le (by positivity)
      (hb.trans (pmono (by decide)))))
  have hangle (x : ℝ) (hx : 1 ≤ x) (hxp : x ≤ P^7) :
      64*256^2*Direct.angleLoss x^24 ≤ P^1200100 := by
    have hpos : 0 ≤ Direct.angleLoss x := by
      have hx₀ : 0 < x := by linarith
      unfold Direct.angleLoss Direct.dirLoss Direct.captureLoss Direct.quotientLoss
      positivity
    have hh : 64*256^2*Direct.angleLoss x^24 ≤ P^1200022 :=
      mul_le_power (m:=22) (n:=1200000) hp₀
        (pconst (by norm_num : (64:ℝ)*256^2 ≤ 2^22))
        (powers_le hpos (motion_losses_of_power hP hx hxp).2 24) (by positivity)
    exact hh.trans (pmono (by decide))
  have hangle₀ : 0 ≤ Direct.angleLoss R := by
    have hR₀ : 0 < R := by linarith
    unfold Direct.angleLoss Direct.dirLoss Direct.captureLoss Direct.quotientLoss
    positivity
  have hangle₀' : 0 < Direct.angleLoss R' := by
    have hR₀ : 0 < R' := by linarith
    unfold Direct.angleLoss Direct.dirLoss Direct.captureLoss Direct.quotientLoss
    positivity
  have haPow : Direct.angleLoss R^3 ≤ P^150000 :=
    powers_le hangle₀ (motion_losses_of_power hP hr hrp).2 3
  have haPow' : Direct.angleLoss R'^3 ≤ P^150000 :=
    powers_le hangle₀'.le (motion_losses_of_power hP hr' hrp').2 3
  have hpopAngle : 8*P*Direct.angleLoss R^3 ≤ (w:ℝ) := by
    have hmul : 8*P ≤ P^4 := by
      simpa only [pow_one] using
        mul_le_power (m:=3) (n:=1) hp₀ (pconst (by norm_num)) (by rw [pow_one]) hp₀
    exact (mul_le_power (m:=4) (n:=150000) hp₀ hmul haPow (by positivity)).trans (pwidth (by decide))
  have hexist : 2*P^151000 ≤ s := calc
    _ ≤ P^151001 := by
      calc
        _ ≤ P * P^151000 := mul_le_mul_of_nonneg_right hP (by positivity)
        _ = _ := (pow_succ' P 151000).symm
    _ ≤ P^20000000 := pmono (by decide)
    _ ≤ s := hs
  have PowerBound.positiveV : 0 < V₀ := by dsimp only [V₀]; positivity
  have hvp : V₀ ≤ P^151001 := by
    dsimp only [V₀]
    calc
      _ ≤ P * P^151000 := mul_le_mul_of_nonneg_right hP (by positivity)
      _ = _ := (pow_succ' P 151000).symm
  have hht : 2 ≤ s/P^151000 := (le_div_iff₀ (by positivity)).mpr hexist
  have hfloor : s/V₀ ≤ (h:ℝ) := by
    simpa only [h,V₀,div_div,mul_comm (P^151000) 2] using half_ratio_le_floor hht
  have hh₀ : 0 < h := Nat.floor_pos.mpr ((by norm_num : (1 : ℝ) ≤ 2).trans hht)
  have hrden : 8*Direct.angleLoss R'^3 ≤ P^151000 :=
    (mul_le_power (m:=3) (n:=150000) hp₀ (pconst (by norm_num)) haPow' (by positivity)).trans (pmono (by decide : 150003 ≤ 151000))
  have hh : (h:ℝ) ≤ s/(8*Direct.angleLoss R'^3) :=
    (Nat.floor_le (div_nonneg hs'.le (by positivity))).trans
      (div_le_div_of_nonneg_left hs'.le (by positivity) hrden)
  have PowerBound.strictScale : 8*P^4*(P^151000)^2 < P^303000 := by
    have hmul : 8*P^4 ≤ P^7 := mul_le_power (m:=3) (n:=4) hp₀ (pconst (by norm_num)) le_rfl (by positivity)
    have hh : 8*P^4*(P^151000)^2 ≤ P^302007 := by
      rw [← pow_mul]
      exact mul_le_power (m:=7) (n:=302000) hp₀ hmul le_rfl (by positivity)
    generalize hm : (302007 : ℕ) = m at hh
    generalize hn : (303000 : ℕ) = n
    generalize hl : (151000 : ℕ) = l at hh ⊢
    exact hh.trans_lt (pow_lt_pow_right₀ ((by norm_num : (1 : ℝ) < 2).trans_le hP) (by omega))
  have PowerBound.strictRatio : 2*P^4/P^303000 < 1/(4*(P^151000)^2) := by
    generalize hm : (151000 : ℕ) = m at PowerBound.strictScale ⊢
    generalize hn : (303000 : ℕ) = n at PowerBound.strictScale ⊢
    apply (div_lt_div_iff₀ (pow_pos hp' n)
      (mul_pos (by norm_num : (0 : ℝ) < 4) (pow_pos (pow_pos hp' m) 2))).mpr
    nlinarith only [PowerBound.strictScale]
  have hL : (L:ℝ) ≤ s/P^303000 := Nat.floor_le (div_nonneg hs'.le (by positivity))
  have hxy : 2*(X.card:ℝ)*Y.card ≤ 2*(P*s)*(P*s) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hX (by norm_num)) hY (Nat.cast_nonneg _) (by positivity)
  have hiL : (I.card:ℝ)*L ≤ (P*s)*(s/P^303000) :=
    mul_le_mul hI hL (Nat.cast_nonneg _) (mul_nonneg hp₀ hs'.le)
  have hlarge : (2*(X.card:ℝ)*Y.card*(I.card*L))*P < s^2*h*h := calc
    _ ≤ (2*(P*s)*(P*s)*((P*s)*(s/P^303000)))*P :=
      mul_le_mul_of_nonneg_right (mul_le_mul hxy hiL (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (by positivity)) hp₀
    _ = (2*P^4/P^303000)*s^4 := by ring
    _ < (1/(4*(P^151000)^2))*s^4 := by
      generalize hm : (151000 : ℕ) = m at PowerBound.strictRatio ⊢
      generalize hn : (303000 : ℕ) = n at PowerBound.strictRatio ⊢
      exact mul_lt_mul_of_pos_right PowerBound.strictRatio (pow_pos hs' 4)
    _ = s^2*(s/V₀)*(s/V₀) := by dsimp only [V₀]; field_simp; ring
    _ ≤ _ := by
      dsimp only [V₀] at hfloor ⊢
      generalize hm : (151000 : ℕ) = m at hfloor ⊢
      have ha : 0 ≤ s/(2*P^m) := div_nonneg hs'.le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg hp₀ m))
      have hb : 0 ≤ (h:ℝ) := Nat.cast_nonneg h
      calc
        _ ≤ s^2*(h:ℝ)*(s/(2*P^m)) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfloor (sq_nonneg s)) ha
        _ ≤ _ := mul_le_mul_of_nonneg_left hfloor (mul_nonneg (sq_nonneg s) hb)
  have hQreal : P*s ≤ (Q:ℝ)*(L+1) := by
    dsimp only [L, Q]
    generalize hn : (303000 : ℕ) = n
    generalize hm : (303001 : ℕ) = m
    have hprod := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (s/P^n)) (pow_pos hp' m)
    have he : P^m*(s/P^n) = P*s := by
      rw [show m = n+1 by omega, pow_succ]
      field_simp
    rw [he] at hprod
    have hq : P^m ≤ (⌈P^m⌉₊:ℝ) := Nat.le_ceil _
    have hL₀ : (0:ℝ) ≤ (⌊s/P^n⌋₊:ℝ)+1 := add_nonneg (Nat.cast_nonneg _) (by norm_num)
    exact hprod.le.trans (mul_le_mul_of_nonneg_right hq hL₀)
  have hD' : (D:ℝ) ≤ P^1200101 := ceil_le_scale hP _
  have hQ' : (Q:ℝ) ≤ P^303002 := ceil_le_scale hP _
  have hround : ((2*D+2*D^4*Q^2:ℕ):ℝ) ≤ K := by
    push_cast
    have h₁ : (2:ℝ)*D ≤ P^1200102 := mul_le_power (m:=1) (n:=1200101) hp₀
      (by simpa only [pow_one] using hP) hD' (Nat.cast_nonneg _)
    have h₂ : (D:ℝ)^4*(Q:ℝ)^2 ≤ P^5406408 := mul_le_power (m:=4800404) (n:=606004) hp₀
      (powers_le (Nat.cast_nonneg _) hD' 4) (powers_le (Nat.cast_nonneg _) hQ' 2) (by positivity)
    have h₃ : 2*((D:ℝ)^4*(Q:ℝ)^2) ≤ P^5406409 := mul_le_power (m:=1) (n:=5406408) hp₀
      (by simpa only [pow_one] using hP) h₂ (by positivity)
    rw [mul_assoc 2]
    exact (add_le_power_succ hP (h₁.trans (pmono (by decide : 1200102 ≤ 5406409))) h₃).trans (pmono (by decide))
  have hk : 1 ≤ K := one_le_pow₀ hp₁
  have hb₀ : 2*(2*K^3)*P*V₀ ≤ P^17000000 := by
    have h₁ : K^3 ≤ P^16500000 := by dsimp only [K]; rw [← pow_mul]
    have hc : 4*K^3 ≤ P^16500002 := mul_le_power (m:=2) (n:=16500000) hp₀ (pconst (by norm_num)) h₁ (by positivity)
    have he : 4*K^3*P ≤ P^16500003 := mul_le_power (m:=16500002) (n:=1) hp₀ hc (by rw [pow_one]) hp₀
    rw [← mul_assoc 2 2, show (2:ℝ)*2 = 4 by norm_num]
    exact (mul_le_power (m:=16500003) (n:=151001) hp₀ he hvp PowerBound.positiveV.le).trans (pmono (by decide))
  have PowerBound.smallProduct : 2*(2*K^3)*P*V₀ < s := by
    dsimp only [K, V₀] at hb₀ ⊢
    generalize hk : (5500000 : ℕ) = k at hb₀ ⊢
    generalize hl : (151000 : ℕ) = l at hb₀ ⊢
    generalize hm : (17000000 : ℕ) = m at hb₀
    generalize hn : (20000000 : ℕ) = n at hs
    exact hb₀.trans_lt ((pow_lt_pow_right₀
      ((by norm_num : (1 : ℝ) < 2).trans_le hP) (by omega)).trans_le hs)
  have hwK : 2*K^4 ≤ (w:ℝ) := by
    have hh : K^4 ≤ P^22000000 := by dsimp only [K]; rw [← pow_mul]
    exact (mul_le_power (m:=1) (n:=22000000) hp₀ (by simpa only [pow_one] using hP) hh (by positivity)).trans
      (pwidth (by decide))
  have hwK₃ : 2*K^3 ≤ (w:ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (by decide : 3 ≤ 4)) (by positivity)).trans hwK
  have hwP₂ : 2*P ≤ (w:ℝ) := by
    have h : 2*P ≤ P^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hP hp₀
    exact h.trans (pwidth (by decide))
  have hang : 2*(2*(2*K^3)*P*V₀)^2 ≤ (w:ℝ) :=
    (mul_le_power (m:=1) (n:=34000000) hp₀ (by simpa only [pow_one] using hP)
      (powers_le (by positivity) hb₀ 2) (by positivity)).trans (pwidth (by decide))
  have hwp : P^2 ≤ (w:ℝ) := pwidth (by decide)
  have hlw : 1 ≤ l*(w:ℝ) := by
    refine le_trans (b:=(1/P)*P) ?_ ?_
    · rw [one_div_mul_eq_div,div_self hp'.ne']
    have hh : P ≤ P^2 := le_self_pow₀ hp₁ (by decide)
    exact mul_le_mul hl (hh.trans hwp) hp₀ hl₀
  have hBw : B ≤ (2*l)*(w:ℝ) := by
    have hh : P ≤ (1/P)*(w:ℝ) := (show P = (1/P)*P^2 by field_simp).le.trans
      (mul_le_mul_of_nonneg_left hwp (by positivity))
    refine hBP.trans (hh.trans ?_)
    exact mul_le_mul_of_nonneg_right (hl.trans (by linarith)) (Nat.cast_nonneg _)
  have hcharge : 4*(X.card:ℝ) ≤ l*(w:ℝ)^2*h := by
    have hpV : 4*P^2*V₀ ≤ (w:ℝ) := by
      have hp₄ : 4*P^2 ≤ P^4 := mul_le_power (m:=2) (n:=2) hp₀ (pconst (by norm_num)) le_rfl (by positivity)
      exact (mul_le_power (m:=4) (n:=151001) hp₀ hp₄ hvp PowerBound.positiveV.le).trans (pwidth (by decide))
    have hw₁ : 1 ≤ (w:ℝ) := by exact_mod_cast (by omega : 1 ≤ w)
    have hw₂ : (w:ℝ) ≤ (w:ℝ)^2 := le_self_pow₀ hw₁ (by decide)
    have hα : 4*P*V₀ ≤ l*(w:ℝ)^2 :=
      (show 4*P*V₀ = (1/P)*(4*P^2*V₀) by field_simp).le.trans
        (mul_le_mul hl (hpV.trans hw₂) (by positivity) hl₀)
    have hsf : s ≤ (h:ℝ)*V₀ := by
      dsimp only [V₀] at hfloor PowerBound.positiveV ⊢
      generalize hn : (151000 : ℕ) = n at hfloor PowerBound.positiveV ⊢
      exact (div_le_iff₀ PowerBound.positiveV).mp hfloor
    calc
      _ ≤ 4*(P*s) := mul_le_mul_of_nonneg_left hX (by positivity)
      _ ≤ 4*(P*(h*V₀)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsf hp₀) (by positivity)
      _ = (4*P*V₀)*h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)
  have hcircle' (S : Finset Plane) (hS : S ∈ ({X,Y} : Finset (Finset Plane)))
      (a : Plane) (r : ℝ) (hr₀ : 0 < r) :
      ((S.filter fun y => dist y a = r).card:ℝ) ≤ s/(4*Direct.captureLoss R'*R'^2) := by
    have hsub : S ⊆ A := by
      rcases Finset.mem_insert.mp hS with rfl|hy
      · exact hXsub
      rcases Finset.mem_singleton.mp hy with rfl
      exact hYsub
    exact hcircle S hsub R' hr' hrp' a r hr₀
  have hangleK : 64*256^2*Direct.angleLoss R^24 ≤ K :=
    (hangle R hr hrp).trans (pmono (by decide))
  have PowerBound.positiveK : 0 < K := by
    dsimp only [K]
    generalize hn : (5500000 : ℕ) = n
    exact pow_pos hp' n
  change Progressions K w at hprog
  clear_value K V₀
  obtain ⟨U,hU,hUcard,hUa⟩ := angular_exceptions X Y (X ×ˢ Y) I true (K:=K) hp₁ (hscale R hr hrp)
    hI hX hY (by rfl) (hcircle Y hYsub R hr hrp) hk
    hangleK hw hprog
    (by linarith only [hwK,pow_nonneg (show 0 ≤ K by linarith) 4]) hpopAngle
    hA hXsub (le_trans (by linarith only [hM]) hwP₂) g hlw (by positivity) hB hBw na
  have hDX : 64*256^2*Direct.angleLoss R'^24 ≤ (D:ℝ) := (hangle R' hr' hrp').trans (Nat.le_ceil _)
  obtain ⟨V,hV,hVcard,hVl⟩ := level_exceptions X Y (X ×ˢ Y) I
    (h:=h) (L:=L) (D:=D) (Q:=Q) (K:=K) (M:=P) (V:=V₀)
    hp₁ (hscale R' hr' hrp') hI hX hY (by rfl) hcircle' hh hh₀ hDX hlarge
    (by exact_mod_cast hX.trans hQreal) (by exact_mod_cast hY.trans hQreal)
    hA hXsub hin PowerBound.positiveK hp' PowerBound.positiveV hl₀ hround hM hfloor PowerBound.smallProduct w (by omega)
    (Or.inr ⟨hprog,hwK⟩) hwK₃ hwP₂ hang hcharge g nl
  exact ⟨U,V,hU,hV,hUcard,hVcard,hUa,hVl⟩
end Diameter100.LocalList
namespace Diameter100.LocalList
open scoped Classical Pointwise
open Diameter100.Dyadic Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem swap_filter_card (X Y : Finset Plane) (U : Finset Label) :
    ((X ×ˢ Y).filter fun r => r.swap ∈ U).card ≤ U.card := by
  apply Finset.card_le_card_of_injOn Prod.swap
  · intro r hr
    exact (Finset.mem_filter.mp hr).2
  · exact Prod.swap_injective.injOn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_exceptions_of_progressions
    (A X Y : Finset Plane) (hA : Maximal A) (hXsub : X ⊆ A) (hYsub : Y ⊆ A)
    {P s l₁ l₂ B : ℝ} (hP : 2 ≤ P) (hs : P^20000000 ≤ s) (hl₁ : 1/P ≤ l₁) (hl₂ : 1/P ≤ l₂)
    (hB : 0 ≤ B) (hBP : B ≤ P) (hM : density A ≤ P) (hX : (X.card:ℝ) ≤ P*s) (hY : (Y.card:ℝ) ≤ P*s)
    {cx cy : Plane} (hinX : ∀ x ∈ X, dist x cx ≤ s) (hinY : ∀ y ∈ Y, dist y cy ≤ s)
    (I : Finset Motion) (hI : (I.card:ℝ) ≤ P*s)
    {K₀ : ℕ} (hconic : Contacts.ConicCap A K₀) (hcap : (K₀:ℝ) ≤ s/P^600)
    (w : ℕ) (hw : 2048 ≤ w) (hwP : P^50000000 ≤ (w:ℝ))
    (hprog : Progressions (P^5500000) w) (g h : Shift) (na nl : ℕ) :
    ∃ U₁ U₂ V₁ V₂ : Finset Label,
      P*U₁.card < s^2 ∧ P*U₂.card < s^2 ∧ P*V₁.card < s^2 ∧ P*V₂.card < s^2 ∧
      (∀ t ∈ X ×ˢ Y, t ∉ U₁ → t ∉ U₂ → (∃ f ∈ I, Carries true f t) →
        AngularGood X g w na l₁ (2*l₁) B t.1 ∧ AngularGood Y h w na l₂ (2*l₂) B t.2) ∧
      (∀ t ∈ X ×ˢ Y, t ∉ V₁ → t ∉ V₂ →
        (∃ f ∈ I, ∃ d ∈ I, Carries true f t ∧ Carries true d t ∧ f.1 ≠ d.1 ∧ (f.1:ℂ) ≠ -(d.1:ℂ)) →
        LevelsGood X g w nl l₁ t.1 ∧ LevelsGood Y h w nl l₂ t.2) := by
  obtain ⟨U₁,V₁,_,_,hu₁,hv₁,ha₁,hlv₁⟩ := coordinate_exceptions_of_progressions A X Y hA hXsub hYsub
    hP hs hl₁ hB hBP hM hX hY hinX I hI hconic hcap w hw hwP hprog g na nl
  let I' := I.image reverseMotion
  have hI' : (I'.card:ℝ) ≤ P*s := (Nat.cast_le.mpr Finset.card_image_le).trans hI
  obtain ⟨U,V,_,_,hu,hv,ha₂,hlv₂⟩ := coordinate_exceptions_of_progressions A Y X hA hYsub hXsub
    hP hs hl₂ hB hBP hM hY hX hinY I' hI' hconic hcap w hw hwP hprog h na nl
  let U₂ := (X ×ˢ Y).filter fun r => r.swap ∈ U
  let V₂ := (X ×ˢ Y).filter fun r => r.swap ∈ V
  have hU : (U₂.card:ℝ) ≤ U.card := Nat.cast_le.mpr (swap_filter_card X Y U)
  have hV : (V₂.card:ℝ) ≤ V.card := Nat.cast_le.mpr (swap_filter_card X Y V)
  have hp₀ : 0 ≤ P := by linarith
  refine ⟨U₁,U₂,V₁,V₂,hu₁,(mul_le_mul_of_nonneg_left hU hp₀).trans_lt hu,
    hv₁,(mul_le_mul_of_nonneg_left hV hp₀).trans_lt hv,?_,?_⟩
  · intro t ht ht₁ ht₂ hc
    refine ⟨ha₁ t ht ht₁ hc,ha₂ t.swap ?_ ?_ ?_⟩
    · obtain ⟨hxt,hyt⟩ := Finset.mem_product.mp ht
      exact Finset.mem_product.mpr ⟨hyt,hxt⟩
    · exact fun hh => ht₂ (Finset.mem_filter.mpr ⟨ht,hh⟩)
    obtain ⟨f,hf,hc⟩ := hc
    exact ⟨reverseMotion f,Finset.mem_image_of_mem _ hf,carries_reverse hc⟩
  intro t ht ht₁ ht₂ hc
  refine ⟨hlv₁ t ht ht₁ hc,hlv₂ t.swap ?_ ?_ ?_⟩
  · obtain ⟨hxt,hyt⟩ := Finset.mem_product.mp ht
    exact Finset.mem_product.mpr ⟨hyt,hxt⟩
  · exact fun hh => ht₂ (Finset.mem_filter.mpr ⟨ht,hh⟩)
  obtain ⟨f,hf,d,hd,hcf,hcd,hn,hne⟩ := hc
  exact ⟨reverseMotion f,Finset.mem_image_of_mem _ hf,reverseMotion d,Finset.mem_image_of_mem _ hd,
    carries_reverse hcf,carries_reverse hcd,hn,hne⟩
end Diameter100.LocalList
namespace Diameter100.Dyadic
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_has_disk {A X : Finset Plane} {g : Shift} {i : ℕ} (hX : X ∈ cells A g i) :
    ∃ c : Plane, ∀ x ∈ X, dist x c ≤ (2:ℝ)^i := by
  obtain ⟨a,_,rfl⟩ := mem_cells.mp hX
  refine ⟨center g i (address g i a),?_⟩
  intro x hx
  have ha : address g i x = address g i a := (Finset.mem_filter.mp hx).2
  simpa only [ha] using in_disk g i x
end Diameter100.Dyadic
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic Scales LocalList Directions
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_coordinate_exceptions (A : Finset Plane) (hA : Maximal A)
    {t : GridTag} (ht : t ∈ gridTags A (graphLevels A)) (g h : Shift)
    {P l₁ l₂ B : ℝ} (hP : 2 ≤ P) (hs : P^20000000 ≤ (2:ℝ)^t.1) (hl₁ : 1/P ≤ l₁) (hl₂ : 1/P ≤ l₂)
    (hB : 0 ≤ B) (hBP : B ≤ P) (hM : density A ≤ P)
    (hX : (t.2.2.1.card:ℝ) ≤ P*(2:ℝ)^t.1) (hY : (t.2.2.2.card:ℝ) ≤ P*(2:ℝ)^t.1)
    (I : Finset Motion) (hI : (I.card:ℝ) ≤ P*(2:ℝ)^t.1)
    {K : ℕ} (hconic : Contacts.ConicCap A K) (hcap : (K:ℝ) ≤ (2:ℝ)^t.1/P^600)
    (w : ℕ) (hw : 2048 ≤ w) (hwP : P^50000000 ≤ (w:ℝ)) (hprog : Progressions (P^5500000) w)
    (j : ℕ) (W₀ : Finset Label) (hW₀ : (W₀.card:ℝ) ≤ (gridLabels t).card/(40*(2:ℝ)^j))
    (hbudget : ((2:ℝ)^t.1)^2/P ≤ (gridLabels t).card/(40*(2:ℝ)^j)) :
    ∃ W : Finset Label, W₀ ⊆ W ∧ 8*(2^j*W.card) ≤ (gridLabels t).card ∧
      (∀ r ∈ gridLabels t, r ∉ W → (∃ f ∈ I, Carries true f r) →
        AngularGood t.2.2.1 g w (t.1-depthStride w) l₁ (2*l₁) B r.1 ∧
        AngularGood t.2.2.2 h w (t.1-depthStride w) l₂ (2*l₂) B r.2) ∧
      (∀ r ∈ gridLabels t, r ∉ W →
        (∃ f ∈ I, ∃ d ∈ I, Carries true f r ∧ Carries true d r ∧ f.1 ≠ d.1 ∧ (f.1:ℂ) ≠ -(d.1:ℂ)) →
        LevelsGood t.2.2.1 g w t.1 l₁ r.1 ∧ LevelsGood t.2.2.2 h w t.1 l₂ r.2) := by
  obtain ⟨_,hXt,hYt⟩ := mem_gridTags.mp ht
  obtain ⟨cx,hcx⟩ := cell_has_disk hXt
  obtain ⟨cy,hcy⟩ := cell_has_disk hYt
  obtain ⟨U₁,U₂,V₁,V₂,hu₁,hu₂,hv₁,hv₂,ha,hl⟩ := pair_exceptions_of_progressions A t.2.2.1 t.2.2.2
    hA (cell_sub hXt) (cell_sub hYt) hP hs hl₁ hl₂ hB hBP hM hX hY hcx hcy I hI hconic hcap w hw hwP hprog
    g h (t.1-depthStride w) t.1
  let W : Fin 5 → Finset Label := ![W₀,U₁,U₂,V₁,V₂]
  let T := (Finset.univ : Finset (Fin 5)).biUnion W
  have hbound (s : Finset Label) (hs' : P*s.card < ((2:ℝ)^t.1)^2) :
      (s.card:ℝ) ≤ (gridLabels t).card/(40*(2:ℝ)^j) :=
    ((le_div_iff₀ (by linarith : 0 < P)).mpr (by rw [mul_comm]; exact hs'.le)).trans hbudget
  have hf (k : Fin 5) : ((W k).card:ℝ) ≤ (gridLabels t).card/(40*(2:ℝ)^j) := by
    fin_cases k
    · exact hW₀
    · exact hbound U₁ hu₁
    · exact hbound U₂ hu₂
    · exact hbound V₁ hv₁
    · exact hbound V₂ hv₂
  have hsub (k : Fin 5) : W k ⊆ T := fun r hr => Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,hr⟩
  refine ⟨T,hsub 0,local_list_exception_budget (gridLabels t) j W hf,?_,?_⟩
  · intro r hr hn
    exact ha r hr (fun h => hn (hsub 1 h)) (fun h => hn (hsub 2 h))
  intro r hr hn
  exact hl r hr (fun h => hn (hsub 3 h)) (fun h => hn (hsub 4 h))
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic LocalList Directions Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_halve_of_quantitative_bounds {C : ℕ} (hC : Klein.RegularIncidence C) :
    ∃ P₀ : ℕ, ∀ (p K : ℕ), P₀ ≤ 2^p → 0 < p →
    ∀ (A : Finset Plane), Separated A → Maximal A → Contacts.ConicCap A K →
    ∀ (E : Circle → Finset Link) {H : ℝ}, 0 ≤ H → H ≤ (2:ℝ)^p →
    (∀ z, Network (A ×ˢ A) z H (E z)) → 4*density A ≤ (2:ℝ)^p →
    ∀ (J : Finset GridTag), J ⊆ gridTags A (graphLevels A) →
    ∀ (g h : Shift), (∀ t ∈ J, t.2.1 = (g,h)) →
    ∀ (F : GridTag → Circle → Finset Link), (∀ t ∈ J, ∀ z, F t z ⊆ gridPart A E t z) →
    ∀ (j N : ℕ), CellSparse J gridLabels F j → (∀ t ∈ J, t.1 ≤ N) →
    ∀ (l₁ l₂ : ℝ),
    let R := (2:ℝ)^p
    let P := R^16504
    let σ := (1/2:ℝ)^j
    let d := Real.sqrt (l₁*l₂)
    1/R ≤ l₁ → 1/R ≤ l₂ → 40*(2:ℝ)^j ≤ R → 1/R < d*σ →
    (∀ t ∈ J, l₁*(2:ℝ)^t.1 ≤ t.2.2.1.card ∧ (t.2.2.1.card:ℝ) ≤ (2*l₁)*(2:ℝ)^t.1 ∧
      l₂*(2:ℝ)^t.1 ≤ t.2.2.2.card ∧ (t.2.2.2.card:ℝ) ≤ (2*l₂)*(2:ℝ)^t.1) →
    ∀ w : ℕ, 2048 ≤ w → P^50000000 ≤ (w:ℝ) → Progressions (P^5500000) w →
    (∀ t ∈ J, P^20000000 ≤ (2:ℝ)^t.1 ∧ (K:ℝ)*P^600 ≤ (2:ℝ)^t.1 ∧ 8*(w:ℝ)^3 < (2:ℝ)^t.1) →
    ∃ G : GridTag → Circle → Finset Link, (∀ t z, G t z ⊆ F t z) ∧
      CellSparse J gridLabels G (j+1) ∧
      familyWeight J F ≤ familyWeight J G+(A.card:ℝ)^2*d*Real.sqrt (Real.sqrt σ)*
        (8+24*(6000000*(1+Real.log w)^2)+(20*(8*(C:ℝ)+7))*(4*(4096*p:ℕ)+8*scaleLimit w)) := by
  classical
  obtain ⟨P₀,hlist⟩ := grid_local_lists hC.balanced
  refine ⟨P₀,?_⟩
  intro p K hP₀ hp A hsep hA hconic E H hH hHR hE hM J hJ g h hpair F hF j N hsp hN l₁ l₂
    R P σ d hl₁ hl₂ hσR hδ hcell w hw hwP hprog hlong
  have hPdef : P = R^16504 := rfl
  clear_value P
  have hR : (2:ℝ) ≤ R := by
    simpa only [R,pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ p by omega)
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ : 0 < R := by linarith
  have hσ₀ : 0 < σ := by dsimp only [σ]; positivity
  have hσ₁ : σ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hd : 0 < d := Real.sqrt_pos.mpr
    (mul_pos ((one_div_pos.mpr hR₀).trans_le hl₁) ((one_div_pos.mpr hR₀).trans_le hl₂))
  have hd₂ : d^2 = l₁*l₂ := Real.sq_sqrt (mul_nonneg ((by positivity : 0 ≤ 1/R).trans hl₁) ((by positivity : 0 ≤ 1/R).trans hl₂))
  have hpR {a b : ℕ} (hle : a ≤ b) : R^a ≤ R^b := pow_le_pow_right₀ hR₁ hle
  have hRP : R ≤ P := by
    rw [hPdef]
    exact le_self_pow₀ hR₁ (by decide : (16504 : ℕ) ≠ 0)
  have hP : 2 ≤ P := hR.trans hRP
  have hP₁ : 1 ≤ P := le_trans (a := (1 : ℝ)) (b := 2) (c := P) (by norm_num) hP
  have hP₀' : 0 < P := lt_of_lt_of_le (a := (0 : ℝ)) (b := 1) (c := P) zero_lt_one hP₁
  have hpP {a b : ℕ} (hle : a ≤ b) : P^a ≤ P^b := pow_le_pow_right₀ hP₁ hle
  have hRwide (t : GridTag) (ht : t ∈ J) : R ≤ (2:ℝ)^t.1 :=
    hRP.trans (((le_self_pow₀ hP₁ (by decide : 20000000 ≠ 0))).trans (hlong t ht).1)
  have hKwide (t : GridTag) (ht : t ∈ J) : (K:ℝ) ≤ (2:ℝ)^t.1 :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hP₁)).trans (hlong t ht).2.1
  have hpop (t : GridTag) (ht : t ∈ J) : d^2*((2:ℝ)^t.1)^2 ≤ (gridLabels t).card := by
    obtain ⟨h₁,_,h₂,_⟩ := hcell t ht
    have hnon : 0 ≤ l₂*(2:ℝ)^t.1 := mul_nonneg ((by positivity : 0 ≤ 1/R).trans hl₂) (by positivity)
    simp only [gridLabels,Finset.card_product,Nat.cast_mul]
    rw [hd₂, pow_two]
    calc
      _ = (l₁*(2:ℝ)^t.1)*(l₂*(2:ℝ)^t.1) := by ring
      _ ≤ _ := mul_le_mul h₁ h₂ hnon (Nat.cast_nonneg _)
  have hin (t : GridTag) (ht : t ∈ J) : 12*p ≤ t.1 := by
    have h₁ : R^12 ≤ P^20000000 :=
      ((hpR (a:=12) (b:=16504) (by decide)).trans_eq hPdef.symm).trans
        (le_self_pow₀ hP₁ (by decide : (20000000 : ℕ) ≠ 0))
    have h₂ : (2:ℝ)^(12*p) ≤ (2:ℝ)^t.1 := by
      dsimp only [R] at h₁
      rw [Nat.mul_comm 12,pow_mul]
      exact h₁.trans (hlong t ht).1
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h₂
  have hcuts (t : GridTag) (ht : t ∈ J) := grid_list_cutoffs hd hσ₀ hσ₁ hδ t (hin t ht) (hpop t ht)
  have hkR (t : GridTag) (ht : t ∈ J) : K ≤ (2:ℕ)^p*2^t.1 := by
    have hr : (K:ℝ) ≤ R*(2:ℝ)^t.1 := (hKwide t ht).trans
      (le_mul_of_one_le_left (by positivity : 0 ≤ (2:ℝ)^t.1) hR₁)
    dsimp only [R] at hr
    exact_mod_cast hr
  obtain ⟨I,W₀,hI₀,hnear⟩ := hlist p K hP₀ A hsep hA hconic E hH hHR hE hM J hJ g h hpair
    (fun t ht => ⟨hin t ht,hkR t ht,(hcuts t ht).1⟩)
  have hRσ : 1/R ≤ σ := by
    have h₁ : (2:ℝ)^j ≤ R := (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 40)).trans hσR
    dsimp only [σ]
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) h₁
  have hroot : σ ≤ Real.sqrt σ := by
    have hs := Real.sq_sqrt hσ₀.le
    have h₁ : Real.sqrt σ ≤ 1 := by simpa using Real.sqrt_le_sqrt hσ₁
    nlinarith only [hs,mul_nonneg (Real.sqrt_nonneg σ) (sub_nonneg.mpr h₁)]
  have hRδ : 1/R ≤ d*Real.sqrt σ := hδ.le.trans (mul_le_mul_of_nonneg_left hroot hd.le)
  have hRdiv : 1/R ≤ d := hδ.le.trans (mul_le_of_le_one_right hd.le hσ₁)
  have hRd : 1 ≤ R^2*d^2 := by
    have h₁ : 1 ≤ d*R := (div_le_iff₀ hR₀).mp hRdiv
    simpa only [one_pow,mul_pow,mul_comm] using pow_le_pow_left₀ (by norm_num) h₁ 2
  have hPmass : 40*(2:ℝ)^j ≤ P*d^2 := calc
    _ ≤ R := hσR
    _ ≤ R*(R^2*d^2) := le_mul_of_one_le_right hR₀.le hRd
    _ = R^3*d^2 := by ring
    _ ≤ _ := by
      rw [hPdef]
      exact mul_le_mul_of_nonneg_right (hpR (by decide : 3 ≤ 16504)) (sq_nonneg _)
  have hbudget (t : GridTag) (ht : t ∈ J) :
      ((2:ℝ)^t.1)^2/P ≤ (gridLabels t).card/(40*(2:ℝ)^j) := by
    apply (div_le_div_iff₀ hP₀' (by positivity)).mpr
    calc
      _ ≤ ((2:ℝ)^t.1)^2*(P*d^2) := mul_le_mul_of_nonneg_left hPmass (by positivity)
      _ = (d^2*((2:ℝ)^t.1)^2)*P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hpop t ht) hP₀'.le
  let B := R^2
  have hBR : B ≤ P := by
    rw [hPdef]
    exact hpR (by decide : 2 ≤ 16504)
  have hHB : H ≤ Real.sqrt σ*B := hHR.trans (calc
    R = (1/R)*B := by dsimp only [B]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hRσ.trans hroot) (by positivity))
  have hl (x : ℝ) (hx : 1/R ≤ x) : 1/P ≤ x :=
    (one_div_le_one_div_of_le hR₀ hRP).trans hx
  have hcap (t : GridTag) (ht : t ∈ J) : (K:ℝ) ≤ (2:ℝ)^t.1/P^600 :=
    (le_div_iff₀ (by positivity)).mpr (hlong t ht).2.1
  have hXpop (t : GridTag) (ht : t ∈ J) :
      (t.2.2.1.card:ℝ) ≤ P*(2:ℝ)^t.1 ∧ (t.2.2.2.card:ℝ) ≤ P*(2:ℝ)^t.1 := by
    obtain ⟨_,hX,hY⟩ := mem_gridTags.mp (hJ ht)
    have hD : 2*density A ≤ P := by
      have hnon := density_nonneg A
      linarith only [hM,hnon,hRP]
    exact ⟨(cell_population hA hX).trans (mul_le_mul_of_nonneg_right hD (by positivity)),
      (cell_population hA hY).trans (mul_le_mul_of_nonneg_right hD (by positivity))⟩
  have hIL (t : GridTag) (ht : t ∈ J) : ((I t).card:ℝ) ≤ R^16500*(2:ℝ)^t.1 := by
    dsimp only [R]
    exact_mod_cast (hI₀ t ht).1
  have hone (t : GridTag) (ht : t ∈ J) :=
    grid_coordinate_exceptions A hA (hJ ht) g h hP (hlong t ht).1 (hl _ hl₁) (hl _ hl₂)
      (by positivity : 0 ≤ B) hBR (by linarith only [hM,hRP,density_nonneg A])
      (hXpop t ht).1 (hXpop t ht).2 (I t)
      ((hIL t ht).trans (mul_le_mul_of_nonneg_right
        (by rw [hPdef]; exact hpR (by decide : 16500 ≤ 16504)) (by positivity)))
      hconic (hcap t ht) w hw hwP hprog j (W₀ t)
      ((hI₀ t ht).2.2.1.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hσR))
      (hbudget t ht)
  choose! W hW₀ hW ha hlv using hone
  have hPmass' : R ≤ P^600 := hRP.trans (le_self_pow₀ hP₁ (by decide))
  have hKcell (t : GridTag) (ht : t ∈ J) :
      1 ≤ 2*d*Real.sqrt σ*(2:ℝ)^t.1 ∧ (K:ℝ) ≤ 2*d*Real.sqrt σ*(2:ℝ)^t.1 := by
    have h₁ : 1 ≤ (1/R)*(2:ℝ)^t.1 := by
      rw [one_div_mul_eq_div,le_div_iff₀ hR₀,one_mul]
      exact hRwide t ht
    have h₂ : (1/R)*(2:ℝ)^t.1 ≤ 2*d*Real.sqrt σ*(2:ℝ)^t.1 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hRδ.trans (by nlinarith only [mul_nonneg hd.le (Real.sqrt_nonneg σ)])
    refine ⟨h₁.trans h₂,(hcap t ht).trans ?_⟩
    exact (div_le_div_of_nonneg_left (by positivity) hR₀ hPmass').trans
      (by simpa only [one_div_mul_eq_div] using h₂)
  exact grid_halve_from_lists hC A hsep hconic E hH (by positivity : 0 ≤ B)
    ((one_div_pos.mpr hR₀).trans_le hl₁) ((one_div_pos.mpr hR₀).trans_le hl₂)
    hE J hJ F hF j hsp g h hpair w N p hN I W hW
    (fun t ht => ⟨depthStride_lt_of_scale (by omega) (hlong t ht).2.2,hcell t ht⟩)
    ha hlv hnear hHB
    (fun t ht r hr hn => ((hI₀ t ht).2.2.2 r hr (fun hw' => hn (hW₀ t ht hw'))).trans_lt hδ)
    hKcell (fun t ht => (hcuts t ht).2)
end Diameter100.Iteration
namespace Diameter100.Iteration
open Filter Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_log_power_le {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    ∀ᶠ n : ℝ in atTop, (1+Real.log n)^d ≤ n^ε := by
  have h := (isLittleO_log_rpow_rpow_atTop ((2*d:ℕ):ℝ) hε).def (by norm_num : (0:ℝ) < 1)
  filter_upwards [h,Real.tendsto_log_atTop.eventually_ge_atTop 2,eventually_ge_atTop (1:ℝ)] with n h hlog hn
  have h₀ : 0 ≤ Real.log n := by linarith
  have hs : 1+Real.log n ≤ Real.log n ^ 2 := by nlinarith only [hlog,sq_nonneg (Real.log n-2)]
  calc
    _ ≤ (Real.log n^2)^d := pow_le_pow_left₀ (by positivity) hs d
    _ = Real.log n ^ ((2*d:ℕ):ℝ) := by rw [Real.rpow_natCast,pow_mul]
    _ ≤ _ := by simpa only [Real.norm_of_nonneg (Real.rpow_nonneg h₀ _),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hn) _),one_mul] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_grid_cost_window {A₀ : ℝ} (hA₀ : 1 ≤ A₀) (u B : ℕ) :
    ∀ᶠ n : ℝ in atTop,
      let L := 1+Real.log n
      ∀ {P K s : ℝ}, 1 ≤ P → P ≤ L^u → 0 ≤ K → K ≤ n^(19/20:ℝ) → n/L^B ≤ s →
        L^8 ≤ s ∧ K*L^8 ≤ s ∧ P^20000000 ≤ s ∧ K*P^600 ≤ s ∧
          8*Real.exp (3*(A₀*(1+Real.log P)^8)) < s := by
  let ε : ℝ := 1/100
  have hε : 0 < ε := by norm_num [ε]
  let q := u*20000000+B+8
  have hA₀' : 0 < 16+3*A₀ := by linarith
  filter_upwards [eventually_log_power_le hε q,
    eventually_quasipolynomial_uniform hA₀' hε (2*u) 8,
    Real.tendsto_log_atTop.eventually_ge_atTop 2,eventually_ge_atTop (1:ℝ)] with n hq hprog hl hn
  let L := 1+Real.log n
  change ∀ {P K s : ℝ}, 1 ≤ P → P ≤ L^u → 0 ≤ K → K ≤ n^(19/20:ℝ) → n/L^B ≤ s → _
  intro P K s hP hPu hK hKn hs
  have hL : 1 ≤ L := by dsimp only [L]; linarith
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hLp : ∀ {d : ℕ}, d ≤ q → L^d ≤ n^ε := fun hd => (pow_le_pow_right₀ hL hd).trans hq
  have hsmall : ∀ {a b : ℝ}, a+b ≤ 1 → n^a*n^b ≤ n := by
    intro a b hab
    calc
      _ = n^(a+b) := (Real.rpow_add hn₀ _ _).symm
      _ ≤ n^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn hab
      _ = n := Real.rpow_one n
  have hto : ∀ {x : ℝ}, x*L^B ≤ n → x ≤ s := fun h =>
    ((le_div_iff₀ (by positivity : 0 < L^B)).mpr h).trans hs
  have hL8 : L^8*L^B ≤ n^ε := by
    rw [← pow_add]
    exact hLp (by dsimp only [q]; omega)
  have hP200 : P^20000000*L^B ≤ n^ε := calc
    _ ≤ (L^u)^20000000*L^B := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hPu _) (by positivity)
    _ = L^(u*20000000+B) := by rw [← pow_mul,← pow_add]
    _ ≤ _ := hLp (by dsimp only [q]; omega)
  have hP600 : P^600*L^B ≤ n^ε :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP (by decide)) (by positivity)).trans hP200
  have hbound {x : ℝ} (hx : 0 ≤ x) (hb : x*L^B ≤ n^ε) : K*x ≤ s := by
    apply hto
    rw [mul_assoc]
    exact (mul_le_mul hKn hb (mul_nonneg hx (by positivity)) (by positivity)).trans
      (hsmall (show (19/20:ℝ)+ε ≤ 1 by norm_num [ε]))
  have hnε : n^ε ≤ n := (Real.rpow_le_rpow_of_exponent_le hn
    (show ε ≤ (1:ℝ) by norm_num [ε])).trans_eq (Real.rpow_one n)
  refine ⟨hto (hL8.trans hnε),hbound (by positivity) hL8,hto (hP200.trans hnε),
    hbound (by positivity) hP600,?_⟩
  let W := Real.exp (3*(A₀*(1+Real.log P)^8))
  have hW : 0 < W := Real.exp_pos _
  have hp' : P ≤ (Real.log n)^(2*u) := calc
    _ ≤ L^u := hPu
    _ ≤ (Real.log n^2)^u := pow_le_pow_left₀ (by positivity) (by dsimp only [L]; nlinarith only [hl,sq_nonneg (Real.log n-2)]) _
    _ = _ := by rw [pow_mul]
  have hlogP : 1 ≤ 1+Real.log P := le_add_of_nonneg_right (Real.log_nonneg hP)
  have hlog : Real.log (16*W) ≤ (16+3*A₀)*(1+Real.log P)^8 := by
    rw [Real.log_mul (by norm_num) hW.ne',show Real.log W = 3*(A₀*(1+Real.log P)^8) by dsimp only [W]; rw [Real.log_exp]]
    have h16 : Real.log 16 ≤ 16 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
    have h₁ : 1 ≤ (1+Real.log P)^8 := one_le_pow₀ hlogP
    nlinarith only [h16,h₁]
  have hW' : 16*W ≤ n^ε := hprog hP (by positivity) hp' hlog
  have hLB : L^B ≤ n^ε := hLp (by dsimp only [q]; omega)
  have hle : 16*W ≤ s := hto ((mul_le_mul hW' hLB (by positivity) (by positivity)).trans
    (hsmall (show ε+ε ≤ 1 by norm_num [ε])))
  exact (show 8*W < 16*W by linarith).trans_le hle
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem density_bin_indices_of_population {A : Finset Plane} (hA : Maximal A)
    {E : Circle → Finset Link} {G : Finset GridTag} {J : Finset ℕ} (hG : G ⊆ gridTags A J)
    {i k : ℕ} {t : GridTag} (ht : t ∈ (densityGridBin A E G i k).cells)
    {L : ℝ} (hL : 1 ≤ L) (hM : 4*density A ≤ L^4)
    (hpop : (2:ℝ)^t.1/L^8 ≤ ((min t.2.2.1.card t.2.2.2.card : ℕ):ℝ)) :
    let d := Real.sqrt (((2*density A)*(1/2:ℝ)^i)*((2*density A)*(1/2:ℝ)^k))
    (2:ℝ)^i ≤ L^12 ∧ (2:ℝ)^k ≤ L^12 ∧ 1/L^8 ≤ 2*d := by
  intro d
  let s := (2:ℝ)^t.1
  let l₁ := (2*density A)*(1/2:ℝ)^i
  let l₂ := (2*density A)*(1/2:ℝ)^k
  have hs : 0 < s := by positivity
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hL₈ : 0 < L^8 := by positivity
  have ha : s/L^8 ≤ (t.2.2.1.card:ℝ) := hpop.trans (Nat.cast_le.mpr (min_le_left _ _))
  have hb : s/L^8 ≤ (t.2.2.2.card:ℝ) := hpop.trans (Nat.cast_le.mpr (min_le_right _ _))
  obtain ⟨_,hx,_,hy⟩ := densityGridBin_sides hA hG ht
  have h₁ : 1/L^8 ≤ 2*l₁ := le_of_mul_le_mul_right
    (by rw [div_mul_eq_mul_div,one_mul]; exact ha.trans hx.le) hs
  have h₂ : 1/L^8 ≤ 2*l₂ := le_of_mul_le_mul_right
    (by rw [div_mul_eq_mul_div,one_mul]; exact hb.trans hy.le) hs
  have hpow (a : ℕ) (hl : 1/L^8 ≤ 2*((2*density A)*(1/2:ℝ)^a)) : (2:ℝ)^a ≤ L^12 := by
    rw [div_pow,one_pow,← mul_assoc,mul_one_div] at hl
    have hp : 0 < (2:ℝ)^a := by positivity
    have h := (le_div_iff₀ hp).mp hl
    calc
      _ = (1/(L^8))*2^a*L^8 := by field_simp
      _ ≤ (2*(2*density A))*L^8 := mul_le_mul_of_nonneg_right h hL₈.le
      _ ≤ L^4*L^8 := mul_le_mul_of_nonneg_right (by linarith only [hM]) hL₈.le
      _ = _ := by rw [← pow_add]
  have hpos : 0 ≤ 1/(2*L^8) := by positivity
  have hl₁ : 1/(2*L^8) ≤ l₁ := by
    have hh : (1/L^8)/2 ≤ l₁ := (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      (by linarith only [h₁])
    simpa only [div_div,mul_comm (L^8)] using hh
  have hl₂ : 1/(2*L^8) ≤ l₂ := by
    have hh : (1/L^8)/2 ≤ l₂ := (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      (by linarith only [h₂])
    simpa only [div_div,mul_comm (L^8)] using hh
  have hd : 1/(2*L^8) ≤ d := by
    calc
      _ = Real.sqrt ((1/(2*L^8))^2) := (Real.sqrt_sq hpos).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [pow_two]; exact mul_le_mul hl₁ hl₂ hpos (hpos.trans hl₁))
  exact ⟨hpow i h₁,hpow k h₂,(show 1/L^8 = 2*(1/(2*L^8)) by field_simp).le.trans
    (mul_le_mul_of_nonneg_left hd (by norm_num))⟩
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def shortGridLevels (A : Finset Plane) (B : ℕ) : Finset ℕ :=
  (graphLevels A).filter fun i => (2:ℝ)^i < (A.card:ℝ)/(1+Real.log A.card)^B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ShortGridEnergy (B : ℕ) : Prop :=
  ∃ (C M₀ : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ (A : Finset Plane), Separated A → Maximal A →
    M₀ ≤ density A → ∀ g : Shift,
    (∑ i ∈ shortGridLevels A B, energy A g i) ≤
      C*(A.card:ℝ)*density A*(Real.log (100+density A))^k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_family_weight_eq_sum (A : Finset Plane) (E : Circle → Finset Link)
    (hE : ∀ z, Ready (A ×ˢ A) z (E z)) (J : Finset GridTag) (hJ : J ⊆ gridTags A (graphLevels A)) :
    familyWeight J (gridPart A E) = ∑ t ∈ J, weight (gridPart A E t) := by
  classical
  let f := fun t z => ((gridPart A E t z).card:ℝ)
  have hbd (t : GridTag) : Bnd (f t) := Bnd.count (fun z =>
    (gridPart_sub A E t z).trans (hE z).1.sub)
  change angleMean.val (fun z => ((J.biUnion fun t => gridPart A E t z).card:ℝ)) =
    ∑ t ∈ J, angleMean.val (f t)
  rw [← angleMean.sum J f (fun t _ => hbd t)]
  congr 1
  funext z
  have hd : (J : Set GridTag).PairwiseDisjoint (fun t => gridPart A E t z) := by
    intro t ht u hu hne
    exact gridPart_disjoint A E z (hJ ht) (hJ hu) hne
  change ((J.biUnion fun t => gridPart A E t z).card:ℝ) = ∑ t ∈ J, ((gridPart A E t z).card:ℝ)
  exact_mod_cast Finset.card_biUnion hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_grid_weight_of_energy (B : ℕ) (h : ShortGridEnergy B) :
    ∃ (C M₀ : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ (A : Finset Plane), Separated A → Maximal A →
    M₀ ≤ density A → ∀ (E : Circle → Finset Link), (∀ z, Ready (A ×ˢ A) z (E z)) →
    (∑ t ∈ (gridTags A (graphLevels A)).filter (fun t => t.1 ∈ shortGridLevels A B),
      weight (gridPart A E t)) ≤ C*(A.card:ℝ)^2*density A*(Real.log (100+density A))^k := by
  classical
  obtain ⟨C,M₀,k,hC,hpop⟩ := h
  obtain ⟨D,hD,hgraph⟩ := graph_square_energy
  refine ⟨4*D*C,M₀,k,by positivity,?_⟩
  intro A hs hm hM E hE
  let J := shortGridLevels A B
  let U := (gridTags A (graphLevels A)).filter fun t => t.1 ∈ J
  let F := fun z => U.biUnion fun t => gridPart A E t z
  have hF (z : Circle) : F z ⊆ E z := by
    intro e he
    obtain ⟨t,_,he⟩ := Finset.mem_biUnion.mp he
    exact gridPart_sub A E t z he
  have hband (z : Circle) (e : Link) (he : e ∈ F z) :
      ∃ i ∈ J, (2:ℝ)^i/8 ≤ span e ∧ span e ≤ (2:ℝ)^i/4 := by
    obtain ⟨t,ht,he⟩ := Finset.mem_biUnion.mp he
    have hfit := (gridTag_spec (Finset.mem_filter.mp he).2).2
    exact ⟨t.1,(Finset.mem_filter.mp ht).2,hfit.1,hfit.2.1.le⟩
  have hsum : (∑ i ∈ J, ∑ g : Shift, energy A g i) ≤
      4*C*(A.card:ℝ)*density A*(Real.log (100+density A))^k := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hpop A hs hm hM g).trans_eq ?_
    have hn : Fintype.card Shift = 4 := by decide
    simp only [Finset.sum_const,Finset.card_univ,hn,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  change ∑ t ∈ U, weight (gridPart A E t) ≤ _
  rw [← grid_family_weight_eq_sum A E hE U (Finset.filter_subset ..)]
  have h₁ := hgraph A hs J F (fun z => MotionIncidence.ready_subset (hE z) (hF z)) hband
  exact h₁.trans ((mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ D*A.card)).trans_eq (by ring))
end Diameter100.Iteration
namespace Diameter100.Iteration
open Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem list_halving_cost_polynomial (C : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ p w : ℕ,
      Real.log w ≤ A*(1+Real.log (((2:ℝ)^p)^16504))^8 →
      8+24*(6000000*(1+Real.log w)^2)+(20*(8*(C:ℝ)+7))*(4*(4096*p:ℕ)+8*scaleLimit w) ≤
        D*(1+(p:ℝ))^16 := by
  let B : ℝ := 1+A*(16504:ℝ)^8
  let Q : ℝ := 20*(8*(C:ℝ)+7)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  let D : ℝ := 8+(24*6000000)*B^2+Q*(4*4096+(8*6400)*B^2)
  have hD : 1 ≤ D := by
    dsimp only [D]
    linarith only [mul_nonneg (by norm_num : (0:ℝ) ≤ 24*6000000) (sq_nonneg B),
      mul_nonneg hQ (by positivity : 0 ≤ 4*4096+(8*6400)*B^2)]
  refine ⟨D,hD,?_⟩
  intro p w hlog
  let x : ℝ := 1+(p:ℝ)
  have hx : 1 ≤ x := le_add_of_nonneg_right (Nat.cast_nonneg p)
  have hx₁ {n : ℕ} : 1 ≤ x^n := one_le_pow₀ hx
  have hl₂ : Real.log 2 ≤ 1 := by
    simpa only [show (2:ℝ)-1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hl₀ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hp : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
  have hlp : 1+Real.log (((2:ℝ)^p)^16504) ≤ 16504*x := by
    simp only [Real.log_pow,Nat.cast_ofNat,x]
    nlinarith only [mul_le_of_le_one_right hp hl₂]
  have hpos : 0 ≤ 1+Real.log (((2:ℝ)^p)^16504) := by
    simp only [Real.log_pow,Nat.cast_ofNat]
    positivity
  have hlog' : 1+Real.log w ≤ B*x^8 := calc
    _ ≤ 1+A*(1+Real.log (((2:ℝ)^p)^16504))^8 := add_le_add le_rfl hlog
    _ ≤ 1+A*(16504*x)^8 := add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hlp 8)
      (by linarith))
    _ ≤ x^8+A*(16504*x)^8 := add_le_add hx₁ le_rfl
    _ = _ := by dsimp only [B]; rw [mul_pow]; ring
  have hlw : 0 ≤ Real.log w := Real.log_natCast_nonneg w
  have hlog₂w : (1+Real.log w)^2 ≤ B^2*x^16 := calc
    _ ≤ (B*x^8)^2 := pow_le_pow_left₀ (by positivity) hlog' 2
    _ = _ := by rw [mul_pow,← pow_mul]
  have hscale : scaleLimit w ≤ 6400*(1+Real.log w)^2 := by
    unfold scaleLimit
    have h₁ : 2*Real.log w+1 ≤ 2*(1+Real.log w) := by linarith
    have h₂ : 13+50*Real.log w ≤ 50*(1+Real.log w) := by linarith
    calc
      _ = 64*((2*Real.log w+1)*(13+50*Real.log w)) := by ring
      _ ≤ 64*((2*(1+Real.log w))*(50*(1+Real.log w))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by norm_num)
      _ = _ := by ring
  have hsw : (8:ℝ)*scaleLimit w ≤ (8*6400)*B^2*x^16 := by
    have h := hscale.trans (mul_le_mul_of_nonneg_left hlog₂w (by norm_num : (0:ℝ) ≤ 6400))
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)
  have hpx : (p:ℝ) ≤ x^16 := by
    have hp' : (p:ℝ) ≤ x := by dsimp only [x]; linarith
    exact hp'.trans (le_self_pow₀ hx (by decide))
  have hpb : (4:ℝ)*(4096*p:ℕ) ≤ (4*4096)*x^16 := by
    push_cast
    exact (show (4:ℝ)*(4096*(p:ℝ)) = (4*4096)*(p:ℝ) by ring).le.trans
      (mul_le_mul_of_nonneg_left hpx (by norm_num))
  change 8+24*(6000000*(1+Real.log w)^2)+Q*(4*(4096*p:ℕ)+8*scaleLimit w) ≤ D*x^16
  calc
    _ ≤ 8*x^16+24*(6000000*(B^2*x^16))+Q*((4*4096)*x^16+(8*6400)*B^2*x^16) :=
      (add_le_add) (add_le_add (le_mul_of_one_le_right (by norm_num) hx₁)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog₂w (by norm_num)) (by norm_num)))
        (mul_le_mul_of_nonneg_left (add_le_add hpb hsw) hQ)
    _ = _ := by dsimp only [D]; ring
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_halve_by_shifts (A : Finset Plane) (E : Circle → Finset Link)
    (hE : ∀ z, Ready (A ×ˢ A) z (E z)) (J : Finset GridTag) (hJ : J ⊆ gridTags A (graphLevels A))
    (F : GridTag → Circle → Finset Link) (hF : ∀ t ∈ J, ∀ z, F t z ⊆ gridPart A E t z) (j : ℕ) (b : ℝ)
    (hstep : ∀ q : Shift × Shift,
      let T := J.filter fun t => t.2.1 = q
      ∃ G : GridTag → Circle → Finset Link, (∀ t z, G t z ⊆ F t z) ∧
        CellSparse T gridLabels G (j+1) ∧ familyWeight T F ≤ familyWeight T G+b) :
    ∃ G : GridTag → Circle → Finset Link, (∀ t z, G t z ⊆ F t z) ∧
      CellSparse J gridLabels G (j+1) ∧ familyWeight J F ≤ familyWeight J G+16*b := by
  classical
  let T := fun q : Shift × Shift => J.filter fun t => t.2.1 = q
  have hsub (q : Shift × Shift) : T q ⊆ J := Finset.filter_subset ..
  choose G hG hsp hcost using hstep
  let V := fun t : GridTag => G t.2.1 t
  have hV (t : GridTag) (z : Circle) : V t z ⊆ F t z := hG t.2.1 t z
  refine ⟨V,hV,?_,?_⟩
  · intro t ht
    exact hsp t.2.1 t (Finset.mem_filter.mpr ⟨ht,rfl⟩)
  have hmass (S : Finset GridTag) (hS : S ⊆ J) (U : GridTag → Circle → Finset Link)
      (hU : ∀ t ∈ S, ∀ z, U t z ⊆ F t z) : familyWeight S U = ∑ t ∈ S, weight (U t) := by
    apply weight_disjoint_union S ((A ×ˢ A) ×ˢ (A ×ˢ A)) U
    · intro t ht z
      exact (hU t ht z).trans ((hF t (hS ht) z).trans ((gridPart_sub A E t z).trans (hE z).1.sub))
    intro z t ht u hu hne
    refine (gridPart_disjoint A E z (hJ (hS ht)) (hJ (hS hu)) hne).mono ?_ ?_
    · exact (hU t ht z).trans (hF t (hS ht) z)
    exact (hU u hu z).trans (hF u (hS hu) z)
  have hsplit (U : GridTag → Circle → Finset Link) (hU : ∀ t ∈ J, ∀ z, U t z ⊆ F t z) :
      familyWeight J U = ∑ q : Shift × Shift, familyWeight (T q) U := by
    rw [hmass J (Finset.Subset.refl _) U hU]
    simp_rw [fun q => hmass (T q) (hsub q) U (fun t ht => hU t (hsub q ht))]
    exact (Finset.sum_fiberwise_of_maps_to (t:=(Finset.univ : Finset (Shift × Shift)))
      (g:=fun t : GridTag => t.2.1) (fun _ _ => Finset.mem_univ _) _).symm
  have hlocal (q : Shift × Shift) : familyWeight (T q) (G q) = familyWeight (T q) V := by
    rw [hmass (T q) (hsub q) (G q) (fun t _ => hG q t),hmass (T q) (hsub q) V (fun t _ => hV t)]
    apply Finset.sum_congr rfl
    intro t ht
    dsimp only [V]
    rw [(Finset.mem_filter.mp ht).2]
  calc
    _ = ∑ q : Shift × Shift, familyWeight (T q) F := hsplit F (fun _ _ _ => Finset.Subset.refl _)
    _ ≤ ∑ q : Shift × Shift, (familyWeight (T q) V+b) :=
      Finset.sum_le_sum fun q _ => (hcost q).trans_eq (congrArg (·+b) (hlocal q))
    _ = _ := by
      rw [Finset.sum_add_distrib,← hsplit V (fun t _ => hV t)]
      simp [Fintype.card_prod]
end Diameter100.Iteration
namespace Diameter100.Iteration
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_list_seed {U : ℝ} (hU : 2 ≤ U) :
    ∃ c : ℕ, 0 < c ∧ U ≤ (2:ℝ)^c ∧ (2:ℝ)^c ≤ 2*U ∧ (c:ℝ) ≤ Real.logb 2 U+1 := by
  let c := ⌈Real.logb 2 U⌉₊
  have hpos : 0 < U := by linarith
  have htop : U ≤ (2:ℝ)^c := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) hpos).mp (Nat.le_ceil _)
  have hnon : 0 ≤ Real.logb 2 U := Real.logb_nonneg (by norm_num) (by linarith)
  have hc : (c:ℝ) ≤ Real.logb 2 U+1 := (Nat.ceil_lt_add_one hnon).le
  have hp : 0 < c := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,pow_zero] at htop
    linarith
  refine ⟨c,hp,htop,?_,hc⟩
  calc
    _ = (2:ℝ)^(c:ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2:ℝ)^(Real.logb 2 U+1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc
    _ = _ := by rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_logb (by norm_num) (by norm_num) hpos,
      Real.rpow_one,mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_density_parameters {M : ℝ} (hM : 1 ≤ M) {c : ℕ} (hc : 0 < c)
    (hc₀ : 40 ≤ (2:ℝ)^c) (i k j : ℕ) :
    let p := c+i+k+j
    let R := (2:ℝ)^p
    let l₁ := (2*M)*(1/2:ℝ)^i
    let l₂ := (2*M)*(1/2:ℝ)^k
    let σ := (1/2:ℝ)^j
    let d := Real.sqrt (l₁*l₂)
    0 < p ∧ (2:ℝ)^c ≤ R ∧ 40*(2:ℝ)^j ≤ R ∧ 1/R ≤ l₁ ∧ 1/R ≤ l₂ ∧ 1/R < d*σ := by
  intro p R l₁ l₂ σ d
  have hp : 0 < p := by dsimp only [p]; omega
  have hl₁ : (1/2:ℝ)^i ≤ l₁ := le_mul_of_one_le_left (by positivity) (by linarith)
  have hl₂ : (1/2:ℝ)^k ≤ l₂ := le_mul_of_one_le_left (by positivity) (by linarith)
  have hR₁ : (2:ℝ)^c ≤ R := pow_le_pow_right₀ (by norm_num) (by dsimp only [p]; omega)
  have hR₂ : 40*(2:ℝ)^j ≤ R := calc
    _ ≤ (2:ℝ)^c*2^j := mul_le_mul_of_nonneg_right hc₀ (by positivity)
    _ = (2:ℝ)^(c+j) := by rw [pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by dsimp only [p]; omega)
  have hInv (a : ℕ) (ha : a ≤ p) : 1/R ≤ (1/2:ℝ)^a := by
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)
  refine ⟨hp,hR₁,hR₂,(hInv i (by dsimp only [p]; omega)).trans hl₁,
    (hInv k (by dsimp only [p]; omega)).trans hl₂,?_⟩
  have hpow : (1/2:ℝ)^(i+k) ≤ l₁*l₂ := by
    rw [pow_add]
    exact mul_le_mul hl₁ hl₂ (by positivity) ((by positivity : 0 ≤ (1/2:ℝ)^i).trans hl₁)
  have hd : (1/2:ℝ)^(i+k) ≤ d := by
    have hb : 0 ≤ (1/2:ℝ)^(i+k) := by positivity
    have hsq : ((1/2:ℝ)^(i+k))^2 ≤ (1/2:ℝ)^(i+k) := by
      rw [pow_two]
      exact mul_le_of_le_one_right hb (pow_le_one₀ (by norm_num) (by norm_num))
    exact (Real.sqrt_sq hb).symm.le.trans (Real.sqrt_le_sqrt (hsq.trans hpow))
  have hlt : 1/R < (1/2:ℝ)^(i+k+j) := by
    rw [div_pow,one_pow]
    exact one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (by dsimp only [p]; omega))
  apply hlt.trans_le
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ σ)
end Diameter100.Iteration
namespace Diameter100.Scales
open scoped Classical Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Progressions.mono {K K' : ℝ} {w : ℕ} (h : Progressions K' w)
    (hK₀ : 0 ≤ K) (hKK' : K ≤ K') : Progressions K w := by
  intro Z hZ hsmall
  obtain ⟨d,N,L,hd,hi,hs,hcard⟩ := h Z hZ
    (hsmall.trans (mul_le_mul_of_nonneg_right hKK' (Nat.cast_nonneg _)))
  exact ⟨d,N,L,hd,hi,hs,(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK₀ hKK' 5) (Nat.cast_nonneg _)).trans hcard⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_list_progression_parameter :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : ℝ, 2 ≤ P → ∃ w : ℕ, 2048 ≤ w ∧
      P^50000000 ≤ (w:ℝ) ∧ Progressions (P^5500000) w ∧
      Real.log w ≤ C*(1+Real.log P)^8 := by
  obtain ⟨C,hC,h⟩ := exists_quasipoly_progressions
  let D : ℝ := (10000000:ℝ)^8
  have hD : 1 ≤ D := by dsimp only [D]; norm_num
  refine ⟨C*D,hC.trans (le_mul_of_one_le_right (by linarith) hD),?_⟩
  intro P hP
  have hp : 1 ≤ P := by linarith
  have hp₀ : 0 ≤ P := by linarith
  obtain ⟨w,hw,hwP,hprog,hlog⟩ := h (P^10000000) (one_le_pow₀ hp)
  refine ⟨w,hw,?_,hprog.mono (pow_nonneg hp₀ _) (pow_le_pow_right₀ hp (by norm_num)),?_⟩
  · rw [← pow_mul,show (10000000:ℕ)*5 = 50000000 by norm_num] at hwP
    have hh : (0:ℝ) ≤ P^50000000 := by positivity
    have h₂ : P^50000000 ≤ 2*P^50000000 := by linarith only [hh]
    exact h₂.trans hwP
  · rw [Real.log_pow] at hlog
    have hln : 0 ≤ Real.log P := Real.log_nonneg hp
    have h₁ : 1+(10000000:ℝ)*Real.log P ≤ (10000000:ℝ)*(1+Real.log P) := by linarith
    have h₂ : 0 ≤ 1+(10000000:ℝ)*Real.log P := by positivity
    norm_num only [Nat.cast_ofNat] at hlog
    calc
      _ ≤ C*(1+(10000000:ℝ)*Real.log P)^8 := hlog
      _ ≤ C*((10000000:ℝ)*(1+Real.log P))^8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ h₁ 8) (by linarith)
      _ = _ := by rw [mul_pow,← mul_assoc]
end Diameter100.Scales
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_population_charge {x M : ℝ} (hM : 1 ≤ M) (hx : x ≤ 2*M) (J : ℕ) :
    x ≤ (∑ q ∈ Finset.range (J+1), if (1/2:ℝ)^q ≤ x then 2*M*(1/2:ℝ)^q else 0)+(1/2:ℝ)^J := by
  let f := fun q : ℕ => if (1/2:ℝ)^q ≤ x then 2*M*(1/2:ℝ)^q else 0
  have h₀ (q : ℕ) : 0 ≤ f q := by dsimp only [f]; split <;> positivity
  change x ≤ (∑ q ∈ Finset.range (J+1), f q)+(1/2:ℝ)^J
  by_cases hsmall : x ≤ (1/2:ℝ)^J
  · exact hsmall.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun q _ => h₀ q))
  have hs : 0 < x := lt_of_lt_of_le (by positivity : 0 < (1/2:ℝ)^J) (le_of_not_ge hsmall)
  have hterm : ∃ q ∈ Finset.range (J+1), x ≤ f q := by
    by_cases h : 1 ≤ x
    · exact ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),by simpa only [f,pow_zero,ite_eq_left h,mul_one] using hx⟩
    obtain ⟨q,hlo,hhi⟩ := exists_density_band hs (le_of_lt (lt_of_not_ge h))
    rw [one_mul] at hlo hhi
    have hq : q ≤ J := by
      by_contra! hh
      have hp : (1/2:ℝ)^(q-1) ≤ (1/2:ℝ)^J :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have he : 2*(1/2:ℝ)^q = (1/2:ℝ)^(q-1) := by
        have hpred : q-1+1 = q := by omega
        calc
          _ = 2*(1/2:ℝ)^(q-1+1) := by rw [hpred]
          _ = _ := by rw [pow_succ]; ring
      exact hsmall ((hhi.le.trans_eq he).trans hp)
    refine ⟨q,Finset.mem_range.mpr (by omega),?_⟩
    dsimp only [f]
    rw [ite_eq_left hlo]
    exact hhi.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨q,hq,hf⟩ := hterm
  exact hf.trans ((Finset.single_le_sum (fun j _ => h₀ j) hq).trans
    (le_add_of_nonneg_right (by positivity)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_energy_from_dense_layers (k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (A : Finset Plane), Maximal A → 1 ≤ density A →
    ∀ (g : Shift) (E : Finset ℕ) (J : ℕ), (E.card:ℝ)*(1/2:ℝ)^J ≤ 1 →
    ∀ {C a : ℝ}, 0 ≤ C → 1 ≤ a →
    (∀ q ≤ J, (∑ i ∈ E, ∑ S ∈ (cells A g i).filter (fun S => (2:ℝ)^i ≤ (2:ℝ)^q*S.card),
      (S.card:ℝ)) ≤ C*(A.card:ℝ)*(a+q)^k) →
    (∑ i ∈ E, energy A g i) ≤ (2*C*D+1)*(A.card:ℝ)*density A*a^k := by
  classical
  obtain ⟨D,hD,hgeom⟩ := geometric_budget (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) k
  let D' := max 1 D
  refine ⟨D',le_max_left _ _,?_⟩
  intro A hm hM g E J hJ C a hC ha hpop
  let Q := Finset.range (J+1)
  let b := fun q : ℕ => 2*density A*(1/2:ℝ)^q
  let F := fun i q => (cells A g i).filter fun S => (2:ℝ)^i ≤ (2:ℝ)^q*S.card
  let H := fun i q => ∑ S ∈ F i q, (S.card:ℝ)
  have hcell (i : ℕ) : energy A g i ≤
      (∑ q ∈ Q, b q*H i q)+(1/2:ℝ)^J*A.card := by
    have hs : 0 < (2:ℝ)^i := by positivity
    have htwo (q : ℕ) (S : Finset Plane) : (1/2:ℝ)^q ≤ (S.card:ℝ)/(2:ℝ)^i ↔
        (2:ℝ)^i ≤ (2:ℝ)^q*S.card := by
      rw [le_div_iff₀ hs,div_pow,one_pow,one_div,mul_comm _ ((2:ℝ)^i),← div_eq_mul_inv,
        div_le_iff₀ (by positivity : 0 < (2:ℝ)^q),mul_comm (S.card:ℝ)]
    have hi (S : Finset Plane) (hS : S ∈ cells A g i) :
        (S.card:ℝ)^2/(2:ℝ)^i ≤
          (∑ q ∈ Q, if (2:ℝ)^i ≤ (2:ℝ)^q*S.card then b q*S.card else 0)+(1/2:ℝ)^J*S.card := by
      have h := mul_le_mul_of_nonneg_right (dyadic_population_charge hM (cell_density hm g i S hS) J)
        (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)
      rw [add_mul,Finset.sum_mul] at h
      simp_rw [htwo,ite_mul,zero_mul] at h
      exact (show (S.card:ℝ)^2/(2:ℝ)^i = (S.card:ℝ)/(2:ℝ)^i*S.card by ring).le.trans h
    unfold energy
    rw [Finset.sum_div]
    refine (Finset.sum_le_sum hi).trans_eq ?_
    rw [Finset.sum_add_distrib,Finset.sum_comm,← Finset.mul_sum,cell_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [H,F]
    rw [Finset.mul_sum,Finset.sum_filter]
  have hb : ∑ i ∈ E, energy A g i ≤
      (∑ q ∈ Q, b q*(∑ i ∈ E, H i q))+(E.card:ℝ)*(1/2:ℝ)^J*A.card := by
    refine (Finset.sum_le_sum fun i _ => hcell i).trans_eq ?_
    rw [Finset.sum_add_distrib,Finset.sum_comm,Finset.sum_const,nsmul_eq_mul,mul_assoc]
    congr 1
    exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum ..).symm
  have ha' : 0 ≤ a := zero_le_one.trans ha
  calc
    _ ≤ _ := hb
    _ ≤ (∑ q ∈ Q, b q*(C*(A.card:ℝ)*(a+q)^k))+(A.card:ℝ) :=
      (add_le_add) (Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
        (hpop q (Nat.le_of_lt_succ (Finset.mem_range.mp hq))) (by dsimp only [b]; positivity))
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg A.card))
    _ = 2*density A*C*(A.card:ℝ)*(∑ q ∈ Q, (1/2:ℝ)^q*(a+q)^k)+(A.card:ℝ) := by
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun q _ => by dsimp only [b]; ring
    _ ≤ 2*density A*C*(A.card:ℝ)*(D'*a^k)+(A.card:ℝ)*1 := by
      rw [mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_left ((hgeom a ha Q).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) (by positivity)) le_rfl
    _ ≤ 2*density A*C*(A.card:ℝ)*(D'*a^k)+(A.card:ℝ)*(density A*a^k) :=
      (add_le_add) le_rfl (mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ ha))
        (Nat.cast_nonneg _))
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_grid_energy_of_dense_populations (B k : ℕ) {C M₀ : ℝ} (hC : 0 ≤ C) (hM₀ : 1 ≤ M₀)
    (hpop : ∀ (A : Finset Plane), Separated A → Maximal A → M₀ ≤ density A →
      ∀ (g : Shift) (q : ℕ), (2:ℝ)^q ≤ 4*(1+Real.log A.card) →
        (∑ i ∈ shortGridLevels A B, ∑ S ∈ (cells A g i).filter (fun S => (2:ℝ)^i ≤ (2:ℝ)^q*S.card),
          (S.card:ℝ)) ≤ C*(A.card:ℝ)*(Real.log (100+density A)+q)^k) : ShortGridEnergy B := by
  obtain ⟨D,hD,h⟩ := short_energy_from_dense_layers k
  refine ⟨2*C*D+1,M₀,k,by positivity,?_⟩
  intro A hs hm hM g
  let E := shortGridLevels A B
  let L := 1+Real.log A.card
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg A.card)
  have hE : (E.card:ℝ) ≤ 2*L := (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset ..))).trans
    (graphLevels_card A)
  obtain ⟨J,_,hJ,hJ',_⟩ := dyadic_list_seed (show (2:ℝ) ≤ 2*L by linarith)
  have htail : (E.card:ℝ)*(1/2:ℝ)^J ≤ 1 := by
    rw [div_pow,one_pow,mul_one_div,div_le_iff₀ (by positivity : 0 < (2:ℝ)^J),one_mul]
    exact hE.trans hJ
  have hlog : 1 ≤ Real.log (100+density A) := (Real.le_log_iff_exp_le
    (show 0 < 100+density A by linarith only [density_nonneg A])).mpr
    (by linarith only [Real.exp_one_lt_d9,density_nonneg A])
  apply h A hm (hM₀.trans hM) g E J htail hC hlog
  intro q hq
  have hq' : (2:ℝ)^q ≤ 4*L := (pow_le_pow_right₀ (by norm_num) hq).trans (hJ'.trans_eq (by ring))
  exact hpop A hs hm hM g q hq'
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem halving_coefficient_reassociate (n m r s d z : ℝ) :
    16*n^2*(2*m*r*s)*(d*z) = (32*d)*(n^2*m*r*s*z) := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem density_grid_halves_of_scale_bounds {C : ℕ} (hC : Klein.RegularIncidence C) :
    ∃ P₀ : ℕ, ∃ A₀ D₀ : ℝ, 1 ≤ A₀ ∧ 1 ≤ D₀ ∧
    ∀ (A : Finset Plane), Separated A → Maximal A → 1 ≤ density A →
    ∀ (K : ℕ), Contacts.ConicCap A K →
    ∀ (E : Circle → Finset Link) {H : ℝ}, 0 ≤ H → (∀ z, Network (A ×ˢ A) z H (E z)) →
    ∀ (G : Finset GridTag), G ⊆ gridTags A (graphLevels A) →
    ∀ (c i k : ℕ), P₀ ≤ 2^c → 40 ≤ (2:ℝ)^c → H ≤ (2:ℝ)^c → 4*density A ≤ (2:ℝ)^c →
    ∀ {L : ℝ}, 1 ≤ L → 1+Real.log A.card ≤ L →
    let B := densityGridBin A E G i k
    let d := Real.sqrt (((2*density A)*(1/2:ℝ)^i)*((2*density A)*(1/2:ℝ)^k))
    (∀ t ∈ B.cells, 1 ≤ 2*d*(2:ℝ)^t.1 ∧ (K:ℝ) ≤ 2*d*(2:ℝ)^t.1) →
    (∀ j : ℕ, (2:ℝ)^j < L^2 →
      let P := ((2:ℝ)^(c+i+k+j))^16504
      ∀ t ∈ B.cells, P^20000000 ≤ (2:ℝ)^t.1 ∧ (K:ℝ)*P^600 ≤ (2:ℝ)^t.1 ∧
        8*Real.exp (3*(A₀*(1+Real.log P)^8)) < (2:ℝ)^t.1) →
    B.Halves (7/8:ℝ) (1+(c:ℝ)+i+k)
      (D₀*(A.card:ℝ)^2*density A*((7/8:ℝ)^i*(7/8:ℝ)^k)) 16 := by
  classical
  obtain ⟨P₀,hmain⟩ := grid_halve_of_quantitative_bounds hC
  obtain ⟨A₀,hA₀,hchoose⟩ := exists_list_progression_parameter
  obtain ⟨D,hD,hpoly⟩ := list_halving_cost_polynomial C hA₀
  let D₀ : ℝ := max (128*(10*(8*(C:ℝ)+7))) (32*D)
  have hD₀ : 1 ≤ D₀ := (show (1:ℝ) ≤ 32*D by linarith).trans (le_max_right _ _)
  refine ⟨P₀,A₀,D₀,hA₀,hD₀,?_⟩
  intro A hs hA hM K hcap E H hH hE G hG c i k hP₀ h40 hHc hMc L hL hlog B d hterm hwide
  have hα : 1 ≤ 1+(c:ℝ)+i+k := by
    linarith only [Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) k]
  refine densityGridBin_halves_of_before_cutoff hC A hs hA hcap E (fun z => (hE z).1) G hG i k 16
    hL hlog (le_max_left _ _) hα hterm ?_
  intro j hj F hF hsp
  let l₁ := (2*density A)*(1/2:ℝ)^i
  let l₂ := (2*density A)*(1/2:ℝ)^k
  let p := c+i+k+j
  let P := ((2:ℝ)^p)^16504
  let σ := (1/2:ℝ)^j
  let J := B.cells
  have hc : 0 < c := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,pow_zero] at h40
    norm_num at h40
  obtain ⟨hp,hR,hσR,hl₁,hl₂,hδ⟩ := dyadic_density_parameters hM hc h40 i k j
  have hP : 2 ≤ P := by
    have hRp : (2:ℝ) ≤ (2:ℝ)^p := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp
    exact hRp.trans (le_self_pow₀ (by linarith) (by decide))
  obtain ⟨w,hw,hwP,hprog,hwlog⟩ := hchoose P hP
  have hw₀ : 0 < (w:ℝ) := Nat.cast_pos.mpr (by omega)
  have hww : (w:ℝ)^3 ≤ Real.exp (3*(A₀*(1+Real.log P)^8)) := by
    rw [← Real.exp_log hw₀,← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hwlog (by norm_num))
  have hlong (t : GridTag) (ht : t ∈ J) :
      P^20000000 ≤ (2:ℝ)^t.1 ∧ (K:ℝ)*P^600 ≤ (2:ℝ)^t.1 ∧ 8*(w:ℝ)^3 < (2:ℝ)^t.1 := by
    obtain ⟨h₁,h₂,h₃⟩ := hwide j hj t ht
    exact ⟨h₁,h₂,(mul_le_mul_of_nonneg_left hww (by norm_num)).trans_lt h₃⟩
  have hJ : J ⊆ gridTags A (graphLevels A) := fun _ ht => hG (mem_densityGridBin.mp ht).1
  have hcells (t : GridTag) (ht : t ∈ J) := densityGridBin_sides hA hG ht
  have hcard : P₀ ≤ (2:ℕ)^p := hP₀.trans (Nat.pow_le_pow_right (by decide) (by dsimp only [p]; omega))
  let b := (A.card:ℝ)^2*d*Real.sqrt (Real.sqrt σ)*
    (8+24*(6000000*(1+Real.log w)^2)+(20*(8*(C:ℝ)+7))*(4*(4096*p:ℕ)+8*scaleLimit w))
  let N := J.sup Prod.fst
  have hN (t : GridTag) (ht : t ∈ J) : t.1 ≤ N := Finset.le_sup ht
  have hstep (q : Shift × Shift) :
      let T := J.filter fun t => t.2.1 = q
      ∃ G' : GridTag → Circle → Finset Link, (∀ t z, G' t z ⊆ F t z) ∧
        CellSparse T gridLabels G' (j+1) ∧ familyWeight T F ≤ familyWeight T G'+b := by
    intro T
    have hT : T ⊆ J := Finset.filter_subset ..
    exact hmain p K hcard hp A hs hA hcap E hH (hHc.trans hR) hE (hMc.trans hR) T (hT.trans hJ)
      q.1 q.2 (fun t ht => (Finset.mem_filter.mp ht).2) F (fun t _ z => hF t z) j N
      (fun t ht => hsp t (hT ht)) (fun t ht => hN t (hT ht)) l₁ l₂ hl₁ hl₂ hσR hδ
      (fun t ht => by
        obtain ⟨hx,hx',hy,hy'⟩ := hcells t (hT ht)
        exact ⟨hx,hx'.le,hy,hy'.le⟩) w hw hwP hprog (fun t ht => hlong t (hT ht))
  obtain ⟨F',hF',hsp',hcost⟩ := grid_halve_by_shifts A E (fun z => (hE z).1) J hJ F (fun t _ z => hF t z) j b hstep
  refine ⟨F',fun t z => (hF' t z).trans (hF t z),hsp',hcost.trans (add_le_add le_rfl ?_)⟩
  have hcoef := hpoly p w hwlog
  have hdecay := density_bin_decay (density_nonneg A) i k j
  have hD₀' : 32*D ≤ D₀ := le_max_right _ _
  have hp_eq : (1+(p:ℝ)) = (1+(c:ℝ)+i+k)+j := by simp only [p,Nat.cast_add,add_assoc]
  calc
    _ ≤ 16*((A.card:ℝ)^2*d*Real.sqrt (Real.sqrt σ)*(D*(1+(p:ℝ))^16)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoef (by positivity)) (by norm_num)
    _ = 16*(A.card:ℝ)^2*(d*Real.sqrt (Real.sqrt σ))*(D*(1+(p:ℝ))^16) := by simp only [mul_assoc]
    _ ≤ 16*(A.card:ℝ)^2*(2*density A*((7/8:ℝ)^i*(7/8:ℝ)^k)*(7/8:ℝ)^j)*(D*(1+(p:ℝ))^16) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdecay (by positivity)) (by positivity)
    _ = (32*D)*((A.card:ℝ)^2*density A*((7/8:ℝ)^i*(7/8:ℝ)^k)*(7/8:ℝ)^j*((1+(c:ℝ)+i+k)+j)^16) := by
      rw [hp_eq]
      exact halving_coefficient_reassociate _ _ _ _ _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_right hD₀' (by positivity)).trans_eq (by simp only [mul_assoc])
end Diameter100.Iteration

