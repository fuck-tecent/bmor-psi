import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpK3

/-!
# Separating the two divisibility conditions on the physical diagonal

After removing the two coordinate axes, the equation x y = l m with l prime
forces x or y to be divisible by l. The two resulting sums give the original
rectangle and its rescaling. Their common terms fit a rectangle smaller by
the factor l. The axes cost less, since the ternary sum at zero is one.
-/

noncomputable section
namespace Dwork.FKM
open Dwork.Tau Finset

theorem bandNZ_card_le_four {T : ℝ} (hT : 0 < T) : ((bandNZ T).card:ℝ) ≤ 4*T := by
  have h₀ : (0:ℤ) ∈ band T := (mem_band hT).mpr (by simp; linarith)
  have hcard : (bandNZ T).card = 2*⌊2*T⌋₊ := by
    rw [bandNZ, card_erase_of_mem h₀, band, Int.card_Icc]
    omega
  rw [hcard]
  push_cast
  linarith [Nat.floor_le (by positivity : 0 ≤ 2*T)]

namespace PhysicalSplit

variable {p l : ℕ} [Fact p.Prime] {P R M L : ℝ}

private theorem wave_rescale (hl : 0 < l) (T α : ℝ) (x : ℤ) :
    wave (T*l) (α/l) ((l:ℤ)*x) = wave T α x := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hs (z : ℝ) : max (z*l) 0 = max z 0 * (l:ℝ) := by
    rw [max_mul_of_nonneg _ _ hl'.le, zero_mul]
  rw [wave, wave, chi, chi, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hl',
    show 2 * (T*l) - (l:ℝ) * |(x:ℝ)| = (2*T-|(x:ℝ)|)*l by ring,
    show T*l - (l:ℝ) * |(x:ℝ)| = (T-|(x:ℝ)|)*l by ring, hs, hs, ← sub_mul,
    mul_div_mul_right _ _ hl'.ne', ← mul_assoc, div_mul_cancel₀ _ hl'.ne']

private theorem mem_scale (hl : 0 < l) (hT : 0 < P) (x : ℤ) :
    (l:ℤ)*x ∈ bandNZ (P*l) ↔ x ∈ bandNZ P := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  rw [bandNZ, bandNZ, mem_erase, mem_erase, mem_band (by positivity),
    mem_band hT, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hl',
    show 2 * (P*l) = (l:ℝ)*(2*P) by ring, mul_le_mul_iff_right₀ hl']
  simp [hl.ne']

private theorem sum_scale (hl : 0 < l) (hT : 0 < P) (F : ℤ → ℂ) :
    (∑ x ∈ bandNZ P, F ((l:ℤ)*x)) =
      ∑ x ∈ bandNZ (P*l), if (l:ℤ) ∣ x then F x else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun x _ => (l:ℤ)*x) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun x hx => mem_filter.mpr ⟨(mem_scale hl hT x).mpr hx, dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => mul_left_cancel₀ (by exact_mod_cast hl.ne') h
  · intro x hx
    obtain ⟨hx, y, rfl⟩ := mem_filter.mp hx
    exact ⟨y, (mem_scale hl hT y).mp hx, rfl⟩

private theorem grid_split (hP : 0 < P) (hR : 0 < R) (hl : l.Prime) (F : ℤ → ℤ → ℂ)
    (hf : ∀ x y, ¬(l:ℤ) ∣ x*y → F x y = 0) :
    (∑ x ∈ bandNZ (P*l), ∑ y ∈ bandNZ R, F x y) =
      (∑ x ∈ bandNZ P, ∑ y ∈ bandNZ R, F ((l:ℤ)*x) y) +
      (∑ x ∈ bandNZ (P*l), ∑ y ∈ bandNZ (R/l), F x ((l:ℤ)*y)) -
      (∑ x ∈ bandNZ P, ∑ y ∈ bandNZ (R/l), F ((l:ℤ)*x) ((l:ℤ)*y)) := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl.pos
  have hs (x : ℤ) : (∑ y ∈ bandNZ (R/l), F x ((l:ℤ)*y)) =
      ∑ y ∈ bandNZ R, if (l:ℤ) ∣ y then F x y else 0 := by
    rw [sum_scale hl.pos (div_pos hR hl') (F x), div_mul_cancel₀ _ hl'.ne']
  rw [sum_scale hl.pos hP (fun x => ∑ y ∈ bandNZ R, F x y),
    sum_scale hl.pos hP (fun x => ∑ y ∈ bandNZ (R/l), F x ((l:ℤ)*y)),
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : (l:ℤ) ∣ x
  · rw [ite_eq_left hx, ite_eq_left hx, add_sub_cancel_right]
  rw [ite_eq_right hx, ite_eq_right hx, sub_zero, zero_add, hs]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : (l:ℤ) ∣ y
  · rw [ite_eq_left hy]
  rw [ite_eq_right hy]
  have hp : Prime (l:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  exact hf x y (fun h => hy ((hp.dvd_or_dvd h).resolve_left hx))

private def cell (n : ZMod p) (l : ℕ) (P R M α β : ℝ) (x y : ℤ) : ℂ :=
  ∑ m ∈ band (4*M), if x*y=(l:ℤ)*m then wave (P*l) (α/l) x * wave R β y *
    ((chi (4*M) m:ℂ) * K3 (n * (m:ZMod p))) else 0

private theorem cell_vanish (n : ZMod p) (l : ℕ) (P R M α β : ℝ) (x y : ℤ)
    (h : ¬(l:ℤ) ∣ x*y) : cell n l P R M α β x y = 0 :=
  sum_eq_zero fun m _ => ite_eq_right (fun e => h ⟨m,e⟩)

private theorem cell_eval (hl : 0 < l) (hP : 0 < P) (hR : 0 < R) (hM : 0 < M)
    (hm : P*R = M) (n : ZMod p) (α β : ℝ) {x y m : ℤ}
    (hx : x ∈ band (P*l)) (hy : y ∈ band R) (he : x*y = (l:ℤ)*m) :
    cell n l P R M α β x y = wave (P*l) (α/l) x * wave R β y * K3 (n * (m:ZMod p)) := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hb : |(m:ℝ)| ≤ 4*M := by
    apply (mul_le_mul_iff_right₀ hl').mp
    calc
      _ = |(((l:ℤ)*m:ℤ):ℝ)| := by rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hl']
      _ = |(x:ℝ)| * |(y:ℝ)| := by rw [← he, Int.cast_mul, abs_mul]
      _ ≤ (2*(P*l)) * (2*R) := mul_le_mul ((mem_band (by positivity)).mp hx)
        ((mem_band hR).mp hy) (abs_nonneg _) (by positivity)
      _ = _ := by rw [← hm]; ring
  have ht : m ∈ band (4*M) := (mem_band (by positivity)).mpr (by linarith)
  rw [cell, sum_eq_single_of_mem m ht]
  · rw [ite_eq_left he, chi_one (by positivity) hb, Complex.ofReal_one, one_mul]
  · intro u _ hu
    refine ite_eq_right fun e => hu ?_
    exact mul_left_cancel₀ (by exact_mod_cast hl.ne') (e.symm.trans he)

private theorem pair_terms (hl : 0 < l) (hP : 0 < P) (hR : 0 < R) (hM : 0 < M)
    (hm : P*R = M) (n : ZMod p) (α β : ℝ) :
    (∑ x ∈ bandNZ P, ∑ y ∈ bandNZ R, cell n l P R M α β ((l:ℤ)*x) y) =
      ampPair n P R α β ∧
    (∑ x ∈ bandNZ (P*l), ∑ y ∈ bandNZ (R/l), cell n l P R M α β x ((l:ℤ)*y)) =
      ampPair n (P*l) (R/l) (α/l) (β*l) := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  constructor
  · refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    have hxl := (mem_scale hl hP x).mpr hx
    rw [cell_eval hl hP hR hM hm n α β (mem_erase.mp hxl).2 (mem_erase.mp hy).2 (mul_assoc _ _ _),
      wave_rescale hl, Int.cast_mul, mul_assoc n]
  · refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    have hyl := (mem_scale hl (div_pos hR hl') y).mpr hy
    rw [div_mul_cancel₀ _ hl'.ne'] at hyl
    have hw := wave_rescale hl (R/l) (β*l) y
    rw [div_mul_cancel₀ _ hl'.ne', mul_div_cancel_right₀ _ hl'.ne'] at hw
    rw [cell_eval hl hP hR hM hm n α β (mem_erase.mp hx).2 (mem_erase.mp hyl).2
      (mul_left_comm x (l:ℤ) y), hw, Int.cast_mul, mul_assoc n]

private theorem norm_overlap (hl : 0 < l) (hP : 0 < P) (hR : 0 < R) (hM : 0 < M)
    (hm : P*R = M) (n : ZMod p) (α β : ℝ) :
    ‖∑ x ∈ bandNZ P, ∑ y ∈ bandNZ (R/l), cell n l P R M α β ((l:ℤ)*x) ((l:ℤ)*y)‖ ≤
      48 * (p:ℝ) * M / l := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hp' : 0 < P*l := mul_pos hP hl'
  have hc (x : ℤ) (hx : x ∈ bandNZ P) (y : ℤ) (hy : y ∈ bandNZ (R/l)) :
      ‖cell n l P R M α β ((l:ℤ)*x) ((l:ℤ)*y)‖ ≤ 3*(p:ℝ) := by
    have hxl := (mem_scale hl hP x).mpr hx
    have hyl := (mem_scale hl (div_pos hR hl') y).mpr hy
    rw [div_mul_cancel₀ _ hl'.ne'] at hyl
    rw [cell_eval hl hP hR hM hm n α β (mem_erase.mp hxl).2 (mem_erase.mp hyl).2
      (mul_assoc _ _ _), norm_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_wave_le_one hp' _ _)).trans (norm_wave_le_one hR _ _))).trans
        (norm_K3_le _)
  calc
    _ ≤ ∑ _x ∈ bandNZ P, ∑ _y ∈ bandNZ (R/l), 3*(p:ℝ) :=
      norm_sum_le_of_le _ fun x hx => norm_sum_le_of_le _ (hc x hx)
    _ ≤ (4*P) * (4*(R/l) * (3*(p:ℝ))) := by
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul (bandNZ_card_le_four hP) (mul_le_mul_of_nonneg_right
        (bandNZ_card_le_four (div_pos hR hl')) (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [← hm]; ring

private theorem axes (hl : 0 < l) (hP : 0 < P) (hR : 1/2 ≤ R) (hM : 0 < M)
    (hm : P*R = M) (n : ZMod p) (α β : ℝ) :
    ‖(∑ x ∈ bandNZ (P*l), cell n l P R M α β x 0) +
       (∑ y ∈ band R, cell n l P R M α β 0 y)‖ ≤ 4*(P*l) + 6*R := by
  have hR' : 0 < R := by linarith
  have hPl : 0 < P*l := by positivity
  have hc (x y : ℤ) (hx : x ∈ band (P*l)) (hy : y ∈ band R) (he : x*y = 0) :
      ‖cell n l P R M α β x y‖ ≤ 1 := by
    rw [cell_eval hl hP hR' hM hm n α β hx hy (he.trans (mul_zero (l:ℤ)).symm),
      Int.cast_zero, mul_zero, K3_zero, mul_one, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_wave_le_one hPl _ _)).trans
      (norm_wave_le_one hR' _ _)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hb : (0:ℤ) ∈ band R := (mem_band hR').mpr (by simp; linarith)
    refine (norm_sum_le_of_le _ (n := fun _ => 1) fun x hx =>
      hc x 0 (mem_erase.mp hx).2 hb (mul_zero x)).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact bandNZ_card_le_four hPl
  · have hb : (0:ℤ) ∈ band (P*l) := (mem_band hPl).mpr (by simp; positivity)
    refine (norm_sum_le_of_le _ (n := fun _ => 1) fun y hy =>
      hc 0 y hb hy (zero_mul y)).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact band_card_le hR

private theorem decompose (hl : l.Prime) (hP : 0 < P) (hR : 0 < R) (hM : 0 < M)
    (hm : P*R = M) (n : ZMod p) (α β : ℝ) :
    ampDiag n l P R M α β - (ampPair n P R α β + ampPair n (P*l) (R/l) (α/l) (β*l)) =
      ((∑ x ∈ bandNZ (P*l), cell n l P R M α β x 0) +
       (∑ y ∈ band R, cell n l P R M α β 0 y)) -
      (∑ x ∈ bandNZ P, ∑ y ∈ bandNZ (R/l), cell n l P R M α β ((l:ℤ)*x) ((l:ℤ)*y)) := by
  have hl' := hl.pos
  have hPl : 0 < P*l := by positivity
  let F := cell n l P R M α β
  have he : ampDiag n l P R M α β =
      ((∑ x ∈ bandNZ (P*l), ∑ y ∈ bandNZ R, F x y) +
       ∑ x ∈ bandNZ (P*l), F x 0) + ∑ y ∈ band R, F 0 y := by
    have hx : (0:ℤ) ∈ band (P*l) := (mem_band hPl).mpr (by simp; positivity)
    have hy : (0:ℤ) ∈ band R := (mem_band hR).mpr (by simp; linarith)
    change (∑ x ∈ band (P*l), ∑ y ∈ band R, F x y) = _
    rw [← sum_erase_add _ _ hx, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun x _ => (sum_erase_add _ (F x) hy).symm
  obtain ⟨ha, hb⟩ := pair_terms hl.pos hP hR hM hm n α β
  rw [he, grid_split hP hR hl F (cell_vanish n l P R M α β)]
  dsimp only [F]
  rw [ha, hb]
  abel

private theorem budget {p : ℕ} (hP : 1/2 ≤ P) (hR : 1/2 ≤ R) (hM : 1 ≤ M) (hm : P*R=M)
    (hL : 1 ≤ L) (h1 : L ≤ l) (h2 : (l:ℝ) ≤ 2*L) (hp : L^2 ≤ p) :
    4*(P*l) + 6*R + 48*(p:ℝ)*M/l ≤ 10^6*(p:ℝ)*M/L := by
  have hP' : 0 < P := by linarith
  have hR' : 0 < R := by linarith
  have hL' : 0 < L := by linarith
  have hM' : 0 < M := by linarith
  have h₁ : P ≤ 2*M := by nlinarith [mul_le_mul_of_nonneg_left hR hP'.le]
  have h₂ : R ≤ 2*M := by nlinarith [mul_le_mul_of_nonneg_right hP hR'.le]
  have h₃ : P*l ≤ (2*M)*(2*L) := mul_le_mul h₁ h2 (by positivity) (by positivity)
  have h₄ : M*L ≤ (p:ℝ)*M/L := by
    rw [le_div_iff₀ hL']
    nlinarith [mul_le_mul_of_nonneg_right hp hM'.le]
  have h₅ := div_le_div_of_nonneg_left (show 0 ≤ 48*(p:ℝ)*M by positivity) hL' h1
  have h₆ : M ≤ M*L := le_mul_of_one_le_right hM'.le hL
  rw [show 10^6*(p:ℝ)*M/L = 10^6*((p:ℝ)*M/L) by ring]
  rw [show 48*(p:ℝ)*M/L = 48*((p:ℝ)*M/L) by ring] at h₅
  linarith

end PhysicalSplit

open PhysicalSplit in
theorem amp_split {p l : ℕ} [Fact p.Prime] {P R M L : ℝ}
    (hP : 1/2 ≤ P) (hR : 1/2 ≤ R) (hM : 1 ≤ M) (hm : P*R=M)
    (hL : 1 ≤ L) (hl : l.Prime) (h1 : L ≤ l) (h2 : (l:ℝ) ≤ 2*L)
    (hp : L^2 ≤ p) (n : ZMod p) (α β : ℝ) :
    ‖ampDiag n l P R M α β - (ampPair n P R α β + ampPair n (P*l) (R/l) (α/l) (β*l))‖ ≤
      10^6*(p:ℝ)*M/L := by
  have hP' : 0 < P := by linarith
  have hR' : 0 < R := by linarith
  have hM' : 0 < M := by linarith
  rw [decompose hl hP' hR' hM' hm]
  exact (norm_sub_le _ _).trans ((add_le_add (axes hl.pos hP' hR hM' hm n α β)
    (norm_overlap hl.pos hP' hR' hM' hm n α β)).trans (budget hP hR hM hm hL h1 h2 hp))

end Dwork.FKM
