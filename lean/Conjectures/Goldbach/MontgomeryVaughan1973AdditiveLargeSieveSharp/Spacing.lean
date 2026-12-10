import Conjectures.Goldbach.AnalyticLargeSieve
open Finset Conjectures.Goldbach.AnalyticLargeSieve_aux
namespace FareySharp

noncomputable def pairs (Q:ℕ) : Finset ((_:ℕ) × ℕ) :=
  (Icc 1 Q).sigma fun q => (Icc 1 q).filter (fun r => r.Coprime q)
noncomputable def x {Q:ℕ} (i:↥(pairs Q)) : ℝ := (i.val.2:ℝ)/i.val.1

private lemma lattice {y B:ℝ} {D:ℕ} (hD:0 < D) (hB:(D:ℝ) ≤ B)
    (hy:y ≠ 0) (k:ℤ) (he:y=(k:ℝ)/D) : 1/B ≤ |y| := by
  have hp : (0:ℝ) < D := by exact_mod_cast hD
  have hk : k ≠ 0 := by intro hh; apply hy; simp [he,hh]
  have hab : (1:ℝ) ≤ |(k:ℝ)| := by
    rw [←Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |k| by have := abs_pos.mpr hk; omega)
  rw [he,abs_div,abs_of_pos hp]
  exact (one_div_le_one_div_of_le hp hB).trans (div_le_div_of_nonneg_right hab hp.le)

lemma spacing {Q:ℕ} (hQ:2 ≤ Q) (i j:↥(pairs Q)) (hij:i ≠ j) (m:ℤ) :
    1/((Q:ℝ)^2-1) ≤ |x i-x j-m| := by
  rcases i with ⟨⟨q,a⟩,hi⟩
  rcases j with ⟨⟨r,b⟩,hj⟩
  obtain ⟨hqt,hii⟩ := mem_sigma.mp hi
  obtain ⟨hrt,hjj⟩ := mem_sigma.mp hj
  obtain ⟨hq0,hqQ⟩ := mem_Icc.mp hqt
  obtain ⟨hr0,hrQ⟩ := mem_Icc.mp hrt
  obtain ⟨hal,haq⟩ := mem_Icc.mp (mem_filter.mp hii).1
  obtain ⟨hbl,hbr⟩ := mem_Icc.mp (mem_filter.mp hjj).1
  have hqa : 0 < (q:ℝ) := by exact_mod_cast hq0
  have hra : 0 < (r:ℝ) := by exact_mod_cast hr0
  have hQQ : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hneq : q ≠ r ∨ a ≠ b := by by_contra! h; obtain ⟨rfl,rfl⟩ := h; exact hij rfl
  let y := (a:ℝ)/q-(b:ℝ)/r-(m:ℝ)
  have hy : y ≠ 0 := by
    intro hy
    have ha : 0 < (a:ℝ)/q := div_pos (by exact_mod_cast hal) hqa
    have hb : 0 < (b:ℝ)/r := div_pos (by exact_mod_cast hbl) hra
    have h1 : (a:ℝ)/q ≤ 1 := (div_le_one hqa).mpr (by exact_mod_cast haq)
    have h2 : (b:ℝ)/r ≤ 1 := (div_le_one hra).mpr (by exact_mod_cast hbr)
    dsimp only [y] at hy
    have hm1 : (-1:ℤ) < m := by exact_mod_cast (show (-1:ℝ) < m by linarith)
    have hm2 : m < (1:ℤ) := by exact_mod_cast (show (m:ℝ) < 1 by linarith)
    have hm : m=0 := by omega
    rw [hm,Int.cast_zero,sub_zero] at hy
    have hsep := frac_sep Q q r a b hq0 hr0 hqQ hrQ (mem_filter.mp hii).2 (mem_filter.mp hjj).2 hneq
    rw [hy,abs_zero] at hsep
    exact (not_le_of_gt (by positivity : (0:ℝ) < 1/(Q:ℝ)^2)) hsep
  change 1/((Q:ℝ)^2-1) ≤ |y|
  by_cases hrq : q=r
  · subst r
    apply lattice hq0 (by nlinarith only [show (q:ℝ) ≤ Q by exact_mod_cast hqQ,hQQ,sq_nonneg ((Q:ℝ)-1)] : (q:ℝ) ≤ (Q:ℝ)^2-1) hy ((a:ℤ)-b-m*q)
    dsimp only [y]
    push_cast
    field_simp
  · have hlt : q*r < Q*Q := by
      rcases lt_or_eq_of_le hqQ with h | rfl
      · exact (Nat.mul_lt_mul_of_pos_right h hr0).trans_le (Nat.mul_le_mul_left _ hrQ)
      · exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hrQ (Ne.symm hrq)) hq0
    have hb : (q:ℝ)*r+1 ≤ (Q:ℝ)^2 := by exact_mod_cast (show q*r+1 ≤ Q^2 by rw [sq];omega)
    apply lattice (Nat.mul_pos hq0 hr0) (by push_cast;linarith only [hb] : ((q*r:ℕ):ℝ) ≤ (Q:ℝ)^2-1) hy ((a:ℤ)*r-(b:ℤ)*q-m*q*r)
    dsimp only [y]
    push_cast
    field_simp
end FareySharp