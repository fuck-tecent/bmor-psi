import Conjectures.Goldbach.Ogp12FactorWeighted.FwPStep
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPInduct

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

lemma D_one (a : ℕ) (x y : Point) : D 1 a x y = 0 := by
  rw [D, M, if_pos (Subsingleton.elim _ _)]
  simp

lemma off_add {p d : ℕ} (hpd : p.Coprime d) (I J : Finset Point) (x : Point)
    (h : ℤ) (a : ℕ) (W : Kernel) (f g : Point → ℂ) :
    (∑ i ∈ I, ∑ j ∈ J, W i j * (f i * g j * off x h (D (p*d) a) i j)) =
    (∑ i ∈ I, ∑ j ∈ J, (W i j * off x h (M d a) i j) * (f i * g j * off x h (D p a) i j)) +
      (p:ℂ)⁻¹ * ∑ i ∈ I, ∑ j ∈ J, W i j * (f i * g j * off x h (D d a) i j) := by
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [off,D_crt hpd]
  ring

lemma iterate {s q a : ℕ} [NeZero q] {h : ℤ} {W : Kernel}
    {C P B R : ℝ} (hb : CircleBound) (hc : 0 ≤ C) (hs : Spec C) (hP : 0 < P)
    (ha : a.Coprime s) (hh : h.natAbs.Coprime s) (hqs : q.Coprime s)
    (hsf : Squarefree s) (hr : Rough P s) (hw : Per q W)
    (hm : mass q W ≤ R * (q:ℝ)^3) (hR : 0 ≤ R)
    (x : Point) {I J : Finset Point} (hi : Grid I B (q*s)) (hj : Grid J B (q*s))
    (f g : Point → ℂ) (hf : ∀ i ∈ I, ‖f i‖ ≤ 1) (hg : ∀ j ∈ J, ‖g j‖ ≤ 1) :
    ‖∑ i ∈ I, ∑ j ∈ J, W i j * (f i * g j * off x h (D s a) i j)‖ ≤
      R * T s ^ 3 * B^4 * (C * P^(-(1:ℝ)/8)) / ((q:ℝ)*s) := by
  induction s, hsf using sf_induction with
  | h1 =>
    simp only [off,D_one,mul_zero,sum_const_zero,norm_zero]
    have := T_nonneg 1
    positivity
  | step p d hp hd hpd ih _ =>
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : NeZero d := ⟨hd.ne_zero⟩
    obtain ⟨hap,had⟩ := Nat.coprime_mul_iff_right.mp ha
    obtain ⟨hhp,hhd⟩ := Nat.coprime_mul_iff_right.mp hh
    obtain ⟨hqp,hqd⟩ := Nat.coprime_mul_iff_right.mp hqs
    obtain ⟨hp2, hpP⟩ := hr p hp (dvd_mul_right _ _)
    have hdiv : q*d ∣ q*(p*d) := Nat.mul_dvd_mul_left q (dvd_mul_left _ _)
    have hsimple := ih had hhd hqd (hr.of_dvd (dvd_mul_left _ _)) (hi.of_dvd hdiv) (hj.of_dvd hdiv)
    have htd := T_nonneg d
    have hw' := Per.mul hqd hw ((M_per d a).off x h)
    have hm' : mass (q*d) (fun i j => W i j * off x h (M d a) i j) ≤
        R * T d ^ 3 * ((q*d:ℕ):ℝ)^3 := by
      apply (mass_mul hqd hw ((M_per d a).off x h)).trans
      refine (mul_le_mul hm ((mass_off (M_per d a) x hhd).trans (M_mass hb had))
        (mass_nonneg _ _) (by positivity)).trans_eq ?_
      rw [Nat.cast_mul]; ring
    have he : q*(p*d) = q*d*p := by ring
    rw [he] at hi hj
    have hprime := prime_bound hc hs hP hp2 hpP hap hhp
      (Nat.coprime_mul_iff_left.mpr ⟨hqp,hpd.symm⟩) hw' hm' (by positivity) x hi hj f g hf hg
    rw [off_add hpd]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    refine (add_le_add hprime (mul_le_mul_of_nonneg_left hsimple (by positivity))).trans ?_
    rw [T_mul hpd, T_prime hp, Nat.cast_mul, Nat.cast_mul]
    have hq : (0:ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd.ne_zero)
    field_simp
    ring_nf
    gcongr
    norm_num

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
