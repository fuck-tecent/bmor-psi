import Conjectures.Goldbach.Ogp12FactorWeighted.FwPGrid
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPOverlap

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

lemma both_mass {d a : ℕ} (hi : Inter) (hd : Squarefree d)
    (hr : Rough 0 d) (ha : a.Coprime d) (h : ℤ) :
    let _ : NeZero d := ⟨hd.ne_zero⟩
    mass d (both d a h) ≤ T d * (d:ℝ)^2 * h.natAbs.gcd d := by
  induction d, hd using sf_induction with
  | h1 =>
    have hm : ∀ x y, M 1 a x y = 1 := fun _ _ => if_pos (Subsingleton.elim _ _)
    simp [mass,both,shift,hm,T,cardV]
  | step p d hp hd hpd ih _ =>
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : NeZero d := ⟨hd.ne_zero⟩
    obtain ⟨hap,had⟩ := Nat.coprime_mul_iff_right.mp ha
    have h₁ := both_prime hi (hr p hp (dvd_mul_right _ _)).1 hap h
    have h₂ := ih (hr.of_dvd (dvd_mul_left _ _)) had
    dsimp only
    rw [both_crt hpd]
    apply (mass_mul hpd (both_per p a h) (both_per d a h)).trans
    refine (mul_le_mul h₁ h₂ (mass_nonneg _ _) (by positivity)).trans_eq ?_
    rw [T_mul hpd,T_prime hp,hpd.gcd_mul,Nat.cast_mul,Nat.cast_mul]
    ring

structure Cost (q : ℕ) [NeZero q] (W : Kernel) (L : ℝ) : Prop where
  per : Per q W
  nonneg : 0 ≤ L
  bound : mass q W ≤ L * (q:ℝ)^4

lemma Cost.mul {q d : ℕ} [NeZero q] [NeZero d] {W F : Kernel} {L K : ℝ}
    (h : q.Coprime d) (h₁ : Cost q W L) (h₂ : Cost d F K) :
    Cost (q*d) (fun i j => W i j * F i j) (L*K) := by
  refine ⟨h₁.per.mul h h₂.per, mul_nonneg h₁.nonneg h₂.nonneg, ?_⟩
  apply (mass_mul h h₁.per h₂.per).trans
  refine (mul_le_mul h₁.bound h₂.bound (mass_nonneg _ _)
    (mul_nonneg h₁.nonneg (by positivity))).trans_eq ?_
  rw [Nat.cast_mul]; ring

lemma Cost.grid {q : ℕ} [NeZero q] {W : Kernel} {L A B : ℝ}
    (hc : Cost q W L) {I J : Finset Point} (hi : Grid I A q) (hj : Grid J B q)
    (F : Kernel) (hf : ∀ z ∈ I, ∀ w ∈ J, ‖F z w‖ ≤ 1) :
    ‖∑ z ∈ I, ∑ w ∈ J, W z w * F z w‖ ≤ L * A^2 * B^2 := by
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  apply (grid_bound hc.per hi hj F hf).trans
  refine (mul_le_mul_of_nonneg_right hc.bound (by positivity)).trans_eq ?_
  field_simp

lemma cost_M {q a : ℕ} [NeZero q] (hc : CircleBound) (ha : a.Coprime q) :
    Cost q (M q a) (T q ^ 3 / q) := by
  have h := T_nonneg q
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  refine ⟨M_per q a,by positivity,(M_mass hc ha).trans_eq ?_⟩
  field_simp

lemma Cost.shift {q : ℕ} [NeZero q] {W : Kernel} {L : ℝ} (hc : Cost q W L) (h : ℤ) :
    Cost q (shift h W) L :=
  ⟨hc.per.shift h,hc.nonneg,(mass_shift hc.per h).trans hc.bound⟩

lemma cost_both {d a : ℕ} [NeZero d] (hi : Inter) (hd : Squarefree d)
    (hr : Rough 0 d) (ha : a.Coprime d) (h : ℤ) :
    Cost d (both d a h) (T d * h.natAbs.gcd d / (d:ℝ)^2) := by
  have ht := T_nonneg d
  have hq : (0:ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd.ne_zero)
  refine ⟨both_per d a h,by positivity,(both_mass hi hd hr ha h).trans_eq ?_⟩
  field_simp

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
