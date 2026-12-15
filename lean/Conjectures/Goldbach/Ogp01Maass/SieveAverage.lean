import Conjectures.Goldbach.Ogp01Maass.SieveInput

open Finset Filter
noncomputable section
namespace MaassReduction
namespace Sift

def rho (n p : ℕ) : ℝ := if p ∣ n then 0 else 1 / ((p:ℝ)-1)

lemma rho_prod (n : ℕ) (J : Finset ℕ) (hp : ∀ p ∈ J, p.Prime) :
    ((↑(∏ p ∈ J, p).totient:ℝ) * ∏ p ∈ J, rho n p) =
      if Nat.Coprime n (∏ p ∈ J, p) then 1 else 0 := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert p J hpn ih =>
    have h := hp p (mem_insert_self _ _)
    have hj : ∀ q ∈ J, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    have h1 : (p:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne_one)
    rw [prod_insert hpn,prod_insert hpn,
      Nat.totient_mul (Rankin.prod_coprime hj h hpn),Nat.totient_prime h,
      Nat.cast_mul,Nat.cast_sub h.one_le,Nat.cast_one,
      mul_mul_mul_comm, ih hj]
    have cop : Nat.Coprime n p ↔ ¬p ∣ n := Nat.coprime_comm.trans h.coprime_iff_not_dvd
    simp only [Nat.coprime_mul_iff_right,cop]
    by_cases hd : p ∣ n
    · simp [rho,hd]
    · simp only [rho,ite_eq_right hd,mul_one_div_cancel h1,one_mul, and_iff_right hd]

lemma unit_sum {d : ℕ} [NeZero d] (z : ZMod d) (w : ℝ) :
    (∑ u : (ZMod d)ˣ, if z = u.val then w else 0) = if IsUnit z then w else 0 := by
  classical
  by_cases hz : IsUnit z
  · rw [ite_eq_left hz, sum_eq_single hz.unit]
    · simp
    · intro u _ hu
      exact ite_eq_right fun he => hu (Units.ext (he.symm.trans hz.unit_spec.symm))
    · simp
  · rw [ite_eq_right hz]
    exact sum_eq_zero fun u _ => ite_eq_right fun (he : z = u.val) => hz (he.symm ▸ u.isUnit)

lemma ap_average {J : Finset ℕ} {t : ℤ} {S : Finset ℕ} {W : ℕ → ℝ} {E : ℝ}
    (hp : ∀ p ∈ J, p.Prime) (ht : ∀ p ∈ J, ¬(p:ℤ) ∣ t)
    (ha : let d := ∏ p ∈ J, p
          ∀ u v : (ZMod d)ˣ,
          |(∑ n ∈ S.filter (fun n : ℕ => (n:ZMod d) = u.val), W n) -
           (∑ n ∈ S.filter (fun n : ℕ => (n:ZMod d) = v.val), W n)| ≤ E) :
    |(∑ n ∈ S, W n * ∏ p ∈ J, hit t n p) - (∑ n ∈ S, W n * ∏ p ∈ J, rho n p)| ≤ E := by
  classical
  let d := ∏ p ∈ J, p
  let : NeZero d := ⟨(prod_pos (fun p h => (hp p h).pos)).ne'⟩
  have hu : IsUnit (t.natAbs : ZMod d) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.coprime_prod_right_iff.mpr (fun p h =>
      ((hp p h).coprime_iff_not_dvd.mpr (fun h' => ht p h (Int.natCast_dvd.mpr h'))).symm)
  have hu' : IsUnit (-(t:ZMod d)) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs] at hu
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht] at hu
      exact hu.neg
    · rwa [abs_of_nonpos ht,Int.cast_neg] at hu
  let F (u : (ZMod d)ˣ) := ∑ n ∈ S.filter (fun n : ℕ => (n:ZMod d) = u.val), W n
  have he : (∑ n ∈ S, W n * ∏ p ∈ J, hit t n p) = F hu'.unit := by
    simp only [F,sum_filter,simultaneous_hit hp,hu'.unit_spec,mul_ite,mul_one,mul_zero]
    simp only [eq_comm]
    exact sum_congr rfl fun n _ => by by_cases hh : (n:ZMod d) = -t <;> simp only [hh,ite_true,ite_false]
  have htot : (d.totient:ℝ) * (∑ n ∈ S, W n * ∏ p ∈ J, rho n p) =
      ∑ v : (ZMod d)ˣ, F v := by
    simp only [F,sum_filter,mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun n _ => ?_
    rw [unit_sum,mul_left_comm]
    simp only [ZMod.isUnit_iff_coprime]
    rw [show (d.totient:ℝ) * (∏ p ∈ J, rho n p) = if n.Coprime d then 1 else 0 from rho_prod n J hp]
    simp
  have hpos : (0:ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos d))
  rw [he]
  apply le_of_mul_le_mul_left _ hpos
  rw [← abs_of_pos hpos, ← abs_mul,abs_of_pos hpos,mul_sub,htot]
  have hc (x : ℝ) : (d.totient:ℝ) * x = ∑ _v : (ZMod d)ˣ, x := by
    rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card_units_eq_totient]
  rw [hc,hc,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ha hu'.unit v)

end Sift
end MaassReduction
end
