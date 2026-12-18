import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Operators


namespace FullMoment.Germ
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section
open Action Filter Topology

variable {I J : Type} [Fintype I] [Fintype J] {d : ℕ}

/- The radius is chosen for the whole finite polynomial, including coefficients
   that reduce to zero. This is the continuity argument of Glass.radius_exists. -/
theorem realization_near (hd : 0 < d) (a : J → FF 3 d 1) (W : J → Index I)
    (b : J → K) (hb : ∀ j, ‖lift 3 d 1 (a j) - b j‖ < 1) :
    ∃ r, Nonempty (Realization hd a W r) ∧ near r (fun j => lift 3 d 1 (a j)) b W := by
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 1, ∀ j, t ^ (3 * total (W j)) < maxDist 3 ∧
      ‖lift 3 d 1 (a j) - b j‖ * t ^ (3 * total (W j)) < 1 := by
    refine eventually_all.mpr fun j => ?_
    have h₁ : Continuous fun t : ℝ => t ^ (3 * total (W j)) := by fun_prop
    have h₂ : Continuous fun t : ℝ => ‖lift 3 d 1 (a j) - b j‖ * t ^ (3 * total (W j)) :=
      continuous_const.mul h₁
    exact (h₁.continuousWithinAt.eventually (gt_mem_nhds (by simpa using high 3))).and
      (h₂.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hb j)))
  obtain ⟨x,hx,hr⟩ := (hh.and (show ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x from self_mem_nhdsWithin)).exists
  let r : Radius := ⟨x,hr⟩
  have hg : ∀ j, good 3 r (total (W j)) := fun j => (hx j).1
  obtain ⟨e,he,hc⟩ := all_comm (by decide : Odd 3) hd a hg
  exact ⟨r,⟨e,hg,he,hc⟩,fun j => (hx j).2⟩

namespace Realization
variable {hd : 0 < d} {a : J → FF 3 d 1} {W : J → Index I} {r : Radius}
    (R : Realization hd a W r) (T : Finset I) {b : J → K}
    (hb : near r (fun j => lift 3 d 1 (a j)) b W)

include R in
theorem support_lift : supported 3 r W univ (fun j => lift 3 d 1 (a j)) :=
  ⟨fun _ _ => lift_bound _,fun j _ => R.goodDeg j⟩

def gauge : (Op 3 I r)ˣ := (is_unit R.support_lift hb).unit

theorem gauge_intertwines (c : Finset I → I → K) (U S : Finset I) :
    chainMap r b W T c U S * (R.gauge hb).val =
      (R.gauge hb).val * arrow 3 (fun j => lift 3 d 1 (a j)) W r T c U S :=
  intertwines R.support_lift hb T c U S

def conjugated : wedgeOp I r :=
  fun S => (R.gauge hb).val * R.op T S * ((R.gauge hb)⁻¹).val

theorem conjugated_nuclear (S : Finset I) : IsNuclear (R.conjugated T hb S) :=
  ((R.nuclear T S).comp_left (R.gauge hb).val).comp_right ((R.gauge hb)⁻¹).val

theorem conjugated_mul (S : Finset I) :
    R.conjugated T hb S * (R.gauge hb).val = (R.gauge hb).val * R.op T S := by
  rw [conjugated, mul_assoc, Units.inv_mul, mul_one]

theorem conjugated_comm (c : Finset I → I → K) (U S : Finset I) :
    chainMap r b W T c U S * R.conjugated T hb S =
      R.conjugated T hb U * chainMap r b W T c U S := by
  apply (R.gauge hb).isUnit.mul_left_inj.mp
  have hc : arrow 3 (fun j => lift 3 d 1 (a j)) W r T c U S * R.op T S =
      R.op T U * arrow 3 (fun j => lift 3 d 1 (a j)) W r T c U S := R.comm T c U S
  rw [mul_assoc, R.conjugated_mul T hb, ← mul_assoc, R.gauge_intertwines T hb,
    mul_assoc, hc, ← mul_assoc, ← R.conjugated_mul T hb, mul_assoc,
    ← R.gauge_intertwines T hb, mul_assoc]

theorem conjugated_trace (n : ℕ) (hn : 0 < n) :
    ∑ S : Finset I, (-1:K)^S.card * nuclearTrace ((R.conjugated T hb S)^n) =
      twisted a W T n := by
  rw [← R.trace_eq T n hn]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine sum_congr rfl fun S _ => ?_
  rw [Reduction.conjugate_trace (R.gauge hb) (R.conjugated_mul T hb S)
    (R.conjugated_nuclear T hb S)]

end Realization
end
end FullMoment.Germ
