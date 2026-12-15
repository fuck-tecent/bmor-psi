import Conjectures.Goldbach.PcSphericalMobiusParity.Miss
import Conjectures.Goldbach.PcSphericalMobiusParity.Decay

open Finset Real
noncomputable section
namespace SpherePC

variable {h : ℕ} {a : Cfg h} {C M : ℝ} {W F G : ℕ → ℝ}

namespace Blocks
variable (L : Blocks a)

def price (σ F) := L.evalH fun z => |a.smooth L.C σ F z|

theorem price_sq (σ F) :
    a.mdl.joint (fun r w => (L.price σ F r w)^2) = a.mdl.energy (a.smooth L.C σ F) := by
  rw [Model.energy,← a.mdl.marginal]
  conv_rhs => rw [a.mdl.joint_turn L.C]
  simp only [price,evalH,sq_abs]

theorem price_bound (τ) (hf : Flat (a.b^h) F) {r w} (hw : w ∈ grid (a.mdl.pairs r)) :
    L.price τ F r w ≤ 1 := a.smooth_bound hf τ L.sub _ (a.mdl.pairs_sub _ (a.mdl.turn_mem _ _ hw))

theorem missed_or_picked (σ τ) (hn : ∀ n, 0 ≤ W n) (hf : Flat (a.b^h) F)
    {r w} (hw : w ∈ grid (a.mdl.pairs r)) :
    a.endpoint σ W r w * L.price τ F r w ≤
      (a.miss L.A r w * a.endpoint σ W r w + a.miss L.B r w * a.endpoint σ W r w) +
      (∑ u ∈ L.marks, a.pick u σ W r w) * L.price τ F r w := by
  have hx : 0 ≤ a.endpoint σ W r w := mul_nonneg (hn _) (hn _)
  have hy : 0 ≤ L.price τ F r w := abs_nonneg _
  have hp (u) (_ : u ∈ L.marks) : 0 ≤ a.pick u σ W r w := a.pick_nn u σ hn r w
  have hm := mul_le_of_le_one_right hx (L.price_bound τ hf hw)
  have h1 := mul_nonneg (a.miss_nn L.A r w) hx
  have h2 := mul_nonneg (a.miss_nn L.B r w) hx
  by_cases ha : ∃ i ∈ L.A, a.hit r w i
  · by_cases hb : ∃ j ∈ L.B, a.hit r w j
    · obtain ⟨i,hi,hi'⟩ := ha
      obtain ⟨j,hj,hj'⟩ := hb
      have ht := single_le_sum hp (show (i,j) ∈ L.marks from mem_product.mpr ⟨hi,hj⟩)
      rw [a.pick_hit hw hi' hj'] at ht
      exact le_add_of_nonneg_of_le (add_nonneg h1 h2) (mul_le_mul_of_nonneg_right ht hy)
    · rw [a.miss_one hb,one_mul]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le h1 hm) (mul_nonneg (sum_nonneg hp) hy)
  · rw [a.miss_one ha,one_mul]
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg hm h2) (mul_nonneg (sum_nonneg hp) hy)

theorem integrated (σ τ) (hp : 0 < h) (hf : Flat (a.b^h) F)
    (hw : Supply a.b h C W) (hM : 0 < M) (hm : Moment a.b a.d h M)
    {q B : ℝ} (hq : 0 < q) (hH : a.mdl.energy (a.smooth L.C τ F) ≤ B*q^2) :
    a.mdl.joint (fun r w => a.endpoint σ W r w * L.price τ F r w) ≤
      2 * loss a.b h C a.p + ((8*(a.p*h))^4 * ((M + scale a.b^2)*C^2) + B)*q := by
  refine (a.mdl.joint_le (fun _ _ _ hw' => L.missed_or_picked σ τ hw.nn hf hw')).trans ?_
  rw [a.mdl.joint_plus,a.mdl.joint_plus,two_mul]
  exact add_le_add (add_le_add (Cfg.failure σ hw L.ha L.wa) (Cfg.failure σ hw L.hb L.wb))
    ((L.success σ hw.nn (fun z => abs_nonneg (a.smooth L.C τ F z))).trans
      (marked_integral L σ hp hw hM hm (H := L.price τ F) hq (by rw [L.price_sq]; exact hH)))

theorem absolute (σ τ) (hg : ∀ x < a.b^h, |G x| ≤ W x) (F) :
    a.mdl.joint (fun r z => a.both σ G z * a.both τ F (a.mdl.flip r z)) ≤
      a.mdl.joint (fun r w => a.endpoint σ W r w * L.price τ F r w) := by
  rw [a.mdl.correlate L.sub,a.mdl.joint_turn L.C]
  apply a.mdl.joint_le
  intro r _ w hw
  rw [← a.mdl.flip_turn L.C r (a.mdl.turn_mem L.C r hw),a.mdl.turn_turn L.C r hw]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  change |a.endpoint σ G r w| ≤ _
  rw [a.end_eq,abs_mul,a.end_eq]
  have hx := hg _ (a.dest_lt σ (r := r)
    (w := fun i => (w i).1) (mem.mpr fun i => (mem_product.mp (mem.mp hw i)).1))
  have hy := hg _ (a.dest_lt σ (r := r)
    (w := fun i => (w i).2) (mem.mpr fun i => (mem_product.mp (mem.mp hw i)).2))
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

end Blocks

def expense (b h k : ℕ) (κ C M D p : ℝ) :=
  2 * loss b h C p + ((8*(p*h))^4 * ((M + scale b^2)*C^2) + (1+D)) *
    exp (-(speed b k κ / 2) * (p*h))

theorem raw_bound (L : Blocks a) (σ τ) (hp : 0 < h) (hf : Flat (a.b^h) F)
    (hw : Supply a.b h C W) (hg : ∀ x < a.b^h, |G x| ≤ W x)
    (hM : 0 < M) (hm : Moment a.b a.d h M)
    {κ D : ℝ} {k : ℕ} (hk : 100000 ≤ k) (hc : 0 < κ) (he : 4 ≤ κ*k)
    (hD : 0 < D) (hh : 2*k^2 ≤ h) (hd : DD a.b a.d h (D * exp (-κ*h))) :
    a.mdl.joint (fun r z => a.both σ G z * a.both τ F (a.mdl.flip r z)) ≤
      expense a.b h k κ C M D a.p := by
  refine (L.absolute σ τ hg F).trans (L.integrated σ τ hp hf hw hM hm (exp_pos _) ?_)
  rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ) * (-(speed a.b k κ/2) * (a.p*h)) =
    -speed a.b k κ * (a.p*h) by norm_num; ring]
  exact a.smooth_energy hk hc he hD hh hd hf τ L.sub L.used

end SpherePC
